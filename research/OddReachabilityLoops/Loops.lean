import OMAStatements.S_mo_507809

namespace OddReach
open OMA.S_mo_507809

/-- A forward path records its length and the product of the removed powers of two. -/
inductive Walk : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (x : ℕ) : Walk x x 0 1
  | cons {x y z l b : ℕ} (e c : ℕ) (hc : c = 1 ∨ c = 3)
      (hy : Odd y) (step : 2^e * y = 3*x+c) (tail : Walk y z l b) :
      Walk x z (l+1) (2^e*b)

theorem Walk.append {x y z n m a b : ℕ} (p : Walk x y n a) (q : Walk y z m b) :
    Walk x z (n+m) (a*b) := by
  induction p with
  | nil => simpa using q
  | cons e c hc hy h _ ih =>
    simpa [Nat.add_right_comm, Nat.mul_assoc] using Walk.cons e c hc hy h (ih q)

theorem Walk.layers {x y n a j : ℕ} (p : Walk x y n a) (hx : x ∈ layer j) :
    y ∈ layer (j+n) := by
  induction p generalizing j with
  | nil => simpa using hx
  | @cons x y z n b e c hc hy he _ ih =>
    have hstrip : (3*x+c).divMaxPow 2 = y := by
      obtain ⟨u,hu⟩ := hy
      rw [← he, Nat.divMaxPow_base_pow_mul (by decide : 2 ≠ 0)]
      exact congrArg Prod.snd (Nat.maxPowDvdDiv_of_not_dvd (by omega : ¬2∣y))
    have hmem : y ∈ layer (j+1) := by
      rcases hc with rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,hstrip⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,hstrip⟩)
    convert ih hmem using 2; omega

theorem Walk.lift {x y n a : ℕ} (p : Walk x y n a) (t : ℕ) :
    Walk (x+a*(2*t)) (y+3^n*(2*t)) n a := by
  induction p generalizing t with
  | nil => simp [Walk.nil]
  | @cons x y z n b e c hc hy he _ ih =>
    have hodd : Odd (y+b*(2*(3*t))) := by
      obtain ⟨u,hu⟩ := hy
      exact ⟨u+b*(3*t), by rw [hu]; ring⟩
    have hs : 2^e*(y+b*(2*(3*t))) = 3*(x+2^e*b*(2*t))+c := by
      nlinarith only [he]
    convert Walk.cons e c hc hodd hs (ih (3*t)) using 1; ring

private theorem next_up {x : ℕ} (hx : Odd x) :
    ∃ y c : ℕ, (c=1 ∨ c=3) ∧ Odd y ∧ 2*y=3*x+c ∧ x<y := by
  obtain ⟨u,hu⟩ := hx
  by_cases h : x%4=1
  · exact ⟨(3*x+3)/2,3,Or.inr rfl,⟨(3*x+3)/4,by omega⟩,by omega,by omega⟩
  · exact ⟨(3*x+1)/2,1,Or.inl rfl,⟨(3*x+1)/4,by omega⟩,by omega,by omega⟩

private theorem grow (g x : ℕ) (hx : Odd x) :
    ∃ y, Odd y ∧ x+g≤y ∧ Walk x y g (2^g) ∧ 2^g*(y+3) ≤ 3^g*(x+3) := by
  induction g generalizing x with
  | zero => exact ⟨x,hx,by omega, by simpa using Walk.nil x,by simp⟩
  | succ g ih =>
    obtain ⟨z,c,hc,hz,hs,hxz⟩ := next_up hx
    obtain ⟨y,hy,hzy,p,hp⟩ := ih z hz
    refine ⟨y,hy,by omega,?_,?_⟩
    · simpa [pow_succ', mul_comm] using Walk.cons 1 c hc hz (by simpa using hs) p
    · have h : 2*(z+3) ≤ 3*(x+3) := by rcases hc with rfl|rfl <;> omega
      nlinarith only [Nat.mul_le_mul_left 2 hp, Nat.mul_le_mul_left (3^g) h,
        pow_succ (2:ℕ) g, pow_succ (3:ℕ) g]

private theorem next_down {x : ℕ} (hx : Odd x) (h5 : 5 ≤ x) :
    ∃ y e c : ℕ, (c=1 ∨ c=3) ∧ Odd y ∧ 4≤2^e ∧ 2^e*y=3*x+c ∧ y<x := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,c,hc,hv⟩ : ∃ v c : ℕ, (c=1 ∨ c=3) ∧ 4*v=3*x+c := by
    by_cases h : x%4=1
    · exact ⟨(3*x+1)/4,1,Or.inl rfl,by omega⟩
    · exact ⟨(3*x+3)/4,3,Or.inr rfl,by omega⟩
  have hn : v≠0 := by omega
  let y := v.divMaxPow 2
  let k := padicValNat 2 v
  have hfac : 2^k*y=v := Nat.pow_padicValNat_mul_divMaxPow 2 v
  have hy : ¬2∣y := Nat.not_dvd_divMaxPow (by decide) hn
  have hpow : 0 < 2^k := by positivity
  have he : 2^(k+2)*y=3*x+c := by rw [pow_add]; nlinarith only [hfac,hv]
  have h4 : 4≤2^(k+2) := by rw [pow_add]; simp; omega
  exact ⟨y,k+2,c,hc,⟨y/2,by omega⟩,h4,he,by
    rcases hc with rfl|rfl <;> nlinarith only [he,Nat.mul_le_mul_right y h4,h5]⟩

private theorem three_one : Walk 3 1 2 32 :=
  Walk.cons 1 1 (Or.inl rfl) (by decide : Odd 5) (by decide)
    (Walk.cons 4 1 (Or.inl rfl) (by decide : Odd 1) (by decide) (Walk.nil 1))

private theorem shrink (x : ℕ) (hx : Odd x) (h5 : 5≤x) :
    ∃ l b, Walk x 1 l b ∧ 4^l ≤ b ∧ b ≤ 4*(x-3)*3^l := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    obtain ⟨y,e,c,hc,hy,h4,hs,hlt⟩ := next_down hx h5
    have hc3 : c ≤ 3 := by omega
    by_cases hy5 : 5≤y
    · obtain ⟨l,b,p,hl,hb⟩ := ih y hlt hy hy5
      refine ⟨l+1,2^e*b,Walk.cons e c hc hy hs p,?_,?_⟩
      · simpa [pow_succ'] using Nat.mul_le_mul h4 hl
      · have ht : 2^e*(y-3) ≤ 3*(x-3) := by
          have a := Nat.sub_add_cancel (by omega : 3≤y)
          have b := Nat.sub_add_cancel (by omega : 3≤x)
          nlinarith only [hs,hc3,h4,congrArg (fun m => 2^e*m) a,b]
        have h1 := Nat.mul_le_mul_left (2^e) hb
        have h2 := Nat.mul_le_mul_right (4*3^l) ht
        rw [pow_succ]
        nlinarith only [h1,h2]
    · obtain ⟨u,hu⟩ := hy
      have hy13 : y=1 ∨ y=3 := by omega
      rcases hy13 with rfl|rfl
      · exact ⟨1,2^e*1,Walk.cons e c hc (by decide) hs (Walk.nil 1),by simpa using h4,by norm_num at hs ⊢; omega⟩
      · exact ⟨3,2^e*32,Walk.cons e c hc (by decide) hs three_one,by omega,by norm_num at hs ⊢; omega⟩

private theorem span {x g s : ℕ} (hg : 4≤g)
    (hp : 2^g*(x+3) ≤ 3^g*4) (hs : 4^s ≤ 4*(x-3)*3^s) : g+s ≤ 7*g := by
  have h3 : (3:ℕ)^g ≤ 4^g := Nat.pow_le_pow_left (by decide) g
  have hx : x+3 ≤ 4*2^g := by
    apply Nat.le_of_mul_le_mul_left (c := 2^g) _ (by positivity)
    calc
      2^g*(x+3) ≤ 3^g*4 := hp
      _ ≤ 4^g*4 := by gcongr
      _ = 2^g*(4*2^g) := by rw [show (4:ℕ)=2*2 by decide, mul_pow]; ring
  by_contra! h
  have hks : 3*(g+4) ≤ s := by omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hks
  have hpow : ((2:ℕ)*3^3)^(g+4) < (4^3)^(g+4) :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have hmajor : (2:ℕ)^(g+4)*3^s < 4^s := by
    rw [hd,pow_add (3:ℕ),pow_add (4:ℕ),pow_mul,pow_mul,← mul_assoc,← mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_le hpow (Nat.pow_le_pow_left (by decide) d) (by positivity)
  have hsmall : 4*(x-3) ≤ 2^(g+4) := by rw [pow_add]; norm_num; omega
  exact (not_lt_of_ge (le_trans hs (Nat.mul_le_mul_right _ hsmall))) hmajor

/-- Long loops have a bounded reverse multiplier and occur at every scale. -/
theorem long_loops (g : ℕ) (hg : 4≤g) :
    ∃ l a, g≤l ∧ l≤7*g ∧ Walk 1 1 l a ∧ a≤16*3^l := by
  obtain ⟨x,hx,hg',p,hp⟩ := grow g 1 (by decide)
  obtain ⟨s,b,q,hl,hb⟩ := shrink x hx (by omega)
  refine ⟨g+s,2^g*b,by omega,span hg hp (hl.trans hb),p.append q,?_⟩
  have h1 := Nat.mul_le_mul_left (2^g) hb
  have h2 := Nat.mul_le_mul_right (4*3^s) hp
  have h3 := Nat.mul_le_mul_left (2^g) (Nat.le_trans (Nat.sub_le x 3) (by omega : x ≤ x+3))
  have h4 := Nat.mul_le_mul_right (4*3^s) h3
  rw [pow_add]
  nlinarith only [h1,h2,h4]

theorem Walk.repeatLoop {n a : ℕ} (p : Walk 1 1 n a) (q : ℕ) :
    Walk 1 1 (n*q) (a^q) := by
  induction q with
  | zero => simpa using Walk.nil 1
  | succ q ih => simpa [Nat.mul_succ,pow_succ] using ih.append p

private theorem fixedLoop : Walk 1 1 1 4 := by
  simpa using Walk.cons 2 1 (Or.inl rfl) (by decide : Odd 1) (by decide : 2^2*1 = 3*1+1) (Walk.nil 1)

/-- Exact prescribed lengths. The surplus multiplier grows polynomially in length. -/
theorem prescribed (k h : ℕ) (bound : h≤2^k) :
    ∃ a, Walk 1 1 h a ∧ a≤(2^k)^64*3^h*4 := by
  induction k generalizing h with
  | zero =>
    have : h=0 ∨ h=1 := by norm_num at bound; omega
    rcases this with rfl|rfl
    · exact ⟨1,Walk.nil 1,by norm_num⟩
    · exact ⟨4,fixedLoop,by norm_num⟩
  | succ k ih =>
    by_cases small : k<5
    · have hk : k+1≤5 := by omega
      have hh : h≤32 := bound.trans (Nat.pow_le_pow_right (by decide : 0<2) hk)
      refine ⟨4^h,by simpa using fixedLoop.repeatLoop h,?_⟩
      have A : (4:ℕ)^h ≤ 2^64 := (Nat.pow_le_pow_right (by decide : 0<4) hh)
      have hbase : 2 ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k+1 by omega)
      have B := Nat.pow_le_pow_left hbase 64
      exact (A.trans B).trans ((Nat.le_mul_of_pos_right _ (by positivity : 0<(3:ℕ)^h)).trans
        (Nat.le_mul_of_pos_right _ (by decide : 0<4)))
    · let g := 2^(k-3)
      have hscale : 2^k = 8*g := by
        dsimp [g]
        conv_lhs => rw [show k=k-3+3 by omega, pow_add]
        ring
      have hg : 4≤g := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤k-3 by omega)
      obtain ⟨l,b,hgl,hlg,p,hb⟩ := long_loops g hg
      let q := h/l
      let r := h%l
      have hlpos : 0<l := by omega
      have hrs : r<l := Nat.mod_lt _ hlpos
      have hr : r≤2^k := by omega
      have hid : l*q+r=h := Nat.div_add_mod h l
      have hq : q≤16 := by
        by_contra! hbad
        have h17 := Nat.mul_le_mul_left l (show 17≤q by omega)
        rw [pow_succ] at bound
        omega
      obtain ⟨c,pc,hc⟩ := ih r hr
      have rep := (p.repeatLoop q).append pc
      refine ⟨b^q*c,by simpa only [hid] using rep,?_⟩
      have B := Nat.pow_le_pow_left hb q
      rw [mul_pow,← pow_mul] at B
      have Q : (16:ℕ)^q≤2^64 := Nat.pow_le_pow_right (by decide : 0<16) hq
      have R := Nat.mul_le_mul (B.trans (Nat.mul_le_mul_right _ Q)) hc
      calc
        b^q*c ≤ 2^64*3^(l*q)*((2^k)^64*3^r*4) := R
        _ = (2^(k+1))^64 * 3^h * 4 := by
          rw [← hid,pow_add (3:ℕ),pow_succ (2:ℕ) k,mul_pow]
          ring

theorem lifted_at_every_depth (k h t : ℕ) (hh : h≤2^k) :
    ∃ a, a≤(2^k)^64*3^h*4 ∧ Walk (1+a*(2*t)) (1+3^h*(2*t)) h a := by
  obtain ⟨a,p,ha⟩ := prescribed k h hh
  exact ⟨a,ha,p.lift t⟩

/-- Reverse the lift at any positive odd base endpoint. -/
theorem Walk.lower {x y n a : ℕ} (p : Walk x y n a) (hx : Odd x)
    {w t : ℕ} (hw : Odd w) (h : y=w+3^n*(2*t)) :
    ∃ z, Odd z ∧ Walk z w n a ∧ x=z+a*(2*t) := by
  induction p generalizing w t with
  | nil => exact ⟨w,hw,Walk.nil w,by simpa using h⟩
  | @cons x y v n b e c hc hy hs _ ih =>
    have hv : v=w+3^n*(2*(3*t)) := by rw [h,pow_succ]; ring
    obtain ⟨u,hu,q,hy'⟩ := ih hy hw hv
    have hu0 : 0<u := by obtain ⟨k,hk⟩ := hu; omega
    let shift := 2^e*b*(2*t)
    have heq : 2^e*u+3*shift = 3*x+c := by
      unfold shift
      rw [hy'] at hs
      nlinarith only [hs]
    have hpos : 0<2^e*u := by positivity
    have hle : shift≤x := by rcases hc with rfl|rfl <;> omega
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hle
    have oddz : Odd z := by
      obtain ⟨k,hk⟩ := hx
      have evenShift : shift=2*(2^e*b*t) := by dsimp [shift]; ring
      exact ⟨z/2, by omega⟩
    exact ⟨z,oddz,Walk.cons e c hc hu (by omega) q,by omega⟩

private theorem scale {x y n a : ℕ} (p : Walk x y n a) :
    3^n*x≤a*y := by
  induction p with
  | nil => simp
  | @cons x y z n b e c hc hy hs _ ih =>
    have h1 := Nat.mul_le_mul_left (2^e) ih
    have h2 := Nat.mul_le_mul_left (3^n) (show 3*x ≤ 2^e*y by omega)
    rw [pow_succ]
    nlinarith only [h1,h2]

/-- Every length-h reverse path in this cylinder stays at or above its target
at its endpoint, even when both branches and all halving exponents are allowed. -/
theorem no_short_descent {x h a t : ℕ} (hx : Odd x)
    (p : Walk x (1+3^h*(2*t)) h a) : 1+3^h*(2*t)≤x := by
  obtain ⟨z,hz,q,heq⟩ := p.lower hx (by decide : Odd 1) rfl
  have hz1 : 1≤z := by obtain ⟨k,hk⟩ := hz; omega
  have hscale := scale q
  have lower : 3^h≤a := by
    have h1 := Nat.mul_le_mul_left (3^h) hz1
    simpa using h1.trans hscale
  nlinarith only [heq,hz1,Nat.mul_le_mul_right (2*t) lower]

#print axioms long_loops
#print axioms lifted_at_every_depth
#print axioms no_short_descent
#print axioms Walk.layers
end OddReach
