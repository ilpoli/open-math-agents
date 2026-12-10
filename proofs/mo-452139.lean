import OMAStatements.S_mo_452139
import Mathlib

/-!
Reveal the first bit of a uniformly random word in the Hamming ball.
Uniform laws at successive radii couple at distance at most one. Hence the two
conditional means differ by at most two, and each bit adds at most one to the
variance. Chebyshev gives the claimed concentration, uniformly in the radius.
-/

noncomputable section
namespace HammingConcentration

private def vol : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, r+1 => vol n (r+1) + vol n r

private theorem vol_zero (n : ℕ) : vol n 0 = 1 := by cases n <;> rfl

private theorem vol_pos (n r : ℕ) : 0 < vol n r := by
  induction n generalizing r with
  | zero => simp [vol]
  | succ n ih =>
    cases r with
    | zero => simp [vol]
    | succ r => exact add_pos (ih _) (ih _)

private def prob (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | r+1 => vol n r / vol (n+1) (r+1)

private theorem prob_nonneg (n r : ℕ) : 0 ≤ prob n r := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact div_nonneg (vol_pos _ _).le (vol_pos _ _).le

private theorem prob_le_one (n r : ℕ) : prob n r ≤ 1 := by
  cases r with
  | zero => norm_num [prob]
  | succ r =>
    rw [prob, div_le_one (vol_pos _ _),vol]
    linarith [vol_pos n (r+1)]

private theorem prob_vol (n r : ℕ) :
    prob n r * vol (n+1) r = if r = 0 then 0 else vol n (r-1) := by
  cases r with
  | zero => simp [prob]
  | succ r => simp [prob,ne_of_gt (vol_pos _ _)]

private theorem blend_prob (n r : ℕ) :
    prob (n+1) (r+1) * (vol (n+1) (r+1) + vol (n+1) r) =
    prob n (r+1) * vol (n+1) (r+1) + prob n r * vol (n+1) r := by
  change prob (n+1) (r+1) * vol (n+2) (r+1) = _
  rw [prob_vol,prob_vol,prob_vol]
  cases r <;> simp [vol,vol_zero]

private theorem prob_mono (n r : ℕ) : prob n r ≤ prob n (r+1) := by
  induction n generalizing r with
  | zero =>
    cases r <;> norm_num [prob,vol]
  | succ n ih =>
    have bounds (k : ℕ) :
        prob n k ≤ prob (n+1) (k+1) ∧ prob (n+1) (k+1) ≤ prob n (k+1) := by
      have ha := vol_pos (n+1) (k+1)
      have hb := vol_pos (n+1) k
      have e := blend_prob n k
      have hab := add_pos ha hb
      constructor
      · apply le_of_mul_le_mul_right (a := vol (n+1) (k+1) + vol (n+1) k) _ hab
        rw [e,mul_add]
        linarith [mul_le_mul_of_nonneg_right (ih k) ha.le]
      · apply le_of_mul_le_mul_right (a := vol (n+1) (k+1) + vol (n+1) k) _ hab
        rw [e,mul_add]
        linarith [mul_le_mul_of_nonneg_right (ih k) hb.le]
    cases r with
    | zero => exact prob_nonneg _ _
    | succ r => exact (bounds r).2.trans (bounds (r+1)).1

private def mix (p a b : ℝ) : ℝ := (1-p)*a + p*b

private theorem adjacent_mix {p q a b c d : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hac : |a-c| ≤ 1) (had : |a-d| ≤ 1) (hbd : |b-d| ≤ 1) :
    |mix p a b - mix q c d| ≤ 1 := by
  have key : mix p a b - mix q c d =
      (1-q)*(a-c) + (q-p)*(a-d) + p*(b-d) := by unfold mix; ring
  rw [key]
  calc
    _ ≤ |(1-q)*(a-c)| + |(q-p)*(a-d)| + |p*(b-d)| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ (1-q)*1 + (q-p)*1 + p*1 := by
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hq), abs_of_nonneg (sub_nonneg.mpr hpq), abs_of_nonneg hp]
      gcongr
    _ = 1 := by ring

private abbrev Word (n : ℕ) := Fin n → Bool
private def sectionF {n} (f : Word (n+1) → ℝ) (b : Bool) (x : Word n) : ℝ :=
  f (Fin.cons b x)

private def avg : (n : ℕ) → ℕ → (Word n → ℝ) → ℝ
  | 0, _, f => f (fun _ => false)
  | n+1,r,f => mix (prob n r) (avg n r (sectionF f false))
    (avg n (r-1) (sectionF f true))

private theorem dist_cons {n} (a b : Bool) (x y : Word n) :
    hammingDist (Fin.cons a x : Word (n+1)) (Fin.cons b y : Word (n+1)) =
      (if a = b then 0 else 1) + hammingDist x y := by
  simp only [hammingDist,Finset.card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  split <;> simp_all

private def Lip {n} (f : Word n → ℝ) : Prop := ∀ x y, |f x-f y| ≤ hammingDist x y

private theorem lip_section {n} {f : Word (n+1) → ℝ} (h : Lip f) (b : Bool) :
    Lip (sectionF f b) := by
  intro x y
  simpa [sectionF,dist_cons] using h (Fin.cons b x) (Fin.cons b y)

private theorem row_dist {n} {f : Word (n+1) → ℝ} (h : Lip f) (x : Word n) :
    |sectionF f false x - sectionF f true x| ≤ 1 := by
  simpa [sectionF,dist_cons] using h (Fin.cons false x) (Fin.cons true x)

private theorem avg_close (n r) (f g : Word n → ℝ) (h : ∀ x, |f x-g x| ≤ 1) :
    |avg n r f - avg n r g| ≤ 1 := by
  induction n generalizing r with
  | zero => exact h _
  | succ n ih =>
    have e (p a b c d : ℝ) : mix p a b - mix p c d = (1-p)*(a-c) + p*(b-d) := by unfold mix; ring
    simp only [avg,e]
    have hp := prob_nonneg n r
    have hq := prob_le_one n r
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hq)]
    have ha := ih r (sectionF f false) (sectionF g false) (fun x => h _)
    have hb := ih (r-1) (sectionF f true) (sectionF g true) (fun x => h _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ha), mul_nonneg hp (sub_nonneg.mpr hb)]

private theorem avg_adj (n r) (f : Word n → ℝ) (hf : Lip f) :
    |avg n r f - avg n (r+1) f| ≤ 1 := by
  induction n generalizing r with
  | zero => simp [avg]
  | succ n ih =>
    simp only [avg,Nat.add_sub_cancel]
    apply adjacent_mix (prob_nonneg _ _) (prob_mono _ _) (prob_le_one _ _)
    · exact ih r _ (lip_section hf _)
    · exact avg_close n r _ _ (row_dist hf)
    · cases r with
      | zero => simp
      | succ r => exact ih r _ (lip_section hf _)

private theorem avg_variance (n r) (f : Word n → ℝ) (hf : Lip f) :
    avg n r (fun x => f x ^ 2) - (avg n r f)^2 ≤ n := by
  induction n generalizing r with
  | zero => simp [avg]
  | succ n ih =>
    let a := avg n r (sectionF f false)
    let b := avg n (r-1) (sectionF f true)
    let p := prob n r
    have hab : |a-b| ≤ 2 := by
      let c := avg n r (sectionF f true)
      have h₁ : |a-c| ≤ 1 := avg_close n r _ _ (row_dist hf)
      have h₂ : |c-b| ≤ 1 := by
        cases r with
        | zero => simp [b,c]
        | succ k =>
          simpa [abs_sub_comm,c,b] using avg_adj n k (sectionF f true) (lip_section hf _)
      have e : a-b = (a-c)+(c-b) := by ring
      rw [e]
      linarith [abs_add_le (a-c) (c-b)]
    let u := avg n r (fun x => (sectionF f false x)^2)
    let v := avg n (r-1) (fun x => (sectionF f true x)^2)
    have hu : u-a^2 ≤ n := ih r _ (lip_section hf _)
    have hv : v-b^2 ≤ n := ih (r-1) _ (lip_section hf _)
    change mix p u v - (mix p a b)^2 ≤ ((n+1 : ℕ) : ℝ)
    have hp : 0 ≤ p := prob_nonneg _ _
    have hq : p ≤ 1 := prob_le_one _ _
    have hsq : (a-b)^2 ≤ 4 := by
      have := abs_le.mp hab
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2-(a-b)) (by linarith : 0 ≤ 2+(a-b))]
    have hcon : p*(1-p)*(a-b)^2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hp (sub_nonneg.mpr hq)),sq_nonneg (p-1/2)]
    have id : mix p u v - (mix p a b)^2 =
        (1-p)*(u-a^2) + p*(v-b^2) + p*(1-p)*(a-b)^2 := by unfold mix; ring
    rw [id,Nat.cast_add_one]
    nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hq),mul_le_mul_of_nonneg_left hv hp]

private def weight {n} (x : Word n) := hammingDist x (fun _ => false)

private theorem weight_cons {n} (b : Bool) (x : Word n) :
    weight (Fin.cons b x : Word (n+1)) = (if b then 1 else 0) + weight x := by
  have he : (fun _ : Fin (n+1) => false) = Fin.cons false (fun _ : Fin n => false) := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  unfold weight
  rw [he,dist_cons]
  cases b <;> simp

private def total {n} (r : ℕ) (f : Word n → ℝ) :=
  ∑ x, if weight x ≤ r then f x else 0

private theorem split_sum {n} (f : Word (n+1) → ℝ) :
    ∑ x, f x = (∑ x : Word n, sectionF f false x) + ∑ x : Word n, sectionF f true x := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,Fintype.sum_prod_type]
  simp [sectionF,add_comm,Fin.consEquiv]

private theorem total_zero {r} (f : Word 0 → ℝ) :
    total r f = f (fun _ => false) := by
  simp [total,weight,hammingDist, Unique.default_eq (fun _ : Fin 0 => false)]

private theorem total_head0 {n} (f : Word (n+1) → ℝ) :
    total 0 f = total 0 (sectionF f false) := by
  unfold total
  rw [split_sum]
  simp [sectionF,weight_cons]

private theorem total_headS {n} (r) (f : Word (n+1) → ℝ) :
    total (r+1) f = total (r+1) (sectionF f false) + total r (sectionF f true) := by
  unfold total
  rw [split_sum]
  simp [sectionF,weight_cons,Nat.add_comm 1]

private theorem total_avg (n r) (f : Word n → ℝ) :
    total r f = vol n r * avg n r f := by
  induction n generalizing r with
  | zero => simp [total_zero,vol,avg]
  | succ n ih =>
    cases r with
    | zero => rw [total_head0,ih]; simp [vol_zero,avg,prob,mix]
    | succ r =>
      rw [total_headS,ih,ih]
      simp only [avg,Nat.add_sub_cancel,prob,mix]
      field_simp [ne_of_gt (vol_pos (n+1) (r+1))]
      simp only [vol]
      ring

private theorem avg_one (n r) : avg n r (fun _ => 1) = 1 := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change mix _ (avg n r (fun _ => 1)) (avg n (r-1) (fun _ => 1)) = _
    rw [ih,ih]; unfold mix; ring

private def ball (n r : ℕ) : Finset (Word n) := Finset.univ.filter (fun x => weight x ≤ r)

private theorem total_ball {n} (r) (f : Word n → ℝ) :
    total r f = ∑ x ∈ ball n r, f x := by simp [total,ball,Finset.sum_filter]

private theorem card_ball (n r) : ((ball n r).card : ℝ) = vol n r := by
  have := total_avg n r (fun _ => 1)
  simpa [total_ball,avg_one] using this

private theorem extend_fn {n} (s : Finset (Word n)) (f : Word n → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x-f y| ≤ hammingDist x y) :
    ∃ g, Lip g ∧ ∀ x ∈ s, f x = g x := by
  let S : Set (Hamming (fun _ : Fin n => Bool)) := {x | Hamming.ofHamming x ∈ s}
  have hh : LipschitzOnWith 1 (fun x => f (Hamming.ofHamming x)) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [Real.dist_eq,Hamming.dist_eq_hammingDist] using h (Hamming.ofHamming x) hx (Hamming.ofHamming y) hy
  obtain ⟨g,hg,he⟩ := hh.extend_real
  refine ⟨fun x => g (Hamming.toHamming x), ?_, fun x hx => he (x := Hamming.toHamming x) hx⟩
  intro x y
  simpa [Real.dist_eq,Hamming.dist_eq_hammingDist] using hg.dist_le_mul (Hamming.toHamming x) (Hamming.toHamming y)

private theorem centered_sum {n} (r) (g : Word n → ℝ) (hg : Lip g) :
    let m := avg n r g
    ∑ x ∈ ball n r, (g x-m)^2 ≤ (n : ℝ) * (ball n r).card := by
  let m := avg n r g
  have h₁ := total_avg n r g
  have h₂ := total_avg n r (fun x => g x ^ 2)
  rw [total_ball] at h₁ h₂
  have e : ∑ x ∈ ball n r, (g x - m)^2 =
      (∑ x ∈ ball n r, g x^2) - 2*m*(∑ x ∈ ball n r, g x) + (ball n r).card*m^2 := by
    simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp [Finset.mul_sum, mul_assoc,mul_comm]
  change ∑ x ∈ ball n r, (g x-m)^2 ≤ _
  rw [e,h₁,h₂,card_ball]
  dsimp [m]
  nlinarith [mul_le_mul_of_nonneg_left (avg_variance n r g hg) (vol_pos n r).le]

private theorem concentrate {n} (hn : 0 < n) (r) (g : Word n → ℝ) (hg : Lip g)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℝ, (((ball n r).filter (fun x => (1 / Real.sqrt δ) * Real.sqrt n < |g x-m|)).card : ℝ)
      ≤ δ * (ball n r).card := by
  let m := avg n r g
  let t := (1/Real.sqrt δ)*Real.sqrt n
  let bad := (ball n r).filter fun x => t < |g x-m|
  refine ⟨m, ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by dsimp [t]; positivity
  have he : δ * t^2 = n := by
    dsimp [t]
    rw [mul_pow,div_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hn'.le]
    field_simp
  have bound : (bad.card : ℝ)*t^2 ≤ ∑ x ∈ ball n r, (g x-m)^2 := by
    calc
      _ = ∑ _x ∈ bad, t^2 := by simp
      _ ≤ ∑ x ∈ bad, (g x-m)^2 := by
        apply Finset.sum_le_sum
        intro x hx
        have h : t ≤ |g x - m| := (Finset.mem_filter.mp hx).2.le
        simpa using pow_le_pow_left₀ ht.le h 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => sq_nonneg _)
  change (bad.card : ℝ) ≤ δ * (ball n r).card
  apply le_of_mul_le_mul_right (a := t^2) _ (sq_pos_of_pos ht)
  calc
    _ ≤ _ := bound.trans (centered_sum r g hg)
    _ = _ := by rw [← he]; ring

end HammingConcentration

open HammingConcentration OMA.S_mo_452139 in
theorem OMA.solution : type_of% @OMA.S_mo_452139.main := by
  intro α hα _ δ hδ
  refine ⟨1/Real.sqrt δ, ?_⟩
  intro n f hf
  by_cases hn : n = 0
  · subst n
    refine ⟨f (fun _ => false), ?_⟩
    have hc (x : Word 0) : x = fun _ => false := Subsingleton.elim _ _
    simp [hc]
    positivity
  let r := ⌊α * (n : ℝ)⌋₊
  have eqBall : hammingBall n (α*n) = ball n r := by
    apply Finset.ext
    intro x
    unfold hammingBall ball
    rw [Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    exact (Nat.le_floor_iff (mul_nonneg hα.le (Nat.cast_nonneg n))).symm
  unfold LipschitzOnBall at hf
  rw [eqBall] at hf ⊢
  obtain ⟨g,hg,he⟩ := extend_fn _ f hf
  obtain ⟨m,hm⟩ := concentrate (Nat.pos_of_ne_zero hn) r g hg hδ
  refine ⟨m, ?_⟩
  convert hm using 3
  apply Finset.filter_congr
  intro x hx
  rw [he x hx]
