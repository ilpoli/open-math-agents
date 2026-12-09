import OMAReductions.R_oeis_a181777_R1

/-!
# A uniform parity error bound for Collatz trajectories
Credit: @ilpoli
The initial Mersenne trajectory is described by Ohira and Watanabe
(arXiv:1104.2804). The error bound uses the distinctness of the
positive integers visited before the first hit of one.
-/
namespace MersennePaths
open OMA.S_oeis_a181777 Finset Function Filter Real
open scoped Topology

theorem traj_eq (s n : ℕ) : traj s n=T^[s] n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih => exact ih (T n)

theorem traj_pos {x : ℕ} (h : 0<x) (j : ℕ) : 0<traj j x := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih => apply ih; unfold T; split <;> omega

theorem first_spec {x : ℕ} (h : steps x ≠ 0) :
    traj (steps x) x=1 ∧ ∀ j<steps x, traj j x≠1 := by
  classical
  by_cases hit : ∃ j, traj j x=1
  · rw [steps,dif_pos hit]; exact ⟨Nat.find_spec hit,fun _ => Nat.find_min hit⟩
  · simp [steps,hit] at h

theorem steps_of_first {x t : ℕ} (h : traj t x=1) (before : ∀ j<t, traj j x≠1) :
    steps x=t := by
  classical
  have hit : ∃ j, traj j x=1 := ⟨t,h⟩
  rw [steps,dif_pos hit]
  exact le_antisymm (Nat.find_min' hit h) (le_of_not_gt (fun lt => before _ lt (Nat.find_spec hit)))

theorem pair_prefix (r u : ℕ) (hu : 0<u) :
    T (T (2^(r+1)*u-1))=2^r*(3*u)-1 := by
  have hp : 0<2^r*u := by positivity
  rw [pow_succ',Nat.mul_assoc,show 2^r*(3*u)=3*(2^r*u) by ring]
  generalize 2^r*u=z at *
  simp only [T,if_neg (show ¬(2*z-1)%2=0 by omega),if_pos (show (3*(2*z-1)+1)%2=0 by omega)]
  omega

theorem mersenne_prefix (r u : ℕ) (hu : 0<u) (hlarge : 2<2^r*u) :
    traj (2*r) (2^r*u-1)=3^r*u-1 ∧ ∀ j<2*r, traj j (2^r*u-1)≠1 := by
  induction r generalizing u with
  | zero => simp [traj]
  | succ r ih =>
    have hp : 0<2^r*u := by positivity
    have grow : 2<2^r*(3*u) := by
      rw [show 2^r*(3*u)=3*(2^r*u) by ring]; omega
    obtain ⟨hit,before⟩ := ih (3*u) (by omega) grow
    have pair := pair_prefix r u hu
    have shift (i : ℕ) : traj (i+2) (2^(r+1)*u-1)=traj i (2^r*(3*u)-1) := by simp only [traj,pair]
    constructor
    · rw [show 2*(r+1)=2*r+2 by omega,shift,hit,pow_succ]; ring_nf
    · intro j hj
      match j with
      | 0 => change 2^(r+1)*u-1≠1; omega
      | 1 =>
        change T (2^(r+1)*u-1)≠1
        rw [pow_succ',Nat.mul_assoc] at *
        simp only [T,if_neg (show ¬(2*(2^r*u)-1)%2=0 by omega)]; omega
      | i+2 => rw [shift]; exact before i (by omega)

theorem time_split {k : ℕ} (hk : 2≤k) :
    (steps (2^k-1)≠0 ↔ steps (3^k-1)≠0) ∧
    (steps (3^k-1)≠0 → steps (2^k-1)=2*k+steps (3^k-1)) := by
  have h2 : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have h3 : 9≤3^k := Nat.pow_le_pow_right (by decide : 0<3) hk
  obtain ⟨hit,before⟩ := mersenne_prefix k 1 (by decide) (by simpa using (by omega : 2<2^k))
  simp only [mul_one] at hit before
  have shift (j : ℕ) : traj (j+2*k) (2^k-1)=traj j (3^k-1) := by
    rw [traj_eq] at hit; simp only [traj_eq,iterate_add_apply,hit]
  have extend (h : steps (3^k-1)≠0) : steps (2^k-1)=2*k+steps (3^k-1) := by
    obtain ⟨endp,first⟩ := first_spec h
    apply steps_of_first
    · rwa [Nat.add_comm,shift]
    · intro i hi
      by_cases small : i<2*k
      · exact before i small
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
      rw [Nat.add_comm,shift]; exact first j (by omega)
  refine ⟨⟨?_,fun h => by rw [extend h]; omega⟩,extend⟩
  intro h
  obtain ⟨reached,first⟩ := first_spec h
  have le : 2*k ≤ steps (2^k-1) := le_of_not_gt (fun small => before _ small reached)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have hfinal : traj j (3^k-1)=1 := by rwa [hj,Nat.add_comm,shift] at reached
  have eq : steps (3^k-1)=j := steps_of_first hfinal (by
    intro i hi eq
    exact first (i+2*k) (by omega) ((shift i).trans eq))
  rintro zero
  have : j=0 := by omega
  rw [this] at hfinal; change 3^k-1=1 at hfinal; omega

theorem distinct_before {x : ℕ} (ht : steps x≠0) :
    Set.InjOn (fun i => traj i x) (↑(range (steps x)) : Set ℕ) := by
  have ⟨hit,before⟩ := first_spec ht
  have no (i j : ℕ) (hij : i<j) (hj : j<steps x) (same : traj i x=traj j x) : False := by
    let d := steps x-j
    have eq : traj (d+i) x=traj (d+j) x := by
      simp only [traj_eq,iterate_add_apply] at same ⊢; rw [same]
    rw [show d+j=steps x by dsimp [d]; omega,hit] at eq
    exact before _ (by dsimp [d]; omega) eq
  intro i hi j hj same
  simp only [mem_coe,mem_range] at hi hj
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (no i j lt hj same).elim
  · exact eq
  · exact (no j i gt hi same.symm).elim

def bit (x : ℕ) : ℝ := if x%2=0 then 0 else 1

noncomputable def corr (x : ℕ) : ℝ :=
  if x%2=0 then 0 else log (1+1/(3*(x:ℝ)))

theorem progress_eq (x : ℕ) (hx : 0<x) :
    log (x:ℝ)-log (T x:ℝ)=log 2-bit x*log 6-corr x := by
  by_cases e : x%2=0
  · have eq : (x:ℝ) = 2*(T x:ℝ) := by
      exact_mod_cast (show x=2*T x by simp [T,e]; omega)
    rw [eq,log_mul (by norm_num) (by have := traj_pos hx 1; change 0<T x at this; positivity)]
    simp [bit,corr,e]
  · have xp : (0:ℝ)<x := by exact_mod_cast hx
    have eq : (T x:ℝ)=(3*(x:ℝ))*(1+1/(3*(x:ℝ))) := by
      rw [T,if_neg e]; push_cast; field_simp
    have six : log 6=log 2+log 3 := by rw [←log_mul (by norm_num) (by norm_num)]; norm_num
    rw [eq,log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),six]
    simp [bit,corr,e]; ring

theorem telescope (t x : ℕ) (hx : 0<x) :
    log (x:ℝ)-log (traj t x:ℝ)=t*log 2-
      (∑ i ∈ range t,bit (traj i x))*log 6-∑ i ∈ range t,corr (traj i x) := by
  induction t with
  | zero => simp [traj]
  | succ t ih =>
    have step := progress_eq _ (traj_pos hx t)
    have shift : traj (t+1) x=T (traj t x) := by simp [traj_eq,iterate_succ_apply']
    rw [shift,Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_succ]; linarith

theorem corr_bounds {x : ℕ} (h : 0<x) : 0≤corr x ∧ corr x≤1/(x:ℝ) := by
  have hp : (0:ℝ)<x := by exact_mod_cast h
  unfold corr; split
  · constructor <;> positivity
  · constructor
    · apply log_nonneg; linarith [show (0:ℝ)≤1/(3*(x:ℝ)) by positivity]
    · have hlog := log_le_sub_one_of_pos (show (0:ℝ)<1+1/(3*(x:ℝ)) by positivity)
      have hd : 1/(3*(x:ℝ))≤1/(x:ℝ) := by gcongr; linarith
      linarith

theorem total_correction (x M : ℕ) (hx : 0<x) (hM : 0<M) (ht : steps x ≠ 0) :
    (∑ i ∈ range (steps x),corr (traj i x)) ≤ M+(steps x:ℝ)/M := by
  let small := (range (steps x)).filter (fun i => traj i x < M)
  have size : small.card≤M := by
    calc _ ≤ (range M).card := card_le_card_of_injOn (fun i => traj i x)
          (by intro i hi; exact mem_range.mpr (mem_filter.mp hi).2)
          ((distinct_before ht).mono (by intro i hi; exact (mem_filter.mp hi).1))
         _ = _ := card_range _
  calc
    _ ≤ ∑ i ∈ range (steps x), ((if traj i x<M then 1 else 0 : ℝ)+1/(M:ℝ)) := by
      apply sum_le_sum; intro i hi
      have pos := traj_pos hx i
      have h := (corr_bounds pos).2
      split_ifs with hs
      · have lb : (1:ℝ)≤traj i x := by exact_mod_cast pos
        have up : 1/(traj i x:ℝ)≤1 := (div_le_one (by positivity)).mpr lb
        linarith [show (0:ℝ)≤1/(M:ℝ) by positivity]
      · simp only [zero_add]; apply h.trans; gcongr; exact_mod_cast le_of_not_gt hs
    _ = (small.card:ℝ)+(steps x:ℝ)/M := by
      simp [small,Finset.sum_add_distrib,Finset.sum_boole,div_eq_mul_inv]
    _ ≤ _ := by gcongr

theorem halving_bound (x t : ℕ) : x≤2^t*traj t x := by
  induction t generalizing x with
  | zero => simp [traj]
  | succ t ih =>
    have step : x≤2*T x := by unfold T; split <;> omega
    rw [traj,pow_succ',Nat.mul_assoc]; exact step.trans (Nat.mul_le_mul_left 2 (ih _))

noncomputable def freq (k : ℕ) : ℝ :=
  let x := 3^k-1
  (∑ i ∈ range (steps x),bit (traj i x))/(steps x:ℝ)

noncomputable def err (k : ℕ) : ℝ :=
  let t := steps (3^k-1)
  if t=0 then 0 else (k:ℝ)/t*log 3-(log 2-freq k*log 6)

theorem discrepancy {k M : ℕ} (hk : 2≤k) (hM : 0<M) :
    |err k| ≤ (log 2+M)/(k:ℝ)+1/(M:ℝ) := by
  let x := 3^k-1
  have large : 9≤3^k := Nat.pow_le_pow_right (by decide : 0<3) hk
  have hx : 0<x := by dsimp [x]; omega
  have hlog2 : 0≤log 2 := log_nonneg (by norm_num)
  have rhs : 0≤(log 2+M)/(k:ℝ)+1/(M:ℝ) := by positivity
  by_cases ht : steps x=0
  · have zero : err k=0 := if_pos ht
    rwa [zero,abs_zero]
  have hit := (first_spec ht).1
  have kt : k ≤ steps x := by
    have h := halving_bound x (steps x)
    rw [hit,mul_one] at h
    have powLt : 2^k<3^k := Nat.pow_lt_pow_left (by decide) (by omega)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ((show 2^k≤x by dsimp [x]; omega).trans h)
  have xcast : (x:ℝ)=(3:ℝ)^k-1 := by dsimp [x]; rw [Nat.cast_sub (by omega),Nat.cast_pow]; norm_num
  have pos : (0:ℝ)<x := by exact_mod_cast hx
  have lx1 : log (x:ℝ) ≤ k*log 3 := by
    rw [←log_pow]; apply log_le_log pos; linarith
  have lx2 : k*log 3 ≤ log (x:ℝ)+log 2 := by
    rw [←log_pow,←log_mul (by positivity) (by norm_num)]
    apply log_le_log (by positivity); have : (1:ℝ)≤x := by exact_mod_cast hx
    linarith
  have tel := telescope (steps x) x hx
  rw [hit,Nat.cast_one,log_one,sub_zero] at tel
  have lo : 0≤∑ i ∈ range (steps x),corr (traj i x) :=
    sum_nonneg fun i _ => (corr_bounds (traj_pos hx i)).1
  have up := total_correction x M hx hM ht
  have tpos : (0:ℝ)<steps x := by exact_mod_cast Nat.pos_of_ne_zero ht
  have id : err k=((k:ℝ)*log 3-log (x:ℝ)-∑ i ∈ range (steps x),corr (traj i x))/(steps x:ℝ) := by
    change (if steps x=0 then _ else _)=_
    rw [if_neg ht]; unfold freq; change (k:ℝ)/steps x*log 3-(log 2-(_/(steps x:ℝ))*log 6)=_
    field_simp; linarith
  rw [id,abs_div,abs_of_pos tpos]
  calc
    _ ≤ (log 2+M+(steps x:ℝ)/M)/(steps x:ℝ) := by
      apply div_le_div_of_nonneg_right _ tpos.le
      rw [abs_le]; constructor <;> linarith [show (0:ℝ)≤(steps x:ℝ)/M by positivity]
    _ = (log 2+M)/(steps x:ℝ)+1/(M:ℝ) := by field_simp
    _ ≤ _ := by gcongr

theorem err_limit : Tendsto err atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (2/ε)
  have posM : 0<(M:ℝ) := (by positivity : 0≤2/ε).trans_lt hM
  have oneM : 1/(M:ℝ)<ε/2 := by rw [div_lt_iff₀ posM]; have := (div_lt_iff₀ hε).mp hM; linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(log 2+M)/ε)
  refine ⟨max 2 K,fun k hk => ?_⟩
  have hk2 := (le_max_left 2 K).trans hk
  have posK : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have kgt : 2*(log 2+M)/ε < (k:ℝ) := hK.trans_le (by exact_mod_cast (le_max_right 2 K).trans hk)
  have part : (log 2+M)/(k:ℝ)<ε/2 := by
    rw [div_lt_iff₀ posK]; have := (div_lt_iff₀ hε).mp kgt; linarith
  rw [Real.dist_eq,sub_zero]
  exact (discrepancy hk2 (by exact_mod_cast posM)).trans_lt (by linarith)

end MersennePaths

theorem OMA.solution : OMA.R_oeis_a181777_R1.H1 :=
  ⟨fun _ h => MersennePaths.time_split h, MersennePaths.err_limit⟩
