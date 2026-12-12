import OMAStatements.S_mo_203390

/-!
# Distinct points with centroid zero on a surrounding compact set

Credit: @ilpoli

Intersect the bounded open component with a real two-plane. A signed
distance function vanishes on the frontier of this planar section.
Sweep k rays from coincident to equally spaced. If there is no solution,
every sum of k radial zeros on these rays is nonzero. We transfer the
sums to a single continuous nonzero complex function of the sweep.

For this transfer, sample a continuous approximation to the inside indicator
on a fine radial mesh. Consecutive differences are signed crossing weights,
including on rays that enter and leave repeatedly. Each contiguous active
block has integer total weight. On products of blocks, separation from zero
puts all sums in an open half-plane. Thus averaging logarithms with product
weights and exponentiating is independent of branch and continuous.

At the coincident end this function winds once. At the equally spaced end
it repeats k times by permutation symmetry. Lifting its logarithm gives a
contradiction. Compactness passes the mesh result to actual zeros. Positive
radii and distinct directions ensure the points are distinct. Smoothness
of the original set is unnecessary.
-/

open Set Filter Topology
namespace RayTransfer

section
variable {k N : ℕ}

noncomputable def tick (u : Fin (N+1) → ℝ) (j : Fin N) : ℝ :=
  u j.castSucc - u j.succ

def Regular (u : Fin (N+1) → ℝ) (A : Set (Fin N)) : Prop :=
  u 0 = 1 ∧ u (Fin.last N) = 0 ∧
  ∀ j ∉ A, tick u j = 0 ∧ (u j.castSucc = 0 ∨ u j.castSucc = 1)

noncomputable def tag (A : Set (Fin N)) (j : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun t => t ∉ A ∧ t ≤ j

lemma tag_adj {A : Set (Fin (N+1))} {j : Fin N} (h : j.succ ∈ A) :
    tag A j.castSucc = tag A j.succ := by
  classical
  ext i
  simp only [tag, Finset.mem_filter, Finset.mem_univ, true_and]
  have vs : j.succ.val = j.val + 1 := rfl
  have vc : j.castSucc.val = j.val := rfl
  constructor
  · exact fun ⟨hi, ht⟩ => ⟨hi, by omega⟩
  · rintro ⟨hi, ht⟩
    have : i ≠ j.succ := fun e => hi (e.symm ▸ h)
    exact ⟨hi, by omega⟩

lemma tag_mid {A : Set (Fin N)} {j l : Fin N} (hj : j ∈ A)
    (e : tag A j = tag A l) (i : Fin N) (hji : j ≤ i) (hil : i ≤ l) : i ∈ A := by
  classical
  by_contra hi
  have hm : i ∈ tag A l := by simp [tag, hi, hil]
  rw [← e] at hm
  have h := (Finset.mem_filter.mp hm).2.2
  exact hi ((le_antisymm hji h) ▸ hj)

lemma tick_sum {u : Fin (N+1) → ℝ} {A : Set (Fin N)} (h : Regular u A) :
    (∑ j, tick u j) = 1 := by
  have e := Fin.sum_univ_succ u
  rw [Fin.sum_univ_castSucc, h.1, h.2.1] at e
  simp only [tick, Finset.sum_sub_distrib]
  linarith

lemma tag_mass {u : Fin (N+1) → ℝ} {A : Set (Fin N)} (h : Regular u A)
    (b : Finset (Fin N)) :
    ∃ z : ℤ, (∑ j, if tag A j = b then tick u j else 0) = (z : ℝ) := by
  classical
  cases N with
  | zero => exact ⟨0, by simp⟩
  | succ N =>
    let w (j : Fin (N+1)) : ℤ := if tag A j = b then 1 else 0
    let L (j : Fin (N+1)) : ℝ := w j * u j.castSucc
    let R (j : Fin (N+1)) : ℝ := w j * u j.succ
    have mid (j : Fin N) : ∃ z : ℤ, L j.succ - R j.castSucc = (z : ℝ) := by
      by_cases hj : j.succ ∈ A
      · exact ⟨0, by simp [L, R, w, tag_adj hj]⟩
      rcases (h.2.2 _ hj).2 with e | e
      · exact ⟨0, by change u j.castSucc.succ = _ at e; simp [L, R, e]⟩
      · exact ⟨w j.succ - w j.castSucc, by change u j.castSucc.succ = _ at e; simp [L, R, e]⟩
    choose z hz using mid
    refine ⟨w 0 + ∑ j, z j, ?_⟩
    have ee (j : Fin (N+1)) :
        (if tag A j = b then tick u j else 0) = L j - R j := by
      by_cases hj : tag A j = b <;> simp [L, R, w, hj, tick]
    simp_rw [ee]
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ L, Fin.sum_univ_castSucc R]
    push_cast
    simp_rw [← hz]
    rw [Finset.sum_sub_distrib, show L 0 = (w 0 : ℝ) by simp [L, h.1],
      show R (Fin.last N) = 0 by simp [R, h.2.1]]
    ring


abbrev Grid (k N : ℕ) := Fin k → Fin N
abbrev Rows (k N : ℕ) := Fin k → Set (Fin N)
abbrev Profile (k N : ℕ) := Fin k → Fin (N+1) → ℝ

def Live (A : Rows k N) (d : Grid k N) := ∀ i, d i ∈ A i

noncomputable def key (A : Rows k N) (d : Grid k N) := fun i => tag (A i) (d i)

noncomputable def mass (u : Profile k N) (d : Grid k N) := ∏ i, tick (u i) (d i)

lemma mass_zero {u : Profile k N} {A : Rows k N} (h : ∀ i, Regular (u i) (A i))
    {d : Grid k N} (hd : ¬ Live A d) : mass u d = 0 := by
  unfold Live at hd
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((h i).2.2 _ hi).1

lemma mass_total {u : Profile k N} {A : Rows k N} (h : ∀ i, Regular (u i) (A i)) :
    ∑ d, mass u d = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun i j => tick (u i) j)]
  simp [fun i => tick_sum (h i)]

lemma block_mass {u : Profile k N} {A : Rows k N} (h : ∀ i, Regular (u i) (A i))
    (b : Fin k → Finset (Fin N)) :
    ∃ z : ℤ, (∑ d : Grid k N with key A d = b, mass u d) = (z : ℝ) := by
  classical
  choose z hz using fun i => tag_mass (h i) (b i)
  refine ⟨∏ i, z i, ?_⟩
  rw [Int.cast_prod, Finset.sum_filter]
  simp_rw [← hz]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with he
  · exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun he i)).symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm


def Branch (A : Rows k N) (S L : Grid k N → ℂ) : Prop :=
  (∀ d, Live A d → Complex.exp (L d) = S d) ∧
  ∀ d e, Live A d → Live A e → key A d = key A e →
    |(L d - L e).im| < Real.pi

noncomputable def integrate (u : Profile k N) (L : Grid k N → ℂ) :=
  Complex.exp (∑ d, (mass u d : ℂ) * L d)

lemma same_strip {x y : ℂ} (e : Complex.exp x = Complex.exp y)
    (hx : |x.im| < Real.pi) (hy : |y.im| < Real.pi) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have he := congrArg Complex.im hn
  simp at he
  rcases lt_trichotomy n 0 with h | h | h
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hy).2, Real.pi_pos]
  · simpa [h] using hn
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [(abs_lt.mp hx).2, (abs_lt.mp hy).1, Real.pi_pos]

lemma independent {u : Profile k N} {A : Rows k N} {S L M : Grid k N → ℂ}
    (h : ∀ i, Regular (u i) (A i)) (hl : Branch A S L) (hm : Branch A S M) :
    integrate u L = integrate u M := by
  classical
  have hdiff (d e : Grid k N) (hd : Live A d) (he : Live A e)
      (hk : key A d = key A e) : L d - M d = L e - M e := by
    have H := same_strip (x := L d - L e) (y := M d - M e)
      (by rw [Complex.exp_sub, Complex.exp_sub, hl.1 d hd, hl.1 e he, hm.1 d hd, hm.1 e he])
      (hl.2 d e hd he hk) (hm.2 d e hd he hk)
    linear_combination H
  unfold integrate
  apply (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp
  rw [← Complex.exp_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_fiberwise Finset.univ (key A), Complex.exp_sum]
  apply Finset.prod_eq_one
  intro b _
  obtain ⟨z, hz⟩ := block_mass h b
  have hc : ∃ t : ℂ, Complex.exp t = 1 ∧
      ∀ d, key A d = b → Live A d → L d - M d = t := by
    by_cases ex : ∃ d, key A d = b ∧ Live A d
    · obtain ⟨e, he, hle⟩ := ex
      exact ⟨L e - M e, by rw [Complex.exp_sub, hl.1 e hle, ← hm.1 e hle,
        div_self (Complex.exp_ne_zero _)], fun d hd hld => hdiff d e hld hle (hd.trans he.symm)⟩
    · exact ⟨0, Complex.exp_zero, fun d hd hld => (ex ⟨d,hd,hld⟩).elim⟩
  obtain ⟨t, ht, hconst⟩ := hc
  suffices hh : (∑ d : Grid k N with key A d = b,
      ((mass u d : ℂ) * L d - (mass u d : ℂ) * M d)) = (z : ℂ) * t by
    rw [hh, Complex.exp_int_mul, ht, one_zpow]
  have hz' : (∑ d : Grid k N with key A d = b, (mass u d : ℂ)) = (z : ℂ) := by
    exact_mod_cast hz
  rw [← hz', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← mul_sub]
  by_cases live : Live A d
  · rw [hconst d (Finset.mem_filter.mp hd).2 live]
  · simp [mass_zero h live]


def Frame (A : Rows k N) (S G : Grid k N → ℂ) : Prop :=
  (∀ d, Live A d → 0 < (G d * S d).re) ∧
  ∀ d e, Live A d → Live A e → key A d = key A e → G d = G e

noncomputable def localLog (S G : Grid k N → ℂ) (d : Grid k N) :=
  Complex.log (G d * S d) - Complex.log (G d)

lemma frame_branch {A : Rows k N} {S G : Grid k N → ℂ}
    (hg : Frame A S G) : Branch A S (localLog S G) := by
  constructor
  · intro d hd
    have hne : G d * S d ≠ 0 := by
      intro h
      simpa [h] using hg.1 d hd
    have hn : G d ≠ 0 := fun h => hne (by rw [h, zero_mul])
    rw [localLog, Complex.exp_sub, Complex.exp_log hne, Complex.exp_log hn,
        mul_div_cancel_left₀ _ hn]
  · intro d e hd he hk
    have bnd (x) (hx : Live A x) :
        |(Complex.log (G x * S x)).im| < Real.pi / 2 :=
      by rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (hg.1 x hx))
    have h1 := abs_lt.mp (bnd d hd)
    have h2 := abs_lt.mp (bnd e he)
    unfold localLog
    rw [hg.2 d e hd he hk] at h1 ⊢
    simp only [Complex.sub_im]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma key_mono {A B : Rows k N} (sub : ∀ i, A i ⊆ B i)
    {d e : Grid k N} (he : key A d = key A e) : key B d = key B e := by
  classical
  funext i
  have hh : tag (A i) (d i) = tag (A i) (e i) := congrFun he i
  ext j
  have hi := Finset.ext_iff.mp hh j
  change j ∈ tag (B i) (d i) ↔ j ∈ tag (B i) (e i)
  by_cases h : j ∈ B i
  · simp [tag,h]
  · have hj : j ∉ A i := fun e => h (sub i e)
    simpa [tag, h, hj] using hi


lemma continuous_transfer {X : Type} [TopologicalSpace X]
    (A : X → Rows k N) (u : X → Profile k N) (S G : X → Grid k N → ℂ)
    (hu : ∀ p i, Regular (u p i) (A p i))
    (cu : ∀ i j, Continuous fun p => u p i j)
    (cs : ∀ d, Continuous fun p => S p d)
    (ha : ∀ p, ∀ᶠ q in 𝓝 p, ∀ i, A q i ⊆ A p i)
    (hg : ∀ p, Frame (A p) (S p) (G p)) :
    Continuous (fun p => integrate (u p) (localLog (S p) (G p))) := by
  classical
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hsub {q : X} (h : ∀ i, A q i ⊆ A p i) (d : Grid k N) (hd : Live (A q) d) :
      Live (A p) d := fun i => h i (hd i)
  have he : ∀ᶠ q in 𝓝 p, Frame (A q) (S q) (G p) := by
    have hh : ∀ᶠ q in 𝓝 p, ∀ d, Live (A p) d → 0 < (G p d * S q d).re := by
      rw [eventually_all]
      intro d
      by_cases hd : Live (A p) d
      · have hc : Continuous fun q => (G p d * S q d).re := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hg p |>.1 d hd))] with q hq
        exact fun _ => hq
      · exact Eventually.of_forall fun _ h => (hd h).elim
    filter_upwards [hh, ha p] with q hq hs
    exact ⟨fun d hd => hq d (hsub hs d hd),
      fun d e hd he hk => (hg p).2 d e (hsub hs d hd) (hsub hs e he) (key_mono hs hk)⟩
  have hc : ContinuousAt (fun q => integrate (u q) (localLog (S q) (G p))) p := by
    unfold integrate
    apply ContinuousAt.cexp
    refine tendsto_finsetSum (f := fun d q => (mass (u q) d : ℂ) * localLog (S q) (G p) d) _ ?_
    intro d _
    change ContinuousAt (fun q => (mass (u q) d : ℂ) * localLog (S q) (G p) d) p
    by_cases hd : Live (A p) d
    · have hL : ContinuousAt (fun q => Complex.log (G p d * S q d)) p :=
        (continuousAt_const.mul (cs d).continuousAt).clog (Or.inl ((hg p).1 d hd))
      unfold localLog
      apply ContinuousAt.mul _ (hL.sub continuousAt_const)
      unfold mass tick
      fun_prop
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [ha p] with q hq
      simp [mass_zero (hu q) (fun hd' => hd (hsub hq d hd'))]
  apply hc.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact independent (hu q) (frame_branch (hg q)) (frame_branch hq)

lemma permute {A B : Rows k N} {u v : Profile k N} {S T L M : Grid k N → ℂ}
    (hu : ∀ i, Regular (u i) (A i)) (hl : Branch A S L) (hm : Branch B T M)
    (e : Equiv.Perm (Fin k)) (hA : ∀ i, B i = A (e i))
    (hU : ∀ i, v i = u (e i)) (hS : ∀ d, T (d ∘ e) = S d) :
    integrate u L = integrate v M := by
  let f : Equiv.Perm (Grid k N) :=
    ⟨fun d => d ∘ e, fun d => d ∘ e.symm, by intro d; ext; simp, by intro d; ext; simp⟩
  have hh (d : Grid k N) (hd : Live A d) : Live B (f d) := by
    intro i
    rw [hA]
    exact hd (e i)
  have hc : Branch A S (fun d => M (f d)) := by
    refine ⟨fun d hd => (hm.1 _ (hh d hd)).trans (hS d), ?_⟩
    intro d t hd ht hdt
    apply hm.2 _ _ (hh d hd) (hh t ht)
    funext i
    change tag (B i) (d (e i)) = tag (B i) (t (e i))
    rw [hA]
    exact congrFun hdt (e i)
  rw [independent hu hl hc]
  unfold integrate
  congr 1
  refine Fintype.sum_equiv f _ _ ?_
  intro d
  have hd : mass v (f d) = mass u d := by
    refine Fintype.prod_equiv e _ _ ?_
    intro i
    rw [hU]
    rfl
  rw [hd]
end

section
noncomputable def tau : ℂ := 2 * Real.pi * Complex.I

lemma tau_ne : tau ≠ 0 := by
  unfold tau
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

lemma exp_const {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (F : X → ℂ) (hF : Continuous F) (e : ∀ x, Complex.exp (F x) = 1) (x y : X) :
    F x = F y := by
  have hc : IsLocallyConstant F := by
    refine ((IsLocallyConstant.tfae F).out 0 1).mpr ?_
    intro z
    have H : Continuous fun w => |(F w - F z).im| := by fun_prop
    have h : |(F z - F z).im| < Real.pi := by simpa using Real.pi_pos
    filter_upwards [H.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact sub_eq_zero.mp (same_strip (x := F w - F z) (y := 0)
      (by rw [Complex.exp_sub, e, e, div_one, Complex.exp_zero]) hw
      (by simpa using Real.pi_pos))
  exact hc.apply_eq_of_preconnectedSpace x y

lemma winding {k : ℕ} (hk : 1 < k)
    (F : ℝ × ℝ → ℂ) (cF : Continuous F) (ne : ∀ p, F p ≠ 0)
    (per : ∀ x y, F (x+1,y) = F (x,y))
    (H : ℝ → ℂ) (cH : Continuous H) (h0 : ∀ x, Complex.exp (H x) = F (x,0))
    (hH : H 1 = H 0 + tau)
    (h1 : ∀ x, F (x+1/k,1) = F (x,1)) : False := by
  obtain ⟨L, ⟨_, hl⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨F, cF⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (0,0)) (h0 0) ne
  have e (p) : Complex.exp (L p) = F p := congrFun hl p
  have a := exp_const (fun x : ℝ => L (x,0) - H x) (by fun_prop)
    (fun x => by rw [Complex.exp_sub, e, h0, div_self (ne _)]) 1 0
  have b := exp_const (fun y : ℝ => L (1,y) - L (0,y)) (by fun_prop)
    (fun y => by rw [Complex.exp_sub, e, e, ← zero_add (1:ℝ), per, div_self (ne _)]) 1 0
  have step (x : ℝ) : Complex.exp (L (x+1/k,1) - L (x,1)) = 1 := by
    rw [Complex.exp_sub, e, e, h1, div_self (ne _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (step 0)
  change _ = (n:ℂ)*tau at hn
  have aux (i : ℕ) : L ((i : ℝ)/k,1) - L (0,1) = (i:ℂ)*((n:ℂ)*tau) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have c := exp_const (fun x : ℝ => L (x+1/k,1) - L (x,1)) (by fun_prop) step (i/k) 0
      rw [hn] at c
      push_cast
      rw [add_div]
      linear_combination c + ih
  have d := aux k
  rw [div_self (by positivity : (k : ℝ) ≠ 0)] at d
  have eq : ((k:ℂ)*n)*tau = 1*tau := by linear_combination a + b - d + hH
  have he : (k : ℤ) * n = 1 := by exact_mod_cast mul_right_cancel₀ tau_ne eq
  have hk' : 1 < (k : ℤ) := by exact_mod_cast hk
  rcases le_or_gt n 0 with h | h
  · nlinarith
  · have : 1 ≤ n := by omega
    nlinarith


noncomputable def turn (x : ℝ) := Complex.exp (x * tau)

lemma turn_period (x : ℝ) : turn (x+1) = turn x := by
  unfold turn
  rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
  exact Complex.exp_periodic _

lemma turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  simp [turn, tau, Complex.norm_exp]

lemma turn_inj {x y : ℝ} (h : turn x = turn y) (hd : |x - y| < 1) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have he : ((x:ℂ)-y)*tau = n*tau := by rw [sub_mul, sub_eq_iff_eq_add', hn]; rfl
  have he' : x-y = n := by exact_mod_cast mul_right_cancel₀ tau_ne he
  rw [he'] at hd
  have : |n| < 1 := by exact_mod_cast hd
  have : n = 0 := by rw [abs_lt] at this; omega
  simpa [this, sub_eq_zero] using he'

noncomputable def direction {k : ℕ} (p : ℝ × ℝ) (i : Fin k) :=
  turn (p.1 + (max 0 (min 1 p.2)) * (i.val / (k:ℝ)))

lemma dir_cont {k : ℕ} (i : Fin k) : Continuous fun p => direction p i := by
  unfold direction turn
  fun_prop

lemma dir_norm {k : ℕ} (p : ℝ × ℝ) (i : Fin k) : ‖direction p i‖ = 1 :=
  turn_norm _

lemma dir_period {k : ℕ} (x y : ℝ) (i : Fin k) :
    direction (x+1,y) i = direction (x,y) i := by
  unfold direction
  dsimp
  rw [add_right_comm, turn_period]

lemma dir_step {k : ℕ} [NeZero k] (x : ℝ) (i : Fin k) :
    direction (x+1/k,1) i = direction (x,1) (Equiv.addRight (1 : Fin k) i) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    simp only [direction, min_self, max_eq_right (zero_le_one), one_mul, Equiv.coe_addRight]
    rw [add_assoc, ← add_div, add_comm (1:ℝ)]
    by_cases h : i.val + 1 < k+1
    · rw [show (i+1).val = i.val + 1 by rw [Fin.val_add_one]; split <;> simp_all [Fin.ext_iff]]
      push_cast
      rfl
    · have hh : i.val + 1 = k+1 := by omega
      rw [← Nat.cast_add_one, hh, div_self (by positivity : ((k+1:ℕ) : ℝ) ≠ 0), turn_period]
      rw [show (i+1).val = 0 by rw [Fin.val_add_one]; split <;> simp_all [Fin.ext_iff]]
      simp
  
lemma dir_inj {k : ℕ} (p : ℝ × ℝ) (hp : 0 < p.2) : Function.Injective (direction (k := k) p) := by
  intro i j h
  let t := max 0 (min 1 p.2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from Nat.zero_lt_of_lt i.isLt)
  have hb (l : Fin k) : t*(l.val/(k:ℝ)) ∈ Ico (0:ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hh : (l.val:ℝ)/k < 1 := (div_lt_one hk).mpr (by exact_mod_cast l.isLt)
    exact (mul_le_of_le_one_left (by positivity) ht').trans_lt hh
  have e := turn_inj h (by
    change |p.1 + t*(i.val/(k:ℝ)) - (p.1 + t*(j.val/(k:ℝ)))| < 1
    rw [abs_lt]
    constructor <;> linarith [(hb i).1, (hb i).2, (hb j).1, (hb j).2])
  exact Fin.ext (by exact_mod_cast (div_left_inj' hk.ne').mp (mul_left_cancel₀ ht.ne' (add_left_cancel e)))


variable {k N : ℕ}

noncomputable def raySum (r : Fin N → ℝ) (v : Fin k → ℂ) (d : Grid k N) :=
  ∑ i, (r (d i) : ℂ) * v i

set_option maxHeartbeats 600000 in
lemma no_frames (hk : 1 < k) (r : Fin N → ℝ) (hr : ∀ j, 0 < r j)
    (a : ℂ → Set (Fin N)) (w : ℂ → Fin (N+1) → ℝ)
    (hw : ∀ z, ‖z‖ = 1 → Regular (w z) (a z))
    (cw : ∀ j, Continuous fun z => w z j)
    (ca : ∀ z, ∀ᶠ z' in 𝓝 z, a z' ⊆ a z)
    (ex : ∀ p : ℝ × ℝ, ∃ G, Frame (k := k) (a ∘ direction p) (raySum r (direction p)) G) :
    False := by
  classical
  have : NeZero k := ⟨by omega⟩
  let A (p : ℝ × ℝ) : Rows k N := a ∘ direction p
  let u (p : ℝ × ℝ) : Profile k N := w ∘ direction p
  let S (p : ℝ × ℝ) : Grid k N → ℂ := raySum r (direction p)
  choose G hg using ex
  have hu (p) (i : Fin k) : Regular (u p i) (A p i) := hw _ (dir_norm p i)
  have cu (i : Fin k) (j) : Continuous fun p => u p i j := (cw j).comp (dir_cont i)
  have cs (d) : Continuous fun p => S p d := by
    unfold S raySum
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (dir_cont i)
  have ca' (p) : ∀ᶠ q in 𝓝 p, ∀ i, A q i ⊆ A p i := by
    rw [eventually_all]
    exact fun i => (dir_cont i).continuousAt.eventually (ca _)
  let L (p) := localLog (S p) (G p)
  have hl (p) : Branch (A p) (S p) (L p) := frame_branch (hg p)
  let F (p) := integrate (u p) (L p)
  have cf : Continuous F := continuous_transfer A u S G hu cu cs ca' hg
  have cd (d : Grid k N) : 0 < ∑ i, r (d i) :=
    Finset.sum_pos (fun i _ => hr _) Finset.univ_nonempty
  let J (x : ℝ) (d : Grid k N) := (Real.log (∑ i, r (d i)) : ℂ) + x * tau
  have hj (x) : Branch (A (x,0)) (S (x,0)) (J x) := by
    constructor
    · intro d _
      unfold J S raySum
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (cd d), Complex.ofReal_sum,
        Finset.sum_mul]
      simp [direction, turn]
    · intro d e _ _ _
      simpa [J] using Real.pi_pos
  let H (x : ℝ) := ∑ d, (mass (u (x,0)) d : ℂ) * J x d
  refine winding hk F cf (fun _ => Complex.exp_ne_zero _) ?_ H ?_ ?_ ?_ ?_
  · intro x y
    have e : direction (k:=k) (x+1,y) = direction (x,y) := funext (dir_period x y)
    have h : Branch (A (x,y)) (S (x,y)) (L (x+1,y)) := by
      have hh := hl (x+1,y)
      unfold A S at hh
      rw [e] at hh
      exact hh
    unfold F
    rw [show u (x+1,y) = u (x,y) by unfold u; rw [e]]
    exact independent (hu _) h (hl _)
  · have c (i : Fin k) (j) : Continuous fun x => u (x,0) i j :=
      (cu i j).comp (continuous_id.prodMk continuous_const)
    unfold H mass tick J
    fun_prop
  · intro x
    exact independent (hu _) (hj x) (hl _)
  · have he : u (1,0) = u (0,0) := by
      have e : direction (k:=k) (1,0) = direction (0,0) := by
        simpa using funext (dir_period (k:=k) 0 0)
      unfold u
      rw [e]
    have htotal : (∑ d, (mass (u (0,0)) d : ℂ)) = 1 := by exact_mod_cast mass_total (hu (0,0))
    unfold H J
    simp only [he, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul, add_zero,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htotal]
  · intro x
    symm
    refine permute (hu (x,1)) (hl _) (hl (x+1/k,1)) (Equiv.addRight 1)
      (fun i => congrArg a (dir_step x i)) (fun i => congrArg w (dir_step x i)) ?_
    intro d
    unfold S raySum
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => by rw [dir_step]; rfl
end

section
variable {k N : ℕ}

noncomputable def addRays (v : Fin k → ℂ) : (Fin k → ℝ) →ₗ[ℝ] ℂ where
  toFun t := ∑ i, t i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma split_half (C : Set ℂ) (hc : Convex ℝ C) (hcomp : IsCompact C) (h0 : 0 ∉ C) :
    ∃ g : ℂ, ∀ z ∈ C, 0 < (g*z).re := by
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed hc hcomp.isClosed h0
  rw [map_zero] at hu
  refine ⟨(f 1 : ℂ) - (f Complex.I : ℂ) * Complex.I, fun z hz => ?_⟩
  have he : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  have h := hu.trans (hf z hz)
  rw [← he] at h
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  simp
  linarith

lemma build_frame (v : Fin k → ℂ) (r : Fin N → ℝ) (hr : Monotone r)
    (A : Rows k N)
    (hn : ∀ t : Fin k → ℝ, (∀ i, ∃ j l : Fin N, j ≤ l ∧ j ∈ A i ∧
        tag (A i) j = tag (A i) l ∧ t i ∈ Icc (r j) (r l)) → addRays v t ≠ 0) :
    ∃ G, Frame A (raySum r v) G := by
  classical
  have ex (b : Fin k → Finset (Fin N)) :
      ∃ g : ℂ, ∀ d, Live A d → key A d = b → 0 < (g * raySum r v d).re := by
    let B := Finset.univ.filter fun d => Live A d ∧ key A d = b
    by_cases h : B.Nonempty
    · choose x hx hx' using fun i : Fin k => B.exists_min_image (fun d => d i) h
      choose y hy hy' using fun i : Fin k => B.exists_max_image (fun d => d i) h
      let lo := fun i => r (x i i)
      let hi := fun i => r (y i i)
      have hc : Convex ℝ (addRays v '' Icc lo hi) :=
        (convex_Icc lo hi).linear_image _
      have hcomp : IsCompact (addRays v '' Icc lo hi) :=
        isCompact_Icc.image (addRays v).continuous_of_finiteDimensional
      have h0 : 0 ∉ addRays v '' Icc lo hi := by
        rintro ⟨t, ht, he⟩
        refine hn t ?_ he
        intro i
        have h1 := (Finset.mem_filter.mp (hx i)).2
        have h2 := (Finset.mem_filter.mp (hy i)).2
        exact ⟨x i i, y i i, hx' i _ (hy i), h1.1 i,
          congrFun (h1.2.trans h2.2.symm) i, ht.1 i, ht.2 i⟩
      obtain ⟨g, hg⟩ := split_half _ hc hcomp h0
      refine ⟨g, fun d hd hb => hg _ ?_⟩
      have hd' : d ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hb⟩
      exact ⟨fun i => r (d i), ⟨fun i => hr (hx' i d hd'), fun i => hr (hy' i d hd')⟩,
        by simp [addRays, raySum, Complex.real_smul]⟩
    · exact ⟨0, fun d hd hb => (h ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hb⟩⟩).elim⟩
  choose g hg using ex
  exact ⟨fun d => g (key A d), fun d hd => hg _ d hd rfl, fun _ _ _ _ e => congrArg g e⟩
end

section
variable {k N : ℕ}

noncomputable def rad (δ : ℝ) (i : ℕ) := (i:ℝ) * δ

noncomputable def maxrad (δ : ℝ) (j : Fin N) := rad δ (j.val+1)

noncomputable def active (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) : Set (Fin N) :=
  {j | |f (maxrad δ j • z)| ≤ 3*δ}

noncomputable def profile (f : ℂ → ℝ) (δ : ℝ) (z : ℂ) (i : Fin (N+1)) :=
  min 1 (max 0 (-f (rad δ i.val • z) / δ))

lemma rad_mono {δ : ℝ} (hd : 0 < δ) : Monotone (rad δ) := by
  intro i j h
  unfold rad
  gcongr

lemma maxrad_mono {δ : ℝ} (hd : 0 < δ) : Monotone (maxrad (N:=N) δ) :=
  fun _ _ h => rad_mono hd (Nat.succ_le_succ h)

lemma rad_step (δ : ℝ) (i : ℕ) : rad δ (i+1) = rad δ i + δ := by
  simp [rad, add_mul]

lemma active_evt (f : ℂ → ℝ) (cf : Continuous f) (δ : ℝ) (z : ℂ) :
    ∀ᶠ z' in 𝓝 z, active (N:=N) f δ z' ⊆ active f δ z := by
  suffices hh : ∀ᶠ z' in 𝓝 z, ∀ j : Fin N, j ∈ active f δ z' → j ∈ active f δ z from
    hh.mono fun _ h _ => h _
  rw [eventually_all]
  intro j
  by_cases hj : j ∈ active f δ z
  · exact Eventually.of_forall fun _ _ => hj
  have hc : Continuous fun w : ℂ => |f (maxrad δ j • w)| := by fun_prop
  have hlt : 3*δ < |f (maxrad δ j • z)| := lt_of_not_ge hj
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with w hw
  exact fun h => (not_lt_of_ge h hw).elim

lemma radial_lip {f : ℂ → ℝ} (hf : ∀ z w, |f z - f w| ≤ 2*dist z w)
    {z : ℂ} (hz : ‖z‖ = 1) {s t : ℝ} (h : s ≤ t) :
    |f (t • z) - f (s • z)| ≤ 2*(t-s) := by
  simpa only [dist_eq_norm, ← sub_smul, norm_smul, hz, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h)] using hf (t • z) (s • z)

lemma regular_profile {f : ℂ → ℝ} (hf : ∀ z w, |f z - f w| ≤ 2*dist z w)
    {δ : ℝ} (hd : 0 < δ) (h0 : f 0 ≤ -δ)
    (z : ℂ) (hz : ‖z‖ = 1) (hend : 0 ≤ f (rad δ N • z)) :
    Regular (profile (N:=N) f δ z) (active f δ z) := by
  have lo (i : Fin (N+1)) (h : f (rad δ i.val • z) ≤ -δ) :
      profile f δ z i = 1 := by
    exact min_eq_left (le_max_of_le_right ((le_div_iff₀ hd).mpr (by linarith)))
  have hi (i : Fin (N+1)) (h : 0 ≤ f (rad δ i.val • z)) :
      profile f δ z i = 0 := by
    unfold profile
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hd.le), min_eq_right zero_le_one]
  refine ⟨lo _ (by simpa [rad] using h0), hi _ hend, ?_⟩
  intro j hj
  have h : 3*δ < |f (rad δ (j.val+1) • z)| := lt_of_not_ge hj
  have hh := radial_lip hf hz (rad_mono hd (Nat.le_succ j.val))
  rw [abs_le, rad_step] at hh
  rw [lt_abs, rad_step] at h
  rcases h with h | h
  · have a := hi j.castSucc (by simp only [Fin.val_castSucc]; linarith)
    have b := hi j.succ (by simp only [Fin.val_succ, rad_step]; linarith)
    exact ⟨by rw [tick, a, b, sub_self], Or.inl a⟩
  · have a := lo j.castSucc (by simp only [Fin.val_castSucc]; linarith)
    have b := lo j.succ (by simp only [Fin.val_succ, rad_step]; linarith)
    exact ⟨by rw [tick, a, b, sub_self], Or.inr a⟩

lemma near_band {f : ℂ → ℝ} (hf : ∀ z w, |f z - f w| ≤ 2*dist z w)
    {δ : ℝ} (hd : 0 < δ) {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ}
    {j l : Fin N} (hjl : j ≤ l) (hj : j ∈ active f δ z)
    (ht : tag (active f δ z) j = tag (active f δ z) l)
    (hs : s ∈ Icc (maxrad δ j) (maxrad δ l)) :
    s ∈ Icc 0 (rad δ N) ∧ |f (s • z)| ≤ 5*δ := by
  refine ⟨⟨le_trans (by unfold maxrad rad; positivity) hs.1,
    hs.2.trans (rad_mono hd l.isLt)⟩, ?_⟩
  let T := Finset.univ.filter fun i : Fin N => j ≤ i ∧ s ≤ maxrad δ i
  have hl : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjl,hs.2⟩
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image id ⟨l,hl⟩
  obtain ⟨hji, hsi⟩ := (Finset.mem_filter.mp hi).2
  have hh : |f (maxrad δ i • z)| ≤ 3*δ := tag_mid hj ht i hji (hmin l hl)
  have he : maxrad δ i ≤ s + δ := by
    rcases hji.eq_or_lt with rfl | h
    · linarith [hs.1]
    let t : Fin N := ⟨i.val - 1, by omega⟩
    have ht' : t.val + 1 = i.val := by unfold t; simp; omega
    have htj : j ≤ t := Fin.le_def.mpr (by omega)
    have hlt : maxrad δ t < s := by
      by_contra! hne
      have hh' : i ≤ t := hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,htj,hne⟩)
      omega
    unfold maxrad at hlt ⊢
    rw [ht'] at hlt
    rw [rad_step]
    linarith
  have hb := radial_lip hf hz hsi
  rw [abs_le] at hh hb ⊢
  constructor <;> linarith


lemma reduce_angles (p : ℝ × ℝ) :
    ∃ q ∈ Icc (0 : ℝ × ℝ) 1, direction (k:=k) q = direction p := by
  let t := max 0 (min 1 p.2)
  have ht : 0 ≤ t := le_max_left _ _
  have ht' : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine ⟨(Int.fract p.1, t), ⟨⟨Int.fract_nonneg _, ht⟩,
    ⟨(Int.fract_lt_one _).le, ht'⟩⟩, ?_⟩
  funext i
  simp only [direction, min_eq_right ht', max_eq_right ht]
  have h (x : ℝ) : turn (Int.fract p.1 + x) = turn (p.1 + x) := by
    conv => rhs; rw [← Int.floor_add_fract p.1, add_assoc]
    simp only [turn, Complex.ofReal_add, Complex.ofReal_intCast]
    conv => rhs; rw [add_mul, Complex.exp_add, show Complex.exp ((⌊p.1⌋:ℂ) * tau) = 1 from Complex.exp_int_mul_two_pi_mul_I _, one_mul]
  exact h _

lemma approximate (hk : 1 < k) {f : ℂ → ℝ} (cf : Continuous f)
    (hf : ∀ z w, |f z - f w| ≤ 2*dist z w) (h0 : f 0 < 0)
    {B : ℝ} (hb : 0 < B) (hend : ∀ z : ℂ, ‖z‖ = B → 0 ≤ f z)
    (ε : ℝ) (he : 0 < ε) :
    ∃ p ∈ Icc (0 : ℝ × ℝ) 1, ∃ t ∈ Icc (0 : Fin k → ℝ) (fun _ => B),
      addRays (direction p) t = 0 ∧ ∀ i, |f (t i • direction p i)| ≤ ε := by
  classical
  let η := min (-f 0) (ε/5)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (B/η)
  have hp : (0:ℝ) < N := lt_trans (by positivity) hN
  let δ := B / N
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ < η := (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hη).mp hN])
  have hδ0 : f 0 ≤ -δ := by linarith [hδ.trans_le (min_le_left _ _)]
  have hδε : 5 * δ ≤ ε := by linarith [hδ.trans_le (min_le_right _ _)]
  have hrad : rad δ N = B := mul_div_cancel₀ _ hp.ne'
  by_contra hn
  apply no_frames hk (maxrad (N:=N) δ) (fun j => by unfold maxrad rad; positivity)
    (active f δ) (profile f δ)
  · intro z hz
    refine regular_profile hf hd hδ0 z hz (hend _ ?_)
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs, hrad, abs_of_pos hb]
  · intro j
    unfold profile
    fun_prop
  · exact active_evt f cf δ
  · intro p
    apply build_frame _ _ (maxrad_mono hd)
    intro t ht ht0
    have H (i) : t i ∈ Icc (0:ℝ) B ∧ |f (t i • direction p i)| ≤ ε := by
      obtain ⟨j,l,hjl,hj,heq,hs⟩ := ht i
      obtain ⟨hr, hh⟩ := near_band hf hd (dir_norm p i) hjl hj heq hs
      rw [hrad] at hr
      exact ⟨hr, hh.trans hδε⟩
    obtain ⟨q,hq,hqp⟩ := reduce_angles (k:=k) p
    apply hn
    refine ⟨q, hq, t, ⟨fun i => (H i).1.1, fun i => (H i).1.2⟩, ?_⟩
    rw [hqp]
    exact ⟨ht0, fun i => (H i).2⟩


set_option maxHeartbeats 600000 in
lemma exact_rays (hk : 1 < k) {f : ℂ → ℝ} (cf : Continuous f)
    (hf : ∀ z w, |f z - f w| ≤ 2*dist z w) (h0 : f 0 < 0)
    {B : ℝ} (hb : 0 < B) (hend : ∀ z : ℂ, ‖z‖ = B → 0 ≤ f z) :
    ∃ p : ℝ × ℝ, ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧
      addRays (direction p) t = 0 ∧ ∀ i, f (t i • direction p i) = 0 := by
  let X := Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : Fin k → ℝ) (fun _ => B)
  let Y := X ∩ {v | addRays (direction v.1) v.2 = 0}
  let D := fun v : (ℝ × ℝ) × (Fin k → ℝ) =>
    ∑ i, |f (v.2 i • direction v.1 i)|
  have cv (i : Fin k) : Continuous fun v : (ℝ × ℝ) × (Fin k → ℝ) => direction v.1 i :=
    (dir_cont i).comp continuous_fst
  have cy : IsCompact Y := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq ?_ continuous_const)
    change Continuous (fun v : (ℝ × ℝ) × (Fin k → ℝ) => ∑ i, v.2 i • direction v.1 i)
    fun_prop
  have hy : Y.Nonempty := by
    obtain ⟨p,hp,t,ht,h,_⟩ := approximate hk cf hf h0 hb hend 1 one_pos
    exact ⟨(p,t), ⟨hp,ht⟩,h⟩
  have cd : Continuous D := by unfold D; fun_prop
  obtain ⟨⟨p,t⟩, hpt, hmin⟩ := cy.exists_isMinOn hy cd.continuousOn
  have hd : D (p,t) = 0 := by
    have hnn : 0 ≤ D (p,t) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_contra he
    have hpos := lt_of_le_of_ne hnn (Ne.symm he)
    have kk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    obtain ⟨q,hq,s,hs,h,e⟩ := approximate hk cf hf h0 hb hend (D (p,t)/(2*k)) (by positivity)
    have he' : D (p,t) ≤ ∑ _i : Fin k, D (p,t)/(2*k) :=
      (hmin (show (q,s) ∈ Y from ⟨⟨hq,hs⟩, h⟩)).trans
        (Finset.sum_le_sum fun i _ => e i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he'
    field_simp at he'
    linarith
  refine ⟨p,t,hpt.1.2.1,hpt.2, fun i => abs_eq_zero.mp ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hd i
    (Finset.mem_univ _)


lemma planar (hk : 1 < k) {f : ℂ → ℝ} (cf : Continuous f)
    (hf : ∀ z w, |f z - f w| ≤ 2*dist z w) (h0 : f 0 < 0)
    {B : ℝ} (hb : 0 < B) (hend : ∀ z : ℂ, ‖z‖ = B → 0 ≤ f z) :
    ∃ z : Fin k → ℂ, Function.Injective z ∧ (∀ i, f (z i) = 0) ∧ ∑ i, z i = 0 := by
  obtain ⟨p,t,ht,hz,he⟩ := exact_rays hk cf hf h0 hb hend
  have hp (i) : 0 < t i := by
    refine lt_of_le_of_ne (ht i) ?_
    intro h
    have := he i
    rw [← h, zero_smul] at this
    exact h0.ne this
  have hdir (i : Fin k) : direction p i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [dir_norm]; norm_num)
  have hy : 0 < p.2 := by
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    by_contra! h
    have hdir' (i : Fin k) : direction p i = turn p.1 := by
      simp [direction, max_eq_left ((min_le_right (1:ℝ) p.2).trans h)]
    have ht' : 0 < ∑ i, t i := Finset.sum_pos (fun _ _ => hp _) Finset.univ_nonempty
    change ∑ i, t i • direction p i = 0 at hz
    simp_rw [hdir'] at hz
    rw [← Finset.sum_smul] at hz
    exact (smul_ne_zero ht'.ne' (Complex.exp_ne_zero _)) hz
  refine ⟨fun i => t i • direction p i, ?_, he, hz⟩
  intro i j h
  have eq := congrArg norm h
  simp only [norm_smul, dir_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (ht _)] at eq
  change t i • direction p i = t j • direction p j at h
  rw [eq] at h
  exact dir_inj p hy (smul_right_injective ℂ (hp j).ne' h)
end

open Metric

section
lemma inclusion (n : ℕ) (hn : 2 ≤ n) :
    ∃ e : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin n), Function.Injective e := by
  let e : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := {
    toFun := fun z => WithLp.toLp 2 (fun i => if i.val = 0 then z.re else z.im)
    map_add' := by
      intro x y
      ext i
      by_cases h : i.val = 0 <;> simp [h]
    map_smul' := by
      intro a z
      ext i
      by_cases h : i.val = 0 <;> simp [h] }
  refine ⟨e, fun x y h => Complex.ext ?_ ?_⟩
  · simpa [e] using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨0, by omega⟩) h
  · simpa [e] using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨1, by omega⟩) h

lemma boundary_centroid (U : Set ℂ) (ho : IsOpen U) (hz : 0 ∈ U)
    (hb : Bornology.IsBounded U) (k : ℕ) (hk : 1 < k) :
    ∃ z : Fin k → ℂ, Function.Injective z ∧ (∀ i, z i ∈ frontier U) ∧ ∑ i, z i = 0 := by
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  have hc : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 hz)
  have he (z : ℂ) (h : ‖z‖ = C+1) : z ∉ U := fun h' => by linarith [hC z h']
  have hu : Uᶜ.Nonempty :=
    ⟨((C+1:ℝ):ℂ), he _ (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)])⟩
  let f := fun z => infDist z U - infDist z Uᶜ
  have cf : Continuous f := (continuous_infDist_pt _).sub (continuous_infDist_pt _)
  have hf (z w : ℂ) : |f z - f w| ≤ 2*dist z w := by
    have H (s : Set ℂ) : |infDist z s - infDist w s| ≤ dist z w := by
      simpa [Real.dist_eq] using (lipschitz_infDist_pt s).dist_le_mul z w
    unfold f
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (H U)).1, (abs_le.mp (H U)).2,
      (abs_le.mp (H Uᶜ)).1, (abs_le.mp (H Uᶜ)).2]
  have hin (z) (h : z ∈ U) : f z < 0 := by
    unfold f
    rw [infDist_zero_of_mem h, zero_sub, neg_lt_zero]
    exact (ho.isClosed_compl.notMem_iff_infDist_pos hu).mp (by simpa using h)
  have hout (z) (h : ‖z‖ = C+1) : 0 ≤ f z := by
    unfold f
    rw [infDist_zero_of_mem (show z ∈ Uᶜ from he z h), sub_zero]
    exact infDist_nonneg
  obtain ⟨z,inj,hf0,hs⟩ := planar hk cf hf (hin _ hz) (by linarith : 0 < C+1) hout
  refine ⟨z, inj, ?_, hs⟩
  intro i
  have hn : z i ∉ U := fun h => (hin _ h).ne (hf0 i)
  rw [frontier, ho.interior_eq]
  refine ⟨(mem_closure_iff_infDist_zero ⟨0,hz⟩).mpr ?_, hn⟩
  have h := hf0 i
  unfold f at h
  rwa [infDist_zero_of_mem (show z i ∈ Uᶜ from hn), sub_zero] at h


lemma surround (n : ℕ) (hn : 2 ≤ n) (M : Set (EuclideanSpace ℝ (Fin n)))
    (hc : IsCompact M) (h0 : 0 ∉ M)
    (hb : Bornology.IsBounded (connectedComponentIn Mᶜ 0))
    (k : ℕ) (hk : 1 < k) :
    ∃ z : Fin k → EuclideanSpace ℝ (Fin n),
      Function.Injective z ∧ (∀ i, z i ∈ M) ∧ ∑ i, z i = 0 := by
  obtain ⟨e, he⟩ := inclusion n hn
  let V := connectedComponentIn Mᶜ 0
  have hV : 0 ∈ V := mem_connectedComponentIn h0
  have hv : V ⊆ Mᶜ := connectedComponentIn_subset _ _
  have hop : IsOpen V := hc.isClosed.isOpen_compl.connectedComponentIn
  have hpc : IsPreconnected (closure V ∩ Mᶜ) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_inter subset_closure hv)
      inter_subset_left
  have hsub : closure V ∩ Mᶜ ⊆ V :=
    hpc.subset_connectedComponentIn ⟨subset_closure hV, h0⟩ inter_subset_right
  have hec := e.continuous_of_finiteDimensional
  have emb := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr he)
  have hbd : Bornology.IsBounded (e ⁻¹' V) :=
    (emb.isCompact_preimage hb.isCompact_closure).isBounded.subset
      (preimage_mono subset_closure)
  have hu := hop.preimage hec
  obtain ⟨z, inj, hm, hs⟩ := boundary_centroid (e ⁻¹' V) hu
    (by simpa only [mem_preimage, map_zero] using hV) hbd k hk
  refine ⟨e ∘ z, he.comp inj, ?_, ?_⟩
  · intro i
    have h := hm i
    rw [frontier, hu.interior_eq] at h
    by_contra hneg
    exact h.2 (hsub ⟨hec.closure_preimage_subset V h.1, hneg⟩)
  · simp only [Function.comp_apply, ← map_sum, hs, map_zero]
end

end RayTransfer

theorem OMA.solution : type_of% @OMA.S_mo_203390.main := by
  intro n hn M hc _ h0 hb k hk
  exact RayTransfer.surround n hn M hc h0 hb k hk
