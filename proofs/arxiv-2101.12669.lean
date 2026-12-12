import OMAStatements.S_arxiv_2101_12669
import Mathlib

/-!
# Characteristic measures on subshifts over the integers

Suppose no law is invariant. Compactness gives a uniform entropy gain c
when mixing a law with a suitable image of itself. An inverse local rule
recovers the witnessing event even through subsequent automorphisms.

For L = t*r, sample a uniform word of radius m*L, extend it, and choose
one of m+2 adjacent windows of radius L uniformly. Even after t steps,
the entire row of observations recovers the original word. Thus if q
denotes log language size we get q(m*L)/(m+2) + t*c ≤ q(L).
This repeatedly improves every lower bound on q(t*r)/t, an impossibility.
-/

open Finset
noncomputable section

namespace Symbolic
open scoped Classical

variable {I J D : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype D]

def mean (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

omit [Nonempty I] in
lemma mean_add (f g : I → ℝ) : mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

lemma mean_twice (f : I ⊕ I → ℝ) :
    2 * mean f = mean (fun i => f (.inl i)) + mean (fun i => f (.inr i)) := by
  simp only [mean, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add]
  have h : (0 : ℝ) < Fintype.card I := by positivity
  rw [← add_div, ← two_mul]
  field_simp

def freq (f : I → D) (y : D) : ℝ := mean fun i => if f i = y then 1 else 0

def info (f : I → D) : ℝ := -mean fun i => Real.log (freq f (f i))

omit [Fintype D] in
lemma freq_nn (f : I → D) (y : D) : 0 ≤ freq f y := by
  unfold freq mean
  positivity

omit [Fintype D] in
lemma freq_pos (f : I → D) (i : I) : 0 < freq f (f i) := by
  unfold freq mean
  apply div_pos _ (by positivity)
  exact sum_pos' (fun j _ => by split <;> norm_num) ⟨i, mem_univ _, by simp⟩

omit [Nonempty I] in
lemma freq_sum (f : I → D) (w : D → ℝ) :
    ∑ y, freq f y * w y = mean (fun i => w (f i)) := by
  unfold freq mean
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp

lemma freq_one (f : I → D) : ∑ y, freq f y = 1 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simpa [mean, h] using freq_sum f (fun _ => 1)

/-- The log score bound, allowing unnormalized comparison weights. -/
lemma log_score (f : I → D) (w : D → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hp : ∀ i, 0 < w (f i)) :
    info f + mean (fun i => Real.log (w (f i))) ≤ (∑ y, w y) - 1 := by
  unfold info
  rw [← freq_sum f (fun y => Real.log (freq f y)), ← freq_sum f (fun y => Real.log (w y)),
      ← freq_one f, ← sum_sub_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h : y ∈ Set.range f
  · obtain ⟨i, rfl⟩ := h
    have a := freq_pos f i
    have b := hp i
    have c := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos b a)) a.le
    rw [Real.log_div b.ne' a.ne', mul_sub, mul_sub, mul_div_cancel₀ _ a.ne'] at c
    linarith
  · have z : freq f y = 0 := by
      simp only [Set.mem_range, not_exists] at h
      simp [freq, mean, h]
    simpa [z] using hw y

lemma info_cap [Nonempty D] (f : I → D) : info f ≤ Real.log (Fintype.card D) := by
  have a : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have b : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have h := log_score f (fun _ => (Fintype.card D : ℝ)⁻¹)
    (fun _ => by positivity) (fun _ => by positivity)
  simp [mean, b, neg_div, mul_div_cancel_left₀ _ a] at h
  linarith


/-- A strict gain already visible on a single event survives any finer observation. -/
lemma mix_gain (f : I ⊕ I → D) (B : Set D) {u : ℝ} (hu : 0 < u) (hv : 0 < 2 - u) :
    info (fun i : I => f (.inl i)) + info (fun i : I => f (.inr i)) +
      (mean (fun i : I => if f (.inl i) ∈ B then 1 else 0) * Real.log u +
       mean (fun i : I => if f (.inr i) ∈ B then 1 else 0) * Real.log (2 - u))
      ≤ 2 * info f := by
  have aux (g : I → D) (v : ℝ) (hv' : 0 < v) (hg : ∀ i, ∃ j, f j = g i) :
      info g + mean (fun i => Real.log (freq f (g i))) +
        mean (fun i => if g i ∈ B then 1 else 0) * Real.log v ≤
        (∑ y, freq f y * (if y ∈ B then v else 1)) - 1 := by
    have pos (i : I) : 0 < freq f (g i) := by
      obtain ⟨j,hj⟩ := hg i
      rw [← hj]
      exact freq_pos _ _
    have h := log_score g (fun y => freq f y * (if y ∈ B then v else 1))
      (fun y => mul_nonneg (freq_nn _ _) (by split <;> positivity))
      (fun i => mul_pos (pos _) (by split <;> positivity))
    refine le_trans (le_of_eq ?_) h
    rw [add_assoc, show mean (fun i => if g i ∈ B then (1:ℝ) else 0) * Real.log v =
        mean (fun i => (if g i ∈ B then 1 else 0) * Real.log v) by
          simp only [mean, div_mul_eq_mul_div, sum_mul], ← mean_add]
    congr 2
    funext i
    rw [Real.log_mul (pos i).ne' (by split <;> positivity)]
    split <;> simp
  have ab := add_le_add (aux (fun i => f (.inl i)) u hu (fun i => ⟨.inl i,rfl⟩))
    (aux (fun i => f (.inr i)) (2-u) hv (fun i => ⟨.inr i,rfl⟩))
  have mass : (∑ y, freq f y * (if y ∈ B then u else 1)) +
      (∑ y, freq f y * (if y ∈ B then 2-u else 1)) = 2 := by
    rw [← sum_add_distrib]
    trans ∑ y, 2 * freq f y
    · exact sum_congr rfl fun y _ => by split <;> ring
    rw [← mul_sum, freq_one, mul_one]
  unfold info at *
  linarith only [ab, mass, mean_twice (fun i => Real.log (freq f (f i)))]

lemma tilt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≠ b) :
    ∃ u : ℝ, 0 < u ∧ 0 < 2-u ∧ 0 < a * Real.log u + b * Real.log (2-u) := by
  have aux (x y : ℝ) (hy : 0 ≤ y) (hlt : y < x) :
      ∃ u : ℝ, 0 < u ∧ 0 < 2-u ∧ 0 < x * Real.log u + y * Real.log (2-u) := by
    let d := (x-y)/(2*(x+y))
    have s : 0 < x+y := by linarith
    have hd : 0 < d := div_pos (by linarith) (by linarith)
    have h1 : d < 1 := (div_lt_iff₀ (by linarith : 0 < 2*(x+y))).2 (by linarith)
    refine ⟨1+d,by linarith, by linarith, ?_⟩
    rw [show 2-(1+d) = 1-d by ring]
    have low (z : ℝ) (hz : 0 < z) : 1 - z⁻¹ ≤ Real.log z := by
      have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
      rw [Real.log_inv] at hh
      linarith
    apply lt_of_lt_of_le _ (add_le_add (mul_le_mul_of_nonneg_left (low (1+d) (by linarith))
      (by linarith : 0 ≤ x)) (mul_le_mul_of_nonneg_left (low (1-d) (by linarith)) hy))
    have hi : d * (2*(x+y)) = x-y := div_mul_cancel₀ _ (by positivity)
    have p : 0 < 1-d := by linarith
    have q : 0 < 1+d := by linarith
    field_simp
    nlinarith [congrArg (fun z : ℝ => d*z) hi, mul_pos hd (sub_pos.mpr hlt)]
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨u,hu,hv,hh⟩ := aux b a ha h
    exact ⟨2-u,hv,by linarith, by rw [sub_sub_cancel]; linarith⟩
  · exact aux a b hb h


/-- Reading a uniformly sampled index from a row of observations gives a lower
bound on the entropy of an observation at an independent uniform column. -/
lemma tile_bound (f : I × J → D)
    (inj : Function.Injective fun i => fun j => f (i,j)) :
    Real.log (Fintype.card I) ≤ Fintype.card J * info f := by
  let row : I → J → D := fun i j => f (i,j)
  let w : (J → D) → ℝ := fun z => ∏ j, freq f (z j)
  have sw : ∑ z, w z = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun (_ : J) (d : D) => freq f d)]
    simp [freq_one]
  have z := log_score row w (fun z => prod_nonneg fun j _ => freq_nn _ _)
    (fun i => prod_pos fun j _ => freq_pos f (i,j))
  have a : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have b : (Fintype.card J : ℝ) ≠ 0 := by positivity
  have one (i : I) : freq row (row i) = (Fintype.card I : ℝ)⁻¹ := by
    change Function.Injective row at inj
    simp [freq, mean, inj.eq_iff]
  have hh : info row = Real.log (Fintype.card I) := by
    simp [info, mean, one, neg_div, mul_div_cancel_left₀ _ a]
  have hw : mean (fun i => Real.log (w (row i))) = -(Fintype.card J * info f) := by
    have e (i : I) : Real.log (w (row i)) = ∑ j, Real.log (freq f (f (i,j))) :=
      Real.log_prod (s := univ) (f := fun j => freq f (f (i,j)))
        (fun j _ => (freq_pos _ _).ne')
    simp only [mean, e, info, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    field_simp
  linarith
end Symbolic

namespace Symbolic
open scoped Classical
open OMA.S_arxiv_2101_12669 MeasureTheory Set Topology
variable {k : ℕ} {X : Set (ℤ → Fin k)}

def near (n : ℕ) (x y : X) := ∀ j : ℤ, -(n:ℤ) ≤ j → j < n → x.val j = y.val j

lemma near.mono {m n : ℕ} {x y : X} (h : near n x y) (le : m ≤ n) : near m x y :=
  fun i a b => h i (by omega) (by omega)

lemma bounded [CompactSpace X] (U : Set (X × X)) (ho : IsOpen U) (hd : ∀ x, (x,x) ∈ U) :
    ∃ n : ℕ, ∀ x y : X, near n x y → (x,y) ∈ U := by
  let V (n : ℕ) := {p : X × X | near n p.1 p.2}ᶜ ∪ U
  have op (n : ℕ) : IsOpen (V n) := by
    refine IsOpen.union ?_ ho
    rw [isOpen_compl_iff]
    simp only [near, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  have cov : Set.univ ⊆ ⋃ n, V n := by
    rintro ⟨x,y⟩ -
    apply Set.mem_iUnion.mpr
    by_cases h : x = y
    · exact ⟨0, Or.inr (by subst y; exact hd x)⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt Subtype.ext h)
    exact ⟨i.natAbs + 1, Or.inl fun he => hi (he i (by omega) (by omega))⟩
  have mon : Monotone V := fun _ _ h _ hp =>
    hp.imp (fun ne he => ne (near.mono he h)) id
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover V op cov mon.directed_le
  exact ⟨n, fun x y h => (hn (Set.mem_univ (x,y))).resolve_left (fun f => f h)⟩

def Local (n : ℕ) (B : Set X) := ∀ x y : X, near n x y → (x ∈ B ↔ y ∈ B)

lemma clocal [CompactSpace X] {B : Set X} (h : IsClopen B) : ∃ n, Local n B := by
  obtain ⟨n,hn⟩ := bounded ((B ×ˢ B) ∪ (Bᶜ ×ˢ Bᶜ))
    ((h.isOpen.prod h.isOpen).union (h.isClosed.isOpen_compl.prod h.isClosed.isOpen_compl))
    (fun x => if e : x ∈ B then Or.inl ⟨e,e⟩ else Or.inr ⟨e,e⟩)
  refine ⟨n, fun x y hxy => ?_⟩
  rcases hn x y hxy with h|h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false h.1 h.2

lemma translate_mem (hX : IsSubshift X) (x : X) (a : ℤ) : (fun i => x.val (i+a)) ∈ X := by
  induction a using Int.induction_on with
  | zero => simp
  | succ a ih =>
    have h : shift (fun i => x.val (i+a)) ∈ X := by
      exact (show shift '' X ⊆ X from hX.2.2.le) (Set.mem_image_of_mem shift ih)
    unfold shift at h
    simpa [add_assoc, add_comm (1:ℤ)] using h
  | pred a ih =>
    obtain ⟨y,hy,he⟩ := (show X ⊆ shift '' X from hX.2.2.ge) ih
    have e : y = fun i => x.val (i + (-(a:ℤ)-1)) := by
      funext i
      simpa [shift, show i - 1 + -(a:ℤ) = i + (-(a:ℤ)-1) by omega] using congrFun he (i-1)
    exact e ▸ hy

def move (hX : IsSubshift X) (a : ℤ) (x : X) : X := ⟨_, translate_mem hX x a⟩


lemma commute (hX : IsSubshift X) {φ : X ≃ₜ X} (h : IsAut X φ) (a : ℤ) (x : X) :
    φ (move hX a x) = move hX a (φ x) := by
  have step (b : ℤ) (i : ℤ) :
      (φ (move hX (b+1) x)).val i = (φ (move hX b x)).val (i+1) := by
    exact congrFun (h (move hX b x) (move hX (b+1) x) (by
      funext j
      change x.val (j+(b+1)) = x.val (j+1+b)
      exact congrArg _ (by omega))) i
  induction a using Int.induction_on with
  | zero =>
    have e (z : X) : move hX 0 z = z := by ext i; simp [move]
    rw [e,e]
  | succ a ih =>
    apply Subtype.ext; funext i
    rw [step,ih]
    change (φ x).val (i+1+a) = (φ x).val (i+(a+1))
    exact congrArg _ (by omega)
  | pred a ih =>
    apply Subtype.ext; funext i
    have e := step (-(a:ℤ)-1) (i-1)
    rw [sub_add_cancel, sub_add_cancel, ih] at e
    rw [← e]
    change (φ x).val (i-1 + -(a:ℤ)) = (φ x).val (i+(-(a:ℤ)-1))
    exact congrArg _ (by omega)

structure Good (hX : IsSubshift X) (d : ℕ) (f : X → X) : Prop where
  comm : ∀ a x, f (move hX a x) = move hX a (f x)
  back : ∀ n x y, near (n+d) (f x) (f y) → near n x y

variable {hX : IsSubshift X} {d e : ℕ} {f g : X → X}

lemma Good.mono (h : Good hX d f) (le : d ≤ e) : Good hX e f :=
  ⟨h.comm, fun n x y h' => h.back n x y (h'.mono (by omega))⟩

lemma Good.comp (hg : Good hX e g) (hf : Good hX d f) : Good hX (e+d) (g ∘ f) := by
  refine ⟨fun a x => by simp [hf.comm,hg.comm], fun n x y h => hf.back n x y ?_⟩
  exact hg.back (n+d) _ _ (h.mono (by omega))

lemma radius [CompactSpace X] (hX : IsSubshift X) {φ : X ≃ₜ X} (h : IsAut X φ) :
    ∃ d, Good hX d φ := by
  let r := fun z : X => (φ.symm z).val 0
  have hr : Continuous r := (continuous_apply 0).comp (continuous_subtype_val.comp φ.symm.continuous)
  obtain ⟨d,hd⟩ := bounded ((fun p : X × X => (r p.1, r p.2)) ⁻¹' Set.diagonal (Fin k))
    ((isOpen_discrete _).preimage (by fun_prop)) (fun _ => rfl)
  refine ⟨d, commute hX h, fun n x y hxy i a b => ?_⟩
  have hn : near d (φ (move hX i x)) (φ (move hX i y)) := by
    rw [commute hX h, commute hX h]
    exact fun j c e => hxy (j+i) (by omega) (by omega)
  have he : r (φ (move hX i x)) = r (φ (move hX i y)) := hd _ _ hn
  simpa [r, move] using he

end Symbolic

namespace Symbolic
open scoped Classical
open OMA.S_arxiv_2101_12669 MeasureTheory Set Topology
variable {k : ℕ} {X : Set (ℤ → Fin k)}

open scoped ENNReal

variable {I : Type} [Fintype I] [Nonempty I]

def law (x : I → X) : ProbabilityMeasure X :=
  ⟨(Fintype.card I : ℝ≥0∞)⁻¹ • Measure.sum (fun i => Measure.dirac (x i)), ⟨by
    have h : (Fintype.card I : ℝ≥0∞) ≠ 0 := by positivity
    simp [Measure.smul_apply, ENNReal.inv_mul_cancel h]⟩⟩

lemma mass (x : I → X) {B : Set X} (h : IsClopen B) :
    (↑(law x B) : ℝ) = mean (fun i => if x i ∈ B then 1 else 0) := by
  change ((↑(law x B) : ℝ≥0∞)).toReal = _
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change (((Fintype.card I : ℝ≥0∞)⁻¹ • Measure.sum (fun i => Measure.dirac (x i))) B).toReal = _
  rw [Measure.smul_apply, Measure.sum_apply _ h.isOpen.measurableSet,
    tsum_fintype, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ => measure_ne_top (Measure.dirac (x i)) B)]
  rw [mean, div_eq_mul_inv, mul_comm _ (Fintype.card I : ℝ)⁻¹]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases e : x i ∈ B <;> simp [Measure.dirac_apply' _ h.isOpen.measurableSet, e]

lemma continuous_mass {B : Set X} (h : IsClopen B) :
    Continuous (fun μ : ProbabilityMeasure X => (μ B : ℝ)) := by
  apply NNReal.continuous_coe.comp (f := fun μ : ProbabilityMeasure X => μ B)
  exact continuous_iff_continuousAt.mpr fun _ =>
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto Filter.tendsto_id h

variable [CompactSpace X]


lemma detect (μ : ProbabilityMeasure X) (φ : X ≃ₜ X)
    (hne : (μ : Measure X).map φ ≠ μ) :
    ∃ B : Set X, IsClopen B ∧ (μ B : ℝ) ≠ (μ (φ ⁻¹' B) : ℝ) := by
  by_contra! h
  apply hne
  have := Measure.isProbabilityMeasure_map (μ := (μ : Measure X)) φ.continuous.measurable.aemeasurable
  refine ext_of_generate_finite {B : Set X | IsClopen B}
    ((BorelSpace.measurable_eq).trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    (fun s hs t ht _ => IsClopen.inter hs ht) (fun B hB => ?_) (by simp)
  have he : μ B = μ (φ ⁻¹' B) := NNReal.eq (h B hB)
  rw [Measure.map_apply φ.continuous.measurable ((IsClopen.isOpen hB).measurableSet),
      ← μ.ennreal_coeFn_eq_coeFn_toMeasure, ← μ.ennreal_coeFn_eq_coeFn_toMeasure, he]


def Gain (hX : IsSubshift X) (r : ℕ) (c : ℝ) (μ : ProbabilityMeasure X) : Prop :=
  ∃ (φ : X ≃ₜ X) (B : Set X) (u : ℝ), Good hX r φ ∧ IsClopen B ∧ Local r B ∧
    0 < u ∧ 0 < 2-u ∧ 2*c < (μ B : ℝ) * Real.log u + (μ (φ ⁻¹' B) : ℝ) * Real.log (2-u)

/-- Compactness turns failure of invariance into a uniform gain at bounded radius. -/
lemma uniform_gain (hX : IsSubshift X)
    (bad : ∀ μ : ProbabilityMeasure X, ∃ φ : X ≃ₜ X, IsAut X φ ∧ (μ : Measure X).map φ ≠ μ) :
    ∃ r : ℕ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧ ∀ μ, Gain hX r c μ := by
  let U (n : ℕ) := {μ | Gain hX (n+1) (1/((n:ℝ)+1)) μ}
  have op (n : ℕ) : IsOpen (U n) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro μ ⟨φ,B,u,hg,hB,hl,hu,hv,he⟩
    have hc := ((continuous_mass hB).mul (continuous_const (y := Real.log u))).add
      ((continuous_mass (hB.preimage φ.continuous)).mul (continuous_const (y := Real.log (2-u))))
    exact Filter.mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds he)
      (fun ν hν => ⟨φ,B,u,hg,hB,hl,hu,hv,hν⟩)
  have mon : Monotone U := by
    rintro n m h μ ⟨φ,B,u,hg,hB,hl,hu,hv,he⟩
    refine ⟨φ,B,u,hg.mono (by omega),hB,fun x y e => hl x y (e.mono (by omega)),
      hu,hv,lt_of_le_of_lt ?_ he⟩
    gcongr
  have cov : Set.univ ⊆ ⋃ n, U n := by
    intro μ _
    obtain ⟨φ,hφ,ne⟩ := bad μ
    obtain ⟨d,hg⟩ := radius hX hφ
    obtain ⟨B,hB,hn⟩ := detect μ φ ne
    obtain ⟨e,hl⟩ := clocal hB
    obtain ⟨u,hu,hv,he⟩ := tilt (by positivity) (by positivity) hn
    generalize ha : (μ B : ℝ) * Real.log u + (μ (φ ⁻¹' B) : ℝ) * Real.log (2-u) = a at he
    obtain ⟨m,hm⟩ := exists_nat_gt (2/a)
    refine Set.mem_iUnion.mpr ⟨m+d+e,φ,B,u,hg.mono (by omega),hB,
      fun x y h => hl x y (h.mono (by omega)),hu,hv,?_⟩
    rw [ha, ← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    nlinarith [(div_lt_iff₀ he).mp hm, mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) d),
      mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) e)]
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover U op cov mon.directed_le
  exact ⟨n+1,by omega,1/((n:ℝ)+1),by positivity,fun μ => hn (Set.mem_univ μ)⟩
end Symbolic

namespace Symbolic
open scoped Classical
open OMA.S_arxiv_2101_12669 MeasureTheory Set Topology
variable {k : ℕ} {X : Set (ℤ → Fin k)}

def readBlock (n : ℕ) (x : X) : Set.Ico (-(n:ℤ)) n → Fin k := fun j => x.val j

abbrev Words (X : Set (ℤ → Fin k)) (n : ℕ) := Set.range (@readBlock k X n)

def block (n : ℕ) (x : X) : Words X n := ⟨_,x,rfl⟩

instance wordsNonempty [Nonempty X] (n : ℕ) : Nonempty (Words X n) :=
  Nonempty.map (block n) ‹Nonempty X›

lemma block_eq (n : ℕ) (x y : X) : block n x = block n y ↔ near n x y := by
  constructor
  · intro h j a b
    exact congrFun (congrArg Subtype.val h) ⟨j,a,b⟩
  · intro h
    exact Subtype.ext (funext fun j => h j j.property.1 j.property.2)

def q (X : Set (ℤ → Fin k)) (n : ℕ) := Real.log (Fintype.card (Words X n))

def cap {I : Type} [Fintype I] (L : ℕ) (x : I → X) (ψ : X → X) :=
  info (fun i => block L (ψ (x i)))

variable {hX : IsSubshift X} {r : ℕ} {c : ℝ}

/-- The event witnessing the gain can still be read after any subsequent
composition whose inverse uses at most the remaining window margin. -/
lemma step_gain {I : Type} [Fintype I] [Nonempty I] (x : I → X) {L d : ℕ}
    (hd : r + d ≤ L) {φ : X ≃ₜ X} {B : Set X} (hB : IsClopen B) (hl : Local r B)
    {u : ℝ} (hu : 0 < u) (hv : 0 < 2-u)
    (he : 2*c < (law x B : ℝ) * Real.log u + (law x (φ ⁻¹' B) : ℝ) * Real.log (2-u))
    (ψ : X → X) (hg : Good hX d ψ) :
    cap L x ψ + cap L x (ψ ∘ φ) + 2*c ≤ 2 * cap L (Sum.elim x (φ ∘ x)) ψ := by
  let D := (fun z => block L (ψ z)) '' B
  have eq (z : X) : block L (ψ z) ∈ D ↔ z ∈ B := by
    constructor
    · rintro ⟨y,hy,hyz⟩
      exact (hl y z (hg.back r y z (((block_eq L _ _).mp hyz).mono hd))).mp hy
    · exact fun hz => ⟨z,hz,rfl⟩
  rw [mass x hB, mass x (hB.preimage φ.continuous)] at he
  refine le_trans (add_le_add_right he.le _) ?_
  have h := mix_gain (fun i => block L (ψ (Sum.elim x (φ ∘ x) i))) D hu hv
  simpa only [cap, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, eq, Set.mem_preimage] using h

/-- After j rounds of adaptive mixing the entropy has grown by at least j*c. -/
lemma iterate [Nonempty X] (gain : ∀ μ, Gain hX r c μ) (L j : ℕ) (hj : j*r ≤ L) :
    ∀ {I : Type} [Fintype I] [Nonempty I] (x : I → X) (b : ℝ),
      (∀ ψ, Good hX (j*r) ψ → b ≤ cap L x ψ) → b + j*c ≤ q X L := by
  induction j with
  | zero =>
    intro I _ _ x b hb
    have hg : Good hX (0*r) id := ⟨fun _ _ => rfl, fun n x y h => h.mono (by omega)⟩
    simpa [q] using (hb id hg).trans (info_cap (fun i => block L (id (x i))))
  | succ j ih =>
    intro I _ _ x b hb
    rw [Nat.succ_mul] at hj hb
    obtain ⟨φ,B,u,hφ,hB,hl,hu,hv,he⟩ := gain (law x)
    have E : b + c + j*c ≤ q X L := by
      apply ih (by omega) (Sum.elim x (φ ∘ x))
      intro ψ hg
      have hh := step_gain x (L := L) (by omega) hB hl hu hv he ψ hg
      linarith only [hh,hb ψ (hg.mono (by omega)),hb _ (hg.comp hφ)]
    push_cast
    linarith
end Symbolic

namespace Symbolic
open scoped Classical
open OMA.S_arxiv_2101_12669 MeasureTheory Set Topology
variable {k : ℕ} {X : Set (ℤ → Fin k)}

lemma tiles (hX : IsSubshift X) (x y : X) (L : ℕ) (a : ℤ) (l : ℕ)
    (h : ∀ j : ℕ, j < l → near L (move hX (a+2*j*L) x) (move hX (a+2*j*L) y)) :
    ∀ i : ℤ, a-L ≤ i → i < a-L+2*l*L → x.val i = y.val i := by
  induction l with
  | zero => simp; omega
  | succ l ih =>
    intro i hi he
    by_cases hlt : i < a-L+2*l*L
    · exact ih (fun j hj => h j (by omega)) i hi hlt
    rw [Nat.cast_succ, show a-L+2*((l:ℤ)+1)*L = a-L+2*l*L+2*L by ring] at he
    have e := h l (by omega) (i-(a+2*l*L)) (by omega) (by omega)
    simpa [move] using e

lemma base_entropy [Nonempty X] (hX : IsSubshift X) (L m : ℕ) :
    ∃ x : Words X (m*L) × Fin (m+2) → X, ∀ ψ, Good hX L ψ →
      q X (m*L) / ((m:ℝ)+2) ≤ cap L x ψ := by
  let z (w : Words X (m*L)) : X := Classical.choose w.property
  have rep (w : Words X (m*L)) : block (m*L) (z w) = w :=
    Subtype.ext (Classical.choose_spec w.property)
  let a : ℤ := -((m:ℤ)+1)*L
  let x (p : Words X (m*L) × Fin (m+2)) := move hX (a+2*p.2.val*L) (z p.1)
  refine ⟨x, fun ψ hg => ?_⟩
  let f := fun p => block L (ψ (x p))
  have inj : Function.Injective (fun w => fun j => f (w,j)) := by
    intro w v eq
    have h := tiles hX (ψ (z w)) (ψ (z v)) L a (m+2) (fun j hj => by
      rw [← hg.comm, ← hg.comm, ← block_eq]
      exact congrFun eq ⟨j,hj⟩)
    have h' : near (m*L+L) (ψ (z w)) (ψ (z v)) := by
      intro i hi he
      apply h i
      · unfold a
        push_cast at *
        linarith
      · unfold a
        push_cast at *
        linarith
    exact (rep w).symm.trans (((block_eq _ _ _).mpr (hg.back _ _ _ h')).trans (rep v))
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm (cap _ _ _)]
  have H := tile_bound f inj
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at H
  exact H

variable {hX : IsSubshift X} {r : ℕ} {c : ℝ}

lemma constraint [Nonempty X] (gain : ∀ μ, Gain hX r c μ) (t m : ℕ) :
    q X (m*(t*r)) / ((m:ℝ)+2) + t*c ≤ q X (t*r) := by
  obtain ⟨x,hx⟩ := base_entropy hX (t*r) m
  exact iterate gain (t*r) t le_rfl x _ hx
end Symbolic

namespace Symbolic
open scoped Classical
open OMA.S_arxiv_2101_12669 MeasureTheory Set Topology
variable {k : ℕ} {X : Set (ℤ → Fin k)}

/-- Any lower bound on log word growth per unit can be increased by c/2:
take enough tiles that the two boundary tiles cost at most c/2. -/
lemma impossible (Q : ℕ → ℝ) (nn : ∀ t, 0 ≤ Q t) {c : ℝ} (hc : 0 < c)
    (h : ∀ t m : ℕ, Q (m*t) / ((m:ℝ)+2) + t*c ≤ Q t) : False := by
  have lower (n : ℕ) : ∀ t : ℕ, (t:ℝ)*n*c/2 ≤ Q t := by
    induction n with
    | zero => simpa using nn
    | succ n ih =>
      intro t
      have hh := h t (2*n)
      have hd : (0 : ℝ) < ((2*n : ℕ) : ℝ)+2 := by positivity
      have he := (div_le_iff₀ hd).mp (le_sub_iff_add_le.mpr hh)
      have hq := (ih (2*n*t)).trans he
      apply le_of_mul_le_mul_right _ hd
      push_cast at hq ⊢
      linarith only [hq, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hc.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (2*Q 1/c)
  have he := (div_lt_iff₀ hc).mp hn
  linarith [lower n 1]

lemma characteristic (k : ℕ) (X : Set (ℤ → Fin k)) (hX : IsSubshift X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ φ : X ≃ₜ X, IsAut X φ → μ.map φ = μ := by
  have : Nonempty X := hX.1.to_subtype
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX.2.1.isCompact
  by_contra! h
  obtain ⟨r,_,c,hc,gain⟩ := uniform_gain hX (fun μ => h μ inferInstance)
  apply impossible (fun t => q X (t*r)) _ hc
  · intro t m
    rw [mul_assoc]
    exact constraint gain t m
  · intro t
    apply Real.log_nonneg
    exact_mod_cast Fintype.card_pos (α := Words X (t*r))
end Symbolic

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12669.main := by
  exact Symbolic.characteristic
