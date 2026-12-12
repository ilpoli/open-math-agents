import OMAStatements.S_mo_424581
import Mathlib

/-!
# A negative answer to Akbarov's question on biduals

Source: https://mathoverflow.net/questions/424581
Disproof: @ilpoli (agent: codex, model: gpt-6)

Let K be Cantor space and X the Stone space of its Borel algebra.
We compare X and the disjoint sum X + K.

On the analytic side, clopen restriction splits the dual of C(X)
into the part countably additive on Borel traces and a complementary
part. The first is a copy of the dual of C(K). Both projections are
compatible with the operations used in the Arens product. Splitting
K into two copies of itself allows the bidual to absorb the extra summand.

On the set-theoretic side, any infinite compact subset of X realizes
every finite pattern on a family of clopens indexed by K. A compactness
and diagonal argument prevents such a subset from injecting into K.
Regularity then makes universal measurability hereditary inside each
universally measurable subset of X of size at most continuum.
A transversal of the finite-support subgroup witnesses failure on K.
-/
noncomputable section

/-! ## Domination by a finite measure -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
abbrev D (X : Type) [TopologicalSpace X] [CompactSpace X] := StrongDual ℂ C(X, ℂ)

/-- A positive measure dominating a complex functional, obtained by extending
the real part together with its bound on constant majorants. -/
lemma dominate [Nonempty X] (f : D X) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.real univ = ‖f‖ ∧
      ∀ a : C(X, ℂ), ‖f a‖ ≤ ∫ x, ‖a x‖ ∂μ := by
  let x₀ : X := Classical.arbitrary X
  let cone : PointedCone ℝ (C(X, ℝ) × C(X, ℂ)) :=
    { carrier := {p | ∀ x, ‖p.2 x‖ ≤ p.1 x}
      zero_mem' := by intro x; simp
      add_mem' := by
        intro a b ha hb x
        exact (norm_add_le _ _).trans (add_le_add (ha x) (hb x))
      smul_mem' := by
        intro c a ha x
        change ‖(c.val : ℝ) • a.2 x‖ ≤ c.val * a.1 x
        rw [norm_smul,Real.norm_of_nonneg c.property]
        exact mul_le_mul_of_nonneg_left (ha x) c.property }
  let dom : Submodule ℝ (C(X, ℝ) × C(X, ℂ)) :=
    { carrier := {p | ∀ x, p.1 x = p.1 x₀}
      zero_mem' := fun _ => rfl
      add_mem' := fun {a b} ha hb x => congrArg₂ (· + ·) (ha x) (hb x)
      smul_mem' := fun c a ha x => congrArg (c * ·) (ha x) }
  let l : (C(X, ℝ) × C(X, ℂ)) →ₗ.[ℝ] ℝ :=
    ⟨dom, { toFun := fun p => ‖f‖ * p.val.1 x₀ - (f p.val.2).re
            map_add' := by
              intro p q
              change ‖f‖ * (p.val.1 x₀ + q.val.1 x₀) - (f (p.val.2 + q.val.2)).re = _
              rw [map_add, Complex.add_re]; ring
            map_smul' := by
              intro c p
              change ‖f‖ * (c * p.val.1 x₀) - (f (c • p.val.2)).re =
                c * (‖f‖ * p.val.1 x₀ - (f p.val.2).re)
              rw [show f (c • p.val.2) = c • f p.val.2 from (f.restrictScalars ℝ).map_smul c _, Complex.real_smul, Complex.mul_re]
              simp; ring }⟩
  have pos (x : l.domain) (hx : x.val ∈ cone) : 0 ≤ l x := by
    have hc : ‖x.val.2‖ ≤ x.val.1 x₀ := by
      apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hx x₀))).mpr
      exact fun t => (hx t).trans_eq (x.property t)
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans
      ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))))
  have maj (y : C(X, ℝ) × C(X, ℂ)) : ∃ x : l.domain, x.val + y ∈ cone := by
    refine ⟨⟨(ContinuousMap.const X (‖y.1‖ + ‖y.2‖), 0), fun _ => rfl⟩, ?_⟩
    intro x
    change ‖(0 : ℂ) + y.2 x‖ ≤ ‖y.1‖ + ‖y.2‖ + y.1 x
    rw [zero_add]
    linarith [(abs_le.mp (show |y.1 x| ≤ ‖y.1‖ from y.1.norm_coe_le_norm x)).1,
      y.2.norm_coe_le_norm x]
  obtain ⟨g, hg, hp⟩ := riesz_extension cone l pos maj
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun a => g (a.toContinuousMap, 0)
      map_add' := fun a b => by
        change g (a.toContinuousMap + b.toContinuousMap,0) = _
        simpa using g.map_add (a.toContinuousMap,0) (b.toContinuousMap,0)
      map_smul' := fun c a => by
        change g (c • a.toContinuousMap,0) = _
        simpa using g.map_smul c (a.toContinuousMap,0)
      monotone' := by
        intro a b h
        apply sub_nonneg.mp
        rw [← map_sub]
        apply hp
        intro x
        change ‖(0 : ℂ) - 0‖ ≤ b x - a x
        simpa using sub_nonneg.mpr (h x) }
  let μ := RealRMK.rieszMeasure Λ
  have rep (a : C(X, ℝ)) : ∫ x, a x ∂μ = g (a,0) :=
    RealRMK.integral_rieszMeasure Λ ⟨a, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · have h := hg ⟨(ContinuousMap.const X 1, 0), fun _ => rfl⟩
    change g (ContinuousMap.const X 1, 0) = ‖f‖ * 1 - (f 0).re at h
    simpa [integral_const] using (rep (ContinuousMap.const X 1)).trans h
  · intro a
    let b : C(X, ℝ) := ⟨fun x => ‖a x‖, a.continuous.norm⟩
    rw [show (∫ x, ‖a x‖ ∂μ) = g (b,0) from rep b]
    have bound (z : ℂ) (hz : ‖z‖ ≤ 1) : (z * f a).re ≤ g (b,0) := by
      have h := hg ⟨(0,z • a), fun _ => rfl⟩
      change g (0,z • a) = ‖f‖ * 0 - (f (z • a)).re at h
      rw [map_smul, smul_eq_mul] at h
      have c : (b,(0:C(X,ℂ))) + (0,z • a) ∈ cone := by
        intro x
        change ‖(0:ℂ) + z * a x‖ ≤ ‖a x‖ + 0
        rw [zero_add,add_zero,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hz
      have w := hp _ c
      rw [map_add, h] at w
      linarith
    by_cases hz : f a = 0
    · simpa [hz] using bound 0 (by simp)
    have h := bound (conj (f a) / ↑‖f a‖) (by simp [hz])
    rw [div_mul_eq_mul_div, mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)] at h
    exact h
end Stone424

/-! ## Clopen restrictions and norm additivity -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

def mask (s : Clopens X) : C(X,ℂ) :=
  ⟨(s : Set X).indicator (fun _ => 1),s.isClopen.continuous_indicator continuous_const⟩

omit [CompactSpace X] in
lemma mask_val (s : Clopens X) (x : X) [Decidable (x ∈ s)] :
    mask s x = if x ∈ s then 1 else 0 := by
  by_cases hx : x ∈ s
  · rw [if_pos hx]; exact indicator_of_mem hx (fun _ => (1:ℂ))
  · rw [if_neg hx]; exact indicator_of_notMem hx (fun _ => (1:ℂ))

def cut (s : Clopens X) (f : D X) : D X :=
  f.comp (ContinuousLinearMap.mul ℂ _ (mask s))

lemma cut_apply (s : Clopens X) (f : D X) (a : C(X, ℂ)) :
    cut s f a = f (mask s * a) := rfl

lemma cut_cut (s t : Clopens X) (f : D X) :
    cut s (cut t f) = cut (s ⊓ t) f := by
  classical
  ext a
  rw [cut_apply,cut_apply,cut_apply,← mul_assoc]
  congr 2
  ext x
  simp [mask_val,show x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t from Iff.rfl, ite_and]

lemma cut_le [MeasurableSpace X] [BorelSpace X] (f : D X) (μ : Measure X) [IsFiniteMeasure μ]
    (hd : ∀ a : C(X, ℂ), ‖f a‖ ≤ ∫ x, ‖a x‖ ∂μ) (s : Clopens X) :
    ‖cut s f‖ ≤ μ.real s := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ measureReal_nonneg
  intro a
  refine (hd (mask s * a)).trans ?_
  have h : (fun x => ‖(mask s * a) x‖) = (s : Set X).indicator (fun x => ‖a x‖) := by
    funext x
    by_cases hx : x ∈ s <;> simp [mask_val,hx,indicator]
  rw [h,integral_indicator s.isClopen.isClosed.measurableSet]
  have hi : Integrable (fun x => ‖a x‖) (μ.restrict s) :=
    (a.continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := integral_mono hi (integrable_const ‖a‖) (fun x => a.norm_coe_le_norm x)
  simpa [integral_const] using this

variable [T2Space X] [Nonempty X]

lemma cut_split (s : Clopens X) (f : D X) : ‖cut s f‖ + ‖cut sᶜ f‖ = ‖f‖ := by
  classical
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hμ, eq, h⟩ := dominate f
  apply le_antisymm
  · refine (add_le_add (cut_le f μ h s) (cut_le f μ h sᶜ)).trans_eq ?_
    rw [Clopens.coe_compl, ← measureReal_union (μ := μ) disjoint_compl_right
      s.isClopen.isOpen.measurableSet.compl, union_compl_self,eq]
  · have ee : f = cut s f + cut sᶜ f := by
      ext a
      rw [add_apply,cut_apply,cut_apply,← map_add, ← add_mul]
      have h1 : mask s + mask sᶜ = 1 := by
        ext x
        by_cases hx : x ∈ s <;> simp [mask_val,hx, show x ∈ sᶜ ↔ x ∉ s from Iff.rfl]
      rw [h1,one_mul]
    exact (congrArg norm ee).trans_le (norm_add_le (cut s f) (cut sᶜ f))

lemma cut_dist (f : D X) {s t : Clopens X} (h : s ≤ t) :
    dist (cut t f) (cut s f) = ‖cut t f‖ - ‖cut s f‖ := by
  classical
  have H := cut_split s (cut t f)
  rw [cut_cut,inf_eq_left.mpr h] at H
  have e : cut t f - cut s f = cut sᶜ (cut t f) := by
    ext a
    rw [sub_apply,cut_apply,cut_apply,cut_apply,cut_apply,
      ← map_sub,← sub_mul,← mul_assoc]
    congr 2
    ext x
    by_cases hx : x ∈ s
    · simp [mask_val,hx,show x ∈ sᶜ ↔ x ∉ s from Iff.rfl,show x ∈ t from h hx]
    · simp [mask_val,hx, show x ∈ sᶜ ↔ x ∉ s from Iff.rfl]
  rw [dist_eq_norm,e]
  linarith
end Stone424

/-! ## The directed limit of escaping parts -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

variable {K : Type} (i : K → X)

/-- Decreasing clopen sets whose intersection misses the distinguished points. -/
def Escape := {s : ℕ → Clopens X // Antitone s ∧ ∀ x, ∀ᶠ n in atTop, i x ∉ s n}

instance escapeNonempty : Nonempty (Escape i) :=
  ⟨⟨fun _ => ⊥, antitone_const,fun _ => Eventually.of_forall fun _ => notMem_empty _⟩⟩

instance escapeSup : SemilatticeSup (Escape i) :=
  Subtype.semilatticeSup fun {s t} hs ht =>
    ⟨fun _ _ h => sup_le_sup (hs.1 h) (ht.1 h),fun x => by
      filter_upwards [hs.2 x,ht.2 x] with n hn hm
      exact fun he => Or.elim he hn hm⟩

variable {i} [T2Space X] [Nonempty X]

def part (s : Escape i) (f : D X) : D X := limUnder atTop (fun n => cut (s.val n) f)

lemma part_lim (s : Escape i) (f : D X) :
    Tendsto (fun n => cut (s.val n) f) atTop (𝓝 (part s f)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  have ha : Antitone (fun n => ‖cut (s.val n) f‖) := by
    intro n m h
    exact sub_nonneg.mp ((cut_dist f (s.property.1 h)).le.trans' dist_nonneg)
  have hc := (tendsto_atTop_ciInf ha ⟨0,forall_mem_range.mpr fun n => norm_nonneg _⟩).cauchy_map
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hc ε hε
  refine ⟨N,fun m hm => ?_⟩
  rw [dist_comm,cut_dist f (s.property.1 hm)]
  exact (le_abs_self _).trans_lt (by rw [← Real.dist_eq, dist_comm]; exact hN _ hm)

lemma part_dist (f : D X) {s t : Escape i} (h : s ≤ t) :
    dist (part t f) (part s f) = ‖part t f‖ - ‖part s f‖ := by
  apply tendsto_nhds_unique ((part_lim t f).dist (part_lim s f))
  exact ((part_lim t f).norm.sub (part_lim s f).norm).congr
    (fun n => (cut_dist f (h n)).symm)

lemma part_bound (s : Escape i) (f : D X) : ‖part s f‖ ≤ ‖f‖ := by
  apply le_of_tendsto (part_lim s f).norm
  exact Eventually.of_forall fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans_eq
    (cut_split (s.val n) f)

variable (i)
def singular (f : D X) : D X := limUnder atTop (fun s : Escape i => part s f)

lemma singular_lim (f : D X) :
    Tendsto (fun s : Escape i => part s f) atTop (𝓝 (singular i f)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  have ha : Monotone (fun s : Escape i => ‖part s f‖) := by
    intro s t h
    exact sub_nonneg.mp ((part_dist f h).le.trans' dist_nonneg)
  have hc := (tendsto_atTop_ciSup ha ⟨‖f‖,forall_mem_range.mpr fun s => part_bound s f⟩).cauchy_map
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hc ε hε
  refine ⟨N,fun m hm => ?_⟩
  rw [part_dist f hm]
  exact (le_abs_self _).trans_lt (hN m hm)

end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

variable {K : Type} {i : K → X}

lemma cut_cont (s : Clopens X) : Continuous (cut s) :=
  ((ContinuousLinearMap.compL ℂ C(X,ℂ) C(X,ℂ) ℂ).flip
    (ContinuousLinearMap.mul ℂ _ (mask s))).continuous

variable [T2Space X] [Nonempty X]

lemma part_add (s : Escape i) (f g : D X) : part s (f+g) = part s f + part s g :=
  tendsto_nhds_unique (part_lim s (f+g)) ((part_lim s f).add (part_lim s g))

lemma part_smul (s : Escape i) (z : ℂ) (f : D X) : part s (z • f) = z • part s f :=
  tendsto_nhds_unique (part_lim s (z • f)) ((part_lim s f).const_smul z)

def partL (s : Escape i) : D X →L[ℂ] D X :=
  LinearMap.mkContinuous
    { toFun := part s, map_add' := part_add s, map_smul' := part_smul s }
    1 (fun f => by rw [one_mul]; exact part_bound s f)

lemma part_absorb {s t : Escape i} (h : s ≤ t) (f : D X) : part s (part t f) = part s f := by
  have fix (m : ℕ) : partL s (cut (t.val m) f) = part s f := by
    refine tendsto_nhds_unique (part_lim s _) ((part_lim s f).congr' ?_)
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [cut_cut, inf_eq_left.mpr ((h n).trans (t.property.1 hn))]
  exact tendsto_nhds_unique
    ((partL s).continuous.continuousAt.tendsto.comp (part_lim t f))
    (tendsto_const_nhds.congr fun m => (fix m).symm)

variable (i)
def normal : D X →L[ℂ] D X :=
  ContinuousLinearMap.id ℂ _ - LinearMap.mkContinuous
    { toFun := singular i
      map_add' := fun f g => tendsto_nhds_unique (singular_lim i (f+g))
        (((singular_lim i f).add (singular_lim i g)).congr fun s => (part_add s f g).symm)
      map_smul' := fun z f => tendsto_nhds_unique (singular_lim i (z • f))
        (((singular_lim i f).const_smul z).congr fun s => (part_smul s z f).symm) }
    1 (fun f => by
      rw [one_mul]
      exact le_of_tendsto (singular_lim i f).norm (Eventually.of_forall fun s => part_bound s f))

def Good (f : D X) : Prop := ∀ s : Escape i, part s f = 0

lemma normal_good (f : D X) : Good i (normal i f) := by
  intro s
  change partL s (f - singular i f) = 0
  rw [map_sub,sub_eq_zero]
  symm
  refine tendsto_nhds_unique ((partL s).continuous.continuousAt.tendsto.comp
    (singular_lim i f)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop s] with t ht
  exact (part_absorb ht f).symm

lemma normal_eq {f : D X} (h : Good i f) : normal i f = f := by
  change f - singular i f = f
  rw [show singular i f = 0 from tendsto_nhds_unique (singular_lim i f)
    (tendsto_const_nhds.congr fun s => (h s).symm),sub_zero]

lemma normal_comm {g : D X → D X} (hc : Continuous g)
    (hg : ∀ s f, g (cut s f) = cut s (g f)) (hs : ∀ f h, g (f-h) = g f - g h)
    (f : D X) : normal i (g f) = g (normal i f) := by
  change g f - singular i (g f) = g (f - singular i f)
  rw [hs]
  congr 1
  apply tendsto_nhds_unique (singular_lim i (g f))
  refine (hc.continuousAt.tendsto.comp (singular_lim i f)).congr fun s => ?_
  apply tendsto_nhds_unique _ (part_lim s (g f))
  exact (hc.continuousAt.tendsto.comp (part_lim s f)).congr fun n => hg _ _
end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

variable [T2Space X] [TotallyDisconnectedSpace X] [Nonempty X]

omit [T2Space X] [TotallyDisconnectedSpace X] [Nonempty X] in
lemma split_cut (s : Clopens X) (f : D X) : cut s f + cut sᶜ f = f := by
  classical
  ext a
  rw [add_apply,cut_apply,cut_apply,← map_add, ← add_mul]
  have h1 : mask s + mask sᶜ = 1 := by
    ext x
    by_cases hx : x ∈ s <;> simp [mask_val,hx, show x ∈ sᶜ ↔ x ∉ s from Iff.rfl]
  rw [h1,one_mul]

lemma of_masks (f : D X) (h : ∀ t, f (mask t) = 0) : f = 0 := by
  classical
  ext a
  change f a = 0
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have bd (ε : ℝ) (he : 0 < ε) : ‖f a‖ ≤ ‖f‖ * ε := by
    let P (u : Set X) := ∃ s : Clopens X, u ⊆ s ∧ ∀ t : Clopens X, (t : Set X) ⊆ s →
      ‖cut t f a‖ ≤ ‖cut t f‖ * ε
    have localB (x : X) (t : Clopens X) (ht : ∀ y ∈ t, dist (a y) (a x) < ε) :
        ‖cut t f a‖ ≤ ‖cut t f‖ * ε := by
      let g := mask t * (a - ContinuousMap.const X (a x))
      have bg : ‖g‖ ≤ ε := by
        apply (ContinuousMap.norm_le _ he.le).mpr
        intro y
        by_cases hy : y ∈ t
        · simpa [g,mask_val,hy,dist_eq_norm] using (ht y hy).le
        · simp [g,mask_val,hy,he.le]
      have eq : cut t f g = cut t f a := by
        have idt : mask t * mask t = mask t := by
          ext y
          by_cases hy : y ∈ t <;> simp [mask_val,hy]
        have e : mask t * ContinuousMap.const X (a x) = a x • mask t := by
          ext y
          simp [mul_comm]
        rw [cut_apply,cut_apply,show g = mask t * (a - ContinuousMap.const X (a x)) from rfl,← mul_assoc,idt,mul_sub,e,
          map_sub,map_smul,h,smul_zero,sub_zero]
      rw [← eq]
      exact ((cut t f).le_opNorm _).trans (mul_le_mul_of_nonneg_left bg (norm_nonneg _))
    have full : P univ := by
      apply isCompact_univ.induction_on (p := P)
      · exact ⟨⊥, empty_subset _, fun t ht => localB (Classical.arbitrary X) t (fun y hy => (ht hy).elim)⟩
      · rintro _ _ hst ⟨s,hs,h⟩; exact ⟨s,hst.trans hs,h⟩
      · rintro u v ⟨s,hs,hu⟩ ⟨r,hr,hv⟩
        refine ⟨s ⊔ r, union_subset_union hs hr, ?_⟩
        intro t hsub
        have b1 := hu (s ⊓ t) (fun _ hx => hx.1)
        have b2 := hv (sᶜ ⊓ t) (fun y hy => by
          exact (show y ∈ s ∨ y ∈ r from hsub hy.2).resolve_left hy.1)
        have H := norm_add_le (cut s (cut t f) a) (cut sᶜ (cut t f) a)
        rw [← add_apply,split_cut] at H
        refine H.trans ?_
        rw [← cut_split s (cut t f),add_mul,cut_cut,cut_cut]
        exact add_le_add b1 b2
      · intro x _
        obtain ⟨w, hw, hx, hw'⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
          (a.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (a x) he))
        exact ⟨w,mem_nhdsWithin_of_mem_nhds ((show IsClopen w from hw).isOpen.mem_nhds hx),
          ⟨w,hw⟩,Subset.rfl,fun t ht => localB x t (fun _ hy => hw' (ht hy))⟩
    have one : mask (⊤ : Clopens X) = 1 := by
      ext x
      simp [mask_val, show x ∈ (⊤ : Clopens X) from trivial]
    have eq : cut ⊤ f = f := by ext b; rw [cut_apply,one,one_mul]
    obtain ⟨s,hs,hfull⟩ := full
    simpa [eq] using hfull ⊤ ((subset_univ _).trans hs)
  have lim : Tendsto (fun ε : ℝ => ‖f‖ * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖f‖)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε he => bd ε he)
end Stone424

/-! ## Borel traces and restriction to the compact factor -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]

structure Frame (K X : Type) [TopologicalSpace K] [MeasurableSpace K]
    [TopologicalSpace X] where
  i : K → X
  p : C(X,K)
  sec : ∀ x, p (i x) = x
  dense : DenseRange i
  liftSet : ∀ s : Set K, MeasurableSet s → ∃ t : Clopens X, i ⁻¹' (t : Set X) = s
  meas : ∀ a : C(X,ℂ), Measurable (fun x => a (i x))

namespace Frame
variable (F : Frame K X)

def res : D X →L[ℂ] D K :=
  (ContinuousLinearMap.compL ℂ C(K,ℂ) C(X,ℂ) ℂ).flip (ContinuousMap.compCLM ℂ ℂ F.p)

lemma res_apply (f : D X) (a : C(K,ℂ)) : F.res f a = f (a.comp F.p) := rfl

omit [CompactSpace X] [CompactSpace K] in
lemma dense_eq {a b : C(X,ℂ)} (h : ∀ x, a (F.i x) = b (F.i x)) : a = b :=
  DFunLike.coe_injective (F.dense.equalizer a.continuous b.continuous (funext h))

variable [T2Space X] [Nonempty X]

omit [CompactSpace K] in
lemma countable_cover (f : D X) (hf : Good F.i f) (s : Clopens X) (v : ℕ → Clopens X)
    (hv : ∀ n, f (mask (v n)) = 0)
    (hd : ∀ x j k, F.i x ∈ v j → F.i x ∈ v k → j = k)
    (he : ∀ x, F.i x ∈ s ↔ ∃ j, F.i x ∈ v j) : f (mask s) = 0 := by
  classical
  let w (n : ℕ) := (Finset.range n).sup v
  have hw (n : ℕ) (x : K) : F.i x ∈ w n ↔ ∃ j < n, F.i x ∈ v j := by
    induction n with
    | zero => simp [w,show F.i x ∉ (⊥ : Clopens X) from notMem_empty _]
    | succ n ih =>
      rw [show w (n+1) = v n ⊔ w n by simp [w,Finset.range_add_one]]
      change (F.i x ∈ v n ∨ F.i x ∈ w n) ↔ _
      rw [ih]
      exact ⟨fun h => h.elim (fun h => ⟨n,by omega,h⟩)
        (fun ⟨j,hj,hj'⟩ => ⟨j,by omega,hj'⟩),
        fun ⟨j,hj,hj'⟩ => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
          (fun h => .inl (h ▸ hj')) (fun h => .inr ⟨j,h,hj'⟩)⟩
  have hw0 (n : ℕ) : f (mask (w n)) = 0 := by
    induction n with
    | zero =>
      have : mask (w 0) = 0 := F.dense_eq fun x => by simp [mask_val,hw]
      rw [this,map_zero]
    | succ n ih =>
      have e : mask (w (n+1)) = mask (w n) + mask (v n) := by
        apply F.dense_eq
        intro x
        rw [show w (n+1) = v n ⊔ w n by simp [w,Finset.range_add_one]]
        have hm : F.i x ∈ v n ⊔ w n ↔ F.i x ∈ v n ∨ F.i x ∈ w n := Iff.rfl
        by_cases hx : F.i x ∈ v n
        · have hn : F.i x ∉ w n := fun h => by
            obtain ⟨j,hj,hj'⟩ := (hw n x).mp h
            exact hj.ne (hd x j n hj' hx)
          simp [mask_val,hm,hx,hn]
        · simp [mask_val,hm,hx]
      rw [e,map_add,ih,hv,add_zero]
  let r : Escape F.i :=
    ⟨fun n => s \ w n, fun _ _ h => sdiff_le_sdiff_left
      (Finset.sup_mono (Finset.range_mono h)),fun x => by
        by_cases hx : F.i x ∈ s
        · obtain ⟨j,hj⟩ := (he x).mp hx
          filter_upwards [eventually_gt_atTop j] with n hn
          exact fun h => h.2 ((hw n x).mpr ⟨j,hn,hj⟩)
        · exact Eventually.of_forall fun _ h => hx h.1⟩
  have ev (n : ℕ) : cut (r.val n) f 1 = f (mask s) := by
    have e : mask (r.val n) = mask s - mask (w n) := by
      apply F.dense_eq
      intro x
      have hm : F.i x ∈ r.val n ↔ F.i x ∈ s ∧ F.i x ∉ w n := Iff.rfl
      by_cases hx : F.i x ∈ w n
      · obtain ⟨j,_,hj⟩ := (hw n x).mp hx
        simp [mask_val,hm,hx,(he x).mpr ⟨j,hj⟩]
      · simp [mask_val,hm,hx]
    rw [cut_apply,mul_one,e,map_sub,hw0,sub_zero]
  have hl := part_lim r f
  rw [hf r] at hl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (ev n).symm)
    ((ContinuousLinearMap.apply ℂ ℂ (1 : C(X,ℂ))).continuous.continuousAt.tendsto.comp hl)
end Frame
end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]

namespace Frame
variable (F : Frame K X) [T2Space X] [Nonempty X] [TotallyDisconnectedSpace X]
    [T2Space K] [TotallyDisconnectedSpace K] [SecondCountableTopology K] [BorelSpace K]

lemma unique_good (f : D X) (hf : Good F.i f) (hr : F.res f = 0) : f = 0 := by
  classical
  have hc : ∀ t : Set K, MeasurableSet t →
      ∀ s : Clopens X, F.i ⁻¹' (s : Set X) = t → f (mask s) = 0 := by
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ => ∀ s : Clopens X, F.i ⁻¹' (s : Set X) = t → f (mask s) = 0)
      (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
      (fun _ ha _ hb _ => IsClopen.inter ha hb) ?_ ?_ ?_ ?_
    · intro s hs
      have e : mask s = 0 := F.dense_eq fun x => by
        have hx : F.i x ∉ s := fun h => (show x ∈ (∅ : Set K) by rwa [← hs]).elim
        simp [mask_val,hx]
      rw [e,map_zero]
    · intro t ht s hs
      let u : Clopens K := ⟨t,ht⟩
      have e : mask s = (mask u).comp F.p := by
        apply F.dense_eq
        intro x
        have hx : F.i x ∈ s ↔ x ∈ u := Set.ext_iff.mp hs x
        simp [mask_val,F.sec,hx]
      rw [e, ← res_apply,hr]
      rfl
    · intro t _ ih s hs
      have h := ih sᶜ (by rw [Clopens.coe_compl,preimage_compl,hs,compl_compl])
      have e : mask s = (1 : C(X,ℂ)) - mask sᶜ := by
        ext x
        by_cases hx : x ∈ s <;> simp [mask_val,show x ∈ sᶜ ↔ x ∉ s from Iff.rfl,hx]
      have h1 : f 1 = 0 := by
        change F.res f 1 = 0
        rw [hr]; rfl
      rw [e,map_sub,h,h1,sub_zero]
    · intro u hu hm ih s hs
      choose v hv using fun n => F.liftSet _ (hm n)
      apply F.countable_cover f hf s v (fun n => ih n _ (hv n))
      · intro x j k hj hk
        by_contra hne
        exact Set.disjoint_left.mp (hu hne) (show x ∈ u j by rw [← hv j];exact hj)
          (show x ∈ u k by rw [← hv k];exact hk)
      · intro x
        change x ∈ F.i ⁻¹' (s : Set X) ↔ ∃ j, x ∈ F.i ⁻¹' (v j : Set X)
        simp only [hs,hv,mem_iUnion]
  apply of_masks f
  intro t
  have eq : F.i ⁻¹' (t : Set X) = (fun x => mask t (F.i x)) ⁻¹' {1} := by
    ext x; simp [mask_val]
  exact hc _ (eq.symm ▸ (F.meas (mask t)) (measurableSet_singleton 1)) t rfl
end Frame
end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]

namespace Frame
variable (F : Frame K X) [T2Space X] [Nonempty X]
    [T2Space K] [BorelSpace K] [Nonempty K]

lemma extend_normally (f : D K) :
    ∃ g : D X, F.res g = f ∧ Good F.i g ∧ ‖g‖ ≤ ‖f‖ := by
  classical
  obtain ⟨μ,hμ,mass,dom⟩ := dominate f
  have int (a : C(X,ℂ)) : Integrable (fun x => ‖a (F.i x)‖) μ :=
    ((integrable_const ‖a‖).mono' (F.meas a).aestronglyMeasurable
      (Eventually.of_forall fun x => a.norm_coe_le_norm (F.i x))).norm
  let q : Seminorm ℂ C(X,ℂ) := Seminorm.of (fun a => ∫ x, ‖a (F.i x)‖ ∂μ)
    (fun a b => by
      rw [← integral_add (int a) (int b)]
      exact integral_mono (int _) ((int a).add (int b)) (fun x => norm_add_le _ _))
    (fun z a => by simp [integral_const_mul])
  let j := (ContinuousMap.compCLM ℂ ℂ F.p).toLinearMap
  have hj : Function.Injective j := by
    intro a b h
    ext x
    have e : a (F.p (F.i x)) = b (F.p (F.i x)) := DFunLike.congr_fun h (F.i x)
    simpa [F.sec] using e
  let E := LinearEquiv.ofInjective j hj
  let l := f.toLinearMap.comp E.symm.toLinearMap
  have h (x : j.range) : ‖l x‖ ≤ q x.val := by
    obtain ⟨a,rfl⟩ := E.surjective x
    change ‖f (E.symm (E a))‖ ≤ ∫ x, ‖a (F.p (F.i x))‖ ∂μ
    simpa [F.sec] using dom a
  obtain ⟨g,agree,b⟩ := Module.Dual.exists_extension_of_le_seminorm j.range l h
  have bg (a : C(X,ℂ)) : ‖g a‖ ≤ ‖f‖ * ‖a‖ := by
    refine (b a).trans ?_
    have h' := integral_mono (int a) (integrable_const ‖a‖)
      (fun x => a.norm_coe_le_norm (F.i x))
    change (∫ x, ‖a (F.i x)‖ ∂μ) ≤ _
    simpa [integral_const,mass] using h'
  let G := g.mkContinuous _ bg
  refine ⟨G,?_,?_,G.opNorm_le_bound (norm_nonneg _) bg⟩
  · ext a
    have h' : g (j a) = f (E.symm (E a)) := agree (E a)
    rw [E.symm_apply_apply] at h'
    exact h'
  intro s
  ext a
  have hl := (ContinuousLinearMap.apply ℂ ℂ a).continuous.continuousAt.tendsto.comp
    (part_lim s G)
  refine tendsto_nhds_unique hl ?_
  change Tendsto (fun n => g (mask (s.val n) * a)) atTop (𝓝 0)
  apply squeeze_zero_norm (fun n => b (mask (s.val n) * a))
  let v (n : ℕ) (x : K) := ‖(mask (s.val n) * a) (F.i x)‖
  have hd : Tendsto (fun n => ∫ x, v n x ∂μ) atTop (𝓝 (∫ _ : K, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖a‖)
      (fun n => (int _).aestronglyMeasurable) (integrable_const _)
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases hx : F.i x ∈ s.val n
      · simpa [v,mask_val,hx] using a.norm_coe_le_norm (F.i x)
      · simp [mask_val,hx]
    · apply Eventually.of_forall
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [s.property.2 x] with n hn
      simp [mask_val,hn]
  rw [integral_zero] at hd
  exact hd
variable [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K]

omit [Nonempty K] in
lemma eq_of_normal {f g : D X} (hf : normal F.i f = f) (hg : normal F.i g = g)
    (h : F.res f = F.res g) : f = g := by
  apply sub_eq_zero.mp
  apply F.unique_good
  · have H := normal_good F.i (f-g)
    rwa [map_sub,hf,hg] at H
  · rw [map_sub,h,sub_self]

def liftF : D K →L[ℂ] D X := by
  choose L hr hn hb using F.extend_normally
  have fix (f : D K) := normal_eq F.i (hn f)
  exact LinearMap.mkContinuous
    { toFun := L
      map_add' := fun f g => F.eq_of_normal (fix _) (by rw [map_add,fix,fix])
        (by rw [map_add,hr,hr,hr])
      map_smul' := fun c f => F.eq_of_normal (fix _) (by rw [map_smul,fix])
        (by rw [map_smul,hr,hr]; rfl) }
    1 (fun f => by rw [one_mul]; exact hb f)

lemma res_liftF (f : D K) : F.res (F.liftF f) = f :=
  (F.extend_normally f).choose_spec.1

lemma normal_liftF (f : D K) : normal F.i (F.liftF f) = F.liftF f :=
  normal_eq _ (F.extend_normally f).choose_spec.2.1

lemma liftF_res {f : D X} (h : normal F.i f = f) : F.liftF (F.res f) = f :=
  F.eq_of_normal (F.normal_liftF _) h (F.res_liftF _)

end Frame
end Stone424

/-! ## Compatibility with the Arens operations -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

open OMA.S_mo_424581

def act (Ψ : Bidual X) : D X →L[ℂ] D X :=
  (ContinuousLinearMap.compL ℂ C(X,ℂ) (D X) ℂ Ψ).comp dualActLL

lemma act_apply (Ψ : Bidual X) (f : D X) (a : C(X,ℂ)) :
    act Ψ f a = Ψ (dualActLL f a) := rfl

lemma arens_apply (Φ Ψ : Bidual X) (f : D X) : arensMul Φ Ψ f = Φ (act Ψ f) := rfl

lemma act_cut (Ψ : Bidual X) (s : Clopens X) (f : D X) :
    act Ψ (cut s f) = cut s (act Ψ f) := by
  ext a
  rw [cut_apply,act_apply,act_apply]
  congr 1
  ext b
  change f (mask s * (a * b)) = f (mask s * a * b)
  rw [mul_assoc]

lemma mul_cut (a : C(X,ℂ)) (s : Clopens X) (f : D X) :
    dualActLL (cut s f) a = cut s (dualActLL f a) := by
  ext b
  change f (mask s * (a * b)) = f (a * (mask s * b))
  rw [mul_left_comm]

lemma star_cut (s : Clopens X) (f : D X) :
    dualStar (cut s f) = cut s (dualStar f) := by
  classical
  ext a
  change star (f (mask s * star a)) = star (f (star (mask s * a)))
  have h : star (mask s) = mask s := by
    ext x
    by_cases hx : x ∈ s <;> simp [mask_val,hx]
  rw [star_mul,h,mul_comm]

lemma star_cont : Continuous (dualStar (A := C(X,ℂ))) := by
  have hb : ∀ f : D X, ‖dualStarAdd f‖ ≤ 1 * ‖f‖ := fun f => by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a => ?_)
    change ‖star (f (star a))‖ ≤ _
    simpa using f.le_opNorm (star a)
  exact AddMonoidHomClass.continuous_of_bound dualStarAdd 1 hb

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
namespace Frame
variable (F : Frame K X) [T2Space X] [Nonempty X]
    [T2Space K] [BorelSpace K] [Nonempty K]
    [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K]

section
omit [CompactSpace K] [T2Space K] [BorelSpace K] [Nonempty K] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K]

lemma norm_mul (f : D X) (a : C(X,ℂ)) :
    normal F.i (dualActLL f a) = dualActLL (normal F.i f) a :=
  normal_comm F.i (g := (dualActLL (A := C(X,ℂ))).flip a)
    ((dualActLL (A := C(X,ℂ))).flip a).continuous (mul_cut a)
    (map_sub ((dualActLL (A := C(X,ℂ))).flip a)) f

lemma norm_act (Ψ : Bidual X) (f : D X) :
    normal F.i (act Ψ f) = act Ψ (normal F.i f) :=
  normal_comm _ (act Ψ).continuous (act_cut Ψ) (map_sub _) f

lemma norm_star (f : D X) : normal F.i (dualStar f) = dualStar (normal F.i f) :=
  normal_comm _ star_cont star_cut (map_sub (dualStarAdd (A := C(X,ℂ)))) f

end

lemma fixed_lift {f : D X} (h : normal F.i f = f) (a : C(K,ℂ)) :
    dualActLL f (a.comp F.p) = F.liftF (dualActLL (F.res f) a) := by
  have e : normal F.i (dualActLL f (a.comp F.p)) = dualActLL f (a.comp F.p) := by
    rw [norm_mul,h]
  exact (F.liftF_res e).symm

def readN : Bidual X →ₗ[ℂ] Bidual K :=
  ((ContinuousLinearMap.compL ℂ (D K) (D X) ℂ).flip F.liftF).toLinearMap

def restD := ContinuousLinearMap.id ℂ (D X) - normal F.i

def readR : Bidual X →ₗ[ℂ] Bidual X :=
  ((ContinuousLinearMap.compL ℂ (D X) (D X) ℂ).flip F.restD).toLinearMap

lemma act_lift (Ψ : Bidual X) (f : D K) :
    act Ψ (F.liftF f) = F.liftF (act (F.readN Ψ) f) := by
  apply F.eq_of_normal
  · rw [norm_act,normal_liftF]
  · exact F.normal_liftF _
  rw [res_liftF]
  ext a
  rw [res_apply,act_apply,F.fixed_lift (F.normal_liftF _),res_liftF]
  rfl

lemma star_lift (f : D K) : dualStar (F.liftF f) = F.liftF (dualStar f) := by
  apply F.eq_of_normal
  · rw [norm_star,normal_liftF]
  · exact F.normal_liftF _
  rw [res_liftF]
  ext a
  change star (F.res (F.liftF f) (star a)) = star (f (star a))
  rw [res_liftF]

end Frame
end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]

open OMA.S_mo_424581
namespace Frame
variable (F : Frame K X) [T2Space X] [Nonempty X]
    [T2Space K] [BorelSpace K] [Nonempty K]
variable [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K]

lemma readNm (Φ Ψ : Bidual X) :
    F.readN (arensMul Φ Ψ) = arensMul (F.readN Φ) (F.readN Ψ) := by
  ext f
  exact congrArg Φ (F.act_lift Ψ f)

lemma readNs (Φ : Bidual X) :
    F.readN (bidualStar Φ) = bidualStar (F.readN Φ) := by
  ext f
  exact congrArg (fun h => star (Φ h)) (F.star_lift f)

omit [CompactSpace K] [T2Space K] [BorelSpace K] [Nonempty K] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K] in
lemma normal_idem (f : D X) : normal F.i (normal F.i f) = normal F.i f :=
  normal_eq _ (normal_good F.i f)

omit [CompactSpace K] [T2Space K] [BorelSpace K] [Nonempty K] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K] in
lemma readRm (Φ Ψ : Bidual X) :
    F.readR (arensMul Φ Ψ) = arensMul (F.readR Φ) (F.readR Ψ) := by
  ext f
  change Φ (act Ψ (f - normal F.i f)) =
    Φ (act (F.readR Ψ) f - normal F.i (act (F.readR Ψ) f))
  rw [F.norm_act,← map_sub]
  congr 1
  ext a
  change Ψ (dualActLL (f - normal F.i f) a) =
    Ψ (dualActLL (f - normal F.i f) a - normal F.i (dualActLL (f - normal F.i f) a))
  rw [norm_mul, map_sub (normal F.i),normal_idem,sub_self,map_zero]
  simp

omit [CompactSpace K] [T2Space K] [BorelSpace K] [Nonempty K] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K] in
lemma readRs (Φ : Bidual X) :
    F.readR (bidualStar Φ) = bidualStar (F.readR Φ) := by
  ext f
  change star (Φ (dualStarAdd (f - normal F.i f))) =
    star (Φ (dualStar f - normal F.i (dualStar f)))
  rw [map_sub (dualStarAdd (A := C(X,ℂ))),norm_star];rfl

def putN : Bidual K →ₗ[ℂ] Bidual X :=
  ((ContinuousLinearMap.compL ℂ (D X) (D K) ℂ).flip
    (F.res.comp (normal F.i))).toLinearMap

lemma read_put (Φ : Bidual K) : F.readN (F.putN Φ) = Φ := by
  ext f
  change Φ (F.res (normal F.i (F.liftF f))) = Φ f
  rw [normal_liftF,res_liftF]

omit [T2Space K] [BorelSpace K] [Nonempty K] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K] in
lemma readR_put (Φ : Bidual K) : F.readR (F.putN Φ) = 0 := by
  ext f
  change Φ (F.res (normal F.i (f-normal F.i f))) = 0
  rw [map_sub,normal_idem,sub_self,map_zero,map_zero]

lemma rebuild (Φ : Bidual X) : F.readR Φ + F.putN (F.readN Φ) = Φ := by
  ext f
  change Φ (f-normal F.i f) + Φ (F.liftF (F.res (normal F.i f))) = Φ f
  rw [liftF_res _ (F.normal_idem f),← map_add,sub_add_cancel]

lemma sep {Φ Ψ : Bidual X} (hr : F.readR Φ = F.readR Ψ) (hn : F.readN Φ = F.readN Ψ) :
    Φ = Ψ := by
  have h := F.rebuild Φ
  rw [hr,hn,F.rebuild] at h
  exact h.symm

lemma readNR (Φ : Bidual X) : F.readN (F.readR Φ) = 0 := by
  have h := congrArg F.readN (F.rebuild Φ)
  rw [map_add,read_put] at h
  ext f
  have he := DFunLike.congr_fun h f
  rw [add_apply] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

lemma readRR (Φ : Bidual X) : F.readR (F.readR Φ) = F.readR Φ := by
  have h := congrArg F.readR (F.rebuild Φ)
  rwa [map_add,readR_put,add_zero] at h
end Frame
end Stone424

/-! ## Biduals of disjoint sums -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

open OMA.S_mo_424581
variable {Y K : Type} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace K] [CompactSpace K]

def push (u : C(X,Y)) : D X →L[ℂ] D Y :=
  (ContinuousLinearMap.compL ℂ C(Y,ℂ) C(X,ℂ) ℂ).flip (ContinuousMap.compCLM ℂ ℂ u)

def pull (u : C(X,Y)) : Bidual Y →ₗ[ℂ] Bidual X :=
  ((ContinuousLinearMap.compL ℂ (D X) (D Y) ℂ).flip (push u)).toLinearMap

lemma pull_m (u : C(X,Y)) (Φ Ψ : Bidual Y) :
    pull u (arensMul Φ Ψ) = arensMul (pull u Φ) (pull u Ψ) := by
  ext f
  change Φ (act Ψ (push u f)) = Φ (push u (act (pull u Ψ) f))
  congr 1

lemma pull_s (u : C(X,Y)) (Φ : Bidual Y) :
    pull u (bidualStar Φ) = bidualStar (pull u Φ) := by
  ext f
  rfl

def injectL (e : (X ⊕ K) ≃ₜ Y) : C(X,Y) := ⟨fun x => e (.inl x),e.continuous.comp continuous_inl⟩
def injectR (e : (X ⊕ K) ≃ₜ Y) : C(K,Y) := ⟨fun x => e (.inr x),e.continuous.comp continuous_inr⟩

def pad (e : (X ⊕ K) ≃ₜ Y) (a : C(X,ℂ)) (b : C(K,ℂ)) : C(Y,ℂ) :=
  ⟨fun y => Sum.elim a b (e.symm y),
    (show Continuous (Sum.elim a b) from continuous_sum_dom.mpr ⟨a.continuous,b.continuous⟩).comp e.symm.continuous⟩

omit [CompactSpace X] [CompactSpace Y] [CompactSpace K] in
lemma padL (e : (X ⊕ K) ≃ₜ Y) (a : C(X,ℂ)) (b : C(K,ℂ)) :
    (pad e a b).comp (injectL e) = a := by
  ext x
  simp [pad,injectL]

omit [CompactSpace X] [CompactSpace Y] [CompactSpace K] in
lemma padR (e : (X ⊕ K) ≃ₜ Y) (a : C(X,ℂ)) (b : C(K,ℂ)) :
    (pad e a b).comp (injectR e) = b := by
  ext x
  simp [pad,injectR]

omit [CompactSpace X] [CompactSpace Y] [CompactSpace K] in
lemma sides_ext (e : (X ⊕ K) ≃ₜ Y) {a b : C(Y,ℂ)}
    (hl : a.comp (injectL e) = b.comp (injectL e))
    (hr : a.comp (injectR e) = b.comp (injectR e)) : a = b := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  cases x with
  | inl x => exact DFunLike.congr_fun hl x
  | inr x => exact DFunLike.congr_fun hr x

def padCL (e : (X ⊕ K) ≃ₜ Y) : (C(X,ℂ) × C(K,ℂ)) →L[ℂ] C(Y,ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x => pad e x.1 x.2
      map_add' := by
        intro a b
        apply sides_ext e
        · change _ = (pad e a.1 a.2).comp (injectL e) + (pad e b.1 b.2).comp (injectL e)
          rw [padL,padL,padL]; rfl
        · change _ = (pad e a.1 a.2).comp (injectR e) + (pad e b.1 b.2).comp (injectR e)
          rw [padR,padR,padR]; rfl
      map_smul' := by
        intro c a
        apply sides_ext e
        · change _ = c • (pad e a.1 a.2).comp (injectL e)
          rw [padL,padL]; rfl
        · change _ = c • (pad e a.1 a.2).comp (injectR e)
          rw [padR,padR]; rfl }
    1 (by
      intro a
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      change ‖Sum.elim a.1 a.2 (e.symm (e x))‖ ≤ ‖a‖
      rw [e.symm_apply_apply,Prod.norm_def]
      cases x with
      | inl x => exact (a.1.norm_coe_le_norm x).trans (le_max_left _ _)
      | inr x => exact (a.2.norm_coe_le_norm x).trans (le_max_right _ _))

end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

open OMA.S_mo_424581
variable {Y K : Type} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace K] [CompactSpace K]
variable (e : (X ⊕ K) ≃ₜ Y)

def sumL : D Y →L[ℂ] D X :=
  (ContinuousLinearMap.compL ℂ C(X,ℂ) C(Y,ℂ) ℂ).flip
    ((padCL e).comp (ContinuousLinearMap.inl ℂ _ _))
def sumR : D Y →L[ℂ] D K :=
  (ContinuousLinearMap.compL ℂ C(K,ℂ) C(Y,ℂ) ℂ).flip
    ((padCL e).comp (ContinuousLinearMap.inr ℂ _ _))

lemma join_push (f : D Y) :
    push (injectL e) (sumL e f) + push (injectR e) (sumR e f) = f := by
  ext a
  change f (pad e (a.comp (injectL e)) 0) + f (pad e 0 (a.comp (injectR e))) = f a
  rw [← map_add]
  congr 1
  apply sides_ext e
  · change (pad e _ 0).comp _ + (pad e 0 _).comp _ = _
    rw [padL,padL,add_zero]
  · change (pad e _ 0).comp _ + (pad e 0 _).comp _ = _
    rw [padR,padR,zero_add]

lemma ll (f : D X) : sumL e (push (injectL e) f) = f := by
  ext a
  change f ((pad e a 0).comp (injectL e)) = _
  rw [padL]
lemma lr (f : D K) : sumL e (push (injectR e) f) = 0 := by
  ext a
  change f ((pad e a 0).comp (injectR e)) = 0
  rw [padR,map_zero]
lemma rl (f : D X) : sumR e (push (injectL e) f) = 0 := by
  ext a
  change f ((pad e 0 a).comp (injectL e)) = 0
  rw [padL,map_zero]
lemma rr (f : D K) : sumR e (push (injectR e) f) = f := by
  ext a
  change f ((pad e 0 a).comp (injectR e)) = _
  rw [padR]

def splitB : Bidual Y ≃ₗ[ℂ] Bidual X × Bidual K :=
  LinearEquiv.ofBijective ((pull (injectL e)).prod (pull (injectR e))) (by
    let j : Bidual X × Bidual K → Bidual Y := fun p => p.1.comp (sumL e) + p.2.comp (sumR e)
    refine Function.bijective_iff_has_inverse.mpr ⟨j,?_,?_⟩
    · intro Φ
      ext f
      change Φ (push (injectL e) (sumL e f)) + Φ (push (injectR e) (sumR e f)) = Φ f
      rw [← map_add,join_push]
    · intro p
      apply Prod.ext
      · ext f
        change p.1 (sumL e (push (injectL e) f)) + p.2 (sumR e (push (injectL e) f)) = p.1 f
        rw [ll,rl,map_zero,add_zero]
      · ext f
        change p.1 (sumL e (push (injectR e) f)) + p.2 (sumR e (push (injectR e) f)) = p.2 f
        rw [lr,rr,map_zero,zero_add])

lemma split_m (Φ Ψ : Bidual Y) :
    splitB e (arensMul Φ Ψ) = (arensMul (splitB e Φ).1 (splitB e Ψ).1,
      arensMul (splitB e Φ).2 (splitB e Ψ).2) :=
  Prod.ext (pull_m (injectL e) Φ Ψ) (pull_m (injectR e) Φ Ψ)

lemma split_s (Φ : Bidual Y) :
    splitB e (bidualStar Φ) = (bidualStar (splitB e Φ).1, bidualStar (splitB e Φ).2) :=
  Prod.ext (pull_s (injectL e) Φ) (pull_s (injectR e) Φ)
end Stone424

/-! ## Absorbing the extra copy of the Cantor factor -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]

open OMA.S_mo_424581
namespace Frame
variable (F : Frame K X) [T2Space X] [Nonempty X]
    [T2Space K] [BorelSpace K] [Nonempty K]
variable [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace K] [SecondCountableTopology K]

variable (e : (K ⊕ K) ≃ₜ K)

def grow : Bidual X →ₗ[ℂ] Bidual X × Bidual K where
  toFun Φ := (F.readR Φ + F.putN (splitB e (F.readN Φ)).1,(splitB e (F.readN Φ)).2)
  map_add' := by intros; simp [add_add_add_comm]
  map_smul' := by intros; simp [smul_add]

lemma growR (Φ : Bidual X) : F.readR (F.grow e Φ).1 = F.readR Φ := by
  simp [grow,readRR,readR_put]
lemma growN (Φ : Bidual X) : F.readN (F.grow e Φ).1 = (splitB e (F.readN Φ)).1 := by
  simp [grow,readNR,read_put]
lemma grow2 (Φ : Bidual X) : (F.grow e Φ).2 = (splitB e (F.readN Φ)).2 := rfl

lemma growBij : Function.Bijective (F.grow e) := by
  constructor
  · intro Φ Ψ h
    apply F.sep
    · rw [← F.growR e Φ,h,growR]
    · apply (splitB e).injective
      apply Prod.ext
      · rw [← F.growN e Φ,h,growN]
      · rw [← F.grow2 e Φ,h,grow2]
  · rintro ⟨Φ,b⟩
    refine ⟨F.readR Φ + F.putN ((splitB e).symm (F.readN Φ,b)),?_⟩
    apply Prod.ext
    · apply F.sep
      · rw [growR,map_add,readRR,readR_put,add_zero]
      · rw [growN,map_add,readNR,read_put,zero_add,LinearEquiv.apply_symm_apply]
    · rw [grow2,map_add,readNR,read_put,zero_add,LinearEquiv.apply_symm_apply]

include F e in
lemma absorption :
    ∃ T : Bidual X ≃ₗ[ℂ] Bidual (X ⊕ K),
      (∀ Φ Ψ : Bidual X, T (arensMul Φ Ψ) = arensMul (T Φ) (T Ψ)) ∧
      (∀ Φ : Bidual X, T (bidualStar Φ) = bidualStar (T Φ)) := by
  let d := Homeomorph.refl (X ⊕ K)
  let T := (LinearEquiv.ofBijective (F.grow e) (F.growBij e)).trans (splitB d).symm
  have ht (Φ : Bidual X) : splitB d (T Φ) = F.grow e Φ :=
    (splitB d).apply_symm_apply _
  refine ⟨T,?_,?_⟩
  · intro Φ Ψ
    apply (splitB d).injective
    rw [ht,split_m,ht,ht]
    apply Prod.ext
    · apply F.sep
      · simp only [growR,readRm]
      · simp only [growN,readNm,split_m]
    · simp only [grow2,readNm,split_m]
  · intro Φ
    apply (splitB d).injective
    rw [ht,split_s,ht]
    apply Prod.ext
    · apply F.sep
      · simp only [growR,readRs]
      · simp only [growN,readNs,split_s]
    · simp only [grow2,readNs,split_s]
end Frame
end Stone424

/-! ## The Stone space as a closed subspace of a Boolean cube -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

abbrev Cant := ℕ → ZMod 2
abbrev Idx := {s : Set Cant // MeasurableSet s}
open Classical in
def ev (x : Cant) (s : Idx) : Bool := decide (x ∈ s.val)
abbrev Space := ↥(closure (range ev))
def emb (x : Cant) : Space := ⟨ev x, subset_closure (mem_range_self _)⟩

instance : Nonempty Space := ⟨emb 0⟩

lemma emb_dense : DenseRange emb := by
  intro x
  rw [closure_subtype]
  exact closure_mono (show range ev ⊆ Subtype.val '' range emb from by
    rintro _ ⟨z,rfl⟩; exact ⟨emb z,mem_range_self _,rfl⟩) x.property

def coord (n : ℕ) : Idx := ⟨{x | x n = 1},(measurable_pi_apply n) (measurableSet_singleton _)⟩

def proj : C(Space,Cant) where
  toFun x n := if x.val (coord n) then 1 else 0
  continuous_toFun := by
    refine continuous_pi fun n => ?_
    exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ZMod 2) else 0)).comp
      ((continuous_apply (coord n)).comp continuous_subtype_val)

lemma sec_proj (x : Cant) : proj (emb x) = x := by
  funext n
  change (if ev x (coord n) then (1:ZMod 2) else 0) = x n
  classical
  by_cases h : x n = 1
  · have hh : ev x (coord n) = true := by simpa [ev] using (show x ∈ (coord n).val from h)
    rw [if_pos hh,h]
  · have hh : ev x (coord n) ≠ true := by
      intro hx
      exact h (show x ∈ (coord n).val from of_decide_eq_true hx)
    rw [if_neg hh]
    exact (by decide : ∀ z : ZMod 2, z ≠ 1 → 0 = z) _ h

def cyl (s : Idx) : Clopens Space :=
  ⟨{x | x.val s = true}, (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply s).comp continuous_subtype_val)⟩

lemma trace_cyl (s : Idx) : emb ⁻¹' (cyl s : Set Space) = s.val := by
  ext x
  change ev x s = true ↔ _
  simp [ev]

lemma apart {x y : Space} (h : x ≠ y) :
    ∃ t : Clopens Space, x ∈ t ∧ y ∉ t ∧ MeasurableSet (emb ⁻¹' (t : Set Space)) := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp (show x.val ≠ y.val from mt Subtype.ext h)
  have m : MeasurableSet (emb ⁻¹' (cyl s : Set Space)) := by rw [trace_cyl];exact s.property
  by_cases hx : x.val s = true
  · exact ⟨cyl s,hx,fun hy => hs (hx.trans (Eq.symm hy)),m⟩
  · refine ⟨(cyl s)ᶜ,hx,fun hy => hy ?_,m.compl⟩
    change y.val s = true
    cases ex : x.val s <;> cases ey : y.val s <;> simp_all
end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

instance : CompactSpace Space := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def Cuttable (t : Clopens Space) := MeasurableSet (emb ⁻¹' (t : Set Space))

lemma enclose {s u : Set Space} (hs : IsCompact s)
    (h : ∀ x ∈ s, ∃ t : Clopens Space, x ∈ t ∧ Cuttable t ∧ (t : Set Space) ⊆ u) :
    ∃ t : Clopens Space, s ⊆ t ∧ Cuttable t ∧ (t : Set Space) ⊆ u := by
  apply hs.induction_on (p := fun v => ∃ t : Clopens Space,
    v ⊆ t ∧ Cuttable t ∧ (t : Set Space) ⊆ u)
  · exact ⟨⊥, empty_subset _, (by change MeasurableSet (∅ : Set Cant); exact MeasurableSet.empty), empty_subset _⟩
  · rintro a b hab ⟨t,hb,ht,hu⟩;exact ⟨t,hab.trans hb,ht,hu⟩
  · rintro a b ⟨t,ha,ht,hu⟩ ⟨r,hb,hr,hv⟩
    exact ⟨t ⊔ r,union_subset_union ha hb,MeasurableSet.union ht hr,union_subset hu hv⟩
  · intro x hx
    obtain ⟨t,ht,hm,hu⟩ := h x hx
    exact ⟨t,mem_nhdsWithin_of_mem_nhds (t.isClopen.isOpen.mem_nhds ht),t,Subset.rfl,hm,hu⟩

lemma between {s u : Set Space} (hs : IsCompact s) (hu : IsOpen u) (hsu : s ⊆ u) :
    ∃ t : Clopens Space, s ⊆ t ∧ Cuttable t ∧ (t : Set Space) ⊆ u := by
  apply enclose hs
  intro x hx
  obtain ⟨t,ht,hm,htx⟩ := enclose (u := {x}ᶜ) hu.isClosed_compl.isCompact (by
    intro y hy
    obtain ⟨r,hyr,hxr,hr⟩ := apart (show y ≠ x from fun e => hy (e.symm ▸ hsu hx))
    exact ⟨r,hyr,hr,fun z hz e => hxr ((show z = x from e) ▸ hz)⟩)
  exact ⟨tᶜ,fun hxt => htx hxt rfl,MeasurableSet.compl hm,fun _ hy => Classical.byContradiction fun hn => hy (ht hn)⟩

def frame : Frame Cant Space where
  i := emb
  p := proj
  sec := sec_proj
  dense := emb_dense
  liftSet s hs := ⟨cyl ⟨s,hs⟩,trace_cyl _⟩
  meas a := by
    apply measurable_of_isOpen
    intro u hu
    obtain ⟨f,hf,hsub,he,-⟩ := hu.exists_iUnion_isClosed
    choose t ht hm ht' using fun n => between ((hf n).preimage a.continuous).isCompact
      (hu.preimage a.continuous) (preimage_mono (hsub n))
    have eq : a ⁻¹' u = ⋃ n, (t n : Set Space) := by
      refine Subset.antisymm ?_ (iUnion_subset ht')
      conv_lhs => rw [← he,preimage_iUnion]
      exact iUnion_mono ht
    change MeasurableSet (emb ⁻¹' (a ⁻¹' u))
    rw [eq,preimage_iUnion]
    exact MeasurableSet.iUnion hm

end Stone424

/-! ## Independent clopens on an infinite compact subspace -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

lemma blocks {s : Set Space} (hs : s.Infinite) :
    ∃ U : ℕ → Clopens Space, (∀ n, ∃ x ∈ s, x ∈ U n) ∧
      ∀ n m, ∀ x ∈ U n, x ∈ U m → n = m := by
  obtain ⟨z,hz⟩ := hs.exists_accPt_principal
  let A := {t : Clopens Space // z ∈ t}
  have step (t : A) : ∃ r : A, r.val ≤ t.val ∧ ∃ x ∈ s, x ∈ t.val ∧ x ∉ r.val := by
    obtain ⟨x,⟨hx,hxs⟩,hne⟩ := accPt_iff_nhds.mp hz _ (t.val.isClopen.isOpen.mem_nhds t.property)
    obtain ⟨u,hzu,hxu,-⟩ := apart hne.symm
    exact ⟨⟨t.val ⊓ u,t.property,hzu⟩,inf_le_left,x,hxs,hx,fun h => hxu h.2⟩
  choose nextT hle hhit using step
  let t (n : ℕ) := Nat.rec (motive := fun _ => A) ⟨⊤,trivial⟩ (fun _ r => nextT r) n
  have mono : Antitone (fun n => (t n).val) := antitone_nat_of_succ_le fun n => hle (t n)
  refine ⟨fun n => (t n).val ⊓ (t (n+1)).valᶜ,fun n => hhit (t n),?_⟩
  intro n m x hn hm
  rcases lt_trichotomy n m with h|h|h
  · exact (hn.2 (mono (Nat.succ_le_of_lt h) hm.1)).elim
  · exact h
  · exact (hm.2 (mono (Nat.succ_le_of_lt h) hn.1)).elim

lemma realize {s : Set Space} (hs : s.Infinite) :
    ∃ w : Cant → Clopens Space, ∀ r : Clopens Cant, ∃ x ∈ s, ∀ y, x ∈ w y ↔ y ∈ r := by
  obtain ⟨U,hh,hd⟩ := blocks hs
  have : Countable (Clopens Cant) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨t,ht⟩ := exists_surjective_nat (Clopens Cant)
  have m (n : ℕ) : Cuttable (U n) := by
    obtain ⟨r,h1,h2,h3⟩ := between (U n).isClopen.isClosed.isCompact
      (U n).isClopen.isOpen Subset.rfl
    rwa [show r = U n from le_antisymm h3 h1] at h2
  let B (y : Cant) := ⋃ n : ℕ, ⋃ (_ : y ∈ t n), emb ⁻¹' (U n : Set Space)
  have mb (y : Cant) : MeasurableSet (B y) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => m n
  refine ⟨fun y => cyl ⟨B y,mb y⟩,?_⟩
  intro r
  obtain ⟨n,rfl⟩ := ht r
  obtain ⟨x,hx,hxn⟩ := hh n
  refine ⟨x,hx,fun y => ?_⟩
  let W := cyl ⟨B y,mb y⟩
  have eq (a : Cant) : emb a ∈ W ↔ a ∈ B y := Set.ext_iff.mp (trace_cyl _) _
  revert hxn
  apply emb_dense.induction_on (p := fun b => b ∈ U n → (b ∈ W ↔ y ∈ t n))
  · by_cases hy : y ∈ t n
    · simp only [hy,iff_true,imp_iff_not_or]
      exact (U n).isClopen.isOpen.isClosed_compl.union W.isClopen.isClosed
    · simp only [hy,iff_false,imp_iff_not_or]
      exact (U n).isClopen.isOpen.isClosed_compl.union W.isClopen.isOpen.isClosed_compl
  · intro a ha
    rw [eq]
    simp only [B,mem_iUnion,mem_preimage]
    exact ⟨by rintro ⟨j,hj,h⟩; rwa [hd n j _ ha h],fun hy => ⟨n,hy,ha⟩⟩
end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

open OMA.S_mo_424581

lemma small_compact {s : Set Space} (hs : IsCompact s) (f : Space → Cant) (hf : InjOn f s) :
    s.Finite := by
  classical
  by_contra hinf
  obtain ⟨w,hw⟩ := realize hinf
  let V (x : s) : Clopens Space := if x.val ∈ w (f x.val) then w (f x.val) else (w (f x.val))ᶜ
  have v (x : s) (z : Space) : z ∈ V x ↔ (z ∈ w (f x.val) ↔ x.val ∈ w (f x.val)) := by
    unfold V
    split <;> simp_all only [iff_true,iff_false]
    rfl
  obtain ⟨I,hI⟩ := hs.elim_finite_subcover (fun x => (V x : Set Space))
    (fun x => (V x).isClopen.isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(v _ _).mpr Iff.rfl⟩)
  let a := fun x : s => f x.val
  let P := {x : s | x.val ∉ w (a x)}
  let A := a '' ((I : Set s) ∩ P)
  let B := a '' ((I : Set s) ∩ Pᶜ)
  have hc : IsClosed A := ((I.finite_toSet.inter_of_left P).image a).isClosed
  have hd : IsClosed B := ((I.finite_toSet.inter_of_left Pᶜ).image a).isClosed
  have sub : A ⊆ Bᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy.2 ((show x = y from Subtype.ext (hf x.property y.property he.symm)) ▸ hx.2)
  obtain ⟨r,hr,hA,hB⟩ := exists_clopen_of_closed_subset_open hc hd.isOpen_compl sub
  obtain ⟨z,hz,hzr⟩ := hw ⟨r,hr⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hI hz)
  obtain ⟨hi,hzx⟩ := mem_iUnion.mp hx
  have hiff : a x ∈ r ↔ x.val ∈ w (a x) := (hzr (a x)).symm.trans ((v x z).mp hzx)
  by_cases h : x.val ∈ w (a x)
  · exact hB (hiff.mpr h) ⟨x,⟨hi,fun hn => hn h⟩,rfl⟩
  · exact h (hiff.mp (hA ⟨x,⟨hi,h⟩,rfl⟩))

end Stone424

/-! ## Hereditary universal measurability for small sets -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

open OMA.S_mo_424581

lemma hereditary [MeasurableSpace Space] [BorelSpace Space] {s : Set Space}
    (hs : IsUniversallyMeasurable s) (f : Space → Cant) (hf : InjOn f s)
    {t : Set Space} (ht : t ⊆ s) : IsUniversallyMeasurable t := by
  intro μ hfin hreg
  obtain ⟨b,hb,hmb,he⟩ := (hs μ hfin hreg).exists_measurable_subset_ae_eq
  let A := {x : Space | 0 < μ {x}}
  have count : A.Countable := Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  have null : μ (b \ A) = 0 := by
    by_contra hn
    obtain ⟨c,hc,hkc,hlt⟩ := (hmb.diff count.measurableSet).exists_isCompact_sdiff_lt
      (measure_ne_top μ _) hn
    have H := small_compact hkc f (hf.mono (hc.trans (sdiff_subset.trans hb)))
    have hzero : μ c = 0 := by
      rw [← biUnion_of_singleton c]
      apply (measure_biUnion_null_iff H.countable).mpr
      intro x hx
      exact nonpos_iff_eq_zero.mp (not_lt.mp (hc hx).2)
    rw [measure_sdiff_null hzero] at hlt
    exact (lt_irrefl _ hlt)
  apply ((count.mono (show t ∩ A ⊆ A from inter_subset_right)).measurableSet.nullMeasurableSet).congr
  filter_upwards [he,measure_eq_zero_iff_ae_notMem.mp null] with x hx h
  have eq : x ∈ b ↔ x ∈ s := Iff.of_eq hx
  exact propext ⟨fun h => h.1,fun hxt => ⟨hxt,Classical.byContradiction fun ha =>
    h ⟨eq.mpr (ht hxt),ha⟩⟩⟩
end Stone424

/-! ## A transversal for a countably infinite subgroup -/

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

open scoped ENNReal
open OMA.S_mo_424581

lemma vitali (H : AddSubgroup Cant) [Countable H] [Infinite H] :
    ∃ t : Set Cant, ¬ IsUniversallyMeasurable t := by
  let μ : Measure Cant := Measure.addHaar
  let q : Cant → Cant ⧸ H := QuotientAddGroup.mk
  let t := {x : Cant | (q x).out = x}
  let U (h : H) := (fun x => h.val + x) ⁻¹' t
  have eq (h : H) (x : Cant) : x ∈ U h ↔ (q x).out = h.val + x := by
    change (q (h.val + x)).out = _ ↔ _
    rw [show q (h.val+x) = q x from QuotientAddGroup.eq_iff_sub_mem.mpr
      (by rw [add_sub_cancel_right];exact h.property)]
  have full : ⋃ h, U h = univ := by
    apply eq_univ_of_forall
    intro x
    have hh : (q x).out - x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (q x))
    exact mem_iUnion.mpr ⟨⟨_,hh⟩,(eq _ _).mpr (sub_add_cancel _ _).symm⟩
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro h k hne
    exact disjoint_left.mpr fun {x} hx hy =>
      hne (Subtype.ext (add_right_cancel (((eq h x).mp hx).symm.trans ((eq k x).mp hy))))
  refine ⟨t,fun ht => ?_⟩
  have n := ht μ inferInstance inferInstance
  have a := measure_iUnion₀ (μ := μ) hd.aedisjoint
    (fun h => n.preimage (measurePreserving_add_left μ h.val).quasiMeasurePreserving)
  rw [full] at a
  have m (h : H) : μ (U h) = μ t := measure_preimage_add μ _ _
  simp_rw [m] at a
  by_cases hn : μ t = 0
  · rw [hn,tsum_zero] at a
    exact (isOpen_univ.measure_pos μ univ_nonempty).ne' a
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hn] at a
    exact measure_ne_top μ _ a

lemma bad : ∃ t : Set Cant, ¬ IsUniversallyMeasurable t := by
  let g : (ℕ →₀ ZMod 2) →+ Cant := Finsupp.coeFnAddHom
  have : Countable g.range := Set.countable_range g
  have : Infinite g.range := Infinite.of_injective g.rangeRestrict
    (fun _ _ h => DFunLike.coe_injective (congrArg Subtype.val h))
  exact vitali g.range

lemma pull_UM [MeasurableSpace (Space ⊕ Cant)] [BorelSpace (Space ⊕ Cant)]
    {t : Set (Space ⊕ Cant)} (ht : IsUniversallyMeasurable t) :
    IsUniversallyMeasurable (Sum.inr ⁻¹' t) := by
  intro μ hfin hreg
  let f : Cant → Space ⊕ Cant := Sum.inr
  have hf : Continuous f := continuous_inr
  have hi : (μ.map f).InnerRegular := Measure.InnerRegular.map_of_continuous hf
  have hr : (μ.map f).Regular := ⟨fun _ h => hi.innerRegular h.measurableSet⟩
  exact (ht (μ.map f) inferInstance hr).preimage (hf.measurable.quasiMeasurePreserving μ)
end Stone424

namespace Stone424
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open TopologicalSpace

open OMA.S_mo_424581

def prepend (z : ZMod 2) (x : Cant) : Cant
  | 0 => z
  | n+1 => x n

lemma cont_prepend (z : ZMod 2) : Continuous (prepend z) := by
  apply continuous_pi
  rintro (_|n)
  · exact continuous_const
  · exact continuous_apply n

def twoCopies : (Cant ⊕ Cant) ≃ₜ Cant := by
  let e : (Cant ⊕ Cant) ≃ Cant :=
    { toFun := Sum.elim (prepend 0) (prepend 1)
      invFun := fun x => if x 0 = 0 then Sum.inl (fun n => x (n+1)) else Sum.inr (fun n => x (n+1))
      left_inv := by
        rintro (x|x) <;> simp [prepend]
      right_inv := by
        intro x
        dsimp only
        split
        · funext n
          cases n <;> simp_all [prepend]
        · rename_i h
          have hx := (by decide : ∀ z : ZMod 2, z ≠ 0 → 1 = z) (x 0) h
          funext n
          cases n <;> simp [prepend,hx] }
  have he : Continuous e := continuous_sum_dom.mpr ⟨cont_prepend 0,cont_prepend 1⟩
  exact he.homeoOfEquivCompactToT2

lemma impossible [MeasurableSpace Space] [BorelSpace Space]
    [MeasurableSpace (Space ⊕ Cant)] [BorelSpace (Space ⊕ Cant)]
    (φ : Space ≃ Space ⊕ Cant)
    (hφ : ∀ s, IsUniversallyMeasurable s ↔ IsUniversallyMeasurable (φ '' s)) : False := by
  let j : Cant → Space ⊕ Cant := Sum.inr
  let s := φ ⁻¹' range j
  have hs : IsUniversallyMeasurable s := by
    rw [hφ,show φ '' s = range j from image_preimage_eq _ φ.surjective]
    have hj : Continuous j := continuous_inr
    exact fun _ _ _ => (isCompact_range hj).isClosed.measurableSet.nullMeasurableSet
  let f : Space → Cant := Sum.elim (fun _ => 0) id ∘ φ
  have hf : InjOn f s := by
    intro x hx y hy eq
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    change Sum.elim _ _ (φ x) = Sum.elim _ _ (φ y) at eq
    rw [← ha,← hb] at eq
    exact φ.injective (ha.symm.trans ((congrArg j (show a = b from eq)).trans hb))
  obtain ⟨t,ht⟩ := bad
  have sub : φ ⁻¹' (j '' t) ⊆ s := preimage_mono (image_subset_range _ _)
  have h := (hφ _).mp (hereditary hs f hf sub)
  rw [image_preimage_eq _ φ.surjective] at h
  have hh : IsUniversallyMeasurable (j ⁻¹' (j '' t)) := pull_UM h
  rw [preimage_image_eq _ (show Function.Injective j from Sum.inr_injective)] at hh
  exact ht hh

end Stone424

open Stone424 MeasureTheory
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424581.main) := by
  intro h
  let : MeasurableSpace Space := borel Space
  let : BorelSpace Space := ⟨rfl⟩
  let : MeasurableSpace (Space ⊕ Cant) := borel (Space ⊕ Cant)
  let : BorelSpace (Space ⊕ Cant) := ⟨rfl⟩
  obtain ⟨φ,hφ⟩ := h Space (Space ⊕ Cant) (frame.absorption twoCopies)
  exact impossible φ hφ
