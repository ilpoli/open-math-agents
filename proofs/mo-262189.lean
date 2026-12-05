import OMAStatements.S_mo_262189

open scoped Manifold ContDiff Topology Pointwise NNReal
open Set Filter Metric MeasureTheory

namespace MO262189Proof

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Topology

private lemma lieGroup_t2Space (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] : T2Space G := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓡 n) (n := ∞)
  let φ := chartAt (E n) (1 : G)
  have h1_src : (1 : G) ∈ φ.source := mem_chart_source (E n) (1 : G)
  have hsrc_nhds : φ.source ∈ 𝓝 ((1 : G) * (1 : G)⁻¹) := by
    simpa using φ.open_source.mem_nhds h1_src
  have hdiv_cont : Continuous (fun p : G × G => p.1 * p.2⁻¹) :=
    continuous_fst.mul continuous_snd.inv
  have hpre : (fun p : G × G => p.1 * p.2⁻¹) ⁻¹' φ.source ∈ 𝓝 ((1 : G), (1 : G)) :=
    hdiv_cont.continuousAt.preimage_mem_nhds hsrc_nhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨S₁, hS₁, S₂, hS₂, hSsub⟩ := hpre
  obtain ⟨U₁, hU₁sub, hU₁open, h1U₁⟩ := mem_nhds_iff.mp (Filter.inter_mem hS₁ hS₂)
  have hU₁mul : ∀ a ∈ U₁, ∀ b ∈ U₁, a * b⁻¹ ∈ φ.source := fun a ha b hb =>
    hSsub (Set.mk_mem_prod (hU₁sub ha).1 (hU₁sub hb).2)
  refine ⟨fun x y hxy => ?_⟩
  let z : G := x⁻¹ * y
  have hz1 : z ≠ 1 := by
    intro h
    apply hxy
    have := congrArg (x * ·) h
    simpa [z, mul_assoc] using this.symm
  have hsep_z : ∃ W₁ W₂ : Set G, IsOpen W₁ ∧ IsOpen W₂ ∧ (1 : G) ∈ W₁ ∧ z ∈ W₂ ∧ Disjoint W₁ W₂ := by
    by_cases hz : z ∈ φ.source
    · have hne : φ 1 ≠ φ z := fun h => hz1 (φ.injOn h1_src hz h).symm
      obtain ⟨A, B, hAo, hBo, h1A, hzB, hAB⟩ := t2_separation hne
      refine ⟨φ.source ∩ φ ⁻¹' A, φ.source ∩ φ ⁻¹' B,
        φ.continuousOn.isOpen_inter_preimage φ.open_source hAo,
        φ.continuousOn.isOpen_inter_preimage φ.open_source hBo,
        ⟨h1_src, h1A⟩, ⟨hz, hzB⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro w ⟨_, hwA⟩ ⟨_, hwB⟩
      exact Set.disjoint_left.mp hAB hwA hwB
    · refine ⟨U₁, (fun g => z * g) '' U₁, hU₁open,
        (Homeomorph.mulLeft z).isOpenMap U₁ hU₁open, h1U₁, ⟨1, h1U₁, mul_one z⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro w hw1 ⟨u, hu, rfl⟩
      have hmem : (z * u) * u⁻¹ ∈ φ.source := hU₁mul (z * u) hw1 u hu
      simp only [mul_inv_cancel_right] at hmem
      exact hz hmem
  obtain ⟨W₁, W₂, hW₁o, hW₂o, h1W₁, hzW₂, hdisj⟩ := hsep_z
  refine ⟨(Homeomorph.mulLeft x) '' W₁, (Homeomorph.mulLeft x) '' W₂,
    (Homeomorph.mulLeft x).isOpenMap W₁ hW₁o,
    (Homeomorph.mulLeft x).isOpenMap W₂ hW₂o,
    ⟨1, h1W₁, mul_one x⟩, ⟨z, hzW₂, by simp [z]⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro w ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have hEq : a = b := (Homeomorph.mulLeft x).injective hab.symm
  subst hEq
  exact Set.disjoint_left.mp hdisj ha hb

private def powSet {M : Type*} [MulOneClass M] (S : Set M) : ℕ → Set M
  | 0 => {1}
  | k + 1 => S * powSet S k

private lemma powSet_isCompact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Set G} (hK : IsCompact K) :
    ∀ k : ℕ, IsCompact (powSet K k)
  | 0 => isCompact_singleton
  | k + 1 => hK.mul (powSet_isCompact hK k)

private lemma powSet_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Set G} (hV : IsOpen V) :
    ∀ k : ℕ, IsOpen (powSet V (k + 1))
  | 0 => by simpa [powSet] using hV
  | k + 1 => hV.mul_right

private lemma one_mem_powSet {M : Type*} [MulOneClass M] {S : Set M} (h1 : (1 : M) ∈ S) :
    ∀ k : ℕ, (1 : M) ∈ powSet S k
  | 0 => rfl
  | k + 1 => ⟨1, h1, 1, one_mem_powSet h1 k, mul_one 1⟩

private lemma powSet_mono {M : Type*} [MulOneClass M] {S T : Set M} (h : S ⊆ T) :
    ∀ k : ℕ, powSet S k ⊆ powSet T k
  | 0 => Subset.rfl
  | k + 1 => Set.mul_subset_mul h (powSet_mono h k)

private lemma powSet_mul_subset {M : Type*} [Monoid M] (S : Set M) :
    ∀ a b : ℕ, powSet S a * powSet S b ⊆ powSet S (a + b)
  | 0, b => by simp [powSet]
  | a + 1, b => by
    rw [Nat.succ_add]
    show (S * powSet S a) * powSet S b ⊆ S * powSet S (a + b)
    rw [mul_assoc]
    exact Set.mul_subset_mul Subset.rfl (powSet_mul_subset S a b)

private lemma lieGroup_secondCountable (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] [ConnectedSpace G] :
    SecondCountableTopology G := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓡 n) (n := ∞)
  letI : T2Space G := lieGroup_t2Space n G
  let φ := chartAt (E n) (1 : G)
  let x₀ : E n := φ 1
  have h1_src : (1 : G) ∈ φ.source := mem_chart_source (E n) (1 : G)
  have hx₀_tgt : x₀ ∈ φ.target := φ.map_source h1_src
  obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp φ.open_target x₀ hx₀_tgt
  have hcb_sub : closedBall x₀ (r / 2) ⊆ φ.target :=
    (closedBall_subset_ball (half_lt_self hr0)).trans hrsub
  have hball_sub : ball x₀ (r / 2) ⊆ φ.target :=
    ball_subset_closedBall.trans hcb_sub
  let U : Set G := φ.source ∩ φ ⁻¹' ball x₀ (r / 2)
  have hU_open : IsOpen U := φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball
  have h1U : (1 : G) ∈ U := ⟨h1_src, by simp [x₀, half_pos hr0]⟩
  let K : Set G := φ.symm '' closedBall x₀ (r / 2)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x₀ (r / 2)).image_of_continuousOn (φ.continuousOn_symm.mono hcb_sub)
  have hUK : U ⊆ K := by
    intro g hg
    refine ⟨φ g, ball_subset_closedBall hg.2, φ.left_inv hg.1⟩
  let V : Set G := U ∩ (Inv.inv ⁻¹' U)
  have hV_open : IsOpen V := hU_open.inter (hU_open.preimage continuous_inv)
  have h1V : (1 : G) ∈ V := ⟨h1U, by simpa using h1U⟩
  have hV_sym : V⁻¹ ⊆ V := by
    intro x hx
    rw [Set.mem_inv] at hx
    exact ⟨by simpa using hx.2, by simpa using hx.1⟩
  let K' : Set G := K ∪ (Inv.inv '' K)
  have hK'_comp : IsCompact K' := hK_comp.union (hK_comp.image continuous_inv)
  have hVK' : V ⊆ K' := fun x hx => Or.inl (hUK hx.1)
  -- The subgroup Ω = ⋃ k, V^(k+1) is clopen, hence all of G
  let Ω : Set G := ⋃ k : ℕ, powSet V (k + 1)
  have hΩ_open : IsOpen Ω := isOpen_iUnion (fun k => powSet_isOpen hV_open k)
  have h1Ω : (1 : G) ∈ Ω := Set.mem_iUnion.mpr ⟨0, one_mem_powSet h1V 1⟩
  have hΩ_mul : ∀ x ∈ Ω, ∀ y ∈ Ω, x * y ∈ Ω := by
    intro x hx y hy
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp hy with ⟨b, hb⟩
    refine Set.mem_iUnion.mpr ⟨a + b + 1, ?_⟩
    have h := powSet_mul_subset V (a + 1) (b + 1) ⟨x, ha, y, hb, rfl⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hΩ_closed : IsClosed Ω := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hnb : (Homeomorph.mulLeft x) '' V ∈ 𝓝 x :=
      ((Homeomorph.mulLeft x).isOpenMap V hV_open).mem_nhds ⟨1, h1V, mul_one x⟩
    obtain ⟨y, ⟨v, hv, rfl⟩, hyΩ⟩ := mem_closure_iff_nhds.mp hx _ hnb
    have hv_inv : v⁻¹ ∈ Ω :=
      Set.mem_iUnion.mpr ⟨0, ⟨v⁻¹, hV_sym (by simpa using hv), 1, rfl, mul_one _⟩⟩
    have := hΩ_mul (x * v) hyΩ v⁻¹ hv_inv
    simpa [mul_assoc] using this
  have hΩ_univ : Ω = Set.univ :=
    IsClopen.eq_univ ⟨hΩ_closed, hΩ_open⟩ ⟨1, h1Ω⟩
  -- Hence G = ⋃ k, K'^(k+1) is σ-compact
  have hG_cov : ∀ k : ℕ, ∃ F : Finset G, powSet K' (k + 1) ⊆ ⋃ g ∈ F, (Homeomorph.mulLeft g) '' U := by
    intro k
    have hcov : powSet K' (k + 1) ⊆ ⋃ g : G, (Homeomorph.mulLeft g) '' U := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, ⟨1, h1U, mul_one x⟩⟩
    obtain ⟨F, hF⟩ := (powSet_isCompact hK'_comp (k + 1)).elim_finite_subcover
      (fun g : G => (Homeomorph.mulLeft g) '' U)
      (fun g => (Homeomorph.mulLeft g).isOpenMap U hU_open) hcov
    exact ⟨F, hF⟩
  choose F hF using hG_cov
  let C : Set G := ⋃ k : ℕ, (F k : Set G)
  have hC_count : C.Countable := Set.countable_iUnion (fun k => (F k).countable_toSet)
  have hC_cov : ∀ x : G, ∃ g ∈ C, x ∈ (Homeomorph.mulLeft g) '' U := by
    intro x
    have hxΩ : x ∈ Ω := hΩ_univ ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hxΩ with ⟨k, hk⟩
    have hxK : x ∈ powSet K' (k + 1) := powSet_mono hVK' (k + 1) hk
    have hxU := hF k hxK
    simp only [Set.mem_iUnion] at hxU
    rcases hxU with ⟨g, hgF, hgx⟩
    exact ⟨g, Set.mem_iUnion.mpr ⟨k, hgF⟩, hgx⟩
  -- Build a countable basis of G using translates of chart preimages of a countable basis of E n
  obtain ⟨B₀, hB₀_count, -, hB₀_basis⟩ := TopologicalSpace.exists_countable_basis (E n)
  let B : Set (Set G) :=
    ⋃ g ∈ C, (fun b : Set (E n) => (Homeomorph.mulLeft g) '' (φ.source ∩ φ ⁻¹' (b ∩ ball x₀ (r / 2)))) '' B₀
  have hB_count : B.Countable :=
    hC_count.biUnion fun _ _ => hB₀_count.image _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro W hW
      rcases Set.mem_iUnion₂.mp hW with ⟨g, _, b, hb, rfl⟩
      have hbo : IsOpen b := hB₀_basis.isOpen hb
      exact (Homeomorph.mulLeft g).isOpenMap _
        (φ.continuousOn.isOpen_inter_preimage φ.open_source (hbo.inter isOpen_ball))
    · intro x W hxW hW_open
      obtain ⟨g, hgC, u, huU, rfl⟩ := hC_cov x
      have hu_open : IsOpen ((Homeomorph.mulLeft g) ⁻¹' W ∩ U) :=
        (hW_open.preimage (Homeomorph.mulLeft g).continuous).inter hU_open
      have hu_mem : u ∈ (Homeomorph.mulLeft g) ⁻¹' W ∩ U := ⟨hxW, huU⟩
      have hE_open : IsOpen (φ.target ∩ φ.symm ⁻¹' ((Homeomorph.mulLeft g) ⁻¹' W ∩ U)) :=
        φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hu_open
      have hφu_mem : φ u ∈ φ.target ∩ φ.symm ⁻¹' ((Homeomorph.mulLeft g) ⁻¹' W ∩ U) :=
        ⟨φ.map_source huU.1, by simp only [Set.mem_preimage, φ.left_inv huU.1]; exact hu_mem⟩
      obtain ⟨b, hbB₀, hφub, hbsub⟩ := hB₀_basis.exists_subset_of_mem_open hφu_mem hE_open
      refine ⟨(Homeomorph.mulLeft g) '' (φ.source ∩ φ ⁻¹' (b ∩ ball x₀ (r / 2))),
        Set.mem_iUnion₂.mpr ⟨g, hgC, ⟨b, hbB₀, rfl⟩⟩,
        ⟨u, ⟨huU.1, hφub, huU.2⟩, rfl⟩, ?_⟩
      rintro _ ⟨w, ⟨hw_src, hwb, _⟩, rfl⟩
      have hmem := hbsub hwb
      have hsymm : φ.symm (φ w) ∈ (Homeomorph.mulLeft g) ⁻¹' W ∩ U := hmem.2
      rw [φ.left_inv hw_src] at hsymm
      exact hsymm.1
  exact ⟨⟨B, hB_count, hB_basis.eq_generateFrom⟩⟩

private lemma mulLeft_image_connectedComponent {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (x : H) :
    (Homeomorph.mulLeft x) '' connectedComponent (1 : H) = connectedComponent x := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (isPreconnected_connectedComponent.image (Homeomorph.mulLeft x)
      (Homeomorph.mulLeft x).continuous.continuousOn).subset_connectedComponent
      ⟨1, mem_connectedComponent, mul_one x⟩ ⟨y, hy, rfl⟩
  · intro z hz
    have hinv : x⁻¹ * z ∈ connectedComponent (1 : H) :=
      (isPreconnected_connectedComponent.image (Homeomorph.mulLeft x⁻¹)
        (Homeomorph.mulLeft x⁻¹).continuous.continuousOn).subset_connectedComponent
        ⟨x, mem_connectedComponent, inv_mul_cancel x⟩ ⟨z, hz, rfl⟩
    exact ⟨x⁻¹ * z, hinv, mul_inv_cancel_left x z⟩

private lemma countable_connectedComponents_of_open_one {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [TopologicalSpace.SeparableSpace H]
    (hopen : IsOpen (connectedComponent (1 : H))) :
    Countable (ConnectedComponents H) := by
  choose rep hrep using fun c : ConnectedComponents H => Quotient.exists_rep c
  let s : ConnectedComponents H → Set H := fun c => connectedComponent (rep c)
  have hne : ∀ c, (s c).Nonempty := fun c => ⟨rep c, mem_connectedComponent⟩
  have ho : ∀ c, IsOpen (s c) := fun c => by
    dsimp [s]
    rw [← mulLeft_image_connectedComponent]
    exact (Homeomorph.mulLeft _).isOpenMap _ hopen
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro c₁ c₂ hne'
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have heq : connectedComponent (rep c₁) = connectedComponent (rep c₂) :=
      (connectedComponent_eq hy₁).trans (connectedComponent_eq hy₂).symm
    have hq : ConnectedComponents.mk (rep c₁) = ConnectedComponents.mk (rep c₂) :=
      ConnectedComponents.coe_eq_coe.mpr heq
    have hc₁ : ConnectedComponents.mk (rep c₁) = c₁ := hrep c₁
    have hc₂ : ConnectedComponents.mk (rep c₂) = c₂ := hrep c₂
    exact hne' (hc₁.symm.trans (hq.trans hc₂))
  exact Pairwise.countable_of_isOpen_disjoint hd ho hne

end Topology

section LocalLieGroup

/-- Shifted chart map around `1 ∈ G` sending `1 ↦ 0`. -/
private def psi {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] (g : G) : E n :=
  chartAt (E n) (1 : G) g - chartAt (E n) (1 : G) (1 : G)

/-- Inverse of shifted chart around `0 ∈ E n` sending `0 ↦ 1`. -/
private def psiInv {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] (x : E n) : G :=
  (chartAt (E n) (1 : G)).symm (x + chartAt (E n) (1 : G) (1 : G))

/-- Local multiplication in shifted chart coordinates. -/
private def locMul {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] (p : E n × E n) : E n :=
  psi (n := n) (G := G) (psiInv (n := n) (G := G) p.1 * psiInv (n := n) (G := G) p.2)

private lemma psi_one {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] : psi (n := n) (1 : G) = 0 := sub_self _

private lemma psiInv_zero {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] : psiInv (n := n) (G := G) 0 = 1 := by
  simp [psiInv, (chartAt (E n) (1 : G)).left_inv (mem_chart_source (E n) (1 : G))]

private lemma contDiffAt_locMul (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] :
    ContDiffAt ℝ ∞ (locMul (n := n) (G := G)) (0, 0) := by
  let φ := chartAt (E n) (1 : G)
  let x₀ : E n := φ 1
  have hmul : ContMDiffAt ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (fun p : G × G => p.1 * p.2) (1, 1) :=
    (contMDiff_mul (I := 𝓡 n) (n := ∞) (G := G)).contMDiffAt
  rw [contMDiffAt_iff] at hmul
  have hcd : ContDiffWithinAt ℝ ∞
      (extChartAt (𝓡 n) ((1 : G) * 1) ∘ (fun p : G × G => p.1 * p.2) ∘
        (extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : G), (1 : G))).symm)
      (Set.range ((𝓡 n).prod (𝓡 n)))
      (extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : G), (1 : G)) (1, 1)) := hmul.2
  have hrange : Set.range ((𝓡 n).prod (𝓡 n)) = Set.univ := by
    ext ⟨a, b⟩
    simp [ModelWithCorners.prod]
  rw [hrange, contDiffWithinAt_univ, one_mul] at hcd
  have hshift : ContDiffAt ℝ ∞ (fun p : E n × E n => (p.1 + x₀, p.2 + x₀)) (0, 0) :=
    (contDiffAt_fst.add contDiffAt_const).prodMk (contDiffAt_snd.add contDiffAt_const)
  have hpt : (fun p : E n × E n => (p.1 + x₀, p.2 + x₀)) (0, 0) =
      extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : G), (1 : G)) (1, 1) := by
    simp only [zero_add, extChartAt_prod, PartialEquiv.prod_coe, extChartAt,
      OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    rfl
  have hcd' : ContDiffAt ℝ ∞
      (extChartAt (𝓡 n) (1 : G) ∘ (fun p : G × G => p.1 * p.2) ∘
        (extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : G), (1 : G))).symm)
      ((fun p : E n × E n => (p.1 + x₀, p.2 + x₀)) (0, 0)) := by
    rw [hpt]; exact hcd
  have hcomp : ContDiffAt ℝ ∞
      (fun p : E n × E n =>
        (extChartAt (𝓡 n) (1 : G) ∘ (fun q : G × G => q.1 * q.2) ∘
          (extChartAt ((𝓡 n).prod (𝓡 n)) ((1 : G), (1 : G))).symm) (p.1 + x₀, p.2 + x₀) - x₀)
      (0, 0) :=
    (hcd'.comp (0, 0) hshift).sub contDiffAt_const
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with p
  simp only [locMul, psi, psiInv, x₀, φ, Function.comp_apply,
    extChartAt_prod, PartialEquiv.prod_coe_symm, extChartAt,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
  rfl

/-- Bundled local Lie group data in chart coordinates around `0 ∈ E n`. -/
private structure LocalData (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] where
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  hmem_tgt : ∀ x ∈ closedBall (0 : E n) δ₀, x + chartAt (E n) (1 : G) 1 ∈ (chartAt (E n) (1 : G)).target
  hmem_src : ∀ x ∈ closedBall (0 : E n) δ₀, ∀ y ∈ closedBall (0 : E n) δ₀,
    psiInv (n := n) (G := G) x * psiInv (n := n) (G := G) y ∈ (chartAt (E n) (1 : G)).source
  hcd : ContDiffOn ℝ 2 (locMul (n := n) (G := G)) (closedBall (0 : E n × E n) δ₀)
  δ₁ : ℝ
  hδ₁ : 0 < δ₁
  hδ₁_le : δ₁ ≤ δ₀ / 2
  hmul_in : ∀ x ∈ closedBall (0 : E n) δ₁, ∀ y ∈ closedBall (0 : E n) δ₁,
    locMul (n := n) (G := G) (x, y) ∈ ball (0 : E n) δ₀
  δ₂ : ℝ
  hδ₂ : 0 < δ₂
  hδ₂_le : δ₂ ≤ δ₁ / 2
  hmul_in₁ : ∀ x ∈ closedBall (0 : E n) δ₂, ∀ y ∈ closedBall (0 : E n) δ₂,
    locMul (n := n) (G := G) (x, y) ∈ closedBall (0 : E n) δ₁
  L : ℝ≥0
  hL1 : (1 : ℝ) ≤ L
  hA_bound : ∀ x ∈ closedBall (0 : E n) δ₁,
    ‖fderiv ℝ (fun y => locMul (n := n) (G := G) (x, y)) 0‖ ≤ 2
  hA_lip : LipschitzOnWith L
    (fun x : E n => fderiv ℝ (fun y => locMul (n := n) (G := G) (x, y)) 0)
    (closedBall (0 : E n) δ₁)
  CR : ℝ
  hCR0 : 0 ≤ CR
  hR_fderiv : ∀ p ∈ closedBall (0 : E n × E n) δ₁,
    ‖fderiv ℝ (fun q : E n × E n => locMul (n := n) (G := G) q - (q.1 + q.2)) p‖ ≤ CR * ‖p‖
  hR_diff : ∀ p ∈ closedBall (0 : E n × E n) δ₁,
    DifferentiableAt ℝ (fun q : E n × E n => locMul (n := n) (G := G) q - (q.1 + q.2)) p

private lemma locMul_left_zero {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] {d : LocalData n G} {x : E n}
    (hx : x ∈ closedBall 0 d.δ₀) :
    locMul (n := n) (G := G) (x, 0) = x := by
  dsimp [locMul, psi]
  rw [psiInv_zero, mul_one, psiInv, (chartAt (E n) (1 : G)).right_inv (d.hmem_tgt x hx)]
  abel

private lemma locMul_zero_right {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] {d : LocalData n G} {y : E n}
    (hy : y ∈ closedBall 0 d.δ₀) :
    locMul (n := n) (G := G) (0, y) = y := by
  dsimp [locMul, psi]
  rw [psiInv_zero, one_mul, psiInv, (chartAt (E n) (1 : G)).right_inv (d.hmem_tgt y hy)]
  abel

private lemma psiInv_locMul {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] {d : LocalData n G} {x y : E n}
    (hx : x ∈ closedBall 0 d.δ₀) (hy : y ∈ closedBall 0 d.δ₀) :
    psiInv (n := n) (G := G) (locMul (n := n) (G := G) (x, y)) =
      psiInv (n := n) (G := G) x * psiInv (n := n) (G := G) y := by
  dsimp [locMul, psi, psiInv]
  rw [sub_add_cancel]
  exact (chartAt (E n) (1 : G)).left_inv (d.hmem_src x hx y hy)

private lemma locMul_assoc {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] {d : LocalData n G} {x y z : E n}
    (hx : x ∈ closedBall 0 d.δ₀) (hy : y ∈ closedBall 0 d.δ₀) (hz : z ∈ closedBall 0 d.δ₀)
    (hxy : locMul (n := n) (G := G) (x, y) ∈ closedBall 0 d.δ₀)
    (hyz : locMul (n := n) (G := G) (y, z) ∈ closedBall 0 d.δ₀) :
    locMul (n := n) (G := G) (locMul (n := n) (G := G) (x, y), z) =
      locMul (n := n) (G := G) (x, locMul (n := n) (G := G) (y, z)) := by
  show psi (n := n) (G := G) (psiInv (n := n) (G := G) (locMul (n := n) (G := G) (x, y)) * psiInv (n := n) (G := G) z) =
    psi (n := n) (G := G) (psiInv (n := n) (G := G) x * psiInv (n := n) (G := G) (locMul (n := n) (G := G) (y, z)))
  rw [psiInv_locMul (d := d) hx hy, psiInv_locMul (d := d) hy hz, mul_assoc]

private lemma exists_base_radius (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      (∀ x ∈ closedBall (0 : E n) δ₀, x + chartAt (E n) (1 : G) 1 ∈ (chartAt (E n) (1 : G)).target) ∧
      (∀ x ∈ closedBall (0 : E n) δ₀, ∀ y ∈ closedBall (0 : E n) δ₀,
        psiInv (n := n) (G := G) x * psiInv (n := n) (G := G) y ∈ (chartAt (E n) (1 : G)).source) ∧
      ContDiffOn ℝ 2 (locMul (n := n) (G := G)) (closedBall (0 : E n × E n) δ₀) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓡 n) (n := ∞)
  let φ := chartAt (E n) (1 : G)
  let x₀ : E n := φ 1
  have h1_src : (1 : G) ∈ φ.source := mem_chart_source (E n) (1 : G)
  have hx₀_tgt : x₀ ∈ φ.target := φ.map_source h1_src
  have hcd_two : ContDiffAt ℝ 2 (locMul (n := n) (G := G)) (0, 0) :=
    (contDiffAt_locMul n G).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨s_cd, hs_cd, hcd_on⟩ := hcd_two.contDiffOn (m := 2) le_rfl (by simp)
  have htgt_nhds : (fun x : E n => x + x₀) ⁻¹' φ.target ∈ 𝓝 (0 : E n) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa [x₀] using φ.open_target.mem_nhds hx₀_tgt)
  have hpsiInv_cont : ContinuousAt (psiInv (n := n) (G := G)) 0 := by
    have h1 : ContinuousAt (fun x : E n => x + x₀) 0 := continuous_id.continuousAt.add continuousAt_const
    have h2 : ContinuousAt φ.symm ((fun x : E n => x + x₀) 0) :=
      φ.continuousOn_symm.continuousAt (by simpa using φ.open_target.mem_nhds hx₀_tgt)
    exact ContinuousAt.comp (f := fun x : E n => x + x₀) (g := φ.symm) h2 h1
  have hmul_cont : ContinuousAt
      (fun p : E n × E n => psiInv (n := n) (G := G) p.1 * psiInv (n := n) (G := G) p.2) (0, 0) := by
    have h1 : ContinuousAt (fun p : E n × E n => psiInv (n := n) (G := G) p.1) (0, 0) :=
      ContinuousAt.comp (f := Prod.fst) (g := psiInv (n := n) (G := G)) hpsiInv_cont continuousAt_fst
    have h2 : ContinuousAt (fun p : E n × E n => psiInv (n := n) (G := G) p.2) (0, 0) :=
      ContinuousAt.comp (f := Prod.snd) (g := psiInv (n := n) (G := G)) hpsiInv_cont continuousAt_snd
    exact h1.mul h2
  have hsrc_pre : (fun p : E n × E n => psiInv (n := n) (G := G) p.1 * psiInv (n := n) (G := G) p.2) ⁻¹' φ.source ∈
      𝓝 ((0 : E n), (0 : E n)) :=
    hmul_cont.preimage_mem_nhds (by simpa [psiInv_zero] using φ.open_source.mem_nhds h1_src)
  have hprod_tgt : (((fun x : E n => x + x₀) ⁻¹' φ.target) ×ˢ ((fun x : E n => x + x₀) ⁻¹' φ.target)) ∈
      𝓝 ((0 : E n), (0 : E n)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod htgt_nhds htgt_nhds
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hs_cd hsrc_pre) hprod_tgt)
  set δ₀ : ℝ := r₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hr₀
  have hcb₀_sub : closedBall (0 : E n × E n) δ₀ ⊆ ball (0 : E n × E n) r₀ :=
    closedBall_subset_ball (half_lt_self hr₀)
  refine ⟨δ₀, hδ₀, ?_, ?_, ?_⟩
  · intro x hx
    exact (hr₀_sub (hcb₀_sub (show (x, (0 : E n)) ∈ closedBall 0 δ₀ by
      rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero]
      exact max_le (mem_closedBall_zero_iff.mp hx) hδ₀.le))).2.1
  · intro x hx y hy
    exact (hr₀_sub (hcb₀_sub (show (x, y) ∈ closedBall 0 δ₀ by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)))).1.2
  · exact hcd_on.mono fun p hp => (hr₀_sub (hcb₀_sub hp)).1.1

private lemma localData_derivs (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G]
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hmem_tgt : ∀ x ∈ closedBall (0 : E n) δ₀, x + chartAt (E n) (1 : G) 1 ∈ (chartAt (E n) (1 : G)).target)
    (hcd₀ : ContDiffOn ℝ 2 (locMul (n := n) (G := G)) (closedBall (0 : E n × E n) δ₀)) :
    ContDiffAt ℝ 1 (fun x : E n => fderiv ℝ (fun y => locMul (n := n) (G := G) (x, y)) 0) 0 ∧
    fderiv ℝ (fun y => locMul (n := n) (G := G) (0, y)) 0 = ContinuousLinearMap.id ℝ (E n) ∧
    ContDiffAt ℝ 1 (fderiv ℝ (fun q : E n × E n => locMul (n := n) (G := G) q - (q.1 + q.2))) (0, 0) ∧
    fderiv ℝ (fun q : E n × E n => locMul (n := n) (G := G) q - (q.1 + q.2)) (0, 0) = 0 := by
  let φ := chartAt (E n) (1 : G)
  have hcd_two : ContDiffAt ℝ 2 (locMul (n := n) (G := G)) (0, 0) :=
    (contDiffAt_locMul n G).of_le (WithTop.coe_le_coe.mpr le_top)
  have hloc0 : ∀ x ∈ closedBall (0 : E n) δ₀, locMul (n := n) (G := G) (x, 0) = x := fun x hx => by
    dsimp [locMul, psi]
    rw [psiInv_zero, mul_one, psiInv, φ.right_inv (hmem_tgt x hx)]
    abel
  have hloc0' : ∀ y ∈ closedBall (0 : E n) δ₀, locMul (n := n) (G := G) (0, y) = y := fun y hy => by
    dsimp [locMul, psi]
    rw [psiInv_zero, one_mul, psiInv, φ.right_inv (hmem_tgt y hy)]
    abel
  let A_fn : E n → E n →L[ℝ] E n := fun x => fderiv ℝ (fun y => locMul (n := n) (G := G) (x, y)) 0
  let A_alt : E n → E n →L[ℝ] E n := fun x =>
    (fderiv ℝ (locMul (n := n) (G := G)) (x, 0)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))
  have hA_eq : ∀ x ∈ ball (0 : E n) δ₀, A_fn x = A_alt x := by
    intro x hx
    have hx0 : (x, (0 : E n)) ∈ ball (0 : E n × E n) δ₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
      exact max_lt (mem_ball_zero_iff.mp hx) hδ₀
    have hdiff : DifferentiableAt ℝ (locMul (n := n) (G := G)) (x, 0) :=
      (hcd₀.contDiffAt (closedBall_mem_nhds_of_mem hx0)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun y : E n => locMul (n := n) (G := G) (x, y))
        ((fderiv ℝ (locMul (n := n) (G := G)) (x, 0)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) 0 :=
      hdiff.hasFDerivAt.comp (0 : E n) ((hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0))
    exact hcomp.fderiv
  have hA_alt_cd : ContDiffAt ℝ 1 A_alt 0 := by
    have hf : ContDiffAt ℝ 1 (fderiv ℝ (locMul (n := n) (G := G))) (0, 0) :=
      hcd_two.fderiv_right (by norm_num)
    have h0 : ContDiffAt ℝ 1 (fun x : E n => (x, (0 : E n))) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    have h1 : ContDiffAt ℝ 1 (fun x : E n => fderiv ℝ (locMul (n := n) (G := G)) (x, 0)) 0 :=
      ContDiffAt.comp (f := fun x : E n => (x, (0 : E n)))
        (g := fderiv ℝ (locMul (n := n) (G := G))) (0 : E n) hf h0
    exact ((ContinuousLinearMap.compL ℝ (E n) (E n × E n) (E n)).flip
      (ContinuousLinearMap.inr ℝ (E n) (E n))).contDiff.contDiffAt.comp 0 h1
  have hA_cd : ContDiffAt ℝ 1 A_fn 0 :=
    hA_alt_cd.congr_of_eventuallyEq (Filter.eventually_of_mem (ball_mem_nhds 0 hδ₀) hA_eq)
  have hA0 : A_fn 0 = ContinuousLinearMap.id ℝ (E n) := by
    have hev : (fun y : E n => locMul (n := n) (G := G) (0, y)) =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem (closedBall_mem_nhds 0 hδ₀) hloc0'
    exact (hev.fderiv_eq).trans fderiv_id
  let R_fn : E n × E n → E n := fun q => locMul (n := n) (G := G) q - (q.1 + q.2)
  have hR_cd2 : ContDiffAt ℝ 2 R_fn (0, 0) :=
    hcd_two.sub (contDiffAt_fst.add contDiffAt_snd)
  have hR_fderiv_cd1 : ContDiffAt ℝ 1 (fderiv ℝ R_fn) (0, 0) :=
    hR_cd2.fderiv_right (by norm_num)
  have hR_fderiv0 : fderiv ℝ R_fn (0, 0) = 0 := by
    have hdiff_m : DifferentiableAt ℝ (locMul (n := n) (G := G)) (0, 0) :=
      hcd_two.differentiableAt (by simp)
    have hsub : HasFDerivAt R_fn (fderiv ℝ (locMul (n := n) (G := G)) (0, 0) -
        (ContinuousLinearMap.fst ℝ (E n) (E n) + ContinuousLinearMap.snd ℝ (E n) (E n))) (0, 0) :=
      hdiff_m.hasFDerivAt.sub (hasFDerivAt_fst.add hasFDerivAt_snd)
    rw [hsub.fderiv]
    refine ContinuousLinearMap.ext fun p => ?_
    rcases p with ⟨u, v⟩
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply]
    have hdecomp : (u, v) = (u, (0 : E n)) + ((0 : E n), v) := by ext <;> simp
    rw [hdecomp, map_add]
    have hleft : fderiv ℝ (locMul (n := n) (G := G)) (0, 0) (u, 0) = u := by
      have h0 : HasFDerivAt (fun x : E n => (x, (0 : E n)))
          (ContinuousLinearMap.inl ℝ (E n) (E n)) (0 : E n) :=
        (hasFDerivAt_id (0 : E n)).prodMk (hasFDerivAt_const (0 : E n) (0 : E n))
      have h1 : HasFDerivAt (fun x : E n => locMul (n := n) (G := G) (x, 0))
          ((fderiv ℝ (locMul (n := n) (G := G)) (0, 0)).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) 0 :=
        HasFDerivAt.comp (f := fun x : E n => (x, (0 : E n)))
          (g := locMul (n := n) (G := G)) (0 : E n) hdiff_m.hasFDerivAt h0
      have h2 : (fun x : E n => locMul (n := n) (G := G) (x, 0)) =ᶠ[𝓝 0] id :=
        Filter.eventually_of_mem (closedBall_mem_nhds 0 hδ₀) hloc0
      have h3 := (h1.fderiv.symm.trans h2.fderiv_eq).trans fderiv_id
      simpa using congrArg (fun T : E n →L[ℝ] E n => T u) h3
    have hright : fderiv ℝ (locMul (n := n) (G := G)) (0, 0) (0, v) = v := by
      have h1 := hA_eq 0 (mem_ball_self hδ₀)
      have h2 : A_alt 0 = ContinuousLinearMap.id ℝ (E n) := h1.symm.trans hA0
      simpa [A_alt] using congrArg (fun T : E n →L[ℝ] E n => T v) h2
    rw [hleft, hright]
    simp
  exact ⟨hA_cd, hA0, hR_fderiv_cd1, hR_fderiv0⟩

private lemma exists_localData (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G] : Nonempty (LocalData n G) := by
  obtain ⟨δ₀, hδ₀, hmem_tgt, hmem_src, hcd₀⟩ := exists_base_radius n G
  obtain ⟨hA_cd, hA0, hR_fderiv_cd1, hR_fderiv0⟩ := localData_derivs n G hδ₀ hmem_tgt hcd₀
  have hcd_two : ContDiffAt ℝ 2 (locMul (n := n) (G := G)) (0, 0) :=
    (contDiffAt_locMul n G).of_le (WithTop.coe_le_coe.mpr le_top)
  let A_fn : E n → E n →L[ℝ] E n := fun x => fderiv ℝ (fun y => locMul (n := n) (G := G) (x, y)) 0
  let R_fn : E n × E n → E n := fun q => locMul (n := n) (G := G) q - (q.1 + q.2)
  obtain ⟨L₀, sL, hsL, hLip₀⟩ := hA_cd.exists_lipschitzOnWith
  obtain ⟨CR₀, sR, hsR, hLipR⟩ := hR_fderiv_cd1.exists_lipschitzOnWith
  have hloc_zero : locMul (n := n) (G := G) (0, 0) = 0 := by
    dsimp [locMul]
    rw [psiInv_zero, mul_one, psi_one]
  have hloc_cont0 : ContinuousAt (locMul (n := n) (G := G)) (0, 0) := hcd_two.continuousAt
  have hmul_ball : (locMul (n := n) (G := G)) ⁻¹' ball (0 : E n) δ₀ ∈ 𝓝 ((0 : E n), (0 : E n)) :=
    hloc_cont0.preimage_mem_nhds (by simpa [hloc_zero] using ball_mem_nhds (0 : E n) hδ₀)
  have hA_cont0 : ContinuousAt A_fn 0 := hA_cd.continuousAt
  have hA_norm2 : {x : E n | ‖A_fn x‖ ≤ 2} ∈ 𝓝 (0 : E n) := by
    have h1 : (fun x : E n => ‖A_fn x - A_fn 0‖) ⁻¹' Iio 1 ∈ 𝓝 (0 : E n) :=
      ((hA_cont0.sub continuousAt_const).norm).preimage_mem_nhds
        (by simpa [A_fn] using Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    filter_upwards [h1] with x hx
    have hA0_le : ‖A_fn 0‖ ≤ 1 := by
      change ‖fderiv ℝ (fun y => locMul (n := n) (G := G) (0, y)) 0‖ ≤ 1
      rw [hA0]; exact ContinuousLinearMap.norm_id_le
    have hlt : ‖A_fn x - A_fn 0‖ < 1 := hx
    calc ‖A_fn x‖ = ‖(A_fn x - A_fn 0) + A_fn 0‖ := by abel_nf
      _ ≤ ‖A_fn x - A_fn 0‖ + ‖A_fn 0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  -- Combine all neighborhoods to pick δ₁ > 0
  have hcomb₁ : (sL ∩ {x : E n | ‖A_fn x‖ ≤ 2}) ∈ 𝓝 (0 : E n) := Filter.inter_mem hsL hA_norm2
  obtain ⟨rA, hrA, hrA_sub⟩ := Metric.mem_nhds_iff.mp hcomb₁
  have hcomb₂ : (sR ∩ ((locMul (n := n) (G := G)) ⁻¹' ball (0 : E n) δ₀)) ∈ 𝓝 ((0 : E n), (0 : E n)) :=
    Filter.inter_mem hsR hmul_ball
  obtain ⟨rP, hrP, hrP_sub⟩ := Metric.mem_nhds_iff.mp hcomb₂
  set δ₁ : ℝ := min (min (δ₀ / 2) (rA / 2)) (rP / 2)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos hδ₀) (half_pos hrA)) (half_pos hrP)
  have hδ₁_le : δ₁ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁_lt_rA : δ₁ < rA := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrA)
  have hδ₁_lt_rP : δ₁ < rP := (min_le_right _ _).trans_lt (half_lt_self hrP)
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := hδ₁_le.trans_lt (half_lt_self hδ₀)
  -- Pick δ₂ > 0 so locMul maps closedBall 0 δ₂ × closedBall 0 δ₂ into closedBall 0 δ₁
  have hmul_cb₁ : (locMul (n := n) (G := G)) ⁻¹' ball (0 : E n) δ₁ ∈ 𝓝 ((0 : E n), (0 : E n)) :=
    hloc_cont0.preimage_mem_nhds (by simpa [hloc_zero] using ball_mem_nhds (0 : E n) hδ₁)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hmul_cb₁
  set δ₂ : ℝ := min (δ₁ / 2) (r₂ / 2)
  have hδ₂ : 0 < δ₂ := lt_min (half_pos hδ₁) (half_pos hr₂)
  have hδ₂_le : δ₂ ≤ δ₁ / 2 := min_le_left _ _
  have hδ₂_lt_r₂ : δ₂ < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂)
  refine ⟨{
    δ₀ := δ₀
    hδ₀ := hδ₀
    hmem_tgt := hmem_tgt
    hmem_src := hmem_src
    hcd := hcd₀
    δ₁ := δ₁
    hδ₁ := hδ₁
    hδ₁_le := hδ₁_le
    hmul_in := fun x hx y hy =>
      (hrP_sub (show (x, y) ∈ ball (0 : E n × E n) rP by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt ((mem_closedBall_zero_iff.mp hx).trans_lt hδ₁_lt_rP)
          ((mem_closedBall_zero_iff.mp hy).trans_lt hδ₁_lt_rP))).2
    δ₂ := δ₂
    hδ₂ := hδ₂
    hδ₂_le := hδ₂_le
    hmul_in₁ := fun x hx y hy =>
      ball_subset_closedBall (hr₂_sub (show (x, y) ∈ ball (0 : E n × E n) r₂ by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt ((mem_closedBall_zero_iff.mp hx).trans_lt hδ₂_lt_r₂)
          ((mem_closedBall_zero_iff.mp hy).trans_lt hδ₂_lt_r₂)))
    L := max L₀ 1
    hL1 := by exact_mod_cast le_max_right L₀ 1
    hA_bound := fun x hx =>
      (hrA_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hδ₁_lt_rA))).2
    hA_lip := (hLip₀.mono fun x hx =>
      (hrA_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hδ₁_lt_rA))).1).weaken (le_max_left L₀ 1)
    CR := (CR₀ : ℝ)
    hCR0 := CR₀.coe_nonneg
    hR_fderiv := fun p hp => by
      have hp_sR : p ∈ sR := (hrP_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp).trans_lt hδ₁_lt_rP))).1
      have h0_sR : (0 : E n × E n) ∈ sR := (hrP_sub (mem_ball_self hrP)).1
      have hlip := hLipR.norm_sub_le hp_sR h0_sR
      have hR0 : fderiv ℝ R_fn 0 = 0 := hR_fderiv0
      simpa [R_fn, hR0] using hlip
    hR_diff := fun p hp => by
      have hp_ball : p ∈ ball (0 : E n × E n) δ₀ :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp).trans_lt hδ₁_lt_δ₀)
      have hpd : DifferentiableAt ℝ (locMul (n := n) (G := G)) p :=
        (hcd₀.contDiffAt (closedBall_mem_nhds_of_mem hp_ball)).differentiableAt (by simp)
      exact hpd.sub (differentiableAt_fst.add differentiableAt_snd)
  }⟩

/-- Left-invariant vector field matrix `A(x) = D_2 locMul(x, 0)`. -/
private noncomputable def A {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (E n) G] (x : E n) : E n →L[ℝ] E n :=
  fderiv ℝ (fun y => locMul (n := n) (G := G) (x, y)) 0

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  [ChartedSpace (E n) G] [LieGroup (𝓡 n) ∞ G]

private lemma A_zero (d : LocalData n G) : A (n := n) (G := G) 0 = ContinuousLinearMap.id ℝ (E n) := by
  have hev : (fun y : E n => locMul (n := n) (G := G) (0, y)) =ᶠ[𝓝 0] id :=
    Filter.eventually_of_mem (closedBall_mem_nhds 0 d.hδ₀) (fun y hy => locMul_zero_right (d := d) hy)
  exact (hev.fderiv_eq).trans fderiv_id

private lemma A_sub_id_norm_le (d : LocalData n G) {x : E n} (hx : x ∈ closedBall 0 d.δ₁) :
    ‖A (n := n) (G := G) x - ContinuousLinearMap.id ℝ (E n)‖ ≤ (d.L : ℝ) * ‖x‖ := by
  have h := d.hA_lip.norm_sub_le hx (mem_closedBall_self d.hδ₁.le)
  change ‖A (n := n) (G := G) x - A (n := n) (G := G) 0‖ ≤ (d.L : ℝ) * ‖x - 0‖ at h
  rwa [A_zero d, sub_zero] at h

/-- Left-invariance identity: `D_2 locMul(x, y) (A y v) = A (locMul (x, y)) v`. -/
private lemma fderiv_locMul_A (d : LocalData n G) {x y : E n}
    (hx : x ∈ closedBall 0 d.δ₁) (hy : y ∈ closedBall 0 d.δ₁) (v : E n) :
    fderiv ℝ (fun z => locMul (n := n) (G := G) (x, z)) y (A (n := n) (G := G) y v) =
      A (n := n) (G := G) (locMul (n := n) (G := G) (x, y)) v := by
  have hδ₁_lt : d.δ₁ < d.δ₀ := d.hδ₁_le.trans_lt (half_lt_self d.hδ₀)
  have hx₀ : x ∈ closedBall 0 d.δ₀ := closedBall_subset_closedBall hδ₁_lt.le hx
  have hy₀ : y ∈ closedBall 0 d.δ₀ := closedBall_subset_closedBall hδ₁_lt.le hy
  have hxy_ball : locMul (n := n) (G := G) (x, y) ∈ ball 0 d.δ₀ := d.hmul_in x hx y hy
  have hxy₀ : locMul (n := n) (G := G) (x, y) ∈ closedBall 0 d.δ₀ := ball_subset_closedBall hxy_ball
  have hy_ball : y ∈ ball (0 : E n) d.δ₀ := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hδ₁_lt)
  have hx_ball : x ∈ ball (0 : E n) d.δ₀ := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hδ₁_lt)
  have hy0_ball : (y, (0 : E n)) ∈ ball (0 : E n × E n) d.δ₀ := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero]
    exact max_lt (mem_ball_zero_iff.mp hy_ball) d.hδ₀
  have hxy_prod_ball : (x, y) ∈ ball (0 : E n × E n) d.δ₀ := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hx_ball) (mem_ball_zero_iff.mp hy_ball)
  -- Associativity holds near u = 0
  have hcont_my : ContinuousAt (fun u : E n => locMul (n := n) (G := G) (y, u)) 0 := by
    have hdiff : DifferentiableAt ℝ (locMul (n := n) (G := G)) (y, 0) :=
      (d.hcd.contDiffAt (closedBall_mem_nhds_of_mem hy0_ball)).differentiableAt (by simp)
    exact (hdiff.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
  have hmy0 : locMul (n := n) (G := G) (y, 0) = y := locMul_left_zero (d := d) hy₀
  have hnhds_u : {u : E n | u ∈ closedBall 0 d.δ₀ ∧ locMul (n := n) (G := G) (y, u) ∈ closedBall 0 d.δ₀} ∈ 𝓝 (0 : E n) := by
    refine Filter.inter_mem (closedBall_mem_nhds 0 d.hδ₀) ?_
    exact hcont_my.preimage_mem_nhds (by rw [hmy0]; exact closedBall_mem_nhds_of_mem hy_ball)
  have heq_ev : (fun u : E n => locMul (n := n) (G := G) (x, locMul (n := n) (G := G) (y, u))) =ᶠ[𝓝 0]
      (fun u : E n => locMul (n := n) (G := G) (locMul (n := n) (G := G) (x, y), u)) := by
    filter_upwards [hnhds_u] with u ⟨hu₀, hyu₀⟩
    exact (locMul_assoc (d := d) hx₀ hy₀ hu₀ hxy₀ hyu₀).symm
  have hdiff_x : DifferentiableAt ℝ (fun z : E n => locMul (n := n) (G := G) (x, z)) y := by
    have hdiff : DifferentiableAt ℝ (locMul (n := n) (G := G)) (x, y) :=
      (d.hcd.contDiffAt (closedBall_mem_nhds_of_mem hxy_prod_ball)).differentiableAt (by simp)
    exact hdiff.comp y (differentiableAt_const x |>.prodMk (differentiableAt_id))
  have hdiff_y : DifferentiableAt ℝ (fun u : E n => locMul (n := n) (G := G) (y, u)) 0 := by
    have hdiff : DifferentiableAt ℝ (locMul (n := n) (G := G)) (y, 0) :=
      (d.hcd.contDiffAt (closedBall_mem_nhds_of_mem hy0_ball)).differentiableAt (by simp)
    exact hdiff.comp 0 (differentiableAt_const y |>.prodMk (differentiableAt_id))
  have hcomp_deriv : HasFDerivAt (fun u : E n => locMul (n := n) (G := G) (x, locMul (n := n) (G := G) (y, u)))
      ((fderiv ℝ (fun z => locMul (n := n) (G := G) (x, z)) y).comp (A (n := n) (G := G) y)) 0 := by
    have h1 := hdiff_x.hasFDerivAt
    rw [← hmy0] at h1
    exact (h1.comp (0 : E n) hdiff_y.hasFDerivAt).congr_fderiv (by rw [hmy0])
  have hfderiv_eq := hcomp_deriv.fderiv.symm.trans heq_ev.fderiv_eq
  simpa [A] using congrArg (fun T : E n →L[ℝ] E n => T v) hfderiv_eq

/-- Remainder `R(p) = locMul p - (p.1 + p.2)` Lipschitz bound on `closedBall 0 r`. -/
private lemma rem_lip_bound (d : LocalData n G) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ d.δ₁)
    {p q : E n × E n} (hp : p ∈ closedBall 0 r) (hq : q ∈ closedBall 0 r) :
    ‖(locMul (n := n) (G := G) p - (p.1 + p.2)) - (locMul (n := n) (G := G) q - (q.1 + q.2))‖ ≤
      (d.CR * r) * ‖p - q‖ := by
  refine (convex_closedBall (0 : E n × E n) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => d.hR_diff z (closedBall_subset_closedBall hr hz))
    (fun z hz => ?_) hq hp
  have hz₁ : z ∈ closedBall 0 d.δ₁ := closedBall_subset_closedBall hr hz
  calc ‖fderiv ℝ (fun q => locMul (n := n) (G := G) q - (q.1 + q.2)) z‖
      ≤ d.CR * ‖z‖ := d.hR_fderiv z hz₁
    _ ≤ d.CR * r := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) d.hCR0

private lemma rem_quad_bound (d : LocalData n G) {p : E n × E n} (hp : p ∈ closedBall 0 d.δ₁) :
    ‖locMul (n := n) (G := G) p - (p.1 + p.2)‖ ≤ d.CR * ‖p‖ ^ 2 := by
  have hp_norm : ‖p‖ ≤ d.δ₁ := mem_closedBall_zero_iff.mp hp
  have h := rem_lip_bound d (norm_nonneg p) hp_norm (mem_closedBall_zero_iff.mpr le_rfl)
    (mem_closedBall_self (norm_nonneg p))
  have h0 : locMul (n := n) (G := G) 0 = 0 :=
    locMul_left_zero (d := d) (mem_closedBall_self d.hδ₀.le)
  simpa [h0, sq, mul_assoc] using h

end LocalLieGroup

section ExponentialMap

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]

private noncomputable def r0 (d : LocalData n G) : ℝ :=
  min (d.δ₂ / 4) (1 / (10 * (d.L : ℝ)))

private lemma r0_pos (d : LocalData n G) : 0 < r0 d := by
  have hL : (0 : ℝ) < d.L := lt_of_lt_of_le zero_lt_one d.hL1
  exact lt_min (by linarith [d.hδ₂]) (by positivity)

private lemma r0_le_δ₂_div4 (d : LocalData n G) : r0 d ≤ d.δ₂ / 4 := min_le_left _ _
private lemma r0_le_δ₁_div8 (d : LocalData n G) : r0 d ≤ d.δ₁ / 8 := by
  linarith [r0_le_δ₂_div4 d, d.hδ₂_le]
private lemma L_mul_r0_le (d : LocalData n G) : (d.L : ℝ) * r0 d ≤ 1 / 10 := by
  have hL : (0 : ℝ) < d.L := lt_of_lt_of_le zero_lt_one d.hL1
  have h : r0 d ≤ 1 / (10 * (d.L : ℝ)) := min_le_right _ _
  calc (d.L : ℝ) * r0 d ≤ (d.L : ℝ) * (1 / (10 * (d.L : ℝ))) :=
        mul_le_mul_of_nonneg_left h hL.le
    _ = 1 / 10 := by field_simp [hL.ne']

/-- Picard-Lindelöf hypothesis for `y' = A(y)(v)` on `[-1, 1]` for `‖v‖ ≤ r0 d`. -/
private lemma isPicard_leftInv (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d)) :
    IsPicardLindelof (fun _ (x : E n) => A (n := n) (G := G) x v)
      (tmin := -1) (tmax := 1) ⟨0, by norm_num⟩ (0 : E n)
      ⟨d.δ₁, d.hδ₁.le⟩ ⟨d.δ₁ / 2, (half_pos d.hδ₁).le⟩
      ⟨2 * r0 d, (mul_pos two_pos (r0_pos d)).le⟩
      ⟨(d.L : ℝ) * r0 d, mul_nonneg d.L.coe_nonneg (r0_pos d).le⟩ := by
  have hv_norm : ‖v‖ ≤ r0 d := mem_closedBall_zero_iff.mp hv
  refine IsPicardLindelof.of_time_independent ?_ ?_ ?_
  · intro x hx
    calc ‖A (n := n) (G := G) x v‖ ≤ ‖A (n := n) (G := G) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * r0 d := mul_le_mul (d.hA_bound x hx) hv_norm (norm_nonneg v) zero_le_two
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖A (n := n) (G := G) x v - A (n := n) (G := G) y v‖
        = ‖(A (n := n) (G := G) x - A (n := n) (G := G) y) v‖ := by simp
      _ ≤ ‖A (n := n) (G := G) x - A (n := n) (G := G) y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((d.L : ℝ) * ‖x - y‖) * r0 d :=
          mul_le_mul (d.hA_lip.norm_sub_le hx hy) hv_norm (norm_nonneg v)
            (mul_nonneg d.L.coe_nonneg (norm_nonneg _))
      _ = ((d.L : ℝ) * r0 d) * ‖x - y‖ := by ring
  · change (2 * r0 d) * max ((1 : ℝ) - 0) (0 - (-1)) ≤ d.δ₁ - d.δ₁ / 2
    have hmax : max ((1 : ℝ) - 0) (0 - (-1)) = 1 := by norm_num
    rw [hmax, mul_one]
    linarith [r0_le_δ₁_div8 d, d.hδ₁]

/-- Local integral curve `γ_v : ℝ → E n` solving `γ'(t) = A(γ(t)) v, γ(0) = 0` on `[-1, 1]`. -/
private noncomputable def flowCurve (d : LocalData n G) (v : E n) : ℝ → E n := by
  classical
  exact if hv : v ∈ closedBall 0 (r0 d) then
    ((ODE.FunSpace.exists_isFixedPt_next
      (isPicard_leftInv d hv) (mem_closedBall_self (half_pos d.hδ₁).le)).choose).compProj
  else 0

private lemma flowCurve_spec (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d)) :
    flowCurve d v 0 = 0 ∧
    ContinuousOn (flowCurve d v) (Icc (-1) 1) ∧
    (∀ t ∈ Icc (-1) 1, flowCurve d v t ∈ closedBall 0 d.δ₁) ∧
    (∀ t ∈ Icc (-1) 1, flowCurve d v t = ∫ τ in (0 : ℝ)..t, A (n := n) (G := G) (flowCurve d v τ) v) ∧
    (∀ t ∈ Icc (-1) 1, HasDerivWithinAt (flowCurve d v) (A (n := n) (G := G) (flowCurve d v t) v) (Icc (-1) 1) t) := by
  classical
  have hdef : flowCurve d v =
      ((ODE.FunSpace.exists_isFixedPt_next
        (isPicard_leftInv d hv) (mem_closedBall_self (half_pos d.hδ₁).le)).choose).compProj := by
    simp [flowCurve, hv]
  set α := (ODE.FunSpace.exists_isFixedPt_next
    (isPicard_leftInv d hv) (mem_closedBall_self (half_pos d.hδ₁).le)).choose
  have hfix : Function.IsFixedPt (ODE.FunSpace.next (isPicard_leftInv d hv)
      (mem_closedBall_self (half_pos d.hδ₁).le)) α :=
    (ODE.FunSpace.exists_isFixedPt_next
      (isPicard_leftInv d hv) (mem_closedBall_self (half_pos d.hδ₁).le)).choose_spec
  have hcont : ContinuousOn (flowCurve d v) (Icc (-1) 1) := by
    rw [hdef]; exact α.continuous_compProj.continuousOn
  have hmem : ∀ t ∈ Icc (-1) 1, flowCurve d v t ∈ closedBall 0 d.δ₁ := by
    intro t _
    rw [hdef]
    exact α.compProj_mem_closedBall (isPicard_leftInv d hv).mul_max_le
  have hpic : ∀ t ∈ Icc (-1) 1, flowCurve d v t = ODE.picard (fun _ x => A (n := n) (G := G) x v) 0 0 (flowCurve d v) t := by
    intro t ht
    rw [hdef, α.compProj_of_mem ht]
    exact (ODE.FunSpace.isFixedPt_next_iff (isPicard_leftInv d hv)
      (mem_closedBall_self (half_pos d.hδ₁).le)).mp hfix ⟨t, ht⟩
  have h0 : flowCurve d v 0 = 0 := by
    have := hpic 0 (by norm_num)
    simpa [ODE.picard_apply₀] using this
  have hint : ∀ t ∈ Icc (-1) 1, flowCurve d v t = ∫ τ in (0 : ℝ)..t, A (n := n) (G := G) (flowCurve d v τ) v := by
    intro t ht
    simpa [ODE.picard_apply] using hpic t ht
  have hderiv : ∀ t ∈ Icc (-1) 1, HasDerivWithinAt (flowCurve d v) (A (n := n) (G := G) (flowCurve d v t) v) (Icc (-1) 1) t := by
    intro t ht
    have hunc : ContinuousOn (Function.uncurry (fun (_ : ℝ) (x : E n) => A (n := n) (G := G) x v))
        (Icc (-1 : ℝ) 1 ×ˢ closedBall 0 d.δ₁) :=
      (isPicard_leftInv d hv).continuousOn_uncurry
    have hd_pic := ODE.hasDerivWithinAt_picard_Icc (t₀ := (0 : ℝ)) (by norm_num) hunc hcont hmem 0 ht
    exact hd_pic.congr (fun s hs => hpic s hs) (hpic t ht)
  exact ⟨h0, hcont, hmem, hint, hderiv⟩

private lemma flowCurve_norm_le (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d))
    {t : ℝ} (ht : t ∈ Icc (-1) 1) : ‖flowCurve d v t‖ ≤ 2 * ‖v‖ * |t| := by
  obtain ⟨-, -, hmem, hint, -⟩ := flowCurve_spec d hv
  rw [hint t ht]
  have hbd : ∀ τ ∈ uIoc (0 : ℝ) t, ‖A (n := n) (G := G) (flowCurve d v τ) v‖ ≤ 2 * ‖v‖ := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc (-1 : ℝ) 1 := (uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) ht)) hτ
    calc ‖A (n := n) (G := G) (flowCurve d v τ) v‖
        ≤ ‖A (n := n) (G := G) (flowCurve d v τ)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right (d.hA_bound _ (hmem τ hτ_icc)) (norm_nonneg v)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using h

private lemma flowCurve_mem_δ₂ (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d))
    {t : ℝ} (ht : t ∈ Icc (-1) 1) : flowCurve d v t ∈ closedBall 0 d.δ₂ := by
  rw [mem_closedBall_zero_iff]
  have h1 := flowCurve_norm_le d hv ht
  have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
  have hvn : ‖v‖ ≤ r0 d := mem_closedBall_zero_iff.mp hv
  calc ‖flowCurve d v t‖ ≤ 2 * ‖v‖ * |t| := h1
    _ ≤ 2 * r0 d * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hvn zero_le_two) habs (abs_nonneg t)
          (mul_nonneg zero_le_two (r0_pos d).le)
    _ ≤ d.δ₂ := by linarith [r0_le_δ₂_div4 d, d.hδ₂]

/-- Two-sided ODE uniqueness on `Icc a b` for `y' = A(y) v` inside `closedBall 0 d.δ₁`. -/
private lemma ode_unique_Icc (d : LocalData n G) {v : E n} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {f g : ℝ → E n}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfm : ∀ t ∈ Icc a b, f t ∈ closedBall 0 d.δ₁)
    (hgm : ∀ t ∈ Icc a b, g t ∈ closedBall 0 d.δ₁)
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f (A (n := n) (G := G) (f t) v) (Icc a b) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivWithinAt g (A (n := n) (G := G) (g t) v) (Icc a b) t)
    (hinit : f t₀ = g t₀) :
    ∀ t ∈ Icc a b, f t = g t := by
  set K : ℝ≥0 := ⟨(d.L : ℝ) * ‖v‖, mul_nonneg d.L.coe_nonneg (norm_nonneg v)⟩
  have hlip : LipschitzOnWith K (fun x : E n => A (n := n) (G := G) x v) (closedBall 0 d.δ₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖A (n := n) (G := G) x v - A (n := n) (G := G) y v‖
        = ‖(A (n := n) (G := G) x - A (n := n) (G := G) y) v‖ := by simp
      _ ≤ ‖A (n := n) (G := G) x - A (n := n) (G := G) y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((d.L : ℝ) * ‖x - y‖) * ‖v‖ := mul_le_mul_of_nonneg_right (d.hA_lip.norm_sub_le hx hy) (norm_nonneg v)
      _ = (K : ℝ) * ‖x - y‖ := by
          have hK : (K : ℝ) = (d.L : ℝ) * ‖v‖ := rfl
          rw [hK]; ring
  intro t ht
  rcases le_total t₀ t with hge | hle
  · -- Forward on [t₀, b]
    have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc ht₀.1 le_rfl
    have hd := dist_le_of_trajectories_ODE_of_mem (a := t₀) (b := b) (K := K) (δ := 0)
      (v := fun _ x => A (n := n) (G := G) x v) (s := fun _ => closedBall 0 d.δ₁)
      (fun _ _ => hlip)
      (hf.mono hsub)
      (fun s hs => by
        have hs' : s ∈ Icc a b := hsub (Ico_subset_Icc_self hs)
        have hnhds : Icc a b ∈ 𝓝[Ici s] s :=
          Filter.mem_of_superset (Ico_mem_nhdsGE hs.2)
            fun u hu => ⟨ht₀.1.trans (hs.1.trans hu.1), hu.2.le⟩
        exact (hf' s hs').mono_of_mem_nhdsWithin hnhds)
      (fun s hs => hfm s (hsub (Ico_subset_Icc_self hs)))
      (hg.mono hsub)
      (fun s hs => by
        have hs' : s ∈ Icc a b := hsub (Ico_subset_Icc_self hs)
        have hnhds : Icc a b ∈ 𝓝[Ici s] s :=
          Filter.mem_of_superset (Ico_mem_nhdsGE hs.2)
            fun u hu => ⟨ht₀.1.trans (hs.1.trans hu.1), hu.2.le⟩
        exact (hg' s hs').mono_of_mem_nhdsWithin hnhds)
      (fun s hs => hgm s (hsub (Ico_subset_Icc_self hs)))
      (by simp [hinit])
      t ⟨hge, ht.2⟩
    simpa using hd
  · -- Backward on [a, t₀]: reparametrize s ↦ t₀ - s on [0, t₀ - a]
    let fB : ℝ → E n := fun s => f (t₀ - s)
    let gB : ℝ → E n := fun s => g (t₀ - s)
    have hlip_neg : LipschitzOnWith K (fun x : E n => -(A (n := n) (G := G) x v)) (closedBall 0 d.δ₁) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simpa [dist_neg_neg] using hlip.dist_le_mul x hx y hy
    have hmap : MapsTo (fun s : ℝ => t₀ - s) (Icc 0 (t₀ - a)) (Icc a b) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    have hrev_deriv : ∀ {h : ℝ → E n},
        (∀ u ∈ Icc a b, HasDerivWithinAt h (A (n := n) (G := G) (h u) v) (Icc a b) u) →
        ∀ s ∈ Ico 0 (t₀ - a),
          HasDerivWithinAt (fun u => h (t₀ - u)) (-(A (n := n) (G := G) (h (t₀ - s)) v)) (Ici s) s := by
      intro h hh' s hs
      have hu : t₀ - s ∈ Icc a b := hmap (Ico_subset_Icc_self hs)
      have hnhds : (fun u : ℝ => t₀ - u) ⁻¹' Icc a b ∈ 𝓝[Ici s] s :=
        Filter.mem_of_superset (Ico_mem_nhdsGE hs.2)
          fun u hu' => hmap ⟨hs.1.trans hu'.1, hu'.2.le⟩
      have h1' : HasDerivWithinAt (fun u : ℝ => t₀ - u) (-1) ((fun u => t₀ - u) ⁻¹' Icc a b) s :=
        ((hasDerivAt_const s t₀).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv (by ring)
      have h2' := (hh' (t₀ - s) hu).scomp s h1' (fun _ hu' => hu')
      have h3 := h2'.mono_of_mem_nhdsWithin hnhds
      exact h3.congr_deriv (neg_one_smul ℝ _)
    have hd := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := t₀ - a) (K := K) (δ := 0)
      (v := fun _ x => -(A (n := n) (G := G) x v)) (s := fun _ => closedBall 0 d.δ₁)
      (fun _ _ => hlip_neg)
      (hf.comp (continuous_const.sub continuous_id).continuousOn hmap)
      (hrev_deriv hf')
      (fun s hs => hfm (t₀ - s) (hmap (Ico_subset_Icc_self hs)))
      (hg.comp (continuous_const.sub continuous_id).continuousOn hmap)
      (hrev_deriv hg')
      (fun s hs => hgm (t₀ - s) (hmap (Ico_subset_Icc_self hs)))
      (by simp [fB, gB, hinit])
      (t₀ - t) ⟨by linarith, by linarith [ht.1]⟩
    have hzero : dist (f t) (g t) ≤ 0 := by simpa [fB, gB] using hd
    exact dist_le_zero.mp hzero

private lemma flowCurve_zero (d : LocalData n G) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    flowCurve d 0 t = 0 := by
  have h := flowCurve_norm_le d (mem_closedBall_self (r0_pos d).le) ht
  simp only [norm_zero, mul_zero, zero_mul] at h
  exact norm_le_zero_iff.mp h

/-- Scaling invariance: `flowCurve d (c • v) t = flowCurve d v (c * t)` for `|c| ≤ 1`. -/
private lemma flowCurve_smul (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d))
    {c : ℝ} (hc : c ∈ Icc (-1) 1) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    flowCurve d (c • v) t = flowCurve d v (c * t) := by
  have hcv : c • v ∈ closedBall 0 (r0 d) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    have habs : |c| ≤ 1 := abs_le.mpr hc
    calc |c| * ‖v‖ ≤ 1 * r0 d := mul_le_mul habs (mem_closedBall_zero_iff.mp hv) (norm_nonneg v) zero_le_one
      _ = r0 d := one_mul _
  obtain ⟨h0_cv, hcont_cv, hmem_cv, -, hderiv_cv⟩ := flowCurve_spec d hcv
  obtain ⟨h0_v, hcont_v, hmem_v, -, hderiv_v⟩ := flowCurve_spec d hv
  have hmap : MapsTo (fun s : ℝ => c * s) (Icc (-1) 1) (Icc (-1) 1) := by
    intro s hs
    have h1 : |c * s| ≤ 1 := by
      rw [abs_mul]
      calc |c| * |s| ≤ 1 * 1 := mul_le_mul (abs_le.mpr hc) (abs_le.mpr hs) (abs_nonneg s) zero_le_one
        _ = 1 := one_mul 1
    exact abs_le.mp h1
  refine ode_unique_Icc d (a := -1) (b := 1) (t₀ := 0) (by norm_num)
    hcont_cv
    (hcont_v.comp (continuous_const.mul continuous_id).continuousOn hmap)
    hmem_cv
    (fun s hs => hmem_v (c * s) (hmap hs))
    hderiv_cv
    (fun s hs => by
      have h1 : HasDerivWithinAt (fun u : ℝ => c * u) c (Icc (-1) 1) s :=
        ((hasDerivAt_id s).const_mul c).hasDerivWithinAt.congr_deriv (mul_one c)
      have h2 := (hderiv_v (c * s) (hmap hs)).scomp s h1 hmap
      exact h2.congr_deriv (map_smul _ c v).symm)
    (by simp [h0_cv, h0_v]) t ht

/-- Local additivity: `locMul (γ_v s, γ_v t) = γ_v (s + t)` whenever `s, t, s + t ∈ [-1, 1]`. -/
private lemma flowCurve_add (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d))
    {s t : ℝ} (hs : s ∈ Icc (-1) 1) (ht : t ∈ Icc (-1) 1) (hst : s + t ∈ Icc (-1) 1) :
    locMul (n := n) (G := G) (flowCurve d v s, flowCurve d v t) = flowCurve d v (s + t) := by
  obtain ⟨h0_v, hcont_v, hmem_v, -, hderiv_v⟩ := flowCurve_spec d hv
  let a : ℝ := max (-1) (-1 - s)
  let b : ℝ := min 1 (1 - s)
  have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨max_le (by norm_num) (by linarith [hs.1]),
    le_min (by norm_num) (by linarith [hs.2])⟩
  have ht_ab : t ∈ Icc a b := ⟨max_le ht.1 (by linarith [hst.1]), le_min ht.2 (by linarith [hst.2])⟩
  have hab_sub : Icc a b ⊆ Icc (-1) 1 := fun u hu =>
    ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
  have hab_shift : MapsTo (fun u : ℝ => s + u) (Icc a b) (Icc (-1) 1) := fun u hu =>
    ⟨by linarith [(le_max_right (-1) (-1 - s)).trans hu.1],
     by linarith [hu.2.trans (min_le_right 1 (1 - s))]⟩
  have hδ₁_lt : d.δ₁ < d.δ₀ := d.hδ₁_le.trans_lt (half_lt_self d.hδ₀)
  have hgs_δ₂ : flowCurve d v s ∈ closedBall 0 d.δ₂ := flowCurve_mem_δ₂ d hv hs
  have hgs_δ₁ : flowCurve d v s ∈ closedBall 0 d.δ₁ :=
    closedBall_subset_closedBall (d.hδ₂_le.trans (half_le_self d.hδ₁.le)) hgs_δ₂
  have hgs_δ₀ : flowCurve d v s ∈ closedBall 0 d.δ₀ :=
    closedBall_subset_closedBall hδ₁_lt.le hgs_δ₁
  have hdiff_L : ∀ y ∈ closedBall 0 d.δ₁,
      DifferentiableAt ℝ (fun z => locMul (n := n) (G := G) (flowCurve d v s, z)) y := by
    intro y hy
    have hdiff : DifferentiableAt ℝ (locMul (n := n) (G := G)) (flowCurve d v s, y) :=
      (d.hcd.contDiffAt (closedBall_mem_nhds_of_mem (by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt ((mem_closedBall_zero_iff.mp hgs_δ₁).trans_lt hδ₁_lt)
          ((mem_closedBall_zero_iff.mp hy).trans_lt hδ₁_lt)))).differentiableAt (by simp)
    exact hdiff.comp y ((differentiableAt_const _).prodMk differentiableAt_id)
  refine ode_unique_Icc d (a := a) (b := b) (t₀ := 0) h0_ab
    (fun u hu => (hdiff_L _ (hmem_v u (hab_sub hu))).continuousAt.comp_continuousWithinAt
      ((hcont_v.mono hab_sub) u hu))
    (hcont_v.comp (continuous_const.add continuous_id).continuousOn hab_shift)
    (fun u hu => d.hmul_in₁ _ hgs_δ₂ _ (flowCurve_mem_δ₂ d hv (hab_sub hu)))
    (fun u hu => hmem_v (s + u) (hab_shift hu))
    (fun u hu => by
      have hu1 := hab_sub hu
      have h1 := (hdiff_L _ (hmem_v u hu1)).hasFDerivAt.comp_hasDerivWithinAt u ((hderiv_v u hu1).mono hab_sub)
      rwa [fderiv_locMul_A d hgs_δ₁ (hmem_v u hu1) v] at h1)
    (fun u hu => by
      have h1 : HasDerivWithinAt (fun w : ℝ => s + w) 1 (Icc a b) u :=
        ((hasDerivAt_id u).const_add s).hasDerivWithinAt
      have h2 := (hderiv_v (s + u) (hab_shift hu)).scomp u h1 hab_shift
      exact h2.congr_deriv (one_smul ℝ _))
    (by simp [h0_v, locMul_left_zero (d := d) hgs_δ₀]) t ht_ab

/-- 4-line contraction bound on `v ↦ flowCurve d v 1 - v`. -/
private lemma flowCurve_sub_id_lip (d : LocalData n G) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ r0 d)
    {v₁ v₂ : E n} (hv₁ : v₁ ∈ closedBall 0 ε) (hv₂ : v₂ ∈ closedBall 0 ε) :
    ‖(flowCurve d v₁ 1 - v₁) - (flowCurve d v₂ 1 - v₂)‖ ≤ (4 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ := by
  have hv₁' : v₁ ∈ closedBall 0 (r0 d) := closedBall_subset_closedBall hε hv₁
  have hv₂' : v₂ ∈ closedBall 0 (r0 d) := closedBall_subset_closedBall hε hv₂
  obtain ⟨-, hcont₁, hmem₁, hint₁, -⟩ := flowCurve_spec d hv₁'
  obtain ⟨-, hcont₂, hmem₂, hint₂, -⟩ := flowCurve_spec d hv₂'
  have hdiff_cont : ContinuousOn (fun t : ℝ => ‖flowCurve d v₁ t - flowCurve d v₂ t‖) (Icc 0 1) :=
    ((hcont₁.mono (Icc_subset_Icc (by norm_num) le_rfl)).sub
      (hcont₂.mono (Icc_subset_Icc (by norm_num) le_rfl))).norm
  obtain ⟨tMax, htMax, hMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hdiff_cont
  set M : ℝ := ‖flowCurve d v₁ tMax - flowCurve d v₂ tMax‖
  have hM_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖flowCurve d v₁ t - flowCurve d v₂ t‖ ≤ M := fun t ht => hMax ht
  have hLε : (d.L : ℝ) * ε ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_left hε d.L.coe_nonneg).trans (L_mul_r0_le d)
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(flowCurve d v₁ t - flowCurve d v₂ t) - t • (v₁ - v₂)‖ ≤
        (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * M := by
    intro t ht
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hsub_eq : (flowCurve d v₁ t - flowCurve d v₂ t) - t • (v₁ - v₂) =
        ∫ τ in (0 : ℝ)..t,
          ((A (n := n) (G := G) (flowCurve d v₁ τ) - ContinuousLinearMap.id ℝ (E n)) (v₁ - v₂) +
           (A (n := n) (G := G) (flowCurve d v₁ τ) - A (n := n) (G := G) (flowCurve d v₂ τ)) v₂) := by
      have hi₁ : IntervalIntegrable (fun τ => A (n := n) (G := G) (flowCurve d v₁ τ) v₁) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        have h1 : ContinuousOn (fun τ => A (n := n) (G := G) (flowCurve d v₁ τ)) (uIcc 0 t) :=
          d.hA_lip.continuousOn.comp (hcont₁.mono (uIcc_subset_Icc (by norm_num) ht1))
            (fun τ hτ => hmem₁ τ ((uIcc_subset_Icc (by norm_num) ht1) hτ))
        exact h1.clm_apply continuousOn_const
      have hi₂ : IntervalIntegrable (fun τ => A (n := n) (G := G) (flowCurve d v₂ τ) v₂) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        have h2 : ContinuousOn (fun τ => A (n := n) (G := G) (flowCurve d v₂ τ)) (uIcc 0 t) :=
          d.hA_lip.continuousOn.comp (hcont₂.mono (uIcc_subset_Icc (by norm_num) ht1))
            (fun τ hτ => hmem₂ τ ((uIcc_subset_Icc (by norm_num) ht1) hτ))
        exact h2.clm_apply continuousOn_const
      have hi₃ : IntervalIntegrable (fun _ : ℝ => v₁ - v₂) volume 0 t := intervalIntegrable_const
      rw [hint₁ t ht1, hint₂ t ht1, ← intervalIntegral.integral_sub hi₁ hi₂]
      have htsm : t • (v₁ - v₂) = ∫ _ in (0 : ℝ)..t, (v₁ - v₂) := by
        rw [intervalIntegral.integral_const, sub_zero]
      rw [htsm, ← intervalIntegral.integral_sub (hi₁.sub hi₂) hi₃]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub]
      abel
    rw [hsub_eq]
    have hbd : ∀ τ ∈ uIoc (0 : ℝ) t,
        ‖(A (n := n) (G := G) (flowCurve d v₁ τ) - ContinuousLinearMap.id ℝ (E n)) (v₁ - v₂) +
          (A (n := n) (G := G) (flowCurve d v₁ τ) - A (n := n) (G := G) (flowCurve d v₂ τ)) v₂‖ ≤
          (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * M := by
      intro τ hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le ht.1] at hτ
        exact ⟨hτ.1.le, hτ.2.trans ht.2⟩
      have hτ1 : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ01.1], hτ01.2⟩
      have hnorm₁ : ‖flowCurve d v₁ τ‖ ≤ 2 * ε := by
        have h1 := flowCurve_norm_le d hv₁' hτ1
        have habs : |τ| ≤ 1 := abs_le.mpr hτ1
        calc ‖flowCurve d v₁ τ‖ ≤ 2 * ‖v₁‖ * |τ| := h1
          _ ≤ 2 * ε * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv₁) zero_le_two)
                habs (abs_nonneg τ) (by positivity)
          _ = 2 * ε := mul_one _
      have ht1_le : ‖(A (n := n) (G := G) (flowCurve d v₁ τ) - ContinuousLinearMap.id ℝ (E n)) (v₁ - v₂)‖ ≤
          (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ := by
        calc _ ≤ ‖A (n := n) (G := G) (flowCurve d v₁ τ) - ContinuousLinearMap.id ℝ (E n)‖ * ‖v₁ - v₂‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((d.L : ℝ) * ‖flowCurve d v₁ τ‖) * ‖v₁ - v₂‖ :=
              mul_le_mul_of_nonneg_right (A_sub_id_norm_le d (hmem₁ τ hτ1)) (norm_nonneg _)
          _ ≤ ((d.L : ℝ) * (2 * ε)) * ‖v₁ - v₂‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm₁ d.L.coe_nonneg) (norm_nonneg _)
          _ = (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ := by ring
      have ht2_le : ‖(A (n := n) (G := G) (flowCurve d v₁ τ) - A (n := n) (G := G) (flowCurve d v₂ τ)) v₂‖ ≤
          ((d.L : ℝ) * ε) * M := by
        calc _ ≤ ‖A (n := n) (G := G) (flowCurve d v₁ τ) - A (n := n) (G := G) (flowCurve d v₂ τ)‖ * ‖v₂‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((d.L : ℝ) * ‖flowCurve d v₁ τ - flowCurve d v₂ τ‖) * ε :=
              mul_le_mul (d.hA_lip.norm_sub_le (hmem₁ τ hτ1) (hmem₂ τ hτ1))
                (mem_closedBall_zero_iff.mp hv₂) (norm_nonneg v₂)
                (mul_nonneg d.L.coe_nonneg (norm_nonneg _))
          _ ≤ ((d.L : ℝ) * M) * ε :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_le τ hτ01) d.L.coe_nonneg) hε0
          _ = ((d.L : ℝ) * ε) * M := by ring
      exact (norm_add_le _ _).trans (add_le_add ht1_le ht2_le)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have habs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    have hC0 : 0 ≤ (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * M := by
      have hM0 : 0 ≤ M := norm_nonneg _
      positivity
    calc ‖∫ τ in (0 : ℝ)..t, _‖ ≤ ((2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * M) * |t - 0| := h
      _ ≤ ((2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * M) * 1 :=
          mul_le_mul_of_nonneg_left habs hC0
      _ = _ := mul_one _
  -- Deduce M ≤ 2 * ‖v₁ - v₂‖
  have hM_bound : M ≤ 2 * ‖v₁ - v₂‖ := by
    have h1 := hstep tMax htMax
    have htri : M ≤ ‖(flowCurve d v₁ tMax - flowCurve d v₂ tMax) - tMax • (v₁ - v₂)‖ + ‖tMax • (v₁ - v₂)‖ := by
      simpa using norm_le_norm_sub_add (flowCurve d v₁ tMax - flowCurve d v₂ tMax) (tMax • (v₁ - v₂))
    have hsm : ‖tMax • (v₁ - v₂)‖ ≤ ‖v₁ - v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htMax.1]
      simpa using mul_le_mul_of_nonneg_right htMax.2 (norm_nonneg (v₁ - v₂))
    have h2 : M ≤ (1 + 2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * M := by linarith
    have hM0 : 0 ≤ M := norm_nonneg _
    have h3 : ((d.L : ℝ) * ε) * M ≤ (1 / 10 : ℝ) * M := mul_le_mul_of_nonneg_right hLε hM0
    have h4 : (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ ≤ (2 / 10 : ℝ) * ‖v₁ - v₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have h1 := hstep 1 ⟨zero_le_one, le_rfl⟩
  have hrew : (flowCurve d v₁ 1 - v₁) - (flowCurve d v₂ 1 - v₂) =
      (flowCurve d v₁ 1 - flowCurve d v₂ 1) - (1 : ℝ) • (v₁ - v₂) := by
    rw [one_smul]; abel
  rw [hrew]
  calc ‖(flowCurve d v₁ 1 - flowCurve d v₂ 1) - (1 : ℝ) • (v₁ - v₂)‖
      ≤ (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * M := h1
    _ ≤ (2 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ + ((d.L : ℝ) * ε) * (2 * ‖v₁ - v₂‖) := by
        gcongr
    _ = (4 * (d.L : ℝ) * ε) * ‖v₁ - v₂‖ := by ring

private lemma flowCurve_lip_two (d : LocalData n G) {v₁ v₂ : E n}
    (hv₁ : v₁ ∈ closedBall 0 (r0 d)) (hv₂ : v₂ ∈ closedBall 0 (r0 d)) :
    ‖flowCurve d v₁ 1 - flowCurve d v₂ 1‖ ≤ 2 * ‖v₁ - v₂‖ := by
  have h := flowCurve_sub_id_lip d (r0_pos d).le le_rfl hv₁ hv₂
  have hL := L_mul_r0_le d
  have htri : ‖flowCurve d v₁ 1 - flowCurve d v₂ 1‖ ≤
      ‖(flowCurve d v₁ 1 - v₁) - (flowCurve d v₂ 1 - v₂)‖ + ‖v₁ - v₂‖ := by
    have : flowCurve d v₁ 1 - flowCurve d v₂ 1 =
        ((flowCurve d v₁ 1 - v₁) - (flowCurve d v₂ 1 - v₂)) + (v₁ - v₂) := by abel
    rw [this]; exact norm_add_le _ _
  have h4 : (4 * (d.L : ℝ) * r0 d) * ‖v₁ - v₂‖ ≤ 1 * ‖v₁ - v₂‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

private lemma flowCurve_quad_err (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d)) :
    ‖flowCurve d v 1 - v‖ ≤ 4 * (d.L : ℝ) * ‖v‖ ^ 2 := by
  have h := flowCurve_sub_id_lip d (norm_nonneg v) (mem_closedBall_zero_iff.mp hv)
    (mem_closedBall_zero_iff.mpr le_rfl) (mem_closedBall_self (norm_nonneg v))
  simpa [flowCurve_zero d (by norm_num : (1 : ℝ) ∈ Icc (-1) 1), sq, mul_assoc] using h

/-- Global exponential map `expG d : E n → G`. -/
private noncomputable def expN (d : LocalData n G) (v : E n) : ℕ :=
  Nat.ceil (‖v‖ / r0 d) + 1

private lemma expN_pos (d : LocalData n G) (v : E n) : 1 ≤ expN d v := Nat.succ_le_succ (Nat.zero_le _)

private lemma norm_le_expN_mul_r0 (d : LocalData n G) (v : E n) : ‖v‖ ≤ (expN d v : ℝ) * r0 d := by
  have hr := r0_pos d
  have h1 : ‖v‖ / r0 d ≤ (Nat.ceil (‖v‖ / r0 d) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (‖v‖ / r0 d) : ℝ) ≤ (expN d v : ℝ) := by
    dsimp [expN]; push_cast; linarith
  exact (div_le_iff₀ hr).mp (h1.trans h2)

private noncomputable def expG (d : LocalData n G) (v : E n) : G :=
  (psiInv (n := n) (G := G) (flowCurve d (((expN d v : ℝ)⁻¹) • v) 1)) ^ (expN d v)

private lemma psiInv_flowCurve_pow (d : LocalData n G) {u : E n} (hu : u ∈ closedBall 0 (r0 d))
    (m : ℕ) (hm : 1 ≤ m) :
    (psiInv (n := n) (G := G) (flowCurve d (((m : ℝ)⁻¹) • u) 1)) ^ m =
      psiInv (n := n) (G := G) (flowCurve d u 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hstep : ∀ k : ℕ, k ≤ m →
      (psiInv (n := n) (G := G) (flowCurve d u ((m : ℝ)⁻¹))) ^ k =
        psiInv (n := n) (G := G) (flowCurve d u ((k : ℝ) / (m : ℝ))) := by
    intro k hk
    induction k with
    | zero =>
      simp [(flowCurve_spec d hu).1, psiInv_zero]
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      rw [pow_succ, ih hk_le]
      have hkm : (k : ℝ) / (m : ℝ) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [div_nonneg (Nat.cast_nonneg k) hm_pos.le], (div_le_one hm_pos).mpr (by exact_mod_cast hk_le)⟩
      have h1m : (m : ℝ)⁻¹ ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [inv_nonneg.mpr hm_pos.le], inv_le_one_of_one_le₀ (by exact_mod_cast hm)⟩
      have hsum : (k : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ = ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']
      have hsum_in : (k : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ ∈ Icc (-1 : ℝ) 1 := by
        rw [hsum]
        exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (k + 1)) hm_pos.le], (div_le_one hm_pos).mpr (by exact_mod_cast hk)⟩
      have hδ₁_lt : d.δ₁ < d.δ₀ := d.hδ₁_le.trans_lt (half_lt_self d.hδ₀)
      have hsub : closedBall (0 : E n) d.δ₁ ⊆ closedBall 0 d.δ₀ := closedBall_subset_closedBall hδ₁_lt.le
      rw [← psiInv_locMul (d := d)
        (hsub ((flowCurve_spec d hu).2.2.1 _ hkm))
        (hsub ((flowCurve_spec d hu).2.2.1 _ h1m)),
        flowCurve_add d hu hkm h1m hsum_in, hsum]
  have h1m : (m : ℝ)⁻¹ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [inv_nonneg.mpr hm_pos.le], inv_le_one_of_one_le₀ (by exact_mod_cast hm)⟩
  have hsc := flowCurve_smul d hu h1m (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
  rw [mul_one] at hsc
  rw [hsc, hstep m le_rfl, div_self hm_pos.ne']

private lemma expG_eq_pow (d : LocalData n G) (v : E n) (k : ℕ) (hk : 1 ≤ k)
    (hv : ‖v‖ ≤ (k : ℝ) * r0 d) :
    expG d v = (psiInv (n := n) (G := G) (flowCurve d (((k : ℝ)⁻¹) • v) 1)) ^ k := by
  set m := expN d v
  have hm : 1 ≤ m := expN_pos d v
  have hvm : ‖v‖ ≤ (m : ℝ) * r0 d := norm_le_expN_mul_r0 d v
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have huk : ((k : ℝ)⁻¹) • v ∈ closedBall 0 (r0 d) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
    exact (inv_mul_le_iff₀ hk_pos).mpr hv
  have hum : ((m : ℝ)⁻¹) • v ∈ closedBall 0 (r0 d) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
    exact (inv_mul_le_iff₀ hm_pos).mpr hvm
  have h1 := psiInv_flowCurve_pow d hum k hk
  have h2 := psiInv_flowCurve_pow d huk m hm
  have hsm : ((k : ℝ)⁻¹) • (((m : ℝ)⁻¹) • v) = ((m : ℝ)⁻¹) • (((k : ℝ)⁻¹) • v) := by
    rw [smul_smul, smul_smul, mul_comm]
  dsimp [expG]
  rw [← h1, ← h2, hsm, ← pow_mul, ← pow_mul, mul_comm]

private lemma expG_of_mem (d : LocalData n G) {v : E n} (hv : v ∈ closedBall 0 (r0 d)) :
    expG d v = psiInv (n := n) (G := G) (flowCurve d v 1) := by
  have h := expG_eq_pow d v 1 le_rfl (by simpa using mem_closedBall_zero_iff.mp hv)
  simpa using h

private lemma expG_zero (d : LocalData n G) : expG d 0 = 1 := by
  rw [expG_of_mem d (mem_closedBall_self (r0_pos d).le),
    flowCurve_zero d (by norm_num : (1 : ℝ) ∈ Icc (-1) 1), psiInv_zero]

private lemma expG_add_smul (d : LocalData n G) (s t : ℝ) (v : E n) :
    expG d ((s + t) • v) = expG d (s • v) * expG d (t • v) := by
  set M : ℝ := max (|s| + |t|) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set k : ℕ := Nat.ceil (M * ‖v‖ / r0 d) + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hMk : M * ‖v‖ ≤ (k : ℝ) * r0 d := by
    have h1 : M * ‖v‖ / r0 d ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [k]; push_cast; linarith)
    exact (div_le_iff₀ (r0_pos d)).mp h1
  set u : E n := ((M / (k : ℝ))) • v
  have hu : u ∈ closedBall 0 (r0 d) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hMpos hk_pos),
      div_mul_eq_mul_div]
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have hs_le : ‖s • v‖ ≤ (k : ℝ) * r0 d := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |s| ≤ M := (le_add_of_nonneg_right (abs_nonneg t)).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans hMk
  have ht_le : ‖t • v‖ ≤ (k : ℝ) * r0 d := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |t| ≤ M := (le_add_of_nonneg_left (abs_nonneg s)).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans hMk
  have hst_le : ‖(s + t) • v‖ ≤ (k : ℝ) * r0 d := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |s + t| ≤ M := (abs_add_le s t).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans hMk
  rw [expG_eq_pow d ((s + t) • v) k hk hst_le,
    expG_eq_pow d (s • v) k hk hs_le,
    expG_eq_pow d (t • v) k hk ht_le]
  have hsM : s / M ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hMpos]
    exact (div_le_one hMpos).mpr ((le_add_of_nonneg_right (abs_nonneg t)).trans (le_max_left _ _))
  have htM : t / M ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hMpos]
    exact (div_le_one hMpos).mpr ((le_add_of_nonneg_left (abs_nonneg s)).trans (le_max_left _ _))
  have hstM : (s / M) + (t / M) ∈ Icc (-1 : ℝ) 1 := by
    rw [← add_div, mem_Icc, ← abs_le, abs_div, abs_of_pos hMpos]
    exact (div_le_one hMpos).mpr ((abs_add_le s t).trans (le_max_left _ _))
  have hsc_s : flowCurve d (((k : ℝ)⁻¹) • (s • v)) 1 = flowCurve d u (s / M) := by
    have heq : ((k : ℝ)⁻¹) • (s • v) = (s / M) • u := by
      dsimp [u]; rw [smul_smul, smul_smul]; congr 1; field_simp [hMpos.ne', hk_pos.ne']
    rw [heq, flowCurve_smul d hu hsM (by norm_num : (1 : ℝ) ∈ Icc (-1) 1), mul_one]
  have hsc_t : flowCurve d (((k : ℝ)⁻¹) • (t • v)) 1 = flowCurve d u (t / M) := by
    have heq : ((k : ℝ)⁻¹) • (t • v) = (t / M) • u := by
      dsimp [u]; rw [smul_smul, smul_smul]; congr 1; field_simp [hMpos.ne', hk_pos.ne']
    rw [heq, flowCurve_smul d hu htM (by norm_num : (1 : ℝ) ∈ Icc (-1) 1), mul_one]
  have hsc_st : flowCurve d (((k : ℝ)⁻¹) • ((s + t) • v)) 1 = flowCurve d u ((s / M) + (t / M)) := by
    have heq : ((k : ℝ)⁻¹) • ((s + t) • v) = ((s / M) + (t / M)) • u := by
      dsimp [u]; rw [smul_smul, smul_smul]; congr 1; field_simp [hMpos.ne', hk_pos.ne']
    rw [heq, flowCurve_smul d hu hstM (by norm_num : (1 : ℝ) ∈ Icc (-1) 1), mul_one]
  rw [hsc_s, hsc_t, hsc_st]
  have hδ₁_lt : d.δ₁ < d.δ₀ := d.hδ₁_le.trans_lt (half_lt_self d.hδ₀)
  have hsub : closedBall (0 : E n) d.δ₁ ⊆ closedBall 0 d.δ₀ := closedBall_subset_closedBall hδ₁_lt.le
  have hmul1 : psiInv (n := n) (G := G) (flowCurve d u (s / M)) *
      psiInv (n := n) (G := G) (flowCurve d u (t / M)) =
      psiInv (n := n) (G := G) (flowCurve d u ((s / M) + (t / M))) := by
    rw [← psiInv_locMul (d := d)
      (hsub ((flowCurve_spec d hu).2.2.1 _ hsM))
      (hsub ((flowCurve_spec d hu).2.2.1 _ htM)),
      flowCurve_add d hu hsM htM hstM]
  have hmul2 : psiInv (n := n) (G := G) (flowCurve d u (t / M)) *
      psiInv (n := n) (G := G) (flowCurve d u (s / M)) =
      psiInv (n := n) (G := G) (flowCurve d u ((s / M) + (t / M))) := by
    rw [← psiInv_locMul (d := d)
      (hsub ((flowCurve_spec d hu).2.2.1 _ htM))
      (hsub ((flowCurve_spec d hu).2.2.1 _ hsM)),
      flowCurve_add d hu htM hsM (by rwa [add_comm]), add_comm]
  have hcomm : Commute (psiInv (n := n) (G := G) (flowCurve d u (s / M)))
      (psiInv (n := n) (G := G) (flowCurve d u (t / M))) := hmul1.trans hmul2.symm
  rw [← hcomm.mul_pow, hmul1]

private lemma expG_nsmul (d : LocalData n G) (k : ℕ) (v : E n) :
    expG d ((k : ℝ) • v) = (expG d v) ^ k := by
  induction k with
  | zero => simp [expG_zero d]
  | succ k ih =>
    push_cast
    rw [expG_add_smul d (k : ℝ) 1 v, one_smul, ih, pow_succ]

private lemma expG_neg (d : LocalData n G) (v : E n) :
    expG d (-v) = (expG d v)⁻¹ := by
  have h := expG_add_smul d 1 (-1) v
  simp only [add_neg_cancel, zero_smul, one_smul, neg_one_smul, expG_zero d] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma expG_zsmul (d : LocalData n G) (k : ℤ) (v : E n) :
    expG d ((k : ℝ) • v) = (expG d v) ^ k := by
  cases k with
  | ofNat m => simpa using expG_nsmul d m v
  | negSucc m =>
    have h1 : (Int.negSucc m : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, neg_smul, expG_neg d, expG_nsmul d (m + 1) v, zpow_negSucc]

private lemma continuous_expG (d : LocalData n G) : Continuous (expG d) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓡 n) (n := ∞)
  rw [continuous_iff_continuousAt]
  intro v₀
  set k : ℕ := Nat.ceil ((‖v₀‖ + 1) / r0 d) + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnb : ∀ v ∈ ball v₀ 1, ‖v‖ ≤ (k : ℝ) * r0 d := by
    intro v hv
    have hv1 : ‖v‖ ≤ ‖v₀‖ + 1 := by
      have : ‖v - v₀‖ < 1 := mem_ball_iff_norm.mp hv
      have := norm_le_norm_sub_add v v₀
      linarith
    have h2 : (‖v₀‖ + 1) / r0 d ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [k]; push_cast; linarith)
    exact hv1.trans ((div_le_iff₀ (r0_pos d)).mp h2)
  have hev : expG d =ᶠ[𝓝 v₀] fun v => (psiInv (n := n) (G := G) (flowCurve d (((k : ℝ)⁻¹) • v) 1)) ^ k := by
    filter_upwards [ball_mem_nhds v₀ zero_lt_one] with v hv
    exact expG_eq_pow d v k hk (hnb v hv)
  refine ContinuousAt.congr ?_ hev.symm
  -- ContinuousAt of v ↦ (psiInv (flowCurve d ((1/k)•v) 1)) ^ k at v₀
  have hfc_cont : ContinuousAt (fun v : E n => flowCurve d (((k : ℝ)⁻¹) • v) 1) v₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (2 * (k : ℝ)⁻¹)), lt_min zero_lt_one (by positivity), fun v hv => ?_⟩
    have hv_ball : v ∈ ball v₀ 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_k : ((k : ℝ)⁻¹) • v ∈ closedBall 0 (r0 d) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      exact (inv_mul_le_iff₀ hk_pos).mpr (hnb v hv_ball)
    have hv₀_k : ((k : ℝ)⁻¹) • v₀ ∈ closedBall 0 (r0 d) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      exact (inv_mul_le_iff₀ hk_pos).mpr (hnb v₀ (mem_ball_self zero_lt_one))
    rw [dist_eq_norm]
    calc ‖flowCurve d (((k : ℝ)⁻¹) • v) 1 - flowCurve d (((k : ℝ)⁻¹) • v₀) 1‖
        ≤ 2 * ‖((k : ℝ)⁻¹) • v - ((k : ℝ)⁻¹) • v₀‖ := flowCurve_lip_two d hv_k hv₀_k
      _ = 2 * (k : ℝ)⁻¹ * ‖v - v₀‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]; ring
      _ < 2 * (k : ℝ)⁻¹ * (ε / (2 * (k : ℝ)⁻¹)) := by
          refine mul_lt_mul_of_pos_left (lt_of_lt_of_le (by simpa [dist_eq_norm] using hv) (min_le_right _ _)) (by positivity)
      _ = ε := by field_simp [hk_pos.ne']
  have hpsi_cont : ContinuousAt (psiInv (n := n) (G := G)) (flowCurve d (((k : ℝ)⁻¹) • v₀) 1) := by
    have hv₀_k : ((k : ℝ)⁻¹) • v₀ ∈ closedBall 0 (r0 d) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      exact (inv_mul_le_iff₀ hk_pos).mpr (hnb v₀ (mem_ball_self zero_lt_one))
    have hmem₁ := (flowCurve_spec d hv₀_k).2.2.1 1 (by norm_num)
    have hδ₁_lt : d.δ₁ < d.δ₀ := d.hδ₁_le.trans_lt (half_lt_self d.hδ₀)
    have hcont_symm : ContinuousAt (chartAt (E n) (1 : G)).symm
        ((fun x : E n => x + chartAt (E n) (1 : G) 1) (flowCurve d (((k : ℝ)⁻¹) • v₀) 1)) :=
      (chartAt (E n) (1 : G)).continuousOn_symm.continuousAt
        ((chartAt (E n) (1 : G)).open_target.mem_nhds
          (d.hmem_tgt _ (closedBall_subset_closedBall hδ₁_lt.le hmem₁)))
    exact ContinuousAt.comp (f := fun x : E n => x + chartAt (E n) (1 : G) 1)
      (g := (chartAt (E n) (1 : G)).symm) hcont_symm (continuousAt_id.add continuousAt_const)
  exact (ContinuousAt.comp (f := fun v : E n => flowCurve d (((k : ℝ)⁻¹) • v) 1)
    (g := psiInv (n := n) (G := G)) hpsi_cont hfc_cont).pow k

/-- Banach fixed-point inversion of `v ↦ flowCurve d v 1` on `closedBall 0 (r0 d / 2)`. -/
private lemma exists_log_flowCurve (d : LocalData n G) {z : E n} (hz : z ∈ closedBall 0 (r0 d / 2)) :
    ∃ w ∈ closedBall 0 (r0 d),
      flowCurve d w 1 = z ∧ ‖w‖ ≤ 2 * ‖z‖ ∧ ‖w - z‖ ≤ 16 * (d.L : ℝ) * ‖z‖ ^ 2 := by
  let s : Set (E n) := closedBall 0 (r0 d)
  let T : E n → E n := fun w => z - (flowCurve d w 1 - w)
  have h4L : 4 * (d.L : ℝ) * r0 d ≤ 1 / 2 := by linarith [L_mul_r0_le d]
  have hmaps : MapsTo T s s := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have h1 := flowCurve_sub_id_lip d (r0_pos d).le le_rfl hw (mem_closedBall_self (r0_pos d).le)
    simp only [flowCurve_zero d (by norm_num : (1 : ℝ) ∈ Icc (-1) 1), sub_zero] at h1
    have h2 : ‖flowCurve d w 1 - w‖ ≤ (1 / 2 : ℝ) * r0 d :=
      h1.trans (mul_le_mul h4L (mem_closedBall_zero_iff.mp hw) (norm_nonneg w) (by norm_num))
    calc ‖z - (flowCurve d w 1 - w)‖ ≤ ‖z‖ + ‖flowCurve d w 1 - w‖ := norm_sub_le _ _
      _ ≤ r0 d / 2 + (1 / 2) * r0 d := add_le_add (mem_closedBall_zero_iff.mp hz) h2
      _ = r0 d := by ring
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    change dist (T a.1) (T b.1) ≤ (1 / 2 : ℝ) * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm]
    have hrew : T a.1 - T b.1 = -((flowCurve d a.1 1 - a.1) - (flowCurve d b.1 1 - b.1)) := by
      dsimp [T]; abel
    rw [hrew, norm_neg]
    exact (flowCurve_sub_id_lip d (r0_pos d).le le_rfl a.2 b.2).trans
      (mul_le_mul_of_nonneg_right h4L (norm_nonneg _))
  obtain ⟨w, hw, hfix, -, -⟩ := hcontr.exists_fixedPoint' (isClosed_closedBall.isComplete)
    hmaps (mem_closedBall_self (r0_pos d).le) (by simp [edist_dist])
  have hfw : flowCurve d w 1 = z := by
    have hfix' : z - (flowCurve d w 1 - w) = w := hfix
    have h1 : z = w + (flowCurve d w 1 - w) := eq_add_of_sub_eq hfix'
    exact (h1.trans (add_sub_cancel _ _)).symm
  have hdiff_le : ‖flowCurve d w 1 - w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    have h1 := flowCurve_sub_id_lip d (r0_pos d).le le_rfl hw (mem_closedBall_self (r0_pos d).le)
    simp only [flowCurve_zero d (by norm_num : (1 : ℝ) ∈ Icc (-1) 1), sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h4L (norm_nonneg w))
  have hw_le : ‖w‖ ≤ 2 * ‖z‖ := by
    have htri : ‖w‖ ≤ ‖flowCurve d w 1‖ + ‖flowCurve d w 1 - w‖ := by
      have := norm_le_norm_sub_add w (flowCurve d w 1)
      rw [norm_sub_rev] at this
      linarith
    rw [hfw] at htri hdiff_le
    linarith
  have hwz_le : ‖w - z‖ ≤ 16 * (d.L : ℝ) * ‖z‖ ^ 2 := by
    calc ‖w - z‖ = ‖flowCurve d w 1 - w‖ := by rw [← hfw, norm_sub_rev]
      _ ≤ 4 * (d.L : ℝ) * ‖w‖ ^ 2 := flowCurve_quad_err d hw
      _ ≤ 4 * (d.L : ℝ) * (2 * ‖z‖) ^ 2 := by gcongr
      _ = 16 * (d.L : ℝ) * ‖z‖ ^ 2 := by ring
  exact ⟨w, hw, hfw, hw_le, hwz_le⟩

/-- Trotter product formula: `(exp((t/k)•u) * exp((t/k)•v))^k → exp(t•(u+v))`. -/
private lemma tendsto_trotter (d : LocalData n G) (u v : E n) (t : ℝ) :
    Tendsto (fun k : ℕ => (expG d ((t / (k : ℝ)) • u) * expG d ((t / (k : ℝ)) • v)) ^ k)
      atTop (𝓝 (expG d (t • (u + v)))) := by
  let M : ℝ := |t| * (‖u‖ + ‖v‖) + 1
  have hMpos : 0 < M := by positivity
  set ρ : ℝ := min (r0 d) (min (d.δ₁ / 4) (min (r0 d / 16) (1 / (4 * (d.CR + 1)))))
  have hρ : 0 < ρ := by
    have hr := r0_pos d
    have hδ := d.hδ₁
    have hCR := d.hCR0
    positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (M / ρ + 1)
  -- For k ≥ K₁, find w_k with expG d (k • w_k) = (expG((t/k)u) * expG((t/k)v))^k and ‖k•w_k - t•(u+v)‖ ≤ C / k
  let Ctot : ℝ := (8 * (d.L : ℝ) + 4 * d.CR + 400 * (d.L : ℝ)) * M ^ 2
  have hstep : ∀ k : ℕ, K₁ ≤ k →
      ∃ w : E n, (expG d ((t / (k : ℝ)) • u) * expG d ((t / (k : ℝ)) • v)) ^ k = expG d ((k : ℝ) • w) ∧
        ‖(k : ℝ) • w - t • (u + v)‖ ≤ Ctot / (k : ℝ) := by
    intro k hk
    have hk_ge : M / ρ + 1 ≤ (k : ℝ) := hK₁.trans (by exact_mod_cast hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < M / ρ := div_pos hMpos hρ
      linarith
    have hMk : M / (k : ℝ) ≤ ρ := (div_le_iff₀ hk_pos).mpr ((div_le_iff₀ hρ).mp (by linarith) |>.trans_eq (mul_comm _ _))
    set uk : E n := (t / (k : ℝ)) • u
    set vk : E n := (t / (k : ℝ)) • v
    have huk_norm : ‖uk‖ ≤ M / (k : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
      have h1 : |t| * ‖u‖ ≤ M := by
        dsimp [M]; nlinarith [abs_nonneg t, norm_nonneg v]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hk_pos.le
    have hvk_norm : ‖vk‖ ≤ M / (k : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
      have h1 : |t| * ‖v‖ ≤ M := by
        dsimp [M]; nlinarith [abs_nonneg t, norm_nonneg u]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hk_pos.le
    have huk_r0 : uk ∈ closedBall 0 (r0 d) :=
      mem_closedBall_zero_iff.mpr (huk_norm.trans (hMk.trans (min_le_left _ _)))
    have hvk_r0 : vk ∈ closedBall 0 (r0 d) :=
      mem_closedBall_zero_iff.mpr (hvk_norm.trans (hMk.trans (min_le_left _ _)))
    set xk : E n := flowCurve d uk 1
    set yk : E n := flowCurve d vk 1
    have hxk_norm : ‖xk‖ ≤ 2 * (M / (k : ℝ)) := by
      have h1 := flowCurve_norm_le d huk_r0 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
      simp only [abs_one, mul_one] at h1
      linarith
    have hyk_norm : ‖yk‖ ≤ 2 * (M / (k : ℝ)) := by
      have h1 := flowCurve_norm_le d hvk_r0 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
      simp only [abs_one, mul_one] at h1
      linarith
    have hpk_δ₁ : (xk, yk) ∈ closedBall (0 : E n × E n) d.δ₁ := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      have hρ_δ₁ : ρ ≤ d.δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have h2ρ : 2 * ρ ≤ d.δ₁ := by linarith
      exact max_le (hxk_norm.trans (by linarith)) (hyk_norm.trans (by linarith))
    have hpk_norm : ‖(xk, yk)‖ ≤ 2 * (M / (k : ℝ)) := by
      rw [Prod.norm_def]; exact max_le hxk_norm hyk_norm
    set zk : E n := locMul (n := n) (G := G) (xk, yk)
    have hR_le : ‖zk - (xk + yk)‖ ≤ 4 * d.CR * (M / (k : ℝ)) ^ 2 := by
      have h1 := rem_quad_bound d hpk_δ₁
      have h2 : ‖(xk, yk)‖ ^ 2 ≤ (2 * (M / (k : ℝ))) ^ 2 := by
        gcongr
      calc ‖zk - (xk + yk)‖ ≤ d.CR * ‖(xk, yk)‖ ^ 2 := h1
        _ ≤ d.CR * (2 * (M / (k : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left h2 d.hCR0
        _ = 4 * d.CR * (M / (k : ℝ)) ^ 2 := by ring
    have hzk_norm : ‖zk‖ ≤ 5 * (M / (k : ℝ)) := by
      have hCR_ρ : 4 * d.CR * (M / (k : ℝ)) ≤ 1 := by
        have h1 : ρ ≤ 1 / (4 * (d.CR + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have h2 : M / (k : ℝ) ≤ 1 / (4 * (d.CR + 1)) := hMk.trans h1
        have hden : 0 < 4 * (d.CR + 1) := by linarith [d.hCR0]
        have h3 : 4 * (d.CR + 1) * (M / (k : ℝ)) ≤ 1 := (le_div_iff₀' hden).mp h2
        have hMk0 : 0 ≤ M / (k : ℝ) := div_nonneg hMpos.le hk_pos.le
        nlinarith
      have hR1 : ‖zk - (xk + yk)‖ ≤ M / (k : ℝ) := by
        calc ‖zk - (xk + yk)‖ ≤ (4 * d.CR * (M / (k : ℝ))) * (M / (k : ℝ)) := by
              rw [show (4 * d.CR * (M / (k : ℝ))) * (M / (k : ℝ)) = 4 * d.CR * (M / (k : ℝ)) ^ 2 by ring]
              exact hR_le
          _ ≤ 1 * (M / (k : ℝ)) := mul_le_mul_of_nonneg_right hCR_ρ (div_nonneg hMpos.le hk_pos.le)
          _ = M / (k : ℝ) := one_mul _
      calc ‖zk‖ ≤ ‖zk - (xk + yk)‖ + ‖xk + yk‖ := norm_le_norm_sub_add _ _
        _ ≤ M / (k : ℝ) + (‖xk‖ + ‖yk‖) := add_le_add hR1 (norm_add_le _ _)
        _ ≤ 5 * (M / (k : ℝ)) := by linarith
    have hzk_in : zk ∈ closedBall 0 (r0 d / 2) := by
      rw [mem_closedBall_zero_iff]
      have h1 : ρ ≤ r0 d / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    obtain ⟨wk, hwk_r0, hfwk, -, hwk_zk⟩ := exists_log_flowCurve d hzk_in
    refine ⟨wk, ?_, ?_⟩
    · have hδ₁_lt : d.δ₁ < d.δ₀ := d.hδ₁_le.trans_lt (half_lt_self d.hδ₀)
      have hxk_δ₀ : xk ∈ closedBall 0 d.δ₀ :=
        closedBall_subset_closedBall hδ₁_lt.le ((flowCurve_spec d huk_r0).2.2.1 1 (by norm_num))
      have hyk_δ₀ : yk ∈ closedBall 0 d.δ₀ :=
        closedBall_subset_closedBall hδ₁_lt.le ((flowCurve_spec d hvk_r0).2.2.1 1 (by norm_num))
      rw [expG_of_mem d huk_r0, expG_of_mem d hvk_r0, ← psiInv_locMul (d := d) hxk_δ₀ hyk_δ₀,
        show locMul (n := n) (G := G) (xk, yk) = zk from rfl, ← hfwk, ← expG_of_mem d hwk_r0,
        ← expG_nsmul d k wk]
    · have hux : ‖xk - uk‖ ≤ 4 * (d.L : ℝ) * (M / (k : ℝ)) ^ 2 :=
        (flowCurve_quad_err d huk_r0).trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
      have hvy : ‖yk - vk‖ ≤ 4 * (d.L : ℝ) * (M / (k : ℝ)) ^ 2 :=
        (flowCurve_quad_err d hvk_r0).trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
      have hwkz : ‖wk - zk‖ ≤ 400 * (d.L : ℝ) * (M / (k : ℝ)) ^ 2 := by
        calc ‖wk - zk‖ ≤ 16 * (d.L : ℝ) * ‖zk‖ ^ 2 := hwk_zk
          _ ≤ 16 * (d.L : ℝ) * (5 * (M / (k : ℝ))) ^ 2 := by gcongr
          _ = 400 * (d.L : ℝ) * (M / (k : ℝ)) ^ 2 := by ring
      have hwk_err : ‖wk - (uk + vk)‖ ≤ Ctot / (k : ℝ) ^ 2 := by
        have htri : wk - (uk + vk) = (wk - zk) + (zk - (xk + yk)) + ((xk - uk) + (yk - vk)) := by abel
        rw [htri]
        calc ‖(wk - zk) + (zk - (xk + yk)) + ((xk - uk) + (yk - vk))‖
            ≤ ‖wk - zk‖ + ‖zk - (xk + yk)‖ + (‖xk - uk‖ + ‖yk - vk‖) :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
          _ ≤ 400 * (d.L : ℝ) * (M / (k : ℝ)) ^ 2 + 4 * d.CR * (M / (k : ℝ)) ^ 2 +
              (4 * (d.L : ℝ) * (M / (k : ℝ)) ^ 2 + 4 * (d.L : ℝ) * (M / (k : ℝ)) ^ 2) := by linarith
          _ = Ctot / (k : ℝ) ^ 2 := by dsimp [Ctot]; ring
      have hsm_eq' : (k : ℝ) • wk - t • (u + v) = (k : ℝ) • (wk - (uk + vk)) := by
        dsimp [uk, vk]
        rw [smul_sub, smul_add (k : ℝ), smul_add t, smul_smul, smul_smul, mul_div_cancel₀ _ hk_pos.ne']
      rw [hsm_eq', norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
      calc (k : ℝ) * ‖wk - (uk + vk)‖ ≤ (k : ℝ) * (Ctot / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hwk_err hk_pos.le
        _ = Ctot / (k : ℝ) := by field_simp [hk_pos.ne']
  -- Build the sequence `seq k` of vectors converging to `t • (u + v)`
  let seq : ℕ → E n := fun k => if hk : K₁ ≤ k then (k : ℝ) • (hstep k hk).choose else 0
  have hseq_tendsto : Tendsto seq atTop (𝓝 (t • (u + v))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₂, hK₂⟩ := exists_nat_ge (Ctot / ε + 1)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    have hk₂ : K₂ ≤ k := (le_max_right _ _).trans hk
    have hseqk : seq k = (k : ℝ) • (hstep k hk₁).choose := dif_pos hk₁
    rw [hseqk, dist_eq_norm]
    have hbd := (hstep k hk₁).choose_spec.2
    have hC0 : 0 ≤ Ctot := by dsimp [Ctot]; have := d.hCR0; positivity
    have hk_gt : Ctot / ε < (k : ℝ) := by
      have : Ctot / ε + 1 ≤ (k : ℝ) := hK₂.trans (by exact_mod_cast hk₂)
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (div_nonneg hC0 hε.le) hk_gt
    exact hbd.trans_lt ((div_lt_iff₀ hk_pos).mpr ((div_lt_iff₀ hε).mp hk_gt |>.trans_eq (mul_comm _ _)))
  have hcont_exp := (continuous_expG d).tendsto (t • (u + v)) |>.comp hseq_tendsto
  refine hcont_exp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K₁] with k hk
  dsimp [Function.comp, seq]
  rw [dif_pos hk, ← (hstep k hk).choose_spec.1]

end ExponentialMap

section CartanClosedSubgroup

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]

/-- Lie algebra of a closed subgroup `H ≤ G`: `{v | ∀ t, exp(t•v) ∈ H}`. -/
private def lieSubspace (d : LocalData n G) (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Submodule ℝ (E n) where
  carrier := {v : E n | ∀ t : ℝ, expG d (t • v) ∈ H}
  zero_mem' := fun t => by simp [expG_zero d, H.one_mem]
  add_mem' := by
    intro u v hu hv t
    have hlim := tendsto_trotter d u v t
    refine hH.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    exact H.pow_mem (H.mul_mem (hu (t / (k : ℝ))) (hv (t / (k : ℝ)))) k
  smul_mem' := by
    intro c v hv t
    rw [smul_smul]
    exact hv (t * c)

/-- Compactness of the unit sphere in `V_Hᗮ` prevents small nonzero `w ∈ V_Hᗮ` with `exp w ∈ H`. -/
private lemma no_small_orth_in_H (d : LocalData n G) (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ rW : ℝ, 0 < rW ∧
      ∀ w ∈ (lieSubspace d H hH)ᗮ, w ≠ 0 → ‖w‖ ≤ rW → expG d w ∉ H := by
  by_contra h
  push Not at h
  have hex : ∀ k : ℕ, ∃ w ∈ (lieSubspace d H hH)ᗮ, w ≠ 0 ∧ ‖w‖ ≤ 1 / ((k : ℝ) + 1) ∧ expG d w ∈ H :=
    fun k => h (1 / ((k : ℝ) + 1)) (by positivity)
  choose w hw_mem hw_ne hw_norm hw_H using hex
  let u : ℕ → E n := fun k => (‖w k‖⁻¹) • w k
  let S : Set (E n) := Metric.sphere 0 1 ∩ ((lieSubspace d H hH)ᗮ : Set (E n))
  have hS_comp : IsCompact S :=
    (isCompact_sphere (0 : E n) 1).inter_right (Submodule.closed_of_finiteDimensional _)
  have hu_mem : ∀ k : ℕ, u k ∈ S := fun k => by
    have hpos : 0 < ‖w k‖ := norm_pos_iff.mpr (hw_ne k)
    refine ⟨?_, Submodule.smul_mem _ _ (hw_mem k)⟩
    simp [u, mem_sphere_zero_iff_norm, norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨u₀, hu₀S, φ, hφ_mono, hφ_lim⟩ := hS_comp.tendsto_subseq hu_mem
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S.1
  have hu₀_orth : u₀ ∈ (lieSubspace d H hH)ᗮ := hu₀S.2
  -- Show u₀ ∈ lieSubspace d H hH
  have hu₀_V : u₀ ∈ lieSubspace d H hH := by
    intro t
    let m : ℕ → ℤ := fun k => ⌊t / ‖w (φ k)‖⌋
    have hw_zero : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => norm_nonneg _)
        (fun k => (hw_norm (φ k)).trans (by
          have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          exact one_div_le_one_div_of_le (by positivity) (by linarith)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hcoeff : Tendsto (fun k => (m k : ℝ) * ‖w (φ k)‖) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw_zero) ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hpos : 0 < ‖w (φ k)‖ := norm_pos_iff.mpr (hw_ne (φ k))
      have hfl1 : (m k : ℝ) ≤ t / ‖w (φ k)‖ := Int.floor_le _
      have hfl2 : t / ‖w (φ k)‖ < (m k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (m k : ℝ) * ‖w (φ k)‖ ≤ t := (le_div_iff₀ hpos).mp hfl1
      have h2 : t < ((m k : ℝ) + 1) * ‖w (φ k)‖ := (div_lt_iff₀ hpos).mp hfl2
      rw [Real.dist_eq, abs_lt]
      have hwk_lt : ‖w (φ k)‖ < ε := by
        have := hN k hk
        simpa [Real.dist_eq, abs_of_pos hpos] using this
      constructor <;> linarith
    have hvec : Tendsto (fun k => (m k : ℝ) • w (φ k)) atTop (𝓝 (t • u₀)) := by
      have heq : (fun k => (m k : ℝ) • w (φ k)) = fun k => ((m k : ℝ) * ‖w (φ k)‖) • u (φ k) := by
        funext k
        have hpos : 0 < ‖w (φ k)‖ := norm_pos_iff.mpr (hw_ne (φ k))
        dsimp [u]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      rw [heq]
      exact hcoeff.smul hφ_lim
    have hexp_lim := (continuous_expG d).tendsto (t • u₀) |>.comp hvec
    refine hH.mem_of_tendsto hexp_lim (Eventually.of_forall fun k => ?_)
    dsimp [Function.comp]
    rw [expG_zsmul d (m k) (w (φ k))]
    exact H.zpow_mem (hw_H (φ k)) (m k)
  -- Contradiction: u₀ ∈ V_H ∩ V_Hᗮ = {0}
  have hu₀_zero : u₀ = 0 := by
    have hmem : u₀ ∈ lieSubspace d H hH ⊓ (lieSubspace d H hH)ᗮ := ⟨hu₀_V, hu₀_orth⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  rw [hu₀_zero, norm_zero] at hu₀_norm
  norm_num at hu₀_norm

/-- Banach fixed-point surjectivity of `(v, w) ↦ exp(v) * exp(w)` onto a neighborhood of `1`. -/
private lemma cartan_connectedComponent_isOpen (d : LocalData n G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    IsOpen (connectedComponent (1 : H)) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓡 n) (n := ∞)
  let V := lieSubspace d H hH
  obtain ⟨rW, hrW, hnoSmall⟩ := no_small_orth_in_H d H hH
  let P : E n →L[ℝ] E n := V.starProjection
  let Q : E n →L[ℝ] E n := Vᗮ.starProjection
  have hPQ_add : ∀ x : E n, P x + Q x = x := fun x => by
    have := Submodule.starProjection_add_starProjection_orthogonal (K := V) x
    exact this
  have hP_mem : ∀ x : E n, P x ∈ V := fun x => V.starProjection_apply_mem x
  have hQ_mem : ∀ x : E n, Q x ∈ Vᗮ := fun x => Vᗮ.starProjection_apply_mem x
  have hP_norm : ∀ x : E n, ‖P x‖ ≤ ‖x‖ := fun x => Submodule.norm_starProjection_apply_le V x
  have hQ_norm : ∀ x : E n, ‖Q x‖ ≤ ‖x‖ := fun x => Submodule.norm_starProjection_apply_le Vᗮ x
  -- Choose small ε > 0 for the contraction
  set ε : ℝ := min (min (r0 d) rW) (min (d.δ₁ / 4) (1 / (2 * (8 * (d.L : ℝ) + 4 * d.CR + 1))))
  have hε : 0 < ε := by
    have hr := r0_pos d; have hδ := d.hδ₁; have hL : (0 : ℝ) < d.L := lt_of_lt_of_le zero_lt_one d.hL1
    have hCR := d.hCR0
    positivity
  have hε_r0 : ε ≤ r0 d := (min_le_left _ _).trans (min_le_left _ _)
  have hε_rW : ε ≤ rW := (min_le_left _ _).trans (min_le_right _ _)
  have hε_δ₁ : 2 * ε ≤ d.δ₁ := by
    have : ε ≤ d.δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [d.hδ₁]
  have hLipConst : (8 * (d.L : ℝ) + 4 * d.CR) * ε ≤ 1 / 2 := by
    have hden : 0 < 2 * (8 * (d.L : ℝ) + 4 * d.CR + 1) := by linarith [d.hL1, d.hCR0]
    have h1 : ε ≤ 1 / (2 * (8 * (d.L : ℝ) + 4 * d.CR + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (8 * (d.L : ℝ) + 4 * d.CR + 1) * ε ≤ 1 / 2 := by
      have := (le_div_iff₀' hden).mp h1
      linarith
    linarith
  -- Error map g(x) = locMul (γ_{Px} 1, γ_{Qx} 1) - x is (1/2)-Lipschitz on closedBall 0 ε
  let g : E n → E n := fun x =>
    locMul (n := n) (G := G) (flowCurve d (P x) 1, flowCurve d (Q x) 1) - x
  have hg0 : g 0 = 0 := by
    simp [g, flowCurve_zero d (by norm_num : (1 : ℝ) ∈ Icc (-1) 1),
      locMul_left_zero (d := d) (mem_closedBall_self d.hδ₀.le)]
  have hg_lip : ∀ x ∈ closedBall (0 : E n) ε, ∀ y ∈ closedBall (0 : E n) ε,
      ‖g x - g y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hPx : P x ∈ closedBall 0 ε := mem_closedBall_zero_iff.mpr ((hP_norm x).trans (mem_closedBall_zero_iff.mp hx))
    have hPy : P y ∈ closedBall 0 ε := mem_closedBall_zero_iff.mpr ((hP_norm y).trans (mem_closedBall_zero_iff.mp hy))
    have hQx : Q x ∈ closedBall 0 ε := mem_closedBall_zero_iff.mpr ((hQ_norm x).trans (mem_closedBall_zero_iff.mp hx))
    have hQy : Q y ∈ closedBall 0 ε := mem_closedBall_zero_iff.mpr ((hQ_norm y).trans (mem_closedBall_zero_iff.mp hy))
    have hPx_r0 : P x ∈ closedBall 0 (r0 d) := closedBall_subset_closedBall hε_r0 hPx
    have hPy_r0 : P y ∈ closedBall 0 (r0 d) := closedBall_subset_closedBall hε_r0 hPy
    have hQx_r0 : Q x ∈ closedBall 0 (r0 d) := closedBall_subset_closedBall hε_r0 hQx
    have hQy_r0 : Q y ∈ closedBall 0 (r0 d) := closedBall_subset_closedBall hε_r0 hQy
    have hPsub : ‖P x - P y‖ ≤ ‖x - y‖ := by rw [← map_sub]; exact hP_norm (x - y)
    have hQsub : ‖Q x - Q y‖ ≤ ‖x - y‖ := by rw [← map_sub]; exact hQ_norm (x - y)
    have h1 : ‖(flowCurve d (P x) 1 - P x) - (flowCurve d (P y) 1 - P y)‖ ≤ (4 * (d.L : ℝ) * ε) * ‖x - y‖ :=
      (flowCurve_sub_id_lip d hε.le hε_r0 hPx hPy).trans
        (mul_le_mul_of_nonneg_left hPsub (by positivity))
    have h2 : ‖(flowCurve d (Q x) 1 - Q x) - (flowCurve d (Q y) 1 - Q y)‖ ≤ (4 * (d.L : ℝ) * ε) * ‖x - y‖ :=
      (flowCurve_sub_id_lip d hε.le hε_r0 hQx hQy).trans
        (mul_le_mul_of_nonneg_left hQsub (by positivity))
    set px : E n × E n := (flowCurve d (P x) 1, flowCurve d (Q x) 1)
    set py : E n × E n := (flowCurve d (P y) 1, flowCurve d (Q y) 1)
    have hpx_in : px ∈ closedBall (0 : E n × E n) (2 * ε) := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le ?_ ?_
      · have := flowCurve_norm_le d hPx_r0 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
        simp only [abs_one, mul_one] at this; linarith [mem_closedBall_zero_iff.mp hPx]
      · have := flowCurve_norm_le d hQx_r0 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
        simp only [abs_one, mul_one] at this; linarith [mem_closedBall_zero_iff.mp hQx]
    have hpy_in : py ∈ closedBall (0 : E n × E n) (2 * ε) := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le ?_ ?_
      · have := flowCurve_norm_le d hPy_r0 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
        simp only [abs_one, mul_one] at this; linarith [mem_closedBall_zero_iff.mp hPy]
      · have := flowCurve_norm_le d hQy_r0 (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
        simp only [abs_one, mul_one] at this; linarith [mem_closedBall_zero_iff.mp hQy]
    have hpxy_norm : ‖px - py‖ ≤ 2 * ‖x - y‖ := by
      rw [Prod.norm_def]
      exact max_le
        ((flowCurve_lip_two d hPx_r0 hPy_r0).trans (mul_le_mul_of_nonneg_left hPsub zero_le_two))
        ((flowCurve_lip_two d hQx_r0 hQy_r0).trans (mul_le_mul_of_nonneg_left hQsub zero_le_two))
    have h3 : ‖(locMul (n := n) (G := G) px - (px.1 + px.2)) - (locMul (n := n) (G := G) py - (py.1 + py.2))‖ ≤
        (4 * d.CR * ε) * ‖x - y‖ := by
      calc _ ≤ (d.CR * (2 * ε)) * ‖px - py‖ := rem_lip_bound d (by linarith) hε_δ₁ hpx_in hpy_in
        _ ≤ (d.CR * (2 * ε)) * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hpxy_norm (mul_nonneg d.hCR0 (by linarith))
        _ = (4 * d.CR * ε) * ‖x - y‖ := by ring
    have hdecomp : g x - g y =
        ((flowCurve d (P x) 1 - P x) - (flowCurve d (P y) 1 - P y)) +
        ((flowCurve d (Q x) 1 - Q x) - (flowCurve d (Q y) 1 - Q y)) +
        ((locMul (n := n) (G := G) px - (px.1 + px.2)) - (locMul (n := n) (G := G) py - (py.1 + py.2))) := by
      calc g x - g y
          = (locMul (n := n) (G := G) px - (P x + Q x)) - (locMul (n := n) (G := G) py - (P y + Q y)) := by
              simp only [g, px, py, hPQ_add]
        _ = ((flowCurve d (P x) 1 - P x) - (flowCurve d (P y) 1 - P y)) +
            ((flowCurve d (Q x) 1 - Q x) - (flowCurve d (Q y) 1 - Q y)) +
            ((locMul (n := n) (G := G) px - (px.1 + px.2)) - (locMul (n := n) (G := G) py - (py.1 + py.2))) := by
              dsimp [px, py]; abel
    rw [hdecomp]
    calc ‖_‖ ≤ ‖(flowCurve d (P x) 1 - P x) - (flowCurve d (P y) 1 - P y)‖ +
            ‖(flowCurve d (Q x) 1 - Q x) - (flowCurve d (Q y) 1 - Q y)‖ +
            ‖(locMul (n := n) (G := G) px - (px.1 + px.2)) - (locMul (n := n) (G := G) py - (py.1 + py.2))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (4 * (d.L : ℝ) * ε) * ‖x - y‖ + (4 * (d.L : ℝ) * ε) * ‖x - y‖ + (4 * d.CR * ε) * ‖x - y‖ := by
          linarith
      _ = ((8 * (d.L : ℝ) + 4 * d.CR) * ε) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hLipConst (norm_nonneg _)
  -- Surjectivity on closedBall 0 (ε / 2)
  have hsurj : ∀ z ∈ closedBall (0 : E n) (ε / 2),
      ∃ x ∈ closedBall (0 : E n) ε, psiInv (n := n) (G := G) z = expG d (P x) * expG d (Q x) := by
    intro z hz
    let s : Set (E n) := closedBall 0 ε
    let T : E n → E n := fun x => z - g x
    have hmaps : MapsTo T s s := by
      intro x hx
      rw [mem_closedBall_zero_iff]
      have hgx : ‖g x‖ ≤ (1 / 2 : ℝ) * ε := by
        have := hg_lip x hx 0 (mem_closedBall_self hε.le)
        rw [hg0, sub_zero, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by norm_num))
      calc ‖z - g x‖ ≤ ‖z‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ ε / 2 + (1 / 2) * ε := add_le_add (mem_closedBall_zero_iff.mp hz) hgx
        _ = ε := by ring
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T s s) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      change dist (T a.1) (T b.1) ≤ (1 / 2 : ℝ) * dist a.1 b.1
      rw [dist_eq_norm, dist_eq_norm]
      have hrew : T a.1 - T b.1 = -(g a.1 - g b.1) := by dsimp [T]; abel
      rw [hrew, norm_neg]
      exact hg_lip a.1 a.2 b.1 b.2
    obtain ⟨x, hx, hfix, -, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete
      hmaps (mem_closedBall_self hε.le) (by simp [edist_dist])
    have hloc_eq : locMul (n := n) (G := G) (flowCurve d (P x) 1, flowCurve d (Q x) 1) = z := by
      have hfix' : z - (locMul (n := n) (G := G) (flowCurve d (P x) 1, flowCurve d (Q x) 1) - x) = x := hfix
      have h1 : z = x + (locMul (n := n) (G := G) (flowCurve d (P x) 1, flowCurve d (Q x) 1) - x) :=
        eq_add_of_sub_eq hfix'
      exact (h1.trans (add_sub_cancel _ _)).symm
    have hPx_r0 : P x ∈ closedBall 0 (r0 d) :=
      closedBall_subset_closedBall hε_r0 (mem_closedBall_zero_iff.mpr ((hP_norm x).trans (mem_closedBall_zero_iff.mp hx)))
    have hQx_r0 : Q x ∈ closedBall 0 (r0 d) :=
      closedBall_subset_closedBall hε_r0 (mem_closedBall_zero_iff.mpr ((hQ_norm x).trans (mem_closedBall_zero_iff.mp hx)))
    have hδ₁_lt : d.δ₁ < d.δ₀ := d.hδ₁_le.trans_lt (half_lt_self d.hδ₀)
    have hsub : closedBall (0 : E n) d.δ₁ ⊆ closedBall 0 d.δ₀ := closedBall_subset_closedBall hδ₁_lt.le
    refine ⟨x, hx, ?_⟩
    rw [← hloc_eq, psiInv_locMul (d := d)
      (hsub ((flowCurve_spec d hPx_r0).2.2.1 1 (by norm_num)))
      (hsub ((flowCurve_spec d hQx_r0).2.2.1 1 (by norm_num))),
      ← expG_of_mem d hPx_r0, ← expG_of_mem d hQx_r0]
  -- Build open neighborhood Ω of 1 in G such that H ∩ Ω ⊆ connectedComponent (1 : H)
  let φ := chartAt (E n) (1 : G)
  let x₀ : E n := φ 1
  let Ω : Set G := φ.source ∩ φ ⁻¹' ball x₀ (ε / 2)
  have hΩ_open : IsOpen Ω := φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball
  have h1Ω : (1 : G) ∈ Ω := ⟨mem_chart_source (E n) 1, by simp [x₀, half_pos hε]⟩
  let UH : Set H := ((↑) : H → G) ⁻¹' Ω
  have hUH_open : IsOpen UH := hΩ_open.preimage continuous_subtype_val
  have h1UH : (1 : H) ∈ UH := h1Ω
  have hUH_sub : UH ⊆ connectedComponent (1 : H) := by
    intro h hh
    have hh_src : (h : G) ∈ φ.source := hh.1
    set z : E n := psi (n := n) (h : G)
    have hz_ball : z ∈ closedBall 0 (ε / 2) := by
      rw [mem_closedBall_zero_iff]
      have : dist (φ (h : G)) x₀ < ε / 2 := mem_ball.mp hh.2
      simpa [z, psi, dist_eq_norm] using this.le
    have hpsiInv_z : psiInv (n := n) (G := G) z = (h : G) := by
      dsimp [psiInv, z, psi]
      rw [sub_add_cancel]
      exact φ.left_inv hh_src
    obtain ⟨x, hx, hfac⟩ := hsurj z hz_ball
    rw [hpsiInv_z] at hfac
    have hPx_H : expG d (P x) ∈ H := by simpa using hP_mem x 1
    have hQx_H : expG d (Q x) ∈ H := by
      have : expG d (Q x) = (expG d (P x))⁻¹ * (h : G) := by
        rw [hfac, inv_mul_cancel_left]
      rw [this]
      exact H.mul_mem (H.inv_mem hPx_H) h.2
    have hQx_zero : Q x = 0 := by
      by_contra hne
      have hnorm : ‖Q x‖ ≤ rW :=
        ((hQ_norm x).trans (mem_closedBall_zero_iff.mp hx)).trans hε_rW
      exact hnoSmall (Q x) (hQ_mem x) hne hnorm hQx_H
    have hh_eq : (h : G) = expG d (P x) := by
      rw [hfac, hQx_zero, expG_zero d, mul_one]
    -- Continuous path t ↦ ⟨expG d (t • P x), _⟩ from 1 to h inside H
    let γ : ℝ → H := fun t => ⟨expG d (t • P x), hP_mem x t⟩
    have hγ_cont : Continuous γ :=
      ((continuous_expG d).comp (continuous_id.smul continuous_const)).subtype_mk _
    have hconn : IsConnected (γ '' Icc 0 1) :=
      (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image γ hγ_cont.continuousOn
    have h1_in : (1 : H) ∈ γ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, Subtype.ext (by simp [γ, expG_zero d])⟩
    have hh_in : h ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, Subtype.ext (by simp [γ, hh_eq])⟩
    exact hconn.isPreconnected.subset_connectedComponent h1_in hh_in
  -- Hence connectedComponent (1 : H) is open in H
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hnb : (Homeomorph.mulLeft y) '' UH ∈ 𝓝 y :=
    ((Homeomorph.mulLeft y).isOpenMap UH hUH_open).mem_nhds ⟨1, h1UH, mul_one y⟩
  refine Filter.mem_of_superset hnb ?_
  rintro _ ⟨u, hu, rfl⟩
  have h1 : y * u ∈ (Homeomorph.mulLeft y) '' connectedComponent (1 : H) := ⟨u, hUH_sub hu, rfl⟩
  rw [mulLeft_image_connectedComponent] at h1
  rwa [← connectedComponent_eq hy] at h1

end CartanClosedSubgroup

private theorem proof_main :
    ∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G] [ConnectedSpace G]
      (H : Subgroup G), IsClosed (H : Set G) → Countable (ConnectedComponents H) := by
  intro n G _ _ _ _ _ H hH
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓡 n) (n := ∞)
  have : SecondCountableTopology G := lieGroup_secondCountable n G
  have hscH : SecondCountableTopology ↥H :=
    TopologicalSpace.secondCountableTopology_induced ↥H G ((↑) : H → G)
  have : TopologicalSpace.SeparableSpace ↥H :=
    @TopologicalSpace.SecondCountableTopology.to_separableSpace ↥H _ hscH
  obtain ⟨d⟩ := exists_localData n G
  exact countable_connectedComponents_of_open_one (cartan_connectedComponent_isOpen d H hH)

end MO262189Proof

theorem OMA.solution : type_of% @OMA.S_mo_262189.main :=
  MO262189Proof.proof_main
