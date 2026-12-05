import OMAStatements.S_arxiv_2610_11760

/-!
Proof of OMA.S_arxiv_2610_11760.main.

Expand `∏ (δ B_ℓ + A_ℓ) = ∑_S δ^{|S|} ∏_S B ∏_{Sᶜ} A` (`Finset.prod_add`), group the subsets by
size (`Finset.powerset_card_disjiUnion`), and split off the sizes 0 and 1. The bound follows
termwise from `|δ|^{k-2} ≤ 1`, `∏_S |B| ≤ M_B^k` and `∏_{Sᶜ} |A| ≤ M_A^{m-k}`.
-/

namespace OMA.P_arxiv_2610_11760

open OMA.S_arxiv_2610_11760

lemma expand (m : ℕ) (A B : Fin m → ℝ) (δ : ℝ) :
    ∏ ℓ, (A ℓ + δ * B ℓ) = ∑ k ∈ Finset.range (m + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        δ ^ k * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
  have h : (fun ℓ => A ℓ + δ * B ℓ) = fun ℓ => δ * B ℓ + A ℓ := by ext; ring
  rw [h, Finset.prod_add, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.powersetCard_eq_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, hS.2, Finset.compl_eq_univ_sdiff]
  · intro t _
    rw [Finset.mem_range]
    have := Finset.card_le_univ t
    simp only [Fintype.card_fin] at this
    omega

lemma bound_term (m k : ℕ) (A B : Fin m → ℝ) (MA MB δ : ℝ) (hA : ∀ ℓ, |A ℓ| ≤ MA)
    (hB : ∀ ℓ, |B ℓ| ≤ MB) (hδ : |δ| ≤ 1) (S : Finset (Fin m)) (hS : S.card = k) :
    |δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ| ≤ MB ^ k * MA ^ (m - k) := by
  rw [abs_mul, abs_mul, abs_pow, Finset.abs_prod, Finset.abs_prod]
  have h1 : |δ| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hδ
  have h2 : ∏ j ∈ S, |B j| ≤ MB ^ k := by
    rw [← hS, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hB j)
  have h3 : ∏ ℓ ∈ Sᶜ, |A ℓ| ≤ MA ^ (m - k) := by
    have hc : Sᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
    rw [← hc, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hA j)
  have p2 : 0 ≤ ∏ j ∈ S, |B j| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have p3 : 0 ≤ ∏ ℓ ∈ Sᶜ, |A ℓ| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have pMB : 0 ≤ MB ^ k := le_trans p2 h2
  calc |δ| ^ (k - 2) * (∏ j ∈ S, |B j|) * ∏ ℓ ∈ Sᶜ, |A ℓ|
      ≤ 1 * MB ^ k * MA ^ (m - k) := by
        gcongr
    _ = MB ^ k * MA ^ (m - k) := by ring

end OMA.P_arxiv_2610_11760

open OMA.P_arxiv_2610_11760 OMA.S_arxiv_2610_11760 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760.main := by
  intro m hm A B MA MB δ hMA hMB hA hB hδ
  constructor
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [expand, Finset.sum_range_succ', Finset.sum_range_succ']
    unfold remainder
    rw [show Finset.Icc 2 (n + 2) = Finset.Ico 2 (n + 3) by rfl, Finset.sum_Ico_eq_sum_range,
      show n + 3 - 2 = n + 1 by omega, Finset.mul_sum]
    simp only [Finset.powersetCard_zero, Finset.sum_singleton, pow_zero, Finset.prod_empty,
      one_mul, Finset.compl_empty, Finset.powersetCard_one, Finset.sum_map,
      Function.Embedding.coeFn_mk, Finset.prod_singleton, pow_one, Finset.compl_singleton]
    have e : ∀ k ∈ Finset.range (n + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard (k + 1 + 1),
          δ ^ (k + 1 + 1) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ =
        δ ^ 2 * ∑ S ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard (2 + k),
          δ ^ (2 + k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
      intro k _
      rw [show k + 1 + 1 = 2 + k by omega, show 2 + k - 2 = k by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [pow_add]; ring
    have e1 : ∑ S ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard (0 + 1),
        (δ ^ (0 + 1) * ∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ =
        ∑ i, δ * (B i * ∏ ℓ ∈ Finset.univ.erase i, A ℓ) := by
      rw [zero_add, Finset.powersetCard_one, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, pow_one,
        Finset.compl_singleton]
      ring
    rw [Finset.sum_congr rfl e, e1, ← Finset.mul_sum]
    simp only [mul_assoc]
    ring
  · unfold remainder
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          |δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ|
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, MB ^ k * MA ^ (m - k) :=
          Finset.sum_le_sum fun S hS =>
            bound_term m k A B MA MB δ hA hB hδ S (Finset.mem_powersetCard.1 hS).2
      _ = (m.choose k : ℝ) * MB ^ k * MA ^ (m - k) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
