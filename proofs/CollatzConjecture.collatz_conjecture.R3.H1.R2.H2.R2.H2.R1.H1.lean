import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R2.H2.R1.H1`

We prove the dyadic-shell density-zero criterion:
1. Given `d > 0`, apply the dyadic-shell hypothesis at `4 * d` to get `K : ℕ` so that every
   subset of `[2 ^ k, 2 ^ (k + 1))` satisfying `P` (for `k ≥ K`) has `4 * d * card < 2 ^ k`.
2. Set `N := max (2 ^ K) (4 * d * 2 ^ K + 1)`. For any `X ≥ N`, let `M := Nat.log 2 X`, so
   `2 ^ M ≤ X < 2 ^ (M + 1)` and `K ≤ M`.
3. Partition any `S ⊆ [0, X)` satisfying `P` into `S_lo := {n ∈ S | n < 2 ^ K}` and the dyadic
   slices `S_k := {n ∈ S | 2 ^ k ≤ n < 2 ^ (k + 1)}` for `k ∈ [K, M]`.
4. Then `4 * d * S_lo.card ≤ 4 * d * 2 ^ K < X` and
   `∑_{k ∈ [K, M]} 4 * d * (S_k).card ≤ ∑_{k < M + 1} 2 ^ k < 2 ^ (M + 1) = 2 * 2 ^ M ≤ 2 * X`,
   giving `4 * (d * S.card) < 3 * X ≤ 4 * X`, hence `d * S.card < X`.
-/

private lemma sum_two_pow_range (m : ℕ) :
    (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1.H1 := by
  classical
  intro P hdyad d hd
  obtain ⟨K, hK⟩ := hdyad (4 * d) (by omega)
  let N : ℕ := max (2 ^ K) (4 * d * 2 ^ K + 1)
  refine ⟨N, fun X hX S hS => ?_⟩
  have hX_ge_pow : 2 ^ K ≤ X := le_trans (le_max_left _ _) hX
  have hX_gt_lo : 4 * d * 2 ^ K < X := by
    have h1 : 4 * d * 2 ^ K + 1 ≤ X := le_trans (le_max_right _ _) hX
    omega
  have hX_ne : X ≠ 0 := by omega
  let M : ℕ := Nat.log 2 X
  have h2M_le : 2 ^ M ≤ X := Nat.pow_log_le_self 2 hX_ne
  have hX_lt : X < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hKM : K ≤ M := by
    by_contra hlt
    have hle : M + 1 ≤ K := by omega
    have hpow : 2 ^ (M + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega
  let S_lo : Finset ℕ := S.filter (fun n => n < 2 ^ K)
  let S_k : ℕ → Finset ℕ := fun k => S.filter (fun n => 2 ^ k ≤ n ∧ n < 2 ^ (k + 1))
  have hlo_card : S_lo.card ≤ 2 ^ K := by
    have hsub : S_lo ⊆ Finset.range (2 ^ K) := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hS_sub : S ⊆ S_lo ∪ (Finset.Icc K M).biUnion S_k := by
    intro n hn
    by_cases hlt : n < 2 ^ K
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
    · refine Finset.mem_union_right _ ?_
      have hn_ge : 2 ^ K ≤ n := by omega
      have h2K_pos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
      have hn_ne : n ≠ 0 := by omega
      let k : ℕ := Nat.log 2 n
      have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_ne
      have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hKk : K ≤ k := by
        by_contra hbad
        have hle : k + 1 ≤ K := by omega
        have hpow : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
      have hkM : k ≤ M := by
        have hnX : n < X := (hS n hn).1
        by_contra hbad
        have hle : M + 1 ≤ k := by omega
        have hpow : 2 ^ (M + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hKk, hkM⟩, Finset.mem_filter.mpr ⟨hn, h2k_le, hn_lt⟩⟩
  have hS_card : S.card ≤ S_lo.card + ∑ k ∈ Finset.Icc K M, (S_k k).card :=
    (Finset.card_le_card hS_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsum_dyad :
      ∑ k ∈ Finset.Icc K M, 4 * d * (S_k k).card ≤ ∑ k ∈ Finset.Icc K M, 2 ^ k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkK : K ≤ k := (Finset.mem_Icc.mp hk).1
    have hbd := hK k hkK (S_k k) fun n hn => by
      rw [Finset.mem_filter] at hn
      exact ⟨hn.2.1, hn.2.2, (hS n hn.1).2⟩
    exact le_of_lt hbd
  have hIcc_sub : Finset.Icc K M ⊆ Finset.range (M + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  have hgeom : ∑ k ∈ Finset.Icc K M, 2 ^ k < 2 * X := by
    have h1 : ∑ k ∈ Finset.Icc K M, 2 ^ k ≤ ∑ k ∈ Finset.range (M + 1), 2 ^ k :=
      Finset.sum_mono_set_of_nonneg (fun _ => Nat.zero_le _) hIcc_sub
    have h2 : (∑ k ∈ Finset.range (M + 1), 2 ^ k) + 1 = 2 ^ (M + 1) :=
      sum_two_pow_range (M + 1)
    have h3 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ, mul_comm]
    omega
  have h4d_lo : 4 * d * S_lo.card < X :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (4 * d) hlo_card) hX_gt_lo
  have h4d_total : 4 * (d * S.card) < 4 * X := by
    have hmul : 4 * (d * S.card) ≤ 4 * d * S_lo.card + ∑ k ∈ Finset.Icc K M, 4 * d * (S_k k).card := by
      calc 4 * (d * S.card)
          = 4 * d * S.card := by ring
        _ ≤ 4 * d * (S_lo.card + ∑ k ∈ Finset.Icc K M, (S_k k).card) :=
            Nat.mul_le_mul_left (4 * d) hS_card
        _ = 4 * d * S_lo.card + 4 * d * ∑ k ∈ Finset.Icc K M, (S_k k).card := mul_add _ _ _
        _ = 4 * d * S_lo.card + ∑ k ∈ Finset.Icc K M, 4 * d * (S_k k).card := by
            rw [Finset.mul_sum]
    omega
  omega
