import OMAStatements.S_mo_326691

-- Problem: Count necklaces with a fixed letter in the least rotation
-- Credit: @ilpoli

open Finset Function
open OMA.S_mo_326691

namespace NecklaceAlphabet
open scoped Classical

def support {n k : ℕ} (w : Fin n → Fin k) := Finset.univ.image w

def valid {n k : ℕ} (j : Fin n) (w : Fin n → Fin k) :=
  IsNecklace w ∧ ∀ i, w i ≤ w j

private theorem valid_embed {n a b : ℕ} (j : Fin n) (e : Fin a ↪o Fin b)
    (w : Fin n → Fin a) : valid j (e ∘ w) ↔ valid j w := by
  have lex : StrictMono (List.map e) := fun _ _ h ↦ List.map_lt (fun _ _ h ↦ e.strictMono h) h
  simp only [valid, IsNecklace, ← List.map_ofFn, ← List.map_rotate, lex.le_iff_le,
    Function.comp_apply, e.le_iff_le]

noncomputable def patterns (n m : ℕ) (j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin m ↦ valid j w ∧ support w = univ)).card

private theorem fiber_card {n k : ℕ} (j : Fin n) (s : Finset (Fin k)) :
    (Finset.univ.filter (fun w : Fin n → Fin k ↦ valid j w ∧ support w = s)).card =
    patterns n s.card j := by
  classical
  let e := s.orderEmbOfFin rfl
  let I := s.orderIsoOfFin rfl
  let f (w : Fin n → Fin s.card) := e ∘ w
  have hf : Injective f := fun u v h ↦ funext fun i ↦ e.injective (congrFun h i)
  unfold patterns
  rw [← Finset.card_image_of_injective _ hf]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hv, hs⟩
    have mem (i : Fin n) : w i ∈ s := hs ▸ mem_image_of_mem w (mem_univ i)
    let u (i : Fin n) := I.symm ⟨w i, mem i⟩
    have hu : f u = w := by
      funext i
      exact congrArg Subtype.val (I.apply_symm_apply ⟨w i, mem i⟩)
    refine ⟨u, ⟨(valid_embed j e u).mp (show valid j (f u) by rw [hu]; exact hv), ?_⟩, hu⟩
    apply eq_univ_of_forall
    intro x
    have hx : e x ∈ support w := hs.symm ▸ s.orderEmbOfFin_mem rfl x
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_univ _, e.injective ((congrFun hu i).trans hi)⟩
  · rintro ⟨u, ⟨hv, hs⟩, rfl⟩
    refine ⟨(valid_embed j e u).mpr hv, ?_⟩
    change (univ.image (e ∘ u)) = s
    rw [← Finset.image_image, show univ.image u = univ from hs]
    exact s.image_orderEmbOfFin_univ rfl

/-- For an alphabet of size k+1, the coefficient for r smaller letters counts
normalized necklaces using every one of r+1 letters. -/
theorem alphabet_sum (n k : ℕ) (j : Fin n) :
    count n (k+1) j = ∑ r ∈ range (k+1), k.choose r * patterns n (r+1) j := by
  classical
  let top := Fin.last k
  let lower : Finset (Fin (k+1)) := univ.erase top
  let words := univ.filter (fun w : Fin n → Fin (k+1) ↦ IsNecklace w ∧ w j = top)
  have hc : count n (k+1) j = words.card := by
    unfold count words
    congr 1
    ext w
    simp [top, Fin.ext_iff]
  have htop (w : Fin n → Fin (k+1)) (hw : w ∈ words) : top ∈ support w := by
    exact mem_image.mpr ⟨j, mem_univ _, (mem_filter.mp hw).2.2⟩
  let small (w : Fin n → Fin (k+1)) := (support w).erase top
  have maps : (↑words : Set _).MapsTo small lower.powerset := by
    intro w _
    apply mem_powerset.mpr
    exact erase_subset_erase _ (subset_univ _)
  rw [hc, card_eq_sum_card_fiberwise maps]
  have size : lower.card = k := by simp [lower]
  calc
    _ = ∑ s ∈ lower.powerset, patterns n (s.card+1) j := by
      apply sum_congr rfl
      intro s hs
      have hnot : top ∉ s := fun h ↦ (mem_erase.mp ((mem_powerset.mp hs) h)).1 rfl
      have hset : words.filter (fun w ↦ small w = s) =
          univ.filter (fun w ↦ valid j w ∧ support w = insert top s) := by
        ext w
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hw, he⟩
          obtain ⟨hneck, hj⟩ := (mem_filter.mp hw).2
          refine ⟨⟨hneck, fun i ↦ hj ▸ Fin.le_last (w i)⟩, ?_⟩
          rw [← he]; exact (insert_erase (htop w hw)).symm
        · rintro ⟨⟨hne, hmax⟩, he⟩
          have hm : top ∈ support w := he ▸ mem_insert_self _ _
          obtain ⟨i, _, hi⟩ := mem_image.mp hm
          have hj : w j = top := le_antisymm (Fin.le_last _) (hi ▸ hmax i)
          exact ⟨mem_filter.mpr ⟨mem_univ _, hne, hj⟩, by simp [small, he, hnot]⟩
      rw [hset, fiber_card, card_insert_of_notMem hnot]
    _ = _ := by
      rw [sum_powerset, size]
      apply sum_congr rfl
      intro r _
      simpa [size] using sum_powersetCard r lower (fun t ↦ patterns n (t+1) j)

theorem patterns_zero {n m : ℕ} (hm : n < m) (j : Fin n) : patterns n m j = 0 := by
  classical
  unfold patterns
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hs := (mem_filter.mp hw).2.2
  have h := Finset.card_image_le (s := (univ : Finset (Fin n))) (f := w)
  change (support w).card ≤ _ at h
  simp [hs] at h
  omega

/-- A fixed-length binomial formula whose coefficients are independent of alphabet size. -/
theorem count_formula (n k : ℕ) (j : Fin n) :
    count n (k+1) j = ∑ r ∈ range n, k.choose r * patterns n (r+1) j := by
  rw [alphabet_sum]
  rcases le_total (k+1) n with h | h
  · apply sum_subset (range_mono h)
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    simp [Nat.choose_eq_zero_of_lt (by omega : k < r)]
  · symm
    apply sum_subset (range_mono h)
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    simp [patterns_zero (by omega : n < r+1)]
/-- For fixed length and position, alphabets of sizes 1 through n determine the
answer for every alphabet. The right side uses only finite binomial sums. -/
theorem interpolation (n k : ℕ) (j : Fin n) :
    (count n (k+1) j : ℤ) =
      ∑ r ∈ range n, (k.choose r : ℤ) *
        ∑ t ∈ range (r+1), (-1 : ℤ)^(r-t) * r.choose t * count n (t+1) j := by
  let F (x : ℕ) : ℤ := count n (x+1) j
  let A (r : ℕ) : ℤ := patterns n (r+1) j
  have hF : F = ∑ r ∈ range n, A r • (fun x : ℕ ↦ (x.choose r : ℤ)) := by
    funext x
    simp [F, A, count_formula, mul_comm, Finset.sum_apply]
  have coeff (r : ℕ) (hr : r ∈ range n) :
      ∑ t ∈ range (r+1), (-1 : ℤ)^(r-t) * r.choose t * count n (t+1) j = A r := by
    calc
      _ = (fwdDiff 1)^[r] F 0 := by
        simp [fwdDiff_iter_eq_sum_shift, F]
      _ = A r := by
        rw [hF, fwdDiff_iter_finsetSum, Finset.sum_apply]
        simp only [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero]
        simp [hr]
  simp_rw [Finset.sum_congr rfl fun r hr ↦
    congrArg (fun z : ℤ ↦ (k.choose r : ℤ) * z) (coeff r hr)]
  simpa [A] using congrArg (fun v : ℕ ↦ (v : ℤ)) (count_formula n k j)

end NecklaceAlphabet

theorem OMA.solution : type_of% @OMA.S_mo_326691.main := by
  intro n k j
  have sample (t : ℕ) : (count n (t+1) j : ℤ) =
      ∑ w : Fin n → Fin (t+1), if IsNecklace w ∧ (w j : ℕ) = t then (1 : ℤ) else 0 := by
    unfold count
    simp only [Nat.add_sub_cancel, Finset.sum_boole]
  rw [NecklaceAlphabet.interpolation n k j]
  exact sum_congr rfl fun r _ ↦ congrArg (fun z : ℤ ↦ (k.choose r : ℤ) * z)
    (sum_congr rfl fun t _ ↦ congrArg (fun z : ℤ ↦ (-1 : ℤ)^(r-t) * r.choose t * z) (sample t))
