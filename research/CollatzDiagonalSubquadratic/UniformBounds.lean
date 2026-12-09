import PackedCounts
import PrunedPaths
namespace DiagonalGrowth
open DiagonalCertificate OMA.S_oeis_a066861 Function Finset

def RowLower (row : Array ℕ) (k : ℕ) : Prop :=
  ∀ s, s<11 → ∀ y, entry (row[s]!) (y%243) ≤ pruned k s y

theorem base_lower : RowLower row0 0 := by
  intro s hs y
  have a := List.all_eq_true.mp row0_ok s (List.mem_range.mpr hs)
  have b := List.all_eq_true.mp a (y%243) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [pruned,Nat.mod_mod_of_dvd y (by decide : 3 ∣ 243)] using of_decide_eq_true b

theorem next_lower {a b : Array ℕ} {k : ℕ} (prev : RowLower a k)
    (test : (List.range 11).all (fun s => (List.range 729).all
      (valid (b[s]!) (a[s]!) (a[s-1]!) s)) = true) : RowLower b (k+1) := by
  intro s hs y
  have p := List.all_eq_true.mp test s (List.mem_range.mpr hs)
  have t := List.all_eq_true.mp p (y%729) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have rem : y%729%243=y%243 := by omega
  have dbl : 2*(y%729)%243=2*y%243 := by omega
  have mod3 : y%729%3=y%3 := by omega
  have E := prev s hs (2*y)
  unfold valid at t
  have v := of_decide_eq_true t
  rw [rem,dbl,mod3] at v
  rw [pruned]
  by_cases h : y%3=2
  · have oddrem : ((2*(y%729)-1)/3)%243=((2*y-1)/3)%243 := by omega
    rw [if_pos h,oddrem] at v
    rw [if_pos h]
    exact v.trans (Nat.add_le_add E (prev (s-1) (by omega) ((2*y-1)/3)))
  · simpa [h] using v.trans (by simpa [h] using E : _ ≤ pruned k s (2*y))

theorem lower1 : RowLower row1 1 := next_lower base_lower row1_ok
theorem lower2 : RowLower row2 2 := next_lower lower1 row2_ok
theorem lower3 : RowLower row3 3 := next_lower lower2 row3_ok
theorem lower4 : RowLower row4 4 := next_lower lower3 row4_ok
theorem lower5 : RowLower row5 5 := next_lower lower4 row5_ok
theorem lower6 : RowLower row6 6 := next_lower lower5 row6_ok
theorem lower7 : RowLower row7 7 := next_lower lower6 row7_ok
theorem lower8 : RowLower row8 8 := next_lower lower7 row8_ok
theorem lower9 : RowLower row9 9 := next_lower lower8 row9_ok
theorem lower10 : RowLower row10 10 := next_lower lower9 row10_ok
theorem lower11 : RowLower row11 11 := next_lower lower10 row11_ok
theorem lower12 : RowLower row12 12 := next_lower lower11 row12_ok
theorem lower13 : RowLower row13 13 := next_lower lower12 row13_ok
theorem lower14 : RowLower row14 14 := next_lower lower13 row14_ok
theorem lower15 : RowLower row15 15 := next_lower lower14 row15_ok
theorem lower16 : RowLower row16 16 := next_lower lower15 row16_ok
theorem lower17 : RowLower row17 17 := next_lower lower16 row17_ok
theorem lower18 : RowLower row18 18 := next_lower lower17 row18_ok
theorem lower19 : RowLower row19 19 := next_lower lower18 row19_ok
theorem lower20 : RowLower row20 20 := next_lower lower19 row20_ok
theorem lower21 : RowLower row21 21 := next_lower lower20 row21_ok
theorem lower22 : RowLower row22 22 := next_lower lower21 row22_ok
theorem lower23 : RowLower row23 23 := next_lower lower22 row23_ok
theorem lower24 : RowLower row24 24 := next_lower lower23 row24_ok
theorem lower25 : RowLower row25 25 := next_lower lower24 row25_ok
theorem lower26 : RowLower row26 26 := next_lower lower25 row26_ok
theorem lower27 : RowLower row27 27 := next_lower lower26 row27_ok
theorem lower28 : RowLower row28 28 := next_lower lower27 row28_ok
theorem lower29 : RowLower row29 29 := next_lower lower28 row29_ok
theorem lower30 : RowLower row30 30 := next_lower lower29 row30_ok
theorem lower31 : RowLower row31 31 := next_lower lower30 row31_ok
theorem lower32 : RowLower row32 32 := next_lower lower31 row32_ok
theorem lower33 : RowLower row33 33 := next_lower lower32 row33_ok
theorem lower34 : RowLower row34 34 := next_lower lower33 row34_ok
theorem lower35 : RowLower row35 35 := next_lower lower34 row35_ok
theorem lower36 : RowLower row36 36 := next_lower lower35 row36_ok
theorem lower37 : RowLower row37 37 := next_lower lower36 row37_ok
theorem lower38 : RowLower row38 38 := next_lower lower37 row38_ok
theorem lower39 : RowLower row39 39 := next_lower lower38 row39_ok
theorem lower40 : RowLower row40 40 := next_lower lower39 row40_ok

theorem block25 (y : ℕ) (hy : y%3≠0) : 250 ≤ pruned 25 6 y := by
  have t := List.all_eq_true.mp bound25 (y%243) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have v := of_decide_eq_true t
  rw [Nat.mod_mod_of_dvd y (by decide : 3 ∣ 243)] at v
  exact (v.resolve_left hy).trans (lower25 6 (by decide) y)

theorem block40 (y : ℕ) (hy : y%3≠0) : 14168 ≤ pruned 40 10 y := by
  have t := List.all_eq_true.mp bound40 (y%243) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have v := of_decide_eq_true t
  rw [Nat.mod_mod_of_dvd y (by decide : 3 ∣ 243)] at v
  exact (v.resolve_left hy).trans (lower40 10 (by decide) y)
end DiagonalGrowth
