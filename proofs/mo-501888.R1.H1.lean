import OMAReductions.R_mo_501888_R1
import Mathlib

namespace MO501888H1
open Finset

def good : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => (x % 5 == 0 || x % 5 == 4) && good k (x / 5)

def gen : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (gen k).flatMap (fun y => [5 * y, 4 + 5 * y])

theorem mem_gen : ∀ k x, x < 5 ^ k → good k x = true → x ∈ gen k := by
  intro k
  induction k with
  | zero =>
    intro x hx _
    have : x = 0 := by simpa using hx
    subst this; simp [gen]
  | succ k ih =>
    intro x hx hg
    simp only [good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
    obtain ⟨hd, hg⟩ := hg
    have hy : x / 5 < 5 ^ k := by rw [pow_succ] at hx; omega
    have := ih (x / 5) hy hg
    simp only [gen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨x / 5, this, by omega⟩

theorem good_mod : ∀ k x, good k (x % 5 ^ k) = good k x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    simp only [good]
    have h1 : x % 5 ^ (k + 1) % 5 = x % 5 :=
      Nat.mod_mod_of_dvd x (dvd_pow_self 5 (by omega))
    have h2 : x % 5 ^ (k + 1) / 5 = x / 5 % 5 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]

theorem good_zero : ∀ k, good k 0 = true := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [good, ih]

def D (N : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i)

theorem D_succ (N : ℕ) (a : ℕ → ℕ) : D (N + 1) a = a (N + 1) + 5 * D N a := by
  unfold D
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have h : ∀ i ∈ Finset.Icc 1 N, a i * 5 ^ (N + 1 - i) = 5 * (a i * 5 ^ (N - i)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [show N + 1 - i = (N - i) + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Nat.sub_self, pow_zero, mul_one, add_comm]

theorem good_D (a : ℕ → ℕ) : ∀ N, (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    ∀ k, good k (D N a) = true := by
  intro N
  induction N with
  | zero => intro _ k; simp [D, good_zero]
  | succ N ih =>
    intro ha k
    have ha' : ∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4 := by
      intro i hi; rw [Finset.mem_Icc] at hi
      exact ha i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    have hd := ha (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [D_succ]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      have : (a (N + 1) + 5 * D N a) / 5 = D N a := by omega
      rw [this]; exact ih ha' k

def chk (n k : ℕ) : Bool :=
  (gen k).all (fun r => (n * n * r) % 5 ^ k != 5 ^ k - 1) &&
    (List.range k).all (fun N => N == 0 || (gen N).all (fun r => n * n * r != 5 ^ N - 1))

def kt : List ℕ := [0,0,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,5,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,5,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,5,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,5,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,7,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,6,1,2,1,1,2,1,3,1,1,2,1,2,1,1,5,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,6,1,1,2,1,2,1,1,3,1,2,1,1,2,1,5,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,5,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,6,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,7,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,7,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,6,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,5,1,5,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,6,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,10,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,5,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,6,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,5,1,4,1,1,2,1,2,1,1,3,1,2,1,1,2,1,4,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,5,1,2,1,1,2,1,3,1,1,2,1,2,1,1,6,1,3,1,1,2,1,2,1,1,3,1,2,1,1,2,1,3,1,1,2,1,2,1,1,3,1,5,1,1,2,1,2,1,1,3,1,2,1,1,2,1,5,1,1,2,1,2,1,1,3,1,3,1,1,2,1,2,1,1,4,1,2,1,1,2,1,3,1,1,2,1,2,1,1,4,1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table : ∀ n < 1001, (2 ≤ n → chk n (kt.getD n 0) = true) := by
  decide +kernel

theorem sub_mod (k N : ℕ) (h : k ≤ N) : (5 ^ N - 1) % 5 ^ k = 5 ^ k - 1 := by
  have hA : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hB : 1 ≤ 5 ^ (N - k) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, 5 ^ (N - k) = c + 1 := ⟨5 ^ (N - k) - 1, by omega⟩
  have hN : 5 ^ N = 5 ^ k * (c + 1) := by rw [← hc, ← pow_add]; congr 1; omega
  have e : 5 ^ k * (c + 1) = 5 ^ k * c + 5 ^ k := by ring
  rw [hN, e, show 5 ^ k * c + 5 ^ k - 1 = (5 ^ k - 1) + 5 ^ k * c by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end MO501888H1

open MO501888H1 in
theorem OMA.solution : OMA.R_mo_501888_R1.H1 := by
  intro N n a hN hn2 hn1000 ha heq
  have hc := table n (by omega) hn2
  unfold chk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  set k := kt.getD n 0
  have heq' : n * n * D N a = 5 ^ N - 1 := by rw [heq]; unfold D; ring
  have hgood := good_D a N ha
  have hpos : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have hDlt : D N a < 5 ^ N := by
    have : D N a ≤ n * n * D N a := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  by_cases hNk : k ≤ N
  · have hr : D N a % 5 ^ k ∈ gen k :=
      mem_gen k _ (Nat.mod_lt _ (by positivity)) (by rw [good_mod]; exact hgood k)
    have := List.all_eq_true.mp h1 _ hr
    have hm : n * n * (D N a % 5 ^ k) % 5 ^ k = 5 ^ k - 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, heq', sub_mod k N hNk]
    rw [hm] at this
    simp at this
  · push_neg at hNk
    have := List.all_eq_true.mp h2 N (List.mem_range.mpr hNk)
    have hD : D N a ∈ gen N := mem_gen N _ hDlt (hgood N)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · omega
    · have := List.all_eq_true.mp h _ hD
      rw [heq'] at this
      simp at this
