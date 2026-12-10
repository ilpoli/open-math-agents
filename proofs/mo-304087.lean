import OMAStatements.S_mo_304087

/-!
For disjoint finite sets A, B and C, choose n elements from A and C
together, of which k lie in A. Then select k elements from those k and B.
If the second selection uses j elements of B, it omits j of the selected
A elements. Record the j omitted A elements and the j selected B elements.
The other n-j elements of the first selection are freely chosen from the
remaining A and all of C. These records determine both selections.

The proof below reindexes exactly this count using the generalized
Vandermonde identity and the nested-subset identity. Specializing the
upper indices to x, y and y+z makes the count symmetric in x and y.
Credit: @ilpoli
-/

open Finset
open Ring (choose)

variable {K : Type*} [Field K] [CharZero K]

private lemma vandermondeRange (a b : K) (n : ℕ) :
    choose (a+b) n = ∑ j ∈ range (n+1), choose a j * choose b (n-j) := by
  rw [Ring.add_choose_eq n (Commute.all a b)]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => choose a i * choose b j) n

private lemma reflected (x y : K) (h : x+y = -1) (k : ℕ) :
    ∑ j ∈ range (k+1), choose y j * (k.choose j : K) = (-1 : K)^k * choose x k := by
  have he : ∑ j ∈ range (k+1), choose y j * (k.choose j : K) = choose (y + k) k := by
    rw [vandermondeRange]
    apply sum_congr rfl
    intro j hj
    rw [Ring.choose_natCast, Nat.choose_symm (by simpa using hj : j ≤ k)]
  rw [he, show y + k = -(-y - k) by ring, Ring.choose_neg]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [show -y - (k : K) + k - 1 = x by linear_combination -h]

omit [CharZero K] in
private lemma triangle (f : ℕ → ℕ → K) (n : ℕ) :
    ∑ k ∈ range (n+1), ∑ j ∈ range (k+1), f j k =
    ∑ j ∈ range (n+1), ∑ d ∈ range (n-j+1), f j (j+d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun k => ∑ j ∈ range (k+1), f j k), ih,
      sum_range_succ (fun j => ∑ d ∈ range (n+1-j+1), f j (j+d))]
    simp only [Nat.sub_self, Nat.zero_add, sum_range_one, Nat.add_zero]
    have split (j : ℕ) (hj : j ∈ range (n+1)) :
        ∑ d ∈ range (n+1-j+1), f j (j+d) =
        (∑ d ∈ range (n-j+1), f j (j+d)) + f j (n+1) := by
      have hj' := mem_range.mp hj
      rw [show n+1-j = n-j+1 by omega, sum_range_succ]
      congr 2
      omega
    rw [sum_congr rfl split, sum_add_distrib, sum_range_succ (fun j => f j (n+1))]
    abel

private lemma symmetricExpansion (x y z : K) (h : x+y = -1) (n : ℕ) :
    ∑ k ∈ range (n+1), (-1 : K)^k * choose x k ^ 2 * choose (y+z) (n-k) =
    ∑ j ∈ range (n+1), choose x j * choose y j * choose (z-1-j) (n-j) := by
  let f (j k : ℕ) := choose x j * choose y j * (choose (x-j) (k-j) * choose (y+z) (n-k))
  have row (k : ℕ) :
      (-1 : K)^k * choose x k ^ 2 * choose (y+z) (n-k) =
      ∑ j ∈ range (k+1), f j k := by
    calc
      _ = ((-1 : K)^k * choose x k) * (choose x k * choose (y+z) (n-k)) := by ring
      _ = _ := by
        rw [← reflected x y h, sum_mul]
        apply sum_congr rfl
        intro j hj
        have nested := Ring.choose_smul_choose x (by simpa using hj : j ≤ k)
        rw [nsmul_eq_mul] at nested
        dsimp only [f]
        linear_combination choose y j * choose (y+z) (n-k) * nested
  simp_rw [row]
  rw [triangle]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show z-1-(j : K) = (x-j)+(y+z) by linear_combination -h,
    vandermondeRange, mul_sum]
  apply sum_congr rfl
  intro d hd
  dsimp only [f]
  rw [show j+d-j = d by omega, show n-(j+d) = n-j-d by omega]

theorem OMA.solution : type_of% @OMA.S_mo_304087.main := by
  intro K _ _ n x y z h
  rw [symmetricExpansion x y z h, symmetricExpansion y x z (by rwa [add_comm])]
  apply sum_congr rfl
  intro j _
  rw [mul_comm (choose x j) (choose y j)]
