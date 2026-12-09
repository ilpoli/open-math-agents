import LeastFailure
namespace A340420Search
open OMA.S_oeis_a340420 Function Finset Filter

def growthCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => growthCount n k + if up (jump^[k] n) then 1 else 0

/-- This upper bound allows the composite branch to discard its negative offset. -/
theorem affine_upper (n k : ℕ) :
    2^k * jump^[k] n + 2^k ≤ 3^(growthCount n k)*n + 3^k := by
  induction k with
  | zero => simp [growthCount]
  | succ k ih =>
    let x := jump^[k] n
    change 2^k*x + 2^k ≤ 3^(growthCount n k)*n + 3^k at ih
    rw [iterate_succ_apply',growthCount]
    change 2^(k+1)*jump x+2^(k+1) ≤ 3^(growthCount n k + (if up x then 1 else 0))*n+3^(k+1)
    have hpow : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
    by_cases h : up x
    · rw [if_pos h,pow_succ,pow_succ,pow_succ]
      have h' : 2*jump x ≤ 3*x+1 := by rw [jump,if_pos h]; omega
      nlinarith [Nat.mul_le_mul_left (2^k) h']
    · simp only [if_neg h,Nat.add_zero,pow_succ]
      have h' : 2*jump x ≤ x := by rw [jump,if_neg h]; omega
      calc
        _ = (2^k*(2*jump x)+2^k)+2^k := by ring
        _ ≤ (2^k*x+2^k)+2^k := by gcongr
        _ ≤ (3^(growthCount n k)*n+3^k)+3^k := Nat.add_le_add ih hpow
        _ ≤ _ := by have H := Nat.zero_le (3^k); omega

theorem tail_prime_prefix (n K B : ℕ) (hinj : Injective (fun t : ℕ => jump^[t] n)) :
    ∃ t k : ℕ, let y := jump^[t] n
               B<y ∧ y=4*k+3 ∧ candidate k ∧
               (∀ i, y≤jump^[i] y) ∧ (∀ i≤K, 2^i≤3^(growthCount y i)) := by
  classical
  have diverges : Tendsto (fun t : ℕ => jump^[t] n) atTop atTop := by
    simpa [Nat.cofinite_eq_atTop] using hinj.tendsto_cofinite
  obtain ⟨T,large⟩ := eventually_atTop.mp (diverges.eventually_ge_atTop (B+3^K+2))
  let P (v : ℕ) := ∃ j, T≤j ∧ jump^[j] n=v
  have hP : ∃ v, P v := ⟨_,T,le_rfl,rfl⟩
  let y := Nat.find hP
  obtain ⟨t,ht,eq⟩ := Nat.find_spec hP
  change jump^[t] n=y at eq
  have hy : B+3^K+2 ≤ y := by rw [← eq]; exact large t ht
  have low (i : ℕ) : y ≤ jump^[i] y := by
    apply Nat.find_min' hP
    exact ⟨i+t,by omega,by rw [iterate_add_apply,eq]⟩
  have nonneg := Nat.zero_le (3^K)
  have big1 : 1<y := lt_of_lt_of_le (by omega : 1<B+3^K+2) hy
  rcases descent_or_candidate big1 with ⟨i,_,bad⟩|⟨k,form,cand⟩
  · exact False.elim ((low i).not_gt bad)
  refine ⟨t,k,?_⟩
  dsimp only
  rw [eq]
  refine ⟨lt_of_lt_of_le (by omega : B<B+3^K+2) hy,form,cand,low,?_⟩
  intro i hi
  by_contra! h
  change 3^(growthCount y i)<2^i at h
  have A := affine_upper y i
  have D := Nat.mul_le_mul_left (2^i) (low i)
  have C := Nat.mul_le_mul_right y (show 3^(growthCount y i)+1 ≤ 2^i by omega)
  have I : 3^i ≤ 3^K := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.add_mul,one_mul] at C
  have le : 3^(growthCount y i)*y+y ≤ 3^(growthCount y i)*y+3^i :=
    C.trans (D.trans ((Nat.le_add_right _ _).trans A))
  have small := Nat.le_of_add_le_add_left le
  exact (not_lt_of_ge (small.trans I)) (lt_of_lt_of_le (by omega : 3^K<B+3^K+2) hy)

end A340420Search
#print axioms A340420Search.tail_prime_prefix
