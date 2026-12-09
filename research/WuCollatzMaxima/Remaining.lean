import WuRange
import WuPrefix
namespace WuMaxima
open OMA.S_oeis_a087970 Function

private theorem next_safe {B x : ℕ} (h : Safe B x) : Safe B (collatzStep x) := by
  intro i
  simpa only [iterate_succ_apply] using h (i+1)

private theorem half_safe {B x : ℕ} (h : Safe B x) : Safe B (half x) := by
  by_cases he : x%2=0
  · simpa only [half,collatzStep,if_pos he] using next_safe h
  · have link : collatzStep (collatzStep x)=half x := by
      rw [collatzStep,collatzStep,if_neg he,half,if_neg he]
      split <;> omega
    rw [← link]; exact next_safe (next_safe h)

private theorem peak_mem {B y : ℕ} (h : Safe B y) (t : ℕ) (ho : half^[t] y % 2 = 1) :
    3*half^[t] y+1 ≤ B := by
  have H (i : ℕ) : Safe B (half^[i] y) := by
    induction i with
    | zero => exact h
    | succ i ih => rw [iterate_succ_apply']; exact half_safe ih
  simpa only [iterate_one,collatzStep,ho,if_false,one_ne_zero] using H t 1

-- The raw-to-half-step induction is also used in the merged
-- oeis-a087970.R1.H1.R1 reduction by @tannerbahora.
private theorem of_peaks {B : ℕ} (i : ℕ) : ∀ x : ℕ, x ≤ B →
    (∀ t, half^[t] x % 2 = 1 → 3*half^[t] x+1 ≤ B) → collatzStep^[i] x ≤ B := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro x hx peaks
    have tail (t : ℕ) : half^[t] (half x)%2=1 → 3*half^[t] (half x)+1 ≤ B := by
      simpa only [iterate_succ_apply] using peaks (t+1)
    cases i with
    | zero => exact hx
    | succ i =>
      by_cases he : x%2=0
      · have step : collatzStep x = half x := by simp [collatzStep,half,he]
        rw [iterate_succ_apply,step]
        exact ih i (by omega) _ (by simpa [half,he] using (Nat.div_le_self x 2).trans hx) tail
      · have peak : 3*x+1 ≤ B := peaks 0 (by change x%2=1; omega)
        have step : collatzStep x = 3*x+1 := by simp [collatzStep,he]
        cases i with
        | zero => simpa [step] using peak
        | succ i =>
          have next : collatzStep (3*x+1) = half x := by
            simp only [collatzStep,half,he,if_false]; split <;> omega
          rw [iterate_succ_apply,step,iterate_succ_apply,next]
          exact ih i (by omega) _ (by simpa [half,he] using (Nat.div_le_self (3*x+1) 2).trans peak) tail

def Remaining : Prop :=
  ∀ u : ℕ, u ≤ 1 → ∀ k : ℕ, 1024 ≤ k → ∀ t : ℕ,
    let y := 2^u*3^k+1
    7*((k-2)/10) < oddCount y t - (t-oddCount y t) →
    half^[t] y % 2 = 1 → 3*half^[t] y+1 ≤ 3*2^u*4^k+4

theorem remaining_iff : (type_of% @OMA.S_oeis_a087970.main) ↔ Remaining := by
  constructor
  · intro root u hu k hk t
    dsimp only
    intro _ ho
    obtain ⟨h1,h2⟩ := OMA.R_oeis_a087970_R1.sharp root
    apply peak_mem _ t ho
    interval_cases u
    · simpa [Safe] using h1 k (by omega)
    · simpa [Safe] using h2 k (by omega)
  · intro rest
    have bounds (u k : ℕ) (hu : u ≤ 1) (hk : 6 ≤ k) :
        Safe (3*2^u*4^k+4) (2^u*3^k+1) := by
      have eq : 3*2^(u+2*k)+4 = 3*2^u*4^k+4 := by rw [pow_add,pow_mul]; ring
      by_cases hsmall : k < 1024
      · have g := range_max (n:=u+2*k) (by omega) (by omega)
        have phase := OMA.R_oeis_a087970_R1.phase k u
        intro j
        have h := g.2 (Set.mem_range_self (j+3*k))
        change collatzStep^[j+3*k] (2^(u+2*k)+1) ≤ _ at h
        rw [iterate_add_apply,phase,eq,mul_comm (3^k) (2^u)] at h
        exact h
      · have peaks (t : ℕ) (ho : half^[t] (2^u*3^k+1)%2=1) :
            3*half^[t] (2^u*3^k+1)+1 ≤ 3*2^u*4^k+4 := by
          by_cases h : oddCount (2^u*3^k+1) t - (t-oddCount (2^u*3^k+1) t) ≤ 7*((k-2)/10)
          · exact balanced_peaks k (2^u) t (by omega) (Nat.one_le_pow _ _ (by decide)) h
          · exact rest u hu k (by omega) t (by omega) ho
        intro i
        apply of_peaks i _ _ peaks
        have le := Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left (by decide : 3 ≤ 4) k)
        rw [mul_assoc]; omega
    apply OMA.R_oeis_a087970_R1.main
    · intro k hk; simpa [Safe] using bounds 0 k (by decide) hk
    · intro k hk; simpa [Safe] using bounds 1 k (by decide) hk

#print axioms remaining_iff
end WuMaxima
