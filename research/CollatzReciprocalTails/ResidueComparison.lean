import ResidueCutoff
import OMAStatements.S_oeis_a304174

namespace OrbitBlocks
namespace Comparison
open Function
open OMA.S_oeis_a304174 (halvings)

def ordinary := OMA.S_oeis_a304174.T

def residue (n j : ℕ) : ℚ := 2^(halvings n j) / ((3:ℚ)^(j-halvings n j)*n)

lemma halvings_succ (n j : ℕ) : halvings n (j+1) =
    halvings n j + if (ordinary^[j] n)%2 = 0 then 1 else 0 := by
  simp [halvings,ordinary,Finset.range_add_one,Finset.filter_insert]
  split <;> simp_all

theorem ordinary_counts (a t : ℕ) : ordinary^[t+odds t a] a = T^[t] a ∧
    halvings a (t+odds t a) = t := by
  induction t with
  | zero => simp [odds,halvings]
  | succ t ih =>
    obtain ⟨hit,hc⟩ := ih
    rw [odds_succ,iterate_succ_apply' T]
    generalize hy : T^[t] a = y at *
    by_cases h : y%2=0
    · rw [h,show t+1+(odds t a+0)=t+odds t a+1 by omega,halvings_succ,iterate_succ_apply',hit,hc]
      simp [T,ordinary,OMA.S_oeis_a304174.T,h]
    · have hodd : y%2=1 := by omega
      have hy1 : ordinary y = 3*y+1 := by simp [ordinary,OMA.S_oeis_a304174.T,h]
      have he : (3*y+1)%2=0 := by omega
      rw [hodd,show t+1+(odds t a+1)=(t+odds t a+1)+1 by omega,
        halvings_succ,halvings_succ,iterate_succ_apply' ordinary (t+odds t a+1),
        iterate_succ_apply' ordinary (t+odds t a),hit,hy1,hc]
      simp [T,ordinary,OMA.S_oeis_a304174.T,h,he]

/-- The factor estimate expressed in the exact ordinary-map operation counts. -/
theorem ordinary_cutoff {a t : ℕ}
    (distinct : Set.InjOn (fun i => T^[i] a) (Finset.range t : Set ℕ))
    (k : ℕ) (large : ∀ i<t, 32^k ≤ T^[i] a) :
    let j := t+odds t a
    (1-tailBound k/3) * (2:ℚ)^(halvings a j) * (ordinary^[j] a : ℕ) ≤
      (3:ℚ)^(j-halvings a j)*a := by
  dsimp only
  rw [(ordinary_counts a t).1,(ordinary_counts a t).2, Nat.add_sub_cancel_left]
  exact cutoff distinct k large

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem data993 : ordinary^[93] 993 = 1 ∧
    (∀ i : Fin 93, ordinary^[i.val] 993 ≠ 1) ∧ halvings 993 93 = 61 := by decide +kernel

theorem data891793 : ordinary^[139] 891793 = 1 ∧
    (∀ i : Fin 139, ordinary^[i.val] 891793 ≠ 1) ∧ halvings 891793 139 = 93 := by decide +kernel

theorem gap : residue 993 93 * (1-tailBound 295/3) < residue 891793 139 ∧
    residue 891793 139 < residue 993 93 * (1-tailBound 296/3) := by
  unfold residue
  rw [data993.2.2,data891793.2.2]
  decide +kernel

theorem cutoff_size : 10^445 ≤ (32:ℕ)^296 ∧ (32:ℕ)^296 < 10^446 := by decide +kernel

#print axioms ordinary_cutoff
#print axioms gap
#print axioms cutoff_size
end Comparison
end OrbitBlocks
