import Direct
import PositiveReplay
/-! Minimal positive reference orbits for the four ternary residues. -/

namespace TernaryAncestors
open Function TwoRunClock

private def trapped (f x : ℕ) : Prop :=
  x=1 ∨ x=2 ∨ (5≤f ∧ x=4) ∨ (f=7 ∧ (x=5 ∨ x=8))

private theorem stays {f x : ℕ} (h : trapped f x) : trapped f (T x) := by
  rcases h with rfl|rfl|⟨hf,rfl⟩|⟨rfl,hx⟩
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · rcases hx with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,Or.inr (by decide)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩))

theorem reference_minimum {f : ℕ} (mem : f∈phases) (b j : ℕ)
    (bp : 0 < b) (unit : b%3≠0) (ends : (T^[j]) b=f) : f≤b := by
  simp [phases] at mem
  by_contra! less
  have large : 1<f := by omega
  have inside : trapped f b := by unfold trapped; omega
  have closed (k : ℕ) : trapped f ((T^[k]) b) := by
    induction k with
    | zero => exact inside
    | succ k ih => rw [iterate_succ_apply']; exact stays ih
  have h := closed j
  rw [ends] at h; unfold trapped at h; omega

theorem phases_of_survivor {r : ℕ} (mem : r∈CollatzOrbitIntersection.survivors) : r%9∈phases := by
  have all : CollatzOrbitIntersection.survivors.all (fun r => decide (r%9∈phases))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all r mem)

theorem phase_unit {f : ℕ} (mem : f∈phases) : 0 < f ∧ f%3≠0 := by
  simp [phases] at mem; omega

end TernaryAncestors
