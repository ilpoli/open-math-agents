import Cylinders
import Reference

/-! Exact direct-ancestor lengths on the delayed-meeting progressions. -/

namespace TernaryAncestors
open CollatzOrbitIntersection

private theorem factor_class {f : ℕ} (hm : f∈phases) :
    let d := direct f
    Odd (d.modulus/R) ∧ R*(d.modulus/R)=d.modulus ∧ R*(d.residue/R)+f=d.residue := by
  simp [phases] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> decide

theorem simultaneous {r : ℕ} (mem : r∈survivors) (H low : ℕ) :
    ∃ n : ℕ, low < n ∧ n%4608=r ∧ FirstAncestorAt n (direct (r%9)).clock ∧ Delayed H n := by
  have fm := phases_of_survivor mem
  let d := direct (r%9)
  obtain ⟨odd,mul,add⟩ := factor_class fm
  obtain ⟨n,high,rem,⟨t,nt⟩,delay⟩ := delayed_on mem H low (d.modulus/R) (d.residue/R) odd
  have eq : n=d.modulus*t+d.residue := by
    rw [nt,mul_add,←mul_assoc,mul,add_assoc,add]
  exact ⟨n,high,rem,eq ▸ direct_exact fm t,delay⟩

#print axioms simultaneous
end TernaryAncestors
