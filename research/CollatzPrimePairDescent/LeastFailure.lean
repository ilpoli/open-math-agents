import OMAStatements.S_oeis_a340420
namespace A340420Search
open OMA.S_oeis_a340420 Function

/-- Compress an odd step and the halving that immediately follows it. -/
def up (n : ℕ) : Prop := n % 2 = 1 ∧ n.Prime
instance (n : ℕ) : Decidable (up n) := by unfold up; infer_instance

def jump (n : ℕ) := if up n then (3*n+1)/2 else n/2

def reaches (n : ℕ) := ∃ i : ℕ, step^[i] n = 1

theorem jump_path (n : ℕ) : ∃ i : ℕ, step^[i] n = jump n := by
  by_cases he : n%2=0
  · exact ⟨1,by simp [step,jump,up,he]⟩
  have ho : n%2=1 := by omega
  by_cases hp : n.Prime
  · refine ⟨2,?_⟩
    change step (step n) = _
    have h : step n=3*n+1 := by simp [step,he,hp]
    rw [h]; simp [step,jump,up,ho,hp,show (3*n+1)%2=0 by omega]
  · refine ⟨2,?_⟩
    change step (step n) = _
    rw [show step n=n-1 by simp [step,he,hp]]
    rw [show step (n-1)=(n-1)/2 by simp [step,show (n-1)%2=0 by omega]]
    simp [jump,up,hp]; omega

theorem step_back {x y : ℕ} (p : ∃ i, step^[i] x=y) : reaches y → reaches x := by
  obtain ⟨i,rfl⟩ := p
  rintro ⟨j,h⟩
  exact ⟨j+i,by rwa [iterate_add_apply]⟩

theorem jump_back {x : ℕ} : reaches (jump x) → reaches x := step_back (jump_path x)

theorem jump_pos {x : ℕ} (hx : 1<x) : 0<jump x := by unfold jump; split <;> omega

/-- The extra alternatives at the third and fourth shortcuts contain a third prime. -/
def candidate (k : ℕ) : Prop :=
  (4*k+3).Prime ∧ (6*k+5).Prime ∧ (up (9*k+8) ∨ up ((9*k+8)/2))

theorem descent_or_candidate {n : ℕ} (hn : 1<n) :
    (∃ i : ℕ, 0<jump^[i] n ∧ jump^[i] n<n) ∨ ∃ k, n=4*k+3 ∧ candidate k := by
  by_cases h : up n
  case neg =>
    left; exact ⟨1,by simpa using jump_pos hn,by simp [jump,h]; omega⟩
  have h1 : jump n = (3*n+1)/2 := if_pos h
  by_cases h' : up (jump n)
  case neg =>
    left
    refine ⟨2,?_,?_⟩
    all_goals rw [show jump^[2] n=jump (jump n) by rfl,show jump (jump n)=jump n/2 from if_neg h',h1]; omega
  obtain ⟨oddn,prime⟩ := h
  obtain ⟨oddy,primey⟩ := h'
  rw [h1] at oddy primey
  let k := n/4
  have eq : n=4*k+3 := by dsimp [k]; omega
  have h2 : jump n=6*k+5 := by omega
  have h3 : jump (jump n)=9*k+8 := by
    have hu : up (jump n) := ⟨h1 ▸ oddy,h1 ▸ primey⟩
    rw [jump,if_pos hu,h2]; omega
  by_cases a : up (9*k+8)
  · exact Or.inr ⟨k,eq,eq ▸ prime,by simpa [← h2,h1] using primey,Or.inl a⟩
  by_cases b : up ((9*k+8)/2)
  · exact Or.inr ⟨k,eq,eq ▸ prime,by simpa [← h2,h1] using primey,Or.inr b⟩
  left
  refine ⟨4,?_,?_⟩
  all_goals simp only [show jump^[4] n=jump (jump (jump (jump n))) by rfl,h3,
    show jump (9*k+8)=(9*k+8)/2 from if_neg a,
    show jump ((9*k+8)/2)=(9*k+8)/2/2 from if_neg b]; omega

theorem iter_back (i n : ℕ) : reaches (jump^[i] n) → reaches n := by
  induction i with
  | zero => exact id
  | succ i ih => rw [iterate_succ_apply']; exact ih ∘ jump_back

theorem main_iff : (type_of% @OMA.S_oeis_a340420.main) ↔
    ∀ k, candidate k → reaches (4*k+3) := by
  constructor
  · intro h k _; exact h _ (by omega)
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases one : n=1
    · exact ⟨0,by simpa using one⟩
    rcases descent_or_candidate (by omega : 1<n) with ⟨i,hp,hlt⟩|⟨k,rfl,hk⟩
    · exact iter_back i n (ih _ hlt hp)
    · exact h k hk

theorem residue_triples (k : ℕ) (hk : candidate k) :
    ∃ a : ℕ, (k=4*a+1 ∧ (36*a+17).Prime) ∨
      (k=4*a+2 ∧ (18*a+13).Prime) ∨
      (k=4*a+3 ∧ ((36*a+35).Prime ∨ (18*a+17).Prime)) := by
  refine ⟨k/4,?_⟩
  obtain ⟨_,_,⟨odd,h⟩|⟨odd,h⟩⟩ := hk
  · by_cases c : k%4=1
    · exact Or.inl ⟨by omega,by rwa [show 36*(k/4)+17=9*k+8 by omega]⟩
    · exact Or.inr (Or.inr ⟨by omega,Or.inl (by rwa [show 36*(k/4)+35=9*k+8 by omega])⟩)
  · have R : k=4*(k/4) ∨ k=4*(k/4)+1 ∨ k=4*(k/4)+2 ∨ k=4*(k/4)+3 := by omega
    rcases R with r|r|r|r
    · have eq : (9*k+8)/2 = 18*(k/4)+4 := by omega
      rw [eq] at odd; omega
    · have eq : (9*k+8)/2 = 18*(k/4)+8 := by omega
      rw [eq] at odd; omega
    · exact Or.inr (Or.inl ⟨r,by rwa [show 18*(k/4)+13=(9*k+8)/2 by omega]⟩)
    · exact Or.inr (Or.inr ⟨r,Or.inr (by rwa [show 18*(k/4)+17=(9*k+8)/2 by omega])⟩)
end A340420Search
#print axioms A340420Search.main_iff
#print axioms A340420Search.residue_triples
