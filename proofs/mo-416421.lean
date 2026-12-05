import OMAStatements.S_mo_416421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  intro x y
  refine ⟨rfl, ?_, ?_⟩
  · simp only [OMA.S_mo_416421.h₂, OMA.S_mo_416421.p₁, OMA.S_mo_416421.p₂]
    ring
  · simp only [OMA.S_mo_416421.h₃, OMA.S_mo_416421.p₁, OMA.S_mo_416421.p₂,
      OMA.S_mo_416421.p₃]
    ring
