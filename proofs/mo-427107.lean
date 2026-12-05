import OMAStatements.S_mo_427107
import Mathlib


namespace OMA.P427107
open OMA.S_mo_427107

lemma edge_zero {V : Type} [DecidableEq V] (G : SimpleGraph V) {u v i j : V}
    (huv : G.Adj u v) (hij : ¬ G.Adj i j) : signedEdge u v i j = 0 := by
  unfold signedEdge vertexDelta
  by_cases h1 : i = u <;> by_cases h2 : j = v <;> by_cases h3 : i = v <;> by_cases h4 : j = u <;>
    simp only [h1, h2, h3, h4, if_true, if_false, mul_one, mul_zero, sub_zero, zero_sub] <;>
    subst_vars <;> simp_all [G.adj_comm]

lemma edge_skew {V : Type} [DecidableEq V] (u v i j : V) :
    signedEdge u v j i = -signedEdge u v i j := by
  unfold signedEdge; ring

lemma edge_sum {V : Type} [Fintype V] [DecidableEq V] (u v i : V) :
    ∑ j, signedEdge u v i j = vertexDelta u i - vertexDelta v i := by
  unfold signedEdge
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [vertexDelta]

lemma gen_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    triangleSpan G ≤ cycles G := by
  unfold triangleSpan
  rw [Submodule.span_le]
  rintro z ⟨a, b, c, hab, hbc, hca, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [triangleBoundary, edge_zero G hab hij, edge_zero G hbc hij, edge_zero G hca hij]
    ring
  · intro i j
    simp only [triangleBoundary]
    rw [edge_skew a b, edge_skew b c, edge_skew c a]
    ring
  · intro i
    simp only [triangleBoundary, Finset.sum_add_distrib, edge_sum]
    ring

end OMA.P427107

open OMA.S_mo_427107 in
theorem OMA.solution : type_of% @OMA.S_mo_427107.main := by
  intro V _ _ G
  unfold cliqueH1
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  constructor
  · intro h; rw [h]
  · intro h; exact le_antisymm (OMA.P427107.gen_le G) h
