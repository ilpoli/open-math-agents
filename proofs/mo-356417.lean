import OMAStatements.S_mo_356417

/-!
For `n = 10806` the products are not injective on the subsets of `{1, …, 421}`:
`(n + 2)(n + 417) = 10808 · 11223 = 10836 · 11194 = (n + 30)(n + 388)`.
So no threshold can be at most `10806`.
-/

open OMA.S_mo_356417

theorem OMA.solution : type_of% @OMA.S_mo_356417.main := by
  intro n0 h
  by_contra hle
  have h1 := h 10806 (by omega) {2, 417} {30, 388} (by decide) (by decide) (by decide)
  exact absurd h1 (by decide)
