import OMAStatements.S_mo_271310

-- If a variable `xᵢ` occurs in `p`, pick `n` larger than every variable of `p`. Renaming by the
-- transposition `(i n)` fixes `p`, so every variable of `p`, in particular `xᵢ`, is the image
-- of a variable of `p`; the only preimage of `i` is `n`, which does not occur. Hence `p` has no
-- variables, so every coefficient except the constant one vanishes.

theorem OMA.solution : type_of% @OMA.S_mo_271310.main := by
  intro k _ p hp
  have hnov : ∀ i, i ∉ p.vars := by
    intro i hi
    set n := p.vars.sup id + 1 with hn
    have hnot : n ∉ p.vars := by
      intro h
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega
    have hi' : i ∈ (MvPolynomial.rename (Equiv.swap i n) p).vars := by
      rw [hp]; exact hi
    obtain ⟨j, hj, hji⟩ := MvPolynomial.mem_vars_rename _ _ hi'
    have : j = n := by
      have := congrArg (Equiv.swap i n) hji
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact this
    exact hnot (this ▸ hj)
  refine ⟨p.coeff 0, ?_⟩
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    obtain ⟨i, hi⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.2 (Ne.symm hm)
    apply hnov i
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨m, MvPolynomial.mem_support_iff.2 hne, hi⟩
