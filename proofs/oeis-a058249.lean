import OMAStatements.S_oeis_a058249

open OMA.S_oeis_a058249

private lemma gap_unique (x d e : ℕ) (hd : IsPrimeGapAt x d) (he : IsPrimeGapAt x e) : e = d := by
  obtain ⟨p1, q1, hp1, hq1, rfl, hq1x, hxp1, hmin1, hmax1⟩ := hd
  obtain ⟨p2, q2, hp2, hq2, rfl, hq2x, hxp2, hmin2, hmax2⟩ := he
  have h1 : p1 = p2 := le_antisymm (hmin1 p2 hp2 hxp2) (hmin2 p1 hp1 hxp1)
  have h2 : q1 = q2 := le_antisymm (hmax2 q1 hq1 hq1x) (hmax1 q2 hq2 hq2x)
  rw [h1, h2]

private lemma gap_exists (x : ℕ) (hx : 2 ≤ x) : ∃ d, IsPrimeGapAt x d := by
  classical
  have hex := Nat.exists_infinite_primes x
  have hpspec := Nat.find_spec hex
  refine ⟨Nat.find hex - Nat.findGreatest Nat.Prime x, Nat.find hex,
    Nat.findGreatest Nat.Prime x, hpspec.2, ?_, rfl, Nat.findGreatest_le x, hpspec.1, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := Nat.Prime) (m := 2) hx Nat.prime_two
  · intro r hr hxr
    exact Nat.find_min' hex ⟨hxr, hr⟩
  · intro r hr hrx
    exact Nat.le_findGreatest hrx hr

theorem OMA.solution : type_of% @OMA.S_oeis_a058249.main := by
  intro n hn
  have hx : 2 ≤ 2 ^ n := by
    have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hn)
    omega
  obtain ⟨d, hd⟩ := gap_exists (2 ^ n) hx
  exact ⟨d, hd, fun e he => gap_unique _ d e hd he⟩
