import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1

/-!
Exclusion of a heavy line in a binary codeword of weight twelve.
The argument uses binary orthogonality and a finite pigeonhole principle.
-/

open Finset
open scoped BigOperators

private theorem erdos723_binary_indicator :
    ∀ x : ZMod 2, x = (if x ≠ 0 then 1 else 0) := by
  decide

set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1.H2
  intro I hrow hcol hll hpp
  dsimp only
  rintro ⟨a, hw, l₀, hheavy⟩

  let b : Fin 111 → Fin 111 → ZMod 2 :=
    fun l p => if I l p = true then 1 else 0

  let w : Fin 111 → ZMod 2 :=
    fun p => ∑ l, a l * b l p

  let S : Finset (Fin 111) :=
    univ.filter fun p => w p ≠ 0

  let T : Fin 111 → Finset (Fin 111) :=
    fun l => univ.filter fun p =>
      I l p = true ∧ w p ≠ 0

  have hS : S.card = 12 := by
    simpa only [S, w, b, hammingNorm] using hw

  have hheavy' : 3 ≤ (T l₀).card := by
    simpa only [T, w, b] using hheavy

  have hmemS (p : Fin 111) :
      p ∈ S ↔ w p ≠ 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]

  have hmemT (l p : Fin 111) :
      p ∈ T l ↔ I l p = true ∧ w p ≠ 0 := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]

  have hbrow (l : Fin 111) :
      (∑ p, b l p) = (1 : ZMod 2) := by
    calc
      (∑ p, b l p) =
          ((univ.filter fun p : Fin 111 =>
            I l p = true).card : ZMod 2) := by
        unfold b
        exact Finset.sum_boole
          (fun p : Fin 111 => I l p = true) univ
      _ = 1 := by
        rw [hrow l] <;> decide

  have hGram (l m : Fin 111) :
      (∑ p, b l p * b m p) = (1 : ZMod 2) := by
    by_cases he : l = m
    · subst m
      calc
        (∑ p, b l p * b l p) =
            ∑ p, b l p := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : I l p = true
          · simp [b, hp]
          · simp [b, hp]
        _ = 1 := hbrow l
    · obtain ⟨p, hp, hu⟩ := hll l m he
      calc
        (∑ q, b l q * b m q) =
            b l p * b m p := by
          apply Finset.sum_eq_single p
          · intro q _ hqp
            by_cases hq : I l q = true
            · have hqm : ¬ I m q = true := by
                intro hm
                exact hqp (hu q ⟨hq, hm⟩)
              simp [b, hqm]
            · simp [b, hq]
          · simp
        _ = 1 := by
          simp [b, hp.1, hp.2]

  have hwSum : (∑ p, w p) = 0 := by
    calc
      (∑ p, w p) =
          ∑ p, (if w p ≠ 0 then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        exact erdos723_binary_indicator (w p)
      _ = (S.card : ZMod 2) := by
        exact Finset.sum_boole
          (fun p : Fin 111 => w p ≠ 0) univ
      _ = 0 := by
        rw [hS] <;> decide

  have hcoef : (∑ l, a l) = 0 := by
    calc
      (∑ l, a l) =
          ∑ l, a l * (∑ p, b l p) := by
        simp only [hbrow, mul_one]
      _ = ∑ l, ∑ p, a l * b l p := by
        simp only [Finset.mul_sum]
      _ = ∑ p, ∑ l, a l * b l p := by
        exact Finset.sum_comm
      _ = 0 := hwSum

  have horth (l : Fin 111) :
      (∑ p, w p * b l p) = 0 := by
    calc
      (∑ p, w p * b l p) =
          ∑ p, ∑ m, (a m * b m p) * b l p := by
        simp only [w, Finset.sum_mul]
      _ = ∑ m, ∑ p, (a m * b m p) * b l p := by
        exact Finset.sum_comm
      _ = ∑ m, a m * (∑ p, b m p * b l p) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ m, a m := by
        simp only [hGram, mul_one]
      _ = 0 := hcoef

  have hTcast (l : Fin 111) :
      ((T l).card : ZMod 2) = 0 := by
    calc
      ((T l).card : ZMod 2) =
          ∑ p, (if I l p = true ∧ w p ≠ 0
            then (1 : ZMod 2) else 0) := by
        exact (Finset.sum_boole
          (fun p : Fin 111 => I l p = true ∧ w p ≠ 0)
          univ).symm
      _ = ∑ p, w p * b l p := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hi : I l p = true
        · simpa only [b, hi, if_true, true_and, mul_one]
            using (erdos723_binary_indicator (w p)).symm
        · simp [b, hi]
      _ = 0 := horth l

  have hOther (l p : Fin 111) (hp : p ∈ T l) :
      ∃ q ∈ T l, q ≠ p := by
    have hpos : 0 < (T l).card :=
      Finset.card_pos.mpr ⟨p, hp⟩
    have hne : (T l).card ≠ 1 := by
      intro he
      have hh : (1 : ZMod 2) = 0 := by
        simpa only [he, Nat.cast_one] using hTcast l
      exact one_ne_zero hh
    exact Finset.exists_mem_ne (by omega) p

  obtain ⟨p, hp⟩ :=
    Finset.card_pos.mp
      (show 0 < (T l₀).card by omega)

  obtain ⟨r, hr, hrp⟩ :=
    Finset.exists_mem_ne
      (show 1 < (T l₀).card by omega) p

  have hTerase :
      ((T l₀).erase p).card = (T l₀).card - 1 :=
    Finset.card_erase_of_mem hp

  obtain ⟨q, hq, hqr⟩ :=
    Finset.exists_mem_ne
      (show 1 < ((T l₀).erase p).card by omega) r

  have hqp : q ≠ p :=
    (Finset.mem_erase.mp hq).1

  have hqT : q ∈ T l₀ :=
    (Finset.mem_erase.mp hq).2

  have hp' := (hmemT l₀ p).mp hp
  have hr' := (hmemT l₀ r).mp hr
  have hq' := (hmemT l₀ q).mp hqT

  have hpS : p ∈ S :=
    (hmemS p).mpr hp'.2

  have hrS : r ∈ S :=
    (hmemS r).mpr hr'.2

  have hqS : q ∈ S :=
    (hmemS q).mpr hq'.2

  have hrSp : r ∈ S.erase p :=
    Finset.mem_erase.mpr ⟨hrp, hrS⟩

  let L : Finset (Fin 111) :=
    univ.filter fun l => I l p = true

  let U : Finset (Fin 111) :=
    (S.erase p).erase r

  have hmemL (l : Fin 111) :
      l ∈ L ↔ I l p = true := by
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]

  have hL : L.card = 11 :=
    hcol p

  have hU : U.card = 10 := by
    change ((S.erase p).erase r).card = 10
    rw [Finset.card_erase_of_mem hrSp,
      Finset.card_erase_of_mem hpS, hS] <;> decide

  have hlineUnique (x : Fin 111) (hxp : x ≠ p)
      (l m : Fin 111)
      (hlp : I l p = true) (hlx : I l x = true)
      (hmp : I m p = true) (hmx : I m x = true) :
      l = m := by
    obtain ⟨j, _, hu⟩ := hpp p x (Ne.symm hxp)
    exact (hu l ⟨hlp, hlx⟩).trans
      (hu m ⟨hmp, hmx⟩).symm

  have hchoose (l : Fin 111) (hl : l ∈ L) :
      ∃ x, x ∈ U ∧ I l x = true := by
    have hlp : I l p = true :=
      (hmemL l).mp hl
    by_cases he : l = l₀
    · subst l
      refine ⟨q, ?_, hq'.1⟩
      change q ∈ (S.erase p).erase r
      exact Finset.mem_erase.mpr
        ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hqS⟩⟩
    · have hpT : p ∈ T l :=
        (hmemT l p).mpr ⟨hlp, hp'.2⟩
      obtain ⟨x, hx, hxp⟩ := hOther l p hpT
      have hx' := (hmemT l x).mp hx
      have hxr : x ≠ r := by
        intro hex
        subst x
        exact he
          (hlineUnique r hxp l l₀
            hlp hx'.1 hp'.1 hr'.1)
      have hxS : x ∈ S :=
        (hmemS x).mpr hx'.2
      refine ⟨x, ?_, hx'.1⟩
      change x ∈ (S.erase p).erase r
      exact Finset.mem_erase.mpr
        ⟨hxr, Finset.mem_erase.mpr ⟨hxp, hxS⟩⟩

  let f : Fin 111 → Fin 111 :=
    fun l => if hl : l ∈ L
      then Classical.choose (hchoose l hl)
      else p

  have hf (l : Fin 111) (hl : l ∈ L) :
      f l ∈ U ∧ I l (f l) = true := by
    simpa only [f, dif_pos hl] using
      Classical.choose_spec (hchoose l hl)

  have hmap : Set.MapsTo f (↑L) (↑U) := by
    intro l hl
    change l ∈ L at hl
    change f l ∈ U
    exact (hf l hl).1

  have hinj : Set.InjOn f (↑L) := by
    intro l hl m hm he
    change l ∈ L at hl
    change m ∈ L at hm
    have hfl : f l ∈ U :=
      (hf l hl).1
    change f l ∈ (S.erase p).erase r at hfl
    have hfp : f l ≠ p :=
      (Finset.mem_erase.mp
        (Finset.mem_erase.mp hfl).2).1
    have hlp : I l p = true :=
      (hmemL l).mp hl
    have hmp : I m p = true :=
      (hmemL m).mp hm
    have hmfl : I m (f l) = true := by
      rw [he]
      exact (hf m hm).2
    exact hlineUnique (f l) hfp l m
      hlp (hf l hl).2 hmp hmfl

  have hle : L.card ≤ U.card :=
    Finset.card_le_card_of_injOn f hmap hinj

  omega
