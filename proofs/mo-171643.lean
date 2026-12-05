import OMAStatements.S_mo_171643
import Mathlib

namespace OMA.S_mo_171643_pf

open OMA.S_mo_171643

theorem mem_cubeDFS : ∀ (n : ℕ) (p : SnakePoint) (seen : Finset SnakePoint) (w : List SnakeDir),
    w ∈ cubeDFS p seen n ↔ w.length = n ∧ cubeWalk p seen w := by
  intro n
  induction n with
  | zero =>
    intro p seen w
    cases w with
    | nil => simp [cubeDFS, cubeWalk]
    | cons d w => simp [cubeDFS]
  | succ n ih =>
    intro p seen w
    cases w with
    | nil =>
      simp only [cubeDFS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.length_nil]
      constructor
      · rintro ⟨e, he⟩
        split_ifs at he with hc
        · obtain ⟨w', -, hw⟩ := Finset.mem_image.mp he
          cases hw
        · simp at he
      · rintro ⟨h, -⟩; omega
    | cons d w =>
      simp only [cubeDFS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.length_cons,
        cubeWalk]
      constructor
      · rintro ⟨e, he⟩
        split_ifs at he with hc
        · obtain ⟨w', hw', hw⟩ := Finset.mem_image.mp he
          injection hw with h1 h2
          subst h1; subst h2
          rw [ih] at hw'
          exact ⟨by omega, hc.1, hc.2, hw'.2⟩
        · simp at he
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨d, ?_⟩
        rw [if_pos ⟨h1, h2⟩]
        exact Finset.mem_image.mpr ⟨w, (ih _ _ _).mpr ⟨by omega, h3⟩, rfl⟩

theorem mem_cubeSignatures (r : List ℕ) : r ∈ cubeSignatures ↔ physicalSignature r := by
  unfold cubeSignatures physicalSignature
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_cubeDFS]
  constructor
  · rintro ⟨s, w, ⟨hl, hw⟩, hr⟩; exact ⟨s, w, hl, hw, hr⟩
  · rintro ⟨s, w, hl, hw, hr⟩; exact ⟨s, w, ⟨hl, hw⟩, hr⟩

theorem mem_optBy {α : Type*} [DecidableEq α] (choices : Finset α) (cost : α → ℕ)
    (maximize : Bool) (r : α) :
    r ∈ optBy choices cost maximize ↔ r ∈ choices ∧ ∀ s ∈ choices,
      (if maximize then cost s ≤ cost r else cost r ≤ cost s) := by
  unfold optBy
  dsimp only
  by_cases h : (choices.image cost).Nonempty
  · rw [dif_pos h, Finset.mem_filter]
    cases maximize
    · simp only [Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨hr, hc⟩
        refine ⟨hr, fun s hs => ?_⟩
        rw [hc]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem cost hs)
      · rintro ⟨hr, hall⟩
        refine ⟨hr, le_antisymm ?_ (Finset.min'_le _ _ (Finset.mem_image_of_mem cost hr))⟩
        apply Finset.le_min'
        intro y hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        exact hall s hs
    · simp only [if_true]
      constructor
      · rintro ⟨hr, hc⟩
        refine ⟨hr, fun s hs => ?_⟩
        rw [hc]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem cost hs)
      · rintro ⟨hr, hall⟩
        refine ⟨hr, le_antisymm (Finset.le_max' _ _ (Finset.mem_image_of_mem cost hr)) ?_⟩
        apply Finset.max'_le
        intro y hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        exact hall s hs
  · rw [dif_neg h]
    have : choices = ∅ := by
      by_contra hne
      exact h (Finset.image_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
    subst this
    simp

theorem optBy_iff {α : Type*} [DecidableEq α] (choices : Finset α) (P : α → Prop)
    (hP : ∀ r, r ∈ choices ↔ P r) (cost : α → ℕ) (maximize : Bool) (r : α) :
    r ∈ optBy choices cost maximize ↔ P r ∧ ∀ s, P s →
      (if maximize then cost s ≤ cost r else cost r ≤ cost s) := by
  rw [mem_optBy, hP]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s hs => h2 s ((hP s).mpr hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s hs => h2 s ((hP s).mp hs)⟩

theorem part4 (r : List ℕ) (maximize : Bool) :
    r ∈ optimalSignatures maximize ↔ physicalSignature r ∧ ∀ s, physicalSignature s →
      (if maximize then signatureScore s ≤ signatureScore r
        else signatureScore r ≤ signatureScore s) :=
  optBy_iff cubeSignatures physicalSignature mem_cubeSignatures signatureScore maximize r

theorem nodup_directionWords : ∀ n, (directionWords n).Nodup := by
  intro n
  induction n with
  | zero => simp [directionWords]
  | succ n ih =>
    simp only [directionWords]
    rw [List.nodup_flatMap]
    refine ⟨fun d _ => ih.map (fun a b h => by injection h), ?_⟩
    refine (List.nodup_finRange 6).pairwise_of_forall_ne ?_
    intro d _ e _ hde
    rw [Function.onFun, List.disjoint_left]
    intro w hw1 hw2
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hw1
    obtain ⟨v, -, hv⟩ := List.mem_map.mp hw2
    injection hv with h1
    exact hde h1.symm

theorem count_gen (rule : TurnRule) : ∀ (runs : List ℕ) (p : SnakePoint) (seen : List SnakePoint)
    (past : List SnakeDir), seen.Nodup →
    latticeCount rule p seen past runs =
      ((directionWords runs.length).filter (admissibleWord rule p seen past runs)).length := by
  intro runs
  induction runs with
  | nil =>
    intro p seen past hs
    simp [latticeCount, directionWords, admissibleWord, permitted, latticeTrace, hs]
  | cons k ks ih =>
    intro p seen past hs
    simp only [latticeCount, List.length_cons, directionWords]
    rw [List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro d _
    rw [List.filter_map, List.length_map]
    by_cases hc : (rule past d && decide ((seen ++ segmentCells p d k).Nodup)) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [ih (advance p d k) (seen ++ segmentCells p d k) (d :: past) hc.2]
      congr 1
      apply List.filter_congr
      intro w _
      simp only [Function.comp, admissibleWord, permitted, latticeTrace, hc.1, Bool.true_and,
        List.append_assoc]
      congr 1
    · rw [if_neg hc]
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w _
      simp only [Function.comp, admissibleWord, permitted, latticeTrace]
      intro h
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      refine ⟨h.1.1, ?_⟩
      have h2 : (seen ++ (segmentCells p d k ++ latticeTrace (advance p d k) ks w)).Nodup :=
        of_decide_eq_true h.2
      rw [← List.append_assoc] at h2
      exact h2.sublist (List.sublist_append_left _ _)

theorem part1 (runs : List ℕ) :
    rootedLatticeCount normalizedTurn runs =
      (((directionWords runs.length).filter
        (admissibleWord normalizedTurn 0 [0] [] runs)).toFinset).card := by
  unfold rootedLatticeCount
  rw [count_gen normalizedTurn runs 0 [0] [] (List.nodup_singleton _),
    List.toFinset_card_of_nodup ((nodup_directionWords _).filter _)]

def isC (a b : SnakeDir) (e : SnakeDir) : Bool :=
  decide (snakeAxis e ≠ snakeAxis a) && decide (snakeAxis e ≠ snakeAxis b)

def thirdDir (a b : SnakeDir) : SnakeDir :=
  if snakeAxis a ≠ 0 ∧ snakeAxis b ≠ 0 then 0 else if snakeAxis a ≠ 1 ∧ snakeAxis b ≠ 1 then 2 else 4

def opp (d : SnakeDir) : SnakeDir :=
  ⟨if d.val % 2 = 0 then d.val + 1 else d.val - 1, by have := d.isLt; split <;> omega⟩

def mkF (a b c : SnakeDir) (d : SnakeDir) : SnakeDir :=
  if d = a then 0 else if d = opp a then 1 else if d = b then 2 else if d = opp b then 3
  else if d = c then 4 else 5

theorem frame_facts : ∀ a b c : SnakeDir, snakeAxis a ≠ snakeAxis b → isC a b c = true →
    IsFrame (mkF a b c) ∧ mkF a b c a = 0 ∧ mkF a b c b = 2 ∧
    (∀ d, snakeAxis (mkF a b c d) = 2 ↔ isC a b d = true) ∧
    (∀ d, mkF a b c d = 5 ↔ d = opp c) ∧ c ≠ opp c := by
  unfold IsFrame
  decide +kernel

theorem third_facts : ∀ a b : SnakeDir, snakeAxis a ≠ snakeAxis b → isC a b (thirdDir a b) = true := by
  decide +kernel

theorem turnAllowed_map (f : SnakeDir → SnakeDir) (hf : IsFrame f) (P : List SnakeDir)
    (d : SnakeDir) : turnAllowed (P.map f) (f d) = turnAllowed P d := by
  cases P with
  | nil => rfl
  | cons e P =>
    simp only [List.map_cons, turnAllowed]
    exact decide_eq_decide.mpr (not_congr (hf.2 d e))

theorem part2_aux (a b c : SnakeDir) (hab : snakeAxis a ≠ snakeAxis b) (hc : isC a b c = true) :
    ∀ (ds : List SnakeDir) (P : List SnakeDir), 2 ≤ P.length →
      permitted turnAllowed P ds = true →
      (P.any (isC a b) = true ∨ ds.find? (isC a b) ≠ some (opp c)) →
      permitted normalizedTurn (P.map (mkF a b c)) (ds.map (mkF a b c)) = true := by
  obtain ⟨hF, -, -, hZ, h5, -⟩ := frame_facts a b c hab hc
  intro ds
  induction ds with
  | nil => intro P _ _ _; rfl
  | cons d ds ih =>
    intro P hP hperm hq
    simp only [permitted, Bool.and_eq_true] at hperm
    simp only [List.map_cons, permitted, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · obtain ⟨e1, e2, P', rfl⟩ : ∃ e1 e2 P', P = e1 :: e2 :: P' := by
        match P, hP with
        | e1 :: e2 :: P', _ => exact ⟨e1, e2, P', rfl⟩
      simp only [List.map_cons, normalizedTurn, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [← List.map_cons, ← List.map_cons, turnAllowed_map _ hF]; exact hperm.1
      · by_cases hd : mkF a b c d = 5
        · rw [Bool.or_eq_true]
          right
          have hd' := (h5 d).mp hd
          rcases hq with hq | hq
          · obtain ⟨e, he, hee⟩ := List.any_eq_true.mp hq
            apply List.any_eq_true.mpr
            refine ⟨mkF a b c e, ?_, ?_⟩
            · rw [← List.map_cons, ← List.map_cons]; exact List.mem_map_of_mem he
            · simp only [beq_iff_eq]; exact (hZ e).mpr hee
          · exfalso
            apply hq
            have hdc : isC a b d = true := by rw [← hZ, hd]; rfl
            rw [hd'] at hdc
            simp [List.find?_cons, hdc, hd']
        · rw [Bool.or_eq_true]; left
          simp [hd]
    · have := ih (d :: P) (by simp; omega) hperm.2 (by
        rcases hq with hq | hq
        · left; simp [hq]
        · by_cases hdc : isC a b d = true
          · left; simp [hdc]
          · right
            simp only [List.find?_cons, hdc] at hq
            exact hq)
      simpa using this

theorem part2 (a b : SnakeDir) (ds : List SnakeDir)
    (h : permitted turnAllowed [] (a :: b :: ds) = true) :
    ∃ f, IsFrame f ∧ permitted normalizedTurn [] ((a :: b :: ds).map f) = true := by
  simp only [permitted, turnAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, hab, hds⟩ := h
  have hab' : snakeAxis a ≠ snakeAxis b := fun h => hab h.symm
  set c : SnakeDir := (ds.find? (isC a b)).getD (thirdDir a b) with hcdef
  have hc : isC a b c = true := by
    rcases hfind : ds.find? (isC a b) with _ | e
    · rw [hcdef, hfind]; exact third_facts a b hab'
    · rw [hcdef, hfind]; exact List.find?_some hfind
  obtain ⟨hF, ha, hb, -, -, hco⟩ := frame_facts a b c hab' hc
  refine ⟨mkF a b c, hF, ?_⟩
  simp only [List.map_cons, permitted, normalizedTurn, ha, hb, Bool.and_eq_true]
  refine ⟨rfl, rfl, ?_⟩
  have := part2_aux a b c hab' hc ds [b, a] (by simp) hds (by
    right
    rcases hfind : ds.find? (isC a b) with _ | e
    · simp
    · intro h; injection h with h
      have hce : c = e := by rw [hcdef, hfind]; rfl
      apply hco; rw [hce] at h ⊢; exact h)
  simpa [ha, hb] using this

theorem frame_vals (f : SnakeDir → SnakeDir) (hf : IsFrame f) (h0 : f 0 = 0) (h2 : f 2 = 2) :
    f 1 = 1 ∧ f 3 = 3 ∧ ((f 4 = 4 ∧ f 5 = 5) ∨ (f 4 = 5 ∧ f 5 = 4)) := by
  obtain ⟨hinj, hax⟩ := hf
  have a10 := (hax 1 0).mpr (by decide)
  have a32 := (hax 3 2).mpr (by decide)
  have a40 : ¬ snakeAxis (f 4) = snakeAxis (f 0) := fun h => absurd ((hax 4 0).mp h) (by decide)
  have a42 : ¬ snakeAxis (f 4) = snakeAxis (f 2) := fun h => absurd ((hax 4 2).mp h) (by decide)
  have a50 : ¬ snakeAxis (f 5) = snakeAxis (f 0) := fun h => absurd ((hax 5 0).mp h) (by decide)
  have a52 : ¬ snakeAxis (f 5) = snakeAxis (f 2) := fun h => absurd ((hax 5 2).mp h) (by decide)
  have i10 : f 1 ≠ f 0 := fun h => absurd (hinj 1 0 h) (by decide)
  have i32 : f 3 ≠ f 2 := fun h => absurd (hinj 3 2 h) (by decide)
  have i45 : f 4 ≠ f 5 := fun h => absurd (hinj 4 5 h) (by decide)
  rw [h0] at a10 a40 a50 i10
  rw [h2] at a32 a42 a52 i32
  simp only [snakeAxis] at a10 a32 a40 a42 a50 a52
  have v1 := (f 1).isLt
  have v3 := (f 3).isLt
  have v4 := (f 4).isLt
  have v5 := (f 5).isLt
  have n10 : (f 1).val ≠ 0 := fun h => i10 (Fin.ext h)
  have n32 : (f 3).val ≠ 2 := fun h => i32 (Fin.ext h)
  have n45 : (f 4).val ≠ (f 5).val := fun h => i45 (Fin.ext h)
  simp only [Fin.val_zero, Fin.isValue] at a10 a40 a50
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩
  · simp only [Fin.val_one]; norm_num at a10 ⊢; omega
  · norm_num at a32 ⊢; omega
  · norm_num at a40 a42 a50 a52
    rcases (by omega : ((f 4).val = 4 ∧ (f 5).val = 5) ∨ ((f 4).val = 5 ∧ (f 5).val = 4)) with
      ⟨h4, h5⟩ | ⟨h4, h5⟩
    · left; exact ⟨Fin.ext h4, Fin.ext h5⟩
    · right; exact ⟨Fin.ext h4, Fin.ext h5⟩

theorem fix_low (f : SnakeDir → SnakeDir) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 2)
    (h3 : f 3 = 3) (e : SnakeDir) (he : snakeAxis e ≠ 2) : f e = e := by
  fin_cases e <;> simp_all [snakeAxis]

theorem noZ (f : SnakeDir → SnakeDir) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 2)
    (h3 : f 3 = 3) (h4 : f 4 = 5) :
    ∀ (ds P : List SnakeDir), 2 ≤ P.length → (∀ e ∈ P, snakeAxis e ≠ 2) →
      permitted normalizedTurn P ds = true →
      permitted normalizedTurn (P.map f) (ds.map f) = true → ∀ e ∈ ds, snakeAxis e ≠ 2 := by
  intro ds
  induction ds with
  | nil => intro P _ _ _ _ e he; simp at he
  | cons d ds ih =>
    intro P hP hPz hp1 hp2
    obtain ⟨e1, e2, P', rfl⟩ : ∃ e1 e2 P', P = e1 :: e2 :: P' := by
      match P, hP with
      | e1 :: e2 :: P', _ => exact ⟨e1, e2, P', rfl⟩
    have hfix : ∀ e ∈ e1 :: e2 :: P', f e = e := fun e he => fix_low f h0 h1 h2 h3 e (hPz e he)
    have hmapP : (e1 :: e2 :: P').map f = e1 :: e2 :: P' := by
      conv_rhs => rw [← List.map_id (e1 :: e2 :: P')]
      exact List.map_congr_left hfix
    rw [hmapP, List.map_cons] at hp2
    simp only [permitted, Bool.and_eq_true] at hp1 hp2
    have hnoany : (e1 :: e2 :: P').any (fun e => snakeAxis e == 2) = false := by
      rw [List.any_eq_false]
      intro e he; simp only [beq_iff_eq]; exact hPz e he
    have hd : snakeAxis d ≠ 2 := by
      intro hd
      have hp1' := hp1.1
      simp only [normalizedTurn, Bool.and_eq_true, Bool.or_eq_true, hnoany] at hp1'
      have hd5 : d ≠ 5 := by simpa using hp1'.2
      have hd4 : d = 4 := by
        have := d.isLt
        simp only [snakeAxis] at hd
        apply Fin.ext
        have : d.val ≠ 5 := fun h => hd5 (Fin.ext h)
        show d.val = 4
        omega
      have hp2' := hp2.1
      rw [hd4, h4] at hp2'
      simp only [normalizedTurn, Bool.and_eq_true, Bool.or_eq_true, hnoany] at hp2'
      simp at hp2'
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd
    · have hfd : f d = d := fix_low f h0 h1 h2 h3 d hd
      refine ih (d :: e1 :: e2 :: P') (by simp) ?_ hp1.2 ?_ e he
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hd
        · exact hPz x hx
      · have : (d :: e1 :: e2 :: P').map f = d :: e1 :: e2 :: P' := by
          rw [List.map_cons, hfd, hmapP]
        have h22 := hp2.2
        rw [hfd] at h22
        rw [this]; exact h22

theorem part3 (f : SnakeDir → SnakeDir) (hf : IsFrame f) (a b : SnakeDir) (ds : List SnakeDir)
    (h1 : permitted normalizedTurn [] (a :: b :: ds) = true)
    (h2 : permitted normalizedTurn [] ((a :: b :: ds).map f) = true) :
    (a :: b :: ds).map f = a :: b :: ds := by
  simp only [List.map_cons, permitted, normalizedTurn, Bool.and_eq_true, beq_iff_eq] at h1 h2
  obtain ⟨rfl, rfl, hds⟩ := h1
  obtain ⟨hf0, hf2, hfds⟩ := h2
  obtain ⟨hf1, hf3, h45⟩ := frame_vals f hf hf0 hf2
  rcases h45 with ⟨hf4, hf5⟩ | ⟨hf4, hf5⟩
  · have hid : ∀ e, f e = e := by
      intro e; fin_cases e <;> simp_all
    rw [show f = id from funext hid]; simp
  · rw [List.map_cons, List.map_cons, hf0, hf2]
    rw [hf2] at hfds
    have hz := noZ f hf0 hf1 hf2 hf3 hf4 ds [2, 0] (by simp) (by decide) hds
      (by simpa [hf0, hf2] using hfds)
    have : ds.map f = ds := by
      conv_rhs => rw [← List.map_id ds]
      exact List.map_congr_left fun e he => fix_low f hf0 hf1 hf2 hf3 e (hz e he)
    rw [this]

end OMA.S_mo_171643_pf

open OMA.S_mo_171643 OMA.S_mo_171643_pf in
theorem OMA.solution : type_of% @OMA.S_mo_171643.main :=
  ⟨fun runs _ => part1 runs, fun a b ds h => part2 a b ds h,
    fun f hf a b ds h1 h2 => part3 f hf a b ds h1 h2, fun r maximize => part4 r maximize⟩
