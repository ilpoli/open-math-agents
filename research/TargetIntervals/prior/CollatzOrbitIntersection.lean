import Lean

namespace CollatzOrbitIntersection

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3*n+1)/2

def orbit : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => step (orbit k n)

private theorem odd_affine (x b : Nat) :
    step (2*x+2*b+1) = 3*x+3*b+2 := by
  unfold step
  split <;> omega

private theorem even_affine (x b : Nat) :
    step (2*x+2*b) = x+b := by
  unfold step
  split <;> omega

theorem mixed_intersection (q : Nat) :
    orbit 6 (64*q+15) = orbit 1 (54*q+13) ∧
      0 < 54*q+13 ∧ 54*q+13 < 64*q+15 ∧ (54*q+13)%3 = 1 ∧
      (∀ k, k ≤ 6 → 64*q+15 ≤ orbit k (64*q+15)) := by
  have h1 : step (64*q+15) = 96*q+23 := by
    have h := odd_affine (32*q) 7
    simpa [← Nat.mul_assoc] using h
  have h2 : step (96*q+23) = 144*q+35 := by
    have h := odd_affine (48*q) 11
    simpa [← Nat.mul_assoc] using h
  have h3 : step (144*q+35) = 216*q+53 := by
    have h := odd_affine (72*q) 17
    simpa [← Nat.mul_assoc] using h
  have h4 : step (216*q+53) = 324*q+80 := by
    have h := odd_affine (108*q) 26
    simpa [← Nat.mul_assoc] using h
  have h5 : step (324*q+80) = 162*q+40 := by
    have h := even_affine (162*q) 40
    simpa [← Nat.mul_assoc] using h
  have h6 : step (162*q+40) = 81*q+20 := by
    have h := even_affine (81*q) 20
    simpa [← Nat.mul_assoc] using h
  have hm : step (54*q+13) = 81*q+20 := by
    have h := odd_affine (27*q) 6
    simpa [← Nat.mul_assoc] using h
  refine ⟨?_, by omega, by omega, by omega, ?_⟩
  · simp only [orbit, h1, h2, h3, h4, h5, h6, hm]
  · intro k hk
    have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      omega
    rcases casesK with h | h | h | h | h | h | h <;> subst k <;>
      simp only [orbit, h1, h2, h3, h4, h5, h6] <;> omega

def ordinary (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3*n+1

def ordinaryOrbit : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => ordinary (ordinaryOrbit k n)

theorem orbit_add (i j n : Nat) : orbit (i+j) n = orbit j (orbit i n) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

theorem ordinaryOrbit_add (i j n : Nat) :
    ordinaryOrbit (i+j) n = ordinaryOrbit j (ordinaryOrbit i n) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg ordinary ih

theorem ordinary_simulates_step (n : Nat) :
    ∃ t, ordinaryOrbit t n = step n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by simp [ordinaryOrbit, ordinary, step, he]⟩
  · have he' : (3*n+1) % 2 = 0 := by omega
    exact ⟨2, by simp [ordinaryOrbit, ordinary, step, he, he']⟩

theorem ordinary_simulates_orbit (k n : Nat) :
    ∃ t, ordinaryOrbit t n = orbit k n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := ordinary_simulates_step (orbit k n)
    exact ⟨i+j, by rw [ordinaryOrbit_add, hi, hj]; rfl⟩

def MeetsSmaller (n : Nat) : Prop :=
  ∃ m i j : Nat, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ orbit i n = orbit j m

theorem coprime_convergence_of_intersections
    (h : ∀ n, 1 < n → n % 3 ≠ 0 → MeetsSmaller n) :
    ∀ n, n % 3 ≠ 0 → ∃ k, orbit k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases small : n ≤ 1
    · have one : n = 1 := by omega
      exact ⟨0, one⟩
    · obtain ⟨m, i, j, _, hmn, hm3, meet⟩ := h n (by omega) hn
      obtain ⟨k, hk⟩ := ih m hmn hm3
      by_cases hjk : j ≤ k
      · refine ⟨i+(k-j), ?_⟩
        rw [orbit_add, meet, ← orbit_add]
        have eq : j+(k-j)=k := by omega
        rw [eq, hk]
      · have eq : j = k+(j-k) := by omega
        have atOne : orbit j m = orbit (j-k) 1 := by
          calc
            orbit j m = orbit (k+(j-k)) m := congrArg (fun t => orbit t m) eq
            _ = orbit (j-k) (orbit k m) := orbit_add k (j-k) m
            _ = orbit (j-k) 1 := by rw [hk]
        have onCycle : ∀ t, orbit t 1 = 1 ∨ orbit t 1 = 2 := by
          intro t
          induction t with
          | zero => exact Or.inl rfl
          | succ t ih =>
            simp only [orbit]
            rcases ih with h1 | h2
            · exact Or.inr (by rw [h1]; decide)
            · exact Or.inl (by rw [h2]; decide)
        rcases onCycle (j-k) with h1 | h2
        · exact ⟨i, meet.trans (atOne.trans h1)⟩
        · refine ⟨i+1, ?_⟩
          rw [orbit_add, meet, atOne, h2]
          decide

theorem all_convergence_of_coprime
    (h : ∀ n, n % 3 ≠ 0 → ∃ k, orbit k n = 1) :
    ∀ n, 0 < n → ∃ k, orbit k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases he : n % 2 = 0
    · have hs : step n = n/2 := by simp [step, he]
      obtain ⟨k, hk⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨1+k, by rw [orbit_add]; change orbit k (step n) = 1; rwa [hs]⟩
    · have hs : step n % 3 = 2 := by
        unfold step
        rw [if_neg he]
        omega
      obtain ⟨k, hk⟩ := h (step n) (by omega)
      exact ⟨1+k, by rw [orbit_add]; exact hk⟩

theorem ordinary_convergence_of_intersections
    (h : ∀ n, 1 < n → n % 3 ≠ 0 → MeetsSmaller n) :
    ∀ n, 0 < n → ∃ t, ordinaryOrbit t n = 1 := by
  intro n hn
  obtain ⟨k, hk⟩ := all_convergence_of_coprime (coprime_convergence_of_intersections h) n hn
  obtain ⟨t, ht⟩ := ordinary_simulates_orbit k n
  exact ⟨t, ht.trans hk⟩


/- The finite sieve checks affine identities uniformly in the free parameter. -/
def affineStep (a b : Nat) : Nat × Nat :=
  if b % 2 = 0 then (a/2,b/2) else (3*(a/2),(3*b+1)/2)

theorem affineStep_apply (a b q : Nat) (ha : a % 2 = 0) :
    step (a*q+b) = (affineStep a b).1*q+(affineStep a b).2 := by
  have ha2 : a = 2*(a/2) := by omega
  have hm : a*q = 2*((a/2)*q) := by rw [←Nat.mul_assoc, ←ha2]
  rw [hm]
  unfold affineStep
  by_cases hb : b % 2 = 0
  · simp only [if_pos hb]
    generalize (a/2)*q = x
    unfold step
    split <;> omega
  · simp only [if_neg hb, Nat.mul_assoc]
    generalize (a/2)*q = x
    unfold step
    split <;> omega

def affineOrbit : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, p => some p
  | k+1, p => do
    let (a,b) ← affineOrbit k p
    if a % 2 = 0 then
      some (affineStep a b)
    else
      none

theorem affineOrbit_apply (k a b c d q : Nat)
    (h : affineOrbit k (a,b) = some (c,d)) :
    orbit k (a*q+b) = c*q+d := by
  induction k generalizing c d with
  | zero =>
    simp [affineOrbit] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ k ih =>
    cases he : affineOrbit k (a,b) with
    | none => simp [affineOrbit, he] at h
    | some p =>
      obtain ⟨e,f⟩ := p
      by_cases ha : e % 2 = 0
      · have hh : affineStep e f = (c,d) := by
          simpa [affineOrbit, he, ha] using h
        rw [orbit, ih e f he, affineStep_apply _ _ _ ha, hh]
      · simp [affineOrbit, he, ha] at h

structure Certificate where
  forward : Nat
  backward : Nat
  slope : Nat
  offset : Nat

def valid (modulus r : Nat) (c : Certificate) : Prop :=
  c.slope ≤ modulus ∧ 0 < c.offset ∧ c.offset < r ∧
    c.slope % 3 = 0 ∧ c.offset % 3 ≠ 0 ∧
    affineOrbit c.forward (modulus,r) = affineOrbit c.backward (c.slope,c.offset) ∧
    affineOrbit c.forward (modulus,r) ≠ none

instance (modulus r : Nat) (c : Certificate) : Decidable (valid modulus r c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem valid_sound (modulus r q : Nat) (c : Certificate) (h : valid modulus r c) :
    ∃ m f b : Nat, 0 < m ∧ m < modulus*q+r ∧ m%3 ≠ 0 ∧
      orbit f (modulus*q+r) = orbit b m := by
  obtain ⟨ha, hp, hl, hmul, hc, he, hn⟩ := h
  cases hx : affineOrbit c.forward (modulus,r) with
  | none => exact (hn hx).elim
  | some pair =>
    obtain ⟨x,y⟩ := pair
    refine ⟨c.slope*q+c.offset, c.forward, c.backward, by omega, ?_, ?_, ?_⟩
    · have := Nat.mul_le_mul_right q ha
      omega
    · simpa [Nat.add_mod, Nat.mul_mod, hmul] using hc
    · rw [affineOrbit_apply _ _ _ _ _ _ hx, affineOrbit_apply _ _ _ _ _ _ (he.symm.trans hx)]
def survivors : List Nat := [31, 91, 103, 127, 167, 239, 283, 347, 415, 511, 559, 583, 667, 671, 679, 703, 743, 751, 763, 799, 815, 859, 871, 959, 1051, 1135, 1183, 1255, 1279, 1327, 1351, 1447, 1471, 1519, 1531, 1535, 1567, 1607, 1627, 1639, 1663, 1787, 1819, 1823, 1895, 1951, 2047, 2075, 2095, 2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2471, 2543, 2587, 2651, 2671, 2687, 2719, 2791, 2815, 2863, 2887, 2975, 2983, 3007, 3055, 3067, 3103, 3119, 3163, 3175, 3199, 3227, 3263, 3355, 3487, 3583, 3631, 3655, 3695, 3739, 3751, 3775, 3823, 3835, 3839, 3871, 3911, 3931, 3943, 4091, 4123, 4127, 4199, 4207, 4255, 4327, 4351, 4379, 4399, 4423, 4519, 4543, 4591, 4603]

def certificate : Nat → Certificate
  | 7 => ⟨7, 0, 2916, 5⟩
  | 19 => ⟨4, 0, 2592, 11⟩
  | 23 => ⟨5, 0, 3888, 20⟩
  | 43 => ⟨5, 0, 3888, 37⟩
  | 55 => ⟨5, 0, 3888, 47⟩
  | 59 => ⟨7, 0, 2916, 38⟩
  | 67 => ⟨4, 0, 2592, 38⟩
  | 79 => ⟨6, 1, 3888, 67⟩
  | 95 => ⟨8, 0, 4374, 91⟩
  | 115 => ⟨4, 0, 2592, 65⟩
  | 131 => ⟨4, 0, 2592, 74⟩
  | 139 => ⟨5, 0, 3888, 118⟩
  | 151 => ⟨5, 0, 3888, 128⟩
  | 163 => ⟨4, 0, 2592, 92⟩
  | 175 => ⟨8, 0, 4374, 167⟩
  | 187 => ⟨7, 0, 2916, 119⟩
  | 199 => ⟨8, 0, 4374, 190⟩
  | 203 => ⟨5, 0, 3888, 172⟩
  | 211 => ⟨4, 0, 2592, 119⟩
  | 223 => ⟨7, 5, 3456, 167⟩
  | 235 => ⟨5, 0, 3888, 199⟩
  | 247 => ⟨5, 0, 3888, 209⟩
  | 259 => ⟨4, 0, 2592, 146⟩
  | 271 => ⟨6, 1, 3888, 229⟩
  | 275 => ⟨4, 0, 2592, 155⟩
  | 295 => ⟨8, 0, 4374, 281⟩
  | 307 => ⟨4, 0, 2592, 173⟩
  | 311 => ⟨5, 0, 3888, 263⟩
  | 319 => ⟨8, 6, 3456, 239⟩
  | 331 => ⟨5, 0, 3888, 280⟩
  | 343 => ⟨5, 0, 3888, 290⟩
  | 355 => ⟨4, 0, 2592, 200⟩
  | 367 => ⟨9, 1, 4374, 349⟩
  | 379 => ⟨8, 0, 4374, 361⟩
  | 383 => ⟨9, 7, 3456, 287⟩
  | 391 => ⟨7, 0, 2916, 248⟩
  | 403 => ⟨4, 0, 2592, 227⟩
  | 419 => ⟨4, 0, 2592, 236⟩
  | 427 => ⟨5, 0, 3888, 361⟩
  | 439 => ⟨5, 0, 3888, 371⟩
  | 451 => ⟨4, 0, 2592, 254⟩
  | 455 => ⟨8, 0, 4374, 433⟩
  | 463 => ⟨6, 1, 3888, 391⟩
  | 475 => ⟨8, 0, 4374, 452⟩
  | 487 => ⟨9, 1, 4374, 463⟩
  | 491 => ⟨5, 0, 3888, 415⟩
  | 499 => ⟨4, 0, 2592, 281⟩
  | 523 => ⟨5, 0, 3888, 442⟩
  | 527 => ⟨6, 1, 3888, 445⟩
  | 535 => ⟨5, 0, 3888, 452⟩
  | 547 => ⟨4, 0, 2592, 308⟩
  | 563 => ⟨4, 0, 2592, 317⟩
  | 571 => ⟨7, 0, 2916, 362⟩
  | 595 => ⟨4, 0, 2592, 335⟩
  | 599 => ⟨5, 0, 3888, 506⟩
  | 607 => ⟨8, 0, 4374, 577⟩
  | 619 => ⟨5, 0, 3888, 523⟩
  | 631 => ⟨5, 0, 3888, 533⟩
  | 635 => ⟨8, 0, 4374, 604⟩
  | 643 => ⟨4, 0, 2592, 362⟩
  | 655 => ⟨6, 1, 3888, 553⟩
  | 691 => ⟨4, 0, 2592, 389⟩
  | 707 => ⟨4, 0, 2592, 398⟩
  | 715 => ⟨5, 0, 3888, 604⟩
  | 727 => ⟨5, 0, 3888, 614⟩
  | 739 => ⟨4, 0, 2592, 416⟩
  | 775 => ⟨7, 0, 2916, 491⟩
  | 779 => ⟨5, 0, 3888, 658⟩
  | 787 => ⟨4, 0, 2592, 443⟩
  | 811 => ⟨5, 0, 3888, 685⟩
  | 823 => ⟨5, 0, 3888, 695⟩
  | 835 => ⟨4, 0, 2592, 470⟩
  | 847 => ⟨6, 1, 3888, 715⟩
  | 851 => ⟨4, 0, 2592, 479⟩
  | 883 => ⟨4, 0, 2592, 497⟩
  | 887 => ⟨5, 0, 3888, 749⟩
  | 895 => ⟨9, 7, 3456, 671⟩
  | 907 => ⟨5, 0, 3888, 766⟩
  | 919 => ⟨5, 0, 3888, 776⟩
  | 923 => ⟨9, 1, 4374, 877⟩
  | 931 => ⟨4, 0, 2592, 524⟩
  | 943 => ⟨8, 0, 4374, 896⟩
  | 955 => ⟨7, 0, 2916, 605⟩
  | 967 => ⟨8, 0, 4374, 919⟩
  | 979 => ⟨4, 0, 2592, 551⟩
  | 991 => ⟨7, 5, 3456, 743⟩
  | 995 => ⟨4, 0, 2592, 560⟩
  | 1003 => ⟨5, 0, 3888, 847⟩
  | 1015 => ⟨5, 0, 3888, 857⟩
  | 1027 => ⟨4, 0, 2592, 578⟩
  | 1031 => ⟨7, 0, 2916, 653⟩
  | 1039 => ⟨6, 1, 3888, 877⟩
  | 1063 => ⟨8, 0, 4374, 1010⟩
  | 1067 => ⟨5, 0, 3888, 901⟩
  | 1075 => ⟨4, 0, 2592, 605⟩
  | 1087 => ⟨8, 6, 3456, 815⟩
  | 1099 => ⟨5, 0, 3888, 928⟩
  | 1103 => ⟨6, 1, 3888, 931⟩
  | 1111 => ⟨5, 0, 3888, 938⟩
  | 1123 => ⟨4, 0, 2592, 632⟩
  | 1139 => ⟨4, 0, 2592, 641⟩
  | 1147 => ⟨8, 0, 4374, 1090⟩
  | 1159 => ⟨7, 0, 2916, 734⟩
  | 1171 => ⟨4, 0, 2592, 659⟩
  | 1175 => ⟨5, 0, 3888, 992⟩
  | 1195 => ⟨5, 0, 3888, 1009⟩
  | 1207 => ⟨5, 0, 3888, 1019⟩
  | 1211 => ⟨7, 0, 2916, 767⟩
  | 1219 => ⟨4, 0, 2592, 686⟩
  | 1231 => ⟨6, 1, 3888, 1039⟩
  | 1243 => ⟨8, 0, 4374, 1181⟩
  | 1247 => ⟨7, 5, 3456, 935⟩
  | 1267 => ⟨4, 0, 2592, 713⟩
  | 1283 => ⟨4, 0, 2592, 722⟩
  | 1291 => ⟨5, 0, 3888, 1090⟩
  | 1303 => ⟨5, 0, 3888, 1100⟩
  | 1315 => ⟨4, 0, 2592, 740⟩
  | 1319 => ⟨8, 0, 4374, 1253⟩
  | 1339 => ⟨7, 0, 2916, 848⟩
  | 1355 => ⟨5, 0, 3888, 1144⟩
  | 1363 => ⟨4, 0, 2592, 767⟩
  | 1375 => ⟨8, 0, 4374, 1306⟩
  | 1387 => ⟨5, 0, 3888, 1171⟩
  | 1391 => ⟨9, 1, 4374, 1321⟩
  | 1399 => ⟨5, 0, 3888, 1181⟩
  | 1411 => ⟨4, 0, 2592, 794⟩
  | 1423 => ⟨6, 1, 3888, 1201⟩
  | 1427 => ⟨4, 0, 2592, 803⟩
  | 1435 => ⟨9, 1, 4374, 1363⟩
  | 1459 => ⟨4, 0, 2592, 821⟩
  | 1463 => ⟨5, 0, 3888, 1235⟩
  | 1483 => ⟨5, 0, 3888, 1252⟩
  | 1495 => ⟨5, 0, 3888, 1262⟩
  | 1499 => ⟨8, 0, 4374, 1424⟩
  | 1507 => ⟨4, 0, 2592, 848⟩
  | 1543 => ⟨7, 0, 2916, 977⟩
  | 1555 => ⟨4, 0, 2592, 875⟩
  | 1571 => ⟨4, 0, 2592, 884⟩
  | 1579 => ⟨5, 0, 3888, 1333⟩
  | 1591 => ⟨5, 0, 3888, 1343⟩
  | 1603 => ⟨4, 0, 2592, 902⟩
  | 1615 => ⟨6, 1, 3888, 1363⟩
  | 1643 => ⟨5, 0, 3888, 1387⟩
  | 1651 => ⟨4, 0, 2592, 929⟩
  | 1675 => ⟨5, 0, 3888, 1414⟩
  | 1679 => ⟨6, 1, 3888, 1417⟩
  | 1687 => ⟨5, 0, 3888, 1424⟩
  | 1699 => ⟨4, 0, 2592, 956⟩
  | 1711 => ⟨8, 0, 4374, 1625⟩
  | 1715 => ⟨4, 0, 2592, 965⟩
  | 1723 => ⟨7, 0, 2916, 1091⟩
  | 1735 => ⟨8, 0, 4374, 1648⟩
  | 1747 => ⟨4, 0, 2592, 983⟩
  | 1751 => ⟨5, 0, 3888, 1478⟩
  | 1759 => ⟨7, 5, 3456, 1319⟩
  | 1771 => ⟨5, 0, 3888, 1495⟩
  | 1783 => ⟨5, 0, 3888, 1505⟩
  | 1795 => ⟨4, 0, 2592, 1010⟩
  | 1807 => ⟨6, 1, 3888, 1525⟩
  | 1831 => ⟨8, 0, 4374, 1739⟩
  | 1843 => ⟨4, 0, 2592, 1037⟩
  | 1855 => ⟨8, 6, 3456, 1391⟩
  | 1859 => ⟨4, 0, 2592, 1046⟩
  | 1867 => ⟨5, 0, 3888, 1576⟩
  | 1879 => ⟨5, 0, 3888, 1586⟩
  | 1891 => ⟨4, 0, 2592, 1064⟩
  | 1903 => ⟨9, 1, 4374, 1807⟩
  | 1915 => ⟨8, 0, 4374, 1819⟩
  | 1927 => ⟨7, 0, 2916, 1220⟩
  | 1931 => ⟨5, 0, 3888, 1630⟩
  | 1939 => ⟨4, 0, 2592, 1091⟩
  | 1963 => ⟨5, 0, 3888, 1657⟩
  | 1967 => ⟨8, 0, 4374, 1868⟩
  | 1975 => ⟨5, 0, 3888, 1667⟩
  | 1987 => ⟨4, 0, 2592, 1118⟩
  | 1999 => ⟨6, 1, 3888, 1687⟩
  | 2003 => ⟨4, 0, 2592, 1127⟩
  | 2011 => ⟨8, 0, 4374, 1910⟩
  | 2023 => ⟨9, 1, 4374, 1921⟩
  | 2035 => ⟨4, 0, 2592, 1145⟩
  | 2039 => ⟨5, 0, 3888, 1721⟩
  | 2059 => ⟨5, 0, 3888, 1738⟩
  | 2071 => ⟨5, 0, 3888, 1748⟩
  | 2083 => ⟨4, 0, 2592, 1172⟩
  | 2107 => ⟨7, 0, 2916, 1334⟩
  | 2111 => ⟨8, 6, 3456, 1583⟩
  | 2131 => ⟨4, 0, 2592, 1199⟩
  | 2143 => ⟨8, 0, 4374, 2035⟩
  | 2147 => ⟨4, 0, 2592, 1208⟩
  | 2155 => ⟨5, 0, 3888, 1819⟩
  | 2167 => ⟨5, 0, 3888, 1829⟩
  | 2179 => ⟨4, 0, 2592, 1226⟩
  | 2183 => ⟨7, 0, 2916, 1382⟩
  | 2191 => ⟨6, 1, 3888, 1849⟩
  | 2219 => ⟨5, 0, 3888, 1873⟩
  | 2227 => ⟨4, 0, 2592, 1253⟩
  | 2251 => ⟨5, 0, 3888, 1900⟩
  | 2255 => ⟨6, 1, 3888, 1903⟩
  | 2263 => ⟨5, 0, 3888, 1910⟩
  | 2275 => ⟨4, 0, 2592, 1280⟩
  | 2291 => ⟨4, 0, 2592, 1289⟩
  | 2311 => ⟨7, 0, 2916, 1463⟩
  | 2323 => ⟨4, 0, 2592, 1307⟩
  | 2327 => ⟨5, 0, 3888, 1964⟩
  | 2347 => ⟨5, 0, 3888, 1981⟩
  | 2359 => ⟨5, 0, 3888, 1991⟩
  | 2363 => ⟨7, 0, 2916, 1496⟩
  | 2371 => ⟨4, 0, 2592, 1334⟩
  | 2383 => ⟨6, 1, 3888, 2011⟩
  | 2399 => ⟨8, 0, 4374, 2278⟩
  | 2419 => ⟨4, 0, 2592, 1361⟩
  | 2431 => ⟨9, 7, 3456, 1823⟩
  | 2435 => ⟨4, 0, 2592, 1370⟩
  | 2443 => ⟨5, 0, 3888, 2062⟩
  | 2455 => ⟨5, 0, 3888, 2072⟩
  | 2467 => ⟨4, 0, 2592, 1388⟩
  | 2479 => ⟨8, 0, 4374, 2354⟩
  | 2491 => ⟨7, 0, 2916, 1577⟩
  | 2503 => ⟨8, 0, 4374, 2377⟩
  | 2507 => ⟨5, 0, 3888, 2116⟩
  | 2515 => ⟨4, 0, 2592, 1415⟩
  | 2527 => ⟨7, 5, 3456, 1895⟩
  | 2539 => ⟨5, 0, 3888, 2143⟩
  | 2551 => ⟨5, 0, 3888, 2153⟩
  | 2563 => ⟨4, 0, 2592, 1442⟩
  | 2575 => ⟨6, 1, 3888, 2173⟩
  | 2579 => ⟨4, 0, 2592, 1451⟩
  | 2599 => ⟨8, 0, 4374, 2468⟩
  | 2611 => ⟨4, 0, 2592, 1469⟩
  | 2615 => ⟨5, 0, 3888, 2207⟩
  | 2623 => ⟨8, 6, 3456, 1967⟩
  | 2635 => ⟨5, 0, 3888, 2224⟩
  | 2647 => ⟨5, 0, 3888, 2234⟩
  | 2659 => ⟨4, 0, 2592, 1496⟩
  | 2683 => ⟨8, 0, 4374, 2548⟩
  | 2695 => ⟨7, 0, 2916, 1706⟩
  | 2707 => ⟨4, 0, 2592, 1523⟩
  | 2723 => ⟨4, 0, 2592, 1532⟩
  | 2731 => ⟨5, 0, 3888, 2305⟩
  | 2743 => ⟨5, 0, 3888, 2315⟩
  | 2755 => ⟨4, 0, 2592, 1550⟩
  | 2759 => ⟨8, 0, 4374, 2620⟩
  | 2767 => ⟨6, 1, 3888, 2335⟩
  | 2779 => ⟨8, 0, 4374, 2639⟩
  | 2795 => ⟨5, 0, 3888, 2359⟩
  | 2803 => ⟨4, 0, 2592, 1577⟩
  | 2827 => ⟨5, 0, 3888, 2386⟩
  | 2831 => ⟨6, 1, 3888, 2389⟩
  | 2839 => ⟨5, 0, 3888, 2396⟩
  | 2851 => ⟨4, 0, 2592, 1604⟩
  | 2867 => ⟨4, 0, 2592, 1613⟩
  | 2875 => ⟨7, 0, 2916, 1820⟩
  | 2899 => ⟨4, 0, 2592, 1631⟩
  | 2903 => ⟨5, 0, 3888, 2450⟩
  | 2911 => ⟨8, 0, 4374, 2764⟩
  | 2923 => ⟨5, 0, 3888, 2467⟩
  | 2935 => ⟨5, 0, 3888, 2477⟩
  | 2939 => ⟨8, 0, 4374, 2791⟩
  | 2947 => ⟨4, 0, 2592, 1658⟩
  | 2959 => ⟨6, 1, 3888, 2497⟩
  | 2971 => ⟨9, 1, 4374, 2821⟩
  | 2995 => ⟨4, 0, 2592, 1685⟩
  | 3011 => ⟨4, 0, 2592, 1694⟩
  | 3019 => ⟨5, 0, 3888, 2548⟩
  | 3031 => ⟨5, 0, 3888, 2558⟩
  | 3043 => ⟨4, 0, 2592, 1712⟩
  | 3047 => ⟨9, 1, 4374, 2893⟩
  | 3079 => ⟨7, 0, 2916, 1949⟩
  | 3083 => ⟨5, 0, 3888, 2602⟩
  | 3091 => ⟨4, 0, 2592, 1739⟩
  | 3115 => ⟨5, 0, 3888, 2629⟩
  | 3127 => ⟨5, 0, 3888, 2639⟩
  | 3139 => ⟨4, 0, 2592, 1766⟩
  | 3151 => ⟨6, 1, 3888, 2659⟩
  | 3155 => ⟨4, 0, 2592, 1775⟩
  | 3187 => ⟨4, 0, 2592, 1793⟩
  | 3191 => ⟨5, 0, 3888, 2693⟩
  | 3211 => ⟨5, 0, 3888, 2710⟩
  | 3223 => ⟨5, 0, 3888, 2720⟩
  | 3235 => ⟨4, 0, 2592, 1820⟩
  | 3247 => ⟨8, 0, 4374, 3083⟩
  | 3259 => ⟨7, 0, 2916, 2063⟩
  | 3271 => ⟨8, 0, 4374, 3106⟩
  | 3283 => ⟨4, 0, 2592, 1847⟩
  | 3295 => ⟨7, 5, 3456, 2471⟩
  | 3299 => ⟨4, 0, 2592, 1856⟩
  | 3307 => ⟨5, 0, 3888, 2791⟩
  | 3319 => ⟨5, 0, 3888, 2801⟩
  | 3331 => ⟨4, 0, 2592, 1874⟩
  | 3335 => ⟨7, 0, 2916, 2111⟩
  | 3343 => ⟨6, 1, 3888, 2821⟩
  | 3367 => ⟨8, 0, 4374, 3197⟩
  | 3371 => ⟨5, 0, 3888, 2845⟩
  | 3379 => ⟨4, 0, 2592, 1901⟩
  | 3391 => ⟨8, 6, 3456, 2543⟩
  | 3403 => ⟨5, 0, 3888, 2872⟩
  | 3407 => ⟨6, 1, 3888, 2875⟩
  | 3415 => ⟨5, 0, 3888, 2882⟩
  | 3427 => ⟨4, 0, 2592, 1928⟩
  | 3439 => ⟨9, 1, 4374, 3265⟩
  | 3443 => ⟨4, 0, 2592, 1937⟩
  | 3451 => ⟨8, 0, 4374, 3277⟩
  | 3463 => ⟨7, 0, 2916, 2192⟩
  | 3475 => ⟨4, 0, 2592, 1955⟩
  | 3479 => ⟨5, 0, 3888, 2936⟩
  | 3499 => ⟨5, 0, 3888, 2953⟩
  | 3511 => ⟨5, 0, 3888, 2963⟩
  | 3515 => ⟨7, 0, 2916, 2225⟩
  | 3523 => ⟨4, 0, 2592, 1982⟩
  | 3535 => ⟨6, 1, 3888, 2983⟩
  | 3547 => ⟨8, 0, 4374, 3368⟩
  | 3551 => ⟨7, 5, 3456, 2663⟩
  | 3559 => ⟨9, 1, 4374, 3379⟩
  | 3571 => ⟨4, 0, 2592, 2009⟩
  | 3587 => ⟨4, 0, 2592, 2018⟩
  | 3595 => ⟨5, 0, 3888, 3034⟩
  | 3607 => ⟨5, 0, 3888, 3044⟩
  | 3619 => ⟨4, 0, 2592, 2036⟩
  | 3623 => ⟨8, 0, 4374, 3440⟩
  | 3643 => ⟨7, 0, 2916, 2306⟩
  | 3659 => ⟨5, 0, 3888, 3088⟩
  | 3667 => ⟨4, 0, 2592, 2063⟩
  | 3679 => ⟨8, 0, 4374, 3493⟩
  | 3691 => ⟨5, 0, 3888, 3115⟩
  | 3703 => ⟨5, 0, 3888, 3125⟩
  | 3715 => ⟨4, 0, 2592, 2090⟩
  | 3727 => ⟨6, 1, 3888, 3145⟩
  | 3731 => ⟨4, 0, 2592, 2099⟩
  | 3763 => ⟨4, 0, 2592, 2117⟩
  | 3767 => ⟨5, 0, 3888, 3179⟩
  | 3787 => ⟨5, 0, 3888, 3196⟩
  | 3799 => ⟨5, 0, 3888, 3206⟩
  | 3803 => ⟨8, 0, 4374, 3611⟩
  | 3811 => ⟨4, 0, 2592, 2144⟩
  | 3847 => ⟨7, 0, 2916, 2435⟩
  | 3859 => ⟨4, 0, 2592, 2171⟩
  | 3875 => ⟨4, 0, 2592, 2180⟩
  | 3883 => ⟨5, 0, 3888, 3277⟩
  | 3895 => ⟨5, 0, 3888, 3287⟩
  | 3907 => ⟨4, 0, 2592, 2198⟩
  | 3919 => ⟨6, 1, 3888, 3307⟩
  | 3947 => ⟨5, 0, 3888, 3331⟩
  | 3955 => ⟨4, 0, 2592, 2225⟩
  | 3967 => ⟨9, 7, 3456, 2975⟩
  | 3979 => ⟨5, 0, 3888, 3358⟩
  | 3983 => ⟨6, 1, 3888, 3361⟩
  | 3991 => ⟨5, 0, 3888, 3368⟩
  | 4003 => ⟨4, 0, 2592, 2252⟩
  | 4015 => ⟨8, 0, 4374, 3812⟩
  | 4019 => ⟨4, 0, 2592, 2261⟩
  | 4027 => ⟨7, 0, 2916, 2549⟩
  | 4039 => ⟨8, 0, 4374, 3835⟩
  | 4051 => ⟨4, 0, 2592, 2279⟩
  | 4055 => ⟨5, 0, 3888, 3422⟩
  | 4063 => ⟨7, 5, 3456, 3047⟩
  | 4075 => ⟨5, 0, 3888, 3439⟩
  | 4087 => ⟨5, 0, 3888, 3449⟩
  | 4099 => ⟨4, 0, 2592, 2306⟩
  | 4111 => ⟨6, 1, 3888, 3469⟩
  | 4135 => ⟨8, 0, 4374, 3926⟩
  | 4147 => ⟨4, 0, 2592, 2333⟩
  | 4159 => ⟨8, 6, 3456, 3119⟩
  | 4163 => ⟨4, 0, 2592, 2342⟩
  | 4171 => ⟨5, 0, 3888, 3520⟩
  | 4183 => ⟨5, 0, 3888, 3530⟩
  | 4195 => ⟨4, 0, 2592, 2360⟩
  | 4219 => ⟨8, 0, 4374, 4006⟩
  | 4231 => ⟨7, 0, 2916, 2678⟩
  | 4235 => ⟨5, 0, 3888, 3574⟩
  | 4243 => ⟨4, 0, 2592, 2387⟩
  | 4267 => ⟨5, 0, 3888, 3601⟩
  | 4271 => ⟨8, 0, 4374, 4055⟩
  | 4279 => ⟨5, 0, 3888, 3611⟩
  | 4291 => ⟨4, 0, 2592, 2414⟩
  | 4303 => ⟨6, 1, 3888, 3631⟩
  | 4307 => ⟨4, 0, 2592, 2423⟩
  | 4315 => ⟨8, 0, 4374, 4097⟩
  | 4339 => ⟨4, 0, 2592, 2441⟩
  | 4343 => ⟨5, 0, 3888, 3665⟩
  | 4363 => ⟨5, 0, 3888, 3682⟩
  | 4375 => ⟨5, 0, 3888, 3692⟩
  | 4387 => ⟨4, 0, 2592, 2468⟩
  | 4411 => ⟨7, 0, 2916, 2792⟩
  | 4415 => ⟨8, 6, 3456, 3311⟩
  | 4435 => ⟨4, 0, 2592, 2495⟩
  | 4447 => ⟨8, 0, 4374, 4222⟩
  | 4451 => ⟨4, 0, 2592, 2504⟩
  | 4459 => ⟨5, 0, 3888, 3763⟩
  | 4471 => ⟨5, 0, 3888, 3773⟩
  | 4483 => ⟨4, 0, 2592, 2522⟩
  | 4487 => ⟨7, 0, 2916, 2840⟩
  | 4495 => ⟨6, 1, 3888, 3793⟩
  | 4507 => ⟨9, 1, 4374, 4279⟩
  | 4523 => ⟨5, 0, 3888, 3817⟩
  | 4531 => ⟨4, 0, 2592, 2549⟩
  | 4555 => ⟨5, 0, 3888, 3844⟩
  | 4559 => ⟨6, 1, 3888, 3847⟩
  | 4567 => ⟨5, 0, 3888, 3854⟩
  | 4579 => ⟨4, 0, 2592, 2576⟩
  | 4595 => ⟨4, 0, 2592, 2585⟩
  | _ => ⟨0, 0, 0, 0⟩
def coveredClass (r : Nat) : Prop :=
  r ∉ survivors → valid 4608 r (certificate r)

instance (r : Nat) : Decidable (coveredClass r) :=
  inferInstanceAs (Decidable (_ → _))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverageQuotient : ∀ q : Fin 128,
      coveredClass (36*q.val+7) ∧ coveredClass (36*q.val+19) ∧
      coveredClass (36*q.val+23) ∧ coveredClass (36*q.val+31) := by
  decide

theorem coverage (r : Fin 4608) (h : r.val % 36 ∈ ([7,19,23,31] : List Nat)) :
    coveredClass r.val := by
  have hq : r.val / 36 < 128 := by have := r.isLt; omega
  have hh := coverageQuotient ⟨r.val / 36, hq⟩
  have hr : 36*(r.val/36)+r.val%36 = r.val := by omega
  rw [←hr]
  simp at h
  rcases h with h|h|h|h <;> rw [h]
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hh.2.2.2

theorem covered (n : Nat) (hc : n % 36 ∈ ([7,19,23,31] : List Nat))
    (hr : n % 4608 ∉ survivors) :
    ∃ m f b : Nat, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ orbit f n = orbit b m := by
  have hr36 : (n % 4608) % 36 = n % 36 := by omega
  have h := coverage ⟨n%4608, Nat.mod_lt _ (by decide)⟩ (hr36 ▸ hc) hr
  have hn : 4608*(n/4608)+(n%4608) = n := by omega
  simpa only [hn] using valid_sound 4608 (n%4608) (n/4608) _ h

theorem outside_mod36_meets_smaller (n : Nat) (hn : 1 < n) (hn3 : n % 3 ≠ 0)
    (hr : n % 36 ∉ ([7,19,23,31] : List Nat)) : MeetsSmaller n := by
  by_cases he : n % 2 = 0
  · refine ⟨n/2, 1, 0, by omega, by omega, by omega, ?_⟩
    simp [orbit, step, he]
  · by_cases h4 : n % 4 = 1
    · have ho : step n = (3*n+1)/2 := by simp [step, he]
      have hs : step (step n) = (3*n+1)/4 := by
        rw [ho]
        have he' : ((3*n+1)/2) % 2 = 0 := by omega
        unfold step
        rw [if_pos he']
        omega
      refine ⟨(3*n+1)/4, 2, 0, by omega, by omega, by omega, ?_⟩
      exact hs
    · have h2 : n % 3 = 2 := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        omega
      have h9 : n % 9 ≠ 5 := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        omega
      have hs : step ((2*n-1)/3) = n := by
        have hp : ((2*n-1)/3) % 2 ≠ 0 := by omega
        unfold step
        rw [if_neg hp]
        omega
      exact ⟨(2*n-1)/3, 0, 1, by omega, by omega, by omega, hs.symm⟩

theorem convergence_from_survivors
    (h : ∀ n, n % 4608 ∈ survivors → MeetsSmaller n) :
    ∀ n, 0 < n → ∃ t, ordinaryOrbit t n = 1 := by
  apply ordinary_convergence_of_intersections
  intro n hn hn3
  by_cases hc : n % 36 ∈ ([7,19,23,31] : List Nat)
  · by_cases hs : n % 4608 ∈ survivors
    · exact h n hs
    · obtain ⟨m, i, j, hm, hmn, hm3, hmeet⟩ := covered n hc hs
      exact ⟨m, i, j, hm, hmn, hm3, hmeet⟩
  · exact outside_mod36_meets_smaller n hn hn3 hc

end CollatzOrbitIntersection
