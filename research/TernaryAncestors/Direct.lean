import AncestorFloor

/-! Four exact first-arrival times on pure ternary progressions. -/

namespace TernaryAncestors
open Function TwoRunClock TwoRunClock.Sieve CollatzOrbitIntersection

abbrev R : ℕ := 3^19

structure Direct where
  modulus : ℕ
  residue : ℕ
  clock : ℕ
  slope : ℕ
  offset : ℕ
  deriving DecidableEq

def direct : ℕ → Direct
  | 1 => ⟨16677181699666569,2873233546139503,52,13510798882111488,2327712276709375⟩
  | 4 => ⟨1853020188851841,1017529695560362,49,1688849860263936,927380551221247⟩
  | 5 => ⟨617673396283947,309432357143816,47,422212465065984,211513396994047⟩
  | 7 => ⟨1853020188851841,1459476131602714,49,1688849860263936,1330172264579071⟩
  | _ => ⟨0,0,0,0,0⟩

def phases : List ℕ := [1,4,5,7]

private def ok (f : ℕ) : Bool :=
  let d := direct f
  decide (0<d.modulus ∧ d.modulus%R=0 ∧ d.residue%R=f ∧ R+f≤d.residue ∧
    0<d.clock ∧ d.clock≤52 ∧ valid d.modulus d.residue ⟨0,d.clock,d.slope,d.offset⟩)

private theorem checked : phases.all ok = true := by decide +kernel

-- The four exhaustive inverse checks cover the coarser progressions.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
private theorem floors : phases.all (fun f =>
    prune R (R+f) ((direct f).clock-1) R (R+f)) = true := by decide +kernel

def FirstAncestorAt (n j : ℕ) : Prop :=
  (∃ m : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ orbit j m = n) ∧
  ∀ m<n, m%3≠0 → ∀ t<j, orbit t m≠n

theorem floor_at {f : ℕ} (mem : f∈phases) (q : ℕ) :
    ∀ m<R*q+(R+f), m%3≠0 → ∀ j<(direct f).clock, orbit j m≠R*q+(R+f) := by
  intro m lt unit j clk
  have good := List.all_eq_true.mp floors f mem
  exact (by simpa only [upstream_orbit] using prune_sound good q m j unit lt (by omega))

theorem direct_exact {f : ℕ} (mem : f∈phases) (q : ℕ) :
    FirstAncestorAt ((direct f).modulus*q+(direct f).residue) (direct f).clock := by
  let d := direct f
  have good := List.all_eq_true.mp checked f mem
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ valid d.modulus d.residue _) = true at good
  obtain ⟨_,divM,rem,le,_,_,cert⟩ := of_decide_eq_true good
  obtain ⟨slope,pos,less,ds,unit,hits,_⟩ := cert
  change some (d.modulus,d.residue)=affineOrbit d.clock (d.slope,d.offset) at hits
  change d.slope ≤ d.modulus at slope
  change 0 < d.offset at pos
  change d.offset < d.residue at less
  change d.slope%3=0 at ds
  change d.offset%3≠0 at unit
  change d.modulus%R=0 at divM
  change d.residue%R=f at rem
  change R+f≤d.residue at le
  constructor
  · refine ⟨d.slope*q+d.offset,by omega,?_,?_,affineOrbit_apply _ _ _ _ _ q hits.symm⟩
    · have h := Nat.mul_le_mul_right q slope
      change d.slope*q+d.offset<d.modulus*q+d.residue
      omega
    · simpa [Nat.add_mod,Nat.mul_mod,ds] using unit
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero divM
    let l := d.residue/R-1
    have e : d.residue=R*l+(R+f) := by norm_num [R,l] at rem le ⊢; omega
    have eq : d.modulus*q+d.residue=R*(k*q+l)+(R+f) := by
      rw [hk,e]; ring
    change ∀ m<d.modulus*q+d.residue, _ → _
    rw [eq]
    exact floor_at mem _

#print axioms direct_exact
end TernaryAncestors
