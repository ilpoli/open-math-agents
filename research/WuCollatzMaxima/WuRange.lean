import WuWindows
namespace WuMaxima
open OMA.S_oeis_a087970
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Direct raw-step checks handle the small budgets where the coarse
-- eight-step bound could be too large.
private theorem low {n : ℕ} (lo : 12 ≤ n) (hi : n < 64) :
    IsGreatest (collatzOrbit (2^n+1)) (3*2^n+4) := by
  let check := fun n => rawCheck (3*2^n+4) 2048 (3^(n/2)*2^(n%2)+1)
  have trials : (List.range 52).all (fun j => check (12+j)) = true := by decide +kernel
  have good := List.all_eq_true.mp trials (n-12) (List.mem_range.mpr (by omega))
  have ok : check n = true := by simpa only [Nat.add_sub_of_le lo] using good
  have safe := raw_sound (B := 3*2^n+4) (by omega) _ _ ok
  have e : n%2+2*(n/2)=n := Nat.mod_add_div n 2
  have g := OMA.R_oeis_a087970_R1.greatest (n%2) (n/2) (by omega) (by rwa [e])
  simpa only [e] using g

theorem range_max {n : ℕ} (lo : 12 ≤ n) (hi : n < 2048) :
    IsGreatest (collatzOrbit (2^n+1)) (3*2^n+4) := by
  by_cases h : n < 64
  · exact low lo h
  have checked (q : Fin 124) : (List.range 16).all (fun j => test (64+16*q.val+j)) = true := by
    fin_cases q <;> decide +kernel
  have ok := List.all_eq_true.mp (checked ⟨(n-64)/16,by omega⟩) ((n-64)%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 64+16*((n-64)/16)+(n-64)%16=n := by omega
  apply exact_max (by omega)
  simpa only [eq] using ok

#print axioms range_max
end WuMaxima
