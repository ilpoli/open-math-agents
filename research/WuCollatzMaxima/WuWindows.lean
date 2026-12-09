import OMAReductions.R_oeis_a087970_R1

namespace WuMaxima
open OMA.S_oeis_a087970 Function

def Safe (B x : ℕ) := ∀ j, collatzStep^[j] x ≤ B

theorem prepend {B x : ℕ} (h : x ≤ B) (t : Safe B (collatzStep x)) : Safe B x := by
  intro j
  cases j with
  | zero => exact h
  | succ j => simpa only [iterate_succ_apply] using t j

def window : ℕ → ℕ → ℕ × ℕ
  | 0, r => (1,r)
  | d+1, r =>
    if r % 2 = 0 then window d (r/2)
    else let v := window d ((3*r+1)/2); (3*v.1,v.2)

theorem window_safe (d r q B : ℕ)
    (bound : 2^(d+1)*(2^d*q+r+1) ≤ B)
    (tail : Safe B ((window d r).1*q+(window d r).2)) : Safe B (2^d*q+r) := by
  induction d generalizing r q with
  | zero => simpa [window] using tail
  | succ d ih =>
    let z := 2^d*q
    change Safe B (2^(d+1)*q+r)
    rw [pow_succ, mul_right_comm (2^d) 2 q]
    change Safe B (z*2+r)
    have base : (2^d*2)*(2*z+r+1)*2 ≤ B := by
      convert bound using 1
      dsimp [z]
      ring
    have powpos : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    have hB : 3*(z*2+r)+1 ≤ B := by nlinarith
    apply prepend (by omega)
    by_cases hr : r%2=0
    · have step : collatzStep (z*2+r)=z+r/2 := by simp only [collatzStep]; split <;> omega
      rw [step]
      apply ih (r/2) q
      · change (2^d*2)*(z+r/2+1) ≤ B
        exact (Nat.mul_le_mul_left _ (show z+r/2+1 ≤ 2*z+r+1 by omega)).trans (by omega)
      · simpa only [window,if_pos hr] using tail
    · have step : collatzStep (z*2+r)=3*(z*2+r)+1 := by simp only [collatzStep]; split <;> omega
      rw [step]
      apply prepend hB
      have half : collatzStep (3*(z*2+r)+1)=2^d*(3*q)+(3*r+1)/2 := by
        have he : 2^d*(3*q)=3*z := by dsimp [z];ring
        rw [he]; simp only [collatzStep]; split <;> omega
      rw [half]
      apply ih ((3*r+1)/2) (3*q)
      · rw [show 2^d*(3*q)=3*z by dsimp [z];ring, pow_succ]
        have le : 3*z+(3*r+1)/2+1 ≤ (2*z+r+1)*2 := by omega
        exact (Nat.mul_le_mul_left _ le).trans (by simpa only [← mul_assoc] using base)
      · simpa only [window,if_neg hr, mul_assoc, mul_left_comm, mul_comm] using tail

def rawCheck (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == 1
  | t+1, x => if x = 1 then true else decide (x ≤ B) && rawCheck B t (collatzStep x)

private theorem one_safe (B : ℕ) (h : 4 ≤ B) : Safe B 1 := by
  apply OMA.R_oeis_a087970_R1.bounded 1 0 B rfl
  intro i hi
  interval_cases i <;> norm_num [iterate_succ_apply,collatzStep] <;> omega

theorem raw_sound {B : ℕ} (hB : 4 ≤ B) (t x : ℕ) (h : rawCheck B t x = true) : Safe B x := by
  induction t generalizing x with
  | zero => have hx : x=1 := by simpa [rawCheck] using h
            exact hx ▸ one_safe B hB
  | succ t ih =>
    by_cases he : x=1
    · exact he ▸ one_safe B hB
    · simp [rawCheck,he] at h
      exact prepend h.1 (ih _ h.2)

set_option maxRecDepth 20000 in
private theorem small (x : Fin 256) : Safe 100000 x.val ∨ x.val = 0 := by
  have check : (List.range 256).all (fun n => n == 0 || rawCheck 100000 512 n) = true := by decide +kernel
  have hx := List.all_eq_true.mp check x.val (List.mem_range.mpr x.isLt)
  simp only [Bool.or_eq_true,beq_iff_eq] at hx
  exact hx.elim Or.inr fun e => Or.inl (raw_sound (by decide) 512 _ e)

-- Each field occupies 16 bits. The kernel checks all 256 entries against
-- the recursive definition used in window_safe.
def fast (r : ℕ) : ℕ × ℕ := (
  (0x19a1088b02d902d902d900f300f300f300f300f30051005100f300f3001b0051088b00510051005102d9001b02d9001b02d90051005100510009000902d9001b02d902d90051005100f30051001b005100f300f30009000900f300f30051000902d902d9001b001b0051001b0051001b00f300090009000900f300f300510009088b00f300f300f300f3001b0051001b00f300f3001b001b001b001b001b001b00f300510051005100f30003088b000302d900f300f300f30051005100f30003088b00f300f300f302d9001b0051001b001b001b001b001b005100510051001b00f300f30009000900f3000902d900090051005100510051001b001b00f30003088b02d900f300f300f3005102d9005100510051001b001b005100510009001b02d900f300f300f300f3000900f30009088b001b001b001b001b001b00f3000900f300f3001b001b02d9001b0051001b005100510003000302d902d900f3000300f300f300510051001b005100f3005102d9001b001b001b00510051001b000302d902d9005100510051005100f3005102d902d900090009005100510051000902d9001b001b001b0051000902d9000900f3005100510051001b001b0051000902d9005100510051088b000900f30009005100510009000900f300f3001b000900510051001b001b0051001b00f3001b00f3001b001b001b0051005100510001 >>> (16*r)) % 65536,
  (0x19a0088a02d802d802cf00f200ee00f200ec00ec0050005000e900e9001a00500803004c004c004c02a2001a029c001a0295004a004a004a000800080287001a027e027e0047004700d100470017004700ce00ce0008000800ca00ca004300080251025100160016004100160040001600be00070007000700bc00bc003e0008066800b600b600b600b30014003b001400af00af00140014001300130013001400a700380038003800a4000205b1000201df00a100a100a100350035009b0002055700980098009801bd0011003100110010001000110011002f002f002f0011008900890005000500860005018b0005002b002c002c002c000e000e007d00020445016c0079007900760028015e002800260026000d000d002500250004000d013f006b006b006b0067000400650004037a000b000b000b000b000b005e0004005b005b000a000a0107000a001d000a001c001c0001000100f200f200500001004c004c001a001a0008001a0047001a00ce000800080008001600160007000100b600b600140014001300140038001400a100a10002000200110011001100020089000500050005000e0002007900020026000d000d000d00040004000b0002005b000a000a000a00f20001001a000100080008000100010014001400020001000500050002000200040002000a000200080001000100010002000200010000 >>> (16*r)) % 65536)

private theorem fast_eq (r : Fin 256) : fast r = window 8 r := by
  have check : ∀ i : Fin 256, fast i = window 8 i := by decide +kernel
  exact check r

def run (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, x =>
    if x < 256 then decide (0 < x ∧ 100000 ≤ B)
    else let v := fast (x%256)
         decide (512*(x+1) ≤ B) && run B t (v.1*(x/256)+v.2)

theorem run_sound (t x B : ℕ) (h : run B t x = true) : Safe B x := by
  induction t generalizing x with
  | zero => simp [run] at h
  | succ t ih =>
    by_cases hx : x < 256
    · simp [run,hx] at h
      have hs := (small ⟨x,hx⟩).resolve_right (show x ≠ 0 from h.1.ne')
      exact fun j => (hs j).trans h.2
    · simp only [run,if_neg hx,Bool.and_eq_true,decide_eq_true_eq] at h
      have h8 : (2:ℕ)^8 = 256 := by decide
      have h9 : (2:ℕ)^(8+1) = 512 := by decide
      have he : 256 * (x / 256) + x % 256 = x := Nat.div_add_mod _ _
      rw [show fast (x%256) = window 8 (x%256) from fast_eq ⟨_,Nat.mod_lt _ (by decide)⟩] at h
      have use := window_safe 8 (x%256) (x/256) B (by simpa only [h8,h9,he] using h.1) (ih _ h.2)
      simpa only [h8,he] using use


def test (n : ℕ) : Bool :=
  run (3*2^n+4) (2*n+1024) (3^(n/2)*2^(n%2)+1)

theorem exact_max {n : ℕ} (hn : 2 ≤ n) (h : test n = true) :
    IsGreatest (collatzOrbit (2^n+1)) (3*2^n+4) := by
  have he : n%2+2*(n/2)=n := Nat.mod_add_div n 2
  have safe := run_sound _ _ _ h
  have g := OMA.R_oeis_a087970_R1.greatest (n%2) (n/2) (by omega) (by rwa [he])
  simpa only [he] using g

#print axioms exact_max
