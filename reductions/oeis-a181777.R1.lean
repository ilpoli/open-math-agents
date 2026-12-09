import OMAStatements.S_oeis_a181777

/-!
# Parity and the Ohira-Watanabe Mersenne stopping-time law
Credit: @ilpoli
The initial segment from 2^k-1 to 3^k-1 and the proposed constant are due
to Ohira and Watanabe, arXiv:1104.2804. We control the correction from
the additive 1 at each odd step without a stochastic assumption.
-/

namespace OMA.R_oeis_a181777_R1
open OMA.S_oeis_a181777 Finset Filter Real
open scoped Topology

/-- The deterministic prefix and the uniform, vanishing logarithmic error
for the remaining trajectory. Both statements hold for every exponent. -/
def H1 : Prop :=
  let freq (k : ℕ) : ℝ :=
    let x := 3^k-1
    (∑ i ∈ range (steps x), (if traj i x%2=0 then (0:ℝ) else 1))/(steps x:ℝ)
  let err (k : ℕ) : ℝ :=
    let t := steps (3^k-1)
    if t=0 then 0 else (k:ℝ)/t*log 3-(log 2-freq k*log 6)
  (∀ k : ℕ, 2≤k →
    (steps (2^k-1)≠0 ↔ steps (3^k-1)≠0) ∧
    (steps (3^k-1)≠0 → steps (2^k-1)=2*k+steps (3^k-1))) ∧
  Tendsto err atTop (𝓝 0)

/-- Along Mersenne prime exponents, the fraction of odd ordinary steps
before the first visit to one from 3^k-1 tends to one third. The
fraction is zero by convention when the tail never reaches one. -/
def H2 : Prop :=
  let freq (k : ℕ) : ℝ :=
    let x := 3^k-1
    (∑ i ∈ range (steps x), (if traj i x%2=0 then (0:ℝ) else 1))/(steps x:ℝ)
  Tendsto freq (atTop ⊓ 𝓟 {k : ℕ | Nat.Prime (2^k-1)}) (𝓝 (1/3))

theorem main_form : (type_of% @OMA.S_oeis_a181777.main) ↔
    Tendsto (fun k : ℕ => (steps (2^k-1):ℝ)/k) (atTop ⊓ 𝓟 {k : ℕ | Nat.Prime (2^k-1)}) (𝓝 (2+3*log 3/log (4/3))) := by
  rw [Metric.tendsto_nhds]; simp only [eventually_inf_principal,eventually_atTop,
    Set.mem_ofPred_eq,Real.dist_eq]

theorem denom_id : log 2-(1/3)*log 6=log (4/3)/3 := by
  have six : log 6=log 2+log 3 := by rw [←log_mul (by norm_num) (by norm_num)]; norm_num
  have four : log 4=log 2+log 2 := by rw [←log_mul (by norm_num) (by norm_num)]; norm_num
  rw [log_div (by norm_num) (by norm_num),four,six]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a181777.main := by
  let primes : Filter ℕ := atTop ⊓ 𝓟 {k : ℕ | Nat.Prime (2^k-1)}
  let freq (k : ℕ) : ℝ :=
    let x := 3^k-1
    (∑ i ∈ range (steps x), (if traj i x%2=0 then (0:ℝ) else 1))/(steps x:ℝ)
  let err (k : ℕ) : ℝ :=
    let t := steps (3^k-1)
    if t=0 then 0 else (k:ℝ)/t*log 3-(log 2-freq k*log 6)
  rintro ⟨spl,errlim⟩ h
  change Tendsto err atTop (𝓝 0) at errlim
  change Tendsto freq primes (𝓝 (1/3)) at h
  have kbig : ∀ᶠ k in primes, 2≤k := mem_inf_of_left (eventually_ge_atTop 2)
  have nonzero : ∀ᶠ k in primes, steps (3^k-1)≠0 := by
    filter_upwards [h.eventually_ne (by norm_num : (1/3:ℝ)≠0)] with k hk hz
    exact hk (by simp [freq,hz])
  have el := errlim.mono_left (show primes≤atTop from inf_le_left)
  have den := ((tendsto_const_nhds (x:=log 2)).sub (h.mul_const (log 6))).add el
  rw [denom_id,add_zero] at den
  have nz : log (4/3)/3≠0 := ne_of_gt (by apply div_pos (log_pos (by norm_num)) (by norm_num))
  have whole := (tendsto_const_nhds (x:=(2:ℝ))).add ((tendsto_const_nhds (x:=log 3)).div den nz)
  rw [show 2+log 3/(log (4/3)/3)=2+3*log 3/log (4/3) by ring] at whole
  apply main_form.mpr; apply whole.congr'
  filter_upwards [kbig,nonzero] with k hk ht
  change 2+log 3/(log 2-freq k*log 6+err k)=_
  simp only [err,if_neg ht]; rw [(spl k hk).2 ht]; push_cast
  have kl : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have tl : (steps (3^k-1):ℝ)≠0 := by exact_mod_cast ht
  have gl : log 3≠0 := ne_of_gt (log_pos (by norm_num))
  rw [show log 2-freq k*log 6+((k:ℝ)/steps (3^k-1)*log 3-(log 2-freq k*log 6))=
    (k:ℝ)/steps (3^k-1)*log 3 by ring]
  field_simp

theorem converse : H1 → (type_of% @OMA.S_oeis_a181777.main) → H2 := by
  let primes : Filter ℕ := atTop ⊓ 𝓟 {k : ℕ | Nat.Prime (2^k-1)}
  let freq (k : ℕ) : ℝ :=
    let x := 3^k-1
    (∑ i ∈ range (steps x), (if traj i x%2=0 then (0:ℝ) else 1))/(steps x:ℝ)
  let err (k : ℕ) : ℝ :=
    let t := steps (3^k-1)
    if t=0 then 0 else (k:ℝ)/t*log 3-(log 2-freq k*log 6)
  rintro ⟨spl,errlim⟩ h
  change Tendsto err atTop (𝓝 0) at errlim
  have lim := main_form.mp h
  change Tendsto _ primes _ at lim
  have kbig : ∀ᶠ k in primes, 2≤k := mem_inf_of_left (eventually_ge_atTop 2)
  have dpos : 0<log (4/3) := log_pos (by norm_num)
  have gpos : 0<log 3 := log_pos (by norm_num)
  have nz : (2+3*log 3/log (4/3):ℝ)≠0 := by positivity
  have nz' : 3*log 3/log (4/3)≠0 := by positivity
  have nonzero : ∀ᶠ k in primes, steps (3^k-1)≠0 := by
    filter_upwards [lim.eventually_ne nz,kbig] with k hk hbig
    apply (spl k hbig).1.mp; intro he
    exact hk (by simp [he])
  have den := lim.sub_const 2
  rw [add_sub_cancel_left] at den
  have el := errlim.mono_left (show primes≤atTop from inf_le_left)
  have lim' := (((tendsto_const_nhds (x:=log 2)).sub
    ((tendsto_const_nhds (x:=log 3)).div den nz')).add el).div_const (log 6)
  have six : log 6≠0 := ne_of_gt (log_pos (by norm_num))
  have consteq : (log 2-log 3/(3*log 3/log (4/3))+0)/log 6=1/3 := by
    rw [add_zero,show log 3/(3*log 3/log (4/3))=log (4/3)/3 by field_simp]
    apply (div_eq_iff six).mpr; linarith [denom_id]
  rw [consteq] at lim'
  apply lim'.congr'
  filter_upwards [kbig,nonzero] with k hk ht
  change (log 2-log 3/((steps (2^k-1):ℝ)/k-2)+err k)/log 6=freq k
  simp only [err,if_neg ht]; rw [(spl k hk).2 ht]; push_cast
  have kl : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have tl : (steps (3^k-1):ℝ)≠0 := by exact_mod_cast ht
  rw [show (2*(k:ℝ)+steps (3^k-1))/k-2=(steps (3^k-1):ℝ)/k by field_simp; ring]
  field_simp; ring

end OMA.R_oeis_a181777_R1
