import OMAStatements.S_mo_506535

open Filter Topology

theorem OMA.partials_aux {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : (Fin n → ℝ) → G) (a : Fin n → ℝ) (c : Fin n → G) (δ ε : ℝ) (hδ : 0 < δ)
    (hdiff : ∀ x ∈ Metric.ball a δ, ∀ i : Fin n,
      DifferentiableAt ℝ (fun t : ℝ => f (Function.update x i t)) (x i))
    (hbound : ∀ x ∈ Metric.ball a δ, ∀ i : Fin n,
      ‖deriv (fun t : ℝ => f (Function.update x i t)) (x i) - c i‖ ≤ ε)
    (s : Finset (Fin n)) :
    ∀ x ∈ Metric.ball a δ, ∀ y ∈ Metric.ball a δ, (∀ i, i ∉ s → x i = y i) →
      ‖f x - f y - ∑ i ∈ s, (x i - y i) • c i‖ ≤ ε * ∑ i ∈ s, |x i - y i| := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx y hy hxy
    have hxy' : x = y := funext fun i => hxy i (by simp)
    subst hxy'
    simp
  | insert j s hj ih =>
    intro x hx y hy hxy
    have hxa : ∀ i, dist (x i) (a i) < δ := (dist_pi_lt_iff hδ).1 hx
    have hya : ∀ i, dist (y i) (a i) < δ := (dist_pi_lt_iff hδ).1 hy
    have hupd : ∀ t ∈ Metric.ball (a j) δ, Function.update y j t ∈ Metric.ball a δ := by
      intro t ht
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self]
        exact ht
      · rw [Function.update_of_ne hi]
        exact hya i
    have hzj : Function.update y j (x j) j = x j := Function.update_self _ _ _
    have hzi : ∀ i, i ≠ j → Function.update y j (x j) i = y i :=
      fun i hi => Function.update_of_ne hi _ _
    have hzmem : Function.update y j (x j) ∈ Metric.ball a δ := hupd (x j) (hxa j)
    have hxz : ∀ i, i ∉ s → x i = Function.update y j (x j) i := by
      intro i hi
      by_cases hij : i = j
      · subst hij
        exact hzj.symm
      · rw [hzi i hij]
        exact hxy i (by simp [hij, hi])
    have h1 := ih x hx (Function.update y j (x j)) hzmem hxz
    have hsum1 : ∑ i ∈ s, (x i - Function.update y j (x j) i) • c i
        = ∑ i ∈ s, (x i - y i) • c i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [hzi i hne]
    have hsum2 : ∑ i ∈ s, |x i - Function.update y j (x j) i| = ∑ i ∈ s, |x i - y i| := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [hzi i hne]
    rw [hsum1, hsum2] at h1
    have h2 : ‖f (Function.update y j (x j)) - f y - (x j - y j) • c j‖ ≤ ε * |x j - y j| := by
      have hφd : ∀ t ∈ Metric.ball (a j) δ,
          DifferentiableAt ℝ (fun t : ℝ => f (Function.update y j t) - t • c j) t := by
        intro t ht
        have hd := hdiff _ (hupd t ht) j
        simp only [Function.update_idem, Function.update_self] at hd
        exact hd.sub (differentiableAt_id.smul_const (c j))
      have hφb : ∀ t ∈ Metric.ball (a j) δ,
          ‖deriv (fun t : ℝ => f (Function.update y j t) - t • c j) t‖ ≤ ε := by
        intro t ht
        have hd := hdiff _ (hupd t ht) j
        have hb := hbound _ (hupd t ht) j
        simp only [Function.update_idem, Function.update_self] at hd hb
        have hderiv : deriv (fun t : ℝ => f (Function.update y j t) - t • c j) t
            = deriv (fun τ : ℝ => f (Function.update y j τ)) t - c j := by
          have h : HasDerivAt (fun t : ℝ => f (Function.update y j t) - t • c j)
              (deriv (fun τ : ℝ => f (Function.update y j τ)) t - (1 : ℝ) • c j) t :=
            hd.hasDerivAt.sub ((hasDerivAt_id t).smul_const (c j))
          rw [h.deriv, one_smul]
        rw [hderiv]
        exact hb
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hφd hφb (convex_ball (a j) δ)
        (hya j) (hxa j)
      have e : (f (Function.update y j (x j)) - x j • c j) - (f (Function.update y j (y j)) - y j • c j)
          = f (Function.update y j (x j)) - f y - (x j - y j) • c j := by
        rw [Function.update_eq_self, sub_smul]
        abel
      rw [← e, ← Real.norm_eq_abs]
      exact hmv
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have e : f x - f y - ((x j - y j) • c j + ∑ i ∈ s, (x i - y i) • c i)
        = (f x - f (Function.update y j (x j)) - ∑ i ∈ s, (x i - y i) • c i)
          + (f (Function.update y j (x j)) - f y - (x j - y j) • c j) := by
      abel
    rw [e]
    calc ‖(f x - f (Function.update y j (x j)) - ∑ i ∈ s, (x i - y i) • c i)
          + (f (Function.update y j (x j)) - f y - (x j - y j) • c j)‖
        ≤ ‖f x - f (Function.update y j (x j)) - ∑ i ∈ s, (x i - y i) • c i‖
          + ‖f (Function.update y j (x j)) - f y - (x j - y j) • c j‖ := norm_add_le _ _
      _ ≤ ε * ∑ i ∈ s, |x i - y i| + ε * |x j - y j| := add_le_add h1 h2
      _ = ε * (|x j - y j| + ∑ i ∈ s, |x i - y i|) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_506535.main := by
  intro n m U f a hU haU hpart hcont
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
      (deriv (fun t : ℝ => f (Function.update a i t)) (a i))
  have hL : ∀ v : Fin n → ℝ,
      L v = ∑ i, v i • deriv (fun t : ℝ => f (Function.update a i t)) (a i) := by
    intro v
    simp [L]
  suffices h : HasFDerivAt f L a from h.differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε'pos : 0 < ε / (n + 1) := by positivity
  have hev : ∀ᶠ x in 𝓝 a, x ∈ U ∧ ∀ i : Fin n,
      ‖deriv (fun t : ℝ => f (Function.update x i t)) (x i)
        - deriv (fun t : ℝ => f (Function.update a i t)) (a i)‖ ≤ ε / (n + 1) := by
    refine (hU.eventually_mem haU).and ?_
    rw [Filter.eventually_all]
    intro i
    have h := (Metric.tendsto_nhds.1 (hcont i)) (ε / (n + 1)) hε'pos
    filter_upwards [h] with x hx
    rw [dist_eq_norm] at hx
    exact hx.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have key := OMA.partials_aux f a
    (fun i => deriv (fun t : ℝ => f (Function.update a i t)) (a i)) δ (ε / (n + 1)) hδ
    (fun x hx i => hpart x (hball x hx).1 i) (fun x hx i => (hball x hx).2 i) Finset.univ
  have hball0 : ∀ᶠ h in 𝓝 (0 : Fin n → ℝ), a + h ∈ Metric.ball a δ := by
    have ht : Tendsto (fun h : Fin n → ℝ => a + h) (𝓝 0) (𝓝 (a + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds a hδ)
  filter_upwards [hball0] with h hh
  have k := key (a + h) hh a (Metric.mem_ball_self hδ)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  simp only [Pi.add_apply, add_sub_cancel_left] at k
  rw [hL]
  have hsum : ∑ i : Fin n, |h i| ≤ n * ‖h‖ := by
    calc ∑ i : Fin n, |h i| ≤ ∑ _i : Fin n, ‖h‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm h i
      _ = n * ‖h‖ := by simp
  have hn : (n : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc ‖f (a + h) - f a - ∑ i, h i • deriv (fun t : ℝ => f (Function.update a i t)) (a i)‖
      ≤ ε / (n + 1) * ∑ i : Fin n, |h i| := k
    _ ≤ ε / (n + 1) * (n * ‖h‖) := by gcongr
    _ = ε * ‖h‖ * (n / (n + 1)) := by ring
    _ ≤ ε * ‖h‖ * 1 := by gcongr
    _ = ε * ‖h‖ := mul_one _
