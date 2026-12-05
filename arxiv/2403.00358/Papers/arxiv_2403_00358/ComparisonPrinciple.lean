module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.DoublingEstimates

/-!
# Comparison Principle in Class `K_a`

Comparison principle (`\cite{koike}`) for two-sided obstacle mean curvature flow viscosity
solutions in class `K_a` for Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior
of solutions to an obstacle problem for the mean curvature flow equation"* (`arXiv:2403.00358`),
under standard Lean axioms.

## Main declarations

* `obstacle_comparison_Ka_general`, `obstacle_comparison_Ka`, `obstacle_comparison_of_inKa`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace

private lemma doubling_cluster_step {d : ℕ} {ν T T₁ R a₁ a₂ η₀ : ℝ}
    {ψMinus₁ ψPlus₁ u0₁ ψMinus₂ ψPlus₂ u0₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM₁ : Continuous ψMinus₁) (hψP₂ : Continuous ψPlus₂)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hu_sub : IsViscositySubsol ν ψMinus₁ ψPlus₁ u0₁ 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus₂ ψPlus₂ u0₂ 0 v)
    (hη₀ : 0 < η₀) (hT₁_T : T₁ < T) (ha₁₂ : a₁ ≤ a₂)
    (hExt : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ a₁ ∧ a₂ ≤ v x t)
    (hK_ord : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      u0₁ x ≤ u0₂ x ∧ ψMinus₁ x ≤ ψMinus₂ x ∧ ψPlus₁ x ≤ ψPlus₂ x)
    {z : ℕ → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ)}
    (hzS : ∀ k : ℕ, z k ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)) ×ˢ
      (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁))
    (hv_sub_u : ∀ k : ℕ, v (z k).1.1 (z k).2.1 - u (z k).1.2 (z k).2.2 ≤ -(3 * η₀ / 4))
    (hxy_lim : Tendsto (fun k : ℕ ↦ ‖(z k).1.1 - (z k).1.2‖) atTop (𝓝 0))
    (hts_lim : Tendsto (fun k : ℕ ↦ |(z k).2.1 - (z k).2.2|) atTop (𝓝 0)) :
    ∃ k : ℕ,
      (z k).1.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∧
      (z k).1.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∧
      0 < (z k).2.1 ∧ 0 < (z k).2.2 ∧
      |ψMinus₁ (z k).1.1 - ψMinus₁ (z k).1.2| < η₀ / 4 ∧
      |ψPlus₂ (z k).1.1 - ψPlus₂ (z k).1.2| < η₀ / 4 := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + 1)
  let S : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ)) :=
    (K ×ˢ K) ×ˢ (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R + 1)
  have hS_comp : IsCompact S := (hK_comp.prod hK_comp).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨z_lim, hz_lim_S, φ_sub, hφ_mono, hφ_lim⟩ := hS_comp.tendsto_subseq hzS
  have h11 : Tendsto (fun n ↦ (z (φ_sub n)).1.1) atTop (𝓝 z_lim.1.1) :=
    continuous_fst.fst.continuousAt.tendsto.comp hφ_lim
  have h12 : Tendsto (fun n ↦ (z (φ_sub n)).1.2) atTop (𝓝 z_lim.1.2) :=
    continuous_fst.snd.continuousAt.tendsto.comp hφ_lim
  have h21 : Tendsto (fun n ↦ (z (φ_sub n)).2.1) atTop (𝓝 z_lim.2.1) :=
    continuous_snd.fst.continuousAt.tendsto.comp hφ_lim
  have h22 : Tendsto (fun n ↦ (z (φ_sub n)).2.2) atTop (𝓝 z_lim.2.2) :=
    continuous_snd.snd.continuousAt.tendsto.comp hφ_lim
  have hx_eq : z_lim.1.1 = z_lim.1.2 := by
    have h1 : Tendsto (fun n ↦ ‖(z (φ_sub n)).1.1 - (z (φ_sub n)).1.2‖) atTop
        (𝓝 ‖z_lim.1.1 - z_lim.1.2‖) := (h11.sub h12).norm
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique h1
      (hxy_lim.comp hφ_mono.tendsto_atTop)))
  have ht_eq : z_lim.2.1 = z_lim.2.2 := by
    have h1 : Tendsto (fun n ↦ |(z (φ_sub n)).2.1 - (z (φ_sub n)).2.2|) atTop
        (𝓝 |z_lim.2.1 - z_lim.2.2|) := (h21.sub h22).abs
    exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique h1
      (hts_lim.comp hφ_mono.tendsto_atTop)))
  set xhat := z_lim.1.1; set that := z_lim.2.1
  have hv_ev : ∀ᶠ n in atTop, v xhat that - η₀ / 8 < v (z (φ_sub n)).1.1 (z (φ_sub n)).2.1 := by
    have hlsc := hv_lsc (xhat, that) ⟨trivial, hz_lim_S.2.1.1⟩ (v xhat that - η₀ / 8)
      (by dsimp only [Function.uncurry]; linarith)
    have htend : Tendsto (fun n ↦ ((z (φ_sub n)).1.1, (z (φ_sub n)).2.1)) atTop
        (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] (xhat, that)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h11.prodMk_nhds h21,
        Eventually.of_forall fun n ↦ ⟨trivial, (hzS (φ_sub n)).2.1.1⟩⟩
    exact htend.eventually hlsc
  have hu_ev : ∀ᶠ n in atTop, u (z (φ_sub n)).1.2 (z (φ_sub n)).2.2 < u xhat that + η₀ / 8 := by
    have husc := hu_usc (xhat, that) ⟨trivial, hz_lim_S.2.1.1⟩ (u xhat that + η₀ / 8)
      (by dsimp only [Function.uncurry]; linarith)
    have hlim2 : Tendsto (fun n ↦ ((z (φ_sub n)).1.2, (z (φ_sub n)).2.2)) atTop
        (𝓝 (xhat, that)) := by
      simpa only [xhat, that, hx_eq, ht_eq] using h12.prodMk_nhds h22
    have htend2 : Tendsto (fun n ↦ ((z (φ_sub n)).1.2, (z (φ_sub n)).2.2)) atTop
        (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] (xhat, that)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim2,
        Eventually.of_forall fun n ↦ ⟨trivial, (hzS (φ_sub n)).2.2.1⟩⟩
    exact htend2.eventually husc
  have hhat_lt : v xhat that < u xhat that := by
    obtain ⟨n, hv_n, hu_n⟩ := (hv_ev.and hu_ev).exists; linarith [hv_sub_u (φ_sub n)]
  have hxhat_ball : xhat ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    by_contra hxhat
    obtain ⟨hu_a, hv_a⟩ := hExt xhat hxhat that ⟨hz_lim_S.2.1.1, hz_lim_S.2.1.2.trans hT₁_T.le⟩
    linarith [hu_a, hv_a, ha₁₂, hhat_lt]
  have hthat_pos : 0 < that := lt_of_le_of_ne hz_lim_S.2.1.1 fun h0 ↦ by
    have h1 : u xhat that ≤ u0₁ xhat := by
      simpa only [← h0, hu_env xhat 0 le_rfl] using (isViscositySubsol_iff.mp hu_sub).2.2.1 xhat
    have h2 : u0₂ xhat ≤ v xhat that := by
      simpa only [← h0, hv_env xhat 0 le_rfl] using
        (isViscositySupersol_iff.mp hv_sup).2.2.1 xhat
    linarith [h1, h2, (hK_ord xhat hz_lim_S.1.1).1, hhat_lt]
  have hxhat_ball2 : z_lim.1.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    hx_eq ▸ hxhat_ball
  have hthat_pos2 : 0 < z_lim.2.2 := ht_eq ▸ hthat_pos
  have hx_ev := (h11.eventually (Metric.isOpen_ball.mem_nhds hxhat_ball)).and
    (h12.eventually (Metric.isOpen_ball.mem_nhds hxhat_ball2))
  have ht_ev := (h21.eventually (Ioi_mem_nhds hthat_pos)).and
    (h22.eventually (Ioi_mem_nhds hthat_pos2))
  have hobs_ev : ∀ᶠ n in atTop,
      |ψMinus₁ (z (φ_sub n)).1.1 - ψMinus₁ (z (φ_sub n)).1.2| < η₀ / 4 ∧
      |ψPlus₂ (z (φ_sub n)).1.1 - ψPlus₂ (z (φ_sub n)).1.2| < η₀ / 4 := by
    have h1 : Tendsto (fun n ↦ ψMinus₁ (z (φ_sub n)).1.1 - ψMinus₁ (z (φ_sub n)).1.2) atTop
        (𝓝 0) := by
      have h11' : Tendsto (fun n ↦ ψMinus₁ (z (φ_sub n)).1.1) atTop (𝓝 (ψMinus₁ xhat)) :=
        hψM₁.continuousAt.tendsto.comp h11
      have h12' : Tendsto (fun n ↦ ψMinus₁ (z (φ_sub n)).1.2) atTop (𝓝 (ψMinus₁ z_lim.1.2)) :=
        hψM₁.continuousAt.tendsto.comp h12
      have hsub := h11'.sub h12'
      rw [hx_eq, sub_self] at hsub
      exact hsub
    have h2 : Tendsto (fun n ↦ ψPlus₂ (z (φ_sub n)).1.1 - ψPlus₂ (z (φ_sub n)).1.2) atTop
        (𝓝 0) := by
      have h21' : Tendsto (fun n ↦ ψPlus₂ (z (φ_sub n)).1.1) atTop (𝓝 (ψPlus₂ xhat)) :=
        hψP₂.continuousAt.tendsto.comp h11
      have h22' : Tendsto (fun n ↦ ψPlus₂ (z (φ_sub n)).1.2) atTop (𝓝 (ψPlus₂ z_lim.1.2)) :=
        hψP₂.continuousAt.tendsto.comp h12
      have hsub := h21'.sub h22'
      rw [hx_eq, sub_self] at hsub
      exact hsub
    have h1a : Tendsto (fun n ↦ |ψMinus₁ (z (φ_sub n)).1.1 - ψMinus₁ (z (φ_sub n)).1.2|) atTop
        (𝓝 0) := by simpa only [abs_zero] using h1.abs
    have h2a : Tendsto (fun n ↦ |ψPlus₂ (z (φ_sub n)).1.1 - ψPlus₂ (z (φ_sub n)).1.2|) atTop
        (𝓝 0) := by simpa only [abs_zero] using h2.abs
    exact (h1a.eventually (Iio_mem_nhds (by positivity))).and
      (h2a.eventually (Iio_mem_nhds (by positivity)))
  obtain ⟨n, ⟨hx1, hx2⟩, ⟨ht1, ht2⟩, hM, hP⟩ := (hx_ev.and (ht_ev.and hobs_ev)).exists
  exact ⟨φ_sub n, hx1, hx2, ht1, ht2, hM, hP⟩

private lemma doubling_step_contradiction {d : ℕ} {ν T T₁ R β γ α η₀ : ℝ}
    (hLsc : LowerSemicontinuous (Function.uncurry (mcfOpLower (d := d))))
    (hmcf_pos : ∀ X : Matrix (Fin d) (Fin d) ℝ, 0 ≤ X → mcfOpUpper 0 X ≤ 0)
    (hmcf_neg : ∀ Y : Matrix (Fin d) (Fin d) ℝ, Y ≤ 0 → 0 ≤ mcfOpLower 0 Y)
    {ψMinus₁ ψPlus₁ u0₁ ψMinus₂ ψPlus₂ u0₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM₁ : Continuous ψMinus₁) (hψP₂ : Continuous ψPlus₂)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hu_sub : IsViscositySubsol ν ψMinus₁ ψPlus₁ u0₁ 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus₂ ψPlus₂ u0₂ 0 v)
    (hK_ord : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      u0₁ x ≤ u0₂ x ∧ ψMinus₁ x ≤ ψMinus₂ x ∧ ψPlus₁ x ≤ ψPlus₂ x)
    (hT₁_T : T₁ < T) (hβ : 0 < β) (hγ : 0 ≤ γ) (hα : 0 < α) (hη₀ : 0 < η₀)
    {xk yk : EuclideanSpace ℝ (Fin d)} {tk sk : ℝ}
    (hxk_K : xk ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
    (hyk_K : yk ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
    (hxk_ball : xk ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hyk_ball : yk ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (htk_pos : 0 < tk) (hsk_pos : 0 < sk) (htk_lt : tk < T₁) (hsk_lt : sk < T₁)
    (hv_sub_u : v xk tk - u yk sk ≤ -(3 * η₀ / 4))
    (hM_diff : |ψMinus₁ xk - ψMinus₁ yk| < η₀ / 4)
    (hP_diff : |ψPlus₂ xk - ψPlus₂ yk| < η₀ / 4)
    (hmin_loc : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      ∀ t ∈ Set.Ioc 0 T₁, ∀ s ∈ Set.Ioc 0 T₁,
        v xk tk - u yk sk - (-(α / 4) * ‖xk - yk‖ ^ 4 - (α / 2) * (tk - sk) ^ 2 -
          (β / 2) * (tk + sk) - γ / (T - tk) - γ / (T - sk)) ≤
        v x t - u y s - (-(α / 4) * ‖x - y‖ ^ 4 - (α / 2) * (t - s) ^ 2 -
          (β / 2) * (t + s) - γ / (T - t) - γ / (T - s))) :
    False := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R + 1)
  have hK_loc : LocallyCompactSpace K :=
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    inferInstance
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ :=
    fun x y t s ↦ -(α / 4) * ‖x - y‖ ^ 4 - (α / 2) * (t - s) ^ 2 -
      (β / 2) * (t + s) - γ / (T - t) - γ / (T - s)
  let w₀ : EuclideanSpace ℝ (Fin d) := xk - yk
  let p_x : EuclideanSpace ℝ (Fin d) := -(α * ‖w₀‖ ^ 2) • w₀
  let p_y : EuclideanSpace ℝ (Fin d) := (α * ‖w₀‖ ^ 2) • w₀
  let B : Matrix (Fin d) (Fin d) ℝ :=
    -((α * ‖w₀‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (2 * α) • Matrix.vecMulVec w₀.ofLp w₀.ofLp)
  let H : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks B (-B) (-B) B
  let a_t : ℝ := α * (sk - tk) - β / 2 - γ / (T - tk) ^ 2
  let a_s : ℝ := α * (tk - sk) - β / 2 - γ / (T - sk) ^ 2
  have hB_symm : B.IsSymm := ((Matrix.isSymm_one.smul (α * ‖w₀‖ ^ 2)).add
    ((by ext i j; simp [Matrix.vecMulVec_apply, mul_comm] :
      (Matrix.vecMulVec w₀.ofLp w₀.ofLp).IsSymm).smul (2 * α))).neg
  have hdt := doubling_taylor_est (α := α) (β := β) hα hγ xk yk
    (htk_lt.trans hT₁_T) (hsk_lt.trans hT₁_T)
  dsimp only at hdt
  obtain ⟨X, Y, hX_cl, hY_cl, hmat_lo, _⟩ :=
    TauCeti.PDE.parabolic_min_principle_two_var (φ := φ) (H := H)
      (p_x := p_x) (p_y := p_y) (a_t := a_t) (a_s := a_s)
      hxk_K hyk_K ⟨htk_pos, htk_lt.le⟩ ⟨hsk_pos, hsk_lt.le⟩
      (hv_lsc.mono fun _ hq ↦ ⟨trivial, hq.2.1.le⟩) (hu_usc.mono fun _ hq ↦ ⟨trivial, hq.2.1.le⟩)
      (fromBlocks_symm_anti_symm hB_symm)
      ⟨1, zero_lt_one, fun x hx y hy t ht s hs _ _ _ _ ↦ hmin_loc x hx y hy t ht s hs⟩
      hdt one_pos
  have hv_obs : v xk tk < ψPlus₂ xk := by
    have hu_le : u yk sk ≤ ψPlus₁ yk := by
      have h1 := ((isViscositySubsol_iff.mp hu_sub).2.1 yk sk hsk_pos).2
      rwa [hu_env yk sk hsk_pos.le] at h1
    linarith [hu_le, (hK_ord yk hyk_K).2.2, (abs_lt.mp hP_diff).1, hv_sub_u, hη₀]
  have hu_obs : ψMinus₁ yk < u yk sk := by
    have hv_ge : ψMinus₂ xk ≤ v xk tk := by
      have h1 := ((isViscositySupersol_iff.mp hv_sup).2.1 xk tk htk_pos).1
      rwa [hv_env xk tk htk_pos.le] at h1
    linarith [hv_ge, (hK_ord xk hxk_K).2.1, (abs_lt.mp hM_diff).1, hv_sub_u, hη₀]
  have hv_ineq := supersol_of_mem_parabolicSubjet1Closure_aux hLsc hv_sup hv_lsc hv_env hψP₂
    ⟨htk_pos, htk_lt.trans hT₁_T⟩ hv_obs
    (parabolicSubjet1Closure_to_univ hT₁_T hxk_ball htk_lt hX_cl)
  have hu_ineq := subsol_of_mem_parabolicSuperjet1Closure_aux hLsc hu_sub hu_usc hu_env hψM₁
    ⟨hsk_pos, hsk_lt.trans hT₁_T⟩ hu_obs
    (parabolicSuperjet1Closure_to_univ hT₁_T hyk_ball hsk_lt hY_cl)
  have hp_eq : -p_y = p_x := by simp [p_x, p_y]
  rw [hp_eq] at hu_ineq
  have hX_symm := TauCeti.PDE.isSymm_of_mem_parabolicSubjet1Closure hX_cl
  have hY_symm := TauCeti.PDE.isSymm_of_mem_parabolicSuperjet1Closure hY_cl
  have hmcf_diff : mcfOpUpper p_x X - mcfOpLower p_x Y ≤ 0 := by
    by_cases hw : w₀ = 0
    · have hp0 : p_x = 0 := by simp [p_x, hw]
      have hB0 : B = 0 := by simp [B, hw]
      have hH0 : H = 0 := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [H, hB0]
      rw [hp0]
      obtain ⟨hX0, hY0⟩ := zero_le_blocks_split hX_symm hY_symm
        (by simpa [H, hH0] using hmat_lo)
      linarith [hmcf_pos X hX0, hmcf_neg Y hY0]
    · have hnorm_pos : 0 < α * ‖w₀‖ ^ 2 :=
        mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hw))
      have hp_ne : p_x ≠ 0 := by
        dsimp only [p_x]
        exact smul_ne_zero (neg_ne_zero.mpr hnorm_pos.ne') hw
      rw [mcfOpUpper_of_ne_zero hp_ne X, mcfOpLower_of_ne_zero hp_ne Y]
      linarith [mcfOp_anti p_x (order_from_two_var_blocks hX_symm hY_symm hmat_lo)]
  have hdt_diff : a_t - (-a_s) ≤ -β := by
    have hg1 : 0 ≤ γ / (T - tk) ^ 2 := div_nonneg hγ (sq_nonneg _)
    have hg2 : 0 ≤ γ / (T - sk) ^ 2 := div_nonneg hγ (sq_nonneg _)
    dsimp only [a_t, a_s]; linarith [hg1, hg2]
  linarith [hv_ineq, hu_ineq, hmcf_diff, hdt_diff, hβ]

private lemma doubling_contradiction_from_params {d : ℕ} {ν T T₁ R a₁ a₂ η₀ β γ M_u m_v C_bd : ℝ}
    (hLsc : LowerSemicontinuous (Function.uncurry (mcfOpLower (d := d))))
    (hmcf_pos : ∀ X : Matrix (Fin d) (Fin d) ℝ, 0 ≤ X → mcfOpUpper 0 X ≤ 0)
    (hmcf_neg : ∀ Y : Matrix (Fin d) (Fin d) ℝ, Y ≤ 0 → 0 ≤ mcfOpLower 0 Y)
    {ψMinus₁ ψPlus₁ u0₁ ψMinus₂ ψPlus₂ u0₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM₁ : Continuous ψMinus₁) (hψP₂ : Continuous ψPlus₂)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hu_sub : IsViscositySubsol ν ψMinus₁ ψPlus₁ u0₁ 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus₂ ψPlus₂ u0₂ 0 v)
    (hR : 0 < R) (ha₁₂ : a₁ ≤ a₂)
    (hExt : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ a₁ ∧ a₂ ≤ v x t)
    (hK_ord : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      u0₁ x ≤ u0₂ x ∧ ψMinus₁ x ≤ ψMinus₂ x ∧ ψPlus₁ x ≤ ψPlus₂ x)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hx₀_K : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
    (ht₀ : 0 ≤ t₀) (ht₀_T₁ : t₀ < T₁) (hT₁_T : T₁ < T)
    (hη₀ : 0 < η₀) (hη₀_eq : η₀ = u x₀ t₀ - v x₀ t₀)
    (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : β * t₀ + 2 * γ / (T - t₀) ≤ η₀ / 4)
    (hqU_max' : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ M_u)
    (hqV_min' : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      ∀ t ∈ Set.Icc (0 : ℝ) T, m_v ≤ v x t)
    (hC_bd_ge : M_u - m_v ≤ C_bd)
    (hbar_T₁ : 1 ≤ m_v - M_u + γ / (T - T₁)) :
    False := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + 1)
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ :=
    fun k x y t s ↦ -(((k : ℝ) + 1) / 4) * ‖x - y‖ ^ 4 - (((k : ℝ) + 1) / 2) * (t - s) ^ 2 -
      (β / 2) * (t + s) - γ / (T - t) - γ / (T - s)
  have hmin_seq : ∀ k : ℕ, ∃ z ∈ (K ×ˢ K) ×ˢ (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁),
      ∀ w ∈ (K ×ˢ K) ×ˢ (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁),
      v z.1.1 z.2.1 - u z.1.2 z.2.2 - φ k z.1.1 z.1.2 z.2.1 z.2.2 ≤
        v w.1.1 w.2.1 - u w.1.2 w.2.2 - φ k w.1.1 w.1.2 w.2.1 w.2.2 :=
    fun k ↦ doubling_min_seq_exists hu_usc hv_lsc (by linarith [hR])
      (ht₀.trans ht₀_T₁.le) hT₁_T k
  obtain ⟨z, hzS, hz_min⟩ :
      ∃ z : ℕ → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ),
        (∀ k : ℕ, z k ∈ (K ×ˢ K) ×ˢ (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁)) ∧
        (∀ k : ℕ, ∀ w ∈ (K ×ˢ K) ×ˢ (Set.Icc 0 T₁ ×ˢ Set.Icc 0 T₁),
          v (z k).1.1 (z k).2.1 - u (z k).1.2 (z k).2.2 -
              φ k (z k).1.1 (z k).1.2 (z k).2.1 (z k).2.2 ≤
            v w.1.1 w.2.1 - u w.1.2 w.2.2 - φ k w.1.1 w.1.2 w.2.1 w.2.2) :=
    ⟨fun k ↦ (hmin_seq k).choose, fun k ↦ (hmin_seq k).choose_spec.1,
      fun k ↦ (hmin_seq k).choose_spec.2⟩
  have hz_le : ∀ k : ℕ, v (z k).1.1 (z k).2.1 - u (z k).1.2 (z k).2.2 -
      φ k (z k).1.1 (z k).1.2 (z k).2.1 (z k).2.2 ≤ -(3 * η₀ / 4) := fun k ↦ by
    have h1 := hz_min k ((x₀, x₀), (t₀, t₀)) ⟨⟨hx₀_K, hx₀_K⟩, ⟨⟨ht₀, ht₀_T₁.le⟩, ⟨ht₀, ht₀_T₁.le⟩⟩⟩
    have h0 : v x₀ t₀ - u x₀ t₀ - φ k x₀ x₀ t₀ t₀ = -η₀ + (β * t₀ + 2 * γ / (T - t₀)) := by
      simp only [φ, hη₀_eq, sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0), mul_zero,
        zero_pow (by norm_num : 2 ≠ 0)]; ring
    linarith [h1, h0, hβγ]
  have hnonneg_φ : ∀ k : ℕ,
      (((k : ℝ) + 1) / 4) * ‖(z k).1.1 - (z k).1.2‖ ^ 4 +
        (((k : ℝ) + 1) / 2) * ((z k).2.1 - (z k).2.2) ^ 2 ≤
        -φ k (z k).1.1 (z k).1.2 (z k).2.1 (z k).2.2 := fun k ↦ by
    have ht1 : 0 ≤ (β / 2) * ((z k).2.1 + (z k).2.2) :=
      mul_nonneg (by positivity) (add_nonneg (hzS k).2.1.1 (hzS k).2.2.1)
    have hg1 : 0 ≤ γ / (T - (z k).2.1) :=
      div_nonneg hγ.le (sub_pos.mpr ((hzS k).2.1.2.trans_lt hT₁_T)).le
    have hg2 : 0 ≤ γ / (T - (z k).2.2) :=
      div_nonneg hγ.le (sub_pos.mpr ((hzS k).2.2.2.trans_lt hT₁_T)).le
    dsimp only [φ]; linarith [ht1, hg1, hg2]
  have hv_sub_u : ∀ k : ℕ, v (z k).1.1 (z k).2.1 - u (z k).1.2 (z k).2.2 ≤ -(3 * η₀ / 4) :=
    fun k ↦ by
    have h2 : 0 ≤ -φ k (z k).1.1 (z k).1.2 (z k).2.1 (z k).2.2 :=
      (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) 4))
        (mul_nonneg (by positivity) (sq_nonneg _))).trans (hnonneg_φ k)
    linarith [hz_le k, h2]
  have hC_bd_k : ∀ k : ℕ,
      (((k : ℝ) + 1) / 4) * ‖(z k).1.1 - (z k).1.2‖ ^ 4 +
        (((k : ℝ) + 1) / 2) * ((z k).2.1 - (z k).2.2) ^ 2 ≤ C_bd := fun k ↦ by
    have hm : m_v ≤ v (z k).1.1 (z k).2.1 :=
      hqV_min' (z k).1.1 (hzS k).1.1 (z k).2.1 ⟨(hzS k).2.1.1, (hzS k).2.1.2.trans hT₁_T.le⟩
    have hM : u (z k).1.2 (z k).2.2 ≤ M_u :=
      hqU_max' (z k).1.2 (hzS k).1.2 (z k).2.2 ⟨(hzS k).2.2.1, (hzS k).2.2.2.trans hT₁_T.le⟩
    linarith [hm, hM, hnonneg_φ k, hz_le k, hC_bd_ge, hη₀]
  have hxy_lim : Tendsto (fun k : ℕ ↦ ‖(z k).1.1 - (z k).1.2‖) atTop (𝓝 0) :=
    tendsto_zero_of_pow_le (C := 4 * C_bd) (m := 4) (by norm_num) (fun _ ↦ norm_nonneg _)
      fun k ↦ by
        rw [le_div_iff₀ (by positivity)]
        have h4 : 0 ≤ (((k : ℝ) + 1) / 2) * ((z k).2.1 - (z k).2.2) ^ 2 := by positivity
        have hbd : (((k : ℝ) + 1) / 4) * ‖(z k).1.1 - (z k).1.2‖ ^ 4 ≤ C_bd := by
          linarith [hC_bd_k k, h4]
        calc ‖(z k).1.1 - (z k).1.2‖ ^ 4 * ((k : ℝ) + 1)
            = 4 * ((((k : ℝ) + 1) / 4) * ‖(z k).1.1 - (z k).1.2‖ ^ 4) := by ring
          _ ≤ 4 * C_bd := by linarith [hbd]
  have hts_lim : Tendsto (fun k : ℕ ↦ |(z k).2.1 - (z k).2.2|) atTop (𝓝 0) :=
    tendsto_zero_of_pow_le (C := 2 * C_bd) (m := 2) (by norm_num) (fun _ ↦ abs_nonneg _)
      fun k ↦ by
        rw [sq_abs, le_div_iff₀ (by positivity)]
        have h4 : 0 ≤ (((k : ℝ) + 1) / 4) * ‖(z k).1.1 - (z k).1.2‖ ^ 4 := by positivity
        have hbd : (((k : ℝ) + 1) / 2) * ((z k).2.1 - (z k).2.2) ^ 2 ≤ C_bd := by
          linarith [hC_bd_k k, h4]
        calc ((z k).2.1 - (z k).2.2) ^ 2 * ((k : ℝ) + 1)
            = 2 * ((((k : ℝ) + 1) / 2) * ((z k).2.1 - (z k).2.2) ^ 2) := by ring
          _ ≤ 2 * C_bd := by linarith [hbd]
  obtain ⟨k, hxk_ball, hyk_ball, htk_pos, hsk_pos, hM_diff, hP_diff⟩ :=
    doubling_cluster_step hψM₁ hψP₂ hu_usc hv_lsc hu_env hv_env hu_sub hv_sup hη₀ hT₁_T ha₁₂
      hExt hK_ord hzS hv_sub_u hxy_lim hts_lim
  have hm_k : m_v ≤ v (z k).1.1 (z k).2.1 :=
    hqV_min' (z k).1.1 (hzS k).1.1 (z k).2.1 ⟨(hzS k).2.1.1, (hzS k).2.1.2.trans hT₁_T.le⟩
  have hM_k : u (z k).1.2 (z k).2.2 ≤ M_u :=
    hqU_max' (z k).1.2 (hzS k).1.2 (z k).2.2 ⟨(hzS k).2.2.1, (hzS k).2.2.2.trans hT₁_T.le⟩
  have htk_lt : (z k).2.1 < T₁ := doubling_barrier_lt (hzS k).2.1.2 hm_k hM_k (hz_le k) hη₀ (by
    have ht1 : 0 ≤ (β / 2) * ((z k).2.1 + (z k).2.2) :=
      mul_nonneg (by positivity) (add_nonneg htk_pos.le hsk_pos.le)
    have hg2 : 0 ≤ γ / (T - (z k).2.2) :=
      div_nonneg hγ.le (sub_pos.mpr ((hzS k).2.2.2.trans_lt hT₁_T)).le
    have h4 : 0 ≤ (((k : ℝ) + 1) / 4) * ‖(z k).1.1 - (z k).1.2‖ ^ 4 +
        (((k : ℝ) + 1) / 2) * ((z k).2.1 - (z k).2.2) ^ 2 := by positivity
    dsimp only [φ]; linarith [hnonneg_φ k, ht1, hg2, h4]) hbar_T₁
  have hsk_lt : (z k).2.2 < T₁ := doubling_barrier_lt (hzS k).2.2.2 hm_k hM_k (hz_le k) hη₀ (by
    have ht1 : 0 ≤ (β / 2) * ((z k).2.1 + (z k).2.2) :=
      mul_nonneg (by positivity) (add_nonneg htk_pos.le hsk_pos.le)
    have hg1 : 0 ≤ γ / (T - (z k).2.1) :=
      div_nonneg hγ.le (sub_pos.mpr ((hzS k).2.1.2.trans_lt hT₁_T)).le
    have h4 : 0 ≤ (((k : ℝ) + 1) / 4) * ‖(z k).1.1 - (z k).1.2‖ ^ 4 +
        (((k : ℝ) + 1) / 2) * ((z k).2.1 - (z k).2.2) ^ 2 := by positivity
    dsimp only [φ]; linarith [hnonneg_φ k, ht1, hg1, h4]) hbar_T₁
  exact doubling_step_contradiction hLsc hmcf_pos hmcf_neg hψM₁ hψP₂ hu_usc hv_lsc hu_env hv_env
    hu_sub hv_sup hK_ord hT₁_T hβ hγ.le (by positivity : (0 : ℝ) < (k : ℝ) + 1) hη₀
    (hzS k).1.1 (hzS k).1.2 hxk_ball hyk_ball htk_pos hsk_pos htk_lt hsk_lt (hv_sub_u k)
    hM_diff hP_diff fun x hx y hy t ht s hs ↦
      by
        have hloc := hz_min k ((x, y), (t, s)) ⟨⟨hx, hy⟩, ⟨⟨ht.1.le, ht.2⟩, ⟨hs.1.le, hs.2⟩⟩⟩
        dsimp only [φ] at hloc
        exact hloc

private lemma compact_cylinder_bounds {d : ℕ} (R T : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ))) :
    ∃ M_u m_v : ℝ,
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
        ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ M_u) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
        ∀ t ∈ Set.Icc (0 : ℝ) T, m_v ≤ v x t) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) ×ˢ Set.Icc (0 : ℝ) T
  have hS_sub : S ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) := fun _ hq ↦ ⟨trivial, hq.2.1⟩
  have hS_comp : IsCompact S := (isCompact_closedBall 0 (R + 1)).prod isCompact_Icc
  obtain ⟨M_u, hM_u⟩ := (hu_usc.mono hS_sub).bddAbove_of_isCompact hS_comp
  obtain ⟨m_v, hm_v⟩ := (hv_lsc.mono hS_sub).bddBelow_of_isCompact hS_comp
  exact ⟨M_u, m_v, fun x hx t ht ↦ hM_u ⟨(x, t), ⟨hx, ht⟩, rfl⟩,
    fun x hx t ht ↦ hm_v ⟨(x, t), ⟨hx, ht⟩, rfl⟩⟩

private lemma exists_doubling_params {T t₀ η₀ M_u m_v : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀_T : t₀ < T) (hη₀ : 0 < η₀) :
    ∃ β γ C_bd T₁ : ℝ,
      0 < β ∧ 0 < γ ∧ t₀ < T₁ ∧ T₁ < T ∧
      β * t₀ + 2 * γ / (T - t₀) ≤ η₀ / 4 ∧
      M_u - m_v ≤ C_bd ∧ 1 ≤ m_v - M_u + γ / (T - T₁) := by
  have hT : 0 < T := ht₀.trans_lt ht₀_T
  refine ⟨η₀ / (8 * T), η₀ * (T - t₀) / 16, max (M_u - m_v) 0 + 1,
    T - min ((T - t₀) / 2) ((η₀ * (T - t₀) / 16) / ((max (M_u - m_v) 0 + 1) + 1)),
    by positivity, by have := sub_pos.mpr ht₀_T; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : min ((T - t₀) / 2) ((η₀ * (T - t₀) / 16) / ((max (M_u - m_v) 0 + 1) + 1)) ≤
        (T - t₀) / 2 := min_le_left _ _
    linarith [h1, sub_pos.mpr ht₀_T]
  · have hδ : 0 < min ((T - t₀) / 2) ((η₀ * (T - t₀) / 16) / ((max (M_u - m_v) 0 + 1) + 1)) :=
      lt_min (half_pos (sub_pos.mpr ht₀_T)) (div_pos (by have := sub_pos.mpr ht₀_T; positivity)
        (by positivity))
    linarith [hδ]
  · have h1 : (η₀ / (8 * T)) * t₀ ≤ η₀ / 8 := by
      calc (η₀ / (8 * T)) * t₀ = (η₀ / 8) * (t₀ / T) := by ring
        _ ≤ (η₀ / 8) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hT).mpr ht₀_T.le) (by positivity)
        _ = η₀ / 8 := mul_one _
    have h2 : 2 * (η₀ * (T - t₀) / 16) / (T - t₀) = η₀ / 8 := by
      field_simp [(sub_pos.mpr ht₀_T).ne']; ring
    linarith [h1, h2]
  · linarith [le_max_left (M_u - m_v) 0]
  · set γ := η₀ * (T - t₀) / 16
    set C_bd := max (M_u - m_v) 0 + 1
    set δ_T := min ((T - t₀) / 2) (γ / (C_bd + 1))
    have hδ_T : 0 < δ_T := lt_min (half_pos (sub_pos.mpr ht₀_T))
      (div_pos (by have := sub_pos.mpr ht₀_T; positivity) (by positivity))
    have h3 : C_bd + 1 ≤ γ / δ_T := (le_div_iff₀ hδ_T).mpr
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ γ (by positivity)))
    rw [show T - (T - δ_T) = δ_T by ring]
    linarith [h3, le_max_left (M_u - m_v) 0]

private lemma obstacle_comparison_on_horizon {d : ℕ} {ν T R a₁ a₂ : ℝ}
    (hLsc : LowerSemicontinuous (Function.uncurry (mcfOpLower (d := d))))
    (hmcf_pos : ∀ X : Matrix (Fin d) (Fin d) ℝ, 0 ≤ X → mcfOpUpper 0 X ≤ 0)
    (hmcf_neg : ∀ Y : Matrix (Fin d) (Fin d) ℝ, Y ≤ 0 → 0 ≤ mcfOpLower 0 Y)
    {ψMinus₁ ψPlus₁ u0₁ ψMinus₂ ψPlus₂ u0₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM₁ : Continuous ψMinus₁) (hψP₂ : Continuous ψPlus₂)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hu_sub : IsViscositySubsol ν ψMinus₁ ψPlus₁ u0₁ 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus₂ ψPlus₂ u0₂ 0 v)
    (hR : 0 < R) (ha₁₂ : a₁ ≤ a₂)
    (hExt : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ a₁ ∧ a₂ ≤ v x t)
    (hK_ord : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      u0₁ x ≤ u0₂ x ∧ ψMinus₁ x ≤ ψMinus₂ x ∧ ψPlus₁ x ≤ ψPlus₂ x) :
    ∀ x, ∀ t ∈ Set.Ico (0 : ℝ) T, u x t ≤ v x t := by
  intro x₀ t₀ ⟨ht₀, ht₀_T⟩
  by_contra! hgt
  have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    by_contra hx₀
    obtain ⟨hu_a, hv_a⟩ := hExt x₀ hx₀ t₀ ⟨ht₀, ht₀_T.le⟩
    linarith [hu_a, hv_a, ha₁₂, hgt]
  have hx₀_K : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hx₀_ball : ‖x₀‖ < R).le.trans
      (by linarith [hR])
  obtain ⟨M_u, m_v, hqU_max', hqV_min'⟩ := compact_cylinder_bounds R T hu_usc hv_lsc
  obtain ⟨β, γ, C_bd, T₁, hβ, hγ, ht₀_T₁, hT₁_T, hβγ, hC_bd_ge, hbar_T₁⟩ :=
    exists_doubling_params ht₀ ht₀_T (sub_pos.mpr hgt)
  exact doubling_contradiction_from_params hLsc hmcf_pos hmcf_neg hψM₁ hψP₂ hu_usc hv_lsc hu_env
    hv_env hu_sub hv_sup hR ha₁₂ hExt hK_ord hx₀_K ht₀ ht₀_T₁ hT₁_T (sub_pos.mpr hgt) rfl hβ hγ
    hβγ hqU_max' hqV_min' hC_bd_ge hbar_T₁

/-- Dimension-unrestricted finite-horizon comparison principle in `K_a`. -/
theorem obstacle_comparison_on_horizon_all {d : ℕ} {ν T R a₁ a₂ : ℝ}
    {ψMinus₁ ψPlus₁ u0₁ ψMinus₂ ψPlus₂ u0₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM₁ : Continuous ψMinus₁) (hψP₂ : Continuous ψPlus₂)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hu_sub : IsViscositySubsol ν ψMinus₁ ψPlus₁ u0₁ 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus₂ ψPlus₂ u0₂ 0 v)
    (hR : 0 < R) (ha₁₂ : a₁ ≤ a₂)
    (hExt : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ a₁ ∧ a₂ ≤ v x t)
    (hK_ord : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      u0₁ x ≤ u0₂ x ∧ ψMinus₁ x ≤ ψMinus₂ x ∧ ψPlus₁ x ≤ ψPlus₂ x) :
    ∀ x, ∀ t ∈ Set.Ico (0 : ℝ) T, u x t ≤ v x t := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact obstacle_comparison_on_horizon lowerSemicontinuous_mcfOpLower_d0
      (fun X _ ↦ by rw [mcfOpUpper_d0]) (fun Y _ ↦ by rw [mcfOpLower_d0])
      hψM₁ hψP₂ hu_usc hv_lsc hu_env hv_env hu_sub hv_sup hR ha₁₂ hExt hK_ord
  · exact obstacle_comparison_on_horizon (lowerSemicontinuous_mcfOpLower hd)
      (fun _ hX ↦ mcfOpUpper_zero_nonpos_of_nonneg_hd hd hX)
      (fun _ hY ↦ mcfOpLower_zero_nonneg_of_nonpos_hd hd hY)
      hψM₁ hψP₂ hu_usc hv_lsc hu_env hv_env hu_sub hv_sup hR ha₁₂ hExt hK_ord

/-- Comparison principle (`\cite{koike}`) for general ordered obstacles and plateau bounds
`a₁ ≤ a₂`. -/
theorem obstacle_comparison_Ka_general {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    {ψMinus₁ ψPlus₁ u0₁ ψMinus₂ ψPlus₂ u0₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM₁ : Continuous ψMinus₁) (hψP₂ : Continuous ψPlus₂)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hu_sub : IsViscositySubsol ν ψMinus₁ ψPlus₁ u0₁ 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus₂ ψPlus₂ u0₂ 0 v)
    (hKa : ∀ T > 0, ∃ R > 0, ∃ a₁ a₂ : ℝ, a₁ ≤ a₂ ∧
      (∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → ∀ t ∈ Set.Icc (0 : ℝ) T,
        u x t ≤ a₁ ∧ a₂ ≤ v x t) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
        u0₁ x ≤ u0₂ x ∧ ψMinus₁ x ≤ ψMinus₂ x ∧ ψPlus₁ x ≤ ψPlus₂ x)) :
    ∀ x, ∀ t ≥ 0, u x t ≤ v x t := fun x t ht ↦ by
  obtain ⟨R, hR, a₁, a₂, ha₁₂, hExt, hK⟩ := hKa (t + 1) (by positivity)
  exact obstacle_comparison_on_horizon (lowerSemicontinuous_mcfOpLower hd)
    (fun _ hX ↦ mcfOpUpper_zero_nonpos_of_nonneg_hd hd hX)
    (fun _ hY ↦ mcfOpLower_zero_nonneg_of_nonpos_hd hd hY)
    hψM₁ hψP₂ hu_usc hv_lsc hu_env hv_env hu_sub hv_sup hR ha₁₂ hExt hK x t ⟨ht, by linarith⟩

/-- Comparison principle (`\cite{koike}`) for equal obstacles and initial data (`u ≤ a ≤ v`
outside cylinders, covering both `InKa` and half-relaxed limits). -/
theorem obstacle_comparison_Ka {d : ℕ} (hd : 1 ≤ d) {ν a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM : Continuous ψMinus) (hψP : Continuous ψPlus)
    (hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hv_lsc : LowerSemicontinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_env : ∀ x, ∀ t ≥ 0, timeUscEnv u x t = u x t)
    (hv_env : ∀ x, ∀ t ≥ 0, timeLscEnv v x t = v x t)
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus ψPlus u0 0 v)
    (hKa : ∀ T > 0, ∃ R > 0, ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u x t ≤ a ∧ a ≤ v x t) :
    ∀ x, ∀ t ≥ 0, u x t ≤ v x t :=
  obstacle_comparison_Ka_general hd hψM hψP hu_usc hv_lsc hu_env hv_env hu_sub hv_sup
    fun T hT ↦ let ⟨R, hR, hExt⟩ := hKa T hT
      ⟨R, hR, a, a, le_rfl, hExt, fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩⟩

/-- Comparison principle for continuous sub- and supersolutions in `InKa a`. -/
theorem obstacle_comparison_of_inKa {d : ℕ} (hd : 1 ≤ d) {ν a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM : Continuous ψMinus) (hψP : Continuous ψPlus)
    (hu_Ka : InKa a u) (hv_Ka : InKa a v)
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u)
    (hv_sup : IsViscositySupersol ν ψMinus ψPlus u0 0 v) :
    ∀ x, ∀ t ≥ 0, u x t ≤ v x t := by
  have hu_c := (inKa_iff.mp hu_Ka).1
  have hv_c := (inKa_iff.mp hv_Ka).1
  exact obstacle_comparison_Ka hd hψM hψP hu_c.upperSemicontinuousOn hv_c.lowerSemicontinuousOn
    (fun _ _ ht ↦ timeUscEnv_eq_self_of_continuousOn hu_c ht)
    (fun _ _ ht ↦ timeLscEnv_eq_self_of_continuousOn hv_c ht)
    hu_sub hv_sup fun T hT ↦ by
      obtain ⟨R₁, hR₁, h1⟩ := (inKa_iff.mp hu_Ka).2 T hT
      obtain ⟨R₂, hR₂, h2⟩ := (inKa_iff.mp hv_Ka).2 T hT
      refine ⟨max R₁ R₂, lt_max_iff.mpr (Or.inl hR₁), fun x hx t ht ↦ ?_⟩
      exact ⟨(h1 x (fun h ↦ hx (Metric.ball_subset_ball (le_max_left _ _) h)) t ht).le,
        (h2 x (fun h ↦ hx (Metric.ball_subset_ball (le_max_right _ _) h)) t ht).ge⟩

end Papers.arxiv_2403_00358
