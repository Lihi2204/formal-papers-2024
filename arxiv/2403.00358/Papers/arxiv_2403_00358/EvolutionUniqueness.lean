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

public import Papers.arxiv_2403_00358.ComparisonPrinciple
public import Papers.arxiv_2403_00358.RescalingInvariance

/-!
# Monotonicity and Geometric Uniqueness of Evolutions

Monotonicity, open-in-closed inclusion, and geometric uniqueness (`def:evolution`, `\cite{Mercier}`)
for open and closed evolutions for Kuniyasu Misu, *"A game-theoretic approach to the asymptotic
behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `isOpenEvolution_mono`, `isClosedEvolution_mono`, `isOpenEvolution_subset_isClosedEvolution`,
  `isOpenEvolution_unique`, `isClosedEvolution_unique`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace

private lemma evolution_initial_eq {d : ℕ} {ν a : ℝ}
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hKa : InKa a u) (hsol : IsViscositySol ν ψMinus ψPlus u0 0 u)
    (x : EuclideanSpace ℝ (Fin d)) : u x 0 = u0 x := by
  have hu_c := (inKa_iff.mp hKa).1
  have h1 : timeUscEnv u x 0 ≤ u0 x :=
    (isViscositySubsol_iff.mp (isViscositySol_iff.mp hsol).1).2.2.1 x
  have h2 : u0 x ≤ timeLscEnv u x 0 :=
    (isViscositySupersol_iff.mp (isViscositySol_iff.mp hsol).2).2.2.1 x
  rw [timeUscEnv_eq_self_of_continuousOn hu_c le_rfl] at h1
  rw [timeLscEnv_eq_self_of_continuousOn hu_c le_rfl] at h2
  exact le_antisymm h1 h2

private lemma compact_pos_min_of_gt {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hsub : ∀ x, 0 < f₁ x → 0 < f₂ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ε ≤ f₁ x → δ ≤ f₂ x := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := K ∩ {x | ε ≤ f₁ x}
  rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
  · refine ⟨1, zero_lt_one, fun x hxK hxε ↦ ?_⟩
    have hxC : x ∈ C := ⟨hxK, hxε⟩; rw [hC_empty] at hxC; exact hxC.elim
  · obtain ⟨x_m, hx_mC, hmin⟩ :=
      (hK.inter_right (isClosed_le continuous_const hf₁)).exists_isMinOn hC_ne hf₂.continuousOn
    exact ⟨f₂ x_m, hsub x_m (lt_of_lt_of_le hε hx_mC.2), fun x hxK hxε ↦ hmin ⟨hxK, hxε⟩⟩

private lemma compact_neg_max_of_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hsub : ∀ x, 0 ≤ f₁ x → 0 ≤ f₂ x) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ K, f₂ x ≤ -η → f₁ x ≤ -δ := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := K ∩ {x | f₂ x ≤ -η}
  rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
  · refine ⟨1, zero_lt_one, fun x hxK hxη ↦ ?_⟩
    have hxC : x ∈ C := ⟨hxK, hxη⟩; rw [hC_empty] at hxC; exact hxC.elim
  · obtain ⟨x_M, hx_MC, hmax⟩ :=
      (hK.inter_right (isClosed_le hf₂ continuous_const)).exists_isMaxOn hC_ne hf₁.continuousOn
    have hxM_le : f₂ x_M ≤ -η := hx_MC.2
    have hlt : f₁ x_M < 0 := by by_contra! hge; linarith [hsub x_M hge]
    exact ⟨-f₁ x_M, neg_pos.mpr hlt, fun x hxK hxη ↦ by
      have hmx : f₁ x ≤ f₁ x_M := hmax ⟨hxK, hxη⟩
      linarith⟩

private lemma sigmoid_separation_contradiction {d : ℕ} {ν a₁ a₂ R t₀ : ℝ}
    {ψM₁ ψP₁ u0₁ ψM₂ ψP₂ u0₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψM₁ : Continuous ψM₁) (hψP₂ : Continuous ψP₂)
    (hKa₁ : InKa a₁ u₁) (hKa₂ : InKa a₂ u₂)
    (hsol₁ : IsViscositySol ν ψM₁ ψP₁ u0₁ 0 u₁)
    (hsol₂ : IsViscositySol ν ψM₂ ψP₂ u0₂ 0 u₂)
    (hR : 0 < R) (ht₀ : 0 ≤ t₀) (x₀ : EuclideanSpace ℝ (Fin d))
    (hExt₁ : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t ∈ Set.Icc (0 : ℝ) (t₀ + 1), u₁ x t = a₁)
    (hExt₂ : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t ∈ Set.Icc (0 : ℝ) (t₀ + 1), u₂ x t = a₂)
    {l₁ r₁ l₂ r₂ : ℝ} (hlr₁ : l₁ < r₁) (hlr₂ : l₂ < r₂)
    (ha₁_le : a₁ ≤ l₁) (hu₁_ge : r₁ ≤ u₁ x₀ t₀) (hu₂_le : u₂ x₀ t₀ ≤ l₂)
    (hK_u0 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      l₁ < u0₁ x → r₂ ≤ u0₂ x)
    (hK_M : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      l₁ < ψM₁ x → r₂ ≤ ψM₂ x)
    (hK_P : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      l₁ < ψP₁ x → r₂ ≤ ψP₂ x) :
    False := by
  set d₁ := r₁ - l₁; set m₁ := (l₁ + r₁) / 2
  set d₂ := r₂ - l₂; set m₂ := (l₂ + r₂) / 2
  have hd₁ : 0 < d₁ := sub_pos.mpr hlr₁
  have hd₂ : 0 < d₂ := sub_pos.mpr hlr₂
  let θ₁ := sigmoidRescale (-1) 3 (4 / d₁) m₁
  let θ₂ := sigmoidRescale 0 4 (4 / d₂) m₂
  have hθ₁_lt : ∀ r, r ≤ l₁ → θ₁ r < 0 := fun r hr ↦ by
    have h := sigmoidRescale_lt_quarter (L := -1) (U := 3) (A := 4 / d₁) (r₀ := m₁) (r := r)
      (by norm_num) (by
        rw [show -(4 / d₁) * (r - m₁) = (4 / d₁) * (m₁ - r) by ring]
        calc (4 / d₁) * (m₁ - r) ≥ (4 / d₁) * (m₁ - l₁) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 := by dsimp only [m₁, d₁]; field_simp [hd₁.ne']; ring)
    linarith
  have hθ₁_gt : ∀ r, r₁ ≤ r → 2 < θ₁ r := fun r hr ↦ by
    have h := sigmoidRescale_gt_three_quarters (L := -1) (U := 3) (A := 4 / d₁) (r₀ := m₁) (r := r)
      (by norm_num) (by
        rw [show -(4 / d₁) * (r - m₁) = -((4 / d₁) * (r - m₁)) by ring, neg_le_neg_iff]
        calc (4 / d₁) * (r - m₁) ≥ (4 / d₁) * (r₁ - m₁) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 := by dsimp only [m₁, d₁]; field_simp [hd₁.ne']; ring)
    linarith
  have hθ₂_lt : ∀ s, s ≤ l₂ → θ₂ s < 1 := fun s hs ↦ by
    have h := sigmoidRescale_lt_quarter (L := 0) (U := 4) (A := 4 / d₂) (r₀ := m₂) (r := s)
      (by norm_num) (by
        rw [show -(4 / d₂) * (s - m₂) = (4 / d₂) * (m₂ - s) by ring]
        calc (4 / d₂) * (m₂ - s) ≥ (4 / d₂) * (m₂ - l₂) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 := by dsimp only [m₂, d₂]; field_simp [hd₂.ne']; ring)
    linarith
  have hθ₂_gt : ∀ s, r₂ ≤ s → 3 < θ₂ s := fun s hs ↦ by
    have h := sigmoidRescale_gt_three_quarters (L := 0) (U := 4) (A := 4 / d₂) (r₀ := m₂) (r := s)
      (by norm_num) (by
        rw [show -(4 / d₂) * (s - m₂) = -((4 / d₂) * (s - m₂)) by ring, neg_le_neg_iff]
        calc (4 / d₂) * (s - m₂) ≥ (4 / d₂) * (r₂ - m₂) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 := by dsimp only [m₂, d₂]; field_simp [hd₂.ne']; ring)
    linarith
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
  have hpair_le : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ x ∈ K, l₁ < f₁ x → r₂ ≤ f₂ x) → ∀ x ∈ K, θ₁ (f₁ x) ≤ θ₂ (f₂ x) :=
    fun {f₁ f₂} hsub x hxK ↦ by
      rcases le_or_gt (f₁ x) l₁ with hle | hgt
      · exact ((hθ₁_lt _ hle).trans (sigmoidRescale_gt_left (by norm_num) _ _ _)).le
      · exact ((sigmoidRescale_lt_right (by norm_num) _ _ _).trans
          (hθ₂_gt _ (hsub x hxK hgt))).le
  have hKa₁_c := (inKa_iff.mp hKa₁).1
  have hKa₂_c := (inKa_iff.mp hKa₂).1
  have hθ₁_cd : ContDiff ℝ ⊤ θ₁ := contDiff_sigmoidRescale (-1) 3 (4 / d₁) m₁
  have hθ₁_pos : ∀ r, 0 < deriv θ₁ r :=
    fun r ↦ deriv_sigmoidRescale_pos (by norm_num) (by positivity) m₁ r
  have hθ₂_cd : ContDiff ℝ ⊤ θ₂ := contDiff_sigmoidRescale 0 4 (4 / d₂) m₂
  have hθ₂_pos : ∀ r, 0 < deriv θ₂ r :=
    fun r ↦ deriv_sigmoidRescale_pos (by norm_num) (by positivity) m₂ r
  have hsol₁' := theta_comp_invariance hθ₁_cd hθ₁_pos
    (continuousOn_isLocallyBoundedOn hKa₁_c) hsol₁
  have hsol₂' := theta_comp_invariance hθ₂_cd hθ₂_pos
    (continuousOn_isLocallyBoundedOn hKa₂_c) hsol₂
  have hc₁ : ContinuousOn (Function.uncurry (fun x t ↦ θ₁ (u₁ x t)))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    hθ₁_cd.continuous.comp_continuousOn hKa₁_c
  have hc₂ : ContinuousOn (Function.uncurry (fun x t ↦ θ₂ (u₂ x t)))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    hθ₂_cd.continuous.comp_continuousOn hKa₂_c
  have hcomp := obstacle_comparison_on_horizon_all
    (hθ₁_cd.continuous.comp hψM₁)
    (hθ₂_cd.continuous.comp hψP₂)
    hc₁.upperSemicontinuousOn hc₂.lowerSemicontinuousOn
    (fun _ _ ht ↦ timeUscEnv_eq_self_of_continuousOn hc₁ ht)
    (fun _ _ ht ↦ timeLscEnv_eq_self_of_continuousOn hc₂ ht)
    (isViscositySol_iff.mp hsol₁').1 (isViscositySol_iff.mp hsol₂').2 hR
    ((hθ₁_lt a₁ ha₁_le).trans
      (sigmoidRescale_gt_left (L := 0) (U := 4) (by norm_num) (4 / d₂) m₂ a₂)).le
    (fun x hx t ht ↦ by rw [hExt₁ x hx t ht, hExt₂ x hx t ht]; exact ⟨le_rfl, le_rfl⟩)
    (fun x hxK ↦ ⟨hpair_le hK_u0 x hxK, hpair_le hK_M x hxK, hpair_le hK_P x hxK⟩)
    x₀ t₀ ⟨ht₀, by linarith⟩
  linarith [hθ₁_gt _ hu₁_ge, hθ₂_lt _ hu₂_le]

/-- Monotonicity of open evolutions (`\cite{Mercier}`). -/
theorem isOpenEvolution_mono {d : ℕ} {ν : ℝ}
    {D0₁ D0₂ OM₁ OM₂ OP₁ OP₂ : Set (EuclideanSpace ℝ (Fin d))}
    {D₁ D₂ : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD₁ : IsOpenEvolution ν D0₁ OM₁ OP₁ D₁)
    (hD₂ : IsOpenEvolution ν D0₂ OM₂ OP₂ D₂)
    (h0 : D0₁ ⊆ D0₂) (hM : OM₁ ⊆ OM₂) (hP : OP₁ ⊆ OP₂) :
    ∀ t ≥ 0, D₁ t ⊆ D₂ t := by
  rcases isOpenEvolution_iff.mp hD₁ with
    ⟨hD1_0, a₁, ψM₁, ψP₁, u0₁, u₁, ⟨_, hLM₁⟩, ⟨_, hLP₁⟩, hu0₁, hP1, _,
      hKa₁, hsol₁, hOM₁, hOP₁, hD1_t⟩
  rcases isOpenEvolution_iff.mp hD₂ with
    ⟨hD2_0, a₂, ψM₂, ψP₂, u0₂, u₂, ⟨_, hLM₂⟩, ⟨_, hLP₂⟩, hu0₂, _, _, hKa₂, hsol₂, hOM₂, hOP₂, hD2_t⟩
  have hu0_sub : ∀ x, 0 < u0₁ x → 0 < u0₂ x := fun x hx ↦ by
    have h1 : x ∈ D₁ 0 := by
      rw [hD1_t 0 le_rfl]; change 0 < u₁ x 0; rw [evolution_initial_eq hKa₁ hsol₁ x]; exact hx
    have h2 : x ∈ D₂ 0 := hD2_0.symm ▸ h0 (hD1_0 ▸ h1)
    rw [hD2_t 0 le_rfl] at h2
    change 0 < u₂ x 0 at h2
    rwa [evolution_initial_eq hKa₂ hsol₂ x] at h2
  have hM_sub : ∀ x, 0 < ψM₁ x → 0 < ψM₂ x := fun x hx ↦ by
    have h1 : x ∈ OM₂ := hM (by rw [hOM₁]; exact hx); rwa [hOM₂] at h1
  have hP_sub : ∀ x, 0 < ψP₁ x → 0 < ψP₂ x := fun x hx ↦ by
    have h1 : x ∈ OP₂ := hP (by rw [hOP₁]; exact hx); rwa [hOP₂] at h1
  intro t₀ ht₀ x₀ hx₀
  rw [hD1_t t₀ ht₀] at hx₀; rw [hD2_t t₀ ht₀]; change 0 < u₁ x₀ t₀ at hx₀; change 0 < u₂ x₀ t₀
  by_contra! hle
  obtain ⟨R₁, hR₁, hKa1_ext⟩ := (inKa_iff.mp hKa₁).2 (t₀ + 1) (by positivity)
  obtain ⟨R₂, hR₂, hKa2_ext⟩ := (inKa_iff.mp hKa₂).2 (t₀ + 1) (by positivity)
  set R := max R₁ R₂
  obtain ⟨δ₁, hδ₁, hδ1_min⟩ :=
    compact_pos_min_of_gt (isCompact_closedBall 0 (R + 1)) hu0₁ hu0₂ hu0_sub (half_pos hx₀)
  obtain ⟨δ₂, hδ₂, hδ2_min⟩ := compact_pos_min_of_gt (isCompact_closedBall 0 (R + 1))
    hLM₁.continuous hLM₂.continuous hM_sub (half_pos hx₀)
  obtain ⟨δ₃, hδ₃, hδ3_min⟩ := compact_pos_min_of_gt (isCompact_closedBall 0 (R + 1))
    hLP₁.continuous hLP₂.continuous hP_sub (half_pos hx₀)
  exact sigmoid_separation_contradiction hLM₁.continuous hLP₂.continuous hKa₁ hKa₂ hsol₁ hsol₂
    (lt_max_iff.mpr (Or.inl hR₁)) ht₀ x₀
    (fun x hx t ht ↦ hKa1_ext x (fun h ↦ hx (Metric.ball_subset_ball (le_max_left _ _) h)) t ht)
    (fun x hx t ht ↦ hKa2_ext x (fun h ↦ hx (Metric.ball_subset_ball (le_max_right _ _) h)) t ht)
    (l₁ := u₁ x₀ t₀ / 2) (r₁ := u₁ x₀ t₀) (l₂ := 0) (r₂ := min δ₁ (min δ₂ δ₃))
    (half_lt_self hx₀) (lt_min hδ₁ (lt_min hδ₂ hδ₃))
    (by linarith [(initialPlateau_iff.mp hP1).1, hx₀]) le_rfl hle
    (fun x hxK hx ↦ (min_le_left _ _).trans (hδ1_min x hxK hx.le))
    (fun x hxK hx ↦ ((min_le_right _ _).trans (min_le_left _ _)).trans (hδ2_min x hxK hx.le))
    (fun x hxK hx ↦ ((min_le_right _ _).trans (min_le_right _ _)).trans (hδ3_min x hxK hx.le))

/-- Monotonicity of closed evolutions (`\cite{Mercier}`). -/
theorem isClosedEvolution_mono {d : ℕ} {ν : ℝ}
    {E0₁ E0₂ CM₁ CM₂ CP₁ CP₂ : Set (EuclideanSpace ℝ (Fin d))}
    {E₁ E₂ : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : IsClosedEvolution ν E0₁ CM₁ CP₁ E₁)
    (hE₂ : IsClosedEvolution ν E0₂ CM₂ CP₂ E₂)
    (h0 : E0₁ ⊆ E0₂) (hM : CM₁ ⊆ CM₂) (hP : CP₁ ⊆ CP₂) :
    ∀ t ≥ 0, E₁ t ⊆ E₂ t := by
  rcases isClosedEvolution_iff.mp hE₁ with
    ⟨hE1_0, a₁, ψM₁, ψP₁, u0₁, u₁, ⟨_, hLM₁⟩, ⟨_, hLP₁⟩, hu0₁, hP1, _,
      hKa₁, hsol₁, hCM₁, hCP₁, hE1_t⟩
  rcases isClosedEvolution_iff.mp hE₂ with
    ⟨hE2_0, a₂, ψM₂, ψP₂, u0₂, u₂, ⟨_, hLM₂⟩, ⟨_, hLP₂⟩, hu0₂, _, _, hKa₂, hsol₂, hCM₂, hCP₂, hE2_t⟩
  have hu0_sub : ∀ x, 0 ≤ u0₁ x → 0 ≤ u0₂ x := fun x hx ↦ by
    have h1 : x ∈ E₁ 0 := by
      rw [hE1_t 0 le_rfl]; change 0 ≤ u₁ x 0; rw [evolution_initial_eq hKa₁ hsol₁ x]; exact hx
    have h2 : x ∈ E₂ 0 := hE2_0.symm ▸ h0 (hE1_0 ▸ h1)
    rw [hE2_t 0 le_rfl] at h2
    change 0 ≤ u₂ x 0 at h2
    rwa [evolution_initial_eq hKa₂ hsol₂ x] at h2
  have hM_sub : ∀ x, 0 ≤ ψM₁ x → 0 ≤ ψM₂ x := fun x hx ↦ by
    have h1 : x ∈ CM₂ := hM (by rw [hCM₁]; exact hx); rwa [hCM₂] at h1
  have hP_sub : ∀ x, 0 ≤ ψP₁ x → 0 ≤ ψP₂ x := fun x hx ↦ by
    have h1 : x ∈ CP₂ := hP (by rw [hCP₁]; exact hx); rwa [hCP₂] at h1
  intro t₀ ht₀ x₀ hx₀
  rw [hE1_t t₀ ht₀] at hx₀; rw [hE2_t t₀ ht₀]; change 0 ≤ u₁ x₀ t₀ at hx₀; change 0 ≤ u₂ x₀ t₀
  by_contra! hlt
  set η : ℝ := -u₂ x₀ t₀
  have hη : 0 < η := neg_pos.mpr hlt
  obtain ⟨R₁, hR₁, hKa1_ext⟩ := (inKa_iff.mp hKa₁).2 (t₀ + 1) (by positivity)
  obtain ⟨R₂, hR₂, hKa2_ext⟩ := (inKa_iff.mp hKa₂).2 (t₀ + 1) (by positivity)
  set R := max R₁ R₂
  obtain ⟨δ₁, hδ₁, hδ1_max⟩ :=
    compact_neg_max_of_le (isCompact_closedBall 0 (R + 1)) hu0₁ hu0₂ hu0_sub (half_pos hη)
  obtain ⟨δ₂, hδ₂, hδ2_max⟩ := compact_neg_max_of_le (isCompact_closedBall 0 (R + 1))
    hLM₁.continuous hLM₂.continuous hM_sub (half_pos hη)
  obtain ⟨δ₃, hδ₃, hδ3_max⟩ := compact_neg_max_of_le (isCompact_closedBall 0 (R + 1))
    hLP₁.continuous hLP₂.continuous hP_sub (half_pos hη)
  set δ := min (-a₁) (min δ₁ (min δ₂ δ₃))
  have hδ : 0 < δ :=
    lt_min (neg_pos.mpr (initialPlateau_iff.mp hP1).1) (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  exact sigmoid_separation_contradiction hLM₁.continuous hLP₂.continuous hKa₁ hKa₂ hsol₁ hsol₂
    (lt_max_iff.mpr (Or.inl hR₁)) ht₀ x₀
    (fun x hx t ht ↦ hKa1_ext x (fun h ↦ hx (Metric.ball_subset_ball (le_max_left _ _) h)) t ht)
    (fun x hx t ht ↦ hKa2_ext x (fun h ↦ hx (Metric.ball_subset_ball (le_max_right _ _) h)) t ht)
    (l₁ := -δ) (r₁ := 0) (l₂ := -η) (r₂ := -(η / 2))
    (neg_lt_zero.mpr hδ) (by linarith [hη])
    (by linarith [min_le_left (-a₁) (min δ₁ (min δ₂ δ₃))]) hx₀ (by dsimp only [η]; linarith)
    (fun x hxK hx ↦ by
      by_contra! hnot
      have h1 := hδ1_max x hxK hnot.le
      linarith [min_le_right (-a₁) (min δ₁ (min δ₂ δ₃)), min_le_left δ₁ (min δ₂ δ₃)])
    (fun x hxK hx ↦ by
      by_contra! hnot
      have h1 := hδ2_max x hxK hnot.le
      linarith [min_le_right (-a₁) (min δ₁ (min δ₂ δ₃)),
        (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃)])
    (fun x hxK hx ↦ by
      by_contra! hnot
      have h1 := hδ3_max x hxK hnot.le
      linarith [min_le_right (-a₁) (min δ₁ (min δ₂ δ₃)),
        (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)])

/-- Every open evolution is contained in any closed evolution with larger initial set and
obstacles (`\cite{Mercier}`). -/
theorem isOpenEvolution_subset_isClosedEvolution {d : ℕ} {ν : ℝ}
    {D0 E0 OM CM OP CP : Set (EuclideanSpace ℝ (Fin d))}
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpenEvolution ν D0 OM OP D)
    (hE : IsClosedEvolution ν E0 CM CP E)
    (h0 : D0 ⊆ E0) (hM : OM ⊆ CM) (hP : OP ⊆ CP) :
    ∀ t ≥ 0, D t ⊆ E t := by
  rcases isOpenEvolution_iff.mp hD with
    ⟨hD_0, a₁, ψM₁, ψP₁, u0₁, u₁, ⟨_, hLM₁⟩, _, _, hP1, _, hKa₁, hsol₁, hOM, hOP, hD_t⟩
  rcases isClosedEvolution_iff.mp hE with
    ⟨hE_0, a₂, ψM₂, ψP₂, u0₂, u₂, _, ⟨_, hLP₂⟩, _, _, _, hKa₂, hsol₂, hCM, hCP, hE_t⟩
  have hu0_sub : ∀ x, 0 < u0₁ x → 0 ≤ u0₂ x := fun x hx ↦ by
    have h1 : x ∈ D 0 := by
      rw [hD_t 0 le_rfl]; change 0 < u₁ x 0; rw [evolution_initial_eq hKa₁ hsol₁ x]; exact hx
    have h2 : x ∈ E 0 := hE_0.symm ▸ h0 (hD_0 ▸ h1)
    rw [hE_t 0 le_rfl] at h2
    change 0 ≤ u₂ x 0 at h2
    rwa [evolution_initial_eq hKa₂ hsol₂ x] at h2
  have hM_sub : ∀ x, 0 < ψM₁ x → 0 ≤ ψM₂ x := fun x hx ↦ by
    have h1 : x ∈ CM := hM (by rw [hOM]; exact hx); rwa [hCM] at h1
  have hP_sub : ∀ x, 0 < ψP₁ x → 0 ≤ ψP₂ x := fun x hx ↦ by
    have h1 : x ∈ CP := hP (by rw [hOP]; exact hx); rwa [hCP] at h1
  intro t₀ ht₀ x₀ hx₀
  rw [hD_t t₀ ht₀] at hx₀; rw [hE_t t₀ ht₀]; change 0 < u₁ x₀ t₀ at hx₀; change 0 ≤ u₂ x₀ t₀
  by_contra! hlt
  obtain ⟨R₁, hR₁, hKa1_ext⟩ := (inKa_iff.mp hKa₁).2 (t₀ + 1) (by positivity)
  obtain ⟨R₂, hR₂, hKa2_ext⟩ := (inKa_iff.mp hKa₂).2 (t₀ + 1) (by positivity)
  exact sigmoid_separation_contradiction hLM₁.continuous hLP₂.continuous hKa₁ hKa₂ hsol₁ hsol₂
    (lt_max_iff.mpr (Or.inl hR₁)) ht₀ x₀
    (fun x hx t ht ↦ hKa1_ext x (fun h ↦ hx (Metric.ball_subset_ball (le_max_left _ _) h)) t ht)
    (fun x hx t ht ↦ hKa2_ext x (fun h ↦ hx (Metric.ball_subset_ball (le_max_right _ _) h)) t ht)
    (l₁ := 0) (r₁ := u₁ x₀ t₀) (l₂ := u₂ x₀ t₀) (r₂ := 0)
    hx₀ hlt (initialPlateau_iff.mp hP1).1.le le_rfl le_rfl
    (fun x _ hx ↦ hu0_sub x hx) (fun x _ hx ↦ hM_sub x hx) (fun x _ hx ↦ hP_sub x hx)

/-- Uniqueness of open evolutions (`def:evolution`, `\cite{Mercier}`). -/
theorem isOpenEvolution_unique {d : ℕ} {ν : ℝ}
    {D0 OMinus OPlus : Set (EuclideanSpace ℝ (Fin d))}
    {D₁ D₂ : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD₁ : IsOpenEvolution ν D0 OMinus OPlus D₁)
    (hD₂ : IsOpenEvolution ν D0 OMinus OPlus D₂) :
    ∀ t ≥ 0, D₁ t = D₂ t := fun t ht ↦
  Set.Subset.antisymm
    (isOpenEvolution_mono hD₁ hD₂ Subset.rfl Subset.rfl Subset.rfl t ht)
    (isOpenEvolution_mono hD₂ hD₁ Subset.rfl Subset.rfl Subset.rfl t ht)

/-- Uniqueness of closed evolutions (`def:evolution`, `\cite{Mercier}`). -/
theorem isClosedEvolution_unique {d : ℕ} {ν : ℝ}
    {E0 CMinus CPlus : Set (EuclideanSpace ℝ (Fin d))}
    {E₁ E₂ : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : IsClosedEvolution ν E0 CMinus CPlus E₁)
    (hE₂ : IsClosedEvolution ν E0 CMinus CPlus E₂) :
    ∀ t ≥ 0, E₁ t = E₂ t := fun t ht ↦
  Set.Subset.antisymm
    (isClosedEvolution_mono hE₁ hE₂ Subset.rfl Subset.rfl Subset.rfl t ht)
    (isClosedEvolution_mono hE₂ hE₁ Subset.rfl Subset.rfl Subset.rfl t ht)

end Papers.arxiv_2403_00358
