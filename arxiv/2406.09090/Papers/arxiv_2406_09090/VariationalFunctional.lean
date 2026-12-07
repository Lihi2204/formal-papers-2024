module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09090.AdmissibleAction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Boundary Functional, $C^1$ Potential Functional, and Szulkin Energy

Boundary functional $J$ with effective domain formula, $C^1$ potential functional $\mathcal{F}$,
and the Szulkin energy functional $\mathcal{E} = \Psi + J + \mathcal{F}$ with critical points
and Palais–Smale sequences for Petru Jebelean, *Potential systems with singular $\phi$-Laplacian*,
`arXiv:2406.09090v2` (`main.tex`, Section 3). All declarations are
proved under standard Lean axioms.

## Source correspondence

- Boundary functional $J$ and domain identity `\label{dompj}` (`main.tex` lines 506–515):
  `jFunctional`, `isProper_jFunctional`, `convex_epigraph_jFunctional`,
  `lowerSemicontinuous_jFunctional`, `jFunctional_nonneg`, `domain_psi_add_j_eq`,
  `domain_psi_add_j_eq_inter_closedStrip`, `psiFunctional_add_jFunctional_bddBelow`.
- Potential functional $\mathcal{F}$, energy $\mathcal{E}$ `\label{energy}`, critical points
  `\label{critpointdef}`, and (PS)-sequences `\label{PSseq}` (`main.tex` lines 566–589):
  `potentialFunctional`, `potentialFunctionalGradPairing`, `hasFDerivAt_potentialFunctional`,
  `contDiff_one_potentialFunctional`, `energyFunctional`, `IsEnergyCriticalPoint`,
  `IsEnergyPSSeq`, `IsEnergyPSCondition`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 3. Boundary Functional $J$ and Domain Identity -/

/-- Boundary functional $J(v) = j(v(0), v(T))$ on $C([0, T]; \mathbb{R}^N)$ (`main.tex`
line 506). -/
def jFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (j : EndpointSpace N → EReal)
    (v : PathSpace T N) : EReal := j (endpointTrace hT v)

theorem jFunctional_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (j : EndpointSpace N → EReal)
    (v : PathSpace T N) : jFunctional hT j v = j (endpointTrace hT v) := by unfold jFunctional; rfl

@[simp, grind =] theorem jFunctional_apply {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (j : EndpointSpace N → EReal) (v : PathSpace T N) :
    jFunctional hT j v = j (endpointTrace hT v) := by unfold jFunctional; rfl

theorem jFunctional_zero {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {j : EndpointSpace N → EReal}
    (hj0 : j 0 = 0) : jFunctional hT j 0 = 0 := by
  rw [jFunctional_apply, endpointTrace_zero]; exact hj0

theorem isProper_jFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) : TauCeti.IsProper (jFunctional hT j) :=
  TauCeti.isProper_iff.mpr ⟨fun v ↦ (TauCeti.isProper_iff.mp hj.1).1 (endpointTrace hT v),
    0, by rw [jFunctional_zero hT hj.2.2.2.1]; exact EReal.zero_ne_top⟩

theorem convex_epigraph_jFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) :
    Convex ℝ {p : PathSpace T N × ℝ | jFunctional hT j p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ; have hconv := hj.2.1 (x := (endpointTrace hT p₁.1, p₁.2))
    (y := (endpointTrace hT p₂.1, p₂.2)) hp₁ hp₂ hα hβ hαβ
  have hlin : endpointTrace hT (α • p₁.1 + β • p₂.1) =
      α • endpointTrace hT p₁.1 + β • endpointTrace hT p₂.1 := by
    rw [endpointTrace_add, endpointTrace_smul, endpointTrace_smul]
  change j (endpointTrace hT (α • p₁.1 + β • p₂.1)) ≤ ((α * p₁.2 + β * p₂.2 : ℝ) : EReal)
  rw [hlin]; exact hconv

theorem lowerSemicontinuous_jFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    LowerSemicontinuous (jFunctional hT j) := hj.2.2.1.comp (continuous_endpointTrace hT)

theorem jFunctional_nonneg {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (v : PathSpace T N) : 0 ≤ jFunctional hT j v :=
  hj.nonneg (endpointTrace hT v)

/-- Effective domain identity $D(\Psi + J) = \{v \in \mathcal{K} : (v(0), v(T)) \in D(j)\}$
(`\label{dompj}`, first equality). -/
theorem domain_psi_add_j_eq {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (Φ : VecN N → ℝ)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤} =
      {v ∈ admissibleSet T a | endpointTrace hT v ∈ {z : EndpointSpace N | j z ≠ ⊤}} := by
  ext v; simp only [Set.mem_ofPred_eq, jFunctional_apply]
  by_cases hv : v ∈ admissibleSet T a
  · rw [psiFunctional_of_mem hv]; cases hjv : j (endpointTrace hT v) <;> simp [hv]
  · rw [psiFunctional_of_not_mem hv,
      EReal.top_add_of_ne_bot ((TauCeti.isProper_iff.mp hj.1).1 _)]; simp [hv]

/-- Effective domain identity $D(\Psi + J) = \{v \in \mathcal{K} : (v(0), v(T)) \in D(j) \cap
\overline{D}_{Ta}\}$ (`\label{dompj}`, second equality). -/
theorem domain_psi_add_j_eq_inter_closedStrip {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (Φ : VecN N → ℝ)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤} =
      {v ∈ admissibleSet T a |
        endpointTrace hT v ∈ {z : EndpointSpace N | j z ≠ ⊤} ∩ closedStrip N (T * a)} := by
  rw [domain_psi_add_j_eq hT Φ hj]; ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hv, hjv⟩ ↦ ⟨hv, hjv, endpointTrace_mem_closedStrip_of_mem_admissibleSet hT hv⟩,
    fun ⟨hv, hjv, _⟩ ↦ ⟨hv, hjv⟩⟩

theorem psiFunctional_add_jFunctional_bddBelow {N : ℕ} {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    {Φ : VecN N → ℝ} (hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 a))
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    BddBelow (Set.range fun v : PathSpace T N ↦ psiFunctional T a Φ v + jFunctional hT j v) := by
  obtain ⟨b, hb⟩ := psiFunctional_bddBelow hT ha hΦ_cont; refine ⟨b, ?_⟩; rintro _ ⟨v, rfl⟩
  exact (hb ⟨v, rfl⟩).trans (le_add_of_nonneg_right (jFunctional_nonneg hT hj v))

/-! ### 4. Potential Functional $\mathcal{F}$, Energy $\mathcal{E}$, and Critical Points -/

/-- Potential functional $\mathcal{F}(v) = -\int_0^T F(t, v(t))\,dt$ (`main.tex` line 567). -/
noncomputable def potentialFunctional {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ)
    (v : PathSpace T N) : ℝ := -∫ t in (0 : ℝ)..T, F t (extIcc T v t)

theorem potentialFunctional_def {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ) (v : PathSpace T N) :
    potentialFunctional T F v = -∫ t in (0 : ℝ)..T, F t (extIcc T v t) := by
  unfold potentialFunctional; rfl

@[simp, grind =] theorem potentialFunctional_apply {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ)
    (v : PathSpace T N) : potentialFunctional T F v = -∫ t in (0 : ℝ)..T, F t (extIcc T v t) :=
  potentialFunctional_def T F v

theorem potentialFunctional_zero {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {F : ℝ → VecN N → ℝ}
    (hF0 : ∀ t ∈ Set.Icc 0 T, F t 0 = 0) : potentialFunctional T F 0 = 0 := by
  rw [potentialFunctional_def]
  have heq : Set.EqOn (fun t ↦ F t (extIcc T (0 : PathSpace T N) t)) 0 (Set.uIcc 0 T) :=
    fun t ht ↦ by rw [Set.uIcc_of_le hT] at ht; simp [hF0 t ht]
  rw [intervalIntegral.integral_congr heq]; simp

/-- Derivative pairing $\langle \mathcal{F}'(u), w \rangle = -\int_0^T \langle \nabla_u F(t, u(t)),
w(t) \rangle\,dt$ (`main.tex` line 569). -/
noncomputable def potentialFunctionalGradPairing {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ)
    (u w : PathSpace T N) : ℝ :=
  -∫ t in (0 : ℝ)..T, ⟪gradient (F t) (extIcc T u t), extIcc T w t⟫_ℝ

theorem potentialFunctionalGradPairing_def {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ)
    (u w : PathSpace T N) : potentialFunctionalGradPairing T F u w =
      -∫ t in (0 : ℝ)..T, ⟪gradient (F t) (extIcc T u t), extIcc T w t⟫_ℝ := by
  unfold potentialFunctionalGradPairing; rfl

@[simp, grind =] theorem potentialFunctionalGradPairing_apply {N : ℕ} (T : ℝ)
    (F : ℝ → VecN N → ℝ) (u w : PathSpace T N) : potentialFunctionalGradPairing T F u w =
      -∫ t in (0 : ℝ)..T, ⟪gradient (F t) (extIcc T u t), extIcc T w t⟫_ℝ :=
  potentialFunctionalGradPairing_def T F u w
private lemma intervalIntegrable_inner_continuousOn {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → VecN N} (hf : IntervalIntegrable f volume 0 T)
    {g : ℝ → VecN N} (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ⟪g t, f t⟫_ℝ) volume 0 T := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hf ⊢
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪g t, f t⟫_ℝ) (volume.restrict (Set.Ioc 0 T)) :=
    continuous_inner.comp_aestronglyMeasurable₂
      ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) hf.aestronglyMeasurable
  refine (hf.norm.const_mul (max M 0)).mono' hmeas
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((hM t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _)) (norm_nonneg _))

private lemma continuousOn_gradient_comp_path {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) (u : PathSpace T N) :
    ContinuousOn (fun t ↦ gradient (F t) (extIcc T u t)) (Set.Icc 0 T) :=
  hF.2.2.1.comp (continuousOn_id.prodMk (continuous_extIcc hT u).continuousOn)
    fun _ ht ↦ ⟨ht, trivial⟩
private lemma norm_integral_inner_extIcc_le {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {g : ℝ → VecN N}
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ t ∈ Set.Icc 0 T, ‖g t‖ ≤ B) (w : PathSpace T N) :
    ‖∫ t in (0 : ℝ)..T, ⟪g t, extIcc T w t⟫_ℝ‖ ≤ B * ‖w‖ * T := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := B * ‖w‖)
    (a := 0) (b := T) (Filter.Eventually.of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hT] at ht; rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hg t ⟨ht.1.le, ht.2⟩) (norm_extIcc_le_norm hT w t) (norm_nonneg _) hB))
  rwa [sub_zero, abs_of_nonneg hT] at hb

/-- Bounded linear operator $\mathcal{F}'(u) \in C([0, T]; \mathbb{R}^N)^*$ under $(H_F)$. -/
noncomputable def potentialFunctionalFDeriv {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) (u : PathSpace T N) :
    PathSpace T N →L[ℝ] ℝ :=
  have hg := continuousOn_gradient_comp_path hT hF u
  have hM := isCompact_Icc.exists_bound_of_continuousOn hg
  LinearMap.mkContinuous
    { toFun := fun w ↦ potentialFunctionalGradPairing T F u w
      map_add' := fun w₁ w₂ ↦ by
        simp only [potentialFunctionalGradPairing_apply]
        rw [← neg_add, ← intervalIntegral.integral_add (intervalIntegrable_inner_continuousOn hT
            ((continuous_extIcc hT w₁).intervalIntegrable 0 T) hg)
          (intervalIntegrable_inner_continuousOn hT
            ((continuous_extIcc hT w₂).intervalIntegrable 0 T) hg)]
        congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [extIcc_add, inner_add_right]
      map_smul' := fun c w ↦ by
        simp only [potentialFunctionalGradPairing_apply, RingHom.id_apply, smul_eq_mul]
        have heq : Set.EqOn (fun t ↦ ⟪gradient (F t) (extIcc T u t), extIcc T (c • w) t⟫_ℝ)
            (fun t ↦ c • ⟪gradient (F t) (extIcc T u t), extIcc T w t⟫_ℝ) (Set.uIcc 0 T) :=
          fun t _ ↦ by dsimp only; rw [extIcc_smul, real_inner_smul_right, smul_eq_mul]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_smul, smul_eq_mul]
        ring }
    (max hM.choose 0 * T) fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, potentialFunctionalGradPairing_apply, norm_neg]
      have hb := norm_integral_inner_extIcc_le hT (le_max_right _ _)
        (fun t ht ↦ (hM.choose_spec t ht).trans (le_max_left _ _)) w
      linarith [show max hM.choose 0 * ‖w‖ * T = max hM.choose 0 * T * ‖w‖ by ring]

theorem potentialFunctionalFDeriv_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) (u w : PathSpace T N) :
    potentialFunctionalFDeriv hT hF u w = potentialFunctionalGradPairing T F u w := by
  unfold potentialFunctionalFDeriv; simp

@[simp, grind =] theorem potentialFunctionalFDeriv_apply {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) (u w : PathSpace T N) :
    potentialFunctionalFDeriv hT hF u w = potentialFunctionalGradPairing T F u w :=
  potentialFunctionalFDeriv_def hT hF u w
private lemma exists_uniform_gradient_ball {N : ℕ} {T : ℝ} (hT : 0 < T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) (u₀ : PathSpace T N)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Set.Icc 0 T, ∀ y z : VecN N,
      ‖y - extIcc T u₀ t‖ ≤ 1 → ‖z - extIcc T u₀ t‖ ≤ 1 → ‖y - z‖ < δ →
      ‖gradient (F t) y - gradient (F t) z‖ < ε := by
  let K : Set (ℝ × VecN N) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (‖u₀‖ + 1)
  have huc : UniformContinuousOn (fun p : ℝ × VecN N ↦ gradient (F p.1) p.2) K :=
    (isCompact_Icc.prod
      (isCompact_closedBall (0 : VecN N) (‖u₀‖ + 1))).uniformContinuousOn_of_continuous
      (hF.2.2.1.mono (Set.prod_mono_right fun _ _ ↦ trivial))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀_pos, min_le_left _ _, fun t ht y z hy hz hyz ↦ ?_⟩
  have hmem : ∀ x : VecN N, ‖x - extIcc T u₀ t‖ ≤ 1 → (t, x) ∈ K := fun x hx ↦ ⟨ht, by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_insert' x (extIcc T u₀ t)).trans
      (add_le_add (norm_extIcc_le_norm hT.le u₀ t) hx)⟩
  have hdist : dist (t, y) (t, z) < δ₀ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    exact hyz.trans_le (min_le_right _ _)
  simpa [dist_eq_norm] using hδ₀ (t, y) (hmem y hy) (t, z) (hmem z hz) hdist

/-- Fréchet differentiability of $\mathcal{F}$ on $C([0, T]; \mathbb{R}^N)$ under $(H_F)$
(`main.tex` lines 568–569). -/
theorem hasFDerivAt_potentialFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) (u : PathSpace T N) :
    HasFDerivAt (potentialFunctional T F) (potentialFunctionalFDeriv hT hF u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  rcases eq_or_lt_of_le hT with hT0 | hT_pos
  · subst hT0; filter_upwards [Metric.ball_mem_nhds (0 : PathSpace 0 N) zero_lt_one] with h _
    simpa [potentialFunctional_def, potentialFunctionalFDeriv_apply,
      potentialFunctionalGradPairing_def] using mul_nonneg hc.le (norm_nonneg h)
  · obtain ⟨δ, hδ_pos, hδ_le1, hδ⟩ := exists_uniform_gradient_ball hT_pos hF u (div_pos hc hT_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : PathSpace T N) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hcont_F : ∀ w : PathSpace T N, ContinuousOn (fun t ↦ F t (extIcc T w t)) (Set.Icc 0 T) :=
      fun w ↦ hF.1.comp (continuousOn_id.prodMk (continuous_extIcc hT w).continuousOn)
        fun _ ht ↦ ⟨ht, trivial⟩
    have hdiff_eq : potentialFunctional T F (u + h) - potentialFunctional T F u -
        potentialFunctionalFDeriv hT hF u h =
        -(∫ t in (0 : ℝ)..T, (F t (extIcc T (u + h) t) - F t (extIcc T u t) -
          ⟪gradient (F t) (extIcc T u t), extIcc T h t⟫_ℝ)) := by
      simp only [potentialFunctional_apply, potentialFunctionalFDeriv_apply,
        potentialFunctionalGradPairing_apply]
      calc (-∫ t in (0 : ℝ)..T, F t (extIcc T (u + h) t)) -
            (-∫ t in (0 : ℝ)..T, F t (extIcc T u t)) -
            (-∫ t in (0 : ℝ)..T, ⟪gradient (F t) (extIcc T u t), extIcc T h t⟫_ℝ)
          = -(((∫ t in (0 : ℝ)..T, F t (extIcc T (u + h) t)) -
              ∫ t in (0 : ℝ)..T, F t (extIcc T u t)) -
              ∫ t in (0 : ℝ)..T, ⟪gradient (F t) (extIcc T u t), extIcc T h t⟫_ℝ) := by ring
        _ = -(∫ t in (0 : ℝ)..T, (F t (extIcc T (u + h) t) - F t (extIcc T u t) -
              ⟪gradient (F t) (extIcc T u t), extIcc T h t⟫_ℝ)) := by
            rw [← intervalIntegral.integral_sub ((hcont_F (u + h)).intervalIntegrable_of_Icc hT)
              ((hcont_F u).intervalIntegrable_of_Icc hT),
              ← intervalIntegral.integral_sub
                (f := fun t ↦ F t (extIcc T (u + h) t) - F t (extIcc T u t))
                (((hcont_F (u + h)).sub (hcont_F u)).intervalIntegrable_of_Icc hT)
                (intervalIntegrable_inner_continuousOn hT
                  ((continuous_extIcc hT h).intervalIntegrable 0 T)
                  (continuousOn_gradient_comp_path hT hF u))]
    rw [hdiff_eq, norm_neg]; have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (C := (c / T) * ‖h‖) (a := 0) (b := T) (Filter.Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le hT] at ht; have ht_icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
        let y₀ := extIcc T u t; let v₀ := extIcc T h t
        let φ : ℝ → ℝ := fun s ↦ F t (y₀ + s • v₀) - s * ⟪gradient (F t) y₀, v₀⟫_ℝ
        have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt φ (⟪gradient (F t) (y₀ + s • v₀) - gradient (F t) y₀, v₀⟫_ℝ)
              (Set.Icc 0 1) s := fun s _ ↦ by
          have hgf : HasFDerivAt (F t)
              (InnerProductSpace.toDual ℝ (VecN N) (gradient (F t) (y₀ + s • v₀)))
              (y₀ + s • v₀) :=
            hasGradientAt_iff_hasFDerivAt.mp (hF.2.1 t ht_icc (y₀ + s • v₀)).hasGradientAt
          have hline : HasDerivAt (fun r : ℝ ↦ y₀ + r • v₀) v₀ s := by
            simpa using ((hasDerivAt_id s).smul_const v₀).const_add y₀
          have hd1 : HasDerivAt (fun r : ℝ ↦ F t (y₀ + r • v₀))
              ⟪gradient (F t) (y₀ + s • v₀), v₀⟫_ℝ s := by
            simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
              hgf.comp_hasDerivAt s hline
          have hd2 : HasDerivAt (fun r : ℝ ↦ r * ⟪gradient (F t) y₀, v₀⟫_ℝ)
              ⟪gradient (F t) y₀, v₀⟫_ℝ s := by
            simpa using (hasDerivAt_id s).mul_const ⟪gradient (F t) y₀, v₀⟫_ℝ
          refine ((hd1.sub hd2).hasDerivWithinAt).congr_deriv ?_; rw [inner_sub_left]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv (fun s hs ↦ by
            rw [Real.norm_eq_abs]; have hsn : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
            have hy_lt : ‖(y₀ + s • v₀) - y₀‖ < δ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              calc |s| * ‖v₀‖ ≤ 1 * ‖h‖ := mul_le_mul hsn (norm_extIcc_le_norm hT h t)
                    (norm_nonneg _) zero_le_one
                _ < δ := by linarith
            exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
              (hδ t ht_icc _ y₀ (hy_lt.le.trans hδ_le1)
                (by rw [sub_self, norm_zero]; exact zero_le_one) hy_lt).le
              (norm_extIcc_le_norm hT h t) (norm_nonneg _) (div_pos hc hT_pos).le))
          (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        have hφ10 : φ 1 - φ 0 = F t (extIcc T (u + h) t) - F t (extIcc T u t) -
              ⟪gradient (F t) (extIcc T u t), extIcc T h t⟫_ℝ := by
          dsimp [φ, y₀, v₀]; simp [extIcc_add]; ring
        rw [Real.norm_eq_abs, hφ10, sub_zero, norm_one, mul_one] at hmvt; rwa [Real.norm_eq_abs])
    rw [sub_zero, abs_of_pos hT_pos] at hb
    calc ‖∫ t in (0 : ℝ)..T, (F t (extIcc T (u + h) t) - F t (extIcc T u t) -
          ⟪gradient (F t) (extIcc T u t), extIcc T h t⟫_ℝ)‖ ≤ (c / T) * ‖h‖ * T := hb
      _ = c * ‖h‖ := by field_simp [hT_pos.ne']

/-- Continuous Fréchet differentiability $\mathcal{F} \in C^1(C([0, T]; \mathbb{R}^N); \mathbb{R})$
under $(H_F)$ (`main.tex` line 568). -/
theorem contDiff_one_potentialFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F) :
    ContDiff ℝ 1 (potentialFunctional T F) := by
  refine contDiff_one_iff_fderiv.mpr
    ⟨fun u ↦ (hasFDerivAt_potentialFunctional hT hF u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (potentialFunctional T F) = potentialFunctionalFDeriv hT hF from
    funext fun u ↦ (hasFDerivAt_potentialFunctional hT hF u).fderiv, Metric.continuous_iff]
  intro u₀ ε hε; rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨1, zero_lt_one, fun u _ ↦ ?_⟩; rw [dist_eq_norm]
    have h0 : ‖potentialFunctionalFDeriv hT hF u - potentialFunctionalFDeriv hT hF u₀‖ ≤ 0 :=
      ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w ↦ by simp [potentialFunctionalFDeriv_apply]
    linarith
  · obtain ⟨δ, hδ_pos, hδ_le1, hδ⟩ :=
      exists_uniform_gradient_ball hT_pos hF u₀ (div_pos hε (by positivity : 0 < 2 * T))
    refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩; rw [dist_eq_norm] at hu ⊢
    have hop : ‖potentialFunctionalFDeriv hT hF u - potentialFunctionalFDeriv hT hF u₀‖ ≤
        ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun w ↦ ?_
      simp only [sub_apply, potentialFunctionalFDeriv_apply, potentialFunctionalGradPairing_apply]
      have hsub : (-∫ t in (0 : ℝ)..T, ⟪gradient (F t) (extIcc T u t), extIcc T w t⟫_ℝ) -
          (-∫ t in (0 : ℝ)..T, ⟪gradient (F t) (extIcc T u₀ t), extIcc T w t⟫_ℝ) =
          -(∫ t in (0 : ℝ)..T,
            ⟪gradient (F t) (extIcc T u t) - gradient (F t) (extIcc T u₀ t), extIcc T w t⟫_ℝ) := by
        rw [sub_neg_eq_add, neg_add_eq_sub, ← intervalIntegral.integral_sub
          (intervalIntegrable_inner_continuousOn hT
            ((continuous_extIcc hT w).intervalIntegrable 0 T)
            (continuousOn_gradient_comp_path hT hF u₀))
          (intervalIntegrable_inner_continuousOn hT
            ((continuous_extIcc hT w).intervalIntegrable 0 T)
            (continuousOn_gradient_comp_path hT hF u)), ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [← inner_neg_left, neg_sub, inner_sub_left]
      rw [hsub, norm_neg]
      have hb := norm_integral_inner_extIcc_le hT (div_pos hε (by positivity : 0 < 2 * T)).le
        (fun t ht ↦ by
          have hy_lt : ‖extIcc T u t - extIcc T u₀ t‖ < δ := by
            rw [← extIcc_sub]; exact (norm_extIcc_le_norm hT (u - u₀) t).trans_lt hu
          exact (hδ t ht _ _ (hy_lt.le.trans hδ_le1)
            (by rw [sub_self, norm_zero]; exact zero_le_one) hy_lt).le) w
      calc ‖∫ t in (0 : ℝ)..T,
            ⟪gradient (F t) (extIcc T u t) - gradient (F t) (extIcc T u₀ t), extIcc T w t⟫_ℝ‖
          ≤ (ε / (2 * T)) * ‖w‖ * T := hb
        _ = ε / 2 * ‖w‖ := by field_simp [hT_pos.ne']
    linarith

theorem continuous_potentialFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) : Continuous (potentialFunctional T F) :=
  (contDiff_one_potentialFunctional hT hF).continuous

/-- Szulkin energy functional $\mathcal{E} = \Psi + J + \mathcal{F}$ (`\label{energy}`,
`main.tex` line 573). -/
noncomputable def energyFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (v : PathSpace T N) : EReal :=
  psiFunctional T a Φ v + jFunctional hT j v + (potentialFunctional T F v : EReal)

theorem energyFunctional_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (v : PathSpace T N) :
    energyFunctional hT a Φ j F v =
      psiFunctional T a Φ v + jFunctional hT j v + (potentialFunctional T F v : EReal) := by
  unfold energyFunctional; rfl

@[simp, grind =] theorem energyFunctional_apply {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ)
    (Φ : VecN N → ℝ) (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (v : PathSpace T N) :
    energyFunctional hT a Φ j F v =
      psiFunctional T a Φ v + jFunctional hT j v + (potentialFunctional T F v : EReal) :=
  energyFunctional_def hT a Φ j F v

theorem energyFunctional_ne_bot {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (F : ℝ → VecN N → ℝ)
    (v : PathSpace T N) : energyFunctional hT a Φ j F v ≠ ⊥ := by
  rw [energyFunctional_def]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
    ⟨psiFunctional_ne_bot T a Φ v, (TauCeti.isProper_iff.mp hj.1).1 (endpointTrace hT v)⟩,
    EReal.coe_ne_bot _⟩

theorem effectiveDomain_energyFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) :
    {v : PathSpace T N | energyFunctional hT a Φ j F v ≠ ⊤} =
      {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤} := by
  ext v; simp only [Set.mem_ofPred_eq, energyFunctional_apply]
  cases h : psiFunctional T a Φ v + jFunctional hT j v <;> simp

/-- Critical point of $\mathcal{E}$ in the sense of Szulkin (`\label{critpointdef}`, `main.tex`
lines 575–578). -/
def IsEnergyCriticalPoint {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (u : PathSpace T N) : Prop :=
  u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤} ∧
    ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤},
      psiFunctional T a Φ u + jFunctional hT j u ≤ psiFunctional T a Φ v + jFunctional hT j v +
          ((potentialFunctionalGradPairing T F u (v - u) : ℝ) : EReal)

theorem isEnergyCriticalPoint_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (u : PathSpace T N) :
    IsEnergyCriticalPoint hT a Φ j F u =
      (u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤} ∧
        ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤},
          psiFunctional T a Φ u + jFunctional hT j u ≤
            psiFunctional T a Φ v + jFunctional hT j v +
              ((potentialFunctionalGradPairing T F u (v - u) : ℝ) : EReal)) := by
  unfold IsEnergyCriticalPoint; rfl

@[simp, grind =] theorem isEnergyCriticalPoint_iff {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ)
    (Φ : VecN N → ℝ) (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (u : PathSpace T N) :
    IsEnergyCriticalPoint hT a Φ j F u ↔
      u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤} ∧
        ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤},
          psiFunctional T a Φ u + jFunctional hT j u ≤
            psiFunctional T a Φ v + jFunctional hT j v +
              ((potentialFunctionalGradPairing T F u (v - u) : ℝ) : EReal) :=
  (isEnergyCriticalPoint_def hT a Φ j F u).to_iff

/-- Palais–Smale sequence for $\mathcal{E}$ (`\label{PSseq}`, `main.tex` lines 579–588). -/
def IsEnergyPSSeq {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (u : ℕ → PathSpace T N) : Prop :=
  (∀ n, u n ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤}) ∧
    (∃ c : ℝ, Tendsto (fun n ↦ energyFunctional hT a Φ j F (u n)) atTop (𝓝 (c : EReal))) ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤},
        psiFunctional T a Φ (u n) + jFunctional hT j (u n) - ((ε n * ‖v - u n‖ : ℝ) : EReal) ≤
          psiFunctional T a Φ v + jFunctional hT j v +
            ((potentialFunctionalGradPairing T F (u n) (v - u n) : ℝ) : EReal)

theorem isEnergyPSSeq_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) (u : ℕ → PathSpace T N) :
    IsEnergyPSSeq hT a Φ j F u =
      ((∀ n, u n ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤}) ∧
        (∃ c : ℝ, Tendsto (fun n ↦ energyFunctional hT a Φ j F (u n)) atTop (𝓝 (c : EReal))) ∧
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ n : ℕ, ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤},
            psiFunctional T a Φ (u n) + jFunctional hT j (u n) - ((ε n * ‖v - u n‖ : ℝ) : EReal) ≤
              psiFunctional T a Φ v + jFunctional hT j v +
                ((potentialFunctionalGradPairing T F (u n) (v - u n) : ℝ) : EReal)) := by
  unfold IsEnergyPSSeq; rfl

/-- Palais–Smale condition `(PS)` for $\mathcal{E}$ on $C([0, T]; \mathbb{R}^N)$ (`main.tex`
line 588). -/
def IsEnergyPSCondition {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) : Prop :=
  ∀ u : ℕ → PathSpace T N, IsEnergyPSSeq hT a Φ j F u →
    ∃ (v : PathSpace T N) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v)

theorem isEnergyPSCondition_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (F : ℝ → VecN N → ℝ) :
    IsEnergyPSCondition hT a Φ j F = (∀ u : ℕ → PathSpace T N, IsEnergyPSSeq hT a Φ j F u →
        ∃ (v : PathSpace T N) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v)) := by
  unfold IsEnergyPSCondition; rfl

end Papers.arxiv_2406_09090
