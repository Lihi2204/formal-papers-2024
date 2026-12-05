module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.ChainRules

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Zorn
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Well-Posedness Preparatory Results and Nonuniqueness Example (`arXiv:2412.05952`)

Preparatory results from Section 3 and Appendix A of *A Newton-Like Dynamical System for
Nonsmooth and Nonconvex Optimization* (`arXiv:2412.05952`):
- the integral characterization of solutions to `(3.1)` (`equivalence_prop_of_integral`,
  `equivalence_prop_to_integral`, `equivalence_prop`),
- local existence and uniqueness for the smooth gradient system (`lemma_local_solution`,
  `lemma_local_solution_unique`),
- the extended-solution poset (`ExtSol`, `extSolSet`, `extSolRel`) and Zorn maximality
  (`prop_maximal`),
- the Section 3 nonuniqueness example (`example_nonunique`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section EquivalenceProp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition `equivalence_prop` (forward direction)**:
If `F` is locally Lipschitz on `Ω`, `x` is locally absolutely continuous on `[0, ∞)` with
`x 0 = x₀` and `x([0, ∞)) ⊆ Ω`, and `v₁, v₂ ∈ L²_loc([0, ∞); E)` satisfy
`v₁(t) ∈ ∂φ₁(x(t))` and `v₂(t) ∈ ∂φ₂(x(t))` a.e. together with
`F(x(t)) = F(x₀) - ∫₀ᵗ (v₁(s) + v₂(s)) ds`, then `x` solves `(3.1)`. -/
theorem equivalence_prop_of_integral {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {Ω : Set E} {x₀ : E} {x v₁ v₂ : ℝ → E}
    (hF : IsLocallyLipschitzOn F Ω)
    (hx₀ : x 0 = x₀)
    (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Ω)
    (hv_lp : ∀ b ≥ (0 : ℝ), MemLp v₁ 2 (volume.restrict (Icc 0 b)) ∧
      MemLp v₂ 2 (volume.restrict (Icc 0 b)))
    (hv_sub : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      v₁ t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
      v₂ t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t))
    (hint_eq : ∀ t ≥ (0 : ℝ), F (x t) = F x₀ - ∫ s in (0 : ℝ)..t, (v₁ s + v₂ s)) :
    IsNewtonSolution φ₁ φ₂ F x₀ x := by
  refine isNewtonSolution_iff.2 ⟨hx₀, hx_ac, v₁, v₂, hv_lp, ?_⟩
  have hcot := lemma_cotingent_lips hF hx_ac hx_mem
  have hderiv_oi : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      -(v₁ t + v₂ t) ∈ graphicalDerivSingle F (x t) (deriv x t) := by
    have hIoi : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
      ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun ht ↦ ⟨Nat.floor t, ht, Nat.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    have hderiv_all : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        HasDerivAt (F ∘ x) (-(v₁ t + v₂ t)) t := by
      rw [hIoi, ae_restrict_iUnion_iff]
      intro n
      set b : ℝ := (n : ℝ) + 1
      have hb : 0 ≤ b := by positivity
      have : Fact (volume (Icc (0 : ℝ) b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      have h1 : IntegrableOn v₁ (Icc 0 b) volume := (hv_lp b hb).1.integrable (by norm_num)
      have h2 : IntegrableOn v₂ (Icc 0 b) volume := (hv_lp b hb).2.integrable (by norm_num)
      have hsum_int : IntervalIntegrable (fun s ↦ -(v₁ s + v₂ s)) volume 0 b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
        exact (h1.add h2).neg.mono_set Ioc_subset_Icc_self
      have hrep : ∀ t ∈ Icc (0 : ℝ) b,
          (F ∘ x) t = (F ∘ x) 0 + ∫ s in (0 : ℝ)..t, -(v₁ s + v₂ s) := by
        intro t ht
        simp only [Function.comp_apply, hx₀, hint_eq t ht.1,
          intervalIntegral.integral_neg, sub_eq_add_neg]
      exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hb hsum_int hrep)
    filter_upwards [hcot, hderiv_all] with t ht_cot ht_der
    rw [graphicalDerivSingle_def, ht_cot, ht_der.deriv]
    exact mem_singleton _
  have hderiv_ci : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      -(v₁ t + v₂ t) ∈ graphicalDerivSingle F (x t) (deriv x t) := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici] at hderiv_oi
  filter_upwards [hv_sub, hderiv_ci] with t ⟨h1, h2⟩ h3
  exact ⟨h1, h2, h3⟩

/-- **Proposition `equivalence_prop` (converse direction)**:
If `x` solves `(3.1)` and `x([0, ∞)) ⊆ Ω` where `F` is locally Lipschitz on `Ω`, then there
exist `v₁, v₂ ∈ L²_loc([0, ∞); E)` with `v₁(t) ∈ ∂φ₁(x(t))` and `v₂(t) ∈ ∂φ₂(x(t))` a.e.
satisfying the integral equation `F(x(t)) = F(x₀) - ∫₀ᵗ (v₁(s) + v₂(s)) ds` for all `t ≥ 0`. -/
theorem equivalence_prop_to_integral {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {Ω : Set E} {x₀ : E} {x : ℝ → E}
    (hF : IsLocallyLipschitzOn F Ω)
    (hsol : IsNewtonSolution φ₁ φ₂ F x₀ x)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Ω) :
    ∃ v₁ v₂ : ℝ → E,
      (∀ b ≥ (0 : ℝ), MemLp v₁ 2 (volume.restrict (Icc 0 b)) ∧
        MemLp v₂ 2 (volume.restrict (Icc 0 b))) ∧
      (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        v₁ t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
        v₂ t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t)) ∧
      (∀ t ≥ (0 : ℝ), F (x t) = F x₀ - ∫ s in (0 : ℝ)..t, (v₁ s + v₂ s)) := by
  rcases isNewtonSolution_iff.1 hsol with ⟨hx₀, hx_ac, v₁, v₂, hv_lp, hv_ae⟩
  refine ⟨v₁, v₂, hv_lp, hv_ae.mono fun t ht ↦ ⟨ht.1, ht.2.1⟩, fun t ht ↦ ?_⟩
  have hcot := lemma_cotingent_lips hF hx_ac hx_mem
  have hcot_ci : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))),
      VariationalAnalysis.graphicalDeriv (fun z ↦ {F z}) (x s) (F (x s)) (deriv x s) =
        {deriv (F ∘ x) s} := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici] at hcot
  have hder_ae : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), deriv (F ∘ x) s = -(v₁ s + v₂ s) := by
    filter_upwards [hv_ae, hcot_ci] with s hs_sol hs_cot
    have hmem : -(v₁ s + v₂ s) ∈ ({deriv (F ∘ x) s} : Set E) := by
      rw [← hs_cot, ← graphicalDerivSingle_def]
      exact hs_sol.2.2
    exact (mem_singleton_iff.1 hmem).symm
  have hFx_ac : ODE.IsAbsolutelyContinuousOn (F ∘ x) 0 t :=
    isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hF ht (hx_ac t ht)
      fun s hs ↦ hx_mem s hs.1
  have hftc := hFx_ac.integral_deriv_eq_sub ht
  simp only [Function.comp_apply, hx₀] at hftc
  have hcongr : ∫ s in (0 : ℝ)..t, deriv (F ∘ x) s = ∫ s in (0 : ℝ)..t, -(v₁ s + v₂ s) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := ae_restrict_of_ae_restrict_of_subset
      (fun s (hs : s ∈ Ioc (0 : ℝ) t) ↦ (Set.mem_Ici.2 hs.1.le)) hder_ae
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with s hs_imp hs_uIoc
    rw [uIoc_of_le ht] at hs_uIoc
    exact hs_imp hs_uIoc
  rw [hcongr, intervalIntegral.integral_neg] at hftc
  rw [sub_eq_add_neg, hftc, add_sub_cancel]

/-- **Proposition `equivalence_prop` (equivalence)**:
On an invariant set `Ω` where `F` is locally Lipschitz, an AC curve `x` starting at `x₀`
solves `(3.1)` iff it satisfies the integral representation `F(x(t)) = F(x₀) - ∫₀ᵗ (v₁ + v₂)`. -/
theorem equivalence_prop {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {Ω : Set E} {x₀ : E} {x : ℝ → E}
    (hF : IsLocallyLipschitzOn F Ω)
    (hx₀ : x 0 = x₀)
    (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Ω) :
    IsNewtonSolution φ₁ φ₂ F x₀ x ↔
      ∃ v₁ v₂ : ℝ → E,
        (∀ b ≥ (0 : ℝ), MemLp v₁ 2 (volume.restrict (Icc 0 b)) ∧
          MemLp v₂ 2 (volume.restrict (Icc 0 b))) ∧
        (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
          v₁ t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
          v₂ t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x t)) ∧
        (∀ t ≥ (0 : ℝ), F (x t) = F x₀ - ∫ s in (0 : ℝ)..t, (v₁ s + v₂ s)) :=
  ⟨fun hsol ↦ equivalence_prop_to_integral hF hsol hx_mem,
    fun ⟨_, _, h1, h2, h3⟩ ↦ equivalence_prop_of_integral hF hx₀ hx_ac hx_mem h1 h2 h3⟩

end EquivalenceProp

section LocalSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma `lemma_local_solution`**:
If `F` is locally Lipschitz around `x₀`, `DF` is `ρ`-lower-definite around `x₀` (`ρ > 0`), and
`φ` is `C^{1,+}` at `x₀`, then there exist `T > 0` and a unique absolutely continuous curve
`x : [0, T] → E` starting at `x₀` solving `F(x(t)) = F(x₀) - ∫₀ᵗ ∇φ(x(s)) ds`. Moreover,
`-∇φ(x(t)) = DF(x(t))(ẋ(t))` for a.e. `t ∈ [0, T]` and the energy-descent inequality holds. -/
theorem lemma_local_solution {F : E → E} {φ : E → ℝ} {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hF_lip : ∃ U ∈ 𝓝 x₀, IsLocallyLipschitzOn F U)
    (hF_ld : ∃ V ∈ 𝓝 x₀, IsLowerDefiniteOn F V ρ)
    (hφ : IsC1PlusAt φ x₀) :
    ∃ T > (0 : ℝ), ∃ x : ℝ → E,
      x 0 = x₀ ∧ ODE.IsAbsolutelyContinuousOn x 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, F (x t) = F x₀ - ∫ s in (0 : ℝ)..t, gradient φ (x s)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        graphicalDerivSingle F (x t) (deriv x t) = {-gradient φ (x t)}) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 ≤ φ (x s) - φ (x t)) ∧
      (∀ y : ℝ → E, y 0 = x₀ → ODE.IsAbsolutelyContinuousOn y 0 T →
        (∀ t ∈ Icc (0 : ℝ) T, F (y t) = F x₀ - ∫ s in (0 : ℝ)..t, gradient φ (y s)) →
        ∀ t ∈ Icc (0 : ℝ) T, y t = x t) := by
  have hsmr := prop_s_m_r hρ hF_lip hF_ld
  rw [VariationalAnalysis.isStronglyMetricallyRegularAround_iff] at hsmr
  rcases hsmr with ⟨_, r_smr, hr_smr, r', hr', θ, η, hθ_lip, hθ₀, hθ_map, hθ_uniq⟩
  rcases hF_lip with ⟨U_F, hUF, hLipF⟩
  rcases hF_ld with ⟨V_F, hVF, hLdF⟩
  rw [isC1PlusAt_iff] at hφ
  rcases hφ with ⟨hdiff, L, U_grad, hUgrad, hLip_grad⟩
  have hnhds : U_F ∩ V_F ∩ {y | DifferentiableAt ℝ φ y} ∩ U_grad ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hUF hVF) hdiff) hUgrad
  obtain ⟨r_all, hr_all, hr_sub⟩ := Metric.mem_nhds_iff.1 hnhds
  set r₀ : ℝ := min (r_all / 2) (r_smr / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr_all) (half_pos hr_smr)
  have hcb_ball_all : closedBall x₀ r₀ ⊆ ball x₀ r_all :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr_all))
  have hcb_ball_smr : closedBall x₀ r₀ ⊆ ball x₀ r_smr :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr_smr))
  have hcb_VF : closedBall x₀ r₀ ⊆ V_F := fun z hz ↦ (hr_sub (hcb_ball_all hz)).1.1.2
  have hcb_diff : ∀ z ∈ closedBall x₀ r₀, DifferentiableAt ℝ φ z :=
    fun z hz ↦ (hr_sub (hcb_ball_all hz)).1.2
  have hcb_grad : closedBall x₀ r₀ ⊆ U_grad := fun z hz ↦ (hr_sub (hcb_ball_all hz)).2
  have hx₀_cb : x₀ ∈ closedBall x₀ r₀ := Metric.mem_closedBall_self hr₀.le
  set M : ℝ := ‖gradient φ x₀‖ + (L : ℝ) * r₀ + 1
  have hM_pos : 0 < M := by positivity
  have hgrad_bound : ∀ z ∈ closedBall x₀ r₀, ‖gradient φ z‖ ≤ M := fun z hz ↦ by
    have h1 : ‖gradient φ z - gradient φ x₀‖ ≤ (L : ℝ) * ‖z - x₀‖ := by
      simpa [dist_eq_norm] using hLip_grad.dist_le_mul z (hcb_grad hz) x₀ (hcb_grad hx₀_cb)
    have h2 : ‖z - x₀‖ ≤ r₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz
    have h3 : ‖gradient φ z‖ ≤ ‖gradient φ x₀‖ + ‖gradient φ z - gradient φ x₀‖ := by
      simpa [sub_eq_add_neg] using norm_add_le (gradient φ x₀) (gradient φ z - gradient φ x₀)
    have h4 : (L : ℝ) * ‖z - x₀‖ ≤ (L : ℝ) * r₀ := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
    linarith
  set T : ℝ := min (r' / (2 * M))
    (min (r₀ / (2 * ((η : ℝ) + 1) * M)) (1 / (2 * ((η : ℝ) + 1) * ((L : ℝ) + 1))))
  have hT_pos : 0 < T := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hTM_r' : T * M ≤ r' / 2 := by
    have h1 : T ≤ r' / (2 * M) := min_le_left _ _
    calc T * M ≤ (r' / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = r' / 2 := by field_simp [hM_pos.ne']
  have hηTM_r₀ : ((η : ℝ) + 1) * (T * M) ≤ r₀ / 2 := by
    have h1 : T ≤ r₀ / (2 * ((η : ℝ) + 1) * M) := (min_le_right _ _).trans (min_le_left _ _)
    calc ((η : ℝ) + 1) * (T * M)
        ≤ ((η : ℝ) + 1) * ((r₀ / (2 * ((η : ℝ) + 1) * M)) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hM_pos.le) (by positivity)
      _ = r₀ / 2 := by field_simp [hM_pos.ne', show ((η : ℝ) + 1) ≠ 0 by positivity]
  have hηLT : (η : ℝ) * (L : ℝ) * T ≤ 1 / 2 := by
    have h1 : T ≤ 1 / (2 * ((η : ℝ) + 1) * ((L : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ((η : ℝ) + 1) * ((L : ℝ) + 1) * T ≤ 1 / 2 := by
      calc ((η : ℝ) + 1) * ((L : ℝ) + 1) * T
          ≤ ((η : ℝ) + 1) * ((L : ℝ) + 1) * (1 / (2 * ((η : ℝ) + 1) * ((L : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / 2 := by field_simp [show ((η : ℝ) + 1) ≠ 0 by positivity,
            show ((L : ℝ) + 1) ≠ 0 by positivity]
    have h3 : (η : ℝ) * (L : ℝ) ≤ ((η : ℝ) + 1) * ((L : ℝ) + 1) := by
      nlinarith [η.coe_nonneg, L.coe_nonneg]
    exact (mul_le_mul_of_nonneg_right h3 hT_pos.le).trans h2
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  have : CompleteSpace C(Icc (0 : ℝ) T, E) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) T) E).completeSpace
  let X_set : Set C(Icc (0 : ℝ) T, E) := {f | ∀ t : Icc (0 : ℝ) T, f t ∈ closedBall x₀ r₀}
  have hX_closed : IsClosed X_set := by
    have heq : X_set = ⋂ t : Icc (0 : ℝ) T,
        (fun f : C(Icc (0 : ℝ) T, E) ↦ f t) ⁻¹' closedBall x₀ r₀ := by
      ext f; simp [X_set]
    rw [heq]
    refine isClosed_iInter fun t ↦ isClosed_closedBall.preimage ?_
    exact (LipschitzWith.of_dist_le_mul (α := C(Icc (0 : ℝ) T, E)) (β := E) (K := 1) fun f g ↦
      by simpa using ContinuousMap.dist_apply_le_dist (f := f) (g := g) t).continuous
  have : CompleteSpace X_set := hX_closed.completeSpace_coe
  have : Nonempty X_set := ⟨⟨ContinuousMap.const _ x₀, fun _ ↦ hx₀_cb⟩⟩
  have hgrad_cont_cb : ContinuousOn (gradient φ) (closedBall x₀ r₀) :=
    (hLip_grad.mono hcb_grad).continuousOn
  have h_proj_cont : ∀ f : X_set,
      Continuous (fun s : ℝ ↦ gradient φ (f.1 (Set.projIcc 0 T hT_pos.le s))) := fun f ↦
    hgrad_cont_cb.comp_continuous (f.1.continuous.comp continuous_projIcc)
      fun s ↦ f.2 (Set.projIcc 0 T hT_pos.le s)
  let rhs (f : X_set) (t : ℝ) : E :=
    F x₀ - ∫ s in (0 : ℝ)..t, gradient φ (f.1 (Set.projIcc 0 T hT_pos.le s))
  have hrhs_bound : ∀ (f : X_set) {t : ℝ}, t ∈ Icc (0 : ℝ) T → ‖rhs f t - F x₀‖ ≤ T * M := by
    intro f t ht
    have hnorm : ‖rhs f t - F x₀‖ =
        ‖∫ s in (0 : ℝ)..t, gradient φ (f.1 (Set.projIcc 0 T hT_pos.le s))‖ := by
      simp [rhs]
    rw [hnorm]
    have hle : ‖∫ s in (0 : ℝ)..t, gradient φ (f.1 (Set.projIcc 0 T hT_pos.le s))‖ ≤
        M * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
        hgrad_bound _ (f.2 (Set.projIcc 0 T hT_pos.le s))
    rw [sub_zero, abs_of_nonneg ht.1] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left ht.2 hM_pos.le).trans_eq (mul_comm M T))
  have hrhs_ball : ∀ (f : X_set) {t : ℝ}, t ∈ Icc (0 : ℝ) T → rhs f t ∈ ball (F x₀) r' :=
    fun f {t} ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hrhs_bound f ht).trans_lt (hTM_r'.trans_lt (half_lt_self hr'))
  have hrhs_cont : ∀ f : X_set, Continuous (fun t : Icc (0 : ℝ) T ↦ rhs f t.1) := fun f ↦
    continuous_const.sub ((intervalIntegral.continuous_primitive
      (fun a b ↦ (h_proj_cont f).intervalIntegrable a b) 0).comp continuous_subtype_val)
  let Φ : X_set → X_set := fun f ↦
    ⟨⟨fun t ↦ θ (rhs f t.1), hθ_lip.continuousOn.comp_continuous (hrhs_cont f)
      fun t ↦ hrhs_ball f t.2⟩, fun t ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖θ (rhs f t.1) - x₀‖ ≤ r₀
      rw [← hθ₀]
      have h1 : ‖θ (rhs f t.1) - θ (F x₀)‖ ≤ (η : ℝ) * ‖rhs f t.1 - F x₀‖ := by
        simpa [dist_eq_norm] using hθ_lip.dist_le_mul (rhs f t.1) (hrhs_ball f t.2)
          (F x₀) (Metric.mem_ball_self hr')
      calc ‖θ (rhs f t.1) - θ (F x₀)‖ ≤ (η : ℝ) * (T * M) :=
            h1.trans (mul_le_mul_of_nonneg_left (hrhs_bound f t.2) η.coe_nonneg)
        _ ≤ ((η : ℝ) + 1) * (T * M) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ r₀ / 2 := hηTM_r₀
        _ ≤ r₀ := half_le_self hr₀.le⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    change dist (Φ f).1 (Φ g).1 ≤ (1 / 2 : ℝ) * dist f.1 g.1
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have hθd : dist ((Φ f).1 t) ((Φ g).1 t) ≤ (η : ℝ) * dist (rhs f t.1) (rhs g t.1) :=
      hθ_lip.dist_le_mul (rhs f t.1) (hrhs_ball f t.2) (rhs g t.1) (hrhs_ball g t.2)
    have hdiff_rhs : dist (rhs f t.1) (rhs g t.1) =
        ‖∫ s in (0 : ℝ)..t.1,
          (gradient φ (f.1 (Set.projIcc 0 T hT_pos.le s)) -
           gradient φ (g.1 (Set.projIcc 0 T hT_pos.le s)))‖ := by
      rw [dist_eq_norm]
      have hf_int : IntervalIntegrable
          (fun s ↦ gradient φ (f.1 (Set.projIcc 0 T hT_pos.le s))) volume 0 t.1 :=
        (h_proj_cont f).intervalIntegrable 0 t.1
      have hg_int : IntervalIntegrable
          (fun s ↦ gradient φ (g.1 (Set.projIcc 0 T hT_pos.le s))) volume 0 t.1 :=
        (h_proj_cont g).intervalIntegrable 0 t.1
      dsimp [rhs]
      rw [sub_sub_sub_cancel_left, ← norm_neg, neg_sub,
        ← intervalIntegral.integral_sub hf_int hg_int]
    have hbound : dist (rhs f t.1) (rhs g t.1) ≤ ((L : ℝ) * dist f.1 g.1) * T := by
      rw [hdiff_rhs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
        (f := fun s ↦ gradient φ (f.1 (Set.projIcc 0 T hT_pos.le s)) -
          gradient φ (g.1 (Set.projIcc 0 T hT_pos.le s)))
        (C := (L : ℝ) * dist f.1 g.1) fun s _ ↦ by
          have h1 := hLip_grad.dist_le_mul
            (f.1 (Set.projIcc 0 T hT_pos.le s)) (hcb_grad (f.2 _))
            (g.1 (Set.projIcc 0 T hT_pos.le s)) (hcb_grad (g.2 _))
          rw [dist_eq_norm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (ContinuousMap.dist_apply_le_dist (Set.projIcc 0 T hT_pos.le s)) L.coe_nonneg)
      rw [sub_zero, abs_of_nonneg t.2.1] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left t.2.2 (by positivity))
    calc dist ((Φ f).1 t) ((Φ g).1 t)
        ≤ (η : ℝ) * (((L : ℝ) * dist f.1 g.1) * T) :=
          hθd.trans (mul_le_mul_of_nonneg_left hbound η.coe_nonneg)
      _ = ((η : ℝ) * (L : ℝ) * T) * dist f.1 g.1 := by ring
      _ ≤ (1 / 2 : ℝ) * dist f.1 g.1 :=
          mul_le_mul_of_nonneg_right hηLT dist_nonneg
  let fStar : X_set := hΦ_contr.fixedPoint Φ
  have hfStar_fix : Φ fStar = fStar := hΦ_contr.fixedPoint_isFixedPt
  let x : ℝ → E := fun t ↦ fStar.1 (Set.projIcc 0 T hT_pos.le t)
  have hx_mem_cb : ∀ t ∈ Icc (0 : ℝ) T, x t ∈ closedBall x₀ r₀ := fun t ht ↦ by
    dsimp [x]; rw [Set.projIcc_of_mem hT_pos.le ht]; exact fStar.2 ⟨t, ht⟩
  have hx_eq_rhs : ∀ t ∈ Icc (0 : ℝ) T, x t = θ (rhs fStar t) := fun t ht ↦ by
    dsimp [x]; rw [Set.projIcc_of_mem hT_pos.le ht]
    exact congrArg (fun u : X_set ↦ u.1 ⟨t, ht⟩) hfStar_fix.symm
  have hx_int_eq : ∀ t ∈ Icc (0 : ℝ) T,
      F (x t) = F x₀ - ∫ s in (0 : ℝ)..t, gradient φ (x s) := fun t ht ↦ by
    have hF_rhs : F (θ (rhs fStar t)) = rhs fStar t :=
      (mem_singleton_iff.1 (hθ_map (rhs fStar t) (hrhs_ball fStar ht)).2).symm
    rw [hx_eq_rhs t ht, hF_rhs]
  have hx₀_eq : x 0 = x₀ := by
    rw [hx_eq_rhs 0 ⟨le_rfl, hT_pos.le⟩]
    simp [rhs, hθ₀]
  have hx_lip : LipschitzOnWith (η * M.toNNReal) x (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [hx_eq_rhs s hs, hx_eq_rhs t ht]
    have h1 := hθ_lip.dist_le_mul (rhs fStar s) (hrhs_ball fStar hs)
      (rhs fStar t) (hrhs_ball fStar ht)
    have hcont_g : Continuous (fun u : ℝ ↦ gradient φ (fStar.1 (Set.projIcc 0 T hT_pos.le u))) :=
      h_proj_cont fStar
    have hsub : rhs fStar s - rhs fStar t =
        ∫ u in s..t, gradient φ (fStar.1 (Set.projIcc 0 T hT_pos.le u)) := by
      dsimp [rhs]
      rw [sub_sub_sub_cancel_left, intervalIntegral.integral_interval_sub_left
        (hcont_g.intervalIntegrable 0 t) (hcont_g.intervalIntegrable 0 s)]
    have hnorm : dist (rhs fStar s) (rhs fStar t) ≤ M * dist s t := by
      rw [dist_eq_norm, hsub, Real.dist_eq, abs_sub_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
        hgrad_bound _ (fStar.2 (Set.projIcc 0 T hT_pos.le u))
    have hM_nn : ((M.toNNReal : ℝ≥0) : ℝ) = M := Real.coe_toNNReal M hM_pos.le
    calc dist (θ (rhs fStar s)) (θ (rhs fStar t))
        ≤ (η : ℝ) * dist (rhs fStar s) (rhs fStar t) := h1
      _ ≤ (η : ℝ) * (M * dist s t) := mul_le_mul_of_nonneg_left hnorm η.coe_nonneg
      _ = ((η * M.toNNReal : ℝ≥0) : ℝ) * dist s t := by
          simp only [NNReal.coe_mul, hM_nn]; ring
  obtain ⟨v_x, hvx_int, hvx_rep, hvx_ae⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT_pos.le hx_lip
  have hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T := ⟨v_x, hvx_int, hvx_rep⟩
  have hdx_bound : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ‖deriv x t‖ ≤ (η : ℝ) * M := by
    filter_upwards [hvx_ae] with t ⟨hdt, hnorm⟩
    rw [hdt.deriv]
    simpa [Real.coe_toNNReal M hM_pos.le] using hnorm
  have hcot : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      graphicalDerivSingle F (x t) (deriv x t) = {-gradient φ (x t)} := by
    have hLipF_cb : IsLocallyLipschitzOn F (ball x₀ r_all) :=
      hLipF.mono fun z hz ↦ (hr_sub hz).1.1.1
    have hcot_F := lemma_cotingent_lips_Icc hLipF_cb hT_pos.le hx_ac
      fun t ht ↦ hcb_ball_all (hx_mem_cb t ht)
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), t ∈ Ioo (0 : ℝ) T := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hcot_F, hae_Ioo] with t htc ht_Ioo
    have h_deriv_Fx : HasDerivAt (F ∘ x) (-gradient φ (x t)) t := by
      have hcont_gx : Continuous (fun s ↦ gradient φ (x s)) := by
        simpa only [x] using h_proj_cont fStar
      have hI : HasDerivAt (fun u ↦ F x₀ - ∫ s in (0 : ℝ)..u, gradient φ (x s))
          (-gradient φ (x t)) t := by
        have hd : HasDerivAt (fun u ↦ F x₀ - ∫ s in (0 : ℝ)..u, gradient φ (x s))
            (0 - gradient φ (x t)) t :=
          (hasDerivAt_const t (F x₀)).sub (intervalIntegral.integral_hasDerivAt_right
            (hcont_gx.intervalIntegrable 0 t) (hcont_gx.stronglyMeasurableAtFilter _ _)
            hcont_gx.continuousAt)
        simpa only [zero_sub] using hd
      exact hI.congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2) fun s hs ↦
          hx_int_eq s (Ioo_subset_Icc_self hs))
    rw [graphicalDerivSingle_def, htc, h_deriv_Fx.deriv]
  have hφ_lip : LipschitzOnWith M.toNNReal φ (closedBall x₀ r₀) := by
    refine (convex_closedBall x₀ r₀).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ hcb_diff z hz) fun z hz ↦ ?_
    have hfderiv : fderiv ℝ φ z = innerSL ℝ (gradient φ z) := by
      ext v; exact (hcb_diff z hz).hasGradientAt.hasFDerivAt.fderiv ▸ rfl
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM_pos.le, coe_nnNorm, hfderiv]
    exact (ContinuousLinearMap.opNorm_le_bound _ hM_pos.le fun v ↦ by
      rw [innerSL_apply_apply, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgrad_bound z hz) (norm_nonneg v)))
  have hφx_ac : ODE.IsAbsolutelyContinuousOn (φ ∘ x) 0 T :=
    ODE.isAbsolutelyContinuousOn_comp_lipschitz hT_pos.le hφ_lip
      (fun t ht ↦ hx_mem_cb t ht) hx_ac
  have hdescent : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ρ * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 ≤ φ (x s) - φ (x t) := by
    intro s t hs hst htT
    have hdx_int : IntervalIntegrable (fun τ ↦ ‖deriv x τ‖ ^ 2) volume 0 T := by
      have hmeas : AEStronglyMeasurable (fun τ ↦ ‖deriv x τ‖ ^ 2)
          (volume.restrict (uIoc 0 T)) := by
        rw [uIoc_of_le hT_pos.le]
        exact (continuous_pow 2).comp_aestronglyMeasurable
          (hx_ac.intervalIntegrable_deriv hT_pos.le).1.aestronglyMeasurable.norm
      refine (intervalIntegrable_const (c := ((η : ℝ) * M) ^ 2)).mono_fun' hmeas ?_
      rw [uIoc_of_le hT_pos.le]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdx_bound] with
        τ hτ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have hsub_uIcc : uIcc s t ⊆ uIcc 0 T := by
      rw [uIcc_of_le hst, uIcc_of_le hT_pos.le]
      exact Icc_subset_Icc hs htT
    have hdx_st : IntervalIntegrable (fun τ ↦ ρ * ‖deriv x τ‖ ^ 2) volume s t :=
      (hdx_int.mono_set hsub_uIcc).const_mul ρ
    have hdφ_st : IntervalIntegrable (fun τ ↦ -deriv (φ ∘ x) τ) volume s t :=
      ((hφx_ac.intervalIntegrable_deriv hT_pos.le).mono_set hsub_uIcc).neg
    have hae_ineq : (fun τ ↦ ρ * ‖deriv x τ‖ ^ 2) ≤ᵐ[volume.restrict (Icc s t)]
        fun τ ↦ -deriv (φ ∘ x) τ := by
      have h1 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs htT)
        (hx_ac.ae_hasDerivAt_deriv hT_pos.le)
      have h2 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs htT) hcot
      rw [isLowerDefiniteOn_iff] at hLdF
      filter_upwards [h1, h2, ae_restrict_mem measurableSet_Icc] with τ hτ_der hτ_cot hτ_Icc
      have hτ_cb : x τ ∈ closedBall x₀ r₀ :=
        hx_mem_cb τ ⟨hs.trans hτ_Icc.1, hτ_Icc.2.trans htT⟩
      have hφτ : HasDerivAt (φ ∘ x) ⟪gradient φ (x τ), deriv x τ⟫_ℝ τ :=
        (hcb_diff (x τ) hτ_cb).hasGradientAt.hasFDerivAt.comp_hasDerivAt τ hτ_der
      have hmem_gd : -gradient φ (x τ) ∈ graphicalDerivSingle F (x τ) (deriv x τ) := by
        rw [hτ_cot]; exact mem_singleton _
      have hld := hLdF (x τ) (hcb_VF hτ_cb) (deriv x τ) (-gradient φ (x τ)) hmem_gd
      change ρ * ‖deriv x τ‖ ^ 2 ≤ -deriv (φ ∘ x) τ
      rw [hφτ.deriv, ← inner_neg_left]
      exact hld
    have hint_mono := intervalIntegral.integral_mono_ae_restrict hst hdx_st hdφ_st hae_ineq
    have hftc_φ : ∫ τ in s..t, -deriv (φ ∘ x) τ = φ (x s) - φ (x t) := by
      rw [intervalIntegral.integral_neg,
        (hφx_ac.mono hs hst htT).integral_deriv_eq_sub hst, neg_sub]
      rfl
    rwa [intervalIntegral.integral_const_mul, hftc_φ] at hint_mono
  refine ⟨T, hT_pos, x, hx₀_eq, hx_ac, hx_int_eq, hcot, hdescent,
    fun y hy₀ hy_ac hy_int t ht ↦ ?_⟩
  have hy_cont : ContinuousOn y (Icc 0 T) := hy_ac.continuousOn hT_pos.le
  have hy_cb : ∀ s ∈ Icc (0 : ℝ) T, y s ∈ closedBall x₀ r₀ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀, hlt_s₀⟩ := hnot
    let S' : Set ℝ := {s ∈ Icc (0 : ℝ) T | r₀ ≤ ‖y s - x₀‖}
    have hS'_ne : S'.Nonempty :=
      ⟨s₀, hs₀, le_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt_s₀)⟩
    have hS'_cl : IsClosed S' :=
      (continuous_norm.comp_continuousOn
        (hy_cont.sub continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS'_bdd : BddBelow S' := ⟨0, fun _ h ↦ h.1.1⟩
    set tStar : ℝ := sInf S'
    have htStar_mem : tStar ∈ S' := hS'_cl.csInf_mem hS'_ne hS'_bdd
    have htStar_pos : 0 < tStar := by
      refine lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ ?_
      have hzero := htStar_mem.2
      rw [← h0, hy₀, sub_self, norm_zero] at hzero
      linarith
    have hy_Ico : ∀ s ∈ Ico (0 : ℝ) tStar, ‖y s - x₀‖ < r₀ := by
      intro s hs
      by_contra hge
      push Not at hge
      have hs_S' : s ∈ S' := ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hge⟩
      exact (csInf_le hS'_bdd hs_S').not_gt hs.2
    have hy_tStar_le : ‖y tStar - x₀‖ ≤ r₀ := by
      have hle_filt : 𝓝[<] tStar ≤ 𝓝[Icc (0 : ℝ) T] tStar :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.2 (Filter.mem_of_superset
          (Ico_mem_nhdsLT htStar_pos)
          (Ico_subset_Icc_self.trans (Icc_subset_Icc_right htStar_mem.1.2))))
      have hcwa : Tendsto (fun s ↦ ‖y s - x₀‖) (𝓝[<] tStar) (𝓝 ‖y tStar - x₀‖) :=
        ((continuous_norm.comp_continuousOn (hy_cont.sub continuousOn_const))
          tStar htStar_mem.1).tendsto.mono_left hle_filt
      exact le_of_tendsto hcwa
        (Filter.mem_of_superset (Ico_mem_nhdsLT htStar_pos) fun s hs ↦ (hy_Ico s hs).le)
    have hy_cb_tStar : ∀ s ∈ Icc (0 : ℝ) tStar, y s ∈ closedBall x₀ r₀ := by
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hy_tStar_le
      · exact (hy_Ico s ⟨hs.1, hlt⟩).le
    have hFy_norm : ‖F (y tStar) - F x₀‖ ≤ T * M := by
      rw [hy_int tStar htStar_mem.1, sub_sub_cancel_left, norm_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := tStar)
        (f := fun s ↦ gradient φ (y s)) (C := M) fun s hs ↦ by
          rw [uIoc_of_le htStar_pos.le] at hs
          exact hgrad_bound _ (hy_cb_tStar s (Ioc_subset_Icc_self hs))
      rw [sub_zero, abs_of_nonneg htStar_pos.le] at hle
      exact hle.trans
        ((mul_le_mul_of_nonneg_left htStar_mem.1.2 hM_pos.le).trans_eq (mul_comm M T))
    have hFy_ball : F (y tStar) ∈ ball (F x₀) r' := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hFy_norm.trans_lt (hTM_r'.trans_lt (half_lt_self hr'))
    have hy_eq_θ : y tStar = θ (F (y tStar)) :=
      hθ_uniq (y tStar) (hcb_ball_smr (hy_cb_tStar tStar ⟨htStar_pos.le, le_rfl⟩))
        (F (y tStar)) hFy_ball rfl
    have h_small : ‖y tStar - x₀‖ ≤ r₀ / 2 := by
      rw [hy_eq_θ, ← hθ₀]
      have h1 : ‖θ (F (y tStar)) - θ (F x₀)‖ ≤ (η : ℝ) * ‖F (y tStar) - F x₀‖ := by
        simpa [dist_eq_norm] using hθ_lip.dist_le_mul (F (y tStar)) hFy_ball
          (F x₀) (Metric.mem_ball_self hr')
      calc ‖θ (F (y tStar)) - θ (F x₀)‖ ≤ (η : ℝ) * (T * M) :=
            h1.trans (mul_le_mul_of_nonneg_left hFy_norm η.coe_nonneg)
        _ ≤ ((η : ℝ) + 1) * (T * M) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ r₀ / 2 := hηTM_r₀
    linarith [htStar_mem.2]
  let g : X_set := ⟨⟨fun s ↦ y s.1, hy_cont.comp_continuous continuous_subtype_val fun s ↦ s.2⟩,
    fun s ↦ hy_cb s.1 s.2⟩
  have hg_fix : Φ g = g := by
    ext s
    have h_rhs_eq : rhs g s.1 = F (y s.1) := by
      rw [hy_int s.1 s.2]
      dsimp [rhs]
      congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le s.2.1] at hu
      rw [Set.projIcc_of_mem hT_pos.le ⟨hu.1, hu.2.trans s.2.2⟩]
      rfl
    have hy_smr : y s.1 ∈ ball x₀ r_smr := hcb_ball_smr (hy_cb s.1 s.2)
    have h_uniq := hθ_uniq (y s.1) hy_smr (rhs g s.1) (hrhs_ball g s.2)
      (mem_singleton_iff.2 h_rhs_eq)
    exact h_uniq.symm
  have hg_eq : g = fStar := hΦ_contr.fixedPoint_unique hg_fix
  calc y t = g.1 ⟨t, ht⟩ := rfl
    _ = fStar.1 ⟨t, ht⟩ := congrArg (fun u : X_set ↦ u.1 ⟨t, ht⟩) hg_eq
    _ = x t := by dsimp [x]; rw [Set.projIcc_of_mem hT_pos.le ht]

/-- **Lemma `lemma_local_solution` (standalone uniqueness statement)**:
There exists `T > 0` such that any two AC solutions `x, y` on `[0, T]` starting at `x₀` to
`F(z(t)) = F(x₀) - ∫₀ᵗ ∇φ(z(s)) ds` coincide on `[0, T]`. -/
theorem lemma_local_solution_unique {F : E → E} {φ : E → ℝ} {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hF_lip : ∃ U ∈ 𝓝 x₀, IsLocallyLipschitzOn F U)
    (hF_ld : ∃ V ∈ 𝓝 x₀, IsLowerDefiniteOn F V ρ)
    (hφ : IsC1PlusAt φ x₀) :
    ∃ T > (0 : ℝ), ∀ x y : ℝ → E,
      x 0 = x₀ → ODE.IsAbsolutelyContinuousOn x 0 T →
      (∀ t ∈ Icc (0 : ℝ) T, F (x t) = F x₀ - ∫ s in (0 : ℝ)..t, gradient φ (x s)) →
      y 0 = x₀ → ODE.IsAbsolutelyContinuousOn y 0 T →
      (∀ t ∈ Icc (0 : ℝ) T, F (y t) = F x₀ - ∫ s in (0 : ℝ)..t, gradient φ (y s)) →
      ∀ t ∈ Icc (0 : ℝ) T, x t = y t := by
  obtain ⟨T, hT, xStar, _, _, _, _, _, huniq⟩ := lemma_local_solution hρ hF_lip hF_ld hφ
  refine ⟨T, hT, fun x y hx₀ hx_ac hx_int hy₀ hy_ac hy_int t ht ↦ ?_⟩
  exact (huniq x hx₀ hx_ac hx_int t ht).trans (huniq y hy₀ hy_ac hy_int t ht).symm

end LocalSolution

section MaximalElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended solution tuple `(x, v, w, τ)` on `[0, τ)` (`arXiv:2412.05952`, Appendix A). -/
structure ExtSol (E : Type*) where
  /-- State trajectory `x : [0, τ) → E`. -/
  x : ℝ → E
  /-- Selection `v(t) ∈ ∂φ₁(x(t))`. -/
  v : ℝ → E
  /-- Selection `w(t) ∈ ∂φ₂(x(t))`. -/
  w : ℝ → E
  /-- Horizon `τ ∈ (0, ∞]`. -/
  tau : EReal

/-- Set `𝒦_{φ₁, φ₂, F, U}(x₀)` of extendable energetic solutions on `[0, τ)`
(`arXiv:2412.05952`, Appendix A). -/
def extSolSet (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (U : Set E) (x₀ : E) (ρ : ℝ) :
    Set (ExtSol E) :=
  {e : ExtSol E |
    0 < e.tau ∧
    (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau → e.x t ∈ U) ∧
    e.x 0 = x₀ ∧
    (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau → ODE.IsAbsolutelyContinuousOn e.x 0 b) ∧
    (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau →
      objFun φ₁ φ₂ (e.x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (e.x t) ≠ ⊤) ∧
    (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
      ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (e.x t)).toReal) 0 b) ∧
    (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
      MemLp e.v 2 (volume.restrict (Icc 0 b)) ∧
      MemLp e.w 2 (volume.restrict (Icc 0 b)) ∧
      MemLp (deriv e.x) 2 (volume.restrict (Icc 0 b))) ∧
    (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
      ∀ᵐ t ∂(volume.restrict (Icc 0 b)),
        e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) ∧
        e.w t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (e.x t)) ∧
    (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau →
      F (e.x t) = F x₀ - ∫ s in (0 : ℝ)..t, (e.v s + e.w s)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → (t : EReal) < e.tau →
      ((ρ * ∫ r in s..t, ‖deriv e.x r‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (e.x t) ≤
        objFun φ₁ φ₂ (e.x s))}

lemma extSolSet_def (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (U : Set E) (x₀ : E) (ρ : ℝ) :
    extSolSet φ₁ φ₂ F U x₀ ρ =
      {e : ExtSol E |
        0 < e.tau ∧
        (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau → e.x t ∈ U) ∧
        e.x 0 = x₀ ∧
        (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau → ODE.IsAbsolutelyContinuousOn e.x 0 b) ∧
        (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau →
          objFun φ₁ φ₂ (e.x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (e.x t) ≠ ⊤) ∧
        (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
          ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (e.x t)).toReal) 0 b) ∧
        (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
          MemLp e.v 2 (volume.restrict (Icc 0 b)) ∧
          MemLp e.w 2 (volume.restrict (Icc 0 b)) ∧
          MemLp (deriv e.x) 2 (volume.restrict (Icc 0 b))) ∧
        (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
          ∀ᵐ t ∂(volume.restrict (Icc 0 b)),
            e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) ∧
            e.w t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (e.x t)) ∧
        (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau →
          F (e.x t) = F x₀ - ∫ s in (0 : ℝ)..t, (e.v s + e.w s)) ∧
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → (t : EReal) < e.tau →
          ((ρ * ∫ r in s..t, ‖deriv e.x r‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (e.x t) ≤
            objFun φ₁ φ₂ (e.x s))} := (rfl)

@[simp] lemma mem_extSolSet_iff {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {U : Set E}
    {x₀ : E} {ρ : ℝ} {e : ExtSol E} :
    e ∈ extSolSet φ₁ φ₂ F U x₀ ρ ↔
      0 < e.tau ∧
      (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau → e.x t ∈ U) ∧
      e.x 0 = x₀ ∧
      (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau → ODE.IsAbsolutelyContinuousOn e.x 0 b) ∧
      (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau →
        objFun φ₁ φ₂ (e.x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (e.x t) ≠ ⊤) ∧
      (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
        ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (e.x t)).toReal) 0 b) ∧
      (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
        MemLp e.v 2 (volume.restrict (Icc 0 b)) ∧
        MemLp e.w 2 (volume.restrict (Icc 0 b)) ∧
        MemLp (deriv e.x) 2 (volume.restrict (Icc 0 b))) ∧
      (∀ b : ℝ, 0 ≤ b → (b : EReal) < e.tau →
        ∀ᵐ t ∂(volume.restrict (Icc 0 b)),
          e.v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (e.x t) ∧
          e.w t ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (e.x t)) ∧
      (∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau →
        F (e.x t) = F x₀ - ∫ s in (0 : ℝ)..t, (e.v s + e.w s)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → (t : EReal) < e.tau →
        ((ρ * ∫ r in s..t, ‖deriv e.x r‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (e.x t) ≤
          objFun φ₁ φ₂ (e.x s)) := (Iff.rfl)

section
variable {E : Type*}

/-- Extension preorder `e₁ ≺ e₂` on `ExtSol E` (`arXiv:2412.05952`, Appendix A). -/
def extSolRel (e₁ e₂ : ExtSol E) : Prop :=
  e₁.tau ≤ e₂.tau ∧
    ∀ t : ℝ, 0 ≤ t → (t : EReal) < e₁.tau →
      e₂.x t = e₁.x t ∧ e₂.v t = e₁.v t ∧ e₂.w t = e₁.w t

lemma extSolRel_def (e₁ e₂ : ExtSol E) :
    extSolRel e₁ e₂ =
      (e₁.tau ≤ e₂.tau ∧
        ∀ t : ℝ, 0 ≤ t → (t : EReal) < e₁.tau →
          e₂.x t = e₁.x t ∧ e₂.v t = e₁.v t ∧ e₂.w t = e₁.w t) := (rfl)

@[simp] lemma extSolRel_iff {e₁ e₂ : ExtSol E} :
    extSolRel e₁ e₂ ↔
      e₁.tau ≤ e₂.tau ∧
        ∀ t : ℝ, 0 ≤ t → (t : EReal) < e₁.tau →
          e₂.x t = e₁.x t ∧ e₂.v t = e₁.v t ∧ e₂.w t = e₁.w t := (Iff.rfl)

instance : Preorder (ExtSol E) where
  le := extSolRel
  le_refl _ := extSolRel_iff.2 ⟨le_rfl, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  le_trans _ _ _ h₁₂ h₂₃ := extSolRel_iff.2 <| by
    refine ⟨h₁₂.1.trans h₂₃.1, fun t ht hlt ↦ ?_⟩
    obtain ⟨hx1, hv1, hw1⟩ := h₁₂.2 t ht hlt
    obtain ⟨hx2, hv2, hw2⟩ := h₂₃.2 t ht (hlt.trans_le h₁₂.1)
    exact ⟨hx2.trans hx1, hv2.trans hv1, hw2.trans hw1⟩

@[simp] lemma extSol_le_iff {e₁ e₂ : ExtSol E} : e₁ ≤ e₂ ↔ extSolRel e₁ e₂ := (Iff.rfl)

end

/-- **Proposition `Prop_Maximal`**:
Provided `extSolSet φ₁ φ₂ F U x₀ ρ` is nonempty, it admits a maximal element under `extSolRel`. -/
theorem prop_maximal {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {U : Set E}
    {x₀ : E} {ρ : ℝ} (hne : (extSolSet φ₁ φ₂ F U x₀ ρ).Nonempty) :
    ∃ m ∈ extSolSet φ₁ φ₂ F U x₀ ρ,
      ∀ m' ∈ extSolSet φ₁ φ₂ F U x₀ ρ, extSolRel m m' → m'.tau ≤ m.tau := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  have hZorn := zorn_le_nonempty₀ (extSolSet φ₁ φ₂ F U x₀ ρ) (fun c hc hc_chain y hy ↦ ?_) e₀ he₀
  · rcases hZorn with ⟨m, _, hm_mem, hm_max⟩
    exact ⟨m, hm_mem, fun m' hm' hrel ↦ (hm_max hm' hrel).1⟩
  · set tau_sup : EReal := sSup (ExtSol.tau '' c)
    have hy_tau_le : y.tau ≤ tau_sup := le_sSup (mem_image_of_mem ExtSol.tau hy)
    have htau_pos : 0 < tau_sup := (hc hy).1.trans_le hy_tau_le
    have hex : ∀ t : ℝ, (t : EReal) < tau_sup → ∃ e ∈ c, (t : EReal) < e.tau := by
      intro t ht
      obtain ⟨a, ⟨e, he, rfl⟩, hta⟩ := lt_sSup_iff.1 ht
      exact ⟨e, he, hta⟩
    let x_sup (t : ℝ) : E :=
      if h : 0 ≤ t ∧ (t : EReal) < tau_sup then (Classical.choose (hex t h.2)).x t else x₀
    let v_sup (t : ℝ) : E :=
      if h : 0 ≤ t ∧ (t : EReal) < tau_sup then (Classical.choose (hex t h.2)).v t else 0
    let w_sup (t : ℝ) : E :=
      if h : 0 ≤ t ∧ (t : EReal) < tau_sup then (Classical.choose (hex t h.2)).w t else 0
    have h_agree : ∀ e ∈ c, ∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau →
        x_sup t = e.x t ∧ v_sup t = e.v t ∧ w_sup t = e.w t := by
      intro e he t ht hlt_e
      have hlt_sup : (t : EReal) < tau_sup :=
        hlt_e.trans_le (le_sSup (mem_image_of_mem ExtSol.tau he))
      set e' : ExtSol E := Classical.choose (hex t hlt_sup)
      have he' : e' ∈ c := (Classical.choose_spec (hex t hlt_sup)).1
      have hlt_e' : (t : EReal) < e'.tau := (Classical.choose_spec (hex t hlt_sup)).2
      have hx_s : x_sup t = e'.x t := by
        dsimp [x_sup]; split_ifs with h <;> [rfl; exact absurd ⟨ht, hlt_sup⟩ h]
      have hv_s : v_sup t = e'.v t := by
        dsimp [v_sup]; split_ifs with h <;> [rfl; exact absurd ⟨ht, hlt_sup⟩ h]
      have hw_s : w_sup t = e'.w t := by
        dsimp [w_sup]; split_ifs with h <;> [rfl; exact absurd ⟨ht, hlt_sup⟩ h]
      rw [hx_s, hv_s, hw_s]
      rcases hc_chain.total he' he with hle | hle
      · obtain ⟨hx, hv, hw⟩ := (extSol_le_iff.1 hle).2 t ht hlt_e'
        exact ⟨hx.symm, hv.symm, hw.symm⟩
      · exact (extSol_le_iff.1 hle).2 t ht hlt_e
    have hub_mem : (⟨x_sup, v_sup, w_sup, tau_sup⟩ : ExtSol E) ∈ extSolSet φ₁ φ₂ F U x₀ ρ := by
      refine mem_extSolSet_iff.2 ⟨htau_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht hlt
        obtain ⟨e, he, hlt_e⟩ := hex t hlt
        dsimp only
        rw [(h_agree e he t ht hlt_e).1]
        exact (hc he).2.1 t ht hlt_e
      · have h0_lt : (0 : EReal) < y.tau := (hc hy).1
        dsimp only
        rw [(h_agree y hy 0 le_rfl h0_lt).1]
        exact (hc hy).2.2.1
      · intro b hb hbt
        obtain ⟨e, he, hbe⟩ := hex b hbt
        obtain ⟨u, hu_int, hu_rep⟩ := (hc he).2.2.2.1 b hb hbe
        refine ⟨u, hu_int, fun t ht ↦ ?_⟩
        have hlt_t : (t : EReal) < e.tau := (EReal.coe_le_coe_iff.2 ht.2).trans_lt hbe
        have hlt_0 : (0 : EReal) < e.tau := (hc he).1
        dsimp only
        rw [(h_agree e he t ht.1 hlt_t).1, (h_agree e he 0 le_rfl hlt_0).1]
        exact hu_rep t ht
      · intro t ht hlt
        obtain ⟨e, he, hlt_e⟩ := hex t hlt
        dsimp only
        rw [(h_agree e he t ht hlt_e).1]
        exact (hc he).2.2.2.2.1 t ht hlt_e
      · intro b hb hbt
        obtain ⟨e, he, hbe⟩ := hex b hbt
        obtain ⟨u, hu_int, hu_rep⟩ := (hc he).2.2.2.2.2.1 b hb hbe
        refine ⟨u, hu_int, fun t ht ↦ ?_⟩
        have hlt_t : (t : EReal) < e.tau := (EReal.coe_le_coe_iff.2 ht.2).trans_lt hbe
        have hlt_0 : (0 : EReal) < e.tau := (hc he).1
        dsimp only
        rw [(h_agree e he t ht.1 hlt_t).1, (h_agree e he 0 le_rfl hlt_0).1]
        exact hu_rep t ht
      · intro b hb hbt
        obtain ⟨e, he, hbe⟩ := hex b hbt
        obtain ⟨hlpv, hlpw, hlpdx⟩ := (hc he).2.2.2.2.2.2.1 b hb hbe
        have hae_eq : ∀ᵐ t ∂(volume.restrict (Icc 0 b)),
            e.v t = v_sup t ∧ e.w t = w_sup t := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have hlt_t : (t : EReal) < e.tau := (EReal.coe_le_coe_iff.2 ht.2).trans_lt hbe
          have hag := h_agree e he t ht.1 hlt_t
          exact ⟨hag.2.1.symm, hag.2.2.symm⟩
        have hae_dx : ∀ᵐ t ∂(volume.restrict (Icc 0 b)), deriv e.x t = deriv x_sup t := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hev : e.x =ᶠ[𝓝 t] x_sup := by
            filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
            have hlt_s : (s : EReal) < e.tau :=
              (EReal.coe_le_coe_iff.2 hs.2.le).trans_lt hbe
            exact (h_agree e he s hs.1.le hlt_s).1.symm
          exact hev.deriv_eq
        exact ⟨hlpv.ae_eq (hae_eq.mono fun _ h ↦ h.1),
          hlpw.ae_eq (hae_eq.mono fun _ h ↦ h.2), hlpdx.ae_eq hae_dx⟩
      · intro b hb hbt
        obtain ⟨e, he, hbe⟩ := hex b hbt
        have hsub := (hc he).2.2.2.2.2.2.2.1 b hb hbe
        filter_upwards [hsub, ae_restrict_mem measurableSet_Icc] with t ht_sub ht
        have hlt_t : (t : EReal) < e.tau := (EReal.coe_le_coe_iff.2 ht.2).trans_lt hbe
        obtain ⟨hx, hv, hw⟩ := h_agree e he t ht.1 hlt_t
        rwa [hx, hv, hw]
      · intro t ht hlt
        obtain ⟨e, he, hlt_e⟩ := hex t hlt
        have heq := (hc he).2.2.2.2.2.2.2.2.1 t ht hlt_e
        dsimp only
        rw [(h_agree e he t ht hlt_e).1, heq]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs
        have hlt_s : (s : EReal) < e.tau := (EReal.coe_le_coe_iff.2 hs.2).trans_lt hlt_e
        obtain ⟨_, hv, hw⟩ := h_agree e he s hs.1 hlt_s
        rw [hv, hw]
      · intro s t hs hst hlt
        obtain ⟨e, he, hlt_e⟩ := hex t hlt
        have hdesc := (hc he).2.2.2.2.2.2.2.2.2 s t hs hst hlt_e
        have hlt_s : (s : EReal) < e.tau := (EReal.coe_le_coe_iff.2 hst).trans_lt hlt_e
        have hint_eq : ∫ r in s..t, ‖deriv x_sup r‖ ^ 2 = ∫ r in s..t, ‖deriv e.x r‖ ^ 2 := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne_t : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff, measure_singleton]
          filter_upwards [hne_t] with r hrt hr_uIoc
          rw [uIoc_of_le hst] at hr_uIoc
          have hr_Ioo : r ∈ Ioo s t := ⟨hr_uIoc.1, hr_uIoc.2.lt_of_ne hrt⟩
          have hev : x_sup =ᶠ[𝓝 r] e.x := by
            filter_upwards [Ioo_mem_nhds hr_Ioo.1 hr_Ioo.2] with u hu
            have hlt_u : (u : EReal) < e.tau :=
              (EReal.coe_le_coe_iff.2 hu.2.le).trans_lt hlt_e
            exact (h_agree e he u (hs.trans hu.1.le) hlt_u).1
          rw [hev.deriv_eq]
        dsimp only
        rw [hint_eq, (h_agree e he t (hs.trans hst) hlt_e).1, (h_agree e he s hs hlt_s).1]
        exact hdesc
    refine ⟨⟨x_sup, v_sup, w_sup, tau_sup⟩, hub_mem,
      fun z hz ↦ extSol_le_iff.2 (extSolRel_iff.2 ⟨?_, ?_⟩)⟩
    · exact le_sSup (mem_image_of_mem ExtSol.tau hz)
    · intro t ht hlt_z
      exact h_agree z hz t ht hlt_z

end MaximalElement

section ExampleNonunique

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  constructor
  · rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      have h1 : min c d ≤ c := min_le_left c d
      have h2 : c - a ≤ |a - c| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [le_max_left |a - c| |b - d|]
    · rw [min_eq_right hba]
      have h1 : min c d ≤ d := min_le_right c d
      have h2 : d - b ≤ |b - d| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [le_max_right |a - c| |b - d|]
  · rcases le_total c d with hcd | hdc
    · rw [min_eq_left hcd]
      have h1 : min a b ≤ a := min_le_left a b
      have h2 : a - c ≤ |a - c| := le_abs_self _
      linarith [le_max_left |a - c| |b - d|]
    · rw [min_eq_right hdc]
      have h1 : min a b ≤ b := min_le_right a b
      have h2 : b - d ≤ |b - d| := le_abs_self _
      linarith [le_max_right |a - c| |b - d|]

private lemma graphicalDerivSingle_id (z u : ℝ) :
    graphicalDerivSingle (fun y : ℝ ↦ y) z u = {u} := by
  have hLip : ∃ L : ℝ≥0, ∃ V ∈ 𝓝 ((fun t : ℝ ↦ z + t • u) 0),
      LipschitzOnWith L (fun y : ℝ ↦ y) V :=
    ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩
  have hx : HasDerivAt (fun t : ℝ ↦ z + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hFx : HasDerivAt ((fun y : ℝ ↦ y) ∘ fun t : ℝ ↦ z + t • u) u 0 := hx
  simpa [graphicalDerivSingle_def] using
    graphicalDerivSingle_comp_hasDerivAt (F := fun y : ℝ ↦ y) (x := fun t : ℝ ↦ z + t • u)
      hLip hx hFx

/-- **Example (Section 3, `ex_article.tex:398–399`)**:
On `E = ℝ`, `Ω = univ`, `F = id`, `φ₁ ≡ 0`, `φ₂(x) = min(|x - 1|, |x + 1|)`, `x₀ = 0`, all
assumptions of Theorem `main_theorem_prox_reg` hold (`StandingAssumptions`, `1`-lower-definiteness
of `DF`, and linear growth from below), yet `x₁(t) = -min(max t 0, 1)` and
`x₂(t) = min(max t 0, 1)` are two distinct solutions of `(3.1)`. -/
theorem example_nonunique :
    let φ₁ : ℝ → EReal := fun _ ↦ 0
    let φ₂ : ℝ → ℝ := fun x ↦ min |x - 1| |x + 1|
    let F : ℝ → ℝ := id
    let Ω : Set ℝ := Set.univ
    let x₀ : ℝ := 0
    let x₁ : ℝ → ℝ := fun t ↦ -min (max t 0) 1
    let x₂ : ℝ → ℝ := fun t ↦ min (max t 0) 1
    StandingAssumptions φ₁ φ₂ F x₀ Ω ∧
      IsLowerDefiniteOn F Ω 1 ∧
      (∃ α > (0 : ℝ), ∀ x ∈ Ω, ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ φ₂ x) ∧
      IsNewtonSolution φ₁ φ₂ F x₀ x₁ ∧
      IsNewtonSolution φ₁ φ₂ F x₀ x₂ ∧
      x₁ ≠ x₂ := by
  intro φ₁ φ₂ F Ω x₀ x₁ x₂
  have hφ₂_lip : LipschitzWith 1 φ₂ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have h1 : |x - 1 - (y - 1)| ≤ |x - y| := by ring_nf; rfl
    have h2 : |x + 1 - (y + 1)| ≤ |x - y| := by ring_nf; rfl
    calc abs (min |x - 1| |x + 1| - min |y - 1| |y + 1|)
        ≤ max (abs (|x - 1| - |y - 1|)) (abs (|x + 1| - |y + 1|)) :=
          abs_min_sub_min_le _ _ _ _
      _ ≤ max |x - 1 - (y - 1)| |x + 1 - (y + 1)| :=
          max_le_max (abs_abs_sub_abs_le _ _) (abs_abs_sub_abs_le _ _)
      _ ≤ |x - y| := max_le h1 h2
  have hsub_zero : ∀ z : ℝ, VariationalAnalysis.innerErealClarkeSubdiff φ₁ z = {0} := fun z ↦ by
    change VariationalAnalysis.innerErealClarkeSubdiff (fun u : ℝ ↦ ((0 : ℝ → ℝ) u : EReal)) z =
      {0}
    have h0_lip : VariationalAnalysis.IsLocallyLipschitzAt (0 : ℝ → ℝ) z :=
      ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
    rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff h0_lip,
      VariationalAnalysis.clarkeGradSubdiff_zero]
  have hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω := by
    refine standingAssumptions_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, lowerSemicontinuous_const,
      hφ₂_lip.continuous.lowerSemicontinuous, ?_,
      isOpen_univ, subset_univ _, ?_,
      isLocallyLipschitzOn_iff.2 fun x _ ↦ ⟨1, univ, univ_mem, hφ₂_lip.lipschitzOnWith⟩,
      isLocallyLipschitzOn_iff.2 fun x _ ↦ ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩⟩
    · simp only [objFun_apply, φ₁, x₀, zero_add]
      exact EReal.coe_ne_top _
    · rw [isPlrOn_iff]
      intro x _
      rw [isPlrAt_iff]
      refine ⟨0, isPlrAtWith_iff.2 ⟨le_rfl, 1, zero_lt_one, fun _ _ ↦ EReal.zero_ne_bot,
        fun z _ ↦ (lowerSemicontinuous_const : LowerSemicontinuous φ₁).lowerSemicontinuousAt z,
        fun z _ ζ hζ y _ ↦ ?_⟩⟩
      rw [hsub_zero z, mem_singleton_iff] at hζ
      subst hζ
      simp [φ₁]
  have hld : IsLowerDefiniteOn F Ω 1 := by
    rw [isLowerDefiniteOn_iff]
    intro x _ u d hd
    have hgd : graphicalDerivSingle F x u = {u} := graphicalDerivSingle_id x u
    rw [hgd, mem_singleton_iff] at hd
    subst hd
    simp [sq]
  have hlg : ∃ α > (0 : ℝ), ∀ x ∈ Ω, ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ φ₂ x := by
    refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    have hnn : 0 ≤ φ₂ x := le_min (abs_nonneg _) (abs_nonneg _)
    have hle : -(1 : ℝ) * (‖x‖ + 1) ≤ φ₂ x := by linarith [norm_nonneg x]
    simpa [objFun_apply, φ₁] using EReal.coe_le_coe_iff.2 hle
  let w₁ : ℝ → ℝ := fun t ↦ if t < 1 then 1 else 0
  let w₂ : ℝ → ℝ := fun t ↦ -w₁ t
  have hw₁_lp : ∀ b ≥ (0 : ℝ), MemLp w₁ 2 (volume.restrict (Icc 0 b)) := fun b _ ↦ by
    have : Fact (volume (Icc (0 : ℝ) b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun t ↦ ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    · dsimp [w₁]; split_ifs <;> norm_num
  have hw₂_lp : ∀ b ≥ (0 : ℝ), MemLp w₂ 2 (volume.restrict (Icc 0 b)) :=
    fun b hb ↦ (hw₁_lp b hb).neg
  have hw₁_int : ∀ b ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ -w₁ s) volume 0 b := fun b hb ↦ by
    have : Fact (volume (Icc (0 : ℝ) b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact ((hw₁_lp b hb).integrable (by norm_num)).neg.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hw₂_int : ∀ b ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ -w₂ s) volume 0 b :=
    fun b hb ↦ (hw₁_int b hb).neg
  have hint_w₁ : ∀ t ≥ (0 : ℝ), ∫ s in (0 : ℝ)..t, (-w₁ s) = x₁ t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hcongr : ∫ s in (0 : ℝ)..t, (-w₁ s) = ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
        filter_upwards [hne1] with s hs1 hs_uIoc
        rw [uIoc_of_le ht] at hs_uIoc
        have hs_lt : s < 1 := lt_of_le_of_ne (hs_uIoc.2.trans ht1) hs1
        simp [w₁, hs_lt]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg_one]
      simp [x₁, max_eq_left ht, min_eq_left ht1]
    · have ht1' : 1 < t := lt_of_not_ge ht1
      have hmem1 : (1 : ℝ) ∈ uIcc 0 t := mem_uIcc.2 (Or.inl ⟨zero_le_one, ht1'.le⟩)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1)
        (c := t) ((hw₁_int t ht).mono_set (uIcc_subset_uIcc_left hmem1))
        ((hw₁_int t ht).mono_set (uIcc_subset_uIcc_right hmem1))
      have hfirst : ∫ s in (0 : ℝ)..1, (-w₁ s) = -1 := by
        have hcongr : ∫ s in (0 : ℝ)..1, (-w₁ s) = ∫ _ in (0 : ℝ)..1, (-1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
          filter_upwards [hne1] with s hs1 hs_uIoc
          rw [uIoc_of_le zero_le_one] at hs_uIoc
          simp [w₁, hs_uIoc.2.lt_of_ne hs1]
        rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg_one]
      have hsec : ∫ s in (1 : ℝ)..t, (-w₁ s) = 0 := by
        have hcongr : ∫ s in (1 : ℝ)..t, (-w₁ s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le ht1'.le] at hs
          simp [w₁, not_lt.2 hs.1.le]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [← hsplit, hfirst, hsec, add_zero]
      simp [x₁, max_eq_left ht, min_eq_right ht1'.le]
  have hint_w₂ : ∀ t ≥ (0 : ℝ), ∫ s in (0 : ℝ)..t, (-w₂ s) = x₂ t := by
    intro t ht
    change ∫ s in (0 : ℝ)..t, -(-w₁ s) = x₂ t
    rw [intervalIntegral.integral_neg, hint_w₁ t ht]
    dsimp [x₁, x₂]
    ring
  have hx₁_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x₁ 0 b := fun b hb ↦
    ⟨fun s ↦ -w₁ s, hw₁_int b hb, fun t ht ↦ by
      rw [hint_w₁ t ht.1, show x₁ 0 = 0 by simp [x₁], zero_add]⟩
  have hx₂_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x₂ 0 b := fun b hb ↦
    ⟨fun s ↦ -w₂ s, hw₂_int b hb, fun t ht ↦ by
      rw [hint_w₂ t ht.1, show x₂ 0 = 0 by simp [x₂], zero_add]⟩
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  have hsol₁ : IsNewtonSolution φ₁ φ₂ F x₀ x₁ := by
    refine equivalence_prop_of_integral (v₁ := (0 : ℝ → ℝ)) (v₂ := w₁) hstand.lipF
      (by simp [x₁, x₀]) hx₁_ac (fun _ _ ↦ trivial)
      (fun b hb ↦ ⟨(MemLp.zero : MemLp (0 : ℝ → ℝ) 2 _), hw₁_lp b hb⟩) ?_
      fun t ht ↦ by simpa [F, x₀] using (hint_w₁ t ht).symm
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae hne0, ae_restrict_of_ae hne1] with t ht ht0 ht1
    refine ⟨by rw [hsub_zero]; exact mem_singleton _, ?_⟩
    rcases lt_or_gt_of_ne ht1 with ht_lt | ht_gt
    · have ht_pos : 0 < t := (Set.mem_Ici.1 ht).lt_of_ne' ht0
      have hx₁_eq : x₁ t = -t := by simp [x₁, max_eq_left ht_pos.le, min_eq_left ht_lt.le]
      have hnhds : Ioo (-1 : ℝ) 0 ∈ 𝓝 (-t) := Ioo_mem_nhds (by linarith) (by linarith)
      have hderiv_ev : ∀ᶠ y in 𝓝 (-t), HasFDerivAt φ₂ (innerSL ℝ (1 : ℝ)) y := by
        filter_upwards [hnhds] with y hy
        have hfg : φ₂ =ᶠ[𝓝 y] (fun z : ℝ ↦ z + 1) := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
          dsimp [φ₂]
          rw [abs_of_neg (by linarith [hz.2]), abs_of_pos (by linarith [hz.1]),
            min_eq_right (by linarith [hz.2])]
        have hd : HasFDerivAt (fun z : ℝ ↦ z + 1) (innerSL ℝ (1 : ℝ)) y := by
          have h1 : HasFDerivAt (fun z : ℝ ↦ z + 1) (ContinuousLinearMap.id ℝ ℝ) y :=
            (hasFDerivAt_id y).add_const (1 : ℝ)
          rwa [show ContinuousLinearMap.id ℝ ℝ = innerSL ℝ (1 : ℝ) from by ext; simp] at h1
        exact hd.congr_of_eventuallyEq hfg
      have hsub : VariationalAnalysis.clarkeGradSubdiff φ₂ (x₁ t) = {1} := by
        rw [hx₁_eq]
        exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hderiv_ev
          continuousAt_const
      dsimp [w₁]
      split_ifs with hlt
      · rw [hsub]; exact mem_singleton _
      · exact absurd ht_lt hlt
    · have hx₁_eq : x₁ t = -1 := by simp [x₁, max_eq_left (by linarith : 0 ≤ t),
        min_eq_right ht_gt.le]
      have hmin : IsLocalMin φ₂ (-1) := Eventually.of_forall fun y ↦ by
        have h0 : φ₂ (-1) = 0 := by simp [φ₂]
        rw [h0]; exact le_min (abs_nonneg _) (abs_nonneg _)
      dsimp [w₁]
      split_ifs with hlt
      · exact absurd hlt (not_lt.2 ht_gt.le)
      · rw [hx₁_eq]; exact VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hmin
  have hsol₂ : IsNewtonSolution φ₁ φ₂ F x₀ x₂ := by
    refine equivalence_prop_of_integral (v₁ := (0 : ℝ → ℝ)) (v₂ := w₂) hstand.lipF
      (by simp [x₂, x₀]) hx₂_ac (fun _ _ ↦ trivial)
      (fun b hb ↦ ⟨(MemLp.zero : MemLp (0 : ℝ → ℝ) 2 _), hw₂_lp b hb⟩) ?_
      fun t ht ↦ by simpa [F, x₀] using (hint_w₂ t ht).symm
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae hne0, ae_restrict_of_ae hne1] with t ht ht0 ht1
    refine ⟨by rw [hsub_zero]; exact mem_singleton _, ?_⟩
    rcases lt_or_gt_of_ne ht1 with ht_lt | ht_gt
    · have ht_pos : 0 < t := (Set.mem_Ici.1 ht).lt_of_ne' ht0
      have hx₂_eq : x₂ t = t := by simp [x₂, max_eq_left ht_pos.le, min_eq_left ht_lt.le]
      have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht_pos ht_lt
      have hderiv_ev : ∀ᶠ y in 𝓝 t, HasFDerivAt φ₂ (innerSL ℝ (-1 : ℝ)) y := by
        filter_upwards [hnhds] with y hy
        have hfg : φ₂ =ᶠ[𝓝 y] (fun z : ℝ ↦ 1 - z) := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
          dsimp [φ₂]
          rw [abs_of_neg (by linarith [hz.2]), abs_of_pos (by linarith [hz.1]),
            min_eq_left (by linarith [hz.1])]
          ring
        have hd : HasFDerivAt (fun z : ℝ ↦ 1 - z) (innerSL ℝ (-1 : ℝ)) y := by
          have h1 : HasFDerivAt (fun z : ℝ ↦ 1 - z)
              ((0 : ℝ →L[ℝ] ℝ) - ContinuousLinearMap.id ℝ ℝ) y :=
            (hasFDerivAt_const (1 : ℝ) y).sub (hasFDerivAt_id y)
          rwa [show (0 : ℝ →L[ℝ] ℝ) - ContinuousLinearMap.id ℝ ℝ = innerSL ℝ (-1 : ℝ) from by
            ext; simp] at h1
        exact hd.congr_of_eventuallyEq hfg
      have hsub : VariationalAnalysis.clarkeGradSubdiff φ₂ (x₂ t) = {-1} := by
        rw [hx₂_eq]
        exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hderiv_ev
          continuousAt_const
      dsimp [w₂, w₁]
      split_ifs with hlt
      · rw [hsub]; norm_num
      · exact absurd ht_lt hlt
    · have hx₂_eq : x₂ t = 1 := by simp [x₂, max_eq_left (by linarith : 0 ≤ t),
        min_eq_right ht_gt.le]
      have hmin : IsLocalMin φ₂ 1 := Eventually.of_forall fun y ↦ by
        have h0 : φ₂ 1 = 0 := by simp [φ₂]
        rw [h0]; exact le_min (abs_nonneg _) (abs_nonneg _)
      dsimp [w₂, w₁]
      split_ifs with hlt
      · exact absurd hlt (not_lt.2 ht_gt.le)
      · rw [hx₂_eq, neg_zero]
        exact VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hmin
  have hne : x₁ ≠ x₂ := by
    intro h
    have h1 := congrFun h 1
    norm_num [x₁, x₂] at h1
  exact ⟨hstand, hld, hlg, hsol₁, hsol₂, hne⟩

end ExampleNonunique

end Papers.arxiv_2412_05952
