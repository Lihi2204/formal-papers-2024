module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.NodalStability

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Clément Quasi-Interpolation, Balancing Sequences, and Discrete Recovery

Formalization of the Clément quasi-interpolant `I_{C_{h(\ell)}}`, element-localized Clément–Lagrange
Lipschitz bounds, the mollifier-balancing parameter `\delta_\ell`, and Case 1 (`H^2` neural network)
and Case 2 (Lipschitz / ReLU neural network) discrete recovery sequences from Section 2.2 (lines
1043, 1166–1293) of `DeepRitz_FE.tex` (`arXiv:2409.08362v1`).

## Main declarations

- Clément quasi-interpolant (`L1225–L1289`): `clementNodeAvg`, `clementInterp`, `clementInterpW1p`,
  `abs_clementNodeAvg_sub_eval_le`, `ClementCellCover`,
  `norm_gradient_clementInterpW1p_sub_interpW1p_le`, `norm_gradient_sub_interp_le_clement_split`.
- Balancing & recovery (`L1043`, `L1166–L1293`): `tendsto_hMin_rpow_mul_betaInf_zero`,
  `exists_delta_balancing_sequence`, `HasDiscreteRecoveryAt`, `HasDiscreteRecoveryAll`,
  `tendsto_setIntegral_interp_mul_of_tendsto_value`,
  `tendsto_feDeepRitzEnergy_of_tendsto_interpW1p`, `HasBoundaryCutoffBound`,
  `HasCoherentH2NNTestApprox`, `hasDiscreteRecoveryAll_case1`, `HasCoherentLipNNTestApprox`,
  `hasDiscreteRecoveryAll_case2`.

## Source correspondence

- Section 2.2 (`L1043`, `L1166–L1293`, `\eqref{smoothNN}`, `\eqref{prooflimsupeq2}`,
  `\eqref{non_smoothNN_1}`–`\eqref{non_smoothNN_4}`): `clementInterpW1p`,
  `norm_gradient_clementInterpW1p_sub_interpW1p_le`, `exists_delta_balancing_sequence`,
  `hasDiscreteRecoveryAll_case1`, `hasDiscreteRecoveryAll_case2`.

## Formalization notes

See `Papers/arxiv-2409.08362/Errata.lean` for the retained `\|\nabla(w_{\ell,\delta} - w_\delta)\|`
term in `\eqref{non_smoothNN_1}` (`L1238–L1240`).
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Clément Quasi-Interpolant and Nodal Oscillation (Section 2.2, L1225–L1274) -/

section ClementInterpolant

variable {d numDof : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- Clément nodal patch average `\overline{g}(z) = |K_z|^{-1} \int_{K_z} g(y) dy` (`L1226`). -/
noncomputable def clementNodeAvg {S : LagrangeFESpace d numDof}
    (supp : NodalSupportFamily S Omega) (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin numDof) : ℝ :=
  (volume (supp.supp i)).toReal⁻¹ * ∫ y in supp.supp i, g y

/-- Definitional expansion of `clementNodeAvg`. -/
lemma clementNodeAvg_def {S : LagrangeFESpace d numDof} (supp : NodalSupportFamily S Omega)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin numDof) :
    clementNodeAvg supp g i = (volume (supp.supp i)).toReal⁻¹ * ∫ y in supp.supp i, g y := by rfl

/-- Pointwise Clément quasi-interpolant `\sum_{z} \overline{g}(z) \Phi_z(x)` (`L1226`). -/
noncomputable def clementInterp (S : LagrangeFESpace d numDof) (supp : NodalSupportFamily S Omega)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin numDof, clementNodeAvg supp g i * S.basis i x

/-- Definitional expansion of `clementInterp`. -/
lemma clementInterp_def (S : LagrangeFESpace d numDof) (supp : NodalSupportFamily S Omega)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    clementInterp S supp g x = ∑ i : Fin numDof, clementNodeAvg supp g i * S.basis i x := by rfl

/-- Every Clément quasi-interpolant `clementInterp S supp g` belongs to `S.space`. -/
theorem clementInterp_mem_space (S : LagrangeFESpace d numDof) (supp : NodalSupportFamily S Omega)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : clementInterp S supp g ∈ S.space := by
  rw [show clementInterp S supp g = ∑ i : Fin numDof, clementNodeAvg supp g i • S.basis i from
    funext fun x ↦ by simp [clementInterp_def, Finset.sum_apply, Pi.smul_apply]]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (S.basis_mem_space i)

section ClementSobolev

variable (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  (S : LagrangeFESpace d numDof)
  (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  (supp : NodalSupportFamily S Omega) (g : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Clément quasi-interpolant `I_{C_h} g` embedded into `W^{1,2}(\Omega)`. -/
noncomputable def clementInterpW1p : TauCeti.W1p volume Omega 2 :=
  ∑ i : Fin numDof, clementNodeAvg supp g i • S.basisW1p hOmega hLip i

/-- Definitional expansion of `clementInterpW1p`. -/
lemma clementInterpW1p_def :
    clementInterpW1p hOmega S hLip supp g =
      ∑ i : Fin numDof, clementNodeAvg supp g i • S.basisW1p hOmega hLip i := by rfl

/-- Almost-everywhere agreement of `W1p.value (clementInterpW1p ...)` with `clementInterp`. -/
@[simp]
theorem value_clementInterpW1p_ae :
    (TauCeti.W1p.value (clementInterpW1p hOmega S hLip supp g) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      clementInterp S supp g := by
  have hsum := TauCeti.W1p.value_finsetSum_ae Finset.univ
    (fun i : Fin numDof ↦ clementNodeAvg supp g i • S.basisW1p hOmega hLip i)
  have hbasis : ∀ i : Fin numDof, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (clementNodeAvg supp g i • S.basisW1p hOmega hLip i) x =
        clementNodeAvg supp g i * S.basis i x := fun i ↦ by
    filter_upwards [TauCeti.W1p.value_smul_ae (clementNodeAvg supp g i) (S.basisW1p hOmega hLip i),
      value_w1pOfLipschitzOn_ae hOmega (hLip i).choose_spec] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, LagrangeFESpace.basisW1p_def, hx2]
  rw [Filter.EventuallyEq]
  filter_upwards [(Filter.eventually_all.mpr hbasis).and hsum] with x ⟨hxB, hxS⟩
  rw [clementInterpW1p_def, hxS, clementInterp_def]
  exact Finset.sum_congr rfl fun i _ ↦ hxB i

/-- Weak gradient expansion of `clementInterpW1p` along the nodal basis. -/
theorem gradient_clementInterpW1p :
    TauCeti.W1p.gradient (clementInterpW1p hOmega S hLip supp g) =
      ∑ i : Fin numDof,
        clementNodeAvg supp g i • TauCeti.W1p.gradient (S.basisW1p hOmega hLip i) := by
  rw [clementInterpW1p_def, ← TauCeti.W1p.gradientL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, TauCeti.W1p.gradientL_apply]

end ClementSobolev

/-- Nodal oscillation bound (`L1271–L1274`): `|\overline{g}(z) - g(z)| \le K \mathrm{diam}(K_z)`. -/
theorem abs_clementNodeAvg_sub_eval_le
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {S : LagrangeFESpace d numDof} {supp : NodalSupportFamily S Omega} {i : Fin numDof}
    (hmeas : MeasurableSet (supp.supp i)) (hvol : 0 < volume (supp.supp i))
    {K : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzOnWith K g (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    |clementNodeAvg supp g i - g (S.dofNode i)| ≤ (K : ℝ) * Metric.diam (supp.supp i) := by
  have hlt := (measure_mono (supp.supp_subset i)).trans_lt
    (hOmega.isCompact_closure.measure_lt_top (μ := volume))
  have hfin : IsFiniteMeasure (volume.restrict (supp.supp i)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hvPos : 0 < (volume (supp.supp i)).toReal := ENNReal.toReal_pos hvol.ne' hlt.ne
  have hIntG : IntegrableOn g (supp.supp i) volume :=
    memLp_one_iff_integrable.mp <| ContinuousOn.memLp_restrict_of_subset_isCompact
      hg.continuousOn hOmega.isCompact_closure hmeas (supp.supp_subset i) 1
  have hIntC : IntegrableOn (fun _ ↦ g (S.dofNode i)) (supp.supp i) volume := integrable_const _
  have hconst : (∫ _ in supp.supp i, g (S.dofNode i)) =
      (volume (supp.supp i)).toReal * g (S.dofNode i) := by simp [integral_const, Measure.real_def]
  have hdiff : clementNodeAvg supp g i - g (S.dofNode i) =
      (volume (supp.supp i)).toReal⁻¹ * ∫ y in supp.supp i, (g y - g (S.dofNode i)) := by
    symm
    rw [integral_sub hIntG hIntC, hconst, mul_sub, inv_mul_cancel_left₀ hvPos.ne',
      clementNodeAvg_def]
  have hbddS := hOmega.isCompact_closure.isBounded.subset (supp.supp_subset i)
  have hpt : ∀ y ∈ supp.supp i, |g y - g (S.dofNode i)| ≤ (K : ℝ) * Metric.diam (supp.supp i) :=
    fun y hy ↦ (Real.dist_eq (g y) _).symm.trans_le <|
      (hg.dist_le_mul y (supp.supp_subset i hy) _ (supp.supp_subset i (supp.dof_mem i))).trans
        (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbddS hy (supp.dof_mem i))
          K.coe_nonneg)
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hvPos)]
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hvPos.le)).trans <|
    (mul_le_mul_of_nonneg_left (setIntegral_mono_on (hIntG.sub hIntC).abs (integrable_const _)
      hmeas hpt) (inv_nonneg.mpr hvPos.le)).trans_eq
      (by simp [integral_const, Measure.real_def, inv_mul_cancel_left₀ hvPos.ne'])

end ClementInterpolant

/-! ### 2. Element-Localized Clément–Lagrange Lipschitz Bound (`\eqref{non_smoothNN_4}`) -/

section ClementCellEstimate

/-- Element-localized mesh cover for `\eqref{non_smoothNN_4}` (`L1264–L1289`). -/
structure ClementCellCover {d numDof : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (S : LagrangeFESpace d numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (supp : NodalSupportFamily S Omega) (numCells maxOverlap : ℕ) (C_inv : ℝ) where
  /-- Mesh cells `K \in \mathcal{T}_h`. -/
  cell : Fin numCells → Set (EuclideanSpace ℝ (Fin d))
  /-- Measurability of every mesh cell. -/
  measurableSet_cell : ∀ e, MeasurableSet (cell e)
  /-- Inclusion `K \subseteq \Omega` of every mesh cell. -/
  cell_subset : ∀ e, cell e ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d)))
  /-- Full-measure coverage of `\Omega` by the union of mesh cells. -/
  ae_mem_iUnion : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
    x ∈ ⋃ e : Fin numCells, cell e
  /-- Subadditive cell-volume control `\sum_K |K| \le |\Omega|`. -/
  sum_volume_le : ∑ e : Fin numCells, (volume (cell e)).toReal ≤
    (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal
  /-- Measurability of each nodal support patch `K_z`. -/
  supp_measurable : ∀ i, MeasurableSet (supp.supp i)
  /-- Positive Lebesgue measure `|K_z| > 0` of each nodal support patch. -/
  supp_volume_pos : ∀ i, 0 < volume (supp.supp i)
  /-- Active degrees of freedom `{z : K \subseteq K_z}` on cell `e`. -/
  active : Fin numCells → Finset (Fin numDof)
  /-- Uniform bound on active nodal basis functions per cell. -/
  card_active_le : ∀ e, (active e).card ≤ maxOverlap
  /-- Vanishing of `\nabla \Phi_i` a.e. on `cell e` when `i \notin active e`. -/
  grad_zero_outside : ∀ e i, i ∉ active e →
    ∀ᵐ x ∂volume.restrict (cell e), TauCeti.W1p.gradient (S.basisW1p hOmega hLip i) x = 0
  /-- Nonnegativity of `C_inv`. -/
  inv_nonneg : 0 ≤ C_inv
  /-- Local inverse scaling
  `\mathrm{diam}(K_i)^2 \int_K |\nabla \Phi_i|^2 \le C_{\mathrm{inv}}^2 |K|`. -/
  diam_grad_sq_le : ∀ e, ∀ i ∈ active e,
    (Metric.diam (supp.supp i)) ^ 2 *
      (∫ x in cell e, ‖TauCeti.W1p.gradient (S.basisW1p hOmega hLip i) x‖ ^ 2) ≤
    C_inv ^ 2 * (volume (cell e)).toReal

private lemma lp_coeFn_finset_sum_smul {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (G : ι → Lp F 2 μ) : ∀ᵐ x ∂μ, (∑ i ∈ s, c i • G i : Lp F 2 μ) x = ∑ i ∈ s, c i • G i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero F 2 μ).mono fun _ hx ↦ by simpa using hx
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • G a) (∑ i ∈ s, c i • G i),
      Lp.coeFn_smul (c a) (G a), ih] with x hadd hsmul hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsum]

/-- Clément–Lagrange Lipschitz commutant bound `\eqref{non_smoothNN_4}` (`L1264–L1289`). -/
theorem norm_gradient_clementInterpW1p_sub_interpW1p_le {d numDof numCells maxOverlap : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))}
    {S : LagrangeFESpace d numDof}
    {hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {supp : NodalSupportFamily S Omega} {C_inv : ℝ}
    (M : ClementCellCover hOmega S hLip supp numCells maxOverlap C_inv)
    {K : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzOnWith K g (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖TauCeti.W1p.gradient (clementInterpW1p hOmega S hLip supp g - S.interpW1p hOmega hLip g)‖ ≤
      (maxOverlap : ℝ) * C_inv * (K : ℝ) *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) := by
  let c : Fin numDof → ℝ := fun i ↦ clementNodeAvg supp g i - g (S.dofNode i)
  let G_i (i : Fin numDof) := TauCeti.W1p.gradient (S.basisW1p hOmega hLip i)
  let diffW1p := clementInterpW1p hOmega S hLip supp g - S.interpW1p hOmega hLip g
  let G := TauCeti.W1p.gradient diffW1p
  have hDiffEq : diffW1p = ∑ i : Fin numDof, c i • S.basisW1p hOmega hLip i := by
    simp only [diffW1p, c, clementInterpW1p_def, LagrangeFESpace.interpW1p_def,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  have hG_eq : G = ∑ i : Fin numDof, c i • G_i i := by
    dsimp only [G, G_i]; rw [← TauCeti.W1p.gradientL_apply, hDiffEq, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, TauCeti.W1p.gradientL_apply]
  have hG_aeO := hG_eq ▸ lp_coeFn_finset_sum_smul Finset.univ c G_i
  have hIntO : Integrable (fun x ↦ ‖G x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) G G
  have hCover : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖G x‖ ^ 2) ≤
      ∑ e : Fin numCells, ∫ x in M.cell e, ‖G x‖ ^ 2 := by
    have hIndInt (e : Fin numCells) := hIntO.indicator (M.measurableSet_cell e)
    have hle : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖G x‖ ^ 2) ≤
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          ∑ e : Fin numCells, (M.cell e).indicator (fun y ↦ ‖G y‖ ^ 2) x := by
      refine integral_mono_ae hIntO (integrable_finsetSum Finset.univ fun e _ ↦ hIndInt e) ?_
      filter_upwards [M.ae_mem_iUnion] with x hx
      obtain ⟨e₀, he₀⟩ := mem_iUnion.mp hx
      rw [(indicator_of_mem he₀ (fun y ↦ ‖G y‖ ^ 2)).symm]
      exact Finset.single_le_sum (fun e _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
        (Finset.mem_univ e₀)
    refine hle.trans_eq ?_
    rw [integral_finsetSum Finset.univ fun e _ ↦ hIndInt e]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [setIntegral_indicator (M.measurableSet_cell e), inter_eq_right.mpr (M.cell_subset e)]
  have hCell : ∀ e : Fin numCells, (∫ x in M.cell e, ‖G x‖ ^ 2) ≤
      ((maxOverlap : ℝ) * C_inv * (K : ℝ)) ^ 2 * (volume (M.cell e)).toReal := fun e ↦ by
    have hSubAe := ae_mono (Measure.restrict_mono (M.cell_subset e) le_rfl) hG_aeO
    have hOutAe : ∀ᵐ x ∂volume.restrict (M.cell e),
        ∀ i : Fin numDof, i ∉ M.active e → G_i i x = 0 :=
      Filter.eventually_all.mpr fun i ↦
        if hi : i ∈ M.active e then Filter.Eventually.of_forall fun _ hni ↦ absurd hi hni
        else (M.grad_zero_outside e i hi).mono fun _ hx _ ↦ hx
    have hPt : ∀ᵐ x ∂volume.restrict (M.cell e),
        ‖G x‖ ^ 2 ≤ ((M.active e).card : ℝ) * ∑ i ∈ M.active e, c i ^ 2 * ‖G_i i x‖ ^ 2 := by
      filter_upwards [hSubAe, hOutAe] with x hxEq hxOut
      have hAct : G x = ∑ i ∈ M.active e, c i • G_i i x := by
        rw [hxEq, ← Finset.sum_subset (Finset.subset_univ (M.active e))]
        intro i _ hni; rw [hxOut i hni, smul_zero]
      have hTri : ‖G x‖ ≤ ∑ i ∈ M.active e, 1 * (|c i| * ‖G_i i x‖) := by
        rw [hAct]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, one_mul])
      exact (pow_le_pow_left₀ (norm_nonneg _) hTri 2).trans <|
        (Finset.sum_mul_sq_le_sq_mul_sq (M.active e) (fun _ ↦ (1 : ℝ))
          (fun i ↦ |c i| * ‖G_i i x‖)).trans_eq (by simp [mul_pow, sq_abs])
    have hIntGi (i : Fin numDof) :
        Integrable (fun x ↦ ‖G_i i x‖ ^ 2) (volume.restrict (M.cell e)) :=
      (show Integrable (fun x ↦ ‖G_i i x‖ ^ 2)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) by
        simpa only [real_inner_self_eq_norm_sq] using
          L2.integrable_inner (𝕜 := ℝ) (G_i i) (G_i i)).mono_measure
        (Measure.restrict_mono (M.cell_subset e) le_rfl)
    have hIntLe := integral_mono_ae
      (hIntO.mono_measure (Measure.restrict_mono (M.cell_subset e) le_rfl))
      ((integrable_finsetSum _ fun i _ ↦ (hIntGi i).const_mul (c i ^ 2)).const_mul _) hPt
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hIntGi i).const_mul _] at hIntLe
    have hSumAct : (∑ i ∈ M.active e, ∫ x in M.cell e, c i ^ 2 * ‖G_i i x‖ ^ 2) ≤
        ((M.active e).card : ℝ) * ((K : ℝ) ^ 2 * (C_inv ^ 2 * (volume (M.cell e)).toReal)) := by
      calc ∑ i ∈ M.active e, ∫ x in M.cell e, c i ^ 2 * ‖G_i i x‖ ^ 2
          ≤ ∑ _ ∈ M.active e, (K : ℝ) ^ 2 * (C_inv ^ 2 * (volume (M.cell e)).toReal) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_; rw [integral_const_mul]
            have hcSq : c i ^ 2 ≤ (K : ℝ) ^ 2 * (Metric.diam (supp.supp i)) ^ 2 := by
              rw [← sq_abs (c i), ← mul_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_clementNodeAvg_sub_eval_le hOmega
                (M.supp_measurable i) (M.supp_volume_pos i) hg) 2
            have hIntNn : 0 ≤ ∫ x in M.cell e, ‖G_i i x‖ ^ 2 :=
              integral_nonneg fun _ ↦ sq_nonneg _
            calc c i ^ 2 * ∫ x in M.cell e, ‖G_i i x‖ ^ 2
                ≤ (K : ℝ) ^ 2 * ((Metric.diam (supp.supp i)) ^ 2 *
                    ∫ x in M.cell e, ‖G_i i x‖ ^ 2) :=
                  (mul_le_mul_of_nonneg_right hcSq hIntNn).trans_eq (mul_assoc _ _ _)
              _ ≤ (K : ℝ) ^ 2 * (C_inv ^ 2 * (volume (M.cell e)).toReal) :=
                  mul_le_mul_of_nonneg_left (M.diam_grad_sq_le e i hi) (sq_nonneg _)
        _ = ((M.active e).card : ℝ) *
              ((K : ℝ) ^ 2 * (C_inv ^ 2 * (volume (M.cell e)).toReal)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hCardSq : ((M.active e).card : ℝ) ^ 2 ≤ (maxOverlap : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (M.card_active_le e)) 2
    calc (∫ x in M.cell e, ‖G x‖ ^ 2)
        ≤ ((M.active e).card : ℝ) ^ 2 *
            ((K : ℝ) ^ 2 * (C_inv ^ 2 * (volume (M.cell e)).toReal)) := by
          linarith [hIntLe, mul_le_mul_of_nonneg_left hSumAct (Nat.cast_nonneg (M.active e).card)]
      _ ≤ (maxOverlap : ℝ) ^ 2 * ((K : ℝ) ^ 2 * (C_inv ^ 2 * (volume (M.cell e)).toReal)) :=
          mul_le_mul_of_nonneg_right hCardSq (by positivity)
      _ = ((maxOverlap : ℝ) * C_inv * (K : ℝ)) ^ 2 * (volume (M.cell e)).toReal := by ring
  have hSqAll : ‖G‖ ^ 2 ≤ ((maxOverlap : ℝ) * C_inv * (K : ℝ) *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq diffW1p, mul_pow,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hCover.trans <| (Finset.sum_le_sum fun e _ ↦ hCell e).trans <|
      (Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left M.sum_volume_le (sq_nonneg _))
  have hCnn : 0 ≤ (maxOverlap : ℝ) * C_inv * (K : ℝ) *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) M.inv_nonneg) K.coe_nonneg)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hrt := Real.sqrt_le_sqrt hSqAll
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hCnn] at hrt

private lemma gradient_four_split {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u_nn u_test iS_nn iS_test iS_diff iC_diff : TauCeti.W1p volume Omega 2)
    (hSub : iS_diff = iS_nn - iS_test) :
    ‖TauCeti.W1p.gradient (u_nn - iS_nn)‖ ≤
      ‖TauCeti.W1p.gradient (u_test - iS_test)‖ + ‖TauCeti.W1p.gradient (u_nn - u_test)‖ +
        ‖TauCeti.W1p.gradient (iC_diff - iS_diff)‖ + ‖TauCeti.W1p.gradient iC_diff‖ := by
  rw [show u_nn - iS_nn = (u_test - iS_test) + (u_nn - u_test) + (iC_diff - iS_diff) - iC_diff by
      rw [hSub]; abel,
    TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_add, TauCeti.W1p.gradient_add]
  linarith [norm_sub_le (TauCeti.W1p.gradient (u_test - iS_test) +
      TauCeti.W1p.gradient (u_nn - u_test) + TauCeti.W1p.gradient (iC_diff - iS_diff))
      (TauCeti.W1p.gradient iC_diff),
    norm_add_le (TauCeti.W1p.gradient (u_test - iS_test) + TauCeti.W1p.gradient (u_nn - u_test))
      (TauCeti.W1p.gradient (iC_diff - iS_diff)),
    norm_add_le (TauCeti.W1p.gradient (u_test - iS_test)) (TauCeti.W1p.gradient (u_nn - u_test))]

/-- Repaired Case 2 Clément triangle inequality for `\eqref{non_smoothNN_1}` (`L1233–L1241`). -/
theorem norm_gradient_sub_interp_le_clement_split {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (S : LagrangeFESpace d numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (supp : NodalSupportFamily S Omega) (u_nn u_test : TauCeti.W1p volume Omega 2)
    (g_nn g_test : EuclideanSpace ℝ (Fin d) → ℝ) :
    ‖TauCeti.W1p.gradient (u_nn - S.interpW1p hOmega hLip g_nn)‖ ≤
      ‖TauCeti.W1p.gradient (u_test - S.interpW1p hOmega hLip g_test)‖ +
        ‖TauCeti.W1p.gradient (u_nn - u_test)‖ +
        ‖TauCeti.W1p.gradient (clementInterpW1p hOmega S hLip supp (g_nn - g_test) -
          S.interpW1p hOmega hLip (g_nn - g_test))‖ +
        ‖TauCeti.W1p.gradient (clementInterpW1p hOmega S hLip supp (g_nn - g_test))‖ :=
  gradient_four_split _ _ _ _ _ _ (by simp only [← S.interpW1pLM_apply, map_sub])

end ClementCellEstimate

/-! ### 3. Algebraic `\delta_\ell`-Balancing Sequence (Section 2.2, L1043 & L1209) -/

section DeltaBalancing

private lemma tendsto_rpow_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ℓ ↦ (a ℓ) ^ p) atTop (𝓝 0) := by
  change Tendsto ((fun x : ℝ ↦ x ^ p) ∘ a) atTop (𝓝 0)
  rw [← Real.zero_rpow hp.ne']
  exact (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp ha

/-- Mesh-to-network asymptotic vanishing (`L1043`). -/
theorem tendsto_hMin_rpow_mul_betaInf_zero {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {hMin βInf : ℕ → ℝ} (hhMin : ∀ ℓ, 0 < hMin ℓ) (hβInf_nn : ∀ ℓ, 0 ≤ βInf ℓ)
    (hβInf0 : Tendsto βInf atTop (𝓝 0))
    (hMeshNN : ∀ ℓ, (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - 2 * ε) ≤ C) :
    Tendsto (fun ℓ ↦ (hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ) atTop (𝓝 0) ∧
      Tendsto (fun ℓ ↦ (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - ε)) atTop (𝓝 0) := by
  have hGen (q r : ℝ) (hq : 0 < q) (hr : 0 < r) (hqr : (1 - 2 * ε) + q = r) :
      Tendsto (fun ℓ ↦ (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ r) atTop (𝓝 0) := by
    have hMaj : Tendsto (fun ℓ ↦ max C 0 * (βInf ℓ) ^ q) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := max C 0)).mul (tendsto_rpow_zero hβInf0 hq)
    refine squeeze_zero (fun ℓ ↦ mul_nonneg (Real.rpow_nonneg (hhMin ℓ).le _)
        (Real.rpow_nonneg (hβInf_nn ℓ) _)) (fun ℓ ↦ ?_) hMaj
    rcases eq_or_lt_of_le (hβInf_nn ℓ) with h0 | hpos
    · simp [← h0, Real.zero_rpow hr.ne', Real.zero_rpow hq.ne']
    · rw [← hqr, Real.rpow_add hpos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hMeshNN ℓ).trans (le_max_left C 0))
        (Real.rpow_nonneg hpos.le _)
  have h1 := hGen (2 * ε) 1 (by linarith) one_pos (by ring)
  simp only [Real.rpow_one] at h1
  exact ⟨h1, hGen ε (1 - ε) hε0 (by linarith) (by ring)⟩

/-- Explicit mollification scale sequence `\delta_\ell` (`L1209`). -/
theorem exists_delta_balancing_sequence (d : ℕ) {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {hMin hMax βTilde βInf : ℕ → ℝ} (hhMin : ∀ ℓ, 0 < hMin ℓ) (hhMax : ∀ ℓ, 0 < hMax ℓ)
    (hβTilde_nn : ∀ ℓ, 0 ≤ βTilde ℓ) (hβInf_nn : ∀ ℓ, 0 ≤ βInf ℓ)
    (hhMax0 : Tendsto hMax atTop (𝓝 0)) (hβTilde0 : Tendsto βTilde atTop (𝓝 0))
    (hβInf0 : Tendsto βInf atTop (𝓝 0))
    (hMeshNN : ∀ ℓ, (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - 2 * ε) ≤ C) :
    ∃ δ : ℕ → ℝ, (∀ ℓ, 0 < δ ℓ) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun ℓ ↦ βTilde ℓ / δ ℓ) atTop (𝓝 0) ∧
      Tendsto (fun ℓ ↦ hMax ℓ / δ ℓ) atTop (𝓝 0) ∧
      Tendsto (fun ℓ ↦ (hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ / (δ ℓ) ^ (d + 1)) atTop (𝓝 0) := by
  let a (ℓ : ℕ) := (βTilde ℓ) ^ (1 / 2 : ℝ)
  let b (ℓ : ℕ) := (hMax ℓ) ^ (1 / 2 : ℝ)
  let M (ℓ : ℕ) := (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - ε)
  let c (ℓ : ℕ) := (M ℓ) ^ (1 / ((d : ℝ) + 1))
  let δ (ℓ : ℕ) := max (max (a ℓ) (b ℓ)) (c ℓ)
  have hδpos : ∀ ℓ, 0 < δ ℓ := fun ℓ ↦ (Real.rpow_pos_of_pos (hhMax ℓ) (1 / 2 : ℝ)).trans_le
    ((le_max_right (a ℓ) (b ℓ)).trans (le_max_left _ _))
  have ha0 := tendsto_rpow_zero hβTilde0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hb0 := tendsto_rpow_zero hhMax0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hc0 : Tendsto c atTop (𝓝 0) := tendsto_rpow_zero
    (tendsto_hMin_rpow_mul_betaInf_zero hε0 hε1 hhMin hβInf_nn hβInf0 hMeshNN).2
    (show 0 < 1 / ((d : ℝ) + 1) by positivity)
  have hDivSq {x : ℕ → ℝ} (hx_nn : ∀ ℓ, 0 ≤ x ℓ) (hle : ∀ ℓ, (x ℓ) ^ (1 / 2 : ℝ) ≤ δ ℓ) :
      ∀ ℓ, x ℓ / δ ℓ ≤ (x ℓ) ^ (1 / 2 : ℝ) := fun ℓ ↦ by
    rcases eq_or_lt_of_le (hx_nn ℓ) with h0 | hpos
    · rw [← h0, zero_div]; exact Real.rpow_nonneg le_rfl _
    · have hrt_pos : 0 < (x ℓ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hsq : x ℓ = (x ℓ) ^ (1 / 2 : ℝ) * (x ℓ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.rpow_one]
      refine (div_le_div_of_nonneg_left hpos.le hrt_pos (hle ℓ)).trans_eq ?_
      conv_lhs => arg 1; rw [hsq]
      exact mul_div_cancel_right₀ _ hrt_pos.ne'
  have hBdryBound : ∀ ℓ, (hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ / (δ ℓ) ^ (d + 1) ≤
      (βInf ℓ) ^ ε := fun ℓ ↦ by
    rcases eq_or_lt_of_le (hβInf_nn ℓ) with h0 | hpos
    · simp [← h0, Real.zero_rpow hε0.ne']
    · have hMpos : 0 < M ℓ :=
        mul_pos (Real.rpow_pos_of_pos (hhMin ℓ) _) (Real.rpow_pos_of_pos hpos _)
      have hcPow : (c ℓ) ^ (d + 1) = M ℓ := by
        dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le,
          show 1 / ((d : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) = 1 by
            push_cast; exact one_div_mul_cancel (by positivity), Real.rpow_one]
      have hPowLe : M ℓ ≤ (δ ℓ) ^ (d + 1) :=
        hcPow ▸ pow_le_pow_left₀ (Real.rpow_pos_of_pos hMpos _).le (le_max_right _ _) (d + 1)
      have hNum : (hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ = M ℓ * (βInf ℓ) ^ ε := by
        have hsplit : βInf ℓ = (βInf ℓ) ^ (1 - ε) * (βInf ℓ) ^ ε := by
          rw [← Real.rpow_add hpos, show 1 - ε + ε = (1 : ℝ) by ring, Real.rpow_one]
        conv_lhs => rw [hsplit]
        dsimp only [M]; ring
      rw [hNum]
      exact (div_le_div_of_nonneg_left (mul_nonneg hMpos.le (Real.rpow_nonneg hpos.le _))
        hMpos hPowLe).trans_eq (mul_div_cancel_left₀ _ hMpos.ne')
  exact ⟨δ, hδpos, by simpa only [max_self] using (ha0.max hb0).max hc0,
    squeeze_zero (fun ℓ ↦ div_nonneg (hβTilde_nn ℓ) (hδpos ℓ).le)
      (hDivSq hβTilde_nn fun ℓ ↦ (le_max_left _ _).trans (le_max_left _ _)) ha0,
    squeeze_zero (fun ℓ ↦ div_nonneg (hhMax ℓ).le (hδpos ℓ).le)
      (hDivSq (fun ℓ ↦ (hhMax ℓ).le) fun ℓ ↦ (le_max_right _ _).trans (le_max_left _ _)) hb0,
    squeeze_zero (fun ℓ ↦ div_nonneg
        (mul_nonneg (Real.rpow_nonneg (hhMin ℓ).le _) (hβInf_nn ℓ))
        (pow_nonneg (hδpos ℓ).le _)) hBdryBound (tendsto_rpow_zero hβInf0 hε0)⟩

end DeltaBalancing

/-! ### 4. Energy Convergence and Case 1 / Case 2 Recovery Sequences (Section 2.2) -/

section RecoverySequences

private lemma wkpSeminorm_nonneg {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (u : TauCeti.Wkp volume Omega p (k + 1)) :
    0 ≤ wkpSeminorm k u := by rw [wkpSeminorm_def]; exact norm_nonneg _

private lemma norm_gradient_le_norm {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.W1p volume Omega 2) : ‖TauCeti.W1p.gradient u‖ ≤ ‖u‖ := by
  have hsq : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖TauCeti.W1p.value u‖]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

private lemma norm_gradient_case2_combine {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (iS iSt wφ wErr u_nn : TauCeti.W1p volume Omega 2) (hu_nn : u_nn = wφ + wErr) :
    ‖TauCeti.W1p.gradient (iS - wφ)‖ ≤
      ‖TauCeti.W1p.gradient (iS - iSt)‖ + ‖TauCeti.W1p.gradient wErr‖ +
        ‖TauCeti.W1p.gradient (u_nn - iSt)‖ := by
  rw [show iS - wφ = (iS - iSt) + wErr - (u_nn - iSt) by rw [hu_nn]; abel,
    TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_add]
  linarith [norm_sub_le (TauCeti.W1p.gradient (iS - iSt) + TauCeti.W1p.gradient wErr)
      (TauCeti.W1p.gradient (u_nn - iSt)),
    norm_add_le (TauCeti.W1p.gradient (iS - iSt)) (TauCeti.W1p.gradient wErr)]

section GeneralDimension

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))

section RecoveryDefs

variable {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
  (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))

/-- Single-target discrete recovery sequence at `w \in H^1_0(\Omega)`. -/
def HasDiscreteRecoveryAt (w : TauCeti.W1p0 volume Omega 2) : Prop :=
  ∃ wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ ℓ, wSeq ℓ ∈ V_NN ℓ) ∧
    Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ)) atTop
      (𝓝 (w : TauCeti.W1p volume Omega 2)) ∧
    Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ)) atTop
      (𝓝 (dirichletEnergy fLp (w : TauCeti.W1p volume Omega 2)))

/-- Characterization of `HasDiscreteRecoveryAt`. -/
lemma hasDiscreteRecoveryAt_iff (w : TauCeti.W1p0 volume Omega 2) :
    HasDiscreteRecoveryAt hOmega S hLip V_NN f fLp w ↔
      ∃ wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ ℓ, wSeq ℓ ∈ V_NN ℓ) ∧
        Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ)) atTop
          (𝓝 (w : TauCeti.W1p volume Omega 2)) ∧
        Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ)) atTop
          (𝓝 (dirichletEnergy fLp (w : TauCeti.W1p volume Omega 2))) := Iff.rfl

/-- Global discrete recovery property for every `w \in H^1_0(\Omega)` (`L1166`). -/
def HasDiscreteRecoveryAll : Prop :=
  ∀ w : TauCeti.W1p0 volume Omega 2, HasDiscreteRecoveryAt hOmega S hLip V_NN f fLp w

/-- Characterization of `HasDiscreteRecoveryAll`. -/
lemma hasDiscreteRecoveryAll_iff :
    HasDiscreteRecoveryAll hOmega S hLip V_NN f fLp ↔
      ∀ w : TauCeti.W1p0 volume Omega 2, HasDiscreteRecoveryAt hOmega S hLip V_NN f fLp w :=
  Iff.rfl

end RecoveryDefs

section EnergyAndDiag

variable {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
  {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
  {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
  (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
  {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
  (hDiamTend : Tendsto diamBound atTop (𝓝 0)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
  (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
  (hfLp : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
    =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] f)

include hNodal hSupp hDiam hDiamTend hf hfLp

/-- Convergence of `\int_\Omega I_{\S_{h(\ell)}}(f v_\ell) dx` to `\langle f, h \rangle_{L^2}`. -/
theorem tendsto_setIntegral_interp_mul_of_tendsto_value
    {vSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hValTend : Tendsto
      (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (vSeq ℓ))) atTop (𝓝 h)) :
    Tendsto (fun ℓ ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (S ℓ).interp (fun y ↦ f y * vSeq ℓ y) x) atTop (𝓝 ⟪fLp, h⟫_ℝ) := by
  obtain ⟨M_L2, hM⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ hValTend)
  have hComm := tendsto_feProduct_sub_interp_mul_zero hOmega hNodal hSupp hDiam hDiamTend hf
    fun ℓ ↦ hM _ (mem_range_self ℓ)
  have hInnerEq : ∀ ℓ, (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        f x * (S ℓ).interp (vSeq ℓ) x) =
      ⟪fLp, TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (vSeq ℓ))⟫_ℝ := fun ℓ ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfLp, (S ℓ).value_interpW1p_ae hOmega (hLip ℓ) (vSeq ℓ)] with x hfx hvx
    simp [RCLike.inner_apply, hfx, hvx, mul_comm]
  have hInnerTend : Tendsto (fun ℓ ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        f x * (S ℓ).interp (vSeq ℓ) x) atTop (𝓝 ⟪fLp, h⟫_ℝ) := by
    simp_rw [hInnerEq]; exact tendsto_const_nhds.inner hValTend
  simpa only [sub_add_cancel, zero_add] using hComm.add hInnerTend

/-- Energy convergence along `H^1(\Omega)`-convergent interpolants (`\eqref{prooflimsupeq2}`). -/
theorem tendsto_feDeepRitzEnergy_of_tendsto_interpW1p
    {w : TauCeti.W1p volume Omega 2} {wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hTend : Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ)) atTop (𝓝 w)) :
    Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ)) atTop
      (𝓝 (dirichletEnergy fLp w)) := by
  have hGrad : Tendsto (fun ℓ ↦ (1 / 2 : ℝ) *
        ‖TauCeti.W1p.gradient ((S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ))‖ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient w‖ ^ 2)) := by
    simp_rw [← TauCeti.W1p.gradientL_apply]
    exact tendsto_const_nhds.mul
      (((TauCeti.W1p.gradientL.continuous.tendsto w).comp hTend).norm.pow 2)
  have hVal : Tendsto (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ)))
      atTop (𝓝 (TauCeti.W1p.value w)) := by
    simp_rw [← TauCeti.W1p.valueL_apply]
    exact (TauCeti.W1p.valueL.continuous.tendsto w).comp hTend
  simpa only [feDeepRitzEnergy_def, dirichletEnergy_def] using
    hGrad.sub (tendsto_setIntegral_interp_mul_of_tendsto_value hOmega hNodal hSupp hDiam hDiamTend
      hf hfLp hVal)

/-- Diagonalization from `C_c^\infty(\Omega)` test functions to `HasDiscreteRecoveryAll`. -/
theorem hasDiscreteRecoveryAll_of_testFunction_approx
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hTest : ∀ φ : 𝓓(Omega, ℝ), ∃ g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ ℓ, g ℓ ∈ V_NN ℓ) ∧
      Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ)) atTop
        (𝓝 (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ))) :
    HasDiscreteRecoveryAll hOmega S hLip V_NN f fLp := fun w ↦ by
  have hmem : (w : TauCeti.W1p volume Omega 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Omega 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact w.2
  have hφ : ∀ k : ℕ, ∃ φ : 𝓓(Omega, ℝ),
      ‖TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ - (w : TauCeti.W1p volume Omega 2)‖ <
        1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_comm, dist_eq_norm] at hdist⟩
  choose φ hφBound using hφ
  choose gFam hgMem hgTend using fun k ↦ hTest (φ k)
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ ℓ ≥ M,
      ‖(S ℓ).interpW1p hOmega (hLip ℓ) (gFam k ℓ) -
        TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ k)‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hgTend k) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨M, fun ℓ hℓ ↦ by simpa only [dist_eq_norm] using hM ℓ hℓ⟩
  choose M_of hM_bound using hM
  let N : ℕ → ℕ := Nat.rec (M_of 0) (fun k prev ↦ max (prev + 1) (M_of (k + 1)))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN_ge : ∀ k, M_of k ≤ N k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  let FSet (ℓ : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun k ↦ N k ≤ ℓ) (fun k ↦ Nat.decLe (N k) ℓ) (Finset.range (ℓ + 1))
  let kSel (ℓ : ℕ) : ℕ := if h : (FSet ℓ).Nonempty then (FSet ℓ).max' h else 0
  let wSeq (ℓ : ℕ) := gFam (kSel ℓ) ℓ
  have hwTend : Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ)) atTop
      (𝓝 (w : TauCeti.W1p volume Omega 2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
    let K := max K₀ 1
    refine ⟨N K, fun ℓ hℓ ↦ ?_⟩
    have hK_mem : K ∈ FSet ℓ :=
      @Finset.mem_filter ℕ _ (fun k ↦ Nat.decLe (N k) ℓ) (Finset.range (ℓ + 1)) K |>.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_mono.id_le K).trans hℓ)), hℓ⟩
    have hk_eq : kSel ℓ = (FSet ℓ).max' ⟨K, hK_mem⟩ := dite_eq_left_of_eq_true (eq_true ⟨K, hK_mem⟩)
    have hNk : N (kSel ℓ) ≤ ℓ :=
      (@Finset.mem_filter ℕ _ (fun k ↦ Nat.decLe (N k) ℓ) (Finset.range (ℓ + 1)) (kSel ℓ) |>.mp
        (hk_eq ▸ Finset.max'_mem _ _)).2
    have hk_ge_K : K ≤ kSel ℓ := hk_eq ▸ Finset.le_max' _ K hK_mem
    have hTri : ‖(S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ) -
        (w : TauCeti.W1p volume Omega 2)‖ ≤ 2 / ((kSel ℓ : ℝ) + 1) := by
      rw [show (S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ) - (w : TauCeti.W1p volume Omega 2) =
        ((S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ) -
          TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ))) +
        (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ)) -
          (w : TauCeti.W1p volume Omega 2)) by abel]
      exact (norm_add_le _ _).trans ((add_le_add
        (hM_bound (kSel ℓ) ℓ ((hN_ge (kSel ℓ)).trans hNk)).le (hφBound (kSel ℓ)).le).trans_eq
        (by ring))
    have h2le : 2 / ((kSel ℓ : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hk_ge_K)
    rw [dist_eq_norm]; refine (hTri.trans h2le).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (K₀ : ℝ) ≤ K := Nat.cast_le.mpr (le_max_left _ _)
    nlinarith [(div_lt_iff₀ hε).mp hK₀, h1]
  exact ⟨wSeq, fun ℓ ↦ hgMem (kSel ℓ) ℓ, hwTend,
    tendsto_feDeepRitzEnergy_of_tendsto_interpW1p hOmega hNodal hSupp hDiam hDiamTend hf hfLp
      hwTend⟩

end EnergyAndDiag

section BoundaryCutoff

variable {numDofTilde numDof : ℕ} (S_tilde : LagrangeFESpace d numDofTilde)
  (hLipTilde : S_tilde.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  (S : LagrangeFESpace d numDof)
  (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  (hMin C_bdry : ℝ)

/-- Boundary nodal cut-off estimate (`L1191–L1205`). -/
def HasBoundaryCutoffBound : Prop :=
  0 ≤ C_bdry ∧ ∀ ⦃g : EuclideanSpace ℝ (Fin d) → ℝ⦄ ⦃B : ℝ⦄,
    ContinuousOn g (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) → 0 ≤ B →
    (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))), |g x| ≤ B) →
    ‖S_tilde.interpW1p hOmega hLipTilde g - S.interpW1p hOmega hLip g‖ ≤
      C_bdry * hMin ^ (-(1 / 2 : ℝ)) * B

/-- Characterization of `HasBoundaryCutoffBound`. -/
lemma hasBoundaryCutoffBound_iff :
    HasBoundaryCutoffBound hOmega S_tilde hLipTilde S hLip hMin C_bdry ↔
      0 ≤ C_bdry ∧ ∀ ⦃g : EuclideanSpace ℝ (Fin d) → ℝ⦄ ⦃B : ℝ⦄,
        ContinuousOn g (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) → 0 ≤ B →
        (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))), |g x| ≤ B) →
        ‖S_tilde.interpW1p hOmega hLipTilde g - S.interpW1p hOmega hLip g‖ ≤
          C_bdry * hMin ^ (-(1 / 2 : ℝ)) * B := Iff.rfl

end BoundaryCutoff

end GeneralDimension

section TestFunctionNNApprox

variable {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
  (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ))

/-- Coherent Case 1 (`V_\ell \subset H^2(\Omega)`) NN test-function approximation
(`L1174–L1208`). -/
def HasCoherentH2NNTestApprox (βTilde βInf : ℕ → ℝ) : Prop :=
  Tendsto βTilde atTop (𝓝 0) ∧ Tendsto βInf atTop (𝓝 0) ∧ ∀ φ : 𝓓(Omega, ℝ),
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (u2 : ℕ → TauCeti.Wkp volume Omega 2 2),
      ∀ ℓ, g ℓ ∈ V_NN ℓ ∧ HasSobolevRep Omega 2 2 (g ℓ) (u2 ℓ) ∧
        ‖TauCeti.Wkp.firstOrder 1 (u2 ℓ) - TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ‖ ≤
          βTilde ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) ∧
        wkpSeminorm 1 (u2 ℓ) ≤
          (1 + βTilde ℓ) * ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ‖ ∧
        ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))), |g ℓ x| ≤
          βInf ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)

/-- Characterization of `HasCoherentH2NNTestApprox`. -/
lemma hasCoherentH2NNTestApprox_iff (βTilde βInf : ℕ → ℝ) :
    HasCoherentH2NNTestApprox Omega V_NN βTilde βInf ↔
      Tendsto βTilde atTop (𝓝 0) ∧ Tendsto βInf atTop (𝓝 0) ∧ ∀ φ : 𝓓(Omega, ℝ),
        ∃ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (u2 : ℕ → TauCeti.Wkp volume Omega 2 2),
          ∀ ℓ, g ℓ ∈ V_NN ℓ ∧ HasSobolevRep Omega 2 2 (g ℓ) (u2 ℓ) ∧
            ‖TauCeti.Wkp.firstOrder 1 (u2 ℓ) - TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ‖ ≤
              βTilde ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) ∧
            wkpSeminorm 1 (u2 ℓ) ≤
              (1 + βTilde ℓ) * ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ‖ ∧
            ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))), |g ℓ x| ≤
              βInf ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) :=
  Iff.rfl

/-- Coherent Case 2 (Lipschitz / ReLU NN) `W^{1,\infty}` test-function approximation. -/
def HasCoherentLipNNTestApprox (βLip βInf : ℕ → ℝ) : Prop :=
  Tendsto βLip atTop (𝓝 0) ∧ Tendsto βInf atTop (𝓝 0) ∧ ∀ φ : 𝓓(Omega, ℝ),
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (K_err : ℕ → ℝ≥0),
      ∀ ℓ, g ℓ ∈ V_NN ℓ ∧
        LipschitzOnWith (K_err ℓ) (fun x ↦ g ℓ x - φ x)
          (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (K_err ℓ : ℝ) ≤
          βLip ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) ∧
        ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |g ℓ x - φ x| ≤
          βInf ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)

/-- Characterization of `HasCoherentLipNNTestApprox`. -/
lemma hasCoherentLipNNTestApprox_iff (βLip βInf : ℕ → ℝ) :
    HasCoherentLipNNTestApprox Omega V_NN βLip βInf ↔
      Tendsto βLip atTop (𝓝 0) ∧ Tendsto βInf atTop (𝓝 0) ∧ ∀ φ : 𝓓(Omega, ℝ),
        ∃ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (K_err : ℕ → ℝ≥0),
          ∀ ℓ, g ℓ ∈ V_NN ℓ ∧
            LipschitzOnWith (K_err ℓ) (fun x ↦ g ℓ x - φ x)
              (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) ∧
            (K_err ℓ : ℝ) ≤
              βLip ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) ∧
            ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |g ℓ x - φ x| ≤
              βInf ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ) :=
  Iff.rfl

end TestFunctionNNApprox

/-- Case 1 discrete recovery theorem (`V_\ell \subset H^2(\Omega)`, `\eqref{smoothNN}`). -/
theorem hasDiscreteRecoveryAll_case1 {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDofTilde numDof : ℕ → ℕ} (S_tilde : (ℓ : ℕ) → LagrangeFESpace d (numDofTilde ℓ))
    (hLipTilde : ∀ ℓ,
      (S_tilde ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)} {hMin hMax βTilde βInf : ℕ → ℝ}
    (hhMin : ∀ ℓ, 0 < hMin ℓ) (hhMax0 : Tendsto hMax atTop (𝓝 0)) (hβInf_nn : ∀ ℓ, 0 ≤ βInf ℓ)
    {ε C_mesh : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hMeshNN : ∀ ℓ, (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - 2 * ε) ≤ C_mesh)
    (hNN : HasCoherentH2NNTestApprox Omega V_NN βTilde βInf)
    {C_FE : ℝ} (hFE : ∀ ℓ (g : EuclideanSpace ℝ (Fin d) → ℝ) (u : TauCeti.Wkp volume Omega 2 2),
      HasSobolevRep Omega 2 2 g u →
      ‖TauCeti.Wkp.firstOrder 1 u - (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) g‖ ≤
        C_FE * hMax ℓ * wkpSeminorm 1 u)
    {C_bdry : ℝ} (hBdry : ∀ ℓ, HasBoundaryCutoffBound hOmega (S_tilde ℓ) (hLipTilde ℓ)
      (S ℓ) (hLip ℓ) (hMin ℓ) C_bdry)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] f) :
    HasDiscreteRecoveryAll hOmega S hLip V_NN f fLp := by
  refine hasDiscreteRecoveryAll_of_testFunction_approx hOmega hNodal hSupp hDiam hDiamTend hf
    hfLp fun φ ↦ ?_
  obtain ⟨g, u2, hSpec⟩ := hNN.2.2 φ
  refine ⟨g, fun ℓ ↦ (hSpec ℓ).1, ?_⟩
  let wφ := TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ
  let s2 := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)
  let n2 := ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ‖
  let sInf := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)
  have hBdryProd := (tendsto_hMin_rpow_mul_betaInf_zero hε0 hε1 hhMin hβInf_nn hNN.2.1 hMeshNN).1
  let Bnd (ℓ : ℕ) := C_bdry * sInf * ((hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ) +
    |C_FE| * |hMax ℓ| * ((1 + |βTilde ℓ|) * n2) + |βTilde ℓ| * s2
  have hBnd0 : Tendsto Bnd atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_mul, add_zero] using
      ((tendsto_const_nhds.mul hBdryProd).add ((tendsto_const_nhds.mul hhMax0.abs).mul
        ((tendsto_const_nhds.add hNN.1.abs).mul_const n2))).add (hNN.1.abs.mul_const s2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_) hBnd0
  obtain ⟨_, hRep, hErrH1, hSem, hFront⟩ := hSpec ℓ
  have hContG := ((hasSobolevRep_iff Omega 2 2 (g ℓ) (u2 ℓ)).mp hRep).1
  have hCut : ‖(S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ) -
        (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) (g ℓ)‖ ≤
      C_bdry * sInf * ((hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ) := by
    rw [norm_sub_rev]
    exact ((hBdry ℓ).2 hContG (mul_nonneg (hβInf_nn ℓ) (wkpSeminorm_nonneg 1 _)) hFront).trans_eq
      (by dsimp only [sInf]; ring)
  have hInterp : ‖(S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) (g ℓ) -
        TauCeti.Wkp.firstOrder 1 (u2 ℓ)‖ ≤ |C_FE| * |hMax ℓ| * ((1 + |βTilde ℓ|) * n2) := by
    rw [norm_sub_rev]
    have habs : C_FE * hMax ℓ ≤ |C_FE| * |hMax ℓ| := by rw [← abs_mul]; exact le_abs_self _
    have hsem_le : wkpSeminorm 1 (u2 ℓ) ≤ (1 + |βTilde ℓ|) * n2 :=
      hSem.trans (mul_le_mul_of_nonneg_right (add_le_add_right (le_abs_self (βTilde ℓ)) 1)
        (norm_nonneg _))
    exact (hFE ℓ (g ℓ) (u2 ℓ) hRep).trans ((mul_le_mul_of_nonneg_right habs
      (wkpSeminorm_nonneg 1 (u2 ℓ))).trans (mul_le_mul_of_nonneg_left hsem_le (by positivity)))
  have hNNBound := hErrH1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (wkpSeminorm_nonneg 1 _))
  rw [show (S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ) - wφ =
    ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ) - (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) (g ℓ)) +
    ((S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) (g ℓ) - TauCeti.Wkp.firstOrder 1 (u2 ℓ)) +
    (TauCeti.Wkp.firstOrder 1 (u2 ℓ) - wφ) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hCut hInterp) hNNBound)

private lemma poincare_norm_le_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R)
    {dW : TauCeti.W1p volume Omega 2} (hd0 : dW ∈ TauCeti.w1p0Submodule volume Omega 2) :
    ‖dW‖ ≤ Real.sqrt ((2 * R) ^ 2 + 1) * ‖TauCeti.W1p.gradient dW‖ := by
  have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hd0
  have hsq : ‖dW‖ ^ 2 ≤ (Real.sqrt ((2 * R) ^ 2 + 1) * ‖TauCeti.W1p.gradient dW‖) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_pow,
      Real.sq_sqrt (by positivity)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hp 2]
  have hrt := Real.sqrt_le_sqrt hsq
  have hCnn : 0 ≤ Real.sqrt ((2 * R) ^ 2 + 1) * ‖TauCeti.W1p.gradient dW‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hCnn] at hrt

/-- Case 2 discrete recovery theorem (Lipschitz / ReLU NNs via Clément quasi-interpolation). -/
theorem hasDiscreteRecoveryAll_case2 {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDofTilde numDof : ℕ → ℕ} (S_tilde : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDofTilde ℓ))
    (hLipTilde : ∀ ℓ,
      (S_tilde ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (suppTilde : ∀ ℓ, NodalSupportFamily (S_tilde ℓ) Omega)
    {numCells : ℕ → ℕ} {maxOverlap : ℕ} {C_inv : ℝ}
    (M : ∀ ℓ, ClementCellCover hOmega (S_tilde ℓ) (hLipTilde ℓ) (suppTilde ℓ)
      (numCells ℓ) maxOverlap C_inv)
    {C_Clem : ℝ} (hClem : ∀ (ℓ : ℕ) {K : ℝ≥0} {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      (hh : LipschitzOnWith K h (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))),
      ‖clementInterpW1p hOmega (S_tilde ℓ) (hLipTilde ℓ) (suppTilde ℓ) h‖ ≤
        C_Clem * ‖w1pOfLipschitzOn hOmega hh‖)
    (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ)} {hMin hMax βLip βInf : ℕ → ℝ}
    (hhMin : ∀ ℓ, 0 < hMin ℓ) (hhMax0 : Tendsto hMax atTop (𝓝 0)) (hβInf_nn : ∀ ℓ, 0 ≤ βInf ℓ)
    {ε C_mesh : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hMeshNN : ∀ ℓ, (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - 2 * ε) ≤ C_mesh)
    (hNN : HasCoherentLipNNTestApprox Omega V_NN βLip βInf)
    {C_FE : ℝ} (hFE : ∀ ℓ (φ : 𝓓(Omega, ℝ)),
      ‖TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ -
        (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) φ‖ ≤
        C_FE * hMax ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ))
    {C_bdry : ℝ} (hBdry : ∀ ℓ, HasBoundaryCutoffBound hOmega (S_tilde ℓ) (hLipTilde ℓ)
      (S ℓ) (hLip ℓ) (hMin ℓ) C_bdry)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f) :
    HasDiscreteRecoveryAll hOmega S hLip V_NN f fLp := by
  obtain ⟨R₀, _, hball₀⟩ := hOmega.subset_ball_lt 0 0
  let R := max R₀ 0
  have hball := hball₀.trans (Metric.ball_subset_ball (le_max_left R₀ 0))
  let C_P := Real.sqrt ((2 * R) ^ 2 + 1)
  refine hasDiscreteRecoveryAll_of_testFunction_approx hOmega hNodal hSupp hDiam hDiamTend hf
    hfLp fun φ ↦ ?_
  obtain ⟨g, K_err, hSpec⟩ := hNN.2.2 φ
  refine ⟨g, fun ℓ ↦ (hSpec ℓ).1, ?_⟩
  let φFn : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := φ
  let wφ := TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ
  let s2 := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)
  let sInf := wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)
  have hs2_nn : 0 ≤ s2 := wkpSeminorm_nonneg 1 _
  have hsInf_nn : 0 ≤ sInf := wkpSeminorm_nonneg 1 _
  let volRt := (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ)
  have hBdryProd := (tendsto_hMin_rpow_mul_betaInf_zero hε0 hε1 hhMin hβInf_nn hNN.2.1 hMeshNN).1
  have hKerr0 : Tendsto (fun ℓ ↦ (K_err ℓ : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun ℓ ↦ (K_err ℓ).coe_nonneg)
      (fun ℓ ↦ ((hSpec ℓ).2.2.1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hsInf_nn))
      (by simpa only [abs_zero, zero_mul] using hNN.1.abs.mul_const sInf)
  let hErr (ℓ : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := g ℓ - φFn
  have hhLip : ∀ ℓ, LipschitzOnWith (K_err ℓ) (hErr ℓ)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := fun ℓ ↦ (hSpec ℓ).2.1
  let wErr (ℓ : ℕ) := w1pOfLipschitzOn hOmega (hhLip ℓ)
  have hwErr0 : Tendsto (fun ℓ ↦ ‖wErr ℓ‖) atTop (𝓝 0) := by
    have hVal0 : Tendsto (fun ℓ ↦ ‖TauCeti.W1p.value (wErr ℓ)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ by
        refine norm_lp_two_restrict_le_of_ae_bound hOmega _ (mul_nonneg (hβInf_nn ℓ) hsInf_nn) ?_
        filter_upwards [value_w1pOfLipschitzOn_ae hOmega (hhLip ℓ),
          ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxO
        rw [hx, Real.norm_eq_abs]; exact (hSpec ℓ).2.2.2 x (subset_closure hxO))
        (by simpa only [zero_mul] using (hNN.2.1.mul_const sInf).mul_const volRt)
    have hGrad0 : Tendsto (fun ℓ ↦ ‖TauCeti.W1p.gradient (wErr ℓ)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ norm_gradient_w1pOfLipschitzOn_le hOmega _)
        (by simpa only [zero_mul] using hKerr0.mul_const volRt)
    rw [show (fun ℓ ↦ ‖wErr ℓ‖) = fun ℓ ↦
        Real.sqrt (‖TauCeti.W1p.value (wErr ℓ)‖ ^ 2 + ‖TauCeti.W1p.gradient (wErr ℓ)‖ ^ 2) from
      funext fun ℓ ↦ by
        rw [← TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          Real.sqrt_sq (norm_nonneg _)]]
    simpa using ((hVal0.pow 2).add (hGrad0.pow 2)).sqrt
  let GBnd (ℓ : ℕ) := C_bdry * sInf * ((hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ) +
    |C_FE| * |hMax ℓ| * s2 + (2 + (maxOverlap : ℝ) * C_inv) * ((K_err ℓ : ℝ) * volRt) +
    |C_Clem| * ‖wErr ℓ‖
  have hGBnd0 : Tendsto (fun ℓ ↦ C_P * GBnd ℓ) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_mul, add_zero] using tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul hBdryProd).add
        ((tendsto_const_nhds.mul hhMax0.abs).mul_const s2)).add
        (tendsto_const_nhds.mul (hKerr0.mul_const volRt))).add (tendsto_const_nhds.mul hwErr0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_) hGBnd0
  let dW := (S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ) - wφ
  have hwφ0 : wφ ∈ TauCeti.w1p0Submodule volume Omega 2 := by
    rw [← SetLike.mem_coe, TauCeti.coe_w1p0Submodule]; exact subset_closure ⟨φ, rfl⟩
  have hd0 : dW ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.sub_mem
      ((S ℓ).interpW1p_mem_w1p0Submodule hOmega (hLip ℓ) (hzero ℓ) (g ℓ)) hwφ0
  have hPoinc : ‖dW‖ ≤ C_P * ‖TauCeti.W1p.gradient dW‖ :=
    poincare_norm_le_of_subset_ball hball hd0
  have hgCont : ContinuousOn (g ℓ) (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [show g ℓ = fun x ↦ hErr ℓ x + φFn x from
      funext fun x ↦ (sub_add_cancel (g ℓ x) (φFn x)).symm]
    exact (hhLip ℓ).continuousOn.add φ.contDiff.continuous.continuousOn
  have hgFront : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      |g ℓ x| ≤ βInf ℓ * sInf := fun x hx ↦ by
    simpa [frontier_eq_zero_of_testFunction φ hx] using
      (hSpec ℓ).2.2.2 x (frontier_subset_closure hx)
  have hCutAlg : C_bdry * (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ * sInf) =
      C_bdry * sInf * ((hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ) := by ring
  have hCut : ‖TauCeti.W1p.gradient ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ) -
        (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) (g ℓ))‖ ≤
      C_bdry * sInf * ((hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ) := by
    refine (norm_gradient_le_norm _).trans ?_; rw [norm_sub_rev]
    exact ((hBdry ℓ).2 hgCont (mul_nonneg (hβInf_nn ℓ) hsInf_nn) hgFront).trans_eq hCutAlg
  let u_nn := wφ + wErr ℓ
  have hComb := norm_gradient_case2_combine ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ))
    ((S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) (g ℓ)) wφ (wErr ℓ) u_nn rfl
  have hClemSplit := norm_gradient_sub_interp_le_clement_split hOmega (S_tilde ℓ) (hLipTilde ℓ)
    (suppTilde ℓ) u_nn wφ (g ℓ) φFn
  have hFETerm : ‖TauCeti.W1p.gradient (wφ - (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) φFn)‖ ≤
      |C_FE| * |hMax ℓ| * s2 :=
    (norm_gradient_le_norm _).trans <| (hFE ℓ φ).trans <|
      mul_le_mul_of_nonneg_right (by rw [← abs_mul]; exact le_abs_self _) hs2_nn
  have hErrGrad : ‖TauCeti.W1p.gradient (wErr ℓ)‖ ≤ (K_err ℓ : ℝ) * volRt :=
    norm_gradient_w1pOfLipschitzOn_le hOmega (hhLip ℓ)
  have hSubGrad : ‖TauCeti.W1p.gradient (u_nn - wφ)‖ ≤ (K_err ℓ : ℝ) * volRt :=
    (congrArg (fun u ↦ ‖TauCeti.W1p.gradient u‖) (add_sub_cancel_left wφ (wErr ℓ))).trans_le
      hErrGrad
  have hCommAlg : (maxOverlap : ℝ) * C_inv * (K_err ℓ : ℝ) * volRt =
      (maxOverlap : ℝ) * C_inv * ((K_err ℓ : ℝ) * volRt) := by ring
  have hCommTerm : ‖TauCeti.W1p.gradient
        (clementInterpW1p hOmega (S_tilde ℓ) (hLipTilde ℓ) (suppTilde ℓ) (g ℓ - φFn) -
          (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) (g ℓ - φFn))‖ ≤
      (maxOverlap : ℝ) * C_inv * ((K_err ℓ : ℝ) * volRt) :=
    (norm_gradient_clementInterpW1p_sub_interpW1p_le (M ℓ) (hhLip ℓ)).trans_eq hCommAlg
  have hStabTerm : ‖TauCeti.W1p.gradient (clementInterpW1p hOmega (S_tilde ℓ) (hLipTilde ℓ)
        (suppTilde ℓ) (g ℓ - φFn))‖ ≤ |C_Clem| * ‖wErr ℓ‖ :=
    (norm_gradient_le_norm _).trans <| (hClem ℓ (hhLip ℓ)).trans <|
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hSumAlg : C_bdry * sInf * ((hMin ℓ) ^ (-(1 / 2 : ℝ)) * βInf ℓ) +
        (K_err ℓ : ℝ) * volRt +
        (|C_FE| * |hMax ℓ| * s2 + (K_err ℓ : ℝ) * volRt +
          (maxOverlap : ℝ) * C_inv * ((K_err ℓ : ℝ) * volRt) + |C_Clem| * ‖wErr ℓ‖) =
      GBnd ℓ := by dsimp only [GBnd]; ring
  have hGradD : ‖TauCeti.W1p.gradient dW‖ ≤ GBnd ℓ :=
    (hComb.trans (add_le_add (add_le_add hCut hErrGrad) (hClemSplit.trans
      (add_le_add (add_le_add (add_le_add hFETerm hSubGrad) hCommTerm) hStabTerm)))).trans_eq
      hSumAlg
  exact hPoinc.trans (mul_le_mul_of_nonneg_left hGradD (Real.sqrt_nonneg _))

end RecoverySequences

end Papers.arxiv_2409_08362
