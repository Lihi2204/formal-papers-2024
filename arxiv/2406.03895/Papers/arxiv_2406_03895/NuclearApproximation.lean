module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Arnau, Jose M. Calabuig, Ezgi
   Erdoğan, Enrique A. Sánchez Pérez, "Lattice Lipschitz superposition operators on Banach
   function spaces", arXiv:2406.03895, https://arxiv.org/abs/2406.03895. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_2406_03895.TensorApproximation
public import TauCeti.Analysis.Normed.Operator.Nuclear

/-!
# Nuclear Operator Identification and Infinite-Dimensional Nonlinear Superposition Witness

Formalization of the nuclear operator identification concluding Section 5 of R. Arnau,
J. M. Calabuig, E. Erdoğan, and E. A. Sánchez Pérez,
*Lattice Lipschitz superposition operators on Banach function spaces*
(`main.tex`, `lines 1401–1420`), together with a concrete
infinite-dimensional nonlinear joint witness over the complete finite Lebesgue measure space on
`[0, 1]`:

1. **Nuclear operator identification** (`lines 1405–1408`): injective contractive `ℝ`-linear map
   `nuclearToStronglyLatticeLipschitz` from
   `TauCeti.nuclearOperators ℝ (OptimalTransport.ArensEellsSpace ℝ) (Lp ℝ r μ)` into
   `StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)` for finite measures `μ` and all
   `1 ≤ q ≤ p < ∞` with `q⁻¹ = p⁻¹ + r⁻¹`, proved well-defined independent of nuclear series
   representations via quotient lifting from the completed projective tensor product and Dirac
   molecule evaluation on constant functions.
2. **Complete-measure infinite-dimensional nonlinear joint witness**: weighted sine operator
   `sinWeightedOp : StronglyLatticeLipschitz completedIccVolume (Lp ℝ 2 completedIccVolume)
   (Lp ℝ 1 completedIccVolume)` realized simultaneously via `tensorToSLL` and
   `nuclearToStronglyLatticeLipschitz`, witnessing all domain, completeness, Fatou, simple-function
   density, and exponent hypotheses of the paper simultaneously.

## Main declarations

- `nuclearToStronglyLatticeLipschitz`,
  `nuclearToStronglyLatticeLipschitz_eq_tsum_of_hasSum`,
  `coeFn_nuclearToStronglyLatticeLipschitz_const`,
  `nuclearToStronglyLatticeLipschitz_injective`,
  `norm_nuclearToStronglyLatticeLipschitz_le`.
- `sinLipZero`, `norm_sinLipZero_le_one`,
  `sinWeightedOp`, `coeFn_sinWeightedOp`,
  `intended_domain_nonlinear_sll_lp_two_one_Icc`.

## Source correspondence

- `lines 1405–1408`: `nuclearToStronglyLatticeLipschitz`,
  `nuclearToStronglyLatticeLipschitz_eq_tsum_of_hasSum`,
  `coeFn_nuclearToStronglyLatticeLipschitz_const`,
  `nuclearToStronglyLatticeLipschitz_injective`,
  `norm_nuclearToStronglyLatticeLipschitz_le`.
- Section 4–5 joint domain validation (`lines 134, 1158–1408`): `sinLipZero`, `sinWeightedOp`,
  `coeFn_sinWeightedOp`, `intended_domain_nonlinear_sll_lp_two_one_Icc`.
-/

public noncomputable section

open Filter MeasureTheory OptimalTransport Set
open scoped ENNReal NNReal TensorProduct Topology

namespace Papers.arxiv_2406_03895

/-! ### 1. Nuclear Operator Identification from `ArensEellsSpace ℝ` to `L^r(μ)` -/

section NuclearHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℝ≥0∞} [Fact (1 ≤ r)]

private def dualApplyToBochnerLp (ψ : StrongDual ℝ (ArensEellsSpace ℝ)) :
    Lp ℝ r μ →L[ℝ] Lp (LipZero ℝ 0) r μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ KoetheBochner.lpEquivBochnerLp
        (KoetheBochner.tensorToKoetheBochner (μ := μ) (arensEellsDualEquiv ℝ 0 ψ ⊗ₜ[ℝ] g))
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, TensorProduct.tmul_smul, map_smul, map_smul] }
    ‖ψ‖ (fun g ↦ by
      change ‖KoetheBochner.lpEquivBochnerLp (KoetheBochner.tensorToKoetheBochner (μ := μ)
        (arensEellsDualEquiv ℝ 0 ψ ⊗ₜ[ℝ] g))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map, KoetheBochner.norm_tensorToKoetheBochner_tmul,
        LinearIsometryEquiv.norm_map])

private lemma dualApplyToBochnerLp_apply (ψ : StrongDual ℝ (ArensEellsSpace ℝ)) (g : Lp ℝ r μ) :
    dualApplyToBochnerLp (μ := μ) (r := r) ψ g =
      KoetheBochner.lpEquivBochnerLp (KoetheBochner.tensorToKoetheBochner (μ := μ)
        (arensEellsDualEquiv ℝ 0 ψ ⊗ₜ[ℝ] g)) :=
  rfl

private def dualBilinearToBochnerLp :
    StrongDual ℝ (ArensEellsSpace ℝ) →L[ℝ] Lp ℝ r μ →L[ℝ] Lp (LipZero ℝ 0) r μ :=
  LinearMap.mkContinuous
    { toFun := dualApplyToBochnerLp (μ := μ) (r := r)
      map_add' := fun ψ₁ ψ₂ ↦ ContinuousLinearMap.ext fun g ↦ by
        rw [add_apply, dualApplyToBochnerLp_apply, dualApplyToBochnerLp_apply,
          dualApplyToBochnerLp_apply, map_add, TensorProduct.add_tmul, map_add, map_add]
      map_smul' := fun c ψ ↦ ContinuousLinearMap.ext fun g ↦ by
        rw [RingHom.id_apply, smul_apply, dualApplyToBochnerLp_apply, dualApplyToBochnerLp_apply,
          map_smul, ← TensorProduct.smul_tmul', map_smul, map_smul] }
    1 (fun ψ ↦ by
      rw [one_mul]; change ‖dualApplyToBochnerLp (μ := μ) (r := r) ψ‖ ≤ ‖ψ‖
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg ψ) _)

private lemma dualBilinearToBochnerLp_apply (ψ : StrongDual ℝ (ArensEellsSpace ℝ)) (g : Lp ℝ r μ) :
    dualBilinearToBochnerLp (μ := μ) (r := r) ψ g =
      KoetheBochner.lpEquivBochnerLp (KoetheBochner.tensorToKoetheBochner (μ := μ)
        (arensEellsDualEquiv ℝ 0 ψ ⊗ₜ[ℝ] g)) :=
  rfl

private def cptToBochnerLp :
    TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ) →L[ℝ]
      Lp (LipZero ℝ 0) r μ :=
  TauCeti.CompletedProjectiveTensor.liftIsometry ℝ
    (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ) (Lp (LipZero ℝ 0) r μ) dualBilinearToBochnerLp

private lemma norm_cptToBochnerLp_le : ‖cptToBochnerLp (μ := μ) (r := r)‖ ≤ 1 := by
  dsimp only [cptToBochnerLp]
  rw [LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma evalDualCLM_cptToBochnerLp
    (u : TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ))
    (m : ArensEellsSpace ℝ) :
    KoetheBochner.evalDualCLM (μ := μ) (Z := Lp ℝ r μ) (toLipZeroDual ℝ 0 m)
        (KoetheBochner.lpEquivBochnerLp.symm (cptToBochnerLp u)) =
      TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ
        (ArensEellsSpace ℝ) (Lp ℝ r μ) u m := by
  let F₁ : TauCeti.CompletedProjectiveTensor ℝ
      (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ) →L[ℝ] Lp ℝ r μ :=
    (KoetheBochner.evalDualCLM (μ := μ) (Z := Lp ℝ r μ) (toLipZeroDual ℝ 0 m)).comp
      ((KoetheBochner.lpEquivBochnerLp (μ := μ) (r := r)
        (E := LipZero ℝ 0)).symm.toLinearIsometry.toContinuousLinearMap.comp cptToBochnerLp)
  let F₂ : TauCeti.CompletedProjectiveTensor ℝ
      (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ) →L[ℝ] Lp ℝ r μ :=
    (ContinuousLinearMap.apply ℝ (Lp ℝ r μ) m).comp
      (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ))
  have hF : F₁ = F₂ := TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun ψ g ↦ by
    simp only [F₁, F₂, ContinuousLinearMap.comp_apply, cptToBochnerLp,
      TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
      TauCeti.ProjectiveTensor.liftIsometry_apply_tmul,
      TauCeti.CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply]
    change KoetheBochner.evalDualCLM (toLipZeroDual ℝ 0 m)
      (KoetheBochner.lpEquivBochnerLp.symm (dualBilinearToBochnerLp ψ g)) = ψ m • g
    rw [dualBilinearToBochnerLp_apply, LinearIsometryEquiv.symm_apply_apply,
      KoetheBochner.evalDualCLM_tensorToKoetheBochner, TensorProduct.contractStrongDual_tmul,
      toLipZeroDual_apply, LinearIsometryEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hF u

private lemma ker_toContinuousLinearMap_le_ker_cptToBochnerLp :
    (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ)).ker ≤
      LinearMap.ker (cptToBochnerLp (μ := μ) (r := r)).toLinearMap := by
  intro u hu
  change u ∈ LinearMap.ker (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ
    (ArensEellsSpace ℝ) (Lp ℝ r μ)).toLinearMap at hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu ⊢
  have hq (q : ℚ) : ∀ᵐ ω ∂μ, (cptToBochnerLp (μ := μ) (r := r) u) ω (q : ℝ) = 0 := by
    have hev := evalDualCLM_cptToBochnerLp (μ := μ) (r := r) u (ArensEellsSpace.molecule 0 (q : ℝ))
    rw [hu, zero_apply] at hev
    have hcoe := KoetheBochner.coeFn_toAEEqFun_evalDualCLM (μ := μ)
      (toLipZeroDual ℝ 0 (ArensEellsSpace.molecule 0 (q : ℝ)))
      (KoetheBochner.lpEquivBochnerLp.symm (cptToBochnerLp (μ := μ) (r := r) u))
    rw [hev, map_zero] at hcoe
    filter_upwards [hcoe, (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with ω h1 h0
    rw [KoetheBochner.val_lpEquivBochnerLp_symm, toLipZeroDual_molecule] at h1
    exact h1.symm.trans h0
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hq, Lp.coeFn_zero (LipZero ℝ 0) r μ] with ω hω h0
  rw [h0, Pi.zero_apply]
  exact lipZero_eq_of_forall_rat fun q ↦ by simpa only [LipZero.zero_apply] using hω q

private def nuclearOperatorToBochnerLp :
    TauCeti.NuclearOperator ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ) →L[ℝ] Lp (LipZero ℝ 0) r μ :=
  let Q := (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ
    (ArensEellsSpace ℝ) (Lp ℝ r μ)).ker.liftQ
    (cptToBochnerLp (μ := μ) (r := r)).toLinearMap
    ker_toContinuousLinearMap_le_ker_cptToBochnerLp
  LinearMap.mkContinuous
    (Q ∘ₗ (TauCeti.NuclearOperator.quotKerEquiv ℝ
      (ArensEellsSpace ℝ) (Lp ℝ r μ)).symm.toLinearIsometry.toLinearMap)
    1 (fun T ↦ by
      rw [one_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hgauge_lt : TauCeti.nuclearGauge ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ) T.1 <
          ENNReal.ofReal (‖T‖ + ε) := by
        rw [← TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge T]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (add_pos_of_nonneg_of_pos (norm_nonneg T) hε)).mpr (lt_add_of_pos_right _ hε)
      obtain ⟨u, hu_eq, hu_norm⟩ :=
        TauCeti.exists_toContinuousLinearMap_eq_of_nuclearGauge_lt hgauge_lt
      have hquot_eq : (TauCeti.NuclearOperator.quotKerEquiv ℝ
          (ArensEellsSpace ℝ) (Lp ℝ r μ)).symm T = Submodule.Quotient.mk u := by
        apply (TauCeti.NuclearOperator.quotKerEquiv ℝ _ _).injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact TauCeti.OperatorGauge.Carrier.ext (by
          rw [TauCeti.NuclearOperator.toContinuousLinearMap_quotKerEquiv_mk, hu_eq])
      change ‖Q ((TauCeti.NuclearOperator.quotKerEquiv ℝ _ _).symm T)‖ ≤ ‖T‖ + ε
      rw [hquot_eq, Submodule.liftQ_apply, ContinuousLinearMap.coe_coe]
      have hu_real : ‖u‖ < ‖T‖ + ε := by
        rw [← ENNReal.toReal_ofReal (add_pos_of_nonneg_of_pos (norm_nonneg T) hε).le,
          ← toReal_eNorm]
        exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hu_norm
      exact ((cptToBochnerLp.le_of_opNorm_le norm_cptToBochnerLp_le u).trans_eq
        (one_mul _)).trans hu_real.le)

private lemma norm_nuclearOperatorToBochnerLp_le :
    ‖nuclearOperatorToBochnerLp (μ := μ) (r := r)‖ ≤ 1 := by
  dsimp only [nuclearOperatorToBochnerLp]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma nuclearOperatorToBochnerLp_mk'_of_eq
    {N : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ)}
    {u : TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ)}
    (hu : TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ
      (ArensEellsSpace ℝ) (Lp ℝ r μ) u = N.1) :
    nuclearOperatorToBochnerLp (TauCeti.NuclearOperator.mk' N.2) = cptToBochnerLp u := by
  have hquot : (TauCeti.NuclearOperator.quotKerEquiv ℝ
      (ArensEellsSpace ℝ) (Lp ℝ r μ)).symm (TauCeti.NuclearOperator.mk' N.2) =
      Submodule.Quotient.mk u := by
    apply (TauCeti.NuclearOperator.quotKerEquiv ℝ _ _).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact TauCeti.OperatorGauge.Carrier.ext (by
      rw [TauCeti.NuclearOperator.toContinuousLinearMap_quotKerEquiv_mk, hu,
        TauCeti.NuclearOperator.toContinuousLinearMap_mk'])
  change Submodule.liftQ _ (cptToBochnerLp (μ := μ) (r := r)).toLinearMap
    ker_toContinuousLinearMap_le_ker_cptToBochnerLp
    ((TauCeti.NuclearOperator.quotKerEquiv ℝ _ _).symm (TauCeti.NuclearOperator.mk' N.2)) = _
  rw [hquot, Submodule.liftQ_apply]; rfl

end NuclearHelpers

section NuclearIdentification
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- Canonical `ℝ`-linear map from the nuclear operators `ArensEellsSpace ℝ →L[ℝ] Lp ℝ r μ` into
`StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)` for finite measures `μ` and `1 ≤ q ≤ p < ∞`
with `q⁻¹ = p⁻¹ + r⁻¹`. -/
def nuclearToStronglyLatticeLipschitz
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ) →ₗ[ℝ]
      StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ) :=
  (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm.toLinearIsometry.toLinearMap ∘ₗ
    (nuclearOperatorToBochnerLp (μ := μ) (r := r)).toLinearMap ∘ₗ
    { toFun := fun N ↦ TauCeti.NuclearOperator.mk' N.2
      map_add' := fun _ _ ↦ TauCeti.OperatorGauge.Carrier.ext (by simp)
      map_smul' := fun _ _ ↦ TauCeti.OperatorGauge.Carrier.ext (by simp) }

private lemma nuclearToStronglyLatticeLipschitz_apply
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (N : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ)) :
    nuclearToStronglyLatticeLipschitz hp hq_le_p hqr N =
      (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm
        (nuclearOperatorToBochnerLp (TauCeti.NuclearOperator.mk' N.2)) :=
  rfl

/-- **Series-representation compatibility**: for any nuclear operator
`N x = ∑' n, ψ n x • g n` with `∑' n, ‖ψ n‖ * ‖g n‖ < ∞`, `nuclearToStronglyLatticeLipschitz`
maps `N` to the strongly lattice Lipschitz operator represented in `L^r(μ; LipZero ℝ 0)` by the
convergent series `∑' n, lpEquivBochnerLp (tensorToKoetheBochner (arensEellsDualEquiv ψ n ⊗ₜ g n))`.
-/
theorem nuclearToStronglyLatticeLipschitz_eq_tsum_of_hasSum
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (N : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ))
    {ψ : ℕ → StrongDual ℝ (ArensEellsSpace ℝ)} {g : ℕ → Lp ℝ r μ}
    (hψg : Summable fun n ↦ ‖ψ n‖ * ‖g n‖) (hN : ∀ x, HasSum (fun n ↦ ψ n x • g n) (N.1 x)) :
    Summable (fun n ↦ KoetheBochner.lpEquivBochnerLp (KoetheBochner.tensorToKoetheBochner (μ := μ)
      (arensEellsDualEquiv ℝ 0 (ψ n) ⊗ₜ[ℝ] g n))) ∧
      nuclearToStronglyLatticeLipschitz hp hq_le_p hqr N =
        (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm
          (∑' n, KoetheBochner.lpEquivBochnerLp (KoetheBochner.tensorToKoetheBochner (μ := μ)
            (arensEellsDualEquiv ℝ 0 (ψ n) ⊗ₜ[ℝ] g n))) := by
  have hs_term : Summable fun n ↦
      ((⟨ψ n ⊗ₜ g n⟩ : TauCeti.ProjectiveTensor ℝ
          (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ)) :
        TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ)) :=
    .of_norm_bounded hψg fun n ↦ TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le (ψ n) (g n)
  let u := ∑' n, ((⟨ψ n ⊗ₜ g n⟩ : TauCeti.ProjectiveTensor ℝ
    (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ)) :
    TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ r μ))
  have hu_eq : TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ
      (ArensEellsSpace ℝ) (Lp ℝ r μ) u = N.1 := by
    apply ContinuousLinearMap.ext; intro x
    have hx := ((ContinuousLinearMap.apply ℝ (Lp ℝ r μ) x).comp
      (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ
        (ArensEellsSpace ℝ) (Lp ℝ r μ))).hasSum hs_term.hasSum
    simp only [ContinuousLinearMap.comp_apply,
      TauCeti.CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply] at hx
    exact hx.unique (hN x)
  have hL_sum : HasSum
      (fun n ↦ KoetheBochner.lpEquivBochnerLp (KoetheBochner.tensorToKoetheBochner (μ := μ)
        (arensEellsDualEquiv ℝ 0 (ψ n) ⊗ₜ[ℝ] g n)))
      (cptToBochnerLp (μ := μ) (r := r) u) := by
    refine ((cptToBochnerLp (μ := μ) (r := r)).hasSum hs_term.hasSum).congr_fun fun n ↦ ?_
    simp only [cptToBochnerLp, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
      TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
    rfl
  refine ⟨hL_sum.summable, ?_⟩
  rw [nuclearToStronglyLatticeLipschitz_apply, nuclearOperatorToBochnerLp_mk'_of_eq hu_eq,
    hL_sum.tsum_eq]

/-- **Representation-independence via constant evaluation on pointed Dirac molecules**: for every
nuclear operator `N` and every scalar `c : ℝ`, applying `nuclearToStronglyLatticeLipschitz ... N` to
the constant function `c` agrees `μ`-a.e. with `N.1 (molecule 0 c)`. -/
theorem coeFn_nuclearToStronglyLatticeLipschitz_const
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (N : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ)) (c : ℝ) :
    (nuclearToStronglyLatticeLipschitz hp hq_le_p hqr N
      (KoetheFunctionSpace.const μ (Lp ℝ p μ) c) : Ω → ℝ) =ᵐ[μ]
      (N.1 (ArensEellsSpace.molecule 0 c) : Ω → ℝ) := by
  let Φ := nuclearOperatorToBochnerLp (μ := μ) (r := r) (TauCeti.NuclearOperator.mk' N.2)
  have h1 := StronglyLatticeLipschitz.coeFn_toAEEqFun_lpEquivBochnerLp_symm_apply
    hp hq_le_p hqr Φ (KoetheFunctionSpace.const μ (Lp ℝ p μ) c)
  obtain ⟨u, hu⟩ := TauCeti.mem_nuclearOperators.mp N.2
  have hΦ_eq : Φ = cptToBochnerLp (μ := μ) (r := r) u := nuclearOperatorToBochnerLp_mk'_of_eq hu
  have hev := evalDualCLM_cptToBochnerLp (μ := μ) (r := r) u (ArensEellsSpace.molecule 0 c)
  rw [← hΦ_eq, hu] at hev
  have h2 := KoetheBochner.coeFn_toAEEqFun_evalDualCLM (μ := μ)
    (toLipZeroDual ℝ 0 (ArensEellsSpace.molecule 0 c)) (KoetheBochner.lpEquivBochnerLp.symm Φ)
  rw [hev, KoetheFunctionSpace.toAEEqFun_lp] at h2
  rw [nuclearToStronglyLatticeLipschitz_apply]
  filter_upwards [h1, ae_const_lp μ (p := p) c, h2] with ω hω₁ hωc hω₂
  rw [KoetheBochner.val_lpEquivBochnerLp_symm, toLipZeroDual_molecule] at hω₂
  rw [hωc] at hω₁
  exact hω₁.trans hω₂.symm

/-- Injectivity of `nuclearToStronglyLatticeLipschitz`: distinct nuclear operators
`ArensEellsSpace ℝ →L[ℝ] Lp ℝ r μ` induce distinct strongly lattice Lipschitz operators. -/
theorem nuclearToStronglyLatticeLipschitz_injective
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    Function.Injective (nuclearToStronglyLatticeLipschitz (μ := μ) hp hq_le_p hqr) := by
  rw [injective_iff_map_eq_zero]
  intro N hN0
  have hmol (c : ℝ) : N.1 (ArensEellsSpace.molecule 0 c) = 0 := by
    apply Lp.ext
    have hconst0 : (nuclearToStronglyLatticeLipschitz hp hq_le_p hqr N
        (KoetheFunctionSpace.const μ (Lp ℝ p μ) c) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := by
      simpa only [hN0, StronglyLatticeLipschitz.zero_apply] using Lp.coeFn_zero ℝ q μ
    exact (coeFn_nuclearToStronglyLatticeLipschitz_const hp hq_le_p hqr N c).symm.trans
      (hconst0.trans (Lp.coeFn_zero ℝ r μ).symm)
  have hker : ∀ m ∈ Submodule.span ℝ (Set.range (ArensEellsSpace.molecule (0 : ℝ))),
      N.1 m = 0 := fun m hm ↦
    Submodule.span_induction (fun _ ⟨c, hc⟩ ↦ hc ▸ hmol c) (map_zero N.1)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hm
  have hN1_zero : N.1 = 0 := ContinuousLinearMap.ext fun m ↦ by
    have hm_cl : m ∈ closure (Submodule.span ℝ (Set.range (ArensEellsSpace.molecule (0 : ℝ))) :
        Set (ArensEellsSpace ℝ)) := by
      rw [(ArensEellsSpace.dense_span_range_molecule 0).closure_eq]
      exact Set.mem_univ m
    have himg : N.1 m ∈ closure (N.1 '' (Submodule.span ℝ
        (Set.range (ArensEellsSpace.molecule (0 : ℝ))) : Set (ArensEellsSpace ℝ))) :=
      image_closure_subset_closure_image N.1.continuous ⟨m, hm_cl, rfl⟩
    exact isClosed_singleton.closure_subset_iff.mpr
      (by rintro _ ⟨q, hq, rfl⟩; exact hker q hq) himg
  exact Subtype.ext hN1_zero

/-- Contractive nuclear-norm bound: the `SLL(L^p, L^q)` norm of
`nuclearToStronglyLatticeLipschitz hp hq_le_p hqr N` is at most the nuclear norm of `N.1`. -/
theorem norm_nuclearToStronglyLatticeLipschitz_le
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (N : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ)) :
    ‖nuclearToStronglyLatticeLipschitz hp hq_le_p hqr N‖ ≤
      (TauCeti.nuclearGauge ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ) N.1).toReal := by
  rw [nuclearToStronglyLatticeLipschitz_apply, LinearIsometryEquiv.norm_map]
  calc ‖nuclearOperatorToBochnerLp (μ := μ) (r := r) (TauCeti.NuclearOperator.mk' N.2)‖
      ≤ 1 * ‖TauCeti.NuclearOperator.mk' N.2‖ :=
        (nuclearOperatorToBochnerLp (μ := μ) (r := r)).le_of_opNorm_le
          (norm_nuclearOperatorToBochnerLp_le (μ := μ) (r := r)) _
    _ = (TauCeti.nuclearGauge ℝ (ArensEellsSpace ℝ) (Lp ℝ r μ) N.1).toReal := by
        rw [one_mul, TauCeti.OperatorGauge.Carrier.norm_def,
          TauCeti.NuclearOperator.toContinuousLinearMap_mk']

end NuclearIdentification

/-! ### 2. Complete-Measure Infinite-Dimensional Nonlinear Joint Non-Vacuity Witness -/

section JointWitness

/-- Pointed `1`-Lipschitz sine function `x ↦ Real.sin x` in `OptimalTransport.LipZero ℝ 0`. -/
@[expose] def sinLipZero : LipZero ℝ 0 where
  toFun := Real.sin
  lipschitz := ⟨1, Real.lipschitzWith_sin⟩
  map_zero_pt := Real.sin_zero

@[simp, grind =] theorem sinLipZero_apply (x : ℝ) : sinLipZero x = Real.sin x := rfl

/-- The `LipZero` norm of `sinLipZero` is at most `1`. -/
theorem norm_sinLipZero_le_one : ‖sinLipZero‖ ≤ 1 :=
  (LipZero.norm_le_one_iff_lipschitzWith sinLipZero).mpr Real.lipschitzWith_sin

private abbrev CompletedIcc : Type :=
  NullMeasurableSpace (Set.Icc (0 : ℝ) 1) (Measure.comap Subtype.val (volume : Measure ℝ))

private abbrev iccVal (w : CompletedIcc) : ℝ := (w : Set.Icc (0 : ℝ) 1).1

private lemma completedIccVolume_preimage_joint {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1) :
    completedIccVolume (iccVal ⁻¹' S) = volume S := by
  rw [completedIccVolume_def]
  change (Measure.comap Subtype.val (volume : Measure ℝ)) (Subtype.val ⁻¹' S) = volume S
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ MeasurableSet.subtype_image measurableSet_Icc ht) volume
      (measurable_subtype_coe hS),
    Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hsub]

private lemma exists_of_ae_imp_mem_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (hμ : μ S ≠ 0) {P : Ω → Prop} (hae : ∀ᵐ ω ∂μ, ω ∈ S → P ω) :
    ∃ ω ∈ S, P ω := by
  by_contra hno; push Not at hno
  have hsub : S ⊆ {ω | ¬ (ω ∈ S → P ω)} := fun ω hω h ↦ hno ω hω (h hω)
  exact hμ (measure_mono_null hsub (ae_iff.mp hae))

private lemma memLp_two_id_completedIcc : MemLp iccVal 2 completedIccVolume := by
  have hmeas : Measurable iccVal :=
    (measurable_subtype_coe : Measurable (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).nullMeasurable
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun w ↦ ?_)
  have hw := (w : Set.Icc (0 : ℝ) 1).2
  rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2

private def idMulCompletedIcc :
    MultiplierSpace completedIccVolume
      (Lp ℝ 2 completedIccVolume) (Lp ℝ 1 completedIccVolume) :=
  (MultiplierSpace.lpEquivLp (by norm_num) (by norm_num)
    (ENNReal.HolderTriple.inv_add_inv_eq_inv (2 : ℝ≥0∞) 2 1).symm).symm
    (memLp_two_id_completedIcc.toLp iccVal)

/-- Spatially inhomogeneous nonlinear superposition operator `(T f)(w) = w * Real.sin (f w)`
from `L²(completedIccVolume)` to `L¹(completedIccVolume)` over the complete finite Lebesgue
measure on `[0, 1]`, defined via `tensorToSLL` on `sinLipZero ⊗ₜ w`. -/
def sinWeightedOp :
    StronglyLatticeLipschitz completedIccVolume
      (Lp ℝ 2 completedIccVolume) (Lp ℝ 1 completedIccVolume) :=
  tensorToSLL (sinLipZero ⊗ₜ[ℝ] idMulCompletedIcc)

/-- Almost-everywhere pointwise formula `(sinWeightedOp f) w = (w : ℝ) * Real.sin (f w)` over
`completedIccVolume`. -/
theorem coeFn_sinWeightedOp (f : Lp ℝ 2 completedIccVolume) :
    (sinWeightedOp f : _ → ℝ) =ᵐ[completedIccVolume]
      fun w ↦ (w : Set.Icc (0 : ℝ) 1).1 * Real.sin (f w) := by
  have hid_ae : idMulCompletedIcc.val =ᵐ[completedIccVolume] iccVal := by
    dsimp only [idMulCompletedIcc]
    rw [MultiplierSpace.val_lpEquivLp_symm]
    exact memLp_two_id_completedIcc.coeFn_toLp
  dsimp only [sinWeightedOp]
  filter_upwards [coeFn_toAEEqFun_tensorToSLL_tmul sinLipZero idMulCompletedIcc f, hid_ae]
    with w hw hid
  simpa only [KoetheFunctionSpace.toAEEqFun_lp, sinLipZero_apply, hid, mul_comm] using hw

private lemma not_finiteDimensional_lp_completedIcc {s : ℝ≥0∞} [Fact (1 ≤ s)] :
    ¬ FiniteDimensional ℝ (Lp ℝ s completedIccVolume) := by
  let μ_c := completedIccVolume
  intro hfin_dim
  let n : ℕ := Module.finrank ℝ (Lp ℝ s μ_c) + 1
  let I : ℕ → Set CompletedIcc := fun k ↦
    iccVal ⁻¹' Set.Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)
  have hI_meas (k : ℕ) : MeasurableSet (I k) :=
    (measurable_subtype_coe measurableSet_Ioc).nullMeasurableSet
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    have hlt : ∀ {j k : ℕ}, j < k → Disjoint (I j) (I k) := fun {j k} hjk ↦
      Set.disjoint_left.mpr fun t htj htk ↦ by
        have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hjk)
        linarith [(Set.mem_Ioc.mp htj).1, (Set.mem_Ioc.mp htk).2]
    intro j k hne; exact (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm
  have hI_pos (k : ℕ) : 0 < μ_c (I k) := by
    have hsub : Set.Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ ⟨h1, h2⟩ ↦ ⟨(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1)).le.trans h1.le,
        h2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
    rw [completedIccVolume_preimage_joint measurableSet_Ioc hsub, Real.volume_Ioc,
      ENNReal.ofReal_pos, sub_pos, pow_succ]
    linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]
  let e : Fin n → Lp ℝ s μ_c := fun k ↦
    indicatorConstLp s (hI_meas k) (measure_lt_top μ_c (I k)).ne (1 : ℝ)
  have hlin : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc k₀
    have hzero : (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (∑ k : Fin n, c k • e k) :
        CompletedIcc → ℝ) =ᵐ[μ_c] 0 := by rw [hc, map_zero]; exact AEEqFun.coeFn_zero
    have hterm (k : Fin n) (_ : k ∈ Finset.univ) :
        (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (c k • e k) : CompletedIcc → ℝ) =ᵐ[μ_c]
          fun w ↦ c k * (I k).indicator (fun _ ↦ (1 : ℝ)) w := by
      rw [map_smul]
      filter_upwards [AEEqFun.coeFn_smul (c k) (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (e k)),
        indicatorConstLp_coeFn (p := s) (hs := hI_meas k)
          (hμs := (measure_lt_top μ_c (I k)).ne) (c := (1 : ℝ))] with w hsm hind
      rw [hsm, Pi.smul_apply, smul_eq_mul, KoetheFunctionSpace.toAEEqFun_lp, hind]
    have hsum_ae : ∀ᵐ w ∂μ_c, w ∈ I k₀ → c k₀ = 0 := by
      filter_upwards [hzero,
        (map_sum (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (X := Lp ℝ s μ_c))
          (fun k ↦ c k • e k) Finset.univ) ▸
          AEEqFun.coeFn_fun_finsetSum Finset.univ
            (fun k ↦ KoetheFunctionSpace.toAEEqFun (μ := μ_c) (c k • e k)),
        Finset.univ.eventually_all.mpr hterm] with w hw0 hsum hterms hwI
      rw [hsum, Finset.sum_congr rfl hterms, Finset.sum_eq_single k₀] at hw0
      · simpa only [Set.indicator_of_mem hwI, mul_one, Pi.zero_apply] using hw0
      · intro k _ hne
        have hnot : w ∉ I k := Set.disjoint_left.mp (hI_disj (Fin.val_ne_of_ne hne).symm) hwI
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
    by_contra hc0
    obtain ⟨_, _, hc_eq⟩ := exists_of_ae_imp_mem_joint (hI_pos k₀).ne' hsum_ae
    exact hc0 hc_eq
  have hle := hlin.fintype_card_le_finrank; rw [Fintype.card_fin] at hle; omega

/-- **Intended-domain infinite-dimensional nonlinear joint witness**: on the complete finite
Lebesgue measure `μ_c = completedIccVolume` (`IsFiniteMeasure μ_c`, `μ_c.IsComplete`,
`μ_c Set.univ ≠ 0`) with `p = 2, q = 1, r = 2`, both `L²(μ_c)` and `L¹(μ_c)` are
infinite-dimensional, `sinWeightedOp` is nonzero, genuinely nonlinear, and lies in the image of
`nuclearToStronglyLatticeLipschitz`, while all hypotheses of the Fatou representation theorem,
simple-tensor density isometry, Lebesgue tensor isometry, simple-function boundedness
characterizations, and nuclear operator theorems hold simultaneously. -/
theorem intended_domain_nonlinear_sll_lp_two_one_Icc :
    let Ω₀ := NullMeasurableSpace (Set.Icc (0 : ℝ) 1)
      (Measure.comap Subtype.val (volume : Measure ℝ))
    let μ_c : Measure Ω₀ := completedIccVolume
    have hqr : (1 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
      (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1).symm
    IsFiniteMeasure μ_c ∧ μ_c.IsComplete ∧ μ_c Set.univ ≠ 0 ∧
      ¬ FiniteDimensional ℝ (Lp ℝ 2 μ_c) ∧
      ¬ FiniteDimensional ℝ (Lp ℝ 1 μ_c) ∧
      0 < ‖sinWeightedOp‖ ∧
      (¬ ∃ L : Lp ℝ 2 μ_c →ₗ[ℝ] Lp ℝ 1 μ_c, ∀ f, sinWeightedOp f = L f) ∧
      (∃ N : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ 2 μ_c),
        nuclearToStronglyLatticeLipschitz (by norm_num) (by norm_num) hqr N = sinWeightedOp) ∧
      IsBanachFunctionSpace μ_c (Lp ℝ 2 μ_c) ∧
      IsBanachFunctionSpace μ_c (Lp ℝ 1 μ_c) ∧
      HasFatouProperty μ_c (Lp ℝ 1 μ_c) ∧
      (Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (X := Lp ℝ 2 μ_c)) ⊆
        Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (X := Lp ℝ 1 μ_c))) ∧
      Dense {Φ : KoetheBochner μ_c (MultiplierSpace μ_c (Lp ℝ 2 μ_c) (Lp ℝ 1 μ_c)) (LipZero ℝ 0) |
        ∃ s : SimpleFunc Ω₀ (LipZero ℝ 0), Φ.val = AEEqFun.mk s s.aestronglyMeasurable} ∧
      (1 : ℝ≥0∞) ≤ 1 ∧ (1 : ℝ≥0∞) < 2 ∧ (2 : ℝ≥0∞) ≠ ∞ ∧
      (1 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
  let μ_c : Measure CompletedIcc := completedIccVolume
  have hqr : (1 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1).symm
  let f₀ : Lp ℝ 2 μ_c := KoetheFunctionSpace.const μ_c (Lp ℝ 2 μ_c) (Real.pi / 2)
  have hTf₀_ae : (sinWeightedOp f₀ : CompletedIcc → ℝ) =ᵐ[μ_c] iccVal := by
    filter_upwards [coeFn_sinWeightedOp f₀, ae_const_lp μ_c (p := 2) (Real.pi / 2)] with w hw hfw
    rw [hw, hfw, Real.sin_pi_div_two, mul_one]
  let S_half : Set CompletedIcc := iccVal ⁻¹' Set.Icc (1 / 2 : ℝ) 1
  have hμ_sub : μ_c S_half ≠ 0 := by
    rw [completedIccVolume_preimage_joint measurableSet_Icc
      (Set.Icc_subset_Icc_left (by norm_num)), Real.volume_Icc]
    norm_num
  have hf₀_ne : sinWeightedOp f₀ ≠ 0 := fun h0 ↦ by
    have hae0 : ∀ᵐ w ∂μ_c, w ∈ S_half → iccVal w = 0 := by
      filter_upwards [hTf₀_ae, h0 ▸ Lp.coeFn_zero ℝ 1 μ_c] with w hw1 hw0 _
      exact hw1.symm.trans hw0
    obtain ⟨w, hw, hw0⟩ := exists_of_ae_imp_mem_joint hμ_sub hae0
    linarith [(Set.mem_Icc.mp hw).1]
  have hnorm_pos : 0 < ‖sinWeightedOp‖ := by
    by_contra hle
    have h0 : ‖sinWeightedOp‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    exact hf₀_ne (by rw [norm_eq_zero.mp h0, StronglyLatticeLipschitz.zero_apply])
  have hnonlin : ¬ ∃ L : Lp ℝ 2 μ_c →ₗ[ℝ] Lp ℝ 1 μ_c, ∀ f, sinWeightedOp f = L f := by
    rintro ⟨L, hL⟩
    have h2f₀ : (2 : ℝ) • f₀ = KoetheFunctionSpace.const μ_c (Lp ℝ 2 μ_c) Real.pi := by
      dsimp only [f₀]
      rw [KoetheFunctionSpace.const_def, KoetheFunctionSpace.const_def, smul_smul,
        show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
    have heq : sinWeightedOp ((2 : ℝ) • f₀) = (2 : ℝ) • sinWeightedOp f₀ := by
      rw [hL, map_smul, ← hL]
    have hLHS_ae : (sinWeightedOp ((2 : ℝ) • f₀) : CompletedIcc → ℝ) =ᵐ[μ_c] fun _ ↦ 0 := by
      filter_upwards [coeFn_sinWeightedOp ((2 : ℝ) • f₀),
        h2f₀ ▸ ae_const_lp μ_c (p := 2) Real.pi] with w hw hfw
      rw [hw, hfw, Real.sin_pi, mul_zero]
    have hRHS_ae : (((2 : ℝ) • sinWeightedOp f₀ : Lp ℝ 1 μ_c) : CompletedIcc → ℝ) =ᵐ[μ_c]
        fun w ↦ 2 * iccVal w := by
      filter_upwards [Lp.coeFn_smul (2 : ℝ) (sinWeightedOp f₀), hTf₀_ae] with w hsm hw
      rw [hsm, Pi.smul_apply, smul_eq_mul, hw]
    have hRHS_ae' : (sinWeightedOp ((2 : ℝ) • f₀) : CompletedIcc → ℝ) =ᵐ[μ_c]
        fun w ↦ 2 * iccVal w := by rw [heq]; exact hRHS_ae
    have hae_bad : ∀ᵐ w ∂μ_c, w ∈ S_half → 2 * iccVal w = 0 := by
      filter_upwards [hLHS_ae, hRHS_ae'] with w h1 h2 _
      exact h2.symm.trans h1
    obtain ⟨w, hw, h2w⟩ := exists_of_ae_imp_mem_joint hμ_sub hae_bad
    linarith [(Set.mem_Icc.mp hw).1]
  have hnuc : ∃ N : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ 2 μ_c),
      nuclearToStronglyLatticeLipschitz (by norm_num) (by norm_num) hqr N = sinWeightedOp := by
    let ψ₀ : StrongDual ℝ (ArensEellsSpace ℝ) := (arensEellsDualEquiv ℝ 0).symm sinLipZero
    let g₀ : Lp ℝ 2 μ_c := memLp_two_id_completedIcc.toLp iccVal
    let N₀ : TauCeti.nuclearOperators ℝ (ArensEellsSpace ℝ) (Lp ℝ 2 μ_c) :=
      ⟨ψ₀.smulRight g₀, TauCeti.smulRight_mem_nuclearOperators ψ₀ g₀⟩
    let u₀ : TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ 2 μ_c) :=
      ((⟨ψ₀ ⊗ₜ g₀⟩ : TauCeti.ProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ 2 μ_c)) :
        TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ (ArensEellsSpace ℝ)) (Lp ℝ 2 μ_c))
    have hu₀ : TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℝ
        (ArensEellsSpace ℝ) (Lp ℝ 2 μ_c) u₀ = N₀.1 :=
      TauCeti.CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul ψ₀ g₀
    have hcpt : cptToBochnerLp (μ := μ_c) (r := 2) u₀ =
        KoetheBochner.lpEquivBochnerLp (KoetheBochner.tensorToKoetheBochner (μ := μ_c)
          (sinLipZero ⊗ₜ[ℝ] g₀)) := by
      simp only [u₀, cptToBochnerLp, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
        TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
      change dualBilinearToBochnerLp ψ₀ g₀ = _
      rw [dualBilinearToBochnerLp_apply, LinearIsometryEquiv.apply_symm_apply]
    refine ⟨N₀, DFunLike.ext _ _ fun f ↦ Lp.ext ?_⟩
    rw [nuclearToStronglyLatticeLipschitz_apply, nuclearOperatorToBochnerLp_mk'_of_eq hu₀, hcpt]
    let K := KoetheBochner.tensorToKoetheBochner (μ := μ_c) (sinLipZero ⊗ₜ[ℝ] g₀)
    have h1 := StronglyLatticeLipschitz.coeFn_toAEEqFun_lpEquivBochnerLp_symm_apply
      (μ := μ_c) (p := 2) (q := 1) (r := 2) (by norm_num) (by norm_num) hqr
      (KoetheBochner.lpEquivBochnerLp K) f
    have h2 : (KoetheBochner.lpEquivBochnerLp K : CompletedIcc → LipZero ℝ 0) =ᵐ[μ_c]
        fun w ↦ iccVal w • sinLipZero := by
      change ((KoetheBochner.lpEquivBochnerLp K : CompletedIcc →ₘ[μ_c] LipZero ℝ 0) :
        CompletedIcc → LipZero ℝ 0) =ᵐ[μ_c] _
      rw [KoetheBochner.coe_lpEquivBochnerLp]
      filter_upwards [KoetheBochner.coeFn_val_tensorToKoetheBochner_tmul (μ := μ_c) sinLipZero g₀,
        memLp_two_id_completedIcc.coeFn_toLp] with w htm hg₀
      rw [htm, KoetheFunctionSpace.toAEEqFun_lp, hg₀]
    filter_upwards [h1, h2, coeFn_sinWeightedOp f] with w hw1 hw2 hsin
    rw [hw1, hw2, LipZero.smul_apply, sinLipZero_apply, hsin]
  have hbfs_mul : IsBanachFunctionSpace μ_c
      (MultiplierSpace μ_c (Lp ℝ 2 μ_c) (Lp ℝ 1 μ_c)) :=
    ⟨⟨(MultiplierSpace.lpEquivLp (by norm_num) (by norm_num) hqr).symm
        (KoetheFunctionSpace.constOne μ_c (Lp ℝ 2 μ_c)), by
      rw [MultiplierSpace.toAEEqFun_eq_val, MultiplierSpace.val_lpEquivLp_symm,
        ← KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_constOne]⟩⟩
  have hsub : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (X := Lp ℝ 2 μ_c)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ_c) (X := Lp ℝ 1 μ_c)) :=
    (MultiplierSpace.isBanachFunctionSpace_iff_range_subset (μ := μ_c)
      (X := Lp ℝ 2 μ_c) (Y := Lp ℝ 1 μ_c)).mp hbfs_mul
  have hdense := dense_simpleFunc_multiplier_koetheBochner_lp (μ := μ_c) (p := 2) (q := 1) (r := 2)
    (by norm_num) (by norm_num) hqr
  exact ⟨inferInstance, inferInstance, by rw [completedIccVolume_univ_eq_one]; exact one_ne_zero,
    not_finiteDimensional_lp_completedIcc, not_finiteDimensional_lp_completedIcc, hnorm_pos,
    hnonlin, hnuc, inferInstance, inferInstance, inferInstance, hsub, hdense,
    le_rfl, by norm_num, by norm_num, hqr⟩

end JointWitness

end Papers.arxiv_2406_03895
