module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v3, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.BargmannSeparability

/-!
# Time-Frequency Shift Invariance of Test Function and Distribution Spaces (`arXiv:2407.08435`)

Formalization of **Proposition 3.2** (`\label{Prop:TranslModTopSpaces}`,
`main.tex:1446–1506`) from P. K. Ratnakumar, J. Toft, and
J. Vindas, *Non-isometric translation and modulation invariant Hilbert spaces*
(`arXiv:2407.08435v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

For every $x, \xi \in \mathbf{R}^d$, the joint time-frequency shift
$f \mapsto e^{i\langle\cdot, \xi\rangle} f(\cdot - x)$ restricts and extends to a continuous
linear equivalence (and hence a homeomorphism) on each of the seven topological vector spaces in
`\eqref{Eq:TopVecSpacEmb}` and $\mathscr{D}'(\mathbf{R}^d)$:
$\mathcal{H}_\flat(\mathbf{R}^d)$, $\Sigma_1(\mathbf{R}^d)$, $\mathscr{S}(\mathbf{R}^d)$,
$\mathscr{S}'(\mathbf{R}^d)$, $\Sigma_1'(\mathbf{R}^d)$, $\mathcal{H}_\flat'(\mathbf{R}^d)$,
and $\mathscr{D}'(\mathbf{R}^d)$.

## Source correspondence

* Weyl map `\eqref{Eq:WeylMap}` on entire functions $A(\mathbf{C}^d) = \mathcal{A}_\flat'$:
  `weylMapCLM`, `weylMapCLE`.
* Bargmann–Weyl intertwining `\eqref{Eq:BargTranslMod}` on $\mathcal{H}_\flat'(\mathbf{R}^d)$:
  `tfShiftPilipovicDualCLE`, `tfShiftPilipovicDualCLE_temperedToPilipovicDualLM`.
* Proposition 3.2:
  `tfShiftSchwartzCLE`, `tfShiftTemperedCLE`, `tfShiftDistribCLE`, `tfShiftPilipovicDualCLE`,
  `tfShiftPilipovicFlatCLE`, `tfShiftSigmaOneDualCLE`, `tfShiftSigmaOneCLE`, and
  `tfShift_homeomorph_topSpaces`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2407_08435

open Complex Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace NNReal Real
open scoped RealInnerProductSpace SchwartzMap

section SchwartzTemperedAndDistrib

variable {d : ℕ}

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, mul_comm, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private def cleOfTfShiftSymm {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousConstSMul ℂ E]
    (op : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → E →L[ℂ] E)
    (hcomp : ∀ x₁ ξ₁ x₂ ξ₂, op x₁ ξ₁ ∘L op x₂ ξ₂ =
      Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) • op (x₁ + x₂) (ξ₁ + ξ₂))
    (hsymm : ∀ x ξ, op (-x) (-ξ) ∘L op x ξ =
      Complex.exp (Complex.I * ⟪x, ξ⟫) • ContinuousLinearMap.id ℂ E)
    (hzero : op 0 0 = ContinuousLinearMap.id ℂ E)
    (x ξ : EuclideanSpace ℝ (Fin d)) : E ≃L[ℂ] E :=
  let toOp := op x ξ
  let invOp := Complex.exp (-Complex.I * ⟪x, ξ⟫) • op (-x) (-ξ)
  { toLinearEquiv :=
      { toFun := toOp
        invFun := invOp
        left_inv := fun u ↦ by
          dsimp only [toOp, invOp]
          have h := DFunLike.congr_fun (hsymm x ξ) u
          simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply] at h ⊢
          rw [h, smul_smul, ← Complex.exp_add]
          have hz : -Complex.I * (⟪x, ξ⟫ : ℂ) + Complex.I * (⟪x, ξ⟫ : ℂ) = 0 := by ring
          rw [hz, Complex.exp_zero, one_smul]
        right_inv := fun u ↦ by
          dsimp only [toOp, invOp]
          have h := DFunLike.congr_fun (hcomp x ξ (-x) (-ξ)) u
          simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, inner_neg_right,
            Complex.ofReal_neg, smul_apply] at h ⊢
          rw [map_smul, h, add_neg_cancel, add_neg_cancel, hzero,
            ContinuousLinearMap.id_apply, smul_smul, ← Complex.exp_add]
          have hz : -Complex.I * (⟪x, ξ⟫ : ℂ) + -Complex.I * -(⟪x, ξ⟫ : ℂ) = 0 := by ring
          rw [hz, Complex.exp_zero, one_smul]
        map_add' := toOp.map_add'
        map_smul' := toOp.map_smul' }
    continuous_toFun := toOp.continuous
    continuous_invFun := invOp.continuous }

/-- Time-frequency shift `M_ξ T_x` as a continuous linear equivalence on `𝓢(ℝᵈ, ℂ)`. -/
def tfShiftSchwartzCLE (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  cleOfTfShiftSymm tfShiftSchwartz tfShiftSchwartz_comp tfShiftSchwartz_symm
    tfShiftSchwartz_zero x ξ

@[simp]
theorem tfShiftSchwartzCLE_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tfShiftSchwartzCLE x ξ φ = tfShiftSchwartz x ξ φ := by
  dsimp [tfShiftSchwartzCLE, cleOfTfShiftSymm]

private def schwartzSubmoduleTfShiftCLE {S : Submodule ℂ (𝓢(EuclideanSpace ℝ (Fin d), ℂ))}
    [TopologicalSpace S] [ContinuousConstSMul ℂ S]
    (op : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → S →L[ℂ] S)
    (hop : ∀ x ξ (φ : S), (op x ξ φ).1 = tfShiftSchwartz x ξ φ.1)
    (x ξ : EuclideanSpace ℝ (Fin d)) : S ≃L[ℂ] S :=
  let toOp := op x ξ
  let invOp := Complex.exp (-Complex.I * ⟪x, ξ⟫) • op (-x) (-ξ)
  { toLinearEquiv :=
      { toFun := toOp, invFun := invOp
        left_inv := fun φ ↦ Subtype.ext (by
          simp only [toOp, invOp, smul_apply, Submodule.coe_smul, hop]
          exact (tfShiftSchwartzCLE x ξ).left_inv φ.1)
        right_inv := fun φ ↦ Subtype.ext (by
          simp only [toOp, invOp, smul_apply, Submodule.coe_smul, hop]
          exact (tfShiftSchwartzCLE x ξ).right_inv φ.1)
        map_add' := toOp.map_add', map_smul' := toOp.map_smul' }
    continuous_toFun := toOp.continuous, continuous_invFun := invOp.continuous }

/-- Time-frequency shift `M_ξ T_x` as a homeomorphism on `𝓢(ℝᵈ, ℂ)`. -/
def tfShiftSchwartz_homeomorph (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃ₜ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (tfShiftSchwartzCLE x ξ).toHomeomorph

@[simp]
theorem tfShiftSchwartz_homeomorph_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tfShiftSchwartz_homeomorph x ξ φ = tfShiftSchwartz x ξ φ := by
  dsimp [tfShiftSchwartz_homeomorph]; exact tfShiftSchwartzCLE_apply x ξ φ

/-- Time-frequency shift `M_ξ T_x` as a continuous linear equivalence on `𝓢'(ℝᵈ, ℂ)`. -/
def tfShiftTemperedCLE (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  cleOfTfShiftSymm tfShiftTempered tfShiftTempered_comp tfShiftTempered_symm
    tfShiftTempered_zero x ξ

@[simp]
theorem tfShiftTemperedCLE_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    tfShiftTemperedCLE x ξ T = tfShiftTempered x ξ T := by
  dsimp [tfShiftTemperedCLE, cleOfTfShiftSymm]

/-- Time-frequency shift `M_ξ T_x` as a homeomorphism on `𝓢'(ℝᵈ, ℂ)`. -/
def tfShiftTempered_homeomorph (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) ≃ₜ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  (tfShiftTemperedCLE x ξ).toHomeomorph

@[simp]
theorem tfShiftTempered_homeomorph_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    tfShiftTempered_homeomorph x ξ T = tfShiftTempered x ξ T := by
  dsimp [tfShiftTempered_homeomorph]; exact tfShiftTemperedCLE_apply x ξ T

/-- Time-frequency shift `M_ξ T_x` as a continuous linear equivalence on `𝓓'(⊤, ℂ)`. -/
def tfShiftDistribCLE (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) ≃L[ℂ]
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
  cleOfTfShiftSymm tfShiftDistrib tfShiftDistrib_comp tfShiftDistrib_symm
    tfShiftDistrib_zero x ξ

@[simp]
theorem tfShiftDistribCLE_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    tfShiftDistribCLE x ξ T = tfShiftDistrib x ξ T := by
  dsimp [tfShiftDistribCLE, cleOfTfShiftSymm]

/-- Time-frequency shift `M_ξ T_x` as a homeomorphism on `𝓓'(⊤, ℂ)`. -/
def tfShiftDistrib_homeomorph (x ξ : EuclideanSpace ℝ (Fin d)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) ≃ₜ
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) :=
  (tfShiftDistribCLE x ξ).toHomeomorph

@[simp]
theorem tfShiftDistrib_homeomorph_apply (x ξ : EuclideanSpace ℝ (Fin d))
    (T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    tfShiftDistrib_homeomorph x ξ T = tfShiftDistrib x ξ T := by
  dsimp [tfShiftDistrib_homeomorph]; exact tfShiftDistribCLE_apply x ξ T

end SchwartzTemperedAndDistrib

section WeylAndPilipovicDual

private lemma weylMap_eq (d : ℕ) (w : Fin d → ℂ) (F : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    weylMap d w F z =
      Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
        ∑ j : Fin d, z j * starRingEnd ℂ (w j)) * F (z - w) := by
  change Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
    ∑ j : Fin d, z j * starRingEnd ℂ (w j)) * F (z - w) = _
  rfl

private theorem differentiable_weylMap (d : ℕ) (w : Fin d → ℂ) {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) : Differentiable ℂ (weylMap d w F) := by
  have hfn : weylMap d w F = fun z ↦
      Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
        ∑ j : Fin d, z j * starRingEnd ℂ (w j)) * F (z - w) :=
    funext (weylMap_eq d w F)
  rw [hfn]
  have hlin : Differentiable ℂ (fun z : Fin d → ℂ ↦
      -(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
        ∑ j : Fin d, z j * starRingEnd ℂ (w j)) :=
    (differentiable_const _).add (Differentiable.fun_sum fun j _ ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).differentiable.mul_const _)
  exact hlin.cexp.mul (hF.comp (differentiable_id.sub_const w))

private theorem weylMap_neg_self (d : ℕ) (w : Fin d → ℂ) (F : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    weylMap d (-w) (weylMap d w F) z = F z := by
  simp only [weylMap_eq, Pi.neg_apply, norm_neg, map_neg, mul_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add, Pi.add_apply, add_sub_cancel_right]
  rw [← mul_assoc, ← Complex.exp_add]
  have hexp : (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
      -∑ j : Fin d, z j * starRingEnd ℂ (w j)) +
      (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
      ∑ j : Fin d, (z j + w j) * starRingEnd ℂ (w j)) = 0 := by
    have hconj : ∀ j : Fin d, w j * starRingEnd ℂ (w j) = ((‖w j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsum : ∑ j : Fin d, (z j + w j) * starRingEnd ℂ (w j) =
        (∑ j : Fin d, z j * starRingEnd ℂ (w j)) + ∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_mul, hconj]
    rw [hsum]
    ring
  rw [hexp, Complex.exp_zero, one_mul]

private theorem norm_weylMap_le (d : ℕ) (w : Fin d → ℂ) (F : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    ‖weylMap d w F z‖ ≤
      Real.exp (-(1 / 2 : ℝ) * (∑ j : Fin d, ‖w j‖ ^ 2) +
        ∑ j : Fin d, ‖z j‖ * ‖w j‖) * ‖F (z - w)‖ := by
  rw [weylMap_eq, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h1 : (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ))).re =
      -(1 / 2 : ℝ) * ∑ j : Fin d, ‖w j‖ ^ 2 := by
    have hsum_cast : (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ j : Fin d, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
    rw [hsum_cast, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.add_re, h1, Complex.re_sum]
  gcongr with j _
  exact (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])

/-- The Weyl operator `W_w : A(ℂᵈ) →L[ℂ] A(ℂᵈ)` on `BargmannEntireSpace d`
(`\eqref{Eq:WeylMap}`). -/
def weylMapCLM (d : ℕ) (w : Fin d → ℂ) :
    BargmannEntireSpace d →L[ℂ] BargmannEntireSpace d :=
  let lm : BargmannEntireSpace d →ₗ[ℂ] BargmannEntireSpace d :=
    { toFun := fun F ↦ ⟨weylMap d w F.toFun, differentiable_weylMap d w F.differentiable'⟩
      map_add' := fun F G ↦ BargmannEntireSpace.ext (funext fun z ↦ by
        change weylMap d w (F.toFun + G.toFun) z = weylMap d w F.toFun z + weylMap d w G.toFun z
        simp only [weylMap_eq, Pi.add_apply, mul_add])
      map_smul' := fun c F ↦ BargmannEntireSpace.ext (funext fun z ↦ by
        change weylMap d w (c • F.toFun) z = c * weylMap d w F.toFun z
        simp only [weylMap_eq, Pi.smul_apply, smul_eq_mul]
        ring) }
  { toLinearMap := lm
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms_bargmannEntireSpace d)
        (withSeminorms_bargmannEntireSpace d) lm fun r ↦ ?_
      let r' : {t : ℝ // 0 < t} := ⟨r.1 + ‖w‖, add_pos_of_pos_of_nonneg r.2 (norm_nonneg w)⟩
      let C : ℝ≥0 := ⟨Real.exp (r.1 * ∑ j : Fin d, ‖w j‖), Real.exp_nonneg _⟩
      refine ⟨{r'}, C, fun F ↦ ?_⟩
      simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul]
      have hne : ((fun z ↦ ‖(lm F).toFun z‖) '' Metric.closedBall (0 : Fin d → ℂ) r.1).Nonempty :=
        ⟨_, ⟨0, Metric.mem_closedBall_self r.2.le, rfl⟩⟩
      refine csSup_le hne ?_
      rintro _ ⟨z, hz, rfl⟩
      change ‖weylMap d w F.toFun z‖ ≤ _
      have hz_norm : ‖z‖ ≤ r.1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzw_mem : z - w ∈ Metric.closedBall (0 : Fin d → ℂ) r'.1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_sub_le z w).trans (add_le_add_left hz_norm _)
      have hre : -(1 / 2 : ℝ) * (∑ j : Fin d, ‖w j‖ ^ 2) + ∑ j : Fin d, ‖z j‖ * ‖w j‖ ≤
          r.1 * ∑ j : Fin d, ‖w j‖ := by
        have hnonpos : -(1 / 2 : ℝ) * ∑ j : Fin d, ‖w j‖ ^ 2 ≤ 0 := by
          have : 0 ≤ ∑ j : Fin d, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
        have hsum_le : ∑ j : Fin d, ‖z j‖ * ‖w j‖ ≤ r.1 * ∑ j : Fin d, ‖w j‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right ((norm_le_pi_norm z j).trans hz_norm) (norm_nonneg _)
        linarith
      have hbdd : BddAbove ((fun ζ ↦ ‖F.toFun ζ‖) '' Metric.closedBall (0 : Fin d → ℂ) r'.1) :=
        ((ProperSpace.isCompact_closedBall (0 : Fin d → ℂ) r'.1).image
          F.differentiable'.continuous.norm).bddAbove
      have hF_le : ‖F.toFun (z - w)‖ ≤ entireSupSeminorm d r' F :=
        le_csSup hbdd ⟨z - w, hzw_mem, rfl⟩
      exact (norm_weylMap_le d w F.toFun z).trans
        (mul_le_mul (Real.exp_le_exp.2 hre) hF_le (norm_nonneg _) (Real.exp_nonneg _)) }

@[simp]
theorem weylMapCLM_apply (d : ℕ) (w : Fin d → ℂ) (F : BargmannEntireSpace d) (z : Fin d → ℂ) :
    (weylMapCLM d w F).toFun z = weylMap d w F.toFun z := by
  dsimp [weylMapCLM]

/-- The Weyl operator `W_w : A(ℂᵈ) ≃L[ℂ] A(ℂᵈ)` as a continuous linear equivalence
(`\eqref{Eq:WeylMap}`). -/
def weylMapCLE (d : ℕ) (w : Fin d → ℂ) :
    BargmannEntireSpace d ≃L[ℂ] BargmannEntireSpace d :=
  { toLinearEquiv :=
      { toFun := weylMapCLM d w, invFun := weylMapCLM d (-w)
        left_inv := fun F ↦ BargmannEntireSpace.ext (funext fun z ↦
          weylMap_neg_self d w F.toFun z)
        right_inv := fun F ↦ BargmannEntireSpace.ext (funext fun z ↦ by
          dsimp only [weylMapCLM]
          simpa [neg_neg] using weylMap_neg_self d (-w) F.toFun z)
        map_add' := (weylMapCLM d w).map_add', map_smul' := (weylMapCLM d w).map_smul' }
    continuous_toFun := (weylMapCLM d w).continuous
    continuous_invFun := (weylMapCLM d (-w)).continuous }

@[simp]
theorem weylMapCLE_apply (d : ℕ) (w : Fin d → ℂ) (F : BargmannEntireSpace d) (z : Fin d → ℂ) :
    (weylMapCLE d w F).toFun z = weylMap d w F.toFun z := by
  dsimp [weylMapCLE]; exact weylMapCLM_apply d w F z

/-- Complex phase-space parameter `u = \overline{x + iξ} / √2 ∈ ℂᵈ` entering
`\eqref{Eq:BargTranslMod}`. -/
def tfShiftU {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ :=
  fun j ↦ starRingEnd ℂ ((x j : ℂ) + Complex.I * (ξ j : ℂ)) / Real.sqrt 2

/-- Time-frequency shift `M_ξ T_x` as a continuous linear equivalence on
`PilipovicFlatDual d` ($\mathcal{H}_\flat'(\mathbf{R}^d)$), defined via `\eqref{Eq:BargTranslMod}`
and `\eqref{Eq:PilDistBarg}`. -/
def tfShiftPilipovicDualCLE (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    PilipovicFlatDual d ≃L[ℂ] PilipovicFlatDual d :=
  let c : ℂ := Complex.exp (Complex.I / 2 * (⟪x, ξ⟫ : ℂ))
  let hc : c ≠ 0 := Complex.exp_ne_zero _
  let mid : BargmannEntireSpace d ≃L[ℂ] BargmannEntireSpace d :=
    { toLinearEquiv :=
        { toFun := c • (weylMapCLE d (tfShiftU x ξ)).toContinuousLinearMap
          invFun := c⁻¹ • (weylMapCLE d (tfShiftU x ξ)).symm.toContinuousLinearMap
          left_inv := fun F ↦ by
            change c⁻¹ • (weylMapCLE d (tfShiftU x ξ)).symm
              (c • weylMapCLE d (tfShiftU x ξ) F) = F
            rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hc,
              one_smul]
          right_inv := fun F ↦ by
            change c • weylMapCLE d (tfShiftU x ξ)
              (c⁻¹ • (weylMapCLE d (tfShiftU x ξ)).symm F) = F
            rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc,
              one_smul]
          map_add' := (c • (weylMapCLE d (tfShiftU x ξ)).toContinuousLinearMap).map_add'
          map_smul' := (c • (weylMapCLE d (tfShiftU x ξ)).toContinuousLinearMap).map_smul' }
      continuous_toFun := (c • (weylMapCLE d (tfShiftU x ξ)).toContinuousLinearMap).continuous
      continuous_invFun :=
        (c⁻¹ • (weylMapCLE d (tfShiftU x ξ)).symm.toContinuousLinearMap).continuous }
  (bargmannTransformPilipovicDualCLE d).trans
    (mid.trans (bargmannTransformPilipovicDualCLE d).symm)

/-- Time-frequency shift `M_ξ T_x` as a homeomorphism on `PilipovicFlatDual d`. -/
def tfShiftPilipovicDual_homeomorph (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    PilipovicFlatDual d ≃ₜ PilipovicFlatDual d :=
  (tfShiftPilipovicDualCLE d x ξ).toHomeomorph

theorem bargmannTransform_tfShiftPilipovicDualCLE (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (u : PilipovicFlatDual d) (z : Fin d → ℂ) :
    bargmannTransformPilipovicDual d (tfShiftPilipovicDualCLE d x ξ u) z =
      Complex.exp (Complex.I / 2 * (⟪x, ξ⟫ : ℂ)) *
        weylMap d (tfShiftU x ξ) (bargmannTransformPilipovicDual d u) z := by
  change ((bargmannTransformPilipovicDualCLE d) (tfShiftPilipovicDualCLE d x ξ u)).toFun z = _
  dsimp [tfShiftPilipovicDualCLE]
  rw [(bargmannTransformPilipovicDualCLE d).apply_symm_apply]; rfl

/-- Compatibility of `tfShiftPilipovicDualCLE` with the canonical embedding
`temperedToPilipovicDualLM : 𝓢'(ℝᵈ, ℂ) →ₗ[ℂ] ℋ_♭'(ℝᵈ)`. -/
theorem tfShiftPilipovicDualCLE_temperedToPilipovicDualLM (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    tfShiftPilipovicDualCLE d x ξ (temperedToPilipovicDualLM d T) =
      temperedToPilipovicDualLM d (tfShiftTempered x ξ T) := by
  refine injective_bargmannTransformPilipovicDual d (funext fun z ↦ ?_)
  rw [bargmannTransform_tfShiftPilipovicDualCLE]
  exact (bargmannTransformTempered_tfShiftTempered d x ξ T z).symm

private theorem tfShiftPilipovicDualCLE_inv_formula (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (v : PilipovicFlatDual d) :
    Complex.exp (-Complex.I * ⟪x, ξ⟫) • tfShiftPilipovicDualCLE d (-x) (-ξ) v =
      (tfShiftPilipovicDualCLE d x ξ).symm v := by
  refine (tfShiftPilipovicDualCLE d x ξ).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine injective_bargmannTransformPilipovicDual d (funext fun z ↦ ?_)
  have hfun : bargmannTransformPilipovicDual d
      (Complex.exp (-Complex.I * ⟪x, ξ⟫) • tfShiftPilipovicDualCLE d (-x) (-ξ) v) =
      fun ζ ↦ Complex.exp (-Complex.I * ⟪x, ξ⟫) *
        bargmannTransformPilipovicDual d (tfShiftPilipovicDualCLE d (-x) (-ξ) v) ζ :=
    funext fun ζ ↦ bargmannTransformPilipovicDual_smul d _ _ ζ
  rw [bargmannTransform_tfShiftPilipovicDualCLE, hfun]
  have hweyl_const : ∀ (c : ℂ) (F : (Fin d → ℂ) → ℂ),
      weylMap d (tfShiftU x ξ) (fun ζ ↦ c * F ζ) z = c * weylMap d (tfShiftU x ξ) F z :=
    fun c F ↦ by simp only [weylMap_eq]; ring
  have hfun2 : bargmannTransformPilipovicDual d (tfShiftPilipovicDualCLE d (-x) (-ξ) v) =
      fun ζ ↦ Complex.exp (Complex.I / 2 * (⟪-x, -ξ⟫ : ℂ)) *
        weylMap d (tfShiftU (-x) (-ξ)) (bargmannTransformPilipovicDual d v) ζ :=
    funext fun ζ ↦ bargmannTransform_tfShiftPilipovicDualCLE d (-x) (-ξ) v ζ
  have hu_neg : tfShiftU (-x) (-ξ) = -tfShiftU x ξ := by
    ext j
    simp only [tfShiftU, PiLp.neg_apply, Complex.ofReal_neg, Pi.neg_apply, map_neg, map_add,
      map_mul]
    ring
  rw [hfun2, hweyl_const, hweyl_const, hu_neg]
  have hcancel : weylMap d (tfShiftU x ξ) (weylMap d (-tfShiftU x ξ)
      (bargmannTransformPilipovicDual d v)) z = bargmannTransformPilipovicDual d v z := by
    have h := weylMap_neg_self d (-tfShiftU x ξ) (bargmannTransformPilipovicDual d v) z
    rwa [neg_neg] at h
  rw [hcancel, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have harg : Complex.I / 2 * (⟪x, ξ⟫ : ℂ) + -Complex.I * (⟪x, ξ⟫ : ℂ) +
      Complex.I / 2 * (⟪-x, -ξ⟫ : ℂ) = 0 := by
    simp only [inner_neg_left, inner_neg_right, neg_neg]; ring
  rw [harg, Complex.exp_zero, one_mul]

end WeylAndPilipovicDual

section PilipovicFlatInvariance

private theorem polydiscTaylorCoeff_one_mul_sqrt (d : ℕ) (u : PilipovicFlatDual d)
    {r : ℝ} (hr : 0 < r) (α : Fin d → ℕ) :
    u.coeff α = polydiscTaylorCoeff d r (bargmannTransformPilipovicDual d u) α *
      Real.sqrt (multiFactorial α) := by
  have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  have h1 := polydiscTaylorCoeff_bargmannTransformPilipovicDual d u hr α
  exact (div_eq_iff (Complex.ofReal_ne_zero.2 hsqrt_pos.ne')).1 h1.symm

private theorem schwartzToTempered_hermitePiSchwartz (d : ℕ) (α : Fin d → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α) f =
      SchwartzMap.hermiteCoeffCLM d α f := by
  rw [SchwartzMap.hermiteCoeffCLM_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private theorem hermiteCoeff_tfShiftSchwartz_eq_pairing (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) (φ : PilipovicFlat d) :
    SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ φ.1) =
      Complex.exp (Complex.I * ⟪x, ξ⟫) *
        pilipovicDualPairing d
          (tfShiftPilipovicDualCLE d (-x) ξ
            (temperedToPilipovicDualLM d
              (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α))))
          φ := by
  rw [tfShiftPilipovicDualCLE_temperedToPilipovicDualLM,
    pilipovicDualPairing_temperedToPilipovicDualLM, tfShiftTempered_apply, neg_neg]
  have hcomm := DFunLike.congr_fun (translateSchwartz_comp_modulateSchwartz x ξ) φ.1
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply] at hcomm
  rw [hcomm, map_smul, smul_eq_mul, schwartzToTempered_hermitePiSchwartz, ← mul_assoc,
    ← Complex.exp_add]
  have hzero : Complex.I * (⟪x, ξ⟫ : ℂ) + -Complex.I * (⟪x, ξ⟫ : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]; rfl

private theorem bargmannTransform_hermiteBasis (d : ℕ) (α : Fin d → ℕ) (z : Fin d → ℂ) :
    bargmannTransformPilipovicDual d
        (temperedToPilipovicDualLM d
          (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α))) z =
      (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) := by
  rw [bargmannTransformPilipovicDual_eq_tsum]
  have hsingle : (∑' β : Fin d → ℕ,
      (temperedToPilipovicDualLM d
          (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α))).coeff β *
        (∏ j : Fin d, (z j) ^ (β j)) / Real.sqrt (multiFactorial β)) =
      (temperedToPilipovicDualLM d
          (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α))).coeff α *
        (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α) := by
    refine tsum_eq_single α fun β hβ ↦ ?_
    rw [temperedToPilipovicDualLM_coeff, schwartzToTempered_hermitePiSchwartz,
      SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    split_ifs with h
    · exact absurd h.symm hβ
    · simp
  rw [hsingle, temperedToPilipovicDualLM_coeff, schwartzToTempered_hermitePiSchwartz,
    SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
  simp

private theorem tfShiftPilipovicDual_hermiteBasis_coeff_bound (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) (α β : Fin d → ℕ) :
    ‖(tfShiftPilipovicDualCLE d (-x) ξ
        (temperedToPilipovicDualLM d
          (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α)))).coeff β‖ ≤
      Real.exp ((2 * h) * ∑ j : Fin d, ‖tfShiftU (-x) ξ j‖) *
        ((2 * h + ‖tfShiftU (-x) ξ‖) ^ multiAbs α / Real.sqrt (multiFactorial α)) /
        (2 * h) ^ multiAbs β * Real.sqrt (multiFactorial β) := by
  let w₀ := tfShiftU (-x) ξ
  let uα := tfShiftPilipovicDualCLE d (-x) ξ
    (temperedToPilipovicDualLM d (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α)))
  have hR : 0 < 2 * h := by positivity
  have hsqrt_β : 0 < Real.sqrt (multiFactorial β) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos β))
  have hsqrt_α : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  have hw₀_nn : 0 ≤ ‖w₀‖ := norm_nonneg w₀
  rw [polydiscTaylorCoeff_one_mul_sqrt d uα hR β, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_β.le]
  refine mul_le_mul_of_nonneg_right ?_ hsqrt_β.le
  refine norm_polydiscTaylorCoeff_le hR (by positivity) (fun ζ hζ ↦ ?_) β
  have hζ_norm : ‖ζ‖ ≤ 2 * h := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  have hF_eq : bargmannTransformPilipovicDual d uα ζ =
      Complex.exp (Complex.I / 2 * (⟪-x, ξ⟫ : ℂ)) * weylMap d w₀
        (fun z ↦ (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)) ζ := by
    rw [bargmannTransform_tfShiftPilipovicDualCLE]
    congr 2; ext z; exact bargmannTransform_hermiteBasis d α z
  rw [hF_eq, norm_mul,
    show Complex.I / 2 * (⟪-x, ξ⟫ : ℂ) = Complex.I * ((⟪-x, ξ⟫ / 2 : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_real, one_mul]
  have hre : -(1 / 2 : ℝ) * (∑ j : Fin d, ‖w₀ j‖ ^ 2) + ∑ j : Fin d, ‖ζ j‖ * ‖w₀ j‖ ≤
      (2 * h) * ∑ j : Fin d, ‖w₀ j‖ := by
    have hnonpos : -(1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2 ≤ 0 := by
      have : 0 ≤ ∑ j : Fin d, ‖w₀ j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hsum_le : ∑ j : Fin d, ‖ζ j‖ * ‖w₀ j‖ ≤ (2 * h) * ∑ j : Fin d, ‖w₀ j‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right ((norm_le_pi_norm ζ j).trans hζ_norm) (norm_nonneg _)
    linarith
  have hpoly_le : ‖(∏ j : Fin d, (ζ - w₀) j ^ (α j)) / Real.sqrt (multiFactorial α)‖ ≤
      (2 * h + ‖w₀‖) ^ multiAbs α / Real.sqrt (multiFactorial α) := by
    rw [norm_div, norm_prod, Complex.norm_real, Real.norm_of_nonneg hsqrt_α.le]
    refine div_le_div_of_nonneg_right ?_ hsqrt_α.le
    simp_rw [norm_pow]
    rw [multiAbs_def, ← Finset.prod_pow_eq_pow_sum]
    refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm (ζ - w₀) j).trans ((norm_sub_le ζ w₀).trans (by gcongr))) _
  exact (norm_weylMap_le d w₀ _ ζ).trans
    (mul_le_mul (Real.exp_le_exp.2 hre) hpoly_le (norm_nonneg _) (Real.exp_nonneg _))

private theorem tfShiftSchwartz_pilipovicStep_bound (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (h : {r : ℝ // 0 < r}) :
    let h' : {r : ℝ // 0 < r} :=
      ⟨2 * h.1 + ‖tfShiftU (-x) ξ‖,
        add_pos_of_pos_of_nonneg (mul_pos two_pos h.2) (norm_nonneg _)⟩
    ∃ C_step : ℝ, 0 ≤ C_step ∧ ∀ (φ : PilipovicFlatStep d h) (α : Fin d → ℕ),
      ‖SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ φ.1)‖ *
        Real.sqrt (multiFactorial α) / h'.1 ^ multiAbs α ≤ C_step * ‖φ‖ := by
  let w₀ := tfShiftU (-x) ξ
  let h' : {r : ℝ // 0 < r} :=
    ⟨2 * h.1 + ‖w₀‖, add_pos_of_pos_of_nonneg (mul_pos two_pos h.2) (norm_nonneg _)⟩
  let Cw : ℝ := Real.exp ((2 * h.1) * ∑ j : Fin d, ‖w₀ j‖)
  let S_half : ℝ := ∑' β : Fin d → ℕ, (1 / 2 : ℝ) ^ multiAbs β
  refine ⟨Cw * S_half, mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ ↦ by positivity),
    fun φ α ↦ ?_⟩
  let φ_flat : PilipovicFlat d := pilipovicFlatStepIncl d h φ
  let uα := tfShiftPilipovicDualCLE d (-x) ξ
    (temperedToPilipovicDualLM d (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α)))
  have heq := hermiteCoeff_tfShiftSchwartz_eq_pairing d x ξ α φ_flat
  have hpair : ‖SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ φ.1)‖ ≤
      ∑' β : Fin d → ℕ, ‖uα.coeff β * SchwartzMap.hermiteCoeffCLM d β φ.1‖ := by
    have h1 : ‖SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ φ.1)‖ =
        ‖pilipovicDualPairing d uα φ_flat‖ := by
      change ‖SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ φ_flat.1)‖ = _
      rw [heq, norm_mul, norm_exp_I_mul_real, one_mul]
    rw [h1, pilipovicDualPairing_def]
    exact norm_tsum_le_tsum_norm (summable_pilipovicDualPairing uα φ_flat).norm
  have hterm : ∀ β : Fin d → ℕ,
      ‖uα.coeff β * SchwartzMap.hermiteCoeffCLM d β φ.1‖ ≤
        (Cw * ‖φ‖ * (h'.1 ^ multiAbs α / Real.sqrt (multiFactorial α))) *
          (1 / 2 : ℝ) ^ multiAbs β := fun β ↦ by
    rw [norm_mul]
    have hb1 := tfShiftPilipovicDual_hermiteBasis_coeff_bound d x ξ h.2 α β
    have hb2 := norm_hermiteCoeffCLM_le_pilipovicStepNorm φ β
    have hsqrt_β : Real.sqrt (multiFactorial β) ≠ 0 :=
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos β))).ne'
    have hh_ne : h.1 ≠ 0 := h.2.ne'
    calc ‖uα.coeff β‖ * ‖SchwartzMap.hermiteCoeffCLM d β φ.1‖
        ≤ (Cw * (h'.1 ^ multiAbs α / Real.sqrt (multiFactorial α)) /
            (2 * h.1) ^ multiAbs β * Real.sqrt (multiFactorial β)) *
          (‖φ‖ * h.1 ^ multiAbs β / Real.sqrt (multiFactorial β)) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) ((norm_nonneg _).trans hb1)
      _ = (Cw * ‖φ‖ * (h'.1 ^ multiAbs α / Real.sqrt (multiFactorial α))) *
            (h.1 / (2 * h.1)) ^ multiAbs β *
            (Real.sqrt (multiFactorial β) / Real.sqrt (multiFactorial β)) := by rw [div_pow]; ring
      _ = (Cw * ‖φ‖ * (h'.1 ^ multiAbs α / Real.sqrt (multiFactorial α))) *
            (1 / 2 : ℝ) ^ multiAbs β := by
          have hhalf : h.1 / (2 * h.1) = 1 / 2 := by field_simp [hh_ne]
          rw [hhalf, div_self hsqrt_β, mul_one]
  have hsum_maj : Summable fun β : Fin d → ℕ ↦
      (Cw * ‖φ‖ * (h'.1 ^ multiAbs α / Real.sqrt (multiFactorial α))) *
        (1 / 2 : ℝ) ^ multiAbs β := (summable_half_pow_multiAbs d).mul_left _
  have hcoeff_le : ‖SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ φ.1)‖ ≤
      (Cw * ‖φ‖ * (h'.1 ^ multiAbs α / Real.sqrt (multiFactorial α))) * S_half :=
    hpair.trans ((Summable.tsum_le_tsum hterm
      (summable_pilipovicDualPairing uα φ_flat).norm hsum_maj).trans_eq tsum_mul_left)
  have hsqrt_α : Real.sqrt (multiFactorial α) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))).ne'
  have hh'_ne : h'.1 ≠ 0 := h'.2.ne'
  calc ‖SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ φ.1)‖ *
        Real.sqrt (multiFactorial α) / h'.1 ^ multiAbs α
      ≤ ((Cw * ‖φ‖ * (h'.1 ^ multiAbs α / Real.sqrt (multiFactorial α))) * S_half) *
          Real.sqrt (multiFactorial α) / h'.1 ^ multiAbs α :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff_le (Real.sqrt_nonneg _)) (pow_nonneg h'.2.le _)
    _ = (Cw * S_half) * ‖φ‖ * (Real.sqrt (multiFactorial α) / Real.sqrt (multiFactorial α)) *
          (h'.1 ^ multiAbs α / h'.1 ^ multiAbs α) := by ring
    _ = (Cw * S_half) * ‖φ‖ := by
        rw [div_self hsqrt_α, div_self (pow_ne_zero _ hh'_ne), mul_one, mul_one]

/-- Time-frequency shift `M_ξ T_x` restricted to `PilipovicFlat d`
($\mathcal{H}_\flat(\mathbf{R}^d)$) as a continuous linear map. -/
def tfShiftPilipovicFlatCLM (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    PilipovicFlat d →L[ℂ] PilipovicFlat d :=
  let hStep (h : {r : ℝ // 0 < r}) : {r : ℝ // 0 < r} :=
    ⟨2 * h.1 + ‖tfShiftU (-x) ξ‖, add_pos_of_pos_of_nonneg (mul_pos two_pos h.2) (norm_nonneg _)⟩
  have hmem : ∀ (h : {r : ℝ // 0 < r}) (φ : PilipovicFlatStep d h),
      InPilipovicFlatStep d (hStep h).1 (tfShiftSchwartz x ξ φ.1) := fun h φ ↦ by
    obtain ⟨C_step, _, hbound⟩ := tfShiftSchwartz_pilipovicStep_bound d x ξ h
    exact ⟨C_step * ‖φ‖, by rintro _ ⟨α, rfl⟩; exact hbound φ α⟩
  let lm : PilipovicFlat d →ₗ[ℂ] PilipovicFlat d :=
    { toFun := fun φ ↦
        let h : {r : ℝ // 0 < r} := ⟨φ.2.choose, φ.2.choose_spec.1⟩
        let ψ : PilipovicFlatStep d h := ⟨φ.1, φ.2.choose_spec.2⟩
        ⟨tfShiftSchwartz x ξ φ.1, (hStep h).1, (hStep h).2, hmem h ψ⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  { toLinearMap := lm
    cont := by
      refine (continuous_iff_forall_comp_inductiveLimit (withSeminorms_pilipovicFlat d)
        (pilipovicFlatStepIncl d) rfl lm).2 fun h ↦ ?_
      obtain ⟨C_step, _, hbound⟩ := tfShiftSchwartz_pilipovicStep_bound d x ξ h
      let stepLM : PilipovicFlatStep d h →ₗ[ℂ] PilipovicFlatStep d (hStep h) :=
        { toFun := fun φ ↦ ⟨tfShiftSchwartz x ξ φ.1, hmem h φ⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      have hstep_cont : Continuous stepLM :=
        (stepLM.mkContinuous C_step fun φ ↦ ciSup_le fun α ↦ hbound φ α).continuous
      have hfactor : lm.comp (pilipovicFlatStepIncl d h) =
          (pilipovicFlatStepIncl d (hStep h)).comp stepLM := by ext φ; rfl
      rw [hfactor]
      exact (continuous_pilipovicFlatStepIncl d (hStep h)).comp hstep_cont }

@[simp]
theorem tfShiftPilipovicFlatCLM_apply (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (φ : PilipovicFlat d) :
    (tfShiftPilipovicFlatCLM d x ξ φ).1 = tfShiftSchwartz x ξ φ.1 := by
  dsimp [tfShiftPilipovicFlatCLM]

/-- Time-frequency shift `M_ξ T_x` as a continuous linear equivalence on
`PilipovicFlat d` ($\mathcal{H}_\flat(\mathbf{R}^d)$). -/
def tfShiftPilipovicFlatCLE (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    PilipovicFlat d ≃L[ℂ] PilipovicFlat d :=
  schwartzSubmoduleTfShiftCLE (tfShiftPilipovicFlatCLM d) (tfShiftPilipovicFlatCLM_apply d) x ξ

@[simp]
theorem tfShiftPilipovicFlatCLE_apply (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (φ : PilipovicFlat d) :
    (tfShiftPilipovicFlatCLE d x ξ φ).1 = tfShiftSchwartz x ξ φ.1 := by
  dsimp [tfShiftPilipovicFlatCLE, schwartzSubmoduleTfShiftCLE]
  exact tfShiftPilipovicFlatCLM_apply d x ξ φ

/-- Time-frequency shift `M_ξ T_x` as a homeomorphism on `PilipovicFlat d`. -/
def tfShiftPilipovicFlat_homeomorph (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    PilipovicFlat d ≃ₜ PilipovicFlat d :=
  (tfShiftPilipovicFlatCLE d x ξ).toHomeomorph

@[simp]
theorem tfShiftPilipovicFlat_homeomorph_apply (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (φ : PilipovicFlat d) :
    (tfShiftPilipovicFlat_homeomorph d x ξ φ).1 = tfShiftSchwartz x ξ φ.1 := by
  dsimp [tfShiftPilipovicFlat_homeomorph]; exact tfShiftPilipovicFlatCLE_apply d x ξ φ

end PilipovicFlatInvariance

section SigmaOneDualInvariance

private def sigmaOneExpConst (d : ℕ) : ℝ :=
  (exists_one_add_pow_le_exp_sqrt d 1 zero_lt_one).choose

private theorem sigmaOneExpConst_pos (d : ℕ) : 0 < sigmaOneExpConst d :=
  (exists_one_add_pow_le_exp_sqrt d 1 zero_lt_one).choose_spec.1

private theorem sqrt_coord_succ_le_sqrt_multiAbs_succ {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt (multiAbs α) + 1 := by
  have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt ((multiAbs α : ℝ) + 1) := by
    refine Real.sqrt_le_sqrt ?_
    rw [multiAbs_def, Nat.cast_sum]
    linarith [Finset.single_le_sum (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i))
      (Finset.mem_univ j)]
  have h2 : Real.sqrt ((multiAbs α : ℝ) + 1) ≤ Real.sqrt (multiAbs α) + 1 := by
    suffices hsq : (Real.sqrt ((multiAbs α : ℝ) + 1)) ^ 2 ≤
        (Real.sqrt (multiAbs α) + 1) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((multiAbs α : ℝ) + 1), Real.sqrt_nonneg (multiAbs α)]
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [Real.sqrt_nonneg (multiAbs α)]
  exact h1.trans h2

private theorem prod_sqrt_succ_le (d : ℕ) (γ : Fin d → ℕ) :
    (∏ j : Fin d, Real.sqrt ((γ j : ℝ) + 1)) ≤
      sigmaOneExpConst d * Real.exp (Real.sqrt (multiAbs γ)) := by
  have hCd := (exists_one_add_pow_le_exp_sqrt d 1 zero_lt_one).choose_spec.2
  calc ∏ j : Fin d, Real.sqrt ((γ j : ℝ) + 1)
      ≤ ∏ _j : Fin d, (1 + Real.sqrt (multiAbs γ)) :=
        prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ by
          linarith [sqrt_coord_succ_le_sqrt_multiAbs_succ γ j]
    _ = (1 + Real.sqrt (multiAbs γ)) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (1 + (multiAbs γ : ℝ)) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have hsk : Real.sqrt (multiAbs γ) ≤ (multiAbs γ : ℝ) := by
          rcases Nat.eq_zero_or_pos (multiAbs γ) with h0 | hk1
          · simp [h0]
          · have hk1' : (1 : ℝ) ≤ multiAbs γ := Nat.one_le_cast.2 hk1
            calc Real.sqrt (multiAbs γ) ≤ Real.sqrt ((multiAbs γ : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ = (multiAbs γ : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
        linarith
    _ ≤ sigmaOneExpConst d * Real.exp (1 * Real.sqrt (multiAbs γ)) := hCd (multiAbs γ)
    _ = sigmaOneExpConst d * Real.exp (Real.sqrt (multiAbs γ)) := by rw [one_mul]

private theorem weylMap_sigmaOneDual_growth (d : ℕ) (w : Fin d → ℂ) {F : (Fin d → ℂ) → ℂ}
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hF : ∀ z : Fin d → ℂ,
      ‖F z‖ ≤ C * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r * ∑ j : Fin d, ‖z j‖))
    (z : Fin d → ℂ) :
    let W : ℝ := ∑ j : Fin d, ‖w j‖
    ‖weylMap d w F z‖ ≤
      (C * Real.exp (r * W)) *
        Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + (r + 2 * W) * ∑ j : Fin d, ‖z j‖) := by
  let W : ℝ := ∑ j : Fin d, ‖w j‖
  have hexp_le : (-(1 / 2 : ℝ) * (∑ j : Fin d, ‖w j‖ ^ 2) + ∑ j : Fin d, ‖z j‖ * ‖w j‖) +
      ((1 / 2 : ℝ) * ∑ j : Fin d, ‖(z - w) j‖ ^ 2 + r * ∑ j : Fin d, ‖(z - w) j‖) ≤
      r * W + ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + (r + 2 * W) * ∑ j : Fin d, ‖z j‖) := by
    have hquad : ∑ j : Fin d, (-(1 / 2 : ℝ) * ‖w j‖ ^ 2 + ‖z j‖ * ‖w j‖ +
        (1 / 2 : ℝ) * ‖(z - w) j‖ ^ 2) ≤
        (1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + 2 * W * ∑ j : Fin d, ‖z j‖ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hzwj : ‖(z - w) j‖ ≤ ‖z j‖ + ‖w j‖ := norm_sub_le (z j) (w j)
      have hzwj_sq : ‖(z - w) j‖ ^ 2 ≤ (‖z j‖ + ‖w j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hzwj 2
      have hwj_le : ‖w j‖ ≤ W :=
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (w i)) (Finset.mem_univ j)
      nlinarith [norm_nonneg (z j), norm_nonneg (w j)]
    have hlin : r * ∑ j : Fin d, ‖(z - w) j‖ ≤ r * W + r * ∑ j : Fin d, ‖z j‖ := by
      have hsum_zw : ∑ j : Fin d, ‖(z - w) j‖ ≤ ∑ j : Fin d, ‖z j‖ + W := by
        dsimp only [W]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ norm_sub_le (z j) (w j)
      nlinarith
    have hsum_split : (-(1 / 2 : ℝ) * (∑ j : Fin d, ‖w j‖ ^ 2) + ∑ j : Fin d, ‖z j‖ * ‖w j‖) +
        (1 / 2 : ℝ) * ∑ j : Fin d, ‖(z - w) j‖ ^ 2 =
        ∑ j : Fin d, (-(1 / 2 : ℝ) * ‖w j‖ ^ 2 + ‖z j‖ * ‖w j‖ +
          (1 / 2 : ℝ) * ‖(z - w) j‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    linarith
  calc ‖weylMap d w F z‖
      ≤ Real.exp (-(1 / 2 : ℝ) * (∑ j : Fin d, ‖w j‖ ^ 2) + ∑ j : Fin d, ‖z j‖ * ‖w j‖) *
          (C * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖(z - w) j‖ ^ 2 +
            r * ∑ j : Fin d, ‖(z - w) j‖)) :=
        (norm_weylMap_le d w F z).trans
          (mul_le_mul_of_nonneg_left (hF (z - w)) (Real.exp_nonneg _))
    _ = C * Real.exp ((-(1 / 2 : ℝ) * (∑ j : Fin d, ‖w j‖ ^ 2) + ∑ j : Fin d, ‖z j‖ * ‖w j‖) +
          ((1 / 2 : ℝ) * ∑ j : Fin d, ‖(z - w) j‖ ^ 2 +
            r * ∑ j : Fin d, ‖(z - w) j‖)) := by rw [mul_left_comm, ← Real.exp_add]
    _ ≤ C * Real.exp (r * W + ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
          (r + 2 * W) * ∑ j : Fin d, ‖z j‖)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) hC
    _ = (C * Real.exp (r * W)) *
          Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 +
            (r + 2 * W) * ∑ j : Fin d, ‖z j‖) := by rw [Real.exp_add]; ring

private theorem sigmaOneDualStep_bargmann_growth (d : ℕ) (r₀ : {t : ℝ // 0 < t}) :
    ∃ (K₁ : ℝ) (r₁ : ℝ), 0 < K₁ ∧ 0 < r₁ ∧
      ∀ (u : GelfandShilovSigmaOneDualStep d r₀) (z : Fin d → ℂ),
        ‖bargmannTransformPilipovicDual d (sigmaOneDualToPilipovicDual d u.1) z‖ ≤
          (K₁ * ‖u‖) *
            Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r₁ * ∑ j : Fin d, ‖z j‖) := by
  let v : GelfandShilovSigmaOneDual d := ⟨fun α ↦ Real.exp (r₀.1 * Real.sqrt (multiAbs α)),
    r₀.1, r₀.2, ⟨1, by
      rintro _ ⟨α, rfl⟩; dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      have h0 : r₀.1 * Real.sqrt (multiAbs α) + -r₀.1 * Real.sqrt (multiAbs α) = 0 := by ring
      rw [h0, Real.exp_zero]⟩⟩
  obtain ⟨_, K₁, hK₁, r₁, hr₁, hFv⟩ :=
    (bargmannTransform_mem_sigmaOneDual_iff d _).1 ⟨v, rfl⟩
  refine ⟨K₁, r₁, hK₁, hr₁, fun u z ↦ ?_⟩
  rw [bargmannTransformPilipovicDual_eq_tsum]
  have hterm : ∀ α : Fin d → ℕ,
      ‖(sigmaOneDualToPilipovicDual d u.1).coeff α * (∏ j : Fin d, (z j) ^ (α j)) /
        Real.sqrt (multiFactorial α)‖ ≤
      ‖u‖ * ((sigmaOneDualToPilipovicDual d v).coeff α * (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) /
        Real.sqrt (multiFactorial α)).re := fun α ↦ by
    have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
    have hprod_cast : (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) =
        ((∏ j : Fin d, ‖z j‖ ^ (α j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; simp [Complex.ofReal_pow]
    have hreal : ((sigmaOneDualToPilipovicDual d v).coeff α * (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) /
        Real.sqrt (multiFactorial α)).re =
        Real.exp (r₀.1 * Real.sqrt (multiAbs α)) * (∏ j : Fin d, ‖z j‖ ^ (α j)) /
          Real.sqrt (multiFactorial α) := by
      change (((Real.exp (r₀.1 * Real.sqrt (multiAbs α)) : ℝ) : ℂ) *
        (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) / (Real.sqrt (multiFactorial α) : ℂ)).re = _
      rw [hprod_cast, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hreal, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, norm_prod]
    simp_rw [norm_pow]
    have hu_coeff : ‖u.1.coeff α‖ ≤ ‖u‖ * Real.exp (r₀.1 * Real.sqrt (multiAbs α)) := by
      have h1 := term_le_sigmaOneDualStepNorm u α
      rwa [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    calc ‖(sigmaOneDualToPilipovicDual d u.1).coeff α‖ * (∏ j : Fin d, ‖z j‖ ^ (α j)) /
          Real.sqrt (multiFactorial α)
        ≤ (‖u‖ * Real.exp (r₀.1 * Real.sqrt (multiAbs α))) * (∏ j : Fin d, ‖z j‖ ^ (α j)) /
            Real.sqrt (multiFactorial α) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hu_coeff (Finset.prod_nonneg fun _ _ ↦ by positivity))
            hsqrt_pos.le
      _ = ‖u‖ * (Real.exp (r₀.1 * Real.sqrt (multiAbs α)) * (∏ j : Fin d, ‖z j‖ ^ (α j)) /
            Real.sqrt (multiFactorial α)) := by ring
  let zabs : Fin d → ℂ := fun j ↦ (‖z j‖ : ℂ)
  have hsum_v_base : Summable fun α : Fin d → ℕ ↦
      (sigmaOneDualToPilipovicDual d v).coeff α * (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) /
        Real.sqrt (multiFactorial α) := by
    refine (summable_pilipovicDualPairing (sigmaOneDualToPilipovicDual d v)
      (bargmannKernelPilipovicFlat d zabs)).congr fun α ↦ ?_
    dsimp only [zabs]; rw [hermiteCoeffCLM_bargmannKernelPilipovicFlat, mul_div_assoc]
  have hsum_maj : Summable fun α : Fin d → ℕ ↦
      ‖u‖ * ((sigmaOneDualToPilipovicDual d v).coeff α * (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) /
        Real.sqrt (multiFactorial α)).re :=
    (Complex.reCLM.hasSum hsum_v_base.hasSum).summable.mul_left ‖u‖
  have hsum_u : Summable fun α : Fin d → ℕ ↦
      ‖(sigmaOneDualToPilipovicDual d u.1).coeff α * (∏ j : Fin d, (z j) ^ (α j)) /
        Real.sqrt (multiFactorial α)‖ :=
    hsum_maj.of_norm_bounded fun α ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm α
  have htsum_v : (∑' α : Fin d → ℕ,
      ((sigmaOneDualToPilipovicDual d v).coeff α * (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) /
        Real.sqrt (multiFactorial α)).re) ≤
      K₁ * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r₁ * ∑ j : Fin d, ‖z j‖) := by
    rw [← Complex.re_tsum hsum_v_base, ← bargmannTransformPilipovicDual_eq_tsum]
    have hbound := (Complex.re_le_norm _).trans (hFv zabs)
    simpa [zabs, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hbound
  calc ‖∑' α : Fin d → ℕ, (sigmaOneDualToPilipovicDual d u.1).coeff α *
          (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)‖
      ≤ ∑' α : Fin d → ℕ, ‖u‖ * ((sigmaOneDualToPilipovicDual d v).coeff α *
          (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) / Real.sqrt (multiFactorial α)).re :=
        (norm_tsum_le_tsum_norm hsum_u).trans (hsum_u.tsum_le_tsum hterm hsum_maj)
    _ = ‖u‖ * ∑' α : Fin d → ℕ, ((sigmaOneDualToPilipovicDual d v).coeff α *
          (∏ j : Fin d, (‖z j‖ : ℂ) ^ (α j)) / Real.sqrt (multiFactorial α)).re := tsum_mul_left
    _ ≤ (K₁ * ‖u‖) *
          Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r₁ * ∑ j : Fin d, ‖z j‖) := by
        nlinarith [norm_nonneg u,
          Real.exp_pos ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r₁ * ∑ j : Fin d, ‖z j‖)]

private theorem bargmann_growth_to_sigmaOneDualStep (d : ℕ) (r : ℝ) (hr : 0 < r) :
    let r₂ : {t : ℝ // 0 < t} := ⟨r * d + 1, by positivity⟩
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (w : PilipovicFlatDual d) (C : ℝ), 0 ≤ C →
      (∀ z : Fin d → ℂ, ‖bargmannTransformPilipovicDual d w z‖ ≤
        C * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r * ∑ j : Fin d, ‖z j‖)) →
      ∀ α : Fin d → ℕ, ‖w.coeff α‖ * Real.exp (-r₂.1 * Real.sqrt (multiAbs α)) ≤ K₂ * C := by
  let r₂ : {t : ℝ // 0 < t} := ⟨r * d + 1, by positivity⟩
  let Cd := sigmaOneExpConst d
  have hCd_pos : 0 < Cd := sigmaOneExpConst_pos d
  let K₂ : ℝ := Real.exp ((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)) * Cd
  refine ⟨K₂, by positivity, fun w C hC hw α ↦ ?_⟩
  rw [polydiscTaylorCoeff_one_mul_sqrt d w zero_lt_one α]
  have hFM : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ Real.sqrt ((α j : ℝ) + 1)) →
      ‖bargmannTransformPilipovicDual d w ζ‖ ≤
        C * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
          r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) := by
    intro ζ hζ
    have hsq_sum : ∑ j : Fin d, ‖ζ j‖ ^ 2 ≤ (multiAbs α : ℝ) + (d : ℝ) := by
      have hd_sum : (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
      rw [multiAbs_def, Nat.cast_sum, hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hζ j) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hlin_sum : ∑ j : Fin d, ‖ζ j‖ ≤ (d : ℝ) * (Real.sqrt (multiAbs α) + 1) := by
      calc ∑ j : Fin d, ‖ζ j‖
          ≤ ∑ _j : Fin d, (Real.sqrt (multiAbs α) + 1) :=
            Finset.sum_le_sum fun j _ ↦
              (hζ j).trans (sqrt_coord_succ_le_sqrt_multiAbs_succ α j)
        _ = (d : ℝ) * (Real.sqrt (multiAbs α) + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (hw ζ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC)
  have hcb := cauchy_radius_sqrt_coeff_bound (differentiable_bargmannTransformPilipovicDual d w)
    α (by positivity) hFM
  have hexp_all : Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
        r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
      Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) * Real.exp (Real.sqrt (multiAbs α)) *
      Real.exp (-r₂.1 * Real.sqrt (multiAbs α)) =
      Real.exp ((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [r₂]; ring
  calc ‖polydiscTaylorCoeff d 1 (bargmannTransformPilipovicDual d w) α *
          Real.sqrt (multiFactorial α)‖ * Real.exp (-r₂.1 * Real.sqrt (multiAbs α))
      ≤ (C * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
          r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
          Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
          (Cd * Real.exp (Real.sqrt (multiAbs α)))) *
          Real.exp (-r₂.1 * Real.sqrt (multiAbs α)) :=
        mul_le_mul_of_nonneg_right
          (hcb.trans (mul_le_mul_of_nonneg_left (prod_sqrt_succ_le d α) (by positivity)))
          (Real.exp_nonneg _)
    _ = C * (Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
          r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
          Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
          Real.exp (Real.sqrt (multiAbs α)) *
          Real.exp (-r₂.1 * Real.sqrt (multiAbs α))) * Cd := by ring
    _ = K₂ * C := by rw [hexp_all]; dsimp only [K₂]; ring

private theorem tfShiftSigmaOneDual_step_bound (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (r₀ : {t : ℝ // 0 < t}) :
    ∃ (r₂ : {t : ℝ // 0 < t}) (K : ℝ), 0 < K ∧ ∀ (u : GelfandShilovSigmaOneDualStep d r₀)
      (α : Fin d → ℕ),
        ‖(tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u.1)).coeff α‖ *
          Real.exp (-r₂.1 * Real.sqrt (multiAbs α)) ≤ K * ‖u‖ := by
  obtain ⟨K₁, r₁, hK₁, hr₁, hgrowth1⟩ := sigmaOneDualStep_bargmann_growth d r₀
  let w := tfShiftU x ξ
  let W : ℝ := ∑ j : Fin d, ‖w j‖
  let r_new : ℝ := r₁ + 2 * W
  have hr_new : 0 < r_new := by positivity
  obtain ⟨K₂, hK₂, hback⟩ := bargmann_growth_to_sigmaOneDualStep d r_new hr_new
  refine ⟨⟨r_new * d + 1, by positivity⟩, K₂ * (K₁ * Real.exp (r₁ * W)), by positivity,
    fun u α ↦ ?_⟩
  have hb := hback (tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u.1))
    ((K₁ * Real.exp (r₁ * W)) * ‖u‖) (by positivity) (fun z ↦ ?_) α
  · simpa [mul_assoc] using hb
  · rw [bargmannTransform_tfShiftPilipovicDualCLE, norm_mul,
      show Complex.I / 2 * (⟪x, ξ⟫ : ℂ) = Complex.I * ((⟪x, ξ⟫ / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, one_mul]
    have hweyl := weylMap_sigmaOneDual_growth d w (by positivity) hr₁ (hgrowth1 u) z
    simpa [W, r_new, mul_assoc, mul_left_comm, mul_comm] using hweyl

/-- Time-frequency shift `M_ξ T_x` restricted to `GelfandShilovSigmaOneDual d`
($\Sigma_1'(\mathbf{R}^d)$) as a continuous linear map. -/
def tfShiftSigmaOneDualCLM (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    GelfandShilovSigmaOneDual d →L[ℂ] GelfandShilovSigmaOneDual d :=
  have hmem : ∀ (r₀ : {t : ℝ // 0 < t}) (u : GelfandShilovSigmaOneDualStep d r₀),
      ∃ (r₂ : {t : ℝ // 0 < t}),
        BddAbove (Set.range fun α : Fin d → ℕ ↦
          ‖(tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u.1)).coeff α‖ *
            Real.exp (-r₂.1 * Real.sqrt (multiAbs α))) := fun r₀ u ↦ by
    obtain ⟨r₂, K, _, hb⟩ := tfShiftSigmaOneDual_step_bound d x ξ r₀
    exact ⟨r₂, ⟨K * ‖u‖, by rintro _ ⟨α, rfl⟩; exact hb u α⟩⟩
  let lm : GelfandShilovSigmaOneDual d →ₗ[ℂ] GelfandShilovSigmaOneDual d :=
    { toFun := fun u ↦
        let r₀ : {t : ℝ // 0 < t} := ⟨u.bdd'.choose, u.bdd'.choose_spec.1⟩
        let uStep : GelfandShilovSigmaOneDualStep d r₀ := ⟨u, u.bdd'.choose_spec.2⟩
        let r₂ := (hmem r₀ uStep).choose
        ⟨(tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u)).coeff,
          r₂.1, r₂.2, (hmem r₀ uStep).choose_spec⟩
      map_add' := fun u v ↦ GelfandShilovSigmaOneDual.ext (by
        change (tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d (u + v))).coeff = _
        rw [map_add, map_add]; rfl)
      map_smul' := fun c u ↦ GelfandShilovSigmaOneDual.ext (funext fun α ↦ by
        let w : PilipovicFlatDual d :=
          tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u)
        change (tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d (c • u))).coeff α =
          c * w.coeff α
        rw [map_smul, map_smul, pilipovicFlatDual_smul_coeff]) }
  { toLinearMap := lm
    cont := by
      refine (continuous_iff_forall_comp_inductiveLimit (withSeminorms_sigmaOneDual d)
        (sigmaOneDualStepIncl d) rfl lm).2 fun r₀ ↦ ?_
      obtain ⟨r₂, K, _, hb⟩ := tfShiftSigmaOneDual_step_bound d x ξ r₀
      let stepLM : GelfandShilovSigmaOneDualStep d r₀ →ₗ[ℂ] GelfandShilovSigmaOneDualStep d r₂ :=
        { toFun := fun u ↦ ⟨lm u.1, ⟨K * ‖u‖, by rintro _ ⟨α, rfl⟩; exact hb u α⟩⟩
          map_add' := fun u v ↦ Subtype.ext (lm.map_add u.1 v.1)
          map_smul' := fun c u ↦ Subtype.ext (lm.map_smul c u.1) }
      have hfactor : lm.comp (sigmaOneDualStepIncl d r₀) =
          (sigmaOneDualStepIncl d r₂).comp stepLM := by ext u α; rfl
      rw [hfactor]
      exact (continuous_inductiveLimit_step (sigmaOneDualStepIncl d) rfl r₂).comp
        (stepLM.mkContinuous K fun u ↦ ciSup_le fun α ↦ hb u α).continuous }

theorem sigmaOneDualToPilipovicDual_tfShiftSigmaOneDualCLM (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (u : GelfandShilovSigmaOneDual d) :
    sigmaOneDualToPilipovicDual d (tfShiftSigmaOneDualCLM d x ξ u) =
      tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u) :=
  PilipovicFlatDual.ext rfl

/-- Time-frequency shift `M_ξ T_x` as a continuous linear equivalence on
`GelfandShilovSigmaOneDual d` ($\Sigma_1'(\mathbf{R}^d)$). -/
def tfShiftSigmaOneDualCLE (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    GelfandShilovSigmaOneDual d ≃L[ℂ] GelfandShilovSigmaOneDual d :=
  let toOp := tfShiftSigmaOneDualCLM d x ξ
  let invOp := Complex.exp (-Complex.I * ⟪x, ξ⟫) • tfShiftSigmaOneDualCLM d (-x) (-ξ)
  { toLinearEquiv :=
      { toFun := toOp, invFun := invOp
        left_inv := fun u ↦ injective_sigmaOneDualToPilipovicDual d (by
          simp only [toOp, invOp, smul_apply, map_smul,
            sigmaOneDualToPilipovicDual_tfShiftSigmaOneDualCLM]
          rw [tfShiftPilipovicDualCLE_inv_formula, ContinuousLinearEquiv.symm_apply_apply])
        right_inv := fun u ↦ injective_sigmaOneDualToPilipovicDual d (by
          simp only [toOp, invOp, smul_apply, map_smul,
            sigmaOneDualToPilipovicDual_tfShiftSigmaOneDualCLM]
          rw [← map_smul, tfShiftPilipovicDualCLE_inv_formula,
            ContinuousLinearEquiv.apply_symm_apply])
        map_add' := toOp.map_add', map_smul' := toOp.map_smul' }
    continuous_toFun := toOp.continuous, continuous_invFun := invOp.continuous }

@[simp]
theorem tfShiftSigmaOneDualCLE_apply (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (u : GelfandShilovSigmaOneDual d) :
    sigmaOneDualToPilipovicDual d (tfShiftSigmaOneDualCLE d x ξ u) =
      tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u) :=
  sigmaOneDualToPilipovicDual_tfShiftSigmaOneDualCLM d x ξ u

/-- Time-frequency shift `M_ξ T_x` as a homeomorphism on `GelfandShilovSigmaOneDual d`. -/
def tfShiftSigmaOneDual_homeomorph (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    GelfandShilovSigmaOneDual d ≃ₜ GelfandShilovSigmaOneDual d :=
  (tfShiftSigmaOneDualCLE d x ξ).toHomeomorph

end SigmaOneDualInvariance

section SigmaOneInvarianceAndMain

private theorem hermiteBasis_tfShift_matrix_coeff_eq (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (α γ : Fin d → ℕ) :
    SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ)) =
      Complex.exp (Complex.I * ⟪x, ξ⟫) *
        (tfShiftPilipovicDualCLE d (-x) ξ
          (temperedToPilipovicDualLM d
            (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α)))).coeff γ := by
  have hγ_mem : InPilipovicFlat d (SchwartzMap.hermitePiSchwartz d γ) := by
    refine ⟨1, zero_lt_one, Real.sqrt (multiFactorial γ), ?_⟩
    rintro _ ⟨β, rfl⟩; dsimp only
    rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    split_ifs with h
    · subst h; rw [norm_one, one_mul, one_pow, div_one]
    · simp only [norm_zero, zero_mul, zero_div]; positivity
  let ψ : PilipovicFlat d := ⟨SchwartzMap.hermitePiSchwartz d γ, hγ_mem⟩
  have h1 := hermiteCoeff_tfShiftSchwartz_eq_pairing d x ξ α ψ
  rw [pilipovicDualPairing_def] at h1
  have hsingle : (∑' β : Fin d → ℕ,
      (tfShiftPilipovicDualCLE d (-x) ξ (temperedToPilipovicDualLM d
        (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α)))).coeff β *
        SchwartzMap.hermiteCoeffCLM d β (SchwartzMap.hermitePiSchwartz d γ)) =
      (tfShiftPilipovicDualCLE d (-x) ξ (temperedToPilipovicDualLM d
        (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α)))).coeff γ := by
    refine (tsum_eq_single γ fun β hβ ↦ ?_).trans ?_
    · rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
      split_ifs with h
      · exact False.elim (hβ h)
      · simp
    · rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]; simp
  rwa [hsingle] at h1

private theorem hermiteBasis_tfShift_matrix_coeff_bound (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ (C : ℝ) (r' : ℝ), 0 < C ∧ 0 < r' ∧ ∀ (α γ : Fin d → ℕ),
      ‖SchwartzMap.hermiteCoeffCLM d α
          (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
        Real.exp (r * Real.sqrt (multiAbs α)) ≤ C * Real.exp (r' * Real.sqrt (multiAbs γ)) := by
  let w₀ := tfShiftU (-x) ξ
  let W : ℝ := ∑ j : Fin d, ‖w₀ j‖
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let Cd := sigmaOneExpConst d
  have hCd_pos : 0 < Cd := sigmaOneExpConst_pos d
  let CA : ℝ := Real.exp ((1 / 2 : ℝ) * (d : ℝ) + (1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2 +
    2 * W) * Cd
  have hCA : 0 < CA := by positivity
  let rA : ℝ := 2 * W + 1
  have hboundA : ∀ α γ : Fin d → ℕ,
      ‖SchwartzMap.hermiteCoeffCLM d α
          (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ ≤
        CA * Real.exp (rA * Real.sqrt (multiAbs γ)) := by
    intro α γ
    rw [hermiteBasis_tfShift_matrix_coeff_eq, norm_mul, norm_exp_I_mul_real, one_mul]
    let uα := tfShiftPilipovicDualCLE d (-x) ξ
      (temperedToPilipovicDualLM d (schwartzToTempered d (SchwartzMap.hermitePiSchwartz d α)))
    have hsqrt_γ : 0 < Real.sqrt (multiFactorial γ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos γ))
    have hsqrt_α : 0 < Real.sqrt (multiFactorial α) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
    rw [polydiscTaylorCoeff_one_mul_sqrt d uα zero_lt_one γ]
    let Mγ : ℝ := Real.exp ((1 / 2 : ℝ) * (d : ℝ) + (1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2 +
      2 * W) * Real.exp ((1 / 2 : ℝ) * (multiAbs γ : ℝ) + 2 * W * Real.sqrt (multiAbs γ))
    have hFM : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ Real.sqrt ((γ j : ℝ) + 1)) →
        ‖bargmannTransformPilipovicDual d uα ζ‖ ≤ Mγ := by
      intro ζ hζ
      have hF_eq : bargmannTransformPilipovicDual d uα ζ =
          Complex.exp (Complex.I / 2 * (⟪-x, ξ⟫ : ℂ)) * weylMap d w₀
            (fun z ↦ (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)) ζ := by
        rw [bargmannTransform_tfShiftPilipovicDualCLE]
        congr 2; ext z; exact bargmannTransform_hermiteBasis d α z
      have harg_c : Complex.I / 2 * (⟪-x, ξ⟫ : ℂ) = Complex.I * ((⟪-x, ξ⟫ / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hF_eq, norm_mul, harg_c, norm_exp_I_mul_real, one_mul]
      have hre : -(1 / 2 : ℝ) * (∑ j : Fin d, ‖w₀ j‖ ^ 2) + ∑ j : Fin d, ‖ζ j‖ * ‖w₀ j‖ ≤
          W * (Real.sqrt (multiAbs γ) + 1) := by
        have hnonpos : -(1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2 ≤ 0 := by
          have : 0 ≤ ∑ j : Fin d, ‖w₀ j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
        have hsum_le : ∑ j : Fin d, ‖ζ j‖ * ‖w₀ j‖ ≤ W * (Real.sqrt (multiAbs γ) + 1) := by
          dsimp only [W]; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            ((hζ j).trans (sqrt_coord_succ_le_sqrt_multiAbs_succ γ j)) (norm_nonneg _)
        linarith
      have hpoly : ‖(∏ j : Fin d, (ζ - w₀) j ^ (α j)) / Real.sqrt (multiFactorial α)‖ ≤
          Real.exp ((1 / 2 : ℝ) * (multiAbs γ : ℝ) + (1 / 2 : ℝ) * (d : ℝ) +
            W * (Real.sqrt (multiAbs γ) + 1) + (1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2) := by
        rw [norm_div, norm_prod, Complex.norm_real, Real.norm_of_nonneg hsqrt_α.le,
          multiFactorial_def, Nat.cast_prod, Real.sqrt_prod _ fun _ _ ↦ Nat.cast_nonneg _,
          ← Finset.prod_div_distrib]
        simp_rw [norm_pow]
        have hcoord : ∀ j : Fin d,
            ‖(ζ - w₀) j‖ ^ (α j) / Real.sqrt ((α j).factorial) ≤
              Real.exp ((1 / 2 : ℝ) * (((γ j : ℝ) + 1) +
                2 * ‖w₀ j‖ * (Real.sqrt (multiAbs γ) + 1) + ‖w₀ j‖ ^ 2)) := fun j ↦ by
          have hfactj_pos : 0 < ((α j).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
          have hsqrtj_pos : 0 < Real.sqrt ((α j).factorial) := Real.sqrt_pos.2 hfactj_pos
          have h1 : ‖(ζ - w₀) j‖ ^ (α j) / Real.sqrt ((α j).factorial) ≤
              Real.exp ((1 / 2 : ℝ) * ‖(ζ - w₀) j‖ ^ 2) := by
            rw [div_le_iff₀ hsqrtj_pos]
            suffices hsq : (‖(ζ - w₀) j‖ ^ (α j)) ^ 2 ≤
                (Real.exp ((1 / 2 : ℝ) * ‖(ζ - w₀) j‖ ^ 2) * Real.sqrt ((α j).factorial)) ^ 2 by
              have hb_pos : 0 < Real.exp ((1 / 2 : ℝ) * ‖(ζ - w₀) j‖ ^ 2) *
                  Real.sqrt ((α j).factorial) := by positivity
              exact le_of_not_gt fun hlt ↦ by nlinarith
            rw [mul_pow, ← pow_mul, mul_comm (α j) 2, pow_mul, ← Real.exp_nat_mul,
              Real.sq_sqrt hfactj_pos.le]
            have hexp2 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ‖(ζ - w₀) j‖ ^ 2) = ‖(ζ - w₀) j‖ ^ 2 := by
              ring
            rw [hexp2]
            exact (div_le_iff₀ hfactj_pos).1
              (Real.pow_div_factorial_le_exp (‖(ζ - w₀) j‖ ^ 2) (sq_nonneg _) (α j))
          refine h1.trans (Real.exp_le_exp.2 ?_)
          have hzwj : ‖(ζ - w₀) j‖ ≤ Real.sqrt ((γ j : ℝ) + 1) + ‖w₀ j‖ :=
            (norm_sub_le (ζ j) (w₀ j)).trans (by gcongr; exact hζ j)
          have hzwj_sq : ‖(ζ - w₀) j‖ ^ 2 ≤ (Real.sqrt ((γ j : ℝ) + 1) + ‖w₀ j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hzwj 2
          have hj_le := sqrt_coord_succ_le_sqrt_multiAbs_succ γ j
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (γ j : ℝ) + 1), norm_nonneg (w₀ j)]
        calc ∏ j : Fin d, ‖(ζ - w₀) j‖ ^ (α j) / Real.sqrt ((α j).factorial)
            ≤ ∏ j : Fin d, Real.exp ((1 / 2 : ℝ) * (((γ j : ℝ) + 1) +
                2 * ‖w₀ j‖ * (Real.sqrt (multiAbs γ) + 1) + ‖w₀ j‖ ^ 2)) :=
              prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ by positivity) fun j _ ↦ hcoord j
          _ = Real.exp (∑ j : Fin d, (1 / 2 : ℝ) * (((γ j : ℝ) + 1) +
                2 * ‖w₀ j‖ * (Real.sqrt (multiAbs γ) + 1) + ‖w₀ j‖ ^ 2)) := by rw [Real.exp_sum]
          _ = Real.exp ((1 / 2 : ℝ) * (multiAbs γ : ℝ) + (1 / 2 : ℝ) * (d : ℝ) +
                W * (Real.sqrt (multiAbs γ) + 1) + (1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2) := by
              congr 1; dsimp only [W]
              simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, multiAbs_def, Nat.cast_sum, ← Finset.mul_sum,
                ← Finset.sum_mul]
              ring
      calc ‖weylMap d w₀ (fun z ↦ (∏ j : Fin d, z j ^ α j) / Real.sqrt (multiFactorial α)) ζ‖
          ≤ Real.exp (-(1 / 2 : ℝ) * (∑ j : Fin d, ‖w₀ j‖ ^ 2) + ∑ j : Fin d, ‖ζ j‖ * ‖w₀ j‖) *
              Real.exp ((1 / 2 : ℝ) * (multiAbs γ : ℝ) + (1 / 2 : ℝ) * (d : ℝ) +
                W * (Real.sqrt (multiAbs γ) + 1) + (1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2) :=
            (norm_weylMap_le d w₀ _ ζ).trans (by gcongr)
        _ ≤ Real.exp (W * (Real.sqrt (multiAbs γ) + 1)) *
              Real.exp ((1 / 2 : ℝ) * (multiAbs γ : ℝ) + (1 / 2 : ℝ) * (d : ℝ) +
                W * (Real.sqrt (multiAbs γ) + 1) + (1 / 2 : ℝ) * ∑ j : Fin d, ‖w₀ j‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _)
        _ = Mγ := by dsimp only [Mγ]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hcb := cauchy_radius_sqrt_coeff_bound
      (differentiable_bargmannTransformPilipovicDual d uα) γ (by positivity) hFM
    calc ‖polydiscTaylorCoeff d 1 (bargmannTransformPilipovicDual d uα) γ *
            Real.sqrt (multiFactorial γ)‖
        ≤ Mγ * Real.exp (-(1 / 2 : ℝ) * (multiAbs γ : ℝ)) *
            (Cd * Real.exp (Real.sqrt (multiAbs γ))) :=
          hcb.trans (mul_le_mul_of_nonneg_left (prod_sqrt_succ_le d γ) (by positivity))
      _ = CA * (Real.exp ((1 / 2 : ℝ) * (multiAbs γ : ℝ) + 2 * W * Real.sqrt (multiAbs γ)) *
            Real.exp (-(1 / 2 : ℝ) * (multiAbs γ : ℝ)) *
            Real.exp (Real.sqrt (multiAbs γ))) := by dsimp only [Mγ, CA]; ring
      _ = CA * Real.exp (rA * Real.sqrt (multiAbs γ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [rA]; ring
  let B : ℝ := 4 ^ 8 * (1 + W) ^ 8 * ((d : ℝ) * Real.exp 1) ^ 4
  have hB_nn : 0 ≤ B := by positivity
  let C_tot : ℝ := max (CA * Real.exp (2 * r + r * Real.sqrt B))
    (Real.exp W * Real.exp ((1 / 4 : ℝ) * r ^ 2))
  refine ⟨C_tot, rA + 2 * r, by positivity, by positivity, fun α γ ↦ ?_⟩
  by_cases hcase : (multiAbs α : ℝ) ≤ 4 * (multiAbs γ : ℝ) + 4 ∨ (multiAbs α : ℝ) ≤ B
  · have hsqrt_α : Real.sqrt (multiAbs α) ≤ 2 * Real.sqrt (multiAbs γ) + 2 + Real.sqrt B := by
      rcases hcase with h1 | h2
      · have hsq : (Real.sqrt (multiAbs α)) ^ 2 ≤ (2 * Real.sqrt (multiAbs γ) + 2) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (multiAbs γ)),
            Real.sqrt_nonneg (multiAbs γ)]
        have hle : Real.sqrt (multiAbs α) ≤ 2 * Real.sqrt (multiAbs γ) + 2 := by
          nlinarith [Real.sqrt_nonneg (multiAbs α), Real.sqrt_nonneg (multiAbs γ)]
        linarith [Real.sqrt_nonneg B]
      · exact (Real.sqrt_le_sqrt h2).trans (by linarith [Real.sqrt_nonneg (multiAbs γ)])
    calc ‖SchwartzMap.hermiteCoeffCLM d α
            (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
          Real.exp (r * Real.sqrt (multiAbs α))
        ≤ (CA * Real.exp (rA * Real.sqrt (multiAbs γ))) *
            Real.exp (r * (2 * Real.sqrt (multiAbs γ) + 2 + Real.sqrt B)) :=
          mul_le_mul (hboundA α γ)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsqrt_α hr.le))
            (Real.exp_nonneg _) (by positivity)
      _ = (CA * Real.exp (2 * r + r * Real.sqrt B)) *
            Real.exp ((rA + 2 * r) * Real.sqrt (multiAbs γ)) := by
          have hexp : Real.exp (rA * Real.sqrt (multiAbs γ)) *
              Real.exp (r * (2 * Real.sqrt (multiAbs γ) + 2 + Real.sqrt B)) =
              Real.exp (2 * r + r * Real.sqrt B) *
                Real.exp ((rA + 2 * r) * Real.sqrt (multiAbs γ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [mul_assoc, hexp, ← mul_assoc]
      _ ≤ C_tot * Real.exp ((rA + 2 * r) * Real.sqrt (multiAbs γ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · push Not at hcase
    obtain ⟨hαγ, hαB⟩ := hcase
    let n : ℕ := multiAbs α
    let m : ℕ := multiAbs γ
    have hn4 : 4 * m + 4 ≤ n := by exact_mod_cast hαγ.le
    have hn_pos : 0 < n := by omega
    have h1_step : ‖SchwartzMap.hermiteCoeffCLM d α
        (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ ≤
        Real.exp W * ((1 + W) ^ n * Real.sqrt (multiFactorial γ) /
          Real.sqrt (multiFactorial α)) := by
      rw [hermiteBasis_tfShift_matrix_coeff_eq, norm_mul, norm_exp_I_mul_real, one_mul]
      have hb := tfShiftPilipovicDual_hermiteBasis_coeff_bound d x ξ
        (by positivity : (0 : ℝ) < 1 / 2) α γ
      have h2half : 2 * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h2half, one_mul, one_pow, div_one] at hb
      have hw₀_le : ‖w₀‖ ≤ W := (pi_norm_le_iff_of_nonneg hW_nn).2 fun j ↦
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (w₀ i)) (Finset.mem_univ j)
      refine hb.trans ?_
      have hpow_le : (1 + ‖w₀‖) ^ n ≤ (1 + W) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
      calc Real.exp W * ((1 + ‖w₀‖) ^ n / Real.sqrt (multiFactorial α)) *
            Real.sqrt (multiFactorial γ)
          = Real.exp W * ((1 + ‖w₀‖) ^ n * Real.sqrt (multiFactorial γ) /
              Real.sqrt (multiFactorial α)) := by ring
        _ ≤ Real.exp W * ((1 + W) ^ n * Real.sqrt (multiFactorial γ) /
              Real.sqrt (multiFactorial α)) := by gcongr
    have hratio : (1 + W) ^ n * Real.sqrt (multiFactorial γ) / Real.sqrt (multiFactorial α) ≤
        (1 / 4 : ℝ) ^ n := by
      have hsqrt_α : 0 < Real.sqrt (multiFactorial α) :=
        Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
      rw [div_le_iff₀ hsqrt_α]
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).1 ?_
      have hpow8 : ∀ (a : ℝ) (b : ℕ), (a ^ n * Real.sqrt b) ^ 8 = a ^ (8 * n) * (b : ℝ) ^ 4 := by
        intro a b
        have hsq : (Real.sqrt b) ^ 8 = (b : ℝ) ^ 4 := by
          calc (Real.sqrt b) ^ 8 = ((Real.sqrt b) ^ 2) ^ 4 := by ring
            _ = (b : ℝ) ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [mul_pow, ← pow_mul, mul_comm n 8, hsq]
      rw [hpow8 (1 + W) (multiFactorial γ), hpow8 (1 / 4 : ℝ) (multiFactorial α)]
      have hm_le : (multiFactorial γ : ℝ) ≤ (n : ℝ) ^ m := by
        have h1 : (multiFactorial γ : ℝ) ≤ (m.factorial : ℝ) := by
          exact_mod_cast multiFactorial_le_multiAbs_factorial γ
        have h2 : (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by
          exact_mod_cast (Nat.factorial_le_pow m).trans
            (Nat.pow_le_pow_left (by omega : m ≤ n) m)
        exact h1.trans h2
      have hγ4 : (multiFactorial γ : ℝ) ^ 4 ≤ (n : ℝ) ^ n :=
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 4).trans_eq
          (by rw [← pow_mul, mul_comm m 4])).trans
          (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
      have hα_low : (n : ℝ) ^ n ≤ ((d : ℝ) * Real.exp 1) ^ n * (multiFactorial α : ℝ) := by
        have h1 : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos n))).1
            (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
        have h2 : (n.factorial : ℝ) ≤ (d : ℝ) ^ n * (multiFactorial α : ℝ) := by
          exact_mod_cast multiAbs_factorial_le_pow_mul_multiFactorial α
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))).trans_eq (by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring)
      have hα4 : ((n : ℝ) ^ n) ^ 4 ≤
          ((d : ℝ) * Real.exp 1) ^ (4 * n) * (multiFactorial α : ℝ) ^ 4 :=
        (pow_le_pow_left₀ (by positivity) hα_low 4).trans_eq
          (by rw [mul_pow, ← pow_mul, mul_comm n 4])
      have hBn : B ^ n ≤ ((n : ℝ) ^ n) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn_pos)
        exact (pow_le_pow_left₀ hB_nn hαB.le n).trans (by nlinarith [sq_nonneg ((n : ℝ) ^ n)])
      have hcomb : 4 ^ (8 * n) * (1 + W) ^ (8 * n) * ((d : ℝ) * Real.exp 1) ^ (4 * n) *
          (multiFactorial γ : ℝ) ^ 4 ≤
          ((d : ℝ) * Real.exp 1) ^ (4 * n) * (multiFactorial α : ℝ) ^ 4 := by
        have hBeq : B ^ n =
            4 ^ (8 * n) * (1 + W) ^ (8 * n) * ((d : ℝ) * Real.exp 1) ^ (4 * n) := by
          dsimp only [B]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        rw [← hBeq]
        exact ((mul_le_mul hBn hγ4 (by positivity) (by positivity)).trans_eq (by ring)).trans hα4
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · have : n = 0 := by simp [n, multiAbs_def]
          omega
        · exact hd
      have hd_e_pos : 0 < ((d : ℝ) * Real.exp 1) ^ (4 * n) := by positivity
      have hcancel : 4 ^ (8 * n) * ((1 + W) ^ (8 * n) * (multiFactorial γ : ℝ) ^ 4) ≤
          (multiFactorial α : ℝ) ^ 4 := by nlinarith
      calc (1 + W) ^ (8 * n) * (multiFactorial γ : ℝ) ^ 4
          = (1 / 4 : ℝ) ^ (8 * n) * (4 ^ (8 * n) * ((1 + W) ^ (8 * n) *
              (multiFactorial γ : ℝ) ^ 4)) := by
            rw [← mul_assoc, ← mul_pow, one_div_mul_cancel (by norm_num : (4 : ℝ) ≠ 0),
              one_pow, one_mul]
        _ ≤ (1 / 4 : ℝ) ^ (8 * n) * (multiFactorial α : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hcancel (by positivity)
    have hexp_decay : (1 / 4 : ℝ) ^ n * Real.exp (r * Real.sqrt n) ≤
        Real.exp ((1 / 4 : ℝ) * r ^ 2) := by
      have h14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      calc (1 / 4 : ℝ) ^ n * Real.exp (r * Real.sqrt n)
          ≤ (Real.exp (-1)) ^ n * Real.exp (r * Real.sqrt n) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h14 n) (Real.exp_nonneg _)
        _ = Real.exp (-(n : ℝ) + r * Real.sqrt n) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((1 / 4 : ℝ) * r ^ 2) := by
            refine Real.exp_le_exp.2 ?_
            have hsq : 0 ≤ (Real.sqrt n - r / 2) ^ 2 := sq_nonneg _
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    calc ‖SchwartzMap.hermiteCoeffCLM d α
            (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
          Real.exp (r * Real.sqrt (multiAbs α))
        ≤ (Real.exp W * ((1 + W) ^ n * Real.sqrt (multiFactorial γ) /
            Real.sqrt (multiFactorial α))) * Real.exp (r * Real.sqrt n) :=
          mul_le_mul_of_nonneg_right h1_step (Real.exp_nonneg _)
      _ ≤ (Real.exp W * (1 / 4 : ℝ) ^ n) * Real.exp (r * Real.sqrt n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp W * ((1 / 4 : ℝ) ^ n * Real.exp (r * Real.sqrt n)) := by ring
      _ ≤ Real.exp W * Real.exp ((1 / 4 : ℝ) * r ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_decay (Real.exp_nonneg _)
      _ ≤ C_tot := le_max_right _ _
      _ ≤ C_tot * Real.exp ((rA + 2 * r) * Real.sqrt (multiAbs γ)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

private theorem tfShiftSchwartz_sigmaOne_seminorm_bound (d : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (r : {t : ℝ // 0 < t}) :
    ∃ (r'' : {t : ℝ // 0 < t}) (C_tot : ℝ), 0 < C_tot ∧
      ∀ (f : GelfandShilovSigmaOne d) (α : Fin d → ℕ),
        ‖SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ f.1)‖ *
          Real.exp (r.1 * Real.sqrt (multiAbs α)) ≤ C_tot * sigmaOneSeminorm d r'' f := by
  obtain ⟨C, r', hC, hr', hmat⟩ := hermiteBasis_tfShift_matrix_coeff_bound d x ξ r.2
  let r'' : {t : ℝ // 0 < t} := ⟨r' + 1, by positivity⟩
  let S₀ : ℝ := ∑' γ : Fin d → ℕ, Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs γ))
  have hS₀_sum := summable_one_add_multiAbs_pow_mul_exp_neg_sqrt d 0 1 zero_lt_one
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  refine ⟨r'', C * (S₀ + 1), by positivity, fun f α ↦ ?_⟩
  let L : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    (SchwartzMap.hermiteCoeffCLM d α).comp (tfShiftSchwartz x ξ)
  have hsum_L : HasSum (fun γ : Fin d → ℕ ↦
      SchwartzMap.hermiteCoeffCLM d γ f.1 *
        SchwartzMap.hermiteCoeffCLM d α
          (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ)))
      (SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ f.1)) :=
    (L.hasSum (SchwartzMap.hasSum_hermite_expansion f.1)).congr_fun fun γ ↦ by
      dsimp only [L, ContinuousLinearMap.comp_apply]; rw [map_smul, map_smul, smul_eq_mul]
  have hterm : ∀ γ : Fin d → ℕ,
      ‖SchwartzMap.hermiteCoeffCLM d γ f.1 *
        SchwartzMap.hermiteCoeffCLM d α
          (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
        Real.exp (r.1 * Real.sqrt (multiAbs α)) ≤
        (C * sigmaOneSeminorm d r'' f) *
          Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs γ)) := fun γ ↦ by
    rw [norm_mul, mul_assoc]
    calc ‖SchwartzMap.hermiteCoeffCLM d γ f.1‖ *
          (‖SchwartzMap.hermiteCoeffCLM d α
            (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
            Real.exp (r.1 * Real.sqrt (multiAbs α)))
        ≤ (sigmaOneSeminorm d r'' f * Real.exp (-r''.1 * Real.sqrt (multiAbs γ))) *
            (C * Real.exp (r' * Real.sqrt (multiAbs γ))) :=
          mul_le_mul (norm_hermiteCoeffCLM_le_sigmaOneSeminorm r'' f γ) (hmat α γ)
            (by positivity) (by positivity)
      _ = (C * sigmaOneSeminorm d r'' f) * Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs γ)) := by
          have hexp : Real.exp (-r''.1 * Real.sqrt (multiAbs γ)) *
              Real.exp (r' * Real.sqrt (multiAbs γ)) =
              Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs γ)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [r'']; ring
          rw [mul_mul_mul_comm, mul_comm (sigmaOneSeminorm d r'' f) C, hexp]
  have hsum_maj : Summable fun γ : Fin d → ℕ ↦
      (C * sigmaOneSeminorm d r'' f) * Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs γ)) :=
    (hS₀_sum.mul_left (C * sigmaOneSeminorm d r'' f)).congr fun γ ↦ by rw [pow_zero, one_mul]
  have hsum_norm : Summable fun γ : Fin d → ℕ ↦
      ‖SchwartzMap.hermiteCoeffCLM d γ f.1 *
        SchwartzMap.hermiteCoeffCLM d α
          (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ := hsum_L.summable.norm
  rw [← hsum_L.tsum_eq]
  have hnorm_tsum : ‖∑' γ : Fin d → ℕ, SchwartzMap.hermiteCoeffCLM d γ f.1 *
      SchwartzMap.hermiteCoeffCLM d α (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
      Real.exp (r.1 * Real.sqrt (multiAbs α)) ≤
      ∑' γ : Fin d → ℕ, ‖SchwartzMap.hermiteCoeffCLM d γ f.1 *
        SchwartzMap.hermiteCoeffCLM d α
          (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
        Real.exp (r.1 * Real.sqrt (multiAbs α)) := by
    rw [hsum_norm.tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsum_norm) (Real.exp_nonneg _)
  calc ‖∑' γ : Fin d → ℕ, SchwartzMap.hermiteCoeffCLM d γ f.1 *
          SchwartzMap.hermiteCoeffCLM d α
            (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
          Real.exp (r.1 * Real.sqrt (multiAbs α))
      ≤ ∑' γ : Fin d → ℕ, ‖SchwartzMap.hermiteCoeffCLM d γ f.1 *
          SchwartzMap.hermiteCoeffCLM d α
            (tfShiftSchwartz x ξ (SchwartzMap.hermitePiSchwartz d γ))‖ *
          Real.exp (r.1 * Real.sqrt (multiAbs α)) := hnorm_tsum
    _ ≤ ∑' γ : Fin d → ℕ,
          (C * sigmaOneSeminorm d r'' f) * Real.exp (-(1 : ℝ) * Real.sqrt (multiAbs γ)) :=
        (hsum_norm.mul_right _).tsum_le_tsum hterm hsum_maj
    _ = (C * sigmaOneSeminorm d r'' f) * S₀ := tsum_mul_left
    _ ≤ C * (S₀ + 1) * sigmaOneSeminorm d r'' f := by
        nlinarith [apply_nonneg (sigmaOneSeminorm d r'') f]

/-- Time-frequency shift `M_ξ T_x` restricted to `GelfandShilovSigmaOne d`
($\Sigma_1(\mathbf{R}^d)$) as a continuous linear map. -/
def tfShiftSigmaOneCLM (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    GelfandShilovSigmaOne d →L[ℂ] GelfandShilovSigmaOne d :=
  have hmem : ∀ f : GelfandShilovSigmaOne d,
      InGelfandShilovSigmaOne d (tfShiftSchwartz x ξ f.1) := fun f r hr ↦ by
    obtain ⟨r'', C_tot, _, hb⟩ := tfShiftSchwartz_sigmaOne_seminorm_bound d x ξ ⟨r, hr⟩
    exact ⟨C_tot * sigmaOneSeminorm d r'' f, by rintro _ ⟨α, rfl⟩; exact hb f α⟩
  let lm : GelfandShilovSigmaOne d →ₗ[ℂ] GelfandShilovSigmaOne d :=
    { toFun := fun f ↦ ⟨tfShiftSchwartz x ξ f.1, hmem f⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  { toLinearMap := lm
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms_sigmaOne d)
        (withSeminorms_sigmaOne d) lm fun r ↦ ?_
      obtain ⟨r'', C_tot, hC_pos, hb⟩ := tfShiftSchwartz_sigmaOne_seminorm_bound d x ξ r
      refine ⟨{r''}, ⟨C_tot, hC_pos.le⟩, fun f ↦ ?_⟩
      simp only [Finset.sup_singleton]
      exact ciSup_le fun α ↦ hb f α }

@[simp]
theorem tfShiftSigmaOneCLM_apply (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (f : GelfandShilovSigmaOne d) :
    (tfShiftSigmaOneCLM d x ξ f).1 = tfShiftSchwartz x ξ f.1 := by
  dsimp [tfShiftSigmaOneCLM]

/-- Time-frequency shift `M_ξ T_x` as a continuous linear equivalence on
`GelfandShilovSigmaOne d` ($\Sigma_1(\mathbf{R}^d)$). -/
def tfShiftSigmaOneCLE (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    GelfandShilovSigmaOne d ≃L[ℂ] GelfandShilovSigmaOne d :=
  schwartzSubmoduleTfShiftCLE (tfShiftSigmaOneCLM d) (tfShiftSigmaOneCLM_apply d) x ξ

@[simp]
theorem tfShiftSigmaOneCLE_apply (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (f : GelfandShilovSigmaOne d) :
    (tfShiftSigmaOneCLE d x ξ f).1 = tfShiftSchwartz x ξ f.1 := by
  dsimp [tfShiftSigmaOneCLE, schwartzSubmoduleTfShiftCLE]; exact tfShiftSigmaOneCLM_apply d x ξ f

/-- Time-frequency shift `M_ξ T_x` as a homeomorphism on `GelfandShilovSigmaOne d`. -/
def tfShiftSigmaOne_homeomorph (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    GelfandShilovSigmaOne d ≃ₜ GelfandShilovSigmaOne d :=
  (tfShiftSigmaOneCLE d x ξ).toHomeomorph

@[simp]
theorem tfShiftSigmaOne_homeomorph_apply (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d))
    (f : GelfandShilovSigmaOne d) :
    (tfShiftSigmaOne_homeomorph d x ξ f).1 = tfShiftSchwartz x ξ f.1 := by
  dsimp [tfShiftSigmaOne_homeomorph]; exact tfShiftSigmaOneCLE_apply d x ξ f

/-- **Proposition 3.2** (`\label{Prop:TranslModTopSpaces}`, `main.tex:1446–1506`):
For every $x, \xi \in \mathbf{R}^d$, the joint time-frequency shift
$f \mapsto e^{i\langle\cdot, \xi\rangle} f(\cdot - x)$ is a homeomorphism (indeed, a
`ContinuousLinearEquiv`) on each of the seven topological vector spaces in
`\eqref{Eq:TopVecSpacEmb}` and $\mathscr{D}'(\mathbf{R}^d)$:
$\mathcal{H}_\flat(\mathbf{R}^d)$, $\Sigma_1(\mathbf{R}^d)$, $\mathscr{S}(\mathbf{R}^d)$,
$\mathscr{S}'(\mathbf{R}^d)$, $\Sigma_1'(\mathbf{R}^d)$, $\mathcal{H}_\flat'(\mathbf{R}^d)$,
and $\mathscr{D}'(\mathbf{R}^d)$. -/
theorem tfShift_homeomorph_topSpaces (d : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    (∃ e : PilipovicFlat d ≃ₜ PilipovicFlat d,
      ∀ (φ : PilipovicFlat d) (y : EuclideanSpace ℝ (Fin d)),
        (e φ).1 y = Complex.exp (Complex.I * ⟪y, ξ⟫) * φ.1 (y - x)) ∧
    (∃ e : GelfandShilovSigmaOne d ≃ₜ GelfandShilovSigmaOne d,
      ∀ (φ : GelfandShilovSigmaOne d) (y : EuclideanSpace ℝ (Fin d)),
        (e φ).1 y = Complex.exp (Complex.I * ⟪y, ξ⟫) * φ.1 (y - x)) ∧
    (∃ e : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃ₜ 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (y : EuclideanSpace ℝ (Fin d)),
        e φ y = Complex.exp (Complex.I * ⟪y, ξ⟫) * φ (y - x)) ∧
    (∃ e : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) ≃ₜ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      ∀ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ), e T = tfShiftTempered x ξ T) ∧
    (∃ e : GelfandShilovSigmaOneDual d ≃ₜ GelfandShilovSigmaOneDual d,
      ∀ u : GelfandShilovSigmaOneDual d,
        sigmaOneDualToPilipovicDual d (e u) =
          tfShiftPilipovicDualCLE d x ξ (sigmaOneDualToPilipovicDual d u)) ∧
    (∃ e : PilipovicFlatDual d ≃ₜ PilipovicFlatDual d,
      ∀ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
        e (temperedToPilipovicDualLM d T) =
          temperedToPilipovicDualLM d (tfShiftTempered x ξ T)) ∧
    (∃ e : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ) ≃ₜ
        𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ),
      ∀ T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ), e T = tfShiftDistrib x ξ T) :=
  ⟨⟨tfShiftPilipovicFlat_homeomorph d x ξ,
      fun φ y ↦ by rw [tfShiftPilipovicFlat_homeomorph_apply, tfShiftSchwartz_apply]⟩,
   ⟨tfShiftSigmaOne_homeomorph d x ξ,
      fun φ y ↦ by rw [tfShiftSigmaOne_homeomorph_apply, tfShiftSchwartz_apply]⟩,
   ⟨tfShiftSchwartz_homeomorph x ξ,
      fun φ y ↦ by rw [tfShiftSchwartz_homeomorph_apply, tfShiftSchwartz_apply]⟩,
   ⟨tfShiftTempered_homeomorph x ξ, fun T ↦ tfShiftTempered_homeomorph_apply x ξ T⟩,
   ⟨tfShiftSigmaOneDual_homeomorph d x ξ, fun u ↦ tfShiftSigmaOneDualCLE_apply d x ξ u⟩,
   ⟨tfShiftPilipovicDual_homeomorph d x ξ,
      fun T ↦ tfShiftPilipovicDualCLE_temperedToPilipovicDualLM d x ξ T⟩,
   ⟨tfShiftDistrib_homeomorph x ξ, fun T ↦ tfShiftDistrib_homeomorph_apply x ξ T⟩⟩

end SigmaOneInvarianceAndMain

end Papers.arxiv_2407_08435
