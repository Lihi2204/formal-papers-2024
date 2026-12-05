module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler, Bernadette N. Hahn,
   "GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576,
   https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler and Bernadette N. Hahn,
"GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576 (arXiv:2404.07576v1),
https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 Mathias S. Feinler and
Bernadette N. Hahn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2404_07576/README.md.
-/

public import Papers.arxiv_2404_07576.ForwardModel
public import PaperLib.Analysis.Fourier.RectangularDFT

/-!
# Motion-Weighted GAN Losses, Iterative CG-SENSE Cascade, and Reference-Independent Losses

Lean 4 formalization of the motion-weighted generative adversarial network (GAN) loss functions,
the adjoint and conjugate-gradient SENSE (CG-SENSE) data-consistency solver, the iterative
GAN-assisted motion-estimation cascade (Algorithm 1), the reference-configuration-independent
supervised motion loss with inverse deformation functional, and the unsupervised motion loss from
Sections 3.2, 3.5, 3.5.1, and Section 5 Eq. (17) of Mathias S. Feinler and Bernadette N. Hahn,
*GAN-based iterative motion estimation in HASTE MRI* (`arXiv:2404.07576v1`).

## Main declarations

* **Motion-weighted GAN losses (Section 3.2)**:
  - `Papers.arxiv_2404_07576.binaryCrossEntropy`,
    `Papers.arxiv_2404_07576.binaryCrossEntropy_def`,
    `Papers.arxiv_2404_07576.binaryCrossEntropy_apply`,
    `Papers.arxiv_2404_07576.binaryCrossEntropy_one`,
    `Papers.arxiv_2404_07576.binaryCrossEntropy_zero`,
    `Papers.arxiv_2404_07576.binaryCrossEntropy_nonneg`
  - `Papers.arxiv_2404_07576.classicalGanPointLoss`,
    `Papers.arxiv_2404_07576.classicalGanPointLoss_def`,
    `Papers.arxiv_2404_07576.classicalGanPointLoss_apply`,
    `Papers.arxiv_2404_07576.classicalGanPointLoss_half`,
    `Papers.arxiv_2404_07576.classicalGanPointLoss_le_neg_two_log_two`,
    `Papers.arxiv_2404_07576.classicalGanPointLoss_eq_neg_two_log_two_iff`
  - `Papers.arxiv_2404_07576.motionWeightKappa`,
    `Papers.arxiv_2404_07576.motionWeightKappa_def`,
    `Papers.arxiv_2404_07576.motionWeightKappa_apply`,
    `Papers.arxiv_2404_07576.motionWeightKappa_zero`,
    `Papers.arxiv_2404_07576.motionWeightKappa_self`,
    `Papers.arxiv_2404_07576.motionWeightKappa_mem_Icc`,
    `Papers.arxiv_2404_07576.motionWeightKappa_antitone`
  - `Papers.arxiv_2404_07576.condGanL2Penalty`,
    `Papers.arxiv_2404_07576.weightedGanAdversarialLoss`,
    `Papers.arxiv_2404_07576.ganIdentityPenalty`,
    `Papers.arxiv_2404_07576.totalMotionGanLoss`,
    `Papers.arxiv_2404_07576.condGanL2Penalty_self`,
    `Papers.arxiv_2404_07576.ganIdentityPenalty_self`,
    `Papers.arxiv_2404_07576.totalMotionGanLoss_eq_adversarial_of_exact`
* **Discrete forward adjoint, CG-SENSE solver, and Algorithm 1 cascade (Section 3.5)**:
  - `Papers.arxiv_2404_07576.imgInner`, `Papers.arxiv_2404_07576.kspaceInner`,
    `Papers.arxiv_2404_07576.discreteForwardAdjoint`,
    `Papers.arxiv_2404_07576.imgInner_discreteForwardAdjoint_eq_kspaceInner`,
    `Papers.arxiv_2404_07576.discreteNormalOp`
  - `Papers.arxiv_2404_07576.cgSenseStep`, `Papers.arxiv_2404_07576.cgSense`,
    `Papers.arxiv_2404_07576.cgSenseStep_zero_residual`,
    `Papers.arxiv_2404_07576.cgSense_fixed_of_exact`
  - `Papers.arxiv_2404_07576.defaultIterCount`, `Papers.arxiv_2404_07576.defaultCGCount`,
    `Papers.arxiv_2404_07576.multicoilPartialStaticReco`,
    `Papers.arxiv_2404_07576.iterGANStep`, `Papers.arxiv_2404_07576.iterGANFrom`,
    `Papers.arxiv_2404_07576.iterGAN`,
    `Papers.arxiv_2404_07576.iterGANStep_fixed_of_steady_state`,
    `Papers.arxiv_2404_07576.iterGANFrom_fixed_of_steady_state`
* **Reference-independent motion loss, inverse field functional, and unsupervised loss**:
  - `Papers.arxiv_2404_07576.meanDeformationField`,
    `Papers.arxiv_2404_07576.normalizedDeformation`,
    `Papers.arxiv_2404_07576.meanDeformationField_comp_right`,
    `Papers.arxiv_2404_07576.equiv_trans_coe_eq_meanDeformationField_comp`,
    `Papers.arxiv_2404_07576.normalizedDeformation_comp_equiv`,
    `Papers.arxiv_2404_07576.normalizedDeformation_self_eq_id`
  - `Papers.arxiv_2404_07576.refIndepMotionLoss`,
    `Papers.arxiv_2404_07576.refIndepMotionLoss_nonneg`,
    `Papers.arxiv_2404_07576.refIndepMotionLoss_eq_zero_iff`
  - `Papers.arxiv_2404_07576.inverseFieldFunctional`,
    `Papers.arxiv_2404_07576.inverseFieldFunctional_nonneg`,
    `Papers.arxiv_2404_07576.inverseFieldFunctional_symm_eq_zero`,
    `Papers.arxiv_2404_07576.inverseFieldFunctional_symm_le`
  - `Papers.arxiv_2404_07576.unsupervisedMotionLoss`,
    `Papers.arxiv_2404_07576.unsupervisedMotionLoss_nonneg`,
    `Papers.arxiv_2404_07576.unsupervisedMotionLoss_eq_zero_iff`

## Source correspondence

* `templateArxiv.tex` (`arXiv:2404.07576v1`):
  - Section 3.2 (`lines 192–212`): `binaryCrossEntropy`,
    `classicalGanPointLoss`, `motionWeightKappa`, `condGanL2Penalty`,
    `weightedGanAdversarialLoss`, `ganIdentityPenalty`, `totalMotionGanLoss`, and their equilibrium
    and vanishing theorems.
  - Section 3.5 (`lines 289–335`): `imgInner`, `kspaceInner`,
    `discreteForwardAdjoint`, `imgInner_discreteForwardAdjoint_eq_kspaceInner`, `discreteNormalOp`,
    `cgSenseStep`, `cgSense`, `cgSense_fixed_of_exact`, `defaultIterCount`, `defaultCGCount`,
    `multicoilPartialStaticReco`, `iterGANStep`, `iterGANFrom`, `iterGAN`,
    `iterGANStep_fixed_of_steady_state`, `iterGANFrom_fixed_of_steady_state`.
  - Section 3.5.1 (`lines 337–369`): `meanDeformationField`, `normalizedDeformation`,
    `meanDeformationField_comp_right`, `normalizedDeformation_comp_equiv`,
    `normalizedDeformation_self_eq_id`, `refIndepMotionLoss`, `inverseFieldFunctional`.
  - Section 5 Eq. (17) (`lines 1225–1231`): `unsupervisedMotionLoss`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Real ZMod

namespace Papers.arxiv_2404_07576

/-! ### 1. Motion-Weighted Generative Adversarial Network Losses (Section 3.2) -/

section MotionWeightedGANLoss

/-- Binary cross-entropy $\mathrm{BCE}(y, p) = -(y \log p + (1 - y) \log(1 - p))$. -/
noncomputable def binaryCrossEntropy (y p : ℝ) : ℝ :=
  -(y * Real.log p + (1 - y) * Real.log (1 - p))

/-- Definitional formula for `binaryCrossEntropy`. -/
theorem binaryCrossEntropy_def (y p : ℝ) :
    binaryCrossEntropy y p = -(y * Real.log p + (1 - y) * Real.log (1 - p)) := by rfl

@[simp, grind =]
theorem binaryCrossEntropy_apply (y p : ℝ) :
    binaryCrossEntropy y p = -(y * Real.log p + (1 - y) * Real.log (1 - p)) := by rfl

/-- Specialization of `binaryCrossEntropy` at target label $y = 1$:
$\mathrm{BCE}(1, p) = -\log p$. -/
theorem binaryCrossEntropy_one (p : ℝ) : binaryCrossEntropy 1 p = -Real.log p := by
  simp

/-- Specialization of `binaryCrossEntropy` at target label $y = 0$:
$\mathrm{BCE}(0, p) = -\log(1 - p)$. -/
theorem binaryCrossEntropy_zero (p : ℝ) : binaryCrossEntropy 0 p = -Real.log (1 - p) := by
  simp

/-- For target labels $y \in [0, 1]$ and predicted probabilities $p \in (0, 1)$,
`binaryCrossEntropy y p` is nonnegative. -/
theorem binaryCrossEntropy_nonneg {y p : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ binaryCrossEntropy y p := by
  have hlog1 : Real.log p ≤ 0 := Real.log_nonpos hp.1.le hp.2.le
  have hlog2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith [hp.2]) (by linarith [hp.1])
  have hterm1 : y * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.1 hlog1
  have hterm2 : (1 - y) * Real.log (1 - p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.2]) hlog2
  rw [binaryCrossEntropy_def]
  linarith

/-- Pointwise classical GAN min-max objective
$\log(1 - d_{\mathrm{fake}}) + \log(d_{\mathrm{real}})$ (Section 3.2, Eq. 3). -/
noncomputable def classicalGanPointLoss (dFake dReal : ℝ) : ℝ :=
  Real.log (1 - dFake) + Real.log dReal

/-- Definitional formula for `classicalGanPointLoss`. -/
theorem classicalGanPointLoss_def (dFake dReal : ℝ) :
    classicalGanPointLoss dFake dReal = Real.log (1 - dFake) + Real.log dReal := by rfl

@[simp, grind =]
theorem classicalGanPointLoss_apply (dFake dReal : ℝ) :
    classicalGanPointLoss dFake dReal = Real.log (1 - dFake) + Real.log dReal := by rfl

/-- At the Goodfellow saddle equilibrium $d = 1/2$, `classicalGanPointLoss (1 / 2) (1 / 2)` equals
$-2 \log 2$. -/
theorem classicalGanPointLoss_half :
    classicalGanPointLoss (1 / 2) (1 / 2) = -2 * Real.log 2 := by
  rw [classicalGanPointLoss_def, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- For any discriminator probability $d \in (0, 1)$, the equal-density GAN objective satisfies
$\log(1 - d) + \log d \le -2 \log 2$. -/
theorem classicalGanPointLoss_le_neg_two_log_two {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    classicalGanPointLoss d d ≤ -2 * Real.log 2 := by
  have h1d : 0 < 1 - d := by linarith [hd.2]
  have hprod_pos : 0 < (1 - d) * d := mul_pos h1d hd.1
  have hprod_le : (1 - d) * d ≤ 1 / 4 := by nlinarith [sq_nonneg (d - 1 / 2)]
  rw [classicalGanPointLoss_def, ← Real.log_mul h1d.ne' hd.1.ne', ← classicalGanPointLoss_half,
    classicalGanPointLoss_def, ← Real.log_mul (by norm_num) (by norm_num)]
  exact Real.log_le_log hprod_pos (by linarith)

/-- For $d \in (0, 1)$, equality `classicalGanPointLoss d d = -2 * Real.log 2` holds if and only if
$d = 1 / 2$. -/
theorem classicalGanPointLoss_eq_neg_two_log_two_iff {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    classicalGanPointLoss d d = -2 * Real.log 2 ↔ d = 1 / 2 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, classicalGanPointLoss_half]⟩
  have h1d : 0 < 1 - d := by linarith [hd.2]
  rw [classicalGanPointLoss_def, ← Real.log_mul h1d.ne' hd.1.ne', ← classicalGanPointLoss_half,
    classicalGanPointLoss_def, ← Real.log_mul (by norm_num) (by norm_num)] at heq
  have hprod := Real.log_injOn_pos (mul_pos h1d hd.1) (by norm_num) heq
  have hsq : (d - 1 / 2) ^ 2 = 0 := by linarith
  linarith [sq_eq_zero_iff.mp hsq]

/-- Motion-adaptive adversarial weight $\kappa(U) = (1 - \|U\| / U_{\max})^{1/5}$
(Section 3.2, line 203). -/
noncomputable def motionWeightKappa (normU uMax : ℝ) : ℝ :=
  (1 - normU / uMax) ^ ((1 : ℝ) / 5)

/-- Definitional formula for `motionWeightKappa`. -/
theorem motionWeightKappa_def (normU uMax : ℝ) :
    motionWeightKappa normU uMax = (1 - normU / uMax) ^ ((1 : ℝ) / 5) := by rfl

@[simp, grind =]
theorem motionWeightKappa_apply (normU uMax : ℝ) :
    motionWeightKappa normU uMax = (1 - normU / uMax) ^ ((1 : ℝ) / 5) := by rfl

/-- When motion norm is zero ($\|U\| = 0$), the weight $\kappa$ equals $1$. -/
theorem motionWeightKappa_zero (uMax : ℝ) : motionWeightKappa 0 uMax = 1 := by
  rw [motionWeightKappa_def, zero_div, sub_zero, Real.one_rpow]

/-- At maximal motion ($\|U\| = U_{\max} \neq 0$), the weight $\kappa$ vanishes. -/
theorem motionWeightKappa_self {uMax : ℝ} (hu : uMax ≠ 0) : motionWeightKappa uMax uMax = 0 := by
  rw [motionWeightKappa_def, div_self hu, sub_self, Real.zero_rpow (by norm_num)]

/-- For $0 \le \|U\| \le U_{\max}$ with $U_{\max} > 0$, $\kappa(\|U\|, U_{\max}) \in [0, 1]$. -/
theorem motionWeightKappa_mem_Icc {normU uMax : ℝ} (h0 : 0 ≤ normU) (hle : normU ≤ uMax)
    (hu : 0 < uMax) : motionWeightKappa normU uMax ∈ Set.Icc 0 1 := by
  have hdiv0 : 0 ≤ normU / uMax := div_nonneg h0 hu.le
  have hdiv1 : normU / uMax ≤ 1 := (div_le_one hu).mpr hle
  rw [motionWeightKappa_def]
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one (by linarith) (by linarith) (by norm_num)⟩

/-- On $[0, U_{\max}]$ ($U_{\max} > 0$), `r ↦ motionWeightKappa r uMax` is antitone (monotonically
nonincreasing as motion magnitude grows). -/
theorem motionWeightKappa_antitone {uMax : ℝ} (hu : 0 < uMax) :
    AntitoneOn (fun r ↦ motionWeightKappa r uMax) (Set.Icc 0 uMax) := by
  intro r₁ hr₁ r₂ hr₂ hr
  have hdiv : r₁ / uMax ≤ r₂ / uMax := div_le_div_of_nonneg_right hr hu.le
  have hbase2 : 0 ≤ 1 - r₂ / uMax := by linarith [(div_le_one hu).mpr hr₂.2]
  dsimp only
  rw [motionWeightKappa_def, motionWeightKappa_def]
  exact Real.rpow_le_rpow hbase2 (by linarith) (by norm_num)

/-- Conditional GAN squared-norm reconstruction penalty
$\psi \|s^{\mathrm{ref}} - G(s^{\mathrm{stat}})\|_2^2$ (Section 3.2, Eq. 4). -/
def condGanL2Penalty {E : Type*} [SeminormedAddCommGroup E] (ψ : ℝ) (sRef sPred : E) : ℝ :=
  ψ * ‖sRef - sPred‖ ^ 2

/-- Motion-weighted adversarial GAN loss
$\kappa(U) \cdot \mathrm{BCE}(1, D(G(s^{\mathrm{stat}}(U)))) + \mathrm{BCE}(0, D(s^{\mathrm{ref}}))$
(Section 3.2, Eq. 5). -/
noncomputable def weightedGanAdversarialLoss (normU uMax dFake dReal : ℝ) : ℝ :=
  motionWeightKappa normU uMax * binaryCrossEntropy 1 dFake + binaryCrossEntropy 0 dReal

/-- Generator steady-state identity penalty $\psi \|s^{\mathrm{ref}} - G(s^{\mathrm{ref}})\|_2^2$
(Section 3.2, Eq. 6). -/
def ganIdentityPenalty {E : Type*} [SeminormedAddCommGroup E] (ψ : ℝ) (sRef gRef : E) : ℝ :=
  ψ * ‖sRef - gRef‖ ^ 2

/-- Combined motion-correction GAN objective summing Eqs. (4), (5), and (6)
(Section 3.2, line 211). -/
noncomputable def totalMotionGanLoss {E : Type*} [SeminormedAddCommGroup E]
    (normU uMax dFake dReal ψ : ℝ) (sRef sPred gRef : E) : ℝ :=
  weightedGanAdversarialLoss normU uMax dFake dReal +
    condGanL2Penalty ψ sRef sPred + ganIdentityPenalty ψ sRef gRef

/-- When $G(s^{\mathrm{stat}}) = s^{\mathrm{ref}}$, `condGanL2Penalty` vanishes identically for
every $\psi \in \mathbb{R}$. -/
@[simp]
theorem condGanL2Penalty_self {E : Type*} [SeminormedAddCommGroup E] (ψ : ℝ) (sRef : E) :
    condGanL2Penalty ψ sRef sRef = 0 := by
  simp [condGanL2Penalty]

/-- When $G(s^{\mathrm{ref}}) = s^{\mathrm{ref}}$, `ganIdentityPenalty` vanishes identically for
every $\psi \in \mathbb{R}$. -/
@[simp]
theorem ganIdentityPenalty_self {E : Type*} [SeminormedAddCommGroup E] (ψ : ℝ) (sRef : E) :
    ganIdentityPenalty ψ sRef sRef = 0 := by
  simp [ganIdentityPenalty]

/-- When both $s^{\mathrm{pred}} = s^{\mathrm{ref}}$ and $G(s^{\mathrm{ref}}) = s^{\mathrm{ref}}$,
`totalMotionGanLoss` reduces purely to `weightedGanAdversarialLoss`. -/
theorem totalMotionGanLoss_eq_adversarial_of_exact {E : Type*} [SeminormedAddCommGroup E]
    (normU uMax dFake dReal ψ : ℝ) (sRef : E) :
    totalMotionGanLoss normU uMax dFake dReal ψ sRef sRef sRef =
      weightedGanAdversarialLoss normU uMax dFake dReal := by
  simp [totalMotionGanLoss]

end MotionWeightedGANLoss

/-! ### 2. Discrete Forward Adjoint, CG-SENSE, and Algorithm 1 Cascade (Section 3.5) -/

section IterativeGANCascade

/-- Standard Hermitian inner product $\langle u, v \rangle = \sum_p \overline{u(p)} v(p)$ on
discrete images on $\mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z}$. -/
def imgInner {N : ℕ} [NeZero N] (u v : ZMod N × ZMod N → ℂ) : ℂ :=
  ∑ p : ZMod N × ZMod N, star (u p) * v p

/-- Definitional formula for `imgInner`. -/
theorem imgInner_def {N : ℕ} [NeZero N] (u v : ZMod N × ZMod N → ℂ) :
    imgInner u v = ∑ p : ZMod N × ZMod N, star (u p) * v p := by rfl

@[simp]
theorem imgInner_zero_left {N : ℕ} [NeZero N] (v : ZMod N × ZMod N → ℂ) : imgInner 0 v = 0 := by
  simp [imgInner_def]

@[simp]
theorem imgInner_zero_right {N : ℕ} [NeZero N] (u : ZMod N × ZMod N → ℂ) : imgInner u 0 = 0 := by
  simp [imgInner_def]

/-- Standard Hermitian inner product $\langle y_1, y_2 \rangle = \sum_{j, c, k}
\overline{y_{1,j,c}(k)} y_{2,j,c}(k)$ on multishot multicoil k-space arrays. -/
def kspaceInner {N nShots nCoils : ℕ} [NeZero N]
    (y₁ y₂ : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ) : ℂ :=
  ∑ j : Fin nShots, ∑ c : Fin nCoils, ∑ k : ZMod N × ZMod N, star (y₁ j c k) * y₂ j c k

/-- Definitional formula for `kspaceInner`. -/
theorem kspaceInner_def {N nShots nCoils : ℕ} [NeZero N]
    (y₁ y₂ : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ) :
    kspaceInner y₁ y₂ =
      ∑ j : Fin nShots, ∑ c : Fin nCoils, ∑ k : ZMod N × ZMod N, star (y₁ j c k) * y₂ j c k := by
  rfl

/-- Hilbert–Schmidt adjoint of a $\mathbb{C}$-linear image operator
$L \colon (\mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}) \to_{\mathbb{C}}
(\mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z} \to \mathbb{C})$ with respect to
`imgInner`. -/
noncomputable def linearAdjoint2D {N : ℕ} [NeZero N]
    (L : (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (g : ZMod N × ZMod N → ℂ) (p : ZMod N × ZMod N) : ℂ :=
  ∑ q : ZMod N × ZMod N, star (L (Pi.single p 1) q) * g q

private lemma linearAdjoint2D_zero {N : ℕ} [NeZero N]
    (L : (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ)) :
    linearAdjoint2D L 0 = 0 := by
  ext p; simp [linearAdjoint2D]

private lemma imgInner_linearAdjoint2D {N : ℕ} [NeZero N]
    (L : (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (g s : ZMod N × ZMod N → ℂ) :
    imgInner (linearAdjoint2D L g) s = imgInner g (L s) := by
  have hs : s = ∑ p : ZMod N × ZMod N, s p • Pi.single p 1 := by
    ext q
    simp [Pi.single_apply]
  have hLs : ∀ q : ZMod N × ZMod N, L s q = ∑ p : ZMod N × ZMod N, s p * L (Pi.single p 1) q := by
    intro q
    conv_lhs => rw [hs, map_sum]
    simp [map_smul, smul_eq_mul]
  simp only [imgInner_def, linearAdjoint2D, star_sum, star_mul', star_star, Finset.sum_mul, hLs,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a : ℂ) = (ZMod.stdAddChar (-a) : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma imgInner_dft2D_symm_scaled {N : ℕ} [NeZero N]
    (z f : ZMod N × ZMod N → ℂ) :
    imgInner (fun p ↦ ((N * N : ℕ) : ℂ) * ZMod.dft2D.symm z p) f =
      imgInner z (ZMod.dft2D f) := by
  have hN : ((N * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne N) (NeZero.ne N))
  simp only [imgInner_def, ZMod.dft2D_symm_apply, ZMod.dft2D_apply, smul_eq_mul,
    ← mul_assoc _ ((N * N : ℕ) : ℂ)⁻¹ _, mul_inv_cancel₀ hN, one_mul, star_sum, star_mul',
    star_stdAddChar, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Explicit Hermitian adjoint $\mathcal{A}(W)^* \colon \mathbb{C}^{N_{\mathrm{shots}} \times
N_{\mathrm{coils}} \times N \times N} \to \mathbb{C}^{N \times N}$ of `discreteForward M S W`,
built from the scaled inverse 2D DFT `((N * N : ℕ) : ℂ) • ZMod.dft2D.symm`, conjugate coil
sensitivities $\overline{S_c}$, and `linearAdjoint2D (W j)`. -/
noncomputable def discreteForwardAdjoint {N nShots nCoils : ℕ} [NeZero N]
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ) :
    ZMod N × ZMod N → ℂ :=
  ∑ j : Fin nShots, linearAdjoint2D (W j) fun q ↦
    ∑ c : Fin nCoils, star (S c q) *
      (((N * N : ℕ) : ℂ) * ZMod.dft2D.symm (fun k ↦ (M j k : ℂ) * y j c k) q)

/-- Exact Hermitian adjointness identity between `discreteForwardAdjoint` and `discreteForward`:
$\langle \mathcal{A}(W)^* y, s \rangle_{\mathrm{img}} = \langle y, \mathcal{A}(W) s \rangle_k$. -/
theorem imgInner_discreteForwardAdjoint_eq_kspaceInner {N nShots nCoils : ℕ} [NeZero N]
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (s : ZMod N × ZMod N → ℂ) :
    imgInner (discreteForwardAdjoint M S W y) s =
      kspaceInner y (discreteForward M S W s) := by
  rw [imgInner_def, discreteForwardAdjoint]
  simp only [Finset.sum_apply, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm, kspaceInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change imgInner (linearAdjoint2D (W j) _) s = _
  rw [imgInner_linearAdjoint2D, imgInner_def]
  simp only [star_sum, star_mul', star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 :
      (∑ q : ZMod N × ZMod N,
        S c q * (star (((N * N : ℕ) : ℂ)) *
          star (ZMod.dft2D.symm (fun k ↦ (M j k : ℂ) * y j c k) q)) * W j s q) =
      imgInner (fun q ↦ ((N * N : ℕ) : ℂ) * ZMod.dft2D.symm (fun k ↦ (M j k : ℂ) * y j c k) q)
        (fun q ↦ S c q * W j s q) := by
    rw [imgInner_def]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [star_mul']; ring
  rw [h1, imgInner_dft2D_symm_scaled, imgInner_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [discreteForward_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Normal operator $\mathcal{A}(W)^* \mathcal{A}(W)$ for the linear data-consistency normal
equations in CG-SENSE. -/
noncomputable def discreteNormalOp {N nShots nCoils : ℕ} [NeZero N]
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) : ZMod N × ZMod N → ℂ :=
  discreteForwardAdjoint M S W (discreteForward M S W s)

private lemma discreteNormalOp_zero {N nShots nCoils : ℕ} [NeZero N]
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ)) :
    discreteNormalOp M S W 0 = 0 := by
  ext p
  simp [discreteNormalOp, discreteForwardAdjoint, linearAdjoint2D]

/-- One iteration $(s_k, r_k, p_k) \mapsto (s_{k+1}, r_{k+1}, p_{k+1})$ of Conjugate Gradient
SENSE (CG-SENSE) on `discreteNormalOp M S W`, guarding division by zero when $r_k = 0$. -/
noncomputable def cgSenseStep {N nShots nCoils : ℕ} [NeZero N]
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (state : (ZMod N × ZMod N → ℂ) × (ZMod N × ZMod N → ℂ) × (ZMod N × ZMod N → ℂ)) :
    (ZMod N × ZMod N → ℂ) × (ZMod N × ZMod N → ℂ) × (ZMod N × ZMod N → ℂ) :=
  let (s, r, p) := state
  let ap := discreteNormalOp M S W p
  let rho := imgInner r r
  let denom := imgInner p ap
  let alpha := if denom = 0 then 0 else rho / denom
  let sNext := s + alpha • p
  let rNext := r - alpha • ap
  let rhoNext := imgInner rNext rNext
  let beta := if rho = 0 then 0 else rhoNext / rho
  let pNext := rNext + beta • p
  (sNext, rNext, pNext)

/-- `nCG` steps of Conjugate Gradient SENSE (CG-SENSE) solving
$\mathcal{A}(W)^* \mathcal{A}(W) s = \mathcal{A}(W)^* y$ starting from initial image $s_0$
(Section 3.5, Algorithm 1 line 5). -/
noncomputable def cgSense {N nShots nCoils : ℕ} [NeZero N] (nCG : ℕ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (s₀ : ZMod N × ZMod N → ℂ) : ZMod N × ZMod N → ℂ :=
  let r₀ := discreteForwardAdjoint M S W y - discreteNormalOp M S W s₀
  (Nat.iterate (cgSenseStep M S W) nCG (s₀, r₀, r₀)).1

/-- A state `(s, 0, 0)` with vanishing residual and search direction is an exact fixed point of
`cgSenseStep`. -/
theorem cgSenseStep_zero_residual {N nShots nCoils : ℕ} [NeZero N]
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) :
    cgSenseStep M S W (s, 0, 0) = (s, 0, 0) := by
  simp [cgSenseStep, discreteNormalOp_zero]

/-- If `s₀` already matches the k-space data (`discreteForward M S W s₀ = y`), then the initial
normal residual $r_0$ vanishes and `cgSense nCG M S W y s₀ = s₀` for every iteration count
`nCG : ℕ`. -/
theorem cgSense_fixed_of_exact {N nShots nCoils : ℕ} [NeZero N] (nCG : ℕ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    {y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ}
    {s₀ : ZMod N × ZMod N → ℂ} (hy : discreteForward M S W s₀ = y) :
    cgSense nCG M S W y s₀ = s₀ := by
  have hr₀ : discreteForwardAdjoint M S W y - discreteNormalOp M S W s₀ = 0 := by
    rw [← hy, discreteNormalOp, sub_self]
  have hiter : ∀ k : ℕ, Nat.iterate (cgSenseStep M S W) k (s₀, 0, 0) = (s₀, 0, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, cgSenseStep_zero_residual]
  simp only [cgSense, hr₀, hiter]

/-- Default number of outer GAN-registration cascades $N^{\mathrm{iter}} = 3$ (Section 3.5,
line 332). -/
def defaultIterCount : ℕ := 3

/-- Default number of inner CG-SENSE iterations $N^{\mathrm{CG}} = 5$ (Section 3.5, line 332). -/
def defaultCGCount : ℕ := 5

/-- Coil-combined zero-filled static partial reconstruction
$\mathcal{R}^{\mathrm{stat}}[y_i] = \sum_c \overline{S_c} \cdot \mathcal{F}^{-1}(y_{i,c})$
for shot $i$. -/
noncomputable def multicoilPartialStaticReco {N nCoils : ℕ} [NeZero N]
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (yShot : Fin nCoils → ZMod N × ZMod N → ℂ) : ZMod N × ZMod N → ℂ :=
  ∑ c : Fin nCoils, fun p ↦ star (S c p) * partialStaticReco (yShot c) p

/-- One outer iteration of Algorithm 1 (`iterative GAN`, lines 5–13):
1. CG-SENSE update $s^{(k+1)} = \mathrm{CG}(y, U^{(k)}, s^{(k)}, N^{\mathrm{CG}})$,
2. GAN de-aliasing $s^{\mathrm{GAN}} = \mathrm{GAN}(s^{(k+1)})$,
3. Forward simulation $y^{\mathrm{GAN}} = \mathcal{A}(s^{\mathrm{GAN}}, U^{(k)})$,
4. Local per-shot displacement increments $U^\Delta_i = \mathrm{VnetD}_{\mathrm{loc}}(i, s_i,
   s_i^{\mathrm{GAN}}, U_i^{(k)}[s^{(k)}], U_i^{(k)}[s^{\mathrm{GAN}}])$,
5. Global coupling update $U^{(k+1)} = U^{(k)} + U^\Delta + \mathrm{VnetD}_{\mathrm{glob}}(U^{(k)},
   U^\Delta)$. -/
noncomputable def iterGANStep {N nShots nCoils : ℕ} [NeZero N] (nCG : ℕ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (gan : (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ))
    (vnetLocal : Fin nShots → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) →
      (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ZMod N × ZMod N))
    (vnetGlobal : (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N))
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (state : (ZMod N × ZMod N → ℂ) × (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N)) :
    (ZMod N × ZMod N → ℂ) × (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) :=
  let (s, U) := state
  let W := fun i : Fin nShots ↦ warpImageLinearMap ℂ (U i)
  let sNext := cgSense nCG M S W y s
  let sGan := gan sNext
  let yGan := discreteForward M S W sGan
  let uDelta := fun i : Fin nShots ↦
    vnetLocal i (multicoilPartialStaticReco S (y i)) (multicoilPartialStaticReco S (yGan i))
      (warpImage (U i) s) (warpImage (U i) sGan)
  let uNext := U + uDelta + vnetGlobal U uDelta
  (sNext, uNext)

/-- `nIter` outer iterations of Algorithm 1 starting from an arbitrary initial state `(s₀, U₀)`. -/
noncomputable def iterGANFrom {N nShots nCoils : ℕ} [NeZero N] (nIter nCG : ℕ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (gan : (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ))
    (vnetLocal : Fin nShots → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) →
      (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ZMod N × ZMod N))
    (vnetGlobal : (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N))
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (s₀ : ZMod N × ZMod N → ℂ)
    (U₀ : Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) :
    (ZMod N × ZMod N → ℂ) × (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) :=
  Nat.iterate (iterGANStep nCG M S gan vnetLocal vnetGlobal y) nIter (s₀, U₀)

/-- Algorithm 1 (`iterative GAN`, lines 3–14) initialized at $s^{(1)} = 0$ and $U^{(1)} = I$,
returning the final estimated deformation sequence
$U^{\mathrm{est}} := U^{(N^{\mathrm{iter}} + 1)}$. -/
noncomputable def iterGAN {N nShots nCoils : ℕ} [NeZero N] (nIter nCG : ℕ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (gan : (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ))
    (vnetLocal : Fin nShots → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) →
      (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ZMod N × ZMod N))
    (vnetGlobal : (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N))
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ) :
    Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N :=
  (iterGANFrom nIter nCG M S gan vnetLocal vnetGlobal y 0 (fun _ ↦ id)).2

/-- **Steady-State Fixed-Point Theorem for Algorithm 1 (single step)**: if
$y = \mathcal{A}(U^{\mathrm{ref}}, s^{\mathrm{ref}})$, the GAN preserves $s^{\mathrm{ref}}$
(`gan sRef = sRef`), `vnetLocal` outputs $0$ when its partial-reconstruction pair and
warped-image pair agree, and `vnetGlobal URef 0 = 0`, then `(sRef, URef)` is an exact fixed
point of `iterGANStep`. -/
theorem iterGANStep_fixed_of_steady_state {N nShots nCoils : ℕ} [NeZero N] (nCG : ℕ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    {gan : (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ)}
    {vnetLocal : Fin nShots → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) →
      (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ZMod N × ZMod N)}
    {vnetGlobal : (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N)}
    {y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ}
    {sRef : ZMod N × ZMod N → ℂ}
    {URef : Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N}
    (hy : y = discreteForward M S (fun i ↦ warpImageLinearMap ℂ (URef i)) sRef)
    (hgan : gan sRef = sRef)
    (hlocal : ∀ i sShot wImg, vnetLocal i sShot sShot wImg wImg = 0)
    (hglobal : vnetGlobal URef 0 = 0) :
    iterGANStep nCG M S gan vnetLocal vnetGlobal y (sRef, URef) = (sRef, URef) := by
  have hcg : cgSense nCG M S (fun i ↦ warpImageLinearMap ℂ (URef i)) y sRef = sRef :=
    cgSense_fixed_of_exact nCG M S _ hy.symm
  have huDelta :
      (fun i : Fin nShots ↦
        vnetLocal i (multicoilPartialStaticReco S (y i))
          (multicoilPartialStaticReco S (y i))
          (warpImage (URef i) sRef) (warpImage (URef i) sRef)) = 0 := by
    ext i : 1
    exact hlocal i _ _
  simp only [iterGANStep, hcg, hgan, ← hy, huDelta, add_zero, hglobal]

/-- **Steady-State Invariance Theorem for Algorithm 1 (all iterations)**: under the steady-state
hypotheses of `iterGANStep_fixed_of_steady_state`, `iterGANFrom` leaves `(sRef, URef)` invariant
for every iteration count `nIter : ℕ`. -/
theorem iterGANFrom_fixed_of_steady_state {N nShots nCoils : ℕ} [NeZero N] (nIter nCG : ℕ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    {gan : (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ)}
    {vnetLocal : Fin nShots → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) →
      (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ZMod N × ZMod N)}
    {vnetGlobal : (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) →
      (Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N)}
    {y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ}
    {sRef : ZMod N × ZMod N → ℂ}
    {URef : Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N}
    (hy : y = discreteForward M S (fun i ↦ warpImageLinearMap ℂ (URef i)) sRef)
    (hgan : gan sRef = sRef)
    (hlocal : ∀ i sShot wImg, vnetLocal i sShot sShot wImg wImg = 0)
    (hglobal : vnetGlobal URef 0 = 0) :
    iterGANFrom nIter nCG M S gan vnetLocal vnetGlobal y sRef URef = (sRef, URef) := by
  induction nIter with
  | zero => rfl
  | succ k ih =>
    rw [iterGANFrom, Function.iterate_succ_apply', ← iterGANFrom, ih]
    exact iterGANStep_fixed_of_steady_state nCG M S hy hgan hlocal hglobal

end IterativeGANCascade

/-! ### 3. Reference-Independent Loss, Inverse Functional, and Unsupervised Loss -/

section ReferenceIndependentAndUnsupervisedLoss

/-- Mean deformation field $U^{\mathrm{mean}}(x) = \frac{1}{N^U} \sum_{i=1}^{N^U} U_i(x)$
(Section 3.5.1, line 345). -/
noncomputable def meanDeformationField {X V : Type*} [AddCommMonoid V] [Module ℝ V] {nU : ℕ}
    (U : Fin nU → X → V) (x : X) : V :=
  ((nU : ℝ)⁻¹) • ∑ i : Fin nU, U i x

/-- Function-level definitional formula for `meanDeformationField`. -/
theorem meanDeformationField_def {X V : Type*} [AddCommMonoid V] [Module ℝ V] {nU : ℕ}
    (U : Fin nU → X → V) :
    meanDeformationField U = fun x ↦ ((nU : ℝ)⁻¹) • ∑ i : Fin nU, U i x := by rfl

@[simp, grind =]
theorem meanDeformationField_apply {X V : Type*} [AddCommMonoid V] [Module ℝ V] {nU : ℕ}
    (U : Fin nU → X → V) (x : X) :
    meanDeformationField U x = ((nU : ℝ)⁻¹) • ∑ i : Fin nU, U i x := by rfl

/-- Mean-normalized deformation field $\tilde{U}_i = U_i \circ (U^{\mathrm{mean}})^{-1}$
(Section 3.5.1, Eq. 12). -/
def normalizedDeformation {X : Type*} {nU : ℕ} (U : Fin nU → X → X) (uMeanInv : X → X)
    (i : Fin nU) : X → X :=
  U i ∘ uMeanInv

/-- Function-level definitional formula for `normalizedDeformation`. -/
theorem normalizedDeformation_def {X : Type*} {nU : ℕ} (U : Fin nU → X → X) (uMeanInv : X → X)
    (i : Fin nU) :
    normalizedDeformation U uMeanInv i = U i ∘ uMeanInv := by rfl

@[simp, grind =]
theorem normalizedDeformation_apply {X : Type*} {nU : ℕ} (U : Fin nU → X → X) (uMeanInv : X → X)
    (i : Fin nU) (x : X) :
    normalizedDeformation U uMeanInv i x = U i (uMeanInv x) := by rfl

/-- Right-composition equivariance of `meanDeformationField`: reparameterizing the reference
configuration by $u^R$ transforms the mean deformation by right composition with $u^R$. -/
theorem meanDeformationField_comp_right {X Y V : Type*} [AddCommMonoid V] [Module ℝ V] {nU : ℕ}
    (U : Fin nU → Y → V) (uR : X → Y) :
    meanDeformationField (fun i ↦ U i ∘ uR) = meanDeformationField U ∘ uR := by
  ext x; rfl

/-- If `eMean : X ≃ X` represents `meanDeformationField U`, then `eR.trans eMean` (whose coercion
is `eMean ∘ eR`) represents `meanDeformationField (fun i ↦ U i ∘ eR)`. -/
theorem equiv_trans_coe_eq_meanDeformationField_comp {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {nU : ℕ} (U : Fin nU → X → X) (eMean eR : X ≃ X)
    (hMean : (eMean : X → X) = meanDeformationField U) :
    ((eR.trans eMean : X ≃ X) : X → X) = meanDeformationField (fun i ↦ U i ∘ eR) := by
  ext x
  simp [hMean]

/-- **Exact Reference-Configuration Invariance (Section 3.5.1, Eqs. 10–12)**: for any invertible
change of reference configuration `eR : X ≃ X`, the mean-normalized deformation fields
$\tilde{U}_i$ are strictly invariant:
$(U_i \circ e_R) \circ (e_R.\mathrm{trans}\;e_{\mathrm{mean}})^{-1} =
U_i \circ e_{\mathrm{mean}}^{-1}$. -/
theorem normalizedDeformation_comp_equiv {X : Type*} {nU : ℕ} (U : Fin nU → X → X)
    (eMean eR : X ≃ X) (i : Fin nU) :
    normalizedDeformation (fun j ↦ U j ∘ eR) (eR.trans eMean).symm i =
      normalizedDeformation U eMean.symm i := by
  ext x
  simp [normalizedDeformation_apply]

/-- **Single-Frame Normalization Degeneracy (Section 3.5.1, line 357)**: normalizing by a single
reference frame $U_{i_0}$ collapses the $i_0$-th normalized field identically to `id`,
eliminating gradient signal on frame $i_0$. -/
theorem normalizedDeformation_self_eq_id {X : Type*} {nU : ℕ} (U : Fin nU → X → X)
    (i₀ : Fin nU) (e₀ : X ≃ X) (he₀ : (e₀ : X → X) = U i₀) :
    normalizedDeformation U e₀.symm i₀ = id := by
  ext x
  simp only [normalizedDeformation_apply, id_eq]
  rw [← he₀, Equiv.apply_symm_apply]

/-- Reference-configuration-independent supervised motion loss
$\mathcal{L}(U^{\mathrm{est}}, U^{\mathrm{ref}}) = \|\tilde{U}^{\mathrm{est}} -
\tilde{U}^{\mathrm{ref}}\|_2^2 + \beta \|\Delta U^{\mathrm{est}}\|_2^2$
(Section 3.5.1, Eq. 13). -/
def refIndepMotionLoss {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (β : ℝ) (uTildeEst uTildeRef : E₁) (laplacianUEst : E₂) : ℝ :=
  ‖uTildeEst - uTildeRef‖ ^ 2 + β * ‖laplacianUEst‖ ^ 2

/-- For $\beta \ge 0$, `refIndepMotionLoss` is nonnegative. -/
theorem refIndepMotionLoss_nonneg {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {β : ℝ} (hβ : 0 ≤ β) (uTildeEst uTildeRef : E₁)
    (laplacianUEst : E₂) :
    0 ≤ refIndepMotionLoss β uTildeEst uTildeRef laplacianUEst :=
  add_nonneg (sq_nonneg _) (mul_nonneg hβ (sq_nonneg _))

/-- For $\beta > 0$ on normed spaces, `refIndepMotionLoss` vanishes if and only if
$\tilde{U}^{\mathrm{est}} = \tilde{U}^{\mathrm{ref}}$ and $\Delta U^{\mathrm{est}} = 0$. -/
theorem refIndepMotionLoss_eq_zero_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {β : ℝ} (hβ : 0 < β) (uTildeEst uTildeRef : E₁)
    (laplacianUEst : E₂) :
    refIndepMotionLoss β uTildeEst uTildeRef laplacianUEst = 0 ↔
      uTildeEst = uTildeRef ∧ laplacianUEst = 0 := by
  rw [refIndepMotionLoss, add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hβ.le (sq_nonneg _)),
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left hβ.ne'⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩

/-- Variational functional $\|V \circ U^{\mathrm{mean}} - I\|^2 + \alpha \|\nabla V\|^2$
for approximating $(U^{\mathrm{mean}})^{-1}$ (Section 3.5.1, Eq. 14). -/
def inverseFieldFunctional {X G : Type*} [Fintype X] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup G] (α : ℝ) (uMean V : X → X) (gradV : G) : ℝ :=
  ‖V ∘ uMean - id‖ ^ 2 + α * ‖gradV‖ ^ 2

/-- For $\alpha \ge 0$, `inverseFieldFunctional` is nonnegative. -/
theorem inverseFieldFunctional_nonneg {X G : Type*} [Fintype X] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup G] {α : ℝ} (hα : 0 ≤ α) (uMean V : X → X) (gradV : G) :
    0 ≤ inverseFieldFunctional α uMean V gradV :=
  add_nonneg (sq_nonneg _) (mul_nonneg hα (sq_nonneg _))

/-- When `uMean` is realized by an equivalence `eMean : X ≃ X` and $\alpha = 0$, the exact
inverse `eMean.symm` attains value $0$ for `inverseFieldFunctional`. -/
theorem inverseFieldFunctional_symm_eq_zero {X G : Type*} [Fintype X] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup G] {uMean : X → X} (eMean : X ≃ X)
    (heMean : (eMean : X → X) = uMean) (gradV : G) :
    inverseFieldFunctional 0 uMean eMean.symm gradV = 0 := by
  have hcomp : (eMean.symm : X → X) ∘ uMean = id := by
    ext x
    simp [← heMean]
  simp [inverseFieldFunctional, hcomp]

/-- For $\alpha = 0$, `eMean.symm` is a global minimizer of `inverseFieldFunctional 0 uMean`. -/
theorem inverseFieldFunctional_symm_le {X G : Type*} [Fintype X] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup G] {uMean : X → X} (eMean : X ≃ X)
    (heMean : (eMean : X → X) = uMean) (gradSymm gradW : G) (W : X → X) :
    inverseFieldFunctional 0 uMean eMean.symm gradSymm ≤
      inverseFieldFunctional 0 uMean W gradW := by
  rw [inverseFieldFunctional_symm_eq_zero eMean heMean gradSymm]
  exact inverseFieldFunctional_nonneg le_rfl uMean W gradW

/-- Unsupervised motion-estimation training loss
$\mathcal{L}^{\mathrm{unsup}}(U, s^{\mathrm{ref}}) = |s^{\mathrm{ref}} - \mathcal{R}(y, U)|_2^2 +
|\nabla U|_2^2$ (Section 5, Eq. 17). -/
def unsupervisedMotionLoss {S G : Type*} [SeminormedAddCommGroup S] [SeminormedAddCommGroup G]
    (sRef reconstructedS : S) (gradU : G) : ℝ :=
  ‖sRef - reconstructedS‖ ^ 2 + ‖gradU‖ ^ 2

/-- `unsupervisedMotionLoss` is nonnegative everywhere. -/
theorem unsupervisedMotionLoss_nonneg {S G : Type*} [SeminormedAddCommGroup S]
    [SeminormedAddCommGroup G] (sRef reconstructedS : S) (gradU : G) :
    0 ≤ unsupervisedMotionLoss sRef reconstructedS gradU :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- On normed spaces, `unsupervisedMotionLoss` vanishes if and only if
$\mathcal{R}(y, U) = s^{\mathrm{ref}}$ and $\nabla U = 0$. -/
theorem unsupervisedMotionLoss_eq_zero_iff {S G : Type*} [NormedAddCommGroup S]
    [NormedAddCommGroup G] (sRef reconstructedS : S) (gradU : G) :
    unsupervisedMotionLoss sRef reconstructedS gradU = 0 ↔
      reconstructedS = sRef ∧ gradU = 0 := by
  rw [unsupervisedMotionLoss, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩

end ReferenceIndependentAndUnsupervisedLoss

end Papers.arxiv_2404_07576
