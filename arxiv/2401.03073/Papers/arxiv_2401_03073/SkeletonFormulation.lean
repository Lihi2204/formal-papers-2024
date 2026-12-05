module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roxane Atchekzai, Xavier Claeys,
   "Accelerating non-local exchange in generalized optimized Schwarz methods", arXiv:2401.03073v1,
   https://arxiv.org/abs/2401.03073v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exchange Operator, Skeleton Formulation, and Exact Richardson Iteration

Algebraic and Hilbert-space formulation of the non-local exchange operator $\Pi$, local
subdomain scattering operator $S$, skeleton fixed-point formulation $(I + \Pi S)\mathbf{q} =
-\Pi\mathbf{g}$, strong coercivity with respect to the $T^{-1}$-inner product, and exact
Richardson iteration for generalized optimized Schwarz methods.

## Main declarations

- `Papers.arxiv_2401_03073.impedanceNorm`, `Papers.arxiv_2401_03073.dualImpedanceNorm`,
  `Papers.arxiv_2401_03073.galerkinImpedance`, `Papers.arxiv_2401_03073.impedanceProjector`,
  `Papers.arxiv_2401_03073.exchangeOp`.
- `Papers.arxiv_2401_03073.posDef_galerkinImpedance`,
  `Papers.arxiv_2401_03073.impedanceProjector_mul_self`,
  `Papers.arxiv_2401_03073.exchangeOp_mul_self`,
  `Papers.arxiv_2401_03073.dualImpedanceNorm_exchangeOp`,
  `Papers.arxiv_2401_03073.dualImpedanceNorm_impedanceProjector_le`.
- `Papers.arxiv_2401_03073.augmentedVolumeOp`, `Papers.arxiv_2401_03073.scatteringOp`,
  `Papers.arxiv_2401_03073.skeletonRhs`, `Papers.arxiv_2401_03073.skeletonInfSup`,
  `Papers.arxiv_2401_03073.isUnit_augmentedVolumeOp`,
  `Papers.arxiv_2401_03073.dualImpedanceNorm_scatteringOp_sq`,
  `Papers.arxiv_2401_03073.dualImpedanceNorm_scatteringOp_le`,
  `Papers.arxiv_2401_03073.skeleton_formulation_iff`,
  `Papers.arxiv_2401_03073.coercivity_skeleton_operator`.
- `Papers.arxiv_2401_03073.exactRichardsonSeq`,
  `Papers.arxiv_2401_03073.decomposedRichardsonSeq`,
  `Papers.arxiv_2401_03073.decomposedRichardsonSeq_snd_eq_exactRichardsonSeq`,
  `Papers.arxiv_2401_03073.richardsonContractionModulus`,
  `Papers.arxiv_2401_03073.richardsonContractionModulus_le_sqrt`.

## Source correspondence

- `draft.tex` (`arXiv:2401.03073v1`):
  - Section 3 (Eqs. (11)–(13)): `impedanceNorm`,
    `dualImpedanceNorm`, `galerkinImpedance`, `impedanceProjector`, `exchangeOp`,
    `posDef_galerkinImpedance`, `impedanceProjector_mul_self`, `exchangeOp_mul_self`,
    `dualImpedanceNorm_exchangeOp`.
  - Section 4 (Eqs. (14)–(17), Propositions 4.1–4.2): `augmentedVolumeOp`,
    `scatteringOp`, `skeletonRhs`, `skeletonInfSup`, `dualImpedanceNorm_scatteringOp_le`,
    `skeleton_formulation_iff`, `coercivity_skeleton_operator`, `exactRichardsonSeq`,
    `decomposedRichardsonSeq`, `decomposedRichardsonSeq_snd_eq_exactRichardsonSeq`.
  - Section 7 (Eq. (25)): `richardsonContractionModulus`,
    `richardsonContractionModulus_le_sqrt`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03073

open scoped Matrix InnerProductSpace ComplexConjugate ComplexOrder

section MatrixHelpers

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (X : Matrix m n ℂ) (Y : Matrix n p ℂ) (v : EuclideanSpace ℂ p) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec])

private lemma toEuclideanLin_add_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (X + Y).toEuclideanLin v = X.toEuclideanLin v + Y.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (X + Y) *ᵥ v.ofLp = X *ᵥ v.ofLp + Y *ᵥ v.ofLp; rw [Matrix.add_mulVec])

private lemma toEuclideanLin_sub_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (X - Y).toEuclideanLin v = X.toEuclideanLin v - Y.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (X - Y) *ᵥ v.ofLp = X *ᵥ v.ofLp - Y *ᵥ v.ofLp; rw [Matrix.sub_mulVec])

private lemma toEuclideanLin_smul_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (X : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    (c • X).toEuclideanLin v = c • X.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (c • X) *ᵥ v.ofLp = c • (X *ᵥ v.ofLp); rw [Matrix.smul_mulVec])

private lemma toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (v : EuclideanSpace ℂ m) :
    (1 : Matrix m m ℂ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (by change (1 : Matrix m m ℂ) *ᵥ v.ofLp = v.ofLp; rw [Matrix.one_mulVec])

private lemma toEuclideanLin_inv_cancel {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (v : EuclideanSpace ℂ m) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM), toEuclideanLin_one_apply]

private lemma toEuclideanLin_mul_inv_cancel {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (v : EuclideanSpace ℂ m) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), toEuclideanLin_one_apply]

private lemma inner_toEuclideanLin_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℂ)
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ⟪u, X.toEuclideanLin v⟫_ℂ = ⟪Xᴴ.toEuclideanLin u, v⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma inner_posDef_im_zero {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (v : EuclideanSpace ℂ m) :
    RCLike.im ⟪v, M.toEuclideanLin v⟫_ℂ = 0 := by
  have hre : conj ⟪v, M.toEuclideanLin v⟫_ℂ = ⟪v, M.toEuclideanLin v⟫_ℂ := by
    rw [inner_conj_symm, ← hM.isHermitian.eq,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.isHermitian.eq]
  have him := congr_arg Complex.im hre
  simp only [Complex.conj_im, RCLike.im_to_complex] at him ⊢
  linarith

private lemma inner_posDef_re_pos {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) {v : EuclideanSpace ℂ m} (hv : v ≠ 0) :
    0 < RCLike.re ⟪v, M.toEuclideanLin v⟫_ℂ := by
  have hne : M.energyNorm v ≠ 0 := by
    rwa [ne_eq, Matrix.energyNorm_eq_zero_iff hM]
  have hpos : 0 < M.energyNorm v := lt_of_le_of_ne (M.energyNorm_nonneg v) hne.symm
  rw [Matrix.energyNorm_def] at hpos
  exact Real.sqrt_pos.mp hpos

private lemma inner_posDef_re_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (v : EuclideanSpace ℂ m) :
    0 ≤ RCLike.re ⟪v, M.toEuclideanLin v⟫_ℂ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (inner_posDef_re_pos hM hv).le

end MatrixHelpers

section ExchangeOperator

variable {I_tr I_skel : Type*} [Fintype I_tr] [DecidableEq I_tr]
  [Fintype I_skel] [DecidableEq I_skel]

/-- Impedance energy norm $\|\mathbf{v}\|_T = \sqrt{\mathrm{Re}\langle \mathbf{v}, T\mathbf{v}
\rangle}$ on the multi-trace space $\mathbb{V}_h(\Sigma)$. -/
noncomputable def impedanceNorm (T : Matrix I_tr I_tr ℂ)
    (v : EuclideanSpace ℂ I_tr) : ℝ :=
  T.energyNorm v

/-- Dual impedance norm $\|\mathbf{q}\|_{T^{-1}} = \sqrt{\mathrm{Re}\langle \mathbf{q},
T^{-1}\mathbf{q} \rangle}$ on $\mathbb{V}_h(\Sigma)^*$. -/
noncomputable def dualImpedanceNorm (T : Matrix I_tr I_tr ℂ)
    (q : EuclideanSpace ℂ I_tr) : ℝ :=
  T⁻¹.energyNorm q

/-- Definitional expansion of `impedanceNorm`. -/
theorem impedanceNorm_def (T : Matrix I_tr I_tr ℂ) (v : EuclideanSpace ℂ I_tr) :
    impedanceNorm T v = T.energyNorm v := rfl

/-- Definitional expansion of `dualImpedanceNorm`. -/
theorem dualImpedanceNorm_def (T : Matrix I_tr I_tr ℂ) (q : EuclideanSpace ℂ I_tr) :
    dualImpedanceNorm T q = T⁻¹.energyNorm q := rfl

/-- Squared dual impedance norm identity $\|\mathbf{q}\|_{T^{-1}}^2 =
\mathrm{Re}\langle \mathbf{q}, T^{-1}\mathbf{q} \rangle$. -/
theorem sq_dualImpedanceNorm {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    (q : EuclideanSpace ℂ I_tr) :
    dualImpedanceNorm T q ^ 2 = RCLike.re ⟪q, T⁻¹.toEuclideanLin q⟫_ℂ := by
  rw [dualImpedanceNorm_def, Matrix.energyNorm_def,
    Real.sq_sqrt (inner_posDef_re_nonneg hT.inv q)]

/-- Dual impedance norm of $T\mathbf{v}$ coincides with the primal impedance norm
$\|\mathbf{v}\|_T$. -/
theorem dualImpedanceNorm_toEuclideanLin {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    (v : EuclideanSpace ℂ I_tr) :
    dualImpedanceNorm T (T.toEuclideanLin v) = impedanceNorm T v := by
  rw [dualImpedanceNorm_def, impedanceNorm_def, Matrix.energyNorm_def, Matrix.energyNorm_def]
  congr 1
  rw [toEuclideanLin_inv_cancel hT.isUnit, inner_toEuclideanLin_conjTranspose, hT.isHermitian.eq]

/-- Galerkin skeleton impedance operator $L_0 = R^* T R$ on $V_h(\Sigma)$. -/
def galerkinImpedance (T : Matrix I_tr I_tr ℂ) (R : Matrix I_tr I_skel ℂ) :
    Matrix I_skel I_skel ℂ :=
  Rᴴ * T * R

omit [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel] in
lemma galerkinImpedance_def (T : Matrix I_tr I_tr ℂ) (R : Matrix I_tr I_skel ℂ) :
    galerkinImpedance T R = Rᴴ * T * R := rfl

omit [DecidableEq I_tr] [DecidableEq I_skel] in
/-- Positive definiteness of $R^* T R$ whenever $T > 0$ and $R$ is injective. -/
theorem posDef_galerkinImpedance {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec) :
    (galerkinImpedance T R).PosDef :=
  hT.conjTranspose_mul_mul_same hR

/-- The $T^{-1}$-orthogonal projector $P_T = T R (R^* T R)^{-1} R^*$ onto $\mathrm{Range}(TR)$. -/
noncomputable def impedanceProjector (T : Matrix I_tr I_tr ℂ) (R : Matrix I_tr I_skel ℂ) :
    Matrix I_tr I_tr ℂ :=
  T * R * (galerkinImpedance T R)⁻¹ * Rᴴ

omit [DecidableEq I_tr] in
lemma impedanceProjector_def (T : Matrix I_tr I_tr ℂ) (R : Matrix I_tr I_skel ℂ) :
    impedanceProjector T R = T * R * (galerkinImpedance T R)⁻¹ * Rᴴ := rfl

/-- Non-local exchange operator $\Pi = 2 T R (R^* T R)^{-1} R^* - \mathrm{Id}$ on
$\mathbb{V}_h(\Sigma)^*$. -/
noncomputable def exchangeOp (T : Matrix I_tr I_tr ℂ) (R : Matrix I_tr I_skel ℂ) :
    Matrix I_tr I_tr ℂ :=
  (2 : ℂ) • impedanceProjector T R - 1

lemma exchangeOp_def (T : Matrix I_tr I_tr ℂ) (R : Matrix I_tr I_skel ℂ) :
    exchangeOp T R = (2 : ℂ) • impedanceProjector T R - 1 := rfl

omit [DecidableEq I_tr] in
/-- Idempotence $P_T^2 = P_T$ of the $T^{-1}$-orthogonal projector. -/
theorem impedanceProjector_mul_self {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec) :
    impedanceProjector T R * impedanceProjector T R = impedanceProjector T R := by
  have hL0 : IsUnit (galerkinImpedance T R).det :=
    (galerkinImpedance T R).isUnit_iff_isUnit_det.mp (posDef_galerkinImpedance hT hR).isUnit
  calc
    impedanceProjector T R * impedanceProjector T R
        = T * R * ((galerkinImpedance T R)⁻¹ * (Rᴴ * T * R)) *
            (galerkinImpedance T R)⁻¹ * Rᴴ := by
          simp only [impedanceProjector, Matrix.mul_assoc]
    _ = T * R * (1 * (galerkinImpedance T R)⁻¹) * Rᴴ := by
          change T * R * ((galerkinImpedance T R)⁻¹ * galerkinImpedance T R) *
            (galerkinImpedance T R)⁻¹ * Rᴴ = _
          rw [Matrix.nonsing_inv_mul _ hL0]
          simp only [Matrix.mul_assoc]
    _ = impedanceProjector T R := by
          simp only [Matrix.one_mul, impedanceProjector]

/-- Symmetry relation $P_T^* T^{-1} = T^{-1} P_T$ ($T^{-1}$-self-adjointness of $P_T$). -/
theorem conjTranspose_impedanceProjector_mul_inv {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec) :
    (impedanceProjector T R)ᴴ * T⁻¹ = T⁻¹ * impedanceProjector T R := by
  have hTdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT.isUnit
  have hL0_herm : ((galerkinImpedance T R)⁻¹).IsHermitian :=
    (posDef_galerkinImpedance hT hR).inv.isHermitian
  have hleft : T⁻¹ * impedanceProjector T R = R * (galerkinImpedance T R)⁻¹ * Rᴴ := by
    calc
      T⁻¹ * impedanceProjector T R
          = (T⁻¹ * T) * R * (galerkinImpedance T R)⁻¹ * Rᴴ := by
            simp only [impedanceProjector, Matrix.mul_assoc]
      _ = R * (galerkinImpedance T R)⁻¹ * Rᴴ := by
            rw [Matrix.nonsing_inv_mul T hTdet, Matrix.one_mul]
  have hright : (impedanceProjector T R)ᴴ * T⁻¹ = R * (galerkinImpedance T R)⁻¹ * Rᴴ := by
    calc
      (impedanceProjector T R)ᴴ * T⁻¹
          = R * ((galerkinImpedance T R)⁻¹)ᴴ * Rᴴ * (Tᴴ * T⁻¹) := by
            simp only [impedanceProjector, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = R * (galerkinImpedance T R)⁻¹ * Rᴴ := by
            rw [hL0_herm.eq, hT.isHermitian.eq, Matrix.mul_nonsing_inv T hTdet, Matrix.mul_one]
  rw [hleft, hright]

/-- Involutivity $\Pi^2 = \mathrm{Id}$ of the exchange operator. -/
theorem exchangeOp_mul_self {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec) :
    exchangeOp T R * exchangeOp T R = 1 := by
  have hidem := impedanceProjector_mul_self hT hR
  calc
    exchangeOp T R * exchangeOp T R
        = (4 : ℂ) • (impedanceProjector T R * impedanceProjector T R) -
            (2 : ℂ) • impedanceProjector T R - (2 : ℂ) • impedanceProjector T R + 1 := by
          simp only [exchangeOp, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
          module
    _ = 1 := by
          rw [hidem]
          module

/-- Unitarity of $\Pi$ in the $T^{-1}$-inner product: $\Pi^* T^{-1} \Pi = T^{-1}$. -/
theorem conjTranspose_exchangeOp_mul_inv_mul_exchangeOp {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec) :
    (exchangeOp T R)ᴴ * T⁻¹ * exchangeOp T R = T⁻¹ := by
  have hsym := conjTranspose_impedanceProjector_mul_inv hT hR
  have hidem := impedanceProjector_mul_self hT hR
  calc
    (exchangeOp T R)ᴴ * T⁻¹ * exchangeOp T R
        = (4 : ℂ) • ((impedanceProjector T R)ᴴ * T⁻¹ * impedanceProjector T R) -
            (2 : ℂ) • ((impedanceProjector T R)ᴴ * T⁻¹) -
            (2 : ℂ) • (T⁻¹ * impedanceProjector T R) + T⁻¹ := by
          simp only [exchangeOp, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, star_ofNat, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
          module
    _ = (4 : ℂ) • (T⁻¹ * (impedanceProjector T R * impedanceProjector T R)) -
            (4 : ℂ) • (T⁻¹ * impedanceProjector T R) + T⁻¹ := by
          rw [hsym, Matrix.mul_assoc T⁻¹ (impedanceProjector T R) (impedanceProjector T R)]
          module
    _ = T⁻¹ := by rw [hidem]; module

/-- The exchange operator $\Pi$ is an isometry for the $T^{-1}$-norm:
$\|\Pi \mathbf{p}\|_{T^{-1}} = \|\mathbf{p}\|_{T^{-1}}$. -/
theorem dualImpedanceNorm_exchangeOp {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec)
    (p : EuclideanSpace ℂ I_tr) :
    dualImpedanceNorm T ((exchangeOp T R).toEuclideanLin p) = dualImpedanceNorm T p := by
  rw [dualImpedanceNorm_def, dualImpedanceNorm_def, Matrix.energyNorm_def, Matrix.energyNorm_def]
  congr 2
  rw [← toEuclideanLin_mul_apply, inner_toEuclideanLin_conjTranspose,
    ← toEuclideanLin_mul_apply, Matrix.conjTranspose_mul, hT.inv.isHermitian.eq,
    conjTranspose_exchangeOp_mul_inv_mul_exchangeOp hT hR,
    ← hT.inv.isHermitian.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hT.inv.isHermitian.eq]

/-- Contraction property of the $T^{-1}$-orthogonal projector:
$\|P_T \mathbf{p}\|_{T^{-1}} \le \|\mathbf{p}\|_{T^{-1}}$. -/
theorem dualImpedanceNorm_impedanceProjector_le {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec)
    (p : EuclideanSpace ℂ I_tr) :
    dualImpedanceNorm T ((impedanceProjector T R).toEuclideanLin p) ≤ dualImpedanceNorm T p := by
  have h2P : (2 : ℂ) • (impedanceProjector T R).toEuclideanLin p =
      p + (exchangeOp T R).toEuclideanLin p := by
    have hmat : (2 : ℂ) • impedanceProjector T R = 1 + exchangeOp T R := by
      simp [exchangeOp]
    rw [← toEuclideanLin_smul_apply, hmat, toEuclideanLin_add_apply, toEuclideanLin_one_apply]
  have h2norm : 2 * dualImpedanceNorm T ((impedanceProjector T R).toEuclideanLin p) ≤
      2 * dualImpedanceNorm T p := by
    calc
      2 * dualImpedanceNorm T ((impedanceProjector T R).toEuclideanLin p)
          = ‖(2 : ℂ)‖ * T⁻¹.energyNorm ((impedanceProjector T R).toEuclideanLin p) := by
            norm_num [dualImpedanceNorm_def]
      _ = T⁻¹.energyNorm ((2 : ℂ) • (impedanceProjector T R).toEuclideanLin p) :=
            (T⁻¹.energyNorm_smul hT.inv (2 : ℂ) _).symm
      _ = T⁻¹.energyNorm (p + (exchangeOp T R).toEuclideanLin p) := by rw [h2P]
      _ ≤ T⁻¹.energyNorm p + T⁻¹.energyNorm ((exchangeOp T R).toEuclideanLin p) :=
            T⁻¹.energyNorm_add_le hT.inv _ _
      _ = 2 * dualImpedanceNorm T p := by
            rw [← dualImpedanceNorm_def, ← dualImpedanceNorm_def,
              dualImpedanceNorm_exchangeOp hT hR p]
            ring
  linarith

end ExchangeOperator

section SkeletonProblem

variable {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
  [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel]

/-- Augmented subdomain operator $A - i B^* T B$ on $\mathbb{V}_h(\Omega)$. -/
def augmentedVolumeOp (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (T : Matrix I_tr I_tr ℂ) : Matrix I_vol I_vol ℂ :=
  A - Complex.I • (Bᴴ * T * B)

omit [Fintype I_vol] [DecidableEq I_vol] [DecidableEq I_tr] in
lemma augmentedVolumeOp_def (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (T : Matrix I_tr I_tr ℂ) :
    augmentedVolumeOp A B T = A - Complex.I • (Bᴴ * T * B) := rfl

/-- Subdomain-local scattering operator $S = \mathrm{Id} + 2i T B (A - i B^* T B)^{-1} B^*$
on $\mathbb{V}_h(\Sigma)^*$. -/
noncomputable def scatteringOp (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (T : Matrix I_tr I_tr ℂ) : Matrix I_tr I_tr ℂ :=
  1 + ((2 : ℂ) * Complex.I) • (T * B * (augmentedVolumeOp A B T)⁻¹ * Bᴴ)

lemma scatteringOp_def (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (T : Matrix I_tr I_tr ℂ) :
    scatteringOp A B T = 1 + ((2 : ℂ) * Complex.I) • (T * B * (augmentedVolumeOp A B T)⁻¹ * Bᴴ) :=
  rfl

/-- Skeleton right-hand side $\mathbf{g} = 2i T B (A - i B^* T B)^{-1} \mathbf{l}$. -/
noncomputable def skeletonRhs (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (T : Matrix I_tr I_tr ℂ) (l : EuclideanSpace ℂ I_vol) : EuclideanSpace ℂ I_tr :=
  (((2 : ℂ) * Complex.I) • (T * B * (augmentedVolumeOp A B T)⁻¹)).toEuclideanLin l

omit [DecidableEq I_tr] in
lemma skeletonRhs_def (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (T : Matrix I_tr I_tr ℂ) (l : EuclideanSpace ℂ I_vol) :
    skeletonRhs A B T l =
      (((2 : ℂ) * Complex.I) • (T * B * (augmentedVolumeOp A B T)⁻¹)).toEuclideanLin l := rfl

omit [DecidableEq I_tr] in
/-- Invertibility of $A - i B^* T B$ under dissipativity $\mathrm{Im}\langle \mathbf{u}, A\mathbf{u}
\rangle \le 0$ and uniqueness of the homogeneous problem on $\mathbb{X}_h(\Omega)$. -/
theorem isUnit_augmentedVolumeOp {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (hA_uniq : ∀ u : EuclideanSpace ℂ I_vol,
      B.toEuclideanLin u ∈ LinearMap.range R.toEuclideanLin →
      (∀ v : EuclideanSpace ℂ I_vol,
        B.toEuclideanLin v ∈ LinearMap.range R.toEuclideanLin →
        ⟪v, A.toEuclideanLin u⟫_ℂ = 0) → u = 0) :
    IsUnit (augmentedVolumeOp A B T) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u₀, hu₀_ne, hu₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : EuclideanSpace ℂ I_vol := WithLp.toLp 2 u₀
  have hu_ne : u ≠ 0 := fun h ↦ hu₀_ne (congr_arg WithLp.ofLp h)
  have hu_ker : (augmentedVolumeOp A B T).toEuclideanLin u = 0 :=
    WithLp.ofLp_injective 2 hu₀_ker
  have hquad : ⟪u, A.toEuclideanLin u⟫_ℂ -
      Complex.I * ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ = 0 := by
    have h0 : ⟪u, (augmentedVolumeOp A B T).toEuclideanLin u⟫_ℂ = 0 := by
      rw [hu_ker, inner_zero_right]
    simpa only [augmentedVolumeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
      inner_sub_right, inner_smul_right, toEuclideanLin_mul_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right] using h0
  have him := congr_arg Complex.im hquad
  have hT_im := inner_posDef_im_zero hT (B.toEuclideanLin u)
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.zero_im] at him
  have hT_re := inner_posDef_re_nonneg hT (B.toEuclideanLin u)
  have hAu_im := hA_diss u
  simp only [RCLike.im_to_complex, RCLike.re_to_complex] at hAu_im hT_re
  have hT_re_zero :
      RCLike.re ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ = 0 := by
    simp only [RCLike.re_to_complex]
    linarith
  have hBu_zero : B.toEuclideanLin u = 0 := by
    by_contra hBu
    exact (inner_posDef_re_pos hT hBu).ne' hT_re_zero
  have hAu_zero : A.toEuclideanLin u = 0 := by
    have hsub : A.toEuclideanLin u -
        Complex.I • (Bᴴ.toEuclideanLin (T.toEuclideanLin (B.toEuclideanLin u))) = 0 := by
      simpa only [augmentedVolumeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
        Matrix.mul_assoc, ← toEuclideanLin_mul_apply] using hu_ker
    rw [hBu_zero, map_zero, map_zero, smul_zero, sub_zero] at hsub
    exact hsub
  exact hu_ne (hA_uniq u (hBu_zero ▸ Submodule.zero_mem _) fun v _ ↦ by
    rw [hAu_zero, inner_zero_right])

/-- Exact dissipativity energy identity for the scattering operator: for
$\mathbf{u} = (A - i B^* T B)^{-1} B^* \mathbf{q}$,
$\|S\mathbf{q}\|_{T^{-1}}^2 = \|\mathbf{q}\|_{T^{-1}}^2 + 4\,\mathrm{Im}\langle \mathbf{u},
A\mathbf{u} \rangle$. -/
theorem dualImpedanceNorm_scatteringOp_sq {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef) (haug : IsUnit (augmentedVolumeOp A B T))
    (q : EuclideanSpace ℂ I_tr) :
    let u := ((augmentedVolumeOp A B T)⁻¹ * Bᴴ).toEuclideanLin q
    dualImpedanceNorm T ((scatteringOp A B T).toEuclideanLin q) ^ 2 =
      dualImpedanceNorm T q ^ 2 + 4 * RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ := by
  intro u
  have haug_u : A.toEuclideanLin u -
      Complex.I • (Bᴴ.toEuclideanLin (T.toEuclideanLin (B.toEuclideanLin u))) =
      Bᴴ.toEuclideanLin q := by
    have h1 : (augmentedVolumeOp A B T).toEuclideanLin u = Bᴴ.toEuclideanLin q := by
      simp only [u, toEuclideanLin_mul_apply, toEuclideanLin_mul_inv_cancel haug]
    simpa only [augmentedVolumeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
      Matrix.mul_assoc, ← toEuclideanLin_mul_apply] using h1
  have hSq : (scatteringOp A B T).toEuclideanLin q =
      q + ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u) := by
    simp only [scatteringOp, u, toEuclideanLin_add_apply, toEuclideanLin_one_apply,
      toEuclideanLin_smul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  have hTinv_Sq : T⁻¹.toEuclideanLin ((scatteringOp A B T).toEuclideanLin q) =
      T⁻¹.toEuclideanLin q + ((2 : ℂ) * Complex.I) • B.toEuclideanLin u := by
    rw [hSq, map_add, map_smul, toEuclideanLin_inv_cancel hT.isUnit]
  have hinner_expand : ⟪(scatteringOp A B T).toEuclideanLin q,
        T⁻¹.toEuclideanLin ((scatteringOp A B T).toEuclideanLin q)⟫_ℂ =
      ⟪q, T⁻¹.toEuclideanLin q⟫_ℂ +
        ((2 : ℂ) * Complex.I) * ⟪q, B.toEuclideanLin u⟫_ℂ +
        star ((2 : ℂ) * Complex.I) *
          ⟪T.toEuclideanLin (B.toEuclideanLin u), T⁻¹.toEuclideanLin q⟫_ℂ +
        (star ((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)) *
          ⟪T.toEuclideanLin (B.toEuclideanLin u), B.toEuclideanLin u⟫_ℂ := by
    rw [hTinv_Sq, hSq, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [Complex.star_def]
    ring
  have hcross : ⟪T.toEuclideanLin (B.toEuclideanLin u), T⁻¹.toEuclideanLin q⟫_ℂ =
      conj ⟪q, B.toEuclideanLin u⟫_ℂ := by
    rw [← hT.inv.isHermitian.eq, inner_toEuclideanLin_conjTranspose,
      Matrix.conjTranspose_conjTranspose, toEuclideanLin_inv_cancel hT.isUnit, inner_conj_symm]
  have hqBu : ⟪q, B.toEuclideanLin u⟫_ℂ =
      conj ⟪u, A.toEuclideanLin u⟫_ℂ +
        Complex.I * conj ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ := by
    calc
      ⟪q, B.toEuclideanLin u⟫_ℂ = ⟪Bᴴ.toEuclideanLin q, u⟫_ℂ := by
            rw [← Matrix.conjTranspose_conjTranspose B, inner_toEuclideanLin_conjTranspose]
      _ = conj ⟪u, Bᴴ.toEuclideanLin q⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj ⟪u, A.toEuclideanLin u -
            Complex.I • (Bᴴ.toEuclideanLin (T.toEuclideanLin (B.toEuclideanLin u)))⟫_ℂ := by
            rw [haug_u]
      _ = conj ⟪u, A.toEuclideanLin u⟫_ℂ +
            Complex.I * conj ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ := by
            rw [inner_sub_right, inner_smul_right,
              Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
              map_sub, map_mul, Complex.conj_I]
            ring
  have hTB_symm : ⟪T.toEuclideanLin (B.toEuclideanLin u), B.toEuclideanLin u⟫_ℂ =
      ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ := by
    rw [← hT.isHermitian.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hT.isHermitian.eq]
  have hTB_real : ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ =
      ((RCLike.re ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · exact inner_posDef_im_zero hT (B.toEuclideanLin u)
  have hstar_2I : star ((2 : ℂ) * Complex.I) = -((2 : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [sq_dualImpedanceNorm hT, hinner_expand, hcross, hqBu, hTB_symm, hTB_real, hstar_2I]
  set z : ℂ := ⟪u, A.toEuclideanLin u⟫_ℂ
  set r : ℝ := RCLike.re ⟪B.toEuclideanLin u, T.toEuclideanLin (B.toEuclideanLin u)⟫_ℂ
  have hre_z : RCLike.re (⟪q, T⁻¹.toEuclideanLin q⟫_ℂ +
      (2 * Complex.I * ((starRingEnd ℂ) z + Complex.I * (starRingEnd ℂ) (r : ℂ)) +
        -(2 * Complex.I) *
          (starRingEnd ℂ) ((starRingEnd ℂ) z + Complex.I * (starRingEnd ℂ) (r : ℂ)) +
        -(2 * Complex.I) * (2 * Complex.I) * (r : ℂ))) =
      RCLike.re ⟪q, T⁻¹.toEuclideanLin q⟫_ℂ + RCLike.im z * 4 := by
    have him_id : 2 * Complex.I * ((starRingEnd ℂ) z + Complex.I * (starRingEnd ℂ) (r : ℂ)) +
        -(2 * Complex.I) *
          (starRingEnd ℂ) ((starRingEnd ℂ) z + Complex.I * (starRingEnd ℂ) (r : ℂ)) +
        -(2 * Complex.I) * (2 * Complex.I) * (r : ℂ) =
        (((4 * z.im : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
    rw [him_id, map_add]
    simp [RCLike.re_to_complex, RCLike.im_to_complex]
    ring
  rw [sq_dualImpedanceNorm hT]
  simpa only [add_assoc, mul_comm (4 : ℝ)] using hre_z

/-- Contraction bound $\|S\mathbf{q}\|_{T^{-1}} \le \|\mathbf{q}\|_{T^{-1}}$ for the scattering
operator under dissipativity of $A$. -/
theorem dualImpedanceNorm_scatteringOp_le {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef) (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (q : EuclideanSpace ℂ I_tr) :
    dualImpedanceNorm T ((scatteringOp A B T).toEuclideanLin q) ≤ dualImpedanceNorm T q := by
  have hsq := dualImpedanceNorm_scatteringOp_sq hT haug q
  dsimp only at hsq
  have hle : dualImpedanceNorm T ((scatteringOp A B T).toEuclideanLin q) ^ 2 ≤
      dualImpedanceNorm T q ^ 2 := by
    linarith [hA_diss (((augmentedVolumeOp A B T)⁻¹ * Bᴴ).toEuclideanLin q)]
  have h1 : 0 ≤ dualImpedanceNorm T ((scatteringOp A B T).toEuclideanLin q) :=
    T⁻¹.energyNorm_nonneg _
  have h2 : 0 ≤ dualImpedanceNorm T q := T⁻¹.energyNorm_nonneg _
  nlinarith

/-- Equivalence between the substructured discrete Helmholtz problem on
$\mathbb{X}_h(\Omega) = \{\mathbf{u} : B\mathbf{u} \in \mathrm{Range}(R)\}$ and the skeleton
formulation $(I + \Pi S)\mathbf{q} = -\Pi\mathbf{g}$ with reconstruction
$\mathbf{u} = (A - i B^* T B)^{-1}(B^*\mathbf{q} + \mathbf{l})$. -/
theorem skeleton_formulation_iff {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    (hR : Function.Injective R.mulVec) (haug : IsUnit (augmentedVolumeOp A B T))
    (l : EuclideanSpace ℂ I_vol) (u : EuclideanSpace ℂ I_vol) :
    (B.toEuclideanLin u ∈ LinearMap.range R.toEuclideanLin ∧
      ∀ v : EuclideanSpace ℂ I_vol,
        B.toEuclideanLin v ∈ LinearMap.range R.toEuclideanLin →
        ⟪v, A.toEuclideanLin u - l⟫_ℂ = 0) ↔
      ∃ q : EuclideanSpace ℂ I_tr,
        Bᴴ.toEuclideanLin q = (augmentedVolumeOp A B T).toEuclideanLin u - l ∧
        (1 + exchangeOp T R * scatteringOp A B T).toEuclideanLin q =
          -((exchangeOp T R).toEuclideanLin (skeletonRhs A B T l)) := by
  have hL0 : IsUnit (galerkinImpedance T R) := (posDef_galerkinImpedance hT hR).isUnit
  constructor
  · rintro ⟨⟨w, hw⟩, hvar⟩
    let W := (LinearMap.range R.toEuclideanLin)ᗮ
    let phi : W →ₗ[ℂ] EuclideanSpace ℂ I_vol :=
      Bᴴ.toEuclideanLin.comp W.subtype
    have hmem_range : A.toEuclideanLin u - l ∈ LinearMap.range phi := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range phi), Submodule.mem_orthogonal]
      intro v hv
      have hv_ker : ∀ p ∈ W, ⟪p, B.toEuclideanLin v⟫_ℂ = 0 := fun p hp ↦ by
        have h0 := hv (phi ⟨p, hp⟩) ⟨⟨p, hp⟩, rfl⟩
        simpa only [phi, LinearMap.comp_apply, Submodule.coe_subtype,
          ← inner_toEuclideanLin_conjTranspose, Matrix.conjTranspose_conjTranspose] using h0
      have hBv : B.toEuclideanLin v ∈ LinearMap.range R.toEuclideanLin := by
        rw [← Submodule.orthogonal_orthogonal (LinearMap.range R.toEuclideanLin),
          Submodule.mem_orthogonal]
        exact hv_ker
      exact hvar v hBv
    rcases hmem_range with ⟨⟨p, hpW⟩, hp_eq⟩
    let q : EuclideanSpace ℂ I_tr := p - Complex.I • T.toEuclideanLin (B.toEuclideanLin u)
    refine ⟨q, ?_, ?_⟩
    · have hp_eq' : Bᴴ.toEuclideanLin p = A.toEuclideanLin u - l := hp_eq
      have haug_apply : (augmentedVolumeOp A B T).toEuclideanLin u =
          A.toEuclideanLin u - Complex.I • (Bᴴ * (T * B)).toEuclideanLin u := by
        simp only [augmentedVolumeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
          Matrix.mul_assoc]
      rw [haug_apply]
      simp only [q, map_sub, map_smul, hp_eq', ← toEuclideanLin_mul_apply]
      abel
    · have hRp : Rᴴ.toEuclideanLin p = 0 := by
        apply ext_inner_left ℂ; intro z
        rw [inner_zero_right, inner_toEuclideanLin_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
        exact hpW (R.toEuclideanLin z) ⟨z, rfl⟩
      have hRq : Rᴴ.toEuclideanLin q =
          -(Complex.I • (Rᴴ * T * R).toEuclideanLin w) := by
        simp only [q, map_sub, map_smul, hRp, zero_sub]
        rw [← hw, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      have hPTq : (impedanceProjector T R).toEuclideanLin q =
          -(Complex.I • T.toEuclideanLin (B.toEuclideanLin u)) := by
        have hstep : (impedanceProjector T R).toEuclideanLin q =
            (T * R * (galerkinImpedance T R)⁻¹).toEuclideanLin (Rᴴ.toEuclideanLin q) := by
          simp only [impedanceProjector, ← toEuclideanLin_mul_apply]
        rw [hstep, hRq, map_neg, map_smul, ← toEuclideanLin_mul_apply]
        have hmul_id : T * R * (galerkinImpedance T R)⁻¹ * (Rᴴ * T * R) = T * R := by
          calc
            T * R * (galerkinImpedance T R)⁻¹ * (Rᴴ * T * R)
                = T * R * ((galerkinImpedance T R)⁻¹ * galerkinImpedance T R) := by
                  simp only [galerkinImpedance, Matrix.mul_assoc]
            _ = T * R := by
                  rw [Matrix.nonsing_inv_mul _
                    ((galerkinImpedance T R).isUnit_iff_isUnit_det.mp hL0), Matrix.mul_one]
        rw [hmul_id, toEuclideanLin_mul_apply, hw]
      have hSq_add_g : (scatteringOp A B T).toEuclideanLin q + skeletonRhs A B T l =
          q + ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u) := by
        have hu_rec : ((augmentedVolumeOp A B T)⁻¹).toEuclideanLin
            (Bᴴ.toEuclideanLin q + l) = u := by
          have hp_eq' : Bᴴ.toEuclideanLin p = A.toEuclideanLin u - l := hp_eq
          have hBq_l : Bᴴ.toEuclideanLin q + l = (augmentedVolumeOp A B T).toEuclideanLin u := by
            have haug_apply : (augmentedVolumeOp A B T).toEuclideanLin u =
                A.toEuclideanLin u - Complex.I • (Bᴴ * (T * B)).toEuclideanLin u := by
              simp only [augmentedVolumeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
                Matrix.mul_assoc]
            rw [haug_apply]
            simp only [q, map_sub, map_smul, hp_eq', ← toEuclideanLin_mul_apply]
            abel
          rw [hBq_l, toEuclideanLin_inv_cancel haug]
        have hS_eq : (scatteringOp A B T).toEuclideanLin q =
            q + ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin
              (((augmentedVolumeOp A B T)⁻¹).toEuclideanLin (Bᴴ.toEuclideanLin q))) := by
          simp only [scatteringOp, toEuclideanLin_add_apply, toEuclideanLin_one_apply,
            toEuclideanLin_smul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
        have hg_eq : skeletonRhs A B T l =
            ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin
              (((augmentedVolumeOp A B T)⁻¹).toEuclideanLin l)) := by
          simp only [skeletonRhs, toEuclideanLin_smul_apply, ← toEuclideanLin_mul_apply,
            Matrix.mul_assoc]
        rw [hS_eq, hg_eq, ← hu_rec, map_add ((augmentedVolumeOp A B T)⁻¹.toEuclideanLin),
          map_add (B.toEuclideanLin), map_add (T.toEuclideanLin), smul_add, add_assoc]
      have hPi_rhs : (exchangeOp T R).toEuclideanLin
          ((scatteringOp A B T).toEuclideanLin q + skeletonRhs A B T l) = -q := by
        rw [hSq_add_g, exchangeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
          toEuclideanLin_one_apply, map_add, map_smul, hPTq]
        have hPT_idem : (impedanceProjector T R).toEuclideanLin
            (T.toEuclideanLin (B.toEuclideanLin u)) =
            T.toEuclideanLin (B.toEuclideanLin u) := by
          have hid := congr_arg (fun M : Matrix I_tr I_tr ℂ ↦ M.toEuclideanLin q)
            (impedanceProjector_mul_self hT hR)
          rw [toEuclideanLin_mul_apply, hPTq, map_neg, map_smul] at hid
          exact smul_right_injective (EuclideanSpace ℂ I_tr) Complex.I_ne_zero (neg_injective hid)
        rw [hPT_idem]
        module
      rw [map_add] at hPi_rhs
      simp only [toEuclideanLin_add_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
      apply eq_neg_of_add_eq_zero_left
      calc
        q + (exchangeOp T R).toEuclideanLin ((scatteringOp A B T).toEuclideanLin q) +
            (exchangeOp T R).toEuclideanLin (skeletonRhs A B T l)
            = q + ((exchangeOp T R).toEuclideanLin ((scatteringOp A B T).toEuclideanLin q) +
                (exchangeOp T R).toEuclideanLin (skeletonRhs A B T l)) := by abel
        _ = q + (-q) := by rw [hPi_rhs]
        _ = 0 := add_neg_cancel q
  · rintro ⟨q, hBq, hskel⟩
    have hu_rec : ((augmentedVolumeOp A B T)⁻¹).toEuclideanLin (Bᴴ.toEuclideanLin q + l) = u := by
      have hsum : Bᴴ.toEuclideanLin q + l = (augmentedVolumeOp A B T).toEuclideanLin u := by
        rw [hBq]; abel
      rw [hsum, toEuclideanLin_inv_cancel haug]
    have hSq_add_g : (scatteringOp A B T).toEuclideanLin q + skeletonRhs A B T l =
        q + ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u) := by
      have hS_eq : (scatteringOp A B T).toEuclideanLin q =
          q + ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin
            (((augmentedVolumeOp A B T)⁻¹).toEuclideanLin (Bᴴ.toEuclideanLin q))) := by
        simp only [scatteringOp, toEuclideanLin_add_apply, toEuclideanLin_one_apply,
          toEuclideanLin_smul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
      have hg_eq : skeletonRhs A B T l =
          ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin
            (((augmentedVolumeOp A B T)⁻¹).toEuclideanLin l)) := by
        simp only [skeletonRhs, toEuclideanLin_smul_apply, ← toEuclideanLin_mul_apply,
          Matrix.mul_assoc]
      rw [hS_eq, hg_eq, ← hu_rec, map_add ((augmentedVolumeOp A B T)⁻¹.toEuclideanLin),
        map_add (B.toEuclideanLin), map_add (T.toEuclideanLin), smul_add, add_assoc]
    have hPi_rel : (exchangeOp T R).toEuclideanLin
        ((scatteringOp A B T).toEuclideanLin q + skeletonRhs A B T l) = -q := by
      have h1 : q + (exchangeOp T R).toEuclideanLin ((scatteringOp A B T).toEuclideanLin q) =
          -((exchangeOp T R).toEuclideanLin (skeletonRhs A B T l)) := by
        simpa only [toEuclideanLin_add_apply, toEuclideanLin_one_apply,
          toEuclideanLin_mul_apply] using hskel
      rw [map_add]
      apply eq_neg_of_add_eq_zero_left
      calc
        (exchangeOp T R).toEuclideanLin ((scatteringOp A B T).toEuclideanLin q) +
            (exchangeOp T R).toEuclideanLin (skeletonRhs A B T l) + q
            = (q + (exchangeOp T R).toEuclideanLin ((scatteringOp A B T).toEuclideanLin q)) +
                (exchangeOp T R).toEuclideanLin (skeletonRhs A B T l) := by abel
        _ = -((exchangeOp T R).toEuclideanLin (skeletonRhs A B T l)) +
              (exchangeOp T R).toEuclideanLin (skeletonRhs A B T l) := by rw [h1]
        _ = 0 := neg_add_cancel _
    have h2PT : (2 : ℂ) • (impedanceProjector T R).toEuclideanLin q =
        -((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u) := by
      have hmul := congr_arg (exchangeOp T R).toEuclideanLin hPi_rel
      rw [← toEuclideanLin_mul_apply, exchangeOp_mul_self hT hR, toEuclideanLin_one_apply,
        hSq_add_g, map_neg, exchangeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
        toEuclideanLin_one_apply] at hmul
      have hsum : (2 : ℂ) • (impedanceProjector T R).toEuclideanLin q +
          ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u) = 0 := by
        have haux : (2 : ℂ) • (impedanceProjector T R).toEuclideanLin q +
            ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u) =
            (2 : ℂ) • (impedanceProjector T R).toEuclideanLin q - q +
              (q + ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u)) := by abel
        rw [haux]
        have hneg : (2 : ℂ) • (impedanceProjector T R).toEuclideanLin q - q =
            -(q + ((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u)) := by
          rw [hmul, neg_neg]
        rw [hneg, neg_add_cancel]
      have hneg_eq : (2 : ℂ) • (impedanceProjector T R).toEuclideanLin q =
          -(((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u)) :=
        eq_neg_of_add_eq_zero_left hsum
      rwa [← neg_smul] at hneg_eq
    let w : EuclideanSpace ℂ I_skel :=
      Complex.I • ((galerkinImpedance T R)⁻¹).toEuclideanLin (Rᴴ.toEuclideanLin q)
    have hBu_eq : B.toEuclideanLin u = R.toEuclideanLin w := by
      have hT_eq : T.toEuclideanLin (B.toEuclideanLin u) =
          T.toEuclideanLin (R.toEuclideanLin w) := by
        have hstep : (2 : ℂ) • T.toEuclideanLin (B.toEuclideanLin u) =
            (2 : ℂ) • T.toEuclideanLin (R.toEuclideanLin w) := by
          calc
            (2 : ℂ) • T.toEuclideanLin (B.toEuclideanLin u)
                = Complex.I • (-((2 : ℂ) * Complex.I) • T.toEuclideanLin (B.toEuclideanLin u)) := by
                  rw [smul_smul]
                  have hc : Complex.I * -((2 : ℂ) * Complex.I) = 2 := by
                    calc
                      Complex.I * -((2 : ℂ) * Complex.I) = -(2 : ℂ) * (Complex.I * Complex.I) := by
                        ring
                      _ = 2 := by rw [Complex.I_mul_I]; norm_num
                  rw [hc]
            _ = Complex.I • ((2 : ℂ) • (impedanceProjector T R).toEuclideanLin q) := by
                  rw [h2PT]
            _ = (2 : ℂ) • T.toEuclideanLin (R.toEuclideanLin w) := by
                  simp only [impedanceProjector, w, ← toEuclideanLin_mul_apply,
                    Matrix.mul_assoc, map_smul, smul_smul, mul_comm Complex.I]
        exact smul_right_injective _ two_ne_zero hstep
      have hfin := congr_arg T⁻¹.toEuclideanLin hT_eq
      rwa [toEuclideanLin_inv_cancel hT.isUnit, toEuclideanLin_inv_cancel hT.isUnit] at hfin
    refine ⟨⟨w, hBu_eq.symm⟩, ?_⟩
    rintro v ⟨z, hz⟩
    have hAu_l : A.toEuclideanLin u - l =
        Bᴴ.toEuclideanLin (q + Complex.I • T.toEuclideanLin (B.toEuclideanLin u)) := by
      have h1 : Bᴴ.toEuclideanLin q =
          A.toEuclideanLin u -
            Complex.I • Bᴴ.toEuclideanLin (T.toEuclideanLin (B.toEuclideanLin u)) - l := by
        simpa only [augmentedVolumeOp, toEuclideanLin_sub_apply, toEuclideanLin_smul_apply,
          ← toEuclideanLin_mul_apply, Matrix.mul_assoc] using hBq
      rw [map_add, map_smul, h1]
      abel
    have hR_orth :
        Rᴴ.toEuclideanLin (q + Complex.I • T.toEuclideanLin (B.toEuclideanLin u)) = 0 := by
      rw [hBu_eq, map_add, map_smul]
      have hRT : Rᴴ.toEuclideanLin (T.toEuclideanLin (R.toEuclideanLin w)) =
          Complex.I • Rᴴ.toEuclideanLin q := by
        rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
        change (galerkinImpedance T R).toEuclideanLin w = _
        simp only [w, map_smul, toEuclideanLin_mul_inv_cancel hL0]
      rw [hRT, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]
    rw [hAu_l, inner_toEuclideanLin_conjTranspose, Matrix.conjTranspose_conjTranspose, ← hz,
      ← inner_conj_symm, inner_toEuclideanLin_conjTranspose, hR_orth, inner_zero_left, map_zero]

/-- Inf-sup constant $\gamma_h = \inf_{\mathbf{q} \neq 0}
\|(I + \Pi S)\mathbf{q}\|_{T^{-1}} / \|\mathbf{q}\|_{T^{-1}}$ of the skeleton operator. -/
noncomputable def skeletonInfSup (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) : ℝ :=
  sInf ((fun q : EuclideanSpace ℂ I_tr ↦
    dualImpedanceNorm T ((1 + exchangeOp T R * scatteringOp A B T).toEuclideanLin q) /
      dualImpedanceNorm T q) '' {q | q ≠ 0})

/-- Bijectivity and strong $T^{-1}$-coercivity of $I + \Pi S$:
$\mathrm{Re}\langle (I + \Pi S)\mathbf{q}, T^{-1}\mathbf{q} \rangle \ge
\frac{\gamma_h^2}{2} \|\mathbf{q}\|_{T^{-1}}^2$. -/
theorem coercivity_skeleton_operator {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    (hB_inj : Function.Injective Bᴴ.mulVec)
    (hR : Function.Injective R.mulVec) (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (hA_uniq : ∀ u : EuclideanSpace ℂ I_vol,
      B.toEuclideanLin u ∈ LinearMap.range R.toEuclideanLin →
      (∀ v : EuclideanSpace ℂ I_vol,
        B.toEuclideanLin v ∈ LinearMap.range R.toEuclideanLin →
        ⟪v, A.toEuclideanLin u⟫_ℂ = 0) → u = 0) :
    IsUnit (1 + exchangeOp T R * scatteringOp A B T) ∧
      ∀ q : EuclideanSpace ℂ I_tr,
        (skeletonInfSup A B R T) ^ 2 / 2 * dualImpedanceNorm T q ^ 2 ≤
          RCLike.re ⟪(1 + exchangeOp T R * scatteringOp A B T).toEuclideanLin q,
            T⁻¹.toEuclideanLin q⟫_ℂ := by
  let M : Matrix I_tr I_tr ℂ := 1 + exchangeOp T R * scatteringOp A B T
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨q₀, hq₀_ne, hq₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let q : EuclideanSpace ℂ I_tr := WithLp.toLp 2 q₀
    have hq_ne : q ≠ 0 := fun h ↦ hq₀_ne (congr_arg WithLp.ofLp h)
    have hMq : M.toEuclideanLin q = 0 := WithLp.ofLp_injective 2 hq₀_ker
    let u := ((augmentedVolumeOp A B T)⁻¹ * Bᴴ).toEuclideanLin q
    have hBq : Bᴴ.toEuclideanLin q = (augmentedVolumeOp A B T).toEuclideanLin u - 0 := by
      simp only [u, toEuclideanLin_mul_apply, toEuclideanLin_mul_inv_cancel haug, sub_zero]
    have hg0 : -((exchangeOp T R).toEuclideanLin (skeletonRhs A B T 0)) = 0 := by
      simp [skeletonRhs]
    obtain ⟨hu_range, hu_var⟩ := (skeleton_formulation_iff hT hR haug 0 u).mpr
      ⟨q, hBq, by rw [hg0]; exact hMq⟩
    have hu0 : u = 0 := hA_uniq u hu_range fun v hv ↦ by simpa using hu_var v hv
    have hBq0 : Bᴴ.toEuclideanLin q = 0 := by
      rw [hu0, map_zero, sub_zero] at hBq
      exact hBq
    exact hq_ne (WithLp.ofLp_injective 2 (hB_inj (by simpa using congr_arg WithLp.ofLp hBq0)))
  refine ⟨hM_unit, fun q ↦ ?_⟩
  by_cases hq : q = 0
  · simp [hq, dualImpedanceNorm_def]
  · let Cq := (exchangeOp T R * scatteringOp A B T).toEuclideanLin q
    have hCq_norm : dualImpedanceNorm T Cq ≤ dualImpedanceNorm T q := by
      dsimp only [Cq]
      rw [toEuclideanLin_mul_apply, dualImpedanceNorm_exchangeOp hT hR]
      exact dualImpedanceNorm_scatteringOp_le hT haug hA_diss q
    have hMq_eq : M.toEuclideanLin q = q + Cq := by
      simp only [M, Cq, toEuclideanLin_add_apply, toEuclideanLin_one_apply]
    have hexpand : dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 =
        dualImpedanceNorm T q ^ 2 + 2 * RCLike.re ⟪Cq, T⁻¹.toEuclideanLin q⟫_ℂ +
          dualImpedanceNorm T Cq ^ 2 := by
      rw [hMq_eq, sq_dualImpedanceNorm hT, sq_dualImpedanceNorm hT, sq_dualImpedanceNorm hT,
        map_add (T⁻¹.toEuclideanLin), inner_add_left, inner_add_right, inner_add_right,
        map_add, map_add, map_add]
      have hsym : RCLike.re ⟪q, T⁻¹.toEuclideanLin Cq⟫_ℂ =
          RCLike.re ⟪Cq, T⁻¹.toEuclideanLin q⟫_ℂ := by
        rw [inner_toEuclideanLin_conjTranspose, hT.inv.isHermitian.eq,
          ← inner_conj_symm Cq (T⁻¹.toEuclideanLin q), RCLike.conj_re]
      linarith
    have hre_ge : dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 / 2 ≤
        RCLike.re ⟪M.toEuclideanLin q, T⁻¹.toEuclideanLin q⟫_ℂ := by
      have h1 : RCLike.re ⟪M.toEuclideanLin q, T⁻¹.toEuclideanLin q⟫_ℂ =
          dualImpedanceNorm T q ^ 2 + RCLike.re ⟪Cq, T⁻¹.toEuclideanLin q⟫_ℂ := by
        rw [hMq_eq, inner_add_left, map_add, sq_dualImpedanceNorm hT]
      have hCq_sq : dualImpedanceNorm T Cq ^ 2 ≤ dualImpedanceNorm T q ^ 2 := by
        have h0a : 0 ≤ dualImpedanceNorm T Cq := T⁻¹.energyNorm_nonneg _
        have h0b : 0 ≤ dualImpedanceNorm T q := T⁻¹.energyNorm_nonneg _
        nlinarith
      linarith
    have hq_pos : 0 < dualImpedanceNorm T q := by
      have hne : dualImpedanceNorm T q ≠ 0 := by
        rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
      exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg q) hne.symm
    have hinf_le : skeletonInfSup A B R T ≤
        dualImpedanceNorm T (M.toEuclideanLin q) / dualImpedanceNorm T q := by
      refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
      rintro _ ⟨z, _, rfl⟩
      exact div_nonneg (T⁻¹.energyNorm_nonneg _) (T⁻¹.energyNorm_nonneg _)
    have hinf_nonneg : 0 ≤ skeletonInfSup A B R T := by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨z, _, rfl⟩
      exact div_nonneg (T⁻¹.energyNorm_nonneg _) (T⁻¹.energyNorm_nonneg _)
    have hgamma_mul : skeletonInfSup A B R T * dualImpedanceNorm T q ≤
        dualImpedanceNorm T (M.toEuclideanLin q) :=
      (le_div_iff₀ hq_pos).mp hinf_le
    have hgamma_sq : (skeletonInfSup A B R T) ^ 2 * dualImpedanceNorm T q ^ 2 ≤
        dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 := by
      have hprod := mul_self_le_mul_self
        (mul_nonneg hinf_nonneg hq_pos.le) hgamma_mul
      linarith [show (skeletonInfSup A B R T * dualImpedanceNorm T q) *
        (skeletonInfSup A B R T * dualImpedanceNorm T q) =
        (skeletonInfSup A B R T) ^ 2 * dualImpedanceNorm T q ^ 2 by ring,
        show dualImpedanceNorm T (M.toEuclideanLin q) *
        dualImpedanceNorm T (M.toEuclideanLin q) =
        dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 by ring]
    linarith

end SkeletonProblem

section ExactRichardson

variable {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
  [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel]

/-- Exact Richardson iteration $\mathbf{q}^{(n+1)} = (1 - \alpha)\mathbf{q}^{(n)} -
\alpha \Pi S \mathbf{q}^{(n)} + \alpha \mathbf{g}$ starting from $\mathbf{q}^{(0)} = 0$. -/
noncomputable def exactRichardsonSeq (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (l : EuclideanSpace ℂ I_vol)
    (α : ℝ) : ℕ → EuclideanSpace ℂ I_tr
  | 0 => 0
  | n + 1 =>
      let q := exactRichardsonSeq A B R T l α n
      ((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
        (α : ℂ) • (exchangeOp T R * scatteringOp A B T)).toEuclideanLin q +
        (α : ℂ) • skeletonRhs A B T l

/-- Decomposed exact Richardson iteration computing $\mathbf{p}^{(n+1)} =
(R^* T R)^{-1} R^* S \mathbf{q}^{(n)}$ and updating $\mathbf{q}^{(n+1)}$ explicitly. -/
noncomputable def decomposedRichardsonSeq (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (l : EuclideanSpace ℂ I_vol)
    (α : ℝ) : ℕ → EuclideanSpace ℂ I_skel × EuclideanSpace ℂ I_tr
  | 0 => (0, 0)
  | n + 1 =>
      let q := (decomposedRichardsonSeq A B R T l α n).2
      let p := ((galerkinImpedance T R)⁻¹ * Rᴴ * scatteringOp A B T).toEuclideanLin q
      let q_next := (((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) +
        (α : ℂ) • scatteringOp A B T)).toEuclideanLin q -
        ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin p + (α : ℂ) • skeletonRhs A B T l
      (p, q_next)

/-- Exact equivalence between the decomposed Richardson iteration and the skeleton Richardson
iteration for all $n \in \mathbb{N}$. -/
theorem decomposedRichardsonSeq_snd_eq_exactRichardsonSeq (A : Matrix I_vol I_vol ℂ)
    (B : Matrix I_tr I_vol ℂ) (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (n : ℕ) :
    (decomposedRichardsonSeq A B R T l α n).2 = exactRichardsonSeq A B R T l α n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [decomposedRichardsonSeq, exactRichardsonSeq, ih]
    set q := exactRichardsonSeq A B R T l α n
    have hTRp : ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
        (((galerkinImpedance T R)⁻¹ * Rᴴ * scatteringOp A B T).toEuclideanLin q) =
        ((α : ℂ) • ((2 : ℂ) • impedanceProjector T R * scatteringOp A B T)).toEuclideanLin q := by
      simp only [impedanceProjector, Matrix.smul_mul, toEuclideanLin_smul_apply,
        ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
      rw [smul_smul, mul_comm (2 : ℂ) (α : ℂ)]
    rw [hTRp]
    simp only [exchangeOp, Matrix.sub_mul, Matrix.one_mul, smul_sub,
      toEuclideanLin_sub_apply, toEuclideanLin_add_apply, toEuclideanLin_smul_apply]
    abel_nf

/-- Continuity modulus $\rho = \sup_{\mathbf{q} \neq 0}
\|((1-\alpha)\mathrm{Id} - \alpha \Pi S)\mathbf{q}\|_{T^{-1}} / \|\mathbf{q}\|_{T^{-1}}$
of the Richardson iteration operator in the $T^{-1}$-norm. -/
noncomputable def richardsonContractionModulus (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (α : ℝ) : ℝ :=
  sSup ((fun q : EuclideanSpace ℂ I_tr ↦
    dualImpedanceNorm T (((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
      (α : ℂ) • (exchangeOp T R * scatteringOp A B T)).toEuclideanLin q) /
      dualImpedanceNorm T q) '' {q | q ≠ 0})

/-- Pointwise operator bound $\|((1 - \alpha)\mathrm{Id} - \alpha \Pi S)\mathbf{q}\|_{T^{-1}}
\le \rho \|\mathbf{q}\|_{T^{-1}}$. -/
theorem dualImpedanceNorm_richardsonOp_le {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    (hR : Function.Injective R.mulVec) (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (α : ℝ) (q : EuclideanSpace ℂ I_tr) :
    dualImpedanceNorm T (((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
      (α : ℂ) • (exchangeOp T R * scatteringOp A B T)).toEuclideanLin q) ≤
      richardsonContractionModulus A B R T α * dualImpedanceNorm T q := by
  by_cases hq : q = 0
  · simp [hq, dualImpedanceNorm_def]
  · let Op := (1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
      (α : ℂ) • (exchangeOp T R * scatteringOp A B T)
    have hq_pos : 0 < dualImpedanceNorm T q := by
      have hne : dualImpedanceNorm T q ≠ 0 := by
        rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
      exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg q) hne.symm
    have hpt : ∀ z : EuclideanSpace ℂ I_tr,
        dualImpedanceNorm T (Op.toEuclideanLin z) ≤ (|1 - α| + |α|) * dualImpedanceNorm T z := by
      intro z
      have hsplit : Op.toEuclideanLin z =
          (1 - (α : ℂ)) • z +
            (-(α : ℂ)) • ((exchangeOp T R * scatteringOp A B T).toEuclideanLin z) := by
        dsimp only [Op]
        rw [toEuclideanLin_sub_apply, toEuclideanLin_smul_apply, toEuclideanLin_smul_apply,
          toEuclideanLin_one_apply, sub_eq_add_neg, neg_smul]
      calc
        dualImpedanceNorm T (Op.toEuclideanLin z)
            ≤ T⁻¹.energyNorm ((1 - (α : ℂ)) • z) +
                T⁻¹.energyNorm
                  ((-(α : ℂ)) • ((exchangeOp T R * scatteringOp A B T).toEuclideanLin z)) := by
              rw [dualImpedanceNorm_def, hsplit]
              exact T⁻¹.energyNorm_add_le hT.inv _ _
        _ = ‖1 - (α : ℂ)‖ * dualImpedanceNorm T z +
              ‖-(α : ℂ)‖ *
                dualImpedanceNorm T ((exchangeOp T R * scatteringOp A B T).toEuclideanLin z) := by
              rw [T⁻¹.energyNorm_smul hT.inv, T⁻¹.energyNorm_smul hT.inv,
                ← dualImpedanceNorm_def, ← dualImpedanceNorm_def]
        _ ≤ |1 - α| * dualImpedanceNorm T z + |α| * dualImpedanceNorm T z := by
              have h1 : ‖1 - (α : ℂ)‖ = |1 - α| := by
                rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
                  Complex.norm_real, Real.norm_eq_abs]
              have h2 : ‖-(α : ℂ)‖ = |α| := by
                rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
              have h3 : dualImpedanceNorm T
                  ((exchangeOp T R * scatteringOp A B T).toEuclideanLin z) ≤
                    dualImpedanceNorm T z := by
                rw [toEuclideanLin_mul_apply, dualImpedanceNorm_exchangeOp hT hR]
                exact dualImpedanceNorm_scatteringOp_le hT haug hA_diss z
              rw [h1, h2]
              gcongr
        _ = (|1 - α| + |α|) * dualImpedanceNorm T z := by ring
    have hbdd : BddAbove ((fun z : EuclideanSpace ℂ I_tr ↦
        dualImpedanceNorm T (Op.toEuclideanLin z) / dualImpedanceNorm T z) '' {z | z ≠ 0}) := by
      refine ⟨|1 - α| + |α|, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz_pos : 0 < dualImpedanceNorm T z := by
        have hne : dualImpedanceNorm T z ≠ 0 := by
          rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
        exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg z) hne.symm
      exact (div_le_iff₀ hz_pos).mpr (hpt z)
    have hle_sup : dualImpedanceNorm T (Op.toEuclideanLin q) / dualImpedanceNorm T q ≤
        richardsonContractionModulus A B R T α :=
      le_csSup hbdd ⟨q, hq, rfl⟩
    exact (div_le_iff₀ hq_pos).mp hle_sup

/-- Sharp contraction bound $\rho \le \sqrt{1 - \alpha(1-\alpha)\gamma_h^2} \le
1 - \frac{1}{2}\alpha(1-\alpha)\gamma_h^2$ for exact Richardson iteration with
$\alpha \in (0, 1)$. -/
theorem richardsonContractionModulus_le_sqrt [Nonempty I_tr] {A : Matrix I_vol I_vol ℂ}
    {B : Matrix I_tr I_vol ℂ} {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ}
    (hT : T.PosDef) (hR : Function.Injective R.mulVec) (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ richardsonContractionModulus A B R T α ∧
      richardsonContractionModulus A B R T α ≤
        Real.sqrt (1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2) ∧
      Real.sqrt (1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2) ≤
        1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2 / 2 := by
  let M : Matrix I_tr I_tr ℂ := 1 + exchangeOp T R * scatteringOp A B T
  let Op : Matrix I_tr I_tr ℂ := (1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
    (α : ℂ) • (exchangeOp T R * scatteringOp A B T)
  have hnonempty : ({q : EuclideanSpace ℂ I_tr | q ≠ 0}).Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty I_tr›
    refine ⟨EuclideanSpace.single i₀ 1, ?_⟩
    intro h0
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) i₀
    simp at h1
  have hgamma_nonneg : 0 ≤ skeletonInfSup A B R T := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact div_nonneg (T⁻¹.energyNorm_nonneg _) (T⁻¹.energyNorm_nonneg _)
  have hpt_sq : ∀ q : EuclideanSpace ℂ I_tr, q ≠ 0 →
      dualImpedanceNorm T (Op.toEuclideanLin q) ^ 2 ≤
        (1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2) * dualImpedanceNorm T q ^ 2 := by
    intro q hq
    let Cq := (exchangeOp T R * scatteringOp A B T).toEuclideanLin q
    have hCq_norm : dualImpedanceNorm T Cq ≤ dualImpedanceNorm T q := by
      dsimp only [Cq]
      rw [toEuclideanLin_mul_apply, dualImpedanceNorm_exchangeOp hT hR]
      exact dualImpedanceNorm_scatteringOp_le hT haug hA_diss q
    have hOpq : Op.toEuclideanLin q = q - (α : ℂ) • M.toEuclideanLin q := by
      simp only [Op, M, toEuclideanLin_sub_apply, toEuclideanLin_add_apply,
        toEuclideanLin_smul_apply, toEuclideanLin_one_apply, smul_add]
      module
    have hexpand : dualImpedanceNorm T (Op.toEuclideanLin q) ^ 2 =
        dualImpedanceNorm T q ^ 2 -
          2 * α * RCLike.re ⟪M.toEuclideanLin q, T⁻¹.toEuclideanLin q⟫_ℂ +
          α ^ 2 * dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 := by
      rw [hOpq, sq_dualImpedanceNorm hT, sq_dualImpedanceNorm hT, sq_dualImpedanceNorm hT,
        sub_eq_add_neg, map_add (T⁻¹.toEuclideanLin), map_neg (T⁻¹.toEuclideanLin),
        inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_neg_left, inner_neg_right, map_smul, inner_smul_left, inner_smul_right,
        map_add, map_neg, RCLike.re_to_complex, Complex.conj_ofReal,
        Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hsym : (⟪q, T⁻¹.toEuclideanLin (M.toEuclideanLin q)⟫_ℂ).re =
          (⟪M.toEuclideanLin q, T⁻¹.toEuclideanLin q⟫_ℂ).re := by
        rw [inner_toEuclideanLin_conjTranspose, hT.inv.isHermitian.eq,
          ← inner_conj_symm (M.toEuclideanLin q) (T⁻¹.toEuclideanLin q), Complex.conj_re]
      rw [hsym]
      ring
    have hre_ge : dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 / 2 ≤
        RCLike.re ⟪M.toEuclideanLin q, T⁻¹.toEuclideanLin q⟫_ℂ := by
      have hMq_eq : M.toEuclideanLin q = q + Cq := by
        simp only [M, Cq, toEuclideanLin_add_apply, toEuclideanLin_one_apply]
      have hM_sq : dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 =
          dualImpedanceNorm T q ^ 2 + 2 * RCLike.re ⟪Cq, T⁻¹.toEuclideanLin q⟫_ℂ +
            dualImpedanceNorm T Cq ^ 2 := by
        rw [hMq_eq, sq_dualImpedanceNorm hT, sq_dualImpedanceNorm hT, sq_dualImpedanceNorm hT,
          map_add (T⁻¹.toEuclideanLin), inner_add_left, inner_add_right, inner_add_right,
          map_add, map_add, map_add]
        have hsym : RCLike.re ⟪q, T⁻¹.toEuclideanLin Cq⟫_ℂ =
            RCLike.re ⟪Cq, T⁻¹.toEuclideanLin q⟫_ℂ := by
          rw [inner_toEuclideanLin_conjTranspose, hT.inv.isHermitian.eq,
            ← inner_conj_symm Cq (T⁻¹.toEuclideanLin q), RCLike.conj_re]
        linarith
      have h1 : RCLike.re ⟪M.toEuclideanLin q, T⁻¹.toEuclideanLin q⟫_ℂ =
          dualImpedanceNorm T q ^ 2 + RCLike.re ⟪Cq, T⁻¹.toEuclideanLin q⟫_ℂ := by
        rw [hMq_eq, inner_add_left, map_add, sq_dualImpedanceNorm hT]
      have hCq_sq : dualImpedanceNorm T Cq ^ 2 ≤ dualImpedanceNorm T q ^ 2 := by
        have h0a : 0 ≤ dualImpedanceNorm T Cq := T⁻¹.energyNorm_nonneg _
        have h0b : 0 ≤ dualImpedanceNorm T q := T⁻¹.energyNorm_nonneg _
        nlinarith
      linarith
    have hq_pos : 0 < dualImpedanceNorm T q := by
      have hne : dualImpedanceNorm T q ≠ 0 := by
        rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
      exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg q) hne.symm
    have hinf_le : skeletonInfSup A B R T ≤
        dualImpedanceNorm T (M.toEuclideanLin q) / dualImpedanceNorm T q := by
      refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
      rintro _ ⟨z, _, rfl⟩
      exact div_nonneg (T⁻¹.energyNorm_nonneg _) (T⁻¹.energyNorm_nonneg _)
    have hgamma_mul : skeletonInfSup A B R T * dualImpedanceNorm T q ≤
        dualImpedanceNorm T (M.toEuclideanLin q) :=
      (le_div_iff₀ hq_pos).mp hinf_le
    have hgamma_sq : (skeletonInfSup A B R T) ^ 2 * dualImpedanceNorm T q ^ 2 ≤
        dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 := by
      have hprod := mul_self_le_mul_self (mul_nonneg hgamma_nonneg hq_pos.le) hgamma_mul
      linarith [show (skeletonInfSup A B R T * dualImpedanceNorm T q) *
        (skeletonInfSup A B R T * dualImpedanceNorm T q) =
        (skeletonInfSup A B R T) ^ 2 * dualImpedanceNorm T q ^ 2 by ring,
        show dualImpedanceNorm T (M.toEuclideanLin q) *
        dualImpedanceNorm T (M.toEuclideanLin q) =
        dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 by ring]
    have hstep1 : dualImpedanceNorm T (Op.toEuclideanLin q) ^ 2 ≤
        dualImpedanceNorm T q ^ 2 - α * (1 - α) * dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 := by
      have hα_pos : 0 ≤ 2 * α := by linarith
      have hmul := mul_le_mul_of_nonneg_left hre_ge hα_pos
      linarith [show α ^ 2 * dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 -
        2 * α * (dualImpedanceNorm T (M.toEuclideanLin q) ^ 2 / 2) =
        -(α * (1 - α) * dualImpedanceNorm T (M.toEuclideanLin q) ^ 2) by ring]
    have hα1m : 0 ≤ α * (1 - α) := mul_nonneg hα0.le (sub_nonneg.mpr hα1.le)
    have hstep2 := mul_le_mul_of_nonneg_left hgamma_sq hα1m
    linarith [show (1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2) * dualImpedanceNorm T q ^ 2 =
      dualImpedanceNorm T q ^ 2 -
        α * (1 - α) * ((skeletonInfSup A B R T) ^ 2 * dualImpedanceNorm T q ^ 2) by ring]
  have h1m_nonneg : 0 ≤ 1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2 := by
    obtain ⟨q₀, hq₀⟩ := hnonempty
    have hq₀_pos : 0 < dualImpedanceNorm T q₀ := by
      have hne : dualImpedanceNorm T q₀ ≠ 0 := by
        rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
      exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg q₀) hne.symm
    have h0 : 0 ≤ dualImpedanceNorm T (Op.toEuclideanLin q₀) ^ 2 := sq_nonneg _
    have hle := hpt_sq q₀ hq₀
    nlinarith [sq_pos_of_pos hq₀_pos]
  have hsup_nonneg : 0 ≤ richardsonContractionModulus A B R T α := by
    obtain ⟨q₀, hq₀⟩ := hnonempty
    have hbdd : BddAbove ((fun z : EuclideanSpace ℂ I_tr ↦
        dualImpedanceNorm T (Op.toEuclideanLin z) / dualImpedanceNorm T z) '' {z | z ≠ 0}) := by
      refine ⟨Real.sqrt (1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz_pos : 0 < dualImpedanceNorm T z := by
        have hne : dualImpedanceNorm T z ≠ 0 := by
          rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
        exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg z) hne.symm
      rw [div_le_iff₀ hz_pos, dualImpedanceNorm_def, ← Real.sqrt_sq (T⁻¹.energyNorm_nonneg _),
        ← Real.sqrt_sq hz_pos.le, ← Real.sqrt_mul h1m_nonneg]
      exact Real.sqrt_le_sqrt (hpt_sq z hz)
    exact (div_nonneg (T⁻¹.energyNorm_nonneg _) (T⁻¹.energyNorm_nonneg _)).trans
      (le_csSup hbdd ⟨q₀, hq₀, rfl⟩)
  have hsup_le : richardsonContractionModulus A B R T α ≤
      Real.sqrt (1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2) := by
    refine csSup_le (hnonempty.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_pos : 0 < dualImpedanceNorm T z := by
      have hne : dualImpedanceNorm T z ≠ 0 := by
        rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
      exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg z) hne.symm
    rw [div_le_iff₀ hz_pos, dualImpedanceNorm_def, ← Real.sqrt_sq (T⁻¹.energyNorm_nonneg _),
      ← Real.sqrt_sq hz_pos.le, ← Real.sqrt_mul h1m_nonneg]
    exact Real.sqrt_le_sqrt (hpt_sq z hz)
  have hsqrt_le : Real.sqrt (1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2) ≤
      1 - α * (1 - α) * (skeletonInfSup A B R T) ^ 2 / 2 := by
    set t := α * (1 - α) * (skeletonInfSup A B R T) ^ 2
    have hnonneg_rhs : 0 ≤ 1 - t / 2 := by linarith
    rw [← Real.sqrt_sq hnonneg_rhs]
    have hsq_ge : 1 - t ≤ (1 - t / 2) ^ 2 := by
      have hpos : 0 ≤ t ^ 2 / 4 := by positivity
      linarith [show (1 - t / 2) ^ 2 = 1 - t + t ^ 2 / 4 by ring]
    exact Real.sqrt_le_sqrt hsq_ge
  exact ⟨hsup_nonneg, hsup_le, hsqrt_le⟩

end ExactRichardson

end Papers.arxiv_2401_03073
