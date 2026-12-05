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

public import Papers.arxiv_2401_03073.SkeletonFormulation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Analysis.Matrix.Order

/-!
# Preconditioned Conjugate Gradient Approximation and Coupled Error Recursion

Preconditioned Conjugate Gradient ($\mathrm{PCG}_k$) approximation of the non-local exchange solve
$(R^* T R)^{-1} \mathbf{b}$ with preconditioner $P$, its affine Krylov minimization property,
Chebyshev energy-norm contraction bound, the approximate Richardson iteration with initial-guess
recycling, and the coupled one-step error bounds.

## Main declarations

- `Papers.arxiv_2401_03073.splitPrecondGalerkinOp`, `Papers.arxiv_2401_03073.pcgIterate`,
  `Papers.arxiv_2401_03073.pcgContractionFactor`.
- `Papers.arxiv_2401_03073.posDef_splitPrecondGalerkinOp`,
  `Papers.arxiv_2401_03073.energyNorm_splitPrecondGalerkinOp`,
  `Papers.arxiv_2401_03073.pcgIterate_sub_mem_krylovSubspace`,
  `Papers.arxiv_2401_03073.isLeast_energyNorm_pcgIterate_sub`,
  `Papers.arxiv_2401_03073.energyNorm_pcgIterate_sub_le_chebyshev`.
- `Papers.arxiv_2401_03073.approxRichardsonSeq`,
  `Papers.arxiv_2401_03073.exactPcgTarget`,
  `Papers.arxiv_2401_03073.approxRichardsonSeq_rearranged`,
  `Papers.arxiv_2401_03073.dualImpedanceNorm_TR_eq_galerkinImpedance_energyNorm`,
  `Papers.arxiv_2401_03073.galerkinImpedance_energyNorm_solve_le`,
  `Papers.arxiv_2401_03073.pcg_error_step_bound`,
  `Papers.arxiv_2401_03073.approxRichardson_diff_bound`.

## Source correspondence

- `draft.tex` (`arXiv:2401.03073v1`):
  - Section 5 (Eqs. (18)–(20)): `splitPrecondGalerkinOp`,
    `pcgIterate`, `pcgIterate_sub_mem_krylovSubspace`, `isLeast_energyNorm_pcgIterate_sub`,
    `approxRichardsonSeq`.
  - Section 7 (Eqs. (21)–(25)): `pcgContractionFactor`, `energyNorm_pcgIterate_sub_le_chebyshev`,
    `exactPcgTarget`, `approxRichardsonSeq_rearranged`,
    `dualImpedanceNorm_TR_eq_galerkinImpedance_energyNorm`,
    `galerkinImpedance_energyNorm_solve_le`, `pcg_error_step_bound`,
    `approxRichardson_diff_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03073

open scoped Matrix InnerProductSpace MatrixOrder ComplexConjugate ComplexOrder
  Matrix.Norms.L2Operator

section MatrixHelpers

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (X : Matrix m n ℂ) (Y : Matrix n p ℂ) (v : EuclideanSpace ℂ p) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec])

private lemma toEuclideanLin_add_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    (X + Y).toEuclideanLin v = X.toEuclideanLin v + Y.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (X + Y) *ᵥ v.ofLp = X *ᵥ v.ofLp + Y *ᵥ v.ofLp; rw [Matrix.add_mulVec])

private lemma toEuclideanLin_sub_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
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

private lemma map_krylovSubspace_intertwine {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] {ψ : V →ₗ[ℂ] W} {f : Module.End ℂ V} {g : Module.End ℂ W}
    (hψ : ψ ∘ₗ f = g ∘ₗ ψ) (v : V) (k : ℕ) :
    (f.krylovSubspace v k).map ψ = g.krylovSubspace (ψ v) k := by
  have hpow : ∀ j : ℕ, ψ ((f ^ j) v) = (g ^ j) (ψ v) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      exact LinearMap.congr_fun hψ ((f ^ j) v)
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hy⟩ ↦ ⟨j, hj, (hpow j).symm.trans hy⟩,
    fun ⟨j, hj, hy⟩ ↦ ⟨(f ^ j) v, ⟨j, hj, rfl⟩, (hpow j).trans hy⟩⟩

end MatrixHelpers

section PreconditionedCG

variable {I_skel : Type*} [Fintype I_skel] [DecidableEq I_skel]

private lemma isUnit_cfc_sqrt_of_posDef {P : Matrix I_skel I_skel ℂ} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P) := by
  have hSP_sq : CFC.sqrt P * CFC.sqrt P = P := by
    rw [← sq, CFC.sq_sqrt P hP.posSemidef.nonneg]
  exact isUnit_iff_exists_inv.mpr ⟨CFC.sqrt P * P⁻¹, by
    rw [← Matrix.mul_assoc, hSP_sq,
      Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)]⟩

private lemma cfc_sqrt_mul_inv {P : Matrix I_skel I_skel ℂ} (hP : P.PosDef) :
    CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt P)
    ((CFC.sqrt P).isUnit_iff_isUnit_det.mp (isUnit_cfc_sqrt_of_posDef hP))

/-- Split-preconditioned operator $P^{1/2} L_0 P^{1/2}$ associated with a Hermitian positive
definite preconditioner $P > 0$. -/
noncomputable def splitPrecondGalerkinOp (L₀ P : Matrix I_skel I_skel ℂ) :
    Matrix I_skel I_skel ℂ :=
  CFC.sqrt P * L₀ * CFC.sqrt P

/-- Positive definiteness of $P^{1/2} L_0 P^{1/2}$ whenever $L_0 > 0$ and $P > 0$. -/
theorem posDef_splitPrecondGalerkinOp {L₀ P : Matrix I_skel I_skel ℂ}
    (hL₀ : L₀.PosDef) (hP : P.PosDef) :
    (splitPrecondGalerkinOp L₀ P).PosDef := by
  have hSP_unit := isUnit_cfc_sqrt_of_posDef hP
  have hSP_herm : (CFC.sqrt P).IsHermitian := by simpa using (CFC.sqrt_nonneg P).1
  have heq : splitPrecondGalerkinOp L₀ P = (CFC.sqrt P)ᴴ * L₀ * CFC.sqrt P := by
    rw [hSP_herm.eq]; rfl
  rw [heq]
  exact hL₀.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hSP_unit)

private lemma splitPrecondGalerkinOp_inv_toEuclideanLin {L₀ P : Matrix I_skel I_skel ℂ}
    (hL₀ : L₀.PosDef) (hP : P.PosDef) (b : EuclideanSpace ℂ I_skel) :
    (splitPrecondGalerkinOp L₀ P)⁻¹.toEuclideanLin ((CFC.sqrt P).toEuclideanLin b) =
      (CFC.sqrt P)⁻¹.toEuclideanLin (L₀⁻¹.toEuclideanLin b) := by
  let SP := CFC.sqrt P
  have hAP_eq : splitPrecondGalerkinOp L₀ P = SP * L₀ * SP := rfl
  have hAP := posDef_splitPrecondGalerkinOp hL₀ hP
  have hmat_bP : SP * L₀ * SP * (SP⁻¹ * L₀⁻¹) = SP := by
    calc SP * L₀ * SP * (SP⁻¹ * L₀⁻¹) = SP * (L₀ * ((SP * SP⁻¹) * L₀⁻¹)) := by
          simp only [Matrix.mul_assoc]
      _ = SP * (L₀ * L₀⁻¹) := by rw [cfc_sqrt_mul_inv hP, Matrix.one_mul]
      _ = SP * 1 := by rw [Matrix.mul_nonsing_inv L₀ (L₀.isUnit_iff_isUnit_det.mp hL₀.isUnit)]
      _ = SP := Matrix.mul_one _
  have hbP_eq : SP.toEuclideanLin b =
      (splitPrecondGalerkinOp L₀ P).toEuclideanLin
        (SP⁻¹.toEuclideanLin (L₀⁻¹.toEuclideanLin b)) := by
    simp only [hAP_eq, ← toEuclideanLin_mul_apply, hmat_bP]
  rw [hbP_eq, toEuclideanLin_inv_cancel hAP.isUnit]

/-- Energy norm identity $\|y\|_{P^{1/2} L_0 P^{1/2}} = \|P^{1/2} y\|_{L_0}$. -/
theorem energyNorm_splitPrecondGalerkinOp (L₀ P : Matrix I_skel I_skel ℂ)
    (y : EuclideanSpace ℂ I_skel) :
    (splitPrecondGalerkinOp L₀ P).energyNorm y =
      L₀.energyNorm ((CFC.sqrt P).toEuclideanLin y) := by
  have hSP_herm : (CFC.sqrt P).IsHermitian := by simpa using (CFC.sqrt_nonneg P).1
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def]
  congr 2
  simp only [splitPrecondGalerkinOp, toEuclideanLin_mul_apply]
  rw [inner_toEuclideanLin_conjTranspose, hSP_herm.eq]

/-- $k$-th Preconditioned Conjugate Gradient iterate $\mathrm{PCG}_k(\mathbf{x}_0, \mathbf{b})$
for solving $L_0 \mathbf{x} = \mathbf{b}$ with Hermitian positive definite preconditioner $P$. -/
noncomputable def pcgIterate (L₀ P : Matrix I_skel I_skel ℂ)
    (b x₀ : EuclideanSpace ℂ I_skel) (k : ℕ) : EuclideanSpace ℂ I_skel :=
  (CFC.sqrt P).toEuclideanLin
    ((splitPrecondGalerkinOp L₀ P).cgIterate
      ((CFC.sqrt P).toEuclideanLin b) ((CFC.sqrt P)⁻¹.toEuclideanLin x₀) k)

lemma pcgIterate_def (L₀ P : Matrix I_skel I_skel ℂ)
    (b x₀ : EuclideanSpace ℂ I_skel) (k : ℕ) :
    pcgIterate L₀ P b x₀ k =
      (CFC.sqrt P).toEuclideanLin
        ((splitPrecondGalerkinOp L₀ P).cgIterate
          ((CFC.sqrt P).toEuclideanLin b) ((CFC.sqrt P)⁻¹.toEuclideanLin x₀) k) := rfl

/-- Chebyshev CG error factor $\epsilon = 2 \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}
\right)^k$ with $\kappa = \mathrm{cond}_2(P^{1/2} L_0 P^{1/2})$. -/
noncomputable def pcgContractionFactor (L₀ P : Matrix I_skel I_skel ℂ) (k : ℕ) : ℝ :=
  2 * ((Real.sqrt (splitPrecondGalerkinOp L₀ P).l2CondNumber - 1) /
    (Real.sqrt (splitPrecondGalerkinOp L₀ P).l2CondNumber + 1)) ^ k

lemma pcgContractionFactor_def (L₀ P : Matrix I_skel I_skel ℂ) (k : ℕ) :
    pcgContractionFactor L₀ P k =
      2 * ((Real.sqrt (splitPrecondGalerkinOp L₀ P).l2CondNumber - 1) /
        (Real.sqrt (splitPrecondGalerkinOp L₀ P).l2CondNumber + 1)) ^ k := rfl

/-- The PCG increment $\mathrm{PCG}_k(\mathbf{x}_0, \mathbf{b}) - \mathbf{x}_0$ lies in the
order-$k$ preconditioned Krylov subspace $\mathscr{K}_k(P L_0, P(\mathbf{b} - L_0\mathbf{x}_0))$. -/
theorem pcgIterate_sub_mem_krylovSubspace {L₀ P : Matrix I_skel I_skel ℂ}
    (hL₀ : L₀.PosDef) (hP : P.PosDef) (b x₀ : EuclideanSpace ℂ I_skel) (k : ℕ) :
    pcgIterate L₀ P b x₀ k - x₀ ∈
      Module.End.krylovSubspace (P * L₀).toEuclideanLin
        (P.toEuclideanLin (b - L₀.toEuclideanLin x₀)) k := by
  let SP := CFC.sqrt P
  let AP := splitPrecondGalerkinOp L₀ P
  have hSP_unit : IsUnit SP := isUnit_cfc_sqrt_of_posDef hP
  have hSP_sq : SP * SP = P := by rw [← sq, CFC.sq_sqrt P hP.posSemidef.nonneg]
  have hSP_cancel : ∀ v, SP.toEuclideanLin (SP⁻¹.toEuclideanLin v) = v :=
    toEuclideanLin_mul_inv_cancel hSP_unit
  have hAP_eq : AP = SP * L₀ * SP := rfl
  have hAP := posDef_splitPrecondGalerkinOp hL₀ hP
  let bP := SP.toEuclideanLin b
  let y₀ := SP⁻¹.toEuclideanLin x₀
  have hsub_eq : pcgIterate L₀ P b x₀ k - x₀ =
      SP.toEuclideanLin (AP.cgIterate bP y₀ k - y₀) := by
    rw [pcgIterate, map_sub, hSP_cancel]
  have hintertwine : SP.toEuclideanLin ∘ₗ AP.toEuclideanLin =
      (P * L₀).toEuclideanLin ∘ₗ SP.toEuclideanLin := by
    ext v
    simp only [LinearMap.comp_apply, hAP_eq, ← toEuclideanLin_mul_apply,
      ← Matrix.mul_assoc, hSP_sq]
  have hmat_r₀ : SP * (SP * L₀ * SP * SP⁻¹) = P * L₀ := by
    calc SP * (SP * L₀ * SP * SP⁻¹) = (SP * SP) * L₀ * (SP * SP⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = P * L₀ * 1 := by rw [hSP_sq, cfc_sqrt_mul_inv hP]
      _ = P * L₀ := Matrix.mul_one _
  have hr₀_eq : SP.toEuclideanLin (bP - AP.toEuclideanLin y₀) =
      P.toEuclideanLin (b - L₀.toEuclideanLin x₀) := by
    simp only [bP, y₀, hAP_eq, map_sub, ← toEuclideanLin_mul_apply, hSP_sq, hmat_r₀]
  rw [hsub_eq, ← hr₀_eq, ← map_krylovSubspace_intertwine hintertwine]
  exact Submodule.mem_map_of_mem (AP.cgIterate_sub_mem_krylovSubspace hAP bP y₀ k)

/-- Energy-norm optimality characterization of $\mathrm{PCG}_k(\mathbf{x}_0, \mathbf{b})$ over the
affine preconditioned Krylov subspace $\mathbf{x}_0 + \mathscr{K}_k(P L_0, P(\mathbf{b} -
L_0\mathbf{x}_0))$. -/
theorem isLeast_energyNorm_pcgIterate_sub {L₀ P : Matrix I_skel I_skel ℂ}
    (hL₀ : L₀.PosDef) (hP : P.PosDef) (b x₀ : EuclideanSpace ℂ I_skel) (k : ℕ) :
    ∀ η : EuclideanSpace ℂ I_skel,
      η - x₀ ∈ Module.End.krylovSubspace (P * L₀).toEuclideanLin
        (P.toEuclideanLin (b - L₀.toEuclideanLin x₀)) k →
      L₀.energyNorm (pcgIterate L₀ P b x₀ k - L₀⁻¹.toEuclideanLin b) ≤
        L₀.energyNorm (η - L₀⁻¹.toEuclideanLin b) := by
  intro η hη
  let SP := CFC.sqrt P
  let AP := splitPrecondGalerkinOp L₀ P
  have hSP_unit : IsUnit SP := isUnit_cfc_sqrt_of_posDef hP
  have hSP_sq : SP * SP = P := by rw [← sq, CFC.sq_sqrt P hP.posSemidef.nonneg]
  have hSP_cancel : ∀ v, SP.toEuclideanLin (SP⁻¹.toEuclideanLin v) = v :=
    toEuclideanLin_mul_inv_cancel hSP_unit
  have hAP_eq : AP = SP * L₀ * SP := rfl
  have hAP := posDef_splitPrecondGalerkinOp hL₀ hP
  let bP := SP.toEuclideanLin b
  let y₀ := SP⁻¹.toEuclideanLin x₀
  have hAP_inv_bP := splitPrecondGalerkinOp_inv_toEuclideanLin hL₀ hP b
  have herr_pcg : L₀.energyNorm (pcgIterate L₀ P b x₀ k - L₀⁻¹.toEuclideanLin b) =
      AP.energyNorm (AP.cgIterate bP y₀ k - AP⁻¹.toEuclideanLin bP) := by
    rw [energyNorm_splitPrecondGalerkinOp, map_sub, hAP_inv_bP, hSP_cancel]
    rfl
  let ζ := SP⁻¹.toEuclideanLin η
  have herr_η : L₀.energyNorm (η - L₀⁻¹.toEuclideanLin b) =
      AP.energyNorm (ζ - AP⁻¹.toEuclideanLin bP) := by
    rw [energyNorm_splitPrecondGalerkinOp, map_sub, hAP_inv_bP, hSP_cancel, hSP_cancel]
  have hintertwine_inv : SP⁻¹.toEuclideanLin ∘ₗ (P * L₀).toEuclideanLin =
      AP.toEuclideanLin ∘ₗ SP⁻¹.toEuclideanLin := by
    ext v
    have hmul : SP⁻¹ * (P * L₀) = AP * SP⁻¹ := by
      calc
        SP⁻¹ * (P * L₀) = (SP⁻¹ * SP) * (SP * L₀) := by
              rw [← hSP_sq]; simp only [Matrix.mul_assoc]
        _ = SP * L₀ := by
              rw [Matrix.nonsing_inv_mul SP (SP.isUnit_iff_isUnit_det.mp hSP_unit), Matrix.one_mul]
        _ = (SP * L₀) * (SP * SP⁻¹) := by
              rw [cfc_sqrt_mul_inv hP, Matrix.mul_one]
        _ = AP * SP⁻¹ := by
              simp only [hAP_eq, Matrix.mul_assoc]
    simp only [LinearMap.comp_apply, ← toEuclideanLin_mul_apply, hmul]
  have hmat_r₀ : SP * (SP * L₀ * SP * SP⁻¹) = P * L₀ := by
    calc SP * (SP * L₀ * SP * SP⁻¹) = (SP * SP) * L₀ * (SP * SP⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = P * L₀ * 1 := by rw [hSP_sq, cfc_sqrt_mul_inv hP]
      _ = P * L₀ := Matrix.mul_one _
  have hr₀_inv : SP⁻¹.toEuclideanLin (P.toEuclideanLin (b - L₀.toEuclideanLin x₀)) =
      bP - AP.toEuclideanLin y₀ := by
    have hinner : P.toEuclideanLin (b - L₀.toEuclideanLin x₀) =
        SP.toEuclideanLin (bP - AP.toEuclideanLin y₀) := by
      simp only [bP, y₀, hAP_eq, map_sub, ← toEuclideanLin_mul_apply, hSP_sq, hmat_r₀]
    rw [hinner, toEuclideanLin_inv_cancel hSP_unit]
  have hζ_mem :
      ζ - y₀ ∈ Module.End.krylovSubspace AP.toEuclideanLin (bP - AP.toEuclideanLin y₀) k := by
    rw [← hr₀_inv, ← map_krylovSubspace_intertwine hintertwine_inv]
    exact ⟨η - x₀, hη, by simp [ζ, y₀, map_sub]⟩
  rw [herr_pcg, herr_η]
  exact ((Matrix.existsUnique_cgIterate_orthog hAP bP y₀ k).2 (AP.cgIterate bP y₀ k)
    (AP.cgIterate_sub_mem_krylovSubspace hAP bP y₀ k)).1.mpr
      (fun _ hw ↦ AP.cgIterate_orthog hAP bP y₀ k hw) ζ hζ_mem

/-- Chebyshev convergence bound for $\mathrm{PCG}_k$:
$\|L_0^{-1}\mathbf{b} - \mathrm{PCG}_k(\mathbf{x}_0, \mathbf{b})\|_{L_0} \le
2 \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\right)^k
\|L_0^{-1}\mathbf{b} - \mathbf{x}_0\|_{L_0}$. -/
theorem energyNorm_pcgIterate_sub_le_chebyshev [Nonempty I_skel]
    {L₀ P : Matrix I_skel I_skel ℂ} (hL₀ : L₀.PosDef) (hP : P.PosDef)
    (b x₀ : EuclideanSpace ℂ I_skel) (k : ℕ) :
    L₀.energyNorm (L₀⁻¹.toEuclideanLin b - pcgIterate L₀ P b x₀ k) ≤
      pcgContractionFactor L₀ P k * L₀.energyNorm (L₀⁻¹.toEuclideanLin b - x₀) := by
  let SP := CFC.sqrt P
  let AP := splitPrecondGalerkinOp L₀ P
  have hSP_cancel : ∀ v, SP.toEuclideanLin (SP⁻¹.toEuclideanLin v) = v :=
    toEuclideanLin_mul_inv_cancel (isUnit_cfc_sqrt_of_posDef hP)
  have hAP := posDef_splitPrecondGalerkinOp hL₀ hP
  let bP := SP.toEuclideanLin b
  let y₀ := SP⁻¹.toEuclideanLin x₀
  have hAP_inv_bP := splitPrecondGalerkinOp_inv_toEuclideanLin hL₀ hP b
  have h1 : L₀.energyNorm (L₀⁻¹.toEuclideanLin b - pcgIterate L₀ P b x₀ k) =
      AP.energyNorm (AP.cgIterate bP y₀ k - AP⁻¹.toEuclideanLin bP) := by
    rw [← Matrix.energyNorm_neg, neg_sub, energyNorm_splitPrecondGalerkinOp, map_sub,
      hAP_inv_bP, hSP_cancel]
    rfl
  have h2 : L₀.energyNorm (L₀⁻¹.toEuclideanLin b - x₀) =
      AP.energyNorm (y₀ - AP⁻¹.toEuclideanLin bP) := by
    rw [← Matrix.energyNorm_neg, neg_sub, energyNorm_splitPrecondGalerkinOp, map_sub,
      hAP_inv_bP, hSP_cancel, hSP_cancel]
  rw [h1, h2]
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hAP bP y₀ k

end PreconditionedCG

section ApproximateRichardson

variable {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
  [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel]

/-- Approximate Richardson iteration with initial-guess recycling:
$\tilde{\mathbf{p}}^{(n+1)} =
  \mathrm{PCG}_k(\tilde{\mathbf{p}}^{(n)}, R^* S \tilde{\mathbf{q}}^{(n)})$
and $\tilde{\mathbf{q}}^{(n+1)} = ((1 - \alpha)\mathrm{Id} + \alpha S)\tilde{\mathbf{q}}^{(n)} -
2\alpha T R \tilde{\mathbf{p}}^{(n+1)} + \alpha \mathbf{g}$, starting from
$(\tilde{\mathbf{p}}^{(0)}, \tilde{\mathbf{q}}^{(0)}) = (0, 0)$. -/
noncomputable def approxRichardsonSeq (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (P : Matrix I_skel I_skel ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k : ℕ) :
    ℕ → EuclideanSpace ℂ I_skel × EuclideanSpace ℂ I_tr
  | 0 => (0, 0)
  | n + 1 =>
      let prev := approxRichardsonSeq A B R T P l α k n
      let p_next := pcgIterate (galerkinImpedance T R) P
        ((Rᴴ * scatteringOp A B T).toEuclideanLin prev.2) prev.1 k
      let q_next := (((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) +
        (α : ℂ) • scatteringOp A B T)).toEuclideanLin prev.2 -
        ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin p_next + (α : ℂ) • skeletonRhs A B T l
      (p_next, q_next)

@[simp]
lemma approxRichardsonSeq_zero (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (P : Matrix I_skel I_skel ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k : ℕ) :
    approxRichardsonSeq A B R T P l α k 0 = (0, 0) := rfl

lemma approxRichardsonSeq_succ (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (P : Matrix I_skel I_skel ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k n : ℕ) :
    approxRichardsonSeq A B R T P l α k (n + 1) =
      let prev := approxRichardsonSeq A B R T P l α k n
      let p_next := pcgIterate (galerkinImpedance T R) P
        ((Rᴴ * scatteringOp A B T).toEuclideanLin prev.2) prev.1 k
      let q_next := (((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) +
        (α : ℂ) • scatteringOp A B T)).toEuclideanLin prev.2 -
        ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin p_next + (α : ℂ) • skeletonRhs A B T l
      (p_next, q_next) := rfl

/-- Exact target $\tilde{\mathbf{p}}_\infty^{(n)} = (R^* T R)^{-1} R^* S \tilde{\mathbf{q}}^{(n-1)}$
for $n \ge 1$, with $\tilde{\mathbf{p}}_\infty^{(0)} = 0$. -/
noncomputable def exactPcgTarget (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (P : Matrix I_skel I_skel ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k : ℕ) :
    ℕ → EuclideanSpace ℂ I_skel
  | 0 => 0
  | n + 1 =>
      ((galerkinImpedance T R)⁻¹ * Rᴴ * scatteringOp A B T).toEuclideanLin
        (approxRichardsonSeq A B R T P l α k n).2

/-- Rearranged approximate Richardson update isolating the PCG discrepancy
$\tilde{\mathbf{p}}^{(n+1)} - \tilde{\mathbf{p}}_\infty^{(n+1)}$. -/
theorem approxRichardsonSeq_rearranged (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (P : Matrix I_skel I_skel ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k : ℕ) (n : ℕ) :
    let seq := approxRichardsonSeq A B R T P l α k
    let pinf := exactPcgTarget A B R T P l α k
    (seq (n + 1)).2 =
      ((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
        (α : ℂ) • (exchangeOp T R * scatteringOp A B T)).toEuclideanLin (seq n).2 -
      ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin ((seq (n + 1)).1 - pinf (n + 1)) +
      (α : ℂ) • skeletonRhs A B T l := by
  intro seq pinf
  simp only [seq, pinf, approxRichardsonSeq, exactPcgTarget]
  set q := (approxRichardsonSeq A B R T P l α k n).2
  set p_next := pcgIterate (galerkinImpedance T R) P
    ((Rᴴ * scatteringOp A B T).toEuclideanLin q)
    (approxRichardsonSeq A B R T P l α k n).1 k
  set p_exact := ((galerkinImpedance T R)⁻¹ * Rᴴ * scatteringOp A B T).toEuclideanLin q
  have hTRp : ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin p_exact =
      ((α : ℂ) • ((2 : ℂ) • impedanceProjector T R * scatteringOp A B T)).toEuclideanLin q := by
    rw [impedanceProjector_def]
    simp only [p_exact, Matrix.smul_mul, toEuclideanLin_smul_apply,
      ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rw [smul_smul, mul_comm (2 : ℂ) (α : ℂ)]
  have hdiff : ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin (p_next - p_exact) =
      ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin p_next -
        ((α : ℂ) • ((2 : ℂ) • impedanceProjector T R * scatteringOp A B T)).toEuclideanLin q := by
    rw [map_sub, smul_sub, hTRp]
  rw [hdiff, exchangeOp_def]
  simp only [Matrix.sub_mul, Matrix.one_mul, smul_sub,
    toEuclideanLin_sub_apply, toEuclideanLin_add_apply, toEuclideanLin_smul_apply]
  abel_nf

/-- Isometric identification $\|T R \mathbf{p}\|_{T^{-1}} = \|\mathbf{p}\|_{R^* T R}$. -/
theorem dualImpedanceNorm_TR_eq_galerkinImpedance_energyNorm
    {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef) (R : Matrix I_tr I_skel ℂ)
    (p : EuclideanSpace ℂ I_skel) :
    dualImpedanceNorm T ((T * R).toEuclideanLin p) = (galerkinImpedance T R).energyNorm p := by
  rw [dualImpedanceNorm_def, Matrix.energyNorm_def, Matrix.energyNorm_def]
  congr 2
  calc
    ⟪(T * R).toEuclideanLin p, T⁻¹.toEuclideanLin ((T * R).toEuclideanLin p)⟫_ℂ
        = ⟪(T * R).toEuclideanLin p, R.toEuclideanLin p⟫_ℂ := by
          rw [toEuclideanLin_mul_apply T R, toEuclideanLin_inv_cancel hT.isUnit]
    _ = ⟪p, (galerkinImpedance T R).toEuclideanLin p⟫_ℂ := by
          rw [toEuclideanLin_mul_apply T R, inner_toEuclideanLin_conjTranspose]
          symm
          rw [inner_toEuclideanLin_conjTranspose]
          congr 1
          have hL_herm : (galerkinImpedance T R)ᴴ = galerkinImpedance T R := by
            rw [galerkinImpedance_def]
            simp [Matrix.conjTranspose_mul, hT.isHermitian.eq, Matrix.mul_assoc]
          rw [hL_herm, galerkinImpedance_def]
          simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]

/-- Contraction bound $\|(R^* T R)^{-1} R^* \mathbf{w}\|_{R^* T R} \le
\|\mathbf{w}\|_{T^{-1}}$ for the $T^{-1}$-orthogonal projection solve. -/
theorem galerkinImpedance_energyNorm_solve_le
    {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    {R : Matrix I_tr I_skel ℂ} (hR : Function.Injective R.mulVec)
    (w : EuclideanSpace ℂ I_tr) :
    (galerkinImpedance T R).energyNorm (((galerkinImpedance T R)⁻¹ * Rᴴ).toEuclideanLin w) ≤
      dualImpedanceNorm T w := by
  rw [← dualImpedanceNorm_TR_eq_galerkinImpedance_energyNorm hT R]
  have hproj : (T * R).toEuclideanLin (((galerkinImpedance T R)⁻¹ * Rᴴ).toEuclideanLin w) =
      (impedanceProjector T R).toEuclideanLin w := by
    rw [impedanceProjector_def]
    simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  rw [hproj]
  exact dualImpedanceNorm_impedanceProjector_le hT hR w

/-- Coupled PCG error recurrence for $n \ge 1$:
$\|\tilde{\mathbf{p}}_\infty^{(n+1)} - \tilde{\mathbf{p}}^{(n+1)}\|_{R^* T R} \le
\epsilon \|\tilde{\mathbf{p}}_\infty^{(n)} - \tilde{\mathbf{p}}^{(n)}\|_{R^* T R} +
\epsilon \|\tilde{\mathbf{q}}^{(n)} - \tilde{\mathbf{q}}^{(n-1)}\|_{T^{-1}}$. -/
theorem pcg_error_step_bound [Nonempty I_skel]
    {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} {P : Matrix I_skel I_skel ℂ}
    (hT : T.PosDef) (hR : Function.Injective R.mulVec) (hP : P.PosDef)
    (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let L₀ := galerkinImpedance T R
    let ε := pcgContractionFactor L₀ P k
    let seq := approxRichardsonSeq A B R T P l α k
    let pinf := exactPcgTarget A B R T P l α k
    L₀.energyNorm (pinf (n + 1) - (seq (n + 1)).1) ≤
      ε * L₀.energyNorm (pinf n - (seq n).1) +
        ε * dualImpedanceNorm T ((seq n).2 - (seq (n - 1)).2) := by
  intro L₀ ε seq pinf
  have hL₀ : L₀.PosDef := posDef_galerkinImpedance hT hR
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hε_nonneg : 0 ≤ ε := by
    dsimp only [ε, pcgContractionFactor]
    have hcond_ge : 1 ≤ (splitPrecondGalerkinOp L₀ P).l2CondNumber :=
      Matrix.one_le_l2CondNumber (posDef_splitPrecondGalerkinOp hL₀ hP).isUnit
    have hcond_nonneg : 0 ≤ (splitPrecondGalerkinOp L₀ P).l2CondNumber := by linarith
    have hsqrt_ge : 1 ≤ Real.sqrt (splitPrecondGalerkinOp L₀ P).l2CondNumber := by
      rwa [Real.le_sqrt zero_le_one, one_pow]
    positivity
  have hcg := energyNorm_pcgIterate_sub_le_chebyshev hL₀ hP
    ((Rᴴ * scatteringOp A B T).toEuclideanLin (seq (m + 1)).2) (seq (m + 1)).1 k
  have hpinf_succ : pinf (m + 1 + 1) =
      L₀⁻¹.toEuclideanLin ((Rᴴ * scatteringOp A B T).toEuclideanLin (seq (m + 1)).2) := by
    simp only [pinf, seq, exactPcgTarget, L₀, toEuclideanLin_mul_apply]
  have hp_succ : (seq (m + 1 + 1)).1 =
      pcgIterate L₀ P ((Rᴴ * scatteringOp A B T).toEuclideanLin (seq (m + 1)).2)
        (seq (m + 1)).1 k := rfl
  rw [hpinf_succ, hp_succ]
  have htri : L₀.energyNorm
      (L₀⁻¹.toEuclideanLin ((Rᴴ * scatteringOp A B T).toEuclideanLin (seq (m + 1)).2) -
        (seq (m + 1)).1) ≤
      L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) +
        L₀.energyNorm (pinf (m + 1 + 1) - pinf (m + 1)) := by
    have hsplit : L₀⁻¹.toEuclideanLin
        ((Rᴴ * scatteringOp A B T).toEuclideanLin (seq (m + 1)).2) - (seq (m + 1)).1 =
        (pinf (m + 1) - (seq (m + 1)).1) + (pinf (m + 1 + 1) - pinf (m + 1)) := by
      rw [hpinf_succ]; abel
    rw [hsplit]
    exact L₀.energyNorm_add_le hL₀ _ _
  have hpinf_diff : L₀.energyNorm (pinf (m + 1 + 1) - pinf (m + 1)) ≤
      dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2) := by
    have hlin : pinf (m + 1 + 1) - pinf (m + 1) =
        ((galerkinImpedance T R)⁻¹ * Rᴴ).toEuclideanLin
          ((scatteringOp A B T).toEuclideanLin ((seq (m + 1)).2 - (seq m).2)) := by
      simp only [pinf, seq, exactPcgTarget, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, map_sub]
    rw [hlin]
    exact (galerkinImpedance_energyNorm_solve_le hT hR _).trans
      (dualImpedanceNorm_scatteringOp_le hT haug hA_diss _)
  have hstep1 : ε * L₀.energyNorm
      (L₀⁻¹.toEuclideanLin ((Rᴴ * scatteringOp A B T).toEuclideanLin (seq (m + 1)).2) -
        (seq (m + 1)).1) ≤
      ε * L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) +
        ε * dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2) := by
    have h1 := mul_le_mul_of_nonneg_left htri hε_nonneg
    have h2 := mul_le_mul_of_nonneg_left hpinf_diff hε_nonneg
    linarith
  exact hcg.trans hstep1

/-- Coupled skeleton iterate difference bound for $n \ge 1$ and $\alpha \ge 0$:
$\|\tilde{\mathbf{q}}^{(n+1)} - \tilde{\mathbf{q}}^{(n)}\|_{T^{-1}} \le
(\rho + 2\alpha\epsilon)\|\tilde{\mathbf{q}}^{(n)} - \tilde{\mathbf{q}}^{(n-1)}\|_{T^{-1}} +
2\alpha(1 + \epsilon)\|\tilde{\mathbf{p}}_\infty^{(n)} - \tilde{\mathbf{p}}^{(n)}\|_{R^* T R}$. -/
theorem approxRichardson_diff_bound [Nonempty I_skel]
    {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} {P : Matrix I_skel I_skel ℂ}
    (hT : T.PosDef) (hR : Function.Injective R.mulVec) (hP : P.PosDef)
    (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (l : EuclideanSpace ℂ I_vol) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let L₀ := galerkinImpedance T R
    let ε := pcgContractionFactor L₀ P k
    let ρ := richardsonContractionModulus A B R T α
    let seq := approxRichardsonSeq A B R T P l α k
    let pinf := exactPcgTarget A B R T P l α k
    dualImpedanceNorm T ((seq (n + 1)).2 - (seq n).2) ≤
      (ρ + 2 * α * ε) * dualImpedanceNorm T ((seq n).2 - (seq (n - 1)).2) +
        2 * α * (1 + ε) * L₀.energyNorm (pinf n - (seq n).1) := by
  intro L₀ ε ρ seq pinf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  let Op := (1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
    (α : ℂ) • (exchangeOp T R * scatteringOp A B T)
  have hdiff_eq : (seq (m + 1 + 1)).2 - (seq (m + 1)).2 =
      Op.toEuclideanLin ((seq (m + 1)).2 - (seq m).2) +
        ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1) +
        (-((2 : ℂ) * (α : ℂ))) • (T * R).toEuclideanLin (pinf (m + 1) - (seq (m + 1)).1) := by
    have hr1 := approxRichardsonSeq_rearranged A B R T P l α k (m + 1)
    have hr0 := approxRichardsonSeq_rearranged A B R T P l α k m
    dsimp only at hr1 hr0
    have hs1 : -(((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
        ((seq (m + 1 + 1)).1 - pinf (m + 1 + 1))) =
        ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
          (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1) := by
      rw [← neg_sub (pinf (m + 1 + 1)), map_neg, smul_neg, neg_neg]
    have hs0 : -(((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
        ((seq (m + 1)).1 - pinf (m + 1))) =
        ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
          (pinf (m + 1) - (seq (m + 1)).1) := by
      rw [← neg_sub (pinf (m + 1)), map_neg, smul_neg, neg_neg]
    calc
      (seq (m + 1 + 1)).2 - (seq (m + 1)).2
          = (Op.toEuclideanLin (seq (m + 1)).2 -
              ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
                ((seq (m + 1 + 1)).1 - pinf (m + 1 + 1)) +
              (α : ℂ) • skeletonRhs A B T l) -
            (Op.toEuclideanLin (seq m).2 -
              ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin ((seq (m + 1)).1 - pinf (m + 1)) +
              (α : ℂ) • skeletonRhs A B T l) := by
              rw [hr1, hr0]
      _ = Op.toEuclideanLin ((seq (m + 1)).2 - (seq m).2) +
            (-(((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
              ((seq (m + 1 + 1)).1 - pinf (m + 1 + 1)))) -
            (-(((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
              ((seq (m + 1)).1 - pinf (m + 1)))) := by
              rw [map_sub Op.toEuclideanLin]; abel
      _ = Op.toEuclideanLin ((seq (m + 1)).2 - (seq m).2) +
            ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin
              (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1) +
            (-((2 : ℂ) * (α : ℂ))) • (T * R).toEuclideanLin
              (pinf (m + 1) - (seq (m + 1)).1) := by
              rw [hs1, hs0, neg_smul]; abel
  have hnorm_2α : ‖(2 : ℂ) * (α : ℂ)‖ = 2 * α := by
    rw [show (2 : ℂ) * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have htri : dualImpedanceNorm T ((seq (m + 1 + 1)).2 - (seq (m + 1)).2) ≤
      ρ * dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2) +
        2 * α * L₀.energyNorm (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1) +
        2 * α * L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) := by
    rw [hdiff_eq, dualImpedanceNorm_def]
    have h1 := T⁻¹.energyNorm_add_le hT.inv
      (Op.toEuclideanLin ((seq (m + 1)).2 - (seq m).2) +
        ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1))
      ((-((2 : ℂ) * (α : ℂ))) • (T * R).toEuclideanLin (pinf (m + 1) - (seq (m + 1)).1))
    have h2 := T⁻¹.energyNorm_add_le hT.inv
      (Op.toEuclideanLin ((seq (m + 1)).2 - (seq m).2))
      (((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1))
    rw [T⁻¹.energyNorm_smul hT.inv] at h1
    rw [T⁻¹.energyNorm_smul hT.inv] at h2
    rw [norm_neg] at h1
    rw [hnorm_2α, ← dualImpedanceNorm_def, ← dualImpedanceNorm_def,
      ← dualImpedanceNorm_def, dualImpedanceNorm_TR_eq_galerkinImpedance_energyNorm hT R] at h1 h2
    have hOp := dualImpedanceNorm_richardsonOp_le hT hR haug hA_diss α ((seq (m + 1)).2 - (seq m).2)
    rw [← dualImpedanceNorm_def]
    linarith
  have hpcg := pcg_error_step_bound hT hR hP haug hA_diss l α k hn
  dsimp only [Nat.succ_sub_one] at hpcg ⊢
  have hmul := mul_le_mul_of_nonneg_left hpcg (show 0 ≤ 2 * α by linarith)
  linarith

end ApproximateRichardson

end Papers.arxiv_2401_03073
