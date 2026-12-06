module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Eda Oktay, "Mixed Precision
   FGMRES-Based Iterative Refinement for Weighted Least Squares", arXiv:2401.03755v1,
   https://arxiv.org/abs/2401.03755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03755.Defs
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Block-Diagonal Split Preconditioner Analysis

Formalizes the Section 4 analysis of the block-diagonal preconditioner
`M_b = [[α D⁻¹, 0], [0, Ĉ]]` for the augmented weighted least squares system `Ã`:

- Split congruence identity `M_b^{-1/2} Ã M_b^{-1/2} = [[I, Â], [Âᵀ, 0]]` with
  `Â = α^{-1/2} D^{1/2} A Ĉ^{-1/2}`.
- Spectral equivalence between `Ĉ` and `α⁻¹ Aᵀ D A` characterized by singular value bounds on `Â`.
- Complete spectrum and spectral norm characterization of the symmetrized split system
  `[[I, Â], [Âᵀ, 0]]` and its inverse.
- Exact Schur complement left-preconditioned matrix `M_b⁻¹ Ã`, its cubic annihilating polynomial,
  exact eigenvalues `{1, (1 ± √5) / 2}`, and real diagonalizability.
- Sharp `∞`-norm condition number bounds for the split-preconditioned system, exact Schur
  complement specialization, explicit errata counterexamples to the unrestricted printed bounds
  and printed left-preconditioned block formula, and a concrete non-vacuity witness.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2401_03755

open Matrix
open scoped BigOperators MatrixOrder

public section

variable {m n : Type*}

/-! ### Private Linear Algebra and Spectral Helpers -/

private theorem dotProduct_mulVec_transpose [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem eq_zero_of_dotProduct_self_eq_zero [Fintype n] {w : n → ℝ}
    (h : w ⬝ᵥ w = 0) : w = 0 := by
  funext j
  have hj : (w j) ^ 2 ≤ w ⬝ᵥ w := by
    simpa [dotProduct, sq] using Finset.single_le_sum (s := Finset.univ)
      (f := fun k : n => w k * w k) (fun k _ => mul_self_nonneg (w k)) (Finset.mem_univ j)
  rw [h] at hj
  exact sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg (w j)))

private theorem mul_vec_dot_self_eq_norm_sq [Fintype n] (x : EuclideanSpace ℝ n) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private theorem norm_toEuclideanLin_sq_eq_dot [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp) := by
  have h1 : ‖A.toEuclideanLin x‖ ^ 2 = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    change ∑ i : m, (A *ᵥ x.ofLp) i ^ 2 = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp)
    simp [dotProduct, sq]
  rw [h1, ← dotProduct_mulVec_transpose, dotProduct_comm, ← Matrix.mulVec_mulVec]

private theorem isUnit_of_mul_eq_one_sq [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (h : A * B = 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, h, Matrix.det_one])

private theorem mul_eq_one_symm [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (h : A * B = 1) : B * A = 1 := by
  have hU : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 (isUnit_of_mul_eq_one_sq h)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul A hU

private theorem isUnit_iff_mulVec_injective [Fintype m] [DecidableEq m] (S : Matrix m m ℝ) :
    IsUnit S ↔ Function.Injective S.mulVec := by
  constructor
  · intro hU v₁ v₂ h12
    have hmul : S⁻¹ * S = 1 :=
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).1 hU)
    calc
      v₁ = (S⁻¹ * S) *ᵥ v₁ := by rw [hmul, Matrix.one_mulVec]
      _ = S⁻¹ *ᵥ (S *ᵥ v₂) := by rw [← Matrix.mulVec_mulVec, h12]
      _ = v₂ := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  · intro hinj
    have hbij : Function.Bijective S.mulVecLin :=
      ⟨hinj, (LinearMap.injective_iff_surjective (f := S.mulVecLin)).1 hinj⟩
    let e := LinearEquiv.ofBijective S.mulVecLin hbij
    let B : Matrix m m ℝ := fun k j => e.symm (Pi.single j (1 : ℝ)) k
    have hSB : S * B = 1 := by
      ext i j
      have hj := congr_fun (e.apply_symm_apply (Pi.single j (1 : ℝ))) i
      change (S *ᵥ fun k => e.symm (Pi.single j (1 : ℝ)) k) i = (Pi.single j (1 : ℝ) : m → ℝ) i
        at hj
      have hmul : (S * B) i j = (S *ᵥ fun k => e.symm (Pi.single j (1 : ℝ)) k) i := rfl
      rw [hmul, hj, Matrix.one_apply, Pi.single_apply]
    exact isUnit_of_mul_eq_one_sq hSB

private theorem posDef_fromBlocks_diag [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hA' := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2
  have hB' := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2
  refine ⟨Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian, fun x hx => ?_⟩
  have hcomp : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by funext i; cases i <;> rfl
  have hsplit : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
    conv_lhs => rw [hcomp]
    simp [Matrix.fromBlocks_mulVec, dotProduct]
  rw [hsplit]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 => hx (by
      funext i; cases i with | inl i => exact congr_fun h1 i | inr j => exact congr_fun h2 j)
    simpa [h1] using hB' h2
  · have hB_nn : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      by_cases h2 : x ∘ Sum.inr = 0
      · simp [h2]
      · exact (hB' h2).le
    linarith [hA' h1]

private theorem isHermitian_norm_toEuclideanLin_sq [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (x : EuclideanSpace ℝ m) :
    ‖S.toEuclideanLin x‖ ^ 2 =
      ∑ i : m, (hS.eigenvalues i) ^ 2 * ‖inner ℝ (hS.eigenvectorBasis i) x‖ ^ 2 := by
  let b := hS.eigenvectorBasis
  have hx : x = ∑ i : m, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  have hSb : ∀ i : m, S.toEuclideanLin (b i) = (hS.eigenvalues i) • b i := fun i => by
    ext j; exact congr_fun (hS.mulVec_eigenvectorBasis i) j
  have hSx : S.toEuclideanLin x = ∑ i : m, (hS.eigenvalues i * inner ℝ (b i) x) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hSb i, smul_smul, mul_comm]
  have hrepr : ∀ i : m, b.repr (S.toEuclideanLin x) i = hS.eigenvalues i * inner ℝ (b i) x := by
    intro i
    rw [b.repr_apply_apply, hSx, inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · intro j _ hji
      rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  calc
    ‖S.toEuclideanLin x‖ ^ 2 = ‖b.repr (S.toEuclideanLin x)‖ ^ 2 := by rw [b.repr.norm_map]
    _ = ∑ i : m, ‖b.repr (S.toEuclideanLin x) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ = ∑ i : m, (hS.eigenvalues i) ^ 2 * ‖inner ℝ (b i) x‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        rw [hrepr i, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem isHermitian_spectralNorm_le_iff [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.spectralNorm S ≤ c ↔ ∀ i : m, |hS.eigenvalues i| ≤ c := by
  rw [Matrix.spectralNorm_le_iff hc]
  constructor
  · intro h i
    have hi := h (hS.eigenvectorBasis i)
    have hSbi : S.toEuclideanLin (hS.eigenvectorBasis i) =
        (hS.eigenvalues i) • hS.eigenvectorBasis i := by
      ext j; exact congr_fun (hS.mulVec_eigenvectorBasis i) j
    rw [hSbi, norm_smul, hS.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one,
      Real.norm_eq_abs] at hi
    exact hi
  · intro h x
    have hsq : ‖S.toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
      rw [isHermitian_norm_toEuclideanLin_sq hS x, mul_pow,
        ← hS.eigenvectorBasis.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hS.eigenvalues i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    nlinarith [norm_nonneg (S.toEuclideanLin x), mul_nonneg hc (norm_nonneg x)]

private theorem isHermitian_spectralNorm_inv_le_of_abs_eigenvalues_ge [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (hU : IsUnit S) {c : ℝ} (hc : 0 < c)
    (hge : ∀ i : m, c ≤ |hS.eigenvalues i|) :
    Matrix.spectralNorm S⁻¹ ≤ c⁻¹ := by
  rw [Matrix.spectralNorm_le_iff (inv_nonneg.mpr hc.le)]
  intro x
  set y : EuclideanSpace ℝ m := S⁻¹.toEuclideanLin x
  have hSy : S.toEuclideanLin y = x := by
    ext i
    have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).1 hU)
    change (S *ᵥ (S⁻¹ *ᵥ x.ofLp)) i = x i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hsq : (c * ‖y‖) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hSy, isHermitian_norm_toEuclideanLin_sq hS y, mul_pow,
      ← hS.eigenvectorBasis.sum_sq_norm_inner_right y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (hS.eigenvalues i)]
    exact pow_le_pow_left₀ hc.le (hge i) 2
  have hcy : c * ‖y‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x, mul_nonneg hc.le (norm_nonneg y)]
  calc
    ‖y‖ = c⁻¹ * (c * ‖y‖) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hcy (inv_nonneg.mpr hc.le)

private theorem toEuclideanLin_adjoint_eq_transpose [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
  apply LinearMap.ext; intro x; apply ext_inner_right ℝ; intro y
  rw [LinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ i : m, (A *ᵥ y.ofLp) i * x.ofLp i = ∑ j : n, y.ofLp j * (Aᵀ *ᵥ x.ofLp) j
  simpa [dotProduct, mul_comm] using (dotProduct_mulVec_transpose A x.ofLp y.ofLp).symm

private theorem singularValue_min_mul_norm_le_all [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    A.singularValue (Fintype.card n - 1) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rw [Matrix.singularValue_def]
  refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi; exfalso; apply hi
  simp only [Set.mem_ofPred_eq]
  have hlt : (i : ℕ) < Fintype.card n := by simpa [finrank_euclideanSpace] using i.isLt
  omega

private theorem condInfty_le_card_mul_spectralNorm [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hU : IsUnit S) :
    condInfty S ≤ ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
      (Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹) := by
  rw [condInfty_of_isUnit hU]
  have h1 := linftyOpNorm_le_sqrt_mul_spectralNorm S
  have h2 := linftyOpNorm_le_sqrt_mul_spectralNorm S⁻¹
  have hcard : (Fintype.card (m ⊕ n) : ℝ) = (Fintype.card n : ℝ) + (Fintype.card m : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, add_comm]
  calc
    Matrix.linftyOpNorm S * Matrix.linftyOpNorm S⁻¹
        ≤ (Real.sqrt (Fintype.card (m ⊕ n) : ℝ) * Matrix.spectralNorm S) *
          (Real.sqrt (Fintype.card (m ⊕ n) : ℝ) * Matrix.spectralNorm S⁻¹) :=
          mul_le_mul h1 h2 (Matrix.linftyOpNorm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg _))
    _ = (Real.sqrt (Fintype.card (m ⊕ n) : ℝ) * Real.sqrt (Fintype.card (m ⊕ n) : ℝ)) *
          (Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹) := by ring
    _ = ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
          (Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hcard]

/-! ### Part 1: Split Congruence Identity -/

/-- Positive definiteness of the scaled inverse weight block `α D⁻¹`. -/
theorem posDef_smul_inv [Fintype m] [DecidableEq m] {α : ℝ} {D : Matrix m m ℝ}
    (hα : 0 < α) (hD : D.PosDef) :
    (α • D⁻¹).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hDinv := (Matrix.posDef_iff_dotProduct_mulVec.mp hD.inv).2
  refine ⟨?_, fun x hx => ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using
      congrArg (α • ·) hD.inv.isHermitian
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hα (hDinv hx)

/-- Positive definiteness of the block-diagonal preconditioner `M_b = [[α D⁻¹, 0], [0, Ĉ]]`. -/
theorem posDef_blockDiagPrecond [Fintype m] [Finite n] [DecidableEq m]
    {α : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hα : 0 < α) (hD : D.PosDef) (hC : Chat.PosDef) :
    (blockDiagPrecond α D Chat).PosDef := by
  rw [blockDiagPrecond_def]
  exact posDef_fromBlocks_diag (posDef_smul_inv hα hD) hC

/-- The symmetrically scaled matrix `Â = (α D⁻¹)^{-1/2} A Ĉ^{-1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def splitScaledMatrix [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  hαD.invSqrt * A * hC.invSqrt

theorem splitScaledMatrix_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef) (A : Matrix m n ℝ) :
    splitScaledMatrix hαD hC A = hαD.invSqrt * A * hC.invSqrt := by rfl

/-- Explicit inverse square root of `α D⁻¹` in terms of `α^{-1/2}` and `D^{1/2}`. -/
theorem invSqrt_smul_inv_eq [Fintype m] [DecidableEq m] {α : ℝ} {D : Matrix m m ℝ}
    (hα : 0 < α) (hD : D.PosDef) (hαD : (α • D⁻¹).PosDef) :
    hαD.invSqrt = (Real.sqrt α)⁻¹ • CFC.sqrt D := by
  let S : Matrix m m ℝ := Real.sqrt α • hD.invSqrt
  have hS_pos : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hDi := (Matrix.posDef_iff_dotProduct_mulVec.mp hD.posDef_invSqrt).2
    refine ⟨?_, fun x hx => ?_⟩
    · simpa [S, Matrix.IsHermitian, Matrix.conjTranspose_smul] using
        congrArg (Real.sqrt α • ·) hD.posDef_invSqrt.isHermitian
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (Real.sqrt_pos.mpr hα) (hDi hx)
  have hS_mul : S * S = α • D⁻¹ := by
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα.le,
      hD.invSqrt_mul_invSqrt]
  have hsqrt : CFC.sqrt (α • D⁻¹) = S := by
    rw [← hS_mul]; exact CFC.sqrt_mul_self S hS_pos.posSemidef.nonneg
  have hinv_mul : CFC.sqrt (α • D⁻¹) * ((Real.sqrt α)⁻¹ • CFC.sqrt D) = 1 := by
    rw [hsqrt]; dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_smul, hD.invSqrt_mul_sqrt]
  rw [hαD.invSqrt_def]
  exact Matrix.inv_eq_right_inv hinv_mul

/-- Equivalence `Â = α^{-1/2} D^{1/2} A Ĉ^{-1/2}` (repairing the transpose typo in the source). -/
theorem splitScaledMatrix_eq_sqrt [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hα : 0 < α) (hD : D.PosDef) (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef)
    (A : Matrix m n ℝ) :
    splitScaledMatrix hαD hC A = (Real.sqrt α)⁻¹ • (CFC.sqrt D * A * hC.invSqrt) := by
  rw [splitScaledMatrix_def, invSqrt_smul_inv_eq hα hD hαD, Matrix.smul_mul, Matrix.smul_mul]

/-- Block-diagonal decomposition of `M_b^{-1/2}`. -/
theorem blockDiagPrecond_invSqrt_eq [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef)
    (hMb : (blockDiagPrecond α D Chat).PosDef) :
    hMb.invSqrt = Matrix.fromBlocks hαD.invSqrt 0 0 hC.invSqrt := by
  have hsqrt1_pos : (CFC.sqrt (α • D⁻¹)).PosDef := by
    rw [← Matrix.inv_eq_right_inv hαD.invSqrt_mul_sqrt]; exact hαD.posDef_invSqrt.inv
  have hsqrt2_pos : (CFC.sqrt Chat).PosDef := by
    rw [← Matrix.inv_eq_right_inv hC.invSqrt_mul_sqrt]; exact hC.posDef_invSqrt.inv
  let B : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    Matrix.fromBlocks (CFC.sqrt (α • D⁻¹)) 0 0 (CFC.sqrt Chat)
  have hB_pos : B.PosDef := posDef_fromBlocks_diag hsqrt1_pos hsqrt2_pos
  have hB_mul : B * B = blockDiagPrecond α D Chat := by
    rw [blockDiagPrecond_def]; dsimp [B]; rw [Matrix.fromBlocks_multiply]
    simp [CFC.sqrt_mul_sqrt_self _ hαD.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg]
  have hsqrt_Mb : CFC.sqrt (blockDiagPrecond α D Chat) = B := by
    rw [← hB_mul]; exact CFC.sqrt_mul_self B hB_pos.posSemidef.nonneg
  have hmul : CFC.sqrt (blockDiagPrecond α D Chat) *
      Matrix.fromBlocks hαD.invSqrt 0 0 hC.invSqrt = 1 := by
    rw [hsqrt_Mb]; dsimp [B]; rw [Matrix.fromBlocks_multiply]
    simp [hαD.sqrt_mul_invSqrt, hC.sqrt_mul_invSqrt, Matrix.fromBlocks_one]
  rw [hMb.invSqrt_def]
  exact Matrix.inv_eq_right_inv hmul

/-- Split congruence identity `M_b^{-1/2} Ã M_b^{-1/2} = [[I, Â], [Âᵀ, 0]]`. -/
theorem blockDiagPrecond_split_congruence [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {α : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef)
    (hMb : (blockDiagPrecond α D Chat).PosDef) (A : Matrix m n ℝ) :
    hMb.invSqrt * augmentedMatrix α D A * hMb.invSqrt =
      splitPrecondSystem (splitScaledMatrix hαD hC A) := by
  rw [blockDiagPrecond_invSqrt_eq hαD hC hMb, augmentedMatrix_def, splitPrecondSystem_def,
    splitScaledMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
  have h11 : hαD.invSqrt * ((α • D⁻¹) * hαD.invSqrt) = 1 := by
    rw [← Matrix.mul_assoc, hαD.invSqrt_mul_self_mul_invSqrt]
  have h21 : hC.invSqrt * (Aᵀ * hαD.invSqrt) = (hαD.invSqrt * (A * hC.invSqrt))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hC.isSymm_invSqrt.eq,
      hαD.isSymm_invSqrt.eq, Matrix.mul_assoc]
  rw [h11, h21]

/-! ### Part 2: Spectral Equivalence Characterization -/

private theorem transpose_splitScaledMatrix_mul_self [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {α : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hα : 0 < α) (hD : D.PosDef) (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef)
    (A : Matrix m n ℝ) :
    (splitScaledMatrix hαD hC A)ᵀ * splitScaledMatrix hαD hC A =
      hC.invSqrt * (α⁻¹ • (Aᵀ * D * A)) * hC.invSqrt := by
  rw [splitScaledMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    hC.isSymm_invSqrt.eq, hαD.isSymm_invSqrt.eq]
  have hinv : (α • D⁻¹)⁻¹ = α⁻¹ • D := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul,
      Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).1 hD.isUnit)]
  calc
    hC.invSqrt * (Aᵀ * hαD.invSqrt) * (hαD.invSqrt * A * hC.invSqrt)
        = hC.invSqrt * Aᵀ * (hαD.invSqrt * hαD.invSqrt) * A * hC.invSqrt := by
          simp only [Matrix.mul_assoc]
    _ = hC.invSqrt * Aᵀ * (α⁻¹ • D) * A * hC.invSqrt := by rw [hαD.invSqrt_mul_invSqrt, hinv]
    _ = hC.invSqrt * (α⁻¹ • (Aᵀ * D * A)) * hC.invSqrt := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Spectral equivalence between `Ĉ` and `α⁻¹ Aᵀ D A` holds if and only if the quadratic form of
`Â = (α D⁻¹)^{-1/2} A Ĉ^{-1/2}` is bounded between `γ` and `δ` on Euclidean space. -/
theorem spectralEquiv_iff_norm_splitScaledMatrix [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {α γ δ : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hα : 0 < α) (hD : D.PosDef) (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef)
    (A : Matrix m n ℝ) :
    (∀ y : n → ℝ,
      γ * (y ⬝ᵥ (Chat *ᵥ y)) ≤ y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ∧
      y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ≤ δ * (y ⬝ᵥ (Chat *ᵥ y))) ↔
    (∀ z : EuclideanSpace ℝ n,
      γ * ‖z‖ ^ 2 ≤ ‖(splitScaledMatrix hαD hC A).toEuclideanLin z‖ ^ 2 ∧
      ‖(splitScaledMatrix hαD hC A).toEuclideanLin z‖ ^ 2 ≤ δ * ‖z‖ ^ 2) := by
  have hsymm_quad : ∀ (M : Matrix n n ℝ) (z : n → ℝ),
      (hC.invSqrt *ᵥ z) ⬝ᵥ (M *ᵥ (hC.invSqrt *ᵥ z)) =
        z ⬝ᵥ ((hC.invSqrt * M * hC.invSqrt) *ᵥ z) := fun M z => by
    calc
      (hC.invSqrt *ᵥ z) ⬝ᵥ (M *ᵥ (hC.invSqrt *ᵥ z))
          = (hC.invSqrtᵀ *ᵥ z) ⬝ᵥ (M *ᵥ (hC.invSqrt *ᵥ z)) := by rw [hC.isSymm_invSqrt.eq]
      _ = z ⬝ᵥ (hC.invSqrt *ᵥ (M *ᵥ (hC.invSqrt *ᵥ z))) :=
            dotProduct_mulVec_transpose hC.invSqrt z _
      _ = z ⬝ᵥ ((hC.invSqrt * M * hC.invSqrt) *ᵥ z) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hquad : ∀ z : EuclideanSpace ℝ n,
      let y : n → ℝ := hC.invSqrt *ᵥ z.ofLp
      y ⬝ᵥ (Chat *ᵥ y) = ‖z‖ ^ 2 ∧
      y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) =
        ‖(splitScaledMatrix hαD hC A).toEuclideanLin z‖ ^ 2 := fun z =>
    ⟨by rw [hsymm_quad Chat z.ofLp, hC.invSqrt_mul_self_mul_invSqrt, Matrix.one_mulVec,
        mul_vec_dot_self_eq_norm_sq],
     by rw [hsymm_quad _ z.ofLp, norm_toEuclideanLin_sq_eq_dot,
        transpose_splitScaledMatrix_mul_self hα hD hαD hC A]⟩
  constructor
  · intro h z
    have hz := h (hC.invSqrt *ᵥ z.ofLp)
    have ⟨hq1, hq2⟩ := hquad z
    rwa [hq1, hq2] at hz
  · intro h y
    let z : EuclideanSpace ℝ n := WithLp.toLp 2 (CFC.sqrt Chat *ᵥ y)
    have hzy : hC.invSqrt *ᵥ z.ofLp = y := by
      change hC.invSqrt *ᵥ (CFC.sqrt Chat *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hC.invSqrt_mul_sqrt, Matrix.one_mulVec]
    have hz := h z
    have ⟨hq1, hq2⟩ := hquad z
    rw [hzy] at hq1 hq2
    rwa [← hq1, ← hq2] at hz

/-- Spectral equivalence `γ Ĉ ≼ α⁻¹ Aᵀ D A ≼ δ Ĉ` bounds every squared singular value of `Â`
between `γ` and `δ`. -/
theorem singularValue_sq_bounds_of_spectralEquiv [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {α γ δ : ℝ} {D : Matrix m m ℝ} {Chat : Matrix n n ℝ}
    (hα : 0 < α) (hD : D.PosDef) (hαD : (α • D⁻¹).PosDef) (hC : Chat.PosDef)
    (A : Matrix m n ℝ)
    (heq : ∀ y : n → ℝ,
      γ * (y ⬝ᵥ (Chat *ᵥ y)) ≤ y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ∧
      y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ≤ δ * (y ⬝ᵥ (Chat *ᵥ y)))
    {k : ℕ} (hk : k < Fintype.card n) :
    γ ≤ (splitScaledMatrix hαD hC A).singularValue k ^ 2 ∧
    (splitScaledMatrix hαD hC A).singularValue k ^ 2 ≤ δ := by
  have hnorm := (spectralEquiv_iff_norm_splitScaledMatrix hα hD hαD hC A).1 heq
  set Ahat := splitScaledMatrix hαD hC A
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨k, by simpa [finrank_euclideanSpace] using hk⟩
  let z : EuclideanSpace ℝ n := Ahat.toEuclideanLin.rightSingularBasis idx
  have hzk := hnorm z
  rw [Ahat.toEuclideanLin.rightSingularBasis.orthonormal.1 idx,
    show ‖Ahat.toEuclideanLin z‖ = Ahat.singularValue k by
      rw [Matrix.singularValue_def]; exact Ahat.toEuclideanLin.norm_apply_rightSingularBasis idx,
    one_pow, mul_one, mul_one] at hzk
  exact hzk

/-! ### Part 3: Spectrum and Spectral Norms of `splitPrecondSystem` -/

/-- The split-preconditioned saddle-point matrix `[[I, Â], [Âᵀ, 0]]` is symmetric (Hermitian). -/
theorem isHermitian_splitPrecondSystem [DecidableEq m] (Ahat : Matrix m n ℝ) :
    (splitPrecondSystem Ahat).IsHermitian := by
  rw [splitPrecondSystem_def]
  exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one (by simp) Matrix.isHermitian_zero

/-- Quadratic eigenvalue relation `μ (μ - 1) = σ² ↔ μ = (1 ± √(1 + 4 σ²)) / 2`. -/
theorem mul_sub_one_eq_sq_iff (μ σ : ℝ) :
    μ * (μ - 1) = σ ^ 2 ↔
      μ = (1 + Real.sqrt (1 + 4 * σ ^ 2)) / 2 ∨
      μ = (1 - Real.sqrt (1 + 4 * σ ^ 2)) / 2 := by
  have hsq : (2 * μ - 1) ^ 2 = (Real.sqrt (1 + 4 * σ ^ 2)) ^ 2 ↔ μ * (μ - 1) = σ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; constructor <;> intro h <;> linarith
  rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- Complete characterization of real eigenvalues of `splitPrecondSystem Ahat`, including
the `μ = 1` eigenspace `ker(Âᵀ)` and the `μ = 0` eigenspace `ker(Â)`. -/
theorem splitPrecondSystem_eigenvalue_eq_iff [Fintype m] [Fintype n] [DecidableEq m]
    (Ahat : Matrix m n ℝ) (μ : ℝ) :
    (∃ v : m ⊕ n → ℝ, v ≠ 0 ∧ splitPrecondSystem Ahat *ᵥ v = μ • v) ↔
      (μ = 1 ∧ ∃ u : m → ℝ, u ≠ 0 ∧ Ahatᵀ *ᵥ u = 0) ∨
      (μ = 0 ∧ ∃ w : n → ℝ, w ≠ 0 ∧ Ahat *ᵥ w = 0) ∨
      (μ ≠ 0 ∧ μ ≠ 1 ∧ ∃ w : n → ℝ, w ≠ 0 ∧ (Ahatᵀ * Ahat) *ᵥ w = (μ * (μ - 1)) • w) := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    let u : m → ℝ := v ∘ Sum.inl
    let w : n → ℝ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim u w := by funext i; cases i <;> rfl
    rw [hv_eq, splitPrecondSystem_def, Matrix.fromBlocks_mulVec] at hv
    simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hv
    have h1 : u + Ahat *ᵥ w = μ • u := by funext i; simpa using congr_fun hv (Sum.inl i)
    have h2 : Ahatᵀ *ᵥ u = μ • w := by funext j; simpa using congr_fun hv (Sum.inr j)
    by_cases hμ1 : μ = 1
    · have hAw : Ahat *ᵥ w = 0 := by
        rw [hμ1, one_smul] at h1; simpa using congrArg (· - u) h1
      have hw0 : w = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
        calc
          w ⬝ᵥ w = (Ahatᵀ *ᵥ u) ⬝ᵥ w := by rw [show Ahatᵀ *ᵥ u = w by simpa [hμ1] using h2]
          _ = u ⬝ᵥ (Ahat *ᵥ w) := dotProduct_mulVec_transpose Ahat u w
          _ = 0 := by rw [hAw, dotProduct_zero]
      exact Or.inl ⟨hμ1, u, fun hu0 => hv0 (by rw [hv_eq, hu0, hw0]; funext i; cases i <;> rfl),
        by simpa [hμ1, hw0] using h2⟩
    · by_cases hμ0 : μ = 0
      · have hAu : Ahatᵀ *ᵥ u = 0 := by simpa [hμ0] using h2
        have hu_eq : u = -(Ahat *ᵥ w) := eq_neg_of_add_eq_zero_left (by simpa [hμ0] using h1)
        have hu0 : u = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
          calc
            u ⬝ᵥ u = -(Ahat *ᵥ w) ⬝ᵥ u := by conv_lhs => arg 1; rw [hu_eq]
            _ = -(u ⬝ᵥ (Ahat *ᵥ w)) := by rw [neg_dotProduct, dotProduct_comm]
            _ = -((Ahatᵀ *ᵥ u) ⬝ᵥ w) := by rw [dotProduct_mulVec_transpose]
            _ = 0 := by rw [hAu, zero_dotProduct, neg_zero]
        exact Or.inr (Or.inl ⟨hμ0, w,
          fun hw0 => hv0 (by rw [hv_eq, hu0, hw0]; funext i; cases i <;> rfl),
          by simpa [hμ0, hu0] using h1⟩)
      · have h1' : Ahat *ᵥ w = (μ - 1) • u := by
          funext i; have hi := congr_fun h1 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
        have hw0 : w ≠ 0 := fun hw => by
          rw [hw, Matrix.mulVec_zero] at h1'
          have hu0 : u = 0 := (smul_eq_zero.mp h1'.symm).resolve_left (sub_ne_zero.mpr hμ1)
          exact hv0 (by rw [hv_eq, hu0, hw]; funext i; cases i <;> rfl)
        exact Or.inr (Or.inr ⟨hμ0, hμ1, w, hw0, by
          rw [← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul, h2, smul_smul, mul_comm]⟩)
  · rintro (⟨rfl, u, hu0, hu⟩ | ⟨rfl, w, hw0, hw⟩ | ⟨hμ0, hμ1, w, hw0, hw⟩)
    · refine ⟨Sum.elim u 0, fun h => hu0 (by funext i; simpa using congr_fun h (Sum.inl i)), ?_⟩
      rw [splitPrecondSystem_def, Matrix.fromBlocks_mulVec]
      funext i; cases i with
      | inl i => simp
      | inr j => simpa using congr_fun hu j
    · refine ⟨Sum.elim 0 w, fun h => hw0 (by funext j; simpa using congr_fun h (Sum.inr j)), ?_⟩
      rw [splitPrecondSystem_def, Matrix.fromBlocks_mulVec]
      funext i; cases i with
      | inl i => simpa using congr_fun hw i
      | inr j => simp
    · let u : m → ℝ := (μ - 1)⁻¹ • (Ahat *ᵥ w)
      have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
      refine ⟨Sum.elim u w, fun h => hw0 (by funext j; simpa using congr_fun h (Sum.inr j)), ?_⟩
      rw [splitPrecondSystem_def, Matrix.fromBlocks_mulVec]
      funext i; cases i with
      | inl i =>
        simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
          Sum.elim_comp_inl, Sum.elim_comp_inr, u]
        have hcoeff : (μ - 1)⁻¹ + 1 = μ * (μ - 1)⁻¹ := by field_simp [hsub]; ring
        calc
          (μ - 1)⁻¹ * (Ahat *ᵥ w) i + (Ahat *ᵥ w) i
              = ((μ - 1)⁻¹ + 1) * (Ahat *ᵥ w) i := by ring
          _ = μ * ((μ - 1)⁻¹ * (Ahat *ᵥ w) i) := by rw [hcoeff]; ring
      | inr j =>
        simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul,
          Sum.elim_comp_inl, u]
        have hmul : (Ahatᵀ *ᵥ ((μ - 1)⁻¹ • (Ahat *ᵥ w))) j = μ * w j := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hw, smul_smul,
            show (μ - 1)⁻¹ * (μ * (μ - 1)) = μ by field_simp [hsub]]; rfl
        exact hmul

/-- The split-preconditioned system `[[I, Â], [Âᵀ, 0]]` is invertible if and only if `Â` has
full column rank (`Function.Injective Ahat.mulVec`). -/
theorem isUnit_splitPrecondSystem_iff [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Ahat : Matrix m n ℝ) :
    IsUnit (splitPrecondSystem Ahat) ↔ Function.Injective Ahat.mulVec := by
  have hunit_iff : IsUnit (splitPrecondSystem Ahat) ↔
      ¬ ∃ v : m ⊕ n → ℝ, v ≠ 0 ∧ splitPrecondSystem Ahat *ᵥ v = (0 : ℝ) • v := by
    rw [isUnit_iff_mulVec_injective]
    refine ⟨fun hinj ⟨v, hv0, hv⟩ => by
        rw [zero_smul] at hv; exact hv0 (hinj (hv.trans (Matrix.mulVec_zero _).symm)),
      fun hno v₁ v₂ h12 => by_contra fun hne => hno ⟨v₁ - v₂, sub_ne_zero.mpr hne, by
        rw [zero_smul, Matrix.mulVec_sub, h12, sub_self]⟩⟩
  rw [hunit_iff, splitPrecondSystem_eigenvalue_eq_iff]
  simp only [zero_ne_one, false_and, ne_eq, not_true_eq_false, or_false, false_or, true_and]
  exact ⟨fun hno w₁ w₂ h12 => by_contra fun hne => hno ⟨w₁ - w₂, sub_ne_zero.mpr hne, by
      rw [Matrix.mulVec_sub, h12, sub_self]⟩,
    fun hinj ⟨w, hw0, hw⟩ => hw0 (hinj (hw.trans (Matrix.mulVec_zero _).symm))⟩

private theorem splitPrecondSystem_eigenvalues_cases [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Ahat : Matrix m n ℝ) (i : m ⊕ n) :
    let hS := isHermitian_splitPrecondSystem Ahat
    let μ := hS.eigenvalues i
    (μ = 1 ∧ ∃ u : m → ℝ, u ≠ 0 ∧ Ahatᵀ *ᵥ u = 0) ∨
    (μ = 0 ∧ ∃ w : n → ℝ, w ≠ 0 ∧ Ahat *ᵥ w = 0) ∨
    (μ ≠ 0 ∧ μ ≠ 1 ∧ ∃ w : n → ℝ, w ≠ 0 ∧ (Ahatᵀ * Ahat) *ᵥ w = (μ * (μ - 1)) • w) := by
  intro hS μ
  have hv_ne : (hS.eigenvectorBasis i : m ⊕ n → ℝ) ≠ 0 := fun h0 => by
    have hnorm := hS.eigenvectorBasis.orthonormal.1 i
    rw [show hS.eigenvectorBasis i = 0 by ext j; exact congr_fun h0 j, norm_zero] at hnorm
    norm_num at hnorm
  exact (splitPrecondSystem_eigenvalue_eq_iff Ahat μ).1 ⟨_, hv_ne, hS.mulVec_eigenvectorBasis i⟩

/-- Exact spectral norm of `splitPrecondSystem Ahat`:
`‖[[I, Â], [Âᵀ, 0]]‖₂ = (1 + √(1 + 4 σ₁(Â)²)) / 2`. -/
theorem spectralNorm_splitPrecondSystem [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] (Ahat : Matrix m n ℝ) :
    Matrix.spectralNorm (splitPrecondSystem Ahat) =
      (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) / 2 := by
  set σ₁ := Ahat.singularValue 0
  set M := (1 + Real.sqrt (1 + 4 * σ₁ ^ 2)) / 2
  have hσ₁_nn : 0 ≤ σ₁ := Ahat.singularValue_nonneg 0
  have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + 4 * σ₁ ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 4 * σ₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hM_ge_one : 1 ≤ M := by dsimp [M]; linarith
  have hM_nn : 0 ≤ M := by linarith
  have hS : (splitPrecondSystem Ahat).IsHermitian := isHermitian_splitPrecondSystem Ahat
  apply le_antisymm
  · rw [isHermitian_spectralNorm_le_iff hS hM_nn]
    intro i
    set μ := hS.eigenvalues i
    rcases splitPrecondSystem_eigenvalues_cases Ahat i with
      ⟨hμ, _⟩ | ⟨hμ, _⟩ | ⟨_, _, w, hw0, hw⟩
    · dsimp [μ]; rw [hμ]; simpa [abs_one] using hM_ge_one
    · dsimp [μ]; rw [hμ]; simpa [abs_zero] using hM_nn
    · let w' : EuclideanSpace ℝ n := WithLp.toLp 2 w
      have hw'_pos : 0 < ‖w'‖ := norm_pos_iff.mpr fun h0 => hw0 <| by
        funext j; exact congr_fun (congrArg WithLp.ofLp h0) j
      have hquad : ‖Ahat.toEuclideanLin w'‖ ^ 2 = (μ * (μ - 1)) * ‖w'‖ ^ 2 := by
        rw [norm_toEuclideanLin_sq_eq_dot]
        change w ⬝ᵥ ((Ahatᵀ * Ahat) *ᵥ w) = (μ * (μ - 1)) * ‖w'‖ ^ 2
        rw [hw, dotProduct_smul, smul_eq_mul, ← mul_vec_dot_self_eq_norm_sq w']
      have hle_norm : ‖Ahat.toEuclideanLin w'‖ ≤ σ₁ * ‖w'‖ := by
        simpa [σ₁, Matrix.singularValue_zero_eq_spectralNorm] using
          Matrix.norm_toEuclideanLin_le_spectralNorm Ahat w'
      have hle_sq : μ * (μ - 1) ≤ σ₁ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
        rw [hquad, mul_pow] at hsq; nlinarith [sq_pos_of_pos hw'_pos]
      have h2μ : (2 * μ - 1) ^ 2 ≤ (Real.sqrt (1 + 4 * σ₁ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      have habs : |2 * μ - 1| ≤ Real.sqrt (1 + 4 * σ₁ ^ 2) := by
        rw [← sq_abs (2 * μ - 1)] at h2μ
        nlinarith [abs_nonneg (2 * μ - 1), Real.sqrt_nonneg (1 + 4 * σ₁ ^ 2)]
      have ⟨hlow, hhigh⟩ := abs_le.mp habs
      rw [abs_le]; dsimp [M]; constructor <;> linarith
  · by_cases hσ₁0 : σ₁ = 0
    · rw [show M = 1 by simp [M, hσ₁0]]
      have hA0 : Ahat = 0 := by
        rw [← Matrix.spectralNorm_eq_zero_iff, ← Matrix.singularValue_zero_eq_spectralNorm]
        exact hσ₁0
      obtain ⟨i₀⟩ := ‹Nonempty m›
      let v : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim (Pi.single i₀ (1 : ℝ)) 0)
      have hv_norm : ‖v‖ = 1 := by
        rw [EuclideanSpace.norm_eq, show ∑ i : m ⊕ n, ‖v i‖ ^ 2 = 1 by
          rw [Fintype.sum_sum_type]; simp [v, Pi.single_apply], Real.sqrt_one]
      have hSv : (splitPrecondSystem Ahat).toEuclideanLin v = v := by
        ext i; change (splitPrecondSystem Ahat *ᵥ v.ofLp) i = v i
        rw [splitPrecondSystem_def, hA0, Matrix.fromBlocks_mulVec]
        cases i <;> simp [v, Pi.single_apply]
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (splitPrecondSystem Ahat) v
      rwa [hSv, hv_norm, mul_one] at hle
    · have hσ₁_pos : 0 < σ₁ := lt_of_le_of_ne hσ₁_nn (Ne.symm hσ₁0)
      have hn_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
        rw [finrank_euclideanSpace]
        by_contra h0
        have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
        have hA0 : Ahat = 0 := by ext i j; exact (hempty.false j).elim
        exact hσ₁0 (by dsimp [σ₁]; rw [hA0, Matrix.singularValue_zero])
      let e₀ : EuclideanSpace ℝ n := Ahat.toEuclideanLin.rightSingularBasis ⟨0, hn_pos⟩
      have he₀_ne : e₀.ofLp ≠ 0 := fun h0 => by
        have hnorm : ‖e₀‖ = 1 := Ahat.toEuclideanLin.rightSingularBasis.orthonormal.1 ⟨0, hn_pos⟩
        rw [show e₀ = 0 by ext j; exact congr_fun h0 j, norm_zero] at hnorm; norm_num at hnorm
      have heig_w : (Ahatᵀ * Ahat) *ᵥ e₀.ofLp = (σ₁ ^ 2) • e₀.ofLp := by
        have h := Ahat.toEuclideanLin.adjoint_comp_self_rightSingularBasis ⟨0, hn_pos⟩
        rw [LinearMap.comp_apply, toEuclideanLin_adjoint_eq_transpose] at h
        funext j; have hj := congr_fun (congrArg WithLp.ofLp h) j
        change ((Ahatᵀ * Ahat) *ᵥ e₀.ofLp) j = (σ₁ ^ 2 • e₀.ofLp) j
        rw [← Matrix.mulVec_mulVec]; simpa [σ₁, Matrix.singularValue_def] using hj
      have hM_gt_one : 1 < M := by
        have hgt : 1 < Real.sqrt (1 + 4 * σ₁ ^ 2) :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ < Real.sqrt (1 + 4 * σ₁ ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
        dsimp [M]; linarith
      have hM_quad : M * (M - 1) = σ₁ ^ 2 := (mul_sub_one_eq_sq_iff M σ₁).2 (Or.inl rfl)
      rcases (splitPrecondSystem_eigenvalue_eq_iff Ahat M).2
          (Or.inr (Or.inr ⟨by linarith, ne_of_gt hM_gt_one, e₀.ofLp, he₀_ne,
            by rwa [hM_quad]⟩)) with ⟨v, hv0, hv⟩
      let v' : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 v
      have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr fun h0 => hv0 <| by
        funext i; exact congr_fun (congrArg WithLp.ofLp h0) i
      have hSv' : (splitPrecondSystem Ahat).toEuclideanLin v' = M • v' := by
        ext i; exact congr_fun hv i
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (splitPrecondSystem Ahat) v'
      rw [hSv', norm_smul, Real.norm_of_nonneg hM_nn] at hle
      nlinarith

private theorem abs_eigenvalue_ge_of_gram_eigenvector [Fintype m] [Fintype n]
    [DecidableEq n] {Ahat : Matrix m n ℝ} {μ : ℝ} {w : n → ℝ}
    (hw0 : w ≠ 0) (hw : (Ahatᵀ * Ahat) *ᵥ w = (μ * (μ - 1)) • w) :
    (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) / 2 ≤ |μ| := by
  set s := Ahat.singularValue (Fintype.card n - 1)
  have hs_nn : 0 ≤ s := Ahat.singularValue_nonneg _
  let w' : EuclideanSpace ℝ n := WithLp.toLp 2 w
  have hw'_pos : 0 < ‖w'‖ := norm_pos_iff.mpr fun h0 => hw0 <| by
    funext j; exact congr_fun (congrArg WithLp.ofLp h0) j
  have hquad : ‖Ahat.toEuclideanLin w'‖ ^ 2 = (μ * (μ - 1)) * ‖w'‖ ^ 2 := by
    rw [norm_toEuclideanLin_sq_eq_dot]
    change w ⬝ᵥ ((Ahatᵀ * Ahat) *ᵥ w) = (μ * (μ - 1)) * ‖w'‖ ^ 2
    rw [hw, dotProduct_smul, smul_eq_mul, ← mul_vec_dot_self_eq_norm_sq w']
  have hge_sq : s ^ 2 ≤ μ * (μ - 1) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hs_nn (norm_nonneg _))
      (singularValue_min_mul_norm_le_all Ahat w') 2
    rw [hquad, mul_pow] at hsq; nlinarith [sq_pos_of_pos hw'_pos]
  have hsq : (Real.sqrt (1 + 4 * s ^ 2)) ^ 2 ≤ (2 * μ - 1) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  have habs : Real.sqrt (1 + 4 * s ^ 2) ≤ |2 * μ - 1| := by
    rw [← sq_abs (2 * μ - 1)] at hsq
    nlinarith [abs_nonneg (2 * μ - 1), Real.sqrt_nonneg (1 + 4 * s ^ 2)]
  have hrt : 1 ≤ Real.sqrt (1 + 4 * s ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 4 * s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  rcases le_abs.mp habs with hpos | hneg
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

private theorem singularValue_min_pos_of_inj [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    {Ahat : Matrix m n ℝ} (hA : Function.Injective Ahat.mulVec) :
    0 < Ahat.singularValue (Fintype.card n - 1) := by
  apply Matrix.singularValue_pos_of_lt_rank
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (fun _ _ h => hA h), Module.finrank_pi]
  exact Nat.sub_lt Fintype.card_pos zero_lt_one

/-- Sharp spectral norm bound on the inverse of `splitPrecondSystem Ahat` for any full-column-rank
matrix `Â`, accounting for the eigenvalue `1` when `ker(Âᵀ) ≠ 0`. -/
theorem spectralNorm_inv_splitPrecondSystem_le [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {Ahat : Matrix m n ℝ}
    (hA : Function.Injective Ahat.mulVec) :
    Matrix.spectralNorm (splitPrecondSystem Ahat)⁻¹ ≤
      (min 1 ((Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) / 2))⁻¹ := by
  set σ_min := Ahat.singularValue (Fintype.card n - 1)
  have hσ_pos : 0 < σ_min := singularValue_min_pos_of_inj hA
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * σ_min ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * σ_min ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  have hc_pos : 0 < min 1 ((Real.sqrt (1 + 4 * σ_min ^ 2) - 1) / 2) :=
    lt_min zero_lt_one (by linarith)
  have hS : (splitPrecondSystem Ahat).IsHermitian := isHermitian_splitPrecondSystem Ahat
  refine isHermitian_spectralNorm_inv_le_of_abs_eigenvalues_ge hS
    ((isUnit_splitPrecondSystem_iff Ahat).2 hA) hc_pos fun i => ?_
  rcases splitPrecondSystem_eigenvalues_cases Ahat i with
    ⟨hμ, _⟩ | ⟨_, w, hw0, hw⟩ | ⟨_, _, w, hw0, hw⟩
  · rw [hμ]; simp [abs_one]
  · exact (hw0 (hA (hw.trans (Matrix.mulVec_zero _).symm))).elim
  · exact le_trans (min_le_right _ _) (abs_eigenvalue_ge_of_gram_eigenvector hw0 hw)

/-- Refined spectral norm bound on `(splitPrecondSystem Ahat)⁻¹` when `σ_min(Â) ≤ √2` or `m = n`:
the eigenvalue `1` is either not smaller than `(√(1 + 4 σ_min²) - 1) / 2` or absent altogether. -/
theorem spectralNorm_inv_splitPrecondSystem_le_of_le_sqrt_two [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {Ahat : Matrix m n ℝ}
    (hA : Function.Injective Ahat.mulVec)
    (hcond : Ahat.singularValue (Fintype.card n - 1) ≤ Real.sqrt 2 ∨
      Fintype.card m = Fintype.card n) :
    Matrix.spectralNorm (splitPrecondSystem Ahat)⁻¹ ≤
      2 / (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) := by
  set σ_min := Ahat.singularValue (Fintype.card n - 1)
  have hσ_pos : 0 < σ_min := singularValue_min_pos_of_inj hA
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * σ_min ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * σ_min ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  rcases hcond with hle | hcard
  · have hbound := spectralNorm_inv_splitPrecondSystem_le hA
    have hmin_eq : min 1 ((Real.sqrt (1 + 4 * σ_min ^ 2) - 1) / 2) =
        (Real.sqrt (1 + 4 * σ_min ^ 2) - 1) / 2 := by
      apply min_eq_right
      have hsq : 1 + 4 * σ_min ^ 2 ≤ 3 ^ 2 := by
        have h1 := pow_le_pow_left₀ hσ_pos.le hle 2
        rw [Real.sq_sqrt (by norm_num)] at h1; linarith
      have hrt : Real.sqrt (1 + 4 * σ_min ^ 2) ≤ 3 := by
        have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by norm_num)] at this
      linarith
    rwa [hmin_eq, inv_div] at hbound
  · have hS : (splitPrecondSystem Ahat).IsHermitian := isHermitian_splitPrecondSystem Ahat
    have hbound : Matrix.spectralNorm (splitPrecondSystem Ahat)⁻¹ ≤
        ((Real.sqrt (1 + 4 * σ_min ^ 2) - 1) / 2)⁻¹ := by
      refine isHermitian_spectralNorm_inv_le_of_abs_eigenvalues_ge hS
        ((isUnit_splitPrecondSystem_iff Ahat).2 hA) (by linarith) fun i => ?_
      rcases splitPrecondSystem_eigenvalues_cases Ahat i with
        ⟨_, u, hu0, hu⟩ | ⟨_, w, hw0, hw⟩ | ⟨_, _, w, hw0, hw⟩
      · exfalso
        have hsurj : Function.Surjective Ahat.mulVecLin :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hcard])).1
            (fun _ _ h => hA h)
        rcases hsurj u with ⟨w, hw⟩
        exact hu0 <| eq_zero_of_dotProduct_self_eq_zero <| by
          calc u ⬝ᵥ u = u ⬝ᵥ (Ahat *ᵥ w) := by rw [← hw]; rfl
            _ = (Ahatᵀ *ᵥ u) ⬝ᵥ w := (dotProduct_mulVec_transpose Ahat u w).symm
            _ = 0 := by rw [hu, zero_dotProduct]
      · exact (hw0 (hA (hw.trans (Matrix.mulVec_zero _).symm))).elim
      · exact abs_eigenvalue_ge_of_gram_eigenvector hw0 hw
    rwa [inv_div] at hbound

/-! ### Part 4: Exact Schur Complement Left-Preconditioned Matrix `M_b⁻¹ Ã` -/

/-- For positive definite `D` and full-column-rank `A`, the normal matrix `Aᵀ D A` is
symmetric positive definite. -/
theorem posDef_transpose_mul_mul [Fintype m] [Fintype n]
    {D : Matrix m m ℝ} {A : Matrix m n ℝ} (hD : D.PosDef) (hA : Function.Injective A.mulVec) :
    (Aᵀ * D * A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hD' := (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2
  have hDsymm : Dᵀ = D := hD.isHermitian.eq
  refine ⟨by simp [Matrix.IsHermitian, Matrix.mul_assoc, hDsymm], fun x hx => ?_⟩
  have hAx : A *ᵥ x ≠ 0 := fun h0 => hx (hA (h0.trans (Matrix.mulVec_zero _).symm))
  have hdot : star x ⬝ᵥ ((Aᵀ * D * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (D *ᵥ (A *ᵥ x)) := by
    simp only [star_trivial]
    calc
      x ⬝ᵥ ((Aᵀ * D * A) *ᵥ x) = (Aᵀ *ᵥ (D *ᵥ (A *ᵥ x))) ⬝ᵥ x := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
      _ = (A *ᵥ x) ⬝ᵥ (D *ᵥ (A *ᵥ x)) := by
        rw [dotProduct_mulVec_transpose, dotProduct_comm]
  rw [hdot]; exact hD' hAx

/-- Exact left-preconditioned augmented matrix `M_b⁻¹ Ã` for the exact Schur complement
`Ĉ = α⁻¹ Aᵀ D A` (repairing the off-diagonal block typos in the source paper). -/
theorem blockDiagPrecond_inv_mul_augmentedMatrix_exact [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {α : ℝ} {D : Matrix m m ℝ} {A : Matrix m n ℝ}
    (hα : α ≠ 0) (hD : D.PosDef) (hA : Function.Injective A.mulVec) :
    (blockDiagPrecond α D (α⁻¹ • (Aᵀ * D * A)))⁻¹ * augmentedMatrix α D A =
      Matrix.fromBlocks 1 (α⁻¹ • (D * A)) (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) 0 := by
  have hADA : (Aᵀ * D * A).PosDef := posDef_transpose_mul_mul hD hA
  have hD_inv : D⁻¹ * D = 1 :=
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).1 hD.isUnit)
  have hADA_inv : (Aᵀ * D * A) * (Aᵀ * D * A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hADA.isUnit)
  have hMb_inv : (blockDiagPrecond α D (α⁻¹ • (Aᵀ * D * A)))⁻¹ =
      Matrix.fromBlocks (α⁻¹ • D) 0 0 (α • (Aᵀ * D * A)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [blockDiagPrecond_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
    rw [mul_inv_cancel₀ hα, inv_mul_cancel₀ hα, one_smul, one_smul, hD_inv, hADA_inv,
      Matrix.fromBlocks_one]
  rw [hMb_inv, augmentedMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
  rw [mul_inv_cancel₀ hα, one_smul,
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).1 hD.isUnit)]

/-- The exact left-preconditioned matrix `T = [[I, α⁻¹ D A], [α (Aᵀ D A)⁻¹ Aᵀ, 0]]` satisfies
the cubic annihilating polynomial `(T - I)(T² - T - I) = 0`. -/
theorem exactLeftPrecond_annihilating_poly [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {α : ℝ} {D : Matrix m m ℝ} {A : Matrix m n ℝ}
    (hα : α ≠ 0) (hD : D.PosDef) (hA : Function.Injective A.mulVec) :
    let T : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
      Matrix.fromBlocks 1 (α⁻¹ • (D * A)) (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) 0
    (T - 1) * (T * T - T - 1) = 0 := by
  intro T
  have hADA_inv : (Aᵀ * D * A)⁻¹ * (Aᵀ * D * A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
      (posDef_transpose_mul_mul hD hA).isUnit)
  have h22 : (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) * (α⁻¹ • (D * A)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]
    simpa [Matrix.mul_assoc] using hADA_inv
  set P : Matrix m m ℝ := D * A * (Aᵀ * D * A)⁻¹ * Aᵀ
  have h11 : (α⁻¹ • (D * A)) * (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) = P := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
    simp only [P, Matrix.mul_assoc]
  have hT2 : T * T = Matrix.fromBlocks (1 + P) (α⁻¹ • (D * A))
      (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) 1 := by
    dsimp [T]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, h11, h22]
  have hquad : T * T - T - 1 = Matrix.fromBlocks (P - 1) 0 0 0 := by
    rw [hT2]; dsimp [T]; ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
  have hlin : T - 1 = Matrix.fromBlocks 0 (α⁻¹ • (D * A))
      (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) (-1) := by
    dsimp [T]; ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
  rw [hlin, hquad, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have h21 : (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) * (P - 1) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one]
    have hprod : (Aᵀ * D * A)⁻¹ * Aᵀ * P = (Aᵀ * D * A)⁻¹ * Aᵀ := by
      calc (Aᵀ * D * A)⁻¹ * Aᵀ * P
          = ((Aᵀ * D * A)⁻¹ * (Aᵀ * D * A)) * ((Aᵀ * D * A)⁻¹ * Aᵀ) := by
            simp only [P, Matrix.mul_assoc]
        _ = (Aᵀ * D * A)⁻¹ * Aᵀ := by rw [hADA_inv, Matrix.one_mul]
    rw [hprod, sub_self, smul_zero]
  rw [h21]; exact Matrix.fromBlocks_zero

/-- Complete real eigenvalue description of the exact left-preconditioned matrix `T`:
all eigenvalues lie in `{1, (1 ± √5) / 2}`, both golden-ratio roots are eigenvalues whenever
`[Nonempty n]`, and `1` is an eigenvalue iff `ker(Aᵀ) ≠ 0` (which holds whenever `card n < card m`).
-/
theorem exactLeftPrecond_eigenvalues [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {α : ℝ} {D : Matrix m m ℝ} {A : Matrix m n ℝ}
    (hα : α ≠ 0) (hD : D.PosDef) (hA : Function.Injective A.mulVec) :
    let T : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
      Matrix.fromBlocks 1 (α⁻¹ • (D * A)) (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) 0
    (∀ μ : ℝ, (∃ v : m ⊕ n → ℝ, v ≠ 0 ∧ T *ᵥ v = μ • v) →
      μ ∈ ({1, (1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2} : Set ℝ)) ∧
    (Nonempty n →
      (∃ v : m ⊕ n → ℝ, v ≠ 0 ∧ T *ᵥ v = ((1 + Real.sqrt 5) / 2) • v) ∧
      (∃ v : m ⊕ n → ℝ, v ≠ 0 ∧ T *ᵥ v = ((1 - Real.sqrt 5) / 2) • v)) ∧
    ((∃ v : m ⊕ n → ℝ, v ≠ 0 ∧ T *ᵥ v = (1 : ℝ) • v) ↔
      ∃ u : m → ℝ, u ≠ 0 ∧ Aᵀ *ᵥ u = 0) ∧
    (Fintype.card n < Fintype.card m → ∃ u : m → ℝ, u ≠ 0 ∧ Aᵀ *ᵥ u = 0) := by
  intro T
  have hADA : (Aᵀ * D * A).PosDef := posDef_transpose_mul_mul hD hA
  have hADA_inv : (Aᵀ * D * A)⁻¹ * (Aᵀ * D * A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hADA.isUnit)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro μ ⟨v, hv0, hv⟩
    have hT2 : (T * T) *ᵥ v = (μ * μ) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    have hpoly : ((T - 1) * (T * T - T - 1)) *ᵥ v = ((μ - 1) * (μ * μ - μ - 1)) • v := by
      have hqv : (T * T - T - 1) *ᵥ v = (μ * μ - μ - 1) • v := by
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hT2, hv, Matrix.one_mulVec]
        funext i; simp [sub_mul]
      rw [← Matrix.mulVec_mulVec, hqv, Matrix.mulVec_smul, Matrix.sub_mulVec, hv,
        Matrix.one_mulVec]
      funext i; simp; ring
    rw [exactLeftPrecond_annihilating_poly hα hD hA, Matrix.zero_mulVec] at hpoly
    rcases mul_eq_zero.mp ((smul_eq_zero.mp hpoly.symm).resolve_right hv0) with h1 | h2
    · left; linarith
    · have hroots := (mul_sub_one_eq_sq_iff μ 1).1 (by linarith)
      rw [show (1 : ℝ) + 4 * 1 ^ 2 = 5 by norm_num] at hroots
      right; exact hroots
  · rintro ⟨j₀⟩
    have hroot : ∀ r : ℝ, r ^ 2 - r - 1 = 0 → ∃ v : m ⊕ n → ℝ, v ≠ 0 ∧ T *ᵥ v = r • v := by
      intro r hr
      let w : n → ℝ := Pi.single j₀ (1 : ℝ)
      let u : m → ℝ := (α⁻¹ * r) • ((D * A) *ᵥ w)
      refine ⟨Sum.elim u w, fun h0 => by have := congr_fun h0 (Sum.inr j₀); simp [w] at this, ?_⟩
      dsimp [T]; rw [Matrix.fromBlocks_mulVec]
      funext i; cases i with
      | inl i =>
        simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Matrix.smul_mulVec,
          Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr, u]
        have hr2 : α⁻¹ * r + α⁻¹ = r * (α⁻¹ * r) := by
          have : r + 1 = r * r := by nlinarith
          calc α⁻¹ * r + α⁻¹ = α⁻¹ * (r + 1) := by ring
            _ = r * (α⁻¹ * r) := by rw [this]; ring
        calc α⁻¹ * r * ((D * A) *ᵥ w) i + α⁻¹ * ((D * A) *ᵥ w) i
            = (α⁻¹ * r + α⁻¹) * ((D * A) *ᵥ w) i := by ring
          _ = r * (α⁻¹ * r * ((D * A) *ᵥ w) i) := by rw [hr2]; ring
      | inr j =>
        simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
          Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl, u]
        have hassoc : ((Aᵀ * D * A)⁻¹ * Aᵀ) * (D * A) = 1 := by
          simpa [Matrix.mul_assoc] using hADA_inv
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hassoc, Matrix.one_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    exact ⟨hroot _ (by nlinarith), hroot _ (by nlinarith)⟩
  · constructor
    · rintro ⟨v, hv0, hv⟩
      let u : m → ℝ := v ∘ Sum.inl
      let w : n → ℝ := v ∘ Sum.inr
      have hv_eq : v = Sum.elim u w := by funext i; cases i <;> rfl
      rw [hv_eq, one_smul] at hv; dsimp [T] at hv; rw [Matrix.fromBlocks_mulVec] at hv
      have h1 : α⁻¹ • ((D * A) *ᵥ w) = 0 := by
        funext i; have hi := congr_fun hv (Sum.inl i)
        simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Matrix.smul_mulVec,
          Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr] at hi
        simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; linarith
      have hDAw : (D * A) *ᵥ w = 0 := (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hα)
      have hAw : A *ᵥ w = 0 := by
        have hD_inv : D⁻¹ * D = 1 :=
          Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).1 hD.isUnit)
        calc A *ᵥ w = D⁻¹ *ᵥ ((D * A) *ᵥ w) := by
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hD_inv, Matrix.one_mul]
          _ = 0 := by rw [hDAw, Matrix.mulVec_zero]
      have hw0 : w = 0 := hA (hAw.trans (Matrix.mulVec_zero _).symm)
      have h2 : α • (((Aᵀ * D * A)⁻¹ * Aᵀ) *ᵥ u) = 0 := by
        funext j; have hj := congr_fun hv (Sum.inr j)
        simpa [Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
          Sum.elim_comp_inl, hw0] using hj
      have h2' : ((Aᵀ * D * A)⁻¹ * Aᵀ) *ᵥ u = 0 := (smul_eq_zero.mp h2).resolve_left hα
      have hAu : Aᵀ *ᵥ u = 0 := by
        have hADA_mul : (Aᵀ * D * A) * (Aᵀ * D * A)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hADA.isUnit)
        calc Aᵀ *ᵥ u = (Aᵀ * D * A) *ᵥ (((Aᵀ * D * A)⁻¹ * Aᵀ) *ᵥ u) := by
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hADA_mul, Matrix.one_mul]
          _ = 0 := by rw [h2', Matrix.mulVec_zero]
      exact ⟨u, fun hu0 => hv0 (by rw [hv_eq, hu0, hw0]; funext i; cases i <;> rfl), hAu⟩
    · rintro ⟨u, hu0, hu⟩
      refine ⟨Sum.elim u 0, fun h0 => hu0 (by funext i; simpa using congr_fun h0 (Sum.inl i)), ?_⟩
      dsimp [T]; rw [Matrix.fromBlocks_mulVec, one_smul]
      funext i; cases i with
      | inl i => simp
      | inr j =>
        simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
          Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl]
        rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]; simp
  · intro hcard
    have hnotinj : ¬ Function.Injective Aᵀ.mulVecLin := fun hinj => by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi] at hle; omega
    rw [← LinearMap.ker_eq_bot] at hnotinj
    obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnotinj
    exact ⟨u, hu0, hu_mem⟩

/-- The exact Schur complement left-preconditioned matrix `T` is diagonalizable over `ℝ` with
diagonal entries in `{1, (1 + √5) / 2, (1 - √5) / 2}`. -/
theorem exactLeftPrecond_isDiagonalizable [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {α : ℝ} {D : Matrix m m ℝ} {A : Matrix m n ℝ}
    (hα : α ≠ 0) (hD : D.PosDef) (hA : Function.Injective A.mulVec) :
    let T : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
      Matrix.fromBlocks 1 (α⁻¹ • (D * A)) (α • ((Aᵀ * D * A)⁻¹ * Aᵀ)) 0
    ∃ P : Matrix (m ⊕ n) (m ⊕ n) ℝ, IsUnit P ∧
      ∃ d : m ⊕ n → ℝ, P⁻¹ * T * P = Matrix.diagonal d ∧
        ∀ i, d i ∈ ({1, (1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2} : Set ℝ) := by
  intro T
  have hADA : (Aᵀ * D * A).PosDef := posDef_transpose_mul_mul hD hA
  let R : Matrix m n ℝ := CFC.sqrt D * A * hADA.invSqrt
  let K : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks (CFC.sqrt D) 0 0 (α • hADA.invSqrt)
  let Kinv : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    Matrix.fromBlocks hD.invSqrt 0 0 (α⁻¹ • CFC.sqrt (Aᵀ * D * A))
  have hKKinv : K * Kinv = 1 := by
    dsimp [K, Kinv]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
    rw [inv_mul_cancel₀ hα, one_smul, hD.sqrt_mul_invSqrt, hADA.invSqrt_mul_sqrt,
      Matrix.fromBlocks_one]
  have hKinvK : Kinv * K = 1 := mul_eq_one_symm hKKinv
  have hsim : Kinv * T * K = splitPrecondSystem R := by
    dsimp [K, Kinv, T]
    rw [splitPrecondSystem_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
    have hD_fac : hD.invSqrt * D = CFC.sqrt D := by
      calc hD.invSqrt * D = (hD.invSqrt * CFC.sqrt D) * CFC.sqrt D := by
            rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
        _ = CFC.sqrt D := by rw [hD.invSqrt_mul_sqrt, Matrix.one_mul]
    have hADA_fac : CFC.sqrt (Aᵀ * D * A) * (Aᵀ * D * A)⁻¹ = hADA.invSqrt := by
      calc CFC.sqrt (Aᵀ * D * A) * (Aᵀ * D * A)⁻¹
          = CFC.sqrt (Aᵀ * D * A) * (hADA.invSqrt * hADA.invSqrt) :=
            congrArg (CFC.sqrt (Aᵀ * D * A) * ·) hADA.invSqrt_mul_invSqrt.symm
        _ = (CFC.sqrt (Aᵀ * D * A) * hADA.invSqrt) * hADA.invSqrt := (Matrix.mul_assoc _ _ _).symm
        _ = hADA.invSqrt := by rw [hADA.sqrt_mul_invSqrt, Matrix.one_mul]
    have hsqrtD_symm : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
      rw [← Matrix.inv_eq_right_inv hD.invSqrt_mul_sqrt]
      exact hD.posDef_invSqrt.inv.isHermitian.eq
    rw [hD.invSqrt_mul_sqrt, mul_inv_cancel₀ hα, one_smul, one_smul]
    congr 1
    · calc hD.invSqrt * (D * A) * hADA.invSqrt = (hD.invSqrt * D) * A * hADA.invSqrt := by
            simp only [Matrix.mul_assoc]
        _ = R := by rw [hD_fac]
    · calc CFC.sqrt (Aᵀ * D * A) * ((Aᵀ * D * A)⁻¹ * Aᵀ) * CFC.sqrt D
          = (CFC.sqrt (Aᵀ * D * A) * (Aᵀ * D * A)⁻¹) * Aᵀ * CFC.sqrt D := by
            simp only [Matrix.mul_assoc]
        _ = Rᵀ := by
            rw [hADA_fac]; dsimp [R]
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hADA.isSymm_invSqrt.eq,
              hsqrtD_symm, Matrix.mul_assoc]
  set S := splitPrecondSystem R
  have hS : S.IsHermitian := isHermitian_splitPrecondSystem R
  let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := (hS.eigenvectorUnitary : Matrix (m ⊕ n) (m ⊕ n) ℝ)
  let Ustar : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    ((star hS.eigenvectorUnitary : Matrix.unitaryGroup (m ⊕ n) ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ)
  have hUUstar : U * Ustar = 1 := by
    change ((hS.eigenvectorUnitary * star hS.eigenvectorUnitary :
      Matrix.unitaryGroup (m ⊕ n) ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ) = 1; simp
  have hdiag : Ustar * S * U = Matrix.diagonal hS.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_apply, U, Ustar] using hS.conjStarAlgAut_star_eigenvectorUnitary
  let P : Matrix (m ⊕ n) (m ⊕ n) ℝ := K * U
  let Pinv : Matrix (m ⊕ n) (m ⊕ n) ℝ := Ustar * Kinv
  have hPPinv : P * Pinv = 1 := by
    dsimp [P, Pinv]
    calc K * U * (Ustar * Kinv) = K * (U * Ustar) * Kinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUstar, Matrix.mul_one, hKKinv]
  have hPinvP : Pinv * P = 1 := mul_eq_one_symm hPPinv
  have hP_inv : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  have hPTP : P⁻¹ * T * P = Matrix.diagonal hS.eigenvalues := by
    rw [hP_inv]; dsimp [P, Pinv]
    calc Ustar * Kinv * T * (K * U) = Ustar * (Kinv * T * K) * U := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hS.eigenvalues := by rw [hsim, hdiag]
  refine ⟨P, isUnit_of_mul_eq_one_sq hPPinv, hS.eigenvalues, hPTP, fun i => ?_⟩
  apply (exactLeftPrecond_eigenvalues hα hD hA).1
  refine ⟨P *ᵥ Pi.single i (1 : ℝ), fun hv0 => ?_, ?_⟩
  · have h1 : Pinv *ᵥ (P *ᵥ Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
      rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at h1; have := congr_fun h1 i; simp at this
  · have hPmul : P * (Pinv * T * P) = T * P := by
      calc P * (Pinv * T * P) = (P * Pinv) * (T * P) := by simp only [Matrix.mul_assoc]
        _ = T * P := by rw [hPPinv, Matrix.one_mul]
    calc T *ᵥ (P *ᵥ Pi.single i (1 : ℝ))
        = (P * (P⁻¹ * T * P)) *ᵥ Pi.single i (1 : ℝ) := by
          rw [Matrix.mulVec_mulVec, hP_inv, hPmul]
      _ = P *ᵥ (Matrix.diagonal hS.eigenvalues *ᵥ Pi.single i (1 : ℝ)) := by
          rw [hPTP, Matrix.mulVec_mulVec]
      _ = hS.eigenvalues i • (P *ᵥ Pi.single i (1 : ℝ)) := by
          rw [show Matrix.diagonal hS.eigenvalues *ᵥ Pi.single i (1 : ℝ) =
            hS.eigenvalues i • Pi.single i (1 : ℝ) by
              funext j; simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply,
                smul_eq_mul, mul_ite, mul_one, mul_zero]; by_cases h : j = i <;> simp [h],
            Matrix.mulVec_smul]

/-! ### Part 5: Condition Number Bounds, Errata Counterexamples, and Non-Vacuity Witness -/

/-- Sharp `∞`-norm condition number bound for `splitPrecondSystem Ahat` valid for all
full-column-rank `Â`, incorporating the `min 2 (√(1 + 4 σ_min²) - 1)` denominator term from the
eigenvalue `1`. -/
theorem condInfty_splitPrecondSystem_le_sharp [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n] {Ahat : Matrix m n ℝ}
    (hA : Function.Injective Ahat.mulVec) :
    condInfty (splitPrecondSystem Ahat) ≤
      ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
        (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
        min 2 (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) := by
  set S := splitPrecondSystem Ahat
  refine le_trans
    (condInfty_le_card_mul_spectralNorm ((isUnit_splitPrecondSystem_iff Ahat).2 hA)) ?_
  have hS_norm := spectralNorm_splitPrecondSystem Ahat
  have hSinv_norm := spectralNorm_inv_splitPrecondSystem_le hA
  have hmin_eq :
      min 1 ((Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) / 2) =
      min 2 (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) / 2 := by
    have h12 : (1 : ℝ) = 2 / 2 := by norm_num
    conv_lhs => arg 1; rw [h12]
    rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul_le : Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹ ≤
      (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
        min 2 (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) := by
    calc Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹
        ≤ ((1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) / 2) *
          (min 1 ((Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) /
            2))⁻¹ := by
          rw [← hS_norm]
          exact mul_le_mul_of_nonneg_left hSinv_norm (Matrix.spectralNorm_nonneg S)
      _ = (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
          min 2 (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) := by
          rw [hmin_eq, inv_div]; ring
  calc ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
        (Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹)
      ≤ ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
        ((1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
          min 2 (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1)) :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
        (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
        min 2 (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) := by ring

/-- Exact printed `∞`-norm condition number bound under the sharp hypothesis
`σ_min(Â) ≤ √2 ∨ card m = card n`. -/
theorem condInfty_splitPrecondSystem_le_of_le_sqrt_two [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n] {Ahat : Matrix m n ℝ}
    (hA : Function.Injective Ahat.mulVec)
    (hcond : Ahat.singularValue (Fintype.card n - 1) ≤ Real.sqrt 2 ∨
      Fintype.card m = Fintype.card n) :
    condInfty (splitPrecondSystem Ahat) ≤
      |1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)| /
        |1 - Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2)| *
        ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) := by
  set S := splitPrecondSystem Ahat
  have hσ_pos : 0 < Ahat.singularValue (Fintype.card n - 1) := singularValue_min_pos_of_inj hA
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) :=
        Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)),
    show |1 - Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2)| =
      Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1 by
        rw [abs_of_neg (by linarith)]; ring]
  have hS_norm := spectralNorm_splitPrecondSystem Ahat
  have hSinv_norm := spectralNorm_inv_splitPrecondSystem_le_of_le_sqrt_two hA hcond
  have hmul_le : Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹ ≤
      (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
        (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) := by
    calc Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹
        ≤ ((1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) / 2) *
          (2 / (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1)) := by
          rw [← hS_norm]
          exact mul_le_mul_of_nonneg_left hSinv_norm (Matrix.spectralNorm_nonneg S)
      _ = (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
          (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) := by ring
  calc condInfty S
      ≤ ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
        (Matrix.spectralNorm S * Matrix.spectralNorm S⁻¹) :=
        condInfty_le_card_mul_spectralNorm ((isUnit_splitPrecondSystem_iff Ahat).2 hA)
    _ ≤ ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) *
        ((1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
          (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1)) :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = (1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)) /
        (Real.sqrt (1 + 4 * Ahat.singularValue (Fintype.card n - 1) ^ 2) - 1) *
        ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) := by ring

/-- Exact Schur complement specialization: when `Ĉ = α⁻¹ Aᵀ D A`, every singular value of `Â`
equals `1`, yielding `κ_∞(M_b^{-1/2} Ã M_b^{-1/2}) ≤ ((1 + √5) / (√5 - 1)) * (n + m)`. -/
theorem condInfty_splitPrecondSystem_exact_schur [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    {α : ℝ} {D : Matrix m m ℝ} {A : Matrix m n ℝ}
    (hα : 0 < α) (hD : D.PosDef)
    (hαD : (α • D⁻¹).PosDef) (hC : (α⁻¹ • (Aᵀ * D * A)).PosDef) :
    condInfty (splitPrecondSystem (splitScaledMatrix hαD hC A)) ≤
      ((1 + Real.sqrt 5) / (Real.sqrt 5 - 1)) *
        ((Fintype.card n : ℝ) + (Fintype.card m : ℝ)) := by
  set Ahat := splitScaledMatrix hαD hC A
  have heq : ∀ y : n → ℝ,
      1 * (y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y)) ≤ y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ∧
      y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ≤ 1 * (y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y)) :=
    fun y => by simp
  have hsv : ∀ k < Fintype.card n, Ahat.singularValue k = 1 := fun k hk => by
    have ⟨hlo, hhi⟩ := singularValue_sq_bounds_of_spectralEquiv hα hD hαD hC A heq hk
    nlinarith [Ahat.singularValue_nonneg k]
  have hsv0 : Ahat.singularValue 0 = 1 := hsv 0 Fintype.card_pos
  have hsvmin : Ahat.singularValue (Fintype.card n - 1) = 1 :=
    hsv (Fintype.card n - 1) (Nat.sub_lt Fintype.card_pos zero_lt_one)
  have hAhat_inj : Function.Injective Ahat.mulVec := by
    have hnorm := (spectralEquiv_iff_norm_splitScaledMatrix hα hD hαD hC A).1 heq
    intro x y hxy
    let z : EuclideanSpace ℝ n := WithLp.toLp 2 (x - y)
    have hdiff : Ahat *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hAz : Ahat.toEuclideanLin z = 0 := by ext i; exact congr_fun hdiff i
    have hz := (hnorm z).1
    rw [hAz, norm_zero, zero_pow two_ne_zero, one_mul] at hz
    have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    funext j; exact sub_eq_zero.mp (congr_fun (congrArg WithLp.ofLp hz0) j)
  have hle_sqrt2 : Ahat.singularValue (Fintype.card n - 1) ≤ Real.sqrt 2 := by
    rw [hsvmin]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hbound := condInfty_splitPrecondSystem_le_of_le_sqrt_two hAhat_inj (Or.inl hle_sqrt2)
  rw [hsv0, hsvmin, show (1 : ℝ) + 4 * 1 ^ 2 = 5 by norm_num] at hbound
  have hsqrt5 : 1 < Real.sqrt 5 :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [abs_of_nonneg (by linarith),
    show |1 - Real.sqrt 5| = Real.sqrt 5 - 1 by rw [abs_of_neg (by linarith)]; ring] at hbound
  exact hbound

/-- Explicit counterexample showing that without `σ_min(Â) ≤ √2` or `m = n`, the eigenvalue `1`
lies outside `(1 ± √(1 + 4 σ_k²)) / 2` and the unrestricted `∞`-norm condition number bound
fails strictly. -/
theorem counterexample_cond_block_bound :
    ∃ (α : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (Chat : Matrix (Fin 1) (Fin 1) ℝ)
      (hC : Chat.PosDef) (hαD : (α • D⁻¹).PosDef),
      0 < α ∧ (∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d) ∧
      D.PosDef ∧ Function.Injective A.mulVec ∧
      (∃ γ δ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ y : Fin 1 → ℝ,
        γ * (y ⬝ᵥ (Chat *ᵥ y)) ≤ y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ∧
        y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ≤ δ * (y ⬝ᵥ (Chat *ᵥ y))) ∧
      let Ahat := splitScaledMatrix hαD hC A
      Ahat.singularValue 0 = 5 ∧
      (∃ v : Fin 2 ⊕ Fin 1 → ℝ, v ≠ 0 ∧ splitPrecondSystem Ahat *ᵥ v = (1 : ℝ) • v) ∧
      (1 ≠ (1 + Real.sqrt (1 + 4 * (5 : ℝ) ^ 2)) / 2 ∧
       1 ≠ (1 - Real.sqrt (1 + 4 * (5 : ℝ) ^ 2)) / 2) ∧
      condInfty (splitPrecondSystem Ahat) = 6 ∧
      |1 + Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)| /
        |1 - Real.sqrt (1 + 4 * Ahat.singularValue 0 ^ 2)| *
        ((Fintype.card (Fin 1) : ℝ) + (Fintype.card (Fin 2) : ℝ)) <
        condInfty (splitPrecondSystem Ahat) := by
  let α : ℝ := 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let Chat : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ) / 25]
  have hα : 0 < α := zero_lt_one
  have hD_diag : ∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d :=
    ⟨![1, 1], fun i => by fin_cases i <;> norm_num,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [D]⟩
  have hD : D.PosDef := Matrix.PosDef.one
  have hC : Chat.PosDef := by
    rw [show Chat = Matrix.diagonal ![(1 : ℝ) / 25] by
        ext i j; fin_cases i; fin_cases j; simp [Chat],
      Matrix.posDef_diagonal_iff]
    intro i; fin_cases i; norm_num
  have hαD : (α • D⁻¹).PosDef := posDef_smul_inv hα hD
  have hA_inj : Function.Injective A.mulVec := fun x y hxy => by
    funext i; fin_cases i; simpa [A, Matrix.mulVec, dotProduct] using congr_fun hxy 0
  have hspec : ∃ γ δ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ y : Fin 1 → ℝ,
      γ * (y ⬝ᵥ (Chat *ᵥ y)) ≤ y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ∧
      y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ≤ δ * (y ⬝ᵥ (Chat *ᵥ y)) := by
    refine ⟨25, 25, by norm_num, le_rfl, fun y => ?_⟩
    have hADA : α⁻¹ • (Aᵀ * D * A) = !![(1 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      simp [α, A, D, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hADA]
    simp only [Chat, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    constructor <;> linarith
  refine ⟨α, D, A, Chat, hC, hαD, hα, hD_diag, hD, hA_inj, hspec, ?_⟩
  dsimp only
  have hαD_invSqrt : hαD.invSqrt = 1 := by rw [invSqrt_smul_inv_eq hα hD hαD]; simp [α, D]
  have hC_invSqrt : hC.invSqrt = !![(5 : ℝ)] := by
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(1 : ℝ) / 5]
    have hB_pos : B.PosDef := by
      rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i; norm_num
    have hBB : B * B = Chat := by
      ext i j; fin_cases i; fin_cases j; simp [B, Chat, Matrix.mul_apply]; norm_num
    rw [hC.invSqrt_def, show CFC.sqrt Chat = B by
      rw [← hBB]; exact CFC.sqrt_mul_self B hB_pos.posSemidef.nonneg]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply]
  have hAhat_eq : splitScaledMatrix hαD hC A = !![(5 : ℝ); 0] := by
    rw [splitScaledMatrix_def, hαD_invSqrt, hC_invSqrt, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hsv0 : (splitScaledMatrix hαD hC A).singularValue 0 = 5 := by
    rw [hAhat_eq, Matrix.singularValue_zero_eq_spectralNorm]
    apply le_antisymm
    · rw [Matrix.spectralNorm_le_iff (by norm_num)]
      intro x
      have hsq : ‖(!![(5 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin x‖ ^ 2 =
          (5 * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
        change ∑ i : Fin 2, ‖((!![(5 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ x.ofLp) i‖ ^ 2 =
          5 ^ 2 * ∑ j : Fin 1, ‖x j‖ ^ 2
        simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, mul_pow, sq_abs]
      nlinarith [norm_nonneg ((!![(5 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin x),
        norm_nonneg x]
    · let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      have hx : ‖x‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x]
      have hAx : ‖(!![(5 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin x‖ = 5 := by
        rw [EuclideanSpace.norm_eq, show ∑ i : Fin 2,
          ‖((!![(5 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin x) i‖ ^ 2 = 5 ^ 2 by
          change ∑ i : Fin 2, ‖((!![(5 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ x.ofLp) i‖ ^ 2 = _
          simp [Fin.sum_univ_two, x, Matrix.mulVec, dotProduct],
          Real.sqrt_sq (by norm_num)]
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm
        (!![(5 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ) x
      rwa [hx, hAx, mul_one] at hle
  have heig1 : ∃ v : Fin 2 ⊕ Fin 1 → ℝ, v ≠ 0 ∧
      splitPrecondSystem (splitScaledMatrix hαD hC A) *ᵥ v = (1 : ℝ) • v := by
    refine ⟨Sum.elim ![0, 1] ![0], fun h0 => by have := congr_fun h0 (Sum.inl 1); norm_num at this,
      ?_⟩
    rw [hAhat_eq, splitPrecondSystem_def, Matrix.fromBlocks_mulVec, one_smul]
    funext i; rcases i with i | j
    · fin_cases i <;> simp
    · fin_cases j; simp
  set r : ℝ := Real.sqrt (1 + 4 * (5 : ℝ) ^ 2)
  have hsqrt101 : 10 < r := by
    dsimp [r]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne_roots : 1 ≠ (1 + r) / 2 ∧ 1 ≠ (1 - r) / 2 :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  set S := splitPrecondSystem (splitScaledMatrix hαD hC A)
  let Sinv : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks !![0, 0; 0, (1 : ℝ)] !![(1 : ℝ) / 5; 0] !![(1 : ℝ) / 5, 0] !![-(1 : ℝ) / 25]
  have hSSinv : S * Sinv = 1 := by
    dsimp [S, Sinv]
    rw [hAhat_eq, splitPrecondSystem_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hnormS : Matrix.linftyOpNorm S = 6 := by
    apply le_antisymm
    · rw [linftyOpNorm_le_iff (by norm_num)]
      intro i; dsimp [S]; rw [hAhat_eq, splitPrecondSystem_def, Fintype.sum_sum_type]
      rcases i with i | j
      · fin_cases i <;> simp [Fin.sum_univ_two]; norm_num
      · fin_cases j; simp [Fin.sum_univ_two]; norm_num
    · have hrow := rowSum_abs_le_linftyOpNorm S (Sum.inl 0)
      have hsum : ∑ j : Fin 2 ⊕ Fin 1, |S (Sum.inl 0) j| = 6 := by
        dsimp [S]
        rw [hAhat_eq, splitPrecondSystem_def, Fintype.sum_sum_type]
        simp [Fin.sum_univ_two]
        norm_num
      linarith
  have hnormSinv : Matrix.linftyOpNorm S⁻¹ = 1 := by
    rw [Matrix.inv_eq_right_inv hSSinv]
    apply le_antisymm
    · rw [linftyOpNorm_le_iff (by norm_num)]
      intro i; dsimp [Sinv]; rw [Fintype.sum_sum_type]
      rcases i with i | j
      · fin_cases i <;> simp [Fin.sum_univ_two]; norm_num
      · fin_cases j; simp [Fin.sum_univ_two]; norm_num
    · have hrow := rowSum_abs_le_linftyOpNorm Sinv (Sum.inl 1)
      rw [Fintype.sum_sum_type] at hrow; dsimp [Sinv] at hrow ⊢
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, abs_zero, abs_one, zero_add,
        Finset.sum_const_zero, add_zero] at hrow
      exact hrow
  have hcond : condInfty S = 6 := by
    rw [condInfty_of_isUnit (isUnit_of_mul_eq_one_sq hSSinv), hnormS, hnormSinv, mul_one]
  refine ⟨hsv0, heig1, hne_roots, hcond, ?_⟩
  rw [hsv0, hcond]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
  change |1 + r| / |1 - r| * (1 + 2) < 6
  rw [abs_of_nonneg (by linarith),
    show |1 - r| = r - 1 by rw [abs_of_neg (by linarith)]; ring,
    div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  linarith

/-- Explicit counterexample showing that the printed left-preconditioned block matrix
`[[I, α⁻¹ Aᵀ D], [α⁻¹ A (Aᵀ D A)⁻¹, 0]]` differs from the true matrix `M_b⁻¹ Ã` and fails to have
eigenvalues satisfying `λ² - λ - 1 = 0`. -/
theorem counterexample_left_precond_block_formula :
    let α : ℝ := 2
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M_true := (blockDiagPrecond α D (α⁻¹ • (Aᵀ * D * A)))⁻¹ * augmentedMatrix α D A
    let M_printed : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 (α⁻¹ • (Aᵀ * D)) (α⁻¹ • (A * (Aᵀ * D * A)⁻¹)) 0
    M_true = Matrix.fromBlocks 1 (!![(2 : ℝ)⁻¹]) (!![(2 : ℝ)]) 0 ∧
    M_true ≠ M_printed ∧
    ∀ μ : ℝ, (∃ v : Fin 1 ⊕ Fin 1 → ℝ, v ≠ 0 ∧ M_printed *ᵥ v = μ • v) →
      μ ^ 2 - μ - 1 ≠ 0 := by
  intro α D A M_true M_printed
  have htrue : M_true = Matrix.fromBlocks 1 (!![(2 : ℝ)⁻¹]) (!![(2 : ℝ)]) 0 := by
    dsimp [M_true]
    rw [blockDiagPrecond_inv_mul_augmentedMatrix_exact (by norm_num [α]) Matrix.PosDef.one
      (fun x y hxy => by simpa [A] using hxy)]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [α, A]
  have hprinted : M_printed = Matrix.fromBlocks 1 (!![(2 : ℝ)⁻¹]) (!![(2 : ℝ)⁻¹]) 0 := by
    dsimp [M_printed]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [α, D, A]
  refine ⟨htrue, fun heq => ?_, fun μ ⟨v, hv0, hv⟩ hquad => ?_⟩
  · rw [htrue, hprinted] at heq
    have hval := congr_fun (congr_fun heq (Sum.inr 0)) (Sum.inl 0)
    simp at hval; norm_num at hval
  · rw [hprinted, Matrix.fromBlocks_mulVec] at hv
    have h1 : v (Sum.inl 0) + (2 : ℝ)⁻¹ * v (Sum.inr 0) = μ * v (Sum.inl 0) := by
      simpa [dotProduct, Matrix.vecHead] using congr_fun hv (Sum.inl 0)
    have h2 : (2 : ℝ)⁻¹ * v (Sum.inl 0) = μ * v (Sum.inr 0) := by
      simpa [dotProduct] using congr_fun hv (Sum.inr 0)
    have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
      by_contra h; push Not at h
      exact hv0 <| by funext i; rcases i with i | j <;> [fin_cases i; fin_cases j] <;>
        [exact h.1; exact h.2]
    rcases hne with hu | hw
    · have : (μ ^ 2 - μ - 1 / 4) * v (Sum.inl 0) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_right hu]
    · have : (μ ^ 2 - μ - 1 / 4) * v (Sum.inr 0) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_right hw]

/-- Non-vacuity witness: a concrete non-degenerate `3 × 2` full-column-rank weighted least squares
problem with `D = diag(1, 4, 9)`, `α = 1`, and an inexact SPD Schur complement approximation
`Ĉ = diag(1, 2)` spectrally equivalent to `Aᵀ D A` with `γ = 1`, `δ = 2`, and `σ_min(Â) ≤ √2`. -/
theorem nonvacuity_blockSplitPrecond_witness :
    ∃ (α γ δ : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 2) ℝ)
      (Chat : Matrix (Fin 2) (Fin 2) ℝ)
      (hC : Chat.PosDef) (hαD : (α • D⁻¹).PosDef),
      0 < α ∧ (∃ d : Fin 3 → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d) ∧
      D.PosDef ∧ 0 < γ ∧ γ ≤ δ ∧
      Function.Injective A.mulVec ∧
      Chat ≠ α⁻¹ • (Aᵀ * D * A) ∧
      (∀ y : Fin 2 → ℝ,
        γ * (y ⬝ᵥ (Chat *ᵥ y)) ≤ y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ∧
        y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ≤ δ * (y ⬝ᵥ (Chat *ᵥ y))) ∧
      (splitScaledMatrix hαD hC A).singularValue (Fintype.card (Fin 2) - 1) ≤ Real.sqrt 2 := by
  let α : ℝ := 1; let γ : ℝ := 1; let δ : ℝ := 2
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 9]
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let Chat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hα : 0 < α := zero_lt_one
  have hD_diag : ∃ d : Fin 3 → ℝ, (∀ i, 0 < d i) ∧ D = Matrix.diagonal d :=
    ⟨![1, 4, 9], fun i => by fin_cases i <;> norm_num, rfl⟩
  have hD : D.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hC : Chat.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hαD : (α • D⁻¹).PosDef := posDef_smul_inv hα hD
  have hA_inj : Function.Injective A.mulVec := fun x y hxy => by
    funext i; fin_cases i
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hxy 0
    · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hxy 1
  have hADA_eq : α⁻¹ • (Aᵀ * D * A) = Matrix.diagonal ![1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [α, A, D, Matrix.mul_apply, Fin.sum_univ_three]
  have hC_ne : Chat ≠ α⁻¹ • (Aᵀ * D * A) := fun h => by
    rw [hADA_eq] at h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [Chat] at h11
  have heq : ∀ y : Fin 2 → ℝ,
      γ * (y ⬝ᵥ (Chat *ᵥ y)) ≤ y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ∧
      y ⬝ᵥ ((α⁻¹ • (Aᵀ * D * A)) *ᵥ y) ≤ δ * (y ⬝ᵥ (Chat *ᵥ y)) := fun y => by
    rw [hADA_eq]
    simp only [Chat, γ, δ, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hsv_le :
      (splitScaledMatrix hαD hC A).singularValue (Fintype.card (Fin 2) - 1) ≤ Real.sqrt 2 := by
    have hsq := (singularValue_sq_bounds_of_spectralEquiv hα hD hαD hC A heq
      (k := Fintype.card (Fin 2) - 1) (by decide)).2
    have hnn := (splitScaledMatrix hαD hC A).singularValue_nonneg (Fintype.card (Fin 2) - 1)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨α, γ, δ, D, A, Chat, hC, hαD, hα, hD_diag, hD, by norm_num, by norm_num,
    hA_inj, hC_ne, heq, hsv_le⟩

end

end Papers.arxiv_2401_03755
