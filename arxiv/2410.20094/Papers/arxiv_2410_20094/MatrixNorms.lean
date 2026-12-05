module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2410_20094.LinearAlgebra
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Matrix Norms, Approximate Trace Norm, and Finite-Field Matrix Fourier Analysis

Formalization of Sections 2.3 and 2.4 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.specNorm`, `traceNorm`, `frobNorm`: spectral, trace (nuclear), and
  Frobenius norms of finite matrices over `𝕜` (`ℝ` or `ℂ`), defined via `Matrix.toEuclideanLin`
  and `TauCeti.UnitarilyInvariantSeminorm`.
* `Papers.arxiv_2410_20094.matInnerC`, `l1Norm`: sesquilinear matrix inner product and entrywise
  `ℓ₁` norm.
* `Papers.arxiv_2410_20094.signVal`, `IsApproxSign`, `approxTraceNorm`: partial sign matrices
  (`X → Y → Option Bool`) and `ε`-approximate trace norm `‖F‖_{Σ, ε}`.
* `Papers.arxiv_2410_20094.ffAddChar`, `matChar`, `fourierCoeff`, `fourierMatrix`: canonical
  nontrivial additive character on a finite field `F`, matrix characters `χ_A(X) = ω^{⟨A, X⟩}`,
  Fourier coefficients `\hat{f}(A)`, and the unitary Fourier matrix `H_n`.

## Main results

* `toEuclideanLin_apply_ofLp`, `fact:singular-values-eigenvalues`
  (`sq_singularValues_eq_eigenvalues_mul_conjTranspose`,
  `specNorm_le_of_isSymm_eigenbasis`, `traceNorm_eq_of_isSymm_eigenbasis`).
* `fact:dual-matrix-norms` (`norm_matInnerC_le_specNorm_mul_traceNorm`,
  `abs_matInner_le_specNorm_mul_traceNorm`, `exists_specNorm_le_one_matInnerC_eq_traceNorm`).
* `fact:bound-on-trace-of-product` (`traceNorm_mul_le_frobNorm_mul_frobNorm`).
* `prop:approxtracelower` (`approxTraceNorm_ge_of_witness`, `approxTraceNorm_ge_sSup`).
* `eq:innerchar` (`sum_matChar_mul_conj`), `eq:f-reverse-fourier-transform` (`fourier_inversion`),
  `eq:parsevals` (`parseval_identity`), `eq:Hnq-unitary` (`fourierMatrix_unitary`),
  `fact:spectraltofourier` (`addMatrix_eq_fourier_mul_diagonal`, `specNorm_addMatrix_le`,
  `traceNorm_addMatrix_eq`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 2.3: Matrix norms and approximate trace norm -/

section MatrixNorms

variable {X Y Z 𝕜 : Type*} [Fintype X] [Fintype Y] [Fintype Z] [RCLike 𝕜]

omit [Fintype X] in
/-- Entrywise formula for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_apply_ofLp [DecidableEq Y] (A : Matrix X Y 𝕜)
    (v : EuclideanSpace 𝕜 Y) (x : X) :
    (A.toEuclideanLin v).ofLp x = (A *ᵥ v.ofLp) x := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

omit [Fintype X] in
/-- Multiplicativity of `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_eq [DecidableEq Y] [DecidableEq Z]
    (A : Matrix X Z 𝕜) (B : Matrix Z Y 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v x
  simp [toEuclideanLin_apply_ofLp, Matrix.mulVec_mulVec]

/-- Identity property of `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_eq [DecidableEq X] :
    (1 : Matrix X X 𝕜).toEuclideanLin = LinearMap.id := by
  ext v x
  simp

/-- Squared norm of a finite linear combination of orthonormal vectors. -/
theorem orthonormal_norm_sq_sum_smul {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {u : ι → E} (hu : Orthonormal 𝕜 u) (c : ι → 𝕜) :
    ‖∑ i : ι, c i • u i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  classical
  have h1 : inner 𝕜 (∑ i : ι, c i • u i) (∑ j : ι, c j • u j) =
      ∑ i : ι, star (c i) * c i := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, RCLike.star_def]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hji), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hre := congrArg RCLike.re h1
  have hterm (z : 𝕜) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
    rw [RCLike.star_def, RCLike.conj_mul, ← map_pow, RCLike.ofReal_re]
  simpa only [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, map_sum, hterm] using hre

/-- Spectral norm (operator `2 → 2` norm) of `M : Matrix X Y 𝕜` (`eq:spectral-def-sigma`). -/
noncomputable def specNorm [DecidableEq Y] (M : Matrix X Y 𝕜) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 (EuclideanSpace 𝕜 Y) (EuclideanSpace 𝕜 X)
    M.toEuclideanLin

/-- Trace (nuclear) norm `‖M‖_Σ = ∑_i σ_i(M)` of a matrix `M : Matrix X Y 𝕜`
(`eq:trace-def-sigma`). -/
noncomputable def traceNorm [DecidableEq Y] (M : Matrix X Y 𝕜) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 Y) (EuclideanSpace 𝕜 X)
    M.toEuclideanLin

/-- Frobenius norm `‖M‖_F = √(∑ |M_{ij}|^2)` of a matrix `M : Matrix X Y 𝕜`
(`eq:Frobenius-def-sigma`). -/
noncomputable def frobNorm [DecidableEq Y] (M : Matrix X Y 𝕜) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 Y) (EuclideanSpace 𝕜 X)
    M.toEuclideanLin

/-- Sesquilinear entrywise matrix inner product `⟨A, B⟩ = ∑_{x,y} star (A x y) * B x y`. -/
def matInnerC (A B : Matrix X Y 𝕜) : 𝕜 :=
  ∑ x, ∑ y, star (A x y) * B x y

/-- Entrywise `ℓ₁` norm `‖M‖_1 = ∑_{x,y} ‖M x y‖`. -/
@[expose] noncomputable def l1Norm (M : Matrix X Y 𝕜) : ℝ :=
  ∑ x, ∑ y, ‖M x y‖

/-- Sum expansion of `l1Norm`. -/
theorem l1Norm_eq_sum (M : Matrix X Y 𝕜) : l1Norm M = ∑ x, ∑ y, ‖M x y‖ := rfl

/-- Over `ℝ`, `matInnerC` coincides with `matInner`. -/
theorem matInnerC_real_eq (A B : Matrix X Y ℝ) : matInnerC A B = matInner A B := by
  simp [matInnerC, matInner_eq_sum]

/-- Nonnegativity of `specNorm`. -/
theorem specNorm_nonneg [DecidableEq Y] (M : Matrix X Y 𝕜) : 0 ≤ specNorm M := by
  rw [specNorm, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  exact norm_nonneg _

/-- Nonnegativity of `traceNorm`. -/
theorem traceNorm_nonneg [DecidableEq Y] (M : Matrix X Y 𝕜) : 0 ≤ traceNorm M := by
  rw [traceNorm, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]
  exact Finsupp.sum_nonneg fun _ _ ↦ LinearMap.singularValues_nonneg _ _

/-- Nonnegativity of `frobNorm`. -/
theorem frobNorm_nonneg [DecidableEq Y] (M : Matrix X Y 𝕜) : 0 ≤ frobNorm M := by
  let p := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 Y) (EuclideanSpace 𝕜 X)
  have h := map_add_le_add p M.toEuclideanLin (-M.toEuclideanLin)
  rw [add_neg_cancel, map_zero, map_neg_eq_map] at h
  change 0 ≤ p M.toEuclideanLin
  linarith

/-- `specNorm 0 = 0`. -/
theorem specNorm_zero [DecidableEq Y] : specNorm (0 : Matrix X Y 𝕜) = 0 := by
  simp [specNorm]

/-- `traceNorm 0 = 0`. -/
theorem traceNorm_zero [DecidableEq Y] : traceNorm (0 : Matrix X Y 𝕜) = 0 := by
  simp [traceNorm]

/-- `frobNorm 0 = 0`. -/
theorem frobNorm_zero [DecidableEq Y] : frobNorm (0 : Matrix X Y 𝕜) = 0 := by
  simp [frobNorm]

/-- Triangle inequality for `specNorm`. -/
theorem specNorm_add_le [DecidableEq Y] (A B : Matrix X Y 𝕜) :
    specNorm (A + B) ≤ specNorm A + specNorm B := by
  simpa [specNorm, map_add] using
    map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 _ _)
      A.toEuclideanLin B.toEuclideanLin

/-- Triangle inequality for `traceNorm`. -/
theorem traceNorm_add_le [DecidableEq Y] (A B : Matrix X Y 𝕜) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  simpa [traceNorm, map_add] using
    map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 _ _)
      A.toEuclideanLin B.toEuclideanLin

/-- Homogeneity of `specNorm`. -/
theorem specNorm_smul [DecidableEq Y] (c : 𝕜) (A : Matrix X Y 𝕜) :
    specNorm (c • A) = ‖c‖ * specNorm A := by
  simpa [specNorm, map_smul] using
    map_smul_eq_mul (TauCeti.UnitarilyInvariantSeminorm.opNorm 𝕜 _ _) c A.toEuclideanLin

/-- Homogeneity of `traceNorm`. -/
theorem traceNorm_smul [DecidableEq Y] (c : 𝕜) (A : Matrix X Y 𝕜) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  simpa [traceNorm, map_smul] using
    map_smul_eq_mul (TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 _ _) c A.toEuclideanLin

/-- Negation invariance of `specNorm`. -/
theorem specNorm_neg [DecidableEq Y] (A : Matrix X Y 𝕜) : specNorm (-A) = specNorm A := by
  simpa [neg_one_smul] using specNorm_smul (-1 : 𝕜) A

/-- Negation invariance of `traceNorm`. -/
theorem traceNorm_neg [DecidableEq Y] (A : Matrix X Y 𝕜) : traceNorm (-A) = traceNorm A := by
  simpa [neg_one_smul] using traceNorm_smul (-1 : 𝕜) A

/-- `specNorm A = 0 ↔ A = 0`. -/
theorem specNorm_eq_zero_iff [DecidableEq Y] (A : Matrix X Y 𝕜) : specNorm A = 0 ↔ A = 0 := by
  rw [specNorm, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply, norm_eq_zero]
  constructor
  · intro h
    apply Matrix.toEuclideanLin.injective
    ext v i
    have hv := congrFun
      (congrArg (fun f : EuclideanSpace 𝕜 Y →L[𝕜] EuclideanSpace 𝕜 X ↦ (f v).ofLp) h) i
    simpa using hv
  · rintro rfl; simp

/-- `0 < specNorm A` whenever `A ≠ 0`. -/
theorem specNorm_pos_of_ne_zero [DecidableEq Y] {A : Matrix X Y 𝕜} (hA : A ≠ 0) :
    0 < specNorm A :=
  lt_of_le_of_ne (specNorm_nonneg A) (Ne.symm (mt (specNorm_eq_zero_iff A).mp hA))

/-- Operator norm bound `‖A.toEuclideanLin v‖ ≤ specNorm A * ‖v‖` (`eq:spectral-def`). -/
theorem norm_toEuclideanLin_le [DecidableEq Y] (A : Matrix X Y 𝕜) (v : EuclideanSpace 𝕜 Y) :
    ‖A.toEuclideanLin v‖ ≤ specNorm A * ‖v‖ := by
  simpa [specNorm, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] using
    A.toEuclideanLin.toContinuousLinearMap.le_opNorm v

/-- Upper bound criterion for `specNorm` from action on vectors (`eq:spectral-def`). -/
theorem specNorm_le_of_forall [DecidableEq Y] (A : Matrix X Y 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace 𝕜 Y, ‖A.toEuclideanLin v‖ ≤ C * ‖v‖) :
    specNorm A ≤ C := by
  rw [specNorm, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- Squared Frobenius norm equals the sum of squared entry norms (`eq:Frob-def`). -/
theorem frobNorm_sq [DecidableEq Y] (A : Matrix X Y 𝕜) :
    frobNorm A ^ 2 = ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  classical
  rw [frobNorm,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
      (EuclideanSpace.basisFun Y 𝕜) (EuclideanSpace.basisFun X 𝕜)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hinner :
      inner 𝕜 (EuclideanSpace.basisFun X 𝕜 x) (A.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y)) =
        A x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, toEuclideanLin_apply_ofLp, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx']
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hinner]

/-- Frobenius norm formula `‖A‖_F = √(∑ |A_{ij}|^2)` (`eq:Frob-def`). -/
theorem frobNorm_eq_sqrt [DecidableEq Y] (A : Matrix X Y 𝕜) :
    frobNorm A = √(∑ x, ∑ y, ‖A x y‖ ^ 2) := by
  rw [← frobNorm_sq A, Real.sqrt_sq (frobNorm_nonneg A)]

/-- Trace norm equals the sum of all singular values (`eq:trace-def-sigma`). -/
theorem traceNorm_eq_sum_singularValues [DecidableEq Y] (A : Matrix X Y 𝕜) :
    traceNorm A = A.toEuclideanLin.singularValues.sum fun _ s ↦ s :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear_apply A.toEuclideanLin

/-- Spectral norm equals the largest singular value `σ₀(A)` (`eq:spectral-def-sigma`). -/
theorem specNorm_eq_singularValue_zero [DecidableEq Y] (A : Matrix X Y 𝕜) :
    specNorm A = A.toEuclideanLin.singularValues 0 := by
  apply le_antisymm
  · refine specNorm_le_of_forall A (A.toEuclideanLin.singularValues_nonneg 0) fun v ↦ ?_
    let e := A.toEuclideanLin.rightSingularBasis
    let m := finrank 𝕜 (EuclideanSpace 𝕜 Y)
    have hv : v = ∑ i : Fin m, inner 𝕜 (e i) v • e i := (e.sum_repr' v).symm
    have hinner_sq : ‖A.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin m, (A.toEuclideanLin.singularValues i) ^ 2 * ‖inner 𝕜 (e i) v‖ ^ 2 := by
      have h1 : inner 𝕜 (A.toEuclideanLin v) (A.toEuclideanLin v) =
          inner 𝕜 v ((LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) v) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      have hAv : (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) v =
          ∑ i : Fin m,
            (((A.toEuclideanLin.singularValues i ^ 2 : ℝ) : 𝕜) * inner 𝕜 (e i) v) • e i := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, e, LinearMap.adjoint_comp_self_rightSingularBasis, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
      rw [hAv, inner_sum] at h1
      have h2 : inner 𝕜 (A.toEuclideanLin v) (A.toEuclideanLin v) =
          ∑ i : Fin m, ((A.toEuclideanLin.singularValues i ^ 2 : ℝ) : 𝕜) *
            (star (inner 𝕜 (e i) v) * inner 𝕜 (e i) v) := by
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, ← inner_conj_symm (e i) v, ← RCLike.star_def, star_star]
        ring
      have hre := congrArg RCLike.re h2
      have hterm (z : 𝕜) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
        rw [RCLike.star_def, RCLike.conj_mul, ← map_pow, RCLike.ofReal_re]
      simp only [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, map_sum,
        RCLike.re_ofReal_mul, hterm] at hre
      exact hre
    have hle_sq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (A.toEuclideanLin.singularValues 0 * ‖v‖) ^ 2 := by
      rw [hinner_sq, mul_pow, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmono : A.toEuclideanLin.singularValues i ≤ A.toEuclideanLin.singularValues 0 :=
        A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
      have hsq : A.toEuclideanLin.singularValues i ^ 2 ≤ A.toEuclideanLin.singularValues 0 ^ 2 :=
        sq_le_sq' (by linarith [A.toEuclideanLin.singularValues_nonneg i,
          A.toEuclideanLin.singularValues_nonneg 0]) hmono
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    exact le_of_sq_le_sq hle_sq
      (mul_nonneg (A.toEuclideanLin.singularValues_nonneg 0) (norm_nonneg v))
  · by_cases hY : Fintype.card Y = 0
    · have hfin : finrank 𝕜 (EuclideanSpace 𝕜 Y) = 0 := by
        simp [finrank_euclideanSpace, hY]
      rw [A.toEuclideanLin.singularValues_of_finrank_le (by omega)]
      exact specNorm_nonneg A
    · have h0 : 0 < finrank 𝕜 (EuclideanSpace 𝕜 Y) := by
        rw [finrank_euclideanSpace]; omega
      let i0 : Fin (finrank 𝕜 (EuclideanSpace 𝕜 Y)) := ⟨0, h0⟩
      have hnorm := A.toEuclideanLin.norm_apply_rightSingularBasis i0
      have hle := norm_toEuclideanLin_le A (A.toEuclideanLin.rightSingularBasis i0)
      rw [hnorm, A.toEuclideanLin.rightSingularBasis.orthonormal.1 i0, mul_one] at hle
      exact hle

/-- **Singular values as square roots of eigenvalues of `A Aᴴ`**
(`fact:singular-values-eigenvalues`, `ff-rank.tex:1768`): for `i < |X|`,
`σ_i(A)^2 = λ_i(A Aᴴ)`. -/
theorem sq_singularValues_eq_eigenvalues_mul_conjTranspose [DecidableEq Y]
    (A : Matrix X Y 𝕜) {i : ℕ} (hi : i < Fintype.card X) :
    A.toEuclideanLin.singularValues i ^ 2 =
      A.toEuclideanLin.isSymmetric_self_comp_adjoint.eigenvalues
        (finrank_euclideanSpace (𝕜 := 𝕜)) ⟨i, hi⟩ :=
  A.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    (finrank_euclideanSpace (𝕜 := 𝕜)) hi

/-- Trace of `Aᴴ * B` equals `matInnerC A B`. -/
theorem trace_conjTranspose_mul_eq_matInnerC (A B : Matrix X Y 𝕜) :
    (Aᴴ * B).trace = matInnerC A B := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, matInnerC]
  rw [Finset.sum_comm]

/-- `matInnerC A B` equals the sum of inner products on the standard orthonormal basis. -/
theorem matInnerC_eq_sum_inner [DecidableEq Y] (A B : Matrix X Y 𝕜) :
    matInnerC A B =
      ∑ y : Y, inner 𝕜 (A.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y))
        (B.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y)) := by
  rw [matInnerC, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, toEuclideanLin_apply_ofLp, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm]

/-- **Duality of spectral and trace norms** (`fact:dual-matrix-norms`, `ff-rank.tex:1788`):
for any matrices `A, B : Matrix X Y 𝕜`, `‖⟨A, B⟩‖ ≤ ‖A‖ * ‖B‖_Σ`. -/
theorem norm_matInnerC_le_specNorm_mul_traceNorm [DecidableEq Y]
    (A B : Matrix X Y 𝕜) :
    ‖matInnerC A B‖ ≤ specNorm A * traceNorm B := by
  classical
  set p := min (finrank 𝕜 (EuclideanSpace 𝕜 Y)) (finrank 𝕜 (EuclideanSpace 𝕜 X))
  obtain ⟨v, w, hv, hw, hB⟩ :=
    B.toEuclideanLin.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hinner_eq : matInnerC A B =
      ∑ i : Fin p, ((B.toEuclideanLin.singularValues i : ℝ) : 𝕜) *
        inner 𝕜 (A.toEuclideanLin (v i)) (w i) := by
    rw [matInnerC_eq_sum_inner A B]
    have hterm (y : Y) :
        inner 𝕜 (A.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y))
          (B.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y)) =
        ∑ i : Fin p, ((B.toEuclideanLin.singularValues i : ℝ) : 𝕜) *
          inner 𝕜 (v i) (EuclideanSpace.basisFun Y 𝕜 y) *
          inner 𝕜 (A.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y)) (w i) := by
      conv_lhs => rw [hB]
      simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexpand : v i = ∑ y : Y, inner 𝕜 (EuclideanSpace.basisFun Y 𝕜 y) (v i) •
        EuclideanSpace.basisFun Y 𝕜 y :=
      ((EuclideanSpace.basisFun Y 𝕜).sum_repr' (v i)).symm
    have hAv : A.toEuclideanLin (v i) =
        ∑ y : Y, inner 𝕜 (EuclideanSpace.basisFun Y 𝕜 y) (v i) •
          A.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y) := by
      conv_lhs => rw [hexpand]
      simp only [map_sum, map_smul]
    rw [hAv, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_left, inner_conj_symm]
    ring
  rw [hinner_eq]
  have hsum_sv : ∑ i : Fin p, B.toEuclideanLin.singularValues i = traceNorm B := by
    rw [traceNorm_eq_sum_singularValues,
      ← B.toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]
    have hp_le : p ≤ finrank 𝕜 (EuclideanSpace 𝕜 Y) := min_le_left _ _
    have hsplit : ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 Y)), B.toEuclideanLin.singularValues i =
        ∑ i : Fin p, B.toEuclideanLin.singularValues i := by
      rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
      symm
      refine Finset.sum_subset (Finset.range_mono hp_le) fun j hj hjnot ↦ ?_
      have hjge : p ≤ j := by
        rw [Finset.mem_range] at hjnot; omega
      rcases le_or_gt (finrank 𝕜 (EuclideanSpace 𝕜 Y)) (finrank 𝕜 (EuclideanSpace 𝕜 X)) with
          hle | hlt
      · have hp : p = finrank 𝕜 (EuclideanSpace 𝕜 Y) := min_eq_left hle
        rw [Finset.mem_range] at hj; omega
      · have hp : p = finrank 𝕜 (EuclideanSpace 𝕜 X) := min_eq_right hlt.le
        exact B.toEuclideanLin.singularValues_of_finrank_le_right (by omega)
    exact hsplit.symm
  calc ‖∑ i : Fin p, ((B.toEuclideanLin.singularValues i : ℝ) : 𝕜) *
          inner 𝕜 (A.toEuclideanLin (v i)) (w i)‖
      ≤ ∑ i : Fin p, ‖((B.toEuclideanLin.singularValues i : ℝ) : 𝕜) *
          inner 𝕜 (A.toEuclideanLin (v i)) (w i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin p, B.toEuclideanLin.singularValues i * specNorm A := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (B.toEuclideanLin.singularValues_nonneg i)]
        refine mul_le_mul_of_nonneg_left ?_ (B.toEuclideanLin.singularValues_nonneg i)
        calc ‖inner 𝕜 (A.toEuclideanLin (v i)) (w i)‖
            ≤ ‖A.toEuclideanLin (v i)‖ * ‖w i‖ := norm_inner_le_norm _ _
          _ ≤ (specNorm A * ‖v i‖) * ‖w i‖ :=
              mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le A (v i)) (norm_nonneg _)
          _ = specNorm A := by rw [hv.1 i, hw.1 i, mul_one, mul_one]
    _ = specNorm A * traceNorm B := by
        rw [← Finset.sum_mul, hsum_sv, mul_comm]

/-- Real version of `fact:dual-matrix-norms`: `|⟨A, B⟩| ≤ ‖A‖ * ‖B‖_Σ`. -/
theorem abs_matInner_le_specNorm_mul_traceNorm [DecidableEq Y]
    (A B : Matrix X Y ℝ) :
    |matInner A B| ≤ specNorm A * traceNorm B := by
  simpa [matInnerC_real_eq, Real.norm_eq_abs] using norm_matInnerC_le_specNorm_mul_traceNorm A B

/-- Attainment of the trace norm in the dual characterization (`fact:dual-matrix-norms`):
for any `A : Matrix X Y 𝕜`, there exists `W : Matrix X Y 𝕜` with `specNorm W ≤ 1` and
`matInnerC W A = traceNorm A`. -/
theorem exists_specNorm_le_one_matInnerC_eq_traceNorm [DecidableEq Y]
    (A : Matrix X Y 𝕜) :
    ∃ W : Matrix X Y 𝕜, specNorm W ≤ 1 ∧ matInnerC W A = (traceNorm A : 𝕜) := by
  classical
  set p := min (finrank 𝕜 (EuclideanSpace 𝕜 Y)) (finrank 𝕜 (EuclideanSpace 𝕜 X))
  obtain ⟨v, w, hv, hw, hA⟩ :=
    A.toEuclideanLin.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let Wlin : EuclideanSpace 𝕜 Y →ₗ[𝕜] EuclideanSpace 𝕜 X :=
    ∑ i : Fin p, (InnerProductSpace.rankOne 𝕜 (w i) (v i)).toLinearMap
  let W : Matrix X Y 𝕜 := Matrix.toEuclideanLin.symm Wlin
  have hWlin : W.toEuclideanLin = Wlin := Matrix.toEuclideanLin.apply_symm_apply Wlin
  refine ⟨W, ?_, ?_⟩
  · refine specNorm_le_of_forall W zero_le_one fun x ↦ ?_
    rw [one_mul, hWlin]
    have hnorm_sq : ‖Wlin x‖ ^ 2 = ∑ i : Fin p, ‖inner 𝕜 (v i) x‖ ^ 2 := by
      have happly : Wlin x = ∑ i : Fin p, inner 𝕜 (v i) x • w i := by
        simp [Wlin, InnerProductSpace.rankOne_apply]
      rw [happly, orthonormal_norm_sq_sum_smul hw]
    have hbessel : ∑ i : Fin p, ‖inner 𝕜 (v i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := hv.sum_inner_products_le x
    exact le_of_sq_le_sq (hnorm_sq.le.trans hbessel) (norm_nonneg x)
  · rw [matInnerC_eq_sum_inner W A]
    have hterm (y : Y) :
        inner 𝕜 (W.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y))
          (A.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y)) =
        ∑ i : Fin p, ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜) *
          inner 𝕜 (v i) (EuclideanSpace.basisFun Y 𝕜 y) *
          inner 𝕜 (W.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y)) (w i) := by
      conv_lhs => rw [hA]
      simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsum_sv : ∑ i : Fin p, A.toEuclideanLin.singularValues i = traceNorm A := by
      rw [traceNorm_eq_sum_singularValues,
        ← A.toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]
      have hp_le : p ≤ finrank 𝕜 (EuclideanSpace 𝕜 Y) := min_le_left _ _
      have hsplit : ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 Y)), A.toEuclideanLin.singularValues i =
          ∑ i : Fin p, A.toEuclideanLin.singularValues i := by
        rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
        symm
        refine Finset.sum_subset (Finset.range_mono hp_le) fun j hj hjnot ↦ ?_
        have hjge : p ≤ j := by rw [Finset.mem_range] at hjnot; omega
        rcases le_or_gt (finrank 𝕜 (EuclideanSpace 𝕜 Y)) (finrank 𝕜 (EuclideanSpace 𝕜 X)) with
          hle | hlt
        · have hp : p = finrank 𝕜 (EuclideanSpace 𝕜 Y) := min_eq_left hle
          rw [Finset.mem_range] at hj; omega
        · have hp : p = finrank 𝕜 (EuclideanSpace 𝕜 X) := min_eq_right hlt.le
          exact A.toEuclideanLin.singularValues_of_finrank_le_right (by omega)
      exact hsplit.symm
    rw [← hsum_sv, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexpand : v i = ∑ y : Y, inner 𝕜 (EuclideanSpace.basisFun Y 𝕜 y) (v i) •
        EuclideanSpace.basisFun Y 𝕜 y :=
      ((EuclideanSpace.basisFun Y 𝕜).sum_repr' (v i)).symm
    have hWv : W.toEuclideanLin (v i) = w i := by
      rw [hWlin]
      simp only [Wlin, LinearMap.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply]
      rw [Finset.sum_eq_single i]
      · rw [orthonormal_iff_ite.mp hv, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
      · intro j _ hji; rw [orthonormal_iff_ite.mp hv, ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
          zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hinner1 : inner 𝕜 (W.toEuclideanLin (v i)) (w i) = 1 := by
      rw [hWv, orthonormal_iff_ite.mp hw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hsum_y : ∑ y : Y, ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜) *
        inner 𝕜 (v i) (EuclideanSpace.basisFun Y 𝕜 y) *
        inner 𝕜 (W.toEuclideanLin (EuclideanSpace.basisFun Y 𝕜 y)) (w i) =
        ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜) * inner 𝕜 (W.toEuclideanLin (v i)) (w i) := by
      conv_rhs => rw [hexpand, map_sum, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, inner_smul_left, inner_conj_symm]
      ring
    rw [hsum_y, hinner1, mul_one]

/-- **Trace norm of a product bounded by Frobenius norms** (`fact:bound-on-trace-of-product`,
`ff-rank.tex:1798`): for any compatible matrices `A : Matrix X Z 𝕜` and `B : Matrix Z Y 𝕜`,
`‖A * B‖_Σ ≤ ‖A‖_F * ‖B‖_F`. -/
theorem traceNorm_mul_le_frobNorm_mul_frobNorm [DecidableEq Y] [DecidableEq Z]
    (A : Matrix X Z 𝕜) (B : Matrix Z Y 𝕜) :
    traceNorm (A * B) ≤ frobNorm A * frobNorm B := by
  classical
  obtain ⟨W, hW_le, hW_eq⟩ := exists_specNorm_le_one_matInnerC_eq_traceNorm (A * B)
  have hinner_adj : matInnerC W (A * B) = matInnerC (Aᴴ * W) B := by
    rw [← trace_conjTranspose_mul_eq_matInnerC, ← trace_conjTranspose_mul_eq_matInnerC,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hcs : ‖matInnerC (Aᴴ * W) B‖ ≤ frobNorm (Aᴴ * W) * frobNorm B := by
    have hcs_sq : ‖matInnerC (Aᴴ * W) B‖ ^ 2 ≤ frobNorm (Aᴴ * W) ^ 2 * frobNorm B ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq, matInnerC]
      calc ‖∑ z : Z, ∑ y : Y, star ((Aᴴ * W) z y) * B z y‖ ^ 2
          ≤ (∑ z : Z, ∑ y : Y, ‖(Aᴴ * W) z y‖ * ‖B z y‖) ^ 2 := by
            gcongr
            calc ‖∑ z : Z, ∑ y : Y, star ((Aᴴ * W) z y) * B z y‖
                ≤ ∑ z : Z, ‖∑ y : Y, star ((Aᴴ * W) z y) * B z y‖ := norm_sum_le _ _
              _ ≤ ∑ z : Z, ∑ y : Y, ‖star ((Aᴴ * W) z y) * B z y‖ :=
                  Finset.sum_le_sum fun z _ ↦ norm_sum_le _ _
              _ = ∑ z : Z, ∑ y : Y, ‖(Aᴴ * W) z y‖ * ‖B z y‖ := by
                  simp [norm_mul]
        _ = (∑ p : Z × Y, ‖(Aᴴ * W) p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
            rw [Fintype.sum_prod_type]
        _ ≤ (∑ p : Z × Y, ‖(Aᴴ * W) p.1 p.2‖ ^ 2) * (∑ p : Z × Y, ‖B p.1 p.2‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ z : Z, ∑ y : Y, ‖(Aᴴ * W) z y‖ ^ 2) * (∑ z : Z, ∑ y : Y, ‖B z y‖ ^ 2) := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hnn : 0 ≤ frobNorm (Aᴴ * W) * frobNorm B :=
      mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
    exact le_of_sq_le_sq (by simpa [mul_pow] using hcs_sq) hnn
  have hAW_le : frobNorm (Aᴴ * W) ≤ frobNorm A := by
    have hWadj_le : specNorm Wᴴ ≤ 1 := by
      have h1 : specNorm Wᴴ = Wᴴ.toEuclideanLin.singularValues 0 :=
        specNorm_eq_singularValue_zero Wᴴ
      have h2 : Wᴴ.toEuclideanLin = LinearMap.adjoint W.toEuclideanLin :=
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint W
      rw [h1, h2, LinearMap.singularValues_adjoint, ← specNorm_eq_singularValue_zero W]
      exact hW_le
    have hsq : frobNorm (Aᴴ * W) ^ 2 ≤ frobNorm A ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq]
      calc ∑ z : Z, ∑ y : Y, ‖(Aᴴ * W) z y‖ ^ 2
          = ∑ z : Z,
              ‖Wᴴ.toEuclideanLin (A.toEuclideanLin (EuclideanSpace.basisFun Z 𝕜 z))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hentry :
                (Wᴴ.toEuclideanLin (A.toEuclideanLin (EuclideanSpace.basisFun Z 𝕜 z))).ofLp y =
                  star ((Aᴴ * W) z y) := by
              rw [toEuclideanLin_apply_ofLp, EuclideanSpace.basisFun_apply]
              have hAz : (A.toEuclideanLin (EuclideanSpace.single z 1)).ofLp = A.col z := by
                ext x
                simp [toEuclideanLin_apply_ofLp, PiLp.ofLp_single]
              rw [hAz]
              simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
                Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
              refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
            rw [hentry, norm_star]
        _ ≤ ∑ z : Z, (specNorm Wᴴ * ‖A.toEuclideanLin (EuclideanSpace.basisFun Z 𝕜 z)‖) ^ 2 := by
            refine Finset.sum_le_sum fun z _ ↦ by
              gcongr
              exact norm_toEuclideanLin_le Wᴴ _
        _ ≤ ∑ z : Z, (1 * ‖A.toEuclideanLin (EuclideanSpace.basisFun Z 𝕜 z)‖) ^ 2 := by
            refine Finset.sum_le_sum fun z _ ↦ by
              have hnn : 0 ≤ specNorm Wᴴ * ‖A.toEuclideanLin (EuclideanSpace.basisFun Z 𝕜 z)‖ :=
                mul_nonneg (specNorm_nonneg _) (norm_nonneg _)
              gcongr
        _ = ∑ x : X, ∑ z : Z, ‖A x z‖ ^ 2 := by
            simp only [one_mul, EuclideanSpace.norm_sq_eq]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            simp [toEuclideanLin_apply_ofLp, EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
    exact le_of_sq_le_sq hsq (frobNorm_nonneg A)
  have htr : traceNorm (A * B) = ‖matInnerC W (A * B)‖ := by
    rw [hW_eq, RCLike.norm_ofReal, abs_of_nonneg (traceNorm_nonneg _)]
  rw [htr, hinner_adj]
  exact hcs.trans (mul_le_mul_of_nonneg_right hAW_le (frobNorm_nonneg B))

/-- Singular values of a matrix are preserved under left/right unitary multiplication. -/
theorem singularValues_unitary_mul_left [DecidableEq X] [DecidableEq Y]
    {U : Matrix X X 𝕜} (hU : Uᴴ * U = 1) (A : Matrix X Y 𝕜) :
    (U * A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  have hisom : Isometry U.toEuclideanLin := by
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro v
    have hsq : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : inner 𝕜 (U.toEuclideanLin v) (U.toEuclideanLin v) = inner 𝕜 v v := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq, hU, toEuclideanLin_one_eq,
          LinearMap.id_apply]
      have h2 := congrArg RCLike.re h1
      simpa [inner_self_eq_norm_sq_to_K] using h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let W : EuclideanSpace 𝕜 X →ₗᵢ[𝕜] EuclideanSpace 𝕜 X :=
    { toLinearMap := U.toEuclideanLin
      norm_map' := fun v ↦ (AddMonoidHomClass.isometry_iff_norm _).mp hisom v }
  have hcomp : (U * A).toEuclideanLin = W.toLinearMap ∘ₗ A.toEuclideanLin :=
    toEuclideanLin_mul_eq U A
  rw [hcomp, LinearMap.singularValues_linearIsometry_comp]

/-- Singular values are preserved under right multiplication by a unitary matrix. -/
theorem singularValues_mul_unitary_right [DecidableEq Y]
    {V : Matrix Y Y 𝕜} (hV : V * Vᴴ = 1) (A : Matrix X Y 𝕜) :
    (A * V).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  have h1 : (A * V)ᴴ = Vᴴ * Aᴴ := Matrix.conjTranspose_mul A V
  have hV' : (Vᴴ)ᴴ * Vᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  classical
  calc (A * V).toEuclideanLin.singularValues
      = (LinearMap.adjoint (A * V).toEuclideanLin).singularValues :=
        (LinearMap.singularValues_adjoint _).symm
    _ = (A * V)ᴴ.toEuclideanLin.singularValues := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = (Vᴴ * Aᴴ).toEuclideanLin.singularValues := by rw [h1]
    _ = Aᴴ.toEuclideanLin.singularValues := singularValues_unitary_mul_left hV' Aᴴ
    _ = (LinearMap.adjoint A.toEuclideanLin).singularValues := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = A.toEuclideanLin.singularValues := LinearMap.singularValues_adjoint _

/-- Spectral norm is invariant under left unitary multiplication. -/
theorem specNorm_unitary_mul_left [DecidableEq X] [DecidableEq Y]
    {U : Matrix X X 𝕜} (hU : Uᴴ * U = 1) (A : Matrix X Y 𝕜) :
    specNorm (U * A) = specNorm A := by
  rw [specNorm_eq_singularValue_zero, specNorm_eq_singularValue_zero,
    singularValues_unitary_mul_left hU]

/-- Spectral norm is invariant under right unitary multiplication. -/
theorem specNorm_mul_unitary_right [DecidableEq Y]
    {V : Matrix Y Y 𝕜} (hV : V * Vᴴ = 1) (A : Matrix X Y 𝕜) :
    specNorm (A * V) = specNorm A := by
  rw [specNorm_eq_singularValue_zero, specNorm_eq_singularValue_zero,
    singularValues_mul_unitary_right hV]

/-- Trace norm is invariant under left unitary multiplication. -/
theorem traceNorm_unitary_mul_left [DecidableEq X] [DecidableEq Y]
    {U : Matrix X X 𝕜} (hU : Uᴴ * U = 1) (A : Matrix X Y 𝕜) :
    traceNorm (U * A) = traceNorm A := by
  rw [traceNorm_eq_sum_singularValues, traceNorm_eq_sum_singularValues,
    singularValues_unitary_mul_left hU]

/-- Trace norm is invariant under right unitary multiplication. -/
theorem traceNorm_mul_unitary_right [DecidableEq Y]
    {V : Matrix Y Y 𝕜} (hV : V * Vᴴ = 1) (A : Matrix X Y 𝕜) :
    traceNorm (A * V) = traceNorm A := by
  rw [traceNorm_eq_sum_singularValues, traceNorm_eq_sum_singularValues,
    singularValues_mul_unitary_right hV]

/-- Spectral norm of a diagonal matrix is bounded by any upper bound on its diagonal entry norms. -/
theorem specNorm_diagonal_le [DecidableEq X] (d : X → 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, ‖d x‖ ≤ C) :
    specNorm (Matrix.diagonal d) ≤ C := by
  refine specNorm_le_of_forall _ hC fun v ↦ ?_
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hentry : ((Matrix.diagonal d).toEuclideanLin v).ofLp x = d x * v.ofLp x := by
      simp [toEuclideanLin_apply_ofLp, Matrix.mulVec_diagonal]
    rw [hentry, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (d x)]) (hd x))
      (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg v))

/-- Spectral norm of a diagonal matrix equals `sup_x ‖d x‖` when `X` is nonempty. -/
theorem norm_le_specNorm_diagonal [DecidableEq X] (d : X → 𝕜) (x : X) :
    ‖d x‖ ≤ specNorm (Matrix.diagonal d) := by
  have h := norm_toEuclideanLin_le (Matrix.diagonal d) (EuclideanSpace.basisFun X 𝕜 x)
  rw [(EuclideanSpace.basisFun X 𝕜).orthonormal.1 x, mul_one] at h
  have happly : (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.basisFun X 𝕜 x) =
      d x • EuclideanSpace.basisFun X 𝕜 x := by
    ext y
    simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hyx : y = x <;> simp [hyx]
  rw [happly, norm_smul, (EuclideanSpace.basisFun X 𝕜).orthonormal.1 x, mul_one] at h
  exact h

/-- Trace norm of a diagonal matrix equals `∑ x, ‖d x‖`. -/
theorem traceNorm_diagonal [DecidableEq X] (d : X → 𝕜) :
    traceNorm (Matrix.diagonal d) = ∑ x : X, ‖d x‖ := by
  let e0 : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let f : Fin (Fintype.card X) → OrderDual ℝ := fun i ↦ OrderDual.toDual ‖d (e0 i)‖
  let σ : Equiv.Perm (Fin (Fintype.card X)) := Tuple.sort f
  let π : Fin (Fintype.card X) ≃ X := σ.trans e0
  have hπ : Antitone fun k ↦ ‖d (π k)‖ := fun i j hij ↦ Tuple.monotone_sort f hij
  have hsv (k : Fin (Fintype.card X)) :
      (Matrix.diagonal d).toEuclideanLin.singularValues k = ‖d (π k)‖ := by
    have hlin : (Matrix.diagonal d).toEuclideanLin =
        Matrix.toLin (EuclideanSpace.basisFun X 𝕜).toBasis (EuclideanSpace.basisFun X 𝕜).toBasis
          (Matrix.diagonal d) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hlin]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun X 𝕜) d π hπ k
  rw [traceNorm_eq_sum_singularValues,
    ← (Matrix.diagonal d).toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]
  have hcard : finrank 𝕜 (EuclideanSpace 𝕜 X) = Fintype.card X := finrank_euclideanSpace
  calc ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 X)),
          (Matrix.diagonal d).toEuclideanLin.singularValues i
      = ∑ k : Fin (Fintype.card X), (Matrix.diagonal d).toEuclideanLin.singularValues k := by
        refine Fintype.sum_equiv (finCongr hcard) _ _ fun i ↦ by simp
    _ = ∑ k : Fin (Fintype.card X), ‖d (π k)‖ :=
        Finset.sum_congr rfl fun k _ ↦ hsv k
    _ = ∑ x : X, ‖d x‖ := Fintype.sum_equiv π _ _ (fun _ ↦ rfl)

/-- Real-to-complex lifting preserves singular values, spectral norm, and trace norm. -/
theorem specNorm_map_ofReal [DecidableEq Y] (A : Matrix X Y ℝ) :
    specNorm (A.map Complex.ofReal) = specNorm A := by
  apply le_antisymm
  · refine specNorm_le_of_forall _ (specNorm_nonneg A) fun v ↦ ?_
    let vre : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y ↦ (v.ofLp y).re
    let vim : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y ↦ (v.ofLp y).im
    have hsq : ‖(A.map Complex.ofReal).toEuclideanLin v‖ ^ 2 =
        ‖A.toEuclideanLin vre‖ ^ 2 + ‖A.toEuclideanLin vim‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((A.map Complex.ofReal).toEuclideanLin v).ofLp x =
          Complex.mk ((A.toEuclideanLin vre).ofLp x) ((A.toEuclideanLin vim).ofLp x) := by
        apply Complex.ext
        · simp [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, vre]
        · simp [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, vim]
      rw [hre]; simp [sq]
    have hvsq : ‖v‖ ^ 2 = ‖vre‖ ^ 2 + ‖vim‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [vre, vim, sq]
    have h1 := norm_toEuclideanLin_le A vre
    have h2 := norm_toEuclideanLin_le A vim
    have hle : ‖(A.map Complex.ofReal).toEuclideanLin v‖ ^ 2 ≤ (specNorm A * ‖v‖) ^ 2 := by
      rw [hsq, mul_pow, hvsq, mul_add]
      have hs1 : ‖A.toEuclideanLin vre‖ ^ 2 ≤ specNorm A ^ 2 * ‖vre‖ ^ 2 := by
        rw [← mul_pow]; exact sq_le_sq' (by linarith [norm_nonneg (A.toEuclideanLin vre)]) h1
      have hs2 : ‖A.toEuclideanLin vim‖ ^ 2 ≤ specNorm A ^ 2 * ‖vim‖ ^ 2 := by
        rw [← mul_pow]; exact sq_le_sq' (by linarith [norm_nonneg (A.toEuclideanLin vim)]) h2
      linarith
    exact le_of_sq_le_sq hle (mul_nonneg (specNorm_nonneg A) (norm_nonneg v))
  · refine specNorm_le_of_forall A (specNorm_nonneg _) fun v ↦ ?_
    let vc : EuclideanSpace ℂ Y := WithLp.toLp 2 fun y ↦ (v.ofLp y : ℂ)
    have hnv : ‖vc‖ = ‖v‖ := by
      have : ‖vc‖ ^ 2 = ‖v‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, vc]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hnAv : ‖(A.map Complex.ofReal).toEuclideanLin vc‖ = ‖A.toEuclideanLin v‖ := by
      have : ‖(A.map Complex.ofReal).toEuclideanLin vc‖ ^ 2 = ‖A.toEuclideanLin v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : ((A.map Complex.ofReal).toEuclideanLin vc).ofLp x =
            ((A.toEuclideanLin v).ofLp x : ℂ) := by
          simp [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, vc]
        rw [hx, Complex.norm_real]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    rw [← hnAv, ← hnv]
    exact norm_toEuclideanLin_le (A.map Complex.ofReal) vc

/-- Real-to-complex lifting preserves the trace norm. -/
theorem traceNorm_map_ofReal [DecidableEq Y] (A : Matrix X Y ℝ) :
    traceNorm (A.map Complex.ofReal) = traceNorm A := by
  classical
  by_cases hY : IsEmpty Y
  · rw [traceNorm_eq_sum_singularValues, traceNorm_eq_sum_singularValues,
      ← (A.map Complex.ofReal).toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl,
      ← A.toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]
    have hC0 : finrank ℂ (EuclideanSpace ℂ Y) = 0 := by
      simp [finrank_euclideanSpace, Fintype.card_eq_zero]
    have hR0 : finrank ℝ (EuclideanSpace ℝ Y) = 0 := by
      simp [finrank_euclideanSpace, Fintype.card_eq_zero]
    simp [hC0, hR0]
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hY)
  let m := finrank ℝ (EuclideanSpace ℝ Y)
  have hm_pos : 0 < m := by simpa [m, finrank_euclideanSpace] using hYpos
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let eR : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ Y) := A.toEuclideanLin.rightSingularBasis
  let eC_vec : Fin m → EuclideanSpace ℂ Y := fun i ↦ WithLp.toLp 2 fun y ↦ ((eR i).ofLp y : ℂ)
  have heC_orth : Orthonormal ℂ eC_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    have hR := orthonormal_iff_ite.mp eR.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hR ⊢
    simp only [eC_vec, dotProduct, Pi.star_apply]
    have hterm : ∑ y : Y, ((eR j).ofLp y : ℂ) * star ((eR i).ofLp y : ℂ) =
        (((∑ y : Y, (eR j).ofLp y * (eR i).ofLp y : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by simp
    rw [hterm]
    have hR' : ∑ y : Y, (eR j).ofLp y * (eR i).ofLp y = if i = j then 1 else 0 := by
      simpa [dotProduct] using hR
    rw [hR']
    split_ifs <;> simp
  have hcard : Fintype.card (Fin m) = finrank ℂ (EuclideanSpace ℂ Y) := by
    simp [m, finrank_euclideanSpace]
  let bC : Basis (Fin m) ℂ (EuclideanSpace ℂ Y) :=
    basisOfLinearIndependentOfCardEqFinrank heC_orth.linearIndependent hcard
  let eC : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ Y) :=
    bC.toOrthonormalBasis (by simpa [bC] using heC_orth)
  have heC_apply (i : Fin m) : eC i = eC_vec i := by
    simp [eC, bC]
  have heig (i : Fin m) :
      (LinearMap.adjoint (A.map Complex.ofReal).toEuclideanLin ∘ₗ
        (A.map Complex.ofReal).toEuclideanLin) (eC i) =
      (((A.toEuclideanLin.singularValues i ^ 2 : ℝ) : ℂ)) • eC i := by
    rw [heC_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_eq]
    have hR := A.toEuclideanLin.adjoint_comp_self_rightSingularBasis i
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_eq] at hR
    ext y
    have hRy := congrFun (congrArg WithLp.ofLp hR) y
    simp only [toEuclideanLin_apply_ofLp, PiLp.smul_apply, smul_eq_mul] at hRy
    have hprod : ((A.map Complex.ofReal)ᴴ * (A.map Complex.ofReal)) =
        (Aᴴ * A).map Complex.ofReal := by
      ext a b
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hprod]
    simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, eC_vec,
      Matrix.map_apply, PiLp.smul_apply, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal hRy
  have hμ : Antitone (fun i : Fin m ↦ A.toEuclideanLin.singularValues i ^ 2) :=
    fun i j hij ↦ A.toEuclideanLin.sq_singularValues_antitone hij
  have hsv (k : Fin m) :
      (A.map Complex.ofReal).toEuclideanLin.singularValues k =
        A.toEuclideanLin.singularValues k := by
    have hsq :=
      (A.map Complex.ofReal).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        eC hμ heig k
    exact (sq_eq_sq₀ ((A.map Complex.ofReal).toEuclideanLin.singularValues_nonneg _)
      (A.toEuclideanLin.singularValues_nonneg _)).mp hsq
  rw [traceNorm_eq_sum_singularValues, traceNorm_eq_sum_singularValues,
    ← (A.map Complex.ofReal).toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl,
    ← A.toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]
  have hdim : finrank ℂ (EuclideanSpace ℂ Y) = m := by simp [m, finrank_euclideanSpace]
  calc ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ Y)),
          (A.map Complex.ofReal).toEuclideanLin.singularValues i
      = ∑ k : Fin m, (A.map Complex.ofReal).toEuclideanLin.singularValues k := by
        refine Fintype.sum_equiv (finCongr hdim) _ _ fun i ↦ by simp
    _ = ∑ k : Fin m, A.toEuclideanLin.singularValues k := Finset.sum_congr rfl fun k _ ↦ hsv k

/-- Spectral norm upper bound for a real symmetric matrix from an orthonormal eigenbasis
(`fact:singular-values-eigenvalues`). -/
theorem specNorm_le_of_isSymm_eigenbasis [DecidableEq X] {M : Matrix X X ℝ}
    (e : OrthonormalBasis (Fin (Fintype.card X)) ℝ (EuclideanSpace ℝ X))
    (μ : Fin (Fintype.card X) → ℝ)
    (he : ∀ i, M.toEuclideanLin (e i) = μ i • e i)
    {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ i, |μ i| ≤ C) :
    specNorm M ≤ C := by
  refine specNorm_le_of_forall M hC fun v ↦ ?_
  have hv : v = ∑ i, inner ℝ (e i) v • e i := (e.sum_repr' v).symm
  have hMv : M.toEuclideanLin v = ∑ i, (inner ℝ (e i) v * μ i) • e i := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, he, smul_smul]
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hMv, orthonormal_norm_sq_sum_smul e.orthonormal, mul_pow,
      ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hμsq : |μ i| ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith [abs_nonneg (μ i)]) (hμ i)
    have : (inner ℝ (e i) v) ^ 2 * |μ i| ^ 2 ≤ C ^ 2 * (inner ℝ (e i) v) ^ 2 := by
      nlinarith [sq_nonneg (inner ℝ (e i) v)]
    simpa [sq_abs] using this
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg v))

/-- Spectral norm of the all-ones matrix `J : Matrix X Y ℝ` equals `√(|X| * |Y|)`. -/
theorem specNorm_allOnes [DecidableEq Y] :
    specNorm (Matrix.of fun (_ : X) (_ : Y) ↦ (1 : ℝ)) =
      √((Fintype.card X : ℝ) * Fintype.card Y) := by
  let J : Matrix X Y ℝ := Matrix.of fun _ _ ↦ 1
  apply le_antisymm
  · refine specNorm_le_of_forall J (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq :
        ‖J.toEuclideanLin v‖ ^ 2 ≤ (√((Fintype.card X : ℝ) * Fintype.card Y) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      have hentry (x : X) : (J.toEuclideanLin v).ofLp x = ∑ y : Y, v.ofLp y := by
        simp [J, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
      simp_rw [hentry, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcs : (∑ y : Y, v.ofLp y) ^ 2 ≤ (Fintype.card Y : ℝ) * ∑ y : Y, v.ofLp y ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun _ : Y ↦ (1 : ℝ)) (g := fun y : Y ↦ v.ofLp y)
        simpa using h
      calc (Fintype.card X : ℝ) * (∑ y : Y, v.ofLp y) ^ 2
          ≤ (Fintype.card X : ℝ) * ((Fintype.card Y : ℝ) * ∑ y : Y, v.ofLp y ^ 2) := by
            gcongr
        _ = (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * ∑ y : Y, v.ofLp y ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
  · by_cases hY : IsEmpty Y
    · simp [Fintype.card_eq_zero, specNorm_nonneg]
    · rw [not_isEmpty_iff] at hY
      let v : EuclideanSpace ℝ Y := WithLp.toLp 2 fun _ ↦ 1
      have hnv : ‖v‖ = √(Fintype.card Y : ℝ) := by
        have h : ‖v‖ ^ 2 = (Fintype.card Y : ℝ) := by simp [EuclideanSpace.norm_sq_eq, v]
        rw [← h, Real.sqrt_sq (norm_nonneg v)]
      have hnJv : ‖J.toEuclideanLin v‖ = √((Fintype.card X : ℝ)) * (Fintype.card Y : ℝ) := by
        have h : ‖J.toEuclideanLin v‖ ^ 2 =
            (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq]
          have hentry (x : X) : (J.toEuclideanLin v).ofLp x = (Fintype.card Y : ℝ) := by
            simp [J, v, Matrix.mulVec, dotProduct]
          simp [hentry]
        have hrhs : (√(Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ 2 =
            (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans hrhs.symm)
      have hle := norm_toEuclideanLin_le J v
      rw [hnJv, hnv] at hle
      have hYpos : 0 < √(Fintype.card Y : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      have hmul : √(Fintype.card X : ℝ) * √(Fintype.card Y : ℝ) * √(Fintype.card Y : ℝ) ≤
          specNorm J * √(Fintype.card Y : ℝ) := by
        calc √(Fintype.card X : ℝ) * √(Fintype.card Y : ℝ) * √(Fintype.card Y : ℝ)
            = √(Fintype.card X : ℝ) * (√(Fintype.card Y : ℝ) ^ 2) := by ring
          _ = √(Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          _ ≤ specNorm J * √(Fintype.card Y : ℝ) := hle
      exact le_of_mul_le_mul_right hmul hYpos

/-- Trace norm of the all-ones matrix `J : Matrix X Y ℝ` equals `√(|X| * |Y|)`. -/
theorem traceNorm_allOnes [DecidableEq Y] :
    traceNorm (Matrix.of fun (_ : X) (_ : Y) ↦ (1 : ℝ)) =
      √((Fintype.card X : ℝ) * Fintype.card Y) := by
  let J : Matrix X Y ℝ := Matrix.of fun _ _ ↦ 1
  have hrank_le : finrank ℝ (LinearMap.range J.toEuclideanLin) ≤ 1 := by
    let u : EuclideanSpace ℝ X := WithLp.toLp 2 fun _ ↦ 1
    have hsub : LinearMap.range J.toEuclideanLin ≤ Submodule.span ℝ ({u} : Set _) := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ y : Y, v.ofLp y, ?_⟩
      ext x
      simp [J, u, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
    exact (Submodule.finrank_mono hsub).trans (by simpa using finrank_span_le_card ({u} : Set _))
  have htr_le : traceNorm J ≤ √((Fintype.card X : ℝ) * Fintype.card Y) := by
    have h1 :=
      TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
        J.toEuclideanLin
    have hsq1 : √(finrank ℝ (LinearMap.range J.toEuclideanLin) : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact_mod_cast hrank_le
    have hfrob : frobNorm J = √((Fintype.card X : ℝ) * Fintype.card Y) := by
      rw [frobNorm_eq_sqrt]
      simp [J]
    calc traceNorm J ≤ √(finrank ℝ (LinearMap.range J.toEuclideanLin) : ℝ) * frobNorm J := h1
      _ ≤ 1 * frobNorm J := mul_le_mul_of_nonneg_right hsq1 (frobNorm_nonneg J)
      _ = √((Fintype.card X : ℝ) * Fintype.card Y) := by rw [one_mul, hfrob]
  have htr_ge : √((Fintype.card X : ℝ) * Fintype.card Y) ≤ traceNorm J := by
    rw [← specNorm_allOnes (X := X) (Y := Y)]
    rw [specNorm_eq_singularValue_zero, traceNorm_eq_sum_singularValues]
    by_cases h0 : J.toEuclideanLin.singularValues 0 = 0
    · rw [h0]; exact Finsupp.sum_nonneg fun i _ ↦ J.toEuclideanLin.singularValues_nonneg i
    · have hmem : 0 ∈ J.toEuclideanLin.singularValues.support := Finsupp.mem_support_iff.mpr h0
      exact Finset.single_le_sum (fun i _ ↦ J.toEuclideanLin.singularValues_nonneg i) hmem
  exact le_antisymm htr_le htr_ge

/-- Sign encoding of a Boolean output: `true ↦ 1`, `false ↦ -1`. -/
@[expose] def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- `|signVal b| = 1`. -/
theorem abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

/-- `signVal true = 1`. -/
theorem signVal_true : signVal true = 1 := rfl

/-- `signVal false = -1`. -/
theorem signVal_false : signVal false = -1 := rfl

/-- Conditional formula for `signVal`. -/
theorem signVal_eq_ite (b : Bool) : signVal b = if b then 1 else -1 := rfl

/-- Real matrix `M` approximates a partial Boolean function `F : X → Y → Option Bool`
(representing a partial sign matrix in `{-1, 1, *}`) to error `ε` (`eq:partialapprox1`,
`eq:partialapprox2`, `ff-rank.tex:1813`). -/
@[expose] def IsApproxSign (F : X → Y → Option Bool) (ε : ℝ) (M : Matrix X Y ℝ) : Prop :=
  (∀ x y b, F x y = some b → |M x y - signVal b| ≤ ε) ∧
  (∀ x y, F x y = none → |M x y| ≤ 1 + ε)

/-- The `ε`-approximate trace norm `‖F‖_{Σ, ε}` of a partial sign matrix `F : X → Y → Option Bool`
(`ff-rank.tex:1810`). -/
noncomputable def approxTraceNorm [DecidableEq Y] (F : X → Y → Option Bool) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ M : Matrix X Y ℝ, IsApproxSign F ε M ∧ t = traceNorm M}

omit [Fintype X] [Fintype Y] in
/-- Existence of an approximating matrix whenever `0 ≤ ε`. -/
theorem exists_isApproxSign (F : X → Y → Option Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : Matrix X Y ℝ, IsApproxSign F ε M := by
  refine ⟨Matrix.of fun x y ↦ match F x y with | some b => signVal b | none => 0, ?_, ?_⟩
  · intro x y b h; simp [h, hε]
  · intro x y h; simp [h]; linarith

/-- Nonnegativity of `approxTraceNorm`. -/
theorem approxTraceNorm_nonneg [DecidableEq Y] (F : X → Y → Option Bool) (ε : ℝ) :
    0 ≤ approxTraceNorm F ε :=
  Real.sInf_nonneg fun _ ⟨M, _, h⟩ ↦ h ▸ traceNorm_nonneg M

/-- Upper bound on `approxTraceNorm` from any approximating matrix. -/
theorem approxTraceNorm_le_of_isApproxSign [DecidableEq Y] {F : X → Y → Option Bool} {ε : ℝ}
    {M : Matrix X Y ℝ} (hM : IsApproxSign F ε M) :
    approxTraceNorm F ε ≤ traceNorm M :=
  csInf_le ⟨0, fun _ ⟨N, _, h⟩ ↦ h ▸ traceNorm_nonneg N⟩ ⟨M, hM, rfl⟩

/-- Lower bound on `approxTraceNorm` from a uniform lower bound over approximating matrices. -/
theorem le_approxTraceNorm_of_forall [DecidableEq Y] {F : X → Y → Option Bool} {ε c : ℝ}
    (hε : 0 ≤ ε) (h : ∀ M : Matrix X Y ℝ, IsApproxSign F ε M → c ≤ traceNorm M) :
    c ≤ approxTraceNorm F ε := by
  obtain ⟨M₀, hM₀⟩ := exists_isApproxSign F hε
  exact le_csInf ⟨traceNorm M₀, M₀, hM₀, rfl⟩ fun _ ⟨M, hM, ht⟩ ↦ ht ▸ h M hM

/-- Dual witness functional for `prop:approxtracelower`. -/
@[expose] noncomputable def approxTraceWitnessVal [DecidableEq Y]
    (F : X → Y → Option Bool) (ε : ℝ) (Φ : Matrix X Y ℝ) : ℝ :=
  (∑ x : X, ∑ y : Y, (match F x y with | some b => signVal b * Φ x y | none => 0) -
      ε * l1Norm Φ -
      ∑ x : X, ∑ y : Y, if F x y = none then |Φ x y| else 0) /
    specNorm Φ

/-- Quotient formula for `approxTraceWitnessVal`. -/
theorem approxTraceWitnessVal_eq_div [DecidableEq Y]
    (F : X → Y → Option Bool) (ε : ℝ) (Φ : Matrix X Y ℝ) :
    approxTraceWitnessVal F ε Φ =
      (∑ x : X, ∑ y : Y, (match F x y with | some b => signVal b * Φ x y | none => 0) -
          ε * l1Norm Φ -
          ∑ x : X, ∑ y : Y, if F x y = none then |Φ x y| else 0) /
        specNorm Φ := rfl

/-- **Approximate trace norm dual witness lower bound** (`prop:approxtracelower`,
`ff-rank.tex:1818`): for any partial sign matrix `F`, `ε ≥ 0`, and nonzero real matrix `Φ`,
`‖F‖_{Σ, ε} ≥ (∑_{dom F} F_{xy} Φ_{xy} - ε ‖Φ‖_1 - ∑_{∉ dom F} |Φ_{xy}|) / ‖Φ‖`. -/
theorem approxTraceNorm_ge_of_witness [DecidableEq Y]
    (F : X → Y → Option Bool) {ε : ℝ} (hε : 0 ≤ ε)
    {Φ : Matrix X Y ℝ} (hΦ : Φ ≠ 0) :
    approxTraceWitnessVal F ε Φ ≤ approxTraceNorm F ε := by
  have hspec_pos : 0 < specNorm Φ := specNorm_pos_of_ne_zero hΦ
  refine le_approxTraceNorm_of_forall hε fun M hM ↦ ?_
  rw [approxTraceWitnessVal, div_le_iff₀ hspec_pos]
  have hinner_ub : matInner Φ M ≤ traceNorm M * specNorm Φ := by
    calc matInner Φ M ≤ |matInner Φ M| := le_abs_self _
      _ ≤ specNorm Φ * traceNorm M := abs_matInner_le_specNorm_mul_traceNorm Φ M
      _ = traceNorm M * specNorm Φ := mul_comm _ _
  have hinner_lb :
      (∑ x : X, ∑ y : Y, match F x y with | some b => signVal b * Φ x y | none => 0) -
        ε * l1Norm Φ -
        (∑ x : X, ∑ y : Y, if F x y = none then |Φ x y| else 0) ≤
      matInner Φ M := by
    rw [matInner_eq_sum, l1Norm]
    simp only [Real.norm_eq_abs, Finset.mul_sum]
    have hpt (x : X) (y : Y) :
        (match F x y with | some b => signVal b * Φ x y | none => 0) -
          ε * |Φ x y| - (if F x y = none then |Φ x y| else 0) ≤
        Φ x y * M x y := by
      cases hF : F x y with
      | some b =>
        simp only [reduceCtorEq, ↓reduceIte, sub_zero]
        have hMb : |M x y - signVal b| ≤ ε := hM.1 x y b hF
        have h1 : -((M x y - signVal b) * Φ x y) ≤ |M x y - signVal b| * |Φ x y| := by
          calc -((M x y - signVal b) * Φ x y) ≤ |(M x y - signVal b) * Φ x y| := neg_le_abs _
            _ = |M x y - signVal b| * |Φ x y| := abs_mul _ _
        have h2 : |M x y - signVal b| * |Φ x y| ≤ ε * |Φ x y| :=
          mul_le_mul_of_nonneg_right hMb (abs_nonneg _)
        linarith
      | none =>
        simp only [↓reduceIte, zero_sub]
        have hMn : |M x y| ≤ 1 + ε := hM.2 x y hF
        have h1 : -(M x y * Φ x y) ≤ |M x y| * |Φ x y| := by
          calc -(M x y * Φ x y) ≤ |M x y * Φ x y| := neg_le_abs _
            _ = |M x y| * |Φ x y| := abs_mul _ _
        have h2 : |M x y| * |Φ x y| ≤ (1 + ε) * |Φ x y| :=
          mul_le_mul_of_nonneg_right hMn (abs_nonneg _)
        linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpt x y
    simpa [Finset.sum_sub_distrib] using hsum
  exact hinner_lb.trans hinner_ub

/-- Supremum form of `prop:approxtracelower` (`ff-rank.tex:1818`). -/
theorem approxTraceNorm_ge_sSup [DecidableEq Y]
    (F : X → Y → Option Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    sSup {v : ℝ | ∃ Φ : Matrix X Y ℝ, Φ ≠ 0 ∧ v = approxTraceWitnessVal F ε Φ} ≤
      approxTraceNorm F ε := by
  by_cases hne : ({v : ℝ | ∃ Φ : Matrix X Y ℝ, Φ ≠ 0 ∧ v = approxTraceWitnessVal F ε Φ}).Nonempty
  · exact csSup_le hne fun _ ⟨Φ, hΦ, hv⟩ ↦ hv ▸ approxTraceNorm_ge_of_witness F hε hΦ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact approxTraceNorm_nonneg F ε

end MatrixNorms

/-! ### Section 2.4: Finite-field Fourier transform on `F^{n × n}` -/

section FiniteFieldFourier

/-- Canonical nontrivial additive character `ω^x : F → ℂ` on a finite field `F` of characteristic
`p`, constructed by composing `ZMod.stdAddChar` with the field trace `Tr_{F / ZMod p}`
(`ff-rank.tex:1850`). -/
noncomputable def ffAddChar (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  let := ZMod.algebra F p
  (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

/-- `ffAddChar F` is nontrivial (`ffAddChar F ≠ 1`). -/
theorem ffAddChar_ne_one (F : Type*) [Field F] [Fintype F] : ffAddChar F ≠ 1 := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  let := ZMod.algebra F p
  obtain ⟨x, hx⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero (α := F))
  intro h1
  have hval : ffAddChar F x = 1 := by rw [h1]; rfl
  have hstd : ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F x) =
      ZMod.stdAddChar (N := p) 0 := by
    simpa [ffAddChar] using hval
  have hzero : Algebra.trace (ZMod p) F x = 0 := ZMod.injective_stdAddChar hstd
  exact hx (by simpa [mul_one] using hzero)

/-- `ffAddChar F` is primitive (`AddChar.IsPrimitive`). -/
theorem ffAddChar_isPrimitive (F : Type*) [Field F] [Fintype F] :
    (ffAddChar F).IsPrimitive :=
  AddChar.IsPrimitive.of_ne_one (ffAddChar_ne_one F)

section FiniteFieldFourierChars

variable {F : Type*} [Field F] [Fintype F]

/-- Homomorphism property `ω^{x + y} = ω^x ω^y` (`eq:omega-aplusb`, `ff-rank.tex:1855`). -/
theorem ffAddChar_add (x y : F) :
    ffAddChar F (x + y) = ffAddChar F x * ffAddChar F y :=
  AddChar.map_add_eq_mul (ffAddChar F) x y

/-- Conjugate-inverse identity `ω^{-x} = conj (ω^x)` (`eq:omega-inverses`, `ff-rank.tex:1856`). -/
theorem ffAddChar_neg (x : F) :
    ffAddChar F (-x) = star (ffAddChar F x) := by
  have hp : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  have h := AddChar.starComp_apply hp (φ := ffAddChar F) x
  simpa [AddChar.inv_apply'] using h.symm

/-- `‖ffAddChar F x‖ = 1` for every `x : F`. -/
theorem norm_ffAddChar (x : F) : ‖ffAddChar F x‖ = 1 := by
  have hsq : ‖ffAddChar F x‖ ^ 2 = 1 := by
    have hmul : star (ffAddChar F x) * ffAddChar F x = 1 := by
      rw [← ffAddChar_neg, ← ffAddChar_add, neg_add_cancel, AddChar.map_zero_eq_one]
    have hre := congrArg Complex.re hmul
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
    exact hre
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

/-- Vanishing character sum `∑_{x ∈ F} ω^{a x} = 0` for `a ≠ 0`
(`eq:omegasum`, `ff-rank.tex:1861`). -/
theorem sum_ffAddChar_mul [DecidableEq F] (a : F) :
    ∑ x : F, ffAddChar F (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  simpa [mul_comm] using AddChar.sum_mulShift (R := F) (R' := ℂ) a (ffAddChar_isPrimitive F)

/-- `ffAddChar F 0 = 1`. -/
theorem ffAddChar_zero : ffAddChar F 0 = 1 :=
  AddChar.map_zero_eq_one (ffAddChar F)

/-- Matrix character `χ_A(X) = ω^{⟨A, X⟩}` (`ff-rank.tex:1868`). -/
@[expose] noncomputable def matChar {n : ℕ} (A X : Matrix (Fin n) (Fin n) F) : ℂ :=
  ffAddChar F (matInner A X)

/-- Evaluation formula for `matChar`. -/
theorem matChar_eq_ffAddChar {n : ℕ} (A X : Matrix (Fin n) (Fin n) F) :
    matChar A X = ffAddChar F (matInner A X) := rfl

/-- Character homomorphism `χ_A(X + Y) = χ_A(X) χ_A(Y)`
(`eq:character-homomorphism`, `ff-rank.tex:1872`). -/
theorem matChar_add {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) F) :
    matChar A (X + Y) = matChar A X * matChar A Y := by
  rw [matChar, matInner_add_right, ffAddChar_add]; rfl

/-- Symmetry `χ_A(X) = χ_X(A)`. -/
theorem matChar_comm {n : ℕ} (A X : Matrix (Fin n) (Fin n) F) :
    matChar A X = matChar X A := by
  rw [matChar, matInner_comm]; rfl

/-- Conjugation `star (χ_A(X)) = χ_{-A}(X) = χ_A(-X)`. -/
theorem star_matChar {n : ℕ} (A X : Matrix (Fin n) (Fin n) F) :
    star (matChar A X) = matChar (-A) X := by
  rw [matChar, ← ffAddChar_neg, ← matInner_neg_left]; rfl

/-- **Character orthogonality** (`eq:innerchar`, `ff-rank.tex:1879`):
`∑_X χ_A(X) * conj (χ_B(X)) = q^{n^2}` if `A = B`, and `0` otherwise. -/
theorem sum_matChar_mul_conj [DecidableEq F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    ∑ X : Matrix (Fin n) (Fin n) F, matChar A X * star (matChar B X) =
      if A = B then (Fintype.card F : ℂ) ^ (n ^ 2) else 0 := by
  have hmap_sum (s : Finset (Fin n × Fin n)) (g : Fin n × Fin n → F) :
      ffAddChar F (∑ p ∈ s, g p) = ∏ p ∈ s, ffAddChar F (g p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ffAddChar_add, ih]
  have hrewrite (X : Matrix (Fin n) (Fin n) F) :
      matChar A X * star (matChar B X) =
        ∏ p : Fin n × Fin n, ffAddChar F ((A - B) p.1 p.2 * X p.1 p.2) := by
    rw [star_matChar, matChar, matChar, ← ffAddChar_add, ← matInner_add_left,
      show A + -B = A - B from (sub_eq_add_neg A B).symm, matInner_eq_sum,
      ← Fintype.sum_prod_type', hmap_sum]
  simp_rw [hrewrite]
  -- Factor the sum over `Matrix (Fin n) (Fin n) F` as a product over `p : Fin n × Fin n`.
  let e : Matrix (Fin n) (Fin n) F ≃ (Fin n × Fin n → F) :=
    (Equiv.refl _).trans (Equiv.curry (Fin n) (Fin n) F).symm
  have hfactor :
      ∑ X : Matrix (Fin n) (Fin n) F,
          ∏ p : Fin n × Fin n, ffAddChar F ((A - B) p.1 p.2 * X p.1 p.2) =
      ∏ p : Fin n × Fin n, ∑ x : F, ffAddChar F ((A - B) p.1 p.2 * x) := by
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv e _ _ fun X ↦ ?_
    rfl
  rw [hfactor]
  simp_rw [sum_ffAddChar_mul]
  by_cases hAB : A = B
  · subst hAB
    simp [sq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hAB)]
    have hex : ∃ p : Fin n × Fin n, A p.1 p.2 - B p.1 p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hAB
      ext i j
      exact sub_eq_zero.mp (hall (i, j))
    obtain ⟨p, hp⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [Matrix.sub_apply, hp])

/-- Fourier coefficient `\hat{f}(A) = q^{-n^2} ∑_X f(X) * conj (χ_A(X))`
(`eq:Fourier-transform`, `ff-rank.tex:1894`). -/
@[expose] noncomputable def fourierCoeff {n : ℕ} (f : Matrix (Fin n) (Fin n) F → ℂ)
    (A : Matrix (Fin n) (Fin n) F) : ℂ :=
  ((Fintype.card F : ℂ) ^ (n ^ 2))⁻¹ *
    ∑ X : Matrix (Fin n) (Fin n) F, f X * star (matChar A X)

/-- Sum formula for `fourierCoeff`. -/
theorem fourierCoeff_eq_sum {n : ℕ} (f : Matrix (Fin n) (Fin n) F → ℂ)
    (A : Matrix (Fin n) (Fin n) F) :
    fourierCoeff f A =
      ((Fintype.card F : ℂ) ^ (n ^ 2))⁻¹ *
        ∑ X : Matrix (Fin n) (Fin n) F, f X * star (matChar A X) := rfl

/-- **Fourier inversion** (`eq:f-reverse-fourier-transform`, `ff-rank.tex:1889`):
`f(X) = ∑_A \hat{f}(A) χ_A(X)`. -/
theorem fourier_inversion {n : ℕ}
    (f : Matrix (Fin n) (Fin n) F → ℂ) (X : Matrix (Fin n) (Fin n) F) :
    f X = ∑ A : Matrix (Fin n) (Fin n) F, fourierCoeff f A * matChar A X := by
  classical
  have hq : ((Fintype.card F : ℂ) ^ (n ^ 2)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [fourierCoeff, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (Y : Matrix (Fin n) (Fin n) F) :
      ∑ A : Matrix (Fin n) (Fin n) F, f Y * (star (matChar A Y) * matChar A X) =
        f Y * if X = Y then (Fintype.card F : ℂ) ^ (n ^ 2) else 0 := by
    rw [← Finset.mul_sum]
    congr 1
    have hcomm : ∑ A : Matrix (Fin n) (Fin n) F, star (matChar A Y) * matChar A X =
        ∑ A : Matrix (Fin n) (Fin n) F, matChar X A * star (matChar Y A) :=
      Finset.sum_congr rfl fun A _ ↦ by rw [matChar_comm A X, matChar_comm A Y, mul_comm]
    rw [hcomm, sum_matChar_mul_conj]
  simp_rw [hinner]
  rw [Finset.sum_eq_single X]
  · simp only [↓reduceIte]
    rw [mul_comm (f X), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · intro Y _ hYX; simp [Ne.symm hYX]
  · intro h; exact absurd (Finset.mem_univ X) h

/-- **Parseval's identity** (`eq:parsevals`, `ff-rank.tex:1903`):
`q^{-n^2} ∑_X ‖f(X)‖^2 = ∑_A ‖\hat{f}(A)‖^2`. -/
theorem parseval_identity {n : ℕ} (f : Matrix (Fin n) (Fin n) F → ℂ) :
    ((Fintype.card F : ℝ) ^ (n ^ 2))⁻¹ *
        ∑ X : Matrix (Fin n) (Fin n) F, ‖f X‖ ^ 2 =
      ∑ A : Matrix (Fin n) (Fin n) F, ‖fourierCoeff f A‖ ^ 2 := by
  classical
  have hqR : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n ^ 2) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  have hC : (∑ X : Matrix (Fin n) (Fin n) F, f X * star (f X)) =
      ((Fintype.card F : ℂ) ^ (n ^ 2)) *
        ∑ A : Matrix (Fin n) (Fin n) F, fourierCoeff f A * star (fourierCoeff f A) := by
    have hexp (X : Matrix (Fin n) (Fin n) F) :
        f X * star (f X) =
          ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
            fourierCoeff f A * star (fourierCoeff f B) * (matChar A X * star (matChar B X)) := by
      conv_lhs => rw [fourier_inversion f X]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [star_mul']
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap (A : Matrix (Fin n) (Fin n) F) :
        ∑ X : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
          fourierCoeff f A * star (fourierCoeff f B) * (matChar A X * star (matChar B X)) =
        ((Fintype.card F : ℂ) ^ (n ^ 2)) * (fourierCoeff f A * star (fourierCoeff f A)) := by
      rw [Finset.sum_comm]
      have hB (B : Matrix (Fin n) (Fin n) F) :
          ∑ X : Matrix (Fin n) (Fin n) F,
            fourierCoeff f A * star (fourierCoeff f B) * (matChar A X * star (matChar B X)) =
          fourierCoeff f A * star (fourierCoeff f B) *
            if A = B then (Fintype.card F : ℂ) ^ (n ^ 2) else 0 := by
        rw [← Finset.mul_sum, sum_matChar_mul_conj]
      simp_rw [hB]
      rw [Finset.sum_eq_single A]
      · simp [mul_comm]
      · intro B _ hBA; simp [Ne.symm hBA]
      · intro h; exact absurd (Finset.mem_univ A) h
    simp_rw [hswap, ← Finset.mul_sum]
  have hre := congrArg Complex.re hC
  have hnorm_eq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hre' : ∑ X : Matrix (Fin n) (Fin n) F, ‖f X‖ ^ 2 =
      (Fintype.card F : ℝ) ^ (n ^ 2) * ∑ A : Matrix (Fin n) (Fin n) F, ‖fourierCoeff f A‖ ^ 2 := by
    rw [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.re_sum] at hre
    simpa only [hnorm_eq] using hre
  rw [hre', inv_mul_cancel_left₀ hqR.ne']

end FiniteFieldFourierChars

/-- The unitary finite-field matrix Fourier transform `H_n = q^{-n^2 / 2} [ω^{⟨A, B⟩}]_{A, B}`
(`ff-rank.tex:1912`). -/
noncomputable def fourierMatrix (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Matrix (Matrix (Fin n) (Fin n) F) (Matrix (Fin n) (Fin n) F) ℂ :=
  Matrix.of fun A B ↦ ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ * matChar A B

variable {F : Type*} [Field F] [Fintype F]

/-- **Unitarity of `H_n`** (`eq:Hnq-unitary`, `ff-rank.tex:1917`):
`H_n * H_nᴴ = 1` and `H_nᴴ * H_n = 1`. -/
theorem fourierMatrix_unitary [DecidableEq F] (n : ℕ) :
    fourierMatrix F n * (fourierMatrix F n)ᴴ = 1 ∧
    (fourierMatrix F n)ᴴ * fourierMatrix F n = 1 := by
  have hqR : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n ^ 2) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  have hsq : ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ *
      ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ =
      ((Fintype.card F : ℂ) ^ (n ^ 2))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hqR.le,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  have hsymm : (fourierMatrix F n)ᵀ = fourierMatrix F n := by
    ext A B; simp [fourierMatrix, matChar_comm]
  have h1 : fourierMatrix F n * (fourierMatrix F n)ᴴ = 1 := by
    ext A B
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix, Matrix.of_apply,
      star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    have hpull :
        ∑ X : Matrix (Fin n) (Fin n) F,
          ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ * matChar A X *
            (((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (matChar B X)) =
        (((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ *
            ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹) *
          ∑ X : Matrix (Fin n) (Fin n) F, matChar A X * star (matChar B X) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ by rw [Complex.star_def]; ring
    rw [hpull, hsq, sum_matChar_mul_conj]
    split_ifs with hAB
    · exact inv_mul_cancel₀ (by exact_mod_cast hqR.ne')
    · simp
  refine ⟨h1, ?_⟩
  have h2 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, Matrix.transpose_one, hsymm] at h2
  have hct : ((fourierMatrix F n)ᴴ)ᵀ = (fourierMatrix F n)ᴴ := by
    ext A B
    simp [Matrix.conjTranspose_apply, fourierMatrix, matChar_comm]
  rwa [hct] at h2

/-- **Additive-matrix Fourier diagonalization** (`fact:spectraltofourier`, `ff-rank.tex:1928`):
for `Φ_{X, Y} = φ(X + Y)`, `Φ = H_n * diag(q^{n^2} \hat{φ}(A)) * H_n`. -/
theorem addMatrix_eq_fourier_mul_diagonal [DecidableEq F] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) F → ℂ) :
    Matrix.of (fun X Y : Matrix (Fin n) (Fin n) F ↦ φ (X + Y)) =
      fourierMatrix F n *
        Matrix.diagonal (fun A ↦ (Fintype.card F : ℂ) ^ (n ^ 2) * fourierCoeff φ A) *
        fourierMatrix F n := by
  have hqR : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n ^ 2) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  have hcancel :
      ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ *
        ((Fintype.card F : ℂ) ^ (n ^ 2)) *
        ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ = 1 := by
    have hsq : ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ) *
        ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ) = (Fintype.card F : ℂ) ^ (n ^ 2) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hqR.le, Complex.ofReal_pow,
        Complex.ofReal_natCast]
    have hne : ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hqR).ne'
    rw [← hsq]
    field_simp [hne]
  ext X Y
  rw [Matrix.of_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, fourierMatrix, Matrix.of_apply]
  rw [fourier_inversion φ (X + Y)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [matChar_add, matChar_comm A X]
  calc fourierCoeff φ A * (matChar X A * matChar A Y)
      = 1 * fourierCoeff φ A * (matChar X A * matChar A Y) := by rw [one_mul]
    _ = (((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ *
          ((Fintype.card F : ℂ) ^ (n ^ 2)) *
          ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹) *
        fourierCoeff φ A * (matChar X A * matChar A Y) := by rw [hcancel]
    _ = ((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ * matChar X A *
          ((Fintype.card F : ℂ) ^ (n ^ 2) * fourierCoeff φ A) *
          (((√((Fintype.card F : ℝ) ^ (n ^ 2)) : ℝ) : ℂ)⁻¹ * matChar A Y) := by ring

/-- **Spectral norm of an additive matrix via Fourier spectrum** (`fact:spectraltofourier`,
`ff-rank.tex:1939`): if `q^{n^2} ‖\hat{φ}(A)‖ ≤ C` for all `A`, then `‖[φ(X+Y)]‖ ≤ C`. -/
theorem specNorm_addMatrix_le [DecidableEq F] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) F → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ A, (Fintype.card F : ℝ) ^ (n ^ 2) * ‖fourierCoeff φ A‖ ≤ C) :
    specNorm (Matrix.of fun X Y : Matrix (Fin n) (Fin n) F ↦ φ (X + Y)) ≤ C := by
  rw [addMatrix_eq_fourier_mul_diagonal φ]
  have hU := fourierMatrix_unitary (F := F) n
  rw [specNorm_mul_unitary_right hU.1, specNorm_unitary_mul_left hU.2]
  refine specNorm_diagonal_le _ hC fun A ↦ ?_
  simpa [norm_mul, norm_pow, Complex.norm_natCast] using hφ A

/-- Real version of `specNorm_addMatrix_le`: for `φ : F^{n × n} → ℝ`,
`‖[φ(X + Y)]‖ ≤ C` whenever `∀ A, q^{n^2} ‖\hat{φ}(A)‖ ≤ C`. -/
theorem specNorm_addMatrix_real_le [DecidableEq F] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) F → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ A, (Fintype.card F : ℝ) ^ (n ^ 2) * ‖fourierCoeff (fun X ↦ (φ X : ℂ)) A‖ ≤ C) :
    specNorm (Matrix.of fun X Y : Matrix (Fin n) (Fin n) F ↦ φ (X + Y)) ≤ C := by
  rw [← specNorm_map_ofReal]
  exact specNorm_addMatrix_le (fun X ↦ (φ X : ℂ)) hC hφ

/-- **Trace norm of an additive matrix via Fourier spectrum** (`fact:spectraltofourier`,
`ff-rank.tex:1939`): `‖[φ(X + Y)]‖_Σ = ∑_A q^{n^2} ‖\hat{φ}(A)‖`. -/
theorem traceNorm_addMatrix_eq [DecidableEq F] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) F → ℂ) :
    traceNorm (Matrix.of fun X Y : Matrix (Fin n) (Fin n) F ↦ φ (X + Y)) =
      ∑ A : Matrix (Fin n) (Fin n) F, (Fintype.card F : ℝ) ^ (n ^ 2) * ‖fourierCoeff φ A‖ := by
  rw [addMatrix_eq_fourier_mul_diagonal φ]
  have hU := fourierMatrix_unitary (F := F) n
  rw [traceNorm_mul_unitary_right hU.1, traceNorm_unitary_mul_left hU.2, traceNorm_diagonal]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp [norm_pow]

end FiniteFieldFourier

end Papers.arxiv_2410_20094
