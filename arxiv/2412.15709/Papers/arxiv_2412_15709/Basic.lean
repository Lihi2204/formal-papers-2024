module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Arati, P. Devaraj, Shankhadeep Mondal,
   "Optimal dual pairs of frames for erasures", arXiv:2412.15709,
   https://arxiv.org/abs/2412.15709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

import PaperLib.Analysis.EquiangularTightFrame.Fourier
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Basic Frame Duality, Uniformity, Erasure Error Operators, and Norm Evaluations

Foundational definitions and analytic/algebraic identities for the study of optimal dual pairs of
finite frames under deterministic coefficient erasures in a finite-dimensional complex Hilbert space
`H`.

Note on inner-product convention: Lean's `⟪x, y⟫_ℂ` is conjugate-linear in `x` and linear in `y`,
whereas the source preprint writes `\langle y, x \rangle` linearly in the first argument and
conjugate-linearly in the second. All formulas below respect Lean's convention faithfully.

## Main declarations

* `IsEquiangular`: equal-norm finite families with constant off-diagonal inner-product modulus.
* `IsDualPair`: dual frame pairs `(F, G)` with symmetry (`dualPair_symm`, `isDualPair_comm`),
  right-frame property (`isFrame_right_of_isDualPair`), canonical-dual parameterization
  (`isDualPair_canonicalDual`, `isDualPair_eq_canonicalDual_add_null`, `isDualPair_add_null`),
  tight/Parseval specializations (`canonicalDual_eq_inv_smul_of_isTight`, `isDualPair_tight_iff`),
  trace identity (`trace_dualPair_inner_eq_finrank`), dimension bound
  (`finrank_le_card_of_isDualPair`), and double-sum trace laws
  (`sum_inner_dualPair_double_eq_finrank`, `sum_cross_dualPair_double_eq_finrank`).
* `IsOneUniform`, `IsTwoUniform`: `1`-uniform and `2`-uniform dual pairs with exact diagonal and
  off-diagonal constants (`isOneUniform_iff_eq_div`, `isTwoUniform_iff_eq_const`).
* `erasureSubsets`, `erasureErrorOp`, `frobeniusNorm`, `spectralRadiusReal`, `numRadius`:
  erasure index sets, error operators, and the three error measures.
* Unitary and invertible operator covariance (`isDualPair_comp_unitary_iff`,
  `isDualPair_comp_continuousLinearEquiv_iff`).
* Exact evaluations: Frobenius norm squared (`frobeniusNorm_erasureErrorOp_sq`), single-erasure
  evaluations (`frobeniusNorm_erasureErrorOp_singleton`, `numRadius_erasureErrorOp_singleton`,
  `spectralRadiusReal_rankOne`, `spectralRadiusReal_erasureErrorOp_singleton`), and the
  `2`-erasure spectral radius bridge (`erasurePairMatrix`, `spectralRadiusReal_erasureErrorOp_pair`,
  `spectralRadiusReal_erasureErrorOp_pair_of_isOneUniform`).
* `exists_equalNormParsevalFrame`: Casazza--Leon existence of equal-norm Parseval frames for
  `Module.finrank ℂ H ≤ N`.
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Matrix

namespace Papers.arxiv_2412_15709

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Equiangular Families -/

/-- A finite family `F : Fin N → H` is equiangular if it is equal-norm and there exists `c : ℝ`
such that `‖⟪F i, F j⟫_ℂ‖ = c` for all distinct `i ≠ j`. -/
def IsEquiangular {N : ℕ} (F : Fin N → H) : Prop :=
  FiniteFrame.IsEqualNorm F ∧ ∃ c : ℝ, ∀ i j : Fin N, i ≠ j → ‖⟪F i, F j⟫_ℂ‖ = c

/-- Definitional equation for `IsEquiangular`. -/
theorem isEquiangular_def {N : ℕ} (F : Fin N → H) :
    IsEquiangular F =
      (FiniteFrame.IsEqualNorm F ∧ ∃ c : ℝ, ∀ i j : Fin N, i ≠ j → ‖⟪F i, F j⟫_ℂ‖ = c) := rfl

/-- Characterization of `IsEquiangular`. -/
@[simp, grind =]
theorem isEquiangular_iff {N : ℕ} {F : Fin N → H} :
    IsEquiangular F ↔
      FiniteFrame.IsEqualNorm F ∧ ∃ c : ℝ, ∀ i j : Fin N, i ≠ j → ‖⟪F i, F j⟫_ℂ‖ = c :=
  Iff.rfl

/-- An equiangular family is equal-norm. -/
theorem IsEquiangular.isEqualNorm {N : ℕ} {F : Fin N → H} (h : IsEquiangular F) :
    FiniteFrame.IsEqualNorm F := h.1

/-! ### Dual Frame Pairs -/

/-- A pair `(F, G)` of `Fin N`-indexed families in `H` is a dual pair if `F` is a frame for `H`
and `∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f` for every `f : H`. -/
def IsDualPair {N : ℕ} (F G : Fin N → H) : Prop :=
  FiniteFrame.IsFrame ℂ F ∧ ∀ f : H, ∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f

/-- Definitional equation for `IsDualPair`. -/
theorem isDualPair_def {N : ℕ} (F G : Fin N → H) :
    IsDualPair F G = (FiniteFrame.IsFrame ℂ F ∧ ∀ f : H, ∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f) :=
  rfl

/-- Characterization of `IsDualPair`. -/
@[simp, grind =]
theorem isDualPair_iff {N : ℕ} {F G : Fin N → H} :
    IsDualPair F G ↔ FiniteFrame.IsFrame ℂ F ∧ ∀ f : H, ∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f :=
  Iff.rfl

/-- The left family of a dual pair is a finite frame. -/
theorem IsDualPair.isFrame_left {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    FiniteFrame.IsFrame ℂ F := h.1

/-- Reconstruction formula `∑ i, ⟪G i, f⟫_ℂ • F i = f` for a dual pair `(F, G)`. -/
theorem IsDualPair.sum_right_smul_left {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) (f : H) :
    ∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f := h.2 f

private lemma reconstruction_swap {N : ℕ} {F G : Fin N → H}
    (h : ∀ f : H, ∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f) (g : H) :
    ∑ i : Fin N, ⟪F i, g⟫_ℂ • G i = g := by
  refine ext_inner_left ℂ fun f ↦ ?_
  calc
    ⟪f, ∑ i : Fin N, ⟪F i, g⟫_ℂ • G i⟫_ℂ
        = ∑ i : Fin N, ⟪F i, g⟫_ℂ * ⟪f, G i⟫_ℂ := by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_right, mul_comm]
    _ = ∑ i : Fin N, conj ⟪G i, f⟫_ℂ * ⟪F i, g⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_conj_symm, mul_comm]
    _ = ⟪∑ i : Fin N, ⟪G i, f⟫_ℂ • F i, g⟫_ℂ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left]
    _ = ⟪f, g⟫_ℂ := by rw [h f]

private lemma sum_smul_eq_zero_iff {N : ℕ} (F U : Fin N → H) :
    (∀ f : H, ∑ i : Fin N, ⟪U i, f⟫_ℂ • F i = 0) ↔
      (∀ f : H, ∑ i : Fin N, ⟪F i, f⟫_ℂ • U i = 0) := by
  have h_imp : ∀ (A B : Fin N → H), (∀ f : H, ∑ i : Fin N, ⟪B i, f⟫_ℂ • A i = 0) →
      (∀ f : H, ∑ i : Fin N, ⟪A i, f⟫_ℂ • B i = 0) := by
    intro A B hAB g
    refine ext_inner_left ℂ fun f ↦ ?_
    calc
      ⟪f, ∑ i : Fin N, ⟪A i, g⟫_ℂ • B i⟫_ℂ
          = ∑ i : Fin N, ⟪A i, g⟫_ℂ * ⟪f, B i⟫_ℂ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_smul_right, mul_comm]
      _ = ∑ i : Fin N, conj ⟪B i, f⟫_ℂ * ⟪A i, g⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_conj_symm, mul_comm]
      _ = ⟪∑ i : Fin N, ⟪B i, f⟫_ℂ • A i, g⟫_ℂ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_left]
      _ = ⟪f, 0⟫_ℂ := by rw [hAB f, inner_zero_left, inner_zero_right]
  exact ⟨h_imp F U, h_imp U F⟩

/-! ### 1-Uniform and 2-Uniform Dual Pairs -/

/-- A dual pair `(F, G)` is `1`-uniform if `⟪G i, F i⟫_ℂ` is constant across all `i : Fin N`. -/
def IsOneUniform {N : ℕ} (F G : Fin N → H) : Prop :=
  IsDualPair F G ∧ ∃ c : ℂ, ∀ i : Fin N, ⟪G i, F i⟫_ℂ = c

/-- Definitional equation for `IsOneUniform`. -/
theorem isOneUniform_def {N : ℕ} (F G : Fin N → H) :
    IsOneUniform F G = (IsDualPair F G ∧ ∃ c : ℂ, ∀ i : Fin N, ⟪G i, F i⟫_ℂ = c) := rfl

/-- Characterization of `IsOneUniform`. -/
@[simp, grind =]
theorem isOneUniform_iff {N : ℕ} {F G : Fin N → H} :
    IsOneUniform F G ↔ IsDualPair F G ∧ ∃ c : ℂ, ∀ i : Fin N, ⟪G i, F i⟫_ℂ = c := Iff.rfl

/-- A `1`-uniform dual pair is a dual pair. -/
theorem IsOneUniform.isDualPair {N : ℕ} {F G : Fin N → H} (h : IsOneUniform F G) :
    IsDualPair F G := h.1

/-- A dual pair `(F, G)` is `2`-uniform if it is `1`-uniform and there exists `c : ℂ` such that
`⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = c` for all distinct `i ≠ j`. -/
def IsTwoUniform {N : ℕ} (F G : Fin N → H) : Prop :=
  IsOneUniform F G ∧ ∃ c : ℂ, ∀ i j : Fin N, i ≠ j → ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = c

/-- Definitional equation for `IsTwoUniform`. -/
theorem isTwoUniform_def {N : ℕ} (F G : Fin N → H) :
    IsTwoUniform F G =
      (IsOneUniform F G ∧ ∃ c : ℂ, ∀ i j : Fin N, i ≠ j → ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = c) :=
  rfl

/-- Characterization of `IsTwoUniform`. -/
@[simp, grind =]
theorem isTwoUniform_iff {N : ℕ} {F G : Fin N → H} :
    IsTwoUniform F G ↔
      IsOneUniform F G ∧ ∃ c : ℂ, ∀ i j : Fin N, i ≠ j → ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = c :=
  Iff.rfl

/-- A `2`-uniform dual pair is `1`-uniform. -/
theorem IsTwoUniform.isOneUniform {N : ℕ} {F G : Fin N → H} (h : IsTwoUniform F G) :
    IsOneUniform F G := h.1

/-! ### Erasure Subsets, Error Operators, and Error Measures -/

/-- The collection `\mathcal{A}_m` of `m`-element erasure index subsets of `Fin N`. -/
def erasureSubsets (N m : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.powersetCard m

/-- Definitional equation for `erasureSubsets`. -/
theorem erasureSubsets_def (N m : ℕ) :
    erasureSubsets N m = Finset.univ.powersetCard m := rfl

/-- Membership characterization for `erasureSubsets`. -/
@[simp, grind =]
theorem mem_erasureSubsets_iff {N m : ℕ} {Λ : Finset (Fin N)} :
    Λ ∈ erasureSubsets N m ↔ Λ.card = m := by
  simp [erasureSubsets_def]

/-- Cardinality of `erasureSubsets N m` equals `N.choose m`. -/
theorem card_erasureSubsets (N m : ℕ) : (erasureSubsets N m).card = N.choose m := by
  simp [erasureSubsets_def]

/-- Whenever `m ≤ N`, `erasureSubsets N m` is nonempty. -/
theorem erasureSubsets_nonempty {N m : ℕ} (hm : m ≤ N) : (erasureSubsets N m).Nonempty := by
  rw [← Finset.card_pos, card_erasureSubsets]
  exact Nat.choose_pos hm

/-- The erasure error operator `E_{\Lambda,F,G} f = ∑ i ∈ Λ, ⟪F i, f⟫_ℂ • G i` associated to
erasure locations `Λ : Finset (Fin N)`. -/
def erasureErrorOp {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) : H →L[ℂ] H :=
  ∑ i ∈ Λ, InnerProductSpace.rankOne ℂ (G i) (F i)

/-- Definitional equation for `erasureErrorOp`. -/
theorem erasureErrorOp_def {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) :
    erasureErrorOp F G Λ = ∑ i ∈ Λ, InnerProductSpace.rankOne ℂ (G i) (F i) := rfl

/-- Pointwise evaluation of `erasureErrorOp`. -/
@[simp]
theorem erasureErrorOp_apply {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) (f : H) :
    erasureErrorOp F G Λ f = ∑ i ∈ Λ, ⟪F i, f⟫_ℂ • G i := by
  simp [erasureErrorOp_def]

/-- Evaluation of `erasureErrorOp` at the empty subset. -/
@[simp]
theorem erasureErrorOp_empty {N : ℕ} (F G : Fin N → H) :
    erasureErrorOp F G (∅ : Finset (Fin N)) = 0 := by
  simp [erasureErrorOp_def]

/-- Evaluation of `erasureErrorOp` at a singleton `{i}`. -/
@[simp]
theorem erasureErrorOp_singleton {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    erasureErrorOp F G {i} = InnerProductSpace.rankOne ℂ (G i) (F i) := by
  simp [erasureErrorOp_def]

/-- The real-valued spectral radius `(spectralRadius ℂ T).toReal` of `T : H →L[ℂ] H`. -/
def spectralRadiusReal (T : H →L[ℂ] H) : ℝ :=
  (spectralRadius ℂ T).toReal

/-- Definitional equation for `spectralRadiusReal`. -/
theorem spectralRadiusReal_def (T : H →L[ℂ] H) :
    spectralRadiusReal T = (spectralRadius ℂ T).toReal := rfl

/-- Nonnegativity of `spectralRadiusReal`. -/
theorem spectralRadiusReal_nonneg (T : H →L[ℂ] H) : 0 ≤ spectralRadiusReal T :=
  ENNReal.toReal_nonneg

/-- The numerical radius `T.numericalRadius` of `T : H →L[ℂ] H`. -/
def numRadius (T : H →L[ℂ] H) : ℝ :=
  T.numericalRadius

/-- Definitional equation for `numRadius`. -/
theorem numRadius_def (T : H →L[ℂ] H) : numRadius T = T.numericalRadius := rfl

/-- Nonnegativity of `numRadius`. -/
theorem numRadius_nonneg (T : H →L[ℂ] H) : 0 ≤ numRadius T :=
  ContinuousLinearMap.numericalRadius_nonneg T

/-- Exact numerical radius of a single-erasure operator `erasureErrorOp F G {i}`. -/
theorem numRadius_erasureErrorOp_singleton {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    numRadius (erasureErrorOp F G {i}) = (‖G i‖ * ‖F i‖ + ‖⟪F i, G i⟫_ℂ‖) / 2 := by
  rw [numRadius_def, erasureErrorOp_singleton, ContinuousLinearMap.numericalRadius_rankOne]

/-- Variant of `numRadius_erasureErrorOp_singleton` with `‖F i‖ * ‖G i‖` and `‖⟪G i, F i⟫_ℂ‖`. -/
theorem numRadius_erasureErrorOp_singleton' {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    numRadius (erasureErrorOp F G {i}) = (‖F i‖ * ‖G i‖ + ‖⟪G i, F i⟫_ℂ‖) / 2 := by
  rw [numRadius_erasureErrorOp_singleton, mul_comm ‖G i‖ ‖F i‖, norm_inner_symm]

/-- The `2 × 2` overlap matrix associated with erasing distinct indices `i` and `j`. -/
def erasurePairMatrix {N : ℕ} (F G : Fin N → H) (i j : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then ⟪F i, G i⟫_ℂ else ⟪F i, G j⟫_ℂ)
    else (if c = 0 then ⟪F j, G i⟫_ℂ else ⟪F j, G j⟫_ℂ)

/-- Definitional equation for `erasurePairMatrix`. -/
theorem erasurePairMatrix_def {N : ℕ} (F G : Fin N → H) (i j : Fin N) :
    erasurePairMatrix F G i j =
      Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then ⟪F i, G i⟫_ℂ else ⟪F i, G j⟫_ℂ)
        else (if c = 0 then ⟪F j, G i⟫_ℂ else ⟪F j, G j⟫_ℂ) :=
  rfl

end Definitions

section ComplexSqrtHelpers

/-- Existence of a complex square root `w` with nonnegative real part (`0 ≤ w.re`). -/
theorem exists_sq_eq_and_re_nonneg (z : ℂ) : ∃ w : ℂ, w ^ 2 = z ∧ 0 ≤ w.re := by
  set r : ℝ := ‖z‖
  have hrx : |z.re| ≤ r := Complex.abs_re_le_norm z
  have hrp : 0 ≤ (r + z.re) / 2 := by linarith [neg_le_of_abs_le hrx]
  have hrm : 0 ≤ (r - z.re) / 2 := by linarith [le_of_abs_le hrx]
  let a : ℝ := Real.sqrt ((r + z.re) / 2)
  let s : ℝ := if 0 ≤ z.im then 1 else -1
  let b : ℝ := s * Real.sqrt ((r - z.re) / 2)
  refine ⟨⟨a, b⟩, ?_, Real.sqrt_nonneg _⟩
  have hs2 : s ^ 2 = 1 := by
    dsimp [s]; split_ifs <;> norm_num
  have hprod_sq : (a * Real.sqrt ((r - z.re) / 2)) ^ 2 = (|z.im| / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrp, Real.sq_sqrt hrm, div_pow, sq_abs]
    have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, ← sq, ← sq] at h
      exact h.symm
    linarith
  have hprod_nn : 0 ≤ a * Real.sqrt ((r - z.re) / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hab : a * Real.sqrt ((r - z.re) / 2) = |z.im| / 2 :=
    (sq_eq_sq₀ hprod_nn (by positivity)).mp hprod_sq
  apply Complex.ext
  · simp only [sq, Complex.mul_re]
    rw [← sq, ← sq, mul_pow, hs2, one_mul, Real.sq_sqrt hrp, Real.sq_sqrt hrm]
    ring
  · simp only [sq, Complex.mul_im]
    calc
      a * b + b * a = 2 * s * (a * Real.sqrt ((r - z.re) / 2)) := by dsimp [b]; ring
      _ = 2 * s * (|z.im| / 2) := by rw [hab]
      _ = s * |z.im| := by ring
      _ = z.im := by
            dsimp [s]
            split_ifs with him
            · rw [one_mul, abs_of_nonneg him]
            · rw [abs_of_neg (lt_of_not_ge him)]; ring

/-- When `w ^ 2 = z` and `0 ≤ w.re`, we have `Real.sqrt z.re ≤ w.re`. -/
theorem sqrt_re_le_re_of_sq_eq {z w : ℂ} (hw : w ^ 2 = z) (hw_re : 0 ≤ w.re) :
    Real.sqrt z.re ≤ w.re := by
  have hre : z.re = w.re ^ 2 - w.im ^ 2 := by
    have h := congrArg Complex.re hw
    simp only [sq, Complex.mul_re] at h
    linarith
  have hle : z.re ≤ w.re ^ 2 := by linarith [sq_nonneg w.im]
  exact Real.sqrt_le_iff.mpr ⟨hw_re, hle⟩

end ComplexSqrtHelpers

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Canonical Dual, Tight Frames, and Operator Measures on Complete Hilbert Spaces -/

/-- Every finite frame forms a dual pair with its canonical dual frame. -/
theorem isDualPair_canonicalDual {N : ℕ} {F : Fin N → H} (hF : FiniteFrame.IsFrame ℂ F) :
    IsDualPair F (FiniteFrame.canonicalDual ℂ F) :=
  ⟨hF, hF.sum_canonicalDual_inner_smul⟩

/-- Conversely, adding a null-synthesis perturbation `U` (`∑ i, ⟪U i, f⟫_ℂ • F i = 0`) to the
canonical dual of a frame `F` yields a dual pair. -/
theorem isDualPair_add_null {N : ℕ} {F U : Fin N → H} (hF : FiniteFrame.IsFrame ℂ F)
    (hU : ∀ f : H, ∑ i : Fin N, ⟪U i, f⟫_ℂ • F i = 0) :
    IsDualPair F (fun i ↦ FiniteFrame.canonicalDual ℂ F i + U i) := by
  refine ⟨hF, fun f ↦ ?_⟩
  simp only [inner_add_left, add_smul, Finset.sum_add_distrib,
    hF.sum_canonicalDual_inner_smul f, hU f, add_zero]

/-- Symmetric null-perturbation converse using `∑ i, ⟪F i, f⟫_ℂ • U i = 0`. -/
theorem isDualPair_add_null_right {N : ℕ} {F U : Fin N → H} (hF : FiniteFrame.IsFrame ℂ F)
    (hU : ∀ f : H, ∑ i : Fin N, ⟪F i, f⟫_ℂ • U i = 0) :
    IsDualPair F (fun i ↦ FiniteFrame.canonicalDual ℂ F i + U i) :=
  isDualPair_add_null hF ((sum_smul_eq_zero_iff F U).mpr hU)

/-- For an `A`-tight frame `F`, the canonical dual is `(A : ℂ)⁻¹ • F i`. -/
theorem canonicalDual_eq_inv_smul_of_isTight {N : ℕ} {A : ℝ} {F : Fin N → H}
    (hF : FiniteFrame.IsTight ℂ A F) (i : Fin N) :
    FiniteFrame.canonicalDual ℂ F i = ((A : ℂ)⁻¹) • F i := by
  have hS : FiniteFrame.frameOp ℂ F = A • (1 : H →L[ℂ] H) :=
    (FiniteFrame.isTight_iff_frameOp_eq_smul_one.mp hF).2
  have hsp : IsStrictlyPositive (FiniteFrame.frameOp ℂ F) :=
    FiniteFrame.isFrame_iff_isStrictlyPositive_frameOp.mp hF.isFrame
  have hmul : FiniteFrame.frameOp ℂ F (FiniteFrame.canonicalDual ℂ F i) = F i := by
    rw [FiniteFrame.canonicalDual_apply]
    change (FiniteFrame.frameOp ℂ F ∘L (FiniteFrame.frameOp ℂ F).invSqrt ∘L
      (FiniteFrame.frameOp ℂ F).invSqrt) (F i) = F i
    rw [ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hsp, one_apply_eq_self]
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.pos.ne'
  rw [hS, smul_apply, one_apply_eq_self] at hmul
  have hsmul : (A : ℂ) • FiniteFrame.canonicalDual ℂ F i = F i := by
    simpa [IsScalarTower.algebraMap_smul] using hmul
  calc
    FiniteFrame.canonicalDual ℂ F i
        = (A : ℂ)⁻¹ • ((A : ℂ) • FiniteFrame.canonicalDual ℂ F i) := by
            rw [smul_smul, inv_mul_cancel₀ hA_ne, one_smul]
    _ = (A : ℂ)⁻¹ • F i := by rw [hsmul]

/-- For a Parseval frame `F`, the canonical dual equals `F`. -/
theorem canonicalDual_eq_self_of_isParseval {N : ℕ} {F : Fin N → H}
    (hF : FiniteFrame.IsParseval ℂ F) :
    FiniteFrame.canonicalDual ℂ F = F := by
  funext i
  rw [canonicalDual_eq_inv_smul_of_isTight hF.isTight i]
  simp

/-- An `A`-tight frame forms a dual pair with `i ↦ (A : ℂ)⁻¹ • F i`. -/
theorem isDualPair_inv_smul_self_of_isTight {N : ℕ} {A : ℝ} {F : Fin N → H}
    (hF : FiniteFrame.IsTight ℂ A F) :
    IsDualPair F (fun i ↦ ((A : ℂ)⁻¹) • F i) := by
  have hcd := isDualPair_canonicalDual hF.isFrame
  have heq : FiniteFrame.canonicalDual ℂ F = fun i ↦ ((A : ℂ)⁻¹) • F i :=
    funext fun i ↦ canonicalDual_eq_inv_smul_of_isTight hF i
  rwa [heq] at hcd

/-- A Parseval frame forms a dual pair with itself. -/
theorem isDualPair_self_of_isParseval {N : ℕ} {F : Fin N → H}
    (hF : FiniteFrame.IsParseval ℂ F) :
    IsDualPair F F := by
  simpa [canonicalDual_eq_self_of_isParseval hF] using isDualPair_canonicalDual hF.isFrame

/-- Inner products of the canonical Parseval frame vectors equal mixed inner products with the
canonical dual frame. -/
theorem inner_canonicalParseval_eq_inner_canonicalDual {N : ℕ} (F : Fin N → H) (i j : Fin N) :
    ⟪FiniteFrame.canonicalParseval ℂ F i, FiniteFrame.canonicalParseval ℂ F j⟫_ℂ =
      ⟪F i, FiniteFrame.canonicalDual ℂ F j⟫_ℂ := by
  rw [FiniteFrame.canonicalParseval_apply, FiniteFrame.canonicalParseval_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_invSqrt,
    FiniteFrame.canonicalDual_apply, ContinuousLinearMap.comp_apply]

/-- Squared norms of the canonical Parseval frame vectors equal `⟪F i, canonicalDual ℂ F i⟫_ℂ`. -/
theorem norm_canonicalParseval_sq_eq_inner {N : ℕ} (F : Fin N → H) (i : Fin N) :
    (‖FiniteFrame.canonicalParseval ℂ F i‖ ^ 2 : ℂ) =
      ⟪F i, FiniteFrame.canonicalDual ℂ F i⟫_ℂ := by
  have hself := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (FiniteFrame.canonicalParseval ℂ F i)).symm
  rw [RCLike.ofReal_eq_complex_ofReal] at hself
  rw [hself]
  exact inner_canonicalParseval_eq_inner_canonicalDual F i i

/-- Adjoint of `erasureErrorOp F G Λ` is `erasureErrorOp G F Λ`. -/
@[simp]
theorem adjoint_erasureErrorOp {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) :
    (erasureErrorOp F G Λ).adjoint = erasureErrorOp G F Λ := by
  rw [erasureErrorOp_def, erasureErrorOp_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext f
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_left, inner_conj_symm,
    mul_comm]

/-- `ENNReal.ofReal (spectralRadiusReal T) = spectralRadius ℂ T`. -/
theorem ofReal_spectralRadiusReal (T : H →L[ℂ] H) :
    ENNReal.ofReal (spectralRadiusReal T) = spectralRadius ℂ T := by
  rw [spectralRadiusReal_def, ENNReal.ofReal_toReal T.spectralRadius_ne_top]

/-- Spectral radius is bounded above by numerical radius:
`spectralRadiusReal T ≤ numRadius T`. -/
theorem spectralRadiusReal_le_numRadius (T : H →L[ℂ] H) :
    spectralRadiusReal T ≤ numRadius T :=
  T.toReal_spectralRadius_le_numericalRadius

/-- Unitary invariance of `IsDualPair`: `(U ∘ F, U ∘ G)` is a dual pair iff `(F, G)` is. -/
theorem isDualPair_comp_unitary_iff {N : ℕ} (U : unitary (H →L[ℂ] H)) (F G : Fin N → H) :
    IsDualPair (fun i ↦ (U : H →L[ℂ] H) (F i)) (fun i ↦ (U : H →L[ℂ] H) (G i)) ↔
      IsDualPair F G := by
  let Ue := Unitary.linearIsometryEquiv U
  have hUe : ∀ x, (U : H →L[ℂ] H) x = Ue x := fun _ ↦ rfl
  simp_rw [hUe]
  have hframe : FiniteFrame.IsFrame ℂ (fun i ↦ Ue (F i)) ↔ FiniteFrame.IsFrame ℂ F := by
    simp only [FiniteFrame.isFrame_iff, FiniteFrame.hasBounds_iff]
    refine exists₂_congr fun A B ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
    · have hx := h (Ue x)
      simp only [Ue.inner_map_map, Ue.norm_map] at hx
      exact hx
    · have hy := h (Ue.symm y)
      have hsub : ∀ i, ⟪Ue (F i), y⟫_ℂ = ⟪F i, Ue.symm y⟫_ℂ := fun i ↦ by
        calc ⟪Ue (F i), y⟫_ℂ = ⟪Ue (F i), Ue (Ue.symm y)⟫_ℂ := by rw [Ue.apply_symm_apply]
          _ = ⟪F i, Ue.symm y⟫_ℂ := Ue.inner_map_map (F i) (Ue.symm y)
      simp only [Ue.symm.norm_map] at hy
      simp only [hsub]
      exact hy
  have hrec :
      (∀ f : H, ∑ i : Fin N, ⟪Ue (G i), f⟫_ℂ • Ue (F i) = f) ↔
        (∀ f : H, ∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f) := by
    refine ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
    · have hg := congrArg Ue.symm (h (Ue g))
      simp only [map_sum, map_smul, Ue.inner_map_map, Ue.symm_apply_apply] at hg
      exact hg
    · have hf := congrArg Ue (h (Ue.symm f))
      have hsub : ∀ i, ⟪Ue (G i), f⟫_ℂ = ⟪G i, Ue.symm f⟫_ℂ := fun i ↦ by
        calc ⟪Ue (G i), f⟫_ℂ = ⟪Ue (G i), Ue (Ue.symm f)⟫_ℂ := by rw [Ue.apply_symm_apply]
          _ = ⟪G i, Ue.symm f⟫_ℂ := Ue.inner_map_map (G i) (Ue.symm f)
      simp only [map_sum, map_smul, Ue.apply_symm_apply] at hf
      simp only [hsub]
      exact hf
  exact and_congr hframe hrec

/-- Under a unitary `U`, `erasureErrorOp (U ∘ F) (U ∘ G) Λ` is unitarily conjugate to
`erasureErrorOp F G Λ`. -/
theorem erasureErrorOp_comp_unitary {N : ℕ} (U : unitary (H →L[ℂ] H)) (F G : Fin N → H)
    (Λ : Finset (Fin N)) :
    erasureErrorOp (fun i ↦ (U : H →L[ℂ] H) (F i)) (fun i ↦ (U : H →L[ℂ] H) (G i)) Λ =
      (U : H →L[ℂ] H) ∘L erasureErrorOp F G Λ ∘L (U : H →L[ℂ] H).adjoint := by
  ext f
  simp only [erasureErrorOp_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- Unitary conjugation preserves `numRadius`. -/
theorem numRadius_unitary_conj (U : unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    numRadius ((U : H →L[ℂ] H) ∘L T ∘L (U : H →L[ℂ] H).adjoint) = numRadius T := by
  let Ue := Unitary.linearIsometryEquiv U
  have hconj : ((U : H →L[ℂ] H) ∘L T ∘L (U : H →L[ℂ] H).adjoint) =
      (Ue.symm.symm : H →L[ℂ] H) ∘L T ∘L (Ue.symm : H →L[ℂ] H) := by
    ext x
    have h1 : (U : H →L[ℂ] H).adjoint x = Ue.symm x := by
      refine Ue.injective ?_
      change (U : H →L[ℂ] H) ((U : H →L[ℂ] H).adjoint x) = Ue (Ue.symm x)
      rw [Ue.apply_symm_apply, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.star_eq_adjoint, Unitary.mul_star_self_of_mem U.2, one_apply_eq_self]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1]
    rfl
  rw [numRadius_def, numRadius_def, hconj]
  simpa using ContinuousLinearMap.numericalRadius_linearIsometryEquiv_conj Ue.symm T

/-- Inner-product pairing invariance under `(T, (T*)⁻¹)`:
`⟪T x, (T⁻¹)* y⟫_ℂ = ⟪x, y⟫_ℂ`. -/
@[simp]
theorem inner_continuousLinearEquiv_adjoint_symm (T : H ≃L[ℂ] H) (x y : H) :
    ⟪T x, ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪T.symm (T x), y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [T.symm_apply_apply]

/-- Symmetric inner-product pairing invariance under `((T*)⁻¹, T)`:
`⟪(T⁻¹)* y, T x⟫_ℂ = ⟪y, x⟫_ℂ`. -/
@[simp]
theorem inner_adjoint_symm_continuousLinearEquiv (T : H ≃L[ℂ] H) (y x : H) :
    ⟪ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) y, T x⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [← inner_conj_symm, inner_continuousLinearEquiv_adjoint_symm, inner_conj_symm]

/-- Exact spectral radius of a rank-one operator `InnerProductSpace.rankOne ℂ g f`. -/
@[simp]
theorem spectralRadiusReal_rankOne (g f : H) :
    spectralRadiusReal (InnerProductSpace.rankOne ℂ g f) = ‖⟪f, g⟫_ℂ‖ := by
  set T : H →L[ℂ] H := InnerProductSpace.rankOne ℂ g f
  set α : ℂ := ⟪f, g⟫_ℂ
  have hTsq : T * T = α • T := by
    ext x
    change T (T x) = α • T x
    simp only [T, InnerProductSpace.rankOne_apply, inner_smul_right, smul_smul]
    rw [mul_comm ⟪f, x⟫_ℂ α]
  have hspec_sub : ∀ μ ∈ spectrum ℂ T, μ = 0 ∨ μ = α := by
    intro μ hμ
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hμ0, hμα⟩ := hne
    have hsub0 : μ - α ≠ 0 := sub_ne_zero.mpr hμα
    have hcoeff : μ * (μ * (μ - α))⁻¹ - μ⁻¹ - (μ * (μ - α))⁻¹ * α = 0 := by
      field_simp [hμ0, hsub0]
      ring
    have hcoeff' : (μ * (μ - α))⁻¹ * μ - μ⁻¹ - (μ * (μ - α))⁻¹ * α = 0 := by
      field_simp [hμ0, hsub0]
      ring
    let S : H →L[ℂ] H := μ⁻¹ • (1 : H →L[ℂ] H) + (μ * (μ - α))⁻¹ • T
    have hleft : (algebraMap ℂ (H →L[ℂ] H) μ - T) * S = 1 := by
      calc
        (algebraMap ℂ (H →L[ℂ] H) μ - T) * S
            = (μ • (1 : H →L[ℂ] H) - T) * (μ⁻¹ • (1 : H →L[ℂ] H) + (μ * (μ - α))⁻¹ • T) := by
                rw [Algebra.algebraMap_eq_smul_one]
        _ = (μ * μ⁻¹) • (1 : H →L[ℂ] H) +
              (μ * (μ * (μ - α))⁻¹ - μ⁻¹ - (μ * (μ - α))⁻¹ * α) • T := by
              simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hTsq]
              module
        _ = 1 + (0 : ℂ) • T := by rw [mul_inv_cancel₀ hμ0, one_smul, hcoeff]
        _ = 1 := by simp
    have hright : S * (algebraMap ℂ (H →L[ℂ] H) μ - T) = 1 := by
      calc
        S * (algebraMap ℂ (H →L[ℂ] H) μ - T)
            = (μ⁻¹ • (1 : H →L[ℂ] H) + (μ * (μ - α))⁻¹ • T) * (μ • (1 : H →L[ℂ] H) - T) := by
                rw [Algebra.algebraMap_eq_smul_one]
        _ = (μ⁻¹ * μ) • (1 : H →L[ℂ] H) +
              ((μ * (μ - α))⁻¹ * μ - μ⁻¹ - (μ * (μ - α))⁻¹ * α) • T := by
              simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hTsq]
              module
        _ = 1 + (0 : ℂ) • T := by rw [inv_mul_cancel₀ hμ0, one_smul, hcoeff']
        _ = 1 := by simp
    exact hμ ⟨⟨algebraMap ℂ (H →L[ℂ] H) μ - T, S, hleft, hright⟩, rfl⟩
  have hle : spectralRadius ℂ T ≤ ENNReal.ofReal ‖α‖ := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    rcases hspec_sub μ hμ with rfl | rfl
    · simp
    · exact le_rfl
  by_cases hα0 : α = 0
  · have hzero : spectralRadius ℂ T = 0 := by
      refine le_antisymm ?_ bot_le
      simpa [hα0] using hle
    rw [spectralRadiusReal_def, hzero, ENNReal.toReal_zero, hα0, norm_zero]
  · have hg0 : g ≠ 0 := fun hg ↦ hα0 (by simp [α, hg])
    have hmem : α ∈ spectrum ℂ T := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      intro hu
      have hker : (α • (1 : H →L[ℂ] H) - T) g = 0 := by
        simp [T, α, InnerProductSpace.rankOne_apply]
      have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
      exact hg0 (hinj (hker.trans (map_zero _).symm))
    have hge : ENNReal.ofReal ‖α‖ ≤ spectralRadius ℂ T := by
      rw [spectralRadius_eq_of_unital]
      refine le_iSup₂_of_le α hmem ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have heq := le_antisymm hle hge
    rw [spectralRadiusReal_def, heq, ENNReal.toReal_ofReal (norm_nonneg α)]

/-- Exact spectral radius of a single-erasure operator `erasureErrorOp F G {i}`. -/
theorem spectralRadiusReal_erasureErrorOp_singleton {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    spectralRadiusReal (erasureErrorOp F G {i}) = ‖⟪F i, G i⟫_ℂ‖ := by
  simp

/-- Symmetric form `‖⟪G i, F i⟫_ℂ‖` of the single-erasure spectral radius. -/
theorem spectralRadiusReal_erasureErrorOp_singleton' {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    spectralRadiusReal (erasureErrorOp F G {i}) = ‖⟪G i, F i⟫_ℂ‖ := by
  rw [spectralRadiusReal_erasureErrorOp_singleton, norm_inner_symm]

end CompleteHilbert

section FiniteDimensionalNoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-! ### Trace, Frobenius Norm, and Casazza--Leon Existence -/

/-- Trace of `erasureErrorOp F G Λ` is `∑ i ∈ Λ, ⟪F i, G i⟫_ℂ`. -/
theorem trace_erasureErrorOp {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) :
    (erasureErrorOp F G Λ).toLinearMap.trace ℂ H = ∑ i ∈ Λ, ⟪F i, G i⟫_ℂ := by
  rw [erasureErrorOp_def, ContinuousLinearMap.toLinearMap_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ InnerProductSpace.trace_rankOne (G i) (F i)

/-- The Frobenius (Hilbert--Schmidt) norm of a continuous linear operator `T : H →L[ℂ] H`. -/
def frobeniusNorm (T : H →L[ℂ] H) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H T.toLinearMap

/-- Definitional equation for `frobeniusNorm`. -/
theorem frobeniusNorm_def (T : H →L[ℂ] H) :
    frobeniusNorm T = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H T.toLinearMap := rfl

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg (T : H →L[ℂ] H) : 0 ≤ frobeniusNorm T :=
  apply_nonneg (TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H) T.toLinearMap

/-- Complex double-sum formula for the squared Frobenius norm of `erasureErrorOp F G Λ`. -/
theorem frobeniusNorm_erasureErrorOp_sq_complex {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) :
    ((frobeniusNorm (erasureErrorOp F G Λ) ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Λ, ∑ k ∈ Λ, ⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ H
  have hsq : frobeniusNorm (erasureErrorOp F G Λ) ^ 2 =
      ∑ x, ‖erasureErrorOp F G Λ (b x)‖ ^ 2 := by
    rw [frobeniusNorm_def, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
    rfl
  have hsum_b : ∀ u v : H, ∑ x, ⟪u, b x⟫_ℂ * ⟪b x, v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦ by
    calc
      ∑ x, ⟪u, b x⟫_ℂ * ⟪b x, v⟫_ℂ
          = ⟪u, ∑ x, ⟪b x, v⟫_ℂ • b x⟫_ℂ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [inner_smul_right, mul_comm]
      _ = ⟪u, v⟫_ℂ := by rw [b.sum_repr' v]
  rw [hsq, Complex.ofReal_sum]
  calc
    ∑ x, ((‖erasureErrorOp F G Λ (b x)‖ ^ 2 : ℝ) : ℂ)
        = ∑ x, ⟪erasureErrorOp F G Λ (b x), erasureErrorOp F G Λ (b x)⟫_ℂ := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    _ = ∑ x, ∑ k ∈ Λ, ∑ j ∈ Λ, (⟪b x, F k⟫_ℂ * ⟪F j, b x⟫_ℂ) * ⟪G k, G j⟫_ℂ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [erasureErrorOp_apply]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, inner_conj_symm]
          ring
    _ = ∑ k ∈ Λ, ∑ j ∈ Λ, (∑ x, ⟪F j, b x⟫_ℂ * ⟪b x, F k⟫_ℂ) * ⟪G k, G j⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ k ∈ Λ, ∑ j ∈ Λ, ⟪F j, F k⟫_ℂ * ⟪G k, G j⟫_ℂ := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsum_b (F j) (F k)]
    _ = ∑ j ∈ Λ, ∑ k ∈ Λ, ⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Real-valued double-sum formula for `frobeniusNorm (erasureErrorOp F G Λ) ^ 2`. -/
theorem frobeniusNorm_erasureErrorOp_sq {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) :
    frobeniusNorm (erasureErrorOp F G Λ) ^ 2 =
      ∑ j ∈ Λ, ∑ k ∈ Λ, (⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ).re := by
  have h := congrArg Complex.re (frobeniusNorm_erasureErrorOp_sq_complex F G Λ)
  simpa only [Complex.ofReal_re, Complex.re_sum] using h

/-- Off-diagonal split for `frobeniusNorm (erasureErrorOp F G Λ) ^ 2`. -/
theorem frobeniusNorm_erasureErrorOp_sq_offDiag {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) :
    frobeniusNorm (erasureErrorOp F G Λ) ^ 2 =
      ∑ j ∈ Λ, ‖F j‖ ^ 2 * ‖G j‖ ^ 2 +
        ∑ p ∈ Λ.offDiag, (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re := by
  classical
  rw [frobeniusNorm_erasureErrorOp_sq]
  have hdiag : ∀ j ∈ Λ, (⟪G j, G j⟫_ℂ * ⟪F j, F j⟫_ℂ).re = ‖F j‖ ^ 2 * ‖G j‖ ^ 2 := fun j _ ↦ by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hsplit : ∑ j ∈ Λ, ∑ k ∈ Λ, (⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ).re =
      (∑ j ∈ Λ, (⟪G j, G j⟫_ℂ * ⟪F j, F j⟫_ℂ).re) +
        ∑ j ∈ Λ, ∑ k ∈ Λ.erase j, (⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ).re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      (Finset.add_sum_erase Λ (fun k ↦ (⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ).re) hj).symm
  have hoff : ∑ p ∈ Λ.offDiag, (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re =
      ∑ j ∈ Λ, ∑ k ∈ Λ.erase j, (⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ).re := by
    have hfilt : Λ.offDiag = (Λ ×ˢ Λ).filter (fun p ↦ p.1 ≠ p.2) := by
      ext p; simp [Finset.mem_offDiag, and_assoc]
    rw [hfilt, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow : Λ.erase j = Λ.filter (fun k ↦ j ≠ k) := by
      ext k; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [hrow, Finset.sum_filter]
  rw [hsplit, Finset.sum_congr rfl hdiag, hoff]

/-- Ordered-pair form (`j > k`) for `frobeniusNorm (erasureErrorOp F G Λ) ^ 2`. -/
theorem frobeniusNorm_erasureErrorOp_sq_pairs {N : ℕ} (F G : Fin N → H) (Λ : Finset (Fin N)) :
    frobeniusNorm (erasureErrorOp F G Λ) ^ 2 =
      ∑ j ∈ Λ, ‖F j‖ ^ 2 * ‖G j‖ ^ 2 +
        2 * ∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.2 < p.1),
          (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re := by
  rw [frobeniusNorm_erasureErrorOp_sq_offDiag]
  congr 1
  have hsymm : ∀ j k : Fin N,
      (⟪G k, G j⟫_ℂ * ⟪F j, F k⟫_ℂ).re = (⟪G j, G k⟫_ℂ * ⟪F k, F j⟫_ℂ).re := fun j k ↦ by
    rw [← Complex.conj_re, map_mul, inner_conj_symm, inner_conj_symm]
  let S₁ := (Λ ×ˢ Λ).filter (fun p ↦ p.2 < p.1)
  let S₂ := (Λ ×ˢ Λ).filter (fun p ↦ p.1 < p.2)
  have hpart : Λ.offDiag = S₁ ∪ S₂ := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product, S₁, S₂]
    constructor
    · rintro ⟨hp1, hp2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨hp1, hp2⟩, hlt⟩
      · exact Or.inl ⟨⟨hp1, hp2⟩, hgt⟩
    · rintro (⟨⟨hp1, hp2⟩, hgt⟩ | ⟨⟨hp1, hp2⟩, hlt⟩)
      · exact ⟨hp1, hp2, hgt.ne'⟩
      · exact ⟨hp1, hp2, hlt.ne⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, S₁, S₂] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  have hswap : ∑ p ∈ S₂, (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re =
      ∑ p ∈ S₁, (⟪G p.2, G p.1⟫_ℂ * ⟪F p.1, F p.2⟫_ℂ).re := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, S₁, S₂] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, S₁, S₂] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    · intro p _
      exact hsymm p.1 p.2
  rw [hpart, Finset.sum_union hdisj, hswap, two_mul]

/-- Exact Frobenius norm of a single-erasure operator `erasureErrorOp F G {i}`. -/
theorem frobeniusNorm_erasureErrorOp_singleton {N : ℕ} (F G : Fin N → H) (i : Fin N) :
    frobeniusNorm (erasureErrorOp F G {i}) = ‖F i‖ * ‖G i‖ := by
  have hsq := frobeniusNorm_erasureErrorOp_sq_offDiag F G ({i} : Finset (Fin N))
  simp only [Finset.sum_singleton, Finset.offDiag_singleton, Finset.sum_empty, add_zero] at hsq
  have hsq' : frobeniusNorm (erasureErrorOp F G {i}) ^ 2 = (‖F i‖ * ‖G i‖) ^ 2 := by
    rw [hsq, mul_pow]
  exact (sq_eq_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq'

/-- **Casazza--Leon equal-norm Parseval frame existence**: whenever `finrank ℂ H ≤ N`, there exists
an equal-norm Parseval frame `F : Fin N → H` (with each vector having squared norm
`(finrank ℂ H : ℝ) / N` when `0 < N`). -/
theorem exists_equalNormParsevalFrame {N : ℕ} (hle : finrank ℂ H ≤ N) :
    ∃ F : Fin N → H, FiniteFrame.IsEqualNormParseval ℂ F := by
  classical
  rcases Nat.eq_zero_or_pos (finrank ℂ H) with hd0 | hdpos
  · have hsub : Subsingleton H := Module.finrank_zero_iff.mp hd0
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · intro x
      rw [Subsingleton.elim x 0]
      simp
    · intro i j
      rfl
  · have hNpos : 0 < N := lt_of_lt_of_le hdpos hle
    have : NeZero N := ⟨hNpos.ne'⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
    let U := Matrix.cyclicFourierMatrix N ζ
    have hU : Matrix.IsAbelianFourierMatrix U :=
      Matrix.isAbelianFourierMatrix_cyclicFourierMatrix hζ
    have hcard_le : finrank ℂ H ≤ (Finset.univ : Finset (ZMod N)).card := by
      simpa [ZMod.card] using hle
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq hcard_le
    let Φ := Matrix.fourierSubmatrix U X
    have htight_mat : Matrix.IsTightFrameMatrix Φ (Fintype.card (ZMod N)) :=
      hU.isTightFrameMatrix_fourierSubmatrix X
    have htight_hilb : InnerProductSpace.IsTightFrame ℂ (Matrix.frameCol Φ)
        (Fintype.card (ZMod N)) :=
      Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix.mpr htight_mat
    have htight : FiniteFrame.IsTight ℂ (N : ℝ) (Matrix.frameCol Φ) := by
      rw [FiniteFrame.isTight_iff_isTightFrame]
      convert htight_hilb using 1
      simp [ZMod.card]
    let v : ZMod N → EuclideanSpace ℂ X :=
      fun j ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • Matrix.frameCol Φ j
    have hv_ep : FiniteFrame.IsEqualNormParseval ℂ v := by
      refine ⟨fun x ↦ ?_, ?_⟩
      · have hsq : ∀ j : ZMod N,
            ‖⟪v j, x⟫_ℂ‖ ^ 2 = (N : ℝ)⁻¹ * ‖⟪Matrix.frameCol Φ j, x⟫_ℂ‖ ^ 2 := fun j ↦ by
          have hsc : ‖(((Real.sqrt N)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (N : ℝ)⁻¹ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          simp only [v, inner_smul_left, Complex.conj_ofReal, norm_mul, mul_pow, hsc]
        simp_rw [hsq, ← Finset.mul_sum, htight.sum_norm_inner_sq x]
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNpos.ne'), one_mul]
      · rw [FiniteFrame.isEqualNorm_iff_norm_sq]
        have hnorm : ∀ j : ZMod N, ‖v j‖ ^ 2 = (X.card : ℝ) / (N : ℝ) := fun j ↦ by
          have hsc : ‖(((Real.sqrt N)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (N : ℝ)⁻¹ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have hcol : ‖Matrix.frameCol Φ j‖ ^ 2 = (X.card : ℝ) := by
            simpa [Φ] using hU.norm_frameCol_sq_fourierSubmatrix X j
          simp only [v, norm_smul, mul_pow, hsc, hcol]
          ring
        intro i j
        rw [hnorm i, hnorm j]
    let e_X : X ≃ Fin (finrank ℂ H) := Fintype.equivFinOfCardEq (by simp [hX])
    let b' : OrthonormalBasis X ℂ H := (stdOrthonormalBasis ℂ H).reindex e_X.symm
    let L : EuclideanSpace ℂ X ≃ₗᵢ[ℂ] H := b'.repr.symm
    let e_idx : Fin N ≃ ZMod N := (Fintype.equivFinOfCardEq (ZMod.card N)).symm
    refine ⟨fun k ↦ L (v (e_idx k)), ?_⟩
    change FiniteFrame.IsEqualNormParseval ℂ ((fun j ↦ L (v j)) ∘ e_idx)
    rw [FiniteFrame.isEqualNormParseval_comp_equiv_iff e_idx (fun j ↦ L (v j)),
      FiniteFrame.isEqualNormParseval_comp_linearIsometryEquiv_iff L v]
    exact hv_ep

end FiniteDimensionalNoComplete

section FiniteDimensionalComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteBasicOne : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-! ### Finite-Dimensional Dual Pair Theory, Trace Identities, and 2-Erasure Bridge -/

/-- Symmetry of dual pairs: if `(F, G)` is a dual pair, then `(G, F)` is also a dual pair. -/
theorem dualPair_symm {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) : IsDualPair G F := by
  have hrec : ∀ g : H, ∑ i : Fin N, ⟪F i, g⟫_ℂ • G i = g := reconstruction_swap h.2
  have hspan : Submodule.span ℂ (Set.range G) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [← hrec g]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨FiniteFrame.isFrame_iff_span_range_eq_top.mpr hspan, hrec⟩

/-- Symmetry equivalence for dual pairs: `IsDualPair F G ↔ IsDualPair G F`. -/
theorem isDualPair_comm {N : ℕ} (F G : Fin N → H) : IsDualPair F G ↔ IsDualPair G F :=
  ⟨dualPair_symm, dualPair_symm⟩

/-- Dot-notation symmetry for `IsDualPair`. -/
theorem IsDualPair.symm {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) : IsDualPair G F :=
  dualPair_symm h

/-- The right family `G` of a dual pair `(F, G)` is also a finite frame for `H`. -/
theorem isFrame_right_of_isDualPair {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    FiniteFrame.IsFrame ℂ G :=
  h.symm.isFrame_left

/-- Adjoint reconstruction formula `∑ i, ⟪F i, f⟫_ℂ • G i = f` for a dual pair `(F, G)`. -/
theorem IsDualPair.sum_left_smul_right {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) (f : H) :
    ∑ i : Fin N, ⟪F i, f⟫_ℂ • G i = f :=
  h.symm.2 f

/-- The difference `G - canonicalDual ℂ F` between any dual frame `G` and the canonical dual has
vanishing mixed analysis/synthesis sums with `F`. -/
theorem sum_null_of_isDualPair {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) (f : H) :
    (∑ i : Fin N, ⟪F i, f⟫_ℂ • (G i - FiniteFrame.canonicalDual ℂ F i) = 0) ∧
      (∑ i : Fin N, ⟪G i - FiniteFrame.canonicalDual ℂ F i, f⟫_ℂ • F i = 0) := by
  have h1 : ∑ i : Fin N, ⟪F i, f⟫_ℂ • (G i - FiniteFrame.canonicalDual ℂ F i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, h.sum_left_smul_right f,
      h.isFrame_left.sum_inner_smul_canonicalDual f, sub_self]
  have h2 : ∑ i : Fin N, ⟪G i - FiniteFrame.canonicalDual ℂ F i, f⟫_ℂ • F i = 0 := by
    simp only [inner_sub_left, sub_smul, Finset.sum_sub_distrib, h.sum_right_smul_left f,
      h.isFrame_left.sum_canonicalDual_inner_smul f, sub_self]
  exact ⟨h1, h2⟩

/-- Every dual frame `G` of `F` decomposes as `G = canonicalDual ℂ F + U` where `U` satisfies the
biorthogonality null conditions with `F`. -/
theorem isDualPair_eq_canonicalDual_add_null {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    ∃ U : Fin N → H, (∀ i, G i = FiniteFrame.canonicalDual ℂ F i + U i) ∧
      (∀ f : H, (∑ i : Fin N, ⟪F i, f⟫_ℂ • U i = 0) ∧
        (∑ i : Fin N, ⟪U i, f⟫_ℂ • F i = 0)) :=
  ⟨fun i ↦ G i - FiniteFrame.canonicalDual ℂ F i,
    fun _ ↦ (add_sub_cancel _ _).symm,
    fun f ↦ sum_null_of_isDualPair h f⟩

/-- Characterization of dual frames of an `A`-tight frame `F` via the canonical dual
`(A : ℂ)⁻¹ • F`. -/
theorem isDualPair_tight_iff {N : ℕ} {A : ℝ} {F : Fin N → H}
    (hF : FiniteFrame.IsTight ℂ A F) (G : Fin N → H) :
    IsDualPair F G ↔
      ∀ f : H, ∑ i : Fin N, ⟪G i - ((A : ℂ)⁻¹) • F i, f⟫_ℂ • F i = 0 := by
  refine ⟨fun hG f ↦ ?_, fun hU ↦ ?_⟩
  · have hnull := (sum_null_of_isDualPair hG f).2
    have hcd : FiniteFrame.canonicalDual ℂ F = fun i ↦ ((A : ℂ)⁻¹) • F i :=
      funext fun i ↦ canonicalDual_eq_inv_smul_of_isTight hF i
    rwa [hcd] at hnull
  · refine ⟨hF.isFrame, fun f ↦ ?_⟩
    have hcd := (isDualPair_inv_smul_self_of_isTight hF).2 f
    have hadd := hU f
    simp only [inner_sub_left, sub_smul, Finset.sum_sub_distrib, hcd] at hadd
    exact sub_eq_zero.mp hadd

/-- **Dual-pair trace identity**: for any dual pair `(F, G)`,
`∑ i, ⟪F i, G i⟫_ℂ = finrank ℂ H`. -/
theorem trace_dualPair_inner_eq_finrank {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    ∑ i : Fin N, ⟪F i, G i⟫_ℂ = (finrank ℂ H : ℂ) := by
  have hop : (∑ i : Fin N, InnerProductSpace.rankOne ℂ (G i) (F i)).toLinearMap =
      LinearMap.id := by
    ext f
    change (∑ i : Fin N, InnerProductSpace.rankOne ℂ (G i) (F i)) f = f
    rw [sum_apply]
    simp only [InnerProductSpace.rankOne_apply]
    exact h.sum_left_smul_right f
  have htr := congrArg (LinearMap.trace ℂ H) hop
  have htr_id : LinearMap.trace ℂ H LinearMap.id = (finrank ℂ H : ℂ) := by
    let b := stdOrthonormalBasis ℂ H
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp [b.orthonormal.norm_eq_one]
  rw [htr_id, ContinuousLinearMap.toLinearMap_sum, map_sum] at htr
  simpa [InnerProductSpace.trace_rankOne] using htr

/-- Symmetric trace identity: for any dual pair `(F, G)`, `∑ i, ⟪G i, F i⟫_ℂ = finrank ℂ H`. -/
theorem trace_dualPair_inner_symm_eq_finrank {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    ∑ i : Fin N, ⟪G i, F i⟫_ℂ = (finrank ℂ H : ℂ) :=
  trace_dualPair_inner_eq_finrank h.symm

/-- Dimension bound for dual pairs: any dual pair `(F, G)` of length `N` in `H` satisfies
`finrank ℂ H ≤ N`. -/
theorem finrank_le_card_of_isDualPair {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    finrank ℂ H ≤ N := by
  have hspan : Submodule.span ℂ (Set.range F) = ⊤ :=
    FiniteFrame.isFrame_iff_span_range_eq_top.mp h.isFrame_left
  calc
    finrank ℂ H = finrank ℂ (⊤ : Submodule ℂ H) := (finrank_top ℂ H).symm
    _ = finrank ℂ (Submodule.span ℂ (Set.range F)) := by rw [hspan]
    _ ≤ Fintype.card (Fin N) := finrank_range_le_card F
    _ = N := Fintype.card_fin N

/-- Double-sum trace law: `∑ i, ∑ j, ⟪G j, G i⟫_ℂ * ⟪F i, F j⟫_ℂ = finrank ℂ H`. -/
theorem sum_inner_dualPair_double_eq_finrank {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    ∑ i : Fin N, ∑ j : Fin N, ⟪G j, G i⟫_ℂ * ⟪F i, F j⟫_ℂ = (finrank ℂ H : ℂ) := by
  have hrow (i : Fin N) :
      ∑ j : Fin N, ⟪G j, G i⟫_ℂ * ⟪F i, F j⟫_ℂ = ⟪F i, G i⟫_ℂ := by
    calc
      ∑ j : Fin N, ⟪G j, G i⟫_ℂ * ⟪F i, F j⟫_ℂ
          = ⟪F i, ∑ j : Fin N, ⟪G j, G i⟫_ℂ • F j⟫_ℂ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_smul_right]
      _ = ⟪F i, G i⟫_ℂ := by rw [h.sum_right_smul_left (G i)]
  simp_rw [hrow]
  exact trace_dualPair_inner_eq_finrank h

/-- Cross double-sum trace law:
`∑ i, ∑ j, ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = finrank ℂ H`. -/
theorem sum_cross_dualPair_double_eq_finrank {N : ℕ} {F G : Fin N → H} (h : IsDualPair F G) :
    ∑ i : Fin N, ∑ j : Fin N, ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = (finrank ℂ H : ℂ) := by
  have hrow (i : Fin N) :
      ∑ j : Fin N, ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ = ⟪G i, F i⟫_ℂ := by
    calc
      ∑ j : Fin N, ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ
          = ⟪G i, ∑ j : Fin N, ⟪G j, F i⟫_ℂ • F j⟫_ℂ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_smul_right]
      _ = ⟪G i, F i⟫_ℂ := by rw [h.sum_right_smul_left (F i)]
  simp_rw [hrow]
  exact trace_dualPair_inner_symm_eq_finrank h

/-- Symmetry of `1`-uniformity: `IsOneUniform F G ↔ IsOneUniform G F`. -/
theorem isOneUniform_comm {N : ℕ} (F G : Fin N → H) :
    IsOneUniform F G ↔ IsOneUniform G F := by
  simp only [isOneUniform_iff, isDualPair_comm F G]
  refine and_congr_right fun _ ↦ ⟨fun ⟨c, hc⟩ ↦ ⟨conj c, fun i ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨conj c, fun i ↦ ?_⟩⟩
  · rw [← inner_conj_symm, hc i]
  · rw [← inner_conj_symm, hc i]

/-- For `0 < N`, any `1`-uniform dual pair has diagonal inner product
`⟪G i, F i⟫_ℂ = ((finrank ℂ H : ℝ) / N : ℝ)`. -/
theorem IsOneUniform.inner_eq_div {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : IsOneUniform F G) (i : Fin N) :
    ⟪G i, F i⟫_ℂ = (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := h.2
  have htr := trace_dualPair_inner_symm_eq_finrank h.isDualPair
  simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc_eq : c = (finrank ℂ H : ℂ) / (N : ℂ) :=
    eq_div_of_mul_eq hN_ne (by simpa [mul_comm] using htr)
  rw [hc i, hc_eq]
  push_cast
  rfl

/-- For `0 < N`, any `1`-uniform dual pair also has `⟪F i, G i⟫_ℂ = ((finrank ℂ H : ℝ) / N : ℝ)`.
-/
theorem IsOneUniform.inner_symm_eq_div {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : IsOneUniform F G) (i : Fin N) :
    ⟪F i, G i⟫_ℂ = (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
  rw [← inner_conj_symm, h.inner_eq_div hN i, Complex.conj_ofReal]

/-- Characterization of `1`-uniformity for `0 < N` via the explicit constant
`(finrank ℂ H : ℝ) / N`. -/
theorem isOneUniform_iff_eq_div {N : ℕ} (hN : 0 < N) {F G : Fin N → H} :
    IsOneUniform F G ↔
      IsDualPair F G ∧
        ∀ i : Fin N, ⟪G i, F i⟫_ℂ = (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) :=
  ⟨fun h ↦ ⟨h.isDualPair, fun i ↦ h.inner_eq_div hN i⟩,
    fun ⟨hd, hconst⟩ ↦ ⟨hd, _, hconst⟩⟩

/-- Symmetry of `2`-uniformity: `IsTwoUniform F G ↔ IsTwoUniform G F`. -/
theorem isTwoUniform_comm {N : ℕ} (F G : Fin N → H) :
    IsTwoUniform F G ↔ IsTwoUniform G F := by
  rw [isTwoUniform_iff, isTwoUniform_iff, isOneUniform_comm F G]
  refine and_congr_right fun _ ↦ ⟨fun ⟨c, hc⟩ ↦ ⟨conj c, fun i j hij ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨conj c, fun i j hij ↦ ?_⟩⟩
  · rw [← inner_conj_symm (F j) (G i), ← inner_conj_symm (F i) (G j), mul_comm, ← map_mul,
      hc i j hij]
  · rw [← inner_conj_symm (G j) (F i), ← inner_conj_symm (G i) (F j), mul_comm, ← map_mul,
      hc i j hij]

/-- Off-diagonal cross-product identity for `2`-uniform dual pairs when `1 < N`. -/
theorem IsTwoUniform.cross_inner_eq {N : ℕ} (hN : 1 < N) {F G : Fin N → H}
    (h : IsTwoUniform F G) {i j : Fin N} (hij : i ≠ j) :
    ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ =
      ((((finrank ℂ H : ℝ) * ((N : ℝ) - (finrank ℂ H : ℝ))) /
        ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) : ℝ) : ℂ) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  obtain ⟨c, hc⟩ := h.2
  have hsum := sum_cross_dualPair_double_eq_finrank h.isOneUniform.isDualPair
  have hsplit (k : Fin N) :
      ∑ l : Fin N, ⟪G l, F k⟫_ℂ * ⟪G k, F l⟫_ℂ =
        (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ 2 + ((N : ℂ) - 1) * c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      h.isOneUniform.inner_eq_div hN0 k, ← sq]
    have hoff : ∑ l ∈ Finset.univ.erase k, ⟪G l, F k⟫_ℂ * ⟪G k, F l⟫_ℂ =
        ((N : ℂ) - 1) * c := by
      have hcongr : ∑ l ∈ Finset.univ.erase k, ⟪G l, F k⟫_ℂ * ⟪G k, F l⟫_ℂ =
          ∑ _l ∈ Finset.univ.erase k, c :=
        Finset.sum_congr rfl fun l hl ↦ hc k l (Finset.ne_of_mem_erase hl).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN0, Nat.cast_one]
    rw [hoff]
  simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hN1_ne : (N : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne')
  have hdenom : (N : ℂ) ^ 2 * ((N : ℂ) - 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hN_ne) hN1_ne
  rw [hc i j hij]
  push_cast at hsum ⊢
  field_simp [hN_ne] at hsum
  apply eq_div_of_mul_eq hdenom
  linear_combination hsum

/-- Characterization of `2`-uniformity for `1 < N` with the exact off-diagonal constant. -/
theorem isTwoUniform_iff_eq_const {N : ℕ} (hN : 1 < N) {F G : Fin N → H} :
    IsTwoUniform F G ↔
      IsOneUniform F G ∧
        ∀ i j : Fin N, i ≠ j →
          ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ =
            ((((finrank ℂ H : ℝ) * ((N : ℝ) - (finrank ℂ H : ℝ))) /
              ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) : ℝ) : ℂ) :=
  ⟨fun h ↦ ⟨h.isOneUniform, fun _ _ hij ↦ h.cross_inner_eq hN hij⟩,
    fun ⟨h1, hconst⟩ ↦ ⟨h1, _, hconst⟩⟩

/-- Unitary conjugation preserves `frobeniusNorm`. -/
theorem frobeniusNorm_unitary_conj (U : unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    frobeniusNorm ((U : H →L[ℂ] H) ∘L T ∘L (U : H →L[ℂ] H).adjoint) = frobeniusNorm T := by
  let Ue := Unitary.linearIsometryEquiv U
  let b := stdOrthonormalBasis ℂ H
  let bu := b.map Ue
  have hsq : frobeniusNorm ((U : H →L[ℂ] H) ∘L T ∘L (U : H →L[ℂ] H).adjoint) ^ 2 =
      frobeniusNorm T ^ 2 := by
    rw [frobeniusNorm_def, frobeniusNorm_def,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply bu,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖Ue (T ((U : H →L[ℂ] H).adjoint (Ue (b i))))‖ ^ 2 = ‖T (b i)‖ ^ 2
    rw [Ue.norm_map]
    have hinv : (U : H →L[ℂ] H).adjoint (Ue (b i)) = b i := by
      change (U : H →L[ℂ] H).adjoint ((U : H →L[ℂ] H) (b i)) = b i
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.star_eq_adjoint, Unitary.star_mul_self_of_mem U.2, one_apply_eq_self]
    rw [hinv]
  exact (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp hsq

/-- Invertible invariance of `IsDualPair`: `(T ∘ F, (T⁻¹)* ∘ G)` is a dual pair iff `(F, G)` is. -/
theorem isDualPair_comp_continuousLinearEquiv_iff {N : ℕ} (T : H ≃L[ℂ] H) (F G : Fin N → H) :
    IsDualPair (fun i ↦ T (F i))
        (fun i ↦ ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (G i)) ↔
      IsDualPair F G := by
  let T_adj_inv := ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H)
  have hframe : FiniteFrame.IsFrame ℂ (fun i ↦ T (F i)) ↔ FiniteFrame.IsFrame ℂ F := by
    rw [FiniteFrame.isFrame_iff_span_range_eq_top, FiniteFrame.isFrame_iff_span_range_eq_top]
    have hrange : Set.range (fun i ↦ T (F i)) = (T : H →ₗ[ℂ] H) '' Set.range F := by
      ext y; simp [Set.mem_range]
    rw [hrange, ← Submodule.map_span]
    refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ ?_⟩
    · have hmem : (T : H →ₗ[ℂ] H) x ∈ Submodule.map (T : H →ₗ[ℂ] H)
          (Submodule.span ℂ (Set.range F)) := by
        rw [h]; trivial
      rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyT⟩
      exact T.injective hyT ▸ hy
    · rw [h, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr T.surjective
  have hrec : (∀ f : H, ∑ i : Fin N, ⟪T_adj_inv (G i), f⟫_ℂ • T (F i) = f) ↔
      (∀ f : H, ∑ i : Fin N, ⟪G i, f⟫_ℂ • F i = f) := by
    have hinner : ∀ (i : Fin N) (f : H), ⟪T_adj_inv (G i), f⟫_ℂ = ⟪G i, T.symm f⟫_ℂ :=
      fun i f ↦ ContinuousLinearMap.adjoint_inner_left (T.symm : H →L[ℂ] H) f (G i)
    refine ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
    · have hg := congrArg T.symm (h (T g))
      simp_rw [hinner, T.symm_apply_apply, map_sum, map_smul, T.symm_apply_apply] at hg
      exact hg
    · have hf := congrArg T (h (T.symm f))
      simp only [map_sum, map_smul, T.apply_symm_apply] at hf
      simpa only [hinner] using hf
  exact and_congr hframe hrec

end FiniteDimensionalComplete

section TwoErasureSpectralBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma spectrum_clm_eq_spectrum_toLinearMap (T : H →L[ℂ] H) :
    spectrum ℂ T = spectrum ℂ T.toLinearMap := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_iff_not]
  have hid : ((μ • (1 : H →L[ℂ] H) - T).toLinearMap) = μ • LinearMap.id - T.toLinearMap := by
    ext x; simp
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨⟨u.val.toLinearMap, u.inv.toLinearMap, ?_, ?_⟩, ?_⟩
    · ext x
      change (u.val * u.inv) x = (1 : H →L[ℂ] H) x
      rw [u.val_inv]
    · ext x
      change (u.inv * u.val) x = (1 : H →L[ℂ] H) x
      rw [u.inv_val]
    · change u.val.toLinearMap = μ • LinearMap.id - T.toLinearMap
      rw [← hid]
      exact congrArg ContinuousLinearMap.toLinearMap hu
  · refine ⟨⟨u.val.toContinuousLinearMap, u.inv.toContinuousLinearMap, ?_, ?_⟩, ?_⟩
    · ext x
      change (u.val * u.inv) x = (1 : H →ₗ[ℂ] H) x
      rw [u.val_inv]
    · ext x
      change (u.inv * u.val) x = (1 : H →ₗ[ℂ] H) x
      rw [u.inv_val]
    · ext x
      simpa [sub_apply, smul_apply, one_apply_eq_self] using LinearMap.congr_fun hu x

private lemma maxEigenModulus_eq_filter_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Matrix.maxEigenModulus M =
      NNReal.toReal (((M.charpoly.roots.filter (· ≠ 0)).toFinset).sup (fun z : ℂ ↦ ‖z‖₊)) := by
  rw [Matrix.maxEigenModulus_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0; simp
    · exact Finset.le_sup (f := fun w : ℂ ↦ ‖w‖₊)
        (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp hz, hz0⟩))
  · refine Finset.sup_le fun z hz ↦ ?_
    exact Finset.le_sup (f := fun w : ℂ ↦ ‖w‖₊)
      (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).1)

/-- For distinct indices `i ≠ j`, `spectralRadiusReal (erasureErrorOp F G {i, j})` equals
`Matrix.maxEigenModulus (erasurePairMatrix F G i j)`. -/
theorem spectralRadiusReal_erasureErrorOp_pair_eq_maxEigenModulus {N : ℕ} (F G : Fin N → H)
    {i j : Fin N} (hij : i ≠ j) :
    spectralRadiusReal (erasureErrorOp F G {i, j}) =
      Matrix.maxEigenModulus (erasurePairMatrix F G i j) := by
  classical
  set E := erasureErrorOp F G {i, j}
  let n := finrank ℂ H
  let b := stdOrthonormalBasis ℂ H
  let f₂ : Fin 2 → H := ![F i, F j]
  let g₂ : Fin 2 → H := ![G i, G j]
  let B : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun r k ↦ ⟪b r, g₂ k⟫_ℂ
  let A : Matrix (Fin 2) (Fin n) ℂ := Matrix.of fun k s ↦ ⟪f₂ k, b s⟫_ℂ
  let M_E : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b.toBasis b.toBasis E.toLinearMap
  have hBA : B * A = M_E := by
    ext r s
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [B, A, Matrix.of_apply, f₂, g₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      M_E, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    change ⟪b r, G i⟫_ℂ * ⟪F i, b s⟫_ℂ + ⟪b r, G j⟫_ℂ * ⟪F j, b s⟫_ℂ = ⟪b r, E (b s)⟫_ℂ
    rw [show E = erasureErrorOp F G {i, j} from rfl, erasureErrorOp_apply, Finset.sum_pair hij,
      inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hsum_b : ∀ u v : H, ∑ s : Fin n, ⟪u, b s⟫_ℂ * ⟪b s, v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦ by
    calc
      ∑ s : Fin n, ⟪u, b s⟫_ℂ * ⟪b s, v⟫_ℂ
          = ⟪u, ∑ s : Fin n, ⟪b s, v⟫_ℂ • b s⟫_ℂ := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [inner_smul_right, mul_comm]
      _ = ⟪u, v⟫_ℂ := by rw [b.sum_repr' v]
  have hAB : A * B = erasurePairMatrix F G i j := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [A, B, Matrix.of_apply, hsum_b]
    fin_cases k <;> fin_cases l <;>
      simp [f₂, g₂, erasurePairMatrix_def]
  have hspec : spectrum ℂ E = spectrum ℂ M_E := by
    rw [spectrum_clm_eq_spectrum_toLinearMap]
    exact (AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv b.toBasis) E.toLinearMap).symm
  have hrad_eq : spectralRadius ℂ E = ENNReal.ofReal (Matrix.maxEigenModulus M_E) := by
    let _ := Matrix.instL2OpNormedRing (n := Fin n) (𝕜 := ℂ)
    let _ := Matrix.instL2OpNormedAlgebra (n := Fin n) (𝕜 := ℂ)
    calc
      spectralRadius ℂ E = ⨆ z ∈ spectrum ℂ E, (‖z‖₊ : ℝ≥0∞) := spectralRadius_eq_of_unital E
      _ = ⨆ z ∈ spectrum ℂ M_E, (‖z‖₊ : ℝ≥0∞) := by simp_rw [hspec]
      _ = spectralRadius ℂ M_E := (spectralRadius_eq_of_unital M_E).symm
      _ = ENNReal.ofReal (Matrix.maxEigenModulus M_E) :=
          Matrix.spectralRadius_eq_ofReal_maxEigenModulus M_E
  rw [spectralRadiusReal_def, hrad_eq, ENNReal.toReal_ofReal (Matrix.maxEigenModulus_nonneg _),
    ← hBA, maxEigenModulus_eq_filter_ne_zero (B * A),
    Matrix.charpoly_roots_filter_ne_zero_mul_eq B A, hAB, ← maxEigenModulus_eq_filter_ne_zero]

/-- For distinct `i ≠ j`, if `(erasurePairMatrix F G i j).charpoly = (X - C μ₁) * (X - C μ₂)`, then
`spectralRadiusReal (erasureErrorOp F G {i, j}) = max ‖μ₁‖ ‖μ₂‖`. -/
theorem spectralRadiusReal_erasureErrorOp_pair_of_charpoly_eq {N : ℕ} (F G : Fin N → H)
    {i j : Fin N} (hij : i ≠ j) {μ₁ μ₂ : ℂ}
    (hcp : (erasurePairMatrix F G i j).charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    spectralRadiusReal (erasureErrorOp F G {i, j}) = max ‖μ₁‖ ‖μ₂‖ := by
  rw [spectralRadiusReal_erasureErrorOp_pair_eq_maxEigenModulus F G hij, Matrix.maxEigenModulus_def]
  have hroots : (erasurePairMatrix F G i j).charpoly.roots = {μ₁, μ₂} := by
    rw [hcp]
    have hprod : (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) =
        (({μ₁, μ₂} : Multiset ℂ).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      simp
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hroots]
  have hfin : ({μ₁, μ₂} : Multiset ℂ).toFinset = {μ₁, μ₂} := by ext z; simp
  rw [hfin, Finset.sup_insert, Finset.sup_singleton]
  simp [NNReal.coe_max]

/-- General `2`-erasure spectral radius formula in terms of any two roots `μ₁, μ₂` satisfying
Vieta's trace and determinant equations for `erasurePairMatrix F G i j`. -/
theorem spectralRadiusReal_erasureErrorOp_pair {N : ℕ} (F G : Fin N → H)
    {i j : Fin N} (hij : i ≠ j) {μ₁ μ₂ : ℂ}
    (htr : μ₁ + μ₂ = ⟪F i, G i⟫_ℂ + ⟪F j, G j⟫_ℂ)
    (hdet : μ₁ * μ₂ = ⟪F i, G i⟫_ℂ * ⟪F j, G j⟫_ℂ - ⟪F i, G j⟫_ℂ * ⟪F j, G i⟫_ℂ) :
    spectralRadiusReal (erasureErrorOp F G {i, j}) = max ‖μ₁‖ ‖μ₂‖ := by
  refine spectralRadiusReal_erasureErrorOp_pair_of_charpoly_eq F G hij ?_
  rw [Matrix.charpoly_fin_two]
  have hMtr : (erasurePairMatrix F G i j).trace = μ₁ + μ₂ := by
    rw [htr, Matrix.trace_fin_two]
    simp [erasurePairMatrix_def]
  have hMdet : (erasurePairMatrix F G i j).det = μ₁ * μ₂ := by
    rw [hdet, Matrix.det_fin_two]
    simp [erasurePairMatrix_def]
  rw [hMtr, hMdet]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Two-erasure spectral radius formula when the diagonal overlaps are equal (`⟪G i, F i⟫_ℂ = c`
and `⟪G j, F j⟫_ℂ = c`). -/
theorem spectralRadiusReal_erasureErrorOp_pair_of_diag_eq {N : ℕ} (F G : Fin N → H)
    {i j : Fin N} (hij : i ≠ j) {c w : ℂ} (hi : ⟪G i, F i⟫_ℂ = c) (hj : ⟪G j, F j⟫_ℂ = c)
    (hw : w ^ 2 = ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ) :
    spectralRadiusReal (erasureErrorOp F G {i, j}) = max ‖c + w‖ ‖c - w‖ := by
  have hi' : ⟪F i, G i⟫_ℂ = conj c := by rw [← inner_conj_symm, hi]
  have hj' : ⟪F j, G j⟫_ℂ = conj c := by rw [← inner_conj_symm, hj]
  have hw' : (conj w) ^ 2 = ⟪F i, G j⟫_ℂ * ⟪F j, G i⟫_ℂ := by
    rw [← map_pow, hw, map_mul, inner_conj_symm, inner_conj_symm]
  have hrad := spectralRadiusReal_erasureErrorOp_pair F G hij
    (μ₁ := conj c + conj w) (μ₂ := conj c - conj w)
    (by rw [hi', hj']; ring)
    (by
      rw [hi', hj', ← hw']
      ring)
  rw [hrad, ← map_add, Complex.norm_conj, ← map_sub, Complex.norm_conj]

/-- When the equal diagonal `r : ℝ` satisfies `0 ≤ r` and `0 ≤ w.re`, the maximum of
`‖(r : ℂ) + w‖` and `‖(r : ℂ) - w‖` simplifies to `‖(r : ℂ) + w‖`. -/
theorem spectralRadiusReal_erasureErrorOp_pair_of_diag_eq_real {N : ℕ} (F G : Fin N → H)
    {i j : Fin N} (hij : i ≠ j) {r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hi : ⟪G i, F i⟫_ℂ = (r : ℂ)) (hj : ⟪G j, F j⟫_ℂ = (r : ℂ))
    (hw : w ^ 2 = ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ) (hw_re : 0 ≤ w.re) :
    spectralRadiusReal (erasureErrorOp F G {i, j}) = ‖(r : ℂ) + w‖ := by
  rw [spectralRadiusReal_erasureErrorOp_pair_of_diag_eq F G hij hi hj hw]
  have hdiff : ‖(r : ℂ) - w‖ ^ 2 ≤ ‖(r : ℂ) + w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_sub, zero_add]
    nlinarith [mul_nonneg hr hw_re]
  exact max_eq_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdiff)

end TwoErasureSpectralBridge

section TwoErasureOneUniformBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteBasicTwo : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- Specialization of `spectralRadiusReal_erasureErrorOp_pair_of_diag_eq_real` to `1`-uniform
dual pairs. -/
theorem spectralRadiusReal_erasureErrorOp_pair_of_isOneUniform {N : ℕ} (hN : 0 < N)
    {F G : Fin N → H} (h : IsOneUniform F G) {i j : Fin N} (hij : i ≠ j) {w : ℂ}
    (hw : w ^ 2 = ⟪G j, F i⟫_ℂ * ⟪G i, F j⟫_ℂ) (hw_re : 0 ≤ w.re) :
    spectralRadiusReal (erasureErrorOp F G {i, j}) =
      ‖(((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) + w‖ :=
  spectralRadiusReal_erasureErrorOp_pair_of_diag_eq_real F G hij
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (h.inner_eq_div hN i) (h.inner_eq_div hN j) hw hw_re

end TwoErasureOneUniformBridge

end Papers.arxiv_2412_15709
