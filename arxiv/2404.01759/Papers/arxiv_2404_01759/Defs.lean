module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort,
"Maximum principles and moving planes method for the fractional p(x,·)-Laplacian",
arXiv:2404.01759 (v1), https://arxiv.org/abs/2404.01759.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2404.01759/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure

/-!
# Foundations for the Fractional `p(x, ·)`-Laplacian and Moving Planes

Core definitions and foundational properties for Bahrouni–Sahbani–Salort,
*Maximum principles and moving planes method for the fractional `p(x, ·)`-Laplacian*
(`arXiv:2404.01759v1`). Working on the Euclidean space `EuclideanSpace ℝ (Fin N)`, this module
defines:

1. **Variable-exponent bounds and hypotheses `(P₁)` and `(P₂)`**:
   the infimum/supremum bounds `expLowerBound` (`p⁻`) and `expUpperBound` (`p⁺`), the literal
   condition `IsVarExponentP1Literal` (`\eqref{m}`), the generalized condition `IsVarExponentP1`
   with non-strict log bound (`1 - 1 / log m ≤ p⁻`) and boundedness above, and the radial
   monotonicity condition `IsRadialExponentP2`.
2. **Signed power nonlinearity, local `C^{1,1}` regularity, and tail spaces**:
   `signedPow r t = |t| ^ (r - 2) * t` (with monotonicity and full differentiability on `ℝ` for
   `2 < r`), `IsLocC11On` / `IsLocC11` (with `C²` sufficiency and isometry/reflection invariance),
   and the weighted tail spaces `MemTailSpace` (`L_{s p(x,·)}`) and `MemGlobalTailSpace`.
3. **Principal-value fractional `p(x, ·)`-Laplacian**:
   the kernel integrand `varPLaplacianIntegrand`, exterior truncated integrals
   `truncVarPLaplacian`, Cauchy principal-value convergence predicate `HasVarPLaplacianPV`,
   and operator `fracVarPLaplacian`.
4. **Moving-plane reflections, half-spaces, and radial symmetry**:
   hyperplane reflections `reflectDir` / `reflectCoord`, half-spaces `leftHalfSpaceDir` /
   `leftHalfSpace`, antisymmetric differences `antiSymmDiffDir` / `antiSymmDiff`, involutivity,
   isometry, Lebesgue measure preservation, the key reflection distance identity, and radial
   symmetry/monotonicity predicates.

## Main declarations

* `Papers.«arxiv-2404.01759».expLowerBound`, `Papers.«arxiv-2404.01759».expUpperBound`,
  `Papers.«arxiv-2404.01759».IsVarExponentP1Literal`, `Papers.«arxiv-2404.01759».IsVarExponentP1`,
  `Papers.«arxiv-2404.01759».IsVarExponentP1Literal.toIsVarExponentP1`,
  `Papers.«arxiv-2404.01759».IsRadialExponentP2`,
  `Papers.«arxiv-2404.01759».IsRadialExponentP2.symm`.
* `Papers.«arxiv-2404.01759».signedPow`, `Papers.«arxiv-2404.01759».strictMono_signedPow`,
  `Papers.«arxiv-2404.01759».hasDerivAt_signedPow`.
* `Papers.«arxiv-2404.01759».IsLocC11On`, `Papers.«arxiv-2404.01759».IsLocC11`,
  `Papers.«arxiv-2404.01759».IsLocC11.of_contDiff`,
  `Papers.«arxiv-2404.01759».IsLocC11On.of_contDiffOn`,
  `Papers.«arxiv-2404.01759».IsLocC11.comp_reflectDir`.
* `Papers.«arxiv-2404.01759».MemTailSpace`, `Papers.«arxiv-2404.01759».MemGlobalTailSpace`.
* `Papers.«arxiv-2404.01759».varPLaplacianIntegrand`,
  `Papers.«arxiv-2404.01759».truncVarPLaplacian`,
  `Papers.«arxiv-2404.01759».HasVarPLaplacianPV`, `Papers.«arxiv-2404.01759».fracVarPLaplacian`,
  `Papers.«arxiv-2404.01759».HasVarPLaplacianPV.tendsto_fracVarPLaplacian`.
* `Papers.«arxiv-2404.01759».splittingPlaneDir`, `Papers.«arxiv-2404.01759».leftHalfSpaceDir`,
  `Papers.«arxiv-2404.01759».reflectDir`, `Papers.«arxiv-2404.01759».reflectedFunDir`,
  `Papers.«arxiv-2404.01759».antiSymmDiffDir`, `Papers.«arxiv-2404.01759».splittingPlane`,
  `Papers.«arxiv-2404.01759».leftHalfSpace`, `Papers.«arxiv-2404.01759».reflectCoord`,
  `Papers.«arxiv-2404.01759».reflectedFun`, `Papers.«arxiv-2404.01759».antiSymmDiff`,
  `Papers.«arxiv-2404.01759».isometry_reflectDir`,
  `Papers.«arxiv-2404.01759».measurePreserving_reflectDir`,
  `Papers.«arxiv-2404.01759».norm_sub_reflectDir_sq_sub`.
* `Papers.«arxiv-2404.01759».IsRadiallySymmetricOrigin`,
  `Papers.«arxiv-2404.01759».IsRadiallyDecreasingOrigin`,
  `Papers.«arxiv-2404.01759».IsRadiallySymmetricAround`,
  `Papers.«arxiv-2404.01759».IsRadiallyDecreasingOrigin.isRadiallySymmetricOrigin`.

## Source correspondence

* `main.tex` (`arXiv:2404.01759v1`):
  * Section 1, `\eqref{eq1}` (line 92) and tail space `L_{s p(x,·)}` (lines 97–99):
    `varPLaplacianIntegrand`, `truncVarPLaplacian`, `HasVarPLaplacianPV`, `fracVarPLaplacian`,
    `IsLocC11On`, `IsLocC11`, `MemTailSpace`, `MemGlobalTailSpace`.
  * Section 2, `(P₁)` / `\eqref{m}` (lines 174–179) and line 547:
    `expLowerBound`, `expUpperBound`, `IsVarExponentP1Literal`, `IsVarExponentP1`.
  * Section 2, `(P₂)` (lines 183–188): `IsRadialExponentP2`.
  * Section 3 (lines 401–421): `splittingPlane`, `leftHalfSpace`, `reflectCoord`,
    `reflectedFun`, `antiSymmDiff`, and general unit-direction versions `*Dir`.
  * Section 4, Theorems `\ref{th3}` and `\ref{th4}` (lines 667–670, 827–840):
    `IsRadiallySymmetricOrigin`, `IsRadiallyDecreasingOrigin`, `IsRadiallySymmetricAround`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-! ### Variable-Exponent Bounds and Conditions `(P₁)` and `(P₂)` -/

section Exponents

variable {N : ℕ}

/-- Lower bound `p⁻ := inf_{(x,y) ∈ ℝ^{2N}} p(x, y)` of a variable exponent `p`. -/
def expLowerBound (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sInf (Set.range p)

/-- Definitional formula for `expLowerBound`. -/
theorem expLowerBound_def (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    expLowerBound p = sInf (Set.range p) := rfl

/-- Upper bound `p⁺ := sup_{(x,y) ∈ ℝ^{2N}} p(x, y)` of a variable exponent `p`. -/
def expUpperBound (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sSup (Set.range p)

/-- Definitional formula for `expUpperBound`. -/
theorem expUpperBound_def (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    expUpperBound p = sSup (Set.range p) := rfl

/-- Literal variable-exponent condition `(P₁)` with attained global minimum and maximum and
strict logarithmic lower bound `1 - 1 / log m < expLowerBound p`. -/
def IsVarExponentP1Literal (s m : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  0 < s ∧ s < 1 ∧ 0 < m ∧ m < 1 ∧ Continuous p ∧ (∀ z, 2 < p z) ∧
    (∃ z₀, IsLeast (Set.range p) (p z₀)) ∧ (∃ z₁, IsGreatest (Set.range p) (p z₁)) ∧
    1 - 1 / Real.log m < expLowerBound p ∧ s * expUpperBound p < (N : ℝ)

/-- Definitional equality for `IsVarExponentP1Literal`. -/
theorem isVarExponentP1Literal_def (s m : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVarExponentP1Literal s m p =
      (0 < s ∧ s < 1 ∧ 0 < m ∧ m < 1 ∧ Continuous p ∧ (∀ z, 2 < p z) ∧
        (∃ z₀, IsLeast (Set.range p) (p z₀)) ∧ (∃ z₁, IsGreatest (Set.range p) (p z₁)) ∧
        1 - 1 / Real.log m < expLowerBound p ∧ s * expUpperBound p < (N : ℝ)) := rfl

/-- Equivalence characterization of `IsVarExponentP1Literal`. -/
@[simp, grind =]
theorem isVarExponentP1Literal_iff (s m : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVarExponentP1Literal s m p ↔
      0 < s ∧ s < 1 ∧ 0 < m ∧ m < 1 ∧ Continuous p ∧ (∀ z, 2 < p z) ∧
        (∃ z₀, IsLeast (Set.range p) (p z₀)) ∧ (∃ z₁, IsGreatest (Set.range p) (p z₁)) ∧
        1 - 1 / Real.log m < expLowerBound p ∧ s * expUpperBound p < (N : ℝ) := Iff.rfl

/-- Generalized variable-exponent condition `(P₁)` using `sInf`/`sSup` bounds, boundedness above,
`2 < expLowerBound p`, and the non-strict logarithmic lower bound
`1 - 1 / Real.log m ≤ expLowerBound p`. -/
def IsVarExponentP1 (s m : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  0 < s ∧ s < 1 ∧ 0 < m ∧ m < 1 ∧ Continuous p ∧ (∀ z, 2 < p z) ∧
    BddAbove (Set.range p) ∧ 1 - 1 / Real.log m ≤ expLowerBound p ∧
    2 < expLowerBound p ∧ s * expUpperBound p < (N : ℝ)

/-- Definitional equality for `IsVarExponentP1`. -/
theorem isVarExponentP1_def (s m : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVarExponentP1 s m p =
      (0 < s ∧ s < 1 ∧ 0 < m ∧ m < 1 ∧ Continuous p ∧ (∀ z, 2 < p z) ∧
        BddAbove (Set.range p) ∧ 1 - 1 / Real.log m ≤ expLowerBound p ∧
        2 < expLowerBound p ∧ s * expUpperBound p < (N : ℝ)) := rfl

/-- Equivalence characterization of `IsVarExponentP1`. -/
@[simp, grind =]
theorem isVarExponentP1_iff (s m : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVarExponentP1 s m p ↔
      0 < s ∧ s < 1 ∧ 0 < m ∧ m < 1 ∧ Continuous p ∧ (∀ z, 2 < p z) ∧
        BddAbove (Set.range p) ∧ 1 - 1 / Real.log m ≤ expLowerBound p ∧
        2 < expLowerBound p ∧ s * expUpperBound p < (N : ℝ) := Iff.rfl

/-- The literal condition `(P₁)` implies the generalized `IsVarExponentP1` condition. -/
theorem IsVarExponentP1Literal.toIsVarExponentP1 {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp : IsVarExponentP1Literal s m p) : IsVarExponentP1 s m p := by
  rcases hp with ⟨hs₀, hs₁, hm₀, hm₁, hcont, hp2, ⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, hlog, hN⟩
  refine ⟨hs₀, hs₁, hm₀, hm₁, hcont, hp2, hz₁.bddAbove, hlog.le, ?_, hN⟩
  rw [expLowerBound_def, hz₀.csInf_eq]
  exact hp2 z₀

namespace IsVarExponentP1

variable {s m : ℝ} {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}

/-- Fractional order `s` is strictly positive under `(P₁)`. -/
theorem s_pos (hp : IsVarExponentP1 s m p) : 0 < s := hp.1

/-- Fractional order `s` is strictly less than `1` under `(P₁)`. -/
theorem s_lt_one (hp : IsVarExponentP1 s m p) : s < 1 := hp.2.1

/-- Parameter `m` is strictly positive under `(P₁)`. -/
theorem m_pos (hp : IsVarExponentP1 s m p) : 0 < m := hp.2.2.1

/-- Parameter `m` is strictly less than `1` under `(P₁)`. -/
theorem m_lt_one (hp : IsVarExponentP1 s m p) : m < 1 := hp.2.2.2.1

/-- The variable exponent `p` is continuous under `(P₁)`. -/
theorem continuous (hp : IsVarExponentP1 s m p) : Continuous p := hp.2.2.2.2.1

/-- Every value of `p` strictly exceeds `2` under `(P₁)`. -/
theorem two_lt (hp : IsVarExponentP1 s m p)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    2 < p z := hp.2.2.2.2.2.1 z

/-- The range of `p` is bounded above under `(P₁)`. -/
theorem bddAbove (hp : IsVarExponentP1 s m p) : BddAbove (Set.range p) := hp.2.2.2.2.2.2.1

/-- The logarithmic lower bound `1 - 1 / log m ≤ expLowerBound p` holds under `(P₁)`. -/
theorem one_sub_inv_log_le (hp : IsVarExponentP1 s m p) :
    1 - 1 / Real.log m ≤ expLowerBound p := hp.2.2.2.2.2.2.2.1

/-- The infimum exponent `expLowerBound p` strictly exceeds `2` under `(P₁)`. -/
theorem two_lt_expLowerBound (hp : IsVarExponentP1 s m p) :
    2 < expLowerBound p := hp.2.2.2.2.2.2.2.2.1

/-- The product bound `s * expUpperBound p < N` holds under `(P₁)`. -/
theorem mul_expUpperBound_lt (hp : IsVarExponentP1 s m p) :
    s * expUpperBound p < (N : ℝ) := hp.2.2.2.2.2.2.2.2.2

/-- The range of `p` is bounded below by `2` under `(P₁)`. -/
theorem bddBelow (hp : IsVarExponentP1 s m p) : BddBelow (Set.range p) :=
  ⟨2, fun _ ⟨z, hz⟩ ↦ hz ▸ (hp.two_lt z).le⟩

/-- Pointwise lower bound `expLowerBound p ≤ p z` under `(P₁)`. -/
theorem expLowerBound_le (hp : IsVarExponentP1 s m p)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    expLowerBound p ≤ p z :=
  csInf_le hp.bddBelow ⟨z, rfl⟩

/-- Pointwise upper bound `p z ≤ expUpperBound p` under `(P₁)`. -/
theorem le_expUpperBound (hp : IsVarExponentP1 s m p)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    p z ≤ expUpperBound p :=
  le_csSup hp.bddAbove ⟨z, rfl⟩

/-- Ordering `expLowerBound p ≤ expUpperBound p` under `(P₁)`. -/
theorem expLowerBound_le_expUpperBound (hp : IsVarExponentP1 s m p) :
    expLowerBound p ≤ expUpperBound p :=
  (hp.expLowerBound_le 0).trans (hp.le_expUpperBound 0)

/-- The supremum exponent `expUpperBound p` strictly exceeds `2` under `(P₁)`. -/
theorem two_lt_expUpperBound (hp : IsVarExponentP1 s m p) : 2 < expUpperBound p :=
  hp.two_lt_expLowerBound.trans_le hp.expLowerBound_le_expUpperBound

/-- The infimum exponent `expLowerBound p` strictly exceeds `1` under `(P₁)`. -/
theorem one_lt_expLowerBound (hp : IsVarExponentP1 s m p) : 1 < expLowerBound p := by
  linarith [hp.two_lt_expLowerBound]

/-- Since `0 < m < 1`, `Real.log m < 0` under `(P₁)`. -/
theorem log_m_neg (hp : IsVarExponentP1 s m p) : Real.log m < 0 :=
  Real.log_neg hp.m_pos hp.m_lt_one

/-- Since `Real.log m < 0`, `1 < 1 - 1 / Real.log m` under `(P₁)`. -/
theorem one_lt_one_sub_inv_log (hp : IsVarExponentP1 s m p) : 1 < 1 - 1 / Real.log m := by
  have hdiv : 1 / Real.log m < 0 := div_neg_of_pos_of_neg zero_lt_one hp.log_m_neg
  linarith

/-- The ambient Euclidean dimension `N` is strictly positive under `(P₁)`. -/
theorem dim_pos (hp : IsVarExponentP1 s m p) : 0 < N := by
  have hprod : 0 < s * expUpperBound p :=
    mul_pos hp.s_pos (lt_trans zero_lt_two hp.two_lt_expUpperBound)
  exact Nat.cast_pos.mp (hprod.trans hp.mul_expUpperBound_lt)

/-- The ambient Euclidean dimension `N` satisfies `1 ≤ N` under `(P₁)`. -/
theorem one_le_dim (hp : IsVarExponentP1 s m p) : 1 ≤ N :=
  hp.dim_pos

/-- The ambient Euclidean dimension `N` is nonzero under `(P₁)`. -/
theorem neZero (hp : IsVarExponentP1 s m p) : NeZero N :=
  ⟨hp.dim_pos.ne'⟩

end IsVarExponentP1

/-- Radial monotonicity assumption `(P₂)`: `p(x, y) = Q ‖x - y‖` for a continuous nonnegative
nondecreasing function `Q` on `[0, ∞)` such that `t ↦ t ^ Q t` is strictly increasing on
`[0, ∞)`. -/
def IsRadialExponentP2 (Q : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn Q (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ Q t) ∧ (∀ z, p z = Q ‖z.1 - z.2‖) ∧
    MonotoneOn Q (Set.Ici 0) ∧ StrictMonoOn (fun t : ℝ ↦ t ^ Q t) (Set.Ici 0)

/-- Definitional equality for `IsRadialExponentP2`. -/
theorem isRadialExponentP2_def (Q : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadialExponentP2 Q p =
      (ContinuousOn Q (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ Q t) ∧ (∀ z, p z = Q ‖z.1 - z.2‖) ∧
        MonotoneOn Q (Set.Ici 0) ∧ StrictMonoOn (fun t : ℝ ↦ t ^ Q t) (Set.Ici 0)) := rfl

/-- Equivalence characterization of `IsRadialExponentP2`. -/
@[simp, grind =]
theorem isRadialExponentP2_iff (Q : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadialExponentP2 Q p ↔
      ContinuousOn Q (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ Q t) ∧ (∀ z, p z = Q ‖z.1 - z.2‖) ∧
        MonotoneOn Q (Set.Ici 0) ∧ StrictMonoOn (fun t : ℝ ↦ t ^ Q t) (Set.Ici 0) := Iff.rfl

namespace IsRadialExponentP2

variable {Q : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}

/-- Radial profile `Q` is continuous on `[0, ∞)` under `(P₂)`. -/
theorem continuousOn (hp : IsRadialExponentP2 Q p) : ContinuousOn Q (Set.Ici 0) := hp.1

/-- Radial profile `Q` is nonnegative on `[0, ∞)` under `(P₂)`. -/
theorem nonneg (hp : IsRadialExponentP2 Q p) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Q t := hp.2.1 t ht

/-- Pointwise radial formula `p z = Q ‖z.1 - z.2‖` under `(P₂)`. -/
theorem eq_apply (hp : IsRadialExponentP2 Q p)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    p z = Q ‖z.1 - z.2‖ := hp.2.2.1 z

/-- Radial profile `Q` is nondecreasing on `[0, ∞)` under `(P₂)`. -/
theorem monotoneOn (hp : IsRadialExponentP2 Q p) : MonotoneOn Q (Set.Ici 0) := hp.2.2.2.1

/-- The map `t ↦ t ^ Q t` is strictly increasing on `[0, ∞)` under `(P₂)`. -/
theorem strictMonoOn_rpow (hp : IsRadialExponentP2 Q p) :
    StrictMonoOn (fun t : ℝ ↦ t ^ Q t) (Set.Ici 0) := hp.2.2.2.2

/-- Symmetry `p (x, y) = p (y, x)` under `(P₂)`. -/
theorem symm (hp : IsRadialExponentP2 Q p) (x y : EuclideanSpace ℝ (Fin N)) :
    p (x, y) = p (y, x) := by
  rw [hp.eq_apply (x, y), hp.eq_apply (y, x), norm_sub_rev]

/-- Distance invariance: `‖x₁ - y₁‖ = ‖x₂ - y₂‖` implies `p (x₁, y₁) = p (x₂, y₂)` under `(P₂)`. -/
theorem eq_of_norm_sub_eq (hp : IsRadialExponentP2 Q p) {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin N)}
    (h : ‖x₁ - y₁‖ = ‖x₂ - y₂‖) : p (x₁, y₁) = p (x₂, y₂) := by
  rw [hp.eq_apply (x₁, y₁), hp.eq_apply (x₂, y₂), h]

end IsRadialExponentP2

end Exponents

/-! ### Signed Power Nonlinearity, `C^{1,1}_{loc}` Regularity, and Tail Spaces -/

section SignedPow

/-- Odd power nonlinearity `|t| ^ (r - 2) * t` appearing in the fractional `p(x, ·)`-Laplacian. -/
def signedPow (r t : ℝ) : ℝ := |t| ^ (r - 2) * t

/-- Definitional formula for `signedPow`. -/
theorem signedPow_def (r t : ℝ) : signedPow r t = |t| ^ (r - 2) * t := rfl

@[simp]
theorem signedPow_zero (r : ℝ) : signedPow r 0 = 0 := by
  simp [signedPow]

@[simp]
theorem signedPow_neg (r t : ℝ) : signedPow r (-t) = -signedPow r t := by
  simp [signedPow, abs_neg, mul_neg]

/-- Antisymmetry of `signedPow` on differences. -/
theorem signedPow_sub (r a b : ℝ) : signedPow r (a - b) = -signedPow r (b - a) := by
  rw [← neg_sub b a, signedPow_neg]

/-- Absolute value of `signedPow r t` for `1 < r`. -/
theorem abs_signedPow {r : ℝ} (hr : 1 < r) (t : ℝ) : |signedPow r t| = |t| ^ (r - 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (by linarith : r - 1 ≠ 0)]
  · rw [signedPow_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    calc
      |t| ^ (r - 2) * |t| = |t| ^ ((r - 2) + 1) :=
        (Real.rpow_add_one (abs_pos.mpr ht).ne' _).symm
      _ = |t| ^ (r - 1) := by ring_nf

@[simp]
theorem signedPow_pos_iff {r t : ℝ} : 0 < signedPow r t ↔ 0 < t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpow : 0 < |t| ^ (r - 2) := Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _
    have hneg : signedPow r t < 0 := mul_neg_of_pos_of_neg hpow ht
    simp [hneg.not_gt, ht.not_gt]
  · simp
  · have hpow : 0 < |t| ^ (r - 2) := Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') _
    have hpos : 0 < signedPow r t := mul_pos hpow ht
    simp [hpos, ht]

@[simp]
theorem signedPow_neg_iff {r t : ℝ} : signedPow r t < 0 ↔ t < 0 := by
  simpa using signedPow_pos_iff (r := r) (t := -t)

@[simp]
theorem signedPow_nonneg_iff {r t : ℝ} : 0 ≤ signedPow r t ↔ 0 ≤ t := by
  rw [← not_lt, ← not_lt, signedPow_neg_iff]

@[simp]
theorem signedPow_nonpos_iff {r t : ℝ} : signedPow r t ≤ 0 ↔ t ≤ 0 := by
  rw [← not_lt, ← not_lt, signedPow_pos_iff]

@[simp]
theorem signedPow_eq_zero_iff {r t : ℝ} : signedPow r t = 0 ↔ t = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff, signedPow_nonpos_iff, signedPow_nonneg_iff]

private theorem signedPow_eq_rpow_of_nonneg {r t : ℝ} (hr : 1 < r) (ht : 0 ≤ t) :
    signedPow r t = t ^ (r - 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.zero_rpow (by linarith : r - 1 ≠ 0)]
  · rw [signedPow_def, abs_of_pos hpos, ← Real.rpow_add_one hpos.ne']
    ring_nf

/-- For `1 < r`, `signedPow r` is strictly increasing on `ℝ`. -/
theorem strictMono_signedPow {r : ℝ} (hr : 1 < r) : StrictMono (signedPow r) := by
  intro a b hab
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases le_or_gt 0 a with ha | ha
  · rw [signedPow_eq_rpow_of_nonneg hr ha, signedPow_eq_rpow_of_nonneg hr (ha.trans hab.le)]
    exact Real.rpow_lt_rpow ha hab hr1
  · rcases le_or_gt 0 b with hb | hb
    · exact (signedPow_neg_iff.mpr ha).trans_le (signedPow_nonneg_iff.mpr hb)
    · have hlt : signedPow r (-b) < signedPow r (-a) := by
        rw [signedPow_eq_rpow_of_nonneg hr (neg_nonneg.mpr hb.le),
          signedPow_eq_rpow_of_nonneg hr (neg_nonneg.mpr ha.le)]
        exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg hab) hr1
      simpa using neg_lt_neg hlt

/-- For `1 < r`, `signedPow r` is monotone on `ℝ`. -/
theorem monotone_signedPow {r : ℝ} (hr : 1 < r) : Monotone (signedPow r) :=
  (strictMono_signedPow hr).monotone

/-- For `1 < r`, `signedPow r` is continuous on `ℝ`. -/
theorem continuous_signedPow {r : ℝ} (hr : 1 < r) : Continuous (signedPow r) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : signedPow r =ᶠ[𝓝 t] fun x ↦ -((-x) ^ (r - 1)) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      have hneg := signedPow_eq_rpow_of_nonneg hr (neg_nonneg.mpr hx.le)
      rw [signedPow_neg] at hneg
      linarith
    refine ContinuousAt.congr ?_ hev.symm
    exact (continuousAt_id.neg.rpow_const (Or.inr (by linarith))).neg
  · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · have hev : signedPow r =ᶠ[𝓝[<] 0] fun x ↦ -((-x) ^ (r - 1)) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
        have hneg := signedPow_eq_rpow_of_nonneg hr (neg_nonneg.mpr hx.le)
        rw [signedPow_neg] at hneg
        linarith
      have hlim : ContinuousWithinAt (fun x : ℝ ↦ -((-x) ^ (r - 1))) (Set.Iio 0) 0 :=
        (continuousWithinAt_id.neg.rpow_const (Or.inr (by linarith))).neg
      have h0 : -((-(0 : ℝ)) ^ (r - 1)) = 0 := by
        simp [Real.zero_rpow (by linarith : r - 1 ≠ 0)]
      exact hlim.congr_of_eventuallyEq hev (by rw [signedPow_zero, h0])
    · have hev : signedPow r =ᶠ[𝓝[>] 0] fun x ↦ x ^ (r - 1) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact signedPow_eq_rpow_of_nonneg hr hx.le
      have hlim : ContinuousWithinAt (fun x : ℝ ↦ x ^ (r - 1)) (Set.Ioi 0) 0 :=
        continuousWithinAt_id.rpow_const (Or.inr (by linarith))
      have h0 : (0 : ℝ) ^ (r - 1) = 0 := Real.zero_rpow (by linarith : r - 1 ≠ 0)
      exact hlim.congr_of_eventuallyEq hev (by rw [signedPow_zero, h0])
  · have hev : signedPow r =ᶠ[𝓝 t] fun x ↦ x ^ (r - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact signedPow_eq_rpow_of_nonneg hr hx.le
    refine ContinuousAt.congr ?_ hev.symm
    exact continuousAt_id.rpow_const (Or.inr (by linarith))

/-- For `2 < r`, `signedPow r` is differentiable everywhere on `ℝ` with derivative
`(r - 1) * |t| ^ (r - 2)`. -/
theorem hasDerivAt_signedPow {r : ℝ} (hr : 2 < r) (t : ℝ) :
    HasDerivAt (signedPow r) ((r - 1) * |t| ^ (r - 2)) t := by
  have hr1 : 1 < r := one_lt_two.trans hr
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : signedPow r =ᶠ[𝓝 t] fun x ↦ -((-x) ^ (r - 1)) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      have hneg := signedPow_eq_rpow_of_nonneg hr1 (neg_nonneg.mpr hx.le)
      rw [signedPow_neg] at hneg
      linarith
    have hpow := ((Real.hasDerivAt_rpow_const (x := -t) (p := r - 1)
      (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)).neg
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]
    ring_nf
  · have hzero : (r - 1) * |(0 : ℝ)| ^ (r - 2) = 0 := by
      simp [Real.zero_rpow (by linarith : r - 2 ≠ 0)]
    rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun h : ℝ ↦ h⁻¹ • (signedPow r (0 + h) - signedPow r 0)) =ᶠ[𝓝[≠] 0]
        fun h : ℝ ↦ |h| ^ (r - 2) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [zero_add, signedPow_def, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      rw [mul_left_comm, inv_mul_cancel₀ hh, mul_one]
    refine Filter.Tendsto.congr' hsl.symm ?_
    have hcont : ContinuousAt (fun h : ℝ ↦ |h| ^ (r - 2)) 0 :=
      (continuousAt_id.abs).rpow_const (Or.inr (by linarith))
    have hlim : Filter.Tendsto (fun h : ℝ ↦ |h| ^ (r - 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : r - 2 ≠ 0)] using hcont.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hev : signedPow r =ᶠ[𝓝 t] fun x ↦ x ^ (r - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact signedPow_eq_rpow_of_nonneg hr1 hx.le
    have hpow := Real.hasDerivAt_rpow_const (x := t) (p := r - 1) (Or.inl ht.ne')
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]
    ring_nf

end SignedPow

section RegularityAndTail

variable {N : ℕ}

/-- Local `C^{1,1}` regularity of `u` on a set `U ⊆ ℝ^N`: `u` is differentiable on `U` and its
Fréchet derivative `fderiv ℝ u` is locally Lipschitz on `U`. -/
def IsLocC11On (U : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  DifferentiableOn ℝ u U ∧ LocallyLipschitzOn U (fderiv ℝ u)

/-- Definitional equality for `IsLocC11On`. -/
theorem isLocC11On_def (U : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsLocC11On U u = (DifferentiableOn ℝ u U ∧ LocallyLipschitzOn U (fderiv ℝ u)) := rfl

/-- Equivalence characterization of `IsLocC11On`. -/
@[simp, grind =]
theorem isLocC11On_iff (U : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsLocC11On U u ↔ DifferentiableOn ℝ u U ∧ LocallyLipschitzOn U (fderiv ℝ u) := Iff.rfl

/-- Global `C^{1,1}_{loc}` regularity of `u` on `ℝ^N`: `u` is everywhere differentiable and
`fderiv ℝ u` is locally Lipschitz. -/
def IsLocC11 (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  Differentiable ℝ u ∧ LocallyLipschitz (fderiv ℝ u)

/-- Definitional equality for `IsLocC11`. -/
theorem isLocC11_def (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsLocC11 u = (Differentiable ℝ u ∧ LocallyLipschitz (fderiv ℝ u)) := rfl

/-- Equivalence characterization of `IsLocC11`. -/
@[simp, grind =]
theorem isLocC11_iff (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsLocC11 u ↔ Differentiable ℝ u ∧ LocallyLipschitz (fderiv ℝ u) := Iff.rfl

/-- Global `C^{1,1}_{loc}` regularity coincides with `IsLocC11On Set.univ`. -/
theorem isLocC11On_univ (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsLocC11On Set.univ u ↔ IsLocC11 u := by
  simp [isLocC11On_iff, isLocC11_iff, differentiableOn_univ]

/-- A `C^{1,1}_{loc}` function on `U` is differentiable on `U`. -/
theorem IsLocC11On.differentiableOn {U : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11On U u) :
    DifferentiableOn ℝ u U := hu.1

/-- A `C^{1,1}_{loc}` function on `U` has locally Lipschitz derivative on `U`. -/
theorem IsLocC11On.locallyLipschitzOn {U : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11On U u) :
    LocallyLipschitzOn U (fderiv ℝ u) := hu.2

/-- A `C^{1,1}_{loc}` function on `U` is continuous on `U`. -/
theorem IsLocC11On.continuousOn {U : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11On U u) :
    ContinuousOn u U := hu.1.continuousOn

/-- A globally `C^{1,1}_{loc}` function is everywhere differentiable. -/
theorem IsLocC11.differentiable {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u) :
    Differentiable ℝ u := hu.1

/-- A globally `C^{1,1}_{loc}` function has locally Lipschitz Fréchet derivative. -/
theorem IsLocC11.locallyLipschitz {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u) :
    LocallyLipschitz (fderiv ℝ u) := hu.2

/-- A globally `C^{1,1}_{loc}` function is continuous. -/
theorem IsLocC11.continuous {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u) :
    Continuous u := hu.1.continuous

/-- A globally `C^{1,1}_{loc}` function restricts to `IsLocC11On` on every subset `U`. -/
theorem IsLocC11.isLocC11On {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u)
    (U : Set (EuclideanSpace ℝ (Fin N))) : IsLocC11On U u :=
  ⟨hu.1.differentiableOn, hu.2.locallyLipschitzOn⟩

/-- Any `C²` function on `ℝ^N` belongs to `C^{1,1}_{loc}(ℝ^N)`. -/
theorem IsLocC11.of_contDiff {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u) :
    IsLocC11 u :=
  ⟨hu.differentiable (by norm_num), (hu.fderiv_right (by norm_num)).locallyLipschitz⟩

/-- Any `C²` function on an open set `U ⊆ ℝ^N` belongs to `C^{1,1}_{loc}(U)`. -/
theorem IsLocC11On.of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    IsLocC11On U u := by
  refine ⟨hu.differentiableOn (by norm_num), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball x r) :=
    (hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).mono hball
  obtain ⟨K, t, ht, hlip⟩ := (hf1.locallyLipschitzOn (convex_ball x r)) (Metric.mem_ball_self hr)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)] at ht
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

/-- `C^{1,1}_{loc}` is preserved under translation `x ↦ u (x + c)`. -/
theorem IsLocC11.comp_add_const {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u)
    (c : EuclideanSpace ℝ (Fin N)) : IsLocC11 (fun x ↦ u (x + c)) := by
  refine ⟨hu.differentiable.comp (differentiable_id.add_const c), ?_⟩
  have hfderiv : fderiv ℝ (fun x ↦ u (x + c)) = fun x ↦ fderiv ℝ u (x + c) := by
    ext x v
    have hd := (hu.differentiable (x + c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const c)
    exact DFunLike.congr_fun hd.fderiv v
  rw [hfderiv]
  have htrans : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ x + c) :=
    LipschitzWith.of_edist_le fun x y ↦ by simp [edist_dist, dist_eq_norm]
  exact hu.locallyLipschitz.comp htrans.locallyLipschitz

/-- `C^{1,1}_{loc}` is preserved under translation `x ↦ u (c + x)`. -/
theorem IsLocC11.comp_const_add {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u)
    (c : EuclideanSpace ℝ (Fin N)) : IsLocC11 (fun x ↦ u (c + x)) := by
  simpa [add_comm] using hu.comp_add_const c

/-- `C^{1,1}_{loc}` is preserved under precomposition by any continuous linear map. -/
theorem IsLocC11.comp_continuousLinearMap {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u)
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsLocC11 (fun x ↦ u (L x)) := by
  refine ⟨hu.differentiable.comp L.differentiable, ?_⟩
  have hfderiv : fderiv ℝ (fun x ↦ u (L x)) = fun x ↦ (fderiv ℝ u (L x)).comp L := by
    ext x v
    have hd := (hu.differentiable (L x)).hasFDerivAt.comp x L.hasFDerivAt
    exact DFunLike.congr_fun hd.fderiv v
  rw [hfderiv]
  have hpre : LipschitzWith ‖L‖₊
      (fun M : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ M.comp L) := by
    intro M₁ M₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hle : ‖M₁.comp L - M₂.comp L‖ ≤ ‖L‖ * ‖M₁ - M₂‖ := by
      calc
        ‖M₁.comp L - M₂.comp L‖ = ‖(M₁ - M₂).comp L‖ := by
          rw [ContinuousLinearMap.sub_comp]
        _ ≤ ‖M₁ - M₂‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖L‖ * ‖M₁ - M₂‖ := mul_comm _ _
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [ENNReal.ofReal_mul (norm_nonneg L), ← coe_nnNorm L, ENNReal.ofReal_coe_nnreal]
  exact (hpre.locallyLipschitz.comp hu.locallyLipschitz).comp L.lipschitzWith.locallyLipschitz

/-- `C^{1,1}_{loc}` is preserved under precomposition by any linear isometry equivalence. -/
theorem IsLocC11.comp_linearIsometryEquiv {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsLocC11 u)
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsLocC11 (u ∘ e) :=
  hu.comp_continuousLinearMap e.toContinuousLinearEquiv.toContinuousLinearMap

/-- Sum/difference closure for `IsLocC11`: subtraction of two `C^{1,1}_{loc}` functions is
`C^{1,1}_{loc}`. -/
theorem IsLocC11.sub {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsLocC11 u) (hv : IsLocC11 v) : IsLocC11 (fun x ↦ u x - v x) := by
  refine ⟨hu.differentiable.sub hv.differentiable, ?_⟩
  have hfderiv : fderiv ℝ (fun x ↦ u x - v x) = fun x ↦ fderiv ℝ u x - fderiv ℝ v x := by
    ext x w
    exact DFunLike.congr_fun
      (fderiv_sub (hu.differentiable x) (hv.differentiable x)) w
  rw [hfderiv]
  intro x
  obtain ⟨Ku, tu, htu, hlu⟩ := hu.locallyLipschitz x
  obtain ⟨Kv, tv, htv, hlv⟩ := hv.locallyLipschitz x
  refine ⟨Ku + Kv, tu ∩ tv, inter_mem htu htv, fun a ha b hb ↦ ?_⟩
  have h1 := hlu ha.1 hb.1
  have h2 := hlv ha.2 hb.2
  simp only [edist_dist, dist_eq_norm] at h1 h2 ⊢
  have htri : ‖(fderiv ℝ u a - fderiv ℝ v a) - (fderiv ℝ u b - fderiv ℝ v b)‖ ≤
      ‖fderiv ℝ u a - fderiv ℝ u b‖ + ‖fderiv ℝ v a - fderiv ℝ v b‖ := by
    rw [show (fderiv ℝ u a - fderiv ℝ v a) - (fderiv ℝ u b - fderiv ℝ v b) =
      (fderiv ℝ u a - fderiv ℝ u b) - (fderiv ℝ v a - fderiv ℝ v b) by abel]
    exact norm_sub_le _ _
  calc
    ENNReal.ofReal ‖(fderiv ℝ u a - fderiv ℝ v a) - (fderiv ℝ u b - fderiv ℝ v b)‖
        ≤ ENNReal.ofReal (‖fderiv ℝ u a - fderiv ℝ u b‖ + ‖fderiv ℝ v a - fderiv ℝ v b‖) :=
          ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal ‖fderiv ℝ u a - fderiv ℝ u b‖ +
          ENNReal.ofReal ‖fderiv ℝ v a - fderiv ℝ v b‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ Ku * ENNReal.ofReal ‖a - b‖ + Kv * ENNReal.ofReal ‖a - b‖ := add_le_add h1 h2
    _ = ↑(Ku + Kv) * ENNReal.ofReal ‖a - b‖ := by push_cast; ring

/-- Tail space `L_{s p(x,·)}` at a base point `x`: locally integrable functions `u` satisfying
`∫ |u y| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ (N + s * p (x, y))) dy < ∞`. -/
def MemTailSpace (s : ℝ) (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable u MeasureTheory.volume ∧
    MeasureTheory.Integrable
      (fun y ↦ |u y| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))))
      MeasureTheory.volume

/-- Definitional equality for `MemTailSpace`. -/
theorem memTailSpace_def (s : ℝ) (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemTailSpace s p x u =
      (MeasureTheory.LocallyIntegrable u MeasureTheory.volume ∧
        MeasureTheory.Integrable
          (fun y ↦ |u y| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))))
          MeasureTheory.volume) := rfl

/-- Equivalence characterization of `MemTailSpace`. -/
@[simp, grind =]
theorem memTailSpace_iff (s : ℝ) (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemTailSpace s p x u ↔
      MeasureTheory.LocallyIntegrable u MeasureTheory.volume ∧
        MeasureTheory.Integrable
          (fun y ↦ |u y| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))))
          MeasureTheory.volume := Iff.rfl

/-- Local integrability projection from `MemTailSpace`. -/
theorem MemTailSpace.locallyIntegrable {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemTailSpace s p x u) :
    MeasureTheory.LocallyIntegrable u MeasureTheory.volume := hu.1

/-- Weighted integrability projection from `MemTailSpace`. -/
theorem MemTailSpace.integrable {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemTailSpace s p x u) :
    MeasureTheory.Integrable
      (fun y ↦ |u y| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))))
      MeasureTheory.volume := hu.2

/-- Global tail space condition: `u` belongs to `MemTailSpace s p x` at every base point
`x : EuclideanSpace ℝ (Fin N)`. -/
def MemGlobalTailSpace (s : ℝ) (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x, MemTailSpace s p x u

/-- Definitional equality for `MemGlobalTailSpace`. -/
theorem memGlobalTailSpace_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemGlobalTailSpace s p u = (∀ x, MemTailSpace s p x u) := rfl

/-- Equivalence characterization of `MemGlobalTailSpace`. -/
@[simp, grind =]
theorem memGlobalTailSpace_iff (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemGlobalTailSpace s p u ↔ ∀ x, MemTailSpace s p x u := Iff.rfl

/-- Pointwise specialization of `MemGlobalTailSpace`. -/
theorem MemGlobalTailSpace.memTailSpace {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemGlobalTailSpace s p u)
    (x : EuclideanSpace ℝ (Fin N)) : MemTailSpace s p x u := hu x

end RegularityAndTail

/-! ### Principal-Value Fractional `p(x, ·)`-Laplacian -/

section Operator

variable {N : ℕ}

/-- Kernel integrand `|u x - u y| ^ (p (x, y) - 2) * (u x - u y) / ‖x - y‖ ^ (N + s * p (x, y))`
defining the fractional `p(x, ·)`-Laplacian. -/
def varPLaplacianIntegrand (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  signedPow (p (x, y)) (u x - u y) / ‖x - y‖ ^ ((N : ℝ) + s * p (x, y))

/-- Definitional formula for `varPLaplacianIntegrand`. -/
theorem varPLaplacianIntegrand_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    varPLaplacianIntegrand s p u x y =
      signedPow (p (x, y)) (u x - u y) / ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) := rfl

/-- Exterior truncated integral `∫ y in (ball x ε)ᶜ, varPLaplacianIntegrand s p u x y`. -/
def truncVarPLaplacian (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : ℝ :=
  ∫ y in (Metric.ball x ε)ᶜ, varPLaplacianIntegrand s p u x y

/-- Definitional formula for `truncVarPLaplacian`. -/
theorem truncVarPLaplacian_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    truncVarPLaplacian s p u x ε =
      ∫ y in (Metric.ball x ε)ᶜ, varPLaplacianIntegrand s p u x y := rfl

/-- Existence of the Cauchy principal-value fractional `p(x, ·)`-Laplacian at `x`: every exterior
truncation (`ε > 0`) is integrable on `(Metric.ball x ε)ᶜ` and the truncated integrals converge
as `ε → 0⁺`. -/
def HasVarPLaplacianPV (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ ε > 0, MeasureTheory.IntegrableOn (varPLaplacianIntegrand s p u x)
    (Metric.ball x ε)ᶜ MeasureTheory.volume) ∧
    ∃ L : ℝ, Filter.Tendsto (truncVarPLaplacian s p u x) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)

/-- Definitional equality for `HasVarPLaplacianPV`. -/
theorem hasVarPLaplacianPV_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasVarPLaplacianPV s p u x =
      ((∀ ε > 0, MeasureTheory.IntegrableOn (varPLaplacianIntegrand s p u x)
        (Metric.ball x ε)ᶜ MeasureTheory.volume) ∧
        ∃ L : ℝ, Filter.Tendsto (truncVarPLaplacian s p u x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) := rfl

/-- Equivalence characterization of `HasVarPLaplacianPV`. -/
@[simp, grind =]
theorem hasVarPLaplacianPV_iff (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasVarPLaplacianPV s p u x ↔
      (∀ ε > 0, MeasureTheory.IntegrableOn (varPLaplacianIntegrand s p u x)
        (Metric.ball x ε)ᶜ MeasureTheory.volume) ∧
        ∃ L : ℝ, Filter.Tendsto (truncVarPLaplacian s p u x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := Iff.rfl

/-- Exterior integrability projection from `HasVarPLaplacianPV`. -/
theorem HasVarPLaplacianPV.integrableOn {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : HasVarPLaplacianPV s p u x) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.IntegrableOn (varPLaplacianIntegrand s p u x)
      (Metric.ball x ε)ᶜ MeasureTheory.volume := h.1 ε hε

/-- Existence of principal-value limit from `HasVarPLaplacianPV`. -/
theorem HasVarPLaplacianPV.exists_tendsto {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : HasVarPLaplacianPV s p u x) :
    ∃ L : ℝ, Filter.Tendsto (truncVarPLaplacian s p u x) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
  h.2

/-- Principal-value fractional `p(x, ·)`-Laplacian `(-Δ)^s_{p(x,·)} u(x)`. -/
def fracVarPLaplacian (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (truncVarPLaplacian s p u x)

/-- Definitional formula for `fracVarPLaplacian`. -/
theorem fracVarPLaplacian_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    fracVarPLaplacian s p u x =
      limUnder (nhdsWithin 0 (Set.Ioi 0)) (truncVarPLaplacian s p u x) := rfl

/-- When `HasVarPLaplacianPV s p u x` holds, the truncated integrals converge to
`fracVarPLaplacian s p u x`. -/
theorem HasVarPLaplacianPV.tendsto_fracVarPLaplacian {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : HasVarPLaplacianPV s p u x) :
    Filter.Tendsto (truncVarPLaplacian s p u x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fracVarPLaplacian s p u x)) := by
  obtain ⟨L, hL⟩ := h.exists_tendsto
  simpa [fracVarPLaplacian_def, hL.limUnder_eq] using hL

/-- Uniqueness of the principal-value fractional `p(x, ·)`-Laplacian limit. -/
theorem HasVarPLaplacianPV.fracVarPLaplacian_eq_of_tendsto {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} {L : ℝ}
    (h : HasVarPLaplacianPV s p u x)
    (hL : Filter.Tendsto (truncVarPLaplacian s p u x) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    fracVarPLaplacian s p u x = L :=
  tendsto_nhds_unique h.tendsto_fracVarPLaplacian hL

end Operator

/-! ### Moving-Plane Reflections, Half-Spaces, and Radial Symmetry -/

section Reflections

variable {N : ℕ}

/-- Splitting hyperplane `{x | ⟪x, ν⟫ = lam}` orthogonal to `ν` at level `lam`. -/
def splittingPlaneDir (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | inner ℝ x ν = lam}

/-- Definitional formula for `splittingPlaneDir`. -/
theorem splittingPlaneDir_def (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    splittingPlaneDir ν lam = {x | inner ℝ x ν = lam} := rfl

@[simp, grind =]
theorem mem_splittingPlaneDir_iff (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ splittingPlaneDir ν lam ↔ inner ℝ x ν = lam := Iff.rfl

/-- Open half-space `{x | ⟪x, ν⟫ < lam}` bounded by `splittingPlaneDir ν lam`. -/
def leftHalfSpaceDir (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | inner ℝ x ν < lam}

/-- Definitional formula for `leftHalfSpaceDir`. -/
theorem leftHalfSpaceDir_def (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    leftHalfSpaceDir ν lam = {x | inner ℝ x ν < lam} := rfl

@[simp, grind =]
theorem mem_leftHalfSpaceDir_iff (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ leftHalfSpaceDir ν lam ↔ inner ℝ x ν < lam := Iff.rfl

/-- Reflection of `x` across the hyperplane `splittingPlaneDir ν lam`. -/
def reflectDir (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x + (2 * (lam - inner ℝ x ν)) • ν

/-- Definitional formula for `reflectDir`. -/
theorem reflectDir_def (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    reflectDir ν lam x = x + (2 * (lam - inner ℝ x ν)) • ν := rfl

/-- Reflected function `u_λ(x) = u (reflectDir ν lam x)`. -/
def reflectedFunDir (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  u (reflectDir ν lam x)

/-- Definitional formula for `reflectedFunDir`. -/
theorem reflectedFunDir_def (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    reflectedFunDir ν lam u x = u (reflectDir ν lam x) := rfl

@[simp]
theorem reflectedFunDir_apply (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    reflectedFunDir ν lam u x = u (reflectDir ν lam x) := rfl

/-- Antisymmetric difference `w_λ(x) = u_λ(x) - u(x)`. -/
def antiSymmDiffDir (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  reflectedFunDir ν lam u x - u x

/-- Definitional formula for `antiSymmDiffDir`. -/
theorem antiSymmDiffDir_def (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    antiSymmDiffDir ν lam u x = reflectedFunDir ν lam u x - u x := rfl

@[simp]
theorem antiSymmDiffDir_apply (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    antiSymmDiffDir ν lam u x = reflectedFunDir ν lam u x - u x := rfl

section UnitDir

variable {ν : EuclideanSpace ℝ (Fin N)}

private theorem inner_self_eq_one (hν : ‖ν‖ = 1) : inner ℝ ν ν = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, hν, one_pow]

/-- Inner product of `reflectDir ν lam x` with unit normal `ν`. -/
theorem inner_reflectDir_left (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (reflectDir ν lam x) ν = 2 * lam - inner ℝ x ν := by
  rw [reflectDir_def, inner_add_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial, inner_self_eq_one hν, mul_one]
  ring

/-- Inner product of unit normal `ν` with `reflectDir ν lam x`. -/
theorem inner_reflectDir_right (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ ν (reflectDir ν lam x) = 2 * lam - inner ℝ ν x := by
  simpa [real_inner_comm] using inner_reflectDir_left hν lam x

@[simp]
theorem reflectDir_reflectDir (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    reflectDir ν lam (reflectDir ν lam x) = x := by
  rw [reflectDir_def, inner_reflectDir_left hν lam x, reflectDir_def, add_assoc, ← add_smul]
  have hzero : 2 * (lam - inner ℝ x ν) + 2 * (lam - (2 * lam - inner ℝ x ν)) = 0 := by ring
  rw [hzero, zero_smul, add_zero]

/-- Reflection across a hyperplane with unit normal is involutive. -/
theorem reflectDir_involutive (hν : ‖ν‖ = 1) (lam : ℝ) :
    Function.Involutive (reflectDir ν lam) :=
  reflectDir_reflectDir hν lam

/-- A point is fixed by `reflectDir ν lam` iff it lies on `splittingPlaneDir ν lam`. -/
theorem reflectDir_eq_self_iff (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    reflectDir ν lam x = x ↔ x ∈ splittingPlaneDir ν lam := by
  have hne : ν ≠ 0 := by
    intro h0
    simp [h0] at hν
  rw [reflectDir_def, add_eq_left, smul_eq_zero, or_iff_left hne,
    mem_splittingPlaneDir_iff]
  constructor <;> intro h <;> linarith

/-- Reflection preserves membership in the splitting hyperplane `splittingPlaneDir ν lam`. -/
theorem mem_splittingPlaneDir_reflectDir_iff (hν : ‖ν‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    reflectDir ν lam x ∈ splittingPlaneDir ν lam ↔ x ∈ splittingPlaneDir ν lam := by
  rw [mem_splittingPlaneDir_iff, mem_splittingPlaneDir_iff, inner_reflectDir_left hν]
  constructor <;> intro h <;> linarith

/-- Reflection maps the open half-space `inner ℝ x ν > lam` onto `leftHalfSpaceDir ν lam`. -/
theorem mem_leftHalfSpaceDir_reflectDir_iff (hν : ‖ν‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    reflectDir ν lam x ∈ leftHalfSpaceDir ν lam ↔ lam < inner ℝ x ν := by
  rw [mem_leftHalfSpaceDir_iff, inner_reflectDir_left hν]
  constructor <;> intro h <;> linarith

/-- Antisymmetry `w_λ(x_λ) = -w_λ(x)`. -/
theorem antiSymmDiffDir_reflectDir (hν : ‖ν‖ = 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    antiSymmDiffDir ν lam u (reflectDir ν lam x) = -antiSymmDiffDir ν lam u x := by
  simp [reflectDir_reflectDir hν]

/-- The antisymmetric difference vanishes on the splitting hyperplane. -/
theorem antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir (hν : ‖ν‖ = 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ splittingPlaneDir ν lam) :
    antiSymmDiffDir ν lam u x = 0 := by
  simp [(reflectDir_eq_self_iff hν lam x).mpr hx]

/-- Hyperplane reflection preserves Euclidean distance between pairs of points. -/
theorem norm_reflectDir_sub_reflectDir (hν : ‖ν‖ = 1) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    ‖reflectDir ν lam x - reflectDir ν lam y‖ = ‖x - y‖ := by
  have hsub : reflectDir ν lam x - reflectDir ν lam y =
      (x - y) - (2 * inner ℝ (x - y) ν) • ν := by
    rw [reflectDir_def, reflectDir_def, inner_sub_left]
    rw [show (2 * (lam - inner ℝ x ν)) • ν = (2 * lam) • ν - (2 * inner ℝ x ν) • ν by
      rw [mul_sub, sub_smul]]
    rw [show (2 * (lam - inner ℝ y ν)) • ν = (2 * lam) • ν - (2 * inner ℝ y ν) • ν by
      rw [mul_sub, sub_smul]]
    rw [mul_sub, sub_smul]
    abel
  have hsq : ‖reflectDir ν lam x - reflectDir ν lam y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hν, mul_one,
      sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `reflectDir ν lam` is an isometry on `EuclideanSpace ℝ (Fin N)`. -/
theorem isometry_reflectDir (hν : ‖ν‖ = 1) (lam : ℝ) :
    Isometry (reflectDir ν lam) :=
  Isometry.of_dist_eq fun x y ↦ by
    simpa [dist_eq_norm] using norm_reflectDir_sub_reflectDir hν lam x y

private def reflectLinear (ν : EuclideanSpace ℝ (Fin N)) (hν : ‖ν‖ = 1) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := x - (2 * inner ℝ x ν) • ν
  invFun x := x - (2 * inner ℝ x ν) • ν
  left_inv x := by
    dsimp only
    have hin : inner ℝ (x - (2 * inner ℝ x ν) • ν) ν = -inner ℝ x ν := by
      rw [inner_sub_left, inner_smul_left]
      simp [hν]
      ring
    rw [hin]
    simp [mul_neg, neg_smul, sub_eq_add_neg, add_assoc]
  right_inv x := by
    dsimp only
    have hin : inner ℝ (x - (2 * inner ℝ x ν) • ν) ν = -inner ℝ x ν := by
      rw [inner_sub_left, inner_smul_left]
      simp [hν]
      ring
    rw [hin]
    simp [mul_neg, neg_smul, sub_eq_add_neg, add_assoc]
  map_add' x y := by
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    rw [inner_smul_left]
    simp only [starRingEnd_apply, star_trivial, RingHom.id_apply, smul_sub, smul_smul]
    ring_nf
  norm_map' x := by
    have hsq : ‖x - (2 * inner ℝ x ν) • ν‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Hyperplane reflection preserves Lebesgue measure on `EuclideanSpace ℝ (Fin N)`. -/
theorem measurePreserving_reflectDir (hν : ‖ν‖ = 1) (lam : ℝ) :
    MeasurePreserving (reflectDir ν lam) MeasureTheory.volume MeasureTheory.volume := by
  have hrl : ∀ x : EuclideanSpace ℝ (Fin N),
      (reflectLinear ν hν) x = x - (2 * inner ℝ x ν) • ν := fun _ ↦ rfl
  have hcomp : reflectDir ν lam =
      (fun y ↦ (2 * lam) • ν + y) ∘ (reflectLinear ν hν) := by
    funext x
    rw [Function.comp_apply, hrl x, reflectDir_def, mul_sub, sub_smul]
    abel
  rw [hcomp]
  exact (MeasureTheory.measurePreserving_add_left MeasureTheory.volume ((2 * lam) • ν)).comp
    (reflectLinear ν hν).measurePreserving

/-- Key reflection distance-square identity:
`‖x - reflectDir ν lam y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (lam - ⟪x, ν⟫) * (lam - ⟪y, ν⟫)`. -/
theorem norm_sub_reflectDir_sq_sub (hν : ‖ν‖ = 1) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    ‖x - reflectDir ν lam y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (lam - inner ℝ x ν) * (lam - inner ℝ y ν) := by
  have hdiff : x - reflectDir ν lam y = (x - y) - (2 * (lam - inner ℝ y ν)) • ν := by
    rw [reflectDir_def]
    abel
  rw [hdiff, norm_sub_sq_real, inner_smul_right, inner_sub_left, norm_smul, Real.norm_eq_abs, hν,
    mul_one, sq_abs]
  ring

/-- Points on the same side of `splittingPlaneDir ν lam` are strictly closer to each other than
to each other's reflections. -/
theorem norm_sub_lt_norm_sub_reflectDir (hν : ‖ν‖ = 1) (lam : ℝ)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ leftHalfSpaceDir ν lam) (hy : y ∈ leftHalfSpaceDir ν lam) :
    ‖x - y‖ < ‖x - reflectDir ν lam y‖ := by
  have hpos : 0 < 4 * (lam - inner ℝ x ν) * (lam - inner ℝ y ν) := by
    have hx' : 0 < lam - inner ℝ x ν := sub_pos.mpr hx
    have hy' : 0 < lam - inner ℝ y ν := sub_pos.mpr hy
    positivity
  have hsq : ‖x - y‖ ^ 2 < ‖x - reflectDir ν lam y‖ ^ 2 := by
    linarith [norm_sub_reflectDir_sq_sub hν lam x y]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `C^{1,1}_{loc}` regularity is invariant under hyperplane reflection. -/
theorem IsLocC11.comp_reflectDir {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsLocC11 u) (hν : ‖ν‖ = 1) (lam : ℝ) :
    IsLocC11 (reflectedFunDir ν lam u) := by
  have hrl : ∀ z : EuclideanSpace ℝ (Fin N),
      (reflectLinear ν hν) z = z - (2 * inner ℝ z ν) • ν := fun _ ↦ rfl
  have hcomp : reflectedFunDir ν lam u =
      (fun y ↦ u ((2 * lam) • ν + y)) ∘ (reflectLinear ν hν) := by
    funext x
    rw [reflectedFunDir_apply, Function.comp_apply, hrl x, reflectDir_def]
    congr 1
    rw [mul_sub, sub_smul]
    abel
  rw [hcomp]
  exact (hu.comp_const_add ((2 * lam) • ν)).comp_linearIsometryEquiv (reflectLinear ν hν)

/-- If `u` is `C^{1,1}_{loc}`, then its antisymmetric reflection difference `w_λ` is
`C^{1,1}_{loc}`. -/
theorem IsLocC11.antiSymmDiffDir {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsLocC11 u) (hν : ‖ν‖ = 1) (lam : ℝ) :
    IsLocC11 (antiSymmDiffDir ν lam u) :=
  (IsLocC11.comp_reflectDir hu hν lam).sub hu

end UnitDir

section CoordZero

variable [NeZero N]

private theorem norm_single_zero :
    ‖EuclideanSpace.single (0 : Fin N) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one 0

private theorem inner_single_zero (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ x (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) = x 0 := by
  simpa using EuclideanSpace.inner_single_right (0 : Fin N) (1 : ℝ) x

/-- Coordinate hyperplane `T_λ = {x ∈ ℝ^N | x₀ = λ}`. -/
def splittingPlane (lam : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  splittingPlaneDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam

/-- Definitional formula for `splittingPlane`. -/
theorem splittingPlane_def (lam : ℝ) :
    splittingPlane (N := N) lam =
      splittingPlaneDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam := rfl

@[simp, grind =]
theorem mem_splittingPlane_iff (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ splittingPlane lam ↔ x 0 = lam := by
  rw [splittingPlane_def, mem_splittingPlaneDir_iff, inner_single_zero]

/-- Coordinate half-space `H_λ = {x ∈ ℝ^N | x₀ < λ}`. -/
def leftHalfSpace (lam : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  leftHalfSpaceDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam

/-- Definitional formula for `leftHalfSpace`. -/
theorem leftHalfSpace_def (lam : ℝ) :
    leftHalfSpace (N := N) lam =
      leftHalfSpaceDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam := rfl

@[simp, grind =]
theorem mem_leftHalfSpace_iff (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ leftHalfSpace lam ↔ x 0 < lam := by
  rw [leftHalfSpace_def, mem_leftHalfSpaceDir_iff, inner_single_zero]

/-- Reflection `x_λ = (2λ - x₀, x₁, ..., x_{N-1})` across `splittingPlane lam`. -/
def reflectCoord (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  reflectDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam x

/-- Definitional formula for `reflectCoord`. -/
theorem reflectCoord_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    reflectCoord lam x = reflectDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam x := rfl

@[simp]
theorem reflectCoord_apply (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (reflectCoord lam x) i = if i = 0 then 2 * lam - x 0 else x i := by
  rw [reflectCoord_def, reflectDir_def, inner_single_zero]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with hi
  · subst hi; ring
  · ring

/-- Reflected function `u_λ(x) = u (reflectCoord lam x)`. -/
def reflectedFun (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  reflectedFunDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam u x

/-- Definitional formula for `reflectedFun`. -/
theorem reflectedFun_def (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    reflectedFun lam u x =
      reflectedFunDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam u x := rfl

@[simp]
theorem reflectedFun_apply (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    reflectedFun lam u x = u (reflectCoord lam x) := rfl

/-- Antisymmetric difference `w_λ(x) = u_λ(x) - u(x)` for the first-coordinate reflection. -/
def antiSymmDiff (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  antiSymmDiffDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam u x

/-- Definitional formula for `antiSymmDiff`. -/
theorem antiSymmDiff_def (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    antiSymmDiff lam u x =
      antiSymmDiffDir (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam u x := rfl

@[simp]
theorem antiSymmDiff_apply (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    antiSymmDiff lam u x = reflectedFun lam u x - u x := rfl

@[simp]
theorem reflectCoord_reflectCoord (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    reflectCoord lam (reflectCoord lam x) = x :=
  reflectDir_reflectDir norm_single_zero lam x

/-- Coordinate reflection across `T_λ` is involutive. -/
theorem reflectCoord_involutive (lam : ℝ) :
    Function.Involutive (reflectCoord (N := N) lam) :=
  reflectCoord_reflectCoord lam

/-- A point is fixed by `reflectCoord lam` iff it lies on `splittingPlane lam`. -/
theorem reflectCoord_eq_self_iff (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    reflectCoord lam x = x ↔ x ∈ splittingPlane lam :=
  reflectDir_eq_self_iff norm_single_zero lam x

/-- Antisymmetry `w_λ(x_λ) = -w_λ(x)` for coordinate reflection. -/
theorem antiSymmDiff_reflectCoord (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    antiSymmDiff lam u (reflectCoord lam x) = -antiSymmDiff lam u x :=
  antiSymmDiffDir_reflectDir norm_single_zero lam u x

/-- Vanishing of `w_λ` on the hyperplane `T_λ`. -/
theorem antiSymmDiff_eq_zero_of_mem_splittingPlane (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ splittingPlane lam) :
    antiSymmDiff lam u x = 0 :=
  antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir norm_single_zero lam u hx

/-- Coordinate reflection preserves Euclidean distance between pairs of points. -/
theorem norm_reflectCoord_sub_reflectCoord (lam : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖reflectCoord lam x - reflectCoord lam y‖ = ‖x - y‖ :=
  norm_reflectDir_sub_reflectDir norm_single_zero lam x y

/-- `reflectCoord lam` is an isometry on `EuclideanSpace ℝ (Fin N)`. -/
theorem isometry_reflectCoord (lam : ℝ) :
    Isometry (reflectCoord (N := N) lam) :=
  isometry_reflectDir norm_single_zero lam

/-- Coordinate reflection preserves Lebesgue measure on `EuclideanSpace ℝ (Fin N)`. -/
theorem measurePreserving_reflectCoord (lam : ℝ) :
    MeasurePreserving (reflectCoord (N := N) lam) MeasureTheory.volume MeasureTheory.volume :=
  measurePreserving_reflectDir norm_single_zero lam

/-- Coordinate-reflection distance-square identity:
`‖x - reflectCoord lam y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (lam - x 0) * (lam - y 0)`. -/
theorem norm_sub_reflectCoord_sq_sub (lam : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖x - reflectCoord lam y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (lam - x 0) * (lam - y 0) := by
  simpa [reflectCoord_def, inner_single_zero] using
    norm_sub_reflectDir_sq_sub norm_single_zero lam x y

/-- Points in `H_λ` are strictly closer to each other than to their reflections across `T_λ`. -/
theorem norm_sub_lt_norm_sub_reflectCoord (lam : ℝ) {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ leftHalfSpace lam) (hy : y ∈ leftHalfSpace lam) :
    ‖x - y‖ < ‖x - reflectCoord lam y‖ :=
  norm_sub_lt_norm_sub_reflectDir norm_single_zero lam hx hy

/-- `C^{1,1}_{loc}` regularity is invariant under coordinate reflection. -/
theorem IsLocC11.comp_reflectCoord {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsLocC11 u) (lam : ℝ) : IsLocC11 (reflectedFun lam u) :=
  IsLocC11.comp_reflectDir hu norm_single_zero lam

/-- If `u` is `C^{1,1}_{loc}`, then `antiSymmDiff lam u` is `C^{1,1}_{loc}`. -/
theorem IsLocC11.antiSymmDiff {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsLocC11 u) (lam : ℝ) : IsLocC11 (antiSymmDiff lam u) :=
  IsLocC11.antiSymmDiffDir hu norm_single_zero lam

end CoordZero

end Reflections

/-! ### Radial Symmetry and Monotonicity Predicates -/

section RadialSymmetry

variable {N : ℕ}

/-- Radial symmetry about the origin: `u x` depends only on `‖x‖`. -/
def IsRadiallySymmetricOrigin (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → u x = u y

/-- Definitional equality for `IsRadiallySymmetricOrigin`. -/
theorem isRadiallySymmetricOrigin_def (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadiallySymmetricOrigin u = (∀ x y, ‖x‖ = ‖y‖ → u x = u y) := rfl

/-- Equivalence characterization of `IsRadiallySymmetricOrigin`. -/
@[simp, grind =]
theorem isRadiallySymmetricOrigin_iff (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadiallySymmetricOrigin u ↔ ∀ x y, ‖x‖ = ‖y‖ → u x = u y := Iff.rfl

/-- Radial decreasing monotonicity about the origin: `‖x‖ ≤ ‖y‖` implies `u y ≤ u x`. -/
def IsRadiallyDecreasingOrigin (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ ‖y‖ → u y ≤ u x

/-- Definitional equality for `IsRadiallyDecreasingOrigin`. -/
theorem isRadiallyDecreasingOrigin_def (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadiallyDecreasingOrigin u = (∀ x y, ‖x‖ ≤ ‖y‖ → u y ≤ u x) := rfl

/-- Equivalence characterization of `IsRadiallyDecreasingOrigin`. -/
@[simp, grind =]
theorem isRadiallyDecreasingOrigin_iff (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadiallyDecreasingOrigin u ↔ ∀ x y, ‖x‖ ≤ ‖y‖ → u y ≤ u x := Iff.rfl

/-- Radial symmetry around a center `c`: `u x` depends only on `‖x - c‖`. -/
def IsRadiallySymmetricAround (c : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x y, ‖x - c‖ = ‖y - c‖ → u x = u y

/-- Definitional equality for `IsRadiallySymmetricAround`. -/
theorem isRadiallySymmetricAround_def (c : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadiallySymmetricAround c u = (∀ x y, ‖x - c‖ = ‖y - c‖ → u x = u y) := rfl

/-- Equivalence characterization of `IsRadiallySymmetricAround`. -/
@[simp, grind =]
theorem isRadiallySymmetricAround_iff (c : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadiallySymmetricAround c u ↔ ∀ x y, ‖x - c‖ = ‖y - c‖ → u x = u y := Iff.rfl

/-- Radial symmetry around `0` agrees with `IsRadiallySymmetricOrigin`. -/
theorem isRadiallySymmetricAround_zero_iff (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadiallySymmetricAround (0 : EuclideanSpace ℝ (Fin N)) u ↔
      IsRadiallySymmetricOrigin u := by
  simp [isRadiallySymmetricAround_iff, isRadiallySymmetricOrigin_iff]

/-- Every radially decreasing function about the origin is radially symmetric about the origin. -/
theorem IsRadiallyDecreasingOrigin.isRadiallySymmetricOrigin
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsRadiallyDecreasingOrigin u) :
    IsRadiallySymmetricOrigin u :=
  fun x y hxy ↦ le_antisymm (hu y x hxy.symm.le) (hu x y hxy.le)

end RadialSymmetry

end Papers.arxiv_2404_01759
