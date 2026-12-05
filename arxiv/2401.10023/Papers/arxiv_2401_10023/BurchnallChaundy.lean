module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2401_10023.DeterminantPoly
public import Papers.arxiv_2401_10023.StExtension

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Burchnall-Chaundy Theory for Quadratic Algebras with PBW Bases

This module formalizes the Burchnall-Chaundy theory for quadratic skew algebras $Q(a, b, c)$
admitting a Poincaré-Birkhoff-Witt (PBW) basis $\{x^m y^n \mid m, n \in \mathbb{N}\}$ in two
complementary formulations:

1. **Resultant and subresultant formulation in $Q_{R[s, t]}(a, b, c)$**: adjoining two central
   degree-zero indeterminates $s$ and $t$, the resultant $\mathrm{Res}(f - s, g - t)$ and
   subresultants $\mathrm{sRes}_l(f - s, g - t)$ in `StPoly R a b c` vanish under right evaluation
   at any commuting pair $(f, g) \in Q(a, b, c)^2$. When $\mathrm{Res}(f - s, g - t)$ factors as
   $F(s, t) \cdot u$ for $F \in R[s, t]$ and a left-regular element $u \in Q(a, b, c)$, cancelling
   $u$ yields $F(f, g) = 0$.
2. **Unconditional existence of nonzero annihilating polynomials in $R[x][s, t]$**: using the
   total-degree filtration of $Q(a, b, c)$ and the strong rank condition over $R[x]$ for any
   nontrivial commutative ring `R`, every commuting pair $(f, g) \in Q(a, b, c)^2$ satisfies a
   nonzero bivariate polynomial relation $F(s, t) \in R[x][s, t]$ (`MvPolynomial (Fin 2) R[X]`)
   with bounded partial and total degrees, compatible with right evaluation in `StPoly R a b c`.

## Main declarations

- `QuadraticSkewAlgebra.yCoeff_stEmbed_sub_algebraMap`,
  `QuadraticSkewAlgebra.yDeg_stEmbed_sub_algebraMap`: normal-form $y$-coefficients and invariance of
  $y$-degree when subtracting central degree-zero scalars from embedded elements of $Q(a, b, c)$.
- `QuadraticSkewAlgebra.bcResultant`, `QuadraticSkewAlgebra.burchnall_chaundy_resultant`,
  `QuadraticSkewAlgebra.bcSubresultant`, `QuadraticSkewAlgebra.bcSubresultant_zero_eq`,
  `QuadraticSkewAlgebra.burchnall_chaundy_subresultant`: resultant and subresultant
  Burchnall-Chaundy constructions in `StPoly R a b c` and their vanishing under `evalSt`.
- `QuadraticSkewAlgebra.evalSt_algebraMap_mul_stEmbed`,
  `QuadraticSkewAlgebra.evalSt_algebraMap_mul_pbwMonomial`,
  `QuadraticSkewAlgebra.evalSt_algebraMap_mul_y_pow`,
  `QuadraticSkewAlgebra.evalSt_y_pow_mul_algebraMap`,
  `QuadraticSkewAlgebra.evalBivar_eq_zero_of_left_cancel`,
  `QuadraticSkewAlgebra.evalBivar_eq_zero_of_bcResultant_eq`: right-evaluation and left-cancellation
  formulas for structured resultant expressions.
- `QuadraticSkewAlgebra.totalDegLeSubmodule`, `QuadraticSkewAlgebra.totalDegLeSubmodule_mul_mem`,
  `QuadraticSkewAlgebra.totalDegLeSubmodule_pow_mem`,
  `QuadraticSkewAlgebra.yDeg_mul_le_totalDegBound`,
  `QuadraticSkewAlgebra.yDeg_pow_le_totalDegBound`,
  `QuadraticSkewAlgebra.yDeg_pow_mul_pow_le_totalDegBound`: total-degree filtration of $Q(a, b, c)$
  and multiplicative $y$-degree bounds.
- `QuadraticSkewAlgebra.evalBivarXPoly`, `QuadraticSkewAlgebra.evalBivarXPoly_monomial_mul`,
  `QuadraticSkewAlgebra.evalBivarXPoly_comm_factor`,
  `QuadraticSkewAlgebra.evalBivarXPoly_rename_swap`,
  `QuadraticSkewAlgebra.xPolyToStPoly`, `QuadraticSkewAlgebra.evalSt_xPolyToStPoly`: bivariate
  evaluation of $R[x][s, t]$ on $(f, g)$, commutativity-equivariance, and embedding into
  `StPoly R a b c`.
- `QuadraticSkewAlgebra.burchnall_chaundy_exists_nonzero_bounded`,
  `QuadraticSkewAlgebra.burchnall_chaundy_exists_nonzero`,
  `QuadraticSkewAlgebra.burchnall_chaundy_exists_nonzero_stPoly`: existence of a nonzero bivariate
  annihilating polynomial over $R[x]$ (and as a nonzero $y$-degree-zero element of
  $Q_{R[s, t]}(a, b, c)$) for any commuting pair $(f, g)$ over a nontrivial commutative ring.

## Source correspondence

- Section 4 (Theorem 4.7): `yDeg_stEmbed_sub_algebraMap`, `bcResultant`,
  `burchnall_chaundy_resultant`, `bcSubresultant`, `burchnall_chaundy_subresultant`,
  `burchnall_chaundy_exists_nonzero`.
- Section 5 (Proposition 5.3, Examples 5.2 and 5.8, and closing remark on curve coefficients):
  `evalSt_algebraMap_mul_pbwMonomial`, `evalSt_y_pow_mul_algebraMap`,
  `evalBivar_eq_zero_of_left_cancel`, `evalBivarXPoly`, `burchnall_chaundy_exists_nonzero_bounded`.

## Formalization notes

- In Theorem 4.7 (Section 4) of `arXiv:2401.10023v1`, the resultant construction
  $F(s, t) = \mathrm{Res}(f - s, g - t)$ yields an element of $Q_{R[s, t]}(a, b, c)$ (`StPoly`)
  whose right evaluation at $(f, g)$ vanishes (`burchnall_chaundy_resultant`), but
  $\mathrm{Res}(f - s, g - t)$ can vanish identically even for nontrivial commuting pairs (as the
  authors observe in Example 5.1), and as noted in Section 5's closing remark its
  coefficients need not lie in the base ring $R$ (for instance, in the commutative algebra
  $Q(0, 1, 0) \cong R[x, y]$, $f = x$ and $g = y$ commute without any nonzero relation in
  $R[s, t]$). Allowing coefficients in $R[x]$, a nonzero annihilating polynomial in $R[x][s, t]$
  exists unconditionally over every nontrivial commutative ring
  (`burchnall_chaundy_exists_nonzero`).
-/

public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

/-! ### Resultant and subresultant Burchnall-Chaundy theory in $Q_{R[s, t]}(a, b, c)$ -/

section BCResultant

variable {R : Type*} [CommRing R] {a b c : R}

/-- Normal-form $y$-coefficients of `stEmbed R a b c u - algebraMap _ _ p` in `StPoly R a b c`:
subtracting a central scalar $p \in R[s, t]$ shifts only the degree-$0$ coefficient. -/
theorem yCoeff_stEmbed_sub_algebraMap (hpbw : HasPBWBasis R a b c) (j : ℕ)
    (u : QuadraticSkewAlgebra R a b c) (p : MvPolynomial (Fin 2) R) :
    yCoeff (hasPBWBasis_stPoly hpbw) j
        (stEmbed R a b c u - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) p) =
      if j = 0 then (yCoeff hpbw 0 u).map MvPolynomial.C - Polynomial.C p
      else (yCoeff hpbw j u).map MvPolynomial.C := by
  rw [map_sub, yCoeff_stEmbed hpbw, yCoeff_stAlgebraMap hpbw]
  split_ifs with hj
  · subst hj
    rfl
  · rw [sub_zero]

/-- Subtracting a central degree-zero polynomial $p \in R[s, t]$ from an embedded element
`stEmbed R a b c u` preserves its $y$-degree. -/
@[grind =]
theorem yDeg_stEmbed_sub_algebraMap (hpbw : HasPBWBasis R a b c)
    (u : QuadraticSkewAlgebra R a b c) (p : MvPolynomial (Fin 2) R) :
    yDeg (hasPBWBasis_stPoly hpbw)
        (stEmbed R a b c u - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) p) =
      yDeg hpbw u := by
  apply le_antisymm
  · refine yDeg_le_of_yCoeff_eq_zero (hasPBWBasis_stPoly hpbw) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by omega
    rw [yCoeff_stEmbed_sub_algebraMap hpbw, yCoeff_eq_zero_of_yDeg_lt hpbw hj, Polynomial.map_zero]
    simp only [hj0, ↓reduceIte]
  · by_cases hdeg : yDeg hpbw u = 0
    · rw [hdeg]
      exact Nat.zero_le _
    · by_contra hlt
      have hlt' :
          yDeg (hasPBWBasis_stPoly hpbw)
            (stEmbed R a b c u - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) p) <
          yDeg hpbw u :=
        Nat.lt_of_not_ge hlt
      have hzero := yCoeff_eq_zero_of_yDeg_lt (hasPBWBasis_stPoly hpbw) hlt'
      rw [yCoeff_stEmbed_sub_algebraMap hpbw] at hzero
      simp only [hdeg, ↓reduceIte] at hzero
      have hu_ne : u ≠ 0 := by
        rintro rfl
        exact hdeg (yDeg_zero hpbw)
      have hlead : yCoeff hpbw (yDeg hpbw u) u = 0 :=
        Polynomial.map_injective MvPolynomial.C (MvPolynomial.C_injective _ _)
          (hzero.trans (Polynomial.map_zero _).symm)
      exact yCoeff_yDeg_ne_zero hpbw hu_ne hlead

/-- The Burchnall-Chaundy resultant polynomial $\mathrm{Res}(f - s, g - t) \in Q_{R[s, t]}(a, b, c)$
associated to a pair of elements $f, g \in Q(a, b, c)$. -/
def bcResultant (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) : StPoly R a b c :=
  yResultant (hasPBWBasis_stPoly hpbw)
    (stEmbed R a b c f - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R))
    (stEmbed R a b c g - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varT R))

theorem bcResultant_def (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) :
    bcResultant hpbw f g =
      yResultant (hasPBWBasis_stPoly hpbw)
        (stEmbed R a b c f - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R))
        (stEmbed R a b c g - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varT R)) := by
  rfl

/-- Resultant Burchnall-Chaundy theorem: for any commuting pair $f, g \in Q(a, b, c)$, right
evaluation of $\mathrm{Res}(f - s, g - t)$ at $(f, g)$ vanishes in $Q(a, b, c)$. -/
theorem burchnall_chaundy_resultant (hpbw : HasPBWBasis R a b c)
    {f g : QuadraticSkewAlgebra R a b c} (hfg : Commute f g) :
    evalSt hpbw f g hfg (bcResultant hpbw f g) = 0 := by
  rw [bcResultant_def, yResultant_eq_resLeftMult, map_add, evalSt_mul_sub_varS,
    evalSt_mul_sub_varT, add_zero]

/-- The $l$-th Burchnall-Chaundy subresultant $\mathrm{sRes}_l(f - s, g - t)$ in
$Q_{R[s, t]}(a, b, c)$ associated to a pair of elements $f, g \in Q(a, b, c)$. -/
def bcSubresultant (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (l : ℕ) : StPoly R a b c :=
  subresultant (hasPBWBasis_stPoly hpbw)
    (stEmbed R a b c f - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R))
    (stEmbed R a b c g - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varT R)) l

theorem bcSubresultant_def (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (l : ℕ) :
    bcSubresultant hpbw f g l =
      subresultant (hasPBWBasis_stPoly hpbw)
        (stEmbed R a b c f - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R))
        (stEmbed R a b c g - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varT R)) l := by
  rfl

/-- Signed relation between the $0$-th Burchnall-Chaundy subresultant and `bcResultant`:
$\mathrm{sRes}_0(f - s, g - t) = (-1)^{m(m - 1)/2 + n(n - 1)/2} \mathrm{Res}(f - s, g - t)$ where
$m = \deg_y g$ and $n = \deg_y f$. -/
theorem bcSubresultant_zero_eq (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) :
    bcSubresultant hpbw f g 0 =
      ((-1 : ℤ) ^
        (yDeg hpbw g * (yDeg hpbw g - 1) / 2 + yDeg hpbw f * (yDeg hpbw f - 1) / 2)) •
        bcResultant hpbw f g := by
  rw [bcSubresultant_def, bcResultant_def, subresultant_zero_eq, yDeg_stEmbed_sub_algebraMap,
    yDeg_stEmbed_sub_algebraMap]

/-- Subresultant Burchnall-Chaundy theorem: for any commuting pair $f, g \in Q(a, b, c)$ and every
index $l \in \mathbb{N}$, right evaluation of $\mathrm{sRes}_l(f - s, g - t)$ at $(f, g)$ vanishes
in $Q(a, b, c)$. -/
theorem burchnall_chaundy_subresultant (hpbw : HasPBWBasis R a b c)
    {f g : QuadraticSkewAlgebra R a b c} (hfg : Commute f g) (l : ℕ) :
    evalSt hpbw f g hfg (bcSubresultant hpbw f g l) = 0 := by
  obtain ⟨F₁, F₂, hsub⟩ := subresultant_eq_add_mul (hasPBWBasis_stPoly hpbw)
    (stEmbed R a b c f - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R))
    (stEmbed R a b c g - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varT R)) l
  rw [bcSubresultant_def, hsub, map_add, evalSt_mul_sub_varS, evalSt_mul_sub_varT, add_zero]

end BCResultant

/-! ### Right-evaluation and left-cancellation helpers for structured resultants -/

section StructuredEval

variable {R : Type*} [CommRing R] {a b c : R}

/-- Right evaluation of `algebraMap F * stEmbed u` places `evalBivar f g hfg F` on the right of
`u`. -/
theorem evalSt_algebraMap_mul_stEmbed (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R) (u : QuadraticSkewAlgebra R a b c) :
    evalSt hpbw f g hfg
        (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F * stEmbed R a b c u) =
      u * evalBivar f g hfg F := by
  rw [← Algebra.smul_def, evalSt_smul_stEmbed]

/-- Right evaluation of `stEmbed u * algebraMap F` places `evalBivar f g hfg F` on the right of
`u`. -/
theorem evalSt_stEmbed_mul_algebraMap (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (u : QuadraticSkewAlgebra R a b c) (F : MvPolynomial (Fin 2) R) :
    evalSt hpbw f g hfg
        (stEmbed R a b c u * algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F) =
      u * evalBivar f g hfg F := by
  rw [evalSt_mul_algebraMap, evalSt_stEmbed]

/-- Right evaluation of a central polynomial in $R[s, t]$ multiplying an embedded PBW monomial
$x^m y^n$ evaluates to $(x^m y^n) F(f, g)$. -/
theorem evalSt_algebraMap_mul_pbwMonomial (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R) (m n : ℕ) :
    evalSt hpbw f g hfg
        (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F *
          stEmbed R a b c (x R a b c ^ m * y R a b c ^ n)) =
      (x R a b c ^ m * y R a b c ^ n) * evalBivar f g hfg F :=
  evalSt_algebraMap_mul_stEmbed hpbw f g hfg F (x R a b c ^ m * y R a b c ^ n)

/-- Right evaluation of a central polynomial in $R[s, t]$ multiplying $x^m y^n$ directly in
`StPoly R a b c`. -/
theorem evalSt_algebraMap_mul_x_pow_mul_y_pow (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R) (m n : ℕ) :
    evalSt hpbw f g hfg
        (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F *
          (x (MvPolynomial (Fin 2) R)
              (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ m *
            y (MvPolynomial (Fin 2) R)
              (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ n)) =
      (x R a b c ^ m * y R a b c ^ n) * evalBivar f g hfg F := by
  rw [← Algebra.smul_def, evalSt_smul_x_pow_mul_y_pow]

/-- Right-scalar variant of `evalSt_algebraMap_mul_x_pow_mul_y_pow`. -/
theorem evalSt_x_pow_mul_y_pow_mul_algebraMap (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (m n : ℕ) (F : MvPolynomial (Fin 2) R) :
    evalSt hpbw f g hfg
        ((x (MvPolynomial (Fin 2) R)
            (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ m *
          y (MvPolynomial (Fin 2) R)
            (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ n) *
          algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F) =
      (x R a b c ^ m * y R a b c ^ n) * evalBivar f g hfg F := by
  rw [← (stAlgebraMap_commute F _).eq, evalSt_algebraMap_mul_x_pow_mul_y_pow]

/-- Left-scalar evaluation of `algebraMap F * y^n` in `StPoly R a b c`. -/
theorem evalSt_algebraMap_mul_y_pow (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R) (n : ℕ) :
    evalSt hpbw f g hfg
        (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F *
          y (MvPolynomial (Fin 2) R)
            (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ n) =
      y R a b c ^ n * evalBivar f g hfg F := by
  have hy :
      y (MvPolynomial (Fin 2) R)
          (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ n =
        stEmbed R a b c (y R a b c ^ n) := by
    rw [map_pow, stEmbed_y]
  rw [hy, evalSt_algebraMap_mul_stEmbed]

/-- Right-scalar evaluation of `y^n * algebraMap F` in `StPoly R a b c`. -/
theorem evalSt_y_pow_mul_algebraMap (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (n : ℕ) (F : MvPolynomial (Fin 2) R) :
    evalSt hpbw f g hfg
        (y (MvPolynomial (Fin 2) R)
            (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ n *
          algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F) =
      y R a b c ^ n * evalBivar f g hfg F := by
  rw [← (stAlgebraMap_commute F _).eq, evalSt_algebraMap_mul_y_pow]

/-- Scalar-action evaluation of `F • y^n` in `StPoly R a b c`. -/
theorem evalSt_smul_y_pow (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R) (n : ℕ) :
    evalSt hpbw f g hfg
        (F • y (MvPolynomial (Fin 2) R)
          (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ n) =
      y R a b c ^ n * evalBivar f g hfg F := by
  rw [Algebra.smul_def, evalSt_algebraMap_mul_y_pow]

/-- Left-cancellation principle for bivariate evaluation: if right evaluation of
`algebraMap F * stEmbed u` at $(f, g)$ vanishes and $u \in Q(a, b, c)$ is left-regular, then
$F(f, g) = 0$. -/
theorem evalBivar_eq_zero_of_left_cancel (hpbw : HasPBWBasis R a b c)
    {f g u : QuadraticSkewAlgebra R a b c} (hfg : Commute f g)
    {F : MvPolynomial (Fin 2) R} (hu : IsLeftRegular u)
    (heval : evalSt hpbw f g hfg
      (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F *
        stEmbed R a b c u) = 0) :
    evalBivar f g hfg F = 0 := by
  rw [evalSt_algebraMap_mul_stEmbed] at heval
  exact hu (heval.trans (mul_zero u).symm)

/-- If the Burchnall-Chaundy resultant of a commuting pair $(f, g)$ factors as
`algebraMap F * stEmbed u` for a left-regular element $u \in Q(a, b, c)$, then $F(f, g) = 0$. -/
theorem evalBivar_eq_zero_of_bcResultant_eq (hpbw : HasPBWBasis R a b c)
    {f g u : QuadraticSkewAlgebra R a b c} (hfg : Commute f g)
    {F : MvPolynomial (Fin 2) R} (hu : IsLeftRegular u)
    (hbc : bcResultant hpbw f g =
      algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) F *
        stEmbed R a b c u) :
    evalBivar f g hfg F = 0 := by
  refine evalBivar_eq_zero_of_left_cancel hpbw hfg hu ?_
  rw [← hbc]
  exact burchnall_chaundy_resultant hpbw hfg

end StructuredEval

/-! ### Total-degree filtration and multiplicative $y$-degree bounds -/

section TotalDegFiltration

variable {R : Type*} [CommRing R] {a b c : R}

@[simp, grind =]
theorem totalDegBound_zero (hpbw : HasPBWBasis R a b c) :
    totalDegBound hpbw 0 = 0 :=
  Nat.eq_zero_of_le_zero
    (totalDegBound_of_mem_totalDegSubmodule hpbw
      (Submodule.zero_mem (totalDegSubmodule R a b c 0)))

/-- The total degree of $1 \in Q(a, b, c)$ is $0$. -/
theorem totalDegBound_one (hpbw : HasPBWBasis R a b c) :
    totalDegBound hpbw 1 = 0 :=
  Nat.eq_zero_of_le_zero
    (totalDegBound_of_mem_totalDegSubmodule hpbw SetLike.GradedOne.one_mem)

/-- The degree-$\le d$ filtration submodule $F_d Q(a, b, c) = \bigoplus_{k \le d} H_k$, consisting
of elements whose PBW coordinates vanish above total degree $d$. -/
def totalDegLeSubmodule (hpbw : HasPBWBasis R a b c) (d : ℕ) :
    Submodule R (QuadraticSkewAlgebra R a b c) where
  carrier := {q | ∀ m n, d < m + n → gamma hpbw m n q = 0}
  zero_mem' m n _ := map_zero (gamma hpbw m n)
  add_mem' {u v} hu hv m n hmn := by
    rw [map_add, hu m n hmn, hv m n hmn, add_zero]
  smul_mem' r {u} hu m n hmn := by
    rw [map_smul, hu m n hmn, smul_zero]

@[simp, grind =]
theorem mem_totalDegLeSubmodule_iff (hpbw : HasPBWBasis R a b c) (d : ℕ)
    (q : QuadraticSkewAlgebra R a b c) :
    q ∈ totalDegLeSubmodule hpbw d ↔ ∀ m n, d < m + n → gamma hpbw m n q = 0 :=
  Iff.rfl

/-- Monotonicity of the total-degree filtration $F_{d_1} \subseteq F_{d_2}$ for $d_1 \le d_2$. -/
theorem totalDegLeSubmodule_mono (hpbw : HasPBWBasis R a b c) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    totalDegLeSubmodule hpbw d₁ ≤ totalDegLeSubmodule hpbw d₂ :=
  fun _ hq m n hmn ↦ hq m n (lt_of_le_of_lt h hmn)

/-- Every homogeneous component $H_d$ is contained in the filtration step $F_d$. -/
theorem totalDegSubmodule_le_totalDegLeSubmodule (hpbw : HasPBWBasis R a b c) (d : ℕ) :
    totalDegSubmodule R a b c d ≤ totalDegLeSubmodule hpbw d := by
  intro q hq m n hmn
  by_contra hne
  have heq := (mem_totalDegSubmodule_iff hpbw d q).mp hq m n hne
  omega

/-- The multiplicative identity $1 \in Q(a, b, c)$ lies in $F_0$. -/
theorem one_mem_totalDegLeSubmodule_zero (hpbw : HasPBWBasis R a b c) :
    (1 : QuadraticSkewAlgebra R a b c) ∈ totalDegLeSubmodule hpbw 0 :=
  totalDegSubmodule_le_totalDegLeSubmodule hpbw 0 SetLike.GradedOne.one_mem

/-- Every element $q \in Q(a, b, c)$ lies in the filtration step indexed by
`totalDegBound hpbw q`. -/
theorem mem_totalDegLeSubmodule_totalDegBound (hpbw : HasPBWBasis R a b c)
    (q : QuadraticSkewAlgebra R a b c) :
    q ∈ totalDegLeSubmodule hpbw (totalDegBound hpbw q) :=
  fun _ _ hmn ↦ gamma_eq_zero_of_totalDegBound_lt hpbw hmn

/-- Multiplicativity of the total-degree filtration: $F_{d_1} \cdot F_{d_2} \subseteq F_{d_1 + d_2}$
for every PBW quadratic algebra $Q(a, b, c)$. -/
theorem totalDegLeSubmodule_mul_mem (hpbw : HasPBWBasis R a b c) {d₁ d₂ : ℕ}
    {u v : QuadraticSkewAlgebra R a b c}
    (hu : u ∈ totalDegLeSubmodule hpbw d₁) (hv : v ∈ totalDegLeSubmodule hpbw d₂) :
    u * v ∈ totalDegLeSubmodule hpbw (d₁ + d₂) := by
  rw [← repr_sum_eq hpbw u, ← repr_sum_eq hpbw v, Finset.sum_mul]
  refine Submodule.sum_mem _ fun ⟨i, j⟩ hij ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun ⟨k, l⟩ hkl ↦ ?_
  have hij_le : i + j ≤ d₁ := by
    by_contra hlt
    have hz : gamma hpbw i j u = 0 := hu i j (Nat.lt_of_not_ge hlt)
    rw [gamma_apply] at hz
    exact Finsupp.mem_support_iff.mp hij hz
  have hkl_le : k + l ≤ d₂ := by
    by_contra hlt
    have hz : gamma hpbw k l v = 0 := hv k l (Nat.lt_of_not_ge hlt)
    rw [gamma_apply] at hz
    exact Finsupp.mem_support_iff.mp hkl hz
  rw [smul_mul_assoc, mul_smul_comm, pbwBasis_apply, pbwBasis_apply]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  have hprod :
      (x R a b c ^ i * y R a b c ^ j) * (x R a b c ^ k * y R a b c ^ l) ∈
        totalDegSubmodule R a b c ((i + j) + (k + l)) :=
    totalDegSubmodule_mul_mem a b c
      (x_pow_mul_y_pow_mem_totalDegSubmodule a b c i j)
      (x_pow_mul_y_pow_mem_totalDegSubmodule a b c k l)
  exact totalDegLeSubmodule_mono hpbw (Nat.add_le_add hij_le hkl_le)
    (totalDegSubmodule_le_totalDegLeSubmodule hpbw ((i + j) + (k + l)) hprod)

/-- Power bound for the total-degree filtration: if $u \in F_d$, then $u^k \in F_{k d}$ for all
$k \in \mathbb{N}$. -/
theorem totalDegLeSubmodule_pow_mem (hpbw : HasPBWBasis R a b c) {d : ℕ}
    {u : QuadraticSkewAlgebra R a b c} (hu : u ∈ totalDegLeSubmodule hpbw d) (k : ℕ) :
    u ^ k ∈ totalDegLeSubmodule hpbw (k * d) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact one_mem_totalDegLeSubmodule_zero hpbw
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact totalDegLeSubmodule_mul_mem hpbw ih hu

/-- Every element in $F_d Q(a, b, c)$ has $y$-degree at most $d$. -/
theorem yDeg_le_of_mem_totalDegLeSubmodule (hpbw : HasPBWBasis R a b c) {d : ℕ}
    {q : QuadraticSkewAlgebra R a b c} (hq : q ∈ totalDegLeSubmodule hpbw d) :
    yDeg hpbw q ≤ d := by
  refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
  ext i
  rw [coeff_yCoeff, Polynomial.coeff_zero]
  exact hq i j (by omega)

/-- For all $u, v \in Q(a, b, c)$, the $y$-degree of $u v$ is bounded by the sum of their total
degrees. -/
theorem yDeg_mul_le_totalDegBound (hpbw : HasPBWBasis R a b c)
    (u v : QuadraticSkewAlgebra R a b c) :
    yDeg hpbw (u * v) ≤ totalDegBound hpbw u + totalDegBound hpbw v :=
  yDeg_le_of_mem_totalDegLeSubmodule hpbw
    (totalDegLeSubmodule_mul_mem hpbw
      (mem_totalDegLeSubmodule_totalDegBound hpbw u)
      (mem_totalDegLeSubmodule_totalDegBound hpbw v))

/-- For every $u \in Q(a, b, c)$ and $k \in \mathbb{N}$, the $y$-degree of $u^k$ is at most
$k \cdot \mathrm{totalDegBound}(u)$. -/
theorem yDeg_pow_le_totalDegBound (hpbw : HasPBWBasis R a b c)
    (u : QuadraticSkewAlgebra R a b c) (k : ℕ) :
    yDeg hpbw (u ^ k) ≤ k * totalDegBound hpbw u :=
  yDeg_le_of_mem_totalDegLeSubmodule hpbw
    (totalDegLeSubmodule_pow_mem hpbw (mem_totalDegLeSubmodule_totalDegBound hpbw u) k)

/-- Combined $y$-degree bound for ordered products $f^i g^j$ in $Q(a, b, c)$. -/
theorem yDeg_pow_mul_pow_le_totalDegBound (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (i j : ℕ) :
    yDeg hpbw (f ^ i * g ^ j) ≤
      i * totalDegBound hpbw f + j * totalDegBound hpbw g :=
  yDeg_le_of_mem_totalDegLeSubmodule hpbw
    (totalDegLeSubmodule_mul_mem hpbw
      (totalDegLeSubmodule_pow_mem hpbw (mem_totalDegLeSubmodule_totalDegBound hpbw f) i)
      (totalDegLeSubmodule_pow_mem hpbw (mem_totalDegLeSubmodule_totalDegBound hpbw g) j))

end TotalDegFiltration

/-! ### Bivariate evaluation over $R[x]$ and existence of nonzero annihilating polynomials -/

section XPolyBurchnallChaundy

variable (R : Type*) [CommRing R] (a b c : R)

/-- Ordered bivariate evaluation `R`-linear map $R[x][s, t] \to Q(a, b, c)$ sending each monomial
$p(x) s^{d_0} t^{d_1}$ to $p(x) (f^{d_0} g^{d_1})$. -/
def evalBivarXPoly (f g : QuadraticSkewAlgebra R a b c) :
    MvPolynomial (Fin 2) R[X] →ₗ[R] QuadraticSkewAlgebra R a b c :=
  (Finsupp.lsum R fun d : Fin 2 →₀ ℕ ↦
    (LinearMap.mulRight R (f ^ d 0 * g ^ d 1)).comp
      (xAlgHom R a b c).toLinearMap).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem evalBivarXPoly_def (f g : QuadraticSkewAlgebra R a b c) :
    evalBivarXPoly R a b c f g =
      (Finsupp.lsum R fun d : Fin 2 →₀ ℕ ↦
        (LinearMap.mulRight R (f ^ d 0 * g ^ d 1)).comp
          (xAlgHom R a b c).toLinearMap).comp
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := by
  rfl

variable {R a b c}

@[simp, grind =]
theorem evalBivarXPoly_monomial (f g : QuadraticSkewAlgebra R a b c)
    (d : Fin 2 →₀ ℕ) (p : R[X]) :
    evalBivarXPoly R a b c f g (MvPolynomial.monomial d p) =
      xAlgHom R a b c p * (f ^ d 0 * g ^ d 1) := by
  simp only [evalBivarXPoly_def, ← MvPolynomial.single_eq_monomial, LinearMap.comp_apply,
    LinearEquiv.coe_coe, AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.lsum_single, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]

@[simp, grind =]
theorem evalBivarXPoly_C (f g : QuadraticSkewAlgebra R a b c) (p : R[X]) :
    evalBivarXPoly R a b c f g (MvPolynomial.C p) = xAlgHom R a b c p := by
  simp only [MvPolynomial.C_apply, evalBivarXPoly_monomial, Finsupp.zero_apply, pow_zero, mul_one]

@[simp, grind =]
theorem evalBivarXPoly_X_zero (f g : QuadraticSkewAlgebra R a b c) :
    evalBivarXPoly R a b c f g (MvPolynomial.X 0) = f := by
  rw [MvPolynomial.X, evalBivarXPoly_monomial, map_one, one_mul, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), pow_one, pow_zero, mul_one]

@[simp, grind =]
theorem evalBivarXPoly_X_one (f g : QuadraticSkewAlgebra R a b c) :
    evalBivarXPoly R a b c f g (MvPolynomial.X 1) = g := by
  rw [MvPolynomial.X, evalBivarXPoly_monomial, map_one, one_mul,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, pow_zero, pow_one, one_mul]

/-- Left $R[x]$-linearity of `evalBivarXPoly`: multiplying $F \in R[x][s, t]$ on the left by
$p(x) \in R[x]$ multiplies its evaluation on the left by `xAlgHom R a b c p`. -/
theorem evalBivarXPoly_C_mul (f g : QuadraticSkewAlgebra R a b c)
    (p : R[X]) (F : MvPolynomial (Fin 2) R[X]) :
    evalBivarXPoly R a b c f g (MvPolynomial.C p * F) =
      xAlgHom R a b c p * evalBivarXPoly R a b c f g F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d q =>
    rw [MvPolynomial.C_mul_monomial, evalBivarXPoly_monomial, evalBivarXPoly_monomial, map_mul,
      mul_assoc]
  | add F₁ F₂ h₁ h₂ =>
    rw [mul_add, map_add, map_add, mul_add, h₁, h₂]

/-- On constant-$x$ polynomials in $R[s, t]$, `evalBivarXPoly` agrees with `evalBivar`. -/
theorem evalBivarXPoly_map_C {f g : QuadraticSkewAlgebra R a b c} (hfg : Commute f g)
    (G : MvPolynomial (Fin 2) R) :
    evalBivarXPoly R a b c f g (MvPolynomial.map Polynomial.C G) =
      evalBivar f g hfg G := by
  induction G using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [MvPolynomial.map_monomial, evalBivarXPoly_monomial, xAlgHom_C, evalBivar_monomial,
      Algebra.smul_def]
  | add G₁ G₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]

/-- When $f$ and $g$ commute, multiplying a monomial in $R[x][s, t]$ by a pure $(s, t)$-monomial
factors out $f^{d_0} g^{d_1}$ on the right of `evalBivarXPoly`. -/
theorem evalBivarXPoly_monomial_mul {f g : QuadraticSkewAlgebra R a b c} (hfg : Commute f g)
    (d₁ d₂ : Fin 2 →₀ ℕ) (p : R[X]) :
    evalBivarXPoly R a b c f g
        (MvPolynomial.monomial d₁ p * MvPolynomial.monomial d₂ 1) =
      evalBivarXPoly R a b c f g (MvPolynomial.monomial d₁ p) * (f ^ d₂ 0 * g ^ d₂ 1) := by
  have hcomm : g ^ d₁ 1 * f ^ d₂ 0 = f ^ d₂ 0 * g ^ d₁ 1 :=
    ((hfg.symm.pow_left (d₁ 1)).pow_right (d₂ 0)).eq
  rw [MvPolynomial.monomial_mul_monomial, mul_one, evalBivarXPoly_monomial, evalBivarXPoly_monomial,
    Finsupp.add_apply, Finsupp.add_apply, pow_add, pow_add]
  calc
    xAlgHom R a b c p * ((f ^ d₁ 0 * f ^ d₂ 0) * (g ^ d₁ 1 * g ^ d₂ 1))
        = xAlgHom R a b c p * (f ^ d₁ 0 * (f ^ d₂ 0 * g ^ d₁ 1) * g ^ d₂ 1) := by
            simp only [mul_assoc]
    _ = xAlgHom R a b c p * (f ^ d₁ 0 * (g ^ d₁ 1 * f ^ d₂ 0) * g ^ d₂ 1) := by
            rw [← hcomm]
    _ = (xAlgHom R a b c p * (f ^ d₁ 0 * g ^ d₁ 1)) * (f ^ d₂ 0 * g ^ d₂ 1) := by
            simp only [mul_assoc]

/-- Right $R[s, t]$-equivariance of `evalBivarXPoly` for a commuting pair $(f, g)$: multiplying
$F \in R[x][s, t]$ by $G(s, t) \in R[s, t]$ multiplies its evaluation on the right by $G(f, g)$. -/
theorem evalBivarXPoly_comm_factor {f g : QuadraticSkewAlgebra R a b c} (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R[X]) (G : MvPolynomial (Fin 2) R) :
    evalBivarXPoly R a b c f g (F * MvPolynomial.map Polynomial.C G) =
      evalBivarXPoly R a b c f g F * evalBivar f g hfg G := by
  induction F using MvPolynomial.induction_on' with
  | monomial d₁ p =>
    induction G using MvPolynomial.induction_on' with
    | monomial d₂ r =>
      have hmon :
          MvPolynomial.monomial d₁ p * MvPolynomial.map Polynomial.C (MvPolynomial.monomial d₂ r) =
            r • (MvPolynomial.monomial d₁ p * MvPolynomial.monomial d₂ 1) := by
        rw [MvPolynomial.map_monomial, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, mul_comm p, ← Polynomial.smul_eq_C_mul,
          MvPolynomial.smul_monomial]
      rw [hmon, map_smul, evalBivarXPoly_monomial_mul hfg, evalBivar_monomial, mul_smul_comm]
    | add G₁ G₂ hG₁ hG₂ =>
      rw [map_add, mul_add, map_add, map_add, mul_add, hG₁, hG₂]
  | add F₁ F₂ hF₁ hF₂ =>
    rw [add_mul, map_add, map_add, add_mul, hF₁, hF₂]

/-- Swapping the indeterminates $(s, t)$ in $F \in R[x][s, t]$ and evaluating at $(g, f)$ agrees
with evaluating $F$ at $(f, g)$ whenever $f$ and $g$ commute. -/
theorem evalBivarXPoly_rename_swap {f g : QuadraticSkewAlgebra R a b c} (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R[X]) :
    evalBivarXPoly R a b c g f (MvPolynomial.rename (Equiv.swap 0 1) F) =
      evalBivarXPoly R a b c f g F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d p =>
    rw [MvPolynomial.rename_monomial, evalBivarXPoly_monomial, evalBivarXPoly_monomial]
    have hd0 : d.mapDomain (Equiv.swap (0 : Fin 2) 1) 0 = d 1 := by simp
    have hd1 : d.mapDomain (Equiv.swap (0 : Fin 2) 1) 1 = d 0 := by simp
    rw [hd0, hd1, ((hfg.pow_left (d 0)).pow_right (d 1)).symm.eq]
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]

variable (R a b c) in
private def xPolyToStPolyLinear :
    MvPolynomial (Fin 2) R[X] →ₗ[R] StPoly R a b c :=
  (Finsupp.lsum R fun d : Fin 2 →₀ ℕ ↦
    (LinearMap.mulRight R
      (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
        (varS R ^ d 0 * varT R ^ d 1))).comp
      ((stEmbed R a b c).comp (xAlgHom R a b c)).toLinearMap).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem xPolyToStPolyLinear_monomial (d : Fin 2 →₀ ℕ) (p : R[X]) :
    xPolyToStPolyLinear R a b c (MvPolynomial.monomial d p) =
      stEmbed R a b c (xAlgHom R a b c p) *
        algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R ^ d 0 * varT R ^ d 1) := by
  simp only [xPolyToStPolyLinear, ← MvPolynomial.single_eq_monomial, LinearMap.comp_apply,
    LinearEquiv.coe_coe, AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.lsum_single, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]

variable (R a b c) in
/-- Canonical `R`-algebra embedding $R[x][s, t] \hookrightarrow Q_{R[s, t]}(a, b, c)$ mapping
coefficients in $R[x]$ via `stEmbed ∘ xAlgHom` and $(X_0, X_1)$ to the central indeterminates
$(s, t)$. -/
def xPolyToStPoly : MvPolynomial (Fin 2) R[X] →ₐ[R] StPoly R a b c :=
  AlgHom.ofLinearMap (xPolyToStPolyLinear R a b c)
    (by
      have h1 : (1 : MvPolynomial (Fin 2) R[X]) = MvPolynomial.monomial 0 1 := rfl
      rw [h1, xPolyToStPolyLinear_monomial]
      simp)
    (fun F₁ F₂ ↦ by
      induction F₁ using MvPolynomial.induction_on' with
      | monomial d₁ p₁ =>
        induction F₂ using MvPolynomial.induction_on' with
        | monomial d₂ p₂ =>
          rw [MvPolynomial.monomial_mul_monomial, xPolyToStPolyLinear_monomial,
            xPolyToStPolyLinear_monomial, xPolyToStPolyLinear_monomial, Finsupp.add_apply,
            Finsupp.add_apply, pow_add, pow_add, map_mul, map_mul]
          have hst :
              (varS R ^ d₁ 0 * varS R ^ d₂ 0) * (varT R ^ d₁ 1 * varT R ^ d₂ 1) =
                (varS R ^ d₁ 0 * varT R ^ d₁ 1) * (varS R ^ d₂ 0 * varT R ^ d₂ 1) := by
            ring
          rw [hst, map_mul]
          have hcomm :=
            (stAlgebraMap_commute (varS R ^ d₁ 0 * varT R ^ d₁ 1)
              (stEmbed R a b c (xAlgHom R a b c p₂))).eq
          calc
            (stEmbed R a b c (xAlgHom R a b c p₁) * stEmbed R a b c (xAlgHom R a b c p₂)) *
                (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                    (varS R ^ d₁ 0 * varT R ^ d₁ 1) *
                  algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                    (varS R ^ d₂ 0 * varT R ^ d₂ 1))
                = stEmbed R a b c (xAlgHom R a b c p₁) *
                    (stEmbed R a b c (xAlgHom R a b c p₂) *
                      algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                        (varS R ^ d₁ 0 * varT R ^ d₁ 1)) *
                    algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                      (varS R ^ d₂ 0 * varT R ^ d₂ 1) := by
                  simp only [mul_assoc]
            _ = stEmbed R a b c (xAlgHom R a b c p₁) *
                    (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                        (varS R ^ d₁ 0 * varT R ^ d₁ 1) *
                      stEmbed R a b c (xAlgHom R a b c p₂)) *
                    algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                      (varS R ^ d₂ 0 * varT R ^ d₂ 1) := by
                  rw [← hcomm]
            _ = (stEmbed R a b c (xAlgHom R a b c p₁) *
                    algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                      (varS R ^ d₁ 0 * varT R ^ d₁ 1)) *
                  (stEmbed R a b c (xAlgHom R a b c p₂) *
                    algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c)
                      (varS R ^ d₂ 0 * varT R ^ d₂ 1)) := by
                  simp only [mul_assoc]
        | add G₁ G₂ hG₁ hG₂ =>
          rw [mul_add, map_add, map_add, mul_add, hG₁, hG₂]
      | add F₁₁ F₁₂ h₁ h₂ =>
        rw [add_mul, map_add, map_add, add_mul, h₁, h₂])

theorem xPolyToStPoly_monomial (d : Fin 2 →₀ ℕ) (p : R[X]) :
    xPolyToStPoly R a b c (MvPolynomial.monomial d p) =
      stEmbed R a b c (xAlgHom R a b c p) *
        algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R ^ d 0 * varT R ^ d 1) :=
  xPolyToStPolyLinear_monomial d p

@[simp, grind =]
theorem xPolyToStPoly_C (p : R[X]) :
    xPolyToStPoly R a b c (MvPolynomial.C p) = stEmbed R a b c (xAlgHom R a b c p) := by
  have hCp : (MvPolynomial.C p : MvPolynomial (Fin 2) R[X]) = MvPolynomial.monomial 0 p :=
    MvPolynomial.C_apply
  have h0 : (0 : Fin 2 →₀ ℕ) 0 = 0 := rfl
  have h1 : (0 : Fin 2 →₀ ℕ) 1 = 0 := rfl
  rw [hCp, xPolyToStPoly_monomial, h0, h1, pow_zero, pow_zero, mul_one, map_one, mul_one]

@[simp, grind =]
theorem xPolyToStPoly_X_zero :
    xPolyToStPoly R a b c (MvPolynomial.X 0) =
      algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R) := by
  rw [MvPolynomial.X, xPolyToStPoly_monomial, map_one, map_one, one_mul, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), pow_one, pow_zero, mul_one]

@[simp, grind =]
theorem xPolyToStPoly_X_one :
    xPolyToStPoly R a b c (MvPolynomial.X 1) =
      algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varT R) := by
  rw [MvPolynomial.X, xPolyToStPoly_monomial, map_one, map_one, one_mul,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, pow_zero, pow_one, one_mul]

/-- Every element in the image of `xPolyToStPoly` has $y$-degree zero in `StPoly R a b c`. -/
@[grind =]
theorem yDeg_xPolyToStPoly (hpbw : HasPBWBasis R a b c) (F : MvPolynomial (Fin 2) R[X]) :
    yDeg (hasPBWBasis_stPoly hpbw) (xPolyToStPoly R a b c F) = 0 := by
  rw [← Nat.le_zero]
  refine yDeg_le_of_yCoeff_eq_zero (hasPBWBasis_stPoly hpbw) fun j hj ↦ ?_
  induction F using MvPolynomial.induction_on' with
  | monomial d p =>
    have hj0 : j ≠ 0 := by omega
    rw [xPolyToStPoly_monomial, ← (stAlgebraMap_commute _ _).eq, ← Algebra.smul_def, map_smul,
      yCoeff_stEmbed hpbw, yCoeff_xAlgHom]
    simp only [hj0, ↓reduceIte, Polynomial.map_zero, smul_zero]
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, add_zero]

/-- Right evaluation on `StPoly R a b c` restricted to `xPolyToStPoly` equals `evalBivarXPoly`. -/
@[simp]
theorem evalSt_xPolyToStPoly (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (F : MvPolynomial (Fin 2) R[X]) :
    evalSt hpbw f g hfg (xPolyToStPoly R a b c F) =
      evalBivarXPoly R a b c f g F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d p =>
    rw [xPolyToStPoly_monomial, evalSt_stEmbed_mul_algebraMap, map_mul, map_pow, map_pow,
      evalBivar_varS, evalBivar_varT, evalBivarXPoly_monomial]
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]

private def bivarExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private theorem bivarExp_zero (i j : ℕ) : bivarExp i j 0 = i := by
  rw [bivarExp, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide),
    add_zero]

private theorem bivarExp_one (i j : ℕ) : bivarExp i j 1 = j := by
  rw [bivarExp, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
    zero_add]

private theorem eq_bivarExp (d : Fin 2 →₀ ℕ) : d = bivarExp (d 0) (d 1) := by
  ext k
  fin_cases k
  · exact (bivarExp_zero _ _).symm
  · exact (bivarExp_one _ _).symm

private theorem bivarExp_inj {i₁ j₁ i₂ j₂ : ℕ}
    (h : bivarExp i₁ j₁ = bivarExp i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨by simpa only [bivarExp_zero] using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h,
    by simpa only [bivarExp_one] using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h⟩

private theorem varS_pow_mul_varT_pow_eq_monomial (i j : ℕ) :
    varS R ^ i * varT R ^ j = MvPolynomial.monomial (bivarExp i j) 1 := by
  rw [varS_def, varT_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, bivarExp]

private theorem coeff_yCoeff_zero_xPolyToStPoly (hpbw : HasPBWBasis R a b c)
    (F : MvPolynomial (Fin 2) R[X]) (m : ℕ) (d₀ : Fin 2 →₀ ℕ) :
    ((yCoeff (hasPBWBasis_stPoly hpbw) 0 (xPolyToStPoly R a b c F)).coeff m).coeff d₀ =
      (F.coeff d₀).coeff m := by
  induction F using MvPolynomial.induction_on' with
  | monomial d p =>
    rw [xPolyToStPoly_monomial, ← (stAlgebraMap_commute _ _).eq, ← Algebra.smul_def, map_smul,
      yCoeff_stEmbed hpbw, yCoeff_xAlgHom, varS_pow_mul_varT_pow_eq_monomial, ← eq_bivarExp d]
    simp only [↓reduceIte, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, smul_eq_mul,
      MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, add_zero, one_mul,
      MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁,
      h₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add]

/-- Under a PBW basis, the embedding `xPolyToStPoly : R[x][s, t] →ₐ[R] StPoly R a b c` is
injective. -/
theorem xPolyToStPoly_injective (hpbw : HasPBWBasis R a b c) :
    Function.Injective (xPolyToStPoly R a b c) := by
  refine (injective_iff_map_eq_zero (xPolyToStPoly R a b c)).mpr fun F hF ↦ ?_
  apply AddMonoidAlgebra.ext
  ext d₀ m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero,
    ← coeff_yCoeff_zero_xPolyToStPoly hpbw F m d₀, hF, map_zero, Polynomial.coeff_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end XPolyBurchnallChaundy

section XPolyExistence

variable {R : Type*} [CommRing R] [Nontrivial R] {a b c : R}

/-- Degree-bounded Burchnall-Chaundy theorem over $R[x]$: for any commuting pair
$f, g \in Q(a, b, c)$ over a nontrivial commutative ring `R`, setting
$N = \mathrm{totalDegBound}(f) + \mathrm{totalDegBound}(g) + 1$, there exists a nonzero bivariate
polynomial $F(s, t) \in R[x][s, t]$ of partial degrees at most $N$ and total degree at most $2 N$
that annihilates $(f, g)$ and generates a right $R[s, t]$-annihilator ideal. -/
theorem burchnall_chaundy_exists_nonzero_bounded
    (hpbw : HasPBWBasis R a b c) (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    let N := totalDegBound hpbw f + totalDegBound hpbw g + 1
    ∃ F : MvPolynomial (Fin 2) R[X],
      F ≠ 0 ∧
        evalBivarXPoly R a b c f g F = 0 ∧
        (∀ d ∈ F.support, d 0 ≤ N ∧ d 1 ≤ N) ∧
        F.totalDegree ≤ 2 * N ∧
        ∀ G : MvPolynomial (Fin 2) R,
          evalBivarXPoly R a b c f g (F * MvPolynomial.map Polynomial.C G) = 0 := by
  classical
  let D := totalDegBound hpbw f + totalDegBound hpbw g
  let N := D + 1
  let M := N * D
  let Φ : (Fin (N + 1) × Fin (N + 1) → R[X]) →ₗ[R[X]] (Fin (M + 1) → R[X]) :=
    { toFun := fun coeff k ↦
        ∑ ij : Fin (N + 1) × Fin (N + 1),
          coeff ij * yCoeff hpbw k.1 (f ^ ij.1.1 * g ^ ij.2.1)
      map_add' := fun c₁ c₂ ↦ by
        ext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun p coeff ↦ by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hcard := card_le_of_injective R[X] Φ hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hgt : M + 1 < (N + 1) * (N + 1) := by
      change (D + 1) * D + 1 < (D + 1 + 1) * (D + 1 + 1)
      have hexp : (D + 1 + 1) * (D + 1 + 1) = (D + 1) * D + 1 + (3 * D + 3) := by ring
      omega
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨c₁, c₂, hΦeq, hc_ne⟩
  let coeff : Fin (N + 1) × Fin (N + 1) → R[X] := c₁ - c₂
  have hcoeff_ne : coeff ≠ 0 := sub_ne_zero.mpr hc_ne
  have hΦzero : Φ coeff = 0 := by
    rw [map_sub, hΦeq, sub_self]
  let F : MvPolynomial (Fin 2) R[X] :=
    ∑ ij : Fin (N + 1) × Fin (N + 1),
      MvPolynomial.monomial (bivarExp ij.1.1 ij.2.1) (coeff ij)
  have hF_coeff : ∀ i j (hi : i < N + 1) (hj : j < N + 1),
      F.coeff (bivarExp i j) = coeff (⟨i, hi⟩, ⟨j, hj⟩) := by
    intro i j hi hj
    change (∑ ij : Fin (N + 1) × Fin (N + 1),
      MvPolynomial.monomial (bivarExp ij.1.1 ij.2.1) (coeff ij)).coeff (bivarExp i j) = _
    rw [AddMonoidAlgebra.coeff_sum, ← Finsupp.lapply_apply (R := R[X]), map_sum,
      Finset.sum_eq_single ((⟨i, hi⟩ : Fin (N + 1)), (⟨j, hj⟩ : Fin (N + 1)))]
    · simp only [Finsupp.lapply_apply, MvPolynomial.coeff_monomial, ↓reduceIte]
    · rintro ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ _ hne
      simp only [Finsupp.lapply_apply, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · rcases bivarExp_inj heq with ⟨rfl, rfl⟩
        exact absurd rfl hne
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hF_ne : F ≠ 0 := by
    obtain ⟨⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩, hij₀⟩ := Function.ne_iff.mp hcoeff_ne
    intro hF0
    have hc0 := hF_coeff i₀ j₀ hi₀ hj₀
    rw [hF0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
    exact hij₀ hc0.symm
  have hydeg_le : ∀ ij : Fin (N + 1) × Fin (N + 1),
      yDeg hpbw (f ^ ij.1.1 * g ^ ij.2.1) ≤ M := by
    intro ij
    have hi : ij.1.1 ≤ N := Nat.le_of_lt_succ ij.1.isLt
    have hj : ij.2.1 ≤ N := Nat.le_of_lt_succ ij.2.isLt
    calc
      yDeg hpbw (f ^ ij.1.1 * g ^ ij.2.1)
          ≤ ij.1.1 * totalDegBound hpbw f + ij.2.1 * totalDegBound hpbw g :=
            yDeg_pow_mul_pow_le_totalDegBound hpbw f g ij.1.1 ij.2.1
      _ ≤ N * totalDegBound hpbw f + N * totalDegBound hpbw g :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hj)
      _ = M := (Nat.mul_add N _ _).symm
  have heval_zero : evalBivarXPoly R a b c f g F = 0 := by
    rw [show F = ∑ ij : Fin (N + 1) × Fin (N + 1),
      MvPolynomial.monomial (bivarExp ij.1.1 ij.2.1) (coeff ij) from rfl, map_sum]
    simp_rw [evalBivarXPoly_monomial, bivarExp_zero, bivarExp_one]
    rw [eq_iff_yCoeff_eq hpbw]
    intro k
    rw [map_zero, map_sum]
    simp_rw [yCoeff_xAlgHom_mul]
    by_cases hk : k < M + 1
    · exact congrFun hΦzero ⟨k, hk⟩
    · refine Finset.sum_eq_zero fun ij _ ↦ ?_
      have hgt : yDeg hpbw (f ^ ij.1.1 * g ^ ij.2.1) < k :=
        lt_of_le_of_lt (hydeg_le ij) (by omega)
      rw [yCoeff_eq_zero_of_yDeg_lt hpbw hgt, mul_zero]
  have hsupp : ∀ d ∈ F.support, d 0 ≤ N ∧ d 1 ≤ N := by
    intro d hd
    have hd_ne : F.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hexists :
        ∃ ij : Fin (N + 1) × Fin (N + 1), bivarExp ij.1.1 ij.2.1 = d := by
      by_contra hnone
      push Not at hnone
      apply hd_ne
      change (∑ ij : Fin (N + 1) × Fin (N + 1),
        MvPolynomial.monomial (bivarExp ij.1.1 ij.2.1) (coeff ij)).coeff d = 0
      rw [AddMonoidAlgebra.coeff_sum, ← Finsupp.lapply_apply (R := R[X]), map_sum]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      have hne := hnone ij
      simp only [Finsupp.lapply_apply, MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    rcases hexists with ⟨ij, rfl⟩
    rw [bivarExp_zero, bivarExp_one]
    exact ⟨Nat.le_of_lt_succ ij.1.isLt, Nat.le_of_lt_succ ij.2.isLt⟩
  have htot : F.totalDegree ≤ 2 * N := by
    refine MvPolynomial.totalDegree_finsetSum_le fun ij _ ↦ ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hsum_le : (bivarExp ij.1.1 ij.2.1).sum (fun _ ↦ id) ≤ ij.1.1 + ij.2.1 := by
      rw [bivarExp]
      refine (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).le.trans ?_
      rw [Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      exact le_rfl
    have hi : ij.1.1 ≤ N := Nat.le_of_lt_succ ij.1.isLt
    have hj : ij.2.1 ≤ N := Nat.le_of_lt_succ ij.2.isLt
    omega
  refine ⟨F, hF_ne, heval_zero, hsupp, htot, fun G ↦ ?_⟩
  rw [evalBivarXPoly_comm_factor hfg, heval_zero, zero_mul]

/-- Unconditional Burchnall-Chaundy theorem over $R[x]$: for every commuting pair
$f, g \in Q(a, b, c)$ in a PBW quadratic algebra over a nontrivial commutative ring `R`, there
exists a nonzero bivariate polynomial $F(s, t) \in R[x][s, t]$ annihilating $(f, g)$. -/
theorem burchnall_chaundy_exists_nonzero
    (hpbw : HasPBWBasis R a b c) (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    ∃ F : MvPolynomial (Fin 2) R[X], F ≠ 0 ∧ evalBivarXPoly R a b c f g F = 0 := by
  obtain ⟨F, hF_ne, heval, -, -, -⟩ :=
    burchnall_chaundy_exists_nonzero_bounded hpbw f g hfg
  exact ⟨F, hF_ne, heval⟩

/-- Existence of a nonzero $y$-degree-zero annihilator in $Q_{R[s, t]}(a, b, c)$: for every
commuting pair $f, g \in Q(a, b, c)$ over a nontrivial commutative ring `R`, there exists a nonzero
element $P \in Q_{R[s, t]}(a, b, c)$ with $\deg_y P = 0$ whose right evaluation at $(f, g)$
vanishes. -/
theorem burchnall_chaundy_exists_nonzero_stPoly (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    ∃ P : StPoly R a b c, P ≠ 0 ∧ yDeg (hasPBWBasis_stPoly hpbw) P = 0 ∧
      evalSt hpbw f g hfg P = 0 := by
  obtain ⟨F, hF_ne, heval⟩ := burchnall_chaundy_exists_nonzero hpbw f g hfg
  refine ⟨xPolyToStPoly R a b c F, ?_, yDeg_xPolyToStPoly hpbw F, ?_⟩
  · intro hP0
    exact hF_ne (xPolyToStPoly_injective hpbw (hP0.trans (map_zero _).symm))
  · rw [evalSt_xPolyToStPoly, heval]

end XPolyExistence

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023
