module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Seidel Arrays, Formal Partial Differential Equation, and Parity Splitting

This module formalizes the bivariate exponential generating function calculus for Seidel arrays
and the differential operator $\mathscr{L} = \partial_x - \partial_y$ over any commutative
$\mathbb{Q}$-algebra $R$, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2411_16113.egf2D`: bivariate exponential generating series of arrays over `R`
  (paired with `PowerSeries.egf` from `PaperLib.Combinatorics.Analytic.GeneratingSeries`).
* `Papers.arxiv_2411_16113.diffOp`: the $R$-derivation $\partial_0 - \partial_1$ on
  `MvPowerSeries (Fin 2) R`, with PDE uniqueness `eq_of_diffOp_eq_two_smul`.
* `Papers.arxiv_2411_16113.evenPart`, `Papers.arxiv_2411_16113.oddPart`,
  `Papers.arxiv_2411_16113.IsEvenTotalDeg`: total-degree parity decomposition of bivariate
  formal power series and splitting of `formalExp (X 0 - X 1)` into `cosh` and `sinh`.
* `Papers.arxiv_2411_16113.seidel_eq_exp_mul_subst`: representation of Seidel arrays satisfying
  $a_{i+1,j} - a_{i,j+1} = 2 a_{i,j}$ as $e^{-2y} A(x+y)$.
* `Papers.arxiv_2411_16113.seidelEvenSeries`,
  `Papers.arxiv_2411_16113.seidel_symm_of_boundary`,
  `Papers.arxiv_2411_16113.seidel_symm`: symmetry factorization $e^{x-y} B(x+y)$ with even
  $B(x) = e^{-x} A(x)$ and parity decomposition into $\cosh(x-y) B(x+y)$ and $\sinh(x-y) B(x+y)$.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Lemma `\ref{l-3}` (a) (`L174-L180`, proof `L200-L208`): `seidel_eq_exp_mul_subst`,
    `diffOp`, `eq_of_diffOp_eq_two_smul`.
  * Lemma `\ref{l-3}` (b) (`L181-L196`, proof `L210-L211`): `seidelEvenSeries`,
    `seidel_symm`.
  * Remark (`L213`): `seidel_symm_of_boundary`.
  * Operator $\mathscr{L} = \partial_x - \partial_y$ and even/odd total-degree splitting used in
    Section 2 (`L234-L290`): `diffOp`, `evenPart`, `oddPart`, `evenPart_formalExp_X_sub_X`,
    `oddPart_formalExp_X_sub_X`, `subst_X_zero_cosh`, `subst_X_zero_sinh`,
    `subst_X_zero_subst_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_16113

open scoped Nat

private lemma hasSubst_X_zero {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) :=
  MvPowerSeries.HasSubst.X_zero (i := ())

private lemma hasSubst_zero_X {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) :=
  MvPowerSeries.HasSubst.zero_X (i := ())

private lemma hasSubst_X_add_X {R : Type*} [CommRing R] :
    PowerSeries.HasSubst
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

private lemma hasSubst_X_sub_X {R : Type*} [CommRing R] :
    PowerSeries.HasSubst
      (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

/-! ### Bivariate Exponential Generating Functions -/

section ExponentialGeneratingFunctions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Bivariate exponential generating power series $\sum_{i,j \ge 0} a_{i,j} \frac{x^i}{i!}
\frac{y^j}{j!}$ of a double sequence $a : \mathbb{N} \to \mathbb{N} \to R$. -/
noncomputable def egf2D (a : ℕ → ℕ → R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) * a (d 0) (d 1)

/-- Definitional formula for `egf2D`. -/
theorem egf2D_def (a : ℕ → ℕ → R) :
    egf2D a = fun d ↦ algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) * a (d 0) (d 1) :=
  (rfl)

/-- Coefficient extraction for `egf2D`. -/
@[simp, grind =]
theorem coeff_egf2D (a : ℕ → ℕ → R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (egf2D a) =
      algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) * a (d 0) (d 1) :=
  (rfl)

/-- Pointwise addition of double sequences commutes with `egf2D`. -/
theorem egf2D_add (a b : ℕ → ℕ → R) :
    egf2D (fun i j ↦ a i j + b i j) = egf2D a + egf2D b := by
  ext d
  simp only [coeff_egf2D, map_add, mul_add]

/-- Pointwise subtraction of double sequences commutes with `egf2D`. -/
theorem egf2D_sub (a b : ℕ → ℕ → R) :
    egf2D (fun i j ↦ a i j - b i j) = egf2D a - egf2D b := by
  ext d
  simp only [coeff_egf2D, map_sub, mul_sub]

/-- Pointwise scalar multiplication of a double sequence commutes with `egf2D`. -/
theorem egf2D_smul (r : R) (a : ℕ → ℕ → R) :
    egf2D (fun i j ↦ r * a i j) = r • egf2D a := by
  ext d
  simp only [coeff_egf2D, MvPowerSeries.coeff_smul]
  ring

/-- Differentiating `egf2D a` with respect to the first variable shifts the first index. -/
theorem pderiv_zero_egf2D (a : ℕ → ℕ → R) :
    MvPowerSeries.pderiv 0 (egf2D a) = egf2D (fun i j ↦ a (i + 1) j) := by
  ext d
  rw [MvPowerSeries.coeff_pderiv, coeff_egf2D, coeff_egf2D]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
  have hcast : ((d 0 : R) + 1) = algebraMap ℚ R ((d 0 + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  rw [hcast, mul_right_comm, ← map_mul]
  congr 2
  rw [Nat.factorial_succ (d 0)]
  push_cast
  have h1 : ((d 0 : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((d 0)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((d 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Differentiating `egf2D a` with respect to the second variable shifts the second index. -/
theorem pderiv_one_egf2D (a : ℕ → ℕ → R) :
    MvPowerSeries.pderiv 1 (egf2D a) = egf2D (fun i j ↦ a i (j + 1)) := by
  ext d
  rw [MvPowerSeries.coeff_pderiv, coeff_egf2D, coeff_egf2D]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  have hcast : ((d 1 : R) + 1) = algebraMap ℚ R ((d 1 + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast (algebraMap ℚ R),
      map_one (algebraMap ℚ R)]
  rw [hcast, mul_right_comm, ← map_mul]
  congr 2
  rw [Nat.factorial_succ (d 1)]
  push_cast
  have h1 : ((d 1 : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((d 0)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((d 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Specializing `egf2D a` at `(x, 0)` yields the univariate exponential generating series of the
`0`-th column `fun i ↦ a i 0`. -/
theorem subst_X_zero_egf2D (a : ℕ → ℕ → R) :
    MvPowerSeries.subst ![PowerSeries.X, 0] (egf2D a) = PowerSeries.egf (fun i ↦ a i 0) := by
  ext i
  rw [MvPowerSeries.coeff_subst_X_zero, coeff_egf2D, PowerSeries.coeff_egf]
  simp [Nat.factorial_zero]

/-- Specializing `egf2D a` at `(0, x)` yields the univariate exponential generating series of the
`0`-th row `fun j ↦ a 0 j`. -/
theorem subst_zero_X_egf2D (a : ℕ → ℕ → R) :
    MvPowerSeries.subst ![0, PowerSeries.X] (egf2D a) = PowerSeries.egf (fun j ↦ a 0 j) := by
  ext j
  rw [MvPowerSeries.coeff_subst_zero_X, coeff_egf2D, PowerSeries.coeff_egf]
  simp [Nat.factorial_zero]

end ExponentialGeneratingFunctions

/-! ### The Differential Operator `∂₀ - ∂₁` and PDE Uniqueness -/

section DifferentialOperator

/-- The difference of partial derivatives $\mathscr{L} = \partial_0 - \partial_1$ on bivariate
formal power series, packaged as an $R$-derivation. -/
noncomputable def diffOp {R : Type*} [CommRing R] :
    Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R) :=
  MvPowerSeries.pderiv 0 - MvPowerSeries.pderiv 1

/-- Definitional formula for `diffOp`. -/
theorem diffOp_def {R : Type*} [CommRing R] :
    (diffOp : Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R)) =
      MvPowerSeries.pderiv 0 - MvPowerSeries.pderiv 1 :=
  (rfl)

/-- Applying `diffOp` to a bivariate power series evaluates $\partial_0 f - \partial_1 f$. -/
@[simp, grind =]
theorem diffOp_apply {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 2) R) :
    diffOp f = MvPowerSeries.pderiv 0 f - MvPowerSeries.pderiv 1 f :=
  (rfl)

/-- Coefficient formula for `diffOp f`. -/
theorem coeff_diffOp {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (diffOp f) =
      MvPowerSeries.coeff (d + Finsupp.single 0 1) f * ((d 0 : R) + 1) -
        MvPowerSeries.coeff (d + Finsupp.single 1 1) f * ((d 1 : R) + 1) := by
  rw [diffOp_apply, map_sub, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]

/-- Any univariate power series evaluated at $X_0 + X_1$ is annihilated by `diffOp`. -/
theorem diffOp_subst_add {R : Type*} [CommRing R] (A : PowerSeries R) :
    diffOp (A.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) = 0 := by
  have hp0 :
      MvPowerSeries.pderiv 0 (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
        1 := by
    rw [map_add, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (by decide), add_zero]
  have hp1 :
      MvPowerSeries.pderiv 1 (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
        1 := by
    rw [map_add, MvPowerSeries.pderiv_X_of_ne (by decide), MvPowerSeries.pderiv_X_self, zero_add]
  rw [diffOp_apply, PowerSeries.pderiv_subst hasSubst_X_add_X,
    PowerSeries.pderiv_subst hasSubst_X_add_X, hp0, hp1, sub_self]

section OverRat

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Action of `diffOp` on a bivariate exponential generating series. -/
theorem diffOp_egf2D (a : ℕ → ℕ → R) :
    diffOp (egf2D a) = egf2D (fun i j ↦ a (i + 1) j - a i (j + 1)) := by
  rw [diffOp_apply, pderiv_zero_egf2D, pderiv_one_egf2D, egf2D_sub]

/-- Coefficient formula for `diffOp (egf2D a)`. -/
theorem coeff_diffOp_egf2D (a : ℕ → ℕ → R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (diffOp (egf2D a)) =
      algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) * (a (d 0 + 1) (d 1) - a (d 0) (d 1 + 1)) := by
  rw [diffOp_egf2D, coeff_egf2D]

/-- The formal exponential $e^{-2 X_1}$ satisfies $\mathscr{L}(e^{-2 X_1}) = 2 e^{-2 X_1}$. -/
theorem diffOp_formalExp_neg_two_mul :
    diffOp (MvPowerSeries.formalExp (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) =
      2 • MvPowerSeries.formalExp (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
  have hcc :
      MvPowerSeries.constantCoeff (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 0 := by
    simp
  have hp0 : MvPowerSeries.pderiv 0 (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 0 := by
    rw [map_zsmul, MvPowerSeries.pderiv_X_of_ne (by decide), smul_zero]
  have hp1 :
      MvPowerSeries.pderiv 1 (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = -2 • 1 := by
    rw [map_zsmul, MvPowerSeries.pderiv_X_self]
  rw [diffOp_apply, MvPowerSeries.pderiv_formalExp hcc 0, MvPowerSeries.pderiv_formalExp hcc 1,
    hp0, hp1, mul_zero, zero_sub, mul_smul_comm, mul_one, neg_smul, neg_neg, two_smul, two_smul]

private lemma eq_zero_of_diffOp_eq_two_smul {G : MvPowerSeries (Fin 2) R}
    (hdiff : diffOp G = 2 • G)
    (hinit : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) G = 0) :
    G = 0 := by
  have hcoeff : ∀ j i : ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) G = 0 := by
    intro j
    induction j with
    | zero =>
      intro i
      rw [Finsupp.single_zero, add_zero, ← MvPowerSeries.coeff_subst_X_zero, hinit, map_zero]
    | succ j ih =>
      intro i
      let d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
      have hd := congrArg (MvPowerSeries.coeff d) hdiff
      rw [coeff_diffOp, map_nsmul] at hd
      have hd0 : d + Finsupp.single 0 1 = Finsupp.single 0 (i + 1) + Finsupp.single 1 j := by
        ext s
        fin_cases s <;> simp [d]
      have hd1 : d + Finsupp.single 1 1 = Finsupp.single 0 i + Finsupp.single 1 (j + 1) := by
        ext s
        fin_cases s <;> simp [d]
      have hj : d 1 = j := by simp [d]
      rw [hd0, hd1, hj, ih (i + 1), ih i, zero_mul, zero_sub, smul_zero, neg_eq_zero] at hd
      have hmul := congrArg (· * algebraMap ℚ R (1 / ((j + 1 : ℕ) : ℚ))) hd
      rw [zero_mul, mul_assoc] at hmul
      have hunit : ((j : R) + 1) * algebraMap ℚ R (1 / ((j + 1 : ℕ) : ℚ)) = 1 := by
        have hcast : ((j : R) + 1) = algebraMap ℚ R ((j + 1 : ℕ) : ℚ) := by
          rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast (algebraMap ℚ R),
            map_one (algebraMap ℚ R)]
        rw [hcast, ← map_mul, mul_one_div_cancel (by positivity), map_one]
      rwa [hunit, mul_one] at hmul
  ext d
  have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext s
    fin_cases s <;> simp
  rw [hd, hcoeff (d 1) (d 0), map_zero]

/-- **PDE uniqueness**: two solutions $G_1, G_2$ of $\mathscr{L}(G) = 2 G$ that agree upon
setting the second variable to $0$ are equal. -/
theorem eq_of_diffOp_eq_two_smul {G₁ G₂ : MvPowerSeries (Fin 2) R}
    (h₁ : diffOp G₁ = 2 • G₁) (h₂ : diffOp G₂ = 2 • G₂)
    (hinit : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) G₁ =
      MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) G₂) :
    G₁ = G₂ := by
  apply sub_eq_zero.mp
  refine eq_zero_of_diffOp_eq_two_smul ?_ ?_
  · rw [map_sub, h₁, h₂, smul_sub]
  · rw [MvPowerSeries.subst_sub hasSubst_X_zero, hinit, sub_self]

end OverRat

end DifferentialOperator

/-! ### Even/Odd Total-Degree Splitting and Hyperbolic Evaluation -/

section ParitySplitting

section CommRing

variable {R : Type*} [CommRing R]

/-- Subseries of `f : MvPowerSeries (Fin 2) R` retaining terms of even total degree
`d 0 + d 1`. -/
noncomputable def evenPart (f : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ if Even (d 0 + d 1) then MvPowerSeries.coeff d f else 0

/-- Definitional formula for `evenPart`. -/
theorem evenPart_def (f : MvPowerSeries (Fin 2) R) :
    evenPart f = fun d ↦ if Even (d 0 + d 1) then MvPowerSeries.coeff d f else 0 :=
  (rfl)

/-- Coefficient extraction for `evenPart`. -/
@[simp, grind =]
theorem coeff_evenPart (f : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (evenPart f) =
      if Even (d 0 + d 1) then MvPowerSeries.coeff d f else 0 :=
  (rfl)

/-- Subseries of `f : MvPowerSeries (Fin 2) R` retaining terms of odd total degree `d 0 + d 1`. -/
noncomputable def oddPart (f : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ if Odd (d 0 + d 1) then MvPowerSeries.coeff d f else 0

/-- Definitional formula for `oddPart`. -/
theorem oddPart_def (f : MvPowerSeries (Fin 2) R) :
    oddPart f = fun d ↦ if Odd (d 0 + d 1) then MvPowerSeries.coeff d f else 0 :=
  (rfl)

/-- Coefficient extraction for `oddPart`. -/
@[simp, grind =]
theorem coeff_oddPart (f : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (oddPart f) =
      if Odd (d 0 + d 1) then MvPowerSeries.coeff d f else 0 :=
  (rfl)

/-- Predicate expressing that every nonzero term of `f : MvPowerSeries (Fin 2) R` has even total
degree `d 0 + d 1`. -/
def IsEvenTotalDeg (f : MvPowerSeries (Fin 2) R) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → MvPowerSeries.coeff d f = 0

/-- Definitional formula for `IsEvenTotalDeg`. -/
theorem isEvenTotalDeg_def :
    (IsEvenTotalDeg : MvPowerSeries (Fin 2) R → Prop) =
      fun f ↦ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → MvPowerSeries.coeff d f = 0 :=
  (rfl)

/-- Characterization of `IsEvenTotalDeg f`: every odd-total-degree coefficient of `f` vanishes. -/
@[simp]
theorem isEvenTotalDeg_iff (f : MvPowerSeries (Fin 2) R) :
    IsEvenTotalDeg f ↔ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → MvPowerSeries.coeff d f = 0 :=
  Iff.rfl

/-- Every bivariate formal power series splits as the sum of its even- and odd-total-degree
parts. -/
theorem evenPart_add_oddPart (f : MvPowerSeries (Fin 2) R) :
    evenPart f + oddPart f = f := by
  ext d
  simp only [map_add, coeff_evenPart, coeff_oddPart]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [ite_eq_left he, ite_eq_right (Nat.not_odd_iff_even.mpr he), add_zero]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ite_eq_left ho, zero_add]

/-- Taking the even total-degree part is additive. -/
theorem evenPart_add (f g : MvPowerSeries (Fin 2) R) :
    evenPart (f + g) = evenPart f + evenPart g := by
  ext d
  simp only [map_add, coeff_evenPart]
  split_ifs <;> simp

/-- Taking the odd total-degree part is additive. -/
theorem oddPart_add (f g : MvPowerSeries (Fin 2) R) :
    oddPart (f + g) = oddPart f + oddPart g := by
  ext d
  simp only [map_add, coeff_oddPart]
  split_ifs <;> simp

/-- A series of purely even total degree equals its even total-degree part. -/
theorem evenPart_eq_self_of_isEvenTotalDeg {f : MvPowerSeries (Fin 2) R}
    (hf : IsEvenTotalDeg f) : evenPart f = f := by
  ext d
  rw [coeff_evenPart]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [ite_eq_left he]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), hf d ho]

/-- A series of purely even total degree has vanishing odd total-degree part. -/
theorem oddPart_eq_zero_of_isEvenTotalDeg {f : MvPowerSeries (Fin 2) R}
    (hf : IsEvenTotalDeg f) : oddPart f = 0 := by
  ext d
  rw [coeff_oddPart, (MvPowerSeries.coeff d).map_zero]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
  · rw [ite_eq_left ho, hf d ho]

/-- Multiplying by a series of purely even total degree commutes with taking `evenPart`. -/
theorem evenPart_mul_of_isEvenTotalDeg (f : MvPowerSeries (Fin 2) R)
    {g : MvPowerSeries (Fin 2) R} (hg : IsEvenTotalDeg g) :
    evenPart (f * g) = evenPart f * g := by
  ext d
  rw [coeff_evenPart, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [ite_eq_left he]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_evenPart]
    rcases Nat.even_or_odd (p.2 0 + p.2 1) with he2 | ho2
    · have he1 : Even (p.1 0 + p.1 1) := by
        have hsum : (p.1 0 + p.1 1) + (p.2 0 + p.2 1) = d 0 + d 1 := by
          have h0 := DFunLike.congr_fun hp 0
          have h1 := DFunLike.congr_fun hp 1
          simp only [Finsupp.add_apply] at h0 h1
          omega
        exact (Nat.even_add.mp (hsum ▸ he)).mpr he2
      rw [ite_eq_left he1]
    · rw [hg p.2 ho2, mul_zero, mul_zero]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_evenPart]
    rcases Nat.even_or_odd (p.2 0 + p.2 1) with he2 | ho2
    · have ho1 : Odd (p.1 0 + p.1 1) := by
        have hsum : (p.1 0 + p.1 1) + (p.2 0 + p.2 1) = d 0 + d 1 := by
          have h0 := DFunLike.congr_fun hp 0
          have h1 := DFunLike.congr_fun hp 1
          simp only [Finsupp.add_apply] at h0 h1
          omega
        exact (Nat.odd_add.mp (hsum ▸ ho)).mpr he2
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho1), zero_mul]
    · rw [hg p.2 ho2, mul_zero]

/-- Multiplying by a series of purely even total degree commutes with taking `oddPart`. -/
theorem oddPart_mul_of_isEvenTotalDeg (f : MvPowerSeries (Fin 2) R)
    {g : MvPowerSeries (Fin 2) R} (hg : IsEvenTotalDeg g) :
    oddPart (f * g) = oddPart f * g := by
  have hsum : evenPart (f * g) + oddPart (f * g) = evenPart f * g + oddPart f * g := by
    rw [evenPart_add_oddPart, ← add_mul, evenPart_add_oddPart]
  rw [evenPart_mul_of_isEvenTotalDeg f hg] at hsum
  exact add_left_cancel hsum

/-- If a univariate formal power series $B(x)$ has only even-degree terms, then $B(x + y)$ has
purely even total degree. -/
theorem isEvenTotalDeg_subst_add_of_even {B : PowerSeries R}
    (hB : ∀ k, PowerSeries.coeff (2 * k + 1) B = 0) :
    IsEvenTotalDeg
      (B.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) := by
  intro d hd
  rw [PowerSeries.coeff_subst hasSubst_X_add_X, finsum_eq_single _ (d 0 + d 1)]
  · obtain ⟨k, hk⟩ := hd
    rw [hk, hB k, zero_smul]
  · intro n hn
    rw [MvPowerSeries.coeff_X_add_X_pow, ite_eq_right hn.symm, smul_zero]

private lemma degree_eq_one_of_mem_support_X_sub_X :
    ∀ d ∈ Function.support (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R),
      d.degree = 1 := by
  intro d hd
  have hd' : MvPowerSeries.coeff d
      (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ≠ 0 := hd
  rw [map_sub] at hd'
  by_cases h0 : MvPowerSeries.coeff d (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) = 0
  · rw [h0, zero_sub, neg_ne_zero] at hd'
    have hd1 : d = Finsupp.single 1 1 := by
      by_contra hne
      exact hd' (by simp [MvPowerSeries.coeff_X, hne])
    simp [hd1]
  · have hd0 : d = Finsupp.single 0 1 := by
      by_contra hne
      exact h0 (by simp [MvPowerSeries.coeff_X, hne])
    simp [hd0]

/-- Setting $y = 0$ in $B(x + y)$ recovers $B(x)$. -/
theorem subst_X_zero_subst_add (B : PowerSeries R) :
    MvPowerSeries.subst ![PowerSeries.X, 0]
      (B.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) = B := by
  rw [MvPowerSeries.subst_powerSeriesSubst hasSubst_X_zero hasSubst_X_add_X,
    MvPowerSeries.subst_add hasSubst_X_zero,
    MvPowerSeries.subst_X hasSubst_X_zero,
    MvPowerSeries.subst_X hasSubst_X_zero]
  simp [PowerSeries.X_subst]

/-- Setting $y = 0$ in $B(x - y)$ recovers $B(x)$. -/
theorem subst_X_zero_subst_sub (B : PowerSeries R) :
    MvPowerSeries.subst ![PowerSeries.X, 0]
      (B.subst (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) = B := by
  rw [MvPowerSeries.subst_powerSeriesSubst hasSubst_X_zero hasSubst_X_sub_X,
    MvPowerSeries.subst_sub hasSubst_X_zero,
    MvPowerSeries.subst_X hasSubst_X_zero,
    MvPowerSeries.subst_X hasSubst_X_zero]
  simp [PowerSeries.X_subst]

end CommRing

section OverRat

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma evenPart_eq_half_add_rescale (f : MvPowerSeries (Fin 2) R) :
    evenPart f = algebraMap ℚ R (1 / 2) •
      (f + MvPowerSeries.rescale (fun _ : Fin 2 ↦ (-1 : R)) f) := by
  ext d
  rw [coeff_evenPart, MvPowerSeries.coeff_smul, map_add, MvPowerSeries.coeff_rescale]
  have hprod : (d.prod fun _ m ↦ (-1 : R) ^ m) = (-1 : R) ^ (d 0 + d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, pow_add]
  rw [hprod]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [ite_eq_left he, he.neg_one_pow, one_mul, ← two_mul, ← mul_assoc,
      show algebraMap ℚ R (1 / 2) * (2 : R) = 1 from by
        rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num,
      one_mul]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow, neg_one_mul, add_neg_cancel,
      mul_zero]

private lemma oddPart_eq_half_sub_rescale (f : MvPowerSeries (Fin 2) R) :
    oddPart f = algebraMap ℚ R (1 / 2) •
      (f - MvPowerSeries.rescale (fun _ : Fin 2 ↦ (-1 : R)) f) := by
  ext d
  rw [coeff_oddPart, MvPowerSeries.coeff_smul, map_sub, MvPowerSeries.coeff_rescale]
  have hprod : (d.prod fun _ m ↦ (-1 : R) ^ m) = (-1 : R) ^ (d 0 + d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, pow_add]
  rw [hprod]
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), he.neg_one_pow, one_mul, sub_self, mul_zero]
  · rw [ite_eq_left ho, ho.neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_mul, ← mul_assoc,
      show algebraMap ℚ R (1 / 2) * (2 : R) = 1 from by
        rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num,
      one_mul]

/-- The even total-degree part of $e^{x - y}$ is $\cosh(x - y)$. -/
theorem evenPart_formalExp_X_sub_X :
    evenPart (MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) R)) =
      (PowerSeries.cosh R).subst
        (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
  have hlin := degree_eq_one_of_mem_support_X_sub_X (R := R)
  have hneg : MvPowerSeries.rescale (fun _ : Fin 2 ↦ (-1 : R))
      (MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1)) =
      (PowerSeries.evalNegHom (PowerSeries.exp R)).subst
        (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
    rw [MvPowerSeries.formalExp_def, PowerSeries.evalNegHom,
      PowerSeries.subst_rescale_of_degree_eq_one (-1 : R) _ hlin]
    rfl
  rw [evenPart_eq_half_add_rescale, hneg, MvPowerSeries.formalExp_def,
    PowerSeries.cosh_def, PowerSeries.subst_mul hasSubst_X_sub_X, PowerSeries.subst_C,
    PowerSeries.subst_add hasSubst_X_sub_X, MvPowerSeries.smul_eq_C_mul]

/-- The odd total-degree part of $e^{x - y}$ is $\sinh(x - y)$. -/
theorem oddPart_formalExp_X_sub_X :
    oddPart (MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) R)) =
      (PowerSeries.sinh R).subst
        (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
  have hlin := degree_eq_one_of_mem_support_X_sub_X (R := R)
  have hneg : MvPowerSeries.rescale (fun _ : Fin 2 ↦ (-1 : R))
      (MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1)) =
      (PowerSeries.evalNegHom (PowerSeries.exp R)).subst
        (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
    rw [MvPowerSeries.formalExp_def, PowerSeries.evalNegHom,
      PowerSeries.subst_rescale_of_degree_eq_one (-1 : R) _ hlin]
    rfl
  rw [oddPart_eq_half_sub_rescale, hneg, MvPowerSeries.formalExp_def,
    PowerSeries.sinh_def, PowerSeries.subst_mul hasSubst_X_sub_X, PowerSeries.subst_C,
    PowerSeries.subst_sub hasSubst_X_sub_X, MvPowerSeries.smul_eq_C_mul]

/-- Setting $y = 0$ in $\cosh(x - y)$ gives $\cosh(x)$. -/
theorem subst_X_zero_cosh :
    MvPowerSeries.subst ![PowerSeries.X, 0]
      ((PowerSeries.cosh R).subst
        (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) =
      PowerSeries.cosh R :=
  subst_X_zero_subst_sub (PowerSeries.cosh R)

/-- Setting $y = 0$ in $\sinh(x - y)$ gives $\sinh(x)$. -/
theorem subst_X_zero_sinh :
    MvPowerSeries.subst ![PowerSeries.X, 0]
      ((PowerSeries.sinh R).subst
        (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) =
      PowerSeries.sinh R :=
  subst_X_zero_subst_sub (PowerSeries.sinh R)

end OverRat

end ParitySplitting

/-! ### Seidel Array Lemmas -/

section SeidelLemmas

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Seidel array exponential factorization**: if $a : \mathbb{N} \to \mathbb{N} \to R$ satisfies
the Seidel recurrence $a_{i+1,j} - a_{i,j+1} = 2 a_{i,j}$ for all $i, j$, then its bivariate
exponential generating function factors as $e^{-2y} A(x + y)$ where
$A(x) = \sum_{i \ge 0} a_{i,0} x^i / i!$. -/
theorem seidel_eq_exp_mul_subst {a : ℕ → ℕ → R}
    (ha : ∀ i j, a (i + 1) j - a i (j + 1) = 2 * a i j) :
    egf2D a = MvPowerSeries.formalExp (-2 • MvPowerSeries.X 1) *
      (PowerSeries.egf (fun i ↦ a i 0)).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
  let A := PowerSeries.egf (fun i ↦ a i 0)
  let E : MvPowerSeries (Fin 2) R := MvPowerSeries.formalExp (-2 • MvPowerSeries.X 1)
  let S : MvPowerSeries (Fin 2) R :=
    A.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)
  have h1 : diffOp (egf2D a) = 2 • egf2D a := by
    rw [diffOp_egf2D]
    have hfun : (fun i j ↦ a (i + 1) j - a i (j + 1)) = fun i j ↦ (2 : R) * a i j := by
      funext i j
      exact ha i j
    rw [hfun, egf2D_smul, two_smul, two_smul]
  have h2 : diffOp (E * S) = 2 • (E * S) := by
    rw [Derivation.leibniz, diffOp_subst_add, diffOp_formalExp_neg_two_mul, smul_zero, zero_add,
      smul_eq_mul, two_smul, two_smul]
    change S * (E + E) = E * S + E * S
    ring
  have hinit : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) (egf2D a) =
      MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) (E * S) := by
    rw [subst_X_zero_egf2D, MvPowerSeries.subst_mul hasSubst_X_zero,
      subst_X_zero_subst_add]
    have hE : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) E = 1 := by
      have hcc :
          MvPowerSeries.constantCoeff (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 0 := by
        simp
      have hsub1 : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)
          (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 0 := by
        rw [← MvPowerSeries.substAlgHom_apply hasSubst_X_zero, map_zsmul,
          MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X hasSubst_X_zero]
        simp
      rw [MvPowerSeries.subst_formalExp hasSubst_X_zero (hcc ▸ IsNilpotent.zero),
        hsub1, MvPowerSeries.formalExp_zero]
    rw [hE, one_mul]
  exact eq_of_diffOp_eq_two_smul h1 h2 hinit

/-- The symmetric univariate generating series $B(x) = e^{-x} A(x)$ associated to a Seidel array,
where $A(x) = \sum_{i \ge 0} a_{i,0} x^i / i!$. -/
noncomputable def seidelEvenSeries (a : ℕ → ℕ → R) : PowerSeries R :=
  PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.egf (fun i ↦ a i 0)

/-- Definitional formula for `seidelEvenSeries`. -/
theorem seidelEvenSeries_def (a : ℕ → ℕ → R) :
    seidelEvenSeries a =
      PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.egf (fun i ↦ a i 0) :=
  (rfl)

/-- Multiplying `seidelEvenSeries a` by $e^x$ recovers the boundary generating series
$A(x) = \sum_{i \ge 0} a_{i,0} x^i / i!$. -/
theorem exp_mul_seidelEvenSeries (a : ℕ → ℕ → R) :
    PowerSeries.exp R * seidelEvenSeries a = PowerSeries.egf (fun i ↦ a i 0) := by
  rw [seidelEvenSeries_def, ← mul_assoc, PowerSeries.exp_mul_exp_neg_eq_one, one_mul]

omit [Algebra ℚ R] in
private lemma evalNegHom_evalNegHom (f : PowerSeries R) :
    PowerSeries.evalNegHom (PowerSeries.evalNegHom f) = f := by
  rw [PowerSeries.evalNegHom, PowerSeries.rescale_rescale, neg_mul_neg, one_mul,
    PowerSeries.rescale_one, RingHom.id_apply]

private lemma coeff_two_mul_add_one_eq_zero_of_evalNegHom_eq {B : PowerSeries R}
    (hB : PowerSeries.evalNegHom B = B) (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) B = 0 := by
  have hpow : (-1 : R) ^ (2 * k + 1) = -1 := (odd_two_mul_add_one k).neg_one_pow
  have hc : -PowerSeries.coeff (2 * k + 1) B = PowerSeries.coeff (2 * k + 1) B := by
    have h0 := congrArg (PowerSeries.coeff (2 * k + 1)) hB
    rwa [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, hpow, neg_one_mul] at h0
  have h2 : (2 : R) * PowerSeries.coeff (2 * k + 1) B = 0 := by
    rw [two_mul]
    nth_rw 1 [← hc]
    exact neg_add_cancel _
  have hmul := congrArg (algebraMap ℚ R (1 / 2) * ·) h2
  rw [mul_zero, ← mul_assoc,
    show algebraMap ℚ R (1 / 2) * (2 : R) = 1 from by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num,
    one_mul] at hmul
  exact hmul

/-- **Symmetry factorization of Seidel arrays from boundary symmetry**: if
$a_{i+1,j} - a_{i,j+1} = 2 a_{i,j}$ for all $i, j$ and $a_{0,i} = (-1)^i a_{i,0}$ for all $i$,
then $B(x) = e^{-x} A(x)$ is even ($B(-x) = B(x)$ and all odd coefficients vanish),
the bivariate series factors as $e^{x - y} B(x + y)$, and its even- and odd-total-degree parts
are $\cosh(x - y) B(x + y)$ and $\sinh(x - y) B(x + y)$. -/
theorem seidel_symm_of_boundary {a : ℕ → ℕ → R}
    (ha : ∀ i j, a (i + 1) j - a i (j + 1) = 2 * a i j)
    (hbound : ∀ i, a 0 i = (-1) ^ i * a i 0) :
    (PowerSeries.evalNegHom (seidelEvenSeries a) = seidelEvenSeries a ∧
      ∀ k, PowerSeries.coeff (2 * k + 1) (seidelEvenSeries a) = 0) ∧
    egf2D a = MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
      (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) ∧
    evenPart (egf2D a) =
      (PowerSeries.cosh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) ∧
    oddPart (egf2D a) =
      (PowerSeries.sinh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
  let A := PowerSeries.egf (fun i ↦ a i 0)
  have hpartA := seidel_eq_exp_mul_subst ha
  have hspec :=
    congrArg (MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)) hpartA
  have hLHS : MvPowerSeries.subst ![0, PowerSeries.X] (egf2D a) = PowerSeries.evalNegHom A := by
    rw [subst_zero_X_egf2D]
    ext j
    rw [PowerSeries.coeff_egf, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
      PowerSeries.coeff_egf, hbound j]
    ring
  have hRHS : MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)
      (MvPowerSeries.formalExp (-2 • MvPowerSeries.X 1) *
        A.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) =
      (PowerSeries.evalNegHom (PowerSeries.exp R)) ^ 2 * A := by
    have hcc :
        MvPowerSeries.constantCoeff (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 0 := by
      simp
    have hsub1 : MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)
        (-2 • MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = (-2 : ℤ) • PowerSeries.X := by
      rw [← MvPowerSeries.substAlgHom_apply hasSubst_zero_X, map_zsmul,
        MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X hasSubst_zero_X]
      rfl
    rw [MvPowerSeries.subst_mul hasSubst_zero_X,
      MvPowerSeries.subst_formalExp hasSubst_zero_X (hcc ▸ IsNilpotent.zero), hsub1,
      MvPowerSeries.subst_powerSeriesSubst hasSubst_zero_X hasSubst_X_add_X,
      MvPowerSeries.subst_add hasSubst_zero_X,
      MvPowerSeries.subst_X hasSubst_zero_X,
      MvPowerSeries.subst_X hasSubst_zero_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_add, PowerSeries.X_subst]
    congr 1
    rw [MvPowerSeries.formalExp_def, show (-2 : ℤ) • (PowerSeries.X : PowerSeries R) =
      (-2 : R) • PowerSeries.X by rw [← Int.cast_smul_eq_zsmul R]; norm_num,
      ← PowerSeries.rescale_eq_subst (-2 : R),
      show (-2 : R) = (-1 : R) + (-1 : R) by ring,
      ← PowerSeries.exp_mul_exp_eq_exp_add (-1 : R) (-1 : R), sq]
    rfl
  rw [hLHS, hRHS] at hspec
  have hBneg : PowerSeries.evalNegHom (seidelEvenSeries a) = seidelEvenSeries a := by
    rw [seidelEvenSeries_def, map_mul, evalNegHom_evalNegHom, hspec]
    calc PowerSeries.exp R * (PowerSeries.evalNegHom (PowerSeries.exp R) ^ 2 * A)
        = (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) *
            (PowerSeries.evalNegHom (PowerSeries.exp R) * A) := by ring
      _ = PowerSeries.evalNegHom (PowerSeries.exp R) * A := by
        rw [PowerSeries.exp_mul_exp_neg_eq_one, one_mul]
  have hBodd : ∀ k, PowerSeries.coeff (2 * k + 1) (seidelEvenSeries a) = 0 :=
    coeff_two_mul_add_one_eq_zero_of_evalNegHom_eq hBneg
  have hfactor : egf2D a = MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
      (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
    have hA : A = PowerSeries.exp R * seidelEvenSeries a := (exp_mul_seidelEvenSeries a).symm
    have hAsub :
        A.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
          MvPowerSeries.formalExp (MvPowerSeries.X 0 + MvPowerSeries.X 1) *
            (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by
      rw [hA, PowerSeries.subst_mul hasSubst_X_add_X, MvPowerSeries.formalExp_def]
    rw [hpartA, hAsub, ← mul_assoc,
      ← MvPowerSeries.formalExp_add (by simp) (by simp)]
    congr 2
    abel
  have hevenB : IsEvenTotalDeg ((seidelEvenSeries a).subst
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) :=
    isEvenTotalDeg_subst_add_of_even hBodd
  refine ⟨⟨hBneg, hBodd⟩, hfactor, ?_, ?_⟩
  · rw [hfactor, evenPart_mul_of_isEvenTotalDeg _ hevenB, evenPart_formalExp_X_sub_X]
  · rw [hfactor, oddPart_mul_of_isEvenTotalDeg _ hevenB, oddPart_formalExp_X_sub_X]

/-- **Symmetry factorization of Seidel arrays**: if $a_{i+1,j} - a_{i,j+1} = 2 a_{i,j}$ and
$a_{j,i} = (-1)^{i+j} a_{i,j}$ for all $i, j$, then $B(x) = e^{-x} A(x)$ is even,
$\sum_{i,j \ge 0} a_{i,j} \frac{x^i}{i!} \frac{y^j}{j!} = e^{x - y} B(x + y)$, and the even- and
odd-total-degree parts equal $\cosh(x - y) B(x + y)$ and $\sinh(x - y) B(x + y)$. -/
theorem seidel_symm {a : ℕ → ℕ → R}
    (ha : ∀ i j, a (i + 1) j - a i (j + 1) = 2 * a i j)
    (hsymm : ∀ i j, a j i = (-1) ^ (i + j) * a i j) :
    (PowerSeries.evalNegHom (seidelEvenSeries a) = seidelEvenSeries a ∧
      ∀ k, PowerSeries.coeff (2 * k + 1) (seidelEvenSeries a) = 0) ∧
    egf2D a = MvPowerSeries.formalExp (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
      (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) ∧
    evenPart (egf2D a) =
      (PowerSeries.cosh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) ∧
    oddPart (egf2D a) =
      (PowerSeries.sinh R).subst (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
        (seidelEvenSeries a).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) :=
  seidel_symm_of_boundary ha fun i ↦ by simpa using hsymm i 0

end SeidelLemmas

end Papers.arxiv_2411_16113
