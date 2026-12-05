module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Işıl Arda Kösal, Murat
   Tosun, "Padovan and Perrin Hyperbolic Spinors", arXiv:2405.13163 (v1),
   https://arxiv.org/abs/2405.13163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import «Papers».arxiv_2405_13163.Basic

/-!
# Generating Functions, Binet Formulas, Exponential and Poisson Generating Functions

This module formalizes Theorems 13, 14, 15, and 16 from Section 3 of İşbilir, Kösal, and Tosun
(*Padovan and Perrin Hyperbolic Spinors*, `arXiv:2405.13163v1`):

* **Theorem 13 (Ordinary Generating Functions, Equations (24)–(25))**: Exact formal power series
  identities in `PowerSeries (SplitComplex R)` for $\sum_{n=0}^{\infty} \psi_n x^n$ and
  $\sum_{n=0}^{\infty} \phi_n x^n$ over any commutative ring $R$.
* **Theorem 14 (Binet Formulas, Equations (27)–(28))**: Closed-form Binet representations for
  $P_n$, $R_n$, $\psi_n$, and $\phi_n$ in terms of the roots $\alpha, \beta, \gamma$ of
  $x^3 - x - 1 = 0$, together with existence of three pairwise distinct roots in $\mathbb{C}$.
* **Theorem 15 (Exponential Generating Functions, Equations (29)–(30))**: Exact infinite-series
  identities $\sum_{n=0}^{\infty} \psi_n \frac{y^n}{n!} = A \sigma_1 e^{\alpha y} +
  B \sigma_2 e^{\beta y} + C \sigma_3 e^{\gamma y}$ and
  $\sum_{n=0}^{\infty} \phi_n \frac{y^n}{n!} = A e^{\alpha y} + B e^{\beta y} + C e^{\gamma y}$
  over `HyperbolicSpinor ℂ` (equipped with the product topology via
  `open scoped Papers.arxiv_2405_13163`).
* **Theorem 16 (Poisson Generating Functions, Equations (31)–(32))**: Multiplication of the
  exponential generating functions by $e^{-y}$.
-/

public section

namespace Papers.arxiv_2405_13163

open PowerSeries

/-! ### 1. Ordinary Generating Functions (Theorem 13) -/

section OrdinaryGeneratingFunction

variable (R : Type*) [CommRing R]

/-- The formal ordinary generating function $\sum_{n=0}^{\infty} \psi_n x^n$ for Padovan
hyperbolic spinors, defined componentwise in `PowerSeries (SplitComplex R)`. -/
noncomputable def padovanSpinorOGF (i : Fin 2) : PowerSeries (SplitComplex R) :=
  PowerSeries.mk fun n => padovanSpinor R n i

/-- The formal ordinary generating function $\sum_{n=0}^{\infty} \phi_n x^n$ for Perrin
hyperbolic spinors, defined componentwise in `PowerSeries (SplitComplex R)`. -/
noncomputable def perrinSpinorOGF (i : Fin 2) : PowerSeries (SplitComplex R) :=
  PowerSeries.mk fun n => perrinSpinor R n i

/-- The denominator polynomial $1 - x^2 - x^3$ in `PowerSeries (SplitComplex R)`. -/
noncomputable def padovanDenominator : PowerSeries (SplitComplex R) :=
  1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3

/-- The numerator vector $\begin{bmatrix} 1 + x + (2 + 2x + x^2)j \\ -1 - x - x^2 + (1 + 2x + x^2)j
\end{bmatrix}$ of Equation (24). -/
noncomputable def padovanSpinorOGFNum : Fin 2 → PowerSeries (SplitComplex R)
  | 0 =>
    PowerSeries.C (mkHyp 1 2) + PowerSeries.C (mkHyp 1 2) * PowerSeries.X +
      PowerSeries.C (mkHyp 0 1) * PowerSeries.X ^ 2
  | 1 =>
    PowerSeries.C (mkHyp (-1) 1) + PowerSeries.C (mkHyp (-1) 2) * PowerSeries.X +
      PowerSeries.C (mkHyp (-1) 1) * PowerSeries.X ^ 2

/-- The numerator vector $\begin{bmatrix} 3 - x^2 + (3 + 2x + 2x^2)j \\ -2x - 3x^2 + (2 + 3x)j
\end{bmatrix}$ of Equation (25). -/
noncomputable def perrinSpinorOGFNum : Fin 2 → PowerSeries (SplitComplex R)
  | 0 =>
    PowerSeries.C (mkHyp 3 3) + PowerSeries.C (mkHyp 0 2) * PowerSeries.X +
      PowerSeries.C (mkHyp (-1) 2) * PowerSeries.X ^ 2
  | 1 =>
    PowerSeries.C (mkHyp 0 2) + PowerSeries.C (mkHyp (-2) 3) * PowerSeries.X +
      PowerSeries.C (mkHyp (-3) 0) * PowerSeries.X ^ 2

/-- Theorem 13 (Equation (24)): $(1 - x^2 - x^3) \sum_{n=0}^{\infty} \psi_n x^n =
\begin{bmatrix} 1 + x + (2 + 2x + x^2)j \\ -1 - x - x^2 + (1 + 2x + x^2)j \end{bmatrix}$. -/
theorem padovanDenominator_mul_padovanSpinorOGF (i : Fin 2) :
    padovanDenominator R * padovanSpinorOGF R i = padovanSpinorOGFNum R i := by
  refine PowerSeries.ext fun n => ?_
  have hcoeff : ∀ k : ℕ,
      PowerSeries.coeff k (padovanDenominator R * padovanSpinorOGF R i) =
        PowerSeries.coeff k (padovanSpinorOGF R i) -
          (if 2 ≤ k then PowerSeries.coeff (k - 2) (padovanSpinorOGF R i) else 0) -
          (if 3 ≤ k then PowerSeries.coeff (k - 3) (padovanSpinorOGF R i) else 0) := by
    intro k
    simp only [padovanDenominator, sub_mul, one_mul, map_sub]
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  have hL : ∀ k : ℕ, PowerSeries.coeff k (padovanSpinorOGF R i) = padovanSpinor R k i :=
    fun k => PowerSeries.coeff_mk k _
  have hnum0 : PowerSeries.coeff 0 (padovanSpinorOGFNum R i) =
      (if i = 0 then mkHyp 1 2 else mkHyp (-1) 1) := by
    fin_cases i <;> simp [padovanSpinorOGFNum]
  have hnum1 : PowerSeries.coeff 1 (padovanSpinorOGFNum R i) =
      (if i = 0 then mkHyp 1 2 else mkHyp (-1) 2) := by
    fin_cases i <;> simp [padovanSpinorOGFNum]
  have hnum2 : PowerSeries.coeff 2 (padovanSpinorOGFNum R i) =
      (if i = 0 then mkHyp 0 1 else mkHyp (-1) 1) := by
    fin_cases i <;> simp [padovanSpinorOGFNum]
  have hnum3 : ∀ m : ℕ, PowerSeries.coeff (m + 3) (padovanSpinorOGFNum R i) = 0 := by
    intro m
    fin_cases i <;> simp [padovanSpinorOGFNum, pow_two, ← mul_assoc]
  rw [hcoeff]
  match n with
  | 0 =>
    have h2 : ¬ (2 ≤ (0 : ℕ)) := by omega
    have h3 : ¬ (3 ≤ (0 : ℕ)) := by omega
    simp only [h2, h3, ↓reduceIte, sub_zero, hL 0, padovanSpinor_zero, hnum0]
    fin_cases i <;> simp
  | 1 =>
    have h2 : ¬ (2 ≤ (1 : ℕ)) := by omega
    have h3 : ¬ (3 ≤ (1 : ℕ)) := by omega
    simp only [h2, h3, ↓reduceIte, sub_zero, hL 1, padovanSpinor_one, hnum1]
    fin_cases i <;> simp
  | 2 =>
    have h2 : 2 ≤ (2 : ℕ) := by omega
    have h3 : ¬ (3 ≤ (2 : ℕ)) := by omega
    simp only [h2, h3, ↓reduceIte, Nat.sub_self, sub_zero, hL 2, hL 0,
      padovanSpinor_two, padovanSpinor_zero, hnum2]
    fin_cases i
    · simp; norm_num
    · simp; norm_num
  | m + 3 =>
    have h2 : 2 ≤ m + 3 := by omega
    have h3 : 3 ≤ m + 3 := by omega
    have hs2 : m + 3 - 2 = m + 1 := by omega
    simp only [h2, h3, ↓reduceIte, Nat.add_sub_cancel, hs2, hL, hnum3]
    have hrec : padovanSpinor R (m + 3) i = padovanSpinor R (m + 1) i + padovanSpinor R m i :=
      congrFun (padovanSpinor_recurrence R m) i
    rw [hrec]
    abel

/-- Theorem 13 (Equation (25)): $(1 - x^2 - x^3) \sum_{n=0}^{\infty} \phi_n x^n =
\begin{bmatrix} 3 - x^2 + (3 + 2x + 2x^2)j \\ -2x - 3x^2 + (2 + 3x)j \end{bmatrix}$. -/
theorem padovanDenominator_mul_perrinSpinorOGF (i : Fin 2) :
    padovanDenominator R * perrinSpinorOGF R i = perrinSpinorOGFNum R i := by
  refine PowerSeries.ext fun n => ?_
  have hcoeff : ∀ k : ℕ,
      PowerSeries.coeff k (padovanDenominator R * perrinSpinorOGF R i) =
        PowerSeries.coeff k (perrinSpinorOGF R i) -
          (if 2 ≤ k then PowerSeries.coeff (k - 2) (perrinSpinorOGF R i) else 0) -
          (if 3 ≤ k then PowerSeries.coeff (k - 3) (perrinSpinorOGF R i) else 0) := by
    intro k
    simp only [padovanDenominator, sub_mul, one_mul, map_sub]
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  have hL : ∀ k : ℕ, PowerSeries.coeff k (perrinSpinorOGF R i) = perrinSpinor R k i :=
    fun k => PowerSeries.coeff_mk k _
  have hnum0 : PowerSeries.coeff 0 (perrinSpinorOGFNum R i) =
      (if i = 0 then mkHyp 3 3 else mkHyp 0 2) := by
    fin_cases i <;> simp [perrinSpinorOGFNum]
  have hnum1 : PowerSeries.coeff 1 (perrinSpinorOGFNum R i) =
      (if i = 0 then mkHyp 0 2 else mkHyp (-2) 3) := by
    fin_cases i <;> simp [perrinSpinorOGFNum]
  have hnum2 : PowerSeries.coeff 2 (perrinSpinorOGFNum R i) =
      (if i = 0 then mkHyp (-1) 2 else mkHyp (-3) 0) := by
    fin_cases i <;> simp [perrinSpinorOGFNum]
  have hnum3 : ∀ m : ℕ, PowerSeries.coeff (m + 3) (perrinSpinorOGFNum R i) = 0 := by
    intro m
    fin_cases i <;> simp [perrinSpinorOGFNum, pow_two, ← mul_assoc]
  rw [hcoeff]
  match n with
  | 0 =>
    have h2 : ¬ (2 ≤ (0 : ℕ)) := by omega
    have h3 : ¬ (3 ≤ (0 : ℕ)) := by omega
    simp only [h2, h3, ↓reduceIte, sub_zero, hL 0, perrinSpinor_zero, hnum0]
    fin_cases i <;> simp
  | 1 =>
    have h2 : ¬ (2 ≤ (1 : ℕ)) := by omega
    have h3 : ¬ (3 ≤ (1 : ℕ)) := by omega
    simp only [h2, h3, ↓reduceIte, sub_zero, hL 1, perrinSpinor_one, hnum1]
    fin_cases i <;> simp
  | 2 =>
    have h2 : 2 ≤ (2 : ℕ) := by omega
    have h3 : ¬ (3 ≤ (2 : ℕ)) := by omega
    simp only [h2, h3, ↓reduceIte, Nat.sub_self, sub_zero, hL 2, hL 0,
      perrinSpinor_two, perrinSpinor_zero, hnum2]
    fin_cases i
    · simp; norm_num
    · simp
  | m + 3 =>
    have h2 : 2 ≤ m + 3 := by omega
    have h3 : 3 ≤ m + 3 := by omega
    have hs2 : m + 3 - 2 = m + 1 := by omega
    simp only [h2, h3, ↓reduceIte, Nat.add_sub_cancel, hs2, hL, hnum3]
    have hrec : perrinSpinor R (m + 3) i = perrinSpinor R (m + 1) i + perrinSpinor R m i :=
      congrFun (perrinSpinor_recurrence R m) i
    rw [hrec]
    abel

end OrdinaryGeneratingFunction

/-! ### 2. Characteristic Roots and Binet Formulas (Theorem 14) -/

section BinetAndExponential

/-- A triple of roots $(\alpha, \beta, \gamma)$ of the Padovan/Perrin characteristic equation
$x^3 - x - 1 = 0$ in a commutative ring $K$, satisfying Vieta's formulas
$\alpha + \beta + \gamma = 0$, $\alpha\beta + \alpha\gamma + \beta\gamma = -1$, and
$\alpha\beta\gamma = 1$. -/
structure PadovanCharRoots (K : Type*) [CommRing K] where
  /-- First root $\alpha$ (the plastic ratio when $K = \mathbb{C}$). -/
  alpha : K
  /-- Second root $\beta$. -/
  beta : K
  /-- Third root $\gamma$. -/
  gamma : K
  vieta_sum : alpha + beta + gamma = 0
  vieta_pair : alpha * beta + alpha * gamma + beta * gamma = -1
  vieta_prod : alpha * beta * gamma = 1

namespace PadovanCharRoots

variable {K : Type*} [CommRing K] (r : PadovanCharRoots K)

lemma alpha_cubed : r.alpha ^ 3 = r.alpha + 1 := by
  have h1 := r.vieta_sum
  have h2 := r.vieta_pair
  have h3 := r.vieta_prod
  linear_combination r.alpha ^ 2 * h1 - r.alpha * h2 + h3

lemma beta_cubed : r.beta ^ 3 = r.beta + 1 := by
  have h1 := r.vieta_sum
  have h2 := r.vieta_pair
  have h3 := r.vieta_prod
  linear_combination r.beta ^ 2 * h1 - r.beta * h2 + h3

lemma gamma_cubed : r.gamma ^ 3 = r.gamma + 1 := by
  have h1 := r.vieta_sum
  have h2 := r.vieta_pair
  have h3 := r.vieta_prod
  linear_combination r.gamma ^ 2 * h1 - r.gamma * h2 + h3

/-- The first Binet weight $\sigma_1$ of Equation (13) over a field $F$. -/
noncomputable def sigma₁ {F : Type*} [Field F] (r : PadovanCharRoots F) : F :=
  (r.beta - 1) * (r.gamma - 1) / ((r.alpha - r.beta) * (r.alpha - r.gamma))

/-- The second Binet weight $\sigma_2$ of Equation (13) over a field $F$. -/
noncomputable def sigma₂ {F : Type*} [Field F] (r : PadovanCharRoots F) : F :=
  (r.alpha - 1) * (r.gamma - 1) / ((r.beta - r.alpha) * (r.beta - r.gamma))

/-- The third Binet weight $\sigma_3$ of Equation (13) over a field $F$. -/
noncomputable def sigma₃ {F : Type*} [Field F] (r : PadovanCharRoots F) : F :=
  (r.alpha - 1) * (r.beta - 1) / ((r.gamma - r.alpha) * (r.gamma - r.beta))

/-- Scalar Binet formula for Perrin numbers: $R_n = \alpha^n + \beta^n + \gamma^n$
(Equation (12)). -/
theorem perrin_binet (n : ℕ) :
    (perrin n : K) = r.alpha ^ n + r.beta ^ n + r.gamma ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [perrin_zero, pow_zero]
      norm_num
    | 1 =>
      simp only [perrin_one, Int.cast_zero, pow_one]
      exact r.vieta_sum.symm
    | 2 =>
      simp only [perrin_two]
      have h1 := r.vieta_sum
      have h2 := r.vieta_pair
      push_cast
      linear_combination -(r.alpha + r.beta + r.gamma) * h1 + 2 * h2
    | m + 3 =>
      rw [perrin_recurrence, Int.cast_add, ih (m + 1) (by omega), ih m (by omega)]
      have ha := r.alpha_cubed
      have hb := r.beta_cubed
      have hc := r.gamma_cubed
      calc
        r.alpha ^ (m + 1) + r.beta ^ (m + 1) + r.gamma ^ (m + 1) +
            (r.alpha ^ m + r.beta ^ m + r.gamma ^ m)
          = r.alpha ^ m * (r.alpha + 1) + r.beta ^ m * (r.beta + 1) +
              r.gamma ^ m * (r.gamma + 1) := by ring
        _ = r.alpha ^ m * r.alpha ^ 3 + r.beta ^ m * r.beta ^ 3 +
              r.gamma ^ m * r.gamma ^ 3 := by rw [ha, hb, hc]
        _ = r.alpha ^ (m + 3) + r.beta ^ (m + 3) + r.gamma ^ (m + 3) := by ring

/-- Scalar Binet formula for Padovan numbers: $P_n = \sigma_1 \alpha^n + \sigma_2 \beta^n +
\sigma_3 \gamma^n$ (Equation (11)). -/
theorem padovan_binet {F : Type*} [Field F] (r : PadovanCharRoots F)
    (hab : r.alpha ≠ r.beta) (hac : r.alpha ≠ r.gamma) (hbc : r.beta ≠ r.gamma) (n : ℕ) :
    (padovan n : F) = r.sigma₁ * r.alpha ^ n + r.sigma₂ * r.beta ^ n + r.sigma₃ * r.gamma ^ n := by
  have d1 : (r.alpha - r.beta) * (r.alpha - r.gamma) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  have d2 : (r.beta - r.alpha) * (r.beta - r.gamma) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc)
  have d3 : (r.gamma - r.alpha) * (r.gamma - r.beta) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [padovan_zero, Int.cast_one, pow_zero, mul_one, sigma₁, sigma₂, sigma₃]
      field_simp [d1, d2, d3]
      ring
    | 1 =>
      simp only [padovan_one, Int.cast_one, pow_one, sigma₁, sigma₂, sigma₃]
      field_simp [d1, d2, d3]
      ring
    | 2 =>
      simp only [padovan_two, Int.cast_one, sigma₁, sigma₂, sigma₃]
      field_simp [d1, d2, d3]
      ring
    | m + 3 =>
      rw [padovan_recurrence, Int.cast_add, ih (m + 1) (by omega), ih m (by omega)]
      have ha := r.alpha_cubed
      have hb := r.beta_cubed
      have hc := r.gamma_cubed
      calc
        r.sigma₁ * r.alpha ^ (m + 1) + r.sigma₂ * r.beta ^ (m + 1) + r.sigma₃ * r.gamma ^ (m + 1) +
            (r.sigma₁ * r.alpha ^ m + r.sigma₂ * r.beta ^ m + r.sigma₃ * r.gamma ^ m)
          = r.sigma₁ * r.alpha ^ m * (r.alpha + 1) + r.sigma₂ * r.beta ^ m * (r.beta + 1) +
              r.sigma₃ * r.gamma ^ m * (r.gamma + 1) := by ring
        _ = r.sigma₁ * r.alpha ^ m * r.alpha ^ 3 + r.sigma₂ * r.beta ^ m * r.beta ^ 3 +
              r.sigma₃ * r.gamma ^ m * r.gamma ^ 3 := by rw [ha, hb, hc]
        _ = r.sigma₁ * r.alpha ^ (m + 3) + r.sigma₂ * r.beta ^ (m + 3) +
              r.sigma₃ * r.gamma ^ (m + 3) := by ring

/-- The characteristic spinor vector $V(\lambda) = \begin{bmatrix} 1 + \lambda^3 j \\
\lambda(-1 + \lambda j) \end{bmatrix}$ appearing as $A, B, C$ in Theorem 14. -/
def spinorRootVec (lam : K) : HyperbolicSpinor K :=
  mkSpinor (mkHyp 1 (lam ^ 3)) (mkHyp (-lam) (lam ^ 2))

lemma spinorRootVec_eq_paper_form (lam : K) :
    spinorRootVec lam =
      mkSpinor (1 + algebraMap K (SplitComplex K) (lam ^ 3) * hypJ)
        (algebraMap K (SplitComplex K) lam * (-1 + algebraMap K (SplitComplex K) lam * hypJ)) := by
  rw [spinorRootVec]
  refine mkSpinor_ext ?_ ?_
  · rw [mkHyp_eq_add_mul_hypJ, map_one]
  · rw [mkHyp_eq_add_mul_hypJ, map_neg, map_pow]
    ring

/-- Theorem 14 (Equation (27)): Binet formula for Padovan hyperbolic spinors,
$\psi_n = A \sigma_1 \alpha^n + B \sigma_2 \beta^n + C \sigma_3 \gamma^n$. -/
theorem padovanSpinor_binet {F : Type*} [Field F] (r : PadovanCharRoots F)
    (hab : r.alpha ≠ r.beta) (hac : r.alpha ≠ r.gamma) (hbc : r.beta ≠ r.gamma) (n : ℕ) :
    padovanSpinor F n =
      (r.sigma₁ * r.alpha ^ n) • spinorRootVec r.alpha +
      (r.sigma₂ * r.beta ^ n) • spinorRootVec r.beta +
      (r.sigma₃ * r.gamma ^ n) • spinorRootVec r.gamma := by
  have h0 := r.padovan_binet hab hac hbc n
  have h1 := r.padovan_binet hab hac hbc (n + 1)
  have h2 := r.padovan_binet hab hac hbc (n + 2)
  have h3 := r.padovan_binet hab hac hbc (n + 3)
  have hroot0 : ∀ x : F, spinorRootVec x 0 = mkHyp 1 (x ^ 3) := fun x => by
    simp [spinorRootVec]
  have hroot1 : ∀ x : F, spinorRootVec x 1 = mkHyp (-x) (x ^ 2) := fun x => by
    simp [spinorRootVec]
  rw [padovanSpinor_eq]
  funext i
  fin_cases i
  · change (mkSpinor (mkHyp (padovan n : F) (padovan (n + 3) : F))
        (mkHyp (-(padovan (n + 1) : F)) (padovan (n + 2) : F))) 0 =
      ((r.sigma₁ * r.alpha ^ n) • spinorRootVec r.alpha 0 +
        (r.sigma₂ * r.beta ^ n) • spinorRootVec r.beta 0) +
        (r.sigma₃ * r.gamma ^ n) • spinorRootVec r.gamma 0
    simp only [mkSpinor_zero, hroot0, rsmul_mkHyp, mkHyp_add, mul_one]
    refine mkHyp_ext ?_ ?_
    · rw [h0]
    · rw [h3]; ring
  · change (mkSpinor (mkHyp (padovan n : F) (padovan (n + 3) : F))
        (mkHyp (-(padovan (n + 1) : F)) (padovan (n + 2) : F))) 1 =
      ((r.sigma₁ * r.alpha ^ n) • spinorRootVec r.alpha 1 +
        (r.sigma₂ * r.beta ^ n) • spinorRootVec r.beta 1) +
        (r.sigma₃ * r.gamma ^ n) • spinorRootVec r.gamma 1
    simp only [mkSpinor_one, hroot1, rsmul_mkHyp, mkHyp_add]
    refine mkHyp_ext ?_ ?_
    · rw [h1]; ring
    · rw [h2]; ring

/-- Theorem 14 (Equation (28)): Binet formula for Perrin hyperbolic spinors,
$\phi_n = A \alpha^n + B \beta^n + C \gamma^n$. -/
theorem perrinSpinor_binet (n : ℕ) :
    perrinSpinor K n =
      (r.alpha ^ n) • spinorRootVec r.alpha +
      (r.beta ^ n) • spinorRootVec r.beta +
      (r.gamma ^ n) • spinorRootVec r.gamma := by
  have h0 := r.perrin_binet n
  have h1 := r.perrin_binet (n + 1)
  have h2 := r.perrin_binet (n + 2)
  have h3 := r.perrin_binet (n + 3)
  have hroot0 : ∀ x : K, spinorRootVec x 0 = mkHyp 1 (x ^ 3) := fun x => by
    simp [spinorRootVec]
  have hroot1 : ∀ x : K, spinorRootVec x 1 = mkHyp (-x) (x ^ 2) := fun x => by
    simp [spinorRootVec]
  rw [perrinSpinor_eq]
  funext i
  fin_cases i
  · change (mkSpinor (mkHyp (perrin n : K) (perrin (n + 3) : K))
        (mkHyp (-(perrin (n + 1) : K)) (perrin (n + 2) : K))) 0 =
      ((r.alpha ^ n) • spinorRootVec r.alpha 0 + (r.beta ^ n) • spinorRootVec r.beta 0) +
        (r.gamma ^ n) • spinorRootVec r.gamma 0
    simp only [mkSpinor_zero, hroot0, rsmul_mkHyp, mkHyp_add, mul_one]
    refine mkHyp_ext ?_ ?_
    · rw [h0]
    · rw [h3]; ring
  · change (mkSpinor (mkHyp (perrin n : K) (perrin (n + 3) : K))
        (mkHyp (-(perrin (n + 1) : K)) (perrin (n + 2) : K))) 1 =
      ((r.alpha ^ n) • spinorRootVec r.alpha 1 + (r.beta ^ n) • spinorRootVec r.beta 1) +
        (r.gamma ^ n) • spinorRootVec r.gamma 1
    simp only [mkSpinor_one, hroot1, rsmul_mkHyp, mkHyp_add]
    refine mkHyp_ext ?_ ?_
    · rw [h1]; ring
    · rw [h2]; ring

end PadovanCharRoots

/-- Existence of pairwise distinct roots $(\alpha, \beta, \gamma)$ of $x^3 - x - 1 = 0$ in
$\mathbb{C}$ (Equation (10)), ensuring Theorems 14–16 are non-vacuously instantiated. -/
theorem exists_padovanCharRoots_complex :
    ∃ r : PadovanCharRoots ℂ, r.alpha ≠ r.beta ∧ r.alpha ≠ r.gamma ∧ r.beta ≠ r.gamma := by
  let p : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.X - 1
  have hdegX : (Polynomial.X : Polynomial ℂ).degree = 1 := Polynomial.degree_X
  have hdegX3 : (Polynomial.X ^ 3 : Polynomial ℂ).degree = 3 := Polynomial.degree_X_pow 3
  have hdeg_lt1 :
      (Polynomial.X : Polynomial ℂ).degree < (Polynomial.X ^ 3 : Polynomial ℂ).degree := by
    rw [hdegX, hdegX3]; norm_num
  have hmonic1 : (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ).Monic :=
    (Polynomial.monic_X_pow 3).sub_of_left hdeg_lt1
  have hdeg3x : (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ).degree = 3 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt1, hdegX3]
  have hdeg_lt2 :
      (1 : Polynomial ℂ).degree < (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ).degree := by
    rw [Polynomial.degree_one, hdeg3x]; norm_num
  have hmonic : p.Monic := hmonic1.sub_of_left hdeg_lt2
  have hpdeg : p.degree = (3 : ℕ) := by
    dsimp [p]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt2, hdeg3x]
  have hdeg : p.natDegree = 3 := Polynomial.natDegree_eq_of_degree_eq_some hpdeg
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hs_card : p.roots.card = 3 := Polynomial.splits_iff_card_roots.mp hsplits |>.trans hdeg
  have hs_eq : p = (p.roots.map (Polynomial.X - Polynomial.C ·)).prod :=
    hsplits.eq_prod_roots_of_monic hmonic
  obtain ⟨α, β, γ, hms⟩ := Multiset.card_eq_three.mp hs_card
  rw [hms] at hs_eq
  have hprod : (({α, β, γ} : Multiset ℂ).map (Polynomial.X - Polynomial.C ·)).prod =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) *
        (Polynomial.X - Polynomial.C γ) := by
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton,
      mul_assoc]
  have hexpand :
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) *
        (Polynomial.X - Polynomial.C γ) =
      Polynomial.X ^ 3 - Polynomial.C (α + β + γ) * Polynomial.X ^ 2 +
        Polynomial.C (α * β + α * γ + β * γ) * Polynomial.X -
        Polynomial.C (α * β * γ) := by
    simp only [map_add, map_mul]
    ring
  have hpoly :
      Polynomial.X ^ 3 - Polynomial.C (α + β + γ) * Polynomial.X ^ 2 +
        Polynomial.C (α * β + α * γ + β * γ) * Polynomial.X -
        Polynomial.C (α * β * γ) = Polynomial.X ^ 3 - Polynomial.X - 1 := by
    rw [← hexpand]
    simpa [p, mul_assoc] using hs_eq.symm
  have h2 := congrArg (fun q : Polynomial ℂ => q.coeff 2) hpoly
  have h1 := congrArg (fun q : Polynomial ℂ => q.coeff 1) hpoly
  have h0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) hpoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X,
    Polynomial.coeff_C, Polynomial.coeff_one] at h2 h1 h0
  norm_num at h2 h1 h0
  have hv1 : α + β + γ = 0 := by linear_combination -h2
  have hv2 : α * β + α * γ + β * γ = -1 := by linear_combination h1
  have hv3 : α * β * γ = 1 := h0
  have hdistinct : ∀ x y z : ℂ, x + y + z = 0 → x * y + x * z + y * z = -1 → x * y * z = 1 →
      x ≠ y := by
    intro x y z s1 s2 s3 hxy
    subst hxy
    have hz : z = -2 * x := by linear_combination s1
    have hx2 : 3 * x ^ 2 = 1 := by linear_combination -s2 + 2 * x * hz
    have hx3 : -2 * x ^ 3 = 1 := by linear_combination s3 - x ^ 2 * hz
    have h4 : 4 * x ^ 6 = 1 := by linear_combination (-2 * x ^ 3 + 1) * hx3
    have h27 : 27 * x ^ 6 = 1 := by
      linear_combination (9 * x ^ 4 + 3 * x ^ 2 + 1) * hx2
    have hcontra : (23 : ℂ) = 0 := by
      linear_combination -23 * h4 - 4 * h4 + 4 * h27
    norm_num at hcontra
  refine ⟨⟨α, β, γ, hv1, hv2, hv3⟩, hdistinct α β γ hv1 hv2 hv3,
    hdistinct α γ β (by linear_combination hv1) (by linear_combination hv2)
      (by linear_combination hv3),
    hdistinct β γ α (by linear_combination hv1) (by linear_combination hv2)
      (by linear_combination hv3)⟩

/-! ### 3. Exponential and Poisson Generating Functions (Theorems 15 & 16) -/

section ExponentialAndPoissonGF

/-- Product topology on `SplitComplex ℂ` induced via `(re, im) : SplitComplex ℂ ≃ ℂ × ℂ`. -/
noncomputable scoped instance instTopologicalSpaceSplitComplexComplex :
    TopologicalSpace (SplitComplex ℂ) :=
  TopologicalSpace.induced (QuadraticAlgebra.equivProd (1 : ℂ) 0) inferInstance

private noncomputable def splitComplexComplexHomeomorph : SplitComplex ℂ ≃ₜ ℂ × ℂ :=
  (QuadraticAlgebra.equivProd (1 : ℂ) 0).toHomeomorphOfIsInducing ⟨rfl⟩

private lemma splitComplex_sum_re_im (f : ℕ → SplitComplex ℂ) (t : Finset ℕ) :
    (∑ n ∈ t, (f n).re, ∑ n ∈ t, (f n).im) =
      splitComplexComplexHomeomorph (∑ n ∈ t, f n) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [splitComplexComplexHomeomorph, QuadraticAlgebra.equivProd]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hre : ∑ n ∈ t, (f n).re = (∑ n ∈ t, f n).re := by
      simpa [splitComplexComplexHomeomorph, QuadraticAlgebra.equivProd] using congrArg Prod.fst ih
    have him : ∑ n ∈ t, (f n).im = (∑ n ∈ t, f n).im := by
      simpa [splitComplexComplexHomeomorph, QuadraticAlgebra.equivProd] using congrArg Prod.snd ih
    change ((f a).re + ∑ n ∈ t, (f n).re, (f a).im + ∑ n ∈ t, (f n).im) =
      ((f a + ∑ n ∈ t, f n).re, (f a + ∑ n ∈ t, f n).im)
    rw [hre, him, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]

private lemma hasSum_splitComplex_iff {f : ℕ → SplitComplex ℂ} {s : SplitComplex ℂ} :
    HasSum f s ↔ HasSum (fun n => (f n).re) s.re ∧ HasSum (fun n => (f n).im) s.im := by
  have heq : (fun t : Finset ℕ =>
      (∑ n ∈ t, (f n).re, ∑ n ∈ t, (f n).im)) =
      (fun t : Finset ℕ => splitComplexComplexHomeomorph (∑ n ∈ t, f n)) :=
    funext (splitComplex_sum_re_im f)
  have hs : (s.re, s.im) = splitComplexComplexHomeomorph s := rfl
  constructor
  · intro h
    have ht : Filter.Tendsto (fun t : Finset ℕ => (∑ n ∈ t, (f n).re, ∑ n ∈ t, (f n).im))
        Filter.atTop (nhds (s.re, s.im)) := by
      rw [heq, hs]
      exact (splitComplexComplexHomeomorph.continuous.tendsto s).comp h
    exact ⟨(continuous_fst.tendsto (s.re, s.im)).comp ht,
      (continuous_snd.tendsto (s.re, s.im)).comp ht⟩
  · rintro ⟨hre, him⟩
    have ht : Filter.Tendsto (fun t : Finset ℕ => (∑ n ∈ t, (f n).re, ∑ n ∈ t, (f n).im))
        Filter.atTop (nhds (s.re, s.im)) :=
      Filter.Tendsto.prodMk_nhds hre him
    rw [heq, hs] at ht
    have ht2 := (splitComplexComplexHomeomorph.symm.continuous.tendsto
      (splitComplexComplexHomeomorph s)).comp ht
    simpa [HasSum, Function.comp_def] using ht2

/-- Componentwise exponential generating series $\sum_{n=0}^{\infty} c \lambda^n \frac{y^n}{n!} =
c e^{\lambda y}$ in `HyperbolicSpinor ℂ`. -/
private lemma hasSum_splitComplex_smul_exp (c lam y : ℂ) (v : HyperbolicSpinor ℂ) :
    HasSum (fun n : ℕ => ((c * lam ^ n * (y ^ n / (Nat.factorial n : ℂ))) • v))
      ((c * Complex.exp (lam * y)) • v) := by
  have hexp : HasSum (fun n : ℕ => (lam * y) ^ n / (Nat.factorial n : ℂ))
      (Complex.exp (lam * y)) := by
    simpa [Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (lam * y)
  have hmul : HasSum (fun n : ℕ => c * (lam ^ n * (y ^ n / (Nat.factorial n : ℂ))))
      (c * Complex.exp (lam * y)) := by
    convert hexp.mul_left c using 2 with n
    rw [mul_pow, mul_div_assoc]
  rw [Pi.hasSum]
  intro i
  rw [hasSum_splitComplex_iff]
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, QuadraticAlgebra.re_smul, smul_eq_mul]
    simpa [mul_assoc] using hmul.mul_right (v i).re
  · simp only [Pi.smul_apply, QuadraticAlgebra.im_smul, smul_eq_mul]
    simpa [mul_assoc] using hmul.mul_right (v i).im

private lemma hasSum_splitComplex_add {f g : ℕ → SplitComplex ℂ} {a b : SplitComplex ℂ}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (fun n => f n + g n) (a + b) := by
  rw [hasSum_splitComplex_iff] at hf hg ⊢
  refine ⟨?_, ?_⟩
  · simpa [QuadraticAlgebra.re_add] using hf.1.add hg.1
  · simpa [QuadraticAlgebra.im_add] using hf.2.add hg.2

private lemma hasSum_hyperbolicSpinor_add {f g : ℕ → HyperbolicSpinor ℂ} {a b : HyperbolicSpinor ℂ}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (fun n => f n + g n) (a + b) := by
  rw [Pi.hasSum] at hf hg ⊢
  intro i
  exact hasSum_splitComplex_add (hf i) (hg i)

private lemma hasSum_hyperbolicSpinor_smul_left {f : ℕ → HyperbolicSpinor ℂ}
    {a : HyperbolicSpinor ℂ} (c : ℂ) (hf : HasSum f a) :
    HasSum (fun n => c • f n) (c • a) := by
  rw [Pi.hasSum] at hf ⊢
  intro i
  have hi := (hasSum_splitComplex_iff).mp (hf i)
  rw [hasSum_splitComplex_iff]
  refine ⟨?_, ?_⟩
  · simpa [QuadraticAlgebra.re_smul, smul_eq_mul] using hi.1.mul_left c
  · simpa [QuadraticAlgebra.im_smul, smul_eq_mul] using hi.2.mul_left c

/-- Theorem 15 (Equation (29)): Exponential generating function for Padovan hyperbolic spinors,
$\sum_{n=0}^{\infty} \psi_n \frac{y^n}{n!} = A \sigma_1 e^{\alpha y} + B \sigma_2 e^{\beta y} +
C \sigma_3 e^{\gamma y}$. -/
theorem hasSum_padovanSpinor_egf (r : PadovanCharRoots ℂ)
    (hab : r.alpha ≠ r.beta) (hac : r.alpha ≠ r.gamma) (hbc : r.beta ≠ r.gamma) (y : ℂ) :
    HasSum (fun n : ℕ => (y ^ n / (Nat.factorial n : ℂ)) • padovanSpinor ℂ n)
      ((r.sigma₁ * Complex.exp (r.alpha * y)) • PadovanCharRoots.spinorRootVec r.alpha +
       (r.sigma₂ * Complex.exp (r.beta * y)) • PadovanCharRoots.spinorRootVec r.beta +
       (r.sigma₃ * Complex.exp (r.gamma * y)) • PadovanCharRoots.spinorRootVec r.gamma) := by
  have ha := hasSum_splitComplex_smul_exp r.sigma₁ r.alpha y
    (PadovanCharRoots.spinorRootVec r.alpha)
  have hb := hasSum_splitComplex_smul_exp r.sigma₂ r.beta y
    (PadovanCharRoots.spinorRootVec r.beta)
  have hc := hasSum_splitComplex_smul_exp r.sigma₃ r.gamma y
    (PadovanCharRoots.spinorRootVec r.gamma)
  have hsum := hasSum_hyperbolicSpinor_add (hasSum_hyperbolicSpinor_add ha hb) hc
  convert hsum using 2 with n
  rw [r.padovanSpinor_binet hab hac hbc n, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- Theorem 15 (Equation (30)): Exponential generating function for Perrin hyperbolic spinors,
$\sum_{n=0}^{\infty} \phi_n \frac{y^n}{n!} = A e^{\alpha y} + B e^{\beta y} + C e^{\gamma y}$. -/
theorem hasSum_perrinSpinor_egf (r : PadovanCharRoots ℂ) (y : ℂ) :
    HasSum (fun n : ℕ => (y ^ n / (Nat.factorial n : ℂ)) • perrinSpinor ℂ n)
      (Complex.exp (r.alpha * y) • PadovanCharRoots.spinorRootVec r.alpha +
       Complex.exp (r.beta * y) • PadovanCharRoots.spinorRootVec r.beta +
       Complex.exp (r.gamma * y) • PadovanCharRoots.spinorRootVec r.gamma) := by
  have ha := hasSum_splitComplex_smul_exp 1 r.alpha y
    (PadovanCharRoots.spinorRootVec r.alpha)
  have hb := hasSum_splitComplex_smul_exp 1 r.beta y
    (PadovanCharRoots.spinorRootVec r.beta)
  have hc := hasSum_splitComplex_smul_exp 1 r.gamma y
    (PadovanCharRoots.spinorRootVec r.gamma)
  simp only [one_mul] at ha hb hc
  have hsum := hasSum_hyperbolicSpinor_add (hasSum_hyperbolicSpinor_add ha hb) hc
  convert hsum using 2 with n
  rw [r.perrinSpinor_binet n, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- Theorem 16 (Equation (31)): Poisson generating function for Padovan hyperbolic spinors,
$e^{-y} \sum_{n=0}^{\infty} \psi_n \frac{y^n}{n!} =
e^{-y} (A \sigma_1 e^{\alpha y} + B \sigma_2 e^{\beta y} + C \sigma_3 e^{\gamma y})$. -/
theorem hasSum_padovanSpinor_poisson (r : PadovanCharRoots ℂ)
    (hab : r.alpha ≠ r.beta) (hac : r.alpha ≠ r.gamma) (hbc : r.beta ≠ r.gamma) (y : ℂ) :
    HasSum (fun n : ℕ => (Complex.exp (-y) * (y ^ n / (Nat.factorial n : ℂ))) • padovanSpinor ℂ n)
      ((Complex.exp (-y) * r.sigma₁ * Complex.exp (r.alpha * y)) •
          PadovanCharRoots.spinorRootVec r.alpha +
       (Complex.exp (-y) * r.sigma₂ * Complex.exp (r.beta * y)) •
          PadovanCharRoots.spinorRootVec r.beta +
       (Complex.exp (-y) * r.sigma₃ * Complex.exp (r.gamma * y)) •
          PadovanCharRoots.spinorRootVec r.gamma) := by
  have h := hasSum_hyperbolicSpinor_smul_left (Complex.exp (-y))
    (hasSum_padovanSpinor_egf r hab hac hbc y)
  convert h using 2
  · simp [smul_smul]
  · simp [smul_add, smul_smul, mul_assoc]

/-- Theorem 16 (Equation (32)): Poisson generating function for Perrin hyperbolic spinors,
$e^{-y} \sum_{n=0}^{\infty} \phi_n \frac{y^n}{n!} =
e^{-y} (A e^{\alpha y} + B e^{\beta y} + C e^{\gamma y})$. -/
theorem hasSum_perrinSpinor_poisson (r : PadovanCharRoots ℂ) (y : ℂ) :
    HasSum (fun n : ℕ => (Complex.exp (-y) * (y ^ n / (Nat.factorial n : ℂ))) • perrinSpinor ℂ n)
      ((Complex.exp (-y) * Complex.exp (r.alpha * y)) •
          PadovanCharRoots.spinorRootVec r.alpha +
       (Complex.exp (-y) * Complex.exp (r.beta * y)) •
          PadovanCharRoots.spinorRootVec r.beta +
       (Complex.exp (-y) * Complex.exp (r.gamma * y)) •
          PadovanCharRoots.spinorRootVec r.gamma) := by
  have h := hasSum_hyperbolicSpinor_smul_left (Complex.exp (-y))
    (hasSum_perrinSpinor_egf r y)
  convert h using 2
  · simp [smul_smul]
  · simp [smul_add, smul_smul]

end ExponentialAndPoissonGF

end BinetAndExponential

end Papers.arxiv_2405_13163
