module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15883.Transseries
public import Papers.arxiv_2408_15883.YukawaResurgence
public import PaperLib.Analysis.Asymptotics.FactoriallyDivergent.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resurgent Asymptotics of the Tree-Tubing Differential System

Formalizes Section 4.1 of `arXiv:2408.15883v3` under standard Lean axioms:

1. **Ring of factorially divergent power series**: bridges `PowerSeries.IsFactoriallyDivergent`
   and `PowerSeries.asymptoticDeriv` (`\R^\alpha_\beta[[x]]` and `\A^\alpha_\beta`) with
   Borinsky's Leibniz rule (Property a), polynomial multiplication closure, formal differentiation
   compatibility (Property b) including `pointingOp`, and Proposition 14's parameter-shift
   equivalence.
2. **Corrected Eq. (9) and Erratum 4**: defines `IsStageODESolution` for the corrected triangular
   system ($\gamma_0(x) = x$, factor $a_j$ restored, zero constant terms), proves that
   `gammaStageODE a` is its unique solution starting $x + \sum_{k=1}^j a_k x^2 + O(x^3)$, and
   proves explicit Erratum 4 counterexamples for literal Eq. (9) ($\gamma_0 = 0$ and omitted $a_j$).
3. **Eq. (10) and linear constraints**: proves equivalence of membership in
   $\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ between `gammaStageODE a` and `outerLabelODE a`,
   derives the pole-cleared linear differential system `\label{Aode}` and its `conjStepOp`
   reformulation, extracts the order-0 and order-1 constraints on
   $c_j = [x^0]\mathcal{A}^\alpha_\beta \gamma_j$ and
   $d_j = [x^1]\mathcal{A}^\alpha_\beta \gamma_j$, and solves for $c_k$, $d_k$, and
   `\label{beta_eq}`.
4. **Sharp Theorem 4.1, Corollary 4.2, Yukawa satisfaction, and Erratum 5**: proves the
   combinatorial telescoping identity, sharp Theorem 4.1
   (`eq_transseriesAlpha_and_beta_of_isFactoriallyDivergent`) and Corollary 4.2
   (`anomalousDimODE_asymptotics_of_isFactoriallyDivergent`) under the non-vanishing Stokes
   hypothesis $[x^0]\mathcal{A}^\alpha_\beta \gamma \ne 0$, the all-orders bridge to
   `transseriesProfile a q`, unconditional joint satisfaction on the Yukawa model, and Erratum 5
   counterexamples at $(3, 0)$ and $(2, 3/2)$.

## Main declarations

- `Papers.arxiv_2408_15883.IsStageODESolution`,
  `Papers.arxiv_2408_15883.eq_gammaStageODE_of_isStageODESolution`: corrected Eq. (9)
  characterization and uniqueness.
- `Papers.arxiv_2408_15883.asymptoticDeriv_gammaStageODE_eq`: pole-cleared Eq. (10) system.
- `Papers.arxiv_2408_15883.eq_transseriesAlpha_and_beta_of_isFactoriallyDivergent`: sharp
  Theorem 4.1.
- `Papers.arxiv_2408_15883.anomalousDimODE_asymptotics_of_isFactoriallyDivergent`: sharp
  Corollary 4.2.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`, Section 4.1,
  lines 671–820):
  - Lines 688–704 (Properties a–b) & 720–723 (Prop. 14): `FactorialRingProperties`.
  - Lines 710–713: `CorrectedEq9AndErratum4`.
  - Lines 714–765: `Eq10AndLinearConstraints`.
  - Lines 768–820:
    `Theorem41Corollary42AndErratum5`.

## Formalization Notes

- Section 4.1, Eq. (9) (`\label{ode}`, lines 711–713): `eq_zero_of_literal_eq9` and
  `literal_eq9_with_X_ne_anomalousDimODE` formalize the literal-source counterexamples.
- Section 4.1, Theorem 4.1 & Corollary 4.2:
  `erratum5_counterexample_three_zero` and `erratum5_counterexample_two_three_halves` show why
  $[x^0]\mathcal{A}^\alpha_\beta \gamma \ne 0$ is necessary.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

section FactorialRingProperties

private theorem X_mul_cancel {R : Type*} [CommRing R] {f g : PowerSeries R}
    (h : X * f = X * g) : f = g := by
  ext n
  simpa only [coeff_succ_X_mul] using congrArg (coeff (n + 1)) h

private theorem coeff_mul_eq_sum_range {R : Type*} [CommRing R] (n : ℕ) (f g : PowerSeries R) :
    coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ coeff i f * coeff j g]

private theorem two_eq_C_two {R : Type*} [CommRing R] :
    (2 : PowerSeries R) = C (2 : R) :=
  (map_ofNat C 2).symm

/-- Property (a) polynomial closure: multiplying $f \in \mathbb{R}^\alpha_\beta\llbracket x
\rrbracket$ by $p \in \mathbb{R}[x]$ preserves membership and commutes with
$\mathcal{A}^\alpha_\beta$. -/
theorem isFactoriallyDivergent_polynomial_mul {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) (p : Polynomial ℝ) :
    IsFactoriallyDivergent α β ((p : PowerSeries ℝ) * f) ∧
      asymptoticDeriv α β ((p : PowerSeries ℝ) * f) =
        (p : PowerSeries ℝ) * asymptoticDeriv α β f := by
  have hp := isFactoriallyDivergent_coe_polynomial hf.alpha_pos β p
  refine ⟨hp.mul hf, ?_⟩
  rw [asymptoticDeriv_mul hp hf, asymptoticDeriv_coe_polynomial, zero_mul, zero_add]

/-- Property (b) in `LaurentSeries ℝ` (lines 700–702): if $f \in \mathbb{R}^\alpha_\beta\llbracket
x \rrbracket$, then $\partial_x f \in \mathbb{R}^\alpha_{\beta + 2}\llbracket x \rrbracket \subset
x^{-2}\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ and its $\mathcal{A}^\alpha_\beta$-image
matches $(\alpha^{-1} x^{-2} - \beta x^{-1} + \partial_x) \mathcal{A}^\alpha_\beta f$. -/
theorem asymptoticDeriv_derivative_laurent {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    IsFactoriallyDivergent α (β + 2) (derivative f) ∧
      HahnSeries.single (-2 : ℤ) (1 : ℝ) *
          (asymptoticDeriv α (β + 2) (derivative f) : LaurentSeries ℝ) =
        (HahnSeries.single (-2 : ℤ) α⁻¹ - HahnSeries.single (-1 : ℤ) β) *
            (asymptoticDeriv α β f : LaurentSeries ℝ) +
          ((derivative (asymptoticDeriv α β f) : PowerSeries ℝ) : LaurentSeries ℝ) :=
  ⟨hf.derivative, ofPowerSeries_asymptoticDeriv_derivative hf⟩

/-- Property (b) for the pointing operator: $x (2x\partial_x - 1) f \in
\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ whenever $f \in \mathbb{R}^\alpha_\beta\llbracket
x \rrbracket$, with $\mathcal{A}^\alpha_\beta(x (2x\partial_x - 1) f) =
2\alpha^{-1} \mathcal{A}^\alpha_\beta f + x ((2x\partial_x - 1) - 2\beta)
\mathcal{A}^\alpha_\beta f$. -/
theorem isFactoriallyDivergent_X_mul_pointingOp {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    IsFactoriallyDivergent α β (X * pointingOp f) ∧
      asymptoticDeriv α β (X * pointingOp f) =
        2 * C α⁻¹ * asymptoticDeriv α β f +
          X * (pointingOp (asymptoticDeriv α β f) - C (2 * β) * asymptoticDeriv α β f) := by
  have hα := hf.alpha_pos
  have h1 : IsFactoriallyDivergent α β (2 * (X ^ 2 * derivative f)) := by
    rw [two_eq_C_two]
    exact (isFactoriallyDivergent_C hα β 2).mul hf.X_sq_mul_derivative
  have h2 : IsFactoriallyDivergent α β (X * f) := hf.X_mul
  have heq : X * pointingOp f = 2 * (X ^ 2 * derivative f) - X * f := by
    rw [pointingOp_def, mul_sub, pow_two]; ring
  refine ⟨by rw [heq]; exact h1.sub h2, ?_⟩
  rw [heq, asymptoticDeriv_sub h1 h2, two_eq_C_two,
    asymptoticDeriv_mul (isFactoriallyDivergent_C hα β 2) hf.X_sq_mul_derivative,
    asymptoticDeriv_C, zero_mul, zero_add, asymptoticDeriv_X_sq_mul_derivative hf,
    asymptoticDeriv_X_mul hf, pointingOp_def, ← two_eq_C_two]
  have h2b : C (2 * β) = (2 : PowerSeries ℝ) * C β := by
    rw [map_mul, ← two_eq_C_two]
  rw [h2b]
  ring

/-- Shifted pointing-operator membership: $(2x\partial_x - 1) f \in
\mathbb{R}^\alpha_{\beta + 1}\llbracket x \rrbracket$ whenever $f \in
\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$. -/
theorem isFactoriallyDivergent_pointingOp_add_one {α β : ℝ} {f : PowerSeries ℝ}
    (hf : IsFactoriallyDivergent α β f) :
    IsFactoriallyDivergent α (β + 1) (pointingOp f) ∧
      asymptoticDeriv α (β + 1) (pointingOp f) =
        2 * C α⁻¹ * asymptoticDeriv α β f +
          X * (pointingOp (asymptoticDeriv α β f) - C (2 * β) * asymptoticDeriv α β f) := by
  have hα := hf.alpha_pos
  have h1 : IsFactoriallyDivergent α (β + 1) (2 * (X * derivative f)) := by
    rw [two_eq_C_two]
    exact (isFactoriallyDivergent_C hα (β + 1) 2).mul hf.X_mul_derivative
  have h2 : IsFactoriallyDivergent α (β + 1) f := by
    simpa only [Nat.cast_one] using hf.add_nat 1
  have heq : pointingOp f = 2 * (X * derivative f) - f := pointingOp_def f
  refine ⟨by rw [heq]; exact h1.sub h2, ?_⟩
  have hadd : asymptoticDeriv α (β + 1) f = X * asymptoticDeriv α β f := by
    simpa only [Nat.cast_one, pow_one] using asymptoticDeriv_add_nat hf 1
  rw [heq, asymptoticDeriv_sub h1 h2, two_eq_C_two,
    asymptoticDeriv_mul (isFactoriallyDivergent_C hα (β + 1) 2) hf.X_mul_derivative,
    asymptoticDeriv_C, zero_mul, zero_add, asymptoticDeriv_X_mul_derivative hf, hadd,
    pointingOp_def, ← two_eq_C_two]
  have h2b : C (2 * β) = (2 : PowerSeries ℝ) * C β := by
    rw [map_mul, ← two_eq_C_two]
  rw [h2b]
  ring

private theorem exists_eq_X_pow_mul_iff {R : Type*} [CommRing R] (k : ℕ) (g : PowerSeries R) :
    (∃ h : PowerSeries R, g = X ^ k * h) ↔ ∀ j < k, coeff j g = 0 := by
  constructor
  · rintro ⟨h, rfl⟩ j hj
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ by omega]
  · intro hzero
    refine ⟨PowerSeries.mk fun n ↦ coeff (n + k) g, ?_⟩
    ext n
    by_cases hkn : k ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [add_comm k d, coeff_X_pow_mul, coeff_mk]
    · push Not at hkn
      rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ by omega, hzero n hkn]

/-- Proposition 14 (`\cite[Proposition 14]{Bgenfun}`, lines 720–723): $f \in
\mathbb{R}^\alpha_{\beta - k}\llbracket x \rrbracket$ if and only if $f \in
\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ and $\mathcal{A}^\alpha_\beta f \in
x^k \mathbb{R}\llbracket x \rrbracket$, in which case $x^k (\mathcal{A}^\alpha_{\beta - k} f)(x) =
(\mathcal{A}^\alpha_\beta f)(x)$. -/
theorem prop14_isFactoriallyDivergent_sub_nat_iff {α β : ℝ} {f : PowerSeries ℝ} (k : ℕ) :
    (IsFactoriallyDivergent α (β - (k : ℝ)) f ↔
      IsFactoriallyDivergent α β f ∧ ∃ h : PowerSeries ℝ, asymptoticDeriv α β f = X ^ k * h) ∧
    (IsFactoriallyDivergent α (β - (k : ℝ)) f →
      X ^ k * asymptoticDeriv α (β - (k : ℝ)) f = asymptoticDeriv α β f) :=
  ⟨by rw [isFactoriallyDivergent_sub_nat_iff, exists_eq_X_pow_mul_iff],
   fun hf ↦ X_pow_mul_asymptoticDeriv_sub_nat hf⟩

end FactorialRingProperties

section CorrectedEq9AndErratum4

/-- Corrected triangular ODE system of Eq. (9) (`\label{ode}`, lines 711–713) in the
zero-constant-term power series space, with $\gamma_0(x) = x$ and the factor $a_j$ restored. -/
structure IsStageODESolution {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (γ : Fin (m + 1) → PowerSeries R) : Prop where
  /-- Perturbative normalization $[x^0]\gamma_j = 0$ for all $0 \le j \le m$. -/
  constantCoeff_γ : ∀ j : Fin (m + 1), constantCoeff (γ j) = 0
  /-- Initial stage $\gamma_0(x) = x$. -/
  zero_stage : γ 0 = X
  /-- Stage difference equation $\gamma_j - \gamma_{j-1} = a_j \gamma_m (2x\partial_x - 1)\gamma_j$.
  -/
  step_eq : ∀ j : Fin m,
    γ j.succ - γ j.castSucc = C (a j) * γ (Fin.last m) * pointingOp (γ j.succ)

/-- `gammaStageODE a` satisfies the corrected triangular ODE system `IsStageODESolution a`. -/
theorem isStageODESolution_gammaStageODE {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R) :
    IsStageODESolution a (gammaStageODE a) where
  constantCoeff_γ := constantCoeff_gammaStageODE a
  zero_stage := gammaStageODE_zero a
  step_eq j := by rw [gammaStageODE_succ_sub, outerLabelODE_eq, anomalousDimODE_def]

/-- Uniqueness of the zero-constant-term solution to the corrected Eq. (9) system, identifying
$\gamma_j$ with `gammaStageODE a j` and $\gamma_m$ with `anomalousDimODE a`. -/
theorem eq_gammaStageODE_of_isStageODESolution {R : Type*} [CommRing R] {m : ℕ} {a : Fin m → R}
    {γ : Fin (m + 1) → PowerSeries R} (h : IsStageODESolution a γ) :
    γ = gammaStageODE a ∧ γ (Fin.last m) = anomalousDimODE a := by
  let L : Fin m → PowerSeries R := fun j ↦ γ j.succ - γ j.castSucc
  have hsum : ∀ (k : ℕ) (hk : k ≤ m),
      X + ∑ i : Fin m with i.1 < k, L i = γ ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      have hemp : ({i : Fin m | i.1 < 0} : Finset (Fin m)) = ∅ := by ext i; simp
      rw [hemp, sum_empty, add_zero]
      exact h.zero_stage.symm
    | succ k ih =>
      have hk_m : k < m := by omega
      let rk : Fin m := ⟨k, hk_m⟩
      have hsplit : ({i : Fin m | i.1 < k + 1} : Finset (Fin m)) =
          insert rk ({i : Fin m | i.1 < k} : Finset (Fin m)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
        rw [Fin.ext_iff]; dsimp [rk]; omega
      have hnot : rk ∉ ({i : Fin m | i.1 < k} : Finset (Fin m)) := by simp [rk]
      rw [hsplit, sum_insert hnot, add_comm (L rk), ← add_assoc, ih (by omega)]
      have hcast : (⟨k, by omega⟩ : Fin (m + 1)) = rk.castSucc := rfl
      have hsucc : (⟨k + 1, by omega⟩ : Fin (m + 1)) = rk.succ := rfl
      rw [hcast, hsucc]
      dsimp only [L]
      abel
  have huniv : ({i : Fin m | i.1 < m} : Finset (Fin m)) = univ := by ext i; simp
  have hcomb : IsCombDESolution a (γ (Fin.last m)) L := by
    refine ⟨h.constantCoeff_γ (Fin.last m), fun j ↦ ?_, ?_, fun j ↦ ?_⟩
    · dsimp only [L]; rw [map_sub, h.constantCoeff_γ, h.constantCoeff_γ, sub_zero]
    · have hm := hsum m le_rfl
      rw [huniv] at hm
      exact hm.symm
    · have hfil : ({i : Fin m | i ≤ j} : Finset (Fin m)) =
          ({i : Fin m | i.1 < j.1 + 1} : Finset (Fin m)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega
      rw [hfil, hsum (j.1 + 1) (by omega)]
      exact h.step_eq j
  obtain ⟨_, hL_eq⟩ := eq_anomalousDimODE_of_isCombDESolution hcomb
  have hγ_eq : γ = gammaStageODE a := by
    funext j
    have hj := hsum j.1 (Nat.lt_succ_iff.mp j.isLt)
    have hL_sum : ∑ i : Fin m with i.1 < j.1, L i =
        ∑ i : Fin m with i.succ ≤ j, outerLabelODE a i := by
      rw [hL_eq]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_succ]
      omega
    rw [hL_sum, ← gammaStageODE_eq_X_add_sum] at hj
    exact hj.symm
  refine ⟨hγ_eq, ?_⟩
  rw [hγ_eq, anomalousDimODE_def]

/-- Low-order expansion $\gamma_j(x) = x + \bigl(\sum_{i < j} a_i\bigr) x^2 + O(x^3)$ of the
stages of the corrected Eq. (9) solution. -/
theorem gammaStageODE_low_order {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (j : Fin (m + 1)) :
    coeff 0 (gammaStageODE a j) = 0 ∧
      coeff 1 (gammaStageODE a j) = 1 ∧
      coeff 2 (gammaStageODE a j) = ∑ i : Fin m with i.1 < j.1, a i ∧
      ∀ n < 3, coeff n (gammaStageODE a j -
        (X + C (∑ i : Fin m with i.1 < j.1, a i) * X ^ 2)) = 0 := by
  have h0 : coeff 0 (gammaStageODE a j) = 0 := by rw [coeff_gammaStageODE, gammaStageCoeff_zero]
  have h1 : coeff 1 (gammaStageODE a j) = 1 := by rw [coeff_gammaStageODE, gammaStageCoeff_one]
  have h2 : coeff 2 (gammaStageODE a j) = ∑ i : Fin m with i.1 < j.1, a i := by
    rw [coeff_gammaStageODE, gammaStageCoeff_add_two (n := 0)]
    have hfil : ({i : Fin m | i.succ ≤ j} : Finset (Fin m)) =
        ({i : Fin m | i.1 < j.1} : Finset (Fin m)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_succ]; omega
    rw [hfil]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [outerLabelCoeff_add_two (n := 0)]
    simp only [Icc_self, sum_singleton, Nat.cast_one, gammaStageCoeff_one]
    rw [anomalousDimCoeff_one]; ring
  have hX0 : coeff 0 (X : PowerSeries R) = 0 := by simp [coeff_X]
  have hX1 : coeff 1 (X : PowerSeries R) = 1 := by simp [coeff_X]
  have hX2 : coeff 2 (X : PowerSeries R) = 0 := by simp [coeff_X]
  have hXsq0 : coeff 0 (X ^ 2 : PowerSeries R) = 0 := by
    rw [pow_two, coeff_mul_eq_sum_range, range_one, sum_singleton, hX0, mul_zero]
  have hXsq1 : coeff 1 (X ^ 2 : PowerSeries R) = 0 := by
    rw [pow_two, coeff_mul_eq_sum_range, sum_range_succ, range_one, sum_singleton,
      Nat.sub_zero, Nat.sub_self, hX0, hX1, zero_mul, mul_zero, add_zero]
  have hXsq2 : coeff 2 (X ^ 2 : PowerSeries R) = 1 := by
    rw [pow_two, coeff_mul_eq_sum_range, sum_range_succ, sum_range_succ, range_one,
      sum_singleton, hX0, hX1, hX2]
    ring
  refine ⟨h0, h1, h2, fun n hn ↦ ?_⟩
  rcases n with _ | _ | _ | n
  · rw [map_sub, map_add, h0, hX0, coeff_C_mul, hXsq0, mul_zero, add_zero, sub_self]
  · rw [map_sub, map_add, h1, hX1, coeff_C_mul, hXsq1, mul_zero, add_zero, sub_self]
  · rw [map_sub, map_add, h2, hX2, zero_add, coeff_C_mul, hXsq2, mul_one, sub_self]
  · omega

/-- Erratum 4 (part 1): the literal printed Eq. (9) ($\gamma_0 = 0$ and factor $a_j$ omitted,
or even with $a_j$ kept while $\gamma_0 = 0$) admits only the identically zero series in the
zero-constant-term space. -/
theorem eq_zero_of_literal_eq9 {R : Type*} [CommRing R] {m : ℕ} (b : Fin m → R)
    {γ : Fin (m + 1) → PowerSeries R} (hc0 : ∀ j : Fin (m + 1), constantCoeff (γ j) = 0)
    (hγ0 : γ 0 = 0)
    (hstep : ∀ j : Fin m,
      γ j.succ - γ j.castSucc = C (b j) * γ (Fin.last m) * pointingOp (γ j.succ)) :
    ∀ j : Fin (m + 1), γ j = 0 := by
  have hcoeff : ∀ n : ℕ, ∀ j : Fin (m + 1), coeff n (γ j) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n
      · exact fun j ↦ by rw [coeff_zero_eq_constantCoeff, hc0 j]
      · have hprod0 : ∀ j : Fin m,
            coeff (n + 1) (C (b j) * γ (Fin.last m) * pointingOp (γ j.succ)) = 0 := fun j ↦ by
          rw [mul_assoc, coeff_C_mul, coeff_mul_eq_sum_range]
          refine mul_eq_zero_of_right _ (sum_eq_zero fun i hi ↦ ?_)
          have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
          rcases eq_zero_or_pos i with rfl | hi_pos
          · rw [coeff_zero_eq_constantCoeff, hc0 (Fin.last m), zero_mul]
          · rcases eq_zero_or_pos (n + 1 - i) with hni | hni
            · rw [hni, coeff_pointingOp, coeff_zero_eq_constantCoeff, hc0 j.succ, mul_zero,
                mul_zero]
            · rw [ih i (by omega) (Fin.last m), zero_mul]
        have hstep_n : ∀ k : ℕ, ∀ hk : k ≤ m, coeff (n + 1) (γ ⟨k, by omega⟩) = 0 := by
          intro k hk
          induction k with
          | zero =>
            have hz : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
            rw [hz, hγ0, map_zero]
          | succ k ihk =>
            have hk_m : k < m := by omega
            let rk : Fin m := ⟨k, hk_m⟩
            have hs := congrArg (coeff (n + 1)) (hstep rk)
            rw [map_sub, hprod0 rk] at hs
            have hcast : (⟨k, by omega⟩ : Fin (m + 1)) = rk.castSucc := rfl
            have hsucc : (⟨k + 1, by omega⟩ : Fin (m + 1)) = rk.succ := rfl
            rw [← hcast, ihk (by omega), sub_zero] at hs
            rw [hsucc, hs]
        exact fun j ↦ hstep_n j.1 (Nat.lt_succ_iff.mp j.isLt)
  exact fun j ↦ PowerSeries.ext fun n ↦ hcoeff n j

/-- Over any nontrivial ring, `anomalousDimODE a` is nonzero since $[x^1]\gamma(x) = 1$,
showing that the unique solution `0` of literal Eq. (9) is not `anomalousDimODE a`. -/
theorem anomalousDimODE_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (a : Fin m → R) :
    anomalousDimODE a ≠ 0 := by
  intro h0
  have h1 := congrArg (coeff 1) h0
  rw [coeff_anomalousDimODE, anomalousDimCoeff_one, map_zero] at h1
  exact one_ne_zero h1

/-- Erratum 4 (part 2): even when $\gamma_0 = x$ is restored, omitting the factor $a_j$ in Eq. (9)
produces `gammaStageODE (fun _ ↦ 1)`, whose top stage has $[x^2]\gamma_m = m$ and therefore differs
from `anomalousDimODE a` whenever $\sum_{j=1}^m a_j \ne m$ (e.g. $m = 1, a_1 = 2$). -/
theorem literal_eq9_with_X_ne_anomalousDimODE {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (hne : ∑ i : Fin m, a i ≠ (m : R)) {γ : Fin (m + 1) → PowerSeries R}
    (hc0 : ∀ j : Fin (m + 1), constantCoeff (γ j) = 0) (hγ0 : γ 0 = X)
    (hstep : ∀ j : Fin m, γ j.succ - γ j.castSucc = γ (Fin.last m) * pointingOp (γ j.succ)) :
    γ (Fin.last m) ≠ anomalousDimODE a := by
  have hsol : IsStageODESolution (fun _ : Fin m ↦ (1 : R)) γ :=
    ⟨hc0, hγ0, fun j ↦ by rw [map_one, one_mul]; exact hstep j⟩
  have hlast := (eq_gammaStageODE_of_isStageODESolution hsol).2
  intro heq
  have h2 := congrArg (coeff 2) (hlast.symm.trans heq)
  rw [coeff_anomalousDimODE, anomalousDimCoeff_two, coeff_anomalousDimODE,
    anomalousDimCoeff_two, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  exact hne h2.symm

/-- Concrete Erratum 4 witness ($m = 1, a_1 = 2$ over $\mathbb{R}$): omitting $a_1$ yields
$[x^2]\gamma_1 = 1 \ne 2 = [x^2]\gamma_{\mathrm{ODE}}$. -/
theorem erratum4_concrete_witness :
    let a : Fin 1 → ℝ := ![2]
    coeff 2 (anomalousDimODE (fun _ : Fin 1 ↦ (1 : ℝ))) ≠ coeff 2 (anomalousDimODE a) ∧
      anomalousDimODE a ≠ 0 := by
  refine ⟨?_, anomalousDimODE_ne_zero _⟩
  rw [coeff_anomalousDimODE, anomalousDimCoeff_two, coeff_anomalousDimODE, anomalousDimCoeff_two,
    Fin.sum_univ_one, Fin.sum_univ_one]
  norm_num

private noncomputable def negConstYukawaCoeff : ℕ → ℝ
  | 0 => -1
  | 1 => 1
  | n + 2 =>
      ((2 * (n : ℝ) + 3))⁻¹ *
        ∑ k : Fin (n + 1),
          negConstYukawaCoeff (n + 1 - k.1) * (2 * ((k.1 + 1 : ℕ) : ℝ) - 1) *
            negConstYukawaCoeff (k.1 + 1)
termination_by n => n
decreasing_by all_goals omega

private theorem negConstYukawaCoeff_rec (n : ℕ) :
    negConstYukawaCoeff (n + 2) =
      ((2 * (n : ℝ) + 3))⁻¹ *
        ∑ k ∈ Icc 1 (n + 1),
          negConstYukawaCoeff (n + 2 - k) * (2 * (k : ℝ) - 1) * negConstYukawaCoeff k := by
  rw [negConstYukawaCoeff]
  congr 1
  refine Finset.sum_bij (fun (j : Fin (n + 1)) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩, Finset.mem_univ _, by
      rw [Finset.mem_Icc] at hk; dsimp; omega⟩)
    (fun j _ ↦ by
      rw [show n + 2 - (j.1 + 1) = n + 1 - j.1 by omega, Nat.cast_add, Nat.cast_one])

/-- Sharpness of the zero-constant-term restriction in corrected Eq. (9): without
$[x^0]\gamma_j = 0$, for $m = 1, a_1 = 1$ there exists a distinct solution $\gamma_{\mathrm{alt}}$
with $[x^0]\gamma_{\mathrm{alt}, 1} = -1 \ne 0$. -/
theorem erratum4_nonzero_constantCoeff_nonuniqueness :
    ∃ γ : Fin 2 → PowerSeries ℝ,
      γ 0 = X ∧
      (∀ j : Fin 1,
        γ j.succ - γ j.castSucc =
          C ((![(1 : ℝ)] : Fin 1 → ℝ) j) * γ (Fin.last 1) * pointingOp (γ j.succ)) ∧
      constantCoeff (γ (Fin.last 1)) = -1 ∧
      γ ≠ gammaStageODE (![(1 : ℝ)] : Fin 1 → ℝ) := by
  let g : PowerSeries ℝ := PowerSeries.mk negConstYukawaCoeff
  let γ : Fin 2 → PowerSeries ℝ := ![X, g]
  have hg_all : ∀ k : ℕ, coeff k g = negConstYukawaCoeff k := fun k ↦ coeff_mk k _
  have hg0 : coeff 0 g = -1 := by rw [hg_all, negConstYukawaCoeff]
  have hg1 : coeff 1 g = 1 := by rw [hg_all, negConstYukawaCoeff]
  have hstep_eq : g - X = g * pointingOp g := by
    ext n
    rcases n with _ | _ | n
    · rw [map_sub, hg0, coeff_X, ite_eq_right_iff.mpr (by decide), sub_zero,
        coeff_mul_eq_sum_range, range_one, sum_singleton, Nat.sub_zero, hg0, coeff_pointingOp,
        hg0]
      norm_num
    · rw [map_sub, hg1, coeff_X, ite_eq_left rfl, sub_self, coeff_mul_eq_sum_range,
        sum_range_succ, range_one, sum_singleton, Nat.sub_zero, Nat.sub_self, coeff_pointingOp,
        coeff_pointingOp, hg0, hg1]
      norm_num
    · have hg_rec : coeff (n + 2) g = negConstYukawaCoeff (n + 2) := hg_all (n + 2)
      have hX_n : coeff (n + 2) (X : PowerSeries ℝ) = 0 :=
        by rw [coeff_X]; exact ite_eq_right_iff.mpr fun h ↦ by omega
      have hmul : coeff (n + 2) (g * pointingOp g) =
          -(2 * (n : ℝ) + 2) * coeff (n + 2) g +
            ∑ k ∈ Icc 1 (n + 1),
              negConstYukawaCoeff (n + 2 - k) * (2 * (k : ℝ) - 1) * negConstYukawaCoeff k := by
        rw [coeff_mul]
        have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
              coeff p.1 g * coeff p.2 (pointingOp g) =
            ∑ k ∈ range (n + 3), coeff (n + 2 - k) g * coeff k (pointingOp g) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
            coeff i g * coeff k (pointingOp g), ← sum_flip]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk))]
        have hIcc : range (n + 3) = insert 0 (insert (n + 2) (Icc 1 (n + 1))) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hsum, hIcc, sum_insert (by simp), sum_insert (by simp)]
        have hcongr : ∑ k ∈ Icc 1 (n + 1), coeff (n + 2 - k) g * coeff k (pointingOp g) =
            ∑ k ∈ Icc 1 (n + 1),
              negConstYukawaCoeff (n + 2 - k) * (2 * (k : ℝ) - 1) * negConstYukawaCoeff k := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [coeff_pointingOp, hg_all, hg_all]
          ring
        rw [hcongr]
        simp only [Nat.sub_zero, Nat.sub_self, coeff_pointingOp, hg0]
        push_cast
        ring
      rw [map_sub, hX_n, sub_zero, hmul, hg_rec, negConstYukawaCoeff_rec]
      have hpos : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hpos]
      ring
  refine ⟨γ, rfl, fun j ↦ ?_, by simpa [γ, Fin.last, coeff_zero_eq_constantCoeff] using hg0,
    fun heq ↦ ?_⟩
  · fin_cases j
    simpa [γ, Fin.last] using hstep_eq
  · have hc0 := congrArg (fun f : Fin 2 → PowerSeries ℝ ↦ constantCoeff (f 1)) heq
    have h1 : constantCoeff (γ 1) = -1 := by simpa [γ, coeff_zero_eq_constantCoeff] using hg0
    rw [h1, constantCoeff_gammaStageODE] at hc0
    norm_num at hc0

end CorrectedEq9AndErratum4

section Eq10AndLinearConstraints

/-- Equivalence of membership in $\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ between the
cumulative stage series `gammaStageODE a` and the outer-label series `outerLabelODE a` (line 714).
-/
theorem gammaStageODE_isFactoriallyDivergent_iff_outerLabelODE {m : ℕ} (a : Fin m → ℝ)
    {α β : ℝ} (hα : 0 < α) :
    (∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j)) ↔
      (∀ k : Fin m, IsFactoriallyDivergent α β (outerLabelODE a k)) := by
  constructor
  · intro hγ k
    rw [← gammaStageODE_succ_sub]
    exact (hγ k.succ).sub (hγ k.castSucc)
  · intro hL j
    rw [gammaStageODE_eq_X_add_sum]
    refine (isFactoriallyDivergent_X hα β).add ?_
    exact Subalgebra.sum_mem (factoriallyDivergentSubalgebra α β hα) fun k _ ↦ hL k

/-- Membership of `anomalousDimODE a` given `outerLabelODE a k` membership for $\alpha > 0$. -/
theorem anomalousDimODE_isFactoriallyDivergent_of_outerLabelODE {m : ℕ} (a : Fin m → ℝ)
    {α β : ℝ} (hα : 0 < α)
    (hL : ∀ k : Fin m, IsFactoriallyDivergent α β (outerLabelODE a k)) :
    IsFactoriallyDivergent α β (anomalousDimODE a) := by
  rw [anomalousDimODE_def]
  exact (gammaStageODE_isFactoriallyDivergent_iff_outerLabelODE a hα).mpr hL (Fin.last m)

/-- Pole-cleared Eq. (10) (`\label{Aode}`, lines 716–718) in `PowerSeries ℝ`: applying
$\mathcal{A}^\alpha_\beta$ to $x (\gamma_j - \gamma_{j-1}) = a_j \gamma_m \cdot
x(2x\partial_x - 1)\gamma_j$. -/
theorem asymptoticDeriv_gammaStageODE_eq {m : ℕ} (a : Fin m → ℝ) {α β : ℝ}
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j)) (j : Fin m) :
    let A : Fin (m + 1) → PowerSeries ℝ := fun k ↦ asymptoticDeriv α β (gammaStageODE a k)
    X * A j.succ - X * A j.castSucc =
      C (a j) * X * A (Fin.last m) * pointingOp (gammaStageODE a j.succ) +
        C (a j) * anomalousDimODE a *
          (2 * C α⁻¹ * A j.succ +
            X * (pointingOp (A j.succ) - C (2 * β) * A j.succ)) := by
  have hα : 0 < α := (hγ 0).alpha_pos
  have hm : IsFactoriallyDivergent α β (anomalousDimODE a) := by
    rw [anomalousDimODE_def]; exact hγ (Fin.last m)
  obtain ⟨hXp_div, hXp_deriv⟩ := isFactoriallyDivergent_X_mul_pointingOp (hγ j.succ)
  have hprod_div : IsFactoriallyDivergent α β
      (anomalousDimODE a * (X * pointingOp (gammaStageODE a j.succ))) :=
    hm.mul hXp_div
  have hlhs_div : IsFactoriallyDivergent α β (X * gammaStageODE a j.succ) := (hγ j.succ).X_mul
  have hrhs_div : IsFactoriallyDivergent α β (X * gammaStageODE a j.castSucc) :=
    (hγ j.castSucc).X_mul
  have hstep : X * gammaStageODE a j.succ - X * gammaStageODE a j.castSucc =
      C (a j) * (anomalousDimODE a * (X * pointingOp (gammaStageODE a j.succ))) := by
    have h := congrArg (X * ·) ((isStageODESolution_gammaStageODE a).step_eq j)
    rw [← anomalousDimODE_def] at h
    calc X * gammaStageODE a j.succ - X * gammaStageODE a j.castSucc
        = X * (gammaStageODE a j.succ - gammaStageODE a j.castSucc) := by ring
      _ = X * (C (a j) * anomalousDimODE a * pointingOp (gammaStageODE a j.succ)) := h
      _ = C (a j) * (anomalousDimODE a * (X * pointingOp (gammaStageODE a j.succ))) := by ring
  have hder := congrArg (asymptoticDeriv α β) hstep
  rw [asymptoticDeriv_sub hlhs_div hrhs_div, asymptoticDeriv_X_mul (hγ j.succ),
    asymptoticDeriv_X_mul (hγ j.castSucc),
    asymptoticDeriv_mul (isFactoriallyDivergent_C hα β (a j)) hprod_div, asymptoticDeriv_C,
    zero_mul, zero_add, asymptoticDeriv_mul hm hXp_div, hXp_deriv] at hder
  dsimp only
  rw [← anomalousDimODE_def, hder]
  ring

/-- Cancellation of $X$ identifies the $\mathcal{A}^\alpha_\beta$-system of Eq. (10) directly with
the pole-cleared conjugated linearized step operator `conjStepOp` from `Transseries.lean`. -/
theorem asymptoticDeriv_gammaStageODE_conjStepOp {m : ℕ} (a : Fin m → ℝ) {α β : ℝ}
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j)) (j : Fin m) :
    let A : Fin (m + 1) → PowerSeries ℝ := fun k ↦ asymptoticDeriv α β (gammaStageODE a k)
    A j.castSucc =
      conjStepOp (a j) α⁻¹ β (anomalousDimODE a) (gammaStageODE a j.succ)
        (A (Fin.last m)) (A j.succ) := by
  have heq := asymptoticDeriv_gammaStageODE_eq a hγ j
  dsimp only at heq ⊢
  have hXdiv : anomalousDimODE a = X * seriesDivX (anomalousDimODE a) :=
    (X_mul_seriesDivX (constantCoeff_anomalousDimODE a)).symm
  have hmul : X * asymptoticDeriv α β (gammaStageODE a j.castSucc) =
      X * conjStepOp (a j) α⁻¹ β (anomalousDimODE a) (gammaStageODE a j.succ)
        (asymptoticDeriv α β (anomalousDimODE a))
        (asymptoticDeriv α β (gammaStageODE a j.succ)) := by
    have hterm : C (a j) * anomalousDimODE a *
          (2 * C α⁻¹ * asymptoticDeriv α β (gammaStageODE a j.succ)) =
        X * (C (a j) * (C (2 * α⁻¹) * seriesDivX (anomalousDimODE a) *
          asymptoticDeriv α β (gammaStageODE a j.succ))) := by
      conv_lhs => rw [hXdiv, two_eq_C_two, ← map_mul]
      ring
    rw [conjStepOp_def, conjMulPointing_def]
    calc X * asymptoticDeriv α β (gammaStageODE a j.castSucc)
        = X * asymptoticDeriv α β (gammaStageODE a j.succ) -
            (X * asymptoticDeriv α β (gammaStageODE a j.succ) -
              X * asymptoticDeriv α β (gammaStageODE a j.castSucc)) := by abel
      _ = X * asymptoticDeriv α β (gammaStageODE a j.succ) -
            (C (a j) * X * asymptoticDeriv α β (gammaStageODE a (Fin.last m)) *
                pointingOp (gammaStageODE a j.succ) +
              C (a j) * anomalousDimODE a *
                (2 * C α⁻¹ * asymptoticDeriv α β (gammaStageODE a j.succ) +
                  X * (pointingOp (asymptoticDeriv α β (gammaStageODE a j.succ)) -
                    C (2 * β) * asymptoticDeriv α β (gammaStageODE a j.succ)))) := by
            rw [heq]
      _ = X * (asymptoticDeriv α β (gammaStageODE a j.succ) -
            C (a j) * (C (2 * α⁻¹) * seriesDivX (anomalousDimODE a) *
                asymptoticDeriv α β (gammaStageODE a j.succ) +
              anomalousDimODE a * (pointingOp (asymptoticDeriv α β (gammaStageODE a j.succ)) -
                C (2 * β) * asymptoticDeriv α β (gammaStageODE a j.succ))) -
            C (a j) * asymptoticDeriv α β (anomalousDimODE a) *
              pointingOp (gammaStageODE a j.succ)) := by
            rw [mul_add (C (a j) * anomalousDimODE a), hterm, ← anomalousDimODE_def]
            ring
  rw [← anomalousDimODE_def]
  exact X_mul_cancel hmul

/-- Bridging Section 4.1 to Section 4.2: any solution `anomalousDimODE a` with stages in
$\mathbb{R}^\alpha_\beta\llbracket x \rrbracket$ makes $\mathcal{A}^\alpha_\beta \gamma$ an
exact solution of `conjODEChain a α⁻¹ β = 0`. -/
theorem conjODEChain_asymptoticDeriv_anomalousDimODE_eq_zero {m : ℕ} (a : Fin m → ℝ) {α β : ℝ}
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j)) :
    conjODEChain a α⁻¹ β (asymptoticDeriv α β (anomalousDimODE a)) = 0 := by
  have hzero_stage : asymptoticDeriv α β (gammaStageODE a 0) = 0 := by
    rw [gammaStageODE_zero, asymptoticDeriv_X]
  let A : Fin (m + 1) → PowerSeries ℝ := fun k ↦ asymptoticDeriv α β (gammaStageODE a k)
  let Φ : PowerSeries ℝ := asymptoticDeriv α β (anomalousDimODE a)
  have hchain : ∀ (k : ℕ) (hk : k ≤ m),
      conjODEChainAux (fun i : Fin k ↦ a (Fin.castLE hk i)) α⁻¹ β (anomalousDimODE a)
        (gammaStageODE a ⟨k, by omega⟩) Φ (A ⟨k, by omega⟩) = A 0 := by
    intro k hk
    induction k with
    | zero =>
      rw [conjODEChainAux_zero]
      exact congrArg A (Fin.ext rfl)
    | succ k ih =>
      have hk_m : k < m := by omega
      let rk : Fin m := ⟨k, hk_m⟩
      have hstep_γ := odeStepOp_gammaStageODE_succ a rk
      have hstep_A := asymptoticDeriv_gammaStageODE_conjStepOp a hγ rk
      have h1 : (⟨k + 1, by omega⟩ : Fin (m + 1)) = rk.succ := Fin.ext rfl
      have h2 : (fun i : Fin k ↦ a (Fin.castLE hk i.castSucc)) =
          (fun i : Fin k ↦ a (Fin.castLE (by omega) i)) := rfl
      have h3 : a (Fin.castLE hk (Fin.last k)) = a rk := rfl
      have hΦ_eq : Φ = A (Fin.last m) := congrArg (asymptoticDeriv α β) (anomalousDimODE_def a)
      rw [conjODEChainAux_succ, h1, h2, h3, hstep_γ, hΦ_eq, ← hstep_A, ← hΦ_eq]
      exact ih (by omega)
  have hm := hchain m le_rfl
  have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
  have ha : (fun i : Fin m ↦ a (Fin.castLE le_rfl i)) = a := by funext i; rfl
  have hAm : A (Fin.last m) = Φ := congrArg (asymptoticDeriv α β) (anomalousDimODE_def a).symm
  have hγm : gammaStageODE a (Fin.last m) = anomalousDimODE a := (anomalousDimODE_def a).symm
  dsimp only [A] at hm hAm
  rw [hlast, ha, hAm, hγm, ← conjODEChain_def, hzero_stage] at hm
  exact hm

private theorem asymptoticDeriv_gammaStageODE_zero {m : ℕ} (a : Fin m → ℝ) (α β : ℝ) :
    asymptoticDeriv α β (gammaStageODE a 0) = 0 := by
  rw [gammaStageODE_zero, asymptoticDeriv_X]

/-- Order-0 and order-1 coefficient extraction from Eq. (10) (lines 733–734 of `.tex`). -/
theorem asymptoticDeriv_gammaStageODE_coeff_constraints {m : ℕ} (a : Fin m → ℝ) {α β : ℝ}
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j)) :
    let A : Fin (m + 1) → PowerSeries ℝ := fun k ↦ asymptoticDeriv α β (gammaStageODE a k)
    let c : Fin (m + 1) → ℝ := fun k ↦ coeff 0 (A k)
    let d : Fin (m + 1) → ℝ := fun k ↦ coeff 1 (A k)
    c 0 = 0 ∧ d 0 = 0 ∧
      (∀ j : Fin m, c j.succ - c j.castSucc - 2 * a j * α⁻¹ * c j.succ = 0) ∧
      (∀ j : Fin m,
        d j.succ - d j.castSucc - 2 * a j * α⁻¹ * d j.succ -
          a j * (c (Fin.last m) - (2 * β + 1) * c j.succ +
            2 * α⁻¹ * c j.succ * ∑ k : Fin m, a k) = 0) := by
  dsimp only
  have hA0 : asymptoticDeriv α β (gammaStageODE a 0) = 0 :=
    asymptoticDeriv_gammaStageODE_zero a α β
  refine ⟨by rw [hA0, map_zero], by rw [hA0, map_zero], fun j ↦ ?_, fun j ↦ ?_⟩
  · have heq := congrArg (coeff 1) (asymptoticDeriv_gammaStageODE_eq a hγ j)
    dsimp only at heq
    have hpt0 : coeff 0 (pointingOp (gammaStageODE a j.succ)) = 0 := by
      rw [coeff_pointingOp, coeff_gammaStageODE, gammaStageCoeff_zero, mul_zero]
    have hγ0 : coeff 0 (anomalousDimODE a) = 0 := by
      rw [coeff_anomalousDimODE, anomalousDimCoeff_zero]
    have hγ1 : coeff 1 (anomalousDimODE a) = 1 := by
      rw [coeff_anomalousDimODE, anomalousDimCoeff_one]
    have ht1 : coeff 1 (C (a j) * X * asymptoticDeriv α β (gammaStageODE a (Fin.last m)) *
        pointingOp (gammaStageODE a j.succ)) = 0 := by
      rw [show C (a j) * X * asymptoticDeriv α β (gammaStageODE a (Fin.last m)) *
          pointingOp (gammaStageODE a j.succ) =
        X * (C (a j) * (asymptoticDeriv α β (gammaStageODE a (Fin.last m)) *
          pointingOp (gammaStageODE a j.succ))) by ring, coeff_succ_X_mul, coeff_C_mul,
        coeff_mul_eq_sum_range, range_one, sum_singleton, Nat.sub_zero, hpt0, mul_zero, mul_zero]
    let B : PowerSeries ℝ :=
      2 * C α⁻¹ * asymptoticDeriv α β (gammaStageODE a j.succ) +
        X * (pointingOp (asymptoticDeriv α β (gammaStageODE a j.succ)) -
          C (2 * β) * asymptoticDeriv α β (gammaStageODE a j.succ))
    have hB0 : coeff 0 B = 2 * α⁻¹ * coeff 0 (asymptoticDeriv α β (gammaStageODE a j.succ)) := by
      dsimp [B]
      rw [map_add, two_eq_C_two, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_zero_eq_constantCoeff,
        map_mul, constantCoeff_X, zero_mul, add_zero]
      ring
    have ht2 : coeff 1 (C (a j) * anomalousDimODE a * B) =
        2 * a j * α⁻¹ * coeff 0 (asymptoticDeriv α β (gammaStageODE a j.succ)) := by
      rw [mul_assoc, coeff_C_mul, coeff_mul_eq_sum_range, sum_range_succ, range_one, sum_singleton,
        Nat.sub_zero, Nat.sub_self, hγ0, hγ1, hB0]
      ring
    rw [map_sub, coeff_succ_X_mul, coeff_succ_X_mul, map_add, ht1, zero_add, ht2] at heq
    linarith
  · have heq := congrArg (coeff 2) (asymptoticDeriv_gammaStageODE_eq a hγ j)
    dsimp only at heq
    have hγ0 : coeff 0 (anomalousDimODE a) = 0 := by
      rw [coeff_anomalousDimODE, anomalousDimCoeff_zero]
    have hγ1 : coeff 1 (anomalousDimODE a) = 1 := by
      rw [coeff_anomalousDimODE, anomalousDimCoeff_one]
    have hγ2 : coeff 2 (anomalousDimODE a) = ∑ k : Fin m, a k := by
      rw [coeff_anomalousDimODE, anomalousDimCoeff_two]
    have hpt0 : coeff 0 (pointingOp (gammaStageODE a j.succ)) = 0 := by
      rw [coeff_pointingOp, coeff_gammaStageODE, gammaStageCoeff_zero, mul_zero]
    have hpt1 : coeff 1 (pointingOp (gammaStageODE a j.succ)) = 1 := by
      rw [coeff_pointingOp, coeff_gammaStageODE, gammaStageCoeff_one]
      norm_num
    have ht1 : coeff 2 (C (a j) * X * asymptoticDeriv α β (gammaStageODE a (Fin.last m)) *
        pointingOp (gammaStageODE a j.succ)) =
        a j * coeff 0 (asymptoticDeriv α β (gammaStageODE a (Fin.last m))) := by
      rw [show C (a j) * X * asymptoticDeriv α β (gammaStageODE a (Fin.last m)) *
          pointingOp (gammaStageODE a j.succ) =
        X * (C (a j) * (asymptoticDeriv α β (gammaStageODE a (Fin.last m)) *
          pointingOp (gammaStageODE a j.succ))) by ring, coeff_succ_X_mul, coeff_C_mul,
        coeff_mul_eq_sum_range, sum_range_succ, range_one, sum_singleton, Nat.sub_zero,
        Nat.sub_self, hpt0, hpt1]
      ring
    let B : PowerSeries ℝ :=
      2 * C α⁻¹ * asymptoticDeriv α β (gammaStageODE a j.succ) +
        X * (pointingOp (asymptoticDeriv α β (gammaStageODE a j.succ)) -
          C (2 * β) * asymptoticDeriv α β (gammaStageODE a j.succ))
    have hB0 : coeff 0 B = 2 * α⁻¹ * coeff 0 (asymptoticDeriv α β (gammaStageODE a j.succ)) := by
      dsimp [B]
      rw [map_add, two_eq_C_two, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_zero_eq_constantCoeff,
        map_mul, constantCoeff_X, zero_mul, add_zero]
      ring
    have hB1 : coeff 1 B =
        2 * α⁻¹ * coeff 1 (asymptoticDeriv α β (gammaStageODE a j.succ)) -
          (2 * β + 1) * coeff 0 (asymptoticDeriv α β (gammaStageODE a j.succ)) := by
      dsimp [B]
      rw [map_add, two_eq_C_two, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, map_sub,
        coeff_pointingOp, coeff_C_mul]
      push_cast
      ring
    have ht2 : coeff 2 (C (a j) * anomalousDimODE a * B) =
        a j * (coeff 1 B + (∑ k : Fin m, a k) * coeff 0 B) := by
      rw [mul_assoc, coeff_C_mul, coeff_mul_eq_sum_range, sum_range_succ, sum_range_succ,
        range_one, sum_singleton, Nat.sub_zero, Nat.sub_self, hγ0, hγ1, hγ2]
      ring
    rw [map_sub, coeff_succ_X_mul, coeff_succ_X_mul, map_add, ht1, ht2, hB0, hB1] at heq
    linarith

private theorem exists_alpha_eq_two_mul_of_linear_system {F : Type*} [Field F] {m : ℕ}
    (a : Fin m → F) {α : F} (hα : α ≠ 0) {c : Fin (m + 1) → F} (hc0 : c 0 = 0)
    (hc_rel : ∀ j : Fin m, c j.succ - c j.castSucc - 2 * a j * α⁻¹ * c j.succ = 0)
    (hne : ∃ k : Fin (m + 1), c k ≠ 0) :
    ∃ q : Fin m, α = 2 * a q := by
  by_contra hno
  push Not at hno
  have hzero : ∀ (k : ℕ) (hk : k ≤ m), c ⟨k, by omega⟩ = 0 := by
    intro k hk
    induction k with
    | zero => exact hc0
    | succ k ih =>
      have hk_m : k < m := by omega
      let rk : Fin m := ⟨k, hk_m⟩
      have hfac : 1 - 2 * a rk * α⁻¹ ≠ 0 := by
        intro h0
        apply hno rk
        have h1 : 2 * a rk * α⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        calc α = 1 * α := (one_mul α).symm
          _ = (2 * a rk * α⁻¹) * α := by rw [h1]
          _ = 2 * a rk := by rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
      have hrel := hc_rel rk
      have hprod : (1 - 2 * a rk * α⁻¹) * c rk.succ = c rk.castSucc := by
        linear_combination hrel
      have hcast : c rk.castSucc = 0 := ih (by omega)
      rw [hcast] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hfac
  obtain ⟨k, hk⟩ := hne
  exact hk (hzero k.1 (Nat.lt_succ_iff.mp k.isLt))

private theorem coeff_zero_closed_form {F : Type*} [Field F] {m : ℕ} {a : Fin m → F}
    (hinj : Function.Injective a) {q : Fin m} (haq : a q ≠ 0) (h2 : (2 : F) ≠ 0)
    {c : Fin (m + 1) → F} (hc0 : c 0 = 0)
    (hc_rel : ∀ j : Fin m, c j.succ - c j.castSucc - 2 * a j * (2 * a q)⁻¹ * c j.succ = 0) :
    (∀ k : Fin (m + 1), k.1 ≤ q.1 → c k = 0) ∧
    (∀ k : Fin (m + 1), q.1 < k.1 →
      c k = c q.succ * ∏ j : Fin m with q.1 < j.1 ∧ j.1 < k.1, a q / (a q - a j)) := by
  have hle : ∀ (n : ℕ) (hn : n ≤ q.1), c ⟨n, by omega⟩ = 0 := by
    intro n hn
    induction n with
    | zero => exact hc0
    | succ n ih =>
      have hnq : n < q.1 := by omega
      have hqm := q.isLt
      let r : Fin m := ⟨n, by omega⟩
      have hrq : r ≠ q := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [r] at this; omega
      have hsub : a q - a r ≠ 0 := sub_ne_zero.mpr fun heq ↦ hrq (hinj heq).symm
      have hfac : 1 - 2 * a r * (2 * a q)⁻¹ ≠ 0 := by
        rw [show 1 - 2 * a r * (2 * a q)⁻¹ = (a q - a r) / a q by field_simp [haq, h2]]
        exact div_ne_zero hsub haq
      have hprod : (1 - 2 * a r * (2 * a q)⁻¹) * c r.succ = c r.castSucc := by
        linear_combination hc_rel r
      rw [show r.castSucc = (⟨n, by omega⟩ : Fin (m + 1)) from rfl, ih (by omega)] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hfac
  have hgt : ∀ (t : ℕ) (ht : q.1 + 1 + t ≤ m),
      c ⟨q.1 + 1 + t, by omega⟩ =
        c q.succ * ∏ j : Fin m with q.1 < j.1 ∧ j.1 < q.1 + 1 + t, a q / (a q - a j) := by
    intro t ht
    induction t with
    | zero =>
      have hemp : ({j : Fin m | q.1 < j.1 ∧ j.1 < q.1 + 1 + 0} : Finset (Fin m)) = ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      rw [hemp, prod_empty, mul_one]
      rfl
    | succ t ih =>
      let r : Fin m := ⟨q.1 + 1 + t, by omega⟩
      have hrq : r ≠ q := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [r] at this; omega
      have hsub : a q - a r ≠ 0 := sub_ne_zero.mpr fun heq ↦ hrq (hinj heq).symm
      have h1 : 1 - 2 * a r * (2 * a q)⁻¹ = (a q - a r) / a q := by field_simp [haq, h2]
      have hrel : ((a q - a r) / a q) * c r.succ = c r.castSucc := by
        rw [← h1]
        linear_combination hc_rel r
      have hsucc : c r.succ = (a q / (a q - a r)) * c r.castSucc := by
        calc c r.succ = (a q / (a q - a r)) * (((a q - a r) / a q) * c r.succ) := by
              field_simp [haq, hsub]
          _ = (a q / (a q - a r)) * c r.castSucc := by rw [hrel]
      have hsplit : ({j : Fin m | q.1 < j.1 ∧ j.1 < q.1 + 1 + (t + 1)} : Finset (Fin m)) =
          insert r ({j : Fin m | q.1 < j.1 ∧ j.1 < q.1 + 1 + t} : Finset (Fin m)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, r]; omega
      have hnot : r ∉ ({j : Fin m | q.1 < j.1 ∧ j.1 < q.1 + 1 + t} : Finset (Fin m)) := by
        simp [r]
      have hcast : r.castSucc = (⟨q.1 + 1 + t, by omega⟩ : Fin (m + 1)) := rfl
      rw [show (⟨q.1 + 1 + (t + 1), by omega⟩ : Fin (m + 1)) = r.succ from rfl, hsucc, hcast,
        ih (by omega), hsplit, prod_insert hnot]
      ring
  refine ⟨fun k hk ↦ hle k.1 hk, fun k hk ↦ ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  have ht_eq : k.1 = q.1 + 1 + t := by omega
  have hres := hgt t (by omega)
  have hfin : (⟨q.1 + 1 + t, by omega⟩ : Fin (m + 1)) = k := Fin.ext ht_eq.symm
  rw [hfin] at hres
  simpa only [ht_eq] using hres

private theorem coeff_one_closed_form {F : Type*} [Field F] {m : ℕ} {a : Fin m → F}
    (hinj : Function.Injective a) {q : Fin m} (haq : a q ≠ 0) (h2 : (2 : F) ≠ 0) {β : F}
    {c d : Fin (m + 1) → F} (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hc_rel : ∀ j : Fin m, c j.succ - c j.castSucc - 2 * a j * (2 * a q)⁻¹ * c j.succ = 0)
    (hd_rel : ∀ j : Fin m,
      d j.succ - d j.castSucc - 2 * a j * (2 * a q)⁻¹ * d j.succ -
        a j * (c (Fin.last m) - (2 * β + 1) * c j.succ +
          2 * (2 * a q)⁻¹ * c j.succ * ∑ k : Fin m, a k) = 0) :
    ∀ k : Fin (m + 1), k.1 ≤ q.1 →
      d k = c (Fin.last m) *
        ∑ j : Fin m with j.1 < k.1,
          a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i.1 < k.1, a q / (a q - a i) := by
  have hc_lt := (coeff_zero_closed_form hinj haq h2 hc0 hc_rel).1
  have hle : ∀ (n : ℕ) (hn : n ≤ q.1),
      d ⟨n, by omega⟩ = c (Fin.last m) *
        ∑ j : Fin m with j.1 < n,
          a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i.1 < n, a q / (a q - a i) := by
    intro n hn
    induction n with
    | zero =>
      have hemp : ({j : Fin m | j.1 < 0} : Finset (Fin m)) = ∅ := by ext i; simp
      rw [hemp, sum_empty, mul_zero]
      exact hd0
    | succ n ih =>
      have hqm := q.isLt
      let r : Fin m := ⟨n, by omega⟩
      have hrq : r ≠ q := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [r] at this; omega
      have hsub : a q - a r ≠ 0 := sub_ne_zero.mpr fun heq ↦ hrq (hinj heq).symm
      have hcr : c r.succ = 0 := hc_lt r.succ hn
      have hrel := hd_rel r
      rw [hcr, mul_zero, sub_zero, mul_zero, zero_mul, add_zero] at hrel
      have hfac : 1 - 2 * a r * (2 * a q)⁻¹ = (a q - a r) / a q := by field_simp [haq, h2]
      have hd_eq : ((a q - a r) / a q) * d r.succ = d r.castSucc + a r * c (Fin.last m) := by
        rw [← hfac]
        linear_combination hrel
      have hd_succ : d r.succ =
          (a q / (a q - a r)) * d r.castSucc + (a q / (a q - a r)) * a r * c (Fin.last m) := by
        calc d r.succ = (a q / (a q - a r)) * (((a q - a r) / a q) * d r.succ) := by
              field_simp [haq, hsub]
          _ = (a q / (a q - a r)) * (d r.castSucc + a r * c (Fin.last m)) := by rw [hd_eq]
          _ = (a q / (a q - a r)) * d r.castSucc + (a q / (a q - a r)) * a r * c (Fin.last m) := by
              ring
      have hsplit_sum : ({j : Fin m | j.1 < n + 1} : Finset (Fin m)) =
          insert r ({j : Fin m | j.1 < n} : Finset (Fin m)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, r]; omega
      have hnot_r : r ∉ ({j : Fin m | j.1 < n} : Finset (Fin m)) := by simp [r]
      have hprod_r : ({i : Fin m | r.1 ≤ i.1 ∧ i.1 < n + 1} : Finset (Fin m)) = {r} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, r]; omega
      have hprod_j : ∀ j ∈ ({j : Fin m | j.1 < n} : Finset (Fin m)),
          ({i : Fin m | j.1 ≤ i.1 ∧ i.1 < n + 1} : Finset (Fin m)) =
            insert r ({i : Fin m | j.1 ≤ i.1 ∧ i.1 < n} : Finset (Fin m)) := by
        intro j hj
        have hjn : j.1 < n := (mem_filter.mp hj).2
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, r]; omega
      have hcast : r.castSucc = (⟨n, by omega⟩ : Fin (m + 1)) := rfl
      rw [show (⟨n + 1, by omega⟩ : Fin (m + 1)) = r.succ from rfl, hd_succ, hcast, ih (by omega),
        hsplit_sum, sum_insert hnot_r, hprod_r, prod_singleton, mul_add, mul_sum, mul_sum]
      have hsum_congr : ∑ j ∈ ({j : Fin m | j.1 < n} : Finset (Fin m)),
            (a q / (a q - a r)) * (c (Fin.last m) *
              (a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i.1 < n, a q / (a q - a i))) =
          ∑ j ∈ ({j : Fin m | j.1 < n} : Finset (Fin m)),
            c (Fin.last m) * (a j *
              ∏ i : Fin m with j.1 ≤ i.1 ∧ i.1 < n + 1, a q / (a q - a i)) := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hnot_ir : r ∉ ({i : Fin m | j.1 ≤ i.1 ∧ i.1 < n} : Finset (Fin m)) := by simp [r]
        rw [hprod_j j hj, prod_insert hnot_ir]
        ring
      rw [hsum_congr, mul_sum, add_comm]
      congr 1
      ring
  exact fun k hk ↦ hle k.1 hk

/-- Closed-form solutions (lines 755–760 of `.tex`) for `c_k = [x^0] \mathcal{A}^\alpha_\beta
\gamma_k` ($0 \le k \le m$) and `d_k = [x^1] \mathcal{A}^\alpha_\beta \gamma_k` ($0 \le k < q$),
together with Eq. (11) `\label{beta_eq}` at $j = q$ (line 764). -/
theorem linear_constraints_closed_form {m : ℕ} {a : Fin m → ℝ}
    (hinj : Function.Injective a) (ha : ∀ i : Fin m, a i ≠ 0) {α β : ℝ}
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j))
    (hS : constantCoeff (asymptoticDeriv α β (anomalousDimODE a)) ≠ 0) :
    let A : Fin (m + 1) → PowerSeries ℝ := fun k ↦ asymptoticDeriv α β (gammaStageODE a k)
    let c : Fin (m + 1) → ℝ := fun k ↦ coeff 0 (A k)
    let d : Fin (m + 1) → ℝ := fun k ↦ coeff 1 (A k)
    ∃ q : Fin m,
      α = transseriesAlpha a q ∧
      c q.succ ≠ 0 ∧
      (∀ k : Fin (m + 1), k.1 ≤ q.1 → c k = 0) ∧
      (∀ k : Fin (m + 1), q.1 < k.1 →
        c k = c q.succ * ∏ j : Fin m with q.1 < j.1 ∧ j.1 < k.1, α / (α - 2 * a j)) ∧
      (∀ k : Fin (m + 1), k.1 ≤ q.1 →
        d k = c q.succ * (∏ j : Fin m with q.1 < j.1, α / (α - 2 * a j)) *
          ∑ j : Fin m with j.1 < k.1,
            a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i.1 < k.1, α / (α - 2 * a i)) ∧
      -d q.castSucc -
        a q * (c (Fin.last m) - (2 * β + 1) * c q.succ +
          2 * α⁻¹ * c q.succ * ∑ k : Fin m, a k) = 0 := by
  have hα_pos : 0 < α := (hγ 0).alpha_pos
  let c : Fin (m + 1) → ℝ := fun k ↦ coeff 0 (asymptoticDeriv α β (gammaStageODE a k))
  let d : Fin (m + 1) → ℝ := fun k ↦ coeff 1 (asymptoticDeriv α β (gammaStageODE a k))
  obtain ⟨hc0, hd0, hc_rel, hd_rel⟩ := asymptoticDeriv_gammaStageODE_coeff_constraints a hγ
  have hcm_ne : c (Fin.last m) ≠ 0 := by
    simpa only [c, coeff_zero_eq_constantCoeff, anomalousDimODE_def] using hS
  obtain ⟨q, hαq⟩ :=
    exists_alpha_eq_two_mul_of_linear_system a hα_pos.ne' hc0 hc_rel ⟨Fin.last m, hcm_ne⟩
  have haq : a q ≠ 0 := ha q
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  dsimp only [c, d] at hc0 hd0 hc_rel hd_rel hcm_ne
  rw [hαq] at hc0 hd0 hc_rel hd_rel
  obtain ⟨hc_le, hc_gt⟩ := coeff_zero_closed_form
    (c := fun k ↦ coeff 0 (asymptoticDeriv (2 * a q) β (gammaStageODE a k)))
    hinj haq h2 hc0 hc_rel
  have hd_le := coeff_one_closed_form (β := β)
    (c := fun k ↦ coeff 0 (asymptoticDeriv (2 * a q) β (gammaStageODE a k)))
    (d := fun k ↦ coeff 1 (asymptoticDeriv (2 * a q) β (gammaStageODE a k)))
    hinj haq h2 hc0 hd0 hc_rel hd_rel
  rw [← hαq] at hc_le hc_gt hd_le hd_rel
  have hcm_eq : coeff 0 (asymptoticDeriv α β (gammaStageODE a (Fin.last m))) =
      coeff 0 (asymptoticDeriv α β (gammaStageODE a q.succ)) *
        ∏ j : Fin m with q.1 < j.1, α / (α - 2 * a j) := by
    have h := hc_gt (Fin.last m) q.isLt
    have hfil : ({j : Fin m | q.1 < j.1 ∧ j.1 < (Fin.last m).1} : Finset (Fin m)) =
        ({j : Fin m | q.1 < j.1} : Finset (Fin m)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Fin.val_last]; exact and_iff_left j.isLt
    rw [hfil] at h
    refine h.trans (congrArg (coeff 0 (asymptoticDeriv α β (gammaStageODE a q.succ)) * ·)
      (prod_congr rfl fun j _ ↦ ?_))
    rw [hαq]; field_simp [h2]
  have hSq_ne : c q.succ ≠ 0 := fun h0 ↦ by
    dsimp only [c] at h0; rw [h0, zero_mul] at hcm_eq; exact hcm_ne hcm_eq
  refine ⟨q, hαq.trans (transseriesAlpha_apply a q).symm, hSq_ne, hc_le, fun k hk ↦ ?_,
    fun k hk ↦ ?_, ?_⟩
  · refine (hc_gt k hk).trans (congrArg (c q.succ * ·) (prod_congr rfl fun j _ ↦ ?_))
    rw [hαq]; field_simp [h2]
  · refine (hd_le k hk).trans ?_
    dsimp only [c]
    rw [hcm_eq]
    congr 1
    refine sum_congr rfl fun j _ ↦ congrArg (a j * ·) (prod_congr rfl fun i _ ↦ ?_)
    rw [hαq]; field_simp [h2]
  · have hq_rel := hd_rel q
    have hcancel : d q.succ - d q.castSucc - 2 * a q * α⁻¹ * d q.succ = -d q.castSucc := by
      rw [hαq]; field_simp [haq, h2]; ring
    dsimp only [c, d] at hq_rel hcancel ⊢
    rw [hcancel] at hq_rel
    exact hq_rel

end Eq10AndLinearConstraints

section Theorem41Corollary42AndErratum5

private theorem sum_mul_prod_one_sub_div_partial {F : Type*} [Field F] {m : ℕ} (a : Fin m → F)
    {x : F} (hx : x ≠ 0) (r : ℕ) (hr : r < m) :
    ∑ j : Fin m with j.1 ≤ r, a j * ∏ i : Fin m with i.1 < j.1, (x - a i) / x =
      x * (1 - ∏ i : Fin m with i.1 ≤ r, (x - a i) / x) := by
  induction r with
  | zero =>
    let r0 : Fin m := ⟨0, hr⟩
    have hf0 : ({j : Fin m | j.1 ≤ 0} : Finset (Fin m)) = {r0} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, r0]; omega
    have hemp : ({i : Fin m | i.1 < 0} : Finset (Fin m)) = ∅ := by ext i; simp
    rw [hf0, sum_singleton, hemp, prod_empty, mul_one, prod_singleton]
    field_simp [hx]; ring
  | succ r ih =>
    let rr : Fin m := ⟨r + 1, hr⟩
    have hsplit1 : ({j : Fin m | j.1 ≤ r + 1} : Finset (Fin m)) =
        insert rr ({j : Fin m | j.1 ≤ r} : Finset (Fin m)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, rr]; omega
    have hnot1 : rr ∉ ({j : Fin m | j.1 ≤ r} : Finset (Fin m)) := by simp [rr]
    have hlt_eq : ({i : Fin m | i.1 < r + 1} : Finset (Fin m)) =
        ({i : Fin m | i.1 ≤ r} : Finset (Fin m)) := by
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hsplit1, sum_insert hnot1, prod_insert hnot1, ih (by omega)]
    dsimp [rr]
    rw [hlt_eq]
    field_simp [hx]; ring

/-- Combinatorial telescoping identity from the proof of Theorem 4.1 (line 785 of `.tex`):
$\sum_{j=1}^q a_j \prod_{i=1}^{j-1} \frac{a_q - a_i}{a_q} = a_q$. -/
theorem sum_mul_prod_sub_div_eq {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) {q : Fin m}
    (haq : a q ≠ 0) :
    ∑ j : Fin m with j.1 ≤ q.1,
        a j * ∏ i : Fin m with i.1 < j.1, (a q - a i) / a q = a q := by
  rw [sum_mul_prod_one_sub_div_partial a haq q.1 q.isLt]
  have hmem : q ∈ ({i : Fin m | i.1 ≤ q.1} : Finset (Fin m)) := by simp
  rw [prod_eq_zero hmem (by rw [sub_self, zero_div]), sub_zero, mul_one]

/-- Dual combinatorial identity from the proof of Theorem 4.1 (line 781 of `.tex`):
$\sum_{j=1}^q a_j \prod_{i=j,\, i \ne q}^m \frac{a_q}{a_q - a_i} =
a_q \prod_{i \ne q} \frac{a_q}{a_q - a_i}$. -/
theorem sum_mul_prod_div_sub_eq {F : Type*} [Field F] {m : ℕ} {a : Fin m → F}
    (hinj : Function.Injective a) {q : Fin m} (haq : a q ≠ 0) :
    ∑ j : Fin m with j.1 ≤ q.1,
        a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) =
      a q * ∏ i ∈ univ.erase q, a q / (a q - a i) := by
  let P : F := ∏ i ∈ univ.erase q, a q / (a q - a i)
  have hterm : ∀ j ∈ ({j : Fin m | j.1 ≤ q.1} : Finset (Fin m)),
      (a j * ∏ i : Fin m with i.1 < j.1, (a q - a i) / a q) * P =
        a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) := by
    intro j hj
    have hjq : j.1 ≤ q.1 := (mem_filter.mp hj).2
    have hsplit : univ.erase q =
        ({i : Fin m | i.1 < j.1} : Finset (Fin m)) ∪
          ({i : Fin m | j.1 ≤ i.1 ∧ i ≠ q} : Finset (Fin m)) := by
      ext i
      simp only [mem_erase, mem_univ, mem_union, mem_filter]
      constructor
      · rintro ⟨hne, _⟩
        by_cases hij : i.1 < j.1
        · exact Or.inl ⟨trivial, hij⟩
        · exact Or.inr ⟨trivial, by omega, hne⟩
      · rintro (⟨_, hij⟩ | ⟨_, _, hne⟩)
        · exact ⟨fun heq ↦ by rw [heq] at hij; omega, trivial⟩
        · exact ⟨hne, trivial⟩
    have hdisj : Disjoint ({i : Fin m | i.1 < j.1} : Finset (Fin m))
        ({i : Fin m | j.1 ≤ i.1 ∧ i ≠ q} : Finset (Fin m)) :=
      disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    have hcancel : (∏ i : Fin m with i.1 < j.1, (a q - a i) / a q) *
        (∏ i : Fin m with i.1 < j.1, a q / (a q - a i)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun i hi ↦ ?_
      have hij : i.1 < j.1 := (mem_filter.mp hi).2
      have hiq : i ≠ q := fun heq ↦ by rw [heq] at hij; omega
      have hsub : a q - a i ≠ 0 := sub_ne_zero.mpr fun heq ↦ hiq (hinj heq).symm
      field_simp [haq, hsub]
    calc (a j * ∏ i : Fin m with i.1 < j.1, (a q - a i) / a q) * P
        = a j * ((∏ i : Fin m with i.1 < j.1, (a q - a i) / a q) *
            (∏ i : Fin m with i.1 < j.1, a q / (a q - a i))) *
            ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) := by
          dsimp [P]; rw [hsplit, prod_union hdisj]; ring
      _ = a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) := by
          rw [hcancel, mul_one]
  calc ∑ j : Fin m with j.1 ≤ q.1,
          a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i)
      = ∑ j : Fin m with j.1 ≤ q.1,
          (a j * ∏ i : Fin m with i.1 < j.1, (a q - a i) / a q) * P :=
        (sum_congr rfl hterm).symm
    _ = (∑ j : Fin m with j.1 ≤ q.1,
          a j * ∏ i : Fin m with i.1 < j.1, (a q - a i) / a q) * P := (sum_mul _ _ _).symm
    _ = a q * P := by rw [sum_mul_prod_sub_div_eq a haq]

/-- Sharp Theorem 4.1 (`\label{thm fixed alpha beta}`, lines 768–792): assuming distinct
non-vanishing parameters $a_1, \dots, a_m$, membership $\gamma_j \in \mathbb{R}^\alpha_\beta
\llbracket x \rrbracket$, and non-vanishing Stokes constant $[x^0]\mathcal{A}^\alpha_\beta \gamma
\ne 0$, there is a unique index $q$ such that $(\alpha, \beta) = (\alpha_q, \beta_q)$. -/
theorem eq_transseriesAlpha_and_beta_of_isFactoriallyDivergent {m : ℕ} {a : Fin m → ℝ}
    {α β : ℝ} (hinj : Function.Injective a) (ha : ∀ i : Fin m, a i ≠ 0)
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j))
    (hS : constantCoeff (asymptoticDeriv α β (anomalousDimODE a)) ≠ 0) :
    ∃! q : Fin m, α = transseriesAlpha a q ∧ β = transseriesBeta a q := by
  obtain ⟨q, hαq, hSq_ne, _, hc_gt, hd_le, hbeta_eq⟩ :=
    linear_constraints_closed_form hinj ha hγ hS
  refine ⟨q, ⟨hαq, ?_⟩, fun p ⟨hαp, _⟩ ↦ hinj <| mul_left_cancel₀ two_ne_zero <| by
    simpa [transseriesAlpha_apply] using hαp.symm.trans hαq⟩
  have haq : a q ≠ 0 := ha q
  have hα_val : α = 2 * a q := by simpa [transseriesAlpha_apply] using hαq
  have hrat : ∀ i : Fin m, α / (α - 2 * a i) = a q / (a q - a i) := fun i ↦ by
    rw [hα_val]; field_simp [(two_ne_zero : (2 : ℝ) ≠ 0)]
  let c := fun k : Fin (m + 1) ↦ coeff 0 (asymptoticDeriv α β (gammaStageODE a k))
  let d := fun k : Fin (m + 1) ↦ coeff 1 (asymptoticDeriv α β (gammaStageODE a k))
  have hcm : c (Fin.last m) =
      c q.succ * ∏ i : Fin m with q.1 < i.1, a q / (a q - a i) := by
    have h := hc_gt (Fin.last m) q.isLt
    have hfil : ({j : Fin m | q.1 < j.1 ∧ j.1 < (Fin.last m).1} : Finset (Fin m)) =
        ({j : Fin m | q.1 < j.1} : Finset (Fin m)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Fin.val_last]; exact and_iff_left j.isLt
    rw [hfil] at h
    exact h.trans (congrArg (c q.succ * ·) (prod_congr rfl fun i _ ↦ hrat i))
  have hdq : d q.castSucc = c q.succ *
      ∑ j : Fin m with j.1 < q.1,
        a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) := by
    have h := hd_le q.castSucc le_rfl
    dsimp only [Fin.val_castSucc] at h
    dsimp only [d, c]
    rw [h, mul_assoc, mul_sum]
    refine congrArg (c q.succ * ·) (sum_congr rfl fun j hj ↦ ?_)
    have hjq : j.1 < q.1 := (mem_filter.mp hj).2
    have hsplit : ({i : Fin m | j.1 ≤ i.1 ∧ i ≠ q} : Finset (Fin m)) =
        ({i : Fin m | j.1 ≤ i.1 ∧ i.1 < q.1} : Finset (Fin m)) ∪
          ({i : Fin m | q.1 < i.1} : Finset (Fin m)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    have hdisj : Disjoint ({i : Fin m | j.1 ≤ i.1 ∧ i.1 < q.1} : Finset (Fin m))
        ({i : Fin m | q.1 < i.1} : Finset (Fin m)) :=
      disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    have hr1 : ∏ i : Fin m with q.1 < i.1, α / (α - 2 * a i) =
        ∏ i : Fin m with q.1 < i.1, a q / (a q - a i) := prod_congr rfl fun i _ ↦ hrat i
    have hr2 : ∏ i : Fin m with j.1 ≤ i.1 ∧ i.1 < q.1, α / (α - 2 * a i) =
        ∏ i : Fin m with j.1 ≤ i.1 ∧ i.1 < q.1, a q / (a q - a i) :=
      prod_congr rfl fun i _ ↦ hrat i
    rw [hr1, hr2, hsplit, prod_union hdisj]
    ring
  have hsum_comb : d q.castSucc + a q * c (Fin.last m) =
      c q.succ * (a q * ∏ i ∈ univ.erase q, a q / (a q - a i)) := by
    have hlast_fil : ({i : Fin m | q.1 < i.1} : Finset (Fin m)) =
        ({i : Fin m | q.1 ≤ i.1 ∧ i ≠ q} : Finset (Fin m)) := by
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    have hsplit_q : ({j : Fin m | j.1 ≤ q.1} : Finset (Fin m)) =
        insert q ({j : Fin m | j.1 < q.1} : Finset (Fin m)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnot_q : q ∉ ({j : Fin m | j.1 < q.1} : Finset (Fin m)) := by simp
    have hcomb : ∑ j : Fin m with j.1 < q.1,
          a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) +
        a q * ∏ i : Fin m with q.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) =
        a q * ∏ i ∈ univ.erase q, a q / (a q - a i) := by
      have hsum_ins :
          a q * ∏ i : Fin m with q.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) +
            ∑ j : Fin m with j.1 < q.1,
              a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) =
            ∑ j : Fin m with j.1 ≤ q.1,
              a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) := by
        rw [hsplit_q]
        exact (sum_insert hnot_q (f := fun j : Fin m ↦
          a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i))).symm
      rw [add_comm, hsum_ins]
      exact sum_mul_prod_div_sub_eq hinj haq
    calc d q.castSucc + a q * c (Fin.last m)
        = c q.succ * (∑ j : Fin m with j.1 < q.1,
              a j * ∏ i : Fin m with j.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i) +
            a q * ∏ i : Fin m with q.1 ≤ i.1 ∧ i ≠ q, a q / (a q - a i)) := by
          rw [hdq, hcm, ← hlast_fil]; ring
      _ = c q.succ * (a q * ∏ i ∈ univ.erase q, a q / (a q - a i)) := by rw [hcomb]
  have hsum_a : ∑ k : Fin m, a k = a q + ∑ i ∈ univ.erase q, a i :=
    (add_sum_erase univ a (mem_univ q)).symm
  have h2α : 2 * α⁻¹ * a q = 1 := by rw [hα_val]; field_simp [haq, (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hlin : c q.succ * (2 * a q * β) =
      c q.succ * (∑ i ∈ univ.erase q, a i + a q * ∏ i ∈ univ.erase q, a q / (a q - a i)) := by
    have hb : -d q.castSucc -
        a q * (c (Fin.last m) - (2 * β + 1) * c q.succ +
          2 * α⁻¹ * c q.succ * ∑ k : Fin m, a k) = 0 := hbeta_eq
    have hb' : (2 * β + 1) * a q * c q.succ =
        (d q.castSucc + a q * c (Fin.last m)) + (2 * α⁻¹ * a q) * c q.succ * ∑ k : Fin m, a k := by
      linarith
    rw [hsum_comb, h2α, one_mul, hsum_a] at hb'
    linarith
  have h2a_ne : 2 * a q ≠ 0 := mul_ne_zero two_ne_zero haq
  have hbeta' : 2 * a q * β =
      ∑ i ∈ univ.erase q, a i + a q * ∏ i ∈ univ.erase q, a q / (a q - a i) :=
    mul_left_cancel₀ hSq_ne hlin
  rw [transseriesBeta_def]
  calc β = (2 * a q)⁻¹ * (2 * a q * β) := by rw [inv_mul_cancel_left₀ h2a_ne]
    _ = (2 * a q)⁻¹ * (∑ i ∈ univ.erase q, a i + a q * ∏ i ∈ univ.erase q, a q / (a q - a i)) := by
        rw [hbeta']
    _ = (2 * a q)⁻¹ * ∑ i ∈ univ.erase q, a i + 2⁻¹ * ∏ i ∈ univ.erase q, a q / (a q - a i) := by
        field_simp [haq, (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Sharp Theorem 4.1 stated in terms of `outerLabelODE a` membership. -/
theorem eq_transseriesAlpha_and_beta_of_outerLabelODE {m : ℕ} {a : Fin m → ℝ} {α β : ℝ}
    (hinj : Function.Injective a) (ha : ∀ i : Fin m, a i ≠ 0)
    (hL : ∀ k : Fin m, IsFactoriallyDivergent α β (outerLabelODE a k))
    (hS : constantCoeff (asymptoticDeriv α β (anomalousDimODE a)) ≠ 0) :
    ∃! q : Fin m, α = transseriesAlpha a q ∧ β = transseriesBeta a q := by
  have hγ_top : IsFactoriallyDivergent α β (anomalousDimODE a) := by
    by_contra hno
    apply hS
    rw [asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent hno, map_zero]
  have hγ := (gammaStageODE_isFactoriallyDivergent_iff_outerLabelODE a hγ_top.alpha_pos).mpr hL
  exact eq_transseriesAlpha_and_beta_of_isFactoriallyDivergent hinj ha hγ hS

/-- Full all-orders identification: under the sharp hypotheses of Theorem 4.1,
$\mathcal{A}^\alpha_\beta \gamma = S_q \Phi_q$ where $\Phi_q$ is `transseriesProfile a q` from
`Transseries.lean`. -/
theorem asymptoticDeriv_anomalousDimODE_eq_C_mul_transseriesProfile {m : ℕ} {a : Fin m → ℝ}
    {α β : ℝ} (hinj : Function.Injective a) (ha : ∀ i : Fin m, a i ≠ 0)
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j))
    (hS : constantCoeff (asymptoticDeriv α β (anomalousDimODE a)) ≠ 0) :
    ∃! q : Fin m,
      α = transseriesAlpha a q ∧
      β = transseriesBeta a q ∧
      asymptoticDeriv α β (anomalousDimODE a) =
        C (constantCoeff (asymptoticDeriv α β (anomalousDimODE a))) * transseriesProfile a q := by
  obtain ⟨q, ⟨hαq, hβq⟩, huniq⟩ :=
    eq_transseriesAlpha_and_beta_of_isFactoriallyDivergent hinj ha hγ hS
  let S : ℝ := constantCoeff (asymptoticDeriv α β (anomalousDimODE a))
  let Φ : PowerSeries ℝ := S⁻¹ • asymptoticDeriv α β (anomalousDimODE a)
  have hΦ0 : constantCoeff Φ = 1 := by
    dsimp [Φ, S]
    exact inv_mul_cancel₀ hS
  have hΦode : conjODEChain a (transseriesAlpha a q)⁻¹ (transseriesBeta a q) Φ = 0 := by
    rw [← hαq, ← hβq, ← conjODEChainLinear_apply]
    dsimp [Φ]
    rw [LinearMap.map_smul, conjODEChainLinear_apply,
      conjODEChain_asymptoticDeriv_anomalousDimODE_eq_zero a hγ, smul_zero]
  have hprof : Φ = transseriesProfile a q :=
    (existsUnique_transseriesProfile hinj ha q).unique ⟨hΦ0, hΦode⟩
      ⟨constantCoeff_transseriesProfile a q, by
        rw [transseriesAlpha_apply]; exact conjODEChain_transseriesProfile hinj ha q⟩
  refine ⟨q, ⟨hαq, hβq, ?_⟩, fun p ⟨hαp, hβp, _⟩ ↦ huniq p ⟨hαp, hβp⟩⟩
  calc asymptoticDeriv α β (anomalousDimODE a)
      = S • Φ := by dsimp [Φ]; rw [smul_smul, mul_inv_cancel₀ hS, one_smul]
    _ = C S * transseriesProfile a q := by rw [hprof, Algebra.smul_def]; rfl

/-- Sharp Corollary 4.2 (`\label{cor:asymp}`, lines 794–808): under distinct non-vanishing $a_i$,
$L_k \in \mathbb{R}^\alpha_\beta\llbracket x \rrbracket$, and non-vanishing Stokes prefactor
$S_q = [x^0]\mathcal{A}^\alpha_\beta \gamma \ne 0$, the coefficients $g_n = [x^n]\gamma$ admit an
$(\alpha_q, \beta_q)$-factorial expansion and an all-orders reciprocal-$n$ Poincaré expansion
$g_n / (S_q \Gamma^{\alpha_q}_{\beta_q}(n)) \sim 1 + c_1 / n + c_2 / n^2 + \dots$ as $n \to \infty$.
-/
theorem anomalousDimODE_asymptotics_of_isFactoriallyDivergent {m : ℕ} {a : Fin m → ℝ}
    {α β : ℝ} (hinj : Function.Injective a) (ha : ∀ i : Fin m, a i ≠ 0)
    (hL : ∀ k : Fin m, IsFactoriallyDivergent α β (outerLabelODE a k))
    (hS : constantCoeff (asymptoticDeriv α β (anomalousDimODE a)) ≠ 0) :
    ∃! q : Fin m,
      α = transseriesAlpha a q ∧
      β = transseriesBeta a q ∧
      let S : ℝ := constantCoeff (asymptoticDeriv (transseriesAlpha a q)
        (transseriesBeta a q) (anomalousDimODE a))
      S ≠ 0 ∧
      HasFactorialExpansion (2 * a q) (transseriesBeta a q) (anomalousDimODE a)
        (fun k ↦ coeff k (asymptoticDeriv (2 * a q) (transseriesBeta a q) (anomalousDimODE a))) ∧
      ∃ d : ℕ → ℝ, d 0 = 1 ∧
        Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (n : ℕ) ↦ ((n : ℝ) ^ k)⁻¹)
          (fun n : ℕ ↦ coeff n (anomalousDimODE a) /
            (S * Asymptotics.factorialScale (2 * a q) (transseriesBeta a q) n)) d := by
  obtain ⟨q, ⟨hαq, hβq⟩, huniq⟩ := eq_transseriesAlpha_and_beta_of_outerLabelODE hinj ha hL hS
  have hS_q : constantCoeff (asymptoticDeriv (transseriesAlpha a q)
      (transseriesBeta a q) (anomalousDimODE a)) ≠ 0 := by rwa [← hαq, ← hβq]
  have hγ_q : IsFactoriallyDivergent (2 * a q) (transseriesBeta a q) (anomalousDimODE a) := by
    rw [← transseriesAlpha_apply a q, ← hαq, ← hβq]
    by_contra hno
    apply hS
    rw [asymptoticDeriv_eq_zero_of_not_isFactoriallyDivergent hno, map_zero]
  have hexp := hasFactorialExpansion_asymptoticDeriv hγ_q
  obtain ⟨d₀, hd₀_0, hd₀_exp⟩ := hasAllOrdersPoincareExpansion_div_factorialScale hexp
  let S : ℝ := constantCoeff (asymptoticDeriv (transseriesAlpha a q)
    (transseriesBeta a q) (anomalousDimODE a))
  refine ⟨q, ⟨hαq, hβq, hS_q, hexp, fun k ↦ d₀ k / S, ?_, ?_⟩,
    fun p ⟨hαp, hβp, _⟩ ↦ huniq p ⟨hαp, hβp⟩⟩
  · dsimp only
    rw [hd₀_0, coeff_zero_eq_constantCoeff]
    rw [show S = constantCoeff (asymptoticDeriv (2 * a q) (transseriesBeta a q)
      (anomalousDimODE a)) from by dsimp [S]; rw [transseriesAlpha_apply], div_self]
    rwa [← transseriesAlpha_apply a q]
  · intro N
    refine (((hd₀_exp N).const_smul S⁻¹).congr_left (Filter.Eventually.of_forall fun n ↦ ?_))
      |>.congr_coeff fun k _ ↦ ?_
    · dsimp only [S]
      rw [smul_eq_mul, transseriesAlpha_apply]
      ring
    · rw [smul_eq_mul, div_eq_inv_mul]

/-- Equivalent statement of sharp Corollary 4.2 assuming `gammaStageODE a` membership. -/
theorem anomalousDimODE_asymptotics_of_gammaStageODE {m : ℕ} {a : Fin m → ℝ} {α β : ℝ}
    (hinj : Function.Injective a) (ha : ∀ i : Fin m, a i ≠ 0)
    (hγ : ∀ j : Fin (m + 1), IsFactoriallyDivergent α β (gammaStageODE a j))
    (hS : constantCoeff (asymptoticDeriv α β (anomalousDimODE a)) ≠ 0) :
    ∃! q : Fin m,
      α = transseriesAlpha a q ∧
      β = transseriesBeta a q ∧
      let S : ℝ := constantCoeff (asymptoticDeriv (transseriesAlpha a q)
        (transseriesBeta a q) (anomalousDimODE a))
      S ≠ 0 ∧
      HasFactorialExpansion (2 * a q) (transseriesBeta a q) (anomalousDimODE a)
        (fun k ↦ coeff k (asymptoticDeriv (2 * a q) (transseriesBeta a q) (anomalousDimODE a))) ∧
      ∃ d : ℕ → ℝ, d 0 = 1 ∧
        Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (n : ℕ) ↦ ((n : ℝ) ^ k)⁻¹)
          (fun n : ℕ ↦ coeff n (anomalousDimODE a) /
            (S * Asymptotics.factorialScale (2 * a q) (transseriesBeta a q) n)) d :=
  anomalousDimODE_asymptotics_of_isFactoriallyDivergent hinj ha
    ((gammaStageODE_isFactoriallyDivergent_iff_outerLabelODE a (hγ 0).alpha_pos).mp hγ) hS

/-- Direct identification `anomalousDimODE ![1] = yukawaReal`. -/
theorem anomalousDimODE_fin_one_eq_yukawaReal :
    anomalousDimODE (![(1 : ℝ)] : Fin 1 → ℝ) = yukawaReal :=
  yukawaReal_def.symm

private theorem yukawa_stages_of {α β : ℝ} (hα : 0 < α)
    (hy : IsFactoriallyDivergent α β yukawaReal) :
    (∀ j : Fin 2, IsFactoriallyDivergent α β (gammaStageODE (![(1 : ℝ)] : Fin 1 → ℝ) j)) ∧
    (∀ k : Fin 1, IsFactoriallyDivergent α β (outerLabelODE (![(1 : ℝ)] : Fin 1 → ℝ) k)) := by
  have hγ : ∀ j : Fin 2,
      IsFactoriallyDivergent α β (gammaStageODE (![(1 : ℝ)] : Fin 1 → ℝ) j) :=
    Fin.forall_fin_two.mpr
      ⟨by rw [gammaStageODE_zero]; exact isFactoriallyDivergent_X hα β,
       by rw [show (1 : Fin 2) = Fin.last 1 from rfl, ← anomalousDimODE_def,
          anomalousDimODE_fin_one_eq_yukawaReal]; exact hy⟩
  exact ⟨hγ,
    (gammaStageODE_isFactoriallyDivergent_iff_outerLabelODE (![(1 : ℝ)] : Fin 1 → ℝ) hα).mp hγ⟩

/-- Joint intended-domain satisfaction on the Yukawa model ($m = 1, a_1 = 1$): all hypotheses of
sharp Theorem 4.1 and sharp Corollary 4.2 hold unconditionally at $(\alpha, \beta) = (2, 1/2)$,
matching $q = 0$, $(\alpha_0, \beta_0) = (2, 1/2)$, and $S_0 = (e\sqrt{2\pi})^{-1} \ne 0$. -/
theorem yukawa_thm41_cor42_joint_satisfaction :
    let a : Fin 1 → ℝ := ![1]
    Function.Injective a ∧
    (∀ i : Fin 1, a i ≠ 0) ∧
    (∀ j : Fin 2, IsFactoriallyDivergent 2 (1 / 2) (gammaStageODE a j)) ∧
    (∀ k : Fin 1, IsFactoriallyDivergent 2 (1 / 2) (outerLabelODE a k)) ∧
    constantCoeff (asymptoticDeriv 2 (1 / 2) (anomalousDimODE a)) =
      (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ ∧
    constantCoeff (asymptoticDeriv 2 (1 / 2) (anomalousDimODE a)) ≠ 0 ∧
    (transseriesAlpha a 0, transseriesBeta a 0) = (2, 1 / 2) ∧
    ∃ d : ℕ → ℝ, d 0 = 1 ∧
      Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (n : ℕ) ↦ ((n : ℝ) ^ k)⁻¹)
        (fun n : ℕ ↦ coeff n (anomalousDimODE a) /
          ((Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ *
            Asymptotics.factorialScale 2 (1 / 2) n)) d := by
  let a : Fin 1 → ℝ := ![1]
  have hinj : Function.Injective a := fun i j _ ↦ Subsingleton.elim i j
  have ha : ∀ i : Fin 1, a i ≠ 0 := Fin.forall_fin_one.mpr (by norm_num [a])
  obtain ⟨hγ, hL⟩ := yukawa_stages_of (by norm_num) isFactoriallyDivergent_yukawaReal
  have hS_val : constantCoeff (asymptoticDeriv 2 (1 / 2) (anomalousDimODE a)) =
      (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [anomalousDimODE_fin_one_eq_yukawaReal, constantCoeff_asymptoticDeriv_yukawaReal]
  have hS_ne : constantCoeff (asymptoticDeriv 2 (1 / 2) (anomalousDimODE a)) ≠ 0 := by
    rw [anomalousDimODE_fin_one_eq_yukawaReal]
    exact constantCoeff_asymptoticDeriv_yukawaReal_ne_zero
  have hparams : (transseriesAlpha a 0, transseriesBeta a 0) = (2, 1 / 2) := by
    obtain ⟨hα0, hβ0⟩ := transseries_params_fin_one (1 : ℝ) one_ne_zero
    rw [hα0, hβ0]; norm_num
  obtain ⟨q, ⟨_, _, _, _, d, hd0, hd_exp⟩, _⟩ :=
    anomalousDimODE_asymptotics_of_isFactoriallyDivergent hinj ha hL hS_ne
  obtain rfl : q = 0 := Subsingleton.elim q 0
  have hα0 : transseriesAlpha a 0 = 2 := congrArg Prod.fst hparams
  have hβ0 : transseriesBeta a 0 = 1 / 2 := congrArg Prod.snd hparams
  rw [hα0, hβ0, hS_val] at hd_exp
  refine ⟨hinj, ha, hγ, hL, hS_val, hS_ne, hparams, d, hd0, ?_⟩
  simpa only [a, Matrix.cons_val_zero, mul_one] using hd_exp

/-- Erratum 5 counterexample 1 at $(\alpha, \beta) = (3, 0)$ on the Yukawa model: all hypotheses
of Theorem 4.1 except $[x^0]\mathcal{A}^\alpha_\beta \gamma \ne 0$ hold, yet
$\mathcal{A}^3_0 \gamma_{\mathrm{Yukawa}} = 0$ and $(3, 0) \ne (\alpha_0, \beta_0) = (2, 1/2)$. -/
theorem erratum5_counterexample_three_zero :
    let a : Fin 1 → ℝ := ![1]
    Function.Injective a ∧
    (∀ i : Fin 1, a i ≠ 0) ∧
    (∀ j : Fin 2, IsFactoriallyDivergent 3 0 (gammaStageODE a j)) ∧
    (∀ k : Fin 1, IsFactoriallyDivergent 3 0 (outerLabelODE a k)) ∧
    asymptoticDeriv 3 0 (anomalousDimODE a) = 0 ∧
    ¬ ∃ q : Fin 1, (3 : ℝ) = transseriesAlpha a q ∧ (0 : ℝ) = transseriesBeta a q := by
  let a : Fin 1 → ℝ := ![1]
  have hinj : Function.Injective a := fun i j _ ↦ Subsingleton.elim i j
  have ha : ∀ i : Fin 1, a i ≠ 0 := Fin.forall_fin_one.mpr (by norm_num [a])
  obtain ⟨hγ, hL⟩ := yukawa_stages_of (by norm_num) isFactoriallyDivergent_three_zero_yukawaReal
  have hA0 : asymptoticDeriv 3 0 (anomalousDimODE a) = 0 := by
    rw [anomalousDimODE_fin_one_eq_yukawaReal]; exact asymptoticDeriv_three_zero_yukawaReal
  refine ⟨hinj, ha, hγ, hL, hA0, ?_⟩
  rintro ⟨q, hα, _⟩
  obtain rfl : q = 0 := Subsingleton.elim q 0
  rw [transseriesAlpha_apply] at hα
  dsimp [a] at hα; norm_num at hα

/-- Erratum 5 counterexample 2 at $(\alpha, \beta) = (2, 3/2)$ on the Yukawa model: all hypotheses
of Theorem 4.1 hold and even $\mathcal{A}^2_{3/2} \gamma_{\mathrm{Yukawa}} \ne 0$, yet
$[x^0]\mathcal{A}^2_{3/2} \gamma_{\mathrm{Yukawa}} = 0$ and $(2, 3/2) \ne (\alpha_0, \beta_0) =
(2, 1/2)$. -/
theorem erratum5_counterexample_two_three_halves :
    let a : Fin 1 → ℝ := ![1]
    Function.Injective a ∧
    (∀ i : Fin 1, a i ≠ 0) ∧
    (∀ j : Fin 2, IsFactoriallyDivergent 2 (3 / 2) (gammaStageODE a j)) ∧
    (∀ k : Fin 1, IsFactoriallyDivergent 2 (3 / 2) (outerLabelODE a k)) ∧
    asymptoticDeriv 2 (3 / 2) (anomalousDimODE a) ≠ 0 ∧
    constantCoeff (asymptoticDeriv 2 (3 / 2) (anomalousDimODE a)) = 0 ∧
    ¬ ∃ q : Fin 1, (2 : ℝ) = transseriesAlpha a q ∧ (3 / 2 : ℝ) = transseriesBeta a q := by
  let a : Fin 1 → ℝ := ![1]
  have hinj : Function.Injective a := fun i j _ ↦ Subsingleton.elim i j
  have ha : ∀ i : Fin 1, a i ≠ 0 := Fin.forall_fin_one.mpr (by norm_num [a])
  obtain ⟨hγ, hL⟩ :=
    yukawa_stages_of (by norm_num) isFactoriallyDivergent_two_three_halves_yukawaReal
  have ⟨hAne, hAc0⟩ :=
    asymptoticDeriv_two_three_halves_yukawaReal_ne_zero_and_constantCoeff_eq_zero
  rw [← anomalousDimODE_fin_one_eq_yukawaReal] at hAne hAc0
  refine ⟨hinj, ha, hγ, hL, hAne, hAc0, ?_⟩
  rintro ⟨q, _, hβ⟩
  obtain rfl : q = 0 := Subsingleton.elim q 0
  rw [(transseries_params_fin_one (1 : ℝ) one_ne_zero).2] at hβ
  norm_num at hβ

end Theorem41Corollary42AndErratum5

end Papers.arxiv_2408_15883
