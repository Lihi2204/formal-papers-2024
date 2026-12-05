module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17478.ErrorBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Drive Amplitudes and Table I Columns 4–5 (`arXiv:2404.17478`, Sec. IV.A)

This module formalizes the optimal drive amplitudes `Ω_LD`, `Ω_2`, `Ω_4` (`main.tex:469–490,
551–569`, Eqs. `eq:Omega opt LD`, `eq:Omega opt U2`, `eq:Omega opt U4`, `eq:Omega4`) and evaluates
all 8 rows of Columns 4 (`Ω = Ω_LD`) and 5 (`Ω = Ω_4`) of Table I (`main.tex:390–450`).

## Main definitions

* `coeffGate`, `coeffZ2m1`, `coeffZ2m2`, `coeffZ3m1`, `coeffZ3m2`, `coeffZ4Jxy`, `coeffZ4JzSq`,
  `coeffZ4JySq`: the 8 real operator prefactors of Table I Column 3 (matching the `CompositeOp`
  theorems in `ErrorBudget`, `ThirdOrderBudget`, and `FourthOrderBudget`).
* `omegaLD`, `omegaTwo`, `sParam`, `omegaFourSq`, `omegaFour`: the three optimal drive amplitudes
  (`eq:Omega opt LD`, `eq:Omega opt U2`, `eq:Omega4`).

## Main results

* `omegaLD_satisfies_gate_cond`, `omegaTwo_satisfies_bell_cond`, `omegaFourSq_satisfies_quadratic`,
  `omegaFour_pos`, `mainTex554_sign_counterexample`: exact optimality equations and Case-1 sign note
  for `main.tex:554`.
* **Table I, Column 4 (`Ω = Ω_LD`, all 8 rows)**: `tableI_row1_col4` through `tableI_row8_col4`,
  plus `tableI_row5_col4_printed_counterexample` for the factor discrepancy in `main.tex:424`.
* **Table I, Column 5 (`Ω = Ω_4`, all 8 rows)**: `tableI_row1_col5` through `tableI_row8_col5`,
  plus `tableI_row6_col5_printed_counterexample` for the `K^2 - 4 L^4` typo in `main.tex:432`.
* `tableI_z3_z4_sweet_spot_product`: exact competing `η`-scaling at `Ω = Ω_LD` (`Z_3 ~ η^2`
  decreasing with `η` vs. `Z_4 ~ η^{-1}` increasing as `η → 0`, `main.tex:634`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_17478

/-! ### Table I Column 3 Real Prefactors (`main.tex:399–445`) -/

/-- Row 1 (`Gate`, `J_y^2`) prefactor `- K Ω^2 T^2 η^2 / (π (K^2 - L^2))` (`main.tex:400`). -/
def coeffGate (K L Ω T η : ℝ) : ℝ :=
  -(K * Ω ^ 2 * T ^ 2 * η ^ 2) / (Real.pi * (K ^ 2 - L ^ 2))

/-- Row 2 (`Z_2^{(m=1)}`, `J_y^2`) prefactor `K Ω^2 T^2 η^4 (2 n + 1) / (π (K^2 - L^2))`
(`main.tex:407`). -/
def coeffZ2m1 (K L Ω T η : ℝ) (n : ℕ) : ℝ :=
  K * Ω ^ 2 * T ^ 2 * η ^ 4 * (2 * (n : ℝ) + 1) / (Real.pi * (K ^ 2 - L ^ 2))

/-- Row 3 (`Z_2^{(m=2)}`, `J_x^2`) prefactor `- K Ω^2 T^2 η^4 (2 n + 1) / (π (4 K^2 - L^2))`
(`main.tex:414`). -/
def coeffZ2m2 (K L Ω T η : ℝ) (n : ℕ) : ℝ :=
  -(K * Ω ^ 2 * T ^ 2 * η ^ 4 * (2 * (n : ℝ) + 1)) / (Real.pi * (4 * K ^ 2 - L ^ 2))

/-- Row 4 (`Z_3^{(m=1)}`, `J_y (a + a†)`) prefactor `- 2 K^2 Ω^3 T^3 η^5 / (π^2 (K^2 - L^2)^2)`
(`main.tex:420`). -/
def coeffZ3m1 (K L Ω T η : ℝ) : ℝ :=
  -(2 * K ^ 2 * Ω ^ 3 * T ^ 3 * η ^ 5) / (Real.pi ^ 2 * (K ^ 2 - L ^ 2) ^ 2)

/-- Row 5 (`Z_3^{(m=2)}`, `[J_x, J_y^2] (a^2 - (a†)^2)`) prefactor
`K^2 Ω^3 T^3 η^4 / (π^2 (4 K^2 - L^2)(K^2 - L^2))` (`main.tex:424`; negating gives the coefficient
of `J_x (1 - 2 J_y^2) (a^2 - (a†)^2)` matching the minus sign in Column 5, `main.tex:425`). -/
def coeffZ3m2 (K L Ω T η : ℝ) : ℝ :=
  K ^ 2 * Ω ^ 3 * T ^ 3 * η ^ 4 / (Real.pi ^ 2 * (4 * K ^ 2 - L ^ 2) * (K ^ 2 - L ^ 2))

/-- Row 6 (`Z_4^{(m=1)}`, `J_{xy} (a + a†)`) prefactor
`K Ω^4 T^4 η^3 / (π^3 (K^2 - 4 L^2)(K^2 - L^2))` (`main.tex:430`). -/
def coeffZ4Jxy (K L Ω T η : ℝ) : ℝ :=
  K * Ω ^ 4 * T ^ 4 * η ^ 3 / (Real.pi ^ 3 * (K ^ 2 - 4 * L ^ 2) * (K ^ 2 - L ^ 2))

/-- Row 7 (`Z_4^{(m=1)}`, `J_z^2`) prefactor `- K Ω^4 T^4 η^2 / (4 π^3 L^2 (K^2 - 4 L^2))`
(`main.tex:436`). -/
def coeffZ4JzSq (K L Ω T η : ℝ) : ℝ :=
  -(K * Ω ^ 4 * T ^ 4 * η ^ 2) / (4 * Real.pi ^ 3 * L ^ 2 * (K ^ 2 - 4 * L ^ 2))

/-- Row 8 (`Z_4^{(m=1)}`, `J_y^2`) prefactor `K Ω^4 T^4 η^2 / (4 π^3 L^2 (K^2 - L^2))`
(`main.tex:442`). -/
def coeffZ4JySq (K L Ω T η : ℝ) : ℝ :=
  K * Ω ^ 4 * T ^ 4 * η ^ 2 / (4 * Real.pi ^ 3 * L ^ 2 * (K ^ 2 - L ^ 2))

/-! ### Optimal Drive Amplitudes `Ω_LD`, `Ω_2`, and `Ω_4` (`main.tex:469–490, 558–566`) -/

/-- Lowest-order Lamb–Dicke optimal drive amplitude `Ω_LD` (`main.tex:471`, `eq:Omega opt LD`). -/
def omegaLD (K L T η : ℝ) : ℝ :=
  Real.pi / (T * η) * Real.sqrt (K ^ 2 - L ^ 2) / Real.sqrt (2 * K)

/-- Second-order Magnus optimal drive amplitude `Ω_2` incorporating `Z_2^{(m=1)}` and `Z_2^{(m=2)}`
at `n = 0` (`main.tex:487`, Eq. `eq:Omega opt U2`). -/
def omegaTwo (K L T η : ℝ) : ℝ :=
  Real.pi / (T * η) *
    Real.sqrt
      (((K ^ 2 - L ^ 2) * (4 * K ^ 2 - L ^ 2)) /
        (2 * K * (η ^ 2 * (2 * L ^ 2 - 5 * K ^ 2) + (4 * K ^ 2 - L ^ 2))))

/-- Auxiliary parameter `s = √(2 K) L η (1 - η^2)` appearing in `Ω_4` and Table I Column 5
(`main.tex:447, 566`). -/
def sParam (K L η : ℝ) : ℝ :=
  Real.sqrt (2 * K) * L * η * (1 - η ^ 2)

/-- Exact square of `sParam`: `s^2 = 2 K L^2 η^2 (1 - η^2)^2`. -/
theorem sParam_sq {K L η : ℝ} (hK : 0 ≤ K) :
    sParam K L η ^ 2 = 2 * K * L ^ 2 * η ^ 2 * (1 - η ^ 2) ^ 2 := by
  unfold sParam
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

/-- Squared fourth-order optimal drive amplitude `Ω_4^2` (`main.tex:563`, Eq. `eq:Omega4`). -/
def omegaFourSq (K L T η : ℝ) : ℝ :=
  Real.sqrt 2 * Real.pi ^ 2 * L *
      (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) /
    (Real.sqrt K * T ^ 2 * η)

/-- Fourth-order optimal drive amplitude `Ω_4 = √(Ω_4^2)` (`main.tex:563`). -/
def omegaFour (K L T η : ℝ) : ℝ :=
  Real.sqrt (omegaFourSq K L T η)

/-! ### Optimality Equations for `Ω_LD`, `Ω_2`, and `Ω_4` -/

/-- Exact square of `Ω_LD`: `Ω_LD^2 = π^2 (K^2 - L^2) / (2 K T^2 η^2)`. -/
theorem omegaLD_sq {K L T η : ℝ} (hK : 0 < K) (hKL : 0 ≤ K ^ 2 - L ^ 2) :
    omegaLD K L T η ^ 2 = Real.pi ^ 2 * (K ^ 2 - L ^ 2) / (2 * K * T ^ 2 * η ^ 2) := by
  unfold omegaLD
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hKL, Real.sq_sqrt (by positivity)]
  ring

/-- `Ω_LD > 0` whenever `0 < K`, `L < K`, `0 ≤ L`, `0 < T`, `0 < η`. -/
theorem omegaLD_pos {K L T η : ℝ} (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2)
    (hT : 0 < T) (hη : 0 < η) :
    0 < omegaLD K L T η := by
  unfold omegaLD
  positivity

/-- **Optimality of `Ω_LD` (`main.tex:466–472`, Eq. `eq:Omega opt LD`)**:
at `Ω = Ω_LD`, the Gate term `coeffGate` equals `-π/2` (`d_y = -π/2`, `eq:average fidelity dy`). -/
theorem omegaLD_satisfies_gate_cond {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffGate K L (omegaLD K L T η) T η = -(Real.pi / 2) := by
  unfold coeffGate
  rw [omegaLD_sq hK hKL.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hK.ne', hKL.ne', hT, hη]

/-- **Optimality of `Ω_2` (`main.tex:486–489`, Eq. `eq:Omega opt U2`)**:
at `Ω = Ω_2` and `n = 0`, the truncated second-order Bell-fidelity condition
`d_x^{(0)} - d_y^{(0)} = π/2` (`eq:opt Fid cond n0`) is satisfied identically. -/
theorem omegaTwo_satisfies_bell_cond {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (h4KL : 0 < 4 * K ^ 2 - L ^ 2)
    (hdenom : 0 < η ^ 2 * (2 * L ^ 2 - 5 * K ^ 2) + (4 * K ^ 2 - L ^ 2))
    (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ2m2 K L (omegaTwo K L T η) T η 0 -
      (coeffGate K L (omegaTwo K L T η) T η + coeffZ2m1 K L (omegaTwo K L T η) T η 0) =
    Real.pi / 2 := by
  have hsq : omegaTwo K L T η ^ 2 =
      Real.pi ^ 2 * ((K ^ 2 - L ^ 2) * (4 * K ^ 2 - L ^ 2)) /
        (2 * K * T ^ 2 * η ^ 2 * (η ^ 2 * (2 * L ^ 2 - 5 * K ^ 2) + (4 * K ^ 2 - L ^ 2))) := by
    unfold omegaTwo
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    have hden_ne : 2 * K * (η ^ 2 * (2 * L ^ 2 - 5 * K ^ 2) + (4 * K ^ 2 - L ^ 2)) ≠ 0 := by
      positivity
    field_simp [hT, hη, hden_ne]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden_ne : η ^ 2 * (2 * L ^ 2 - 5 * K ^ 2) + (4 * K ^ 2 - L ^ 2) ≠ 0 := hdenom.ne'
  have h4KL_nf : K ^ 2 * 4 - L ^ 2 ≠ 0 := by intro h; linarith
  have hden_nf : η ^ 2 * (2 * L ^ 2 - K ^ 2 * 5) + (K ^ 2 * 4 - L ^ 2) ≠ 0 := by intro h; linarith
  have hfact : coeffZ2m2 K L (omegaTwo K L T η) T η 0 -
      (coeffGate K L (omegaTwo K L T η) T η + coeffZ2m1 K L (omegaTwo K L T η) T η 0) =
      (K * T ^ 2 * η ^ 2 * (η ^ 2 * (2 * L ^ 2 - 5 * K ^ 2) + (4 * K ^ 2 - L ^ 2)) /
        (Real.pi * (K ^ 2 - L ^ 2) * (4 * K ^ 2 - L ^ 2))) * omegaTwo K L T η ^ 2 := by
    unfold coeffZ2m2 coeffGate coeffZ2m1
    simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
    field_simp [hpi, hKL.ne', h4KL.ne', h4KL_nf]
    ring
  rw [hfact, hsq]
  field_simp [hpi, hK.ne', hKL.ne', h4KL.ne', hden_ne, h4KL_nf, hden_nf, hT, hη]

/-- Helper quadratic identity for `r = s - √(s^2 - (K^2 - L^2))`:
`r^2 = 2 s r - (K^2 - L^2)`. -/
private lemma r_sq_eq {s d : ℝ} (hdisc : d ≤ s ^ 2) :
    (s - Real.sqrt (s ^ 2 - d)) ^ 2 = 2 * s * (s - Real.sqrt (s ^ 2 - d)) - d := by
  have hsq : Real.sqrt (s ^ 2 - d) ^ 2 = s ^ 2 - d := Real.sq_sqrt (by linarith)
  nlinarith [hsq]

/-- Positivity of `sParam` when `0 < K`, `0 < L`, `0 < η < 1`. -/
theorem sParam_pos {K L η : ℝ} (hK : 0 < K) (hL : 0 < L) (hη : 0 < η) (hη1 : η < 1) :
    0 < sParam K L η := by
  unfold sParam
  have h1 : 0 < 1 - η ^ 2 := by nlinarith
  positivity

/-- Positivity of `s - √(s^2 - (K^2 - L^2))` when `0 < K^2 - L^2 ≤ s^2` and `0 < s`. -/
theorem sParam_sub_sqrt_pos {K L η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    0 < sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2)) := by
  have hs : 0 < sParam K L η := sParam_pos hK hL hη hη1
  have hlt : Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2)) < sParam K L η := by
    rw [Real.sqrt_lt (by linarith) hs.le]
    linarith
  linarith

/-- Positivity of `omegaFourSq` and `omegaFour` in the physical strong-driving regime. -/
theorem omegaFourSq_pos {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    0 < omegaFourSq K L T η := by
  unfold omegaFourSq
  have hr : 0 < sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2)) :=
    sParam_sub_sqrt_pos hK hL hη hη1 hKL hdisc
  positivity

/-- `omegaFour K L T η ^ 2 = omegaFourSq K L T η`. -/
theorem omegaFour_sq {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    omegaFour K L T η ^ 2 = omegaFourSq K L T η :=
  Real.sq_sqrt (omegaFourSq_pos hK hL hT hη hη1 hKL hdisc).le

/-- Exact algebraic equivalence between the `n = 0` fourth-order `J_y^2` prefactor
`d_y^{(0)} = coeffGate + coeffZ2m1(0) + coeffZ4JySq` and the LHS of `eq:Omega opt U4`
(`main.tex:559`). -/
theorem dy_order4_eq_quadratic_lhs {K L Ω T η : ℝ} (hL : L ≠ 0) (hKL : K ^ 2 - L ^ 2 ≠ 0) :
    -(coeffGate K L Ω T η + coeffZ2m1 K L Ω T η 0 + coeffZ4JySq K L Ω T η) =
      -(K * Ω ^ 2 * T ^ 2 * η ^ 2 *
          (4 * Real.pi ^ 2 * L ^ 2 * η ^ 2 - 4 * Real.pi ^ 2 * L ^ 2 + Ω ^ 2 * T ^ 2)) /
        (4 * Real.pi ^ 3 * L ^ 2 * (K ^ 2 - L ^ 2)) := by
  unfold coeffGate coeffZ2m1 coeffZ4JySq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
  field_simp [hpi, hL, hKL]
  ring

/-- **Optimality of `Ω_4` (`main.tex:559–566`, Eqs. `eq:Omega opt U4`, `eq:Omega4`)**:
`Ω = Ω_4` solves the exact quadratic equation `eq:Omega opt U4` so that
`d_y^{(0)}(Ω_4) = coeffGate + coeffZ2m1(0) + coeffZ4JySq = -π/2`. -/
theorem omegaFourSq_satisfies_quadratic {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    -(K * omegaFourSq K L T η * T ^ 2 * η ^ 2 *
        (4 * Real.pi ^ 2 * L ^ 2 * η ^ 2 - 4 * Real.pi ^ 2 * L ^ 2 +
          omegaFourSq K L T η * T ^ 2)) /
      (4 * Real.pi ^ 3 * L ^ 2 * (K ^ 2 - L ^ 2)) = Real.pi / 2 := by
  set s := sParam K L η
  set r := s - Real.sqrt (s ^ 2 - (K ^ 2 - L ^ 2))
  have hr2 : r ^ 2 = 2 * s * r - (K ^ 2 - L ^ 2) := r_sq_eq hdisc
  have hωT : omegaFourSq K L T η * T ^ 2 =
    Real.sqrt 2 * Real.pi ^ 2 * L * r / (Real.sqrt K * η) := by
    unfold omegaFourSq
    dsimp only [r, s]
    field_simp [hT.ne', (Real.sqrt_pos.mpr hK).ne', hη.ne']
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  have hsq2K : Real.sqrt (2 * K) = Real.sqrt 2 * Real.sqrt K := Real.sqrt_mul (by norm_num) K
  have hsr : Real.sqrt 2 * Real.sqrt K * L * η * (1 - η ^ 2) = s := by
    dsimp only [s]; unfold sParam; rw [hsq2K]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  rw [show K * omegaFourSq K L T η * T ^ 2 * η ^ 2 =
      K * (omegaFourSq K L T η * T ^ 2) * η ^ 2 by ring, hωT]
  field_simp [hpi, hL.ne', hKL.ne', hsK, hη.ne']
  calc
    -(K * Real.sqrt 2 * r * (L * Real.sqrt K * η * 4 * (η ^ 2 - 1) + Real.sqrt 2 * r) * 2)
      = 2 * K * (4 * (Real.sqrt 2 * Real.sqrt K * L * η * (1 - η ^ 2)) * r -
          Real.sqrt 2 ^ 2 * r ^ 2) := by ring
    _ = 2 * K * (4 * s * r - 2 * (2 * s * r - (K ^ 2 - L ^ 2))) := by
          rw [hsr, hsq2, hr2]
    _ = 4 * K * (K ^ 2 - L ^ 2) := by ring
    _ = Real.sqrt K ^ 2 * 4 * (K ^ 2 - L ^ 2) := by rw [hsqK]; ring

/-- Case-1 witness for `main.tex:554`: the printed first term
`- Ω^2 T^2 K η^2 (η^2 - 1) / (π (K^2 - L^2))` has the opposite sign from `coeffGate + coeffZ2m1(0)`
at `K = 28, L = 25, Ω = 1, T = 1, η = 18/100`. -/
theorem mainTex554_sign_counterexample :
    -((1 : ℝ) ^ 2 * 1 ^ 2 * (28 * (18 / 100 : ℝ) ^ 2 * ((18 / 100 : ℝ) ^ 2 - 1)) /
        (Real.pi * (28 ^ 2 - 25 ^ 2))) + coeffZ4JySq 28 25 1 1 (18 / 100) ≠
      coeffGate 28 25 1 1 (18 / 100) + coeffZ2m1 28 25 1 1 (18 / 100) 0 +
        coeffZ4JySq 28 25 1 1 (18 / 100) := by
  unfold coeffGate coeffZ2m1
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (28 * (18 / 100 : ℝ) ^ 2 * (1 - (18 / 100 : ℝ) ^ 2)) / (Real.pi * (28 ^ 2 - 25 ^ 2)) =
      -((28 * (18 / 100 : ℝ) ^ 2 * (1 - (18 / 100 : ℝ) ^ 2)) / (Real.pi * (28 ^ 2 - 25 ^ 2))) := by
    have hsub : -((1 : ℝ) ^ 2 * 1 ^ 2 * (28 * (18 / 100 : ℝ) ^ 2 * ((18 / 100 : ℝ) ^ 2 - 1)) /
          (Real.pi * (28 ^ 2 - 25 ^ 2))) =
        -(28 * 1 ^ 2 * 1 ^ 2 * (18 / 100 : ℝ) ^ 2) / (Real.pi * (28 ^ 2 - 25 ^ 2)) +
          28 * 1 ^ 2 * 1 ^ 2 * (18 / 100 : ℝ) ^ 4 * (2 * (0 : ℕ) + 1) /
            (Real.pi * (28 ^ 2 - 25 ^ 2)) := by
      linarith
    linarith [show (28 * (18 / 100 : ℝ) ^ 2 * (1 - (18 / 100 : ℝ) ^ 2)) /
          (Real.pi * (28 ^ 2 - 25 ^ 2)) =
        -((1 : ℝ) ^ 2 * 1 ^ 2 * (28 * (18 / 100 : ℝ) ^ 2 * ((18 / 100 : ℝ) ^ 2 - 1)) /
          (Real.pi * (28 ^ 2 - 25 ^ 2))) by ring,
      show -((28 * (18 / 100 : ℝ) ^ 2 * (1 - (18 / 100 : ℝ) ^ 2)) /
          (Real.pi * (28 ^ 2 - 25 ^ 2))) =
        -(28 * 1 ^ 2 * 1 ^ 2 * (18 / 100 : ℝ) ^ 2) / (Real.pi * (28 ^ 2 - 25 ^ 2)) +
          28 * 1 ^ 2 * 1 ^ 2 * (18 / 100 : ℝ) ^ 4 * (2 * (0 : ℕ) + 1) /
            (Real.pi * (28 ^ 2 - 25 ^ 2)) by norm_num; ring]
  have hpos : 0 < (28 * (18 / 100 : ℝ) ^ 2 * (1 - (18 / 100 : ℝ) ^ 2)) /
      (Real.pi * (28 ^ 2 - 25 ^ 2)) := by
    have : (0 : ℝ) < 1 - (18 / 100 : ℝ) ^ 2 := by norm_num
    have : (0 : ℝ) < 28 ^ 2 - 25 ^ 2 := by norm_num
    positivity
  linarith

/-! ### Table I, Column 4 (`Ω = Ω_LD`, all 8 rows, `main.tex:401–443`) -/

/-- Table I, Row 1, Column 4 (`Gate` at `Ω_LD`): `-π/2` (`main.tex:401`). -/
theorem tableI_row1_col4 {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffGate K L (omegaLD K L T η) T η = -(Real.pi / 2) :=
  omegaLD_satisfies_gate_cond hK hKL hT hη

/-- Table I, Row 2, Column 4 (`Z_2^{(m=1)}` at `Ω_LD`): `π η^2 (1 + 2 n) / 2` (`main.tex:408`). -/
theorem tableI_row2_col4 {K L T η : ℝ} (n : ℕ)
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ2m1 K L (omegaLD K L T η) T η n = Real.pi * η ^ 2 * (1 + 2 * (n : ℝ)) / 2 := by
  unfold coeffZ2m1
  rw [omegaLD_sq hK hKL.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hK.ne', hKL.ne', hT, hη]
  ring

/-- Table I, Row 3, Column 4 (`Z_2^{(m=2)}` at `Ω_LD`):
`- π η^2 (K^2 - L^2) (2 n + 1) / (2 (4 K^2 - L^2))` (`main.tex:415`). -/
theorem tableI_row3_col4 {K L T η : ℝ} (n : ℕ)
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (h4KL : 4 * K ^ 2 - L ^ 2 ≠ 0)
    (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ2m2 K L (omegaLD K L T η) T η n =
      -(Real.pi * η ^ 2 * (K ^ 2 - L ^ 2) * (2 * (n : ℝ) + 1)) / (2 * (4 * K ^ 2 - L ^ 2)) := by
  unfold coeffZ2m2
  rw [omegaLD_sq hK hKL.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply mul_right_cancel₀ h4KL
  field_simp [hpi, hK.ne', h4KL, hT, hη]

/-- Helper cube of `Ω_LD`: `Ω_LD^3 T^3 = π^3 (K^2 - L^2) √(K^2 - L^2) / (2 K √(2 K) η^3)`. -/
private lemma omegaLD_cube_mul_T_cube {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 ≤ K ^ 2 - L ^ 2) (hT : T ≠ 0) :
    omegaLD K L T η ^ 3 * T ^ 3 =
      Real.pi ^ 3 * (K ^ 2 - L ^ 2) * Real.sqrt (K ^ 2 - L ^ 2) /
        (2 * K * Real.sqrt (2 * K) * η ^ 3) := by
  have hsq := omegaLD_sq (T := T) (η := η) hK hKL
  have h3 : omegaLD K L T η ^ 3 = omegaLD K L T η ^ 2 * omegaLD K L T η := by ring
  rw [h3, hsq]
  unfold omegaLD
  field_simp [hT]

/-- Table I, Row 4, Column 4 (`Z_3^{(m=1)}` at `Ω_LD`):
`- π η^2 √(K / (2 (K^2 - L^2)))` (`main.tex:420`). -/
theorem tableI_row4_col4 {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ3m1 K L (omegaLD K L T η) T η =
      -(Real.pi * η ^ 2 * Real.sqrt (K / (2 * (K ^ 2 - L ^ 2)))) := by
  unfold coeffZ3m1
  rw [show 2 * K ^ 2 * omegaLD K L T η ^ 3 * T ^ 3 * η ^ 5 =
      2 * K ^ 2 * (omegaLD K L T η ^ 3 * T ^ 3) * η ^ 5 by ring,
    omegaLD_cube_mul_T_cube hK hKL.le hT]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs2K : Real.sqrt (2 * K) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsKL : Real.sqrt (K ^ 2 - L ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hKL).ne'
  have hsqrt_id :
      K * Real.sqrt (K ^ 2 - L ^ 2) / (Real.sqrt (2 * K) * (K ^ 2 - L ^ 2)) =
        Real.sqrt (K / (2 * (K ^ 2 - L ^ 2))) := by
    rw [Real.sqrt_div hK.le, Real.sqrt_mul (by norm_num) (K ^ 2 - L ^ 2),
      Real.sqrt_mul (by norm_num) K]
    have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
    have hsqKL : Real.sqrt (K ^ 2 - L ^ 2) ^ 2 = K ^ 2 - L ^ 2 := Real.sq_sqrt hKL.le
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    field_simp [hs2, hsK, hsKL]
    nlinarith [hsqK, hsqKL]
  field_simp [hpi, hK.ne', hKL.ne', hs2K, hη]
  rw [← hsqrt_id]
  field_simp [hKL.ne', hs2K]

/-- Table I, Row 5, Column 4 (`Z_3^{(m=2)}` at `Ω_LD`, repaired `main.tex:424`):
`coeffZ3m2` evaluates to `(π η / (2 (4 K^2 - L^2))) √(K (K^2 - L^2) / 2)`. -/
theorem tableI_row5_col4 {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (h4KL : 4 * K ^ 2 - L ^ 2 ≠ 0)
    (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ3m2 K L (omegaLD K L T η) T η =
      (Real.pi * η / (2 * (4 * K ^ 2 - L ^ 2))) * Real.sqrt (K * (K ^ 2 - L ^ 2) / 2) := by
  unfold coeffZ3m2
  rw [show K ^ 2 * omegaLD K L T η ^ 3 * T ^ 3 * η ^ 4 =
      K ^ 2 * (omegaLD K L T η ^ 3 * T ^ 3) * η ^ 4 by ring,
    omegaLD_cube_mul_T_cube hK hKL.le hT]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs2K : Real.sqrt (2 * K) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_id :
      K * Real.sqrt (K ^ 2 - L ^ 2) / Real.sqrt (2 * K) = Real.sqrt (K * (K ^ 2 - L ^ 2) / 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hK.le (K ^ 2 - L ^ 2),
      Real.sqrt_mul (by norm_num) K]
    have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    field_simp [hs2, hsK]
    nlinarith [hsqK]
  apply mul_right_cancel₀ h4KL
  field_simp [hpi, hK.ne', hKL.ne', h4KL, hs2K, hη]
  rw [← hsqrt_id]
  field_simp [hs2K]

/-- Case-1 counterexample for Table I Row 5 Column 4 (`main.tex:424`): the printed expression
`(π η / 2) √(K / (2 (K^2 - L^2)(4 K^2 - L^2)))` differs from `coeffZ3m2` at `Ω = Ω_LD` for the
benchmark parameters `K = 28, L = 25, T = 1, η = 18/100`. -/
theorem tableI_row5_col4_printed_counterexample :
    coeffZ3m2 28 25 (omegaLD 28 25 1 (18 / 100)) 1 (18 / 100) ≠
      (Real.pi * (18 / 100 : ℝ) / 2) *
        Real.sqrt (28 / (2 * (28 ^ 2 - 25 ^ 2) * (4 * 28 ^ 2 - 25 ^ 2))) := by
  rw [tableI_row5_col4 (by norm_num) (by norm_num) (by norm_num) one_ne_zero (by norm_num)]
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcancel :
      Real.sqrt (28 * (28 ^ 2 - 25 ^ 2) / 2) / (4 * 28 ^ 2 - 25 ^ 2) =
        Real.sqrt (28 / (2 * (28 ^ 2 - 25 ^ 2) * (4 * 28 ^ 2 - 25 ^ 2))) := by
    have hne : Real.pi * (18 / 100 : ℝ) / 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    calc
      Real.pi * (18 / 100 : ℝ) / 2 *
          (Real.sqrt (28 * (28 ^ 2 - 25 ^ 2) / 2) / (4 * 28 ^ 2 - 25 ^ 2))
        = Real.pi * (18 / 100 : ℝ) / (2 * (4 * 28 ^ 2 - 25 ^ 2)) *
            Real.sqrt (28 * (28 ^ 2 - 25 ^ 2) / 2) := by ring
      _ = _ := h
  have hsq := congrArg (· ^ 2) hcancel
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Table I, Row 6, Column 4 (`Z_4^{(m=1)}`, `J_{xy}(a + a†)` at `Ω_LD`):
`π (K^2 - L^2) / (4 K η (K^2 - 4 L^2))` (`main.tex:431`). -/
theorem tableI_row6_col4 {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (hK4L : K ^ 2 - 4 * L ^ 2 ≠ 0)
    (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ4Jxy K L (omegaLD K L T η) T η =
      Real.pi * (K ^ 2 - L ^ 2) / (4 * K * η * (K ^ 2 - 4 * L ^ 2)) := by
  unfold coeffZ4Jxy
  have h4 : omegaLD K L T η ^ 4 = (omegaLD K L T η ^ 2) ^ 2 := by ring
  rw [h4, omegaLD_sq hK hKL.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply mul_right_cancel₀ hK4L
  field_simp [hpi, hK.ne', hKL.ne', hK4L, hT, hη]
  ring

/-- Table I, Row 7, Column 4 (`Z_4^{(m=1)}`, `J_z^2` at `Ω_LD`):
`- π (K^2 - L^2)^2 / (16 K L^2 η^2 (K^2 - 4 L^2))` (`main.tex:437`). -/
theorem tableI_row7_col4 {K L T η : ℝ}
    (hK : 0 < K) (hL : L ≠ 0) (hKL : 0 < K ^ 2 - L ^ 2) (hK4L : K ^ 2 - 4 * L ^ 2 ≠ 0)
    (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ4JzSq K L (omegaLD K L T η) T η =
      -(Real.pi * (K ^ 2 - L ^ 2) ^ 2) / (16 * K * L ^ 2 * η ^ 2 * (K ^ 2 - 4 * L ^ 2)) := by
  unfold coeffZ4JzSq
  have h4 : omegaLD K L T η ^ 4 = (omegaLD K L T η ^ 2) ^ 2 := by ring
  rw [h4, omegaLD_sq hK hKL.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply mul_right_cancel₀ hK4L
  field_simp [hpi, hK.ne', hL, hK4L, hT, hη]
  ring

/-- Table I, Row 8, Column 4 (`Z_4^{(m=1)}`, `J_y^2` at `Ω_LD`):
`π (K^2 - L^2) / (16 K L^2 η^2)` (`main.tex:443`). -/
theorem tableI_row8_col4 {K L T η : ℝ}
    (hK : 0 < K) (hL : L ≠ 0) (hKL : 0 < K ^ 2 - L ^ 2) (hT : T ≠ 0) (hη : η ≠ 0) :
    coeffZ4JySq K L (omegaLD K L T η) T η =
      Real.pi * (K ^ 2 - L ^ 2) / (16 * K * L ^ 2 * η ^ 2) := by
  unfold coeffZ4JySq
  have h4 : omegaLD K L T η ^ 4 = (omegaLD K L T η ^ 2) ^ 2 := by ring
  rw [h4, omegaLD_sq hK hKL.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hK.ne', hL, hKL.ne', hT, hη]
  ring

/-! ### Table I, Column 5 (`Ω = Ω_4`, all 8 rows, `main.tex:402–444`) -/

private lemma omegaFour_sq_mul_T_sq {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    K * omegaFour K L T η ^ 2 * T ^ 2 * η ^ 2 / Real.pi =
      Real.sqrt (2 * K) * Real.pi * L * η *
        (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) := by
  rw [omegaFour_sq hK hL hT hη hη1 hKL hdisc]
  unfold omegaFourSq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  rw [Real.sqrt_mul (by norm_num) K]
  have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  field_simp [hpi, hsK, hT.ne', hη.ne']
  rw [hsqK]; ring

/-- Table I, Row 1, Column 5 (`Gate` at `Ω_4`):
`- √(2 K) π L η (s - √(s^2 - (K^2 - L^2))) / (K^2 - L^2)` (`main.tex:402`). -/
theorem tableI_row1_col5 {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    coeffGate K L (omegaFour K L T η) T η =
      -(Real.sqrt (2 * K) * Real.pi * L * η *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2)))) /
        (K ^ 2 - L ^ 2) := by
  unfold coeffGate
  have hfac : -(K * omegaFour K L T η ^ 2 * T ^ 2 * η ^ 2) / (Real.pi * (K ^ 2 - L ^ 2)) =
      -(K * omegaFour K L T η ^ 2 * T ^ 2 * η ^ 2 / Real.pi) / (K ^ 2 - L ^ 2) := by
    rw [← div_div, neg_div]
  rw [hfac, omegaFour_sq_mul_T_sq hK hL hT hη hη1 hKL hdisc]

/-- Table I, Row 2, Column 5 (`Z_2^{(m=1)}` at `Ω_4`):
`√(2 K) π L η^3 (2 n + 1) (s - √(s^2 - (K^2 - L^2))) / (K^2 - L^2)` (`main.tex:409`). -/
theorem tableI_row2_col5 {K L T η : ℝ} (n : ℕ)
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    coeffZ2m1 K L (omegaFour K L T η) T η n =
      Real.sqrt (2 * K) * Real.pi * L * η ^ 3 * (2 * (n : ℝ) + 1) *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) /
        (K ^ 2 - L ^ 2) := by
  unfold coeffZ2m1
  have hfac : K * omegaFour K L T η ^ 2 * T ^ 2 * η ^ 4 * (2 * (n : ℝ) + 1) /
        (Real.pi * (K ^ 2 - L ^ 2)) =
      (K * omegaFour K L T η ^ 2 * T ^ 2 * η ^ 2 / Real.pi) *
        (η ^ 2 * (2 * (n : ℝ) + 1)) / (K ^ 2 - L ^ 2) := by
    rw [← div_div]; ring
  rw [hfac, omegaFour_sq_mul_T_sq hK hL hT hη hη1 hKL hdisc]
  ring

/-- Table I, Row 3, Column 5 (`Z_2^{(m=2)}` at `Ω_4`):
`- √(2 K) π L η^3 (2 n + 1) (s - √(s^2 - (K^2 - L^2))) / (4 K^2 - L^2)` (`main.tex:416`). -/
theorem tableI_row3_col5 {K L T η : ℝ} (n : ℕ)
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2)
    (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    coeffZ2m2 K L (omegaFour K L T η) T η n =
      -(Real.sqrt (2 * K) * Real.pi * L * η ^ 3 * (2 * (n : ℝ) + 1) *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2)))) /
        (4 * K ^ 2 - L ^ 2) := by
  unfold coeffZ2m2
  have hfac : -(K * omegaFour K L T η ^ 2 * T ^ 2 * η ^ 4 * (2 * (n : ℝ) + 1)) /
        (Real.pi * (4 * K ^ 2 - L ^ 2)) =
      -(K * omegaFour K L T η ^ 2 * T ^ 2 * η ^ 2 / Real.pi) *
        (η ^ 2 * (2 * (n : ℝ) + 1)) / (4 * K ^ 2 - L ^ 2) := by
    rw [← div_div]; ring
  rw [hfac, omegaFour_sq_mul_T_sq hK hL hT hη hη1 hKL hdisc]
  ring

/-- Helper fractional-power identity for `Ω_4^3 T^3`. -/
private lemma omegaFour_cube_mul_T_cube {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    omegaFour K L T η ^ 3 * T ^ 3 =
      (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi ^ 3 * L ^ ((3 : ℝ) / 2) *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) ^ ((3 : ℝ) / 2) /
        (K ^ ((3 : ℝ) / 4) * η ^ ((3 : ℝ) / 2)) := by
  set r := sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))
  have hr : 0 < r := sParam_sub_sqrt_pos hK hL hη hη1 hKL hdisc
  have hωpos : 0 < omegaFourSq K L T η := omegaFourSq_pos hK hL hT hη hη1 hKL hdisc
  have h1 : omegaFour K L T η ^ 3 * T ^ 3 = (omegaFourSq K L T η * T ^ 2) ^ ((3 : ℝ) / 2) := by
    have h3 : omegaFour K L T η ^ 3 * T ^ 3 = (omegaFour K L T η * T) ^ 3 := by ring
    rw [h3, show omegaFour K L T η * T = Real.sqrt (omegaFourSq K L T η * T ^ 2) by
      unfold omegaFour; rw [Real.sqrt_mul hωpos.le, Real.sqrt_sq hT.le]]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hωT : omegaFourSq K L T η * T ^ 2 =
      ((2 : ℝ) ^ ((1 : ℝ) / 2) * Real.pi ^ 2 * L * r) / (K ^ ((1 : ℝ) / 2) * η) := by
    unfold omegaFourSq
    have h2 : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
    have hk : Real.sqrt K = K ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow K
    rw [h2, hk]
    dsimp only [r]
    field_simp [hT.ne', (Real.rpow_pos_of_pos hK _).ne', hη.ne']
  rw [h1, hωT, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hr.le, Real.mul_rpow (by positivity) hL.le,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hη.le,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hK.le,
    ← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le]
  norm_num

/-- Table I, Row 4, Column 5 (`Z_3^{(m=1)}` at `Ω_4`):
`- 2^{7/4} π K^{5/4} L^{3/2} η^{7/2} (s - √(s^2 - (K^2 - L^2)))^{3/2} / (K^2 - L^2)^2`
(`main.tex:420`). -/
theorem tableI_row4_col5 {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    coeffZ3m1 K L (omegaFour K L T η) T η =
      -((2 : ℝ) ^ ((7 : ℝ) / 4) * Real.pi * K ^ ((5 : ℝ) / 4) * L ^ ((3 : ℝ) / 2) *
          η ^ ((7 : ℝ) / 2) *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) ^ ((3 : ℝ) / 2)) /
        (K ^ 2 - L ^ 2) ^ 2 := by
  unfold coeffZ3m1
  rw [show 2 * K ^ 2 * omegaFour K L T η ^ 3 * T ^ 3 * η ^ 5 =
      2 * K ^ 2 * (omegaFour K L T η ^ 3 * T ^ 3) * η ^ 5 by ring,
    omegaFour_cube_mul_T_cube hK hL hT hη hη1 hKL hdisc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2p : (2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 4) = (2 : ℝ) ^ ((7 : ℝ) / 4) := by
    conv_lhs => arg 1; rw [← Real.rpow_one 2]
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hKp : K ^ 2 / K ^ ((3 : ℝ) / 4) = K ^ ((5 : ℝ) / 4) := by
    rw [← Real.rpow_natCast K 2, ← Real.rpow_sub hK]
    norm_num
  have hηp : η ^ 5 / η ^ ((3 : ℝ) / 2) = η ^ ((7 : ℝ) / 2) := by
    rw [← Real.rpow_natCast η 5, ← Real.rpow_sub hη]
    norm_num
  have hK34 : K ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
  have hη32 : η ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  field_simp [hpi, hKL.ne', hK34, hη32]
  rw [← h2p, ← hKp, ← hηp]
  field_simp [hK34, hη32]

/-- Table I, Row 5, Column 5 (`Z_3^{(m=2)}`, coefficient of `J_x (1 - 2 J_y^2)(a^2 - (a†)^2)`
at `Ω_4`):
`- 2^{3/4} π K^{5/4} L^{3/2} η^{5/2} (s - √(s^2 - (K^2 - L^2)))^{3/2} / ((4 K^2 - L^2)(K^2 - L^2))`
(`main.tex:425`). -/
theorem tableI_row5_col5 {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (h4KL : 4 * K ^ 2 - L ^ 2 ≠ 0)
    (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    -coeffZ3m2 K L (omegaFour K L T η) T η =
      -((2 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi * K ^ ((5 : ℝ) / 4) * L ^ ((3 : ℝ) / 2) *
          η ^ ((5 : ℝ) / 2) *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) ^ ((3 : ℝ) / 2)) /
        ((4 * K ^ 2 - L ^ 2) * (K ^ 2 - L ^ 2)) := by
  unfold coeffZ3m2
  rw [show K ^ 2 * omegaFour K L T η ^ 3 * T ^ 3 * η ^ 4 =
      K ^ 2 * (omegaFour K L T η ^ 3 * T ^ 3) * η ^ 4 by ring,
    omegaFour_cube_mul_T_cube hK hL hT hη hη1 hKL hdisc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hKp : K ^ 2 / K ^ ((3 : ℝ) / 4) = K ^ ((5 : ℝ) / 4) := by
    rw [← Real.rpow_natCast K 2, ← Real.rpow_sub hK]
    norm_num
  have hηp : η ^ 4 / η ^ ((3 : ℝ) / 2) = η ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast η 4, ← Real.rpow_sub hη]
    norm_num
  have hK34 : K ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
  have hη32 : η ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  apply mul_right_cancel₀ h4KL
  field_simp [hpi, hKL.ne', h4KL, hK34, hη32]
  rw [← hKp, ← hηp]
  field_simp [hK34, hη32]

private lemma omegaFour_pow4_mul_T_pow4 {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    K * omegaFour K L T η ^ 4 * T ^ 4 * η ^ 2 / Real.pi ^ 3 =
      2 * Real.pi * L ^ 2 *
        (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) ^ 2 := by
  have h4 : omegaFour K L T η ^ 4 = (omegaFour K L T η ^ 2) ^ 2 := by ring
  rw [h4, omegaFour_sq hK hL hT hη hη1 hKL hdisc]
  unfold omegaFourSq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  field_simp [hpi, hsK, hT.ne', hη.ne']
  rw [hsq2, hsqK]; ring

/-- Table I, Row 6, Column 5 (`Z_4^{(m=1)}`, `J_{xy}(a + a†)` at `Ω_4`, repairing the `K^2 - 4 L^4`
typo in `main.tex:432`):
`2 π L^2 η (s - √(s^2 - (K^2 - L^2)))^2 / ((K^2 - L^2)(K^2 - 4 L^2))`. -/
theorem tableI_row6_col5 {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hK4L : K ^ 2 - 4 * L ^ 2 ≠ 0)
    (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    coeffZ4Jxy K L (omegaFour K L T η) T η =
      2 * Real.pi * L ^ 2 * η *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) ^ 2 /
        ((K ^ 2 - L ^ 2) * (K ^ 2 - 4 * L ^ 2)) := by
  unfold coeffZ4Jxy
  have hfac : K * omegaFour K L T η ^ 4 * T ^ 4 * η ^ 3 /
        (Real.pi ^ 3 * (K ^ 2 - 4 * L ^ 2) * (K ^ 2 - L ^ 2)) =
      (K * omegaFour K L T η ^ 4 * T ^ 4 * η ^ 2 / Real.pi ^ 3) * η /
        ((K ^ 2 - L ^ 2) * (K ^ 2 - 4 * L ^ 2)) := by
    field_simp [Real.pi_ne_zero, hKL.ne', hK4L]
  rw [hfac, omegaFour_pow4_mul_T_pow4 hK hL hT hη hη1 hKL hdisc]
  ring

/-- Case-1 counterexample for Table I Row 6 Column 5 (`main.tex:432`): the printed denominator
`K^2 - 4 L^4` fails for `K = 28, L = 25, T = 1, η = 18/100` (true denominator is `K^2 - 4 L^2`). -/
theorem tableI_row6_col5_printed_counterexample :
    coeffZ4Jxy 28 25 (omegaFour 28 25 1 (18 / 100)) 1 (18 / 100) ≠
      2 * Real.pi * (25 : ℝ) ^ 2 * (18 / 100) *
          (sParam 28 25 (18 / 100) -
            Real.sqrt (sParam 28 25 (18 / 100) ^ 2 - (28 ^ 2 - 25 ^ 2))) ^ 2 /
        ((28 ^ 2 - 25 ^ 2) * (28 ^ 2 - 4 * 25 ^ 4)) := by
  have hdisc : (28 : ℝ) ^ 2 - 25 ^ 2 ≤ sParam 28 25 (18 / 100) ^ 2 := by
    unfold sParam
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [tableI_row6_col5 (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hdisc]
  intro h
  have hr : 0 < sParam 28 25 (18 / 100) -
      Real.sqrt (sParam 28 25 (18 / 100) ^ 2 - (28 ^ 2 - 25 ^ 2)) :=
    sParam_sub_sqrt_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdisc
  have hnum : 2 * Real.pi * (25 : ℝ) ^ 2 * (18 / 100) *
      (sParam 28 25 (18 / 100) -
        Real.sqrt (sParam 28 25 (18 / 100) ^ 2 - (28 ^ 2 - 25 ^ 2))) ^ 2 ≠ 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hd : ((28 : ℝ) ^ 2 - 25 ^ 2) * (28 ^ 2 - 4 * 25 ^ 2) =
      ((28 : ℝ) ^ 2 - 25 ^ 2) * (28 ^ 2 - 4 * 25 ^ 4) := by
    have := div_eq_div_iff (by norm_num : ((28 : ℝ) ^ 2 - 25 ^ 2) * (28 ^ 2 - 4 * 25 ^ 2) ≠ 0)
      (by norm_num : ((28 : ℝ) ^ 2 - 25 ^ 2) * (28 ^ 2 - 4 * 25 ^ 4) ≠ 0) |>.mp h
    exact (mul_left_cancel₀ hnum this).symm
  norm_num at hd

/-- Table I, Row 7, Column 5 (`Z_4^{(m=1)}`, `J_z^2` at `Ω_4`):
`π (K^2 - L^2 - 2 s^2 + 2 s √(s^2 - (K^2 - L^2))) / (2 (K^2 - 4 L^2))` (`main.tex:438`). -/
theorem tableI_row7_col5 {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hK4L : K ^ 2 - 4 * L ^ 2 ≠ 0)
    (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    coeffZ4JzSq K L (omegaFour K L T η) T η =
      Real.pi * (K ^ 2 - L ^ 2 - 2 * sParam K L η ^ 2 +
          2 * sParam K L η * Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) /
        (2 * (K ^ 2 - 4 * L ^ 2)) := by
  unfold coeffZ4JzSq
  have hfac : -(K * omegaFour K L T η ^ 4 * T ^ 4 * η ^ 2) /
        (4 * Real.pi ^ 3 * L ^ 2 * (K ^ 2 - 4 * L ^ 2)) =
      -(K * omegaFour K L T η ^ 4 * T ^ 4 * η ^ 2 / Real.pi ^ 3) /
        (4 * L ^ 2 * (K ^ 2 - 4 * L ^ 2)) := by
    field_simp [Real.pi_ne_zero, hL.ne', hK4L]
  rw [hfac, omegaFour_pow4_mul_T_pow4 hK hL hT hη hη1 hKL hdisc]
  have hr2 := r_sq_eq hdisc
  apply mul_right_cancel₀ hK4L
  field_simp [hL.ne', hK4L]
  rw [hr2]; ring

/-- Table I, Row 8, Column 5 (`Z_4^{(m=1)}`, `J_y^2` at `Ω_4`):
`-π/2 + π s (s - √(s^2 - (K^2 - L^2))) / (K^2 - L^2)` (`main.tex:444`). -/
theorem tableI_row8_col5 {K L T η : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hT : 0 < T) (hη : 0 < η) (hη1 : η < 1)
    (hKL : 0 < K ^ 2 - L ^ 2) (hdisc : K ^ 2 - L ^ 2 ≤ sParam K L η ^ 2) :
    coeffZ4JySq K L (omegaFour K L T η) T η =
      -(Real.pi / 2) +
        Real.pi * sParam K L η *
          (sParam K L η - Real.sqrt (sParam K L η ^ 2 - (K ^ 2 - L ^ 2))) /
          (K ^ 2 - L ^ 2) := by
  unfold coeffZ4JySq
  have hfac : K * omegaFour K L T η ^ 4 * T ^ 4 * η ^ 2 /
        (4 * Real.pi ^ 3 * L ^ 2 * (K ^ 2 - L ^ 2)) =
      (K * omegaFour K L T η ^ 4 * T ^ 4 * η ^ 2 / Real.pi ^ 3) /
        (4 * L ^ 2 * (K ^ 2 - L ^ 2)) := by
    field_simp [Real.pi_ne_zero, hL.ne', hKL.ne']
  rw [hfac, omegaFour_pow4_mul_T_pow4 hK hL hT hη hη1 hKL hdisc]
  have hr2 := r_sq_eq hdisc
  field_simp [hL.ne', hKL.ne']
  rw [hr2]; ring

/-- **Sweet-spot trade-off (`main.tex:624, 634`)**:
at `Ω = Ω_LD`, the magnitude of `Z_3^{(m=1)}` scales strictly proportionally to `η^2` (vanishing
as `η → 0`), whereas the magnitude of `Z_4^{(m=1)}` (`J_{xy}`) scales inversely as `η^{-1}`
(diverging as `η → 0`), so their product is independent of `η`. -/
theorem tableI_z3_z4_sweet_spot_product {K L T η : ℝ}
    (hK : 0 < K) (hKL : 0 < K ^ 2 - L ^ 2) (hK4L : K ^ 2 - 4 * L ^ 2 ≠ 0)
    (hT : T ≠ 0) (hη : η ≠ 0) :
    |coeffZ3m1 K L (omegaLD K L T η) T η| * |coeffZ4Jxy K L (omegaLD K L T η) T η| ^ 2 =
      Real.pi ^ 3 * (K ^ 2 - L ^ 2) ^ 2 * Real.sqrt (K / (2 * (K ^ 2 - L ^ 2))) /
        (16 * K ^ 2 * (K ^ 2 - 4 * L ^ 2) ^ 2) := by
  rw [tableI_row4_col4 hK hKL hT hη, tableI_row6_col4 hK hKL hK4L hT hη, abs_neg, sq_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_nn : 0 ≤ Real.sqrt (K / (2 * (K ^ 2 - L ^ 2))) := Real.sqrt_nonneg _
  rw [abs_of_nonneg (by positivity)]
  field_simp [hK.ne', hK4L, hη]
  ring

end Papers.arxiv_2404_17478
