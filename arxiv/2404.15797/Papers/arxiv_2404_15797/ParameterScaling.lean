module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Petrocchi, Matthias K. Scharrer,
   Franz Pichler, and Stefan Volkwein, "Optimal Experimental Design for Large-Scale Inverse
   Problems via Multi-PDE-constrained Optimization", arXiv:2404.15797,
   https://arxiv.org/abs/2404.15797. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and properties translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_15797.SingleParticleModel

/-!
# Parameter Bounds and Scaling for the Single Particle Model (`arXiv:2404.15797`)

Formalization of the nine estimated Single Particle Model (SPM) parameters, their unscaled box
bounds, logarithmic/linear/affine parameter scalings, scaled parameter bounds, and embedding into
`Papers.«arxiv-2404.15797».SPMParams` from Section 2.1 (`main.tex`,
lines 229–290)
of Andrea Petrocchi, Matthias K. Scharrer, Franz Pichler, and Stefan Volkwein, *Optimal
Experimental Design for Large-Scale Inverse Problems via Multi-PDE-constrained Optimization*.

## Main declarations

* `Papers.«arxiv-2404.15797».UnscaledParams`, `Papers.«arxiv-2404.15797».UnscaledParams.toFin9`:
  nine-parameter unscaled record
  $(D_C, D_A, \xi_A, R_I, m_C, m_A, \tilde{k}_C, \tilde{k}_A, U_0)$ and its equivalence with
  `Fin 9 → ℝ`.
* `Papers.«arxiv-2404.15797».unscaledLower`, `Papers.«arxiv-2404.15797».unscaledUpper`,
  `Papers.«arxiv-2404.15797».InUnscaledBox`,
  `Papers.«arxiv-2404.15797».benchmarkUnscaledParams`: exact rational box bounds for the nine
  unscaled parameters,
  the box-membership predicate, and a non-degenerate interior benchmark parameter vector.
* `Papers.«arxiv-2404.15797».scaleParamsLiteral`, `Papers.«arxiv-2404.15797».scaleParams`,
  `Papers.«arxiv-2404.15797».unscaleParams`,
  `Papers.«arxiv-2404.15797».unscaleParams_scaleParams`,
  `Papers.«arxiv-2404.15797».scaleParams_unscaleParams`: verbatim and
  midpoint-repaired scaling maps $\mathbb{R}^9 \to \mathbb{R}^9$ together with the explicit inverse
  map and round-trip identities on the positive-diffusivity domain $D_C > 0, D_A > 0$.
* `Papers.«arxiv-2404.15797».scaledLowerExact`, `Papers.«arxiv-2404.15797».scaledUpperExact`,
  `Papers.«arxiv-2404.15797».table2Lower`,
  `Papers.«arxiv-2404.15797».table2Upper`,
  `Papers.«arxiv-2404.15797».abs_scaledLowerExact_sub_table2Lower_lt`,
  `Papers.«arxiv-2404.15797».abs_scaledUpperExact_sub_table2Upper_lt`,
  `Papers.«arxiv-2404.15797».scaleParams_mem_Icc_of_ne_seven`,
  `Papers.«arxiv-2404.15797».image_scaleParams_eq_Icc_of_ne_seven`:
  exact rational and printed decimal scaled bounds, uniform $10^{-14}$ agreement across all nine
  coordinates, and exact image characterization on every uncoupled coordinate $j \neq 7$.
* `Papers.«arxiv-2404.15797».erratum2Params`,
  `Papers.«arxiv-2404.15797».not_mem_table2_mu7_literal`,
  `Papers.«arxiv-2404.15797».erratum3NegParams`, `Papers.«arxiv-2404.15797».erratum3PosParams`,
  `Papers.«arxiv-2404.15797».not_mem_table2_mu8_neg`,
  `Papers.«arxiv-2404.15797».not_mem_table2_mu8_pos`,
  `Papers.«arxiv-2404.15797».image_mu8_eq_Icc_neg22_30`,
  `Papers.«arxiv-2404.15797».mem_table2_mu8_iff`: counterexamples and
  sharp range characterizations for the $\mu_7$ and $\mu_8$ scaling discrepancies.
* `Papers.«arxiv-2404.15797».spmParamsOfUnscaled`,
  `Papers.«arxiv-2404.15797».isSPMSolution_equilibrium_of_unscaled`: injection
  of admissible unscaled parameters into `Papers.«arxiv-2404.15797».SPMParams` and existence of
  constant-profile
  equilibrium SPM solutions for any cathode state of charge $\xi_C \in (0, 1)$.

## Source correspondence

* `main.tex` (`\label{Section:2.1}`, lines 229–290):
  * Nine unscaled parameters and bounds (`\label{2:table_unscaled_parameters}`, lines 231–252):
    `Papers.«arxiv-2404.15797».UnscaledParams`, `Papers.«arxiv-2404.15797».unscaledLower`,
    `Papers.«arxiv-2404.15797».unscaledUpper`,
    `Papers.«arxiv-2404.15797».InUnscaledBox`, `Papers.«arxiv-2404.15797».spmParamsOfUnscaled`,
    `Papers.«arxiv-2404.15797».isSPMSolution_equilibrium_of_unscaled`.
  * Parameter scaling formulas (lines 254–265): `Papers.«arxiv-2404.15797».scaleParamsLiteral`,
    `Papers.«arxiv-2404.15797».scaleParams`, `Papers.«arxiv-2404.15797».unscaleParams`.
  * Scaled parameter bounds (`\label{2:table_scaled_parameters}`, lines 267–289):
    `Papers.«arxiv-2404.15797».scaledLowerExact`, `Papers.«arxiv-2404.15797».scaledUpperExact`,
    `Papers.«arxiv-2404.15797».table2Lower`,
    `Papers.«arxiv-2404.15797».table2Upper`,
    `Papers.«arxiv-2404.15797».abs_scaledLowerExact_sub_table2Lower_lt`,
    `Papers.«arxiv-2404.15797».abs_scaledUpperExact_sub_table2Upper_lt`,
    `Papers.«arxiv-2404.15797».scaleParams_mem_Icc_of_ne_seven`.

## Formalization notes

* **Cathode reaction-rate centering superscript in $\mu_7$** (`Section 2.1`, line 262, vs.
  `\label{2:table_scaled_parameters}`, line 281): line 262 writes
  $\mu_7 := \tilde{k}_C - (\tilde{k}_C^L + \tilde{k}_A^U)/2$. With $\tilde{k}_C^L = -20$ and
  $\tilde{k}_A^U = 10$, this centers $\tilde{k}_C \in [-20, -1]$ by $-5$, mapping $[-20, -1]$ onto
  $[-15, 4]$ rather than $[-9.5, 9.5]$ (`not_mem_table2_mu7_literal`,
  `image_mu7_literal_eq_Icc_neg15_4`). Replacing $\tilde{k}_A^U$ by $\tilde{k}_C^U = -1$ centers
  $\tilde{k}_C$ by $(-20 + (-1))/2 = -10.5$ and maps $[-20, -1]$ onto $[-9.5, 9.5]$
  (`scaleParams`, `image_scaleParams_eq_Icc_of_ne_seven`).
* **Coupled reaction-rate difference bounds for $\mu_8$** (`Section 2.1`, line 263, vs.
  `\label{2:table_unscaled_parameters}`, lines 243–244, and `\label{2:table_scaled_parameters}`,
  line 282): line 263 defines $\mu_8 := \tilde{k}_A - \tilde{k}_C$, while line 282 lists scaled
  bounds $[-3, 11]$ corresponding to endpoint differences $\tilde{k}_A^L - \tilde{k}_C^L = -3$ and
  $\tilde{k}_A^U - \tilde{k}_C^U = 11$. Over the independent unscaled box
  $\tilde{k}_C \in [-20, -1]$, $\tilde{k}_A \in [-23, 10]$, the difference $\mu_8$ attains values
  throughout $[-22, 30]$ (`not_mem_table2_mu8_neg`, `not_mem_table2_mu8_pos`,
  `image_mu8_eq_Icc_neg22_30`), so membership in $[-3, 11]$ is equivalent to the coupled linear
  constraint $-3 \le \tilde{k}_A - \tilde{k}_C \le 11$ (`mem_table2_mu8_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2404_15797

/-! ### 1. Nine unscaled parameters and box bounds -/

/-- Unscaled nine-parameter vector $(D_C, D_A, \xi_A, R_I, m_C, m_A, \tilde{k}_C, \tilde{k}_A, U_0)$
estimated in the Single Particle Model (SPM) parameter identification problem. -/
@[ext]
structure UnscaledParams where
  /-- Cathode scaled diffusion coefficient $D_C$. -/
  dc : ℝ
  /-- Anode scaled diffusion coefficient $D_A$. -/
  da : ℝ
  /-- Anode initial state of charge $\xi_A$. -/
  xiA : ℝ
  /-- Total cell inner resistance $R_I$. -/
  ri : ℝ
  /-- Cathode active mass $m_C$. -/
  mc : ℝ
  /-- Anode active mass $m_A$. -/
  ma : ℝ
  /-- Cathode logarithmic reaction rate $\tilde{k}_C = \log k_C$. -/
  kTildeC : ℝ
  /-- Anode logarithmic reaction rate $\tilde{k}_A = \log k_A$. -/
  kTildeA : ℝ
  /-- Cathode zeroth Redlich–Kister open-circuit potential offset $U_0 = U_{0,C}$. -/
  u0 : ℝ

namespace UnscaledParams

/-- Equivalence identifying `UnscaledParams` with `Fin 9 → ℝ` in parameter order
$(D_C, D_A, \xi_A, R_I, m_C, m_A, \tilde{k}_C, \tilde{k}_A, U_0)$. -/
def toFin9 : UnscaledParams ≃ (Fin 9 → ℝ) where
  toFun p := ![p.dc, p.da, p.xiA, p.ri, p.mc, p.ma, p.kTildeC, p.kTildeA, p.u0]
  invFun v :=
    { dc := v 0, da := v 1, xiA := v 2, ri := v 3, mc := v 4,
      ma := v 5, kTildeC := v 6, kTildeA := v 7, u0 := v 8 }
  left_inv p := by ext <;> rfl
  right_inv v := by ext j; fin_cases j <;> rfl

/-- Definitional unfolding of `UnscaledParams.toFin9` as a `Fin 9` tuple. -/
theorem toFin9_apply_def (p : UnscaledParams) :
    p.toFin9 = ![p.dc, p.da, p.xiA, p.ri, p.mc, p.ma, p.kTildeC, p.kTildeA, p.u0] := rfl

@[simp, grind =] theorem toFin9_zero (p : UnscaledParams) : p.toFin9 0 = p.dc := rfl
@[simp, grind =] theorem toFin9_one (p : UnscaledParams) : p.toFin9 1 = p.da := rfl
@[simp, grind =] theorem toFin9_two (p : UnscaledParams) : p.toFin9 2 = p.xiA := rfl
@[simp, grind =] theorem toFin9_three (p : UnscaledParams) : p.toFin9 3 = p.ri := rfl
@[simp, grind =] theorem toFin9_four (p : UnscaledParams) : p.toFin9 4 = p.mc := rfl
@[simp, grind =] theorem toFin9_five (p : UnscaledParams) : p.toFin9 5 = p.ma := rfl
@[simp, grind =] theorem toFin9_six (p : UnscaledParams) : p.toFin9 6 = p.kTildeC := rfl
@[simp, grind =] theorem toFin9_seven (p : UnscaledParams) : p.toFin9 7 = p.kTildeA := rfl
@[simp, grind =] theorem toFin9_eight (p : UnscaledParams) : p.toFin9 8 = p.u0 := rfl

@[simp, grind =] theorem toFin9_symm_dc (v : Fin 9 → ℝ) : (toFin9.symm v).dc = v 0 := rfl
@[simp, grind =] theorem toFin9_symm_da (v : Fin 9 → ℝ) : (toFin9.symm v).da = v 1 := rfl
@[simp, grind =] theorem toFin9_symm_xiA (v : Fin 9 → ℝ) : (toFin9.symm v).xiA = v 2 := rfl
@[simp, grind =] theorem toFin9_symm_ri (v : Fin 9 → ℝ) : (toFin9.symm v).ri = v 3 := rfl
@[simp, grind =] theorem toFin9_symm_mc (v : Fin 9 → ℝ) : (toFin9.symm v).mc = v 4 := rfl
@[simp, grind =] theorem toFin9_symm_ma (v : Fin 9 → ℝ) : (toFin9.symm v).ma = v 5 := rfl
@[simp, grind =] theorem toFin9_symm_kTildeC (v : Fin 9 → ℝ) : (toFin9.symm v).kTildeC = v 6 := rfl
@[simp, grind =] theorem toFin9_symm_kTildeA (v : Fin 9 → ℝ) : (toFin9.symm v).kTildeA = v 7 := rfl
@[simp, grind =] theorem toFin9_symm_u0 (v : Fin 9 → ℝ) : (toFin9.symm v).u0 = v 8 := rfl

end UnscaledParams

noncomputable section

/-- Exact rational lower bounds for the nine unscaled SPM parameters. -/
def unscaledLower : UnscaledParams :=
  { dc := 1 / 10000, da := 1 / 10000, xiA := 7 / 1000, ri := 3 / 1000,
    mc := 1 / 100, ma := 6 / 1000, kTildeC := -20, kTildeA := -23, u0 := 3 }

/-- Definitional unfolding of `unscaledLower`. -/
theorem unscaledLower_def :
    unscaledLower =
      { dc := 1 / 10000, da := 1 / 10000, xiA := 7 / 1000, ri := 3 / 1000,
        mc := 1 / 100, ma := 6 / 1000, kTildeC := -20, kTildeA := -23, u0 := 3 } := rfl

@[simp, grind =] theorem unscaledLower_dc : unscaledLower.dc = 1 / 10000 := rfl
@[simp, grind =] theorem unscaledLower_da : unscaledLower.da = 1 / 10000 := rfl
@[simp, grind =] theorem unscaledLower_xiA : unscaledLower.xiA = 7 / 1000 := rfl
@[simp, grind =] theorem unscaledLower_ri : unscaledLower.ri = 3 / 1000 := rfl
@[simp, grind =] theorem unscaledLower_mc : unscaledLower.mc = 1 / 100 := rfl
@[simp, grind =] theorem unscaledLower_ma : unscaledLower.ma = 6 / 1000 := rfl
@[simp, grind =] theorem unscaledLower_kTildeC : unscaledLower.kTildeC = -20 := rfl
@[simp, grind =] theorem unscaledLower_kTildeA : unscaledLower.kTildeA = -23 := rfl
@[simp, grind =] theorem unscaledLower_u0 : unscaledLower.u0 = 3 := rfl

/-- Exact rational upper bounds for the nine unscaled SPM parameters. -/
def unscaledUpper : UnscaledParams :=
  { dc := 1 / 100, da := 1 / 100, xiA := 1 / 5, ri := 7 / 100,
    mc := 52 / 1000, ma := 34 / 1000, kTildeC := -1, kTildeA := 10, u0 := 4 }

/-- Definitional unfolding of `unscaledUpper`. -/
theorem unscaledUpper_def :
    unscaledUpper =
      { dc := 1 / 100, da := 1 / 100, xiA := 1 / 5, ri := 7 / 100,
        mc := 52 / 1000, ma := 34 / 1000, kTildeC := -1, kTildeA := 10, u0 := 4 } := rfl

@[simp, grind =] theorem unscaledUpper_dc : unscaledUpper.dc = 1 / 100 := rfl
@[simp, grind =] theorem unscaledUpper_da : unscaledUpper.da = 1 / 100 := rfl
@[simp, grind =] theorem unscaledUpper_xiA : unscaledUpper.xiA = 1 / 5 := rfl
@[simp, grind =] theorem unscaledUpper_ri : unscaledUpper.ri = 7 / 100 := rfl
@[simp, grind =] theorem unscaledUpper_mc : unscaledUpper.mc = 52 / 1000 := rfl
@[simp, grind =] theorem unscaledUpper_ma : unscaledUpper.ma = 34 / 1000 := rfl
@[simp, grind =] theorem unscaledUpper_kTildeC : unscaledUpper.kTildeC = -1 := rfl
@[simp, grind =] theorem unscaledUpper_kTildeA : unscaledUpper.kTildeA = 10 := rfl
@[simp, grind =] theorem unscaledUpper_u0 : unscaledUpper.u0 = 4 := rfl

/-- Every coordinate of `unscaledLower` is strictly less than the corresponding coordinate of
`unscaledUpper`. -/
theorem unscaledLower_lt_unscaledUpper (j : Fin 9) :
    unscaledLower.toFin9 j < unscaledUpper.toFin9 j := by
  fin_cases j <;> norm_num

/-- Box-admissibility predicate stating that every coordinate of `p : UnscaledParams` lies between
`unscaledLower` and `unscaledUpper`. -/
def InUnscaledBox (p : UnscaledParams) : Prop :=
  ∀ j : Fin 9, unscaledLower.toFin9 j ≤ p.toFin9 j ∧ p.toFin9 j ≤ unscaledUpper.toFin9 j

/-- Definitional unfolding of `InUnscaledBox`. -/
theorem inUnscaledBox_def (p : UnscaledParams) :
    InUnscaledBox p ↔
      ∀ j : Fin 9, unscaledLower.toFin9 j ≤ p.toFin9 j ∧ p.toFin9 j ≤ unscaledUpper.toFin9 j :=
  Iff.rfl

/-- Explicit field-by-field characterization of `InUnscaledBox`. -/
@[simp, grind =]
theorem inUnscaledBox_iff (p : UnscaledParams) :
    InUnscaledBox p ↔
      (1 / 10000 ≤ p.dc ∧ p.dc ≤ 1 / 100) ∧
      (1 / 10000 ≤ p.da ∧ p.da ≤ 1 / 100) ∧
      (7 / 1000 ≤ p.xiA ∧ p.xiA ≤ 1 / 5) ∧
      (3 / 1000 ≤ p.ri ∧ p.ri ≤ 7 / 100) ∧
      (1 / 100 ≤ p.mc ∧ p.mc ≤ 52 / 1000) ∧
      (6 / 1000 ≤ p.ma ∧ p.ma ≤ 34 / 1000) ∧
      (-20 ≤ p.kTildeC ∧ p.kTildeC ≤ -1) ∧
      (-23 ≤ p.kTildeA ∧ p.kTildeA ≤ 10) ∧
      (3 ≤ p.u0 ∧ p.u0 ≤ 4) := by
  rw [inUnscaledBox_def]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2,
      by simpa using h 3, by simpa using h 4, by simpa using h 5,
      by simpa using h 6, by simpa using h 7, by simpa using h 8⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ j
    fin_cases j <;> simp_all

/-- Lower endpoint `unscaledLower` belongs to `InUnscaledBox`. -/
theorem inUnscaledBox_unscaledLower : InUnscaledBox unscaledLower := by
  rw [inUnscaledBox_iff]; norm_num

/-- Upper endpoint `unscaledUpper` belongs to `InUnscaledBox`. -/
theorem inUnscaledBox_unscaledUpper : InUnscaledBox unscaledUpper := by
  rw [inUnscaledBox_iff]; norm_num

/-- Concrete interior benchmark parameter vector consistent with `benchmarkSPMParams`. -/
def benchmarkUnscaledParams : UnscaledParams :=
  { dc := 1 / 1000, da := 1 / 500, xiA := 1 / 10, ri := 1 / 50,
    mc := 3 / 100, ma := 1 / 50, kTildeC := -10, kTildeA := -5, u0 := 7 / 2 }

/-- Definitional unfolding of `benchmarkUnscaledParams`. -/
theorem benchmarkUnscaledParams_def :
    benchmarkUnscaledParams =
      { dc := 1 / 1000, da := 1 / 500, xiA := 1 / 10, ri := 1 / 50,
        mc := 3 / 100, ma := 1 / 50, kTildeC := -10, kTildeA := -5, u0 := 7 / 2 } := rfl

@[simp, grind =] theorem benchmarkUnscaledParams_dc : benchmarkUnscaledParams.dc = 1 / 1000 := rfl
@[simp, grind =] theorem benchmarkUnscaledParams_da : benchmarkUnscaledParams.da = 1 / 500 := rfl
@[simp, grind =] theorem benchmarkUnscaledParams_xiA : benchmarkUnscaledParams.xiA = 1 / 10 := rfl
@[simp, grind =] theorem benchmarkUnscaledParams_ri : benchmarkUnscaledParams.ri = 1 / 50 := rfl
@[simp, grind =] theorem benchmarkUnscaledParams_mc : benchmarkUnscaledParams.mc = 3 / 100 := rfl
@[simp, grind =] theorem benchmarkUnscaledParams_ma : benchmarkUnscaledParams.ma = 1 / 50 := rfl
@[simp, grind =]
theorem benchmarkUnscaledParams_kTildeC : benchmarkUnscaledParams.kTildeC = -10 := rfl
@[simp, grind =]
theorem benchmarkUnscaledParams_kTildeA : benchmarkUnscaledParams.kTildeA = -5 := rfl
@[simp, grind =] theorem benchmarkUnscaledParams_u0 : benchmarkUnscaledParams.u0 = 7 / 2 := rfl

/-- The benchmark parameter vector `benchmarkUnscaledParams` lies in `InUnscaledBox`. -/
theorem inUnscaledBox_benchmarkUnscaledParams : InUnscaledBox benchmarkUnscaledParams := by
  rw [inUnscaledBox_iff]; norm_num

/-- Any `p` satisfying `InUnscaledBox p` has strictly positive cathode diffusivity $D_C > 0$. -/
theorem InUnscaledBox.dc_pos {p : UnscaledParams} (hp : InUnscaledBox p) : 0 < p.dc := by
  have h := (inUnscaledBox_iff p).mp hp; linarith

/-- Any `p` satisfying `InUnscaledBox p` has strictly positive anode diffusivity $D_A > 0$. -/
theorem InUnscaledBox.da_pos {p : UnscaledParams} (hp : InUnscaledBox p) : 0 < p.da := by
  have h := (inUnscaledBox_iff p).mp hp; linarith

/-- Any `p` satisfying `InUnscaledBox p` has anode initial state of charge $\xi_A \in (0, 1)$. -/
theorem InUnscaledBox.xiA_mem_Ioo {p : UnscaledParams} (hp : InUnscaledBox p) :
    p.xiA ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := (inUnscaledBox_iff p).mp hp
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Parameter scaling maps, inverse scaling, and scaled bounds -/

/-- Verbatim nine-component scaling map from the preprint, including the centering term
$(\tilde{k}_C^L + \tilde{k}_A^U) / 2$ in coordinate `6` ($\mu_7$). -/
def scaleParamsLiteral (p : UnscaledParams) : Fin 9 → ℝ :=
  ![Real.logb 10 (p.dc / unscaledLower.dc),
    Real.logb 10 (p.da / unscaledLower.da),
    p.xiA / ((unscaledLower.xiA + unscaledUpper.xiA) / 2),
    p.ri / ((unscaledLower.ri + unscaledUpper.ri) / 2),
    p.mc / ((unscaledLower.mc + unscaledUpper.mc) / 2),
    p.ma / ((unscaledLower.ma + unscaledUpper.ma) / 2),
    p.kTildeC - (unscaledLower.kTildeC + unscaledUpper.kTildeA) / 2,
    p.kTildeA - p.kTildeC,
    p.u0 / ((unscaledLower.u0 + unscaledUpper.u0) / 2)]

/-- Definitional unfolding of `scaleParamsLiteral`. -/
theorem scaleParamsLiteral_def (p : UnscaledParams) :
    scaleParamsLiteral p =
      ![Real.logb 10 (p.dc / unscaledLower.dc),
        Real.logb 10 (p.da / unscaledLower.da),
        p.xiA / ((unscaledLower.xiA + unscaledUpper.xiA) / 2),
        p.ri / ((unscaledLower.ri + unscaledUpper.ri) / 2),
        p.mc / ((unscaledLower.mc + unscaledUpper.mc) / 2),
        p.ma / ((unscaledLower.ma + unscaledUpper.ma) / 2),
        p.kTildeC - (unscaledLower.kTildeC + unscaledUpper.kTildeA) / 2,
        p.kTildeA - p.kTildeC,
        p.u0 / ((unscaledLower.u0 + unscaledUpper.u0) / 2)] := rfl

@[simp, grind =] theorem scaleParamsLiteral_zero (p : UnscaledParams) :
    scaleParamsLiteral p 0 = Real.logb 10 (p.dc / unscaledLower.dc) := rfl
@[simp, grind =] theorem scaleParamsLiteral_one (p : UnscaledParams) :
    scaleParamsLiteral p 1 = Real.logb 10 (p.da / unscaledLower.da) := rfl
@[simp, grind =] theorem scaleParamsLiteral_two (p : UnscaledParams) :
    scaleParamsLiteral p 2 = p.xiA / ((unscaledLower.xiA + unscaledUpper.xiA) / 2) := rfl
@[simp, grind =] theorem scaleParamsLiteral_three (p : UnscaledParams) :
    scaleParamsLiteral p 3 = p.ri / ((unscaledLower.ri + unscaledUpper.ri) / 2) := rfl
@[simp, grind =] theorem scaleParamsLiteral_four (p : UnscaledParams) :
    scaleParamsLiteral p 4 = p.mc / ((unscaledLower.mc + unscaledUpper.mc) / 2) := rfl
@[simp, grind =] theorem scaleParamsLiteral_five (p : UnscaledParams) :
    scaleParamsLiteral p 5 = p.ma / ((unscaledLower.ma + unscaledUpper.ma) / 2) := rfl
@[simp, grind =] theorem scaleParamsLiteral_six (p : UnscaledParams) :
    scaleParamsLiteral p 6 = p.kTildeC - (unscaledLower.kTildeC + unscaledUpper.kTildeA) / 2 := rfl
@[simp, grind =] theorem scaleParamsLiteral_seven (p : UnscaledParams) :
    scaleParamsLiteral p 7 = p.kTildeA - p.kTildeC := rfl
@[simp, grind =] theorem scaleParamsLiteral_eight (p : UnscaledParams) :
    scaleParamsLiteral p 8 = p.u0 / ((unscaledLower.u0 + unscaledUpper.u0) / 2) := rfl

/-- Midpoint-repaired nine-component scaling map replacing `unscaledUpper.kTildeA` with
`unscaledUpper.kTildeC` in coordinate `6`
($\mu_7 = \tilde{k}_C - (\tilde{k}_C^L + \tilde{k}_C^U)/2$). -/
def scaleParams (p : UnscaledParams) : Fin 9 → ℝ :=
  ![Real.logb 10 (p.dc / unscaledLower.dc),
    Real.logb 10 (p.da / unscaledLower.da),
    p.xiA / ((unscaledLower.xiA + unscaledUpper.xiA) / 2),
    p.ri / ((unscaledLower.ri + unscaledUpper.ri) / 2),
    p.mc / ((unscaledLower.mc + unscaledUpper.mc) / 2),
    p.ma / ((unscaledLower.ma + unscaledUpper.ma) / 2),
    p.kTildeC - (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2,
    p.kTildeA - p.kTildeC,
    p.u0 / ((unscaledLower.u0 + unscaledUpper.u0) / 2)]

/-- Definitional unfolding of `scaleParams`. -/
theorem scaleParams_def (p : UnscaledParams) :
    scaleParams p =
      ![Real.logb 10 (p.dc / unscaledLower.dc),
        Real.logb 10 (p.da / unscaledLower.da),
        p.xiA / ((unscaledLower.xiA + unscaledUpper.xiA) / 2),
        p.ri / ((unscaledLower.ri + unscaledUpper.ri) / 2),
        p.mc / ((unscaledLower.mc + unscaledUpper.mc) / 2),
        p.ma / ((unscaledLower.ma + unscaledUpper.ma) / 2),
        p.kTildeC - (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2,
        p.kTildeA - p.kTildeC,
        p.u0 / ((unscaledLower.u0 + unscaledUpper.u0) / 2)] := rfl

@[simp, grind =] theorem scaleParams_zero (p : UnscaledParams) :
    scaleParams p 0 = Real.logb 10 (p.dc / unscaledLower.dc) := rfl
@[simp, grind =] theorem scaleParams_one (p : UnscaledParams) :
    scaleParams p 1 = Real.logb 10 (p.da / unscaledLower.da) := rfl
@[simp, grind =] theorem scaleParams_two (p : UnscaledParams) :
    scaleParams p 2 = p.xiA / ((unscaledLower.xiA + unscaledUpper.xiA) / 2) := rfl
@[simp, grind =] theorem scaleParams_three (p : UnscaledParams) :
    scaleParams p 3 = p.ri / ((unscaledLower.ri + unscaledUpper.ri) / 2) := rfl
@[simp, grind =] theorem scaleParams_four (p : UnscaledParams) :
    scaleParams p 4 = p.mc / ((unscaledLower.mc + unscaledUpper.mc) / 2) := rfl
@[simp, grind =] theorem scaleParams_five (p : UnscaledParams) :
    scaleParams p 5 = p.ma / ((unscaledLower.ma + unscaledUpper.ma) / 2) := rfl
@[simp, grind =] theorem scaleParams_six (p : UnscaledParams) :
    scaleParams p 6 = p.kTildeC - (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2 := rfl
@[simp, grind =] theorem scaleParams_seven (p : UnscaledParams) :
    scaleParams p 7 = p.kTildeA - p.kTildeC := rfl
@[simp, grind =] theorem scaleParams_eight (p : UnscaledParams) :
    scaleParams p 8 = p.u0 / ((unscaledLower.u0 + unscaledUpper.u0) / 2) := rfl

/-- The repaired and literal scaling maps coincide on every coordinate except index `6`. -/
theorem scaleParams_eq_scaleParamsLiteral_of_ne_six {j : Fin 9} (hj : j ≠ 6)
    (p : UnscaledParams) :
    scaleParams p j = scaleParamsLiteral p j := by
  fin_cases j <;> simp_all

/-- Explicit inverse map recovering unscaled parameters from a scaled vector `μ : Fin 9 → ℝ`
with respect to `scaleParams`. -/
def unscaleParams (μ : Fin 9 → ℝ) : UnscaledParams where
  dc := unscaledLower.dc * (10 : ℝ) ^ (μ 0)
  da := unscaledLower.da * (10 : ℝ) ^ (μ 1)
  xiA := ((unscaledLower.xiA + unscaledUpper.xiA) / 2) * μ 2
  ri := ((unscaledLower.ri + unscaledUpper.ri) / 2) * μ 3
  mc := ((unscaledLower.mc + unscaledUpper.mc) / 2) * μ 4
  ma := ((unscaledLower.ma + unscaledUpper.ma) / 2) * μ 5
  kTildeC := μ 6 + (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2
  kTildeA := μ 7 + (μ 6 + (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2)
  u0 := ((unscaledLower.u0 + unscaledUpper.u0) / 2) * μ 8

/-- Definitional unfolding of `unscaleParams`. -/
theorem unscaleParams_def (μ : Fin 9 → ℝ) :
    unscaleParams μ =
      { dc := unscaledLower.dc * (10 : ℝ) ^ (μ 0)
        da := unscaledLower.da * (10 : ℝ) ^ (μ 1)
        xiA := ((unscaledLower.xiA + unscaledUpper.xiA) / 2) * μ 2
        ri := ((unscaledLower.ri + unscaledUpper.ri) / 2) * μ 3
        mc := ((unscaledLower.mc + unscaledUpper.mc) / 2) * μ 4
        ma := ((unscaledLower.ma + unscaledUpper.ma) / 2) * μ 5
        kTildeC := μ 6 + (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2
        kTildeA := μ 7 + (μ 6 + (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2)
        u0 := ((unscaledLower.u0 + unscaledUpper.u0) / 2) * μ 8 } := rfl

@[simp, grind =] theorem unscaleParams_dc (μ : Fin 9 → ℝ) :
    (unscaleParams μ).dc = unscaledLower.dc * (10 : ℝ) ^ (μ 0) := rfl
@[simp, grind =] theorem unscaleParams_da (μ : Fin 9 → ℝ) :
    (unscaleParams μ).da = unscaledLower.da * (10 : ℝ) ^ (μ 1) := rfl
@[simp, grind =] theorem unscaleParams_xiA (μ : Fin 9 → ℝ) :
    (unscaleParams μ).xiA = ((unscaledLower.xiA + unscaledUpper.xiA) / 2) * μ 2 := rfl
@[simp, grind =] theorem unscaleParams_ri (μ : Fin 9 → ℝ) :
    (unscaleParams μ).ri = ((unscaledLower.ri + unscaledUpper.ri) / 2) * μ 3 := rfl
@[simp, grind =] theorem unscaleParams_mc (μ : Fin 9 → ℝ) :
    (unscaleParams μ).mc = ((unscaledLower.mc + unscaledUpper.mc) / 2) * μ 4 := rfl
@[simp, grind =] theorem unscaleParams_ma (μ : Fin 9 → ℝ) :
    (unscaleParams μ).ma = ((unscaledLower.ma + unscaledUpper.ma) / 2) * μ 5 := rfl
@[simp, grind =] theorem unscaleParams_kTildeC (μ : Fin 9 → ℝ) :
    (unscaleParams μ).kTildeC = μ 6 + (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2 := rfl
@[simp, grind =] theorem unscaleParams_kTildeA (μ : Fin 9 → ℝ) :
    (unscaleParams μ).kTildeA =
      μ 7 + (μ 6 + (unscaledLower.kTildeC + unscaledUpper.kTildeC) / 2) := rfl
@[simp, grind =] theorem unscaleParams_u0 (μ : Fin 9 → ℝ) :
    (unscaleParams μ).u0 = ((unscaledLower.u0 + unscaledUpper.u0) / 2) * μ 8 := rfl

/-- Scaling any unscaled parameter vector produced by `unscaleParams` recovers `μ` identically. -/
@[simp, grind =]
theorem scaleParams_unscaleParams (μ : Fin 9 → ℝ) :
    scaleParams (unscaleParams μ) = μ := by
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, scaleParams_zero, unscaleParams_dc, unscaledLower_dc]
    have hdiv : (1 / 10000 : ℝ) * (10 : ℝ) ^ μ 0 / (1 / 10000) = (10 : ℝ) ^ μ 0 := by ring
    rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]
  · simp only [Fin.mk_one, scaleParams_one, unscaleParams_da, unscaledLower_da]
    have hdiv : (1 / 10000 : ℝ) * (10 : ℝ) ^ μ 1 / (1 / 10000) = (10 : ℝ) ^ μ 1 := by ring
    rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]
  all_goals first | (simp; done) | norm_num [scaleParams, unscaleParams]

/-- Whenever `0 < p.dc` and `0 < p.da`, `unscaleParams` is a left inverse to `scaleParams`. -/
theorem unscaleParams_scaleParams {p : UnscaledParams} (hdc : 0 < p.dc) (hda : 0 < p.da) :
    unscaleParams (scaleParams p) = p := by
  ext
  · simp only [unscaleParams_dc, scaleParams_zero, unscaledLower_dc]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    ring
  · simp only [unscaleParams_da, scaleParams_one, unscaledLower_da]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    ring
  all_goals first | (simp; done) | (norm_num [unscaleParams, scaleParams]; ring)

/-- On `InUnscaledBox`, `unscaleParams` is an exact left inverse to `scaleParams`. -/
theorem unscaleParams_scaleParams_of_inUnscaledBox {p : UnscaledParams} (hp : InUnscaledBox p) :
    unscaleParams (scaleParams p) = p :=
  unscaleParams_scaleParams hp.dc_pos hp.da_pos

/-- Exact necessary and sufficient condition for `unscaleParams (scaleParams p) = p`: both
diffusivities `p.dc` and `p.da` are strictly positive. -/
theorem unscaleParams_scaleParams_iff (p : UnscaledParams) :
    unscaleParams (scaleParams p) = p ↔ 0 < p.dc ∧ 0 < p.da := by
  constructor
  · intro h
    have hdc : (unscaleParams (scaleParams p)).dc = p.dc := congrArg UnscaledParams.dc h
    have hda : (unscaleParams (scaleParams p)).da = p.da := congrArg UnscaledParams.da h
    rw [← hdc, ← hda]
    simp only [unscaleParams_dc, unscaleParams_da, unscaledLower_dc, unscaledLower_da]
    exact ⟨mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _),
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)⟩
  · rintro ⟨hdc, hda⟩
    exact unscaleParams_scaleParams hdc hda

/-- Exact rational lower bounds for the nine scaled parameters (`-19/2` for $\mu_7$ and `-3` for
$\mu_8$). -/
def scaledLowerExact : Fin 9 → ℝ :=
  ![0, 0, 14 / 207, 6 / 73, 10 / 31, 3 / 10, -19 / 2, -3, 6 / 7]

/-- Definitional unfolding of `scaledLowerExact`. -/
theorem scaledLowerExact_def :
    scaledLowerExact = ![0, 0, 14 / 207, 6 / 73, 10 / 31, 3 / 10, -19 / 2, -3, 6 / 7] := rfl

@[simp, grind =] theorem scaledLowerExact_zero : scaledLowerExact 0 = 0 := rfl
@[simp, grind =] theorem scaledLowerExact_one : scaledLowerExact 1 = 0 := rfl
@[simp, grind =] theorem scaledLowerExact_two : scaledLowerExact 2 = 14 / 207 := rfl
@[simp, grind =] theorem scaledLowerExact_three : scaledLowerExact 3 = 6 / 73 := rfl
@[simp, grind =] theorem scaledLowerExact_four : scaledLowerExact 4 = 10 / 31 := rfl
@[simp, grind =] theorem scaledLowerExact_five : scaledLowerExact 5 = 3 / 10 := rfl
@[simp, grind =] theorem scaledLowerExact_six : scaledLowerExact 6 = -19 / 2 := rfl
@[simp, grind =] theorem scaledLowerExact_seven : scaledLowerExact 7 = -3 := rfl
@[simp, grind =] theorem scaledLowerExact_eight : scaledLowerExact 8 = 6 / 7 := rfl

/-- Exact rational upper bounds for the nine scaled parameters (`19/2` for $\mu_7$ and `11` for
$\mu_8$). -/
def scaledUpperExact : Fin 9 → ℝ :=
  ![2, 2, 400 / 207, 140 / 73, 52 / 31, 17 / 10, 19 / 2, 11, 8 / 7]

/-- Definitional unfolding of `scaledUpperExact`. -/
theorem scaledUpperExact_def :
    scaledUpperExact = ![2, 2, 400 / 207, 140 / 73, 52 / 31, 17 / 10, 19 / 2, 11, 8 / 7] := rfl

@[simp, grind =] theorem scaledUpperExact_zero : scaledUpperExact 0 = 2 := rfl
@[simp, grind =] theorem scaledUpperExact_one : scaledUpperExact 1 = 2 := rfl
@[simp, grind =] theorem scaledUpperExact_two : scaledUpperExact 2 = 400 / 207 := rfl
@[simp, grind =] theorem scaledUpperExact_three : scaledUpperExact 3 = 140 / 73 := rfl
@[simp, grind =] theorem scaledUpperExact_four : scaledUpperExact 4 = 52 / 31 := rfl
@[simp, grind =] theorem scaledUpperExact_five : scaledUpperExact 5 = 17 / 10 := rfl
@[simp, grind =] theorem scaledUpperExact_six : scaledUpperExact 6 = 19 / 2 := rfl
@[simp, grind =] theorem scaledUpperExact_seven : scaledUpperExact 7 = 11 := rfl
@[simp, grind =] theorem scaledUpperExact_eight : scaledUpperExact 8 = 8 / 7 := rfl

/-- Printed decimal lower bounds $\boldsymbol{\mu}^L$ reported in the scaled-parameter table. -/
def table2Lower : Fin 9 → ℝ :=
  ![0, 0, 0.0676328502415459, 0.0821917808219178, 0.32258064516129, 0.3, -9.5, -3,
    0.857142857142857]

/-- Definitional unfolding of `table2Lower`. -/
theorem table2Lower_def :
    table2Lower =
      ![0, 0, 0.0676328502415459, 0.0821917808219178, 0.32258064516129, 0.3, -9.5, -3,
        0.857142857142857] := rfl

@[simp, grind =] theorem table2Lower_zero : table2Lower 0 = 0 := rfl
@[simp, grind =] theorem table2Lower_one : table2Lower 1 = 0 := rfl
@[simp, grind =] theorem table2Lower_two : table2Lower 2 = 0.0676328502415459 := rfl
@[simp, grind =] theorem table2Lower_three : table2Lower 3 = 0.0821917808219178 := rfl
@[simp, grind =] theorem table2Lower_four : table2Lower 4 = 0.32258064516129 := rfl
@[simp, grind =] theorem table2Lower_five : table2Lower 5 = 0.3 := rfl
@[simp, grind =] theorem table2Lower_six : table2Lower 6 = -9.5 := rfl
@[simp, grind =] theorem table2Lower_seven : table2Lower 7 = -3 := rfl
@[simp, grind =] theorem table2Lower_eight : table2Lower 8 = 0.857142857142857 := rfl

/-- Printed decimal upper bounds $\boldsymbol{\mu}^U$ reported in the scaled-parameter table. -/
def table2Upper : Fin 9 → ℝ :=
  ![2, 2, 1.93236714975845, 1.91780821917808, 1.67741935483871, 1.7, 9.5, 11, 1.14285714285714]

/-- Definitional unfolding of `table2Upper`. -/
theorem table2Upper_def :
    table2Upper =
      ![2, 2, 1.93236714975845, 1.91780821917808, 1.67741935483871, 1.7, 9.5, 11,
        1.14285714285714] := rfl

@[simp, grind =] theorem table2Upper_zero : table2Upper 0 = 2 := rfl
@[simp, grind =] theorem table2Upper_one : table2Upper 1 = 2 := rfl
@[simp, grind =] theorem table2Upper_two : table2Upper 2 = 1.93236714975845 := rfl
@[simp, grind =] theorem table2Upper_three : table2Upper 3 = 1.91780821917808 := rfl
@[simp, grind =] theorem table2Upper_four : table2Upper 4 = 1.67741935483871 := rfl
@[simp, grind =] theorem table2Upper_five : table2Upper 5 = 1.7 := rfl
@[simp, grind =] theorem table2Upper_six : table2Upper 6 = 9.5 := rfl
@[simp, grind =] theorem table2Upper_seven : table2Upper 7 = 11 := rfl
@[simp, grind =] theorem table2Upper_eight : table2Upper 8 = 1.14285714285714 := rfl

/-- Every exact scaled lower bound agrees with its printed decimal counterpart to within
$10^{-14}$. -/
theorem abs_scaledLowerExact_sub_table2Lower_lt (j : Fin 9) :
    |scaledLowerExact j - table2Lower j| < (10 : ℝ) ^ (-14 : ℤ) := by
  fin_cases j <;> norm_num [scaledLowerExact, table2Lower]

/-- Every exact scaled upper bound agrees with its printed decimal counterpart to within
$10^{-14}$. -/
theorem abs_scaledUpperExact_sub_table2Upper_lt (j : Fin 9) :
    |scaledUpperExact j - table2Upper j| < (10 : ℝ) ^ (-14 : ℤ) := by
  fin_cases j <;> norm_num [scaledUpperExact, table2Upper]

private lemma log10_scale_mem_Icc {x : ℝ} (hx : 1 / 10000 ≤ x ∧ x ≤ 1 / 100) :
    Real.logb 10 (x / (1 / 10000)) ∈ Set.Icc (0 : ℝ) 2 := by
  have hpos : 0 < x / (1 / 10000) := by linarith
  refine ⟨(Real.le_logb_iff_rpow_le (by norm_num) hpos).mpr ?_,
    (Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr ?_⟩
  · norm_num; linarith
  · norm_num; linarith

private lemma log10_unscale_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    (1 / 10000 : ℝ) ≤ (1 / 10000) * (10 : ℝ) ^ y ∧ (1 / 10000) * (10 : ℝ) ^ y ≤ 1 / 100 := by
  have hlo : (1 : ℝ) ≤ (10 : ℝ) ^ y := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (10 : ℝ)) (by norm_num) hy.1
  have hhi : (10 : ℝ) ^ y ≤ 100 := by
    calc
      (10 : ℝ) ^ y ≤ (10 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hy.2
      _ = 100 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- On every uncoupled coordinate `j ≠ 7`, evaluating `scaleParams` at `unscaledLower` yields
`scaledLowerExact j`. -/
theorem scaleParams_unscaledLower_eq_of_ne_seven {j : Fin 9} (hj : j ≠ 7) :
    scaleParams unscaledLower j = scaledLowerExact j := by
  fin_cases j <;>
    first | exact absurd rfl hj | (simp; done) | norm_num [scaleParams, scaledLowerExact]

/-- On every uncoupled coordinate `j ≠ 7`, evaluating `scaleParams` at `unscaledUpper` yields
`scaledUpperExact j`. -/
theorem scaleParams_unscaledUpper_eq_of_ne_seven {j : Fin 9} (hj : j ≠ 7) :
    scaleParams unscaledUpper j = scaledUpperExact j := by
  have hlog : Real.logb 10 ((1 / 100 : ℝ) / (1 / 10000)) = 2 := by
    have h100 : ((1 / 100 : ℝ) / (1 / 10000)) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h100, Real.logb_rpow (by norm_num) (by norm_num)]
  fin_cases j <;>
    first | exact absurd rfl hj | simpa using hlog | norm_num [scaleParams, scaledUpperExact]

/-- For every `p` satisfying `InUnscaledBox p` and every coordinate `j ≠ 7` (all coordinates other
than $\mu_8 = \tilde{k}_A - \tilde{k}_C$), the repaired scaled coordinate `scaleParams p j` lies in
`[scaledLowerExact j, scaledUpperExact j]`. -/
theorem scaleParams_mem_Icc_of_ne_seven {p : UnscaledParams} (hp : InUnscaledBox p)
    {j : Fin 9} (hj : j ≠ 7) :
    scaleParams p j ∈ Set.Icc (scaledLowerExact j) (scaledUpperExact j) := by
  rcases (inUnscaledBox_iff p).mp hp with ⟨h0, h1, h2, h3, h4, h5, h6, _, h8⟩
  fin_cases j
  · simpa using log10_scale_mem_Icc h0
  · simpa using log10_scale_mem_Icc h1
  · norm_num [scaleParams_two, scaledLowerExact_two, scaledUpperExact_two, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · norm_num [scaleParams_three, scaledLowerExact_three, scaledUpperExact_three, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · norm_num [scaleParams_four, scaledLowerExact_four, scaledUpperExact_four, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · norm_num [scaleParams_five, scaledLowerExact_five, scaledUpperExact_five, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · norm_num [scaleParams_six, scaledLowerExact_six, scaledUpperExact_six, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · exact absurd rfl hj
  · norm_num [scaleParams_eight, scaledLowerExact_eight, scaledUpperExact_eight, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

/-- Surjectivity of each uncoupled coordinate `j ≠ 7` of `scaleParams` from `InUnscaledBox` onto
`Set.Icc (scaledLowerExact j) (scaledUpperExact j)`. -/
theorem exists_inUnscaledBox_scaleParams_eq_of_ne_seven {j : Fin 9} (hj : j ≠ 7) {x : ℝ}
    (hx : x ∈ Set.Icc (scaledLowerExact j) (scaledUpperExact j)) :
    ∃ p, InUnscaledBox p ∧ scaleParams p j = x := by
  fin_cases j
  · refine ⟨{ benchmarkUnscaledParams with dc := (1 / 10000) * (10 : ℝ) ^ x }, ?_, ?_⟩
    · have hdc := log10_unscale_mem_Icc (by simpa using hx)
      rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith
    · simp only [Fin.zero_eta, scaleParams_zero, unscaledLower_dc]
      have hdiv : (1 / 10000 : ℝ) * (10 : ℝ) ^ x / (1 / 10000) = (10 : ℝ) ^ x := by ring
      rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]
  · refine ⟨{ benchmarkUnscaledParams with da := (1 / 10000) * (10 : ℝ) ^ x }, ?_, ?_⟩
    · have hda := log10_unscale_mem_Icc (by simpa using hx)
      rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith
    · simp only [Fin.mk_one, scaleParams_one, unscaledLower_da]
      have hdiv : (1 / 10000 : ℝ) * (10 : ℝ) ^ x / (1 / 10000) = (10 : ℝ) ^ x := by ring
      rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]
  · refine ⟨{ benchmarkUnscaledParams with xiA := (207 / 2000) * x }, ?_,
      by norm_num [scaleParams_two]⟩
    norm_num [scaledLowerExact, scaledUpperExact, Set.mem_Icc] at hx
    rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith
  · refine ⟨{ benchmarkUnscaledParams with ri := (73 / 2000) * x }, ?_,
      by norm_num [scaleParams_three]⟩
    norm_num [scaledLowerExact, scaledUpperExact, Set.mem_Icc] at hx
    rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith
  · refine ⟨{ benchmarkUnscaledParams with mc := (31 / 1000) * x }, ?_,
      by norm_num [scaleParams_four]⟩
    norm_num [scaledLowerExact, scaledUpperExact, Set.mem_Icc] at hx
    rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith
  · refine ⟨{ benchmarkUnscaledParams with ma := (1 / 50) * x }, ?_,
      by norm_num [scaleParams_five]⟩
    norm_num [scaledLowerExact, scaledUpperExact, Set.mem_Icc] at hx
    rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith
  · refine ⟨{ benchmarkUnscaledParams with kTildeC := x - 21 / 2 }, ?_,
      by norm_num [scaleParams_six]⟩
    norm_num [scaledLowerExact, scaledUpperExact, Set.mem_Icc] at hx
    rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith
  · exact absurd rfl hj
  · refine ⟨{ benchmarkUnscaledParams with u0 := (7 / 2) * x }, ?_,
      by norm_num [scaleParams_eight]⟩
    norm_num [scaledLowerExact, scaledUpperExact, Set.mem_Icc] at hx
    rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith

/-- Exact image of `InUnscaledBox` under coordinate `j` of `scaleParams` for every `j ≠ 7`. -/
theorem image_scaleParams_eq_Icc_of_ne_seven {j : Fin 9} (hj : j ≠ 7) :
    {x : ℝ | ∃ p, InUnscaledBox p ∧ scaleParams p j = x} =
      Set.Icc (scaledLowerExact j) (scaledUpperExact j) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact scaleParams_mem_Icc_of_ne_seven hp hj
  · exact exists_inUnscaledBox_scaleParams_eq_of_ne_seven hj

/-! ### 3. Discrepancy witnesses and sharp range theorems for $\mu_7$ and $\mu_8$ -/

/-- Admissible unscaled parameter witness with $\tilde{k}_C = -20$ and $\tilde{k}_A = -23$,
demonstrating that the literal centering formula for $\mu_7$ leaves $[-9.5, 9.5]$. -/
def erratum2Params : UnscaledParams :=
  { benchmarkUnscaledParams with kTildeC := -20, kTildeA := -23 }

/-- Definitional unfolding of `erratum2Params`. -/
theorem erratum2Params_def :
    erratum2Params = { benchmarkUnscaledParams with kTildeC := -20, kTildeA := -23 } := rfl

@[simp, grind =] theorem erratum2Params_kTildeC : erratum2Params.kTildeC = -20 := rfl
@[simp, grind =] theorem erratum2Params_kTildeA : erratum2Params.kTildeA = -23 := rfl

/-- `erratum2Params` satisfies the unscaled box bounds `InUnscaledBox`. -/
theorem inUnscaledBox_erratum2Params : InUnscaledBox erratum2Params := by
  rw [inUnscaledBox_iff]; norm_num [erratum2Params, benchmarkUnscaledParams]

/-- At `erratum2Params`, the literal formula for $\mu_7$ evaluates to `-15`. -/
theorem scaleParamsLiteral_erratum2Params_six :
    scaleParamsLiteral erratum2Params 6 = -15 := by
  norm_num [scaleParamsLiteral_six]

/-- **Erratum 2 counterexample**: for the admissible parameter vector `erratum2Params`,
`scaleParamsLiteral erratum2Params 6 = -15` lies strictly below the scaled interval
`[table2Lower 6, table2Upper 6] = [-9.5, 9.5]`. -/
theorem not_mem_table2_mu7_literal :
    scaleParamsLiteral erratum2Params 6 ∉ Set.Icc (table2Lower 6) (table2Upper 6) := by
  norm_num [Set.mem_Icc]

/-- Under the repaired scaling `scaleParams`, `erratum2Params` maps to `-9.5`, which belongs to
`[table2Lower 6, table2Upper 6]`. -/
theorem scaleParams_erratum2Params_mem_table2_mu7 :
    scaleParams erratum2Params 6 ∈ Set.Icc (table2Lower 6) (table2Upper 6) := by
  norm_num [Set.mem_Icc, scaleParams_six]

/-- Over `InUnscaledBox`, the literal $\mu_7$ formula `scaleParamsLiteral · 6` has exact range
`[-15, 4]`. -/
theorem image_mu7_literal_eq_Icc_neg15_4 :
    {x : ℝ | ∃ p, InUnscaledBox p ∧ scaleParamsLiteral p 6 = x} = Set.Icc (-15 : ℝ) 4 := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hk := ((inUnscaledBox_iff p).mp hp).2.2.2.2.2.2.1
    simp only [scaleParamsLiteral_six, unscaledLower_kTildeC, unscaledUpper_kTildeA, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨{ benchmarkUnscaledParams with kTildeC := x - 5 }, ?_,
      by norm_num [scaleParamsLiteral_six]⟩
    rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]; constructor <;> linarith

/-- Admissible unscaled parameter witness with $\tilde{k}_C = -1$ and $\tilde{k}_A = -23$,
attaining the minimum $\mu_8 = -22$ over `InUnscaledBox`. -/
def erratum3NegParams : UnscaledParams :=
  { benchmarkUnscaledParams with kTildeC := -1, kTildeA := -23 }

/-- Definitional unfolding of `erratum3NegParams`. -/
theorem erratum3NegParams_def :
    erratum3NegParams = { benchmarkUnscaledParams with kTildeC := -1, kTildeA := -23 } := rfl

@[simp, grind =] theorem erratum3NegParams_kTildeC : erratum3NegParams.kTildeC = -1 := rfl
@[simp, grind =] theorem erratum3NegParams_kTildeA : erratum3NegParams.kTildeA = -23 := rfl

/-- `erratum3NegParams` satisfies the unscaled box bounds `InUnscaledBox`. -/
theorem inUnscaledBox_erratum3NegParams : InUnscaledBox erratum3NegParams := by
  rw [inUnscaledBox_iff]; norm_num [erratum3NegParams, benchmarkUnscaledParams]

/-- At `erratum3NegParams`, $\mu_8 = \tilde{k}_A - \tilde{k}_C$ evaluates to `-22`. -/
theorem scaleParamsLiteral_erratum3NegParams_seven :
    scaleParamsLiteral erratum3NegParams 7 = -22 := by
  norm_num [scaleParamsLiteral_seven]

/-- **Erratum 3 lower counterexample**: for the admissible parameter vector `erratum3NegParams`,
`scaleParamsLiteral erratum3NegParams 7 = -22` lies strictly below `[table2Lower 7, table2Upper 7]
= [-3, 11]`. -/
theorem not_mem_table2_mu8_neg :
    scaleParamsLiteral erratum3NegParams 7 ∉ Set.Icc (table2Lower 7) (table2Upper 7) := by
  norm_num [Set.mem_Icc]

/-- Admissible unscaled parameter witness with $\tilde{k}_C = -20$ and $\tilde{k}_A = 10$,
attaining the maximum $\mu_8 = 30$ over `InUnscaledBox`. -/
def erratum3PosParams : UnscaledParams :=
  { benchmarkUnscaledParams with kTildeC := -20, kTildeA := 10 }

/-- Definitional unfolding of `erratum3PosParams`. -/
theorem erratum3PosParams_def :
    erratum3PosParams = { benchmarkUnscaledParams with kTildeC := -20, kTildeA := 10 } := rfl

@[simp, grind =] theorem erratum3PosParams_kTildeC : erratum3PosParams.kTildeC = -20 := rfl
@[simp, grind =] theorem erratum3PosParams_kTildeA : erratum3PosParams.kTildeA = 10 := rfl

/-- `erratum3PosParams` satisfies the unscaled box bounds `InUnscaledBox`. -/
theorem inUnscaledBox_erratum3PosParams : InUnscaledBox erratum3PosParams := by
  rw [inUnscaledBox_iff]; norm_num [erratum3PosParams, benchmarkUnscaledParams]

/-- At `erratum3PosParams`, $\mu_8 = \tilde{k}_A - \tilde{k}_C$ evaluates to `30`. -/
theorem scaleParamsLiteral_erratum3PosParams_seven :
    scaleParamsLiteral erratum3PosParams 7 = 30 := by
  norm_num [scaleParamsLiteral_seven]

/-- **Erratum 3 upper counterexample**: for the admissible parameter vector `erratum3PosParams`,
`scaleParamsLiteral erratum3PosParams 7 = 30` lies strictly above `[table2Lower 7, table2Upper 7]
= [-3, 11]`. -/
theorem not_mem_table2_mu8_pos :
    scaleParamsLiteral erratum3PosParams 7 ∉ Set.Icc (table2Lower 7) (table2Upper 7) := by
  norm_num [Set.mem_Icc]

/-- Over the independent unscaled box `InUnscaledBox`, the eighth scaled coordinate
$\mu_8 = \tilde{k}_A - \tilde{k}_C$ has exact image `[-22, 30]`. -/
theorem image_mu8_eq_Icc_neg22_30 :
    {x : ℝ | ∃ p, InUnscaledBox p ∧ scaleParams p 7 = x} = Set.Icc (-22 : ℝ) 30 := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := (inUnscaledBox_iff p).mp hp
    have hkC := h.2.2.2.2.2.2.1
    have hkA := h.2.2.2.2.2.2.2.1
    simp only [scaleParams_seven, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    let t : ℝ := (x + 22) / 52
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    refine ⟨{ benchmarkUnscaledParams with
      kTildeC := (1 - t) * (-1) + t * (-20)
      kTildeA := (1 - t) * (-23) + t * 10 }, ?_, ?_⟩
    · rw [inUnscaledBox_iff]; norm_num [benchmarkUnscaledParams]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · simp only [scaleParams_seven]; dsimp [t]; ring

/-- Characterization of the scaled bound `scaleParams p 7 ∈ [table2Lower 7, table2Upper 7]` as the
coupled linear constraint `-3 ≤ p.kTildeA - p.kTildeC ∧ p.kTildeA - p.kTildeC ≤ 11`. -/
theorem mem_table2_mu8_iff (p : UnscaledParams) :
    scaleParams p 7 ∈ Set.Icc (table2Lower 7) (table2Upper 7) ↔
      -3 ≤ p.kTildeA - p.kTildeC ∧ p.kTildeA - p.kTildeC ≤ 11 := by
  simp [Set.mem_Icc]

/-- For any `p` in `InUnscaledBox`, all nine coordinates of `scaleParams p` lie in
`[scaledLowerExact j, scaledUpperExact j]` if and only if `p` satisfies the coupled reaction-rate
constraint `-3 ≤ p.kTildeA - p.kTildeC ∧ p.kTildeA - p.kTildeC ≤ 11`. -/
theorem forall_scaleParams_mem_Icc_of_inUnscaledBox {p : UnscaledParams} (hp : InUnscaledBox p) :
    (∀ j : Fin 9, scaleParams p j ∈ Set.Icc (scaledLowerExact j) (scaledUpperExact j)) ↔
      -3 ≤ p.kTildeA - p.kTildeC ∧ p.kTildeA - p.kTildeC ≤ 11 := by
  constructor
  · intro h
    simpa [Set.mem_Icc] using h 7
  · intro h8 j
    by_cases hj : j = 7
    · subst hj; simpa [Set.mem_Icc] using h8
    · exact scaleParams_mem_Icc_of_ne_seven hp hj

/-- The interior benchmark parameter vector `benchmarkUnscaledParams` satisfies all nine scaled box
bounds `[scaledLowerExact j, scaledUpperExact j]`, including the coupled $\mu_8$ bound. -/
theorem scaleParams_benchmarkUnscaledParams_mem_Icc (j : Fin 9) :
    scaleParams benchmarkUnscaledParams j ∈ Set.Icc (scaledLowerExact j) (scaledUpperExact j) := by
  refine (forall_scaleParams_mem_Icc_of_inUnscaledBox inUnscaledBox_benchmarkUnscaledParams).mpr
    ?_ j
  norm_num

/-! ### 4. Embedding into `SPMParams` and equilibrium SPM solutions -/

/-- Construct a physical `SPMParams` record from a reference parameter set `base : SPMParams` and
an admissible nine-parameter vector `p : UnscaledParams`, updating $D_A, D_C$, $R_I$, $m_A, m_C$,
$k_A = \exp(\tilde{k}_A)$, $k_C = \exp(\tilde{k}_C)$, and $U_{0,C} = U_0$ while fixing
$U_{0,A} = 0$ and retaining the remaining constants of `base`. -/
def spmParamsOfUnscaled (base : SPMParams) (p : UnscaledParams) (hp : InUnscaledBox p) :
    SPMParams where
  tf := base.tf
  radius := base.radius
  diffCoeff | .anode => p.da | .cathode => p.dc
  density := base.density
  maxConc := base.maxConc
  activeMass | .anode => p.ma | .cathode => p.mc
  reactionRate | .anode => Real.exp p.kTildeA | .cathode => Real.exp p.kTildeC
  ocpOffset | .anode => 0 | .cathode => p.u0
  rkOrder := base.rkOrder
  rkCoeff := base.rkCoeff
  faradayConst := base.faradayConst
  gasConst := base.gasConst
  temperature := base.temperature
  innerResistance := p.ri
  tf_pos := base.tf_pos
  radius_pos := base.radius_pos
  diffCoeff_pos i := by have h := (inUnscaledBox_iff p).mp hp; cases i <;> linarith
  density_pos := base.density_pos
  maxConc_pos := base.maxConc_pos
  activeMass_pos i := by have h := (inUnscaledBox_iff p).mp hp; cases i <;> linarith
  reactionRate_pos i := by cases i <;> exact Real.exp_pos _
  faradayConst_pos := base.faradayConst_pos
  gasConst_pos := base.gasConst_pos
  temperature_pos := base.temperature_pos
  innerResistance_nonneg := by have h := (inUnscaledBox_iff p).mp hp; linarith

section SPMProjections

variable (base : SPMParams) (p : UnscaledParams) (hp : InUnscaledBox p)

@[simp, grind =]
theorem spmParamsOfUnscaled_tf : (spmParamsOfUnscaled base p hp).tf = base.tf := rfl
@[simp, grind =]
theorem spmParamsOfUnscaled_radius : (spmParamsOfUnscaled base p hp).radius = base.radius := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_diffCoeff_anode :
    (spmParamsOfUnscaled base p hp).diffCoeff .anode = p.da := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_diffCoeff_cathode :
    (spmParamsOfUnscaled base p hp).diffCoeff .cathode = p.dc := rfl
@[simp, grind =]
theorem spmParamsOfUnscaled_density : (spmParamsOfUnscaled base p hp).density = base.density := rfl
@[simp, grind =]
theorem spmParamsOfUnscaled_maxConc : (spmParamsOfUnscaled base p hp).maxConc = base.maxConc := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_activeMass_anode :
    (spmParamsOfUnscaled base p hp).activeMass .anode = p.ma := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_activeMass_cathode :
    (spmParamsOfUnscaled base p hp).activeMass .cathode = p.mc := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_reactionRate_anode :
    (spmParamsOfUnscaled base p hp).reactionRate .anode = Real.exp p.kTildeA := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_reactionRate_cathode :
    (spmParamsOfUnscaled base p hp).reactionRate .cathode = Real.exp p.kTildeC := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_ocpOffset_anode :
    (spmParamsOfUnscaled base p hp).ocpOffset .anode = 0 := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_ocpOffset_cathode :
    (spmParamsOfUnscaled base p hp).ocpOffset .cathode = p.u0 := rfl
@[simp, grind =]
theorem spmParamsOfUnscaled_rkOrder : (spmParamsOfUnscaled base p hp).rkOrder = base.rkOrder := rfl
@[simp, grind =]
theorem spmParamsOfUnscaled_rkCoeff : (spmParamsOfUnscaled base p hp).rkCoeff = base.rkCoeff := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_faradayConst :
    (spmParamsOfUnscaled base p hp).faradayConst = base.faradayConst := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_gasConst :
    (spmParamsOfUnscaled base p hp).gasConst = base.gasConst := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_temperature :
    (spmParamsOfUnscaled base p hp).temperature = base.temperature := rfl
@[simp, grind =] theorem spmParamsOfUnscaled_innerResistance :
    (spmParamsOfUnscaled base p hp).innerResistance = p.ri := rfl

end SPMProjections

/-- The cathode offset `SPMParams.cathodeOffset` of `spmParamsOfUnscaled base p hp` equals
`p.u0`. -/
@[simp, grind =]
theorem cathodeOffset_spmParamsOfUnscaled (base : SPMParams) (p : UnscaledParams)
    (hp : InUnscaledBox p) :
    (spmParamsOfUnscaled base p hp).cathodeOffset = p.u0 := by
  rw [SPMParams.cathodeOffset_def]; simp

/-- The anode logarithmic reaction rate `SPMParams.logReactionRate` of
`spmParamsOfUnscaled base p hp` recovers `p.kTildeA`. -/
@[simp, grind =]
theorem logReactionRate_spmParamsOfUnscaled_anode (base : SPMParams) (p : UnscaledParams)
    (hp : InUnscaledBox p) :
    (spmParamsOfUnscaled base p hp).logReactionRate .anode = p.kTildeA := by
  rw [SPMParams.logReactionRate_def]; simp

/-- The cathode logarithmic reaction rate `SPMParams.logReactionRate` of
`spmParamsOfUnscaled base p hp` recovers `p.kTildeC`. -/
@[simp, grind =]
theorem logReactionRate_spmParamsOfUnscaled_cathode (base : SPMParams) (p : UnscaledParams)
    (hp : InUnscaledBox p) :
    (spmParamsOfUnscaled base p hp).logReactionRate .cathode = p.kTildeC := by
  rw [SPMParams.logReactionRate_def]; simp

/-- For any reference `base : SPMParams`, admissible unscaled parameters `p : UnscaledParams`, and
cathode state of charge $\xi_C \in (0, 1)$, the spatially and temporally constant state of charge
$(\xi_A, \xi_C)$ solves `IsSPMSolution` for `spmParamsOfUnscaled base p hp` at zero applied current
with open-circuit terminal voltage $O_C(\xi_C) + O_A(\xi_A)$. -/
theorem isSPMSolution_equilibrium_of_unscaled (base : SPMParams) (p : UnscaledParams)
    (hp : InUnscaledBox p) {ξC : ℝ} (hξC : ξC ∈ Set.Ioo (0 : ℝ) 1) :
    IsSPMSolution (spmParamsOfUnscaled base p hp)
      (fun i _ _ ↦ match i with | .anode => p.xiA | .cathode => ξC)
      (fun i _ ↦ redlichKisterOCP (spmParamsOfUnscaled base p hp) i
        (match i with | .anode => p.xiA | .cathode => ξC))
      (fun _ ↦ 0)
      (fun _ ↦ redlichKisterOCP (spmParamsOfUnscaled base p hp) .cathode ξC +
        redlichKisterOCP (spmParamsOfUnscaled base p hp) .anode p.xiA) := by
  refine isSPMSolution_equilibrium (spmParamsOfUnscaled base p hp)
    (fun i ↦ match i with | .anode => p.xiA | .cathode => ξC) fun i ↦ ?_
  cases i with
  | anode => exact hp.xiA_mem_Ioo
  | cathode => exact hξC

/-- Concrete equilibrium SPM solution instantiated on `benchmarkSPMParams` and
`benchmarkUnscaledParams` with cathode state of charge $\xi_C = 3/4$. -/
theorem benchmarkUnscaledParams_equilibrium :
    IsSPMSolution
      (spmParamsOfUnscaled benchmarkSPMParams benchmarkUnscaledParams
        inUnscaledBox_benchmarkUnscaledParams)
      (fun i _ _ ↦ match i with | .anode => benchmarkUnscaledParams.xiA | .cathode => (3 / 4 : ℝ))
      (fun i _ ↦ redlichKisterOCP
        (spmParamsOfUnscaled benchmarkSPMParams benchmarkUnscaledParams
          inUnscaledBox_benchmarkUnscaledParams) i
        (match i with | .anode => benchmarkUnscaledParams.xiA | .cathode => (3 / 4 : ℝ)))
      (fun _ ↦ 0)
      (fun _ ↦
        redlichKisterOCP
          (spmParamsOfUnscaled benchmarkSPMParams benchmarkUnscaledParams
            inUnscaledBox_benchmarkUnscaledParams) .cathode (3 / 4) +
        redlichKisterOCP
          (spmParamsOfUnscaled benchmarkSPMParams benchmarkUnscaledParams
            inUnscaledBox_benchmarkUnscaledParams) .anode benchmarkUnscaledParams.xiA) :=
  isSPMSolution_equilibrium_of_unscaled benchmarkSPMParams benchmarkUnscaledParams
    inUnscaledBox_benchmarkUnscaledParams (by constructor <;> norm_num)

end

end Papers.arxiv_2404_15797
