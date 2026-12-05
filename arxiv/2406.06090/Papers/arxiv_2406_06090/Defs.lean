module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuh-Hwa Franklin Liu and Su-Chuan Shih,
   "Algorithms for Multi-Criteria Decision-Making and Efficiency Analysis Problems",
   arXiv:2406.06090 (v1), https://arxiv.org/abs/2406.06090v1.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Virtual Gap Analysis (VGA): Core Definitions, LP Formulations, and Table 1 Dataset

Foundational definitions, LP feasibility/optimality predicates, and benchmark data for Virtual Gap
Analysis (VGA) and Additive DEA from Liu and Shih (2024), `arXiv:2406.06090v1`.

## Main declarations

- **Decision matrices**: `DecisionMatrix`, `DecisionMatrix.replaceDMU`.
- **PT model (Eqs. (1)–(16))**: `tapObj`, `IsPTDualFeasible`, `IsPTDualOptimal`, `pvInput`,
  `pvOutput`, `ptVirtualGap`, `IsPTPrimalFeasible`, `IsPTPrimalOptimal`, `ptEfficiency`,
  `ptInefficiency`, `ptBenchmarkInput`, `ptBenchmarkOutput`, `firstSICScalar`, `refPeerSet`.
- **TSc model (Eqs. (17)–(33))**: `IsTScDualFeasible`, `IsTScDualOptimal`, `tscVirtualGap`,
  `tscObj`, `IsTScPrimalFeasible`, `IsTScPrimalOptimal`, `tapInputShare`, `avInput`, `avOutput`,
  `tscEfficiency`, `tscInefficiency`.
- **Super-efficiency sPT & sTSc (Eqs. (54)–(85))**: `IsSPTDualFeasible`, `IsSPTDualOptimal`,
  `sptVirtualGap`, `IsLiteralSPTPrimalFeasible`, `IsSPTPrimalFeasible`, `IsSPTPrimalOptimal`,
  `IsSTScDualFeasible`, `IsSTScDualOptimal`, `stscObj`, `stscVirtualGap`,
  `IsLiteralSTScPrimalFeasible`, `IsSTScPrimalFeasible`, `IsSTScPrimalOptimal`, `superAvInput`,
  `superAvOutput`, `stscEfficiency`, `sptBenchmarkInput`, `sptBenchmarkOutput`, `peerSumInput`,
  `peerSumOutput`.
- **Appendix A & Table 1**: `additiveDEAObj`, `IsCRSAdditiveDEAFeasible`,
  `IsVRSAdditiveDEAFeasible`, `IsCRSAdditiveDEAMultiplierFeasible`,
  `IsVRSAdditiveDEAMultiplierFeasible`, `dmuK`, `dmuA`, `dmuB`, `dmuD`, `dmuG`, `dmuH`,
  `table1Input`, `table1Output`, `table1DecisionMatrix`.

## Source correspondence

`main.tex` (`arXiv:2406.06090v1`): `\label{sec:2.1}`
(`DecisionMatrix`), `\label{sec:2.2}` (`Eq:1`–`Eq:16`), `\label{sec:2.3}` (`Eq:17`–`Eq:33`),
`\label{sec:3.1}`–`\label{sec:3.2}` (`Eq:54`–`Eq:85`), `\label{appendix: AAAAA}` (`A.3`–`A.11`),
and `\label{sec:5}` (`table:1`).

## Formulation notes

In `arXiv:2406.06090v1`, the literal inequalities `x_{io} v_{io} \ge \tau_o` and
`y_{ro} u_{ro} \ge \tau_o` in Eqs. (60)–(61) and (77)–(78) reverse the LP dual signs required by
Eqs. (54)–(57) and (70)–(74) (and are violated by Table 3). Both literal predicates
(`IsLiteralSPTPrimalFeasible`, `IsLiteralSTScPrimalFeasible`) and LP-dual predicates
(`IsSPTPrimalFeasible`, `IsSTScPrimalFeasible`) are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2406_06090.VirtualGapAnalysis

/-! ### 1. Core DecisionMatrix structure -/

/-- A decision matrix `(X, Y)` for `J` DMUs with `I` strictly positive inputs and `R` strictly
positive outputs. -/
@[ext]
structure DecisionMatrix (I R J : Type*) where
  /-- Input matrix `X : Matrix I J ℝ`. -/
  input : Matrix I J ℝ
  /-- Output matrix `Y : Matrix R J ℝ`. -/
  output : Matrix R J ℝ
  /-- Strict positivity of every observed input entry `x_{ij} > 0`. -/
  input_pos : ∀ i j, 0 < input i j
  /-- Strict positivity of every observed output entry `y_{rj} > 0`. -/
  output_pos : ∀ r j, 0 < output r j

namespace DecisionMatrix
section
variable {I R J : Type*}
@[simp] theorem input_ne_zero (D : DecisionMatrix I R J) (i : I) (j : J) : D.input i j ≠ 0 :=
  (D.input_pos i j).ne'
@[simp] theorem output_ne_zero (D : DecisionMatrix I R J) (r : R) (j : J) : D.output r j ≠ 0 :=
  (D.output_pos r j).ne'
@[simp] theorem input_nonneg (D : DecisionMatrix I R J) (i : I) (j : J) : 0 ≤ D.input i j :=
  (D.input_pos i j).le
@[simp] theorem output_nonneg (D : DecisionMatrix I R J) (r : R) (j : J) : 0 ≤ D.output r j :=
  (D.output_pos r j).le

/-- Replace the input and output column of DMU `o` in `D` with strictly positive `x'`, `y'`. -/
def replaceDMU (D : DecisionMatrix I R J) [DecidableEq J] (o : J) (x' : I → ℝ) (y' : R → ℝ)
    (hx' : ∀ i, 0 < x' i) (hy' : ∀ r, 0 < y' r) : DecisionMatrix I R J where
  input := Matrix.of fun i j ↦ if j = o then x' i else D.input i j
  output := Matrix.of fun r j ↦ if j = o then y' r else D.output r j
  input_pos i j := by dsimp only [Matrix.of_apply]; split_ifs; exacts [hx' i, D.input_pos i j]
  output_pos r j := by dsimp only [Matrix.of_apply]; split_ifs; exacts [hy' r, D.output_pos r j]

section ReplaceAPI
variable (D : DecisionMatrix I R J) [DecidableEq J] (o : J) (x' : I → ℝ) (y' : R → ℝ)
  (hx' : ∀ i, 0 < x' i) (hy' : ∀ r, 0 < y' r)
theorem replaceDMU_def : D.replaceDMU o x' y' hx' hy' =
    ⟨Matrix.of fun i j ↦ if j = o then x' i else D.input i j,
      Matrix.of fun r j ↦ if j = o then y' r else D.output r j,
      fun i j ↦ by dsimp only [Matrix.of_apply]; split_ifs; exacts [hx' i, D.input_pos i j],
      fun r j ↦ by dsimp only [Matrix.of_apply]; split_ifs; exacts [hy' r, D.output_pos r j]⟩ := rfl
theorem replaceDMU_input : (D.replaceDMU o x' y' hx' hy').input =
    Matrix.of fun i j ↦ if j = o then x' i else D.input i j := rfl
theorem replaceDMU_output : (D.replaceDMU o x' y' hx' hy').output =
    Matrix.of fun r j ↦ if j = o then y' r else D.output r j := rfl
theorem replaceDMU_input_apply (i : I) (j : J) :
    (D.replaceDMU o x' y' hx' hy').input i j = if j = o then x' i else D.input i j := rfl
theorem replaceDMU_output_apply (r : R) (j : J) :
    (D.replaceDMU o x' y' hx' hy').output r j = if j = o then y' r else D.output r j := rfl
@[simp, grind =] theorem replaceDMU_input_self (i : I) :
    (D.replaceDMU o x' y' hx' hy').input i o = x' i := by simp [replaceDMU_input_apply]
@[simp, grind =] theorem replaceDMU_input_ne (i : I) {j : J} (hj : j ≠ o) :
    (D.replaceDMU o x' y' hx' hy').input i j = D.input i j := by
  simp [replaceDMU_input_apply, hj]
@[simp, grind =] theorem replaceDMU_output_self (r : R) :
    (D.replaceDMU o x' y' hx' hy').output r o = y' r := by simp [replaceDMU_output_apply]
@[simp, grind =] theorem replaceDMU_output_ne (r : R) {j : J} (hj : j ≠ o) :
    (D.replaceDMU o x' y' hx' hy').output r j = D.output r j := by
  simp [replaceDMU_output_apply, hj]
end ReplaceAPI
end
end DecisionMatrix

/-! ### 2. PT Model (First VGA Model, Eqs. (1)–(16)) -/

section TapObj
variable {I R : Type*} [Fintype I] [Fintype R]

/-- Total adjustment price (TAP) objective `(∑ i, Q i * τ) + ∑ r, P r * τ`. -/
def tapObj (τ : ℝ) (Q : I → ℝ) (P : R → ℝ) : ℝ := (∑ i : I, Q i * τ) + ∑ r : R, P r * τ
section
variable {Q : I → ℝ} {P : R → ℝ}
theorem tapObj_def (τ : ℝ) : tapObj τ Q P = (∑ i : I, Q i * τ) + ∑ r : R, P r * τ := rfl
/-- Factoring the unified goal price `τ` out of `tapObj τ Q P`. -/
theorem tapObj_eq_mul_sum (τ : ℝ) : tapObj τ Q P = τ * ((∑ i : I, Q i) + ∑ r : R, P r) := by
  rw [tapObj_def, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, mul_comm]
@[simp, grind =] theorem tapObj_one : tapObj 1 Q P = (∑ i : I, Q i) + ∑ r : R, P r := by
  simp [tapObj_def]
@[simp, grind =] theorem tapObj_zero : tapObj 0 Q P = 0 := by simp [tapObj_def]
@[simp, grind =] theorem tapObj_smul (t τ : ℝ) : tapObj (t * τ) Q P = t * tapObj τ Q P := by
  rw [tapObj_eq_mul_sum, tapObj_eq_mul_sum, mul_assoc]
/-- Nonnegativity of `tapObj τ Q P` when `0 ≤ τ`, `0 ≤ Q`, and `0 ≤ P`. -/
theorem tapObj_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ r, 0 ≤ P r) :
    0 ≤ tapObj τ Q P := by
  rw [tapObj_eq_mul_sum]
  exact mul_nonneg hτ (add_nonneg (Finset.sum_nonneg fun i _ ↦ hQ i)
    (Finset.sum_nonneg fun r _ ↦ hP r))
end
end TapObj

section PTDual
variable {I R J : Type*} [Fintype J]
/-- Dual (TAP) feasibility for the Pure Technical (PT) model at DMU `o`. -/
def IsPTDualFeasible (D : DecisionMatrix I R J) (o : J) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : Prop :=
  (∀ i, (∑ j, D.input i j * π j) + Q i * D.input i o = D.input i o) ∧
    (∀ r, -(∑ j, D.output r j * π j) + P r * D.output r o = -D.output r o) ∧
    (∀ j, 0 ≤ π j) ∧ (∀ i, 0 ≤ Q i) ∧ (∀ r, 0 ≤ P r)
variable {D : DecisionMatrix I R J} {o : J} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
theorem isPTDualFeasible_def : IsPTDualFeasible D o π Q P = ((∀ i, (∑ j, D.input i j * π j) +
    Q i * D.input i o = D.input i o) ∧ (∀ r, -(∑ j, D.output r j * π j) + P r * D.output r o =
      -D.output r o) ∧ (∀ j, 0 ≤ π j) ∧ (∀ i, 0 ≤ Q i) ∧ (∀ r, 0 ≤ P r)) := rfl
@[simp, grind =] theorem isPTDualFeasible_iff : IsPTDualFeasible D o π Q P ↔
    (∀ i, (∑ j, D.input i j * π j) + Q i * D.input i o = D.input i o) ∧
      (∀ r, -(∑ j, D.output r j * π j) + P r * D.output r o = -D.output r o) ∧
      (∀ j, 0 ≤ π j) ∧ (∀ i, 0 ≤ Q i) ∧ (∀ r, 0 ≤ P r) := .rfl
theorem IsPTDualFeasible.input_eq (h : IsPTDualFeasible D o π Q P) (i : I) :
    (∑ j, D.input i j * π j) + Q i * D.input i o = D.input i o := h.1 i
theorem IsPTDualFeasible.output_eq (h : IsPTDualFeasible D o π Q P) (r : R) :
    -(∑ j, D.output r j * π j) + P r * D.output r o = -D.output r o := h.2.1 r
theorem IsPTDualFeasible.pi_nonneg (h : IsPTDualFeasible D o π Q P) (j : J) : 0 ≤ π j := h.2.2.1 j
theorem IsPTDualFeasible.q_nonneg (h : IsPTDualFeasible D o π Q P) (i : I) : 0 ≤ Q i := h.2.2.2.1 i
theorem IsPTDualFeasible.p_nonneg (h : IsPTDualFeasible D o π Q P) (r : R) : 0 ≤ P r := h.2.2.2.2 r
end PTDual

section PTDualOpt
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
/-- Dual (TAP) optimality for the PT model at DMU `o` and goal price `τ`. -/
def IsPTDualOptimal (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : Prop :=
  IsPTDualFeasible D o π Q P ∧
    ∀ π' Q' P', IsPTDualFeasible D o π' Q' P' → tapObj τ Q' P' ≤ tapObj τ Q P
variable {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
theorem isPTDualOptimal_def : IsPTDualOptimal D o τ π Q P = (IsPTDualFeasible D o π Q P ∧
    ∀ π' Q' P', IsPTDualFeasible D o π' Q' P' → tapObj τ Q' P' ≤ tapObj τ Q P) := rfl
@[simp, grind =] theorem isPTDualOptimal_iff : IsPTDualOptimal D o τ π Q P ↔
    IsPTDualFeasible D o π Q P ∧
      ∀ π' Q' P', IsPTDualFeasible D o π' Q' P' → tapObj τ Q' P' ≤ tapObj τ Q P := .rfl
theorem IsPTDualOptimal.feasible (h : IsPTDualOptimal D o τ π Q P) :
    IsPTDualFeasible D o π Q P := h.1
theorem IsPTDualOptimal.le_tapObj (h : IsPTDualOptimal D o τ π Q P)
    {π' : J → ℝ} {Q' : I → ℝ} {P' : R → ℝ} (h' : IsPTDualFeasible D o π' Q' P') :
    tapObj τ Q' P' ≤ tapObj τ Q P := h.2 π' Q' P' h'
end PTDualOpt

section PVInput
variable {I R J : Type*} [Fintype I]
/-- Pure virtual input `∑ i, v i * D.input i j` of DMU `j`. -/
def pvInput (D : DecisionMatrix I R J) (v : I → ℝ) (j : J) : ℝ := ∑ i, v i * D.input i j
variable {D : DecisionMatrix I R J} {v : I → ℝ}
theorem pvInput_def (j : J) : pvInput D v j = ∑ i, v i * D.input i j := rfl
@[simp, grind =] theorem pvInput_smul (t : ℝ) (j : J) :
    pvInput D (t • v) j = t * pvInput D v j := by simp [pvInput_def, Finset.mul_sum, mul_assoc]
/-- Nonnegativity of `pvInput D v j` under coordinatewise nonnegativity of `v`. -/
theorem pvInput_nonneg (hv : ∀ i, 0 ≤ v i) (j : J) : 0 ≤ pvInput D v j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (D.input_nonneg i j)
end PVInput

section PVOutput
variable {I R J : Type*} [Fintype R]
/-- Pure virtual output `∑ r, u r * D.output r j` of DMU `j`. -/
def pvOutput (D : DecisionMatrix I R J) (u : R → ℝ) (j : J) : ℝ := ∑ r, u r * D.output r j
variable {D : DecisionMatrix I R J} {u : R → ℝ}
theorem pvOutput_def (j : J) : pvOutput D u j = ∑ r, u r * D.output r j := rfl
@[simp, grind =] theorem pvOutput_smul (t : ℝ) (j : J) :
    pvOutput D (t • u) j = t * pvOutput D u j := by simp [pvOutput_def, Finset.mul_sum, mul_assoc]
/-- Nonnegativity of `pvOutput D u j` under coordinatewise nonnegativity of `u`. -/
theorem pvOutput_nonneg (hu : ∀ r, 0 ≤ u r) (j : J) : 0 ≤ pvOutput D u j :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hu r) (D.output_nonneg r j)
end PVOutput

section PTPrimal
variable {I R J : Type*} [Fintype I] [Fintype R]

/-- PT total virtual gap `pvInput D v j - pvOutput D u j` at DMU `j`. -/
def ptVirtualGap (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (j : J) : ℝ :=
  pvInput D v j - pvOutput D u j
theorem ptVirtualGap_def (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (j : J) :
    ptVirtualGap D v u j = pvInput D v j - pvOutput D u j := rfl
@[simp, grind =] theorem ptVirtualGap_smul (D : DecisionMatrix I R J) (t : ℝ) (v : I → ℝ)
    (u : R → ℝ) (j : J) : ptVirtualGap D (t • v) (t • u) j = t * ptVirtualGap D v u j := by
  rw [ptVirtualGap_def, pvInput_smul, pvOutput_smul, ← mul_sub, ptVirtualGap_def]

/-- Primal (TVG) feasibility for the PT model at DMU `o` and goal price `τ`. -/
def IsPTPrimalFeasible (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ)
    (u : R → ℝ) : Prop :=
  (∀ j, 0 ≤ ptVirtualGap D v u j) ∧ (∀ i, τ ≤ D.input i o * v i) ∧
    (∀ r, τ ≤ D.output r o * u r)

/-- Primal (TVG) optimality for the PT model at DMU `o` and goal price `τ`. -/
def IsPTPrimalOptimal (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ)
    (u : R → ℝ) : Prop :=
  IsPTPrimalFeasible D o τ v u ∧
    ∀ v' u', IsPTPrimalFeasible D o τ v' u' → ptVirtualGap D v u o ≤ ptVirtualGap D v' u' o

section
variable {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ} {u : R → ℝ}
theorem isPTPrimalFeasible_def : IsPTPrimalFeasible D o τ v u = ((∀ j, 0 ≤ ptVirtualGap D v u j) ∧
    (∀ i, τ ≤ D.input i o * v i) ∧ (∀ r, τ ≤ D.output r o * u r)) := rfl
@[simp, grind =] theorem isPTPrimalFeasible_iff : IsPTPrimalFeasible D o τ v u ↔
    (∀ j, 0 ≤ ptVirtualGap D v u j) ∧ (∀ i, τ ≤ D.input i o * v i) ∧
      (∀ r, τ ≤ D.output r o * u r) := .rfl
theorem IsPTPrimalFeasible.gap_nonneg (h : IsPTPrimalFeasible D o τ v u) (j : J) :
    0 ≤ ptVirtualGap D v u j := h.1 j
theorem IsPTPrimalFeasible.input_ge (h : IsPTPrimalFeasible D o τ v u) (i : I) :
    τ ≤ D.input i o * v i := h.2.1 i
theorem IsPTPrimalFeasible.output_ge (h : IsPTPrimalFeasible D o τ v u) (r : R) :
    τ ≤ D.output r o * u r := h.2.2 r
theorem isPTPrimalOptimal_def : IsPTPrimalOptimal D o τ v u = (IsPTPrimalFeasible D o τ v u ∧
    ∀ v' u', IsPTPrimalFeasible D o τ v' u' → ptVirtualGap D v u o ≤ ptVirtualGap D v' u' o) := rfl
@[simp, grind =] theorem isPTPrimalOptimal_iff : IsPTPrimalOptimal D o τ v u ↔
    IsPTPrimalFeasible D o τ v u ∧
      ∀ v' u', IsPTPrimalFeasible D o τ v' u' → ptVirtualGap D v u o ≤ ptVirtualGap D v' u' o :=
  .rfl
theorem IsPTPrimalOptimal.feasible (h : IsPTPrimalOptimal D o τ v u) :
    IsPTPrimalFeasible D o τ v u := h.1
theorem IsPTPrimalOptimal.le_gap (h : IsPTPrimalOptimal D o τ v u) {v' : I → ℝ} {u' : R → ℝ}
    (h' : IsPTPrimalFeasible D o τ v' u') : ptVirtualGap D v u o ≤ ptVirtualGap D v' u' o :=
  h.2 v' u' h'
end

/-- PT efficiency score `pvOutput D u o / pvInput D v o`. -/
noncomputable def ptEfficiency (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (o : J) : ℝ :=
  pvOutput D u o / pvInput D v o
/-- PT inefficiency score `ptVirtualGap D v u o / pvInput D v o`. -/
noncomputable def ptInefficiency (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (o : J) : ℝ :=
  ptVirtualGap D v u o / pvInput D v o
section
variable {D : DecisionMatrix I R J} {v : I → ℝ} {u : R → ℝ} {o : J}
theorem ptEfficiency_def : ptEfficiency D v u o = pvOutput D u o / pvInput D v o := rfl
theorem ptInefficiency_def : ptInefficiency D v u o = ptVirtualGap D v u o / pvInput D v o := rfl
/-- When `pvInput D v o ≠ 0`, `ptEfficiency` and `ptInefficiency` sum to `1`. -/
theorem ptEfficiency_add_ptInefficiency (hv : pvInput D v o ≠ 0) :
    ptEfficiency D v u o + ptInefficiency D v u o = 1 := by
  rw [ptEfficiency_def, ptInefficiency_def, ptVirtualGap_def, ← add_div,
    add_sub_cancel, div_self hv]
end
end PTPrimal

section PTBenchmarks
variable {I R J : Type*}
/-- PT benchmark input `D.input i o * (1 - Q i)`. -/
def ptBenchmarkInput (D : DecisionMatrix I R J) (o : J) (Q : I → ℝ) (i : I) : ℝ :=
  D.input i o * (1 - Q i)
theorem ptBenchmarkInput_def {D : DecisionMatrix I R J} {o : J} {Q : I → ℝ} {i : I} :
    ptBenchmarkInput D o Q i = D.input i o * (1 - Q i) := rfl
/-- PT benchmark output `D.output r o * (1 + P r)`. -/
def ptBenchmarkOutput (D : DecisionMatrix I R J) (o : J) (P : R → ℝ) (r : R) : ℝ :=
  D.output r o * (1 + P r)
theorem ptBenchmarkOutput_def {D : DecisionMatrix I R J} {o : J} {P : R → ℝ} {r : R} :
    ptBenchmarkOutput D o P r = D.output r o * (1 + P r) := rfl
/-- Reference peer set `{j | 0 < π j}` associated with intensity vector `π`. -/
def refPeerSet (π : J → ℝ) : Set J := {j | 0 < π j}
theorem refPeerSet_def (π : J → ℝ) : refPeerSet π = {j | 0 < π j} := rfl
@[simp, grind =] theorem mem_refPeerSet_iff {π : J → ℝ} {j : J} : j ∈ refPeerSet π ↔ 0 < π j := .rfl
end PTBenchmarks

section FirstSICScalar
variable {J : Type*} [Fintype J]
/-- First SIC scalar `∑ j, π j` obtained by summing the optimal intensities. -/
def firstSICScalar (π : J → ℝ) : ℝ := ∑ j, π j
theorem firstSICScalar_def (π : J → ℝ) : firstSICScalar π = ∑ j, π j := rfl
/-- Nonnegativity of `firstSICScalar π` under coordinatewise nonnegativity of `π`. -/
theorem firstSICScalar_nonneg {π : J → ℝ} (hπ : ∀ j, 0 ≤ π j) : 0 ≤ firstSICScalar π :=
  Finset.sum_nonneg fun j _ ↦ hπ j
end FirstSICScalar

/-! ### 3. TSc Model (Second VGA Model, Eqs. (17)–(33)) -/

section TScDual
variable {I R J : Type*} [Fintype J]
/-- Dual (TAP) feasibility for the TSc model with SIC scalar `κ`. -/
def IsTScDualFeasible (D : DecisionMatrix I R J) (o : J) (κ : ℝ) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : Prop := IsPTDualFeasible D o π Q P ∧ (∑ j, π j) = κ
variable {D : DecisionMatrix I R J} {o : J} {κ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
theorem isTScDualFeasible_def :
    IsTScDualFeasible D o κ π Q P = (IsPTDualFeasible D o π Q P ∧ (∑ j, π j) = κ) := rfl
@[simp, grind =] theorem isTScDualFeasible_iff :
    IsTScDualFeasible D o κ π Q P ↔ IsPTDualFeasible D o π Q P ∧ (∑ j, π j) = κ := .rfl
theorem IsTScDualFeasible.ptFeasible (h : IsTScDualFeasible D o κ π Q P) :
    IsPTDualFeasible D o π Q P := h.1
theorem IsTScDualFeasible.sum_pi_eq (h : IsTScDualFeasible D o κ π Q P) : (∑ j, π j) = κ := h.2
end TScDual

section TScDualOpt
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
/-- Dual (TAP) optimality for the TSc model with SIC scalar `κ` and goal price `τ`. -/
def IsTScDualOptimal (D : DecisionMatrix I R J) (o : J) (κ τ : ℝ) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : Prop :=
  IsTScDualFeasible D o κ π Q P ∧
    ∀ π' Q' P', IsTScDualFeasible D o κ π' Q' P' → tapObj τ Q' P' ≤ tapObj τ Q P
variable {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
theorem isTScDualOptimal_def : IsTScDualOptimal D o κ τ π Q P = (IsTScDualFeasible D o κ π Q P ∧
    ∀ π' Q' P', IsTScDualFeasible D o κ π' Q' P' → tapObj τ Q' P' ≤ tapObj τ Q P) := rfl
@[simp, grind =] theorem isTScDualOptimal_iff : IsTScDualOptimal D o κ τ π Q P ↔
    IsTScDualFeasible D o κ π Q P ∧
      ∀ π' Q' P', IsTScDualFeasible D o κ π' Q' P' → tapObj τ Q' P' ≤ tapObj τ Q P := .rfl
theorem IsTScDualOptimal.feasible (h : IsTScDualOptimal D o κ τ π Q P) :
    IsTScDualFeasible D o κ π Q P := h.1
theorem IsTScDualOptimal.le_tapObj (h : IsTScDualOptimal D o κ τ π Q P)
    {π' : J → ℝ} {Q' : I → ℝ} {P' : R → ℝ} (h' : IsTScDualFeasible D o κ π' Q' P') :
    tapObj τ Q' P' ≤ tapObj τ Q P := h.2 π' Q' P' h'
end TScDualOpt

section AvInput
variable {I R J : Type*} [Fintype I]
/-- Affected virtual input `pvInput D v j + (1 - γ) * ω`. -/
def avInput (D : DecisionMatrix I R J) (v : I → ℝ) (γ ω : ℝ) (j : J) : ℝ :=
  pvInput D v j + (1 - γ) * ω
variable {D : DecisionMatrix I R J} {v : I → ℝ} {γ ω : ℝ}
theorem avInput_def (j : J) : avInput D v γ ω j = pvInput D v j + (1 - γ) * ω := rfl
@[simp, grind =] theorem avInput_smul (t : ℝ) (j : J) :
    avInput D (t • v) γ (t * ω) j = t * avInput D v γ ω j := by
  rw [avInput_def, pvInput_smul, avInput_def]; ring
end AvInput

section AvOutput
variable {I R J : Type*} [Fintype R]
/-- Affected virtual output `pvOutput D u j - γ * ω`. -/
def avOutput (D : DecisionMatrix I R J) (u : R → ℝ) (γ ω : ℝ) (j : J) : ℝ :=
  pvOutput D u j - γ * ω
variable {D : DecisionMatrix I R J} {u : R → ℝ} {γ ω : ℝ}
theorem avOutput_def (j : J) : avOutput D u γ ω j = pvOutput D u j - γ * ω := rfl
@[simp, grind =] theorem avOutput_smul (t : ℝ) (j : J) :
    avOutput D (t • u) γ (t * ω) j = t * avOutput D u γ ω j := by
  rw [avOutput_def, pvOutput_smul, avOutput_def]; ring
end AvOutput

section TScPrimalAndEff
variable {I R J : Type*} [Fintype I] [Fintype R]
/-- TSc virtual gap `pvInput D v j - pvOutput D u j + w` at DMU `j`. -/
def tscVirtualGap (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (w : ℝ) (j : J) : ℝ :=
  pvInput D v j - pvOutput D u j + w
/-- TSc TVG primal objective `pvInput D v o - pvOutput D u o + κ * w`. -/
def tscObj (D : DecisionMatrix I R J) (o : J) (κ : ℝ) (v : I → ℝ) (u : R → ℝ) (w : ℝ) : ℝ :=
  pvInput D v o - pvOutput D u o + κ * w
/-- Primal (TVG) feasibility for the TSc model at DMU `o` and goal price `τ`. -/
def IsTScPrimalFeasible (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ) (u : R → ℝ)
    (w : ℝ) : Prop :=
  (∀ j, 0 ≤ tscVirtualGap D v u w j) ∧ (∀ i, τ ≤ D.input i o * v i) ∧
    (∀ r, τ ≤ D.output r o * u r)
/-- Primal (TVG) optimality for the TSc model at DMU `o`, SIC scalar `κ`, and goal price `τ`. -/
def IsTScPrimalOptimal (D : DecisionMatrix I R J) (o : J) (κ τ : ℝ) (v : I → ℝ) (u : R → ℝ)
    (w : ℝ) : Prop :=
  IsTScPrimalFeasible D o τ v u w ∧
    ∀ v' u' w', IsTScPrimalFeasible D o τ v' u' w' →
      tscObj D o κ v u w ≤ tscObj D o κ v' u' w'
/-- TSc efficiency score `avOutput D u γ ω o / avInput D v γ ω o`. -/
noncomputable def tscEfficiency (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) : ℝ := avOutput D u γ ω o / avInput D v γ ω o
/-- TSc inefficiency score `(avInput - avOutput) / avInput`. -/
noncomputable def tscInefficiency (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) : ℝ := (avInput D v γ ω o - avOutput D u γ ω o) / avInput D v γ ω o
/-- TAP input-share proportion `γ₀`, defaulting to `1 / 2` when the sum of adjustments is zero. -/
noncomputable def tapInputShare (Q : I → ℝ) (P : R → ℝ) : ℝ :=
  if (∑ i, Q i) + (∑ r, P r) = 0 then 1 / 2 else (∑ i, Q i) / ((∑ i, Q i) + (∑ r, P r))

section
variable {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ} {v : I → ℝ} {u : R → ℝ} {w γ ω : ℝ}
theorem tscVirtualGap_def (j : J) :
    tscVirtualGap D v u w j = pvInput D v j - pvOutput D u j + w := rfl
@[simp, grind =] theorem tscVirtualGap_smul (t : ℝ) (j : J) :
    tscVirtualGap D (t • v) (t • u) (t * w) j = t * tscVirtualGap D v u w j := by
  rw [tscVirtualGap_def, pvInput_smul, pvOutput_smul, tscVirtualGap_def]; ring
theorem tscObj_def : tscObj D o κ v u w = pvInput D v o - pvOutput D u o + κ * w := rfl
@[simp, grind =] theorem tscObj_smul (t : ℝ) :
    tscObj D o κ (t • v) (t • u) (t * w) = t * tscObj D o κ v u w := by
  rw [tscObj_def, pvInput_smul, pvOutput_smul, tscObj_def]; ring
theorem isTScPrimalFeasible_def : IsTScPrimalFeasible D o τ v u w =
    ((∀ j, 0 ≤ tscVirtualGap D v u w j) ∧ (∀ i, τ ≤ D.input i o * v i) ∧
      (∀ r, τ ≤ D.output r o * u r)) := rfl
@[simp, grind =] theorem isTScPrimalFeasible_iff : IsTScPrimalFeasible D o τ v u w ↔
    (∀ j, 0 ≤ tscVirtualGap D v u w j) ∧ (∀ i, τ ≤ D.input i o * v i) ∧
      (∀ r, τ ≤ D.output r o * u r) := .rfl
theorem IsTScPrimalFeasible.gap_nonneg (h : IsTScPrimalFeasible D o τ v u w) (j : J) :
    0 ≤ tscVirtualGap D v u w j := h.1 j
theorem IsTScPrimalFeasible.input_ge (h : IsTScPrimalFeasible D o τ v u w) (i : I) :
    τ ≤ D.input i o * v i := h.2.1 i
theorem IsTScPrimalFeasible.output_ge (h : IsTScPrimalFeasible D o τ v u w) (r : R) :
    τ ≤ D.output r o * u r := h.2.2 r
theorem isTScPrimalOptimal_def : IsTScPrimalOptimal D o κ τ v u w =
    (IsTScPrimalFeasible D o τ v u w ∧
      ∀ v' u' w', IsTScPrimalFeasible D o τ v' u' w' →
        tscObj D o κ v u w ≤ tscObj D o κ v' u' w') := rfl
@[simp, grind =] theorem isTScPrimalOptimal_iff : IsTScPrimalOptimal D o κ τ v u w ↔
    IsTScPrimalFeasible D o τ v u w ∧
      ∀ v' u' w', IsTScPrimalFeasible D o τ v' u' w' →
        tscObj D o κ v u w ≤ tscObj D o κ v' u' w' := .rfl
theorem IsTScPrimalOptimal.feasible (h : IsTScPrimalOptimal D o κ τ v u w) :
    IsTScPrimalFeasible D o τ v u w := h.1
theorem IsTScPrimalOptimal.le_obj (h : IsTScPrimalOptimal D o κ τ v u w)
    {v' : I → ℝ} {u' : R → ℝ} {w' : ℝ} (h' : IsTScPrimalFeasible D o τ v' u' w') :
    tscObj D o κ v u w ≤ tscObj D o κ v' u' w' := h.2 v' u' w' h'
theorem tscEfficiency_def :
    tscEfficiency D v u γ ω o = avOutput D u γ ω o / avInput D v γ ω o := rfl
theorem tscInefficiency_def : tscInefficiency D v u γ ω o =
    (avInput D v γ ω o - avOutput D u γ ω o) / avInput D v γ ω o := rfl
/-- When `avInput D v γ ω o ≠ 0`, `tscEfficiency` and `tscInefficiency` sum to `1`. -/
theorem tscEfficiency_add_tscInefficiency (h : avInput D v γ ω o ≠ 0) :
    tscEfficiency D v u γ ω o + tscInefficiency D v u γ ω o = 1 := by
  rw [tscEfficiency_def, tscInefficiency_def, ← add_div, add_sub_cancel, div_self h]
end

/-- The difference `avInput - avOutput` is independent of the partition share `γ`. -/
theorem avInput_sub_avOutput (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (γ ω : ℝ)
    (j : J) : avInput D v γ ω j - avOutput D u γ ω j = pvInput D v j - pvOutput D u j + ω := by
  rw [avInput_def, avOutput_def]; ring
/-- At scalar price `w`, `avInput - avOutput` at DMU `j` equals `tscVirtualGap D v u w j`. -/
theorem avInput_sub_avOutput_eq_tscVirtualGap (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ w : ℝ) (j : J) : avInput D v γ w j - avOutput D u γ w j = tscVirtualGap D v u w j := by
  rw [avInput_sub_avOutput, tscVirtualGap_def]
/-- At virtual scalar price `κ * w`, `avInput - avOutput` at `o` equals `tscObj D o κ v u w`. -/
theorem avInput_sub_avOutput_eq_tscObj (D : DecisionMatrix I R J) (o : J) (κ : ℝ) (v : I → ℝ)
    (u : R → ℝ) (γ w : ℝ) :
    avInput D v γ (κ * w) o - avOutput D u γ (κ * w) o = tscObj D o κ v u w := by
  rw [avInput_sub_avOutput, tscObj_def]

theorem tapInputShare_def (Q : I → ℝ) (P : R → ℝ) : tapInputShare Q P =
    if (∑ i, Q i) + (∑ r, P r) = 0 then 1 / 2 else (∑ i, Q i) / ((∑ i, Q i) + (∑ r, P r)) := rfl
/-- When the total adjustment sum vanishes, `tapInputShare Q P = 1 / 2`. -/
theorem tapInputShare_zero_sum {Q : I → ℝ} {P : R → ℝ}
    (h : (∑ i, Q i) + (∑ r, P r) = 0) : tapInputShare Q P = 1 / 2 := by
  simp [tapInputShare_def, h]
/-- Nonnegativity of `tapInputShare Q P` under coordinatewise nonnegativity of `Q` and `P`. -/
theorem tapInputShare_nonneg {Q : I → ℝ} {P : R → ℝ}
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ r, 0 ≤ P r) : 0 ≤ tapInputShare Q P := by
  rw [tapInputShare_def]; split_ifs with h0
  · norm_num
  · exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hQ i)
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ hQ i) (Finset.sum_nonneg fun r _ ↦ hP r))
/-- Upper bound `tapInputShare Q P ≤ 1` under coordinatewise nonnegativity of `Q` and `P`. -/
theorem tapInputShare_le_one {Q : I → ℝ} {P : R → ℝ}
    (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ r, 0 ≤ P r) : tapInputShare Q P ≤ 1 := by
  rw [tapInputShare_def]; split_ifs with h0
  · norm_num
  · have hPsum : 0 ≤ ∑ r, P r := Finset.sum_nonneg fun r _ ↦ hP r
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hPsum)
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ hQ i) hPsum)
end TScPrimalAndEff

/-! ### 4. Super-Efficiency Models sPT and sTSc (Eqs. (54)–(85)) -/

section SPTDual
variable {I R J : Type*} [Fintype J]
/-- Dual (TAP) feasibility for the super-efficiency sPT model at DMU `o`. -/
def IsSPTDualFeasible (D : DecisionMatrix I R J) [DecidableEq J] (o : J) (π : J → ℝ)
    (Q : I → ℝ) (P : R → ℝ) : Prop :=
  (∀ i, -D.input i o ≤ -(∑ j ∈ Finset.univ.erase o, D.input i j * π j) + Q i * D.input i o) ∧
    (∀ r, (∑ j ∈ Finset.univ.erase o, D.output r j * π j) + P r * D.output r o = D.output r o) ∧
    π o = 0 ∧ (∀ j, 0 ≤ π j) ∧ (∀ i, 0 ≤ Q i) ∧ (∀ r, 0 ≤ P r)
variable {D : DecisionMatrix I R J} [DecidableEq J] {o : J} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
theorem isSPTDualFeasible_def : IsSPTDualFeasible D o π Q P = ((∀ i, -D.input i o ≤
    -(∑ j ∈ Finset.univ.erase o, D.input i j * π j) + Q i * D.input i o) ∧
    (∀ r, (∑ j ∈ Finset.univ.erase o, D.output r j * π j) + P r * D.output r o =
      D.output r o) ∧ π o = 0 ∧ (∀ j, 0 ≤ π j) ∧ (∀ i, 0 ≤ Q i) ∧ (∀ r, 0 ≤ P r)) := rfl
@[simp, grind =] theorem isSPTDualFeasible_iff : IsSPTDualFeasible D o π Q P ↔
    (∀ i, -D.input i o ≤ -(∑ j ∈ Finset.univ.erase o, D.input i j * π j) + Q i * D.input i o) ∧
      (∀ r, (∑ j ∈ Finset.univ.erase o, D.output r j * π j) + P r * D.output r o =
        D.output r o) ∧ π o = 0 ∧ (∀ j, 0 ≤ π j) ∧ (∀ i, 0 ≤ Q i) ∧ (∀ r, 0 ≤ P r) := .rfl
theorem IsSPTDualFeasible.input_le (h : IsSPTDualFeasible D o π Q P) (i : I) :
    -D.input i o ≤ -(∑ j ∈ Finset.univ.erase o, D.input i j * π j) + Q i * D.input i o := h.1 i
theorem IsSPTDualFeasible.output_eq (h : IsSPTDualFeasible D o π Q P) (r : R) :
    (∑ j ∈ Finset.univ.erase o, D.output r j * π j) + P r * D.output r o = D.output r o :=
  h.2.1 r
theorem IsSPTDualFeasible.pi_self (h : IsSPTDualFeasible D o π Q P) : π o = 0 := h.2.2.1
theorem IsSPTDualFeasible.pi_nonneg (h : IsSPTDualFeasible D o π Q P) (j : J) : 0 ≤ π j :=
  h.2.2.2.1 j
theorem IsSPTDualFeasible.q_nonneg (h : IsSPTDualFeasible D o π Q P) (i : I) : 0 ≤ Q i :=
  h.2.2.2.2.1 i
theorem IsSPTDualFeasible.p_nonneg (h : IsSPTDualFeasible D o π Q P) (r : R) : 0 ≤ P r :=
  h.2.2.2.2.2 r
end SPTDual

section STScDual
variable {I R J : Type*} [Fintype J] [DecidableEq J]
/-- Dual (TAP) feasibility for the super-efficiency sTSc model with SIC scalar `κ`. -/
def IsSTScDualFeasible (D : DecisionMatrix I R J) (o : J) (κ : ℝ) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : Prop := IsSPTDualFeasible D o π Q P ∧ (∑ j ∈ Finset.univ.erase o, π j) = κ
variable {D : DecisionMatrix I R J} {o : J} {κ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
theorem isSTScDualFeasible_def : IsSTScDualFeasible D o κ π Q P =
    (IsSPTDualFeasible D o π Q P ∧ (∑ j ∈ Finset.univ.erase o, π j) = κ) := rfl
@[simp, grind =] theorem isSTScDualFeasible_iff : IsSTScDualFeasible D o κ π Q P ↔
    IsSPTDualFeasible D o π Q P ∧ (∑ j ∈ Finset.univ.erase o, π j) = κ := .rfl
theorem IsSTScDualFeasible.sptFeasible (h : IsSTScDualFeasible D o κ π Q P) :
    IsSPTDualFeasible D o π Q P := h.1
theorem IsSTScDualFeasible.sum_erase_pi_eq (h : IsSTScDualFeasible D o κ π Q P) :
    (∑ j ∈ Finset.univ.erase o, π j) = κ := h.2
end STScDual

section SuperAvInput
variable {I R J : Type*} [Fintype I]
/-- Super-efficiency affected virtual input `pvInput D v j - (1 - γ) * ω`. -/
def superAvInput (D : DecisionMatrix I R J) (v : I → ℝ) (γ ω : ℝ) (j : J) : ℝ :=
  pvInput D v j - (1 - γ) * ω
variable {D : DecisionMatrix I R J} {v : I → ℝ} {γ ω : ℝ}
theorem superAvInput_def (j : J) : superAvInput D v γ ω j = pvInput D v j - (1 - γ) * ω := rfl
@[simp, grind =] theorem superAvInput_smul (t : ℝ) (j : J) :
    superAvInput D (t • v) γ (t * ω) j = t * superAvInput D v γ ω j := by
  rw [superAvInput_def, pvInput_smul, superAvInput_def]; ring
end SuperAvInput

section SuperAvOutput
variable {I R J : Type*} [Fintype R]
/-- Super-efficiency affected virtual output `pvOutput D u j + γ * ω`. -/
def superAvOutput (D : DecisionMatrix I R J) (u : R → ℝ) (γ ω : ℝ) (j : J) : ℝ :=
  pvOutput D u j + γ * ω
variable {D : DecisionMatrix I R J} {u : R → ℝ} {γ ω : ℝ}
theorem superAvOutput_def (j : J) : superAvOutput D u γ ω j = pvOutput D u j + γ * ω := rfl
@[simp, grind =] theorem superAvOutput_smul (t : ℝ) (j : J) :
    superAvOutput D (t • u) γ (t * ω) j = t * superAvOutput D u γ ω j := by
  rw [superAvOutput_def, pvOutput_smul, superAvOutput_def]; ring
end SuperAvOutput

section SuperGapAndEff
variable {I R J : Type*} [Fintype I] [Fintype R]
/-- Super-efficiency sPT virtual gap `-pvInput D v j + pvOutput D u j`. -/
def sptVirtualGap (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (j : J) : ℝ :=
  -pvInput D v j + pvOutput D u j
/-- Super-efficiency sTSc primal objective `-pvInput D v o + pvOutput D u o + κ * w`. -/
def stscObj (D : DecisionMatrix I R J) (o : J) (κ : ℝ) (v : I → ℝ) (u : R → ℝ) (w : ℝ) : ℝ :=
  -pvInput D v o + pvOutput D u o + κ * w
/-- Super-efficiency sTSc virtual gap `-pvInput D v j + pvOutput D u j + w`. -/
def stscVirtualGap (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ) (w : ℝ) (j : J) : ℝ :=
  -pvInput D v j + pvOutput D u j + w
/-- Super-efficiency sTSc score `superAvOutput D u γ ω o / superAvInput D v γ ω o`. -/
noncomputable def stscEfficiency (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (o : J) : ℝ := superAvOutput D u γ ω o / superAvInput D v γ ω o

section
variable {D : DecisionMatrix I R J} {v : I → ℝ} {u : R → ℝ} {γ ω : ℝ} {o : J}
theorem sptVirtualGap_def (j : J) : sptVirtualGap D v u j = -pvInput D v j + pvOutput D u j := rfl
@[simp, grind =] theorem sptVirtualGap_smul (t : ℝ) (j : J) :
    sptVirtualGap D (t • v) (t • u) j = t * sptVirtualGap D v u j := by
  rw [sptVirtualGap_def, pvInput_smul, pvOutput_smul, sptVirtualGap_def]; ring
theorem stscObj_def (κ w : ℝ) :
    stscObj D o κ v u w = -pvInput D v o + pvOutput D u o + κ * w := rfl
@[simp, grind =] theorem stscObj_smul (κ t w : ℝ) :
    stscObj D o κ (t • v) (t • u) (t * w) = t * stscObj D o κ v u w := by
  rw [stscObj_def, pvInput_smul, pvOutput_smul, stscObj_def]; ring
theorem stscVirtualGap_def (w : ℝ) (j : J) :
    stscVirtualGap D v u w j = -pvInput D v j + pvOutput D u j + w := rfl
@[simp, grind =] theorem stscVirtualGap_smul (t w : ℝ) (j : J) :
    stscVirtualGap D (t • v) (t • u) (t * w) j = t * stscVirtualGap D v u w j := by
  rw [stscVirtualGap_def, pvInput_smul, pvOutput_smul, stscVirtualGap_def]; ring
theorem stscEfficiency_def :
    stscEfficiency D v u γ ω o = superAvOutput D u γ ω o / superAvInput D v γ ω o := rfl
end

/-- The difference `superAvOutput - superAvInput` is independent of `γ`. -/
theorem superAvOutput_sub_superAvInput (D : DecisionMatrix I R J) (v : I → ℝ) (u : R → ℝ)
    (γ ω : ℝ) (j : J) :
    superAvOutput D u γ ω j - superAvInput D v γ ω j = -pvInput D v j + pvOutput D u j + ω := by
  rw [superAvOutput_def, superAvInput_def]; ring
/-- At scalar price `w`, `superAvOutput - superAvInput` at `j` equals `stscVirtualGap`. -/
theorem superAvOutput_sub_superAvInput_eq_stscVirtualGap (D : DecisionMatrix I R J)
    (v : I → ℝ) (u : R → ℝ) (γ w : ℝ) (j : J) :
    superAvOutput D u γ w j - superAvInput D v γ w j = stscVirtualGap D v u w j := by
  rw [superAvOutput_sub_superAvInput, stscVirtualGap_def]
/-- At virtual scalar price `κ * w`, `superAvOutput - superAvInput` at `o` equals `stscObj`. -/
theorem superAvOutput_sub_superAvInput_eq_stscObj (D : DecisionMatrix I R J) (o : J) (κ : ℝ)
    (v : I → ℝ) (u : R → ℝ) (γ w : ℝ) :
    superAvOutput D u γ (κ * w) o - superAvInput D v γ (κ * w) o = stscObj D o κ v u w := by
  rw [superAvOutput_sub_superAvInput, stscObj_def]
end SuperGapAndEff

section SuperOptAndPrimal
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [DecidableEq J]

/-- Dual (TAP) optimality for the super-efficiency sPT model (minimizing `tapObj τ Q P`). -/
def IsSPTDualOptimal (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : Prop :=
  IsSPTDualFeasible D o π Q P ∧
    ∀ π' Q' P', IsSPTDualFeasible D o π' Q' P' → tapObj τ Q P ≤ tapObj τ Q' P'

/-- Dual (TAP) optimality for the super-efficiency sTSc model (minimizing `tapObj τ Q P`). -/
def IsSTScDualOptimal (D : DecisionMatrix I R J) (o : J) (κ τ : ℝ) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : Prop :=
  IsSTScDualFeasible D o κ π Q P ∧
    ∀ π' Q' P', IsSTScDualFeasible D o κ π' Q' P' → tapObj τ Q P ≤ tapObj τ Q' P'

section
variable {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
theorem isSPTDualOptimal_def : IsSPTDualOptimal D o τ π Q P = (IsSPTDualFeasible D o π Q P ∧
    ∀ π' Q' P', IsSPTDualFeasible D o π' Q' P' → tapObj τ Q P ≤ tapObj τ Q' P') := rfl
@[simp, grind =] theorem isSPTDualOptimal_iff : IsSPTDualOptimal D o τ π Q P ↔
    IsSPTDualFeasible D o π Q P ∧
      ∀ π' Q' P', IsSPTDualFeasible D o π' Q' P' → tapObj τ Q P ≤ tapObj τ Q' P' := .rfl
theorem IsSPTDualOptimal.feasible (h : IsSPTDualOptimal D o τ π Q P) :
    IsSPTDualFeasible D o π Q P := h.1
theorem IsSPTDualOptimal.tapObj_le (h : IsSPTDualOptimal D o τ π Q P)
    {π' : J → ℝ} {Q' : I → ℝ} {P' : R → ℝ} (h' : IsSPTDualFeasible D o π' Q' P') :
    tapObj τ Q P ≤ tapObj τ Q' P' := h.2 π' Q' P' h'
theorem isSTScDualOptimal_def : IsSTScDualOptimal D o κ τ π Q P =
    (IsSTScDualFeasible D o κ π Q P ∧
      ∀ π' Q' P', IsSTScDualFeasible D o κ π' Q' P' → tapObj τ Q P ≤ tapObj τ Q' P') := rfl
@[simp, grind =] theorem isSTScDualOptimal_iff : IsSTScDualOptimal D o κ τ π Q P ↔
    IsSTScDualFeasible D o κ π Q P ∧
      ∀ π' Q' P', IsSTScDualFeasible D o κ π' Q' P' → tapObj τ Q P ≤ tapObj τ Q' P' := .rfl
theorem IsSTScDualOptimal.feasible (h : IsSTScDualOptimal D o κ τ π Q P) :
    IsSTScDualFeasible D o κ π Q P := h.1
theorem IsSTScDualOptimal.tapObj_le (h : IsSTScDualOptimal D o κ τ π Q P)
    {π' : J → ℝ} {Q' : I → ℝ} {P' : R → ℝ} (h' : IsSTScDualFeasible D o κ π' Q' P') :
    tapObj τ Q P ≤ tapObj τ Q' P' := h.2 π' Q' P' h'
end

/-- Literal printed primal feasibility for the sPT model (with lower bounds `τ ≤`). -/
def IsLiteralSPTPrimalFeasible (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ)
    (u : R → ℝ) : Prop :=
  (∀ j ∈ Finset.univ.erase o, sptVirtualGap D v u j ≤ 0) ∧
    (∀ i, τ ≤ D.input i o * v i) ∧ (∀ r, τ ≤ D.output r o * u r) ∧ (∀ i, 0 ≤ v i)

/-- Repaired LP-dual primal (TVG) feasibility for the sPT model (with upper bounds `≤ τ`). -/
def IsSPTPrimalFeasible (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ)
    (u : R → ℝ) : Prop :=
  (∀ j ∈ Finset.univ.erase o, sptVirtualGap D v u j ≤ 0) ∧
    (∀ i, D.input i o * v i ≤ τ) ∧ (∀ r, D.output r o * u r ≤ τ) ∧ (∀ i, 0 ≤ v i)

/-- Primal (TVG) optimality for the repaired sPT model (maximizing `sptVirtualGap D v u o`). -/
def IsSPTPrimalOptimal (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ)
    (u : R → ℝ) : Prop :=
  IsSPTPrimalFeasible D o τ v u ∧
    ∀ v' u', IsSPTPrimalFeasible D o τ v' u' → sptVirtualGap D v' u' o ≤ sptVirtualGap D v u o

section
variable {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ} {u : R → ℝ}
theorem isLiteralSPTPrimalFeasible_def : IsLiteralSPTPrimalFeasible D o τ v u =
    ((∀ j ∈ Finset.univ.erase o, sptVirtualGap D v u j ≤ 0) ∧
      (∀ i, τ ≤ D.input i o * v i) ∧ (∀ r, τ ≤ D.output r o * u r) ∧ (∀ i, 0 ≤ v i)) := rfl
@[simp, grind =] theorem isLiteralSPTPrimalFeasible_iff : IsLiteralSPTPrimalFeasible D o τ v u ↔
    (∀ j ∈ Finset.univ.erase o, sptVirtualGap D v u j ≤ 0) ∧
      (∀ i, τ ≤ D.input i o * v i) ∧ (∀ r, τ ≤ D.output r o * u r) ∧ (∀ i, 0 ≤ v i) := .rfl
theorem isSPTPrimalFeasible_def : IsSPTPrimalFeasible D o τ v u =
    ((∀ j ∈ Finset.univ.erase o, sptVirtualGap D v u j ≤ 0) ∧
      (∀ i, D.input i o * v i ≤ τ) ∧ (∀ r, D.output r o * u r ≤ τ) ∧ (∀ i, 0 ≤ v i)) := rfl
@[simp, grind =] theorem isSPTPrimalFeasible_iff : IsSPTPrimalFeasible D o τ v u ↔
    (∀ j ∈ Finset.univ.erase o, sptVirtualGap D v u j ≤ 0) ∧
      (∀ i, D.input i o * v i ≤ τ) ∧ (∀ r, D.output r o * u r ≤ τ) ∧ (∀ i, 0 ≤ v i) := .rfl
theorem IsSPTPrimalFeasible.gap_le_zero (h : IsSPTPrimalFeasible D o τ v u) {j : J}
    (hj : j ≠ o) : sptVirtualGap D v u j ≤ 0 :=
  h.1 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
theorem IsSPTPrimalFeasible.input_le (h : IsSPTPrimalFeasible D o τ v u) (i : I) :
    D.input i o * v i ≤ τ := h.2.1 i
theorem IsSPTPrimalFeasible.output_le (h : IsSPTPrimalFeasible D o τ v u) (r : R) :
    D.output r o * u r ≤ τ := h.2.2.1 r
theorem IsSPTPrimalFeasible.v_nonneg (h : IsSPTPrimalFeasible D o τ v u) (i : I) : 0 ≤ v i :=
  h.2.2.2 i
theorem isSPTPrimalOptimal_def : IsSPTPrimalOptimal D o τ v u = (IsSPTPrimalFeasible D o τ v u ∧
    ∀ v' u', IsSPTPrimalFeasible D o τ v' u' → sptVirtualGap D v' u' o ≤ sptVirtualGap D v u o) :=
  rfl
@[simp, grind =] theorem isSPTPrimalOptimal_iff : IsSPTPrimalOptimal D o τ v u ↔
    IsSPTPrimalFeasible D o τ v u ∧
      ∀ v' u', IsSPTPrimalFeasible D o τ v' u' → sptVirtualGap D v' u' o ≤ sptVirtualGap D v u o :=
  .rfl
theorem IsSPTPrimalOptimal.feasible (h : IsSPTPrimalOptimal D o τ v u) :
    IsSPTPrimalFeasible D o τ v u := h.1
theorem IsSPTPrimalOptimal.gap_le (h : IsSPTPrimalOptimal D o τ v u) {v' : I → ℝ} {u' : R → ℝ}
    (h' : IsSPTPrimalFeasible D o τ v' u') : sptVirtualGap D v' u' o ≤ sptVirtualGap D v u o :=
  h.2 v' u' h'
end

/-- Literal printed primal feasibility for the sTSc model (with lower bounds `τ ≤`). -/
def IsLiteralSTScPrimalFeasible (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ)
    (u : R → ℝ) (w : ℝ) : Prop :=
  (∀ j ∈ Finset.univ.erase o, stscVirtualGap D v u w j ≤ 0) ∧
    (∀ i, τ ≤ D.input i o * v i) ∧ (∀ r, τ ≤ D.output r o * u r) ∧ (∀ i, 0 ≤ v i)

/-- Repaired LP-dual primal (TVG) feasibility for the sTSc model (with upper bounds `≤ τ`). -/
def IsSTScPrimalFeasible (D : DecisionMatrix I R J) (o : J) (τ : ℝ) (v : I → ℝ)
    (u : R → ℝ) (w : ℝ) : Prop :=
  (∀ j ∈ Finset.univ.erase o, stscVirtualGap D v u w j ≤ 0) ∧
    (∀ i, D.input i o * v i ≤ τ) ∧ (∀ r, D.output r o * u r ≤ τ) ∧ (∀ i, 0 ≤ v i)

/-- Primal (TVG) optimality for the repaired sTSc model (maximizing `stscObj D o κ v u w`). -/
def IsSTScPrimalOptimal (D : DecisionMatrix I R J) (o : J) (κ τ : ℝ) (v : I → ℝ) (u : R → ℝ)
    (w : ℝ) : Prop :=
  IsSTScPrimalFeasible D o τ v u w ∧
    ∀ v' u' w', IsSTScPrimalFeasible D o τ v' u' w' →
      stscObj D o κ v' u' w' ≤ stscObj D o κ v u w

section
variable {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
theorem isLiteralSTScPrimalFeasible_def : IsLiteralSTScPrimalFeasible D o τ v u w =
    ((∀ j ∈ Finset.univ.erase o, stscVirtualGap D v u w j ≤ 0) ∧
      (∀ i, τ ≤ D.input i o * v i) ∧ (∀ r, τ ≤ D.output r o * u r) ∧ (∀ i, 0 ≤ v i)) := rfl
@[simp, grind =] theorem isLiteralSTScPrimalFeasible_iff :
    IsLiteralSTScPrimalFeasible D o τ v u w ↔
      (∀ j ∈ Finset.univ.erase o, stscVirtualGap D v u w j ≤ 0) ∧
        (∀ i, τ ≤ D.input i o * v i) ∧ (∀ r, τ ≤ D.output r o * u r) ∧ (∀ i, 0 ≤ v i) := .rfl
theorem isSTScPrimalFeasible_def : IsSTScPrimalFeasible D o τ v u w =
    ((∀ j ∈ Finset.univ.erase o, stscVirtualGap D v u w j ≤ 0) ∧
      (∀ i, D.input i o * v i ≤ τ) ∧ (∀ r, D.output r o * u r ≤ τ) ∧ (∀ i, 0 ≤ v i)) := rfl
@[simp, grind =] theorem isSTScPrimalFeasible_iff : IsSTScPrimalFeasible D o τ v u w ↔
    (∀ j ∈ Finset.univ.erase o, stscVirtualGap D v u w j ≤ 0) ∧
      (∀ i, D.input i o * v i ≤ τ) ∧ (∀ r, D.output r o * u r ≤ τ) ∧ (∀ i, 0 ≤ v i) := .rfl
theorem IsSTScPrimalFeasible.gap_le_zero (h : IsSTScPrimalFeasible D o τ v u w) {j : J}
    (hj : j ≠ o) : stscVirtualGap D v u w j ≤ 0 :=
  h.1 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
theorem IsSTScPrimalFeasible.input_le (h : IsSTScPrimalFeasible D o τ v u w) (i : I) :
    D.input i o * v i ≤ τ := h.2.1 i
theorem IsSTScPrimalFeasible.output_le (h : IsSTScPrimalFeasible D o τ v u w) (r : R) :
    D.output r o * u r ≤ τ := h.2.2.1 r
theorem IsSTScPrimalFeasible.v_nonneg (h : IsSTScPrimalFeasible D o τ v u w) (i : I) : 0 ≤ v i :=
  h.2.2.2 i
theorem isSTScPrimalOptimal_def : IsSTScPrimalOptimal D o κ τ v u w =
    (IsSTScPrimalFeasible D o τ v u w ∧
      ∀ v' u' w', IsSTScPrimalFeasible D o τ v' u' w' →
        stscObj D o κ v' u' w' ≤ stscObj D o κ v u w) := rfl
@[simp, grind =] theorem isSTScPrimalOptimal_iff : IsSTScPrimalOptimal D o κ τ v u w ↔
    IsSTScPrimalFeasible D o τ v u w ∧
      ∀ v' u' w', IsSTScPrimalFeasible D o τ v' u' w' →
        stscObj D o κ v' u' w' ≤ stscObj D o κ v u w := .rfl
theorem IsSTScPrimalOptimal.feasible (h : IsSTScPrimalOptimal D o κ τ v u w) :
    IsSTScPrimalFeasible D o τ v u w := h.1
theorem IsSTScPrimalOptimal.obj_le (h : IsSTScPrimalOptimal D o κ τ v u w)
    {v' : I → ℝ} {u' : R → ℝ} {w' : ℝ} (h' : IsSTScPrimalFeasible D o τ v' u' w') :
    stscObj D o κ v' u' w' ≤ stscObj D o κ v u w := h.2 v' u' w' h'
end
end SuperOptAndPrimal

section SuperBenchmarks
variable {I R J : Type*}
/-- Super-efficiency sPT/sTSc benchmark input `D.input i o * (1 + Q i)`. -/
def sptBenchmarkInput (D : DecisionMatrix I R J) (o : J) (Q : I → ℝ) (i : I) : ℝ :=
  D.input i o * (1 + Q i)
theorem sptBenchmarkInput_def {D : DecisionMatrix I R J} {o : J} {Q : I → ℝ} {i : I} :
    sptBenchmarkInput D o Q i = D.input i o * (1 + Q i) := rfl
/-- Super-efficiency sPT/sTSc benchmark output `D.output r o * (1 - P r)`. -/
def sptBenchmarkOutput (D : DecisionMatrix I R J) (o : J) (P : R → ℝ) (r : R) : ℝ :=
  D.output r o * (1 - P r)
theorem sptBenchmarkOutput_def {D : DecisionMatrix I R J} {o : J} {P : R → ℝ} {r : R} :
    sptBenchmarkOutput D o P r = D.output r o * (1 - P r) := rfl
end SuperBenchmarks

section PeerSum
variable {I R J : Type*} [Fintype J]
/-- Intensity-weighted input peer combination `∑ j, D.input i j * π j`. -/
def peerSumInput (D : DecisionMatrix I R J) (π : J → ℝ) (i : I) : ℝ := ∑ j, D.input i j * π j
/-- Intensity-weighted output peer combination `∑ j, D.output r j * π j`. -/
def peerSumOutput (D : DecisionMatrix I R J) (π : J → ℝ) (r : R) : ℝ := ∑ j, D.output r j * π j
variable {D : DecisionMatrix I R J} {π : J → ℝ}
theorem peerSumInput_def (i : I) : peerSumInput D π i = ∑ j, D.input i j * π j := rfl
theorem peerSumOutput_def (r : R) : peerSumOutput D π r = ∑ j, D.output r j * π j := rfl
/-- When `π o = 0`, `peerSumInput D π i` equals the sum over `Finset.univ.erase o`. -/
theorem peerSumInput_eq_sum_erase [DecidableEq J] {o : J} (ho : π o = 0) (i : I) :
    peerSumInput D π i = ∑ j ∈ Finset.univ.erase o, D.input i j * π j := by
  rw [peerSumInput_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), ho, mul_zero, zero_add]
/-- When `π o = 0`, `peerSumOutput D π r` equals the sum over `Finset.univ.erase o`. -/
theorem peerSumOutput_eq_sum_erase [DecidableEq J] {o : J} (ho : π o = 0) (r : R) :
    peerSumOutput D π r = ∑ j ∈ Finset.univ.erase o, D.output r j * π j := by
  rw [peerSumOutput_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), ho, mul_zero, zero_add]
end PeerSum

/-! ### 5. Appendix A Additive DEA Models (Eqs. (A.3)–(A.11)) -/

section AdditiveDEA
section Obj
variable {I R : Type*} [Fintype I] [Fintype R]
/-- Additive DEA objective `(∑ i, sx i * bx i) + ∑ r, sy r * by_ r`. -/
def additiveDEAObj (bx : I → ℝ) (by_ : R → ℝ) (sx : I → ℝ) (sy : R → ℝ) : ℝ :=
  (∑ i, sx i * bx i) + ∑ r, sy r * by_ r
theorem additiveDEAObj_def (bx : I → ℝ) (by_ : R → ℝ) (sx : I → ℝ) (sy : R → ℝ) :
    additiveDEAObj bx by_ sx sy = (∑ i, sx i * bx i) + ∑ r, sy r * by_ r := rfl
end Obj

section Envelopment
variable {I R J : Type*} [Fintype J]
/-- CRS Additive DEA envelopment feasibility at DMU `o`. -/
def IsCRSAdditiveDEAFeasible (D : DecisionMatrix I R J) (o : J) (lam : J → ℝ) (sx : I → ℝ)
    (sy : R → ℝ) : Prop :=
  (∀ i, (∑ j, D.input i j * lam j) + sx i = D.input i o) ∧
    (∀ r, -(∑ j, D.output r j * lam j) + sy r = -D.output r o) ∧
    (∀ j, 0 ≤ lam j) ∧ (∀ i, 0 ≤ sx i) ∧ (∀ r, 0 ≤ sy r)
/-- VRS Additive DEA envelopment feasibility at DMU `o`. -/
def IsVRSAdditiveDEAFeasible (D : DecisionMatrix I R J) (o : J) (lam : J → ℝ) (sx : I → ℝ)
    (sy : R → ℝ) : Prop := IsCRSAdditiveDEAFeasible D o lam sx sy ∧ (∑ j, lam j) = 1
variable {D : DecisionMatrix I R J} {o : J} {lam : J → ℝ} {sx : I → ℝ} {sy : R → ℝ}
theorem isCRSAdditiveDEAFeasible_def : IsCRSAdditiveDEAFeasible D o lam sx sy =
    ((∀ i, (∑ j, D.input i j * lam j) + sx i = D.input i o) ∧
      (∀ r, -(∑ j, D.output r j * lam j) + sy r = -D.output r o) ∧
      (∀ j, 0 ≤ lam j) ∧ (∀ i, 0 ≤ sx i) ∧ (∀ r, 0 ≤ sy r)) := rfl
@[simp, grind =] theorem isCRSAdditiveDEAFeasible_iff : IsCRSAdditiveDEAFeasible D o lam sx sy ↔
    (∀ i, (∑ j, D.input i j * lam j) + sx i = D.input i o) ∧
      (∀ r, -(∑ j, D.output r j * lam j) + sy r = -D.output r o) ∧
      (∀ j, 0 ≤ lam j) ∧ (∀ i, 0 ≤ sx i) ∧ (∀ r, 0 ≤ sy r) := .rfl
theorem isVRSAdditiveDEAFeasible_def : IsVRSAdditiveDEAFeasible D o lam sx sy =
    (IsCRSAdditiveDEAFeasible D o lam sx sy ∧ (∑ j, lam j) = 1) := rfl
@[simp, grind =] theorem isVRSAdditiveDEAFeasible_iff : IsVRSAdditiveDEAFeasible D o lam sx sy ↔
    IsCRSAdditiveDEAFeasible D o lam sx sy ∧ (∑ j, lam j) = 1 := .rfl
end Envelopment

section Multiplier
variable {I R J : Type*} [Fintype I] [Fintype R]
/-- CRS Additive DEA multiplier feasibility (without scalar shift `σ`). -/
def IsCRSAdditiveDEAMultiplierFeasible (D : DecisionMatrix I R J) (bx : I → ℝ) (by_ : R → ℝ)
    (v : I → ℝ) (u : R → ℝ) : Prop :=
  (∀ j, 0 ≤ pvInput D v j - pvOutput D u j) ∧ (∀ i, bx i ≤ v i) ∧ (∀ r, by_ r ≤ u r)
/-- VRS Additive DEA multiplier feasibility (with free scalar shift `σ`). -/
def IsVRSAdditiveDEAMultiplierFeasible (D : DecisionMatrix I R J) (bx : I → ℝ) (by_ : R → ℝ)
    (v : I → ℝ) (u : R → ℝ) (σ : ℝ) : Prop :=
  (∀ j, 0 ≤ pvInput D v j - pvOutput D u j + σ) ∧ (∀ i, bx i ≤ v i) ∧ (∀ r, by_ r ≤ u r)
variable {D : DecisionMatrix I R J} {bx : I → ℝ} {by_ : R → ℝ} {v : I → ℝ} {u : R → ℝ} {σ : ℝ}
theorem isCRSAdditiveDEAMultiplierFeasible_def : IsCRSAdditiveDEAMultiplierFeasible D bx by_ v u =
    ((∀ j, 0 ≤ pvInput D v j - pvOutput D u j) ∧ (∀ i, bx i ≤ v i) ∧ (∀ r, by_ r ≤ u r)) := rfl
@[simp, grind =] theorem isCRSAdditiveDEAMultiplierFeasible_iff :
    IsCRSAdditiveDEAMultiplierFeasible D bx by_ v u ↔
      (∀ j, 0 ≤ pvInput D v j - pvOutput D u j) ∧ (∀ i, bx i ≤ v i) ∧ (∀ r, by_ r ≤ u r) := .rfl
theorem isVRSAdditiveDEAMultiplierFeasible_def :
    IsVRSAdditiveDEAMultiplierFeasible D bx by_ v u σ =
      ((∀ j, 0 ≤ pvInput D v j - pvOutput D u j + σ) ∧ (∀ i, bx i ≤ v i) ∧
        (∀ r, by_ r ≤ u r)) := rfl
@[simp, grind =] theorem isVRSAdditiveDEAMultiplierFeasible_iff :
    IsVRSAdditiveDEAMultiplierFeasible D bx by_ v u σ ↔
      (∀ j, 0 ≤ pvInput D v j - pvOutput D u j + σ) ∧ (∀ i, bx i ≤ v i) ∧
        (∀ r, by_ r ≤ u r) := .rfl
end Multiplier
end AdditiveDEA

/-! ### 6. Table 1 Worked Example Dataset (Section 5, Table 1) -/

section Table1Example
/-- DMU `K` index (`0 : Fin 6`) in the six-DMU benchmark dataset. -/
def dmuK : Fin 6 := 0
/-- DMU `A` index (`1 : Fin 6`) in the six-DMU benchmark dataset. -/
def dmuA : Fin 6 := 1
/-- DMU `B` index (`2 : Fin 6`) in the six-DMU benchmark dataset. -/
def dmuB : Fin 6 := 2
/-- DMU `D` index (`3 : Fin 6`) in the six-DMU benchmark dataset. -/
def dmuD : Fin 6 := 3
/-- DMU `G` index (`4 : Fin 6`) in the six-DMU benchmark dataset. -/
def dmuG : Fin 6 := 4
/-- DMU `H` index (`5 : Fin 6`) in the six-DMU benchmark dataset. -/
def dmuH : Fin 6 := 5
theorem dmuK_def : dmuK = 0 := rfl
theorem dmuA_def : dmuA = 1 := rfl
theorem dmuB_def : dmuB = 2 := rfl
theorem dmuD_def : dmuD = 3 := rfl
theorem dmuG_def : dmuG = 4 := rfl
theorem dmuH_def : dmuH = 5 := rfl

/-- Observed input matrix `X` for the six-DMU benchmark (`K, A, B, D, G, H`). -/
noncomputable def table1Input : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 8 / 5 | 0, 1 => 23 / 10 | 0, 2 => 1
    | 0, 3 => 19 / 10 | 0, 4 => 9 / 5 | 0, 5 => 5 / 2
    | 1, 0 => 145 | 1, 1 => 120 | 1, 2 => 29
    | 1, 3 => 281 | 1, 4 => 250 | 1, 5 => 100
theorem table1Input_def : table1Input = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 8 / 5 | 0, 1 => 23 / 10 | 0, 2 => 1
    | 0, 3 => 19 / 10 | 0, 4 => 9 / 5 | 0, 5 => 5 / 2
    | 1, 0 => 145 | 1, 1 => 120 | 1, 2 => 29
    | 1, 3 => 281 | 1, 4 => 250 | 1, 5 => 100 := rfl
@[simp] theorem table1Input_0_0 : table1Input 0 0 = 8 / 5 := rfl
@[simp] theorem table1Input_0_1 : table1Input 0 1 = 23 / 10 := rfl
@[simp] theorem table1Input_0_2 : table1Input 0 2 = 1 := rfl
@[simp] theorem table1Input_0_3 : table1Input 0 3 = 19 / 10 := rfl
@[simp] theorem table1Input_0_4 : table1Input 0 4 = 9 / 5 := rfl
@[simp] theorem table1Input_0_5 : table1Input 0 5 = 5 / 2 := rfl
@[simp] theorem table1Input_1_0 : table1Input 1 0 = 145 := rfl
@[simp] theorem table1Input_1_1 : table1Input 1 1 = 120 := rfl
@[simp] theorem table1Input_1_2 : table1Input 1 2 = 29 := rfl
@[simp] theorem table1Input_1_3 : table1Input 1 3 = 281 := rfl
@[simp] theorem table1Input_1_4 : table1Input 1 4 = 250 := rfl
@[simp] theorem table1Input_1_5 : table1Input 1 5 = 100 := rfl
@[simp] theorem table1Input_0_dmuK : table1Input 0 dmuK = 8 / 5 := rfl
@[simp] theorem table1Input_0_dmuA : table1Input 0 dmuA = 23 / 10 := rfl
@[simp] theorem table1Input_0_dmuB : table1Input 0 dmuB = 1 := rfl
@[simp] theorem table1Input_0_dmuD : table1Input 0 dmuD = 19 / 10 := rfl
@[simp] theorem table1Input_0_dmuG : table1Input 0 dmuG = 9 / 5 := rfl
@[simp] theorem table1Input_0_dmuH : table1Input 0 dmuH = 5 / 2 := rfl
@[simp] theorem table1Input_1_dmuK : table1Input 1 dmuK = 145 := rfl
@[simp] theorem table1Input_1_dmuA : table1Input 1 dmuA = 120 := rfl
@[simp] theorem table1Input_1_dmuB : table1Input 1 dmuB = 29 := rfl
@[simp] theorem table1Input_1_dmuD : table1Input 1 dmuD = 281 := rfl
@[simp] theorem table1Input_1_dmuG : table1Input 1 dmuG = 250 := rfl
@[simp] theorem table1Input_1_dmuH : table1Input 1 dmuH = 100 := rfl

/-- Observed output matrix `Y` for the six-DMU benchmark (`K, A, B, D, G, H`). -/
def table1Output : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun r j ↦ match r, j with
    | 0, 0 => 1036 | 0, 1 => 1327 | 0, 2 => 567
    | 0, 3 => 2446 | 0, 4 => 1794 | 0, 5 => 1000
    | 1, 0 => 49 | 1, 1 => 97 | 1, 2 => 89
    | 1, 3 => 97 | 1, 4 => 57 | 1, 5 => 70
theorem table1Output_def : table1Output = Matrix.of fun r j ↦ match r, j with
    | 0, 0 => 1036 | 0, 1 => 1327 | 0, 2 => 567
    | 0, 3 => 2446 | 0, 4 => 1794 | 0, 5 => 1000
    | 1, 0 => 49 | 1, 1 => 97 | 1, 2 => 89
    | 1, 3 => 97 | 1, 4 => 57 | 1, 5 => 70 := rfl
@[simp] theorem table1Output_0_0 : table1Output 0 0 = 1036 := rfl
@[simp] theorem table1Output_0_1 : table1Output 0 1 = 1327 := rfl
@[simp] theorem table1Output_0_2 : table1Output 0 2 = 567 := rfl
@[simp] theorem table1Output_0_3 : table1Output 0 3 = 2446 := rfl
@[simp] theorem table1Output_0_4 : table1Output 0 4 = 1794 := rfl
@[simp] theorem table1Output_0_5 : table1Output 0 5 = 1000 := rfl
@[simp] theorem table1Output_1_0 : table1Output 1 0 = 49 := rfl
@[simp] theorem table1Output_1_1 : table1Output 1 1 = 97 := rfl
@[simp] theorem table1Output_1_2 : table1Output 1 2 = 89 := rfl
@[simp] theorem table1Output_1_3 : table1Output 1 3 = 97 := rfl
@[simp] theorem table1Output_1_4 : table1Output 1 4 = 57 := rfl
@[simp] theorem table1Output_1_5 : table1Output 1 5 = 70 := rfl
@[simp] theorem table1Output_0_dmuK : table1Output 0 dmuK = 1036 := rfl
@[simp] theorem table1Output_0_dmuA : table1Output 0 dmuA = 1327 := rfl
@[simp] theorem table1Output_0_dmuB : table1Output 0 dmuB = 567 := rfl
@[simp] theorem table1Output_0_dmuD : table1Output 0 dmuD = 2446 := rfl
@[simp] theorem table1Output_0_dmuG : table1Output 0 dmuG = 1794 := rfl
@[simp] theorem table1Output_0_dmuH : table1Output 0 dmuH = 1000 := rfl
@[simp] theorem table1Output_1_dmuK : table1Output 1 dmuK = 49 := rfl
@[simp] theorem table1Output_1_dmuA : table1Output 1 dmuA = 97 := rfl
@[simp] theorem table1Output_1_dmuB : table1Output 1 dmuB = 89 := rfl
@[simp] theorem table1Output_1_dmuD : table1Output 1 dmuD = 97 := rfl
@[simp] theorem table1Output_1_dmuG : table1Output 1 dmuG = 57 := rfl
@[simp] theorem table1Output_1_dmuH : table1Output 1 dmuH = 70 := rfl

/-- Strict positivity of every entry in `table1Input`. -/
theorem table1Input_pos (i : Fin 2) (j : Fin 6) : 0 < table1Input i j := by
  fin_cases i <;> fin_cases j <;> norm_num
/-- Strict positivity of every entry in `table1Output`. -/
theorem table1Output_pos (r : Fin 2) (j : Fin 6) : 0 < table1Output r j := by
  fin_cases r <;> fin_cases j <;> norm_num

/-- Decision matrix for the worked numerical example on the six-DMU benchmark dataset. -/
noncomputable def table1DecisionMatrix : DecisionMatrix (Fin 2) (Fin 2) (Fin 6) where
  input := table1Input
  output := table1Output
  input_pos := table1Input_pos
  output_pos := table1Output_pos
theorem table1DecisionMatrix_def : table1DecisionMatrix =
    ⟨table1Input, table1Output, table1Input_pos, table1Output_pos⟩ := rfl
@[simp, grind =] theorem table1DecisionMatrix_input : table1DecisionMatrix.input = table1Input :=
  rfl
@[simp, grind =] theorem table1DecisionMatrix_output :
    table1DecisionMatrix.output = table1Output := rfl
end Table1Example

end Papers.arxiv_2406_06090.VirtualGapAnalysis
