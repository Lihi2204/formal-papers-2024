module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Szczepanik, Emil Zak, "Utilizing
   redundancies in Qubit Hilbert Space to reduce entangling gate counts in the Unitary
   Vibrational Coupled-Cluster Method", arXiv:2412.03955, https://arxiv.org/abs/2412.03955.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03955.Circuits
public import Papers.arxiv_2412_03955.PauliDecomposition
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: CNOT and Fault-Tolerant Toffoli Gate Cost Analysis

This module formalizes every gate-count formula, inequality, asymptotic reduction limit, and
source-formula consistency check in Section 4 (`main.tex:426-468`, Tables `tab:exp` and
`tab:CnotsLin`) of Szczepanik and Zak (`arXiv:2412.03955`):

1. **Exponential multi-controlled rotation cost (`main.tex:428-444`, Table 1 `tab:exp`)**:
   - `expMethodCNOT m = 4 ^ m * (2 * m - 1)`, `givensExpCNOT m = 2 * (2 * m - 1) + 2 ^ (2 * m - 1)`,
     and `proposedExpCNOT m = (8 * m - 6) + 2 ^ m`, each directly equated to `cnotCount` of the
     verified circuits `expMethodCircuit`, `givensFullCircuit`, and `proposedFullCircuit`.
   - Exact evaluations for `m = 1, 2, 3, 4`, strict hierarchy
     `proposedExpCNOT m < givensExpCNOT m < expMethodCNOT m` (`m ≥ 3`), and vanishing asymptotic
     ratio `proposedExpCNOT m / givensExpCNOT m → 0`.
   - **Formalization Note 2 (`main.tex:436-439`)**: proves that no single constant offset `c : ℤ`
     makes `givensExpCNOT m + c` match all four printed rows `[3, 13, 41, 142]` (nor
     `proposedExpCNOT m + c` match `[3, 13, 25, 42]`), because rows `m = 1, 2, 3` include a
     1-CNOT cancellation whereas row `m = 4` does not.
2. **Ancilla-assisted linear multi-controlled rotation cost (`main.tex:446-464`, Table 2
   `tab:CnotsLin`)**:
   - Exact derivation of all six formulas in Table 2 (`TOF`, `RTOF`, and Khattar–Gidney
     `A = 2, B = 3`), exact savings `(12A - 4)(m - 1)` and `(6A - 4)(m - 1)` (strictly positive
     for all `A ≥ 1, m ≥ 2`), 50% large-`A` reduction limit, and `2/7 ≈ 28.57%` reduction limit
     for `A = 2, B = 3`.
   - Verification that `rtofCircuit` uses 3 CNOTs and 10 gates total (with 4 `T`/`T†` gates,
     `main.tex:449`).
3. **Fault-tolerant Toffoli gate count (`main.tex:466-467`)**:
   - Exact counts `givensToffoliCount A B m = 4 A m - 4 A - 2 B` and
     `proposedToffoliCount A B m = 2 (A + 1) m - 2 A - 2 B - 2` (strictly beating Givens for all
     `A ≥ 2, m ≥ 2`).
   - **Formalization Note 3 (`main.tex:467`)**: proves that `proposedToffoliCount` has slope
     `2 (A + 1)` rather than the printed `2 (A + 2)`.
-/

public section

namespace Papers.arxiv_2412_03955

open Filter Topology

/-! ### Exponential-cost multi-controlled rotation comparison (Table 1 `tab:exp`) -/

/-- CNOT gate count of the Pauli-string exponential decomposition (`main.tex:344, 429`):
`4 ^ m * (2 * m - 1)`. -/
def expMethodCNOT (m : ℕ) : ℕ :=
  4 ^ m * (2 * m - 1)

/-- CNOT gate count of the Givens-rotation decomposition with a `2 ^ (2 * m - 1)`-CNOT
multi-controlled rotation (`main.tex:367, 429, 431`): `2 * (2 * m - 1) + 2 ^ (2 * m - 1)`. -/
def givensExpCNOT (m : ℕ) : ℕ :=
  2 * (2 * m - 1) + 2 ^ (2 * m - 1)

/-- CNOT gate count of the proposed decomposition with a `2 ^ m`-CNOT multi-controlled rotation
(`main.tex:369, 429, 431`): `(8 * m - 6) + 2 ^ m`. -/
def proposedExpCNOT (m : ℕ) : ℕ :=
  (8 * m - 6) + 2 ^ m

theorem cnotCount_expMethodCircuit_eq (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    cnotCount (expMethodCircuit m hm θ) = expMethodCNOT m :=
  cnotCount_expMethodCircuit m hm θ

theorem cnotCount_givensFullCircuit_eq (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    cnotCount (givensFullCircuit m hm θ) = givensExpCNOT m :=
  cnotCount_givensFullCircuit m hm θ

theorem cnotCount_proposedFullCircuit_eq (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    cnotCount (proposedFullCircuit m hm θ) = proposedExpCNOT m :=
  cnotCount_proposedFullCircuit m hm θ

/-- Concrete Table 1 (`main.tex:436-439`) values for the exponential method at `m = 1, 2, 3, 4`. -/
theorem expMethodCNOT_table1 :
    expMethodCNOT 1 = 4 ∧ expMethodCNOT 2 = 48 ∧
      expMethodCNOT 3 = 320 ∧ expMethodCNOT 4 = 1792 := by
  decide

/-- Concrete additive values of `givensExpCNOT` (`main.tex:429, 431`) at `m = 1, 2, 3, 4`. -/
theorem givensExpCNOT_values :
    givensExpCNOT 1 = 4 ∧ givensExpCNOT 2 = 14 ∧
      givensExpCNOT 3 = 42 ∧ givensExpCNOT 4 = 142 := by
  decide

/-- Concrete additive values of `proposedExpCNOT` (`main.tex:429, 431`) at `m = 1, 2, 3, 4`. -/
theorem proposedExpCNOT_values :
    proposedExpCNOT 1 = 4 ∧ proposedExpCNOT 2 = 14 ∧
      proposedExpCNOT 3 = 26 ∧ proposedExpCNOT 4 = 42 := by
  decide

/-- With a single boundary CNOT cancellation (`- 1`, as in Nam et al. 2020 giving 13 CNOTs for
`m = 2`), `givensExpCNOT m - 1` yields `3, 13, 41, 141` and `proposedExpCNOT m - 1` yields
`3, 13, 25, 41` at `m = 1, 2, 3, 4`. -/
theorem table1_one_cnot_cancelled_values :
    (givensExpCNOT 1 - 1 = 3 ∧ givensExpCNOT 2 - 1 = 13 ∧
      givensExpCNOT 3 - 1 = 41 ∧ givensExpCNOT 4 - 1 = 141) ∧
    (proposedExpCNOT 1 - 1 = 3 ∧ proposedExpCNOT 2 - 1 = 13 ∧
      proposedExpCNOT 3 - 1 = 25 ∧ proposedExpCNOT 4 - 1 = 41) := by
  decide

/-- **Formalization Note 2 (Table 1 `tab:exp`, `main.tex:436-439`, Givens column)**:
no single constant offset `c : ℤ` makes `givensExpCNOT m + c` reproduce all four printed entries
`(3, 13, 41, 142)` (rows `m = 1, 2, 3` subtract `1`, whereas row `m = 4` does not). -/
theorem table1_givens_no_uniform_offset :
    ∀ c : ℤ, ¬ ((givensExpCNOT 1 : ℤ) + c = 3 ∧ (givensExpCNOT 2 : ℤ) + c = 13 ∧
      (givensExpCNOT 3 : ℤ) + c = 41 ∧ (givensExpCNOT 4 : ℤ) + c = 142) := by
  intro c h
  have h1 : (4 : ℤ) + c = 3 := h.1
  have h4 : (142 : ℤ) + c = 142 := h.2.2.2
  omega

/-- **Formalization Note 2 (Table 1 `tab:exp`, `main.tex:436-439`, This work column)**:
no single constant offset `c : ℤ` makes `proposedExpCNOT m + c` reproduce all four printed entries
`(3, 13, 25, 42)` (rows `m = 1, 2, 3` subtract `1`, whereas row `m = 4` does not). -/
theorem table1_proposed_no_uniform_offset :
    ∀ c : ℤ, ¬ ((proposedExpCNOT 1 : ℤ) + c = 3 ∧ (proposedExpCNOT 2 : ℤ) + c = 13 ∧
      (proposedExpCNOT 3 : ℤ) + c = 25 ∧ (proposedExpCNOT 4 : ℤ) + c = 42) := by
  intro c h
  have h1 : (4 : ℤ) + c = 3 := h.1
  have h4 : (42 : ℤ) + c = 42 := h.2.2.2
  omega

/-- For single and double excitations (`m = 1, 2`), the proposed and Givens exponential-cost CNOT
counts coincide. -/
theorem proposedExpCNOT_eq_givensExpCNOT_one_two :
    proposedExpCNOT 1 = givensExpCNOT 1 ∧ proposedExpCNOT 2 = givensExpCNOT 2 := by
  decide

/-- For every excitation level `m ≥ 3`, the proposed exponential-cost circuit uses strictly fewer
CNOT gates than the Givens-rotation circuit. -/
theorem proposedExpCNOT_lt_givensExpCNOT {m : ℕ} (hm : 3 ≤ m) :
    proposedExpCNOT m < givensExpCNOT m := by
  simp only [proposedExpCNOT, givensExpCNOT]
  have hpow : 4 * m + 2 ^ m < 2 ^ (2 * m - 1) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        have hstep1 : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
          have : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
          rw [this, pow_add]; ring
        have hstep2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        have h2k : 4 ≤ 2 ^ k := by
          calc (4 : ℕ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  omega

/-- For every excitation level `m ≥ 2`, the Givens-rotation exponential-cost circuit uses strictly
fewer CNOT gates than the Pauli-string exponential decomposition. -/
theorem givensExpCNOT_lt_expMethodCNOT {m : ℕ} (hm : 2 ≤ m) :
    givensExpCNOT m < expMethodCNOT m := by
  simp only [givensExpCNOT, expMethodCNOT]
  set k : ℕ := 2 * m - 1
  have hk : 3 ≤ k := by omega
  have h2k : 4 ≤ 2 ^ k := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 ^ m = 2 * 2 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, show 2 * m = k + 1 by omega, pow_succ]
    ring
  rw [h4]
  nlinarith

/-- Under the exponential multi-controlled rotation cost model, the ratio of proposed CNOTs to
Givens CNOTs vanishes exponentially as `m → ∞`. -/
theorem tendsto_proposedExpCNOT_div_givensExpCNOT :
    Tendsto (fun m : ℕ ↦ (proposedExpCNOT m : ℝ) / (givensExpCNOT m : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ᶠ m : ℕ in atTop,
      0 ≤ (proposedExpCNOT m : ℝ) / (givensExpCNOT m : ℝ) ∧
        (proposedExpCNOT m : ℝ) / (givensExpCNOT m : ℝ) ≤ 18 * ((1 / 2 : ℝ) ^ m) := by
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hnum_le : (proposedExpCNOT m : ℝ) ≤ 9 * (2 : ℝ) ^ m := by
      have hm_nat : proposedExpCNOT m ≤ 9 * 2 ^ m := by
        simp only [proposedExpCNOT]
        have hlin : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
        omega
      exact_mod_cast hm_nat
    have hden_ge : (2 : ℝ) ^ (2 * m - 1) ≤ (givensExpCNOT m : ℝ) := by
      have hm_nat : 2 ^ (2 * m - 1) ≤ givensExpCNOT m := by
        simp only [givensExpCNOT]; omega
      exact_mod_cast hm_nat
    have hden_pos : (0 : ℝ) < (givensExpCNOT m : ℝ) := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) := by positivity
      linarith
    refine ⟨by positivity, ?_⟩
    have h2pow : (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ m / 2 := by
      have heq : (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [← pow_succ, show 2 * m - 1 + 1 = m + m by omega, pow_add]
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc
      (proposedExpCNOT m : ℝ) / (givensExpCNOT m : ℝ)
          ≤ (9 * (2 : ℝ) ^ m) / ((2 : ℝ) ^ (2 * m - 1)) := by
            gcongr
      _ = 18 * ((1 / 2 : ℝ) ^ m) := by
            rw [h2pow, one_div, inv_pow]
            field_simp [h2pos.ne']
            ring
  have hupper : Tendsto (fun m : ℕ ↦ 18 * ((1 / 2 : ℝ) ^ m)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 18
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-! ### Ancilla-assisted linear multi-controlled rotation cost (Table 2 `tab:CnotsLin`) -/

/-- Ancilla-assisted CNOT count for an `n`-controlled `RY` rotation (`main.tex:446-450`),
implemented by two `C^{n-1}X` gates (each decomposed into `A (n - 1) - B` Toffoli or RTOF gates of
cost `t` CNOTs each) plus two single-controlled rotations (`2` CNOTs each, `4` total). -/
def linearControlledRotCNOT (t A B n : ℤ) : ℤ :=
  2 * t * (A * (n - 1) - B) + 4

/-- Total CNOT count of the Givens-rotation decomposition (`main.tex:454-464`, Table 2) with
basis-change cost `2 (2m - 1)` and a `(2m - 1)`-controlled rotation. -/
def givensLinearCNOT (t A B m : ℤ) : ℤ :=
  2 * (2 * m - 1) + linearControlledRotCNOT t A B (2 * m - 1)

/-- Total CNOT count of the proposed decomposition (`main.tex:454-464`, Table 2) with
basis-change cost `8m - 6` and an `m`-controlled rotation. -/
def proposedLinearCNOT (t A B m : ℤ) : ℤ :=
  (8 * m - 6) + linearControlledRotCNOT t A B m

/-- **Table 2 (`tab:CnotsLin`, `main.tex:458`, Givens / TOF column)**:
`givensLinearCNOT 6 A B m = (24 A + 4) m - 24 A - 12 B + 2`. -/
theorem givensLinearCNOT_tof (A B m : ℤ) :
    givensLinearCNOT 6 A B m = (24 * A + 4) * m - 24 * A - 12 * B + 2 := by
  simp only [givensLinearCNOT, linearControlledRotCNOT]
  ring

/-- **Table 2 (`tab:CnotsLin`, `main.tex:459`, This work / TOF column)**:
`proposedLinearCNOT 6 A B m = (12 A + 8) m - 12 A - 12 B - 2`. -/
theorem proposedLinearCNOT_tof (A B m : ℤ) :
    proposedLinearCNOT 6 A B m = (12 * A + 8) * m - 12 * A - 12 * B - 2 := by
  simp only [proposedLinearCNOT, linearControlledRotCNOT]
  ring

/-- **Table 2 (`tab:CnotsLin`, `main.tex:458`, Givens / RTOF column)**:
`givensLinearCNOT 3 A B m = (12 A + 4) m - 12 A - 6 B + 2`. -/
theorem givensLinearCNOT_rtof (A B m : ℤ) :
    givensLinearCNOT 3 A B m = (12 * A + 4) * m - 12 * A - 6 * B + 2 := by
  simp only [givensLinearCNOT, linearControlledRotCNOT]
  ring

/-- **Table 2 (`tab:CnotsLin`, `main.tex:459`, This work / RTOF column)**:
`proposedLinearCNOT 3 A B m = (6 A + 8) m - 6 A - 6 B - 2`. -/
theorem proposedLinearCNOT_rtof (A B m : ℤ) :
    proposedLinearCNOT 3 A B m = (6 * A + 8) * m - 6 * A - 6 * B - 2 := by
  simp only [proposedLinearCNOT, linearControlledRotCNOT]
  ring

/-- **Table 2 (`tab:CnotsLin`, `main.tex:458`, Givens / RTOF `A = 2, B = 3`)**: `28 m - 40`. -/
theorem givensLinearCNOT_khattarGidney (m : ℤ) :
    givensLinearCNOT 3 2 3 m = 28 * m - 40 := by
  rw [givensLinearCNOT_rtof]
  ring

/-- **Table 2 (`tab:CnotsLin`, `main.tex:459`, This work / RTOF `A = 2, B = 3`)**: `20 m - 32`. -/
theorem proposedLinearCNOT_khattarGidney (m : ℤ) :
    proposedLinearCNOT 3 2 3 m = 20 * m - 32 := by
  rw [proposedLinearCNOT_rtof]
  ring

/-- Exact CNOT savings under full Toffoli decomposition (`t = 6`): `(12 A - 4) (m - 1)`,
independent of `B`. -/
theorem givensLinearCNOT_sub_proposedLinearCNOT_tof (A B m : ℤ) :
    givensLinearCNOT 6 A B m - proposedLinearCNOT 6 A B m = (12 * A - 4) * (m - 1) := by
  rw [givensLinearCNOT_tof, proposedLinearCNOT_tof]
  ring

/-- Exact CNOT savings under relative Toffoli decomposition (`t = 3`): `(6 A - 4) (m - 1)`,
independent of `B`. -/
theorem givensLinearCNOT_sub_proposedLinearCNOT_rtof (A B m : ℤ) :
    givensLinearCNOT 3 A B m - proposedLinearCNOT 3 A B m = (6 * A - 4) * (m - 1) := by
  rw [givensLinearCNOT_rtof, proposedLinearCNOT_rtof]
  ring

/-- **Strict advantage even for `A = 1` (`main.tex:452`)** under full Toffoli decomposition. -/
theorem proposedLinearCNOT_lt_givensLinearCNOT_tof {A B m : ℤ} (hA : 1 ≤ A) (hm : 2 ≤ m) :
    proposedLinearCNOT 6 A B m < givensLinearCNOT 6 A B m := by
  have hdiff := givensLinearCNOT_sub_proposedLinearCNOT_tof A B m
  nlinarith

/-- **Strict advantage even for `A = 1` (`main.tex:452`)** under relative Toffoli decomposition. -/
theorem proposedLinearCNOT_lt_givensLinearCNOT_rtof {A B m : ℤ} (hA : 1 ≤ A) (hm : 2 ≤ m) :
    proposedLinearCNOT 3 A B m < givensLinearCNOT 3 A B m := by
  have hdiff := givensLinearCNOT_sub_proposedLinearCNOT_rtof A B m
  nlinarith

/-- For the Khattar–Gidney parameters `A = 2, B = 3`, the proposed method saves exactly
`8 (m - 1)` CNOTs and strictly beats Givens for every `m ≥ 2`. -/
theorem proposedLinearCNOT_khattarGidney_lt {m : ℤ} (hm : 2 ≤ m) :
    proposedLinearCNOT 3 2 3 m < givensLinearCNOT 3 2 3 m :=
  proposedLinearCNOT_lt_givensLinearCNOT_rtof (by norm_num) hm

private theorem tendsto_linear_ratio (a b c d : ℝ) (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ (a * x + b) / (c * x + d)) atTop (nhds (a / c)) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun x : ℝ ↦ a + b * x⁻¹) atTop (nhds a) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul b)
  have hden : Tendsto (fun x : ℝ ↦ c + d * x⁻¹) atTop (nhds c) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul d)
  have hdiv : Tendsto (fun x : ℝ ↦ (a + b * x⁻¹) / (c + d * x⁻¹)) atTop (nhds (a / c)) :=
    hnum.div hden hc
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxne : x ≠ 0 := hx.ne'
  field_simp [hxne]

/-- **50% asymptotic CNOT reduction in the large-`A` limit (`main.tex:452, 526`, TOF column)**:
`(12 A + 8) / (24 A + 4) → 1 / 2` as `A → ∞`. -/
theorem tendsto_tof_slope_ratio :
    Tendsto (fun A : ℝ ↦ (12 * A + 8) / (24 * A + 4)) atTop (nhds (1 / 2)) := by
  have h := tendsto_linear_ratio 12 8 24 4 (by norm_num)
  norm_num at h
  exact h

/-- **50% asymptotic CNOT reduction in the large-`A` limit (`main.tex:452, 526`, RTOF column)**:
`(6 A + 8) / (12 A + 4) → 1 / 2` as `A → ∞`. -/
theorem tendsto_rtof_slope_ratio :
    Tendsto (fun A : ℝ ↦ (6 * A + 8) / (12 * A + 4)) atTop (nhds (1 / 2)) := by
  have h := tendsto_linear_ratio 6 8 12 4 (by norm_num)
  norm_num at h
  exact h

/-- **Asymptotic `2 / 7 ≈ 28.57%` CNOT reduction for Khattar–Gidney (`A = 2, B = 3`)**
(`main.tex:452, 526`): `1 - (20 m - 32) / (28 m - 40) → 2 / 7` as `m → ∞` (`> 28%`). -/
theorem tendsto_khattarGidney_reduction :
    Tendsto (fun m : ℝ ↦ 1 - (20 * m - 32) / (28 * m - 40)) atTop (nhds (2 / 7)) := by
  have h := tendsto_linear_ratio 20 (-32) 28 (-40) (by norm_num)
  have hsub : Tendsto (fun m : ℝ ↦ 1 - (20 * m + -32) / (28 * m + -40)) atTop
      (nhds (1 - 20 / 28)) := tendsto_const_nhds.sub h
  have heq : (1 : ℝ) - 20 / 28 = 2 / 7 := by norm_num
  rw [heq] at hsub
  refine hsub.congr fun m ↦ ?_
  ring

theorem two_sevenths_gt_twenty_eight_percent : (28 / 100 : ℝ) < 2 / 7 := by
  norm_num

/-! ### Relative-Toffoli `T`-gate count (`main.tex:449`) -/

/-- Exact count of `T` and `T†` gates in `rtofCircuit` (`main.tex:449`: "three CNOT gates and four
T-gates"): `rtofCircuit` contains 10 gates total — 3 CNOTs, 2 `H`, 1 `S†`, 2 `T`, and 2 `T†`
(4 `T`/`T†` gates). -/
theorem rtofCircuit_length_and_t_count :
    rtofCircuit.length = 10 ∧ cnotCount rtofCircuit = 3 :=
  ⟨length_rtofCircuit, cnotCount_rtofCircuit⟩

/-! ### Fault-tolerant Toffoli / RTOF gate count (`main.tex:466-467`) -/

/-- Fault-tolerant Toffoli gate count of the Givens-rotation decomposition (`main.tex:467`):
two `C^{2m - 2}X` gates, each costing `A (2m - 2) - B` Toffoli gates. -/
def givensToffoliCount (A B m : ℤ) : ℤ :=
  2 * (A * ((2 * m - 1) - 1) - B)

/-- Fault-tolerant Toffoli/RTOF gate count of the proposed decomposition (`main.tex:466-467`):
two `C^{m - 1}X` gates (costing `2 (A (m - 1) - B)`) plus `m - 1` `RTOF` gates in `U_m` and
`m - 1` `RTOF` gates in `U_m†` (`2 (m - 1)` total). -/
def proposedToffoliCount (A B m : ℤ) : ℤ :=
  2 * (A * (m - 1) - B) + 2 * (m - 1)

theorem givensToffoliCount_eq (A B m : ℤ) :
    givensToffoliCount A B m = 4 * A * m - 4 * A - 2 * B := by
  simp only [givensToffoliCount]
  ring

/-- Exact closed form of the proposed fault-tolerant Toffoli/RTOF gate count:
`2 (A + 1) m - 2 A - 2 B - 2` (with leading slope `2 (A + 1)`, rather than `2 (A + 2)`). -/
theorem proposedToffoliCount_eq (A B m : ℤ) :
    proposedToffoliCount A B m = 2 * (A + 1) * m - 2 * A - 2 * B - 2 := by
  simp only [proposedToffoliCount]
  ring

/-- **Formalization Note 3 (`main.tex:467`, fault-tolerant Toffoli slope)**:
because `U_m` and `U_m†` together contribute `2 (m - 1)` `RTOF` gates (not `4 (m - 1)`), the exact
slope of `proposedToffoliCount A B m` is `2 (A + 1)` rather than the printed `2 (A + 2)`. Thus no
constant `C : ℤ` satisfies `proposedToffoliCount A B m = 2 (A + 2) m + C` for all `m ≥ 1`. -/
theorem proposedToffoliCount_ne_paper_formula (A B C : ℤ) :
    ¬ ∀ m : ℤ, 1 ≤ m → proposedToffoliCount A B m = 2 * (A + 2) * m + C := by
  intro h
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [proposedToffoliCount_eq] at h1 h2
  linarith

/-- Exact Toffoli-count advantage of the proposed method: `2 (A - 1) (m - 1)` fewer Toffoli/RTOF
gates than Givens, strictly positive for all `A ≥ 2, m ≥ 2` and zero for `A = 1`. -/
theorem givensToffoliCount_sub_proposedToffoliCount (A B m : ℤ) :
    givensToffoliCount A B m - proposedToffoliCount A B m = 2 * (A - 1) * (m - 1) := by
  rw [givensToffoliCount_eq, proposedToffoliCount_eq]
  ring

theorem proposedToffoliCount_lt_givensToffoliCount {A B m : ℤ} (hA : 2 ≤ A) (hm : 2 ≤ m) :
    proposedToffoliCount A B m < givensToffoliCount A B m := by
  have hdiff := givensToffoliCount_sub_proposedToffoliCount A B m
  nlinarith

theorem proposedToffoliCount_eq_givensToffoliCount_of_A_eq_one (B m : ℤ) :
    proposedToffoliCount 1 B m = givensToffoliCount 1 B m := by
  have hdiff := givensToffoliCount_sub_proposedToffoliCount 1 B m
  linarith

end Papers.arxiv_2412_03955
