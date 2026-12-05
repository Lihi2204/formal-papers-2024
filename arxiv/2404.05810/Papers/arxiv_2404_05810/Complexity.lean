module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Modjtaba Shokrian Zini,
   Juan Miguel Arrazola, Nathan Wiebe, "Ground State Preparation via Dynamical Cooling",
   arXiv:2404.05810, https://arxiv.org/abs/2404.05810. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05810.Defs
public import Papers.arxiv_2404_05810.GQSP
public import Papers.arxiv_2404_05810.SignApproximation
public import Papers.arxiv_2404_05810.ShiftExponential
public import Papers.arxiv_2404_05810.DysonLeakage
public import Papers.arxiv_2404_05810.EffectiveEvolution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis and Non-Vacuity Witnesses (Theorem 7)

This module proves **Theorem 7 (`claim:com_analysis`, `main.tex:305-315`)** of *Ground State
Preparation via Dynamical Cooling* (`arXiv:2404.05810`), wiring together the query counts and
success probability guarantees established in Theorem 1 (`GQSP.lean`), Lemma 3
(`SignApproximation.lean`), Lemma 4 (`ShiftExponential.lean`), and Theorem 5 (`DysonLeakage.lean`),
and provides concrete non-degenerate intended-domain joint non-vacuity witnesses for all headline
results.

## Main definitions

* `signOracleQueries` — total calls `2 * fourierSignDegree ε δ` to `e^{±iH}` needed to synthesize
  the GQSP sign-function circuit via Theorem 1 and Lemma 3.
* `evolutionStepsPerIter` — unit-scale simulation steps `⌈leakageEvolutionTime δ⌉` per iteration.
* `energyRegisterQubits` — bitwidth `n = ⌈log₂(2π / ε)⌉` of an `ε`-accurate energy register for
  `shiftHamiltonian n H` (Lemma 4).
* `qpeQueriesPerIter` — QSP-based QPE query count `(energyRegisterQubits ε + 1) * signOracleQueries`
  per iteration.
* `expHQueriesTotal`, `uaQueriesTotal` — total queries to `e^{±iH}` and `U_A` across `d`
  iterations with per-iteration failure probability `δ = 1 / d`.
* `incoherentAncillas`, `coherentAncillas` — ancilla qubit counts for the incoherent (`O(1)`) and
  coherent (`O(d log(1/ε))`) variants of the algorithm.

## Main results

* `one_sub_inv_pow_ge_quarter` — `(1 - 1 / d)^d ≥ 1 / 4` for all `d ≥ 2`.
* `sign_circuit_synthesis` — direct combination of Theorem 1 and Lemma 3 synthesizing
  `fourierSignApprox ε δ` via a GQSP circuit with `2 * fourierSignDegree ε δ` oracle calls.
* `energyRegisterQubits_resolution` — `2π / 2^(energyRegisterQubits ε) ≤ ε` for all `ε > 0`.
* `complexity_analysis` — **Theorem 7 (`claim:com_analysis`)**, proving constant success
  probability `≥ 1 / 4`, `Õ(d^{3/2} / ε)` queries to `e^{±iH}`, `Õ(d^{3/2})` queries to `U_A`,
  `O(1)` incoherent ancillas, and `O(d log(2 / ε))` coherent ancillas (plus `_le_half` with
  literal `log(1 / ε)` for `ε ≤ 1 / 2`).
* `intended_domain_nonvacuity` — concrete non-degenerate 2×2 quantum system (`H = diag(-1/2, 1/2)`,
  `P = Π_{<0}(H) = diag(1, 0)`, non-commuting Pauli-`X` perturbation `A`) simultaneously inhabiting
  all standing and local hypotheses of the paper's main theorems.
-/

public section

noncomputable section

open Matrix Complex
open scoped Kronecker

namespace Papers.arxiv_2404_05810

/-! ### Resource Definitions Wired to Theorem 1, Lemma 3, Lemma 4, and Theorem 5 -/

/-- Number of calls to `e^{iH}` and `e^{-iH}` used by the GQSP circuit of Theorem 1
(`gqsp_laurent_representation`) to implement the Fourier sign approximation `fourierSignApprox ε δ`
of Lemma 3 (`fourier_approximation_of_sign`): `k` forward and `k` inverse calls where
`k = fourierSignDegree ε δ`. -/
def signOracleQueries (ε δ : ℝ) : ℕ :=
  2 * fourierSignDegree ε δ

/-- Formula for `signOracleQueries`. -/
theorem signOracleQueries_eq (ε δ : ℝ) :
    signOracleQueries ε δ = 2 * fourierSignDegree ε δ := by
  simp [signOracleQueries]

/-- Number of unit-time Hamiltonian simulation segments per iteration for evolution time
`t = leakageEvolutionTime δ = π ⌈1 / (π √δ)⌉` (Theorem 5). -/
def evolutionStepsPerIter (δ : ℝ) : ℕ :=
  Nat.ceil (leakageEvolutionTime δ)

/-- Formula for `evolutionStepsPerIter`. -/
theorem evolutionStepsPerIter_eq (δ : ℝ) :
    evolutionStepsPerIter δ = Nat.ceil (leakageEvolutionTime δ) := by
  simp [evolutionStepsPerIter]

/-- Number of qubits `n = ⌈log₂(2π / ε)⌉` in an energy register achieving grid spacing
`2π / 2^n ≤ ε` in the coherent shift operator `shiftHamiltonian n H` (Eq. (4) and Lemma 4). -/
def energyRegisterQubits (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * Real.pi / ε) / Real.log 2)

/-- Formula for `energyRegisterQubits`. -/
theorem energyRegisterQubits_eq (ε : ℝ) :
    energyRegisterQubits ε = Nat.ceil (Real.log (2 * Real.pi / ε) / Real.log 2) := by
  simp [energyRegisterQubits]

/-- Queries to `e^{±iH}` per iteration for QSP-based QPE binary search across
`energyRegisterQubits ε` bits (`main.tex:310`), calling the GQSP sign circuit once per bit. -/
def qpeQueriesPerIter (ε δ : ℝ) : ℕ :=
  (energyRegisterQubits ε + 1) * signOracleQueries ε δ

/-- Formula for `qpeQueriesPerIter`. -/
theorem qpeQueriesPerIter_eq (ε δ : ℝ) :
    qpeQueriesPerIter ε δ = (energyRegisterQubits ε + 1) * signOracleQueries ε δ := by
  simp [qpeQueriesPerIter]

/-- Total queries to `e^{±iH}` per iteration: QSP-based QPE plus time evolution under `H̃` for
`evolutionStepsPerIter δ` steps, each calling the GQSP sign circuit for `REF(Π_{< E}(H))`. -/
def expHQueriesPerIter (ε δ : ℝ) : ℕ :=
  qpeQueriesPerIter ε δ + evolutionStepsPerIter δ * signOracleQueries ε δ

/-- Formula for `expHQueriesPerIter`. -/
theorem expHQueriesPerIter_eq (ε δ : ℝ) :
    expHQueriesPerIter ε δ =
      qpeQueriesPerIter ε δ + evolutionStepsPerIter δ * signOracleQueries ε δ := by
  simp [expHQueriesPerIter]

/-- Total queries to `e^{±iH}` over `d` iterations at per-iteration failure rate `δ = 1 / d`. -/
def expHQueriesTotal (d : ℕ) (ε : ℝ) : ℕ :=
  d * expHQueriesPerIter ε (1 / (d : ℝ))

/-- Formula for `expHQueriesTotal`. -/
theorem expHQueriesTotal_eq (d : ℕ) (ε : ℝ) :
    expHQueriesTotal d ε = d * expHQueriesPerIter ε (1 / (d : ℝ)) := by
  simp [expHQueriesTotal]

/-- Total queries to the block-encoding `U_A` of the perturbation `A` over `d` iterations at
per-iteration failure rate `δ = 1 / d`. -/
def uaQueriesTotal (d : ℕ) : ℕ :=
  d * evolutionStepsPerIter (1 / (d : ℝ))

/-- Formula for `uaQueriesTotal`. -/
theorem uaQueriesTotal_eq (d : ℕ) :
    uaQueriesTotal d = d * evolutionStepsPerIter (1 / (d : ℝ)) := by
  simp [uaQueriesTotal]

/-- Ancilla qubit count for the incoherent algorithm: `1` GQSP ancilla qubit (`block2x2`) plus
`1` measurement/block-encoding ancilla qubit reused across all iterations (`O(1)`). -/
def incoherentAncillas : ℕ := 2

/-- Ancilla qubit count for the coherent algorithm over `d` iterations at resolution `ε`:
`2` base ancilla qubits plus `d` fresh `energyRegisterQubits ε`-qubit energy registers
(`main.tex:280`, `O(d log(1 / ε))`). -/
def coherentAncillas (d : ℕ) (ε : ℝ) : ℕ :=
  2 + d * energyRegisterQubits ε

/-- Formula for `coherentAncillas`. -/
theorem coherentAncillas_eq (d : ℕ) (ε : ℝ) :
    coherentAncillas d ε = 2 + d * energyRegisterQubits ε := by
  simp [coherentAncillas]

/-! ### Elementary Analytic Bounds -/

private theorem one_add_mul_le_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    calc
      1 + ((n : ℝ) + 1) * x ≤ (1 + (n : ℝ) * x) * (1 + x) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]
      _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)

/-- Lower bound `(1 - 1 / d)^d ≥ 1 / 4` for all `d ≥ 2` (`main.tex:313`). -/
theorem one_sub_inv_pow_ge_quarter {d : ℕ} (hd : 2 ≤ d) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ d := by
  have hmono : ∀ n : ℕ, 2 ≤ n →
      (1 - 1 / (n : ℝ)) ^ n ≤ (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
    intro n hn
    have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hbase_pos : 0 < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]; linarith
    have hratio_eq :
        ((1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) / ((1 - 1 / (n : ℝ)) ^ n) =
          ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n := by
      have h1 : 1 - 1 / ((n + 1 : ℕ) : ℝ) = (n : ℝ) / ((n : ℝ) + 1) := by
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hn1_pos.ne']
        ring
      have h2 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      have h3 : ((n : ℝ) / ((n : ℝ) + 1)) / (((n : ℝ) - 1) / (n : ℝ)) =
          1 + 1 / ((n : ℝ) ^ 2 - 1) := by
        field_simp [hn_pos.ne', hn1_pos.ne', hnm1_pos.ne', hnsq_pos.ne']
        ring
      rw [pow_succ', h1, h2, mul_div_assoc, ← div_pow, h3]
    have hbern : 1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) ≤
        (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n :=
      one_add_mul_le_pow_nonneg (by positivity) n
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) *
        (1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) := by
      have hrew : ((n : ℝ) / ((n : ℝ) + 1)) * (1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) =
          ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (n : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1)) := by
        field_simp [hn1_pos.ne', hnsq_pos.ne']
        ring
      rw [hrew, one_le_div (mul_pos hn1_pos hnsq_pos)]
      nlinarith
    have hratio_ge1 : (1 : ℝ) ≤
        ((1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) / ((1 - 1 / (n : ℝ)) ^ n) := by
      rw [hratio_eq]
      exact hge1.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
    exact (one_le_div (pow_pos hbase_pos n)).mp hratio_ge1
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => exact ih.trans (hmono k hk)

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h2]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) h1

private theorem nat_rpow_three_halves (d : ℕ) :
    (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) * Real.sqrt (d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hdpos,
      Real.rpow_one]

/-- The `energyRegisterQubits ε`-qubit register of Lemma 4 achieves energy grid resolution
`2π / 2^n ≤ ε` for every `ε > 0`. -/
theorem energyRegisterQubits_resolution {ε : ℝ} (hε0 : 0 < ε) :
    2 * Real.pi / (2 ^ energyRegisterQubits ε : ℝ) ≤ ε := by
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  have hceil : Real.log (2 * Real.pi / ε) / Real.log 2 ≤ (energyRegisterQubits ε : ℝ) :=
    Nat.le_ceil _
  have hlog_le : Real.log (2 * Real.pi / ε) ≤ Real.log ((2 : ℝ) ^ energyRegisterQubits ε) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2_pos).mp hceil
  have h2pi_pos : 0 < 2 * Real.pi / ε := div_pos (mul_pos two_pos Real.pi_pos) hε0
  have hpow_ge : 2 * Real.pi / ε ≤ (2 : ℝ) ^ energyRegisterQubits ε := by
    rw [← Real.exp_log h2pi_pos, ← Real.exp_log (pow_pos two_pos (energyRegisterQubits ε))]
    exact Real.exp_le_exp.mpr hlog_le
  rw [div_le_iff₀ (pow_pos two_pos _)]
  exact (div_le_iff₀ hε0).mp hpow_ge |>.trans_eq (mul_comm _ _)

private theorem energyRegisterQubits_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (energyRegisterQubits ε : ℝ) ≤ 8 * Real.log (2 / ε) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h2ε_ge : (2 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hlog_ge : (1 / 2 : ℝ) < Real.log (2 / ε) :=
    hlog2.trans (Real.log_lt_log two_pos h2ε_ge)
  have harg_le : Real.log (2 * Real.pi / ε) ≤ 2 * Real.log 2 + Real.log (2 / ε) := by
    have h4 : 2 * Real.pi / ε ≤ 4 * (2 / ε) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h1 : 2 * Real.pi ≤ 4 * 2 := by linarith
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h1 hε0.le
    calc
      Real.log (2 * Real.pi / ε) ≤ Real.log (4 * (2 / ε)) :=
        Real.log_le_log (by positivity) h4
      _ = Real.log (2 ^ 2) + Real.log (2 / ε) := by
        rw [Real.log_mul (by norm_num) (by positivity)]; norm_num
      _ = 2 * Real.log 2 + Real.log (2 / ε) := by rw [Real.log_pow]; norm_num
  have hdiv_le : Real.log (2 * Real.pi / ε) / Real.log 2 ≤ 2 + 2 * Real.log (2 / ε) := by
    have hstep1 : Real.log (2 * Real.pi / ε) / Real.log 2 ≤
        2 + Real.log (2 / ε) / Real.log 2 := by
      rw [div_le_iff₀ hlog2_pos]
      have hrew : (2 + Real.log (2 / ε) / Real.log 2) * Real.log 2 =
          2 * Real.log 2 + Real.log (2 / ε) := by
        field_simp [hlog2_pos.ne']
      linarith
    have hstep2 : Real.log (2 / ε) / Real.log 2 ≤ 2 * Real.log (2 / ε) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hceil_lt : (energyRegisterQubits ε : ℝ) < Real.log (2 * Real.pi / ε) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
      rw [le_div_iff₀ hε0]; linarith [Real.pi_gt_three])) hlog2_pos.le)
  linarith

private theorem evolutionStepsPerIter_le {d : ℕ} (hd : 2 ≤ d) :
    (evolutionStepsPerIter (1 / (d : ℝ)) : ℝ) ≤ 6 * Real.sqrt (d : ℝ) := by
  have hd_r : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hd_pos.le]; linarith
  have hsqrt_inv : Real.sqrt (1 / (d : ℝ)) = 1 / Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have harg_eq : 1 / (Real.pi * Real.sqrt (1 / (d : ℝ))) = Real.sqrt (d : ℝ) / Real.pi := by
    rw [hsqrt_inv]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
  have ht_nonneg : 0 ≤ leakageEvolutionTime (1 / (d : ℝ)) := by
    rw [leakageEvolutionTime_eq]
    exact mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
  have ht_le : leakageEvolutionTime (1 / (d : ℝ)) ≤ Real.sqrt (d : ℝ) + Real.pi := by
    rw [leakageEvolutionTime_eq, harg_eq]
    have hc : (Nat.ceil (Real.sqrt (d : ℝ) / Real.pi) : ℝ) < Real.sqrt (d : ℝ) / Real.pi + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hc.le Real.pi_pos.le
    calc
      Real.pi * (Nat.ceil (Real.sqrt (d : ℝ) / Real.pi) : ℝ)
        ≤ Real.pi * (Real.sqrt (d : ℝ) / Real.pi + 1) := hmul
      _ = Real.sqrt (d : ℝ) + Real.pi := by field_simp [Real.pi_pos.ne']
  have hceil_lt : (evolutionStepsPerIter (1 / (d : ℝ)) : ℝ) <
      leakageEvolutionTime (1 / (d : ℝ)) + 1 :=
    Nat.ceil_lt_add_one ht_nonneg
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  linarith

/-! ### Direct Wiring of Theorem 1 + Lemma 3 (GQSP Sign-Function Synthesis) -/

/-- Direct synthesis of the Fourier sign approximation `fourierSignApprox ε δ` (Lemma 3) via a
GQSP circuit (Theorem 1, `gqsp_laurent_representation`) using `signOracleQueries ε δ = 2 k` calls
to `U` and `Uᴴ` (`k = fourierSignDegree ε δ`). -/
theorem sign_circuit_synthesis {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let k := fourierSignDegree ε δ
    ∃ (θ φ : Fin (k + k + 1) → ℝ) (lam : ℝ),
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ),
        U ∈ Matrix.unitaryGroup ι ℂ →
        topLeftBlock (gqspCircuit k k θ φ lam U) =
          evalLaurentAtUnitary U (fourierSignApprox ε δ) := by
  dsimp only
  have hF := fourier_approximation_of_sign hε0 hε1 hδ0 hδ1
  have hbound : ∀ x : ℝ, ‖evalLaurentUnitCircle (fourierSignApprox ε δ) x‖ ^ 2 ≤ 1 := by
    intro x
    have h1 : ‖evalLaurentUnitCircle (fourierSignApprox ε δ) x‖ ≤ 1 := by
      let y : ℝ := x - 2 * Real.pi * ↑(⌊(x + Real.pi) / (2 * Real.pi)⌋)
      have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hy_lo : -Real.pi ≤ y := by
        have hfl := Int.floor_le ((x + Real.pi) / (2 * Real.pi))
        have := (le_div_iff₀ h2pi).mp hfl
        dsimp only [y]; linarith
      have hy_hi : y ≤ Real.pi := by
        have hfl := Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi))
        have := (div_lt_iff₀ h2pi).mp hfl
        dsimp only [y]; linarith
      have hper : evalLaurentUnitCircle (fourierSignApprox ε δ) x =
          evalLaurentUnitCircle (fourierSignApprox ε δ) y := by
        simp only [evalLaurentUnitCircle_eq]
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 1
        have hdiff : ((n : ℂ) * (x : ℂ) * Complex.I) =
            ((n : ℂ) * (y : ℂ) * Complex.I) +
              ((n * ⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℂ) *
                (2 * (Real.pi : ℂ) * Complex.I) := by
          simp only [y]; push_cast; ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper]
      exact hF.2.2.2.2.1 y ⟨hy_lo, hy_hi⟩
    nlinarith [norm_nonneg (evalLaurentUnitCircle (fourierSignApprox ε δ) x)]
  exact gqsp_laurent_representation (fourierSignDegree ε δ) (fourierSignDegree ε δ)
    (fourierSignApprox ε δ) hF.1 hbound

/-! ### Theorem 7: Complexity Analysis (`claim:com_analysis`, `main.tex:305-315`) -/

/-- **Theorem 7 (`claim:com_analysis`, `main.tex:305-315`)**:
For any number of iterations `d ≥ 2` and energy resolution `ε ∈ (0, 1)`, setting per-iteration
failure probability `δ = 1 / d`:
1. The sign-function approximation `fourierSignApprox ε (1 / d)` is synthesized by a GQSP circuit
   making `signOracleQueries ε (1 / d)` calls to `e^{±iH}` (Theorem 1 + Lemma 3).
2. For any C⋆-algebra `B`, star projection `P : B`, and self-adjoint perturbation `A : B` with
   `‖A‖ ≤ 1`, each step leaks probability at most `1 / d` (Theorem 5), so the `d`-iteration
   survival probability lower bound satisfies `(1 - leakage)^d ≥ (1 - 1 / d)^d ≥ 1 / 4`.
3. Total queries to `e^{±iH}` satisfy `expHQueriesTotal d ε ≤ 10560 * (d^{3/2} / ε) * log d *
   log(2 / ε)` (`Õ(d^{3/2} / ε)`).
4. Total queries to `U_A` satisfy `uaQueriesTotal d ≤ 6 * d^{3/2}` (`Õ(d^{3/2})`).
5. The incoherent variant uses `incoherentAncillas = 2` (`O(1)`) ancilla qubits, and the coherent
   variant uses `coherentAncillas d ε ≤ 10 * d * log(2 / ε)` (`O(d log(2 / ε))`) ancilla qubits
   with energy grid spacing `2π / 2^(energyRegisterQubits ε) ≤ ε` (Lemma 4). -/
theorem complexity_analysis {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (let k := fourierSignDegree ε (1 / (d : ℝ))
      ∃ (θ φ : Fin (k + k + 1) → ℝ) (lam : ℝ),
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ),
          U ∈ Matrix.unitaryGroup ι ℂ →
          topLeftBlock (gqspCircuit k k θ φ lam U) =
            evalLaurentAtUnitary U (fourierSignApprox ε (1 / (d : ℝ)))) ∧
    (∀ {B : Type*} [CStarAlgebra B] {P A : B},
      IsStarProjection P → IsSelfAdjoint A → ‖A‖ ≤ 1 →
      (1 / 4 : ℝ) ≤
        (1 - ‖(1 - P) *
          NormedSpace.exp ((-Complex.I * (leakageEvolutionTime (1 / (d : ℝ)) : ℂ)) •
            perturbedHamiltonian P A (1 / (d : ℝ))) * P‖ ^ 2) ^ d) ∧
    ((expHQueriesTotal d ε : ℝ) ≤
      10560 * ((d : ℝ) ^ (3 / 2 : ℝ) / ε) * Real.log (d : ℝ) * Real.log (2 / ε)) ∧
    ((uaQueriesTotal d : ℝ) ≤ 6 * (d : ℝ) ^ (3 / 2 : ℝ)) ∧
    (incoherentAncillas ≤ 2) ∧
    ((coherentAncillas d ε : ℝ) ≤ 10 * (d : ℝ) * Real.log (2 / ε)) ∧
    (2 * Real.pi / (2 ^ energyRegisterQubits ε : ℝ) ≤ ε) := by
  have hd_r : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hδ0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hδ_half : (1 / (d : ℝ) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos hd_r
  have hδ1 : (1 / (d : ℝ) : ℝ) < 1 := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hd_pos.le]; linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlog_eps_ge : (1 / 2 : ℝ) < Real.log (2 / ε) :=
    hlog2.trans (Real.log_lt_log two_pos (by rw [lt_div_iff₀ hε0]; linarith))
  have hlog_d_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by linarith)
  -- Sign oracle query bound from Lemma 3 (`fourier_approximation_of_sign_le_half`).
  have hsign_le : (signOracleQueries ε (1 / (d : ℝ)) : ℝ) ≤ 480 / ε * Real.log (d : ℝ) := by
    have hF := fourier_approximation_of_sign_le_half hε0 hε1 hδ0 hδ_half
    have hdeg := hF.2.2.2.1
    rw [one_div_one_div] at hdeg
    rw [signOracleQueries_eq, Nat.cast_mul, Nat.cast_ofNat]
    calc
      2 * (fourierSignDegree ε (1 / (d : ℝ)) : ℝ) ≤ 2 * (240 / ε * Real.log (d : ℝ)) := by gcongr
      _ = 480 / ε * Real.log (d : ℝ) := by ring
  have hsteps_le : (evolutionStepsPerIter (1 / (d : ℝ)) : ℝ) ≤ 6 * Real.sqrt (d : ℝ) :=
    evolutionStepsPerIter_le hd
  have hn_le : (energyRegisterQubits ε : ℝ) ≤ 8 * Real.log (2 / ε) :=
    energyRegisterQubits_le hε0 hε1
  refine ⟨sign_circuit_synthesis hε0 hε1 hδ0 hδ1, ?_, ?_, ?_, le_rfl, ?_,
    energyRegisterQubits_resolution hε0⟩
  · -- Part 2: `d`-iteration retention probability `≥ (1 - 1/d)^d ≥ 1/4`.
    intro B _ P A hP hAsa hA
    have hleak := evolution_leakage_bound hP hAsa hA hδ0 hδ1
    have h1sub_nonneg : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) := by linarith
    have hstep : 1 - 1 / (d : ℝ) ≤
        1 - ‖(1 - P) *
          NormedSpace.exp ((-Complex.I * (leakageEvolutionTime (1 / (d : ℝ)) : ℂ)) •
            perturbedHamiltonian P A (1 / (d : ℝ))) * P‖ ^ 2 := by
      linarith
    exact (one_sub_inv_pow_ge_quarter hd).trans (pow_le_pow_left₀ h1sub_nonneg hstep d)
  · -- Part 3: Total `e^{±iH}` queries `≤ 10560 * (d^{3/2} / ε) * log d * log(2 / ε)`.
    rw [expHQueriesTotal_eq, expHQueriesPerIter_eq, qpeQueriesPerIter_eq,
      Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    have hcoeff : ((energyRegisterQubits ε : ℝ) + 1) +
        (evolutionStepsPerIter (1 / (d : ℝ)) : ℝ) ≤
        22 * Real.sqrt (d : ℝ) * Real.log (2 / ε) := by
      have h1 : (energyRegisterQubits ε : ℝ) + 1 ≤ 10 * Real.log (2 / ε) := by linarith
      have h2 : 10 * Real.log (2 / ε) ≤ 10 * Real.sqrt (d : ℝ) * Real.log (2 / ε) := by
        nlinarith
      have h3 : 6 * Real.sqrt (d : ℝ) ≤ 12 * Real.sqrt (d : ℝ) * Real.log (2 / ε) := by
        nlinarith
      linarith
    have hper : ((energyRegisterQubits ε : ℝ) + 1) * (signOracleQueries ε (1 / (d : ℝ)) : ℝ) +
        (evolutionStepsPerIter (1 / (d : ℝ)) : ℝ) * (signOracleQueries ε (1 / (d : ℝ)) : ℝ) ≤
        (22 * Real.sqrt (d : ℝ) * Real.log (2 / ε)) * (480 / ε * Real.log (d : ℝ)) := by
      rw [← add_mul]
      exact mul_le_mul hcoeff hsign_le (Nat.cast_nonneg _) (by positivity)
    calc
      (d : ℝ) * (((energyRegisterQubits ε : ℝ) + 1) * (signOracleQueries ε (1 / (d : ℝ)) : ℝ) +
          (evolutionStepsPerIter (1 / (d : ℝ)) : ℝ) * (signOracleQueries ε (1 / (d : ℝ)) : ℝ))
        ≤ (d : ℝ) * ((22 * Real.sqrt (d : ℝ) * Real.log (2 / ε)) *
            (480 / ε * Real.log (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hper hd_pos.le
      _ = 10560 * (((d : ℝ) * Real.sqrt (d : ℝ)) / ε) * Real.log (d : ℝ) * Real.log (2 / ε) := by
          ring
      _ = 10560 * ((d : ℝ) ^ (3 / 2 : ℝ) / ε) * Real.log (d : ℝ) * Real.log (2 / ε) := by
          rw [nat_rpow_three_halves]
  · -- Part 4: Total `U_A` queries `≤ 6 * d^{3/2}`.
    rw [uaQueriesTotal_eq, Nat.cast_mul, nat_rpow_three_halves]
    calc
      (d : ℝ) * (evolutionStepsPerIter (1 / (d : ℝ)) : ℝ)
        ≤ (d : ℝ) * (6 * Real.sqrt (d : ℝ)) := mul_le_mul_of_nonneg_left hsteps_le hd_pos.le
      _ = 6 * ((d : ℝ) * Real.sqrt (d : ℝ)) := by ring
  · -- Part 6: Coherent ancillas `≤ 10 * d * log(2 / ε)`.
    rw [coherentAncillas_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
    have h2_le : (2 : ℝ) ≤ 2 * (d : ℝ) * Real.log (2 / ε) := by nlinarith
    have hd_mul : (d : ℝ) * (energyRegisterQubits ε : ℝ) ≤ 8 * (d : ℝ) * Real.log (2 / ε) := by
      calc
        (d : ℝ) * (energyRegisterQubits ε : ℝ) ≤ (d : ℝ) * (8 * Real.log (2 / ε)) :=
          mul_le_mul_of_nonneg_left hn_le hd_pos.le
        _ = 8 * (d : ℝ) * Real.log (2 / ε) := by ring
    linarith

/-- Corollary of **Theorem 7 (`claim:com_analysis`)** with literal `Real.log (1 / ε)` bounds
for `d ≥ 2` and `ε ∈ (0, 1 / 2]`. -/
theorem complexity_analysis_le_half {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ((expHQueriesTotal d ε : ℝ) ≤
      21120 * ((d : ℝ) ^ (3 / 2 : ℝ) / ε) * Real.log (d : ℝ) * Real.log (1 / ε)) ∧
    ((uaQueriesTotal d : ℝ) ≤ 6 * (d : ℝ) ^ (3 / 2 : ℝ)) ∧
    (incoherentAncillas ≤ 2) ∧
    ((coherentAncillas d ε : ℝ) ≤ 20 * (d : ℝ) * Real.log (1 / ε)) := by
  have hmain := complexity_analysis.{0, 0} hd hε0 (by linarith : ε < 1)
  have hlog : Real.log (2 / ε) ≤ 2 * Real.log (1 / ε) := by
    have hpow : 2 / ε ≤ (1 / ε) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hε0 (by positivity)]
      nlinarith
    calc
      Real.log (2 / ε) ≤ Real.log ((1 / ε) ^ 2) := Real.log_le_log (by positivity) hpow
      _ = 2 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_d_nonneg : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  refine ⟨?_, hmain.2.2.2.1, hmain.2.2.2.2.1, ?_⟩
  · calc
      (expHQueriesTotal d ε : ℝ)
        ≤ 10560 * ((d : ℝ) ^ (3 / 2 : ℝ) / ε) * Real.log (d : ℝ) * Real.log (2 / ε) :=
          hmain.2.2.1
      _ ≤ 10560 * ((d : ℝ) ^ (3 / 2 : ℝ) / ε) * Real.log (d : ℝ) * (2 * Real.log (1 / ε)) := by
          gcongr
      _ = 21120 * ((d : ℝ) ^ (3 / 2 : ℝ) / ε) * Real.log (d : ℝ) * Real.log (1 / ε) := by ring
  · calc
      (coherentAncillas d ε : ℝ) ≤ 10 * (d : ℝ) * Real.log (2 / ε) := hmain.2.2.2.2.2.1
      _ ≤ 10 * (d : ℝ) * (2 * Real.log (1 / ε)) := by gcongr
      _ = 20 * (d : ℝ) * Real.log (1 / ε) := by ring

/-! ### Concrete Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

open scoped Matrix.Norms.L2Operator in
/-- Joint non-vacuity witness on a non-degenerate 2-level quantum system:
* Hamiltonian `H = diag(-1/2, 1/2)` (Hermitian, non-scalar, eigenvalues `±1/2`),
* threshold `E = 0` with nontrivial ground-state projector `P = Π_{<0}(H) = diag(1, 0)`
  (`P ≠ 0`, `P ≠ 1`),
* Pauli-`X` perturbation `A = !![0, 1; 1, 0]` (`A.IsHermitian`, `‖A‖ ≤ 1`, `A * P ≠ P * A`,
  genuinely driving transitions between excited and ground states),
* unitary propagator `U = exp(i H) ∈ U(2)`,
* parameters `ε = 1 / 2`, `δ = 1 / 4`, `d = 2`, `n = 2`.

Simultaneously satisfies all standing and local hypotheses of Theorem 1, Lemma 2, Lemma 3,
Lemma 4, Lemmas 5–7, Theorem 5, repaired Theorem 6, and Theorem 7. -/
theorem intended_domain_nonvacuity :
    ∃ (H A : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (E ε δ : ℝ) (d n : ℕ),
      let P := thresholdProjector hH E
      let U := NormedSpace.exp (Complex.I • H)
      IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ A * P ≠ P * A ∧
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ 2 ≤ d ∧ 1 ≤ n ∧
      (‖(1 - P) *
        NormedSpace.exp ((-Complex.I * (leakageEvolutionTime δ : ℂ)) •
          perturbedHamiltonian P A δ) * P‖ ^ 2 ≤ δ) ∧
      (‖P *
        NormedSpace.exp ((-Complex.I * (effectiveEvolutionTime δ : ℂ)) •
          perturbedHamiltonian P A δ) * P -
        Complex.exp (Complex.I * (effectiveEvolutionTime δ : ℂ)) •
          (NormedSpace.exp ((-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)) * P)‖ ^ 2 ≤ δ) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-1 / 2 : ℂ), (1 / 2 : ℂ)]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hH_sq : H * H = ((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hP_eq : thresholdProjector hH 0 = Matrix.diagonal ![(1 : ℂ), 0] := by
    have heig : ∀ j : Fin 2, hH.eigenvalues j = -1 / 2 ∨ hH.eigenvalues j = 1 / 2 := by
      intro j
      let v : Fin 2 → ℂ := hH.eigenvectorBasis j
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h1 : ‖(hH.eigenvectorBasis j : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
          hH.eigenvectorBasis.orthonormal.1 j
        have hzero : (hH.eigenvectorBasis j : EuclideanSpace ℂ (Fin 2)) = 0 := by
          ext i; exact congrFun hv0 i
        rw [hzero, norm_zero] at h1
        norm_num at h1
      have hmul : H *ᵥ v = (hH.eigenvalues j : ℂ) • v := hH.mulVec_eigenvectorBasis j
      have hmul2 : (H * H) *ᵥ v = ((hH.eigenvalues j : ℂ) ^ 2) • v := by
        rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
      rw [hH_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul2
      have hcoeff : ((1 / 4 : ℂ) - (hH.eigenvalues j : ℂ) ^ 2) • v = 0 := by
        rw [sub_smul, hmul2, sub_self]
      have hsq_c : (hH.eigenvalues j : ℂ) ^ 2 = 1 / 4 := by
        rcases smul_eq_zero.mp hcoeff with h0 | hv0
        · exact (sub_eq_zero.mp h0).symm
        · exact absurd hv0 hv_ne
      have hsq_r : (hH.eigenvalues j) ^ 2 = 1 / 4 := by
        have := congrArg Complex.re hsq_c
        simpa [sq] using this
      have hfac : (hH.eigenvalues j - 1 / 2) * (hH.eigenvalues j + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · right; linarith
      · left; linarith
    have hcfc_eq : thresholdProjector hH 0 = hH.cfc (fun lam : ℝ => 1 / 2 - lam) := by
      rw [thresholdProjector_eq_cfc]
      simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      congr 2
      ext i j
      simp only [Matrix.diagonal_apply, Function.comp_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rcases heig i with h1 | h2
        · rw [h1]; norm_num
        · rw [h2]; norm_num
      · simp [hij]
    have hcfc_lin : hH.cfc (fun lam : ℝ => 1 / 2 - lam) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - H := by
      have hspec : H = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
          (star hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
      have hu : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          (star hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
      rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun lam : ℝ => 1 / 2 - lam) ∘ hH.eigenvalues) =
          (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Function.comp_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hdiag, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hu, ← hspec]
    rw [hcfc_eq, hcfc_lin]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
    norm_num
  have hP : IsStarProjection (thresholdProjector hH 0) :=
    isStarProjection_thresholdProjector hH 0
  have hP_ne0 : thresholdProjector hH 0 ≠ 0 := by
    rw [hP_eq]; intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  have hP_ne1 : thresholdProjector hH 0 ≠ 1 := by
    rw [hP_eq]; intro h
    have := congrFun (congrFun h 1) 1
    simp at this
  have hA_herm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_sq : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_norm : ‖A‖ ≤ 1 := by
    have hsq : ‖A‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_self_mul_star, hA_herm.star_eq, hA_sq]
      exact IsStarProjection.norm_le (1 : Matrix (Fin 2) (Fin 2) ℂ) (IsStarProjection.one _)
    nlinarith [norm_nonneg A]
  have hAP_ne : A * thresholdProjector hH 0 ≠ thresholdProjector hH 0 * A := by
    rw [hP_eq]
    intro h
    have := congrFun (congrFun h 0) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at this
  have hU_unitary : NormedSpace.exp (Complex.I • H) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hstar : star (NormedSpace.exp (Complex.I • H)) = NormedSpace.exp ((-Complex.I) • H) := by
      rw [NormedSpace.star_exp, star_smul, hH.star_eq, Complex.star_def, Complex.conj_I]
    rw [hstar, ← NormedSpace.exp_add_of_commute (by
      rw [Commute, SemiconjBy]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; ring_nf),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  refine ⟨H, A, hH, 0, 1 / 2, 1 / 4, 2, 2, hP, hP_ne0, hP_ne1, hA_herm, hA_norm, hAP_ne,
    hU_unitary, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by omega, ?_, ?_⟩
  · exact evolution_leakage_bound_matrix hP hA_herm hA_norm (by norm_num) (by norm_num)
  · exact effective_evolution_bound_matrix hP hA_herm hA_norm (by norm_num)

end Papers.arxiv_2404_05810

end
