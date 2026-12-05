module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Papers.lipics_icalp_2024_16.ETsparseCompiler
public import Papers.lipics_icalp_2024_16.ETsparseHomCompiler

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of Approximation (`s^{1/3 - ε}-gap-ETsparse`, Theorem 8 & Corollary 11)

This module formalizes Section 4 of `lipics-icalp-2024-16` (Theorem 8 and Corollary 11):

* Integer exponent helper `gapPowOfEps` and real-power amplification lemma `gap_rpow_ineq`.
* Part 1 (`gapParamsPart1`, `gapETsparse_reducible_ThreeSAT`, `theorem8_part1`):
  for every field `F` and constant `0 < ε < 1 / 3`, `GapETsparse F ε` is `NP`-hard.
* Part 2 (`homGapParams`, `homGapETsparse_reducible_ThreeSAT`, `theorem8_part2`):
  for every characteristic-`0` field `F` and constant `0 < ε < 1 / 3`, `HomGapETsparse F ε`
  is `NP`-hard.
* Corollary 11 (`corollary11_part1`, `corollary11_part2`): separating YES and NO instances
  for any `s^{1/3 - ε}`-factor approximation algorithm for sparse-orbit complexity is
  `NP`-hard, in both general and homogeneous settings.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial Turing.MultiTapeTM

/-! ### Real-Power Gap Amplification Helpers -/

section GapHelpers

/-- Fixed integer constant `K ≥ 4` satisfying `1 / K ≤ ε`, used to choose polynomial-sized
degree parameter `d₄ ≥ A ^ K` without PCPs. -/
@[expose] noncomputable def gapPowOfEps (ε : ℝ) : ℕ :=
  max 4 (Nat.ceil (1 / ε))

/-- Properties of `gapPowOfEps ε` when `0 < ε < 1 / 3`. -/
theorem gapPowOfEps_spec {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 3) :
    4 ≤ gapPowOfEps ε ∧ (1 : ℝ) / (gapPowOfEps ε : ℝ) ≤ ε ∧
      (1 : ℝ) / 3 - ε ≤ ((gapPowOfEps ε : ℝ) - 3) / (3 * (gapPowOfEps ε : ℝ)) := by
  have hK4 : 4 ≤ gapPowOfEps ε := le_max_left 4 _
  have hceil : (1 : ℝ) / ε ≤ (gapPowOfEps ε : ℝ) := by
    refine (Nat.le_ceil (1 / ε)).trans ?_
    exact_mod_cast le_max_right 4 (Nat.ceil (1 / ε))
  have hKpos : (0 : ℝ) < (gapPowOfEps ε : ℝ) := by exact_mod_cast (by omega : 0 < gapPowOfEps ε)
  have hinv : (1 : ℝ) / (gapPowOfEps ε : ℝ) ≤ ε := by
    rw [div_le_iff₀ hε0] at hceil
    rw [div_le_iff₀ hKpos]
    linarith [hceil]
  refine ⟨hK4, hinv, ?_⟩
  have hdiff : ((gapPowOfEps ε : ℝ) - 3) / (3 * (gapPowOfEps ε : ℝ)) =
      (1 : ℝ) / 3 - 1 / (gapPowOfEps ε : ℝ) := by
    field_simp
  rw [hdiff]
  linarith [hinv]

/-- Pure natural-number inequality underlying Proposition 44:
if `1 ≤ A`, `s ≤ A * M ^ 3`, `s0 ≤ A * M ^ 2`, `A ^ K ≤ M`, and `4 ≤ K`, then
`s ^ (K - 3) * s0 ^ (3 * K) ≤ M ^ (9 * K)`. -/
theorem gap_nat_pow_bound {A s s0 M K : ℕ} (hA : 1 ≤ A) (hM : 1 ≤ M) (hK : 4 ≤ K)
    (hs : s ≤ A * M ^ 3) (hs0 : s0 ≤ A * M ^ 2) (hAK : A ^ K ≤ M) :
    s ^ (K - 3) * s0 ^ (3 * K) ≤ M ^ (9 * K) := by
  have hexp1 : 3 * (K - 3) + 2 * (3 * K) = 9 * K - 9 := by omega
  have hexp2 : K - 3 + 3 * K ≤ 4 * K := by omega
  have hexp3 : 4 + (9 * K - 9) ≤ 9 * K := by omega
  calc s ^ (K - 3) * s0 ^ (3 * K)
      ≤ (A * M ^ 3) ^ (K - 3) * (A * M ^ 2) ^ (3 * K) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_left hs0 _)
    _ = A ^ (K - 3 + 3 * K) * M ^ (3 * (K - 3) + 2 * (3 * K)) := by
        simp only [mul_pow, pow_add, ← pow_mul]
        ring
    _ ≤ A ^ (4 * K) * M ^ (9 * K - 9) := by
        rw [hexp1]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA hexp2)
    _ = (A ^ K) ^ 4 * M ^ (9 * K - 9) := by
        rw [← pow_mul, mul_comm K 4]
    _ ≤ M ^ 4 * M ^ (9 * K - 9) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAK 4)
    _ = M ^ (4 + (9 * K - 9)) := (pow_add M 4 (9 * K - 9)).symm
    _ ≤ M ^ (9 * K) := Nat.pow_le_pow_right hM hexp3

/-- Real-power amplification inequality:
`(s : ℝ) ^ (1 / 3 - ε) * (s0 : ℝ) ≤ (M : ℝ) ^ 3` from the natural-number bound
`s ^ (K - 3) * s0 ^ (3 * K) ≤ M ^ (9 * K)`. -/
theorem gap_rpow_ineq {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1 / 3)
    {s s0 M K : ℕ} (hs2 : 2 ≤ s) (hM : 1 ≤ M) (hK4 : 4 ≤ K)
    (hKle : (1 : ℝ) / (K : ℝ) ≤ ε)
    (hnat : s ^ (K - 3) * s0 ^ (3 * K) ≤ M ^ (9 * K)) :
    (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s0 : ℝ) ≤ (M : ℝ) ^ 3 := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hdiff : (1 : ℝ) / 3 - ε ≤ ((K : ℝ) - 3) / (3 * (K : ℝ)) := by
    have heq : ((K : ℝ) - 3) / (3 * (K : ℝ)) = 1 / 3 - 1 / (K : ℝ) := by
      field_simp
    rw [heq]
    linarith
  have hrpow_le : (s : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (s : ℝ) ^ (((K : ℝ) - 3) / (3 * (K : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hs1 hdiff
  have hmul_le : (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s0 : ℝ) ≤
      (s : ℝ) ^ (((K : ℝ) - 3) / (3 * (K : ℝ))) * (s0 : ℝ) :=
    mul_le_mul_of_nonneg_right hrpow_le (Nat.cast_nonneg s0)
  have hpow_bound : ((s : ℝ) ^ (((K : ℝ) - 3) / (3 * (K : ℝ))) * (s0 : ℝ)) ^ (3 * K) ≤
      ((M : ℝ) ^ 3) ^ (3 * K) := by
    rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (((K : ℝ) - 3) / (3 * (K : ℝ)))) (3 * K),
      ← Real.rpow_mul hs_nonneg]
    have hexp : (((K : ℝ) - 3) / (3 * (K : ℝ))) * ((3 * K : ℕ) : ℝ) = ((K - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 3 ≤ K), Nat.cast_ofNat]
      field_simp
    rw [hexp, Real.rpow_natCast, ← pow_mul, mul_comm 3 (3 * K),
      show (3 * K) * 3 = 9 * K by ring]
    exact_mod_cast hnat
  have h3K_ne : 3 * K ≠ 0 := by omega
  have htarget := le_of_pow_le_pow_left₀ h3K_ne (by positivity) hpow_bound
  exact hmul_le.trans htarget

/-- Strict inequality `s0 < s ^ (1 / 3 - ε) * s0` when `2 ≤ s`, `1 ≤ s0`, and `ε < 1 / 3`. -/
theorem lt_rpow_mul_self {ε : ℝ} (hε1 : ε < 1 / 3) {s s0 : ℕ} (hs2 : 2 ≤ s) (hs0 : 1 ≤ s0) :
    (s0 : ℝ) < ((s : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (s0 : ℝ) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hexp : (0 : ℝ) < (1 : ℝ) / 3 - ε := by linarith
  have hrpow1 : (1 : ℝ) < (s : ℝ) ^ ((1 : ℝ) / 3 - ε) := Real.one_lt_rpow hs1 hexp
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := by exact_mod_cast (by omega : 0 < s0)
  simpa using mul_lt_mul_of_pos_right hrpow1 hs0_pos

end GapHelpers

/-! ### Part 1: Any Field with Translations (`GapETsparse`) -/

section GapPart1

/-- Base polynomial factor `A = 8 * max 2 p * n * m` for `GapETsparse`. -/
@[expose] def gapBaseA (p : ℕ) (ψ : Normalized3CNF) : ℕ :=
  8 * max 2 p * ψ.numVars * ψ.clauses.length

/-- Parameter choice for Theorem 8 Part 1 (`GapETsparse F ε`):
`d₄ = nextPowSubOne p (max m (A ^ K))`, `d₃ = nextPowSubOne p (m (d₄ + 1)^2 + 1)`,
`d₂ = nextPowSubOne p (max (2 d₃) ((d₄ + 1)^3))`, `d₁ = d₂ + 1`, and
`dTop = nextPowSubOne p ((3n + m + 1) d₁ + 3 d₄ + ((d₄ + 1)^3 + 1))`. -/
@[expose] def gapParamsPart1 (p K : ℕ) (ψ : Normalized3CNF) : ETSparseParams :=
  let A := gapBaseA p ψ
  let d4 := nextPowSubOne p (max ψ.clauses.length (A ^ K))
  let d3 := nextPowSubOne p (ψ.clauses.length * (d4 + 1) ^ 2 + 1)
  let d2 := nextPowSubOne p (max (2 * d3) ((d4 + 1) ^ 3))
  let d1 := d2 + 1
  let dTop := nextPowSubOne p ((3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 +
    ((d4 + 1) ^ 3 + 1))
  ⟨d1, d2, d3, d4, dTop⟩

/-- `gapParamsPart1 (ringChar F) K ψ` satisfies `ValidETSparseParams F ψ _ ((d₄ + 1) ^ 3)`. -/
theorem gapParamsPart1_valid (F : Type*) [Field F] {K : ℕ} {ψ : Normalized3CNF}
    (hm : 1 ≤ ψ.clauses.length) :
    let par := gapParamsPart1 (ringChar F) K ψ
    ValidETSparseParams F ψ par ((par.d4 + 1) ^ 3) := by
  dsimp only [gapParamsPart1]
  set A := gapBaseA (ringChar F) ψ
  set d4 := nextPowSubOne (ringChar F) (max ψ.clauses.length (A ^ K))
  set d3 := nextPowSubOne (ringChar F) (ψ.clauses.length * (d4 + 1) ^ 2 + 1)
  set d2 := nextPowSubOne (ringChar F) (max (2 * d3) ((d4 + 1) ^ 3))
  set d1 := d2 + 1
  set dTop := nextPowSubOne (ringChar F)
    ((3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 + ((d4 + 1) ^ 3 + 1))
  have h4 := nextPowSubOne_spec F (max ψ.clauses.length (A ^ K))
  have h3 := nextPowSubOne_spec F (ψ.clauses.length * (d4 + 1) ^ 2 + 1)
  have h2 := nextPowSubOne_spec F (max (2 * d3) ((d4 + 1) ^ 3))
  have htop := nextPowSubOne_spec F
    ((3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 + ((d4 + 1) ^ 3 + 1))
  have hm_d4 : ψ.clauses.length ≤ d4 := (le_max_left _ _).trans h4.1
  have hd4_pos : 1 ≤ d4 := hm.trans hm_d4
  have h23 : 2 * d3 ≤ d2 := (le_max_left _ _).trans h2.1
  have hcube2 : (d4 + 1) ^ 3 ≤ d2 := (le_max_right _ _).trans h2.1
  have h3ge : ψ.clauses.length * (d4 + 1) ^ 2 + 1 ≤ d3 := h3.1
  have hd3_pos : 1 ≤ d3 := by omega
  have h31 : d3 + 1 ≤ d1 := by omega
  have h34_cube : 3 * d4 ≤ (d4 + 1) ^ 3 := by
    rw [show (d4 + 1) ^ 3 = (d4 + 1) * (d4 + 1) * (d4 + 1) by ring]
    nlinarith
  have h34_1 : 3 * d4 + 1 ≤ d1 := by omega
  have hB1 : 1 ≤ (d4 + 1) ^ 3 := Nat.one_le_pow 3 (d4 + 1) (by omega)
  refine ⟨h4.2, h3.2, h2.2, htop.2, le_rfl, h31, h34_1, h23, h3ge, hm_d4, hB1, ?_⟩
  have hrest_eq : etRestMaxDeg ψ ⟨d1, d2, d3, d4, dTop⟩ =
      (3 * ψ.numVars + ψ.clauses.length + 1) * d1 + 3 * d4 := rfl
  rw [hrest_eq]
  have htop1 := htop.1
  dsimp only
  omega

/-- Sparsity upper bounds and `2 ≤ s` for `etSparsePolyAnyField` under `gapParamsPart1`. -/
theorem gapParamsPart1_sparsity_bounds (F : Type*) [Field F] {K : ℕ} {ψ : Normalized3CNF}
    (hwf : ψ.WellFormed 3) :
    let par := gapParamsPart1 (ringChar F) K ψ
    let f := etSparsePolyAnyField F ψ par
    let A := gapBaseA (ringChar F) ψ
    2 ≤ sparsity f ∧
      sparsity f ≤ A * (par.d4 + 1) ^ 3 ∧
      etTargetSparsity ψ par ≤ A * (par.d4 + 1) ^ 2 ∧
      1 ≤ etTargetSparsity ψ par ∧
      A ^ K ≤ par.d4 + 1 ∧
      1 ≤ A := by
  have hn : 3 ≤ ψ.numVars := hwf.2.1
  have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
  have hv := gapParamsPart1_valid F (K := K) hm
  let par := gapParamsPart1 (ringChar F) K ψ
  let M := par.d4 + 1
  change 2 ≤ sparsity (etSparsePolyAnyField F ψ par) ∧
    sparsity (etSparsePolyAnyField F ψ par) ≤ gapBaseA (ringChar F) ψ * M ^ 3 ∧
    etTargetSparsity ψ par ≤ gapBaseA (ringChar F) ψ * M ^ 2 ∧
    1 ≤ etTargetSparsity ψ par ∧
    gapBaseA (ringChar F) ψ ^ K ≤ M ∧
    1 ≤ gapBaseA (ringChar F) ψ
  have htop_ge1 : etRestMaxDeg ψ par + 1 ≤ par.dTop := by
    have h1 : etRestMaxDeg ψ par + (par.d4 + 1) ^ 3 ≤ par.dTop := hv.dTop_ge
    have hB1 : 1 ≤ (par.d4 + 1) ^ 3 := Nat.one_le_pow 3 (par.d4 + 1) (by omega)
    omega
  have hsp_bd := etSparsePolyAnyField_sparsity_bounds F hwf
    hv.d2_lt_d1 hv.d3_lt_d1 hv.three_d4_lt_d1 htop_ge1
  let P := max 2 (ringChar F)
  have hP2 : 2 ≤ P := le_max_left 2 (ringChar F)
  have hA1 : 1 ≤ gapBaseA (ringChar F) ψ := by
    dsimp only [gapBaseA]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hm
  have hm_d4 : ψ.clauses.length ≤ par.d4 := hv.d4_ge
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hAK : gapBaseA (ringChar F) ψ ^ K ≤ M := by
    have h4 := (nextPowSubOne_spec F (max ψ.clauses.length (gapBaseA (ringChar F) ψ ^ K))).1
    exact ((le_max_right _ _).trans h4).trans (Nat.le_succ _)
  have hd3_le : par.d3 ≤ P * (ψ.clauses.length * M ^ 2 + 3) :=
    nextPowSubOne_le (ringChar F) (ψ.clauses.length * M ^ 2 + 1)
  have h4M2 : 4 ≤ M ^ 2 := by
    have : 2 * 2 ≤ M * M := Nat.mul_le_mul hM2 hM2
    simpa [pow_two] using this
  have hmM2 : 4 ≤ ψ.clauses.length * M ^ 2 := by
    calc 4 = 1 * 4 := by omega
      _ ≤ ψ.clauses.length * M ^ 2 := Nat.mul_le_mul hm h4M2
  have hd3_le2 : par.d3 ≤ 2 * P * ψ.clauses.length * M ^ 2 := by
    calc par.d3 ≤ P * (ψ.clauses.length * M ^ 2 + 3) := hd3_le
      _ ≤ P * (2 * (ψ.clauses.length * M ^ 2)) := Nat.mul_le_mul_left P (by omega)
      _ = 2 * P * ψ.clauses.length * M ^ 2 := by ring
  have hPm : 3 ≤ P * ψ.clauses.length * M ^ 2 := by
    have : 2 * 1 * 4 ≤ P * ψ.clauses.length * M ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hP2 hm) h4M2
    omega
  have hd3_3 : par.d3 + 3 ≤ 3 * P * ψ.clauses.length * M ^ 2 := by
    calc par.d3 + 3 ≤ 2 * P * ψ.clauses.length * M ^ 2 + P * ψ.clauses.length * M ^ 2 :=
          Nat.add_le_add hd3_le2 hPm
      _ = 3 * P * ψ.clauses.length * M ^ 2 := by ring
  have hn_d3 : ψ.numVars * (par.d3 + 3) ≤ 3 * (P * ψ.numVars * ψ.clauses.length * M ^ 2) := by
    calc ψ.numVars * (par.d3 + 3)
        ≤ ψ.numVars * (3 * P * ψ.clauses.length * M ^ 2) := Nat.mul_le_mul_left ψ.numVars hd3_3
      _ = 3 * (P * ψ.numVars * ψ.clauses.length * M ^ 2) := by ring
  have hM2_pos : 1 ≤ M ^ 2 := by omega
  have h1M2 : 1 ≤ P * ψ.numVars * ψ.clauses.length * M ^ 2 := by
    have : 2 * 3 * 1 * 1 ≤ P * ψ.numVars * ψ.clauses.length * M ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP2 hn) hm) hM2_pos
    omega
  have hmM2_A : ψ.clauses.length * M ^ 2 ≤ P * ψ.numVars * ψ.clauses.length * M ^ 2 := by
    calc ψ.clauses.length * M ^ 2 = 1 * 1 * (ψ.clauses.length * M ^ 2) := by ring
      _ ≤ P * ψ.numVars * (ψ.clauses.length * M ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = P * ψ.numVars * ψ.clauses.length * M ^ 2 := by ring
  have hs0_le : etTargetSparsity ψ par ≤ gapBaseA (ringChar F) ψ * M ^ 2 := by
    dsimp only [gapBaseA]; rw [etTargetSparsity_spec]
    change 1 + ψ.numVars * (par.d3 + 3) + ψ.clauses.length * M ^ 2 ≤
      8 * P * ψ.numVars * ψ.clauses.length * M ^ 2
    calc 1 + ψ.numVars * (par.d3 + 3) + ψ.clauses.length * M ^ 2
        ≤ P * ψ.numVars * ψ.clauses.length * M ^ 2 +
            3 * (P * ψ.numVars * ψ.clauses.length * M ^ 2) +
            P * ψ.numVars * ψ.clauses.length * M ^ 2 :=
          Nat.add_le_add (Nat.add_le_add h1M2 hn_d3) hmM2_A
      _ = 5 * (P * ψ.numVars * ψ.clauses.length * M ^ 2) := by ring
      _ ≤ 8 * (P * ψ.numVars * ψ.clauses.length * M ^ 2) := by omega
      _ = 8 * P * ψ.numVars * ψ.clauses.length * M ^ 2 := by ring
  have hM2_M3 : M ^ 2 ≤ M ^ 3 := by
    have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left _ (by omega)
    simpa [pow_succ] using this
  have hs_le : sparsity (etSparsePolyAnyField F ψ par) ≤ gapBaseA (ringChar F) ψ * M ^ 3 := by
    have h1 : sparsity (etSparsePolyAnyField F ψ par) ≤
        1 + ψ.numVars * (par.d3 + 3) + ψ.clauses.length * M ^ 3 := hsp_bd.2
    have h1_le : 1 ≤ P * ψ.numVars * ψ.clauses.length * M ^ 3 := by
      have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
      have : 2 * 3 * 1 * 1 ≤ P * ψ.numVars * ψ.clauses.length * M ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP2 hn) hm) this
      omega
    have h2 : ψ.numVars * (par.d3 + 3) ≤ 3 * (P * ψ.numVars * ψ.clauses.length * M ^ 3) := by
      calc ψ.numVars * (par.d3 + 3)
          ≤ 3 * (P * ψ.numVars * ψ.clauses.length * M ^ 2) := hn_d3
        _ ≤ 3 * (P * ψ.numVars * ψ.clauses.length * M ^ 3) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hM2_M3)
    have hm_le : ψ.clauses.length * M ^ 3 ≤ P * ψ.numVars * ψ.clauses.length * M ^ 3 := by
      calc ψ.clauses.length * M ^ 3 = 1 * 1 * (ψ.clauses.length * M ^ 3) := by ring
        _ ≤ P * ψ.numVars * (ψ.clauses.length * M ^ 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        _ = P * ψ.numVars * ψ.clauses.length * M ^ 3 := by ring
    dsimp only [gapBaseA]
    calc sparsity (etSparsePolyAnyField F ψ par)
        ≤ 1 + ψ.numVars * (par.d3 + 3) + ψ.clauses.length * M ^ 3 := h1
      _ ≤ P * ψ.numVars * ψ.clauses.length * M ^ 3 +
            3 * (P * ψ.numVars * ψ.clauses.length * M ^ 3) +
            P * ψ.numVars * ψ.clauses.length * M ^ 3 :=
          Nat.add_le_add (Nat.add_le_add h1_le h2) hm_le
      _ = 5 * (P * ψ.numVars * ψ.clauses.length * M ^ 3) := by ring
      _ ≤ 8 * (P * ψ.numVars * ψ.clauses.length * M ^ 3) := by omega
      _ = 8 * P * ψ.numVars * ψ.clauses.length * M ^ 3 := by ring
  refine ⟨hsp_bd.1, hs_le, hs0_le, ?_, hAK, hA1⟩
  rw [etTargetSparsity_spec]; omega

/-- For any `A, b` when `¬ ψ.Satisfiable`, `gapParamsPart1` enforces `(d₄ + 1) ^ 3 ≤ sparsity`. -/
theorem gapParamsPart1_unsat_lower (F : Type*) [Field F] {K : ℕ} {ψ : Normalized3CNF}
    (hwf : ψ.WellFormed 3) (hunsat : ¬ ψ.Satisfiable)
    (A : Matrix.GeneralLinearGroup (Fin (2 * ψ.numVars + 1)) F)
    (b : Fin (2 * ψ.numVars + 1) → F) :
    ((gapParamsPart1 (ringChar F) K ψ).d4 + 1) ^ 3 ≤
      sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ (gapParamsPart1 (ringChar F) K ψ)))
        := by
  set par := gapParamsPart1 (ringChar F) K ψ
  have hv : ValidETSparseParams F ψ par ((par.d4 + 1) ^ 3) :=
    gapParamsPart1_valid F (K := K) hwf.2.2.1
  have h2 := (nextPowSubOne_spec F (max (2 * par.d3) ((par.d4 + 1) ^ 3))).1
  have hcube_d2 : (par.d4 + 1) ^ 3 ≤ par.d2 := by
    change (par.d4 + 1) ^ 3 ≤ nextPowSubOne (ringChar F) (max (2 * par.d3) ((par.d4 + 1) ^ 3))
    exact (le_max_right _ _).trans h2
  have htri := etSparsePolyAnyField_reverse_trichotomy F hwf hv A b
  rcases htri with h1 | ⟨_, h2⟩ | ⟨_, s', hs', hs'_le⟩ | ⟨u, _, hu⟩
  · exact h1
  · omega
  · have hsq_d3 : (par.d4 + 1) ^ 2 ≤ par.d3 + 1 := by
      have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
      have h3 := hv.d3_ge
      have hmul : 1 * (par.d4 + 1) ^ 2 ≤ ψ.clauses.length * (par.d4 + 1) ^ 2 :=
        Nat.mul_le_mul_right _ hm
      omega
    have hpow2 : ((par.d4 + 1) ^ 3) ^ 2 ≤ s' ^ 2 := by
      calc ((par.d4 + 1) ^ 3) ^ 2 = ((par.d4 + 1) ^ 2) ^ 3 := by ring
        _ ≤ (par.d3 + 1) ^ 3 := Nat.pow_le_pow_left hsq_d3 3
        _ ≤ s' ^ 2 := hs'
    have hle : (par.d4 + 1) ^ 3 ≤ s' :=
      (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hpow2
    exact hle.trans hs'_le
  · have hnot_all : ¬ ∀ c ∈ ψ.clauses, c.eval u = true := by
      intro hall
      exact hunsat ⟨u, by rw [Normalized3CNF.eval_spec, List.all_eq_true]; exact hall⟩
    push Not at hnot_all
    obtain ⟨c, hc, hcf⟩ := hnot_all
    have hfb : c.eval u = false := Bool.eq_false_iff.mpr hcf
    obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
    have hk_range : k ∈ Finset.range ψ.clauses.length := Finset.mem_range.mpr hk
    have hfalse_k : (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).eval u = false := by
      rw [list_getD_eq_getElem _ _ _ hk, hkc]
      exact hfb
    have hge := hu k hk_range hfalse_k
    omega

/-- `gapParamsPart1 p K` is computable in polynomial time from `encNormalized3CNF` to
`encETSparseParams`. -/
@[fun_prop]
theorem computableInPolyTime_gapParamsPart1 (p K : ℕ) :
    ComputableInPolyTime (gapParamsPart1 p K) encNormalized3CNF encETSparseParams := by
  have hbase : ComputableInPolyTime (gapBaseA p) encNormalized3CNF encUnary := by
    unfold gapBaseA; fun_prop
  have hpowK : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ gapBaseA p ψ ^ K)
      encNormalized3CNF encUnary :=
    (ComputableInPolyTime.unary_pow K).comp hbase
  have hmax4 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ max ψ.clauses.length (gapBaseA p ψ ^ K))
      encNormalized3CNF encUnary :=
    ComputableInPolyTime.unary_max' (by fun_prop) hpowK
  have hd4 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (gapParamsPart1 p K ψ).d4)
      encNormalized3CNF encUnary := by
    have h := (computableInPolyTime_nextPowSubOne p).comp hmax4
    exact h.of_enc_eq fun _ ↦ rfl
  have hd3 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (gapParamsPart1 p K ψ).d3)
      encNormalized3CNF encUnary := by
    have h : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
        nextPowSubOne p (ψ.clauses.length * ((gapParamsPart1 p K ψ).d4 + 1) ^ 2 + 1))
        encNormalized3CNF encUnary := by fun_prop
    exact h.of_enc_eq fun _ ↦ rfl
  have hd2_arg : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      max (2 * (gapParamsPart1 p K ψ).d3) (((gapParamsPart1 p K ψ).d4 + 1) ^ 3))
      encNormalized3CNF encUnary :=
    ComputableInPolyTime.unary_max' (by fun_prop) (by fun_prop)
  have hd2 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (gapParamsPart1 p K ψ).d2)
      encNormalized3CNF encUnary :=
    ((computableInPolyTime_nextPowSubOne p).comp hd2_arg).of_enc_eq fun _ ↦ rfl
  have hd1 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (gapParamsPart1 p K ψ).d1)
      encNormalized3CNF encUnary := by
    have h : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ (gapParamsPart1 p K ψ).d2 + 1)
        encNormalized3CNF encUnary := by fun_prop
    exact h.of_enc_eq fun _ ↦ rfl
  have hdTop : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (gapParamsPart1 p K ψ).dTop)
      encNormalized3CNF encUnary := by
    have h : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
        nextPowSubOne p ((3 * ψ.numVars + ψ.clauses.length + 1) * (gapParamsPart1 p K ψ).d1 +
          3 * (gapParamsPart1 p K ψ).d4 + (((gapParamsPart1 p K ψ).d4 + 1) ^ 3 + 1)))
        encNormalized3CNF encUnary := by fun_prop
    exact h.of_enc_eq fun _ ↦ rfl
  have htup : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      ((gapParamsPart1 p K ψ).d1, (gapParamsPart1 p K ψ).d2, (gapParamsPart1 p K ψ).d3,
        (gapParamsPart1 p K ψ).d4, (gapParamsPart1 p K ψ).dTop))
      encNormalized3CNF
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) :=
    hd1.prod (hd2.prod (hd3.prod (hd4.prod hdTop)))
  exact (ComputableInPolyTime.of_eq (f := etParamsEquiv.symm)
    fun _ ↦ by simp [encETSparseParams_spec]).comp htup

/-- Gap-preserving reduction from `ThreeSAT` to `GapETsparse F ε` restricted to inputs of
sparsity at least `2`, for any field `F` and `0 < ε < 1 / 3`. -/
theorem gapETsparse_reducible_ThreeSAT_ge2 (F : Type*) [Field F] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.PolyTimeReducible encCNF encETsparse (PromiseProblem.ofSet ThreeSAT)
      ((GapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}) := by
  let K := gapPowOfEps ε
  have hKspec := gapPowOfEps_spec hε0 hε1
  have hreduce : PromiseProblem.PolyTimeReducible encCNF encETsparse
      (PromiseProblem.ofSet EUThreeSAT)
      ((GapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}) := by
    refine ⟨fun φ ↦
        let ψ := normalize3CNF 3 φ
        let par := gapParamsPart1 (ringChar F) K ψ
        (compileETSparseAnyField ψ par, etTargetSparsity ψ par), ?_, ?_, ?_⟩
    · have hnorm : ComputableInPolyTime (normalize3CNF 3) encCNF encNormalized3CNF := by
        fun_prop
      have hpoly : ComputableInPolyTime (fun φ ↦
          compileETSparseAnyField (normalize3CNF 3 φ)
            (gapParamsPart1 (ringChar F) K (normalize3CNF 3 φ)))
          encCNF encSparsePolyUnary :=
        computableInPolyTime_compileETSparseAnyField.comp
          (hnorm.prod ((computableInPolyTime_gapParamsPart1 (ringChar F) K).comp hnorm))
      have hs_unary : ComputableInPolyTime (fun φ ↦
          etTargetSparsity (normalize3CNF 3 φ)
            (gapParamsPart1 (ringChar F) K (normalize3CNF 3 φ)))
          encCNF encUnary := by
        simp_rw [etTargetSparsity_spec]; fun_prop
      exact hpoly.prod (computableInPolyTime_unaryToNat.comp hs_unary)
    · intro φ hφ
      have hwf : (normalize3CNF 3 φ).WellFormed 3 := normalize3CNF_wellFormed 3 φ
      have hsat : (normalize3CNF 3 φ).Satisfiable :=
        (normalize3CNF_satisfiable_iff 3 φ).mpr hφ
      obtain ⟨u, hu⟩ := hsat
      dsimp only [PromiseProblem.restrict]
      set ψ := normalize3CNF 3 φ
      set par := gapParamsPart1 (ringChar F) K ψ
      have hev : (compileETSparseAnyField ψ par).toMvPoly F = etSparsePolyAnyField F ψ par :=
        compileETSparseAnyField_toMvPoly F (by have := hwf.2.1; omega) par
      have hbd := gapParamsPart1_sparsity_bounds F (K := K) hwf
      have hforw := etSparsePolyAnyField_forward F (p := par) hwf hu
      have hle_soc : sparseOrbitComplexity ((compileETSparseAnyField ψ par).toMvPoly F) ≤
          etTargetSparsity ψ par := by
        rw [hev]
        exact (sparseOrbitComplexity_le_iff F _ _).mpr
          ⟨etForwardMatrix F ψ.numVars u, 0, hforw⟩
      refine ⟨?_, ?_⟩
      · rw [GapETsparse_yes_mem]
        exact_mod_cast hle_soc
      · change 2 ≤ sparsity ((compileETSparseAnyField ψ par).toMvPoly F)
        rw [hev]
        exact hbd.1
    · intro φ hφ
      have hwf : (normalize3CNF 3 φ).WellFormed 3 := normalize3CNF_wellFormed 3 φ
      have hunsat : ¬ (normalize3CNF 3 φ).Satisfiable := by
        intro hsat; exact hφ ((normalize3CNF_satisfiable_iff 3 φ).mp hsat)
      dsimp only [PromiseProblem.restrict]
      set ψ := normalize3CNF 3 φ
      set par := gapParamsPart1 (ringChar F) K ψ
      have hev : (compileETSparseAnyField ψ par).toMvPoly F = etSparsePolyAnyField F ψ par :=
        compileETSparseAnyField_toMvPoly F (by have := hwf.2.1; omega) par
      obtain ⟨hs2, hs_le, hs0_le, hs0_pos, hAK, hA1⟩ :=
        gapParamsPart1_sparsity_bounds F (K := K) hwf
      have hnat := gap_nat_pow_bound hA1 (by omega : 1 ≤ par.d4 + 1) hKspec.1 hs_le hs0_le hAK
      have hrpow := gap_rpow_ineq hε0 hε1 hs2 (by omega : 1 ≤ par.d4 + 1) hKspec.1
        hKspec.2.1 hnat
      have hstrict := lt_rpow_mul_self hε1 hs2 hs0_pos
      have hlow_soc : (par.d4 + 1) ^ 3 ≤
          sparseOrbitComplexity (etSparsePolyAnyField F ψ par) := by
        have hne : {k : ℕ | ∃ (A : Matrix.GeneralLinearGroup (Fin (2 * ψ.numVars + 1)) F)
            (b : Fin (2 * ψ.numVars + 1) → F),
            sparsity (affineSubst A.1 b (etSparsePolyAnyField F ψ par)) ≤ k}.Nonempty :=
          ⟨sparsity (etSparsePolyAnyField F ψ par), 1, 0,
            by rw [affineSubst_zero, Units.val_one, linearSubst_one]⟩
        obtain ⟨A, b, hAb⟩ := Nat.sInf_mem hne
        exact (gapParamsPart1_unsat_lower F hwf hunsat A b).trans hAb
      have hlow_real : ((par.d4 + 1 : ℕ) : ℝ) ^ 3 ≤
          (sparseOrbitComplexity ((compileETSparseAnyField ψ par).toMvPoly F) : ℝ) := by
        rw [hev]
        exact_mod_cast hlow_soc
      refine ⟨?_, ?_⟩
      · rw [GapETsparse_no_mem, hev]
        exact ⟨hs2, hstrict, hrpow.trans (by simpa [hev] using hlow_real)⟩
      · dsimp only [Set.mem_ofPred_eq]
        rw [hev]
        exact hs2
  exact (PromiseProblem.polyTimeReducible_ofSet_iff.mpr polyTimeReducible_ThreeSAT_EUThreeSAT).trans
    hreduce

/-- Theorem 8 (Part 1, restricted to `2 ≤ s`): for any field `F` and `0 < ε < 1 / 3`,
`(GapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}` is `NP`-hard. -/
theorem theorem8_part1_ge2 (F : Type*) [Field F] (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.NPHard encETsparse
      ((GapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}) :=
  (PromiseProblem.npHard_ofSet_iff.mpr ThreeSAT_npHard).trans
    (gapETsparse_reducible_ThreeSAT_ge2 F ε hε0 hε1)

/-- Theorem 8 (Part 1, reduction form): `ThreeSAT` reduces in polynomial time to
`GapETsparse F ε` for every field `F` and `0 < ε < 1 / 3`. -/
theorem gapETsparse_reducible_ThreeSAT (F : Type*) [Field F] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.PolyTimeReducible encCNF encETsparse (PromiseProblem.ofSet ThreeSAT)
      (GapETsparse F ε) :=
  (gapETsparse_reducible_ThreeSAT_ge2 F ε hε0 hε1).trans
    (PromiseProblem.PolyTimeReducible.of_subset
      (fun _ h ↦ h.1) (fun _ h ↦ h.1))

/-- Theorem 8 (Part 1): `GapETsparse F ε` is `NP`-hard over every field `F` for any constant
`0 < ε < 1 / 3`. -/
theorem theorem8_part1 (F : Type*) [Field F] (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.NPHard encETsparse (GapETsparse F ε) :=
  (theorem8_part1_ge2 F ε hε0 hε1).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)

end GapPart1

/-! ### Part 2: Homogeneous Polynomials in Characteristic `0` (`HomGapETsparse`) -/

section GapPart2

/-- Base factor `16 n m` for `HomGapETsparse`. -/
@[expose] def homGapBaseA (ψ : Normalized3CNF) : ℕ :=
  16 * ψ.numVars * ψ.clauses.length

/-- Parameter choice for Theorem 8 Part 2 (`HomGapETsparse F ε`). -/
@[expose] def homGapParams (K : ℕ) (ψ : Normalized3CNF) : HomETSparseParams :=
  let d4 := max ψ.clauses.length (homGapBaseA ψ ^ K)
  let d3 := ψ.clauses.length * (d4 + 1) ^ 2 + 1
  let d2 := max (2 * d3) ((d4 + 1) ^ 3)
  let d1 := d2 + 1
  ⟨d1, d2, d3, d4⟩

/-- `homGapParams K ψ` satisfies `ValidHomETSparseParams ψ` whenever `1 ≤ ψ.clauses.length`. -/
theorem homGapParams_valid {K : ℕ} {ψ : Normalized3CNF} (hm : 1 ≤ ψ.clauses.length) :
    ValidHomETSparseParams ψ (homGapParams K ψ) := by
  dsimp only [homGapParams]
  set d4 := max ψ.clauses.length (homGapBaseA ψ ^ K)
  set d3 := ψ.clauses.length * (d4 + 1) ^ 2 + 1
  set d2 := max (2 * d3) ((d4 + 1) ^ 3)
  set d1 := d2 + 1
  have hm_d4 : ψ.clauses.length ≤ d4 := le_max_left _ _
  have hd4_pos : 1 ≤ d4 := hm.trans hm_d4
  have h23 : 2 * d3 ≤ d2 := le_max_left _ _
  have hcube2 : (d4 + 1) ^ 3 ≤ d2 := le_max_right _ _
  have hd3_pos : 1 ≤ d3 := by dsimp only [d3]; omega
  have h31 : d3 + 1 ≤ d1 := by dsimp only [d1]; omega
  have h34_cube : 3 * d4 ≤ (d4 + 1) ^ 3 := by
    rw [show (d4 + 1) ^ 3 = (d4 + 1) * (d4 + 1) * (d4 + 1) by ring]
    nlinarith
  have h34_1 : 3 * d4 + 1 ≤ d1 := by dsimp only [d1]; omega
  exact ⟨le_rfl, h31, h34_1, h23, le_rfl, hm_d4⟩

/-- Sparsity upper bounds and `2 ≤ s` for `homEtSparsePoly` under `homGapParams`. -/
theorem homGapParams_sparsity_bounds (F : Type*) [Field F] {K : ℕ} {ψ : Normalized3CNF}
    (hwf : ψ.WellFormed 3) :
    let par := homGapParams K ψ
    let f := homEtSparsePoly F ψ par
    let A := homGapBaseA ψ
    2 ≤ sparsity f ∧
      sparsity f ≤ A * (par.d4 + 1) ^ 3 ∧
      homEtTargetSparsity ψ par ≤ A * (par.d4 + 1) ^ 2 ∧
      1 ≤ homEtTargetSparsity ψ par ∧
      A ^ K ≤ par.d4 + 1 ∧
      1 ≤ A := by
  have hn : 3 ≤ ψ.numVars := hwf.2.1
  have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
  have hv := homGapParams_valid (K := K) hm
  let par := homGapParams K ψ
  let M := par.d4 + 1
  change 2 ≤ sparsity (homEtSparsePoly F ψ par) ∧
    sparsity (homEtSparsePoly F ψ par) ≤ homGapBaseA ψ * M ^ 3 ∧
    homEtTargetSparsity ψ par ≤ homGapBaseA ψ * M ^ 2 ∧
    1 ≤ homEtTargetSparsity ψ par ∧
    homGapBaseA ψ ^ K ≤ M ∧
    1 ≤ homGapBaseA ψ
  have hsp_bd := homEtSparsePoly_sparsity_bounds F hwf hv
  have hA1 : 1 ≤ homGapBaseA ψ := by
    dsimp only [homGapBaseA]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hm
  have hAK : homGapBaseA ψ ^ K ≤ M := (le_max_right _ _).trans (Nat.le_succ _)
  have hm_d4 : ψ.clauses.length ≤ par.d4 := hv.d4_ge
  have hM2 : 2 ≤ M := by change 2 ≤ par.d4 + 1; omega
  have hd3_eq : par.d3 = ψ.clauses.length * M ^ 2 + 1 := rfl
  have h4M2 : 4 ≤ M ^ 2 := by
    have : 2 * 2 ≤ M * M := Nat.mul_le_mul hM2 hM2
    simpa [pow_two] using this
  have h8M3 : 8 ≤ M ^ 3 := by
    have : 4 * 2 ≤ M ^ 2 * M := Nat.mul_le_mul h4M2 hM2
    simpa [pow_succ] using this
  have hM2_M3 : M ^ 2 ≤ M ^ 3 := by
    have : M ^ 2 * 1 ≤ M ^ 2 * M := Nat.mul_le_mul_left _ (by omega)
    simpa [pow_succ] using this
  have hs0_le : homEtTargetSparsity ψ par ≤ homGapBaseA ψ * M ^ 2 := by
    dsimp only [homGapBaseA]; rw [homEtTargetSparsity_spec]
    rw [hd3_eq]
    have h4_le : 4 * ψ.numVars ≤ ψ.numVars * (ψ.clauses.length * M ^ 2) := by
      calc 4 * ψ.numVars = ψ.numVars * (1 * 4) := by ring
        _ ≤ ψ.numVars * (ψ.clauses.length * M ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hm h4M2)
    have h1_le : 1 ≤ ψ.numVars * (ψ.clauses.length * M ^ 2) := by
      have : 1 * (1 * 4) ≤ ψ.numVars * (ψ.clauses.length * M ^ 2) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hm h4M2)
      omega
    have hm_le : ψ.clauses.length * M ^ 2 ≤ ψ.numVars * (ψ.clauses.length * M ^ 2) := by
      calc ψ.clauses.length * M ^ 2 = 1 * (ψ.clauses.length * M ^ 2) := (one_mul _).symm
        _ ≤ ψ.numVars * (ψ.clauses.length * M ^ 2) := Nat.mul_le_mul_right _ (by omega)
    calc 1 + ψ.numVars * (ψ.clauses.length * M ^ 2 + 1 + 3) + ψ.clauses.length * M ^ 2
        = 1 + ψ.numVars * (ψ.clauses.length * M ^ 2) + 4 * ψ.numVars +
            ψ.clauses.length * M ^ 2 := by ring
      _ ≤ ψ.numVars * (ψ.clauses.length * M ^ 2) + ψ.numVars * (ψ.clauses.length * M ^ 2) +
            ψ.numVars * (ψ.clauses.length * M ^ 2) + ψ.numVars * (ψ.clauses.length * M ^ 2) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1_le le_rfl) h4_le) hm_le
      _ = 4 * (ψ.numVars * (ψ.clauses.length * M ^ 2)) := by ring
      _ ≤ 16 * (ψ.numVars * (ψ.clauses.length * M ^ 2)) := by omega
      _ = 16 * ψ.numVars * ψ.clauses.length * M ^ 2 := by ring
  have hs_le : sparsity (homEtSparsePoly F ψ par) ≤ homGapBaseA ψ * M ^ 3 := by
    have h1 : sparsity (homEtSparsePoly F ψ par) ≤
        1 + ψ.numVars * (par.d3 + 3) + ψ.clauses.length * M ^ 3 := hsp_bd.2.2
    rw [hd3_eq] at h1
    dsimp only [homGapBaseA]
    have hM2_le : ψ.clauses.length * M ^ 2 ≤ ψ.clauses.length * M ^ 3 :=
      Nat.mul_le_mul_left _ hM2_M3
    have hn_le : ψ.numVars * (ψ.clauses.length * M ^ 2) ≤
        ψ.numVars * (ψ.clauses.length * M ^ 3) := Nat.mul_le_mul_left _ hM2_le
    have h4n_le : 4 * ψ.numVars ≤ ψ.numVars * (ψ.clauses.length * M ^ 3) := by
      calc 4 * ψ.numVars = ψ.numVars * (1 * 4) := by ring
        _ ≤ ψ.numVars * (ψ.clauses.length * M ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (by omega))
    have h1_le : 1 ≤ ψ.numVars * (ψ.clauses.length * M ^ 3) := by
      have : 1 * (1 * 4) ≤ ψ.numVars * (ψ.clauses.length * M ^ 3) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hm (by omega))
      omega
    have hm_le : ψ.clauses.length * M ^ 3 ≤ ψ.numVars * (ψ.clauses.length * M ^ 3) := by
      calc ψ.clauses.length * M ^ 3 = 1 * (ψ.clauses.length * M ^ 3) := (one_mul _).symm
        _ ≤ ψ.numVars * (ψ.clauses.length * M ^ 3) := Nat.mul_le_mul_right _ (by omega)
    calc sparsity (homEtSparsePoly F ψ par)
        ≤ 1 + ψ.numVars * (ψ.clauses.length * M ^ 2 + 1 + 3) + ψ.clauses.length * M ^ 3 := h1
      _ = 1 + ψ.numVars * (ψ.clauses.length * M ^ 2) + 4 * ψ.numVars +
            ψ.clauses.length * M ^ 3 := by ring
      _ ≤ ψ.numVars * (ψ.clauses.length * M ^ 3) + ψ.numVars * (ψ.clauses.length * M ^ 3) +
            ψ.numVars * (ψ.clauses.length * M ^ 3) + ψ.numVars * (ψ.clauses.length * M ^ 3) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1_le hn_le) h4n_le) hm_le
      _ = 4 * (ψ.numVars * (ψ.clauses.length * M ^ 3)) := by ring
      _ ≤ 16 * (ψ.numVars * (ψ.clauses.length * M ^ 3)) := by omega
      _ = 16 * ψ.numVars * ψ.clauses.length * M ^ 3 := by ring
  refine ⟨hsp_bd.2.1, hs_le, hs0_le, ?_, hAK, hA1⟩
  rw [homEtTargetSparsity_spec]; omega

/-- For any `A, b` when `¬ ψ.Satisfiable`, `homGapParams` enforces `(d₄ + 1) ^ 3 ≤ sparsity`. -/
theorem homGapParams_unsat_lower (F : Type*) [Field F] [CharZero F] {K : ℕ} {ψ : Normalized3CNF}
    (hwf : ψ.WellFormed 3) (hunsat : ¬ ψ.Satisfiable)
    (A : Matrix.GeneralLinearGroup (Fin (2 * ψ.numVars + 2)) F)
    (b : Fin (2 * ψ.numVars + 2) → F) :
    ((homGapParams K ψ).d4 + 1) ^ 3 ≤
      sparsity (affineSubst A.1 b (homEtSparsePoly F ψ (homGapParams K ψ))) := by
  let par := homGapParams K ψ
  change (par.d4 + 1) ^ 3 ≤ sparsity (affineSubst A.1 b (homEtSparsePoly F ψ par))
  have hv : ValidHomETSparseParams ψ par := homGapParams_valid (K := K) hwf.2.2.1
  have hcube_d2 : (par.d4 + 1) ^ 3 ≤ par.d2 := le_max_right _ _
  have hd1_eq : par.d1 = par.d2 + 1 := rfl
  have htri := homEtSparsePoly_reverse_trichotomy F hwf hv A b
  rcases htri with h1 | ⟨_, h2⟩ | ⟨_, s', hs', hs'_le⟩ | ⟨u, _, hu⟩
  · omega
  · omega
  · have hsq_d3 : (par.d4 + 1) ^ 2 ≤ par.d3 + 1 := by
      have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
      have h3 := hv.d3_ge
      have hmul : 1 * (par.d4 + 1) ^ 2 ≤ ψ.clauses.length * (par.d4 + 1) ^ 2 :=
        Nat.mul_le_mul_right _ hm
      omega
    have hpow2 : ((par.d4 + 1) ^ 3) ^ 2 ≤ s' ^ 2 := by
      calc ((par.d4 + 1) ^ 3) ^ 2 = ((par.d4 + 1) ^ 2) ^ 3 := by ring
        _ ≤ (par.d3 + 1) ^ 3 := Nat.pow_le_pow_left hsq_d3 3
        _ ≤ s' ^ 2 := hs'
    have hle : (par.d4 + 1) ^ 3 ≤ s' :=
      (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hpow2
    exact hle.trans hs'_le
  · have hnot_all : ¬ ∀ c ∈ ψ.clauses, c.eval u = true := by
      intro hall
      exact hunsat ⟨u, by rw [Normalized3CNF.eval_spec, List.all_eq_true]; exact hall⟩
    push Not at hnot_all
    obtain ⟨c, hc, hcf⟩ := hnot_all
    have hfb : c.eval u = false := Bool.eq_false_iff.mpr hcf
    obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
    have hk_range : k ∈ Finset.range ψ.clauses.length := Finset.mem_range.mpr hk
    have hfalse_k : (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩).eval u = false := by
      rw [list_getD_eq_getElem _ _ _ hk, hkc]
      exact hfb
    have hge := hu k hk_range hfalse_k
    omega

/-- `homGapParams K` is computable in polynomial time from `encNormalized3CNF` to
`encHomETSparseParams`. -/
@[fun_prop]
theorem computableInPolyTime_homGapParams (K : ℕ) :
    ComputableInPolyTime (homGapParams K) encNormalized3CNF encHomETSparseParams := by
  have hbase : ComputableInPolyTime homGapBaseA encNormalized3CNF encUnary := by
    unfold homGapBaseA; fun_prop
  have hpowK : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ homGapBaseA ψ ^ K)
      encNormalized3CNF encUnary :=
    (ComputableInPolyTime.unary_pow K).comp hbase
  have hd4_val : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ max ψ.clauses.length (homGapBaseA ψ ^ K))
      encNormalized3CNF encUnary :=
    ComputableInPolyTime.unary_max' (by fun_prop) hpowK
  have hd4 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (homGapParams K ψ).d4)
      encNormalized3CNF encUnary :=
    hd4_val.of_enc_eq fun _ ↦ rfl
  have hd3 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (homGapParams K ψ).d3)
      encNormalized3CNF encUnary := by
    have h : ComputableInPolyTime
        (fun ψ : Normalized3CNF ↦ ψ.clauses.length * ((homGapParams K ψ).d4 + 1) ^ 2 + 1)
        encNormalized3CNF encUnary := by fun_prop
    exact h.of_enc_eq fun _ ↦ rfl
  have hd2 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (homGapParams K ψ).d2)
      encNormalized3CNF encUnary := by
    have h := ComputableInPolyTime.unary_max'
      (by fun_prop : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ 2 * (homGapParams K ψ).d3)
        encNormalized3CNF encUnary)
      (by fun_prop : ComputableInPolyTime
        (fun ψ : Normalized3CNF ↦ ((homGapParams K ψ).d4 + 1) ^ 3)
        encNormalized3CNF encUnary)
    exact h.of_enc_eq fun _ ↦ rfl
  have hd1 : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (homGapParams K ψ).d1)
      encNormalized3CNF encUnary := by
    have h : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ (homGapParams K ψ).d2 + 1)
        encNormalized3CNF encUnary := by fun_prop
    exact h.of_enc_eq fun _ ↦ rfl
  have htup : ComputableInPolyTime (fun ψ : Normalized3CNF ↦
      ((homGapParams K ψ).d1, (homGapParams K ψ).d2, (homGapParams K ψ).d3,
        (homGapParams K ψ).d4))
      encNormalized3CNF (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
    hd1.prod (hd2.prod (hd3.prod hd4))
  exact (ComputableInPolyTime.of_eq (f := homEtParamsEquiv.symm)
    fun _ ↦ by simp [encHomETSparseParams_spec]).comp htup

/-- Gap-preserving reduction from `ThreeSAT` to `HomGapETsparse F ε` restricted to inputs of
sparsity at least `2`, for any characteristic-`0` field `F` and `0 < ε < 1 / 3`. -/
theorem homGapETsparse_reducible_ThreeSAT_ge2 (F : Type*) [Field F] [CharZero F] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.PolyTimeReducible encCNF encETsparse (PromiseProblem.ofSet ThreeSAT)
      ((HomGapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}) := by
  let K := gapPowOfEps ε
  have hKspec := gapPowOfEps_spec hε0 hε1
  have hreduce : PromiseProblem.PolyTimeReducible encCNF encETsparse
      (PromiseProblem.ofSet EUThreeSAT)
      ((HomGapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}) := by
    refine ⟨fun φ ↦
        let ψ := normalize3CNF 3 φ
        let par := homGapParams K ψ
        (compileHomETSparse ψ par, homEtTargetSparsity ψ par), ?_, ?_, ?_⟩
    · have hnorm : ComputableInPolyTime (normalize3CNF 3) encCNF encNormalized3CNF := by
        fun_prop
      have hpoly : ComputableInPolyTime (fun φ ↦
          compileHomETSparse (normalize3CNF 3 φ) (homGapParams K (normalize3CNF 3 φ)))
          encCNF encSparsePolyUnary :=
        computableInPolyTime_compileHomETSparse.comp
          (hnorm.prod ((computableInPolyTime_homGapParams K).comp hnorm))
      have hs_unary : ComputableInPolyTime (fun φ ↦
          homEtTargetSparsity (normalize3CNF 3 φ) (homGapParams K (normalize3CNF 3 φ)))
          encCNF encUnary := by
        simp_rw [homEtTargetSparsity_spec]; fun_prop
      exact hpoly.prod (computableInPolyTime_unaryToNat.comp hs_unary)
    · intro φ hφ
      have hwf : (normalize3CNF 3 φ).WellFormed 3 := normalize3CNF_wellFormed 3 φ
      have hsat : (normalize3CNF 3 φ).Satisfiable :=
        (normalize3CNF_satisfiable_iff 3 φ).mpr hφ
      obtain ⟨u, hu⟩ := hsat
      dsimp only [PromiseProblem.restrict]
      set ψ := normalize3CNF 3 φ
      set par := homGapParams K ψ
      have hv := homGapParams_valid (K := K) hwf.2.2.1
      have hev : (compileHomETSparse ψ par).toMvPoly F = homEtSparsePoly F ψ par :=
        compileHomETSparse_toMvPoly F (by have := hwf.2.1; omega) par
      have hbd := homGapParams_sparsity_bounds F (K := K) hwf
      have hforw := homEtSparsePoly_forward F (p := par) hwf hu
      have hle_soc : sparseOrbitComplexity ((compileHomETSparse ψ par).toMvPoly F) ≤
          homEtTargetSparsity ψ par := by
        rw [hev]
        exact (sparseOrbitComplexity_le_iff F _ _).mpr
          ⟨homForwardMatrix F ψ.numVars u, 0, hforw⟩
      have hhom : ∃ D, ((compileHomETSparse ψ par).toMvPoly F).IsHomogeneous D :=
        ⟨homTotalDeg ψ par, hev ▸ homEtSparsePoly_isHomogeneous F hwf hv⟩
      refine ⟨?_, ?_⟩
      · rw [HomGapETsparse_yes_mem, GapETsparse_yes_mem]
        exact ⟨hhom, by exact_mod_cast hle_soc⟩
      · change 2 ≤ sparsity ((compileHomETSparse ψ par).toMvPoly F)
        rw [hev]
        exact hbd.1
    · intro φ hφ
      have hwf : (normalize3CNF 3 φ).WellFormed 3 := normalize3CNF_wellFormed 3 φ
      have hunsat : ¬ (normalize3CNF 3 φ).Satisfiable := by
        intro hsat; exact hφ ((normalize3CNF_satisfiable_iff 3 φ).mp hsat)
      dsimp only [PromiseProblem.restrict]
      set ψ := normalize3CNF 3 φ
      set par := homGapParams K ψ
      have hv := homGapParams_valid (K := K) hwf.2.2.1
      have hev : (compileHomETSparse ψ par).toMvPoly F = homEtSparsePoly F ψ par :=
        compileHomETSparse_toMvPoly F (by have := hwf.2.1; omega) par
      obtain ⟨hs2, hs_le, hs0_le, hs0_pos, hAK, hA1⟩ :=
        homGapParams_sparsity_bounds F (K := K) hwf
      have hnat := gap_nat_pow_bound hA1 (by omega : 1 ≤ par.d4 + 1) hKspec.1 hs_le hs0_le hAK
      have hrpow := gap_rpow_ineq hε0 hε1 hs2 (by omega : 1 ≤ par.d4 + 1) hKspec.1
        hKspec.2.1 hnat
      have hstrict := lt_rpow_mul_self hε1 hs2 hs0_pos
      have hlow_soc : (par.d4 + 1) ^ 3 ≤
          sparseOrbitComplexity (homEtSparsePoly F ψ par) := by
        have hne : {k : ℕ | ∃ (A : Matrix.GeneralLinearGroup (Fin (2 * ψ.numVars + 2)) F)
            (b : Fin (2 * ψ.numVars + 2) → F),
            sparsity (affineSubst A.1 b (homEtSparsePoly F ψ par)) ≤ k}.Nonempty :=
          ⟨sparsity (homEtSparsePoly F ψ par), 1, 0,
            by rw [affineSubst_zero, Units.val_one, linearSubst_one]⟩
        obtain ⟨A, b, hAb⟩ := Nat.sInf_mem hne
        exact (homGapParams_unsat_lower F hwf hunsat A b).trans hAb
      have hlow_real : ((par.d4 + 1 : ℕ) : ℝ) ^ 3 ≤
          (sparseOrbitComplexity ((compileHomETSparse ψ par).toMvPoly F) : ℝ) := by
        rw [hev]
        exact_mod_cast hlow_soc
      have hhom : ∃ D, ((compileHomETSparse ψ par).toMvPoly F).IsHomogeneous D :=
        ⟨homTotalDeg ψ par, hev ▸ homEtSparsePoly_isHomogeneous F hwf hv⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change 2 ≤ sparsity ((compileHomETSparse ψ par).toMvPoly F) ∧
          (homEtTargetSparsity ψ par : ℝ) <
            ((sparsity ((compileHomETSparse ψ par).toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
              (homEtTargetSparsity ψ par : ℝ) ∧
          ((sparsity ((compileHomETSparse ψ par).toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
              (homEtTargetSparsity ψ par : ℝ) ≤
            (sparseOrbitComplexity ((compileHomETSparse ψ par).toMvPoly F) : ℝ)
        rw [hev]
        exact ⟨hs2, hstrict, hrpow.trans (by simpa [hev] using hlow_real)⟩
      · change ∃ D, ((compileHomETSparse ψ par).toMvPoly F).IsHomogeneous D
        exact hhom
      · change 2 ≤ sparsity ((compileHomETSparse ψ par).toMvPoly F)
        rw [hev]
        exact hs2
  exact (PromiseProblem.polyTimeReducible_ofSet_iff.mpr polyTimeReducible_ThreeSAT_EUThreeSAT).trans
    hreduce

/-- Theorem 8 (Part 2, restricted to `2 ≤ s`): for any characteristic-`0` field `F` and
`0 < ε < 1 / 3`, `(HomGapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}` is
`NP`-hard. -/
theorem theorem8_part2_ge2 (F : Type*) [Field F] [CharZero F] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.NPHard encETsparse
      ((HomGapETsparse F ε).restrict {x | 2 ≤ sparsity (x.1.toMvPoly F)}) :=
  (PromiseProblem.npHard_ofSet_iff.mpr ThreeSAT_npHard).trans
    (homGapETsparse_reducible_ThreeSAT_ge2 F ε hε0 hε1)

/-- Theorem 8 (Part 2, reduction form): `ThreeSAT` reduces in polynomial time to
`HomGapETsparse F ε` for every characteristic-`0` field `F` and `0 < ε < 1 / 3`. -/
theorem homGapETsparse_reducible_ThreeSAT (F : Type*) [Field F] [CharZero F] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.PolyTimeReducible encCNF encETsparse (PromiseProblem.ofSet ThreeSAT)
      (HomGapETsparse F ε) :=
  (homGapETsparse_reducible_ThreeSAT_ge2 F ε hε0 hε1).trans
    (PromiseProblem.PolyTimeReducible.of_subset
      (fun _ h ↦ h.1) (fun _ h ↦ h.1))

/-- Theorem 8 (Part 2): `HomGapETsparse F ε` is `NP`-hard over every characteristic-`0` field `F`
for any constant `0 < ε < 1 / 3`. -/
theorem theorem8_part2 (F : Type*) [Field F] [CharZero F] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    PromiseProblem.NPHard encETsparse (HomGapETsparse F ε) :=
  (theorem8_part2_ge2 F ε hε0 hε1).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)

end GapPart2

/-! ### Corollary 11: Hardness of `s^{1/3 - ε}`-Factor Approximation -/

section Corollary11

/-- Decision separator induced by an algorithm `alg : SparsePoly → ℕ` approximating the
sparse-orbit complexity within factor `s^{1/3 - ε}` on inputs with `2 ≤ s`. -/
@[expose] noncomputable def etGapApproxSet (F : Type*) [Field F] (ε : ℝ)
    (alg : SparsePoly → ℕ) : Set (SparsePoly × ℕ) :=
  {x | 2 ≤ sparsity (x.1.toMvPoly F) ∧
    (alg x.1 : ℝ) ≤ ((sparsity (x.1.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (x.2 : ℝ)}

/-- Homogeneous decision separator induced by `alg : SparsePoly → ℕ`. -/
@[expose] noncomputable def homEtGapApproxSet (F : Type*) [Field F] (ε : ℝ)
    (alg : SparsePoly → ℕ) : Set (SparsePoly × ℕ) :=
  {x | (∃ D, (x.1.toMvPoly F).IsHomogeneous D) ∧
    x ∈ etGapApproxSet F ε alg}

/-- Corollary 11 (Part 1): for any `0 < ε < 1 / 3` and any algorithm `alg` achieving an
`s^{1/3 - ε}`-factor approximation of the sparse-orbit complexity over `F`, deciding the
resulting threshold language `etGapApproxSet F ε alg` is `NP`-hard. -/
theorem corollary11_part1 (F : Type*) [Field F] (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {alg : SparsePoly → ℕ} (halg : ApproximatesSparseOrbitComplexity F ε alg) :
    NPHard encETsparse (etGapApproxSet F ε alg) := by
  refine (theorem8_part1_ge2 F (ε / 2) (by linarith) (by linarith)).npHard_of_subset ?_ ?_
  · rintro ⟨p, s₀⟩ ⟨hyes, hs2⟩
    refine ⟨hs2, ?_⟩
    have ha := (halg p hs2).2
    have hyes' : (sparseOrbitComplexity (p.toMvPoly F) : ℝ) ≤ (s₀ : ℝ) := hyes
    have hmul : ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
        (sparseOrbitComplexity (p.toMvPoly F) : ℝ) ≤
        ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (s₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hyes' (by positivity)
    exact ha.trans hmul
  · rw [Set.disjoint_left]
    rintro ⟨p, s₀⟩ ⟨hs2, hB⟩ ⟨⟨_, hs_lt, hs_le⟩, _⟩
    dsimp only at hs2
    have ha := (halg p hs2).1
    have hs1 : (1 : ℝ) < (sparsity (p.toMvPoly F) : ℝ) := by
      exact_mod_cast (by omega : 1 < sparsity (p.toMvPoly F))
    have hexp : (1 : ℝ) / 3 - ε < (1 : ℝ) / 3 - ε / 2 := by linarith
    have hrpow : (sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε) <
        (sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hs1 hexp
    have hs0_pos : (0 : ℝ) < (s₀ : ℝ) := by
      by_contra hle
      have hzero : (s₀ : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg s₀)
      rw [hzero, mul_zero] at hs_lt
      exact lt_irrefl (0 : ℝ) hs_lt
    have hlt_prod : ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (s₀ : ℝ) <
        ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε / 2)) * (s₀ : ℝ) :=
      mul_lt_mul_of_pos_right hrpow hs0_pos
    exact (lt_of_le_of_lt (hs_le.trans (ha.trans hB)) hlt_prod).false

/-- Corollary 11 (Part 2): homogeneous version of Corollary 11 over any characteristic-`0`
field `F`. -/
theorem corollary11_part2 (F : Type*) [Field F] [CharZero F] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {alg : SparsePoly → ℕ} (halg : ApproximatesHomSparseOrbitComplexity F ε alg) :
    NPHard encETsparse (homEtGapApproxSet F ε alg) := by
  refine (theorem8_part2_ge2 F (ε / 2) (by linarith) (by linarith)).npHard_of_subset ?_ ?_
  · rintro ⟨p, s₀⟩ ⟨⟨hyes, hhom⟩, hs2⟩
    refine ⟨hhom, hs2, ?_⟩
    have ha := (halg p hhom hs2).2
    have hyes' : (sparseOrbitComplexity (p.toMvPoly F) : ℝ) ≤ (s₀ : ℝ) := hyes
    have hmul : ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
        (sparseOrbitComplexity (p.toMvPoly F) : ℝ) ≤
        ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (s₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hyes' (by positivity)
    exact ha.trans hmul
  · rw [Set.disjoint_left]
    rintro ⟨p, s₀⟩ ⟨hhom, hs2, hB⟩ ⟨⟨⟨_, hs_lt, hs_le⟩, _⟩, _⟩
    dsimp only at hs2
    have ha := (halg p hhom hs2).1
    have hs1 : (1 : ℝ) < (sparsity (p.toMvPoly F) : ℝ) := by
      exact_mod_cast (by omega : 1 < sparsity (p.toMvPoly F))
    have hexp : (1 : ℝ) / 3 - ε < (1 : ℝ) / 3 - ε / 2 := by linarith
    have hrpow : (sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε) <
        (sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hs1 hexp
    have hs0_pos : (0 : ℝ) < (s₀ : ℝ) := by
      by_contra hle
      have hzero : (s₀ : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg s₀)
      rw [hzero, mul_zero] at hs_lt
      exact lt_irrefl (0 : ℝ) hs_lt
    have hlt_prod : ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε)) * (s₀ : ℝ) <
        ((sparsity (p.toMvPoly F) : ℝ) ^ ((1 : ℝ) / 3 - ε / 2)) * (s₀ : ℝ) :=
      mul_lt_mul_of_pos_right hrpow hs0_pos
    exact (lt_of_le_of_lt (hs_le.trans (ha.trans hB)) hlt_prod).false

end Corollary11

end Papers.lipics_icalp_2024_16
