module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower Bounds for Set-Blocked
   Clauses Proofs", lipics-stacs-2024-59, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2024_59.Basic
public import Papers.lipics_stacs_2024_59.Resolution
public import Papers.lipics_stacs_2024_59.ProofSystems
public import Papers.lipics_stacs_2024_59.ERNormalization
public import Papers.lipics_stacs_2024_59.BitPigeonhole
public import Papers.lipics_stacs_2024_59.UnaryPHP
public import Papers.lipics_stacs_2024_59.BitPigeonholeER
public import Papers.lipics_stacs_2024_59.RATSeparation
public import Papers.lipics_stacs_2024_59.GERSeparation

/-!
# Lower Bounds for Set-Blocked Clauses Proofs

Lean 4 formalization of Emre Yolcu, *"Lower Bounds for Set-Blocked Clauses Proofs"*
(LIPIcs STACS 2024, DOI `10.4230/LIPIcs.STACS.2024.59`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules

* `Papers.«lipics-stacs-2024-59».Basic`: clauses, CNF formulas, partial assignments, restrictions,
  projections (Definition 20), and satisfiability / redundancy.
* `Papers.«lipics-stacs-2024-59».ProofSystems`: resolution, unit propagation, `ER`, `BC`, `RAT`,
  `SBC`, `GER` and their `-` (no-new-variables) variants (Definitions 4, 6–14), restriction
  closure (Lemma 5), `SBC⁻` reordering (Lemma 15), and projection characterizations
  (Lemmas 21–22).
* `Papers.«lipics-stacs-2024-59».ERNormalization`: normalization of `ER` proofs (`pᵢ ≠ qᵢ` and
  variable-scope discipline) and variable-relabeling transfers for `ER` and `SBC⁻`.
* `Papers.«lipics-stacs-2024-59».BitPigeonhole`: the bit pigeonhole principle `BPHP k`,
  pigeon-width lower bounds for resolution (Lemma 16) and set-blocked clauses (Lemma 17), and the
  exponential `SBC⁻` lower bound `sizeSBCMinus (BPHP k) ≥ 2^(2^k / 64)` (Theorems 1 and 18).
* `Papers.«lipics-stacs-2024-59».UnaryPHP`: Cook's polynomial-size `ER` refutation of the unary
  pigeonhole principle `unaryPHP`.
* `Papers.«lipics-stacs-2024-59».BitPigeonholeER`: natural-number embedding `BPHPNat k` and its
  unconditional polynomial-size `ER` refutation `bphpNat_er_upper_bound`.
* `Papers.«lipics-stacs-2024-59».RATSeparation`: guarded-variable construction `𝒢(Γ)`,
  Lemmas 19 and 23, and the exponential separation of `RAT⁻` from `SBC⁻` (Theorems 2 and 24).
* `Papers.«lipics-stacs-2024-59».GERSeparation`: guarded-variable constructions `ℐ_m(Γ)` and
  `𝒦(Γ)`, Lemma 25, Claim 27, Lemma 26, and the exponential separation of `GER⁻` from `SBC⁻`
  (Theorems 3 and 28).
-/

namespace Papers.lipics_stacs_2024_59

/-! ### Joint non-vacuity checks on concrete intended-domain formulas -/

private example :
    IsFormula (BPHP 1) ∧ ¬ Satisfiable (BPHP 1) ∧
    ((2 ^ (2 ^ 1 / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (BPHP 1) :=
  ⟨isFormula_BPHP 1, not_satisfiable_BPHP 1, bphp_sbcMinus_lower_bound 1⟩

private example :
    IsFormula (sepFamilyRAT 64) ∧ ¬ Satisfiable (sepFamilyRAT 64) ∧
    sizeRATMinus (sepFamilyRAT 64) ≤ ((256 * (2 * 64 + 2) ^ 4 * (64 + 1) : ℕ) : ℕ∞) ∧
    ((2 ^ (64 / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (sepFamilyRAT 64) :=
  let h := theorem2_ratMinus_exp_sep_sbcMinus (n := 64) (by omega)
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

private example :
    IsFormula (sepFamilyGER 64) ∧ ¬ Satisfiable (sepFamilyGER 64) ∧
    sizeGERMinus (sepFamilyGER 64) ≤ ((256 * (2 * 64 + 2) ^ 4 * (64 + 1) : ℕ) : ℕ∞) ∧
    ((2 ^ (64 / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (sepFamilyGER 64) :=
  let h := theorem3_gerMinus_exp_sep_sbcMinus (n := 64) (by omega)
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Papers.lipics_stacs_2024_59
