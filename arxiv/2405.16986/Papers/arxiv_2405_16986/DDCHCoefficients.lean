module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Baysazan, Tolga Birkandan, Ismail
   Eyuphan Unver, "Analysis of scalar fields with series convolution", arXiv:2405.16986 (v1),
   https://arxiv.org/abs/2405.16986, DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16986.DCHSeries
public import Papers.arxiv_2405_16986.DDCHMatrix
public import Papers.arxiv_2405_16986.DDCHSeries
public import Papers.arxiv_2405_16986.RadialTransforms

import Mathlib.Tactic.FinCases

/-!
# Deformed Double-Confluent Heun Equation: Appendix A Printed and Repaired Coefficients

Formalization of the Appendix A printed system (`L472–581`), its exact `A₄` triple-Cauchy-product
repair, and source-erratum witnesses (`L326`, `L481–581`) of Baysazan, Birkandan, and Ünver
(`arXiv:2405.16986v1`) under standard Lean axioms:

1. **Literal Appendix A printed system (`L472–581`)**: `ddchPrintedMatrix13`,
   `ddchPrintedRhs13`, and `ddchPrintedCoeff` (`b₀..b₁₄`), together with
   `ddchPrintedMatrix13_mulVec_eq_rhs` verifying that the printed formulas solve the printed
   matrix equation identically.
2. **Repaired DDCH coefficients `b₀..b₁₄` (`L345`, `L549–581`)**: exact `A₄` discrepancy
   polynomials `ddchDeltaB` (`Δb_8`, `Δb_10..Δb_14`), matrix-residual transfer
   `ddchMatrix13_mulVec_printed_add_eq_rhs`, explicit coefficient identities `ddchCoeff_two`–
   `ddchCoeff_fourteen` and `_eq_printed` / `_eq_printed_add`, and the `c₂ = 0` reduction
   `ddchCoeff_zero_A4_A5_A6_eq_dchCoeff`.
3. **Source-erratum discrepancy witnesses**: `ddch_init_zero_one_discrepancy` for the
   `(b₀, b₁) = (0, 1)` initial-value typo (`L326`), and physical NGK counterexamples
   `ddchPrintedMatrix13_ne_true_witness`, `ddchPrintedRhs13_ne_true_witness`, and
   `ddchPrintedCoeffs_ne_true_witness` for the `A₄` `artanh^3` discrepancy.
-/

public section

namespace Papers.arxiv_2405_16986

open scoped BigOperators Matrix

/-! ### 1. Literal Printed Appendix A Matrix, RHS, and Coefficients -/

section PrintedAppendixA

variable {𝕜 : Type*} [Field 𝕜]

/-- Literal `13 × 13` matrix `M_DDCH` printed in Appendix A (`L472–486`), containing the
`artanh^3` coefficient entries `2/3, 28/45, 494/945` in place of `1, 14/15, 818/945`. -/
def ddchPrintedMatrix13 (β γ δ A₄ A₅ A₆ : 𝕜) : Matrix (Fin 13) (Fin 13) 𝕜 :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
    else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
    else if j.1 + 3 = i.1 then γ
    else if j.1 + 4 = i.1 then A₆ + β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
    else if j.1 + 5 = i.1 then A₅
    else if j.1 + 6 = i.1 then A₄ + (1 / 3 : 𝕜) * A₆ + ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
    else if j.1 + 7 = i.1 then (2 / 3 : 𝕜) * A₅
    else if j.1 + 8 = i.1 then (2 / 3 : 𝕜) * A₄ + (1 / 5 : 𝕜) * A₆
    else if j.1 + 9 = i.1 then (23 / 45 : 𝕜) * A₅
    else if j.1 + 10 = i.1 then (28 / 45 : 𝕜) * A₄ + (1 / 7 : 𝕜) * A₆
    else if j.1 + 11 = i.1 then (44 / 105 : 𝕜) * A₅
    else if j.1 + 12 = i.1 then (494 / 945 : 𝕜) * A₄ + (1 / 9 : 𝕜) * A₆
    else 0

/-- Definitional unfolding of `ddchPrintedMatrix13`. -/
theorem ddchPrintedMatrix13_def (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ =
      Matrix.of fun i j ↦
        if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
        else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
        else if j.1 + 3 = i.1 then γ
        else if j.1 + 4 = i.1 then A₆ + β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
        else if j.1 + 5 = i.1 then A₅
        else if j.1 + 6 = i.1 then A₄ + (1 / 3 : 𝕜) * A₆ + ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
        else if j.1 + 7 = i.1 then (2 / 3 : 𝕜) * A₅
        else if j.1 + 8 = i.1 then (2 / 3 : 𝕜) * A₄ + (1 / 5 : 𝕜) * A₆
        else if j.1 + 9 = i.1 then (23 / 45 : 𝕜) * A₅
        else if j.1 + 10 = i.1 then (28 / 45 : 𝕜) * A₄ + (1 / 7 : 𝕜) * A₆
        else if j.1 + 11 = i.1 then (44 / 105 : 𝕜) * A₅
        else if j.1 + 12 = i.1 then (494 / 945 : 𝕜) * A₄ + (1 / 9 : 𝕜) * A₆
        else 0 := by
  rfl

/-- Entrywise characterization of `ddchPrintedMatrix13`. -/
@[simp]
theorem ddchPrintedMatrix13_apply (β γ δ A₄ A₅ A₆ : 𝕜) (i j : Fin 13) :
    ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ i j =
      if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
      else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
      else if j.1 + 3 = i.1 then γ
      else if j.1 + 4 = i.1 then A₆ + β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
      else if j.1 + 5 = i.1 then A₅
      else if j.1 + 6 = i.1 then A₄ + (1 / 3 : 𝕜) * A₆ + ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
      else if j.1 + 7 = i.1 then (2 / 3 : 𝕜) * A₅
      else if j.1 + 8 = i.1 then (2 / 3 : 𝕜) * A₄ + (1 / 5 : 𝕜) * A₆
      else if j.1 + 9 = i.1 then (23 / 45 : 𝕜) * A₅
      else if j.1 + 10 = i.1 then (28 / 45 : 𝕜) * A₄ + (1 / 7 : 𝕜) * A₆
      else if j.1 + 11 = i.1 then (44 / 105 : 𝕜) * A₅
      else if j.1 + 12 = i.1 then (494 / 945 : 𝕜) * A₄ + (1 / 9 : 𝕜) * A₆
      else 0 := by
  rfl

/-- Literal right-hand side vector `v_DDCH` printed in Appendix A (`L506–520`). -/
def ddchPrintedRhs13 (β γ δ A₄ A₅ A₆ : 𝕜) : Fin 13 → 𝕜 :=
  ![-δ, -γ, -A₆ - β, -A₅, -A₄ - (1 / 3 : 𝕜) * A₆, -(2 / 3 : 𝕜) * A₅,
    -(2 / 3 : 𝕜) * A₄ - (1 / 5 : 𝕜) * A₆, -(23 / 45 : 𝕜) * A₅,
    -(28 / 45 : 𝕜) * A₄ - (1 / 7 : 𝕜) * A₆, -(44 / 105 : 𝕜) * A₅,
    -(494 / 945 : 𝕜) * A₄ - (1 / 9 : 𝕜) * A₆, -(563 / 1575 : 𝕜) * A₅,
    -(257 / 525 : 𝕜) * A₄ - (1 / 11 : 𝕜) * A₆]

/-- Definitional unfolding of `ddchPrintedRhs13`. -/
theorem ddchPrintedRhs13_def (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedRhs13 β γ δ A₄ A₅ A₆ =
      ![-δ, -γ, -A₆ - β, -A₅, -A₄ - (1 / 3 : 𝕜) * A₆, -(2 / 3 : 𝕜) * A₅,
        -(2 / 3 : 𝕜) * A₄ - (1 / 5 : 𝕜) * A₆, -(23 / 45 : 𝕜) * A₅,
        -(28 / 45 : 𝕜) * A₄ - (1 / 7 : 𝕜) * A₆, -(44 / 105 : 𝕜) * A₅,
        -(494 / 945 : 𝕜) * A₄ - (1 / 9 : 𝕜) * A₆, -(563 / 1575 : 𝕜) * A₅,
        -(257 / 525 : 𝕜) * A₄ - (1 / 11 : 𝕜) * A₆] := by
  rfl

/-- Literal series coefficients `b₀..b₁₄` printed in Appendix A (`L549–581`). -/
noncomputable def ddchPrintedCoeff (β γ δ A₄ A₅ A₆ : 𝕜) : ℕ → 𝕜
  | 0 => 1
  | 1 => 0
  | 2 => 1 / 2 * δ
  | 3 => 1 / 6 * γ
  | 4 => 1 / 24 * δ ^ 2 + 1 / 12 * A₆ + 1 / 12 * β + 5 / 12 * δ
  | 5 => 1 / 30 * (δ + 6) * γ + 1 / 20 * A₅
  | 6 =>
      1 / 720 * δ ^ 3 + 1 / 360 * (7 * A₆ + 7 * β + 136) * δ + 3 / 40 * δ ^ 2 + 1 / 180 * γ ^ 2 +
        1 / 30 * A₄ + 2 / 15 * A₆ + 11 / 90 * β
  | 7 =>
      11 / 840 * A₅ * δ + 1 / 1680 * (3 * δ ^ 2 + 10 * A₆ + 10 * β + 118 * δ + 360) * γ +
        25 / 252 * A₅
  | 8 =>
      1 / 40320 * δ ^ 4 + 1 / 10080 * (11 * A₆ + 11 * β + 1055) * δ ^ 2 + 13 / 3360 * δ ^ 3 +
          1 / 10080 * (7 * δ + 138) * γ ^ 2 + 1 / 672 * A₆ ^ 2 + 1 / 1680 * (5 * A₆ + 244) * β +
        1 / 672 * β ^ 2 + 1 / 5040 * (48 * A₄ + 243 * A₆ + 227 * β + 1788) * δ +
        13 / 3360 * A₅ * γ + 61 / 840 * A₄ + 71 / 420 * A₆
  | 9 =>
      23 / 30240 * A₅ * δ ^ 2 + 1 / 12960 * γ ^ 3 + 1 / 540 * A₅ * A₆ + 1 / 540 * A₅ * β +
        169 / 4536 * A₅ * δ + 1 / 45360 * (2 * δ ^ 3 + (37 * A₆ + 37 * β + 4888) * δ +
          249 * δ ^ 2 + 126 * A₄ + 770 * A₆ + 728 * β + 10080) * γ + 13 / 90 * A₅
  | 10 =>
      1 / 3628800 * δ ^ 5 + 1 / 181440 * (5 * A₆ + 5 * β + 1327) * δ ^ 3 + 17 / 181440 * δ ^ 4 +
          1 / 453600 * (258 * A₄ + 1703 * A₆ + 1617 * β + 59956) * δ ^ 2 +
          1 / 907200 * (25 * δ ^ 2 + 116 * A₆ + 116 * β + 2134 * δ + 21168) * γ ^ 2 +
        1 / 1800 * A₅ ^ 2 + 1 / 37800 * (49 * A₄ + 7440) * A₆ + 137 / 28350 * A₆ ^ 2 +
          1 / 37800 * (49 * A₄ + 349 * A₆ + 6072) * β + 499 / 113400 * β ^ 2 +
          1 / 907200 * (211 * A₆ ^ 2 + 2 * (211 * A₆ + 33232) * β + 211 * β ^ 2 + 25956 * A₄ +
          75000 * A₆ + 307872) * δ + 1 / 907200 * (507 * A₅ * δ + 11312 * A₅) * γ +
        1604 / 14175 * A₄
  | 11 =>
      13 / 665280 * A₅ * δ ^ 3 + 1 / 997920 * (7 * δ + 288) * γ ^ 3 + 577 / 199584 * A₅ * δ ^ 2 +
        19 / 221760 * A₅ * γ ^ 2 + 1 / 138600 * (105 * A₄ + 25756) * A₅ + 31 / 4620 * A₅ * A₆ +
        179 / 27720 * A₅ * β + 1 / 207900 * (65 * A₅ * A₆ + 65 * A₅ * β + 14661 * A₅) * δ +
          1 / 39916800 * (25 * δ ^ 4 + 20 * (67 * A₆ + 67 * β + 22171) * δ ^ 2 + 7140 * δ ^ 3 +
          2700 * A₆ ^ 2 + 360 * (15 * A₆ + 3224) * β + 2700 * β ^ 2 + 40 * (414 * A₄ +
            3061 * A₆ + 2923 * β + 144936) * δ + 375120 * A₄ + 1284192 * A₆ + 9072000) * γ
  | 12 =>
      1 / 479001600 * δ ^ 6 + 1 / 47900160 * (19 * A₆ + 19 * β + 10714) * δ ^ 4 +
        1 / 760320 * δ ^ 5 + 1 / 59875200 * (888 * A₄ + 7293 * A₆ + 6997 * β + 697491) * δ ^ 3 +
        1 / 1710720 * γ ^ 4 + 1 / 88704 * A₆ ^ 3 + 1 / 11975040 * (405 * A₆ + 101944) * β ^ 2 +
        1 / 88704 * β ^ 3 + 1 / 119750400 * (1201 * A₆ ^ 2 + 2 * (1201 * A₆ + 450637) * β +
          1201 * β ^ 2 + 268836 * A₄ + 989930 * A₆ + 18950032) * δ ^ 2 +
          1 / 119750400 * (65 * δ ^ 3 + 2 * (743 * A₆ + 743 * β + 305894) * δ + 14364 * δ ^ 2 +
          7560 * A₄ + 63140 * A₆ + 60620 * β + 4068000) * γ ^ 2 + 1 / 3960 * A₄ ^ 2 +
        37 / 16632 * A₅ ^ 2 + 1 / 997920 * (4903 * A₄ + 219096) * A₆ + 2161 / 213840 * A₆ ^ 2 +
          1 / 3991680 * (135 * A₆ ^ 2 + 18940 * A₄ + 74208 * A₆ + 685536) * β +
          1 / 59875200 * (6192 * A₅ ^ 2 + 96 * (143 * A₄ + 75510) * A₆ + 57597 * A₆ ^ 2 +
            2 * (6864 * A₄ + 55309 * A₆ + 3077752) * β + 53021 * β ^ 2 + 3389428 * A₄ +
        19654560) * δ + 1 / 119750400 * (2817 * A₅ * δ ^ 2 + 10590 * A₅ * A₆ + 10590 * A₅ * β +
          276022 * A₅ * δ + 3102160 * A₅) * γ + 14327 / 93555 * A₄
  | 13 =>
      1 / 172972800 * δ ^ 5 * γ + 59 / 207567360 * A₅ * δ ^ 4 + 1 / 1482624 * A₆ * δ ^ 3 * γ +
        1 / 1482624 * β * δ ^ 3 * γ + 41 / 12972960 * δ ^ 4 * γ +
        23 / 103783680 * δ ^ 2 * γ ^ 3 + 1 / 72072 * A₅ * A₆ * δ ^ 2 +
        1 / 72072 * A₅ * β * δ ^ 2 + 559 / 5987520 * A₅ * δ ^ 3 + 29 / 4054050 * A₆ ^ 2 * δ * γ +
        29 / 2027025 * A₆ * β * δ * γ + 29 / 4054050 * β ^ 2 * δ * γ +
        329 / 18532800 * A₄ * δ ^ 2 * γ + 61679 / 389188800 * A₆ * δ ^ 2 * γ +
        1237 / 8108100 * β * δ ^ 2 * γ + 487 / 1081080 * δ ^ 3 * γ +
        2227 / 259459200 * A₅ * δ * γ ^ 2 + 31 / 23587200 * A₆ * γ ^ 3 +
        31 / 23587200 * β * γ ^ 3 + 2833 / 86486400 * δ * γ ^ 3 + 101 / 4717440 * A₅ * A₆ ^ 2 +
        101 / 2358720 * A₅ * A₆ * β + 101 / 4717440 * A₅ * β ^ 2 + 3 / 20020 * A₄ * A₅ * δ +
        109553 / 77837760 * A₅ * A₆ * δ + 3019 / 2223936 * A₅ * β * δ +
        5351089 / 778377600 * A₅ * δ ^ 2 + 223 / 7862400 * A₅ ^ 2 * γ +
        379 / 5896800 * A₄ * A₆ * γ + 2699 / 8845200 * A₆ ^ 2 * γ + 379 / 5896800 * A₄ * β * γ +
        10417 / 17690400 * A₆ * β * γ + 239 / 842400 * β ^ 2 * γ +
        38323 / 21621600 * A₄ * δ * γ + 1405627 / 194594400 * A₆ * δ * γ +
        1329 / 200200 * β * δ * γ + 109783 / 5896800 * δ ^ 2 * γ +
        13613 / 35380800 * A₅ * γ ^ 2 + 443 / 655200 * γ ^ 3 + 83 / 26208 * A₄ * A₅ +
        11261 / 737100 * A₅ * A₆ + 1049 / 73710 * A₅ * β + 138991 / 1247400 * A₅ * δ +
        44969 / 2211300 * A₄ * γ + 2777 / 54600 * A₆ * γ + 259 / 5850 * β * γ +
        41101 / 225225 * δ * γ + 55007 / 245700 * A₅ + 3 / 13 * γ
  | 14 =>
      1 / 87178291200 * δ ^ 7 + 23 / 6227020800 * A₆ * δ ^ 5 + 23 / 6227020800 * β * δ ^ 5 +
        1 / 83026944 * δ ^ 6 + 1 / 155675520 * δ ^ 4 * γ ^ 2 +
        643 / 3113510400 * A₆ ^ 2 * δ ^ 3 + 643 / 1556755200 * A₆ * β * δ ^ 3 +
        643 / 3113510400 * β ^ 2 * δ ^ 3 + 113 / 518918400 * A₄ * δ ^ 4 +
        53 / 24710400 * A₆ * δ ^ 4 + 1613 / 778377600 * β * δ ^ 4 + 2363 / 622702080 * δ ^ 5 +
        71 / 148262400 * A₅ * δ ^ 3 * γ + 629 / 1556755200 * A₆ * δ ^ 2 * γ ^ 2 +
        629 / 1556755200 * β * δ ^ 2 * γ ^ 2 + 751 / 259459200 * δ ^ 3 * γ ^ 2 +
        1 / 23950080 * δ * γ ^ 4 + 4867 / 3632428800 * A₆ ^ 3 * δ +
        4867 / 1210809600 * A₆ ^ 2 * β * δ + 4867 / 1210809600 * A₆ * β ^ 2 * δ +
        4867 / 3632428800 * β ^ 3 * δ + 479 / 100900800 * A₅ ^ 2 * δ ^ 2 +
        857 / 82555200 * A₄ * A₆ * δ ^ 2 + 185461 / 3632428800 * A₆ ^ 2 * δ ^ 2 +
        857 / 82555200 * A₄ * β * δ ^ 2 + 537529 / 5448643200 * A₆ * β * δ ^ 2 +
        20747 / 435891456 * β ^ 2 * δ ^ 2 + 132413 / 1816214400 * A₄ * δ ^ 3 +
        3578287 / 10897286400 * A₆ * δ ^ 3 + 3315787 / 10897286400 * β * δ ^ 3 +
        74447 / 172972800 * δ ^ 4 + 11813 / 1210809600 * A₅ * A₆ * δ * γ +
        11813 / 1210809600 * A₅ * β * δ * γ + 1302641 / 10897286400 * A₅ * δ ^ 2 * γ +
        1951 / 1816214400 * A₆ ^ 2 * γ ^ 2 + 1951 / 908107200 * A₆ * β * γ ^ 2 +
        1951 / 1816214400 * β ^ 2 * γ ^ 2 + 1 / 155232 * A₄ * δ * γ ^ 2 +
        340997 / 5448643200 * A₆ * δ * γ ^ 2 + 329297 / 5448643200 * β * δ * γ ^ 2 +
        868991 / 2724321600 * δ ^ 2 * γ ^ 2 + 5 / 5588352 * A₅ * γ ^ 3 + 41 / 13970880 * γ ^ 4 +
        1 / 75600 * A₅ ^ 2 * A₆ + 421 / 27518400 * A₄ * A₆ ^ 2 + 12553 / 227026800 * A₆ ^ 3 +
        1 / 75600 * A₅ ^ 2 * β + 421 / 13759200 * A₄ * A₆ * β + 29201 / 181621440 * A₆ ^ 2 * β +
        421 / 27518400 * A₄ * β ^ 2 + 70687 / 454053600 * A₆ * β ^ 2 +
        45581 / 908107200 * β ^ 3 + 271 / 5045040 * A₄ ^ 2 * δ + 1429 / 2837835 * A₅ ^ 2 * δ +
        968843 / 908107200 * A₄ * A₆ * δ + 1663993 / 681080400 * A₆ ^ 2 * δ +
        936323 / 908107200 * A₄ * β * δ + 294089 / 64864800 * A₆ * β * δ +
        2856013 / 1362160800 * β ^ 2 * δ + 7512551 / 1362160800 * A₄ * δ ^ 2 +
        1019 / 68796 * A₆ * δ ^ 2 + 35468519 / 2724321600 * β * δ ^ 2 +
        11459291 / 681080400 * δ ^ 3 + 821 / 20180160 * A₄ * A₅ * γ +
        32663 / 75675600 * A₅ * A₆ * γ + 126547 / 302702400 * A₅ * β * γ +
        3977549 / 681080400 * A₅ * δ * γ + 31 / 105840 * A₄ * γ ^ 2 +
        1943 / 1455300 * A₆ * γ ^ 2 + 17039 / 13759200 * β * γ ^ 2 +
        68429 / 7567560 * δ * γ ^ 2 + 5569 / 5045040 * A₄ ^ 2 + 103769 / 18918900 * A₅ ^ 2 +
        1319449 / 113513400 * A₄ * A₆ + 245209 / 14189175 * A₆ ^ 2 + 353321 / 32432400 * A₄ * β +
        1164743 / 37837800 * A₆ * β + 1546243 / 113513400 * β ^ 2 + 157847 / 1702701 * A₄ * δ +
        3072701 / 18918900 * A₆ * δ + 15106537 / 113513400 * β * δ + 2080171 / 11351340 * δ ^ 2 +
        624971 / 14189175 * A₅ * γ + 28577 / 630630 * γ ^ 2 + 2725427 / 14189175 * A₄ +
        10756 / 45045 * A₆ + 113623 / 630630 * β + 100846 / 315315 * δ
  | _ => 0

/-- Printed Appendix A value of `b_0`. -/
@[simp]
theorem ddchPrintedCoeff_zero (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 0 = 1 := by rfl

/-- Printed Appendix A value of `b_1`. -/
@[simp]
theorem ddchPrintedCoeff_one (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 1 = 0 := by rfl

/-- Literal Appendix A formula for `b_2`. -/
theorem ddchPrintedCoeff_two (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 2 = 1 / 2 * δ := by rfl

/-- Literal Appendix A formula for `b_3`. -/
theorem ddchPrintedCoeff_three (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 3 = 1 / 6 * γ := by rfl

/-- Literal Appendix A formula for `b_4`. -/
theorem ddchPrintedCoeff_four (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 4 =
      1 / 24 * δ ^ 2 + 1 / 12 * A₆ + 1 / 12 * β + 5 / 12 * δ := by
  rfl

/-- Literal Appendix A formula for `b_5`. -/
theorem ddchPrintedCoeff_five (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 5 = 1 / 30 * (δ + 6) * γ + 1 / 20 * A₅ := by rfl

/-- Literal Appendix A formula for `b_6`. -/
theorem ddchPrintedCoeff_six (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 6 =
      1 / 720 * δ ^ 3 + 1 / 360 * (7 * A₆ + 7 * β + 136) * δ + 3 / 40 * δ ^ 2 + 1 / 180 * γ ^ 2 +
        1 / 30 * A₄ + 2 / 15 * A₆ + 11 / 90 * β := by
  rfl

/-- Literal Appendix A formula for `b_7`. -/
theorem ddchPrintedCoeff_seven (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 7 =
      11 / 840 * A₅ * δ + 1 / 1680 * (3 * δ ^ 2 + 10 * A₆ + 10 * β + 118 * δ + 360) * γ +
        25 / 252 * A₅ := by
  rfl

/-- Literal Appendix A formula for `b_8`. -/
theorem ddchPrintedCoeff_eight (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 8 =
      1 / 40320 * δ ^ 4 + 1 / 10080 * (11 * A₆ + 11 * β + 1055) * δ ^ 2 + 13 / 3360 * δ ^ 3 +
          1 / 10080 * (7 * δ + 138) * γ ^ 2 + 1 / 672 * A₆ ^ 2 + 1 / 1680 * (5 * A₆ + 244) * β +
        1 / 672 * β ^ 2 + 1 / 5040 * (48 * A₄ + 243 * A₆ + 227 * β + 1788) * δ +
        13 / 3360 * A₅ * γ + 61 / 840 * A₄ + 71 / 420 * A₆ := by
  rfl

/-- Literal Appendix A formula for `b_9`. -/
theorem ddchPrintedCoeff_nine (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 9 =
      23 / 30240 * A₅ * δ ^ 2 + 1 / 12960 * γ ^ 3 + 1 / 540 * A₅ * A₆ + 1 / 540 * A₅ * β +
        169 / 4536 * A₅ * δ + 1 / 45360 * (2 * δ ^ 3 + (37 * A₆ + 37 * β + 4888) * δ +
          249 * δ ^ 2 + 126 * A₄ + 770 * A₆ + 728 * β + 10080) * γ + 13 / 90 * A₅ := by
  rfl

/-- Literal Appendix A formula for `b_10`. -/
theorem ddchPrintedCoeff_ten (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 10 =
      1 / 3628800 * δ ^ 5 + 1 / 181440 * (5 * A₆ + 5 * β + 1327) * δ ^ 3 + 17 / 181440 * δ ^ 4 +
          1 / 453600 * (258 * A₄ + 1703 * A₆ + 1617 * β + 59956) * δ ^ 2 +
          1 / 907200 * (25 * δ ^ 2 + 116 * A₆ + 116 * β + 2134 * δ + 21168) * γ ^ 2 +
        1 / 1800 * A₅ ^ 2 + 1 / 37800 * (49 * A₄ + 7440) * A₆ + 137 / 28350 * A₆ ^ 2 +
          1 / 37800 * (49 * A₄ + 349 * A₆ + 6072) * β + 499 / 113400 * β ^ 2 +
          1 / 907200 * (211 * A₆ ^ 2 + 2 * (211 * A₆ + 33232) * β + 211 * β ^ 2 + 25956 * A₄ +
          75000 * A₆ + 307872) * δ + 1 / 907200 * (507 * A₅ * δ + 11312 * A₅) * γ +
        1604 / 14175 * A₄ := by
  rfl

/-- Literal Appendix A formula for `b_11`. -/
theorem ddchPrintedCoeff_eleven (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 11 =
      13 / 665280 * A₅ * δ ^ 3 + 1 / 997920 * (7 * δ + 288) * γ ^ 3 + 577 / 199584 * A₅ * δ ^ 2 +
        19 / 221760 * A₅ * γ ^ 2 + 1 / 138600 * (105 * A₄ + 25756) * A₅ + 31 / 4620 * A₅ * A₆ +
        179 / 27720 * A₅ * β + 1 / 207900 * (65 * A₅ * A₆ + 65 * A₅ * β + 14661 * A₅) * δ +
          1 / 39916800 * (25 * δ ^ 4 + 20 * (67 * A₆ + 67 * β + 22171) * δ ^ 2 + 7140 * δ ^ 3 +
          2700 * A₆ ^ 2 + 360 * (15 * A₆ + 3224) * β + 2700 * β ^ 2 + 40 * (414 * A₄ +
            3061 * A₆ + 2923 * β + 144936) * δ + 375120 * A₄ + 1284192 * A₆ + 9072000) * γ := by
  rfl

/-- Literal Appendix A formula for `b_12`. -/
theorem ddchPrintedCoeff_twelve (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 12 =
      1 / 479001600 * δ ^ 6 + 1 / 47900160 * (19 * A₆ + 19 * β + 10714) * δ ^ 4 +
        1 / 760320 * δ ^ 5 + 1 / 59875200 * (888 * A₄ + 7293 * A₆ + 6997 * β + 697491) * δ ^ 3 +
        1 / 1710720 * γ ^ 4 + 1 / 88704 * A₆ ^ 3 + 1 / 11975040 * (405 * A₆ + 101944) * β ^ 2 +
        1 / 88704 * β ^ 3 + 1 / 119750400 * (1201 * A₆ ^ 2 + 2 * (1201 * A₆ + 450637) * β +
          1201 * β ^ 2 + 268836 * A₄ + 989930 * A₆ + 18950032) * δ ^ 2 +
          1 / 119750400 * (65 * δ ^ 3 + 2 * (743 * A₆ + 743 * β + 305894) * δ + 14364 * δ ^ 2 +
          7560 * A₄ + 63140 * A₆ + 60620 * β + 4068000) * γ ^ 2 + 1 / 3960 * A₄ ^ 2 +
        37 / 16632 * A₅ ^ 2 + 1 / 997920 * (4903 * A₄ + 219096) * A₆ + 2161 / 213840 * A₆ ^ 2 +
          1 / 3991680 * (135 * A₆ ^ 2 + 18940 * A₄ + 74208 * A₆ + 685536) * β +
          1 / 59875200 * (6192 * A₅ ^ 2 + 96 * (143 * A₄ + 75510) * A₆ + 57597 * A₆ ^ 2 +
            2 * (6864 * A₄ + 55309 * A₆ + 3077752) * β + 53021 * β ^ 2 + 3389428 * A₄ +
        19654560) * δ + 1 / 119750400 * (2817 * A₅ * δ ^ 2 + 10590 * A₅ * A₆ + 10590 * A₅ * β +
          276022 * A₅ * δ + 3102160 * A₅) * γ + 14327 / 93555 * A₄ := by
  rfl

/-- Literal Appendix A formula for `b_13`. -/
theorem ddchPrintedCoeff_thirteen (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 13 =
      1 / 172972800 * δ ^ 5 * γ + 59 / 207567360 * A₅ * δ ^ 4 + 1 / 1482624 * A₆ * δ ^ 3 * γ +
        1 / 1482624 * β * δ ^ 3 * γ + 41 / 12972960 * δ ^ 4 * γ +
        23 / 103783680 * δ ^ 2 * γ ^ 3 + 1 / 72072 * A₅ * A₆ * δ ^ 2 +
        1 / 72072 * A₅ * β * δ ^ 2 + 559 / 5987520 * A₅ * δ ^ 3 + 29 / 4054050 * A₆ ^ 2 * δ * γ +
        29 / 2027025 * A₆ * β * δ * γ + 29 / 4054050 * β ^ 2 * δ * γ +
        329 / 18532800 * A₄ * δ ^ 2 * γ + 61679 / 389188800 * A₆ * δ ^ 2 * γ +
        1237 / 8108100 * β * δ ^ 2 * γ + 487 / 1081080 * δ ^ 3 * γ +
        2227 / 259459200 * A₅ * δ * γ ^ 2 + 31 / 23587200 * A₆ * γ ^ 3 +
        31 / 23587200 * β * γ ^ 3 + 2833 / 86486400 * δ * γ ^ 3 + 101 / 4717440 * A₅ * A₆ ^ 2 +
        101 / 2358720 * A₅ * A₆ * β + 101 / 4717440 * A₅ * β ^ 2 + 3 / 20020 * A₄ * A₅ * δ +
        109553 / 77837760 * A₅ * A₆ * δ + 3019 / 2223936 * A₅ * β * δ +
        5351089 / 778377600 * A₅ * δ ^ 2 + 223 / 7862400 * A₅ ^ 2 * γ +
        379 / 5896800 * A₄ * A₆ * γ + 2699 / 8845200 * A₆ ^ 2 * γ + 379 / 5896800 * A₄ * β * γ +
        10417 / 17690400 * A₆ * β * γ + 239 / 842400 * β ^ 2 * γ +
        38323 / 21621600 * A₄ * δ * γ + 1405627 / 194594400 * A₆ * δ * γ +
        1329 / 200200 * β * δ * γ + 109783 / 5896800 * δ ^ 2 * γ +
        13613 / 35380800 * A₅ * γ ^ 2 + 443 / 655200 * γ ^ 3 + 83 / 26208 * A₄ * A₅ +
        11261 / 737100 * A₅ * A₆ + 1049 / 73710 * A₅ * β + 138991 / 1247400 * A₅ * δ +
        44969 / 2211300 * A₄ * γ + 2777 / 54600 * A₆ * γ + 259 / 5850 * β * γ +
        41101 / 225225 * δ * γ + 55007 / 245700 * A₅ + 3 / 13 * γ := by
  rfl

/-- Literal Appendix A formula for `b_14`. -/
theorem ddchPrintedCoeff_fourteen (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ 14 =
      1 / 87178291200 * δ ^ 7 + 23 / 6227020800 * A₆ * δ ^ 5 + 23 / 6227020800 * β * δ ^ 5 +
        1 / 83026944 * δ ^ 6 + 1 / 155675520 * δ ^ 4 * γ ^ 2 +
        643 / 3113510400 * A₆ ^ 2 * δ ^ 3 + 643 / 1556755200 * A₆ * β * δ ^ 3 +
        643 / 3113510400 * β ^ 2 * δ ^ 3 + 113 / 518918400 * A₄ * δ ^ 4 +
        53 / 24710400 * A₆ * δ ^ 4 + 1613 / 778377600 * β * δ ^ 4 + 2363 / 622702080 * δ ^ 5 +
        71 / 148262400 * A₅ * δ ^ 3 * γ + 629 / 1556755200 * A₆ * δ ^ 2 * γ ^ 2 +
        629 / 1556755200 * β * δ ^ 2 * γ ^ 2 + 751 / 259459200 * δ ^ 3 * γ ^ 2 +
        1 / 23950080 * δ * γ ^ 4 + 4867 / 3632428800 * A₆ ^ 3 * δ +
        4867 / 1210809600 * A₆ ^ 2 * β * δ + 4867 / 1210809600 * A₆ * β ^ 2 * δ +
        4867 / 3632428800 * β ^ 3 * δ + 479 / 100900800 * A₅ ^ 2 * δ ^ 2 +
        857 / 82555200 * A₄ * A₆ * δ ^ 2 + 185461 / 3632428800 * A₆ ^ 2 * δ ^ 2 +
        857 / 82555200 * A₄ * β * δ ^ 2 + 537529 / 5448643200 * A₆ * β * δ ^ 2 +
        20747 / 435891456 * β ^ 2 * δ ^ 2 + 132413 / 1816214400 * A₄ * δ ^ 3 +
        3578287 / 10897286400 * A₆ * δ ^ 3 + 3315787 / 10897286400 * β * δ ^ 3 +
        74447 / 172972800 * δ ^ 4 + 11813 / 1210809600 * A₅ * A₆ * δ * γ +
        11813 / 1210809600 * A₅ * β * δ * γ + 1302641 / 10897286400 * A₅ * δ ^ 2 * γ +
        1951 / 1816214400 * A₆ ^ 2 * γ ^ 2 + 1951 / 908107200 * A₆ * β * γ ^ 2 +
        1951 / 1816214400 * β ^ 2 * γ ^ 2 + 1 / 155232 * A₄ * δ * γ ^ 2 +
        340997 / 5448643200 * A₆ * δ * γ ^ 2 + 329297 / 5448643200 * β * δ * γ ^ 2 +
        868991 / 2724321600 * δ ^ 2 * γ ^ 2 + 5 / 5588352 * A₅ * γ ^ 3 + 41 / 13970880 * γ ^ 4 +
        1 / 75600 * A₅ ^ 2 * A₆ + 421 / 27518400 * A₄ * A₆ ^ 2 + 12553 / 227026800 * A₆ ^ 3 +
        1 / 75600 * A₅ ^ 2 * β + 421 / 13759200 * A₄ * A₆ * β + 29201 / 181621440 * A₆ ^ 2 * β +
        421 / 27518400 * A₄ * β ^ 2 + 70687 / 454053600 * A₆ * β ^ 2 +
        45581 / 908107200 * β ^ 3 + 271 / 5045040 * A₄ ^ 2 * δ + 1429 / 2837835 * A₅ ^ 2 * δ +
        968843 / 908107200 * A₄ * A₆ * δ + 1663993 / 681080400 * A₆ ^ 2 * δ +
        936323 / 908107200 * A₄ * β * δ + 294089 / 64864800 * A₆ * β * δ +
        2856013 / 1362160800 * β ^ 2 * δ + 7512551 / 1362160800 * A₄ * δ ^ 2 +
        1019 / 68796 * A₆ * δ ^ 2 + 35468519 / 2724321600 * β * δ ^ 2 +
        11459291 / 681080400 * δ ^ 3 + 821 / 20180160 * A₄ * A₅ * γ +
        32663 / 75675600 * A₅ * A₆ * γ + 126547 / 302702400 * A₅ * β * γ +
        3977549 / 681080400 * A₅ * δ * γ + 31 / 105840 * A₄ * γ ^ 2 +
        1943 / 1455300 * A₆ * γ ^ 2 + 17039 / 13759200 * β * γ ^ 2 +
        68429 / 7567560 * δ * γ ^ 2 + 5569 / 5045040 * A₄ ^ 2 + 103769 / 18918900 * A₅ ^ 2 +
        1319449 / 113513400 * A₄ * A₆ + 245209 / 14189175 * A₆ ^ 2 + 353321 / 32432400 * A₄ * β +
        1164743 / 37837800 * A₆ * β + 1546243 / 113513400 * β ^ 2 + 157847 / 1702701 * A₄ * δ +
        3072701 / 18918900 * A₆ * δ + 15106537 / 113513400 * β * δ + 2080171 / 11351340 * δ ^ 2 +
        624971 / 14189175 * A₅ * γ + 28577 / 630630 * γ ^ 2 + 2725427 / 14189175 * A₄ +
        10756 / 45045 * A₆ + 113623 / 630630 * β + 100846 / 315315 * δ := by
  rfl

/-- Printed Appendix A coefficients vanish for indices `n ≥ 15`. -/
theorem ddchPrintedCoeff_of_fifteen_le (β γ δ A₄ A₅ A₆ : 𝕜) {n : ℕ} (hn : 15 ≤ n) :
    ddchPrintedCoeff β γ δ A₄ A₅ A₆ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
  rfl

private lemma sum_fin13_printed (f : Fin 13 → 𝕜) :
    ∑ j : Fin 13, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have hu : (Finset.univ : Finset (Fin 13)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hu]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

section PrintedVerification

variable [CharZero 𝕜]

private lemma ddchPrinted_row_0 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 0 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 0 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two]
  ring

private lemma ddchPrinted_row_1 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 1 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 1 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_three]
  ring

private lemma ddchPrinted_row_2 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 2 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 2 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_four]
  ring

private lemma ddchPrinted_row_3 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 3 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 3 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_five]
  ring

private lemma ddchPrinted_row_4 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 4 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 4 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_six]
  ring

private lemma ddchPrinted_row_5 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 5 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 5 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_seven]
  ring

private lemma ddchPrinted_row_6 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 6 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 6 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_six, ddchPrintedCoeff_eight]
  ring

private lemma ddchPrinted_row_7 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 7 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 7 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_six, ddchPrintedCoeff_seven, ddchPrintedCoeff_nine]
  ring

private lemma ddchPrinted_row_8 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 8 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 8 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_six, ddchPrintedCoeff_seven, ddchPrintedCoeff_eight, ddchPrintedCoeff_ten]
  ring

private lemma ddchPrinted_row_9 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 9 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 9 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_six, ddchPrintedCoeff_seven, ddchPrintedCoeff_eight, ddchPrintedCoeff_nine,
    ddchPrintedCoeff_eleven]
  ring

private lemma ddchPrinted_row_10 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 10 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 10 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_six, ddchPrintedCoeff_seven, ddchPrintedCoeff_eight, ddchPrintedCoeff_nine,
    ddchPrintedCoeff_ten, ddchPrintedCoeff_twelve]
  ring

private lemma ddchPrinted_row_11 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 11 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 11 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_six, ddchPrintedCoeff_seven, ddchPrintedCoeff_eight, ddchPrintedCoeff_nine,
    ddchPrintedCoeff_ten, ddchPrintedCoeff_eleven, ddchPrintedCoeff_thirteen]
  ring

private lemma ddchPrinted_row_12 (β γ δ A₄ A₅ A₆ : 𝕜) :
    (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        fun j : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (j.1 + 2)) 12 =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 12 := by
  rw [Matrix.mulVec, dotProduct, sum_fin13_printed]
  simp only [ddchPrintedMatrix13_apply, ddchPrintedRhs13_def, Fin.isValue]
  norm_num
  rw [ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four, ddchPrintedCoeff_five,
    ddchPrintedCoeff_six, ddchPrintedCoeff_seven, ddchPrintedCoeff_eight, ddchPrintedCoeff_nine,
    ddchPrintedCoeff_ten, ddchPrintedCoeff_eleven, ddchPrintedCoeff_twelve,
    ddchPrintedCoeff_fourteen]
  ring

/-- **Verification of the literal Appendix A printed system (`L472–581`)**: the printed
coefficient vector `(b₂, ..., b₁₄)` satisfies `ddchPrintedMatrix13 *ᵥ b_printed = ddchPrintedRhs13`
identically over any field of characteristic zero. -/
theorem ddchPrintedMatrix13_mulVec_eq_rhs (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        (fun i : Fin 13 ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (i.1 + 2)) =
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ := by
  ext i
  fin_cases i
  · exact ddchPrinted_row_0 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_1 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_2 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_3 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_4 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_5 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_6 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_7 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_8 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_9 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_10 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_11 β γ δ A₄ A₅ A₆
  · exact ddchPrinted_row_12 β γ δ A₄ A₅ A₆

end PrintedVerification

/-- When `A₄ = A₅ = A₆ = 0`, `ddchPrintedMatrix13` reduces to `dchMatrix13`. -/
theorem ddchPrintedMatrix13_zero_eq_dchMatrix13 (β γ δ : 𝕜) :
    ddchPrintedMatrix13 β γ δ 0 0 0 = dchMatrix13 β γ δ := by
  ext i j
  rw [ddchPrintedMatrix13_apply, dchMatrix13_apply]
  by_cases h5 : j.1 + 5 = i.1
  · have h6 : ¬ j.1 + 6 = i.1 := by omega
    simp [h5, h6]
  · simp [h5]

/-- When `A₄ = A₅ = A₆ = 0`, `ddchPrintedRhs13` reduces to `dchRhs13`. -/
theorem ddchPrintedRhs13_zero_eq_dchRhs13 (β γ δ : 𝕜) :
    ddchPrintedRhs13 β γ δ 0 0 0 = dchRhs13 β γ δ := by
  ext i
  fin_cases i <;> simp [ddchPrintedRhs13_def, dchRhs13_def]

end PrintedAppendixA

/-! ### 2. Repaired Explicit DDCH Coefficients `b₀..b₁₄` -/

section RepairedCoefficients

variable {𝕜 : Type*} [Field 𝕜]

/-- Exact `A₄` correction polynomials `Δb_k` restoring the true `artanh^3` coefficients on
`k ∈ {8, 10, 11, 12, 13, 14}`. -/
def ddchDeltaB (β γ δ A₄ A₅ A₆ : 𝕜) : ℕ → 𝕜
  | 8 => A₄ / 168
  | 10 => 29 / 15120 * A₄ * δ + 443 / 28350 * A₄
  | 11 => 31 / 55440 * A₄ * γ
  | 12 =>
      17 / 66528 * A₄ * A₆ + 17 / 66528 * A₄ * β + 239 / 1995840 * A₄ * δ ^ 2 +
        98237 / 14968800 * A₄ * δ + 373 / 13365 * A₄
  | 13 => 19 / 131040 * A₄ * A₅ + 113 / 1297296 * A₄ * δ * γ + 9383 / 4422600 * A₄ * γ
  | 14 =>
      43 / 458640 * A₄ ^ 2 + 2879 / 60540480 * A₄ * A₆ * δ + 121811 / 113513400 * A₄ * A₆ +
        2879 / 60540480 * A₄ * β * δ + 236527 / 227026800 * A₄ * β +
        1163 / 363242880 * A₄ * δ ^ 3 + 1419347 / 2724321600 * A₄ * δ ^ 2 +
        2498 / 173745 * A₄ * δ + 401 / 30270240 * A₄ * γ ^ 2 + 45712 / 1091475 * A₄
  | _ => 0

/-- Vanishing of `ddchDeltaB` at index `0`. -/
@[simp] theorem ddchDeltaB_zero (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 0 = 0 := by rfl

/-- Vanishing of `ddchDeltaB` at index `1`. -/
@[simp] theorem ddchDeltaB_one (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 1 = 0 := by rfl

/-- Vanishing of `ddchDeltaB` at index `2`. -/
@[simp] theorem ddchDeltaB_two (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 2 = 0 := by rfl

/-- Vanishing of `ddchDeltaB` at index `3`. -/
@[simp] theorem ddchDeltaB_three (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 3 = 0 := by rfl

/-- Vanishing of `ddchDeltaB` at index `4`. -/
@[simp] theorem ddchDeltaB_four (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 4 = 0 := by rfl

/-- Vanishing of `ddchDeltaB` at index `5`. -/
@[simp] theorem ddchDeltaB_five (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 5 = 0 := by rfl

/-- Vanishing of `ddchDeltaB` at index `6`. -/
@[simp] theorem ddchDeltaB_six (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 6 = 0 := by rfl

/-- Vanishing of `ddchDeltaB` at index `7`. -/
@[simp] theorem ddchDeltaB_seven (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 7 = 0 := by rfl

/-- Exact `A₄` correction `Δb_8`. -/
theorem ddchDeltaB_eight (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 8 = A₄ / 168 := by rfl

/-- Vanishing of `ddchDeltaB` at index `9`. -/
@[simp] theorem ddchDeltaB_nine (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 9 = 0 := by rfl

/-- Exact `A₄` correction `Δb_10`. -/
theorem ddchDeltaB_ten (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 10 = 29 / 15120 * A₄ * δ + 443 / 28350 * A₄ := by rfl

/-- Exact `A₄` correction `Δb_11`. -/
theorem ddchDeltaB_eleven (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 11 = 31 / 55440 * A₄ * γ := by rfl

/-- Exact `A₄` correction `Δb_12`. -/
theorem ddchDeltaB_twelve (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 12 =
      17 / 66528 * A₄ * A₆ + 17 / 66528 * A₄ * β + 239 / 1995840 * A₄ * δ ^ 2 +
        98237 / 14968800 * A₄ * δ + 373 / 13365 * A₄ := by
  rfl

/-- Exact `A₄` correction `Δb_13`. -/
theorem ddchDeltaB_thirteen (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 13 =
      19 / 131040 * A₄ * A₅ + 113 / 1297296 * A₄ * δ * γ + 9383 / 4422600 * A₄ * γ := by
  rfl

/-- Exact `A₄` correction `Δb_14`. -/
theorem ddchDeltaB_fourteen (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchDeltaB β γ δ A₄ A₅ A₆ 14 =
      43 / 458640 * A₄ ^ 2 + 2879 / 60540480 * A₄ * A₆ * δ + 121811 / 113513400 * A₄ * A₆ +
        2879 / 60540480 * A₄ * β * δ + 236527 / 227026800 * A₄ * β +
        1163 / 363242880 * A₄ * δ ^ 3 + 1419347 / 2724321600 * A₄ * δ ^ 2 +
        2498 / 173745 * A₄ * δ + 401 / 30270240 * A₄ * γ ^ 2 + 45712 / 1091475 * A₄ := by
  rfl

/-- `ddchDeltaB` vanishes for indices `n ≥ 15`. -/
theorem ddchDeltaB_of_fifteen_le (β γ δ A₄ A₅ A₆ : 𝕜) {n : ℕ} (hn : 15 ≤ n) :
    ddchDeltaB β γ δ A₄ A₅ A₆ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
  rfl

/-- `ddchDeltaB` vanishes identically when `A₄ = 0`. -/
@[simp]
theorem ddchDeltaB_zero_A4 (β γ δ A₅ A₆ : 𝕜) (k : ℕ) :
    ddchDeltaB β γ δ 0 A₅ A₆ k = 0 := by
  match k with
  | 8 => rw [ddchDeltaB_eight]; ring
  | 10 => rw [ddchDeltaB_ten]; ring
  | 11 => rw [ddchDeltaB_eleven]; ring
  | 12 => rw [ddchDeltaB_twelve]; ring
  | 13 => rw [ddchDeltaB_thirteen]; ring
  | 14 => rw [ddchDeltaB_fourteen]; ring
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | n + 15 => rfl

section RepairedVerification

variable [CharZero 𝕜]

private lemma ddchMatrix13_sub_printedMatrix13 (β γ δ A₄ A₅ A₆ : 𝕜) (i j : Fin 13) :
    ddchMatrix13 β γ δ A₄ A₅ A₆ i j - ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ i j =
      if j.1 + 8 = i.1 then (1 / 3 : 𝕜) * A₄
      else if j.1 + 10 = i.1 then (14 / 45 : 𝕜) * A₄
      else if j.1 + 12 = i.1 then (12 / 35 : 𝕜) * A₄
      else 0 := by
  rw [ddchMatrix13_apply, ddchPrintedMatrix13_apply]
  rcases Nat.lt_or_ge i.1 j.1 with hlt | hle
  · have hneq : i.1 ≠ j.1 := hlt.ne
    have hgt : ∀ k : ℕ, 1 ≤ k → ¬ j.1 + k = i.1 := fun k _ h ↦ by omega
    simp [hneq, hgt 2 (by omega), hgt 3 (by omega), hgt 4 (by omega), hgt 5 (by omega),
      hgt 6 (by omega), hgt 7 (by omega), hgt 8 (by omega), hgt 9 (by omega),
      hgt 10 (by omega), hgt 11 (by omega), hgt 12 (by omega)]
  · obtain ⟨d, hd13, hd_eq⟩ : ∃ d : ℕ, d < 13 ∧ i.1 = j.1 + d :=
      ⟨i.1 - j.1, by omega, by omega⟩
    rw [hd_eq]
    simp only [Nat.add_eq_left, Nat.add_left_cancel_iff]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
        d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      ring
    · simp
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      norm_num; ring
    · simp
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      norm_num; ring

private lemma ddchRhs13_sub_printedRhs13 (β γ δ A₄ A₅ A₆ : 𝕜) (i : Fin 13) :
    ddchRhs13 β γ δ A₄ A₅ A₆ i - ddchPrintedRhs13 β γ δ A₄ A₅ A₆ i =
      if i.1 = 6 then -(1 / 3 : 𝕜) * A₄
      else if i.1 = 8 then -(14 / 45 : 𝕜) * A₄
      else if i.1 = 10 then -(12 / 35 : 𝕜) * A₄
      else if i.1 = 12 then -(166 / 525 : 𝕜) * A₄
      else 0 := by
  fin_cases i
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · have h : -A₄ - (1 / 5 : 𝕜) * A₆ - (-(2 / 3 : 𝕜) * A₄ - (1 / 5 : 𝕜) * A₆) =
        -(1 / 3 : 𝕜) * A₄ := by norm_num; ring
    simpa [ddchRhs13_def, ddchPrintedRhs13_def] using h
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · have h : -(14 / 15 : 𝕜) * A₄ - (1 / 7 : 𝕜) * A₆ -
        (-(28 / 45 : 𝕜) * A₄ - (1 / 7 : 𝕜) * A₆) = -(14 / 45 : 𝕜) * A₄ := by norm_num; ring
    simpa [ddchRhs13_def, ddchPrintedRhs13_def] using h
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · have h : -(818 / 945 : 𝕜) * A₄ - (1 / 9 : 𝕜) * A₆ -
        (-(494 / 945 : 𝕜) * A₄ - (1 / 9 : 𝕜) * A₆) = -(12 / 35 : 𝕜) * A₄ := by norm_num; ring
    simpa [ddchRhs13_def, ddchPrintedRhs13_def] using h
  · simp [ddchRhs13_def, ddchPrintedRhs13_def]
  · have h : -(141 / 175 : 𝕜) * A₄ - (1 / 11 : 𝕜) * A₆ -
        (-(257 / 525 : 𝕜) * A₄ - (1 / 11 : 𝕜) * A₆) = -(166 / 525 : 𝕜) * A₄ := by norm_num; ring
    simpa [ddchRhs13_def, ddchPrintedRhs13_def] using h

/-- **Repaired `13 × 13` matrix verification**: adding `ddchDeltaB` to `ddchPrintedCoeff` solves
the true system `ddchMatrix13 *ᵥ x = ddchRhs13`. -/
theorem ddchMatrix13_mulVec_printed_add_eq_rhs (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        (fun i : Fin 13 ↦
          ddchPrintedCoeff β γ δ A₄ A₅ A₆ (i.1 + 2) +
            ddchDeltaB β γ δ A₄ A₅ A₆ (i.1 + 2)) =
      ddchRhs13 β γ δ A₄ A₅ A₆ := by
  let bPr : Fin 13 → 𝕜 := fun i ↦ ddchPrintedCoeff β γ δ A₄ A₅ A₆ (i.1 + 2)
  let db : Fin 13 → 𝕜 := fun i ↦ ddchDeltaB β γ δ A₄ A₅ A₆ (i.1 + 2)
  have hpr : ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ bPr = ddchPrintedRhs13 β γ δ A₄ A₅ A₆ :=
    ddchPrintedMatrix13_mulVec_eq_rhs β γ δ A₄ A₅ A₆
  have hrem :
      (ddchMatrix13 β γ δ A₄ A₅ A₆ - ddchPrintedMatrix13 β γ δ A₄ A₅ A₆) *ᵥ bPr +
        ddchMatrix13 β γ δ A₄ A₅ A₆ *ᵥ db -
        (ddchRhs13 β γ δ A₄ A₅ A₆ - ddchPrintedRhs13 β γ δ A₄ A₅ A₆) = 0 := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, sum_fin13_printed]
    simp only [ddchMatrix13_sub_printedMatrix13, ddchRhs13_sub_printedRhs13]
    simp only [ddchMatrix13_apply, Fin.isValue]
    fin_cases i <;> dsimp only [bPr, db] <;> norm_num <;>
      simp only [ddchDeltaB, ddchPrintedCoeff_two, ddchPrintedCoeff_three, ddchPrintedCoeff_four,
        ddchPrintedCoeff_five, ddchPrintedCoeff_six] <;>
      ring
  have hsplit :
      ddchMatrix13 β γ δ A₄ A₅ A₆ *ᵥ (bPr + db) - ddchRhs13 β γ δ A₄ A₅ A₆ =
        (ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ *ᵥ bPr - ddchPrintedRhs13 β γ δ A₄ A₅ A₆) +
          ((ddchMatrix13 β γ δ A₄ A₅ A₆ - ddchPrintedMatrix13 β γ δ A₄ A₅ A₆) *ᵥ bPr +
            ddchMatrix13 β γ δ A₄ A₅ A₆ *ᵥ db -
            (ddchRhs13 β γ δ A₄ A₅ A₆ - ddchPrintedRhs13 β γ δ A₄ A₅ A₆)) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_add, Matrix.sub_mulVec]
    ring
  rw [← sub_eq_zero]
  change ddchMatrix13 β γ δ A₄ A₅ A₆ *ᵥ (bPr + db) - ddchRhs13 β γ δ A₄ A₅ A₆ = 0
  rw [hsplit, hpr, sub_self, zero_add, hrem]

/-- Unified relation between true `ddchCoeff` and `ddchPrintedCoeff + ddchDeltaB` for `2..14`. -/
theorem ddchCoeff_eq_printed_add_deltaB (β γ δ A₄ A₅ A₆ : 𝕜) (i : Fin 13) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 (i.1 + 2) =
      ddchPrintedCoeff β γ δ A₄ A₅ A₆ (i.1 + 2) + ddchDeltaB β γ δ A₄ A₅ A₆ (i.1 + 2) :=
  (eq_ddchCoeff_of_ddchMatrix13_mulVec β γ δ A₄ A₅ A₆
    (ddchMatrix13_mulVec_printed_add_eq_rhs β γ δ A₄ A₅ A₆) i).symm

/-- Exact agreement `ddchCoeff ... 0 = ddchPrintedCoeff ... 0`. -/
theorem ddchCoeff_zero_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 0 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 0 := by
  simp

/-- Exact agreement `ddchCoeff ... 1 = ddchPrintedCoeff ... 1`. -/
theorem ddchCoeff_one_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 1 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 1 := by
  simp

/-- Exact agreement `ddchCoeff ... 2 = ddchPrintedCoeff ... 2`. -/
theorem ddchCoeff_two_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 2 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 2 := by
  have h := ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 0
  simpa [ddchDeltaB] using h

/-- Exact agreement `ddchCoeff ... 3 = ddchPrintedCoeff ... 3`. -/
theorem ddchCoeff_three_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 3 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 3 := by
  have h := ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 1
  simpa [ddchDeltaB] using h

/-- Exact agreement `ddchCoeff ... 4 = ddchPrintedCoeff ... 4`. -/
theorem ddchCoeff_four_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 4 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 4 := by
  have h := ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 2
  simpa [ddchDeltaB] using h

/-- Exact agreement `ddchCoeff ... 5 = ddchPrintedCoeff ... 5`. -/
theorem ddchCoeff_five_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 5 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 5 := by
  have h := ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 3
  simpa [ddchDeltaB] using h

/-- Exact agreement `ddchCoeff ... 6 = ddchPrintedCoeff ... 6`. -/
theorem ddchCoeff_six_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 6 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 6 := by
  have h := ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 4
  simpa [ddchDeltaB] using h

/-- Exact agreement `ddchCoeff ... 7 = ddchPrintedCoeff ... 7`. -/
theorem ddchCoeff_seven_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 7 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 7 := by
  have h := ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 5
  simpa [ddchDeltaB] using h

/-- Exact agreement `ddchCoeff ... 9 = ddchPrintedCoeff ... 9`. -/
theorem ddchCoeff_nine_eq_printed (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 9 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 9 := by
  have h := ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 7
  simpa [ddchDeltaB] using h

/-- Exact `A₄` repair identity for `b_8`. -/
theorem ddchCoeff_eight_eq_printed_add (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 8 = ddchPrintedCoeff β γ δ A₄ A₅ A₆ 8 + A₄ / 168 := by
  simpa [ddchDeltaB_eight] using ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 6

/-- Exact `A₄` repair identity for `b_10`. -/
theorem ddchCoeff_ten_eq_printed_add (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 10 =
      ddchPrintedCoeff β γ δ A₄ A₅ A₆ 10 + (29 / 15120 * A₄ * δ + 443 / 28350 * A₄) := by
  simpa [ddchDeltaB_ten] using ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 8

/-- Exact `A₄` repair identity for `b_11`. -/
theorem ddchCoeff_eleven_eq_printed_add (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 11 =
      ddchPrintedCoeff β γ δ A₄ A₅ A₆ 11 + 31 / 55440 * A₄ * γ := by
  simpa [ddchDeltaB_eleven] using ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 9

/-- Exact `A₄` repair identity for `b_12`. -/
theorem ddchCoeff_twelve_eq_printed_add (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 12 =
      ddchPrintedCoeff β γ δ A₄ A₅ A₆ 12 + (17 / 66528 * A₄ * A₆ + 17 / 66528 * A₄ * β +
          239 / 1995840 * A₄ * δ ^ 2 + 98237 / 14968800 * A₄ * δ + 373 / 13365 * A₄) := by
  simpa [ddchDeltaB_twelve] using ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 10

/-- Exact `A₄` repair identity for `b_13`. -/
theorem ddchCoeff_thirteen_eq_printed_add (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 13 =
      ddchPrintedCoeff β γ δ A₄ A₅ A₆ 13 + (19 / 131040 * A₄ * A₅ + 113 / 1297296 * A₄ * δ * γ +
        9383 / 4422600 * A₄ * γ) := by
  simpa [ddchDeltaB_thirteen] using ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 11

/-- Exact `A₄` repair identity for `b_14`. -/
theorem ddchCoeff_fourteen_eq_printed_add (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 14 =
      ddchPrintedCoeff β γ δ A₄ A₅ A₆ 14 + (43 / 458640 * A₄ ^ 2 +
          2879 / 60540480 * A₄ * A₆ * δ + 121811 / 113513400 * A₄ * A₆ +
          2879 / 60540480 * A₄ * β * δ + 236527 / 227026800 * A₄ * β +
          1163 / 363242880 * A₄ * δ ^ 3 + 1419347 / 2724321600 * A₄ * δ ^ 2 +
          2498 / 173745 * A₄ * δ + 401 / 30270240 * A₄ * γ ^ 2 + 45712 / 1091475 * A₄) := by
  simpa [ddchDeltaB_fourteen] using ddchCoeff_eq_printed_add_deltaB β γ δ A₄ A₅ A₆ 12

/-- Explicit repaired closed-form formula for `b_2`. -/
theorem ddchCoeff_two (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 2 = 1 / 2 * δ := by
  rw [ddchCoeff_two_eq_printed, ddchPrintedCoeff_two]

/-- Explicit repaired closed-form formula for `b_3`. -/
theorem ddchCoeff_three (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 3 = 1 / 6 * γ := by
  rw [ddchCoeff_three_eq_printed, ddchPrintedCoeff_three]

/-- Explicit repaired closed-form formula for `b_4`. -/
theorem ddchCoeff_four (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 4 = 1 / 24 * δ ^ 2 + 1 / 12 * A₆ + 1 / 12 * β + 5 / 12 * δ := by
  rw [ddchCoeff_four_eq_printed, ddchPrintedCoeff_four]

/-- Explicit repaired closed-form formula for `b_5`. -/
theorem ddchCoeff_five (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 5 = 1 / 30 * (δ + 6) * γ + 1 / 20 * A₅ := by
  rw [ddchCoeff_five_eq_printed, ddchPrintedCoeff_five]

/-- Explicit repaired closed-form formula for `b_6`. -/
theorem ddchCoeff_six (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 6 =
      1 / 720 * δ ^ 3 + 1 / 360 * (7 * A₆ + 7 * β + 136) * δ + 3 / 40 * δ ^ 2 + 1 / 180 * γ ^ 2 +
        1 / 30 * A₄ + 2 / 15 * A₆ + 11 / 90 * β := by
  rw [ddchCoeff_six_eq_printed, ddchPrintedCoeff_six]

/-- Explicit repaired closed-form formula for `b_7`. -/
theorem ddchCoeff_seven (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 7 =
      11 / 840 * A₅ * δ + 1 / 1680 * (3 * δ ^ 2 + 10 * A₆ + 10 * β + 118 * δ + 360) * γ +
        25 / 252 * A₅ := by
  rw [ddchCoeff_seven_eq_printed, ddchPrintedCoeff_seven]

/-- Explicit repaired closed-form formula for `b_8`. -/
theorem ddchCoeff_eight (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 8 =
      1 / 40320 * δ ^ 4 + 1 / 10080 * (11 * A₆ + 11 * β + 1055) * δ ^ 2 + 13 / 3360 * δ ^ 3 +
          1 / 10080 * (7 * δ + 138) * γ ^ 2 + 1 / 672 * A₆ ^ 2 + 1 / 1680 * (5 * A₆ + 244) * β +
        1 / 672 * β ^ 2 + 1 / 5040 * (48 * A₄ + 243 * A₆ + 227 * β + 1788) * δ +
        13 / 3360 * A₅ * γ + 11 / 140 * A₄ + 71 / 420 * A₆ := by
  rw [ddchCoeff_eight_eq_printed_add, ddchPrintedCoeff_eight]; ring

/-- Explicit repaired closed-form formula for `b_9`. -/
theorem ddchCoeff_nine (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 9 =
      23 / 30240 * A₅ * δ ^ 2 + 1 / 12960 * γ ^ 3 + 1 / 540 * A₅ * A₆ + 1 / 540 * A₅ * β +
        169 / 4536 * A₅ * δ + 1 / 45360 * (2 * δ ^ 3 + (37 * A₆ + 37 * β + 4888) * δ +
          249 * δ ^ 2 + 126 * A₄ + 770 * A₆ + 728 * β + 10080) * γ + 13 / 90 * A₅ := by
  rw [ddchCoeff_nine_eq_printed, ddchPrintedCoeff_nine]

/-- Explicit repaired closed-form formula for `b_10`. -/
theorem ddchCoeff_ten (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 10 =
      1 / 3628800 * δ ^ 5 + 1 / 181440 * (5 * A₆ + 5 * β + 1327) * δ ^ 3 + 17 / 181440 * δ ^ 4 +
          1 / 453600 * (258 * A₄ + 1703 * A₆ + 1617 * β + 59956) * δ ^ 2 +
          1 / 907200 * (25 * δ ^ 2 + 116 * A₆ + 116 * β + 2134 * δ + 21168) * γ ^ 2 +
        1 / 1800 * A₅ ^ 2 + 1 / 37800 * (49 * A₄ + 7440) * A₆ + 137 / 28350 * A₆ ^ 2 +
          1 / 37800 * (49 * A₄ + 349 * A₆ + 6072) * β + 499 / 113400 * β ^ 2 +
          1 / 907200 * (211 * A₆ ^ 2 + 2 * (211 * A₆ + 33232) * β + 211 * β ^ 2 + 27696 * A₄ +
          75000 * A₆ + 307872) * δ + 1 / 907200 * (507 * A₅ * δ + 11312 * A₅) * γ +
        1217 / 9450 * A₄ := by
  rw [ddchCoeff_ten_eq_printed_add, ddchPrintedCoeff_ten]; ring

/-- Explicit repaired closed-form formula for `b_11`. -/
theorem ddchCoeff_eleven (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 11 =
      13 / 665280 * A₅ * δ ^ 3 + 1 / 997920 * (7 * δ + 288) * γ ^ 3 + 577 / 199584 * A₅ * δ ^ 2 +
        19 / 221760 * A₅ * γ ^ 2 + 1 / 138600 * (105 * A₄ + 25756) * A₅ + 31 / 4620 * A₅ * A₆ +
        179 / 27720 * A₅ * β + 1 / 207900 * (65 * A₅ * A₆ + 65 * A₅ * β + 14661 * A₅) * δ +
          1 / 39916800 * (25 * δ ^ 4 + 20 * (67 * A₆ + 67 * β + 22171) * δ ^ 2 + 7140 * δ ^ 3 +
          2700 * A₆ ^ 2 + 360 * (15 * A₆ + 3224) * β + 2700 * β ^ 2 + 40 * (414 * A₄ +
            3061 * A₆ + 2923 * β + 144936) * δ + 397440 * A₄ + 1284192 * A₆ + 9072000) * γ := by
  rw [ddchCoeff_eleven_eq_printed_add, ddchPrintedCoeff_eleven]; ring

/-- Explicit repaired closed-form formula for `b_12`. -/
theorem ddchCoeff_twelve (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 12 =
      1 / 479001600 * δ ^ 6 + 1 / 47900160 * (19 * A₆ + 19 * β + 10714) * δ ^ 4 +
        1 / 760320 * δ ^ 5 + 1 / 59875200 * (888 * A₄ + 7293 * A₆ + 6997 * β + 697491) * δ ^ 3 +
        1 / 1710720 * γ ^ 4 + 1 / 88704 * A₆ ^ 3 + 1 / 11975040 * (405 * A₆ + 101944) * β ^ 2 +
        1 / 88704 * β ^ 3 + 1 / 119750400 * (1201 * A₆ ^ 2 + 2 * (1201 * A₆ + 450637) * β +
          1201 * β ^ 2 + 283176 * A₄ + 989930 * A₆ + 18950032) * δ ^ 2 +
          1 / 119750400 * (65 * δ ^ 3 + 2 * (743 * A₆ + 743 * β + 305894) * δ + 14364 * δ ^ 2 +
          7560 * A₄ + 63140 * A₆ + 60620 * β + 4068000) * γ ^ 2 + 1 / 3960 * A₄ ^ 2 +
        37 / 16632 * A₅ ^ 2 + 1 / 997920 * (5158 * A₄ + 219096) * A₆ + 2161 / 213840 * A₆ ^ 2 +
          1 / 3991680 * (135 * A₆ ^ 2 + 19960 * A₄ + 74208 * A₆ + 685536) * β +
          1 / 59875200 * (6192 * A₅ ^ 2 + 96 * (143 * A₄ + 75510) * A₆ + 57597 * A₆ ^ 2 +
            2 * (6864 * A₄ + 55309 * A₆ + 3077752) * β + 53021 * β ^ 2 + 3782376 * A₄ +
        19654560) * δ + 1 / 119750400 * (2817 * A₅ * δ ^ 2 + 10590 * A₅ * A₆ + 10590 * A₅ * β +
          276022 * A₅ * δ + 3102160 * A₅) * γ + 1882 / 10395 * A₄ := by
  rw [ddchCoeff_twelve_eq_printed_add, ddchPrintedCoeff_twelve]; ring

/-- Explicit repaired closed-form formula for `b_13`. -/
theorem ddchCoeff_thirteen (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 13 =
      1 / 172972800 * δ ^ 5 * γ + 59 / 207567360 * A₅ * δ ^ 4 + 1 / 1482624 * A₆ * δ ^ 3 * γ +
        1 / 1482624 * β * δ ^ 3 * γ + 41 / 12972960 * δ ^ 4 * γ +
        23 / 103783680 * δ ^ 2 * γ ^ 3 + 1 / 72072 * A₅ * A₆ * δ ^ 2 +
        1 / 72072 * A₅ * β * δ ^ 2 + 559 / 5987520 * A₅ * δ ^ 3 + 29 / 4054050 * A₆ ^ 2 * δ * γ +
        29 / 2027025 * A₆ * β * δ * γ + 29 / 4054050 * β ^ 2 * δ * γ +
        329 / 18532800 * A₄ * δ ^ 2 * γ + 61679 / 389188800 * A₆ * δ ^ 2 * γ +
        1237 / 8108100 * β * δ ^ 2 * γ + 487 / 1081080 * δ ^ 3 * γ +
        2227 / 259459200 * A₅ * δ * γ ^ 2 + 31 / 23587200 * A₆ * γ ^ 3 +
        31 / 23587200 * β * γ ^ 3 + 2833 / 86486400 * δ * γ ^ 3 + 101 / 4717440 * A₅ * A₆ ^ 2 +
        101 / 2358720 * A₅ * A₆ * β + 101 / 4717440 * A₅ * β ^ 2 + 3 / 20020 * A₄ * A₅ * δ +
        109553 / 77837760 * A₅ * A₆ * δ + 3019 / 2223936 * A₅ * β * δ +
        5351089 / 778377600 * A₅ * δ ^ 2 + 223 / 7862400 * A₅ ^ 2 * γ +
        379 / 5896800 * A₄ * A₆ * γ + 2699 / 8845200 * A₆ ^ 2 * γ + 379 / 5896800 * A₄ * β * γ +
        10417 / 17690400 * A₆ * β * γ + 239 / 842400 * β ^ 2 * γ +
        120619 / 64864800 * A₄ * δ * γ + 1405627 / 194594400 * A₆ * δ * γ +
        1329 / 200200 * β * δ * γ + 109783 / 5896800 * δ ^ 2 * γ +
        13613 / 35380800 * A₅ * γ ^ 2 + 443 / 655200 * γ ^ 3 + 31 / 9360 * A₄ * A₅ +
        11261 / 737100 * A₅ * A₆ + 1049 / 73710 * A₅ * β + 138991 / 1247400 * A₅ * δ +
        33107 / 1474200 * A₄ * γ + 2777 / 54600 * A₆ * γ + 259 / 5850 * β * γ +
        41101 / 225225 * δ * γ + 55007 / 245700 * A₅ + 3 / 13 * γ := by
  rw [ddchCoeff_thirteen_eq_printed_add, ddchPrintedCoeff_thirteen]; ring

/-- Explicit repaired closed-form formula for `b_14`. -/
theorem ddchCoeff_fourteen (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchCoeff β γ δ A₄ A₅ A₆ 1 0 14 =
      1 / 87178291200 * δ ^ 7 + 23 / 6227020800 * A₆ * δ ^ 5 + 23 / 6227020800 * β * δ ^ 5 +
        1 / 83026944 * δ ^ 6 + 1 / 155675520 * δ ^ 4 * γ ^ 2 +
        643 / 3113510400 * A₆ ^ 2 * δ ^ 3 + 643 / 1556755200 * A₆ * β * δ ^ 3 +
        643 / 3113510400 * β ^ 2 * δ ^ 3 + 113 / 518918400 * A₄ * δ ^ 4 +
        53 / 24710400 * A₆ * δ ^ 4 + 1613 / 778377600 * β * δ ^ 4 + 2363 / 622702080 * δ ^ 5 +
        71 / 148262400 * A₅ * δ ^ 3 * γ + 629 / 1556755200 * A₆ * δ ^ 2 * γ ^ 2 +
        629 / 1556755200 * β * δ ^ 2 * γ ^ 2 + 751 / 259459200 * δ ^ 3 * γ ^ 2 +
        1 / 23950080 * δ * γ ^ 4 + 4867 / 3632428800 * A₆ ^ 3 * δ +
        4867 / 1210809600 * A₆ ^ 2 * β * δ + 4867 / 1210809600 * A₆ * β ^ 2 * δ +
        4867 / 3632428800 * β ^ 3 * δ + 479 / 100900800 * A₅ ^ 2 * δ ^ 2 +
        857 / 82555200 * A₄ * A₆ * δ ^ 2 + 185461 / 3632428800 * A₆ ^ 2 * δ ^ 2 +
        857 / 82555200 * A₄ * β * δ ^ 2 + 537529 / 5448643200 * A₆ * β * δ ^ 2 +
        20747 / 435891456 * β ^ 2 * δ ^ 2 + 11519 / 151351200 * A₄ * δ ^ 3 +
        3578287 / 10897286400 * A₆ * δ ^ 3 + 3315787 / 10897286400 * β * δ ^ 3 +
        74447 / 172972800 * δ ^ 4 + 11813 / 1210809600 * A₅ * A₆ * δ * γ +
        11813 / 1210809600 * A₅ * β * δ * γ + 1302641 / 10897286400 * A₅ * δ ^ 2 * γ +
        1951 / 1816214400 * A₆ ^ 2 * γ ^ 2 + 1951 / 908107200 * A₆ * β * γ ^ 2 +
        1951 / 1816214400 * β ^ 2 * γ ^ 2 + 1 / 155232 * A₄ * δ * γ ^ 2 +
        340997 / 5448643200 * A₆ * δ * γ ^ 2 + 329297 / 5448643200 * β * δ * γ ^ 2 +
        868991 / 2724321600 * δ ^ 2 * γ ^ 2 + 5 / 5588352 * A₅ * γ ^ 3 + 41 / 13970880 * γ ^ 4 +
        1 / 75600 * A₅ ^ 2 * A₆ + 421 / 27518400 * A₄ * A₆ ^ 2 + 12553 / 227026800 * A₆ ^ 3 +
        1 / 75600 * A₅ ^ 2 * β + 421 / 13759200 * A₄ * A₆ * β + 29201 / 181621440 * A₆ ^ 2 * β +
        421 / 27518400 * A₄ * β ^ 2 + 70687 / 454053600 * A₆ * β ^ 2 +
        45581 / 908107200 * β ^ 3 + 271 / 5045040 * A₄ ^ 2 * δ + 1429 / 2837835 * A₅ ^ 2 * δ +
        253007 / 227026800 * A₄ * A₆ * δ + 1663993 / 681080400 * A₆ ^ 2 * δ +
        244877 / 227026800 * A₄ * β * δ + 294089 / 64864800 * A₆ * β * δ +
        2856013 / 1362160800 * β ^ 2 * δ + 37289 / 6177600 * A₄ * δ ^ 2 +
        1019 / 68796 * A₆ * δ ^ 2 + 35468519 / 2724321600 * β * δ ^ 2 +
        11459291 / 681080400 * δ ^ 3 + 821 / 20180160 * A₄ * A₅ * γ +
        32663 / 75675600 * A₅ * A₆ * γ + 126547 / 302702400 * A₅ * β * γ +
        3977549 / 681080400 * A₅ * δ * γ + 3089 / 10090080 * A₄ * γ ^ 2 +
        1943 / 1455300 * A₆ * γ ^ 2 + 17039 / 13759200 * β * γ ^ 2 +
        68429 / 7567560 * δ * γ ^ 2 + 1007 / 840840 * A₄ ^ 2 + 103769 / 18918900 * A₅ ^ 2 +
        2669 / 210210 * A₄ * A₆ + 245209 / 14189175 * A₆ ^ 2 + 16727 / 1401400 * A₄ * β +
        1164743 / 37837800 * A₆ * β + 1546243 / 113513400 * β ^ 2 + 101293 / 945945 * A₄ * δ +
        3072701 / 18918900 * A₆ * δ + 15106537 / 113513400 * β * δ + 2080171 / 11351340 * δ ^ 2 +
        624971 / 14189175 * A₅ * γ + 28577 / 630630 * γ ^ 2 + 1106561 / 4729725 * A₄ +
        10756 / 45045 * A₆ + 113623 / 630630 * β + 100846 / 315315 * δ := by
  rw [ddchCoeff_fourteen_eq_printed_add, ddchPrintedCoeff_fourteen]; ring

/-- Reduction to `dchCoeff` when `A₄ = A₅ = A₆ = 0` (`L526–542` vs `L549–581`) for all
`k ≤ 14`. -/
theorem ddchCoeff_zero_A4_A5_A6_eq_dchCoeff (β γ δ : 𝕜) {k : ℕ} (hk : k ≤ 14) :
    ddchPrintedCoeff β γ δ 0 0 0 k = dchCoeff (0 : 𝕜) β γ δ 1 0 k := by
  rw [← ddchCoeff_of_A4_A5_A6_eq_zero]
  match k with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hm : m < 13 := by omega
    have h := ddchCoeff_eq_printed_add_deltaB β γ δ (0 : 𝕜) 0 0 ⟨m, hm⟩
    simp only [ddchDeltaB_zero_A4, add_zero] at h
    exact h.symm

end RepairedVerification

end RepairedCoefficients

/-! ### 3. Source-Erratum Discrepancy Witnesses -/

section DiscrepancyWitnesses

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Source-erratum counterexample (`L326` vs `L549`)**: at `A₄ = A₅ = A₆ = 0, β = γ = 0, δ = 2`,
the printed swapped initial values `(b₀, b₁) = (0, 1)` yield `b₂ = 0 ≠ 1`, whereas
`(b₀, b₁) = (1, 0)` gives `b₂ = 2 / 2`. -/
theorem ddch_init_zero_one_discrepancy :
    ddchCoeff (0 : 𝕜) 0 2 0 0 0 0 1 2 = 0 ∧
      ddchCoeff (0 : 𝕜) 0 2 0 0 0 0 1 2 ≠ (2 : 𝕜) / 2 ∧
      ddchCoeff (0 : 𝕜) 0 2 0 0 0 1 0 2 = (2 : 𝕜) / 2 := by
  simp only [ddchCoeff_of_A4_A5_A6_eq_zero]
  exact dch_init_zero_one_discrepancy

/-- Whenever `A₄ ≠ 0`, `ddchPrintedMatrix13` differs from `ddchMatrix13` at rows `8, 10, 12`,
column `0`. -/
theorem ddchPrintedMatrix13_ne_true_of_A4_ne_zero (β γ δ : 𝕜) {A₄ : 𝕜} (hA₄ : A₄ ≠ 0)
    (A₅ A₆ : 𝕜) :
    ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ 8 0 ≠ ddchMatrix13 β γ δ A₄ A₅ A₆ 8 0 ∧
      ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ 10 0 ≠ ddchMatrix13 β γ δ A₄ A₅ A₆ 10 0 ∧
      ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ 12 0 ≠ ddchMatrix13 β γ δ A₄ A₅ A₆ 12 0 ∧
      ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ ≠ ddchMatrix13 β γ δ A₄ A₅ A₆ := by
  have h8 : ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ 8 0 ≠ ddchMatrix13 β γ δ A₄ A₅ A₆ 8 0 := by
    intro h
    rw [ddchPrintedMatrix13_apply, ddchMatrix13_apply] at h
    norm_num at h
    exact hA₄ (by linear_combination -3 * h)
  have h10 : ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ 10 0 ≠ ddchMatrix13 β γ δ A₄ A₅ A₆ 10 0 := by
    intro h
    rw [ddchPrintedMatrix13_apply, ddchMatrix13_apply] at h
    norm_num at h
    exact hA₄ h
  have h12 : ddchPrintedMatrix13 β γ δ A₄ A₅ A₆ 12 0 ≠ ddchMatrix13 β γ δ A₄ A₅ A₆ 12 0 := by
    intro h
    rw [ddchPrintedMatrix13_apply, ddchMatrix13_apply] at h
    norm_num at h
    exact hA₄ h
  refine ⟨h8, h10, h12, fun heq ↦ h8 (congrFun (congrFun heq 8) 0)⟩

/-- Whenever `A₄ ≠ 0`, `ddchPrintedRhs13` differs from `ddchRhs13` at rows `6, 8, 10, 12`. -/
theorem ddchPrintedRhs13_ne_true_of_A4_ne_zero (β γ δ : 𝕜) {A₄ : 𝕜} (hA₄ : A₄ ≠ 0)
    (A₅ A₆ : 𝕜) :
    ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 6 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 6 ∧
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 8 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 8 ∧
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 10 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 10 ∧
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 12 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 12 ∧
      ddchPrintedRhs13 β γ δ A₄ A₅ A₆ ≠ ddchRhs13 β γ δ A₄ A₅ A₆ := by
  have hsub := fun i ↦ ddchRhs13_sub_printedRhs13 β γ δ A₄ A₅ A₆ i
  have h6 : ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 6 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 6 := by
    intro h
    have hs := hsub 6
    rw [← h, sub_self] at hs
    norm_num at hs
    exact hA₄ hs
  have h8 : ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 8 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 8 := by
    intro h
    have hs := hsub 8
    rw [← h, sub_self] at hs
    norm_num at hs
    exact hA₄ hs
  have h10 : ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 10 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 10 := by
    intro h
    have hs := hsub 10
    rw [← h, sub_self] at hs
    norm_num at hs
    exact hA₄ hs
  have h12 : ddchPrintedRhs13 β γ δ A₄ A₅ A₆ 12 ≠ ddchRhs13 β γ δ A₄ A₅ A₆ 12 := by
    intro h
    have hs := hsub 12
    rw [← h, sub_self] at hs
    norm_num at hs
    exact hA₄ hs
  refine ⟨h6, h8, h10, h12, fun heq ↦ h6 (congrFun heq 6)⟩

/-- **Source-erratum counterexample (`L481–486`)**: for physical NGK parameters
`(a, c₂, ω, q, μ, m₁, m₂, lam) = (1, 1, 1, 0, 0, 0, 0, 0)` (giving `A₄ = -1 ≠ 0`),
`ddchPrintedMatrix13` strictly differs from `ddchMatrix13` at rows `8, 10, 12`, column `0`. -/
theorem ddchPrintedMatrix13_ne_true_witness :
    let A₁ := ngkDDCHA₁ 1 0 0 0
    let A₂ := ngkDDCHA₂ 1 0 0 1
    let A₃ := ngkDDCHA₃ 0
    let A₄ := ngkDDCHA₄ 1 1 1
    let A₅ := ngkDDCHA₅ 1 1 0 1
    let A₆ := ngkDDCHA₆ 1 1 0 0 1
    ddchPrintedMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ 8 0 ≠ ddchMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ 8 0 ∧
      ddchPrintedMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ 10 0 ≠ ddchMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ 10 0 ∧
      ddchPrintedMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ 12 0 ≠ ddchMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ 12 0 ∧
      ddchPrintedMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ ≠ ddchMatrix13 A₁ A₂ A₃ A₄ A₅ A₆ := by
  dsimp only
  have hA4 : ngkDDCHA₄ 1 1 1 = -1 := by rw [ngkDDCHA₄_def]; norm_num
  rw [hA4]
  exact ddchPrintedMatrix13_ne_true_of_A4_ne_zero _ _ _ (by norm_num) _ _

/-- **Source-erratum counterexample (`L513–520`)**: for physical NGK parameters
`(a, c₂, ω, q, μ, m₁, m₂, lam) = (1, 1, 1, 0, 0, 0, 0, 0)` (`A₄ = -1 ≠ 0`),
`ddchPrintedRhs13` strictly differs from `ddchRhs13` at entries `6, 8, 10, 12`. -/
theorem ddchPrintedRhs13_ne_true_witness :
    let A₁ := ngkDDCHA₁ 1 0 0 0
    let A₂ := ngkDDCHA₂ 1 0 0 1
    let A₃ := ngkDDCHA₃ 0
    let A₄ := ngkDDCHA₄ 1 1 1
    let A₅ := ngkDDCHA₅ 1 1 0 1
    let A₆ := ngkDDCHA₆ 1 1 0 0 1
    ddchPrintedRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 6 ≠ ddchRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 6 ∧
      ddchPrintedRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 8 ≠ ddchRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 8 ∧
      ddchPrintedRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 10 ≠ ddchRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 10 ∧
      ddchPrintedRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 12 ≠ ddchRhs13 A₁ A₂ A₃ A₄ A₅ A₆ 12 ∧
      ddchPrintedRhs13 A₁ A₂ A₃ A₄ A₅ A₆ ≠ ddchRhs13 A₁ A₂ A₃ A₄ A₅ A₆ := by
  dsimp only
  have hA4 : ngkDDCHA₄ 1 1 1 = -1 := by rw [ngkDDCHA₄_def]; norm_num
  rw [hA4]
  exact ddchPrintedRhs13_ne_true_of_A4_ne_zero _ _ _ (by norm_num) _ _

/-- **Source-erratum counterexample (`L552–581`)**: for physical NGK parameters
`(a, c₂, ω, q, μ, m₁, m₂, lam) = (1, 1, 1, 0, 0, 1, 1, 1)`
(giving `(A₁, A₂, A₃, A₄, A₅, A₆) = (1, -1, 1, -1, -3, -3)`), all six printed Appendix A
coefficients `b₈, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄` strictly differ from the true coefficients
`ddchCoeff`. -/
theorem ddchPrintedCoeffs_ne_true_witness :
    let A₁ := ngkDDCHA₁ 1 1 1 1
    let A₂ := ngkDDCHA₂ 1 0 0 1
    let A₃ := ngkDDCHA₃ 1
    let A₄ := ngkDDCHA₄ 1 1 1
    let A₅ := ngkDDCHA₅ 1 1 0 1
    let A₆ := ngkDDCHA₆ 1 1 0 0 1
    ddchPrintedCoeff A₁ A₂ A₃ A₄ A₅ A₆ 8 ≠ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ 1 0 8 ∧
      ddchPrintedCoeff A₁ A₂ A₃ A₄ A₅ A₆ 10 ≠ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ 1 0 10 ∧
      ddchPrintedCoeff A₁ A₂ A₃ A₄ A₅ A₆ 11 ≠ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ 1 0 11 ∧
      ddchPrintedCoeff A₁ A₂ A₃ A₄ A₅ A₆ 12 ≠ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ 1 0 12 ∧
      ddchPrintedCoeff A₁ A₂ A₃ A₄ A₅ A₆ 13 ≠ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ 1 0 13 ∧
      ddchPrintedCoeff A₁ A₂ A₃ A₄ A₅ A₆ 14 ≠ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ 1 0 14 := by
  dsimp only
  have h1 : ngkDDCHA₁ 1 1 1 1 = 1 := by rw [ngkDDCHA₁_def]; norm_num
  have h2 : ngkDDCHA₂ 1 0 0 1 = -1 := by rw [ngkDDCHA₂_def]; norm_num
  have h3 : ngkDDCHA₃ 1 = 1 := by rw [ngkDDCHA₃_def]
  have h4 : ngkDDCHA₄ 1 1 1 = -1 := by rw [ngkDDCHA₄_def]; norm_num
  have h5 : ngkDDCHA₅ 1 1 0 1 = -3 := by rw [ngkDDCHA₅_def]; norm_num
  have h6 : ngkDDCHA₆ 1 1 0 0 1 = -3 := by rw [ngkDDCHA₆_def]; norm_num
  rw [h1, h2, h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ddchCoeff_eight_eq_printed_add]
    intro h
    have : (-1 : ℝ) / 168 = 0 := by linarith
    norm_num at this
  · rw [ddchCoeff_ten_eq_printed_add]
    intro h
    have : (29 / 15120 : ℝ) * (-1) * 1 + (443 / 28350 : ℝ) * (-1) = 0 := by linarith
    norm_num at this
  · rw [ddchCoeff_eleven_eq_printed_add]
    intro h
    have : (31 / 55440 : ℝ) * (-1) * (-1) = 0 := by linarith
    norm_num at this
  · rw [ddchCoeff_twelve_eq_printed_add]
    intro h
    have : (17 / 66528 : ℝ) * (-1) * (-3) + (17 / 66528 : ℝ) * (-1) * 1 +
        (239 / 1995840 : ℝ) * (-1) * 1 ^ 2 + (98237 / 14968800 : ℝ) * (-1) * 1 +
        (373 / 13365 : ℝ) * (-1) = 0 := by linarith
    norm_num at this
  · rw [ddchCoeff_thirteen_eq_printed_add]
    intro h
    have : (19 / 131040 : ℝ) * (-1) * (-3) + (113 / 1297296 : ℝ) * (-1) * 1 * (-1) +
        (9383 / 4422600 : ℝ) * (-1) * (-1) = 0 := by linarith
    norm_num at this
  · rw [ddchCoeff_fourteen_eq_printed_add]
    intro h
    have : (43 / 458640 : ℝ) * (-1) ^ 2 + (2879 / 60540480 : ℝ) * (-1) * (-3) * 1 +
        (121811 / 113513400 : ℝ) * (-1) * (-3) + (2879 / 60540480 : ℝ) * (-1) * 1 * 1 +
        (236527 / 227026800 : ℝ) * (-1) * 1 + (1163 / 363242880 : ℝ) * (-1) * 1 ^ 3 +
        (1419347 / 2724321600 : ℝ) * (-1) * 1 ^ 2 + (2498 / 173745 : ℝ) * (-1) * 1 +
        (401 / 30270240 : ℝ) * (-1) * (-1) ^ 2 + (45712 / 1091475 : ℝ) * (-1) = 0 := by linarith
    norm_num at this

end DiscrepancyWitnesses

end Papers.arxiv_2405_16986
