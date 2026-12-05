module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12199.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Percolation Game Polynomial Bounds and Parameter Regimes

Real-algebraic polynomial identities, parameter-regime disjointness, simplified sub-regime
implications, and step-by-step pushforward coefficient bounds for the three-parameter generalized
percolation game on $\mathbb{Z}^2$ (`arXiv:2405.12199`, Sections 1, 2, and 8).

## Main declarations

- `Papers.«arxiv-2405.12199».genWtCoeffLD`, `Papers.«arxiv-2405.12199».genWtCoeffLDW`,
  `Papers.«arxiv-2405.12199».genWtCoeffLDL`, `Papers.«arxiv-2405.12199».genWtPolyLWD`,
  `Papers.«arxiv-2405.12199».genWtCoeffLWDSub`: weight-function polynomial coefficients for $w_1$.
- `Papers.«arxiv-2405.12199».genRhsCoeffWD`, `Papers.«arxiv-2405.12199».genRhsCoeffDD`,
  `Papers.«arxiv-2405.12199».genRhsCoeffWLD`: dissipation coefficients in the final generalized
  weight inequality `(8.10)` and their strict/non-strict positivity on $[0, 1/50]^3$.
- `Papers.«arxiv-2405.12199».genRegime_disjoint_12`–
  `Papers.«arxiv-2405.12199».genRegime_disjoint_34`:
  pairwise mutual exclusivity of `GenRegime1`–`GenRegime4` on $[0, 1/50]^3$.
- `Papers.«arxiv-2405.12199».genSimplifiedSubregime1`,
  `Papers.«arxiv-2405.12199».genSimplifiedSubregime2`,
  `Papers.«arxiv-2405.12199».genEqualParamRay`,
  `Papers.«arxiv-2405.12199».genZeroEdgeTrap_regime`: simplified sub-regimes, equal-parameter ray,
  and $r = 0$ site-percolation specialization.

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{sec:intro}`, `\label{thm:three-parameter}`, `\label{subsec:final_wt_fn_generalized}`,
  `\label{sec:generalized_wt_fn_steps}`.
-/

@[expose] public section

namespace Papers.arxiv_2405_12199

/-! ### 1. Generalized Weight Coefficients and Sign Bounds -/

/-- Generalized weight-function coefficient of $\mu(LD)$ in the adjusted weight $w_1$. -/
def genWtCoeffLD (p q r : ℝ) : ℝ :=
  4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q)

theorem genWtCoeffLD_def (p q r : ℝ) :
    genWtCoeffLD p q r = 4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q) :=
  rfl

/-- Generalized weight-function coefficient of $\mu(LDW)$ in the adjusted weight $w_1$. -/
def genWtCoeffLDW (p q r : ℝ) : ℝ :=
  (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3)

theorem genWtCoeffLDW_def (p q r : ℝ) :
    genWtCoeffLDW p q r =
      (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) :=
  rfl

/-- Generalized weight-function coefficient of $\mu(LDL)$ in the adjusted weight $w_1$. -/
def genWtCoeffLDL (p q r : ℝ) : ℝ :=
  (1 - p - q) * (1 - r) * (-1 + p + q + r ^ 2 + 2 * q * r)

theorem genWtCoeffLDL_def (p q r : ℝ) :
    genWtCoeffLDL p q r = (1 - p - q) * (1 - r) * (-1 + p + q + r ^ 2 + 2 * q * r) :=
  rfl

/-- Inner polynomial factor appearing in the $\mu(LWD)$ weight adjustment of $w_1$. -/
def genWtPolyLWD (p q r : ℝ) : ℝ :=
  3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r + 3 * p * q * r
    + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r - 5 * p * q * r ^ 2
    - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2

theorem genWtPolyLWD_def (p q r : ℝ) :
    genWtPolyLWD p q r =
      3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r + 3 * p * q * r
        + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r - 5 * p * q * r ^ 2
        - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2 :=
  rfl

/-- Subtracted $\mu(LWD)$ coefficient in the generalized weight function $w_1$. -/
def genWtCoeffLWDSub (p q r : ℝ) : ℝ :=
  2 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)

theorem genWtCoeffLWDSub_def (p q r : ℝ) :
    genWtCoeffLWDSub p q r = 2 - genWtPolyLWD p q r * (1 - p - q) * (1 - r) :=
  rfl

/-- Subtracted dissipation coefficient of $\mu(WD) - \mu(WWWD) - \mu(DWDD) - \mu(LWD)$ in
`(8.10)`. -/
def genRhsCoeffWD (p q r : ℝ) : ℝ :=
  2 - (1 - p - q) * (1 - r) *
    (2 + 2 * p + q + r - q ^ 2 - r ^ 2 - 3 * q * r + p * q + 2 * q ^ 2 * r + 2 * q * r ^ 2
      + p * q * r + 2 * p * r ^ 2 - p ^ 2 * r - 2 * p * q * r ^ 2 - p ^ 2 * r ^ 2 - q ^ 2 * r ^ 2)

theorem genRhsCoeffWD_def (p q r : ℝ) :
    genRhsCoeffWD p q r =
      2 - (1 - p - q) * (1 - r) *
        (2 + 2 * p + q + r - q ^ 2 - r ^ 2 - 3 * q * r + p * q + 2 * q ^ 2 * r + 2 * q * r ^ 2
          + p * q * r + 2 * p * r ^ 2 - p ^ 2 * r - 2 * p * q * r ^ 2 - p ^ 2 * r ^ 2
          - q ^ 2 * r ^ 2) :=
  rfl

/-- Subtracted dissipation coefficient of $\mu(DD)$ in `(8.10)`. -/
def genRhsCoeffDD (p q r : ℝ) : ℝ :=
  1 - (1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r) *
    (1 - p - q) * (1 - r) * (1 + r)

theorem genRhsCoeffDD_def (p q r : ℝ) :
    genRhsCoeffDD p q r =
      1 - (1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r) *
        (1 - p - q) * (1 - r) * (1 + r) :=
  rfl

/-- Subtracted dissipation coefficient of $\mu(WLD)$ and $\mu(DLD)$ in `(8.10)`. -/
def genRhsCoeffWLD (p q r : ℝ) : ℝ :=
  r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2

theorem genRhsCoeffWLD_def (p q r : ℝ) :
    genRhsCoeffWLD p q r = r ^ 2 * (1 - r) ^ 2 * (1 - p - q) ^ 2 :=
  rfl

private lemma with_slack50 {P : Prop} {p q r : ℝ}
    (hp1 : p ≤ 1 / 50) (hq1 : q ≤ 1 / 50) (hr1 : r ≤ 1 / 50)
    (h : ∀ up uq ur : ℝ, 0 ≤ up → 0 ≤ uq → 0 ≤ ur →
      up = 1 / 50 - p → uq = 1 / 50 - q → ur = 1 / 50 - r → P) : P :=
  h (1 / 50 - p) (1 / 50 - q) (1 / 50 - r)
    (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr1) rfl rfl rfl

/-- Non-negativity of `genRhsCoeffWD` on $[0, 1/50]^3$. -/
theorem genRhsCoeffWD_nonneg {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    0 ≤ genRhsCoeffWD p q r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genRhsCoeffWD_def]
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      2 - (1 - p - q) * (1 - r) *
          (2 + 2 * p + q + r - q ^ 2 - r ^ 2 - 3 * q * r + p * q + 2 * q ^ 2 * r + 2 * q * r ^ 2
            + p * q * r + 2 * p * r ^ 2 - p ^ 2 * r - 2 * p * q * r ^ 2 - p ^ 2 * r ^ 2
            - q ^ 2 * r ^ 2) =
        r ^ 2 * (4 * up + ur) + q * r * (6 * up + 7 * uq + 7 * ur) + q ^ 2 * uq
          + q ^ 2 * r ^ 2 * (3 * uq + 3 * ur) + p * r ^ 3 * 3 * up
          + p * q * r ^ 2 * (3 * up + 6 * uq + 6 * ur) + p ^ 2 * (51 / 50) * ur
          + p ^ 2 * r * up + p ^ 2 * q * ur + r + (19 / 10) * r ^ 2 + q + (13 / 5) * q * r
          + 3 * q * r ^ 3 + (99 / 50) * q ^ 2 + (197 / 25) * q ^ 2 * r ^ 2 + 3 * q ^ 3 * r
          + q ^ 3 * r ^ 3 + p * r + (147 / 50) * p * r ^ 3 + 2 * p * q
          + (97 / 10) * p * q * r ^ 2 + 3 * p * q ^ 2 * r + 3 * p * q ^ 2 * r ^ 3
          + (4949 / 2500) * p ^ 2 + 2 * p ^ 2 * r ^ 2 + (49 / 50) * p ^ 2 * q
          + 3 * p ^ 2 * q * r ^ 3 + p ^ 3 * r ^ 3 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-- Non-negativity of `genRhsCoeffWLD` for all real parameters. -/
theorem genRhsCoeffWLD_nonneg (p q r : ℝ) : 0 ≤ genRhsCoeffWLD p q r := by
  rw [genRhsCoeffWLD_def]; positivity

/-- Non-positivity of `genWtCoeffLDW` on $[0, 1/50]^3$. -/
theorem genWtCoeffLDW_nonpos {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    genWtCoeffLDW p q r ≤ 0 := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genWtCoeffLDW_def]
  have h1 : 0 ≤ 1 - p - q := by linarith
  have h2 : 0 ≤ 1 - r := by linarith
  have h3 : 0 ≤ 2 - r - 3 * p - 3 * q - r ^ 2 := by nlinarith
  have h4 : -2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3 =
      -(r * (2 - r - 3 * p - 3 * q - r ^ 2)) := by ring
  rw [h4]
  have h5 : 0 ≤ (1 - p - q) * (1 - r) * (r * (2 - r - 3 * p - 3 * q - r ^ 2)) := by positivity
  linarith

/-- Non-positivity of `genWtCoeffLDL` on $[0, 1/50]^3$. -/
theorem genWtCoeffLDL_nonpos {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    genWtCoeffLDL p q r ≤ 0 := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genWtCoeffLDL_def]
  have h1 : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h3 : -1 + p + q + r ^ 2 + 2 * q * r ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos h1 h3

/-- Non-positivity of `genWtCoeffLD` under `GenUniversalCond p q r`. -/
theorem genWtCoeffLD_nonpos_of_univ {p q r : ℝ} (huniv : GenUniversalCond p q r) :
    genWtCoeffLD p q r ≤ 0 := by
  rw [genUniversalCond_def] at huniv
  rw [genWtCoeffLD_def]; linarith

/-- Strict positivity of `genRhsCoeffDD` on $[0, 1/50]^3$ whenever $p + q + r > 0$ and
`GenUniversalCond p q r` holds. -/
theorem genRhsCoeffDD_pos_of_univ {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpos : 0 < p + q + r) (huniv : GenUniversalCond p q r) :
    0 < genRhsCoeffDD p q r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genUniversalCond_def] at huniv
  rw [genRhsCoeffDD_def]
  have hexp :
      1 - (1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r) *
          (1 - p - q) * (1 - r) * (1 + r) =
        p ^ 3 * r ^ 3 + p ^ 2 * q * (1 - r - r ^ 2 + r ^ 3)
          + p ^ 2 * r * (2 - r - 2 * r ^ 2 - p) + p * q ^ 2 * r * (1 - r ^ 2)
          + p * r ^ 3 + 2 * q ^ 2 * r ^ 3 + q ^ 3 * r * (1 + r - r ^ 2)
          + q * r * (1 - p * r - 2 * q - r ^ 2 - 2 * q * r)
          + q ^ 2 * (1 - q) + p * (p + q - r) + q ^ 2 + r ^ 2 := by ring
  rw [hexp]
  have hc1 : 0 ≤ 1 - r - r ^ 2 + r ^ 3 := by nlinarith
  have hc2 : 0 ≤ 2 - r - 2 * r ^ 2 - p := by nlinarith
  have hc3 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hc4 : 0 ≤ 1 + r - r ^ 2 := by nlinarith
  have hc5 : 0 ≤ 1 - p * r - 2 * q - r ^ 2 - 2 * q * r := by nlinarith
  have hc6 : 0 ≤ 1 - q := by linarith
  have hpqr : r * (1 - 3 * r - 3 * p / 2 - 3 * q) + (p + q) ^ 2 / 2 ≤ p + q - r := by linarith
  have hc7 : 0 ≤ 1 - 3 * r - 3 * p / 2 - 3 * q := by linarith
  have hpqr_nn : 0 ≤ p + q - r := by
    have h0 : 0 ≤ r * (1 - 3 * r - 3 * p / 2 - 3 * q) + (p + q) ^ 2 / 2 := by positivity
    linarith
  have hmain : 0 < p * (p + q - r) + q ^ 2 + r ^ 2 := by
    by_cases hqr : q = 0 ∧ r = 0
    · rcases hqr with ⟨hqz, hrz⟩
      subst hqz; subst hrz
      have hp_pos : 0 < p := by linarith
      nlinarith
    · have hq2r2 : 0 < q ^ 2 + r ^ 2 := by
        rcases not_and_or.mp hqr with hq_ne | hr_ne
        · have hq_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
          positivity
        · have hr_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
          positivity
      have hp_term : 0 ≤ p * (p + q - r) := mul_nonneg hp0 hpqr_nn
      linarith
  have hrest : 0 ≤ p ^ 3 * r ^ 3 + p ^ 2 * q * (1 - r - r ^ 2 + r ^ 3)
      + p ^ 2 * r * (2 - r - 2 * r ^ 2 - p) + p * q ^ 2 * r * (1 - r ^ 2)
      + p * r ^ 3 + 2 * q ^ 2 * r ^ 3 + q ^ 3 * r * (1 + r - r ^ 2)
      + q * r * (1 - p * r - 2 * q - r ^ 2 - 2 * q * r) + q ^ 2 * (1 - q) := by positivity
  linarith

/-- Non-negativity of $3 - \mathrm{genWtPolyLWD}(p,q,r)(1 - p - q)(1 - r)$ on $[0, 1/50]^3$. -/
theorem three_sub_genWtPolyLWD_nonneg {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    0 ≤ 3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genWtPolyLWD_def]
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
          + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
          - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
          (1 - p - q) * (1 - r) =
        r * 2 * up + r ^ 2 * (7 * up + 2 * ur) + q * r * (7 * up + 12 * uq + 12 * ur)
          + q ^ 2 * 2 * uq + q ^ 2 * r ^ 2 * (6 * uq + 6 * ur) + p * r ^ 3 * 8 * up
          + p * q * r ^ 2 * (9 * up + 14 * uq + 14 * ur) + p ^ 2 * r * (2 * up + uq)
          + p ^ 2 * r ^ 2 * up + (49 / 25) * r + (141 / 50) * r ^ 2 + 2 * q
          + (169 / 50) * q * r + 6 * q * r ^ 3 + (74 / 25) * q ^ 2
          + (369 / 25) * q ^ 2 * r ^ 2 + 6 * q ^ 3 * r + 2 * q ^ 3 * r ^ 3 + 2 * p
          + (171 / 25) * p * r ^ 3 + (1013 / 50) * p * q * r ^ 2 + 7 * p * q ^ 2 * r
          + 7 * p * q ^ 2 * r ^ 3 + p ^ 2 + (97 / 50) * p ^ 2 * r + (249 / 50) * p ^ 2 * r ^ 2
          + 2 * p ^ 2 * q + 8 * p ^ 2 * q * r ^ 3 + 3 * p ^ 3 * r ^ 3 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-- Algebraic link between `w₀`'s $+\mu(LWD)$ term and `w₁`'s $-\mathrm{genWtCoeffLWDSub}\,\mu(LWD)$
term (`(8.9)` vs `(8.70)`). -/
theorem one_sub_three_sub_genWtPolyLWD_eq (p q r : ℝ) :
    1 - (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) = -genWtCoeffLWDSub p q r := by
  rw [genWtCoeffLWDSub_def]; ring

/-! ### 2. Step-by-Step Generalized Weight Inequality Bounds -/

/-- Dominant cylinder coefficient comparison in the bound for $A_1$ on $[0, 1/50]^3$. -/
theorem bound_A1_max {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r ^ 2)) ≤
      (1 - p) * (p + (1 - p - q) * (1 - r)) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  have h_id :
      (1 - p) * (p + (1 - p - q) * (1 - r)) -
          (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r ^ 2)) =
        (1 - p - q) * (1 - r) * (p + (1 - p - q) * (1 - r - r ^ 2) - q * r) := by ring
  have h1 : 0 ≤ 1 - p - q := by linarith
  have h2 : 0 ≤ 1 - r := by linarith
  have h3 : 0 ≤ p + (1 - p - q) * (1 - r - r ^ 2) - q * r := by nlinarith
  have h4 : 0 ≤ (1 - p - q) * (1 - r) * (p + (1 - p - q) * (1 - r - r ^ 2) - q * r) := by
    positivity
  linarith

/-- Combined $\mu(DD)$ coefficient identity when absorbing $A_2$ and the $q$-part of $A_8$ and
$A_9$. -/
theorem w0_coeff_DD_bound (p q r : ℝ) :
    -(1 - (1 + p) * (1 - p - q) * (1 - r) * (1 + r))
        + (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) * (1 + r)
        + q * (1 - q - r + p * r + q * r) * (1 - p - q) * (1 - r) * (1 + r) =
      -genRhsCoeffDD p q r := by
  rw [genRhsCoeffDD_def]; ring

/-- Non-negativity of `genRhsCoeffDD` on $[0, 1/50]^3$ without requiring universal conditions. -/
theorem genRhsCoeffDD_nonneg {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    0 ≤ genRhsCoeffDD p q r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genRhsCoeffDD_def]
  let x : ℝ := p + q + r ^ 2 - p * r ^ 2 - q * r ^ 2
  have hx0 : 0 ≤ x := by
    have hx_pos : x = p * (1 - r ^ 2) + q * (1 - r ^ 2) + r ^ 2 := by dsimp [x]; ring
    have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    rw [hx_pos]; positivity
  have h1x : 0 ≤ 1 - x := by
    have hx_eq : 1 - x = (1 - p - q) * (1 - r) * (1 + r) := by dsimp [x]; ring
    have ha : 0 ≤ 1 - p - q := by linarith
    have hb : 0 ≤ 1 - r := by linarith
    have hc : 0 ≤ 1 + r := by linarith
    rw [hx_eq]; positivity
  have h_diff :
      (1 + x + x ^ 2) - (1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r) =
        (p - r) ^ 2 + 2 * q ^ 2 + p * q * (1 - 4 * r ^ 2 + 2 * r ^ 4)
          + q * r * (1 - q + r - 2 * q * r - 2 * r ^ 3 + q * r ^ 3)
          + p * r * (1 + p + r - 2 * p * r - 2 * r ^ 3 + p * r ^ 3) + r ^ 4 := by
    dsimp [x]; ring
  have hd1 : 0 ≤ 1 - 4 * r ^ 2 + 2 * r ^ 4 := by nlinarith [sq_nonneg (r ^ 2)]
  have hd2 : 0 ≤ 1 - q + r - 2 * q * r - 2 * r ^ 3 + q * r ^ 3 := by
    have hq_part : 0 ≤ 1 - q * (1 + 2 * r) := by nlinarith
    have hr_part : 0 ≤ 1 - 2 * r ^ 2 := by nlinarith
    rw [show 1 - q + r - 2 * q * r - 2 * r ^ 3 + q * r ^ 3 =
      (1 - q * (1 + 2 * r)) + r * (1 - 2 * r ^ 2) + q * r ^ 3 by ring]
    positivity
  have hd3 : 0 ≤ 1 + p + r - 2 * p * r - 2 * r ^ 3 + p * r ^ 3 := by
    have hp_part : 0 ≤ 1 - 2 * r := by linarith
    have hr_part : 0 ≤ 1 - 2 * r ^ 2 := by nlinarith
    rw [show 1 + p + r - 2 * p * r - 2 * r ^ 3 + p * r ^ 3 =
      1 + p * (1 - 2 * r) + r * (1 - 2 * r ^ 2) + p * r ^ 3 by ring]
    positivity
  have h_le :
      1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r ≤ 1 + x + x ^ 2 := by
    have h_rhs : 0 ≤ (p - r) ^ 2 + 2 * q ^ 2 + p * q * (1 - 4 * r ^ 2 + 2 * r ^ 4)
        + q * r * (1 - q + r - 2 * q * r - 2 * r ^ 3 + q * r ^ 3)
        + p * r * (1 + p + r - 2 * p * r - 2 * r ^ 3 + p * r ^ 3) + r ^ 4 := by positivity
    linarith
  have h_prod :
      (1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r) * (1 - x) ≤
        (1 + x + x ^ 2) * (1 - x) :=
    mul_le_mul_of_nonneg_right h_le h1x
  have h_assoc :
      (1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r) *
          (1 - p - q) * (1 - r) * (1 + r) =
        (1 + p + q + p * q + p * r - q ^ 2 - q * r - p ^ 2 * r + q ^ 2 * r) * (1 - x) := by
    dsimp [x]; ring
  have hx3 : (1 + x + x ^ 2) * (1 - x) = 1 - x ^ 3 := by ring
  have hx3_nn : 0 ≤ x ^ 3 := by positivity
  rw [h_assoc]; linarith

/-- Upper bound on the combined $\mu(LD)$ coefficient in $w_0(\widehat{G}_{p,q,r}\mu)$ on
$[0, 1/50]^3$. -/
theorem w0_coeff_LD_LDD_bound {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    -(1 - (1 - p - q + 3 * r + p * r - q * r - r ^ 2 + p * r ^ 2 + q * r ^ 2 - r ^ 3
          + p * r ^ 3 + q * r ^ 3) * (1 - p - q) * (1 - r))
        + (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
        + r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) ≤
      genWtCoeffLD p q r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genWtCoeffLD_def]
  suffices h : 0 ≤ (4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q)) -
      (-(1 - (1 - p - q + 3 * r + p * r - q * r - r ^ 2 + p * r ^ 2 + q * r ^ 2 - r ^ 3
            + p * r ^ 3 + q * r ^ 3) * (1 - p - q) * (1 - r))
        + (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
        + r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) by linarith
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      (4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q)) -
          (-(1 - (1 - p - q + 3 * r + p * r - q * r - r ^ 2 + p * r ^ 2 + q * r ^ 2 - r ^ 3
                + p * r ^ 3 + q * r ^ 3) * (1 - p - q) * (1 - r))
            + (1 - p) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
            + r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) =
        r ^ 2 * (1 / 25) * ur + r ^ 3 * 2 * ur + q * r * (4 * uq + (651 / 50) * ur)
          + q * r ^ 2 * ur + q * r ^ 4 * 4 * uq + q ^ 2 * r ^ 2 * uq
          + q ^ 2 * r ^ 3 * (up + uq) + p * r * (5 * uq + 12 * ur)
          + p * r ^ 4 * (4 * up + 8 * uq) + p * q * r ^ 2 * (6 * up + 5 * uq)
          + p ^ 2 * r ^ 2 * (2 * up + 2 * ur) + (1249 / 1250) * r ^ 2
          + (1649 / 2500) * q * r + (123 / 25) * q * r ^ 4 + (349 / 50) * q ^ 2 * r ^ 2
          + (49 / 25) * q ^ 2 * r ^ 3 + q ^ 3 * r + q ^ 3 * r ^ 4 + (33 / 50) * p * r
          + p * r ^ 3 + (119 / 25) * p * r ^ 4 + (739 / 50) * p * q * r ^ 2
          + 3 * p * q ^ 2 * r + 3 * p * q ^ 2 * r ^ 4 + (173 / 25) * p ^ 2 * r ^ 2
          + 2 * p ^ 2 * q * r + p ^ 2 * q * r ^ 3 + 3 * p ^ 2 * q * r ^ 4 + p ^ 3 * r ^ 3
          + p ^ 3 * r ^ 4 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-- Upper bounds on the combined $\mu(LDW)$ and $\mu(LDL)$ coefficients in
$w_0(\widehat{G}_{p,q,r}\mu)$ on $[0, 1/50]^3$. -/
theorem w0_coeff_LDW_LDL_bound {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    -r * (1 - p - q) ^ 2 * (1 - r) ^ 2 + (1 - p) * p * (1 - p - q) * r * (1 - r)
        - r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) ≤
      genWtCoeffLDW p q r ∧
    -(1 - r) ^ 2 * (1 - p - q) ^ 2
        + (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
        - r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) ≤
      genWtCoeffLDL p q r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  refine ⟨?_, ?_⟩
  · rw [genWtCoeffLDW_def]
    suffices h : 0 ≤ (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) -
        (-r * (1 - p - q) ^ 2 * (1 - r) ^ 2 + (1 - p) * p * (1 - p - q) * r * (1 - r)
          - r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) by linarith
    refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
    have h_eq :
        (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) -
            (-r * (1 - p - q) ^ 2 * (1 - r) ^ 2 + (1 - p) * p * (1 - p - q) * r * (1 - r)
              - r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) =
          q * r ^ 2 * 2 * uq + q * r ^ 3 * (2 * up + 2 * uq + 2 * ur) + q ^ 2 * r * uq
            + q ^ 2 * r ^ 4 * uq + p * r ^ 2 * (4 * up + 5 * uq + (1 / 25) * ur)
            + p * r ^ 3 * 2 * ur + p * q * r * 2 * uq + p * q * r ^ 4 * (3 * up + 3 * uq)
            + p ^ 2 * r * (up + 2 * uq) + p ^ 2 * r ^ 4 * up + (24 / 25) * q * r ^ 2
            + (22 / 25) * q * r ^ 3 + (49 / 50) * q ^ 2 * r + (149 / 50) * q ^ 2 * r ^ 4
            + q ^ 3 * r ^ 2 + q ^ 3 * r ^ 3 + (1137 / 625) * p * r ^ 2
            + (24 / 25) * p * q * r + (147 / 25) * p * q * r ^ 4 + 3 * p * q ^ 2 * r ^ 2
            + 2 * p * q ^ 2 * r ^ 3 + (47 / 50) * p ^ 2 * r + (149 / 50) * p ^ 2 * r ^ 4
            + 4 * p ^ 2 * q * r ^ 2 + p ^ 2 * q * r ^ 3 + 2 * p ^ 3 * r ^ 2 := by
      rw [hp_eq, hq_eq, hr_eq]; ring
    rw [h_eq]; positivity
  · rw [genWtCoeffLDL_def]
    suffices h : 0 ≤ (1 - p - q) * (1 - r) * (-1 + p + q + r ^ 2 + 2 * q * r) -
        (-(1 - r) ^ 2 * (1 - p - q) ^ 2
          + (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
          - r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) by linarith
    refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
    have h_eq :
        (1 - p - q) * (1 - r) * (-1 + p + q + r ^ 2 + 2 * q * r) -
            (-(1 - r) ^ 2 * (1 - p - q) ^ 2
              + (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * r * (1 - r)
              - r * (1 - q - r + p * r + q * r) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) =
          q * r ^ 2 * (9 * up + 7 * uq + 3 * ur) + q ^ 2 * r * (3 * up + 2 * uq)
            + q ^ 2 * r ^ 3 * 2 * uq + p * r ^ 2 * (3 * up + 2 * ur) + p * q * r * up
            + p * q * r ^ 3 * 4 * up + p * q ^ 2 * r ^ 2 * 5 * ur + p ^ 2 * r ^ 3 * up
            + (131 / 50) * q * r ^ 2 + (19 / 10) * q ^ 2 * r + (124 / 25) * q ^ 2 * r ^ 3
            + 4 * q ^ 3 * r ^ 2 + (19 / 10) * p * r ^ 2 + (49 / 50) * p * q * r
            + (198 / 25) * p * q * r ^ 3 + (79 / 10) * p * q ^ 2 * r ^ 2
            + (149 / 50) * p ^ 2 * r ^ 3 + 5 * p ^ 2 * q * r ^ 2 + p ^ 3 * r ^ 2 := by
      rw [hp_eq, hq_eq, hr_eq]; ring
    rw [h_eq]; positivity

/-- Exact algebraic combination for the $\mu(LWD)$ coefficient in $w_0(\widehat{G}_{p,q,r}\mu)$
after splitting $\mu(WD)$. -/
theorem w0_coeff_LWD_eq (p q r : ℝ) :
    -genRhsCoeffWD p q r - (1 - (1 - p - q) ^ 2 * (1 - r) ^ 2)
        + (q + (1 - p - q) * r) * (1 - p - q) * (1 - r) * (1 + p - q - r + 2 * p * r + q * r) =
      -(3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) := by
  rw [genRhsCoeffWD_def, genWtPolyLWD_def]; ring

/-- Exact algebraic combination for the $\mu(WD)$ coefficient in $w_0(\widehat{G}_{p,q,r}\mu)$
after incorporating $A_6$ and $A_7$. -/
theorem w0_coeff_WD_eq (p q r : ℝ) :
    -2 * (1 - (1 + p) * (1 - p - q) * (1 - r))
        + (q + (1 - p - q) * r) * (p + (1 - p - q) * (1 - r)) * (1 - p - q) * (1 - r)
        + (q + (1 - p - q) * r) * p * (1 - p - q) * (1 - r) =
      -genRhsCoeffWD p q r := by
  rw [genRhsCoeffWD_def]; ring

/-- Non-positivity of the combined $\mu(DWDD)$ coefficient on $[0, 1/50]^3$. -/
theorem w0_coeff_DWDD_nonpos {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    -genRhsCoeffWD p q r + (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r) ≤ 0 := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genRhsCoeffWD_def]
  suffices h : 0 ≤ -(-(2 - (1 - p - q) * (1 - r) *
      (2 + 2 * p + q + r - q ^ 2 - r ^ 2 - 3 * q * r + p * q + 2 * q ^ 2 * r + 2 * q * r ^ 2
        + p * q * r + 2 * p * r ^ 2 - p ^ 2 * r - 2 * p * q * r ^ 2 - p ^ 2 * r ^ 2
        - q ^ 2 * r ^ 2)) + (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) by linarith
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      -(-(2 - (1 - p - q) * (1 - r) *
            (2 + 2 * p + q + r - q ^ 2 - r ^ 2 - 3 * q * r + p * q + 2 * q ^ 2 * r
              + 2 * q * r ^ 2 + p * q * r + 2 * p * r ^ 2 - p ^ 2 * r - 2 * p * q * r ^ 2
              - p ^ 2 * r ^ 2 - q ^ 2 * r ^ 2))
          + (p * r + q * r - q) * (1 - p - q) ^ 2 * (1 - r) * (1 + r)) =
        r ^ 2 * (4 * up + ur) + q * r * (2 * up + 5 * uq + 8 * ur)
          + q ^ 2 * r ^ 2 * (4 * uq + 5 * ur) + p * r ^ 3 * 5 * up
          + p * q * r ^ 2 * (4 * up + 8 * uq + 10 * ur) + p ^ 2 * r * 2 * up + p ^ 2 * q * 4 * ur
          + r + (19 / 10) * r ^ 2 + 2 * q + (17 / 10) * q * r + 4 * q * r ^ 3
          + (491 / 50) * q ^ 2 * r ^ 2 + 2 * q ^ 3 * r + 2 * q ^ 3 * r ^ 3
          + (39 / 10) * p * r ^ 3 + (289 / 25) * p * q * r ^ 2 + 2 * p * q ^ 2
          + 6 * p * q ^ 2 * r ^ 3 + 2 * p ^ 2 + (24 / 25) * p ^ 2 * r + 2 * p ^ 2 * r ^ 2
          + (48 / 25) * p ^ 2 * q + 6 * p ^ 2 * q * r ^ 3 + 2 * p ^ 3 * r ^ 3 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-- Upper bound on the combined $\mu(WWWD)$ coefficient in $w_0(\widehat{G}_{p,q,r}\mu)$ on
$[0, 1/50]^3$. -/
theorem w0_coeff_WWWD_bound {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    -genRhsCoeffWD p q r + p * (1 - p - q) ^ 2 * (1 - r) ^ 2 ≤
      (1 - p - q) * (1 - r) *
        (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
          + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genRhsCoeffWD_def]
  suffices h : 0 ≤ (1 - p - q) * (1 - r) *
      (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
        + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) -
      (-(2 - (1 - p - q) * (1 - r) *
        (2 + 2 * p + q + r - q ^ 2 - r ^ 2 - 3 * q * r + p * q + 2 * q ^ 2 * r + 2 * q * r ^ 2
          + p * q * r + 2 * p * r ^ 2 - p ^ 2 * r - 2 * p * q * r ^ 2 - p ^ 2 * r ^ 2
          - q ^ 2 * r ^ 2)) + p * (1 - p - q) ^ 2 * (1 - r) ^ 2) by linarith
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      (1 - p - q) * (1 - r) *
          (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
            + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) -
        (-(2 - (1 - p - q) * (1 - r) *
            (2 + 2 * p + q + r - q ^ 2 - r ^ 2 - 3 * q * r + p * q + 2 * q ^ 2 * r
              + 2 * q * r ^ 2 + p * q * r + 2 * p * r ^ 2 - p ^ 2 * r - 2 * p * q * r ^ 2
              - p ^ 2 * r ^ 2 - q ^ 2 * r ^ 2))
          + p * (1 - p - q) ^ 2 * (1 - r) ^ 2) =
        q * r ^ 2 * 6 * ur + q ^ 2 * r * (6 * uq + 9 * ur) + p * r ^ 2 * 6 * ur
          + p * q * r * (18 * up + 18 * uq + 18 * ur) + p ^ 2 * r * (6 * up + 9 * ur) + 2 * r ^ 3
          + (147 / 25) * q * r ^ 2 + (57 / 10) * q ^ 2 * r + 3 * q ^ 2 * r ^ 3 + 2 * q ^ 3
          + 3 * q ^ 3 * r ^ 2 + q ^ 3 * r ^ 3 + (147 / 25) * p * r ^ 2
          + (273 / 25) * p * q * r + 6 * p * q * r ^ 3 + 6 * p * q ^ 2
          + 9 * p * q ^ 2 * r ^ 2 + 3 * p * q ^ 2 * r ^ 3 + (57 / 10) * p ^ 2 * r
          + 3 * p ^ 2 * r ^ 3 + 6 * p ^ 2 * q + 9 * p ^ 2 * q * r ^ 2 + 3 * p ^ 2 * q * r ^ 3
          + 2 * p ^ 3 + 3 * p ^ 3 * r ^ 2 + p ^ 3 * r ^ 3 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-! ### 3. Regime-Specific Generalized Weight Bounds -/

/-- Non-positivity of the $\mu(WWWD)$, $\mu(WWDD)$, and $\mu(WWDW)$ coefficients in Regime 1 on
$[0, 1/50]^3$. -/
theorem genRegime1_coeffs_nonpos {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (h1 : GenRegime1 p q r) :
    (1 - p - q) * (1 - r) *
        (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
          + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) ≤ 0 ∧
      (p * (1 - p) - q * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r) * (1 + r) ≤ 0 ∧
      (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) *
        (1 - p - q) * (1 - r) ≤ 0 := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genRegime1_def] at h1
  have hop : 0 ≤ 1 - p - q := by linarith
  have hor : 0 ≤ 1 - r := by linarith
  have horp : 0 ≤ 1 + r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h_sub :
        p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
          + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r ≤
        -r - 2 * p ^ 2 - 4 * q ^ 2 - 3 * r ^ 2 - p * q * (4 - 11 * r)
          - p * r * (3 - 4 * p - 6 * r) - q * r * (6 - 6 * r - 7 * q) := by linarith
    have hc1 : 0 ≤ 4 - 11 * r := by linarith
    have hc2 : 0 ≤ 3 - 4 * p - 6 * r := by linarith
    have hc3 : 0 ≤ 6 - 6 * r - 7 * q := by linarith
    have h_neg :
        -r - 2 * p ^ 2 - 4 * q ^ 2 - 3 * r ^ 2 - p * q * (4 - 11 * r)
          - p * r * (3 - 4 * p - 6 * r) - q * r * (6 - 6 * r - 7 * q) ≤ 0 := by
      have : 0 ≤ r + 2 * p ^ 2 + 4 * q ^ 2 + 3 * r ^ 2 + p * q * (4 - 11 * r)
          + p * r * (3 - 4 * p - 6 * r) + q * r * (6 - 6 * r - 7 * q) := by positivity
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hop hor) (le_trans h_sub h_neg)
  · have h_in : p * (1 - p) - q * (1 - q - r + p * r + q * r) ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h_in hop) hor) horp
  · have h_extra : 0 ≤ r * (1 - p - q) * (1 - q - r * (1 - p - q)) := by
      have : 0 ≤ 1 - q - r * (1 - p - q) := by nlinarith
      positivity
    have h_in : p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r) ≤ 0 := by
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h_in hop) hor

/-- Non-positivity of the $\mu(WWWD)$ coefficient in Regimes 2 and 3 on $[0, 1/50]^3$. -/
theorem genRegime23_coeff_WWWD_nonpos {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (h12 : p * (1 - p) ≤ (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q))) :
    (1 - p - q) * (1 - r) *
      (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
        + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r) ≤ 0 := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  have hop : 0 ≤ 1 - p - q := by linarith
  have hor : 0 ≤ 1 - r := by linarith
  let x : ℝ := q + r * (1 - p - q)
  have hx_fact : x * (1 - x) - p * (1 - p) = (x - p) * (1 - x - p) := by ring
  have h1xp : 0 < 1 - x - p := by dsimp [x]; nlinarith
  have hxp_nn : 0 ≤ x - p := by
    have hprod : 0 ≤ (x - p) * (1 - x - p) := by rw [← hx_fact]; dsimp [x]; linarith
    nlinarith
  have hp_le : p ≤ q + r * (1 - p - q) := by dsimp [x] at hxp_nn; linarith
  have h_in :
      p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
        + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r ≤
      -(3 * p ^ 2 + 3 * q ^ 2 + 3 * r ^ 2 + 2 * p * q * (2 - 5 * r)
        + 2 * p * r * (2 - 2 * p - 3 * r) + 6 * q * r * (1 - q - r)) := by linarith
  have hc1 : 0 ≤ 2 - 5 * r := by linarith
  have hc2 : 0 ≤ 2 - 2 * p - 3 * r := by linarith
  have hc3 : 0 ≤ 1 - q - r := by linarith
  have h_pos : 0 ≤ 3 * p ^ 2 + 3 * q ^ 2 + 3 * r ^ 2 + 2 * p * q * (2 - 5 * r)
      + 2 * p * r * (2 - 2 * p - 3 * r) + 6 * q * r * (1 - q - r) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hop hor) (by linarith)

private lemma w1_coeff_WWDD_inner_bound {p q r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 50) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 50)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 50) :
    (p * (1 - p) - q * (1 - q - r * (1 - p - q))) * (1 + r)
        + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
        + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
            (q + (1 - p - q) * r ^ 2)
        - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
            + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
            - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
          (1 - p - q) * (1 - r)) * (1 - p) * p * (1 + r) ≤
      p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2 := by
  suffices h_in : 0 ≤
      (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) -
        ((p * (1 - p) - q * (1 - q - r * (1 - p - q))) * (1 + r)
          + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
          + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
               (q + (1 - p - q) * r ^ 2)
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p * (1 + r)) by linarith
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) -
          ((p * (1 - p) - q * (1 - q - r * (1 - p - q))) * (1 + r)
            + (1 - p - q) * (1 - r) *
                (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
            + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
                (q + (1 - p - q) * r ^ 2)
            - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
                + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
                - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
              (1 - p - q) * (1 - r)) * (1 - p) * p * (1 + r)) =
        r ^ 2 * (2 * up + 5 * uq + (51 / 50) * ur) + r ^ 3 * ur
          + q * r ^ 4 * (5 * up + 5 * uq + 2 * ur) + q ^ 2 * r ^ 2 * (3 * uq + (1 / 50) * ur)
          + q ^ 2 * r ^ 3 * uq + p * r ^ 3 * 7 * up + p * r ^ 4 * 3 * ur + p * q * r * 5 * up
          + p * q * r ^ 2 * (11 * uq + 11 * ur) + p * q * r ^ 5 * (2 * up + uq)
          + p * q ^ 2 * (5 * up + 3 * uq + 6 * ur) + p * q ^ 2 * r ^ 3 * 3 * uq
          + p ^ 2 * ((51 / 50) * up + 8 * ur) + p ^ 2 * r ^ 4 * 13 * up + p ^ 2 * r ^ 5 * up
          + p ^ 2 * q * r ^ 3 * (9 * up + 15 * uq + 11 * ur)
          + p ^ 2 * q ^ 2 * r * (7 * up + 4 * uq + 2 * ur) + p ^ 2 * q ^ 2 * r ^ 4 * 2 * uq
          + p ^ 3 * up + p ^ 3 * r * 8 * up + p ^ 3 * r ^ 2 * 6 * up + p ^ 3 * q * 2 * up
          + p ^ 3 * q * r * (up + 15 * ur) + p ^ 3 * q * r ^ 4 * (8 * up + 7 * uq)
          + p ^ 4 * r ^ 3 * 2 * up + p ^ 4 * r ^ 4 * 3 * up + (2099 / 2500) * r ^ 2 + r ^ 5
          + 2 * q * r ^ 3 + (94 / 25) * q * r ^ 4 + (17349 / 2500) * q ^ 2 * r ^ 2 + q ^ 2 * r ^ 5
          + q ^ 3 + q ^ 3 * r + 2 * q ^ 3 * r ^ 4 + (243 / 50) * p * r ^ 3
          + (97 / 50) * p * r ^ 4 + (49 / 10) * p * q * r + (239 / 25) * p * q * r ^ 2
          + (197 / 50) * p * q * r ^ 5 + (168 / 25) * p * q ^ 2 + (397 / 50) * p * q ^ 2 * r ^ 3
          + 3 * p * q ^ 2 * r ^ 4 + 3 * p * q ^ 3 * r + 3 * p * q ^ 3 * r ^ 2
          + (2049 / 2500) * p ^ 2 + p ^ 2 * r ^ 2 + (187 / 50) * p ^ 2 * r ^ 4
          + (149 / 50) * p ^ 2 * r ^ 5 + p ^ 2 * q + (163 / 10) * p ^ 2 * q * r ^ 3
          + (637 / 50) * p ^ 2 * q ^ 2 * r + (224 / 25) * p ^ 2 * q ^ 2 * r ^ 4
          + 2 * p ^ 2 * q ^ 3 + 4 * p ^ 2 * q ^ 3 * r ^ 3 + (271 / 25) * p ^ 3 * r
          + (72 / 25) * p ^ 3 * r ^ 2 + p ^ 3 * r ^ 3 + (24 / 25) * p ^ 3 * q
          + (67 / 25) * p ^ 3 * q * r + (197 / 10) * p ^ 3 * q * r ^ 4
          + 7 * p ^ 3 * q ^ 2 * r ^ 2 + 7 * p ^ 3 * q ^ 2 * r ^ 3 + (99 / 25) * p ^ 4 * r ^ 3
          + (547 / 50) * p ^ 4 * r ^ 4 + 10 * p ^ 4 * q * r ^ 2 + p ^ 4 * q * r ^ 3
          + 2 * p ^ 5 * r + 3 * p ^ 5 * r ^ 2 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-- Upper bound on the adjusted $\mu(WWDD)$ coefficient in $w_1(\widehat{G}_{p,q,r}\mu)$ on
$[0, 1/50]^3$. -/
theorem w1_coeff_WWDD_bound {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    (p * (1 - p) - q * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r) * (1 + r)
        + genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p)
        + genWtCoeffLDL p q r * ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r ^ 2))
        - (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
          ((1 - p) * p * (1 - p - q) * (1 - r) * (1 + r)) ≤
      (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) *
        (1 - p - q) * (1 - r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  have hop : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h_in := w1_coeff_WWDD_inner_bound hp0 hp1 hq0 hq1 hr0 hr1
  have hm := mul_le_mul_of_nonneg_right h_in hop
  rw [genWtCoeffLDW_def, genWtCoeffLDL_def, genWtPolyLWD_def]
  have h_lhs :
      (p * (1 - p) - q * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r) * (1 + r)
          + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) *
              ((1 - p) * (1 - p - q) * (1 - r) * p)
          + (1 - p - q) * (1 - r) * (-1 + p + q + r ^ 2 + 2 * q * r) *
              ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r ^ 2))
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * ((1 - p) * p * (1 - p - q) * (1 - r) * (1 + r)) =
        ((p * (1 - p) - q * (1 - q - r * (1 - p - q))) * (1 + r)
          + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
          + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
              (q + (1 - p - q) * r ^ 2)
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p * (1 + r)) * ((1 - p - q) * (1 - r)) := by ring
  have h_rhs :
      (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) * (1 - p - q) * (1 - r) =
        (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) *
          ((1 - p - q) * (1 - r)) := by ring
  rwa [h_lhs, h_rhs]

/-- Combined $\mu(WWDD) + \mu(WWD)$ upper bound in Regime 3 on $[0, 1/50]^3$. -/
theorem genRegime3_coeff_WWDD_bound {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) * (1 - p - q) * (1 - r)
        + genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r)) ≤
      (1 - p - q) * (1 - r) *
        (-p - 4 * q + 4 * r + p ^ 2 + 4 * q ^ 2 + 5 * p * q - 9 * p * r - 5 * q * r
          - 6 * r ^ 2) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genWtCoeffLD_def]
  have hop : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h_diff :
      (1 - p - q) * (1 - r) *
          (-p - 4 * q + 4 * r + p ^ 2 + 4 * q ^ 2 + 5 * p * q - 9 * p * r - 5 * q * r - 6 * r ^ 2) -
        ((p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) * (1 - p - q) * (1 - r)
          + (4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q)) *
            ((1 - p) * (1 - p - q) * (1 - r))) =
      (1 - p - q) * (1 - r) *
        (p ^ 3 + 2 * p ^ 2 * q + p * q ^ 2 + p * r * (1 - 3 * p - 6 * q - 6 * r)) := by ring
  have hc : 0 ≤ 1 - 3 * p - 6 * q - 6 * r := by linarith
  have h_nn : 0 ≤ (1 - p - q) * (1 - r) *
      (p ^ 3 + 2 * p ^ 2 * q + p * q ^ 2 + p * r * (1 - 3 * p - 6 * q - 6 * r)) := by positivity
  linarith

private lemma w1_coeff_WWDW_inner_bound {p q r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 50) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 50)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 50) :
    (p * (1 - p) - (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)))
        + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
        + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
            (q + r * (1 - p - q))
        - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
            + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
            - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
          (1 - p - q) * (1 - r)) * (1 - p) * p ≤
      p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2
        + 2 * r ^ 2 + r ^ 3 := by
  suffices h_in : 0 ≤
      (p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2
          + 2 * r ^ 2 + r ^ 3) -
        ((p * (1 - p) - (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)))
          + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
          + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
              (q + r * (1 - p - q))
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p) by linarith
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      (p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2
          + 2 * r ^ 2 + r ^ 3) -
        ((p * (1 - p) - (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)))
          + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
          + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
              (q + r * (1 - p - q))
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p) =
        q * r ^ 3 * (6 * up + 6 * uq + 2 * ur) + q ^ 2 * r ^ 2 * 3 * uq + p * r ^ 2 * 8 * up
          + p * r ^ 3 * 2 * ur + p * q * r * (12 * up + 15 * uq + 9 * ur) + p * q * r ^ 4 * up
          + p * q ^ 2 * (5 * up + 3 * uq) + p * q ^ 2 * r ^ 3 * ur + p * q ^ 3 * r * 3 * ur
          + p ^ 2 * ((51 / 50) * up + 5 * ur) + p ^ 2 * q * r ^ 2 * (25 * up + 23 * uq + 11 * ur)
          + p ^ 2 * q ^ 2 * r * (7 * up + 6 * uq) + p ^ 2 * q ^ 2 * r ^ 3 * 2 * uq + p ^ 3 * up
          + p ^ 3 * r * 6 * up + p ^ 3 * r ^ 2 * (4 * up + 14 * ur) + p ^ 3 * q * 2 * up
          + p ^ 3 * q * r ^ 3 * (8 * up + 7 * uq) + p ^ 4 * r ^ 3 * 3 * up + r ^ 4 + 2 * q * r ^ 2
          + (118 / 25) * q * r ^ 3 + 5 * q ^ 2 * r + (147 / 50) * q ^ 2 * r ^ 2 + q ^ 2 * r ^ 4
          + q ^ 3 + 2 * q ^ 3 * r ^ 3 + (146 / 25) * p * r ^ 2 + (24 / 25) * p * r ^ 3
          + (307 / 25) * p * q * r + (149 / 50) * p * q * r ^ 4 + (171 / 25) * p * q ^ 2
          + 5 * p * q ^ 2 * r ^ 2 + (199 / 50) * p * q ^ 2 * r ^ 3 + (297 / 50) * p * q ^ 3 * r
          + (2199 / 2500) * p ^ 2 + 6 * p ^ 2 * r ^ 3 + p ^ 2 * r ^ 4 + p ^ 2 * q
          + (1091 / 50) * p ^ 2 * q * r ^ 2 + (937 / 50) * p ^ 2 * q ^ 2 * r
          + (224 / 25) * p ^ 2 * q ^ 2 * r ^ 3 + 2 * p ^ 2 * q ^ 3 + 6 * p ^ 2 * q ^ 3 * r ^ 2
          + (197 / 25) * p ^ 3 * r + (166 / 25) * p ^ 3 * r ^ 2 + (24 / 25) * p ^ 3 * q
          + 4 * p ^ 3 * q * r + (197 / 10) * p ^ 3 * q * r ^ 3 + 14 * p ^ 3 * q ^ 2 * r ^ 2
          + (547 / 50) * p ^ 4 * r ^ 3 + p ^ 4 * q * r + 9 * p ^ 4 * q * r ^ 2 + 2 * p ^ 5 * r
          + p ^ 5 * r ^ 2 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-- Upper bound on the adjusted $\mu(WWDW)$ coefficient in $w_1(\widehat{G}_{p,q,r}\mu)$ on
$[0, 1/50]^3$. -/
theorem w1_coeff_WWDW_bound {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r)
        + genWtCoeffLDW p q r * ((1 - p) * (1 - p - q) * (1 - r) * p)
        + genWtCoeffLDL p q r * ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r))
        - (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
          ((1 - p) * p * (1 - p - q) * (1 - r)) ≤
      (p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2 + 2 * r ^ 2 + r ^ 3) *
        (1 - p - q) * (1 - r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  have hop : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h_in := w1_coeff_WWDW_inner_bound hp0 hp1 hq0 hq1 hr0 hr1
  have hm := mul_le_mul_of_nonneg_right h_in hop
  rw [genWtCoeffLDW_def, genWtCoeffLDL_def, genWtPolyLWD_def]
  have h_lhs :
      (p * (1 - p) - (q + r - p * r - q * r) * (1 - q - r + p * r + q * r)) * (1 - p - q) * (1 - r)
          + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) *
              ((1 - p) * (1 - p - q) * (1 - r) * p)
          + (1 - p - q) * (1 - r) * (-1 + p + q + r ^ 2 + 2 * q * r) *
              ((1 - p) * (1 - p - q) * (1 - r) * (q + (1 - p - q) * r))
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * ((1 - p) * p * (1 - p - q) * (1 - r)) =
        ((p * (1 - p) - (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)))
          + (1 - p - q) * (1 - r) * (-2 * r + r ^ 2 + 3 * p * r + 3 * q * r + r ^ 3) * (1 - p) * p
          + (-1 + p + q + r ^ 2 + 2 * q * r) * (1 - p) * (1 - p - q) * (1 - r) *
              (q + r * (1 - p - q))
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p) * ((1 - p - q) * (1 - r)) := by ring
  have h_rhs :
      (p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2
          + 2 * r ^ 2 + r ^ 3) * (1 - p - q) * (1 - r) =
        (p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2
          + 2 * r ^ 2 + r ^ 3) * ((1 - p - q) * (1 - r)) := by ring
  rwa [h_lhs, h_rhs]

private lemma w1_coeff_WWWD_inner_bound {p q r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 50) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 50)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 50) :
    (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
        + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r)
      - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
          + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
          - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
        (1 - p - q) * (1 - r)) * (1 - p) * p ≤
    p - q - r - 4 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 6 * p * q - 4 * p * r - 4 * q * r := by
  suffices h_in : 0 ≤
      (p - q - r - 4 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 6 * p * q - 4 * p * r - 4 * q * r) -
        ((p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
            + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r)
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p) by linarith
  refine with_slack50 hp1 hq1 hr1 fun up uq ur hup huq hur hp_eq hq_eq hr_eq ↦ ?_
  have h_eq :
      (p - q - r - 4 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 6 * p * q - 4 * p * r - 4 * q * r) -
        ((p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
            + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r)
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p) =
        q * r * (6 * uq + 6 * ur) + p * r * ((323 / 50) * uq + (76 / 25) * ur)
          + p * r ^ 2 * 2 * ur + p * q * r * (11 * up + 12 * ur)
          + p * q ^ 2 * (3 * up + 2 * uq + 12 * ur) + p * q ^ 2 * r ^ 2 * (6 * uq + 6 * ur)
          + p ^ 2 * ((51 / 50) * up + 2 * uq + (41 / 5) * ur) + p ^ 2 * r * 10 * ur
          + p ^ 2 * q * r ^ 2 * (30 * up + 29 * uq + 20 * ur)
          + p ^ 2 * q ^ 2 * r * (7 * up + 6 * uq) + p ^ 2 * q ^ 2 * r ^ 3 * 2 * uq + p ^ 3 * up
          + p ^ 3 * r * 4 * up + p ^ 3 * r ^ 2 * (6 * up + 15 * ur) + p ^ 3 * q * 2 * up
          + p ^ 3 * q * r ^ 3 * (8 * up + 7 * uq) + p ^ 4 * r ^ 3 * 3 * up + (19 / 25) * q * r
          + (81 / 100) * p * r + 6 * p * q * r ^ 3 + (133 / 50) * p * q ^ 2
          + (369 / 25) * p * q ^ 2 * r ^ 2 + 6 * p * q ^ 3 * r + 2 * p * q ^ 3 * r ^ 3
          + (1939 / 2500) * p ^ 2 + 9 * p ^ 2 * r ^ 3 + (1571 / 50) * p ^ 2 * q * r ^ 2
          + (937 / 50) * p ^ 2 * q ^ 2 * r + (324 / 25) * p ^ 2 * q ^ 2 * r ^ 3
          + 2 * p ^ 2 * q ^ 3 + 6 * p ^ 2 * q ^ 3 * r ^ 2 + (98 / 25) * p ^ 3 * r
          + (579 / 50) * p ^ 3 * r ^ 2 + (49 / 25) * p ^ 3 * q + 6 * p ^ 3 * q * r
          + (217 / 10) * p ^ 3 * q * r ^ 3 + 14 * p ^ 3 * q ^ 2 * r ^ 2
          + (547 / 50) * p ^ 4 * r ^ 3 + p ^ 4 * q * r + 9 * p ^ 4 * q * r ^ 2 + 2 * p ^ 5 * r
          + p ^ 5 * r ^ 2 := by
    rw [hp_eq, hq_eq, hr_eq]; ring
  rw [h_eq]; positivity

/-- Upper bound on the adjusted $\mu(WWWD)$ coefficient in $w_1(\widehat{G}_{p,q,r}\mu)$ on
$[0, 1/50]^3$. -/
theorem w1_coeff_WWWD_bound {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    (1 - p - q) * (1 - r) *
        (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
          + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r)
        - (3 - genWtPolyLWD p q r * (1 - p - q) * (1 - r)) *
          ((1 - p) * p * (1 - p - q) * (1 - r)) ≤
      (1 - p - q) * (1 - r) *
        (p - q - r - 4 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 6 * p * q - 4 * p * r - 4 * q * r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  have hop : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h_in := w1_coeff_WWWD_inner_bound hp0 hp1 hq0 hq1 hr0 hr1
  have hm := mul_le_mul_of_nonneg_left h_in hop
  rw [genWtPolyLWD_def]
  have h_lhs :
      (1 - p - q) * (1 - r) *
          (p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
            + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r)
        - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
            + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
            - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
          (1 - p - q) * (1 - r)) * ((1 - p) * p * (1 - p - q) * (1 - r)) =
      ((1 - p - q) * (1 - r)) *
        ((p - q - r - 3 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 4 * p * q - 3 * p * r - 5 * q * r
            + 4 * p ^ 2 * r + 6 * p * r ^ 2 + 6 * q ^ 2 * r + 6 * q * r ^ 2 + 10 * p * q * r)
          - (3 - (3 + p + q + r - 2 * q ^ 2 - 2 * r ^ 2 - 5 * q * r + 2 * p * q + p * r
              + 3 * p * q * r + 4 * q ^ 2 * r + 4 * q * r ^ 2 + 5 * p * r ^ 2 - 2 * p ^ 2 * r
              - 5 * p * q * r ^ 2 - 3 * p ^ 2 * r ^ 2 - 2 * q ^ 2 * r ^ 2) *
            (1 - p - q) * (1 - r)) * (1 - p) * p) := by ring
  rwa [h_lhs]

/-- Final $\mu(WWWD)$, $\mu(WWDD)$, and $\mu(WWDW)$ upper bounds in Regime 4 after splitting
the $\mu(WWD)$ contribution in half on $[0, 1/50]^3$. -/
theorem genRegime4_final_bounds {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    (1 - p - q) * (1 - r) *
        (p - q - r - 4 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 6 * p * q - 4 * p * r - 4 * q * r)
      + (1 / 2) * genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r)) ≤
      (1 / 2) * (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q
        - 3 * r ^ 2 + 2 * r) * (1 - p - q) * (1 - r) ∧
    (p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) * (1 - p - q) * (1 - r)
      + (1 / 2) * genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r)) ≤
      (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q
        - 3 * r ^ 2 + 2 * r) * (1 - p - q) * (1 - r) ∧
    (p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2 + 2 * r ^ 2 + r ^ 3) *
        (1 - p - q) * (1 - r)
      + (1 / 2) * genWtCoeffLD p q r * ((1 - p) * (1 - p - q) * (1 - r)) ≤
      (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q
        - 3 * r ^ 2 + 2 * r) * (1 - p - q) * (1 - r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [genWtCoeffLD_def]
  have hop : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have hc1 : 0 ≤ 1 - p - 2 * q - 2 * r := by linarith
  have hc2 : 0 ≤ 2 - 4 * p - 6 * q - 2 * r - r ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h_id :
        (1 / 2) * (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q
            - 3 * r ^ 2 + 2 * r) * (1 - p - q) * (1 - r) -
          ((1 - p - q) * (1 - r) *
              (p - q - r - 4 * p ^ 2 - 3 * q ^ 2 - 3 * r ^ 2 - 6 * p * q - 4 * p * r - 4 * q * r)
            + (1 / 2) * (4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q)) *
              ((1 - p) * (1 - p - q) * (1 - r))) =
        (1 - p - q) * (1 - r) *
          (p ^ 3 / 2 + p ^ 2 * q + (3 * p * r / 2) * (1 - p - 2 * q - 2 * r) + p * q ^ 2 / 2
            + 7 * p * r / 2 + 9 * p ^ 2 / 4 + 11 * p * q / 2 + 17 * q ^ 2 / 4 + 6 * q * r
            + q / 2 + 9 * r ^ 2 / 2) := by ring
    have h_nn : 0 ≤ (1 - p - q) * (1 - r) *
        (p ^ 3 / 2 + p ^ 2 * q + (3 * p * r / 2) * (1 - p - 2 * q - 2 * r) + p * q ^ 2 / 2
          + 7 * p * r / 2 + 9 * p ^ 2 / 4 + 11 * p * q / 2 + 17 * q ^ 2 / 4 + 6 * q * r
          + q / 2 + 9 * r ^ 2 / 2) := by positivity
    linarith
  · have h_id :
        (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q
            - 3 * r ^ 2 + 2 * r) * (1 - p - q) * (1 - r) -
          ((p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2) * (1 - p - q) * (1 - r)
            + (1 / 2) * (4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q)) *
              ((1 - p) * (1 - p - q) * (1 - r))) =
        (1 - p - q) * (1 - r) *
          (p ^ 3 / 2 + p ^ 2 * q + p * q ^ 2 / 2 + (3 * p * r / 2) * (1 - p - 2 * q - 2 * r)) := by
      ring
    have h_nn : 0 ≤ (1 - p - q) * (1 - r) *
        (p ^ 3 / 2 + p ^ 2 * q + p * q ^ 2 / 2 + (3 * p * r / 2) * (1 - p - 2 * q - 2 * r)) := by
      positivity
    linarith
  · have h_id :
        (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q
            - 3 * r ^ 2 + 2 * r) * (1 - p - q) * (1 - r) -
          ((p - 2 * q - 2 * r + p * q + p * r + 7 * q * r - 2 * p ^ 2 + 3 * q ^ 2 + 2 * r ^ 2
              + r ^ 3) * (1 - p - q) * (1 - r)
            + (1 / 2) * (4 * r - 2 * (p + q) + (p + q) ^ 2 - 6 * r ^ 2 - 3 * r * (p + 2 * q)) *
              ((1 - p) * (1 - p - q) * (1 - r))) =
        (1 - p - q) * (1 - r) *
          (p ^ 3 / 2 + p ^ 2 * q + p * q ^ 2 / 2 + (3 * p * r / 2) * (1 - p - 2 * q - 2 * r)
            + r * (2 - 4 * p - 6 * q - 2 * r - r ^ 2)) := by ring
    have h_nn : 0 ≤ (1 - p - q) * (1 - r) *
        (p ^ 3 / 2 + p ^ 2 * q + p * q ^ 2 / 2 + (3 * p * r / 2) * (1 - p - 2 * q - 2 * r)
          + r * (2 - 4 * p - 6 * q - 2 * r - r ^ 2)) := by positivity
    linarith

/-- Non-positivity of the final Regime 4 factor when `GenRegime4 p q r` holds. -/
theorem genRegime4_factor_nonpos {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (h4 : GenRegime4 p q r) :
    (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q - 3 * r ^ 2 + 2 * r) *
      (1 - p - q) * (1 - r) ≤ 0 := by
  rcases hp with ⟨_, hp1⟩; rcases hq with ⟨_, hq1⟩; rcases hr with ⟨_, hr1⟩
  rcases h4 with ⟨_, h4b⟩
  have hop : 0 ≤ (1 - p - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h_in :
      -5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q - 3 * r ^ 2 + 2 * r ≤
        0 := by linarith
  have hm := mul_nonpos_of_nonpos_of_nonneg h_in hop
  have h_assoc :
      (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q - 3 * r ^ 2
          + 2 * r) * (1 - p - q) * (1 - r) =
        (-5 * p * r - p ^ 2 / 2 + 3 * p * q + 7 * q ^ 2 / 2 - 2 * q * r - 3 * q - 3 * r ^ 2
          + 2 * r) * ((1 - p - q) * (1 - r)) := by ring
  rwa [h_assoc]

/-! ### 4. Mutual Exclusivity of Regimes, Simplified Sub-Regimes, and $r = 0$ Specialization -/

/-- Regimes 1 and 2 are mutually exclusive. -/
theorem genRegime_disjoint_12 {p q r : ℝ} : ¬ (GenRegime1 p q r ∧ GenRegime2 p q r) := by
  rintro ⟨h1, h2, _, _⟩
  rw [genRegime1_def] at h1
  linarith

/-- Regimes 1 and 3 are mutually exclusive. -/
theorem genRegime_disjoint_13 {p q r : ℝ} : ¬ (GenRegime1 p q r ∧ GenRegime3 p q r) := by
  rintro ⟨h1, h3, _, _, _⟩
  rw [genRegime1_def] at h1
  linarith

/-- Regimes 2 and 3 are mutually exclusive. -/
theorem genRegime_disjoint_23 {p q r : ℝ} : ¬ (GenRegime2 p q r ∧ GenRegime3 p q r) := by
  rintro ⟨⟨_, _, h2⟩, ⟨_, _, h3, _⟩⟩
  linarith

/-- Regimes 1 and 4 are mutually exclusive on $[0, 1/50]^3$. -/
theorem genRegime_disjoint_14 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    ¬ (GenRegime1 p q r ∧ GenRegime4 p q r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rintro ⟨h1, h4a, _⟩
  rw [genRegime1_def] at h1
  let x : ℝ := q + r * (1 - p - q)
  have hx_lt : x < p := h4a
  have h1xp : 0 < 1 - p - x := by dsimp [x]; nlinarith
  have h_diff : p * (1 - p) - x * (1 - x) = (p - x) * (1 - p - x) := by ring
  have h_strict : x * (1 - x) < p * (1 - p) := by
    have : 0 < (p - x) * (1 - p - x) := mul_pos (by linarith) h1xp
    linarith
  have hq_le_x : q * (1 - x) ≤ x * (1 - x) := by
    have hrx : 0 ≤ r * (1 - p - q) := mul_nonneg hr0 (by linarith)
    have h1x : 0 ≤ 1 - x := by dsimp [x]; nlinarith
    have hqx : q ≤ x := by dsimp [x]; linarith
    exact mul_le_mul_of_nonneg_right hqx h1x
  dsimp [x] at hq_le_x h_strict
  linarith

/-- Regimes 2 and 4 are mutually exclusive on $[0, 1/50]^3$. -/
theorem genRegime_disjoint_24 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    ¬ (GenRegime2 p q r ∧ GenRegime4 p q r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rintro ⟨⟨_, h2b, _⟩, h4a, _⟩
  let x : ℝ := q + r * (1 - p - q)
  have h1xp : 0 < 1 - p - x := by dsimp [x]; nlinarith
  have h_diff : p * (1 - p) - x * (1 - x) = (p - x) * (1 - p - x) := by ring
  have h_pos : 0 < (p - x) * (1 - p - x) := mul_pos (by dsimp [x]; linarith) h1xp
  dsimp [x] at h_diff h_pos
  linarith

/-- Regimes 3 and 4 are mutually exclusive on $[0, 1/50]^3$. -/
theorem genRegime_disjoint_34 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    ¬ (GenRegime3 p q r ∧ GenRegime4 p q r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  rintro ⟨⟨_, h3b, _, _⟩, h4a, _⟩
  let x : ℝ := q + r * (1 - p - q)
  have h1xp : 0 < 1 - p - x := by dsimp [x]; nlinarith
  have h_diff : p * (1 - p) - x * (1 - x) = (p - x) * (1 - p - x) := by ring
  have h_pos : 0 < (p - x) * (1 - p - x) := mul_pos (by dsimp [x]; linarith) h1xp
  dsimp [x] at h_diff h_pos
  linarith

/-- Simplified sub-regime $p \le q / 2$ and $2 r \le p + q$ on $[0, 1/50]^3$ implies both
`GenUniversalCond` and `GenRegime1`. -/
theorem genSimplifiedSubregime1 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpq : p ≤ q / 2) (hrpq : 2 * r ≤ p + q) :
    GenUniversalCond p q r ∧ GenRegime1 p q r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  refine ⟨?_, ?_⟩
  · rw [genUniversalCond_def]
    have h_id :
        (2 * (p + q) + 6 * r ^ 2 + 3 * r * (p + 2 * q)) - (4 * r + (p + q) ^ 2) =
          (p + q - 2 * r) * (2 - p - q + r) + 8 * r ^ 2 + 3 * r * q := by ring
    have ha : 0 ≤ p + q - 2 * r := by linarith
    have hb : 0 ≤ 2 - p - q + r := by linarith
    have hc : 0 ≤ (p + q - 2 * r) * (2 - p - q + r) + 8 * r ^ 2 + 3 * r * q := by positivity
    linarith
  · rw [genRegime1_def]
    have h_id :
        q * (1 - q - r * (1 - p - q)) - p * (1 - p) =
          (q / 2 - p) + q * (1 / 2 - q - r * (1 - p - q)) + p ^ 2 := by ring
    have ha : 0 ≤ q / 2 - p := by linarith
    have hb : 0 ≤ 1 / 2 - q - r * (1 - p - q) := by nlinarith
    have hc : 0 ≤ (q / 2 - p) + q * (1 / 2 - q - r * (1 - p - q)) + p ^ 2 := by positivity
    linarith

/-- Simplified sub-regime $q + r \le p$ and $4 r \le 5 q$ with $p + q + r > 0$ on $[0, 1/50]^3$
implies `GenUniversalCond` and either `GenRegime1` or `GenRegime4`. -/
theorem genSimplifiedSubregime2 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpos : 0 < p + q + r) (hqrp : q + r ≤ p) (hrq : 4 * r ≤ 5 * q) :
    GenUniversalCond p q r ∧ (GenRegime1 p q r ∨ GenRegime4 p q r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩; rcases hr with ⟨hr0, hr1⟩
  let u : ℝ := p - q - r
  let v : ℝ := 5 * q - 4 * r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu_ub : u ≤ 1 / 50 := by dsimp [u]; linarith
  have hv_ub : v ≤ 1 / 10 := by dsimp [v]; linarith
  refine ⟨?_, ?_⟩
  · rw [genUniversalCond_def]
    have h_id :
        (2 * (p + q) + 6 * r ^ 2 + 3 * r * (p + 2 * q)) - (4 * r + (p + q) ^ 2) =
          v * (4 / 5 - 4 / 25 * v - 4 / 5 * u - 7 / 25 * r)
            + u * (2 - u - 11 / 5 * r) + 6 / 5 * r + 236 / 25 * r ^ 2 := by
      dsimp [u, v]; ring
    have ha : 0 ≤ 4 / 5 - 4 / 25 * v - 4 / 5 * u - 7 / 25 * r := by linarith
    have hb : 0 ≤ 2 - u - 11 / 5 * r := by linarith
    have hc : 0 ≤ v * (4 / 5 - 4 / 25 * v - 4 / 5 * u - 7 / 25 * r)
        + u * (2 - u - 11 / 5 * r) + 6 / 5 * r + 236 / 25 * r ^ 2 := by positivity
    linarith
  · by_cases hrz : r = 0 ∧ p = q
    · left
      rcases hrz with ⟨hr0_eq, hpq_eq⟩
      rw [genRegime1_def, hr0_eq, hpq_eq]
      linarith
    · right
      rw [genRegime4_def]
      refine ⟨?_, ?_⟩
      · by_cases hr_zero : r = 0
        · have hp_ne_q : p ≠ q := fun hpq_eq ↦ hrz ⟨hr_zero, hpq_eq⟩
          have hqp : q < p := lt_of_le_of_ne (by linarith) hp_ne_q.symm
          rw [hr_zero]; linarith
        · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
          have hp_pos : 0 < p := by linarith
          have hrpq_pos : 0 < r * (p + q) := mul_pos hr_pos (by linarith)
          linarith
      · have h_id :
            (6 * q + 10 * p * r + 4 * q * r + p ^ 2 + 6 * r ^ 2) -
              (4 * r + 6 * p * q + 7 * q ^ 2) =
              v * (6 / 5 - 12 / 25 * v - 4 / 5 * u - 46 / 25 * r)
                + u ^ 2 + 4 / 5 * r + 44 / 5 * r * u + 433 / 25 * r ^ 2 := by
          dsimp [u, v]; ring
        have ha : 0 ≤ 6 / 5 - 12 / 25 * v - 4 / 5 * u - 46 / 25 * r := by linarith
        have hc : 0 ≤ v * (6 / 5 - 12 / 25 * v - 4 / 5 * u - 46 / 25 * r)
            + u ^ 2 + 4 / 5 * r + 44 / 5 * r * u + 433 / 25 * r ^ 2 := by positivity
        linarith

/-- Equal-parameter ray $p = q = r \in (0, 1/50]$ satisfies both `GenUniversalCond` and
`GenRegime2`. -/
theorem genEqualParamRay {p q r : ℝ}
    (hpq : p = q) (hqr : q = r) (hp0 : 0 < p) (hp1 : p ≤ 1 / 50) :
    GenUniversalCond p q r ∧ GenRegime2 p q r := by
  subst hpq; subst hqr
  refine ⟨?_, ?_⟩
  · rw [genUniversalCond_def]
    have h_id :
        (2 * (p + p) + 6 * p ^ 2 + 3 * p * (p + 2 * p)) - (4 * p + (p + p) ^ 2) = 11 * p ^ 2 := by
      ring
    have : 0 ≤ 11 * p ^ 2 := by positivity
    linarith
  · rw [genRegime2_def]
    refine ⟨?_, ?_, ?_⟩
    · have h_id : p * (1 - p) - p * (1 - p - p * (1 - p - p)) = p ^ 2 * (1 - 2 * p) := by ring
      have h12p : 0 < 1 - 2 * p := by linarith
      have : 0 < p ^ 2 * (1 - 2 * p) := by positivity
      linarith
    · have h_id :
          (p + p * (1 - p - p)) * (1 - p - p * (1 - p - p)) - p * (1 - p) =
            p * (1 - 5 * p + 8 * p ^ 2 - 4 * p ^ 3) := by ring
      have hc : 0 ≤ 1 - 5 * p + 8 * p ^ 2 - 4 * p ^ 3 := by nlinarith
      have : 0 ≤ p * (1 - 5 * p + 8 * p ^ 2 - 4 * p ^ 3) := mul_nonneg hp0.le hc
      linarith
    · have h_id : p - 2 * p + p * p + p * p - 3 * p * p - 2 * p ^ 2 + 3 * p ^ 2 = -p := by ring
      linarith

/-- Every site-percolation parameter triple $(p, q, 0) \in \Theta$ satisfies `GenUniversalCond`
and either `GenRegime1` (when $p \le q$) or `GenRegime4` (when $q < p$). -/
theorem genZeroEdgeTrap_regime {p q : ℝ} (h : InGenParamSpace p q 0) :
    GenUniversalCond p q 0 ∧ (GenRegime1 p q 0 ∨ GenRegime4 p q 0) := by
  have hp0 := h.1; have hq0 := h.2.2.1; have hpq1 := h.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rw [genUniversalCond_def]
    have h_id : 2 * (p + q) + 6 * 0 ^ 2 + 3 * 0 * (p + 2 * q) - (4 * 0 + (p + q) ^ 2) =
        (p + q) * (2 - p - q) := by ring
    have hnn : 0 ≤ (p + q) * (2 - p - q) := mul_nonneg (by linarith) (by linarith)
    linarith
  · rcases le_or_gt p q with hpq | hqp
    · left
      rw [genRegime1_def]
      have h_id : q * (1 - q - 0 * (1 - p - q)) - p * (1 - p) = (q - p) * (1 - p - q) := by ring
      have hnn : 0 ≤ (q - p) * (1 - p - q) := mul_nonneg (by linarith) (by linarith)
      linarith
    · right
      rw [genRegime4_def]
      refine ⟨by linarith, ?_⟩
      have h_id :
          (6 * q + 10 * p * 0 + 4 * q * 0 + p ^ 2 + 6 * 0 ^ 2) -
            (4 * 0 + 6 * p * q + 7 * q ^ 2) =
            6 * q * (1 - p - q) + (p - q) * (p + q) := by ring
      have hnn : 0 ≤ 6 * q * (1 - p - q) + (p - q) * (p + q) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      linarith

end Papers.arxiv_2405_12199
