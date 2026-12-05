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
# Bond Percolation Game Polynomial Certificates: Regimes `(B1)` and `(B3)`

Real-algebraic polynomial bounds and Bernstein certificates for the small-parameter bond regime
`(B1)` (Section 9.2) and the symmetric diagonal bond regime `(B3)` ($r' = s' \ge 0.10883$,
Section 9.4) of `arXiv:2405.12199`.

## Main declarations

- `Papers.«arxiv-2405.12199».BondTransformedIneq`,
  `Papers.«arxiv-2405.12199».bondRegime1Ineq_iff_transformed`,
  `Papers.«arxiv-2405.12199».bondSimplifiedRegime_implies_transformed`: transformed cubic
  inequality for `(B1)` and its equivalence to `BondRegime1Ineq`.
- `Papers.«arxiv-2405.12199».bondB1CoeffLD`, `Papers.«arxiv-2405.12199».bondB1CoeffLDW`,
  `Papers.«arxiv-2405.12199».bondB1CoeffLDL`, `Papers.«arxiv-2405.12199».bondB1CoeffLWD`,
  `Papers.«arxiv-2405.12199».bondB1_final_WWDD_bound`,
  `Papers.«arxiv-2405.12199».bondB1_final_WWDW_nonpos`,
  `Papers.«arxiv-2405.12199».bondB1_final_WWWD_bound`: Section 9.2 weight and dissipation bounds.
- `Papers.«arxiv-2405.12199».bondB3PolyLWD`, `Papers.«arxiv-2405.12199».bondB3_coeffs_nonneg`,
  `Papers.«arxiv-2405.12199».bondB3_combination_eq`,
  `Papers.«arxiv-2405.12199».bondB3PolyLWD_neg`: Section 9.4 weight coefficients and degree-10
  Bernstein negativity certificate on $[0.10883, 1/2]$.

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{thm:two-parameter}`, `\label{sec:bond_1_wt_fn_steps}`, `\label{sec:bond_3_wt_fn_steps}`.
-/

@[expose] public section

namespace Papers.arxiv_2405_12199

/-! ### 1. Section 9.2: Bond Percolation Regime `(B1)` Coefficients and Bounds -/

/-- Transformed cubic parameter inequality for the small-parameter bond regime `(B1)`. -/
def BondTransformedIneq (p r : ℝ) : Prop :=
  2 * r + 9 * p ^ 3 / 2 + 16 * p ^ 2 * r + 43 * p * r ^ 2 / 2 + 5 * r ^ 3 ≤
    3 * p ^ 2 / 2 + 8 * p * r + 11 * r ^ 2 / 2

@[simp, grind =] lemma bondTransformedIneq_iff (p r : ℝ) :
    BondTransformedIneq p r ↔
      2 * r + 9 * p ^ 3 / 2 + 16 * p ^ 2 * r + 43 * p * r ^ 2 / 2 + 5 * r ^ 3 ≤
        3 * p ^ 2 / 2 + 8 * p * r + 11 * r ^ 2 / 2 :=
  Iff.rfl

theorem BondTransformedIneq_def (p r : ℝ) :
    BondTransformedIneq p r ↔
      2 * r + 9 * p ^ 3 / 2 + 16 * p ^ 2 * r + 43 * p * r ^ 2 / 2 + 5 * r ^ 3 ≤
        3 * p ^ 2 / 2 + 8 * p * r + 11 * r ^ 2 / 2 :=
  Iff.rfl

/-- Exact equivalence between `BondRegime1Ineq r' s'` and the transformed cubic inequality
`BondTransformedIneq (2 * s' - s' ^ 2) (r' / (1 - s'))`. -/
theorem bondRegime1Ineq_iff_transformed (r' s' : ℝ) :
    BondRegime1Ineq r' s' ↔ BondTransformedIneq (2 * s' - s' ^ 2) (r' / (1 - s')) := by
  rw [bondRegime1Ineq_iff, bondTransformedIneq_iff]
  simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Subtracted $\mu(LD)$ weight coefficient in the bond `(B1)` weight function $w_1$. -/
def bondB1CoeffLD (p r : ℝ) : ℝ :=
  (1 - p) * (1 - r) *
    (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2)

theorem bondB1CoeffLD_def (p r : ℝ) :
    bondB1CoeffLD p r =
      (1 - p) * (1 - r) *
        (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2) :=
  rfl

/-- Subtracted $\mu(LDW)$ weight coefficient in the bond `(B1)` weight function $w_1$. -/
def bondB1CoeffLDW (p r : ℝ) : ℝ :=
  (1 - p) * (1 - r) *
    (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3)

theorem bondB1CoeffLDW_def (p r : ℝ) :
    bondB1CoeffLDW p r =
      (1 - p) * (1 - r) *
        (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3) :=
  rfl

/-- Subtracted $\mu(LDL)$ weight coefficient in the bond `(B1)` weight function $w_1$. -/
def bondB1CoeffLDL (p r : ℝ) : ℝ :=
  (1 - p) ^ 2 * (1 - r) * (1 - r ^ 2 + p * r ^ 2)

theorem bondB1CoeffLDL_def (p r : ℝ) :
    bondB1CoeffLDL p r = (1 - p) ^ 2 * (1 - r) * (1 - r ^ 2 + p * r ^ 2) :=
  rfl

/-- Subtracted $\mu(LWD)$ weight coefficient in the bond `(B1)` weight function $w_1$. -/
def bondB1CoeffLWD (p r : ℝ) : ℝ :=
  (1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2)

theorem bondB1CoeffLWD_def (p r : ℝ) :
    bondB1CoeffLWD p r =
      (1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2) :=
  rfl

/-- Mapping $(r', s') \in [0, 1/50]^2$ to $(p, r) = (2 s' - s'^2, r' / (1 - s'))$ keeps $(p, r)$
inside $[0, 1/20]^2$. -/
theorem bondB1_param_bounds {r' s' : ℝ}
    (hr' : 0 ≤ r' ∧ r' ≤ 1 / 50) (hs' : 0 ≤ s' ∧ s' ≤ 1 / 50) :
    (0 ≤ 2 * s' - s' ^ 2 ∧ 2 * s' - s' ^ 2 ≤ 1 / 20) ∧
      (0 ≤ r' / (1 - s') ∧ r' / (1 - s') ≤ 1 / 20) := by
  rcases hr' with ⟨hr0, hr1⟩; rcases hs' with ⟨hs0, hs1⟩
  have h1s : 0 < 1 - s' := by linarith
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨div_nonneg hr0 h1s.le, ?_⟩⟩
  rw [div_le_iff₀ h1s]
  linarith

/-- Strict inequality $r < p$ for any $(p, r) \in [0, 1/20]^2$ with $p + r > 0$ satisfying
`BondTransformedIneq p r`. -/
theorem bondB1_lt_of_transformed {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20)
    (hpos : 0 < p + r) (htrans : BondTransformedIneq p r) :
    r < p := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [BondTransformedIneq_def] at htrans
  by_contra h_not
  have hpr : p ≤ r := le_of_not_gt h_not
  have hr_pos : 0 < r := by linarith
  have h_rhs : 3 * p ^ 2 / 2 + 8 * p * r + 11 * r ^ 2 / 2 ≤ 15 * r ^ 2 := by nlinarith
  have h_15r : 15 * r ^ 2 < 2 * r := by nlinarith
  have h_lhs :
      2 * r ≤ 2 * r + 9 * p ^ 3 / 2 + 16 * p ^ 2 * r + 43 * p * r ^ 2 / 2 + 5 * r ^ 3 := by
    have : 0 ≤ 9 * p ^ 3 / 2 + 16 * p ^ 2 * r + 43 * p * r ^ 2 / 2 + 5 * r ^ 3 := by positivity
    linarith
  linarith

/-- Strict positivity $(1 - s')(2 s' - s'^2) - r' > 0$ for $(r', s') \in [0, 1/50]^2$ with
$r' + s' > 0$ under the transformed bond inequality. -/
theorem bondB1_diff_pos_of_transformed {r' s' : ℝ}
    (hr' : 0 ≤ r' ∧ r' ≤ 1 / 50) (hs' : 0 ≤ s' ∧ s' ≤ 1 / 50)
    (hpos : 0 < r' + s')
    (htrans : BondTransformedIneq (2 * s' - s' ^ 2) (r' / (1 - s'))) :
    0 < (1 - s') * (2 * s' - s' ^ 2) - r' := by
  have hb := bondB1_param_bounds hr' hs'
  rcases hr' with ⟨hr0, _⟩; rcases hs' with ⟨hs0, hs1⟩
  have h1s : 0 < 1 - s' := by linarith
  have hpr_pos : 0 < (2 * s' - s' ^ 2) + r' / (1 - s') := by
    by_cases hs_zero : s' = 0
    · subst hs_zero
      have hr_pos : 0 < r' := by linarith
      linarith
    · have hs_pos : 0 < s' := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      have hp_pos : 0 < 2 * s' - s' ^ 2 := by nlinarith
      have hr_nn : 0 ≤ r' / (1 - s') := div_nonneg hr0 h1s.le
      linarith
  have hlt := bondB1_lt_of_transformed hb.1 hb.2 hpr_pos htrans
  have hlt' : r' < (2 * s' - s' ^ 2) * (1 - s') := (div_lt_iff₀ h1s).mp hlt
  linarith

/-- Non-negativity of `bondB1CoeffLD` on $[0, 1/20]^2$ under `BondTransformedIneq p r`. -/
theorem bondB1CoeffLD_nonneg {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) (htrans : BondTransformedIneq p r) :
    0 ≤ bondB1CoeffLD p r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [BondTransformedIneq_def] at htrans
  rw [bondB1CoeffLD_def]
  have hop : 0 ≤ (1 - p) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h4r : 4 * r ≤ 3 * p ^ 2 + 16 * p * r + 11 * r ^ 2 - 9 * p ^ 3 - 32 * p ^ 2 * r
      - 43 * p * r ^ 2 - 10 * r ^ 3 := by linarith
  have h_step1 :
      -2 * p + 4 * r - p ^ 2 - 3 * r ^ 2 - 2 * p * r + 2 * p ^ 2 * r + 6 * p * r ^ 2 ≤
        -2 * p + 2 * p ^ 2 + 14 * p * r + 8 * r ^ 2 - 9 * p ^ 3 - 30 * p ^ 2 * r
          - 37 * p * r ^ 2 - 10 * r ^ 3 := by linarith
  have h8r2 : 8 * r ^ 2 ≤ (3 * p ^ 2 + 16 * p * r + 11 * r ^ 2) ^ 2 := by
    have h4r_nn : 0 ≤ 4 * r := by linarith
    have h4r_le : 4 * r ≤ 3 * p ^ 2 + 16 * p * r + 11 * r ^ 2 := by
      have : 0 ≤ 9 * p ^ 3 + 32 * p ^ 2 * r + 43 * p * r ^ 2 + 10 * r ^ 3 := by positivity
      linarith
    have hsq : (4 * r) ^ 2 ≤ (3 * p ^ 2 + 16 * p * r + 11 * r ^ 2) ^ 2 :=
      sq_le_sq' (by linarith) h4r_le
    nlinarith
  have h_step2 :
      -2 * p + 2 * p ^ 2 + 14 * p * r + (3 * p ^ 2 + 16 * p * r + 11 * r ^ 2) ^ 2
        - 9 * p ^ 3 - 30 * p ^ 2 * r - 37 * p * r ^ 2 - 10 * r ^ 3 =
      -(p * (2 - 2 * p - 14 * r + 9 * p ^ 2 - 9 * p ^ 3) + p ^ 2 * r * (30 - 96 * p - 322 * r)
        + p * r ^ 2 * (37 - 352 * r) + r ^ 3 * (10 - 121 * r)) := by ring
  have hc1 : 0 ≤ 2 - 2 * p - 14 * r + 9 * p ^ 2 - 9 * p ^ 3 := by nlinarith
  have hc2 : 0 ≤ 30 - 96 * p - 322 * r := by linarith
  have hc3 : 0 ≤ 37 - 352 * r := by linarith
  have hc4 : 0 ≤ 10 - 121 * r := by linarith
  have h_pos : 0 ≤ p * (2 - 2 * p - 14 * r + 9 * p ^ 2 - 9 * p ^ 3)
      + p ^ 2 * r * (30 - 96 * p - 322 * r) + p * r ^ 2 * (37 - 352 * r)
      + r ^ 3 * (10 - 121 * r) := by positivity
  have h_in :
      0 ≤ 2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2 := by
    linarith
  exact mul_nonneg hop h_in

/-- Non-negativity of `bondB1CoeffLDW` on $[0, 1/20]^2$. -/
theorem bondB1CoeffLDW_nonneg {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    0 ≤ bondB1CoeffLDW p r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [bondB1CoeffLDW_def]
  have hop : 0 ≤ (1 - p) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h_id :
      3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3 =
        r * (3 - p - 4 * p * r - r ^ 2) + 2 * p ^ 2 * (1 - r) + 2 * r ^ 2 := by ring
  have hc1 : 0 ≤ 3 - p - 4 * p * r - r ^ 2 := by nlinarith
  have hc2 : 0 ≤ 1 - r := by linarith
  have h_in :
      0 ≤ 3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3 := by
    rw [h_id]; positivity
  exact mul_nonneg hop h_in

/-- Non-negativity of `bondB1CoeffLDL` on $[0, 1/20]^2$. -/
theorem bondB1CoeffLDL_nonneg {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    0 ≤ bondB1CoeffLDL p r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [bondB1CoeffLDL_def]
  have h1 : 0 ≤ (1 - p) ^ 2 := by positivity
  have h2 : 0 ≤ 1 - r := by linarith
  have h3 : 0 ≤ 1 - r ^ 2 + p * r ^ 2 := by nlinarith
  positivity

/-- Non-negativity of `bondB1CoeffLWD` on $[0, 1/20]^2$. -/
theorem bondB1CoeffLWD_nonneg {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    0 ≤ bondB1CoeffLWD p r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [bondB1CoeffLWD_def]
  have hop : 0 ≤ (1 - p) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have h_id :
      2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2 =
        2 * p + r + p ^ 2 * (1 - r) + r ^ 2 * (2 - 5 * p) := by ring
  have hc1 : 0 ≤ 1 - r := by linarith
  have hc2 : 0 ≤ 2 - 5 * p := by linarith
  have h_in : 0 ≤ 2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2 := by
    rw [h_id]; positivity
  exact mul_nonneg hop h_in

/-- Intermediate upper bounds on the $q = 0$ weight coefficients in Section 9.2 on
$[0, 1/20]^2$. -/
theorem bondB1_intermediate_bounds {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    -(2 - (1 - p) * (1 - r) *
          (2 + 2 * p + r - r ^ 2 + 2 * p * r ^ 2 - p ^ 2 * r - p ^ 2 * r ^ 2)) ≤
        (1 - p) * (1 - r) *
          (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
            - 3 * p ^ 2 * r ^ 2) ∧
      (1 - p) * (1 - r) *
          (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
            - 3 * p ^ 2 * r ^ 2) + p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) ≤ 0 ∧
      -(1 - (1 - p + 4 * r - r ^ 2 * (2 - 3 * p) - r ^ 3 * (1 - p) - p ^ 2 * r ^ 2) *
          (1 - p) * (1 - r)) + r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r) ≤
        -bondB1CoeffLD p r ∧
      -r * (1 - p) ^ 2 * (1 - r) * (1 - p - r)
          - r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)
          + (1 - p) * (1 - r) *
            (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
              - 3 * p ^ 2 * r ^ 2) ≤
        -bondB1CoeffLDW p r ∧
      -(1 - p) ^ 2 * (1 - r) * ((1 - r) * (1 - r ^ 2 * (1 - p)) - p * r ^ 2)
          - r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r) =
        -bondB1CoeffLDL p r ∧
      -(1 - (1 - p - r ^ 2 + p * r + 3 * p * r ^ 2 - p ^ 2 * r - 2 * p ^ 2 * r ^ 2) *
          (1 - p) * (1 - r)) ≤
        -bondB1CoeffLWD p r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · suffices h : 0 ≤ (1 - p) * (1 - r) *
        (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
          - 3 * p ^ 2 * r ^ 2) -
        (-(2 - (1 - p) * (1 - r) *
          (2 + 2 * p + r - r ^ 2 + 2 * p * r ^ 2 - p ^ 2 * r - p ^ 2 * r ^ 2))) by linarith
    let up : ℝ := 1 / 20 - p
    have hup : 0 ≤ up := by dsimp [up]; linarith
    let ur : ℝ := 1 / 20 - r
    have hur : 0 ≤ ur := by dsimp [ur]; linarith
    have h_eq :
        (1 - p) * (1 - r) *
            (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
              - 3 * p ^ 2 * r ^ 2) -
          (-(2 - (1 - p) * (1 - r) *
            (2 + 2 * p + r - r ^ 2 + 2 * p * r ^ 2 - p ^ 2 * r - p ^ 2 * r ^ 2))) =
        p * r ^ 2 * 6 * ur + p ^ 2 * r * (6 * up + 12 * ur) + p ^ 2 * r ^ 3 * 2 * up
        + 2 * r ^ 3 + (57 / 10) * p * r ^ 2 + (51 / 10) * p ^ 2 * r
        + (59 / 10) * p ^ 2 * r ^ 3 + 2 * p ^ 3 + 6 * p ^ 3 * r ^ 2 := by
      dsimp [up, ur]; ring
    rw [h_eq]; positivity
  · have hop : 0 ≤ (1 - p) * (1 - r) := mul_nonneg (by linarith) (by linarith)
    have h_id :
        (1 - p) * (1 - r) *
            (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
              - 3 * p ^ 2 * r ^ 2) + p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) =
          -((1 - p) * (1 - r) *
            (r + p * r * (1 - 2 * p) + 2 * p ^ 2 * (1 + 2 * r ^ 2) + r ^ 2 * (3 - 7 * p))) := by
      ring
    have hc1 : 0 ≤ 1 - 2 * p := by linarith
    have hc2 : 0 ≤ 3 - 7 * p := by linarith
    have h_nn : 0 ≤ (1 - p) * (1 - r) *
        (r + p * r * (1 - 2 * p) + 2 * p ^ 2 * (1 + 2 * r ^ 2) + r ^ 2 * (3 - 7 * p)) := by
      positivity
    linarith
  · rw [bondB1CoeffLD_def]
    suffices h : 0 ≤ -(1 - p) * (1 - r) *
        (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2) -
        (-(1 - (1 - p + 4 * r - r ^ 2 * (2 - 3 * p) - r ^ 3 * (1 - p) - p ^ 2 * r ^ 2) *
            (1 - p) * (1 - r)) +
          r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)) by linarith
    let up : ℝ := 1 / 20 - p
    have hup : 0 ≤ up := by dsimp [up]; linarith
    let ur : ℝ := 1 / 20 - r
    have hur : 0 ≤ ur := by dsimp [ur]; linarith
    have h_eq :
        -(1 - p) * (1 - r) *
            (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2) -
          (-(1 - (1 - p + 4 * r - r ^ 2 * (2 - 3 * p) - r ^ 3 * (1 - p) - p ^ 2 * r ^ 2) *
              (1 - p) * (1 - r)) +
            r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)) =
        r ^ 3 * 2 * ur + p * r ^ 2 * 8 * ur + p * r ^ 4 * 4 * up
        + p ^ 2 * r * (3 * up + 3 * ur) + (29 / 10) * r ^ 3 + (13 / 5) * p * r ^ 2
        + (24 / 5) * p * r ^ 4 + (27 / 10) * p ^ 2 * r + 4 * p ^ 2 * r ^ 3 + p ^ 3
        + p ^ 3 * r ^ 3 + p ^ 3 * r ^ 4 := by
      dsimp [up, ur]; ring
    rw [h_eq]; positivity
  · rw [bondB1CoeffLDW_def]
    suffices h : 0 ≤ -(1 - p) * (1 - r) *
        (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3) -
        (-r * (1 - p) ^ 2 * (1 - r) * (1 - p - r)
          - r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)
          + (1 - p) * (1 - r) *
            (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
              - 3 * p ^ 2 * r ^ 2)) by linarith
    let up : ℝ := 1 / 20 - p
    have hup : 0 ≤ up := by dsimp [up]; linarith
    let ur : ℝ := 1 / 20 - r
    have hur : 0 ≤ ur := by dsimp [ur]; linarith
    have h_eq :
        -(1 - p) * (1 - r) *
            (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3) -
          (-r * (1 - p) ^ 2 * (1 - r) * (1 - p - r)
            - r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)
            + (1 - p) * (1 - r) *
              (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r + 6 * p * r ^ 2
                - 3 * p ^ 2 * r ^ 2)) =
        p * r ^ 3 * 2 * ur + p ^ 2 * r ^ 2 * (2 * up + 5 * ur) + p ^ 2 * r ^ 4 * up
        + (19 / 10) * p * r ^ 3 + (33 / 20) * p ^ 2 * r ^ 2 + (59 / 20) * p ^ 2 * r ^ 4
        + 3 * p ^ 3 * r ^ 3 := by
      dsimp [up, ur]; ring
    rw [h_eq]; positivity
  · rw [bondB1CoeffLDL_def]; ring
  · rw [bondB1CoeffLWD_def]
    suffices h : 0 ≤ -(1 - p) * (1 - r) *
        (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2) -
        (-(1 - (1 - p - r ^ 2 + p * r + 3 * p * r ^ 2 - p ^ 2 * r - 2 * p ^ 2 * r ^ 2) *
          (1 - p) * (1 - r))) by linarith
    let up : ℝ := 1 / 20 - p
    have hup : 0 ≤ up := by dsimp [up]; linarith
    let ur : ℝ := 1 / 20 - r
    have hur : 0 ≤ ur := by dsimp [ur]; linarith
    have h_eq :
        -(1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2) -
          (-(1 - (1 - p - r ^ 2 + p * r + 3 * p * r ^ 2 - p ^ 2 * r - 2 * p ^ 2 * r ^ 2) *
            (1 - p) * (1 - r))) =
        p * r ^ 2 * 3 * ur + p ^ 2 * r * (3 * up + 3 * ur) + r ^ 3 + (57 / 20) * p * r ^ 2
        + (27 / 10) * p ^ 2 * r + p ^ 3 + 2 * p ^ 3 * r ^ 3 := by
      dsimp [up, ur]; ring
    rw [h_eq]; positivity

/-- Final upper bound on the $\mu(WWDD)$ coefficient in $w_1(\widehat{G}_{p,0,r}\mu)$ on
$[0, 1/20]^2$. -/
theorem bondB1_final_WWDD_bound {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    (1 - p) * (1 - r) * (p - r - 3 * p ^ 2 - 3 * r ^ 2 - p * r + 2 * p ^ 2 * r + 6 * p * r ^ 2)
        - (1 / 2) * bondB1CoeffLD p r * ((1 - p) ^ 2 * (1 - r))
        - bondB1CoeffLDW p r * (p * (1 - p) ^ 2 * (1 - r))
        - bondB1CoeffLDL p r * (r ^ 2 * (1 - p) ^ 3 * (1 - r))
        - bondB1CoeffLWD p r * (p * (1 - p) ^ 2 * (1 - r) * (1 + r)) ≤
      (1 / 2) * (1 - p) * (1 - r) *
        (9 * p ^ 3 / 2 + 16 * p ^ 2 * r - 3 * p ^ 2 / 2 + 43 * p * r ^ 2 / 2 - 8 * p * r
          + 5 * r ^ 3 - 11 * r ^ 2 / 2 + 2 * r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [bondB1CoeffLD_def, bondB1CoeffLDW_def, bondB1CoeffLDL_def, bondB1CoeffLWD_def]
  suffices h : 0 ≤
      (1 / 2) * (1 - p) * (1 - r) *
        (9 * p ^ 3 / 2 + 16 * p ^ 2 * r - 3 * p ^ 2 / 2 + 43 * p * r ^ 2 / 2 - 8 * p * r
          + 5 * r ^ 3 - 11 * r ^ 2 / 2 + 2 * r) -
      ((1 - p) * (1 - r) *
          (p - r - 3 * p ^ 2 - 3 * r ^ 2 - p * r + 2 * p ^ 2 * r + 6 * p * r ^ 2)
        - (1 / 2) * ((1 - p) * (1 - r) *
            (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2)) *
          ((1 - p) ^ 2 * (1 - r))
        - ((1 - p) * (1 - r) *
            (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3)) *
          (p * (1 - p) ^ 2 * (1 - r))
        - ((1 - p) ^ 2 * (1 - r) * (1 - r ^ 2 + p * r ^ 2)) * (r ^ 2 * (1 - p) ^ 3 * (1 - r))
        - ((1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2)) *
          (p * (1 - p) ^ 2 * (1 - r) * (1 + r))) by linarith
  let up : ℝ := 1 / 20 - p
  have hup : 0 ≤ up := by dsimp [up]; linarith
  let ur : ℝ := 1 / 20 - r
  have hur : 0 ≤ ur := by dsimp [ur]; linarith
  have h_eq :
      (1 / 2) * (1 - p) * (1 - r) *
          (9 * p ^ 3 / 2 + 16 * p ^ 2 * r - 3 * p ^ 2 / 2 + 43 * p * r ^ 2 / 2 - 8 * p * r
            + 5 * r ^ 3 - 11 * r ^ 2 / 2 + 2 * r) -
        ((1 - p) * (1 - r) *
            (p - r - 3 * p ^ 2 - 3 * r ^ 2 - p * r + 2 * p ^ 2 * r + 6 * p * r ^ 2)
          - (1 / 2) * ((1 - p) * (1 - r) *
              (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2)) *
            ((1 - p) ^ 2 * (1 - r))
          - ((1 - p) * (1 - r) *
              (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3)) *
            (p * (1 - p) ^ 2 * (1 - r))
          - ((1 - p) ^ 2 * (1 - r) * (1 - r ^ 2 + p * r ^ 2)) * (r ^ 2 * (1 - p) ^ 3 * (1 - r))
          - ((1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2)) *
            (p * (1 - p) ^ 2 * (1 - r) * (1 + r))) =
      r ^ 2 * (24 / 5) * ur + r ^ 3 * ur + r ^ 5 * (11 * up + ur)
      + p * r * ((57 / 4) * up + 19 * ur) + p * r ^ 3 * ur + p ^ 2 * (139 / 80) * up
      + p ^ 2 * r ^ 2 * (5 * up + (473 / 20) * ur) + p ^ 2 * r ^ 3 * 8 * up
      + p ^ 2 * r ^ 5 * (22 * up + 15 * ur) + p ^ 3 * (19 / 4) * up + p ^ 3 * r ^ 6 * 15 * up
      + p ^ 4 * r * (19 * up + (51 / 2) * ur) + p ^ 4 * r ^ 3 * (11 * up + 4 * ur)
      + p ^ 4 * r ^ 5 * 7 * up + p ^ 5 * 3 * up + p ^ 5 * r ^ 2 * 6 * up + p ^ 5 * r ^ 6 * up
      + (451 / 100) * r ^ 2 + (7 / 5) * r ^ 5 + (267 / 80) * p * r + (399 / 20) * p * r ^ 3
      + 6 * p * r ^ 6 + (4261 / 1600) * p ^ 2 + (10327 / 400) * p ^ 2 * r ^ 2
      + (1 / 2) * p ^ 2 * r ^ 4 + (403 / 20) * p ^ 2 * r ^ 5 + 12 * p ^ 3 * r
      + (9 / 2) * p ^ 3 * r ^ 4 + (77 / 4) * p ^ 3 * r ^ 6 + (241 / 40) * p ^ 4 * r
      + (105 / 4) * p ^ 4 * r ^ 3 + (273 / 20) * p ^ 4 * r ^ 5 + (127 / 20) * p ^ 5
      + (116 / 5) * p ^ 5 * r ^ 2 + p ^ 5 * r ^ 4 + (119 / 20) * p ^ 5 * r ^ 6 + 8 * p ^ 6 * r
      + 2 * p ^ 6 * r ^ 5 := by
    dsimp [up, ur]; ring
  rw [h_eq]; positivity

/-- Non-positivity of the final $\mu(WWDW)$ coefficient in $w_1(\widehat{G}_{p,0,r}\mu)$ on
$[0, 1/20]^2$. -/
theorem bondB1_final_WWDW_nonpos {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    (1 - p) ^ 2 * (1 - r) * (p - r + r ^ 2 * (1 - p))
        - (1 / 2) * bondB1CoeffLD p r * ((1 - p) ^ 2 * (1 - r))
        - bondB1CoeffLDW p r * (p * (1 - p) ^ 2 * (1 - r))
        - bondB1CoeffLDL p r * (r * (1 - p) ^ 3 * (1 - r))
        - bondB1CoeffLWD p r * (p * (1 - p) ^ 2 * (1 - r)) ≤ 0 := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [bondB1CoeffLD_def, bondB1CoeffLDW_def, bondB1CoeffLDL_def, bondB1CoeffLWD_def]
  suffices h : 0 ≤ -((1 - p) ^ 2 * (1 - r) * (p - r + r ^ 2 * (1 - p))
        - (1 / 2) * ((1 - p) * (1 - r) *
            (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2)) *
          ((1 - p) ^ 2 * (1 - r))
        - ((1 - p) * (1 - r) *
            (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3)) *
          (p * (1 - p) ^ 2 * (1 - r))
        - ((1 - p) ^ 2 * (1 - r) * (1 - r ^ 2 + p * r ^ 2)) * (r * (1 - p) ^ 3 * (1 - r))
        - ((1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2)) *
          (p * (1 - p) ^ 2 * (1 - r))) by linarith
  let up : ℝ := 1 / 20 - p
  have hup : 0 ≤ up := by dsimp [up]; linarith
  let ur : ℝ := 1 / 20 - r
  have hur : 0 ≤ ur := by dsimp [ur]; linarith
  have h_eq :
      -((1 - p) ^ 2 * (1 - r) * (p - r + r ^ 2 * (1 - p))
          - (1 / 2) * ((1 - p) * (1 - r) *
              (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2)) *
            ((1 - p) ^ 2 * (1 - r))
          - ((1 - p) * (1 - r) *
              (3 * r + 2 * p ^ 2 + 2 * r ^ 2 - p * r - 2 * p ^ 2 * r - 4 * p * r ^ 2 - r ^ 3)) *
            (p * (1 - p) ^ 2 * (1 - r))
          - ((1 - p) ^ 2 * (1 - r) * (1 - r ^ 2 + p * r ^ 2)) * (r * (1 - p) ^ 3 * (1 - r))
          - ((1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2)) *
            (p * (1 - p) ^ 2 * (1 - r))) =
      r ^ 2 * 4 * ur + r ^ 4 * ur + p * r * (13 * up + (19 / 2) * ur)
      + p * r ^ 3 * (7 * up + (27 / 2) * ur) + p ^ 2 * (21 / 8) * up
      + p ^ 2 * r ^ 4 * ((11 / 2) * up + 12 * ur) + p ^ 3 * (5 / 2) * up
      + p ^ 3 * r ^ 2 * 31 * ur + p ^ 3 * r ^ 5 * 14 * up
      + p ^ 4 * r * (21 * up + (73 / 2) * ur) + p ^ 4 * r ^ 3 * (403 / 20) * up
      + p ^ 5 * 3 * up + p ^ 5 * r ^ 2 * 9 * up + p ^ 5 * r ^ 3 * 3 * ur + p ^ 5 * r ^ 5 * up
      + (13 / 10) * r ^ 2 + (69 / 20) * r ^ 4 + (15 / 8) * p * r + (559 / 40) * p * r ^ 3
      + 5 * p * r ^ 5 + (219 / 160) * p ^ 2 + 14 * p ^ 2 * r ^ 2 + (125 / 8) * p ^ 2 * r ^ 4
      + 14 * p ^ 3 * r + (129 / 20) * p ^ 3 * r ^ 2 + (163 / 10) * p ^ 3 * r ^ 5
      + (41 / 8) * p ^ 4 * r + (17597 / 400) * p ^ 4 * r ^ 3 + (127 / 20) * p ^ 5
      + (621 / 20) * p ^ 5 * r ^ 2 + (119 / 20) * p ^ 5 * r ^ 5 + 9 * p ^ 6 * r
      + 2 * p ^ 6 * r ^ 3 + 2 * p ^ 6 * r ^ 4 := by
    dsimp [up, ur]; ring
  rw [h_eq]; positivity

/-- Final upper bound on the $\mu(WWWD)$ coefficient in $w_1(\widehat{G}_{p,0,r}\mu)$ on
$[0, 1/20]^2$. -/
theorem bondB1_final_WWWD_bound {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    p * (1 - p) ^ 2 * (1 - r) ^ 2
        - (1 / 2) * bondB1CoeffLD p r * ((1 - p) ^ 2 * (1 - r))
        - bondB1CoeffLWD p r * (p * (1 - p) ^ 2 * (1 - r)) ≤
      9 * p ^ 3 / 2 + 16 * p ^ 2 * r - 3 * p ^ 2 / 2 + 43 * p * r ^ 2 / 2 - 8 * p * r
        + 5 * r ^ 3 - 11 * r ^ 2 / 2 + 2 * r := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  rw [bondB1CoeffLD_def, bondB1CoeffLWD_def]
  suffices h : 0 ≤
      (9 * p ^ 3 / 2 + 16 * p ^ 2 * r - 3 * p ^ 2 / 2 + 43 * p * r ^ 2 / 2 - 8 * p * r
        + 5 * r ^ 3 - 11 * r ^ 2 / 2 + 2 * r) -
      (p * (1 - p) ^ 2 * (1 - r) ^ 2
        - (1 / 2) * ((1 - p) * (1 - r) *
            (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2)) *
          ((1 - p) ^ 2 * (1 - r))
        - ((1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2)) *
          (p * (1 - p) ^ 2 * (1 - r))) by linarith
  let up : ℝ := 1 / 20 - p
  have hup : 0 ≤ up := by dsimp [up]; linarith
  let ur : ℝ := 1 / 20 - r
  have hur : 0 ≤ ur := by dsimp [ur]; linarith
  have h_eq :
      (9 * p ^ 3 / 2 + 16 * p ^ 2 * r - 3 * p ^ 2 / 2 + 43 * p * r ^ 2 / 2 - 8 * p * r
          + 5 * r ^ 3 - 11 * r ^ 2 / 2 + 2 * r) -
        (p * (1 - p) ^ 2 * (1 - r) ^ 2
          - (1 / 2) * ((1 - p) * (1 - r) *
              (2 * p - 4 * r + p ^ 2 + 3 * r ^ 2 + 2 * p * r - 2 * p ^ 2 * r - 6 * p * r ^ 2)) *
            ((1 - p) ^ 2 * (1 - r))
          - ((1 - p) * (1 - r) * (2 * p + r + p ^ 2 + 2 * r ^ 2 - p ^ 2 * r - 5 * p * r ^ 2)) *
            (p * (1 - p) ^ 2 * (1 - r))) =
      p * r ^ 3 * (11 / 2) * ur + p ^ 2 * r ^ 2 * ((573 / 40) * up + (371 / 20) * ur)
      + p ^ 2 * r ^ 3 * 11 * up + p ^ 3 * r * (183 / 20) * up + p ^ 3 * r ^ 2 * (13 / 2) * up
      + p ^ 4 * r * 3 * up + p ^ 4 * r ^ 3 * (12 * up + 14 * ur) + p ^ 5 * up
      + p ^ 5 * r ^ 2 * 3 * up + (3 / 2) * r ^ 4 + (749 / 40) * p * r ^ 3
      + (4537 / 160) * p ^ 2 * r ^ 2 + (5 / 2) * p ^ 2 * r ^ 4 + (7417 / 400) * p ^ 3 * r
      + (21 / 2) * p ^ 3 * r ^ 4 + (7 / 2) * p ^ 4 + (247 / 10) * p ^ 4 * r ^ 3
      + (9 / 20) * p ^ 5 + (187 / 20) * p ^ 5 * r ^ 2 + 5 * p ^ 5 * r ^ 4 + 3 * p ^ 6 * r
      + p ^ 6 * r ^ 3 := by
    dsimp [up, ur]; ring
  rw [h_eq]; positivity

/-- Quadratic dissipation bound on the $\mu(DD)$ coefficient in $w_1(\widehat{G}_{p,0,r}\mu)$
on $[0, 1/20]^2$. -/
theorem bondB1_updated_DD_bound {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20) :
    -(1 - (1 + p + p * r - p ^ 2 * r) * (1 - p) * (1 - r) * (1 + r)) ≤
      -(1 - p) * (1 - r) * (p - r) ^ 2 := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  suffices h : 0 ≤ -(1 - p) * (1 - r) * (p - r) ^ 2 -
      (-(1 - (1 + p + p * r - p ^ 2 * r) * (1 - p) * (1 - r) * (1 + r))) by linarith
  let up : ℝ := 1 / 20 - p
  have hup : 0 ≤ up := by dsimp [up]; linarith
  let ur : ℝ := 1 / 20 - r
  have hur : 0 ≤ ur := by dsimp [ur]; linarith
  have h_eq :
      -(1 - p) * (1 - r) * (p - r) ^ 2 -
        (-(1 - (1 + p + p * r - p ^ 2 * r) * (1 - p) * (1 - r) * (1 + r))) =
      p * r * ur + p ^ 2 * r * 2 * up + p ^ 2 * r ^ 2 * 2 * ur + r ^ 3 + (19 / 20) * p * r
      + (9 / 10) * p ^ 2 * r + (9 / 10) * p ^ 2 * r ^ 2 + p ^ 3 + p ^ 3 * r ^ 3 := by
    dsimp [up, ur]; ring
  rw [h_eq]; positivity

/-- Simplified small-parameter bond inequality
$4 r' \le 3 (1 - s')(2 s' - s'^2)^2 (1 - 6 s' + 3 s'^2)$ on $[0, 1/50]^2$ implies
`BondTransformedIneq (2 * s' - s' ^ 2) (r' / (1 - s'))`. -/
theorem bondSimplifiedRegime_implies_transformed {r' s' : ℝ}
    (hr' : 0 ≤ r' ∧ r' ≤ 1 / 50) (hs' : 0 ≤ s' ∧ s' ≤ 1 / 50)
    (hsimp : 4 * r' ≤ 3 * (1 - s') * (2 * s' - s' ^ 2) ^ 2 * (1 - 6 * s' + 3 * s' ^ 2)) :
    BondTransformedIneq (2 * s' - s' ^ 2) (r' / (1 - s')) := by
  have hb := bondB1_param_bounds hr' hs'
  rcases hb with ⟨⟨hp0, hp1⟩, ⟨hr0, hr1⟩⟩
  rcases hs' with ⟨_, hs1⟩
  have h1s : 0 < 1 - s' := by linarith
  let p : ℝ := 2 * s' - s' ^ 2
  let r : ℝ := r' / (1 - s')
  change BondTransformedIneq p r
  rw [BondTransformedIneq_def]
  have h4r : 4 * r ≤ 3 * p ^ 2 * (1 - 3 * p) := by
    dsimp [r]
    rw [show 4 * (r' / (1 - s')) = (4 * r') / (1 - s') by ring, div_le_iff₀ h1s]
    have h_rhs :
        3 * (1 - s') * (2 * s' - s' ^ 2) ^ 2 * (1 - 6 * s' + 3 * s' ^ 2) =
          3 * p ^ 2 * (1 - 3 * p) * (1 - s') := by
      dsimp [p]; ring
    linarith
  have hc1 : 0 ≤ 16 - 32 * p - 43 * r := by linarith
  have hc2 : 0 ≤ 11 - 10 * r := by linarith
  have h_rem : 0 ≤ r * (p * (16 - 32 * p - 43 * r) + r * (11 - 10 * r)) := by positivity
  linarith

/-! ### 2. Section 9.4: Bond Percolation Regime `(B3)` Symmetric Weight Polynomials -/

/-- Subtracted $\mu(WDW)$ weight polynomial in the symmetric bond `(B3)` weight function. -/
def bondB3CoeffWDW (r : ℝ) : ℝ := 2 * r ^ 2 - 5 * r ^ 3 + 2 * r ^ 4

theorem bondB3CoeffWDW_def (r : ℝ) : bondB3CoeffWDW r = 2 * r ^ 2 - 5 * r ^ 3 + 2 * r ^ 4 := rfl

/-- Subtracted $\mu(WDL)$ weight polynomial in the symmetric bond `(B3)` weight function. -/
def bondB3CoeffWDL (r : ℝ) : ℝ := 3 * r - 10 * r ^ 2 + 10 * r ^ 3 - 4 * r ^ 4

theorem bondB3CoeffWDL_def (r : ℝ) :
    bondB3CoeffWDL r = 3 * r - 10 * r ^ 2 + 10 * r ^ 3 - 4 * r ^ 4 := rfl

/-- Subtracted $\mu(DDW)$ weight polynomial in the symmetric bond `(B3)` weight function. -/
def bondB3CoeffDDW (r : ℝ) : ℝ := 7 * r ^ 2 - 7 * r ^ 3 + 2 * r ^ 4

theorem bondB3CoeffDDW_def (r : ℝ) : bondB3CoeffDDW r = 7 * r ^ 2 - 7 * r ^ 3 + 2 * r ^ 4 := rfl

/-- Subtracted $\mu(DDL)$ weight polynomial in the symmetric bond `(B3)` weight function. -/
def bondB3CoeffDDL (r : ℝ) : ℝ := 2 * r - 2 * r ^ 2 + 5 * r ^ 3 - 2 * r ^ 4

theorem bondB3CoeffDDL_def (r : ℝ) :
    bondB3CoeffDDL r = 2 * r - 2 * r ^ 2 + 5 * r ^ 3 - 2 * r ^ 4 := rfl

/-- Subtracted $\mu(LDL)$ weight polynomial in the symmetric bond `(B3)` weight function. -/
def bondB3CoeffLDL (r : ℝ) : ℝ := 1 - 4 * r + 6 * r ^ 2 - 5 * r ^ 3 + 2 * r ^ 4

theorem bondB3CoeffLDL_def (r : ℝ) :
    bondB3CoeffLDL r = 1 - 4 * r + 6 * r ^ 2 - 5 * r ^ 3 + 2 * r ^ 4 := rfl

/-- Subtracted $\mu(WLD)$ (and $\mu(DLD)$) weight polynomial in the symmetric bond `(B3)` weight
function. -/
def bondB3CoeffWLD (r : ℝ) : ℝ := 4 * r ^ 2 - r ^ 3 + 2 * r ^ 4

theorem bondB3CoeffWLD_def (r : ℝ) : bondB3CoeffWLD r = 4 * r ^ 2 - r ^ 3 + 2 * r ^ 4 := rfl

/-- Subtracted $\mu(LLD)$ weight polynomial in the symmetric bond `(B3)` weight function. -/
def bondB3CoeffLLD (r : ℝ) : ℝ := 3 * r ^ 2 + 3 * r ^ 3 - 2 * r ^ 4

theorem bondB3CoeffLLD_def (r : ℝ) : bondB3CoeffLLD r = 3 * r ^ 2 + 3 * r ^ 3 - 2 * r ^ 4 := rfl

/-- Subtracted $\mu(WWD)$ (and $\mu(DWD)$) weight polynomial in the symmetric bond `(B3)` weight
function. -/
def bondB3CoeffWWD (r : ℝ) : ℝ := 2 * r + 8 * r ^ 2 - 9 * r ^ 3 + 2 * r ^ 4

theorem bondB3CoeffWWD_def (r : ℝ) :
    bondB3CoeffWWD r = 2 * r + 8 * r ^ 2 - 9 * r ^ 3 + 2 * r ^ 4 := rfl

/-- Subtracted $\mu(DDD)$ dissipation polynomial in the symmetric bond `(B3)` weight inequality. -/
def bondB3CoeffDDD (r : ℝ) : ℝ := 5 * r ^ 2 - 2 * r ^ 3

theorem bondB3CoeffDDD_def (r : ℝ) : bondB3CoeffDDD r = 5 * r ^ 2 - 2 * r ^ 3 := rfl

/-- Degree-$10$ $\mu(LWD)$ dissipation polynomial in the symmetric bond `(B3)` weight inequality. -/
def bondB3PolyLWD (r : ℝ) : ℝ :=
  1 - 10 * r + 7 * r ^ 2 + 64 * r ^ 4 - 292 * r ^ 5 + 583 * r ^ 6 - 663 * r ^ 7 + 447 * r ^ 8
    - 168 * r ^ 9 + 28 * r ^ 10

theorem bondB3PolyLWD_def (r : ℝ) :
    bondB3PolyLWD r =
      1 - 10 * r + 7 * r ^ 2 + 64 * r ^ 4 - 292 * r ^ 5 + 583 * r ^ 6 - 663 * r ^ 7 + 447 * r ^ 8
        - 168 * r ^ 9 + 28 * r ^ 10 :=
  rfl

/-- Non-negativity of all nine subtracted weight and dissipation polynomial coefficients for
$r \in [0.10883, 1/2]$. -/
theorem bondB3_coeffs_nonneg {r : ℝ} (hr : (10883 : ℝ) / 100000 ≤ r ∧ r ≤ 1 / 2) :
    0 ≤ bondB3CoeffWDW r ∧ 0 ≤ bondB3CoeffWDL r ∧ 0 ≤ bondB3CoeffDDW r ∧
      0 ≤ bondB3CoeffDDL r ∧ 0 ≤ bondB3CoeffLDL r ∧ 0 ≤ bondB3CoeffWLD r ∧
      0 ≤ bondB3CoeffLLD r ∧ 0 ≤ bondB3CoeffWWD r ∧ 0 ≤ bondB3CoeffDDD r := by
  rcases hr with ⟨hr0, hr1⟩
  have hr_nn : 0 ≤ r := by linarith
  have h12r : 0 ≤ 1 - 2 * r := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bondB3CoeffWDW_def]
    have h_eq : 2 * r ^ 2 - 5 * r ^ 3 + 2 * r ^ 4 = r ^ 2 * (2 - r) * (1 - 2 * r) := by ring
    have hc : 0 ≤ 2 - r := by linarith
    rw [h_eq]; positivity
  · rw [bondB3CoeffWDL_def]
    have h_eq : 3 * r - 10 * r ^ 2 + 10 * r ^ 3 - 4 * r ^ 4 =
        r * (1 - 2 * r) * (2 * (r - 1) ^ 2 + 1) := by ring
    rw [h_eq]; positivity
  · rw [bondB3CoeffDDW_def]
    have h_eq : 7 * r ^ 2 - 7 * r ^ 3 + 2 * r ^ 4 =
        r ^ 2 * (2 * (r - 7 / 4) ^ 2 + 7 / 8) := by ring
    rw [h_eq]; positivity
  · rw [bondB3CoeffDDL_def]
    have h_eq : 2 * r - 2 * r ^ 2 + 5 * r ^ 3 - 2 * r ^ 4 =
        2 * r * (1 - r) + r ^ 3 * (5 - 2 * r) := by ring
    have hc1 : 0 ≤ 1 - r := by linarith
    have hc2 : 0 ≤ 5 - 2 * r := by linarith
    rw [h_eq]; positivity
  · rw [bondB3CoeffLDL_def]
    have h_eq : 1 - 4 * r + 6 * r ^ 2 - 5 * r ^ 3 + 2 * r ^ 4 =
        (1 - r) * (1 - 2 * r) * ((r - 1 / 2) ^ 2 + 3 / 4) := by ring
    have hc1 : 0 ≤ 1 - r := by linarith
    rw [h_eq]; positivity
  · rw [bondB3CoeffWLD_def]
    have h_eq : 4 * r ^ 2 - r ^ 3 + 2 * r ^ 4 = r ^ 2 * (4 - r + 2 * r ^ 2) := by ring
    have hc : 0 ≤ 4 - r + 2 * r ^ 2 := by nlinarith
    rw [h_eq]; positivity
  · rw [bondB3CoeffLLD_def]
    have h_eq : 3 * r ^ 2 + 3 * r ^ 3 - 2 * r ^ 4 = r ^ 2 * (3 + r * (3 - 2 * r)) := by ring
    have hc : 0 ≤ 3 - 2 * r := by linarith
    rw [h_eq]; positivity
  · rw [bondB3CoeffWWD_def]
    have h_eq : 2 * r + 8 * r ^ 2 - 9 * r ^ 3 + 2 * r ^ 4 =
        2 * r + r ^ 2 * (8 - 9 * r + 2 * r ^ 2) := by ring
    have hc : 0 ≤ 8 - 9 * r + 2 * r ^ 2 := by nlinarith
    rw [h_eq]; positivity
  · rw [bondB3CoeffDDD_def]
    have h_eq : 5 * r ^ 2 - 2 * r ^ 3 = r ^ 2 * (5 - 2 * r) := by ring
    have hc : 0 ≤ 5 - 2 * r := by linarith
    rw [h_eq]; positivity

/-- Algebraic pushforward combination identity producing `bondB3PolyLWD r` in Section 9.4. -/
theorem bondB3_combination_eq (r : ℝ) :
    -(-1 + 8 * r - 5 * r ^ 2 + 3 * r ^ 3 - 2 * r ^ 4)
      - bondB3CoeffWDW r * ((1 - r + r ^ 2) * (1 - r) * (1 - 2 * r) * (2 * r - r ^ 2))
      - bondB3CoeffWDL r * ((1 - r) * (1 - 2 * r) * (r - r ^ 2) * (2 * r - r ^ 2))
      - bondB3CoeffDDW r * ((1 - r + r ^ 2) * (1 - r) * (1 - 2 * r) * (r - 2 * r ^ 2))
      - bondB3CoeffDDL r * ((r - r ^ 2) * (1 - r) * (1 - 2 * r) * (r - 2 * r ^ 2))
      - bondB3CoeffLDL r * ((r - r ^ 2) * (1 - r) * (1 - 2 * r) * r ^ 2)
      - bondB3CoeffWLD r * ((1 - r) * (1 - 2 * r) * (r - r ^ 2) * (1 - r + r ^ 2))
      - bondB3CoeffLLD r * ((1 - r) * (1 - 2 * r) * (r - r ^ 2) * r ^ 2)
      - bondB3CoeffWWD r * ((1 - r) * (1 - 2 * r) * (1 - r + r ^ 2) ^ 2) =
    bondB3PolyLWD r := by
  rw [bondB3CoeffWDW_def, bondB3CoeffWDL_def, bondB3CoeffDDW_def, bondB3CoeffDDL_def,
    bondB3CoeffLDL_def, bondB3CoeffWLD_def, bondB3CoeffLLD_def, bondB3CoeffWWD_def,
    bondB3PolyLWD_def]
  ring

/-- Exact degree-$10$ Bernstein certificate showing `bondB3PolyLWD r < 0` for all
$r \in [0.10883, 1/2]$. -/
theorem bondB3PolyLWD_neg {r : ℝ} (hr : (10883 : ℝ) / 100000 ≤ r ∧ r ≤ 1 / 2) :
    bondB3PolyLWD r < 0 := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB3PolyLWD_def]
  let u : ℝ := r - ((10883 : ℝ) / 100000)
  let v : ℝ := ((1 : ℝ) / 2) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 10 + v ^ 10 := by
    rcases le_total ((39117 / 100000 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      -((39117 / 100000 : ℝ) ^ 10 *
          (1 - 10 * r + 7 * r ^ 2 + 64 * r ^ 4 - 292 * r ^ 5 + 583 * r ^ 6 - 663 * r ^ 7
            + 447 * r ^ 8 - 168 * r ^ 9 + 28 * r ^ 10)) =
      (374564681670708557885251032576822102081357857 /
        25000000000000000000000000000000000000000000000000) * (u ^ 10 + v ^ 10)
      + (49999625435318329291442114748967423177897918642143 /
        25000000000000000000000000000000000000000000000000) * u ^ 10
      + (812194419924701795581335502155196103095389221 /
        250000000000000000000000000000000000000000000) * u * v ^ 9
      + (139445101714087298729588157544671749574477 /
        5000000000000000000000000000000000000000) * u ^ 2 * v ^ 8
      + (10583416856069359147010819629178951109 /
        100000000000000000000000000000000000) * u ^ 3 * v ^ 7
      + (46648470492518580538480155914769 / 200000000000000000000000000000) * u ^ 4 * v ^ 6
      + (13192329411573521452772328927 / 40000000000000000000000000) * u ^ 5 * v ^ 5
      + (49754430451152825659511 / 160000000000000000000) * u ^ 6 * v ^ 4
      + (3132755509071207183 / 16000000000000000) * u ^ 7 * v ^ 3
      + (50857510633803 / 640000000000) * u ^ 8 * v ^ 2 + (15100309 / 800000) * u ^ 9 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < -((39117 / 100000 : ℝ) ^ 10 *
        (1 - 10 * r + 7 * r ^ 2 + 64 * r ^ 4 - 292 * r ^ 5 + 583 * r ^ 6 - 663 * r ^ 7
          + 447 * r ^ 8 - 168 * r ^ 9 + 28 * r ^ 10)) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (39117 / 100000 : ℝ) ^ 10 := by positivity
  nlinarith

end Papers.arxiv_2405_12199
