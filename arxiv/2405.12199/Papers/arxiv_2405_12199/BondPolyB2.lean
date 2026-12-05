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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bond Percolation Game Polynomial Certificates: Regime `(B2)`

Univariate polynomial definitions, uniform positivity bounds, and exact Bernstein negativity
certificates across the three sub-intervals $[0.4564, 1]$, $(0.201383, 0.4564]$, and
$(0.157175, 0.201383]$ for the normal bond percolation game regime `(B2)` ($s' = 0$,
$r' > 0.157175$, Section 9.3 of `arXiv:2405.12199`).

## Main declarations

- `Papers.«arxiv-2405.12199».bondB2_sub1_ld_neg`, `Papers.«arxiv-2405.12199».bondB2_sub2_ld_neg`:
  Bernstein negativity certificates on $[0.4564, 1]$ and $(0.201383, 0.4564]$.
- `Papers.«arxiv-2405.12199».bondB2Alpha1`–`Papers.«arxiv-2405.12199».bondB2Alpha3`,
  `Papers.«arxiv-2405.12199».bondB2Beta1`–`Papers.«arxiv-2405.12199».bondB2Beta3`,
  `Papers.«arxiv-2405.12199».bondB2Gamma1`–`Papers.«arxiv-2405.12199».bondB2Gamma4`,
  `Papers.«arxiv-2405.12199».bondB2PolyLD`: Section 9.3 weight-adjustment and dissipation
  polynomials on $(0.157175, 0.201383]$.
- `Papers.«arxiv-2405.12199».bondB2PolyLD_sub_neg`: exact degree-12 Bernstein certificate proving
  `bondB2PolyLD r - 1 / 5000 < 0` on all of $(0.157175, 0.201383]$.
- `Papers.«arxiv-2405.12199».bondB2PolyLD_pos_at_1571752`: exact rational point evaluation
  certifying that `bondB2PolyLD` itself is strictly positive at $r = 0.1571752 > 0.157175$.

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{thm:two-parameter}`, `\label{subsec:final_wt_fn_bond}`, `\label{sec:bond_2_wt_fn_steps}`.
-/

@[expose] public section

namespace Papers.arxiv_2405_12199

/-! ### 1. Sub-Intervals 1 (`[0.4564, 1]`) and 2 (`(0.201383, 0.4564]`) -/

/-- Strict negativity of $2 r - 6 r^2 + 4 r^3 - r^4$ on $[0.4564, 1]$. -/
theorem bondB2_sub1_ld_neg {r : ℝ} (hr : (4564 : ℝ) / 10000 ≤ r ∧ r ≤ 1) :
    2 * r - 6 * r ^ 2 + 4 * r ^ 3 - r ^ 4 < 0 := by
  rcases hr with ⟨hr0, hr1⟩
  let u : ℝ := r - ((1141 : ℝ) / 2500)
  let v : ℝ := ((1 : ℝ)) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 4 + v ^ 4 := by
    rcases le_total ((1359 / 2500 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      -((1359 / 2500 : ℝ) ^ 4 * (2 * r - 6 * r ^ 2 + 4 * r ^ 3 - r ^ 4)) =
      (4719428161 / 39062500000000) * (u ^ 4 + v ^ 4)
      + (39057780571839 / 39062500000000) * u ^ 4 + (923 / 1250) * u * v ^ 3
      + (3423 / 1250) * u ^ 2 * v ^ 2 + (3641 / 1250) * u ^ 3 * v := by
    dsimp [u, v]; ring
  have h_pos : 0 < -((1359 / 2500 : ℝ) ^ 4 * (2 * r - 6 * r ^ 2 + 4 * r ^ 3 - r ^ 4)) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (1359 / 2500 : ℝ) ^ 4 := by positivity
  nlinarith

/-- Non-negativity of $3 r - 3 r^2 + r^3$ on $[0.4564, 1]$ (in fact for all $r \ge 0$). -/
theorem bondB2_sub1_lwd_nonneg {r : ℝ} (hr : (4564 : ℝ) / 10000 ≤ r ∧ r ≤ 1) :
    0 ≤ 3 * r - 3 * r ^ 2 + r ^ 3 := by
  rcases hr with ⟨hr0, _⟩
  have h_eq : 3 * r - 3 * r ^ 2 + r ^ 3 = r * ((r - 3 / 2) ^ 2 + 3 / 4) := by ring
  have hr_nn : 0 ≤ r := by linarith
  rw [h_eq]; positivity

/-- Non-negativity of $1 - r + 2 r^2$ on $[0.4564, 1]$ (in fact for all $r \in \mathbb{R}$). -/
theorem bondB2_sub1_ldl_nonneg {r : ℝ} (_hr : (4564 : ℝ) / 10000 ≤ r ∧ r ≤ 1) :
    0 ≤ 1 - r + 2 * r ^ 2 := by
  have h_eq : 1 - r + 2 * r ^ 2 = 2 * (r - 1 / 4) ^ 2 + 7 / 8 := by ring
  rw [h_eq]; positivity

/-- Strict negativity of $2 r - 14 r^2 + 23 r^3 - 14 r^4 + 3 r^6 - r^7$ on $(0.201383, 0.4564]$. -/
theorem bondB2_sub2_ld_neg {r : ℝ} (hr : (201383 : ℝ) / 1000000 < r ∧ r ≤ (4564 : ℝ) / 10000) :
    2 * r - 14 * r ^ 2 + 23 * r ^ 3 - 14 * r ^ 4 + 3 * r ^ 6 - r ^ 7 < 0 := by
  rcases hr with ⟨hr0, hr1⟩
  let u : ℝ := r - ((201383 : ℝ) / 1000000)
  let v : ℝ := ((1141 : ℝ) / 2500) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 7 + v ^ 7 := by
    rcases le_total ((255017 / 1000000 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      -((255017 / 1000000 : ℝ) ^ 7 *
          (2 * r - 14 * r ^ 2 + 23 * r ^ 3 - 14 * r ^ 4 + 3 * r ^ 6 - r ^ 7)) =
      (1409526622282349611065941121633317527 /
        1000000000000000000000000000000000000000000) * (u ^ 7 + v ^ 7)
      + (401296117268737896698150444458878366682473 /
        1000000000000000000000000000000000000000000) * u ^ 7
      + (823910884487936441247250637682532980503 /
        2500000000000000000000000000000000000000) * u * v ^ 6
      + (13758387270900878604925107386843140643 /
        6250000000000000000000000000000000000) * u ^ 2 * v ^ 5
      + (18317833418600495904814157492624887 /
        3125000000000000000000000000000000) * u ^ 3 * v ^ 4
      + (63104270410407118268985126327649 / 7812500000000000000000000000000) * u ^ 4 * v ^ 3
      + (598514891507673675109681011269 / 97656250000000000000000000000) * u ^ 5 * v ^ 2
      + (596338118956188670566386721 / 244140625000000000000000000) * u ^ 6 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < -((255017 / 1000000 : ℝ) ^ 7 *
        (2 * r - 14 * r ^ 2 + 23 * r ^ 3 - 14 * r ^ 4 + 3 * r ^ 6 - r ^ 7)) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (255017 / 1000000 : ℝ) ^ 7 := by positivity
  nlinarith

/-- Strict positivity of $1 - r - 3 r^2 + 3 r^3 - r^4$ on $(0.201383, 0.4564]$. -/
theorem bondB2_sub2_ldl_pos {r : ℝ} (hr : (201383 : ℝ) / 1000000 < r ∧ r ≤ (4564 : ℝ) / 10000) :
    0 < 1 - r - 3 * r ^ 2 + 3 * r ^ 3 - r ^ 4 := by
  rcases hr with ⟨hr0, hr1⟩
  let u : ℝ := r - ((1 : ℝ) / 5)
  let v : ℝ := ((1 : ℝ) / 2) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 4 + v ^ 4 := by
    rcases le_total ((3 / 10 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern : (3 / 10 : ℝ) ^ 4 * (1 - r - 3 * r ^ 2 + 3 * r ^ 3 - r ^ 4) =
      (1 / 16) * (u ^ 4 + v ^ 4) + (6399 / 10000) * v ^ 4 + (281 / 125) * u * v ^ 3
      + (12 / 5) * u ^ 2 * v ^ 2 + (37 / 40) * u ^ 3 * v := by
    dsimp [u, v]; ring
  have h_pos : 0 < (3 / 10 : ℝ) ^ 4 * (1 - r - 3 * r ^ 2 + 3 * r ^ 3 - r ^ 4) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (3 / 10 : ℝ) ^ 4 := by positivity
  nlinarith

/-- Strict positivity of $r^5 - 2 r^4 - r^3 + 7 r^2 - 5 r + 1$ on $(0.201383, 0.4564]$. -/
theorem bondB2_sub2_lld_pos {r : ℝ} (hr : (201383 : ℝ) / 1000000 < r ∧ r ≤ (4564 : ℝ) / 10000) :
    0 < r ^ 5 - 2 * r ^ 4 - r ^ 3 + 7 * r ^ 2 - 5 * r + 1 := by
  rcases hr with ⟨hr0, hr1⟩
  let u : ℝ := r - ((1 : ℝ) / 5)
  let v : ℝ := ((23 : ℝ) / 50) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 5 + v ^ 5 := by
    rcases le_total ((13 / 50 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern : (13 / 50 : ℝ) ^ 5 * (r ^ 5 - 2 * r ^ 4 - r ^ 3 + 7 * r ^ 2 - 5 * r + 1) =
      (4659743 / 312500000) * (u ^ 5 + v ^ 5) + (79440257 / 312500000) * v ^ 5
      + (4549 / 6250) * u * v ^ 4 + (3911 / 6250) * u ^ 2 * v ^ 3
      + (101733 / 625000) * u ^ 3 * v ^ 2 + (59099 / 6250000) * u ^ 4 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < (13 / 50 : ℝ) ^ 5 * (r ^ 5 - 2 * r ^ 4 - r ^ 3 + 7 * r ^ 2 - 5 * r + 1) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (13 / 50 : ℝ) ^ 5 := by positivity
  nlinarith

/-! ### 2. Sub-Interval 3 (`(0.157175, 0.201383]`) Auxiliary Polynomials and Certificates -/

/-- Auxiliary polynomial $\alpha_1(r)$ in Section 9.3. -/
def bondB2Alpha1 (r : ℝ) : ℝ :=
  (1 - r) ^ 2 *
    (1 - r - 3 * r ^ 2 - 3 * r ^ 3 + 10 * r ^ 4 - 8 * r ^ 5 + 9 * r ^ 7 - 10 * r ^ 8
      + 5 * r ^ 9 - r ^ 10)

theorem bondB2Alpha1_def (r : ℝ) :
    bondB2Alpha1 r =
      (1 - r) ^ 2 *
        (1 - r - 3 * r ^ 2 - 3 * r ^ 3 + 10 * r ^ 4 - 8 * r ^ 5 + 9 * r ^ 7 - 10 * r ^ 8
          + 5 * r ^ 9 - r ^ 10) :=
  rfl

/-- Auxiliary polynomial $\alpha_2(r)$ in Section 9.3. -/
def bondB2Alpha2 (r : ℝ) : ℝ :=
  r * (1 - r) ^ 2 *
    (1 - r - 9 * r ^ 2 + 14 * r ^ 3 - 9 * r ^ 4 + 9 * r ^ 6 - 10 * r ^ 7 + 5 * r ^ 8 - r ^ 9)

theorem bondB2Alpha2_def (r : ℝ) :
    bondB2Alpha2 r =
      r * (1 - r) ^ 2 *
        (1 - r - 9 * r ^ 2 + 14 * r ^ 3 - 9 * r ^ 4 + 9 * r ^ 6 - 10 * r ^ 7 + 5 * r ^ 8 - r ^ 9) :=
  rfl

/-- Auxiliary polynomial $\alpha_3(r)$ in Section 9.3. -/
def bondB2Alpha3 (r : ℝ) : ℝ :=
  r * (1 - r) ^ 4 * (1 + r) * (1 - 2 * r - 3 * r ^ 2 + 7 * r ^ 3 - 7 * r ^ 4 + 4 * r ^ 5 - r ^ 6)

theorem bondB2Alpha3_def (r : ℝ) :
    bondB2Alpha3 r =
      r * (1 - r) ^ 4 * (1 + r) *
        (1 - 2 * r - 3 * r ^ 2 + 7 * r ^ 3 - 7 * r ^ 4 + 4 * r ^ 5 - r ^ 6) :=
  rfl

/-- Auxiliary polynomial $\beta_1(r)$ in Section 9.3. -/
def bondB2Beta1 (r : ℝ) : ℝ :=
  r * (1 - r) ^ 4 * (2 - 5 * r + 2 * r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6)

theorem bondB2Beta1_def (r : ℝ) :
    bondB2Beta1 r =
      r * (1 - r) ^ 4 * (2 - 5 * r + 2 * r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6) :=
  rfl

/-- Auxiliary polynomial $\beta_2(r)$ in Section 9.3. -/
def bondB2Beta2 (r : ℝ) : ℝ :=
  r * (1 - r) ^ 4 * (1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6)

theorem bondB2Beta2_def (r : ℝ) :
    bondB2Beta2 r =
      r * (1 - r) ^ 4 * (1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6) :=
  rfl

/-- Auxiliary polynomial $\beta_3(r)$ in Section 9.3. -/
def bondB2Beta3 (r : ℝ) : ℝ :=
  r * (1 - r) ^ 2 *
    (1 - 6 * r + 9 * r ^ 2 - r ^ 3 - 7 * r ^ 4 + 11 * r ^ 5 - 10 * r ^ 6 + 5 * r ^ 7 - r ^ 8)

theorem bondB2Beta3_def (r : ℝ) :
    bondB2Beta3 r =
      r * (1 - r) ^ 2 *
        (1 - 6 * r + 9 * r ^ 2 - r ^ 3 - 7 * r ^ 4 + 11 * r ^ 5 - 10 * r ^ 6 + 5 * r ^ 7
          - r ^ 8) :=
  rfl

/-- Auxiliary polynomial $\gamma_1(r)$ in Section 9.3. -/
def bondB2Gamma1 (r : ℝ) : ℝ :=
  1 - 3 * r - r ^ 2 + 2 * r ^ 3 + 13 * r ^ 4 - 31 * r ^ 5 + 26 * r ^ 6 + r ^ 7 - 28 * r ^ 8
    + 34 * r ^ 9 - 21 * r ^ 10 + 7 * r ^ 11 - r ^ 12

theorem bondB2Gamma1_def (r : ℝ) :
    bondB2Gamma1 r =
      1 - 3 * r - r ^ 2 + 2 * r ^ 3 + 13 * r ^ 4 - 31 * r ^ 5 + 26 * r ^ 6 + r ^ 7 - 28 * r ^ 8
        + 34 * r ^ 9 - 21 * r ^ 10 + 7 * r ^ 11 - r ^ 12 :=
  rfl

/-- Auxiliary polynomial $\gamma_2(r)$ in Section 9.3. -/
def bondB2Gamma2 (r : ℝ) : ℝ :=
  r * (1 - 4 * r - 6 * r ^ 2 + 31 * r ^ 3 - 46 * r ^ 4 + 32 * r ^ 5 - 28 * r ^ 7 + 34 * r ^ 8
    - 21 * r ^ 9 + 7 * r ^ 10 - r ^ 11)

theorem bondB2Gamma2_def (r : ℝ) :
    bondB2Gamma2 r =
      r * (1 - 4 * r - 6 * r ^ 2 + 31 * r ^ 3 - 46 * r ^ 4 + 32 * r ^ 5 - 28 * r ^ 7 + 34 * r ^ 8
        - 21 * r ^ 9 + 7 * r ^ 10 - r ^ 11) :=
  rfl

/-- Auxiliary polynomial $\gamma_3(r)$ in Section 9.3. -/
def bondB2Gamma3 (r : ℝ) : ℝ :=
  r ^ 3 * (1 - r) ^ 6 * (1 - 3 * r + r ^ 3 - 2 * r ^ 4 + 2 * r ^ 6 - r ^ 7)

theorem bondB2Gamma3_def (r : ℝ) :
    bondB2Gamma3 r = r ^ 3 * (1 - r) ^ 6 * (1 - 3 * r + r ^ 3 - 2 * r ^ 4 + 2 * r ^ 6 - r ^ 7) :=
  rfl

/-- Auxiliary polynomial $\gamma_4(r)$ in Section 9.3. -/
def bondB2Gamma4 (r : ℝ) : ℝ :=
  1 - 3 * r - 2 * r ^ 2 + 12 * r ^ 3 - 31 * r ^ 4 + 81 * r ^ 5 - 156 * r ^ 6 + 197 * r ^ 7
    - 168 * r ^ 8 + 98 * r ^ 9 - 38 * r ^ 10 + 9 * r ^ 11 - r ^ 12

theorem bondB2Gamma4_def (r : ℝ) :
    bondB2Gamma4 r =
      1 - 3 * r - 2 * r ^ 2 + 12 * r ^ 3 - 31 * r ^ 4 + 81 * r ^ 5 - 156 * r ^ 6 + 197 * r ^ 7
        - 168 * r ^ 8 + 98 * r ^ 9 - 38 * r ^ 10 + 9 * r ^ 11 - r ^ 12 :=
  rfl

/-- Degree-$12$ $\mu(LD)$ coefficient polynomial in Section 9.3 sub-interval 3. -/
def bondB2PolyLD (r : ℝ) : ℝ :=
  r * (2 - 16 * r + 21 * r ^ 2 + 4 * r ^ 3 - 39 * r ^ 4 + 50 * r ^ 5 - 35 * r ^ 6 + 7 * r ^ 7
    + 13 * r ^ 8 - 14 * r ^ 9 + 6 * r ^ 10 - r ^ 11)

theorem bondB2PolyLD_def (r : ℝ) :
    bondB2PolyLD r =
      r * (2 - 16 * r + 21 * r ^ 2 + 4 * r ^ 3 - 39 * r ^ 4 + 50 * r ^ 5 - 35 * r ^ 6 + 7 * r ^ 7
        + 13 * r ^ 8 - 14 * r ^ 9 + 6 * r ^ 10 - r ^ 11) :=
  rfl

/-- Strict positivity of `bondB2Alpha1`, `bondB2Alpha2`, and `bondB2Gamma1` on
$(0.157175, 0.201383]$. -/
theorem bondB2_aux_pos {r : ℝ} (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    0 < bondB2Alpha1 r ∧ 0 < bondB2Alpha2 r ∧ 0 < bondB2Gamma1 r := by
  rcases hr with ⟨hr0, hr1⟩
  have hr_nn : 0 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have h1r : 0 < (1 - r) ^ 2 := by
    have : 0 < 1 - r := by linarith
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [bondB2Alpha1_def]
    suffices hin : 0 < 1 - r - 3 * r ^ 2 - 3 * r ^ 3 + 10 * r ^ 4 - 8 * r ^ 5 + 9 * r ^ 7
        - 10 * r ^ 8 + 5 * r ^ 9 - r ^ 10 from mul_pos h1r hin
    let v : ℝ := (21 : ℝ) / 100 - r
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h_eq :
        1 - r - 3 * r ^ 2 - 3 * r ^ 3 + 10 * r ^ 4 - 8 * r ^ 5 + 9 * r ^ 7 - 10 * r ^ 8
          + 5 * r ^ 9 - r ^ 10 =
        (629917 / 1000000) + (208 / 25) * r ^ 4 + (69 / 10) * r ^ 7 + (479 / 100) * r ^ 9
        + (17623 / 10000) * v + (363 / 100) * r * v + 3 * r ^ 2 * v + 8 * r ^ 4 * v
        + 10 * r ^ 7 * v + r ^ 9 * v := by
      dsimp [v]; ring
    rw [h_eq]; positivity
  · rw [bondB2Alpha2_def]
    suffices hin : 0 < 1 - r - 9 * r ^ 2 + 14 * r ^ 3 - 9 * r ^ 4 + 9 * r ^ 6 - 10 * r ^ 7
        + 5 * r ^ 8 - r ^ 9 from mul_pos (mul_pos hr_pos h1r) hin
    let v : ℝ := (21 : ℝ) / 100 - r
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h_eq :
        1 - r - 9 * r ^ 2 + 14 * r ^ 3 - 9 * r ^ 4 + 9 * r ^ 6 - 10 * r ^ 7 + 5 * r ^ 8 - r ^ 9 =
        (3931 / 10000) + (1211 / 100) * r ^ 3 + (69 / 10) * r ^ 6 + (479 / 100) * r ^ 8
        + (289 / 100) * v + 9 * r * v + 9 * r ^ 3 * v + 10 * r ^ 6 * v + r ^ 8 * v := by
      dsimp [v]; ring
    rw [h_eq]; positivity
  · rw [bondB2Gamma1_def]
    let v : ℝ := (21 : ℝ) / 100 - r
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h_eq :
        1 - 3 * r - r ^ 2 + 2 * r ^ 3 + 13 * r ^ 4 - 31 * r ^ 5 + 26 * r ^ 6 + r ^ 7 - 28 * r ^ 8
          + 34 * r ^ 9 - 21 * r ^ 10 + 7 * r ^ 11 - r ^ 12 =
        (3259 / 10000) + 2 * r ^ 3 + (649 / 100) * r ^ 4 + (31219 / 1250) * r ^ 6
        + (2959 / 100) * r ^ 9 + (679 / 100) * r ^ 11 + (321 / 100) * v + r * v
        + 31 * r ^ 4 * v + (122 / 25) * r ^ 6 * v + 28 * r ^ 7 * v + 21 * r ^ 9 * v
        + r ^ 11 * v := by
      dsimp [v]; ring
    rw [h_eq]; positivity

/-- Uniform $1 / 5000$ lower bound on `bondB2Alpha3` over $(0.157175, 0.201383]$. -/
theorem bondB2Alpha3_ge {r : ℝ} (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    (1 : ℝ) / 5000 ≤ bondB2Alpha3 r := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB2Alpha3_def]
  have hr_nn : 0 ≤ r := by linarith
  have hin :
      (2 / 5 : ℝ) ≤ 1 - 2 * r - 3 * r ^ 2 + 7 * r ^ 3 - 7 * r ^ 4 + 4 * r ^ 5 - r ^ 6 := by
    let v : ℝ := (21 : ℝ) / 100 - r
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h_eq :
        1 - 2 * r - 3 * r ^ 2 + 7 * r ^ 3 - 7 * r ^ 4 + 4 * r ^ 5 - r ^ 6 - (2 / 5 : ℝ) =
        (477 / 10000) + (553 / 100) * r ^ 3 + (379 / 100) * r ^ 5 + (263 / 100) * v
        + 3 * r * v + 7 * r ^ 3 * v + r ^ 5 * v := by
      dsimp [v]; ring
    have h_nn :
        0 ≤ 1 - 2 * r - 3 * r ^ 2 + 7 * r ^ 3 - 7 * r ^ 4 + 4 * r ^ 5 - r ^ 6 - (2 / 5 : ℝ) := by
      rw [h_eq]; positivity
    linarith
  have h1r : (3 / 4 : ℝ) ≤ 1 - r := by linarith
  have h1r4 : (3 / 4 : ℝ) ^ 4 ≤ (1 - r) ^ 4 := pow_le_pow_left₀ (by positivity) h1r 4
  have hpref : (3 / 20 : ℝ) * (3 / 4) ^ 4 * 1 ≤ r * (1 - r) ^ 4 * (1 + r) := by nlinarith
  have hprod : ((3 / 20 : ℝ) * (3 / 4) ^ 4 * 1) * (2 / 5) ≤
      (r * (1 - r) ^ 4 * (1 + r)) *
        (1 - 2 * r - 3 * r ^ 2 + 7 * r ^ 3 - 7 * r ^ 4 + 4 * r ^ 5 - r ^ 6) :=
    mul_le_mul hpref hin (by positivity) (by positivity)
  linarith

/-- Uniform $1 / 5000$ lower bound on `bondB2Beta1` over $(0.157175, 0.201383]$. -/
theorem bondB2Beta1_ge {r : ℝ} (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    (1 : ℝ) / 5000 ≤ bondB2Beta1 r := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB2Beta1_def]
  have hr_nn : 0 ≤ r := by linarith
  have hin :
      (9 / 10 : ℝ) ≤ 2 - 5 * r + 2 * r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6 := by
    let v : ℝ := (21 : ℝ) / 100 - r
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h_eq :
        2 - 5 * r + 2 * r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6 - (9 / 10 : ℝ) =
        (1 / 20) + 2 * r ^ 2 + (37 / 100) * r ^ 3 + (279 / 100) * r ^ 5 + 5 * v
        + 3 * r ^ 3 * v + r ^ 5 * v := by
      dsimp [v]; ring
    have h_nn :
        0 ≤ 2 - 5 * r + 2 * r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6 - (9 / 10 : ℝ) := by
      rw [h_eq]; positivity
    linarith
  have h1r4 : (3 / 4 : ℝ) ^ 4 ≤ (1 - r) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hpref : (3 / 20 : ℝ) * (3 / 4) ^ 4 ≤ r * (1 - r) ^ 4 := by nlinarith
  have hprod : ((3 / 20 : ℝ) * (3 / 4) ^ 4) * (9 / 10) ≤
      (r * (1 - r) ^ 4) * (2 - 5 * r + 2 * r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6) :=
    mul_le_mul hpref hin (by positivity) (by positivity)
  linarith

/-- Uniform $1 / 5000$ lower bound on `bondB2Beta2 r / 2` over $(0.157175, 0.201383]$. -/
theorem bondB2Beta2_half_ge {r : ℝ}
    (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    (1 : ℝ) / 5000 ≤ bondB2Beta2 r / 2 := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB2Beta2_def]
  have hr_nn : 0 ≤ r := by linarith
  have hin :
      (7 / 20 : ℝ) ≤ 1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6 := by
    let v : ℝ := (21 : ℝ) / 100 - r
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h_eq :
        1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6 - (7 / 20 : ℝ) =
        (1 / 50) + r ^ 2 + (37 / 100) * r ^ 3 + (279 / 100) * r ^ 5 + 3 * v + 3 * r ^ 3 * v
        + r ^ 5 * v := by
      dsimp [v]; ring
    have h_nn :
        0 ≤ 1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6 - (7 / 20 : ℝ) := by
      rw [h_eq]; positivity
    linarith
  have h1r4 : (3 / 4 : ℝ) ^ 4 ≤ (1 - r) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hpref : (3 / 20 : ℝ) * (3 / 4) ^ 4 ≤ r * (1 - r) ^ 4 := by nlinarith
  have hprod : ((3 / 20 : ℝ) * (3 / 4) ^ 4) * (7 / 20) ≤
      (r * (1 - r) ^ 4) * (1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6) :=
    mul_le_mul hpref hin (by positivity) (by positivity)
  linarith

/-- Uniform $1 / 5000$ lower bound on `bondB2Beta3` over $(0.157175, 0.201383]$. -/
theorem bondB2Beta3_ge {r : ℝ} (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    (1 : ℝ) / 5000 ≤ bondB2Beta3 r := by
  rcases hr with ⟨hr0, hr1⟩
  suffices h : 0 < bondB2Beta3 r - (1 : ℝ) / 5000 by linarith
  rw [bondB2Beta3_def]
  let u : ℝ := r - ((3 : ℝ) / 20)
  let v : ℝ := ((21 : ℝ) / 100) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 11 + v ^ 11 := by
    rcases le_total ((3 / 50 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      (3 / 50 : ℝ) ^ 11 *
          (r * (1 - r) ^ 2 *
            (1 - 6 * r + 9 * r ^ 2 - r ^ 3 - 7 * r ^ 4 + 11 * r ^ 5 - 10 * r ^ 6 + 5 * r ^ 7
              - r ^ 8) - (1 : ℝ) / 5000) =
      (152319677496498188479 / 10000000000000000000000) * (u ^ 11 + v ^ 11)
      + (83403653451775319823 / 5000000000000000000000) * v ^ 11
      + (345081323766581 / 1024000000000000) * u * v ^ 10
      + (1649030718765067 / 1024000000000000) * u ^ 2 * v ^ 9
      + (23532844896626847 / 5120000000000000) * u ^ 3 * v ^ 8
      + (111412932842835489 / 12800000000000000) * u ^ 4 * v ^ 7
      + (3673855687673842521 / 320000000000000000) * u ^ 5 * v ^ 6
      + (17214489434359205607 / 1600000000000000000) * u ^ 6 * v ^ 5
      + (11456887796810523807 / 1600000000000000000) * u ^ 7 * v ^ 4
      + (53039440985673348129 / 16000000000000000000) * u ^ 8 * v ^ 3
      + (81277198278971935541 / 80000000000000000000) * u ^ 9 * v ^ 2
      + (370704992355554794507 / 2000000000000000000000) * u ^ 10 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < (3 / 50 : ℝ) ^ 11 *
        (r * (1 - r) ^ 2 *
          (1 - 6 * r + 9 * r ^ 2 - r ^ 3 - 7 * r ^ 4 + 11 * r ^ 5 - 10 * r ^ 6 + 5 * r ^ 7
            - r ^ 8) - (1 : ℝ) / 5000) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (3 / 50 : ℝ) ^ 11 := by positivity
  nlinarith

/-- Uniform $1 / 5000$ lower bound on `bondB2Gamma2` over $(0.157175, 0.201383]$. -/
theorem bondB2Gamma2_ge {r : ℝ} (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    (1 : ℝ) / 5000 ≤ bondB2Gamma2 r := by
  rcases hr with ⟨hr0, hr1⟩
  suffices h : 0 < bondB2Gamma2 r - (1 : ℝ) / 5000 by linarith
  rw [bondB2Gamma2_def]
  let u : ℝ := r - ((3 : ℝ) / 20)
  let v : ℝ := ((21 : ℝ) / 100) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 12 + v ^ 12 := by
    rcases le_total ((3 / 50 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      (3 / 50 : ℝ) ^ 12 *
          (r * (1 - 4 * r - 6 * r ^ 2 + 31 * r ^ 3 - 46 * r ^ 4 + 32 * r ^ 5 - 28 * r ^ 7
            + 34 * r ^ 8 - 21 * r ^ 9 + 7 * r ^ 10 - r ^ 11) - (1 : ℝ) / 5000) =
      (21998597850790399958059 / 1000000000000000000000000) * (u ^ 12 + v ^ 12)
      + (3763817869772385307977 / 125000000000000000000000) * v ^ 12
      + (3112906359331629 / 5120000000000000) * u * v ^ 11
      + (165626256529871103 / 51200000000000000) * u ^ 2 * v ^ 10
      + (265584599664189937 / 25600000000000000) * u ^ 3 * v ^ 9
      + (11429870489330423121 / 512000000000000000) * u ^ 4 * v ^ 8
      + (54294084161726301477 / 1600000000000000000) * u ^ 5 * v ^ 7
      + (597294645743163562881 / 16000000000000000000) * u ^ 6 * v ^ 6
      + (1196581276101586165713 / 40000000000000000000) * u ^ 7 * v ^ 5
      + (5537501077725206533881 / 320000000000000000000) * u ^ 8 * v ^ 4
      + (2813422433626976120533 / 400000000000000000000) * u ^ 9 * v ^ 3
      + (38030713229596048887663 / 20000000000000000000000) * u ^ 10 * v ^ 2
      + (15291235696283708512521 / 50000000000000000000000) * u ^ 11 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < (3 / 50 : ℝ) ^ 12 *
        (r * (1 - 4 * r - 6 * r ^ 2 + 31 * r ^ 3 - 46 * r ^ 4 + 32 * r ^ 5 - 28 * r ^ 7
          + 34 * r ^ 8 - 21 * r ^ 9 + 7 * r ^ 10 - r ^ 11) - (1 : ℝ) / 5000) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (3 / 50 : ℝ) ^ 12 := by positivity
  nlinarith

/-- Strict positivity of `bondB2Gamma3` on $(0.157175, 0.201383]$. -/
theorem bondB2Gamma3_pos {r : ℝ} (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    0 < bondB2Gamma3 r := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB2Gamma3_def]
  have hr_nn : 0 ≤ r := by linarith
  have hpref : 0 < r ^ 3 * (1 - r) ^ 6 := by
    have ha : 0 < r := by linarith
    have hb : 0 < 1 - r := by linarith
    positivity
  suffices hin : 0 < 1 - 3 * r + r ^ 3 - 2 * r ^ 4 + 2 * r ^ 6 - r ^ 7 from mul_pos hpref hin
  let v : ℝ := (21 : ℝ) / 100 - r
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have h_eq : 1 - 3 * r + r ^ 3 - 2 * r ^ 4 + 2 * r ^ 6 - r ^ 7 =
      (37 / 100) + (29 / 50) * r ^ 3 + (179 / 100) * r ^ 6 + 3 * v + 2 * r ^ 3 * v + r ^ 6 * v := by
    dsimp [v]; ring
  rw [h_eq]; positivity

/-- Uniform $1 / 5000$ lower bound on `bondB2Gamma4` over $(0.157175, 0.201383]$. -/
theorem bondB2Gamma4_ge {r : ℝ} (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    (1 : ℝ) / 5000 ≤ bondB2Gamma4 r := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB2Gamma4_def]
  have hr_nn : 0 ≤ r := by linarith
  let v : ℝ := (21 : ℝ) / 100 - r
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have h_eq :
      1 - 3 * r - 2 * r ^ 2 + 12 * r ^ 3 - 31 * r ^ 4 + 81 * r ^ 5 - 156 * r ^ 6 + 197 * r ^ 7
        - 168 * r ^ 8 + 98 * r ^ 9 - 38 * r ^ 10 + 9 * r ^ 11 - r ^ 12 - (1 / 5000 : ℝ) =
      (176 / 625) + (549 / 100) * r ^ 3 + (1206 / 25) * r ^ 5 + (4043 / 25) * r ^ 7
      + (4501 / 50) * r ^ 9 + (879 / 100) * r ^ 11 + (171 / 50) * v + 2 * r * v
      + 31 * r ^ 3 * v + 156 * r ^ 5 * v + 168 * r ^ 7 * v + 38 * r ^ 9 * v + r ^ 11 * v := by
    dsimp [v]; ring
  have h_nn :
      0 ≤ 1 - 3 * r - 2 * r ^ 2 + 12 * r ^ 3 - 31 * r ^ 4 + 81 * r ^ 5 - 156 * r ^ 6
        + 197 * r ^ 7 - 168 * r ^ 8 + 98 * r ^ 9 - 38 * r ^ 10 + 9 * r ^ 11 - r ^ 12
        - (1 / 5000 : ℝ) := by
    rw [h_eq]; positivity
  linarith

/-- Uniform $1 / 5000$ lower bound on the refined $\mu(WWLDD)$ dissipation coefficient over
$(0.157175, 0.201383]$. -/
theorem bondB2_refined_wwldd_ge {r : ℝ}
    (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    (1 : ℝ) / 5000 ≤ (1 / 2) * bondB2Beta2 r * r ^ 2 * (1 - r) ^ 2 * (1 + r) -
      r ^ 4 * (1 - r) ^ 8 := by
  rcases hr with ⟨hr0, hr1⟩
  suffices h : 0 < (1 / 2) * bondB2Beta2 r * r ^ 2 * (1 - r) ^ 2 * (1 + r) -
      r ^ 4 * (1 - r) ^ 8 - (1 : ℝ) / 5000 by linarith
  rw [bondB2Beta2_def]
  let u : ℝ := r - ((3 : ℝ) / 20)
  let v : ℝ := ((21 : ℝ) / 100) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 16 + v ^ 16 := by
    rcases le_total ((3 / 50 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      (3 / 50 : ℝ) ^ 16 *
          ((1 / 2) *
            (r * (1 - r) ^ 4 * (1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6)) *
            r ^ 2 * (1 - r) ^ 2 * (1 + r) - r ^ 4 * (1 - r) ^ 8 - (1 : ℝ) / 5000) =
      (15034518384969199169844642479 /
        200000000000000000000000000000000) * (u ^ 16 + v ^ 16)
      + (11581466620124644423134507 / 1562500000000000000000000000000) * v ^ 16
      + (577512005750622553 / 409600000000000000000) * u * v ^ 15
      + (9137768208279118053 / 819200000000000000000) * u ^ 2 * v ^ 14
      + (111303667641912949159 / 2048000000000000000000) * u ^ 3 * v ^ 13
      + (7482758102068090025669 / 40960000000000000000000) * u ^ 4 * v ^ 12
      + (115074256305190343425689 / 256000000000000000000000) * u ^ 5 * v ^ 11
      + (2144922074682653678694271 / 2560000000000000000000000) * u ^ 6 * v ^ 10
      + (1545062616484567934367551 / 1280000000000000000000000) * u ^ 7 * v ^ 9
      + (69554699644081559328654633 / 51200000000000000000000000) * u ^ 8 * v ^ 8
      + (38343701151107801123641559 / 32000000000000000000000000) * u ^ 9 * v ^ 7
      + (1320596962208733994160971951 / 1600000000000000000000000000) * u ^ 10 * v ^ 6
      + (1756554586227522999393859281 / 4000000000000000000000000000) * u ^ 11 * v ^ 5
      + (2828844048429343919299636709 / 16000000000000000000000000000) * u ^ 12 * v ^ 4
      + (1040497350323589031578365791 / 20000000000000000000000000000) * u ^ 13 * v ^ 3
      + (2107593392285748018439575573 / 200000000000000000000000000000) * u ^ 14 * v ^ 2
      + (3276061173166060388991527857 / 2500000000000000000000000000000) * u ^ 15 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < (3 / 50 : ℝ) ^ 16 *
        ((1 / 2) *
          (r * (1 - r) ^ 4 * (1 - 3 * r + r ^ 2 + r ^ 3 - 3 * r ^ 4 + 3 * r ^ 5 - r ^ 6)) *
          r ^ 2 * (1 - r) ^ 2 * (1 + r) - r ^ 4 * (1 - r) ^ 8 - (1 : ℝ) / 5000) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (3 / 50 : ℝ) ^ 16 := by positivity
  nlinarith

/-- Exact degree-$12$ Bernstein certificate showing `bondB2PolyLD r - 1 / 5000 < 0` for all
$r \in (0.157175, 0.201383]$. -/
theorem bondB2PolyLD_sub_neg {r : ℝ}
    (hr : (157175 : ℝ) / 1000000 < r ∧ r ≤ (201383 : ℝ) / 1000000) :
    bondB2PolyLD r - (1 : ℝ) / 5000 < 0 := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB2PolyLD_def]
  let u : ℝ := r - ((6287 : ℝ) / 40000)
  let v : ℝ := ((101 : ℝ) / 500) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 12 + v ^ 12 := by
    rcases le_total ((1793 / 40000 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      -((1793 / 40000 : ℝ) ^ 12 *
          (r * (2 - 16 * r + 21 * r ^ 2 + 4 * r ^ 3 - 39 * r ^ 4 + 50 * r ^ 5 - 35 * r ^ 6
            + 7 * r ^ 7 + 13 * r ^ 8 - 14 * r ^ 9 + 6 * r ^ 10 - r ^ 11) - (1 : ℝ) / 5000)) =
      (3347843238102582280883768794178582737804646706265281 /
        16777216000000000000000000000000000000000000000000000000) * (u ^ 12 + v ^ 12)
      + (1330246056426839053983226663672124591574131353293734719 /
        16777216000000000000000000000000000000000000000000000000) * u ^ 12
      + (3662189640498242399705992644288015023841645487586639 /
        52428800000000000000000000000000000000000000000000000) * u * v ^ 11
      + (1007296232094579200460243786608991565609404284078917 /
        1310720000000000000000000000000000000000000000000000) * u ^ 2 * v ^ 10
      + (6366222456211815512966708722003270031595687325947 /
        1638400000000000000000000000000000000000000000000) * u ^ 3 * v ^ 9
      + (967850129566471619410129980297384679243934950779 /
        81920000000000000000000000000000000000000000000) * u ^ 4 * v ^ 8
      + (15335567777836531274742695207818620272093402167 /
        640000000000000000000000000000000000000000000) * u ^ 5 * v ^ 7
      + (544291987872397862386135216316774660337004379 /
        16000000000000000000000000000000000000000000) * u ^ 6 * v ^ 6
      + (3448814342135387976580578303689000583482843 /
        100000000000000000000000000000000000000000) * u ^ 7 * v ^ 5
      + (49932048392253767872187046730292465325139 /
        2000000000000000000000000000000000000000) * u ^ 8 * v ^ 4
      + (79038113469646383508920572259615781383 /
        6250000000000000000000000000000000000) * u ^ 9 * v ^ 3
      + (3334905116235361257615853792340414677 /
        781250000000000000000000000000000000) * u ^ 10 * v ^ 2
      + (4219589654347288477850158418638211 /
        4882812500000000000000000000000000) * u ^ 11 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < -((1793 / 40000 : ℝ) ^ 12 *
        (r * (2 - 16 * r + 21 * r ^ 2 + 4 * r ^ 3 - 39 * r ^ 4 + 50 * r ^ 5 - 35 * r ^ 6
          + 7 * r ^ 7 + 13 * r ^ 8 - 14 * r ^ 9 + 6 * r ^ 10 - r ^ 11) - (1 : ℝ) / 5000)) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (1793 / 40000 : ℝ) ^ 12 := by positivity
  nlinarith

/-- Exact degree-$12$ Bernstein certificate showing `bondB2PolyLD r < 0` for all
$r \in [0.157176, 0.201383]$. -/
theorem bondB2PolyLD_neg {r : ℝ}
    (hr : (157176 : ℝ) / 1000000 ≤ r ∧ r ≤ (201383 : ℝ) / 1000000) :
    bondB2PolyLD r < 0 := by
  rcases hr with ⟨hr0, hr1⟩
  rw [bondB2PolyLD_def]
  let u : ℝ := r - ((19647 : ℝ) / 125000)
  let v : ℝ := ((101 : ℝ) / 500) - r
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < u ^ 12 + v ^ 12 := by
    rcases le_total ((5603 / 125000 : ℝ) / 2) u with hu2 | hv2
    · have h1 : 0 < u := by linarith
      positivity
    · have h2 : 0 < v := by dsimp [u, v] at hv2 ⊢; linarith
      positivity
  have h_bern :
      -((5603 / 125000 : ℝ) ^ 12 *
          (r * (2 - 16 * r + 21 * r ^ 2 + 4 * r ^ 3 - 39 * r ^ 4 + 50 * r ^ 5 - 35 * r ^ 6
            + 7 * r ^ 7 + 13 * r ^ 8 - 14 * r ^ 9 + 6 * r ^ 10 - r ^ 11))) =
      (15307038550137671443504138924693446192717195403678433841 /
        14551915228366851806640625000000000000000000000000000000000000) * (u ^ 12 + v ^ 12)
      + (1153782632499892928561949798909745598454442048429596321566159 /
        14551915228366851806640625000000000000000000000000000000000000) * u ^ 12
      + (981786753861182246695582743369121354513943534604192201259 /
        14551915228366851806640625000000000000000000000000000000000) * u * v ^ 11
      + (87939510639773743819912043224793737309835768621915357517 /
        116415321826934814453125000000000000000000000000000000000) * u ^ 2 * v ^ 10
      + (178902780076510746365114786705786593147486313374300687 /
        46566128730773925781250000000000000000000000000000000) * u ^ 3 * v ^ 9
      + (8729205301553260126914655684595611971748709735912539 /
        745058059692382812500000000000000000000000000000000) * u ^ 4 * v ^ 8
      + (44338845055213981684370854130425299890233489006787 /
        1862645149230957031250000000000000000000000000000) * u ^ 5 * v ^ 7
      + (504170083039635308620018273926365152294050096099 /
        14901161193847656250000000000000000000000000000) * u ^ 6 * v ^ 6
      + (1023124223283363482648346860882846722718532543 /
        29802322387695312500000000000000000000000000) * u ^ 7 * v ^ 5
      + (4743067822295668477958593326094168127252419 /
        190734863281250000000000000000000000000000) * u ^ 8 * v ^ 4
      + (2403679673991875440158496985517606559203 /
        190734863281250000000000000000000000000) * u ^ 9 * v ^ 3
      + (32466889616404609658346974212365281597 /
        7629394531250000000000000000000000000) * u ^ 10 * v ^ 2
      + (13149627106846300660001792871168791 /
        15258789062500000000000000000000000) * u ^ 11 * v := by
    dsimp [u, v]; ring
  have h_pos :
      0 < -((5603 / 125000 : ℝ) ^ 12 *
        (r * (2 - 16 * r + 21 * r ^ 2 + 4 * r ^ 3 - 39 * r ^ 4 + 50 * r ^ 5 - 35 * r ^ 6
          + 7 * r ^ 7 + 13 * r ^ 8 - 14 * r ^ 9 + 6 * r ^ 10 - r ^ 11))) := by
    rw [h_bern]; positivity
  have h_scale : (0 : ℝ) < (5603 / 125000 : ℝ) ^ 12 := by positivity
  nlinarith

/-- Point-evaluation certificate showing that `bondB2PolyLD (1571752 / 10000000) > 0`, even though
$0.157175 < 0.1571752 \le 0.201383$ (so the unshifted polynomial `bondB2PolyLD` changes sign near
$0.157175398$, whereas the shifted polynomial `bondB2PolyLD r - 1 / 5000` proved in
`bondB2PolyLD_sub_neg` is strictly negative on all of $(0.157175, 0.201383]$). -/
theorem bondB2PolyLD_pos_at_1571752 :
    (157175 : ℝ) / 1000000 < (1571752 : ℝ) / 10000000 ∧
      (1571752 : ℝ) / 10000000 ≤ (201383 : ℝ) / 1000000 ∧
      0 < bondB2PolyLD ((1571752 : ℝ) / 10000000) := by
  rw [bondB2PolyLD_def]
  norm_num

end Papers.arxiv_2405_12199
