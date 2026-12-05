module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "Constructions of Turán
   systems that are tight up to a multiplicative constant", arXiv:2406.07443,
   https://arxiv.org/abs/2406.07443, DOI: https://doi.org/10.1016/j.aim.2025.110148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem
public import Papers.arxiv_2406_07443.MainLemma

import Papers.arxiv_2406_07443.AsymptoticRoot

/-!
# General Recursive Turán `(n, r + R, r)`-System Upper Bound

Formalization of Pikhurko's general inductive probabilistic construction of Turán
`(n, r + R, r)`-systems (`main.tex`):

1. **Binomial ratio `O(1 / r)` perturbation bounds**: explicit `O(1 / r)` upper bounds on the
   ratios `(r + R).choose R / ⌊β * r⌋₊.choose R` and
   `(r + R).choose R / (r - ⌊β * r⌋₊ + R).choose R` relative to `1 / β ^ R` and `1 / (1 - β) ^ R`.
2. **Logarithmic ratio bounds**: comparison of `1 / Real.log (r - ⌊β * r⌋₊ + 3)` against
   `(1 + δ) / Real.log (r + 3)` for sufficiently large `r`, together with `Real.log (r + 3) ≤ r`
   for `r ≥ 3`.
3. **General recursive lemma**: for `1 ≤ R`, `0 < β < 1`, and `c, μ > 0`
   satisfying `Real.exp (-c) < (1 - β) ^ R` and `c / β ^ R + Real.exp (-c) * μ / (1 - β) ^ R ≤ μ`,
   there exists `D > 0` yielding Turán `(r + R, r)`-systems on `Fin n` of edge count at most
   `(μ + D / Real.log (r + 3)) * ((r + R).choose R)⁻¹ * n.choose r` for all `n, r : ℕ`, with
   immediate consequences for `turanSystemNumber` and `turanSystemDensity`.
4. **Non-vacuity feasibility witnesses**: concrete rational feasibility certificates at `R = 1`
   (using `mainPartTwo_rational_feasible` from `Papers.arxiv_2406_07443.AsymptoticRoot`) and
   `R = 2`.

## Main declarations

- `Papers.arxiv_2406_07443.choose_add_div_floor_choose_le`
- `Papers.arxiv_2406_07443.choose_add_div_sub_floor_add_choose_le`
- `Papers.arxiv_2406_07443.log_natCast_add_three_le`
- `Papers.arxiv_2406_07443.inv_log_sub_floor_add_three_le`
- `Papers.arxiv_2406_07443.exists_isTuranSystem_add_card_edges_le`
- `Papers.arxiv_2406_07443.exists_turanSystemNumber_add_le`
- `Papers.arxiv_2406_07443.exists_turanSystemDensity_add_le`
- `Papers.arxiv_2406_07443.generalLemma_rational_witness`
- `Papers.arxiv_2406_07443.generalLemma_rational_witness_two`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{lm:General}` (`\label{eq:General}`, lines 315–375):
  - Binomial ratio `O(1 / r)` perturbation bounds (lines 367, 373):
    `choose_add_div_floor_choose_le`, `choose_add_div_sub_floor_add_choose_le`.
  - Logarithmic ratio and `O(1 / r)` absorption bounds (lines 368–373):
    `log_natCast_add_three_le`, `inv_log_sub_floor_add_three_le`.
  - Main construction and edge-count bound (lines 320–375):
    `exists_isTuranSystem_add_card_edges_le`, `exists_turanSystemNumber_add_le`,
    `exists_turanSystemDensity_add_le`.
- `\label{th:main}` (second part, line 416): rational certificate `(0.715, 2.51, 4.911)` in
  `generalLemma_rational_witness`, together with an `R = 2` feasibility certificate in
  `generalLemma_rational_witness_two`.

## Implementation notes

- In `main.tex:326`, the base-case bound `(r + R).choose R ≤ D / Real.log (r + 3)` for `0 ≤ r ≤ r₀`
  is instantiated explicitly with `D ≥ (r₀ + R).choose R * Real.log (r₀ + 3)` via monotonicity of
  both `(r + R).choose R` and `Real.log (r + 3)`.
- In `main.tex:368-373`, absorption of the logarithmic discrepancy
  `1 / Real.log (r - k + 3) - 1 / Real.log (r + 3)` and the `O(1 / r)` binomial perturbation terms
  into `(1 - Real.exp (-c) / (1 - β) ^ R) * D / Real.log (r + 3)` is carried out explicitly with
  `δ = (1 - Real.exp (-c) / (1 - β) ^ R) / 3`, `Real.log (r + 3) ≤ r` for `r ≥ 3`, and `D ≥ C / δ`.

## Formalization Notes

None.
-/

public section

open Filter Finset TauCeti TauCeti.UniformHypergraph PaperLib.UniformHypergraph

namespace Papers.arxiv_2406_07443

/-! ### 1. Binomial ratio `O(1 / r)` perturbation bounds and logarithmic bounds -/

section AnalyticHelpers

private lemma descFactorial_le_pow (n R : ℕ) : n.descFactorial R ≤ n ^ R := by
  induction R with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

private lemma sub_add_one_pow_le_descFactorial_aux {m R k : ℕ} (hkR : k ≤ R) (hRm : R ≤ m) :
    (m - R + 1) ^ k ≤ m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) (ih (Nat.le_of_succ_le hkR))

private lemma sub_add_one_pow_le_descFactorial {m R : ℕ} (hRm : R ≤ m) :
    (m - R + 1) ^ R ≤ m.descFactorial R :=
  sub_add_one_pow_le_descFactorial_aux le_rfl hRm

private lemma pow_one_add_le {R : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hRz : (R : ℝ) * z ≤ 1 / 2) :
    (1 + z) ^ R ≤ 1 + 2 * (R : ℝ) * z := by
  let u : ℝ := (R : ℝ) * z
  have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg R) hz0
  have hu_half : u ≤ 1 / 2 := hRz
  have hexp_pow : (1 + z) ^ R ≤ Real.exp u := by
    have h1 : 1 + z ≤ Real.exp z := by
      simpa [add_comm] using Real.add_one_le_exp z
    calc
      (1 + z) ^ R ≤ (Real.exp z) ^ R := pow_le_pow_left₀ (by linarith) h1 R
      _ = Real.exp u := by rw [← Real.exp_nat_mul]
  have hu_pos : 0 < 1 - u := by linarith
  have hexp_neg : 1 - u ≤ Real.exp (-u) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u)
  have hexp_inv : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ hu_pos hexp_neg
  have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hu_pos]
    nlinarith
  have hlin : 1 + 2 * u = 1 + 2 * (R : ℝ) * z := by
    dsimp [u]
    ring
  exact (hexp_pow.trans (hexp_inv.trans hinv_le)).trans_eq hlin

/-- Explicit `O(1 / r)` upper bound comparing `(r + R).choose R / ⌊β * r⌋₊.choose R` against
`1 / β ^ R` for `1 ≤ R`, `0 < β < 1`, and `8 * R ^ 2 / β ≤ r`. -/
theorem choose_add_div_floor_choose_le {R r : ℕ} (hR : 1 ≤ R)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hr : 8 * (R : ℝ) ^ 2 / β ≤ (r : ℝ)) :
    ((r + R).choose R : ℝ) / (⌊β * (r : ℝ)⌋₊.choose R : ℝ) ≤
      1 / β ^ R + (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) / (r : ℝ) := by
  let k : ℕ := ⌊β * (r : ℝ)⌋₊
  have hR_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hβr_ge : 8 * (R : ℝ) ^ 2 ≤ β * (r : ℝ) := by
    linarith [(div_le_iff₀ hβ0).mp hr]
  have h2R_le : 2 * (R : ℝ) ≤ β * (r : ℝ) := by nlinarith
  have hR_le_k : R ≤ k := Nat.le_floor (by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have h8 : (0 : ℝ) < 8 * (R : ℝ) ^ 2 / β := by positivity
    exact h8.trans_le hr
  have hk_lt : β * (r : ℝ) - (R : ℝ) < ((k - R + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one (β * (r : ℝ))
    have hcast : ((k - R + 1 : ℕ) : ℝ) = (k : ℝ) - (R : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hR_le_k, Nat.cast_one]
    rw [hcast]
    change β * (r : ℝ) < (k : ℝ) + 1 at hfl
    linarith
  have hdenom_pos : 0 < β * (r : ℝ) - (R : ℝ) := by linarith
  have hdesc_lo : (β * (r : ℝ) - (R : ℝ)) ^ R < (k.descFactorial R : ℝ) := by
    have hnat : ((k - R + 1 : ℕ) : ℝ) ^ R ≤ (k.descFactorial R : ℝ) := by
      exact_mod_cast sub_add_one_pow_le_descFactorial hR_le_k
    exact (pow_lt_pow_left₀ hk_lt hdenom_pos.le (by omega)).trans_le hnat
  have hdesc_hi : ((r + R).descFactorial R : ℝ) ≤ ((r : ℝ) + (R : ℝ)) ^ R := by
    have hnat : ((r + R).descFactorial R : ℝ) ≤ ((r + R : ℕ) : ℝ) ^ R := by
      exact_mod_cast descFactorial_le_pow (r + R) R
    simpa [Nat.cast_add] using hnat
  have hratio_eq :
      ((r + R).choose R : ℝ) / (k.choose R : ℝ) =
        ((r + R).descFactorial R : ℝ) / (k.descFactorial R : ℝ) := by
    have hfac : (R.factorial : ℝ) ≠ 0 := by positivity
    have h1 : ((r + R).descFactorial R : ℝ) = (R.factorial : ℝ) * ((r + R).choose R : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (r + R) R
    have h2 : (k.descFactorial R : ℝ) = (R.factorial : ℝ) * (k.choose R : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k R
    rw [h1, h2, mul_div_mul_left _ _ hfac]
  have hratio_pow :
      ((r + R).choose R : ℝ) / (k.choose R : ℝ) ≤
        (((r : ℝ) + (R : ℝ)) / (β * (r : ℝ) - (R : ℝ))) ^ R := by
    rw [hratio_eq, div_pow]
    exact div_le_div₀ (by positivity) hdesc_hi (pow_pos hdenom_pos R) hdesc_lo.le
  let z : ℝ := (4 * (R : ℝ) / β) / (r : ℝ)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hRz : (R : ℝ) * z ≤ 1 / 2 := by
    have hdiv :
        (R : ℝ) * ((4 * (R : ℝ) / β) / (r : ℝ)) = ((8 * (R : ℝ) ^ 2 / β) / 2) / (r : ℝ) := by
      ring
    dsimp [z]
    rw [hdiv, div_le_iff₀ hr_pos]
    linarith [hr]
  have hbase_le :
      ((r : ℝ) + (R : ℝ)) / (β * (r : ℝ) - (R : ℝ)) ≤ (1 / β) * (1 + z) := by
    have hrhs_eq : (1 / β) * (1 + z) = (β * (r : ℝ) + 4 * (R : ℝ)) / (β ^ 2 * (r : ℝ)) := by
      dsimp [z]
      field_simp
    rw [hrhs_eq, div_le_div_iff₀ hdenom_pos (by positivity)]
    have hdiff :
        (β * (r : ℝ) + 4 * (R : ℝ)) * (β * (r : ℝ) - (R : ℝ)) -
          ((r : ℝ) + (R : ℝ)) * (β ^ 2 * (r : ℝ)) =
        (R : ℝ) * (β * (r : ℝ) * (1 - β) + 2 * (β * (r : ℝ) - 2 * (R : ℝ))) := by ring
    have h1β : 0 ≤ β * (r : ℝ) * (1 - β) :=
      mul_nonneg (mul_nonneg hβ0.le hr_pos.le) (sub_pos.mpr hβ1).le
    have h2 : 0 ≤ 2 * (β * (r : ℝ) - 2 * (R : ℝ)) := by linarith
    have hnonneg :
        0 ≤ (R : ℝ) * (β * (r : ℝ) * (1 - β) + 2 * (β * (r : ℝ) - 2 * (R : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg R) (add_nonneg h1β h2)
    linarith
  have hpow_le :
      (((r : ℝ) + (R : ℝ)) / (β * (r : ℝ) - (R : ℝ))) ^ R ≤ ((1 / β) * (1 + z)) ^ R :=
    pow_le_pow_left₀ (by positivity) hbase_le R
  have hexp_bound : (1 + z) ^ R ≤ 1 + 2 * (R : ℝ) * z := pow_one_add_le hz0 hRz
  have hfinal_eq :
      (1 / β ^ R) * (1 + 2 * (R : ℝ) * z) =
        1 / β ^ R + (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) / (r : ℝ) := by
    dsimp [z]
    rw [pow_succ']
    field_simp
    ring
  calc
    ((r + R).choose R : ℝ) / (k.choose R : ℝ)
        ≤ (((r : ℝ) + (R : ℝ)) / (β * (r : ℝ) - (R : ℝ))) ^ R := hratio_pow
    _ ≤ ((1 / β) * (1 + z)) ^ R := hpow_le
    _ = (1 / β ^ R) * (1 + z) ^ R := by rw [mul_pow, one_div, inv_pow, one_div]
    _ ≤ (1 / β ^ R) * (1 + 2 * (R : ℝ) * z) := by
          exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = 1 / β ^ R + (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) / (r : ℝ) := hfinal_eq

/-- Explicit `O(1 / r)` upper bound comparing `(r + R).choose R / (r - ⌊β * r⌋₊ + R).choose R`
against `1 / (1 - β) ^ R` for `1 ≤ R`, `0 < β < 1`, and `2 * R ^ 2 ≤ r`. -/
theorem choose_add_div_sub_floor_add_choose_le {R r : ℕ} (hR : 1 ≤ R)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hr : 2 * (R : ℝ) ^ 2 ≤ (r : ℝ)) :
    ((r + R).choose R : ℝ) / ((r - ⌊β * (r : ℝ)⌋₊ + R).choose R : ℝ) ≤
      1 / (1 - β) ^ R + (2 * (R : ℝ) ^ 2 / (1 - β) ^ R) / (r : ℝ) := by
  let k : ℕ := ⌊β * (r : ℝ)⌋₊
  have hR_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hr_pos : (0 : ℝ) < (r : ℝ) := by nlinarith
  have hk_le_real : (k : ℝ) ≤ β * (r : ℝ) := Nat.floor_le (mul_nonneg hβ0.le hr_pos.le)
  have hk_lt_real : (k : ℝ) < (r : ℝ) := hk_le_real.trans_lt (by nlinarith)
  have hk_le_r : k ≤ r := by
    have hk_lt : k < r := by exact_mod_cast hk_lt_real
    exact hk_lt.le
  let m : ℕ := r - k + R
  have hRm : R ≤ m := Nat.le_add_left R (r - k)
  have hm_sub : m - R + 1 = r - k + 1 := by
    dsimp [m]
    omega
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hm_lo_real : (1 - β) * (r : ℝ) < ((m - R + 1 : ℕ) : ℝ) := by
    rw [hm_sub, Nat.cast_add, Nat.cast_sub hk_le_r, Nat.cast_one]
    linarith
  have hdesc_lo : ((1 - β) * (r : ℝ)) ^ R < (m.descFactorial R : ℝ) := by
    have hnat : ((m - R + 1 : ℕ) : ℝ) ^ R ≤ (m.descFactorial R : ℝ) := by
      exact_mod_cast sub_add_one_pow_le_descFactorial hRm
    exact (pow_lt_pow_left₀ hm_lo_real (by positivity) (by omega)).trans_le hnat
  have hdesc_hi : ((r + R).descFactorial R : ℝ) ≤ ((r : ℝ) + (R : ℝ)) ^ R := by
    have hnat : ((r + R).descFactorial R : ℝ) ≤ ((r + R : ℕ) : ℝ) ^ R := by
      exact_mod_cast descFactorial_le_pow (r + R) R
    simpa [Nat.cast_add] using hnat
  have hratio_eq :
      ((r + R).choose R : ℝ) / (m.choose R : ℝ) =
        ((r + R).descFactorial R : ℝ) / (m.descFactorial R : ℝ) := by
    have hfac : (R.factorial : ℝ) ≠ 0 := by positivity
    have h1 : ((r + R).descFactorial R : ℝ) = (R.factorial : ℝ) * ((r + R).choose R : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (r + R) R
    have h2 : (m.descFactorial R : ℝ) = (R.factorial : ℝ) * (m.choose R : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m R
    rw [h1, h2, mul_div_mul_left _ _ hfac]
  have hratio_pow :
      ((r + R).choose R : ℝ) / (m.choose R : ℝ) ≤
        (((r : ℝ) + (R : ℝ)) / ((1 - β) * (r : ℝ))) ^ R := by
    rw [hratio_eq, div_pow]
    exact div_le_div₀ (by positivity) hdesc_hi (pow_pos (by positivity) R) hdesc_lo.le
  let z : ℝ := (R : ℝ) / (r : ℝ)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hRz : (R : ℝ) * z ≤ 1 / 2 := by
    have hdiv : (R : ℝ) * ((R : ℝ) / (r : ℝ)) = (R : ℝ) ^ 2 / (r : ℝ) := by ring
    dsimp [z]
    rw [hdiv, div_le_iff₀ hr_pos]
    linarith
  have hbase_eq :
      ((r : ℝ) + (R : ℝ)) / ((1 - β) * (r : ℝ)) = (1 / (1 - β)) * (1 + z) := by
    dsimp [z]
    field_simp
  have hexp_bound : (1 + z) ^ R ≤ 1 + 2 * (R : ℝ) * z := pow_one_add_le hz0 hRz
  have hfinal_eq :
      (1 / (1 - β) ^ R) * (1 + 2 * (R : ℝ) * z) =
        1 / (1 - β) ^ R + (2 * (R : ℝ) ^ 2 / (1 - β) ^ R) / (r : ℝ) := by
    dsimp [z]
    field_simp
  calc
    ((r + R).choose R : ℝ) / (m.choose R : ℝ)
        ≤ (((r : ℝ) + (R : ℝ)) / ((1 - β) * (r : ℝ))) ^ R := hratio_pow
    _ = (1 / (1 - β) ^ R) * (1 + z) ^ R := by
          rw [hbase_eq, mul_pow, one_div, inv_pow, one_div]
    _ ≤ (1 / (1 - β) ^ R) * (1 + 2 * (R : ℝ) * z) := by
          exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = 1 / (1 - β) ^ R + (2 * (R : ℝ) ^ 2 / (1 - β) ^ R) / (r : ℝ) := hfinal_eq

/-- For `3 ≤ r`, `Real.log ((r : ℝ) + 3) ≤ (r : ℝ)`. -/
theorem log_natCast_add_three_le {r : ℕ} (hr : 3 ≤ r) :
    Real.log ((r : ℝ) + 3) ≤ (r : ℝ) := by
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hadd_le : (r : ℝ) + 3 ≤ 2 * (r : ℝ) := by linarith
  have hlog_le : Real.log ((r : ℝ) + 3) ≤ Real.log (2 * (r : ℝ)) :=
    Real.log_le_log (by linarith) hadd_le
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by simpa using hexp1)
  have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) - 1 := Real.log_le_sub_one_of_pos hr_pos
  rw [Real.log_mul two_ne_zero hr_pos.ne'] at hlog_le
  linarith

/-- Logarithmic ratio bound comparing `1 / Real.log (r - ⌊β * r⌋₊ + 3)` against
`(1 + δ) / Real.log (r + 3)` for sufficiently large `r`. -/
theorem inv_log_sub_floor_add_three_le {r : ℕ} {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (hr : Real.exp (Real.log (1 / (1 - β)) / δ) / (1 - β) ≤ (r : ℝ)) :
    1 / Real.log (((r - ⌊β * (r : ℝ)⌋₊ + 3 : ℕ) : ℝ)) ≤
      (1 + δ) / Real.log ((r : ℝ) + 3) := by
  let k : ℕ := ⌊β * (r : ℝ)⌋₊
  let L₀ : ℝ := Real.log (1 / (1 - β))
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1_div_gt : 1 < 1 / (1 - β) := (one_lt_div h1β_pos).mpr (by linarith)
  have hL₀_pos : 0 < L₀ := Real.log_pos h1_div_gt
  have hL₀_eq : L₀ = -Real.log (1 - β) := by
    dsimp [L₀]
    rw [one_div, Real.log_inv]
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    lt_of_lt_of_le (div_pos (Real.exp_pos _) h1β_pos) hr
  have hk_le_real : (k : ℝ) ≤ β * (r : ℝ) := Nat.floor_le (mul_nonneg hβ0.le hr_pos.le)
  have hk_le_r : k ≤ r := by
    have hk_lt : (k : ℝ) < (r : ℝ) := hk_le_real.trans_lt (by nlinarith)
    have hk_nat : k < r := by exact_mod_cast hk_lt
    exact hk_nat.le
  have hrk3_cast : ((r - k + 3 : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) + 3 := by
    rw [Nat.cast_add, Nat.cast_sub hk_le_r]
    norm_num
  have hrk_ge : (1 - β) * (r : ℝ) ≤ (r : ℝ) - (k : ℝ) := by linarith
  have hprod_ge : Real.exp (L₀ / δ) ≤ ((r - k + 3 : ℕ) : ℝ) := by
    have h1βr : Real.exp (L₀ / δ) ≤ (1 - β) * (r : ℝ) := by
      have hmul := (div_le_iff₀ h1β_pos).mp hr
      linarith
    rw [hrk3_cast]
    linarith
  have hlog_rk3_ge : L₀ / δ ≤ Real.log (((r - k + 3 : ℕ) : ℝ)) := by
    have hle := Real.log_le_log (Real.exp_pos _) hprod_ge
    rwa [Real.log_exp] at hle
  have hL₀_le : L₀ ≤ δ * Real.log (((r - k + 3 : ℕ) : ℝ)) := by
    linarith [(div_le_iff₀ hδ).mp hlog_rk3_ge]
  have hmul_prod : (1 - β) * ((r : ℝ) + 3) ≤ ((r - k + 3 : ℕ) : ℝ) := by
    rw [hrk3_cast]
    nlinarith [hβ0.le]
  have hlog_cmp :
      Real.log ((r : ℝ) + 3) ≤ Real.log (((r - k + 3 : ℕ) : ℝ)) + L₀ := by
    have hle := Real.log_le_log (mul_pos h1β_pos (by linarith)) hmul_prod
    rw [Real.log_mul h1β_pos.ne' (by linarith)] at hle
    linarith [hL₀_eq]
  have hlog_r3_pos : 0 < Real.log ((r : ℝ) + 3) :=
    Real.log_pos (by linarith)
  have hlog_rk3_pos : 0 < Real.log (((r - k + 3 : ℕ) : ℝ)) := by
    have h3 : (3 : ℝ) ≤ ((r - k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ r - k + 3)
    exact Real.log_pos (by linarith)
  rw [div_le_div_iff₀ hlog_rk3_pos hlog_r3_pos]
  nlinarith

end AnalyticHelpers

/-! ### 2. General recursive Turán covering bound -/

section GeneralLemma

private lemma choose_floor_ge_of_bound {R r : ℕ} (hR : 1 ≤ R)
    {β c : ℝ} (hβ0 : 0 < β)
    (hr1 : 8 * (R : ℝ) ^ 2 / β ≤ (r : ℝ))
    (hr2 : 2 * c * (R.factorial : ℝ) / β ≤ (r : ℝ)) :
    c ≤ (⌊β * (r : ℝ)⌋₊.choose R : ℝ) := by
  let k : ℕ := ⌊β * (r : ℝ)⌋₊
  have hR_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hβr_ge : 8 * (R : ℝ) ^ 2 ≤ β * (r : ℝ) := by
    linarith [(div_le_iff₀ hβ0).mp hr1]
  have h2R_le : 2 * (R : ℝ) ≤ β * (r : ℝ) := by nlinarith
  have hR_le_k : R ≤ k := Nat.le_floor (by linarith)
  have h2cR_le : 2 * c * (R.factorial : ℝ) ≤ β * (r : ℝ) := by
    linarith [(div_le_iff₀ hβ0).mp hr2]
  have hhalf_ge_one : 1 ≤ β * (r : ℝ) / 2 := by
    have h8 : (8 : ℝ) ≤ β * (r : ℝ) := by nlinarith
    linarith
  have hhalf_lt : β * (r : ℝ) / 2 < ((k - R + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one (β * (r : ℝ))
    have hcast : ((k - R + 1 : ℕ) : ℝ) = (k : ℝ) - (R : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hR_le_k, Nat.cast_one]
    rw [hcast]
    change β * (r : ℝ) < (k : ℝ) + 1 at hfl
    linarith
  have hc_fac_le : c * (R.factorial : ℝ) ≤ (k.descFactorial R : ℝ) := by
    have hpow_mono : β * (r : ℝ) / 2 ≤ (β * (r : ℝ) / 2) ^ R := by
      simpa using pow_le_pow_right₀ hhalf_ge_one hR
    have hpow_lt : (β * (r : ℝ) / 2) ^ R < ((k - R + 1 : ℕ) : ℝ) ^ R :=
      pow_lt_pow_left₀ hhalf_lt (by positivity) (by omega)
    have hdesc : ((k - R + 1 : ℕ) : ℝ) ^ R ≤ (k.descFactorial R : ℝ) := by
      exact_mod_cast sub_add_one_pow_le_descFactorial hR_le_k
    linarith
  have hdesc_eq : (k.descFactorial R : ℝ) = (R.factorial : ℝ) * (k.choose R : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k R
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := by positivity
  rw [hdesc_eq, mul_comm] at hc_fac_le
  exact (mul_le_mul_iff_left₀ hfac_pos).mp (by nlinarith)

private lemma one_sub_div_choose_pow_le_exp_neg {k R : ℕ} (hRk : R ≤ k) {p c : ℝ}
    (hp1 : p ≤ 1) (hp_eq : p = c / (k.choose R : ℝ)) :
    (1 - p) ^ (k.choose R) ≤ Real.exp (-c) := by
  have h1p : 1 - p ≤ Real.exp (-p) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
  have hpow : (1 - p) ^ (k.choose R) ≤ (Real.exp (-p)) ^ (k.choose R) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1p (k.choose R)
  have hchoose_ne : (k.choose R : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hRk).ne'
  have hmul : (k.choose R : ℝ) * (-p) = -c := by
    rw [hp_eq]
    field_simp [hchoose_ne]
  rwa [← Real.exp_nat_mul, hmul] at hpow

private lemma recursive_step_scalar_bound {R r : ℕ} (hR : 1 ≤ R)
    {β c μ q δ C D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hμ : 0 < μ)
    (hq : q = Real.exp (-c) / (1 - β) ^ R)
    (hδ : 0 < δ) (hq_eq : q = 1 - 3 * δ) (h12δ : 0 < 1 - 2 * δ)
    (hineq : c / β ^ R + Real.exp (-c) * μ / (1 - β) ^ R ≤ μ)
    (hC1 : c * (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) +
      Real.exp (-c) * μ * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R) ≤ C)
    (hC2 : Real.exp (-c) * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R) ≤ C)
    (hCD : C / δ ≤ D)
    (hr3 : 3 ≤ r) (hr1 : 8 * (R : ℝ) ^ 2 / β ≤ (r : ℝ))
    (hrC : C / δ ≤ (r : ℝ))
    (hrlog : Real.exp (Real.log (1 / (1 - β)) / δ) / (1 - β) ≤ (r : ℝ)) :
    c / (⌊β * (r : ℝ)⌋₊.choose R : ℝ) +
        Real.exp (-c) *
          (μ + D / Real.log (((r - ⌊β * (r : ℝ)⌋₊ : ℕ) : ℝ) + 3)) /
            ((r - ⌊β * (r : ℝ)⌋₊ + R).choose R : ℝ) ≤
      (μ + D / Real.log ((r : ℝ) + 3)) * ((r + R).choose R : ℝ)⁻¹ := by
  let k : ℕ := ⌊β * (r : ℝ)⌋₊
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have hr3_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    linarith
  have hD_pos : 0 < D := (div_pos (by
    have hC1_pos : 0 < c * (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) +
        Real.exp (-c) * μ * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R) := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have h1β : 0 < 1 - β := sub_pos.mpr hβ1
      positivity
    exact hC1_pos.trans_le hC1) hδ).trans_le hCD
  have hk_le_r : k ≤ r := by
    have hk_le : (k : ℝ) ≤ β * (r : ℝ) := Nat.floor_le (mul_nonneg hβ0.le hr_pos.le)
    have hk_lt : (k : ℝ) < (r : ℝ) := hk_le.trans_lt (by nlinarith)
    exact Nat.le_of_lt (by exact_mod_cast hk_lt)
  have hM_pos : (0 : ℝ) < ((r + R).choose R : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left R r)
  rw [le_mul_inv_iff₀ hM_pos]
  have h2R2 : 2 * (R : ℝ) ^ 2 ≤ (r : ℝ) := by
    have h8 : 8 * (R : ℝ) ^ 2 ≤ 8 * (R : ℝ) ^ 2 / β :=
      le_div_self (by positivity) hβ0 hβ1.le
    nlinarith
  have hbr1 :
      ((r + R).choose R : ℝ) / (k.choose R : ℝ) ≤
        1 / β ^ R + (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) / (r : ℝ) :=
    choose_add_div_floor_choose_le hR hβ0 hβ1 hr1
  have hbr2 :
      ((r + R).choose R : ℝ) / ((r - k + R).choose R : ℝ) ≤
        1 / (1 - β) ^ R + (2 * (R : ℝ) ^ 2 / (1 - β) ^ R) / (r : ℝ) :=
    choose_add_div_sub_floor_add_choose_le hR hβ0 hβ1 h2R2
  have hlog_r3_pos : 0 < Real.log ((r : ℝ) + 3) := by
    have hr3_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    exact Real.log_pos (by linarith)
  have hlog_rk3_pos : 0 < Real.log (((r - k : ℕ) : ℝ) + 3) := by
    have hcast : ((r - k : ℕ) : ℝ) + 3 = ((r - k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : (3 : ℝ) ≤ ((r - k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ r - k + 3)
    exact Real.log_pos (by linarith)
  have hterm1 :
      (c / (k.choose R : ℝ)) * ((r + R).choose R : ℝ) ≤
        c / β ^ R + (c * (8 * (R : ℝ) ^ 2 / β ^ (R + 1))) / (r : ℝ) := by
    have heq : (c / (k.choose R : ℝ)) * ((r + R).choose R : ℝ) =
        c * (((r + R).choose R : ℝ) / (k.choose R : ℝ)) := by ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hbr1 hc.le).trans_eq (by ring)
  have hterm2 :
      (Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) /
          ((r - k + R).choose R : ℝ)) * ((r + R).choose R : ℝ) ≤
        Real.exp (-c) * μ / (1 - β) ^ R +
          (Real.exp (-c) * μ * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ) +
          (q + (Real.exp (-c) * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ)) *
            (D / Real.log (((r - k : ℕ) : ℝ) + 3)) := by
    have heq :
        (Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) /
            ((r - k + R).choose R : ℝ)) * ((r + R).choose R : ℝ) =
          (Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3))) *
            (((r + R).choose R : ℝ) / ((r - k + R).choose R : ℝ)) := by ring
    rw [heq]
    have hcoef_nonneg : 0 ≤ Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) := by
      positivity
    refine (mul_le_mul_of_nonneg_left hbr2 hcoef_nonneg).trans_eq ?_
    rw [hq]
    ring
  have hC_div_le_delta : C / (r : ℝ) ≤ δ := by
    rw [div_le_iff₀ hr_pos]
    have := (div_le_iff₀ hδ).mp hrC
    nlinarith
  have hC_div_le_log : C / (r : ℝ) ≤ δ * (D / Real.log ((r : ℝ) + 3)) := by
    have hlog_le_r : Real.log ((r : ℝ) + 3) ≤ (r : ℝ) := log_natCast_add_three_le hr3
    have hC_nonneg : 0 ≤ C := by
      have h1β : 0 < 1 - β := sub_pos.mpr hβ1
      exact le_trans (by positivity) hC2
    have h1 : C / (r : ℝ) ≤ C / Real.log ((r : ℝ) + 3) :=
      div_le_div_of_nonneg_left hC_nonneg hlog_r3_pos hlog_le_r
    have hC_le_δD : C ≤ δ * D := by
      have := (div_le_iff₀ hδ).mp hCD
      linarith
    have h2 : C / Real.log ((r : ℝ) + 3) ≤ (δ * D) / Real.log ((r : ℝ) + 3) :=
      div_le_div_of_nonneg_right hC_le_δD hlog_r3_pos.le
    exact h1.trans (h2.trans_eq (by ring))
  have hinv_log :
      1 / Real.log (((r - k : ℕ) : ℝ) + 3) ≤ (1 + δ) / Real.log ((r : ℝ) + 3) := by
    have hcast : ((r - k : ℕ) : ℝ) + 3 = ((r - k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact inv_log_sub_floor_add_three_le hβ0 hβ1 hδ hrlog
  have hlog_prod :
      (q + (Real.exp (-c) * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ)) *
          (D / Real.log (((r - k : ℕ) : ℝ) + 3)) ≤
        (1 - δ) * (D / Real.log ((r : ℝ) + 3)) := by
    have hq_plus : q + (Real.exp (-c) * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ) ≤ 1 - 2 * δ := by
      have hdiv : (Real.exp (-c) * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ) ≤ C / (r : ℝ) :=
        div_le_div_of_nonneg_right hC2 hr_pos.le
      linarith [hq_eq, hC_div_le_delta]
    have hD_inv :
        D / Real.log (((r - k : ℕ) : ℝ) + 3) ≤ (1 + δ) * (D / Real.log ((r : ℝ) + 3)) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div D (Real.log ((r : ℝ) + 3))]
      have hmul := mul_le_mul_of_nonneg_left hinv_log hD_pos.le
      have heq : D * ((1 + δ) / Real.log ((r : ℝ) + 3)) =
          (1 + δ) * (D * (1 / Real.log ((r : ℝ) + 3))) := by ring
      linarith
    have hcomb := mul_le_mul hq_plus hD_inv (by positivity) h12δ.le
    have hquad : (1 - 2 * δ) * ((1 + δ) * (D / Real.log ((r : ℝ) + 3))) ≤
        (1 - δ) * (D / Real.log ((r : ℝ) + 3)) := by
      have hdiff : (1 - δ) - (1 - 2 * δ) * (1 + δ) = 2 * δ ^ 2 := by ring
      have hsq : (1 - 2 * δ) * (1 + δ) ≤ 1 - δ := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hsq (div_nonneg hD_pos.le hlog_r3_pos.le)
      linarith
    exact hcomb.trans hquad
  have hC1_div :
      (c * (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) +
          Real.exp (-c) * μ * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ) ≤
        C / (r : ℝ) :=
    div_le_div_of_nonneg_right hC1 hr_pos.le
  calc
    (c / (k.choose R : ℝ) +
        Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) /
          ((r - k + R).choose R : ℝ)) * ((r + R).choose R : ℝ)
        = (c / (k.choose R : ℝ)) * ((r + R).choose R : ℝ) +
          (Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) /
            ((r - k + R).choose R : ℝ)) * ((r + R).choose R : ℝ) := by ring
    _ ≤ (c / β ^ R + Real.exp (-c) * μ / (1 - β) ^ R) +
          (c * (8 * (R : ℝ) ^ 2 / β ^ (R + 1)) +
            Real.exp (-c) * μ * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ) +
          (q + (Real.exp (-c) * (2 * (R : ℝ) ^ 2 / (1 - β) ^ R)) / (r : ℝ)) *
            (D / Real.log (((r - k : ℕ) : ℝ) + 3)) := by
          rw [add_div]
          linarith [hterm1, hterm2]
    _ ≤ μ + C / (r : ℝ) + (1 - δ) * (D / Real.log ((r : ℝ) + 3)) := by
          linarith [hineq, hC1_div, hlog_prod]
    _ ≤ μ + δ * (D / Real.log ((r : ℝ) + 3)) + (1 - δ) * (D / Real.log ((r : ℝ) + 3)) := by
          linarith [hC_div_le_log]
    _ = μ + D / Real.log ((r : ℝ) + 3) := by ring

/-- **General recursive Turán `(n, r + R, r)`-system upper bound**:
if `1 ≤ R`, `0 < β < 1`, and `c, μ > 0` satisfy `Real.exp (-c) < (1 - β) ^ R` and
`c / β ^ R + Real.exp (-c) * μ / (1 - β) ^ R ≤ μ`, then there exists `D > 0` such that for all
`n, r : ℕ`, there exists a Turán `(r + R, r)`-system `H` on `Fin n` with
`#H.edges ≤ (μ + D / Real.log (r + 3)) * ((r + R).choose R)⁻¹ * n.choose r`. -/
theorem exists_isTuranSystem_add_card_edges_le {R : ℕ} (hR : 1 ≤ R)
    {β c μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hμ : 0 < μ)
    (hexp : Real.exp (-c) < (1 - β) ^ R)
    (hineq : c / β ^ R + Real.exp (-c) * μ / (1 - β) ^ R ≤ μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n r : ℕ, ∃ H : UniformHypergraph r (Fin n),
      H.IsTuranSystem (r + R) ∧
      (#H.edges : ℝ) ≤
        (μ + D / Real.log ((r : ℝ) + 3)) * ((r + R).choose R : ℝ)⁻¹ * (n.choose r : ℝ) := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1βR_pos : 0 < (1 - β) ^ R := pow_pos h1β_pos R
  let q : ℝ := Real.exp (-c) / (1 - β) ^ R
  have hq_pos : 0 < q := div_pos (Real.exp_pos (-c)) h1βR_pos
  have hq_lt_one : q < 1 := (div_lt_one h1βR_pos).mpr hexp
  let δ : ℝ := (1 - q) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hq_eq : q = 1 - 3 * δ := by dsimp [δ]; ring
  have h12δ : 0 < 1 - 2 * δ := by dsimp [δ]; linarith
  let C₁ : ℝ := 8 * (R : ℝ) ^ 2 / β ^ (R + 1)
  let C₂ : ℝ := 2 * (R : ℝ) ^ 2 / (1 - β) ^ R
  let C : ℝ := max (c * C₁ + Real.exp (-c) * μ * C₂) (Real.exp (-c) * C₂)
  have hC1 : c * C₁ + Real.exp (-c) * μ * C₂ ≤ C := le_max_left _ _
  have hC2 : Real.exp (-c) * C₂ ≤ C := le_max_right _ _
  let Br : ℝ :=
    max 3 (max (8 * (R : ℝ) ^ 2 / β)
      (max (2 * c * (R.factorial : ℝ) / β)
        (max (C / δ) (Real.exp (Real.log (1 / (1 - β)) / δ) / (1 - β)))))
  let r₀ : ℕ := ⌈Br⌉₊
  let D : ℝ := max 1 (max (C / δ) (((r₀ + R).choose R : ℝ) * Real.log ((r₀ : ℝ) + 3)))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCD : C / δ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hbase_D : ((r₀ + R).choose R : ℝ) * Real.log ((r₀ : ℝ) + 3) ≤ D :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, hD_pos, fun n r ↦ ?_⟩
  revert n
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro n
    by_cases hr_le : r ≤ r₀
    · refine ⟨complete r (Fin n), isTuranSystem_complete (Nat.le_add_right r R), ?_⟩
      have hcard : #(complete r (Fin n)).edges = n.choose r := by
        rw [card_edges_complete, Fintype.card_fin]
      rw [hcard]
      have hM_pos : (0 : ℝ) < ((r + R).choose R : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_left R r)
      have hlog_pos : 0 < Real.log ((r : ℝ) + 3) :=
        Real.log_pos (by linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r])
      have hM_le : ((r + R).choose R : ℝ) ≤ ((r₀ + R).choose R : ℝ) := by
        exact_mod_cast Nat.choose_le_choose R (Nat.add_le_add_right hr_le R)
      have hlog_le : Real.log ((r : ℝ) + 3) ≤ Real.log ((r₀ : ℝ) + 3) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hprod_le : ((r + R).choose R : ℝ) * Real.log ((r : ℝ) + 3) ≤ D := by
        have h1 : ((r + R).choose R : ℝ) * Real.log ((r : ℝ) + 3) ≤
            ((r₀ + R).choose R : ℝ) * Real.log ((r₀ : ℝ) + 3) :=
          mul_le_mul hM_le hlog_le hlog_pos.le (by positivity)
        exact h1.trans hbase_D
      have hM_bound : ((r + R).choose R : ℝ) ≤ μ + D / Real.log ((r : ℝ) + 3) := by
        have hdiv : ((r + R).choose R : ℝ) ≤ D / Real.log ((r : ℝ) + 3) :=
          (le_div_iff₀ hlog_pos).mpr hprod_le
        linarith
      have h1_le : 1 ≤ (μ + D / Real.log ((r : ℝ) + 3)) * ((r + R).choose R : ℝ)⁻¹ :=
        (le_mul_inv_iff₀ hM_pos).mpr (by linarith)
      calc
        (n.choose r : ℝ) = 1 * (n.choose r : ℝ) := (one_mul _).symm
        _ ≤ ((μ + D / Real.log ((r : ℝ) + 3)) * ((r + R).choose R : ℝ)⁻¹) * (n.choose r : ℝ) :=
            mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg _)
    · have hr_gt : r₀ < r := Nat.lt_of_not_ge hr_le
      have hBr_lt : Br < (r : ℝ) :=
        (Nat.le_ceil Br).trans_lt (by exact_mod_cast hr_gt)
      have hr3_real : (3 : ℝ) ≤ (r : ℝ) := (le_max_left _ _).trans hBr_lt.le
      have hr3 : 3 ≤ r := by exact_mod_cast hr3_real
      have hr1 : 8 * (R : ℝ) ^ 2 / β ≤ (r : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hBr_lt.le
      have hr2 : 2 * c * (R.factorial : ℝ) / β ≤ (r : ℝ) :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hBr_lt.le
      have hrC : C / δ ≤ (r : ℝ) :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hBr_lt.le
      have hrlog : Real.exp (Real.log (1 / (1 - β)) / δ) / (1 - β) ≤ (r : ℝ) :=
        ((((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hBr_lt.le
      let k : ℕ := ⌊β * (r : ℝ)⌋₊
      have hR_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hβr_ge : 8 * (R : ℝ) ^ 2 ≤ β * (r : ℝ) := by
        linarith [(div_le_iff₀ hβ0).mp hr1]
      have hRk : R ≤ k := Nat.le_floor (by nlinarith)
      have hk1 : 1 ≤ k := le_trans hR hRk
      have hk_lt_r : k < r := by
        have hk_le_real : (k : ℝ) ≤ β * (r : ℝ) :=
          Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg r))
        have hk_lt_real : (k : ℝ) < (r : ℝ) := hk_le_real.trans_lt (by nlinarith)
        exact_mod_cast hk_lt_real
      have hkr : k ≤ r := hk_lt_r.le
      have hrk_lt : r - k < r := Nat.sub_lt (by omega) hk1
      let G : (m : ℕ) → UniformHypergraph (r - k) (Fin m) := fun m ↦
        (ih (r - k) hrk_lt m).choose
      have hG_turan : ∀ m : ℕ, (G m).IsTuranSystem (r - k + R) := fun m ↦
        (ih (r - k) hrk_lt m).choose_spec.1
      have hG_card :
          ∀ m : ℕ,
            (#(G m).edges : ℝ) ≤
              ((μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) *
                  ((r - k + R).choose R : ℝ)⁻¹) * (m.choose (r - k) : ℝ) :=
        fun m ↦ (ih (r - k) hrk_lt m).choose_spec.2
      let p : ℝ := c / (k.choose R : ℝ)
      have hchoose_kR_pos : (0 : ℝ) < (k.choose R : ℝ) := by
        exact_mod_cast Nat.choose_pos hRk
      have hp0 : 0 ≤ p := div_nonneg hc.le hchoose_kR_pos.le
      have hp1 : p ≤ 1 :=
        (div_le_one hchoose_kR_pos).mpr (choose_floor_ge_of_bound hR hβ0 hr1 hr2)
      obtain ⟨H, hH_turan, hH_edges⟩ :=
        exists_isTuranSystem_rightExtend_union_le (n := n) hk1 hRk hkr hp0 hp1 G hG_turan hG_card
      refine ⟨H, hH_turan, ?_⟩
      have hexp_le : (1 - p) ^ (k.choose R) ≤ Real.exp (-c) :=
        one_sub_div_choose_pow_le_exp_neg hRk hp1 rfl
      have hscalar := recursive_step_scalar_bound hR hβ0 hβ1 hc hμ rfl hδ_pos hq_eq h12δ
        hineq hC1 hC2 hCD hr3 hr1 hrC hrlog
      have hstep1 :
          p + (1 - p) ^ (k.choose R) *
            ((μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) * ((r - k + R).choose R : ℝ)⁻¹) ≤
          c / (k.choose R : ℝ) +
            Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) /
              ((r - k + R).choose R : ℝ) := by
        have hlog_rk_pos : 0 < Real.log (((r - k : ℕ) : ℝ) + 3) :=
          Real.log_pos (by linarith [show (0 : ℝ) ≤ ((r - k : ℕ) : ℝ) from Nat.cast_nonneg _])
        have hM_nonneg :
            0 ≤ (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) * ((r - k + R).choose R : ℝ)⁻¹ :=
          mul_nonneg (add_nonneg hμ.le (div_nonneg hD_pos.le hlog_rk_pos.le))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
        have hmul := mul_le_mul_of_nonneg_right hexp_le hM_nonneg
        dsimp [p] at hmul ⊢
        linarith [show Real.exp (-c) *
            ((μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) * ((r - k + R).choose R : ℝ)⁻¹) =
          Real.exp (-c) * (μ + D / Real.log (((r - k : ℕ) : ℝ) + 3)) /
            ((r - k + R).choose R : ℝ) by ring]
      exact hH_edges.trans (mul_le_mul_of_nonneg_right (hstep1.trans hscalar) (Nat.cast_nonneg _))

/-- **Turán covering number consequence**: under the hypotheses of
`exists_isTuranSystem_add_card_edges_le`, there exists `D > 0` such that for all `n, r : ℕ`,
`turanSystemNumber (r + R) r n ≤ (μ + D / Real.log (r + 3)) * ((r + R).choose R)⁻¹ * n.choose r`. -/
theorem exists_turanSystemNumber_add_le {R : ℕ} (hR : 1 ≤ R)
    {β c μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hμ : 0 < μ)
    (hexp : Real.exp (-c) < (1 - β) ^ R)
    (hineq : c / β ^ R + Real.exp (-c) * μ / (1 - β) ^ R ≤ μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n r : ℕ,
      (turanSystemNumber (r + R) r n : ℝ) ≤
        (μ + D / Real.log ((r : ℝ) + 3)) * ((r + R).choose R : ℝ)⁻¹ * (n.choose r : ℝ) := by
  obtain ⟨D, hDpos, hD⟩ := exists_isTuranSystem_add_card_edges_le hR hβ0 hβ1 hc hμ hexp hineq
  refine ⟨D, hDpos, fun n r ↦ ?_⟩
  obtain ⟨H, hHT, hHcard⟩ := hD n r
  exact (Nat.cast_le.mpr (turanSystemNumber_le_card_edges hHT)).trans hHcard

/-- **Turán covering density consequence**: under the hypotheses of
`exists_isTuranSystem_add_card_edges_le`, there exists `D > 0` such that for all `r : ℕ`,
`turanSystemDensity (r + R) r ≤ (μ + D / Real.log (r + 3)) * ((r + R).choose R)⁻¹`. -/
theorem exists_turanSystemDensity_add_le {R : ℕ} (hR : 1 ≤ R)
    {β c μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hμ : 0 < μ)
    (hexp : Real.exp (-c) < (1 - β) ^ R)
    (hineq : c / β ^ R + Real.exp (-c) * μ / (1 - β) ^ R ≤ μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ,
      turanSystemDensity (r + R) r ≤
        (μ + D / Real.log ((r : ℝ) + 3)) * ((r + R).choose R : ℝ)⁻¹ := by
  obtain ⟨D, hDpos, hD⟩ := exists_turanSystemNumber_add_le hR hβ0 hβ1 hc hμ hexp hineq
  exact ⟨D, hDpos, fun r ↦
    turanSystemDensity_le_of_eventually_le (Eventually.of_forall fun n ↦ hD n r)⟩

end GeneralLemma

/-! ### 3. Non-vacuity and active rational feasibility witnesses -/

section Witnesses

/-- Concrete rational feasibility witness at `R = 1` with
`(β, c, μ) = (715 / 1000, 251 / 100, 4911 / 1000)`, verified from `mainPartTwo_rational_feasible`
and yielding an explicit Turán `(r + 1, r)`-density bound for all `r : ℕ`. -/
theorem generalLemma_rational_witness :
    0 < (715 / 1000 : ℝ) ∧ (715 / 1000 : ℝ) < 1 ∧
      0 < (251 / 100 : ℝ) ∧ 0 < (4911 / 1000 : ℝ) ∧
      Real.exp (-(251 / 100 : ℝ)) < (1 - (715 / 1000 : ℝ)) ^ 1 ∧
      (251 / 100 : ℝ) / (715 / 1000 : ℝ) ^ 1 +
        Real.exp (-(251 / 100 : ℝ)) * (4911 / 1000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1 ≤
          (4911 / 1000 : ℝ) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ,
        turanSystemDensity (r + 1) r ≤
          (4911 / 1000 + D / Real.log ((r : ℝ) + 3)) * ((r : ℝ) + 1)⁻¹ := by
  obtain ⟨hβ0, hβ1, hc, _, _, hexp, hineq₀⟩ := mainPartTwo_rational_feasible
  have hden : (0 : ℝ) < (1 - (715 / 1000 : ℝ)) ^ 1 := by norm_num
  have hq : Real.exp (-(251 / 100 : ℝ)) / (1 - (715 / 1000 : ℝ)) ^ 1 < 1 :=
    (div_lt_one hden).mpr hexp
  have hineq :
      (251 / 100 : ℝ) / (715 / 1000 : ℝ) ^ 1 +
        Real.exp (-(251 / 100 : ℝ)) * (4911 / 1000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1 ≤
          (4911 / 1000 : ℝ) := by
    have hdiff :
        (1 - Real.exp (-(251 / 100 : ℝ)) / (1 - (715 / 1000 : ℝ)) ^ 1) * (49109 / 10000 : ℝ) ≤
          (1 - Real.exp (-(251 / 100 : ℝ)) / (1 - (715 / 1000 : ℝ)) ^ 1) * (4911 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hq.le)
    have hstep1 :
        (1 - Real.exp (-(251 / 100 : ℝ)) / (1 - (715 / 1000 : ℝ)) ^ 1) * (49109 / 10000 : ℝ) =
          (49109 / 10000 : ℝ) -
            Real.exp (-(251 / 100 : ℝ)) * (49109 / 10000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1 := by
      ring
    have hstep2 :
        (1 - Real.exp (-(251 / 100 : ℝ)) / (1 - (715 / 1000 : ℝ)) ^ 1) * (4911 / 1000 : ℝ) =
          (4911 / 1000 : ℝ) -
            Real.exp (-(251 / 100 : ℝ)) * (4911 / 1000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1 := by
      ring
    linarith [hineq₀, hdiff, hstep1, hstep2]
  obtain ⟨D, hDpos, hD⟩ :=
    exists_turanSystemDensity_add_le (R := 1) le_rfl hβ0 hβ1 hc (by norm_num) hexp hineq
  refine ⟨hβ0, hβ1, hc, by norm_num, hexp, hineq, D, hDpos, fun r ↦ ?_⟩
  simpa [Nat.choose_one_right] using hD r

/-- Concrete rational feasibility witness at `R = 2` with `(β, c, μ) = (1 / 2, 2, 25)`,
demonstrating active non-vacuity of `exists_turanSystemDensity_add_le` beyond `R = 1`. -/
theorem generalLemma_rational_witness_two :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 25 ∧
      Real.exp (-2 : ℝ) < (1 - (1 / 2 : ℝ)) ^ 2 ∧
      (2 : ℝ) / (1 / 2 : ℝ) ^ 2 +
        Real.exp (-2 : ℝ) * 25 / (1 - (1 / 2 : ℝ)) ^ 2 ≤ 25 ∧
      ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ,
        turanSystemDensity (r + 2) r ≤
          (25 + D / Real.log ((r : ℝ) + 3)) * ((r + 2).choose 2 : ℝ)⁻¹ := by
  have hsum : (19 : ℝ) / 3 ≤ ∑ i ∈ range 4, (2 : ℝ) ^ i / Nat.factorial i := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero]
  have hexp_ge : (19 : ℝ) / 3 ≤ Real.exp 2 :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 4)
  have hexp_neg_le : Real.exp (-2 : ℝ) ≤ 3 / 19 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hexp_ge)
  have hexp : Real.exp (-2 : ℝ) < (1 - (1 / 2 : ℝ)) ^ 2 := by
    linarith [show (3 / 19 : ℝ) < (1 - (1 / 2 : ℝ)) ^ 2 by norm_num]
  have hineq : (2 : ℝ) / (1 / 2 : ℝ) ^ 2 + Real.exp (-2 : ℝ) * 25 / (1 - (1 / 2 : ℝ)) ^ 2 ≤ 25 := by
    calc
      (2 : ℝ) / (1 / 2 : ℝ) ^ 2 + Real.exp (-2 : ℝ) * 25 / (1 - (1 / 2 : ℝ)) ^ 2
          ≤ (2 : ℝ) / (1 / 2 : ℝ) ^ 2 + (3 / 19 : ℝ) * 25 / (1 - (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ ≤ 25 := by norm_num
  obtain ⟨D, hDpos, hD⟩ :=
    exists_turanSystemDensity_add_le (R := 2) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hexp hineq
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hexp, hineq, D, hDpos, hD⟩

end Witnesses

end Papers.arxiv_2406_07443
