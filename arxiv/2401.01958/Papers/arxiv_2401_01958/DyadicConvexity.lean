module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
   "Constrained quantization for the Cantor distribution with a family of constraints",
   arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
"Constrained quantization for the Cantor distribution with a family of constraints",
arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_01958/README.md.
-/

public import Papers.arxiv_2401_01958.DyadicCodebooks

/-!
# Convexity and Monotonicity of the Dyadic Unconstrained Distortion Formula

Piecewise-linear interpolation of $n \mapsto V_n^{\mathrm{unconstrained}}(P)$ on dyadic intervals
$[2^k, 2^{k+1}]$, establishing antitonicity, explicit upper bounds at $n \ge 2$ and $n \ge 4$,
and the subadditivity inequality $18 \, f(n_1 + n_2) \le f(n_1) + f(n_2)$ used in the inductive
proof of Proposition 3.2.

## Main declarations

- `eighteen_mul_cantorDyadicFormula_add_le`
- `cantorDyadicFormula_le_two`, `cantorDyadicFormula_le_four`, `cantorDyadicFormula_anti`

## Source correspondence

- Section 3 (`arXiv:2401.01958`): auxiliary convexity inequalities for Proposition 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2401_01958

open Real

/-! ### Piecewise-Linear Interpolation and Convexity of `cantorDyadicFormula` -/

section DyadicConvexity

private noncomputable def dyadicPiecewiseLinear (x : ℝ) : ℝ :=
  cantorDyadicFormula (Nat.floor x) -
    (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ cantorDyadicLevel (Nat.floor x)) *
      (x - (Nat.floor x : ℝ))

private lemma dyadicPiecewiseLinear_natCast (n : ℕ) :
    dyadicPiecewiseLinear (n : ℝ) = cantorDyadicFormula n := by
  simp [dyadicPiecewiseLinear, Nat.floor_natCast]

private lemma dyadicPiecewiseLinear_two_mul {x : ℝ} (hx : 1 ≤ x) :
    dyadicPiecewiseLinear (2 * x) = (1 / 9 : ℝ) * dyadicPiecewiseLinear x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hm1 : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx : ((1 : ℕ) : ℝ) ≤ x)
  have hm_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
  have hlt_m1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hk_lo, hk_hi⟩ := two_pow_cantorDyadicLevel_le_and_lt hm1
  have hfloor2 : Nat.floor (2 * x) = 2 * Nat.floor x ∨
      Nat.floor (2 * x) = 2 * Nat.floor x + 1 := by
    have h1 : 2 * Nat.floor x ≤ Nat.floor (2 * x) := Nat.le_floor (by push_cast; linarith)
    have h2 : Nat.floor (2 * x) < 2 * Nat.floor x + 2 :=
      (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    omega
  have hk_two : ∀ r : ℕ, r = 2 * Nat.floor x ∨ r = 2 * Nat.floor x + 1 →
      cantorDyadicLevel r = cantorDyadicLevel (Nat.floor x) + 1 := by
    intro r hr
    rw [cantorDyadicLevel_def]
    refine le_antisymm ?_ ?_
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega)
        (by rw [pow_succ', pow_succ']; omega))
    · exact Nat.le_log_of_pow_le Nat.one_lt_two (by rw [pow_succ']; omega)
  rcases hfloor2 with hfl | hfl
  · have hkl : cantorDyadicLevel (Nat.floor (2 * x)) = cantorDyadicLevel (Nat.floor x) + 1 :=
      hk_two _ (Or.inl hfl)
    dsimp only [dyadicPiecewiseLinear]
    rw [cantorDyadicFormula_def, cantorDyadicFormula_def, hkl, hfl, pow_succ (18 : ℝ)]
    push_cast; ring
  · have hkl : cantorDyadicLevel (Nat.floor (2 * x)) = cantorDyadicLevel (Nat.floor x) + 1 :=
      hk_two _ (Or.inr hfl)
    dsimp only [dyadicPiecewiseLinear]
    rw [cantorDyadicFormula_def, cantorDyadicFormula_def, hkl, hfl, pow_succ (18 : ℝ)]
    push_cast; ring

private lemma dyadicPiecewiseLinear_eq_on_interval {k : ℕ} {x : ℝ}
    (hlo : (2 : ℝ) ^ k ≤ x) (hhi : x ≤ (2 : ℝ) ^ (k + 1)) :
    dyadicPiecewiseLinear x =
      cantorVariance / (9 : ℝ) ^ k -
        (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ k) * (x - (2 : ℝ) ^ k) := by
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k).trans hlo
  have h18_eq : (18 : ℝ) ^ k = (2 : ℝ) ^ k * (9 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  rcases hhi.eq_or_lt with rfl | hlt
  · have hpow_nat : (2 : ℝ) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by norm_cast
    rw [hpow_nat, dyadicPiecewiseLinear_natCast, cantorDyadicFormula_def,
      cantorDyadicLevel_two_pow, pow_succ (18 : ℝ) k, h18_eq]
    push_cast; field_simp [h2pos.ne', h9pos.ne']; ring
  · have h2k_le_m : 2 ^ k ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hlo)
    have hm_lt_2k1 : Nat.floor x < 2 ^ (k + 1) :=
      (Nat.floor_lt hx0).mpr (by exact_mod_cast hlt)
    have hm_pos : 0 < Nat.floor x := lt_of_lt_of_le (Nat.two_pow_pos (w := k)) h2k_le_m
    have hkl : cantorDyadicLevel (Nat.floor x) = k := by
      rw [cantorDyadicLevel_def]
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hm_pos.ne' hm_lt_2k1))
        (Nat.le_log_of_pow_le Nat.one_lt_two h2k_le_m)
    dsimp only [dyadicPiecewiseLinear]
    rw [cantorDyadicFormula_def, hkl, h18_eq]
    field_simp [h2pos.ne', h9pos.ne']; ring

private lemma dyadicChord_succ_le_of_le {m : ℕ} {y : ℝ} (hy : y ≤ (2 : ℝ) ^ (m + 1)) :
    cantorVariance / (9 : ℝ) ^ (m + 1) -
        (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ (m + 1)) * (y - (2 : ℝ) ^ (m + 1)) ≤
      cantorVariance / (9 : ℝ) ^ m -
        (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ m) * (y - (2 : ℝ) ^ m) := by
  have h9_pos : (0 : ℝ) < (9 : ℝ) ^ m := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [pow_succ (9 : ℝ) m, pow_succ (18 : ℝ) m, pow_succ (2 : ℝ) m]
  have h18_eq : (18 : ℝ) ^ m = (2 : ℝ) ^ m * (9 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  rw [h18_eq]
  let U : ℝ := cantorVariance / ((2 : ℝ) ^ m * (9 : ℝ) ^ m)
  have hU1 : cantorVariance / (9 : ℝ) ^ m = U * (2 : ℝ) ^ m := by
    simp only [U]; field_simp [h2_pos.ne', h9_pos.ne']
  have hU2 : cantorVariance / ((9 : ℝ) ^ m * 9) = (1 / 9 : ℝ) * U * (2 : ℝ) ^ m := by
    simp only [U]; field_simp [h2_pos.ne', h9_pos.ne']
  have hU3 : cantorVariance / ((2 : ℝ) ^ m * (9 : ℝ) ^ m * 18) = (1 / 18 : ℝ) * U := by
    simp only [U]; ring
  rw [hU1, hU2, hU3]
  have hdiff :
      (U * (2 : ℝ) ^ m - (8 / 9 : ℝ) * U * (y - (2 : ℝ) ^ m)) -
        ((1 / 9 : ℝ) * U * (2 : ℝ) ^ m -
          (8 / 9 : ℝ) * ((1 / 18 : ℝ) * U) * (y - (2 : ℝ) ^ m * 2)) =
      (68 / 81 : ℝ) * U * ((2 : ℝ) ^ m * 2 - y) := by ring
  have hrem_nonneg : 0 ≤ (2 : ℝ) ^ m * 2 - y := by rw [← pow_succ]; linarith
  have hprod_nonneg : 0 ≤ (68 / 81 : ℝ) * U * ((2 : ℝ) ^ m * 2 - y) := by
    have hU_nonneg : 0 ≤ U := by dsimp only [U]; rw [cantorVariance_eq]; positivity
    positivity
  linarith

private lemma dyadicChord_le_succ_of_ge {m : ℕ} {y : ℝ} (hy : (2 : ℝ) ^ (m + 1) ≤ y) :
    cantorVariance / (9 : ℝ) ^ m -
        (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ m) * (y - (2 : ℝ) ^ m) ≤
      cantorVariance / (9 : ℝ) ^ (m + 1) -
        (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ (m + 1)) * (y - (2 : ℝ) ^ (m + 1)) := by
  have h9_pos : (0 : ℝ) < (9 : ℝ) ^ m := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [pow_succ (9 : ℝ) m, pow_succ (18 : ℝ) m, pow_succ (2 : ℝ) m]
  have h18_eq : (18 : ℝ) ^ m = (2 : ℝ) ^ m * (9 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  rw [h18_eq]
  let U : ℝ := cantorVariance / ((2 : ℝ) ^ m * (9 : ℝ) ^ m)
  have hU1 : cantorVariance / (9 : ℝ) ^ m = U * (2 : ℝ) ^ m := by
    simp only [U]; field_simp [h2_pos.ne', h9_pos.ne']
  have hU2 : cantorVariance / ((9 : ℝ) ^ m * 9) = (1 / 9 : ℝ) * U * (2 : ℝ) ^ m := by
    simp only [U]; field_simp [h2_pos.ne', h9_pos.ne']
  have hU3 : cantorVariance / ((2 : ℝ) ^ m * (9 : ℝ) ^ m * 18) = (1 / 18 : ℝ) * U := by
    simp only [U]; ring
  rw [hU1, hU2, hU3]
  have hdiff :
      ((1 / 9 : ℝ) * U * (2 : ℝ) ^ m -
          (8 / 9 : ℝ) * ((1 / 18 : ℝ) * U) * (y - (2 : ℝ) ^ m * 2)) -
        (U * (2 : ℝ) ^ m - (8 / 9 : ℝ) * U * (y - (2 : ℝ) ^ m)) =
      (68 / 81 : ℝ) * U * (y - (2 : ℝ) ^ (m + 1)) := by
    rw [pow_succ (2 : ℝ) m]; ring
  have hsub_nonneg : 0 ≤ y - (2 : ℝ) ^ (m + 1) := sub_nonneg.mpr hy
  have hprod_nonneg : 0 ≤ (68 / 81 : ℝ) * U * (y - (2 : ℝ) ^ (m + 1)) := by
    have hU_nonneg : 0 ≤ U := by dsimp only [U]; rw [cantorVariance_eq]; positivity
    positivity
  linarith

private lemma dyadicPiecewiseLinear_step_bound {k : ℕ} {y : ℝ} (hy : 1 ≤ y) :
    cantorVariance / (9 : ℝ) ^ k -
        (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ k) * (y - (2 : ℝ) ^ k) ≤
      dyadicPiecewiseLinear y := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hy_floor1 : 1 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast hy : ((1 : ℕ) : ℝ) ≤ y)
  let j : ℕ := cantorDyadicLevel (Nat.floor y)
  have hj_bounds := two_pow_cantorDyadicLevel_le_and_lt hy_floor1
  have hy_lo : (2 : ℝ) ^ j ≤ y :=
    (by exact_mod_cast hj_bounds.1 : (2 : ℝ) ^ j ≤ (Nat.floor y : ℝ)).trans (Nat.floor_le hy0)
  have hy_hi : y ≤ (2 : ℝ) ^ (j + 1) :=
    (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hj_bounds.2)
  rw [dyadicPiecewiseLinear_eq_on_interval hy_lo hy_hi]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · induction k, hjk using Nat.le_induction with
    | base => exact dyadicChord_succ_le_of_le hy_hi
    | succ m hm ih =>
      have hym : y ≤ (2 : ℝ) ^ (m + 1) :=
        hy_hi.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (dyadicChord_succ_le_of_le hym).trans ih
  · exact le_rfl
  · have hkj1 : k + 1 ≤ j := hkj
    clear_value j
    clear hy_hi
    induction j, hkj1 using Nat.le_induction with
    | base => exact dyadicChord_le_succ_of_ge hy_lo
    | succ m hm ih =>
      have hym : (2 : ℝ) ^ m ≤ y :=
        (pow_le_pow_right₀ (by norm_num) (by omega)).trans hy_lo
      exact (ih hym hm).trans (dyadicChord_le_succ_of_ge hy_lo)

private lemma dyadicPiecewiseLinear_midpoint_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    dyadicPiecewiseLinear ((x + y) / 2) ≤
      (dyadicPiecewiseLinear x + dyadicPiecewiseLinear y) / 2 := by
  have hm : 1 ≤ (x + y) / 2 := by linarith
  have hm0 : 0 ≤ (x + y) / 2 := zero_le_one.trans hm
  have hm_floor1 : 1 ≤ Nat.floor ((x + y) / 2) :=
    Nat.le_floor (by exact_mod_cast hm : ((1 : ℕ) : ℝ) ≤ (x + y) / 2)
  set k : ℕ := cantorDyadicLevel (Nat.floor ((x + y) / 2))
  have hk_bounds := two_pow_cantorDyadicLevel_le_and_lt hm_floor1
  have hm_lo : (2 : ℝ) ^ k ≤ (x + y) / 2 :=
    (by exact_mod_cast hk_bounds.1 : (2 : ℝ) ^ k ≤ (Nat.floor ((x + y) / 2) : ℝ)).trans
      (Nat.floor_le hm0)
  have hm_hi : (x + y) / 2 ≤ (2 : ℝ) ^ (k + 1) :=
    (Nat.lt_floor_add_one ((x + y) / 2)).le.trans (by exact_mod_cast hk_bounds.2)
  have hx_bound := dyadicPiecewiseLinear_step_bound (k := k) hx
  have hy_bound := dyadicPiecewiseLinear_step_bound (k := k) hy
  rw [dyadicPiecewiseLinear_eq_on_interval hm_lo hm_hi]
  linarith

/-- Self-similar convexity inequality $18 \, V_{n_1 + n_2}^{\mathrm{unconstrained}}(P) \le
V_{n_1}^{\mathrm{unconstrained}}(P) + V_{n_2}^{\mathrm{unconstrained}}(P)$ for $n_1, n_2 \ge 1$. -/
theorem eighteen_mul_cantorDyadicFormula_add_le {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    18 * cantorDyadicFormula (n₁ + n₂) ≤ cantorDyadicFormula n₁ + cantorDyadicFormula n₂ := by
  have h1 := dyadicPiecewiseLinear_natCast (n₁ + n₂)
  have h2le : (2 : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast (by omega : 2 ≤ n₁ + n₂)
  have h2 := dyadicPiecewiseLinear_two_mul (show (1 : ℝ) ≤ ((n₁ : ℝ) + (n₂ : ℝ)) / 2 by linarith)
  have hmid := dyadicPiecewiseLinear_midpoint_le
    (show (1 : ℝ) ≤ (n₁ : ℝ) by exact_mod_cast hn₁)
    (show (1 : ℝ) ≤ (n₂ : ℝ) by exact_mod_cast hn₂)
  rw [← dyadicPiecewiseLinear_natCast n₁, ← dyadicPiecewiseLinear_natCast n₂]
  have hcast : ((n₁ + n₂ : ℕ) : ℝ) = 2 * (((n₁ : ℝ) + (n₂ : ℝ)) / 2) := by push_cast; ring
  rw [← h1, hcast, h2]
  linarith

/-- Upper bound `cantorDyadicFormula n ≤ 1 / 72` for every $n \ge 2$. -/
theorem cantorDyadicFormula_le_two {n : ℕ} (hn : 2 ≤ n) :
    cantorDyadicFormula n ≤ 1 / 72 := by
  set k : ℕ := cantorDyadicLevel n
  have hk1 : 1 ≤ k := one_le_cantorDyadicLevel hn
  have h2pow : 2 ^ k ≤ n := (two_pow_cantorDyadicLevel_le_and_lt (by omega)).1
  have hV : cantorVariance = 1 / 8 := cantorVariance_eq
  rw [cantorDyadicFormula_def, hV]
  have hle_n :
      (2 : ℝ) ^ (k + 1) - (n : ℝ) + (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k := by
    have h2n : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2pow
    rw [pow_succ]; linarith
  have h18_eq : (18 : ℝ) ^ k = (2 : ℝ) ^ k * (9 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h9ge : (9 : ℝ) ≤ (9 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hk1
  calc (1 / (18 : ℝ) ^ k) * (1 / 8) *
          ((2 : ℝ) ^ (k + 1) - (n : ℝ) + (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ k))
      ≤ (1 / (18 : ℝ) ^ k) * (1 / 8) * (2 : ℝ) ^ k := by gcongr
    _ = 1 / (8 * (9 : ℝ) ^ k) := by rw [h18_eq]; field_simp [h2pos.ne']
    _ ≤ 1 / 72 := one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Upper bound `cantorDyadicFormula n ≤ 1 / 648` for every $n \ge 4$. -/
theorem cantorDyadicFormula_le_four {n : ℕ} (hn : 4 ≤ n) :
    cantorDyadicFormula n ≤ 1 / 648 := by
  set k : ℕ := cantorDyadicLevel n
  have hk2 : 2 ≤ k := by
    dsimp only [k]; rw [cantorDyadicLevel_def]
    exact Nat.le_log_of_pow_le Nat.one_lt_two (by norm_num; omega)
  have h2pow : 2 ^ k ≤ n := (two_pow_cantorDyadicLevel_le_and_lt (by omega)).1
  have hV : cantorVariance = 1 / 8 := cantorVariance_eq
  rw [cantorDyadicFormula_def, hV]
  have hle_n :
      (2 : ℝ) ^ (k + 1) - (n : ℝ) + (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k := by
    have h2n : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2pow
    rw [pow_succ]; linarith
  have h18_eq : (18 : ℝ) ^ k = (2 : ℝ) ^ k * (9 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h9ge : (81 : ℝ) ≤ (9 : ℝ) ^ k := by
    calc (81 : ℝ) = (9 : ℝ) ^ 2 := by norm_num
      _ ≤ (9 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk2
  calc (1 / (18 : ℝ) ^ k) * (1 / 8) *
          ((2 : ℝ) ^ (k + 1) - (n : ℝ) + (1 / 9 : ℝ) * ((n : ℝ) - (2 : ℝ) ^ k))
      ≤ (1 / (18 : ℝ) ^ k) * (1 / 8) * (2 : ℝ) ^ k := by gcongr
    _ = 1 / (8 * (9 : ℝ) ^ k) := by rw [h18_eq]; field_simp [h2pos.ne']
    _ ≤ 1 / 648 := one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Antitonicity `cantorDyadicFormula n ≤ cantorDyadicFormula m` for $1 \le m \le n$. -/
theorem cantorDyadicFormula_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    cantorDyadicFormula n ≤ cantorDyadicFormula m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ihd =>
    refine le_trans ?_ (ihd (by omega))
    set r : ℕ := m + d
    have hr1 : 1 ≤ r := by omega
    have hr_succ : m + (d + 1) = r + 1 := by omega
    rw [hr_succ, ← dyadicPiecewiseLinear_natCast (r + 1), ← dyadicPiecewiseLinear_natCast r,
      Nat.cast_add, Nat.cast_one]
    set k : ℕ := cantorDyadicLevel r
    have hk_bounds := two_pow_cantorDyadicLevel_le_and_lt hr1
    have hlo : (2 : ℝ) ^ k ≤ (r : ℝ) := by exact_mod_cast hk_bounds.1
    have hhi : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk_bounds.2
    rw [dyadicPiecewiseLinear_eq_on_interval (by linarith) hhi,
      dyadicPiecewiseLinear_eq_on_interval hlo (by linarith)]
    have hV : 0 ≤ cantorVariance := by rw [cantorVariance_eq]; norm_num
    have hpos : 0 ≤ (8 / 9 : ℝ) * (cantorVariance / (18 : ℝ) ^ k) := by positivity
    linarith

end DyadicConvexity

end Papers.arxiv_2401_01958
