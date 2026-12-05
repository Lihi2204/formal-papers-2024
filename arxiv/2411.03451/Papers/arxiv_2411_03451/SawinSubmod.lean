module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v1),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_03451/README.md.
-/

public import Papers.arxiv_2411_03451.SawinEntropy

import PaperLib.InformationTheory.Entropy.SawinCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03451.SawinCerts

/-!
# Submodularity of Sawin's Binary-OR Entropy Ratio (Lemma S1)

Formalization of Lemma S1 (`sawinRatio_submod`) in §4.2 of `arXiv:2411.03451v1` (*Redundancy Is
All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under
standard Lean axioms via William Sawin's submodularity transformation
`L(z) = log(binEntropy(e^{-z}))` and four rational-Bernstein certificates from `SawinCerts`.

## Main results

- `sawinRatio_submod`: for all `x, y ∈ [0, 1]`,
  `(Real.binEntropy x * sawinRatio y + Real.binEntropy y * sawinRatio x) / 2 ≤
    Real.binEntropy (x * y)`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03451

open Set

/-! ### Section 3: Analytic Calculus, `W > 0`, and Submodularity (`sawinRatio_submod`) -/

section SubmodProof

private lemma binEntropy_eq_log_terms (u : ℝ) :
    Real.binEntropy u = u * (-Real.log u) + (1 - u) * (-Real.log (1 - u)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring

private lemma neg_log_one_sub_ge_self {u : ℝ} (hu1 : u < 1) : u ≤ -Real.log (1 - u) := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hu1); linarith

private lemma one_sub_mul_neg_log_one_sub_le_self {u : ℝ} (hu1 : u < 1) :
    (1 - u) * (-Real.log (1 - u)) ≤ u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at h
  have hmul := mul_le_mul_of_nonneg_left h h1u.le
  rwa [show (1 - u) * ((1 - u)⁻¹ - 1) = u by field_simp [h1u.ne']; ring] at hmul

private lemma mul_neg_log_sq_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u * (-Real.log u) ^ 2 ≤ 1 := by
  set X := -Real.log u
  have hX0 : 0 ≤ X := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1)
  have hsq : X ^ 2 ≤ (1 + X / 4) ^ 4 := by
    have h2 : X ≤ (1 + X / 4) ^ 2 := by nlinarith [sq_nonneg (1 - X / 4)]
    have h4 := pow_le_pow_left₀ hX0 h2 2
    linarith [show ((1 + X / 4) ^ 2) ^ 2 = (1 + X / 4) ^ 4 by ring]
  have hexp : (1 + X / 4) ^ 4 ≤ u⁻¹ := by
    have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (X / 4)) 4
    have h4 : (Real.exp (X / 4)) ^ 4 = u⁻¹ := by
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      dsimp only [X]; rw [Real.exp_neg, Real.exp_log hu0]
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hsq.trans hexp) hu0.le
  rwa [mul_inv_cancel₀ hu0.ne'] at hmul

private lemma aFun_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < (1 - u) * (-Real.log (1 - u)) * (1 + (-Real.log (1 - u))) +
      (-Real.log u) * (u - (1 - u) * (-Real.log (1 - u))) := by
  set X := -Real.log u; set Y := -Real.log (1 - u)
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hY_pos : 0 < Y := hu0.trans_le (neg_log_one_sub_ge_self hu1)
  have hX_nn : 0 ≤ X := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le)
  have hrem : 0 ≤ u - (1 - u) * Y := sub_nonneg.mpr (one_sub_mul_neg_log_one_sub_le_self hu1)
  linarith [show 0 < (1 - u) * Y * (1 + Y) by positivity, mul_nonneg hX_nn hrem]

private lemma numW_pos_of_le_cent {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 100) :
    let X := -Real.log u; let Y := -Real.log (1 - u); let H := u * X + (1 - u) * Y
    let a := (1 - u) * Y * (1 + Y) + X * (u - (1 - u) * Y)
    0 < (1 - u) * H ^ 2 - u * X ^ 2 * a := by
  intro X Y H a
  have hu_lt1 : u < 1 := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt1
  have hX_gt4 : 4 < X := by
    have he4 : Real.exp 4 < u⁻¹ := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he4' : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
      have huinv : (100 : ℝ) ≤ u⁻¹ := (le_inv_comm₀ (by positivity) hu0).mpr (by linarith)
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    rw [show X = Real.log u⁻¹ by dsimp only [X]; rw [Real.log_inv]]
    exact (Real.lt_log_iff_exp_lt (inv_pos.mpr hu0)).mpr he4
  have hY_ge : u ≤ Y := neg_log_one_sub_ge_self hu_lt1
  have h1uY : (1 - u) * Y ≤ u := one_sub_mul_neg_log_one_sub_le_self hu_lt1
  have hY_ub : Y ≤ (100 / 99 : ℝ) * u := by
    have hY_div : Y ≤ u / (1 - u) := (le_div_iff₀' h1u).mpr (by linarith)
    have hdiv := div_le_div_of_nonneg_left hu0.le (by positivity : (0 : ℝ) < 99 / 100)
      (by linarith : (99 : ℝ) / 100 ≤ 1 - u)
    linarith [show u / (99 / 100) = (100 / 99 : ℝ) * u by ring]
  have huX2 : u * X ^ 2 ≤ 1 := mul_neg_log_sq_le_one hu0 hu_lt1.le
  have hH_ge : u * X + (1 - u) * u ≤ H := by
    dsimp only [H]; nlinarith [mul_le_mul_of_nonneg_left hY_ge h1u.le]
  have ha_ub : a ≤ u * (1 + (100 / 99 : ℝ) * u) + X * u ^ 2 := by
    have h1 : (1 - u) * Y * (1 + Y) ≤ u * (1 + (100 / 99 : ℝ) * u) :=
      mul_le_mul h1uY (by linarith) (by linarith) hu0.le
    have h2 : X * (u - (1 - u) * Y) ≤ X * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    dsimp only [a]; linarith
  have hH2_lb : (u * X + (1 - u) * u) ^ 2 ≤ H ^ 2 :=
    pow_le_pow_left₀ (by positivity) hH_ge 2
  have hid : (1 - u) * (u * X + (1 - u) * u) ^ 2 -
      u * X ^ 2 * (u * (1 + (100 / 99 : ℝ) * u) + X * u ^ 2) =
      u ^ 2 * ((1 - u) ^ 3 + X * (2 * (1 - u) ^ 2 - u * X ^ 2) -
        (1 + 100 / 99 : ℝ) * (u * X ^ 2)) := by ring
  have hcore : 0 < (1 - u) ^ 3 + X * (2 * (1 - u) ^ 2 - u * X ^ 2) -
      (1 + 100 / 99 : ℝ) * (u * X ^ 2) := by
    have h2u : 2 * (99 / 100 : ℝ) ^ 2 - 1 ≤ 2 * (1 - u) ^ 2 - u * X ^ 2 := by nlinarith
    have hXprod : 4 * (2 * (99 / 100 : ℝ) ^ 2 - 1) ≤ X * (2 * (1 - u) ^ 2 - u * X ^ 2) := by
      nlinarith
    nlinarith [show (0 : ℝ) < (1 - u) ^ 3 by positivity]
  have hpos : 0 < (1 - u) * (u * X + (1 - u) * u) ^ 2 -
      u * X ^ 2 * (u * (1 + (100 / 99 : ℝ) * u) + X * u ^ 2) := by
    rw [hid]; exact mul_pos (sq_pos_of_pos hu0) hcore
  nlinarith [mul_le_mul_of_nonneg_left hH2_lb h1u.le,
    mul_le_mul_of_nonneg_left ha_ub (by positivity : 0 ≤ u * X ^ 2)]

private lemma signs_of_zipModes {r q : ℤ} (hr : 0 < r) (hq : 0 < q) {x : ℝ}
    (hx0 : 0 ≤ x) (hxr : (q : ℝ) * x ≤ (r : ℝ)) :
    ∀ (es : List (ℕ × ℕ × Bool × PolyZ)) (ms : List Bool),
      es.length = ms.length →
      (List.zipWith (fun e chk ↦
        if chk then checkBernZ (if e.2.2.1 then e.2.2.2 else scaleZ (-1) e.2.2.2) r q
        else if e.2.2.1 then e.2.2.2.all (0 ≤ ·) else e.2.2.2.all (· ≤ 0)) es ms).all
        (· = true) = true →
      ∀ e ∈ es, (e.2.2.1 = true → 0 ≤ evalZ e.2.2.2 x) ∧
        (e.2.2.1 = false → evalZ e.2.2.2 x ≤ 0)
  | [], [], _, _, _, he => absurd he List.not_mem_nil
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | (ea, eb, pos, p) :: es, chk :: ms, hlen, hall, e, he => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    rcases List.mem_cons.mp he with rfl | he_tl
    · constructor
      · rintro rfl
        cases chk <;> simp only [↓reduceIte, Bool.false_eq_true] at hall
        · exact evalZ_nonneg_of_all_nonneg p hall.1 hx0
        · exact nonneg_of_checkBernZ hr hq hall.1 hx0 hxr
      · rintro rfl
        cases chk <;> simp only [↓reduceIte, Bool.false_eq_true] at hall
        · exact evalZ_nonpos_of_all_nonpos p hall.1 hx0
        · have hnn := nonneg_of_checkBernZ hr hq hall.1 hx0 hxr
          rw [evalZ_scaleZ] at hnn; dsimp only at *; norm_num at hnn; linarith
    · exact signs_of_zipModes hr hq hx0 hxr es ms hlen hall.2 e he_tl

private lemma evalRaw_scaleQuad {z : ℝ} {M : ℤ} {A B : ℝ} :
    ∀ raw : List (ℕ × ℕ × PolyZ),
      raw.all (fun e ↦ decide (1 ≤ e.2.2.length) && decide (e.2.2.length ≤ 10)) = true →
      evalRaw (fun p ↦ evalZ p z) A B (raw.map fun e ↦
        (e.1, e.2.1, scaleZ (M * 4 ^ (10 - e.2.2.length)) (substQuadZ e.2.2))) =
      ((M : ℝ) * 4 ^ 9) * evalRaw (fun p ↦ evalZ p ((1 + z) ^ 2 / 4)) A B raw
  | [], _ => by simp [evalRaw_nil]
  | (ea, eb, p) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := evalRaw_scaleQuad rest h.2 (z := z) (M := M) (A := A) (B := B)
    rw [List.map_cons, evalRaw_cons, evalRaw_cons, ih, evalZ_scaleZ, evalZ_substQuadZ]
    have hexp : ((M * 4 ^ (10 - p.length) : ℤ) : ℝ) * (4 : ℝ) ^ (p.length - 1) =
        (M : ℝ) * (4 : ℝ) ^ 9 := by
      push_cast; have hp : (10 - p.length) + (p.length - 1) = 9 := by omega
      rw [mul_assoc, ← pow_add, hp]
    calc (((M * 4 ^ (10 - p.length) : ℤ) : ℝ) *
          ((4 : ℝ) ^ (p.length - 1) * evalZ p ((1 + z) ^ 2 / 4))) * A ^ ea * B ^ eb +
        ((M : ℝ) * 4 ^ 9) * evalRaw (fun p ↦ evalZ p ((1 + z) ^ 2 / 4)) A B rest
      _ = (((M * 4 ^ (10 - p.length) : ℤ) : ℝ) * (4 : ℝ) ^ (p.length - 1)) *
            (evalZ p ((1 + z) ^ 2 / 4) * A ^ ea * B ^ eb) +
          ((M : ℝ) * 4 ^ 9) * evalRaw (fun p ↦ evalZ p ((1 + z) ^ 2 / 4)) A B rest := by ring
      _ = ((M : ℝ) * 4 ^ 9) * (evalZ p ((1 + z) ^ 2 / 4) * A ^ ea * B ^ eb +
            evalRaw (fun p ↦ evalZ p ((1 + z) ^ 2 / 4)) A B rest) := by rw [hexp]; ring

private lemma rawGrpXq_len_ok :
    rawGrpXq.all (fun e ↦ decide (1 ≤ e.2.2.length) && decide (e.2.2.length ≤ 10)) = true := by
  decide

private lemma rawGrpYp_len_ok :
    rawGrpYp.all (fun e ↦ decide (1 ≤ e.2.2.length) && decide (e.2.2.length ≤ 10)) = true := by
  decide

private lemma pade_q_bounds_Ioc {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    u ^ 2 / 2 ≤ (-Real.log (1 - u) - u) ∧
      (-Real.log (1 - u) - u) ≤ u ^ 2 * (3 - 2 * u) / (2 * (1 - u) * (3 - u)) := by
  have hu_lt1 : u < 1 := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt1
  have hlb := InformationTheory.neg_log_one_sub_ge_pade hu0.le hu_lt1
  have hub := InformationTheory.log_one_add_le_pade (div_nonneg hu0.le h1u.le)
  have hlog : Real.log (1 + u / (1 - u)) = -Real.log (1 - u) := by
    rw [show 1 + u / (1 - u) = (1 - u)⁻¹ by field_simp [h1u.ne']; ring, Real.log_inv]
  rw [hlog] at hub
  refine ⟨?_, ?_⟩
  · have h64 : 0 < 6 - 4 * u := by linarith
    have hid : u * (6 - u) / (6 - 4 * u) - u = 3 * u ^ 2 / (6 - 4 * u) := by
      rw [div_sub' h64.ne']; congr 1; ring
    have hle : u ^ 2 / 2 ≤ 3 * u ^ 2 / (6 - 4 * u) := by
      rw [div_le_div_iff₀ (by norm_num) h64]; nlinarith
    linarith
  · have hden : 0 < 6 + 4 * (u / (1 - u)) := by positivity
    have h62 : 0 < 3 - u := by linarith
    have h2den : 0 < 2 * (1 - u) * (3 - u) := by positivity
    have hid : (u / (1 - u)) * (6 + u / (1 - u)) / (6 + 4 * (u / (1 - u))) - u =
        u ^ 2 * (3 - 2 * u) / (2 * (1 - u) * (3 - u)) := by
      rw [div_sub' hden.ne', div_eq_div_iff hden.ne' h2den.ne']
      field_simp [h1u.ne']; ring
    linarith

private lemma numDW_nonneg_reg1 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ (5 / 7) ^ 4) :
    0 ≤ numDW u (-Real.log u) (-Real.log (1 - u)) := by
  set X := -Real.log u; set Y := -Real.log (1 - u); set q := Y - u
  have hu12 : u ≤ 1 / 2 := hu1.trans (by norm_num)
  set v := Real.sqrt (Real.sqrt u)
  have hv0 : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu0)
  have hv2 : v ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have hv4 : v ^ 4 = u := by calc v ^ 4 = (v ^ 2) ^ 2 := by ring
    _ = u := by rw [hv2, Real.sq_sqrt hu0.le]
  have hv57 : v ≤ 5 / 7 :=
    le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) (by rw [hv4]; exact hu1)
  have hv1 : v < 1 := hv57.trans_lt (by norm_num)
  have hvinv : 1 ≤ v⁻¹ := (one_le_inv₀ hv0).mpr hv1.le
  have hX_eq : X = 4 * Real.log v⁻¹ := by
    rw [show X = -Real.log (v ^ 4) by dsimp only [X]; rw [hv4], Real.log_pow, Real.log_inv]; ring
  have hX_lb : 8 * (1 - v) / (1 + v) ≤ X := by
    have h := InformationTheory.log_ge_two_mul_sub_div_add hvinv
    have hr : 4 * (2 * (v⁻¹ - 1) / (v⁻¹ + 1)) = 8 * (1 - v) / (1 + v) := by
      have hv1ne : 1 + v ≠ 0 := by positivity
      field_simp [hv0.ne', hv1ne]; ring
    linarith
  have hX_ub : X ≤ 2 * (1 - v ^ 2) / v := by
    have h := InformationTheory.log_le_sq_sub_div_two hvinv
    have hr : 4 * (((v⁻¹) ^ 2 - 1) / (2 * v⁻¹)) = 2 * (1 - v ^ 2) / v := by
      field_simp [hv0.ne']; ring
    linarith
  obtain ⟨hq_lb0, hq_ub0⟩ := pade_q_bounds_Ioc hu0 hu12
  have hq_lb : 8 / 16 * u ^ 2 ≤ q := by dsimp only [q]; linarith
  have hq_ub : q ≤ 11 / 16 * u ^ 2 := by
    have h1u : 0 < 1 - u := by linarith
    have h3u : 0 < 3 - u := by linarith
    have hden : 0 < 2 * (1 - u) * (3 - u) := by positivity
    have h13 : 0 ≤ 1 - 3 * u := by
      have : u ≤ 1 / 3 := hu1.trans (by norm_num)
      linarith
    have h92 : 0 ≤ 9 - 2 * u := by linarith
    have hq_poly : 0 ≤ (1 - 3 * u) * (9 - 2 * u) + u + 5 * u ^ 2 := by positivity
    have h1 : u ^ 2 * (3 - 2 * u) / (2 * (1 - u) * (3 - u)) ≤ 11 / 16 * u ^ 2 := by
      rw [show (11 / 16 : ℝ) * u ^ 2 = 11 * u ^ 2 / 16 by ring, div_le_div_iff₀ hden (by norm_num)]
      nlinarith [sq_nonneg u]
    dsimp only [q]; exact hq_ub0.trans h1
  set Ad := v * (1 + v); set A_pos := 8 * v * (1 - v); set A_neg := 2 * (1 - v ^ 2) * (1 + v)
  set B_pos := 8 * v ^ 8; set B_neg := 11 * v ^ 8
  have hAp : 0 ≤ A_pos := mul_nonneg (mul_nonneg (by norm_num) hv0.le) (sub_nonneg.mpr hv1.le)
  have hAd : 0 ≤ Ad := by dsimp only [Ad]; positivity
  have hBp : 0 ≤ B_pos := by dsimp only [B_pos]; positivity
  have hApA : A_pos ≤ Ad * X := by
    have h := mul_le_mul_of_nonneg_left hX_lb hAd
    have h1v : 1 + v ≠ 0 := by positivity
    have hid : Ad * (8 * (1 - v) / (1 + v)) = A_pos := by
      dsimp only [Ad, A_pos]; field_simp [h1v]
    linarith
  have hAAn : Ad * X ≤ A_neg := by
    have h := mul_le_mul_of_nonneg_left hX_ub hAd
    have hid : Ad * (2 * (1 - v ^ 2) / v) = A_neg := by
      dsimp only [Ad, A_neg]; field_simp [hv0.ne']
    linarith
  have hv8 : v ^ 8 = u ^ 2 := by rw [← hv4]; ring
  have hBpB : B_pos ≤ 16 * q := by dsimp only [B_pos]; rw [hv8]; linarith
  have hBBn : 16 * q ≤ B_neg := by dsimp only [B_neg]; rw [hv8]; linarith
  have hsigns := signs_of_zipModes (by decide : (0 : ℤ) < 625) (by decide : (0 : ℤ) < 2401)
    hu0.le (by norm_num; linarith) entries1 entries1Modes signs_e1.2 signs_e1.1
  have hle := evalEntriesHom_le_exact (fun p ↦ evalZ p u) hAp hApA hAAn hAd
    hBp hBpB hBBn (by norm_num : (0 : ℝ) ≤ 16) entries1 hsigns
  have hcoll := evalRaw_collapseEntries (fun p ↦ evalZ p u) (fun p q' ↦ evalZ_addZ p q' u)
    X Ad q 16 entries1 (by simpa [List.all_eq_true, decide_eq_true_eq] using deg_entries1)
  have hc1 : collapseEntries entries1 = rawGrpXq := beq_iff_eq.mp collapse_entries1
  rw [hcoll, hc1, ← numDW_eq_evalRaw_Xq u X q, show u + q = Y by dsimp only [q]; ring] at hle
  have hlhs : evalEntriesHom (fun p ↦ evalZ p u) A_pos A_neg Ad B_pos B_neg 16 entries1 =
      v ^ 16 * evalZ r1Poly v := by
    have hev := (evalZ_polyEntriesHom (scaleZ 8 (mulZ [0, 1] [1, -1]))
      (scaleZ 2 (mulZ [1, 0, -1] [1, 1])) (mulZ [0, 1] [1, 1])
      (scaleZ 8 [0, 0, 0, 0, 0, 0, 0, 0, 1]) (scaleZ 11 [0, 0, 0, 0, 0, 0, 0, 0, 1]) [16]
      evalUatV4 (fun p ↦ evalZ p u) v (fun p ↦ by rw [evalZ_evalUatV4, hv4]) entries1).symm
    have heq_arg : evalEntriesHom (fun p ↦ evalZ p u)
        (evalZ (scaleZ 8 (mulZ [0, 1] [1, -1])) v)
        (evalZ (scaleZ 2 (mulZ [1, 0, -1] [1, 1])) v) (evalZ (mulZ [0, 1] [1, 1]) v)
        (evalZ (scaleZ 8 [0, 0, 0, 0, 0, 0, 0, 0, 1]) v)
        (evalZ (scaleZ 11 [0, 0, 0, 0, 0, 0, 0, 0, 1]) v) (evalZ [16] v) entries1 =
        evalEntriesHom (fun p ↦ evalZ p u) A_pos A_neg Ad B_pos B_neg 16 entries1 := by
      congr 1 <;> simp only [A_pos, A_neg, Ad, B_pos, B_neg, evalZ_scaleZ, evalZ_mulZ,
        evalZ_cons, evalZ_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] <;> ring
    rw [← heq_arg, hev, evalZ_eq_pow_mul_drop 16 _ v (beq_iff_eq.mp r1_raw_drop16.1),
      ← evalZ_trimZ _ v, beq_iff_eq.mp r1_raw_drop16.2]
  rw [hlhs] at hle
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (by positivity) (r1Poly_nonneg hv0.le hv57)).trans hle)
    (by positivity : 0 < Ad ^ 4 * 16 ^ 4)

private lemma numDW_nonneg_reg2 {u : ℝ} (hu14 : 1 / 4 ≤ u) (hu12 : u ≤ 1 / 2) :
    0 ≤ numDW u (-Real.log u) (-Real.log (1 - u)) := by
  set X := -Real.log u; set Y := -Real.log (1 - u); set q := Y - u
  have hu0 : 0 < u := by linarith
  set z := 2 * Real.sqrt u - 1
  have hz0 : 0 ≤ z := by
    have h := Real.sqrt_le_sqrt hu14
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    dsimp only [z]; linarith
  have hz37 : z ≤ 3 / 7 := by
    have hsq : Real.sqrt u ≤ 5 / 7 := le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
      (by norm_num) (by rw [Real.sq_sqrt hu0.le]; linarith)
    dsimp only [z]; linarith
  have hz1 : z < 1 := hz37.trans_lt (by norm_num)
  have hu_eq : u = (1 + z) ^ 2 / 4 := by
    have heq : 1 + z = 2 * Real.sqrt u := by dsimp only [z]; ring
    rw [heq, mul_pow, Real.sq_sqrt hu0.le]; ring
  set r := (1 - z) / (1 + z)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hz1.le) (by linarith)
  have hX_eq : X = 2 * Real.log (1 + r) := by
    have h1r : 1 + r = 2 / (1 + z) := by
      dsimp only [r]; field_simp [show 1 + z ≠ 0 by linarith]; ring
    dsimp only [X]
    rw [show u = (2 / (1 + z))⁻¹ ^ 2 by rw [inv_div, div_pow, hu_eq]; norm_num, ← h1r,
      Real.log_pow, Real.log_inv]
    ring
  have hX_lb_pade := InformationTheory.log_one_add_ge_pade hr0
  have hX_ub_pade := InformationTheory.log_one_add_le_pade hr0
  set Xd := (1 + z) * (5 + z) * (13 + 10 * z + z ^ 2)
  set X_pos := 6 * (1 - z) * (3 + z) * (1 + z) * (5 + z)
  set X_neg := (1 - z) * (7 + 5 * z) * (13 + 10 * z + z ^ 2)
  have hXd_pos : 0 < Xd := by positivity
  have hXp : 0 ≤ X_pos := by
    have h1z : 0 ≤ 1 - z := by linarith
    positivity
  have hXpX : X_pos ≤ Xd * X := by
    have h1 : 3 * r * (2 + r) / (6 + 6 * r + r ^ 2) * 2 = X_pos / Xd := by
      have hden1 : 6 + 6 * r + r ^ 2 ≠ 0 := by positivity
      dsimp only [r, X_pos, Xd]; field_simp [show 1 + z ≠ 0 by linarith, hden1, hXd_pos.ne']; ring
    rw [hX_eq, ← div_le_iff₀' hXd_pos]; linarith
  have hXXn : Xd * X ≤ X_neg := by
    have h1 : 2 * (r * (6 + r) / (6 + 4 * r)) = X_neg / Xd := by
      have hden1 : 6 + 4 * r ≠ 0 := by positivity
      dsimp only [r, X_neg, Xd]; field_simp [show 1 + z ≠ 0 by linarith, hden1, hXd_pos.ne']; ring
    rw [hX_eq, ← le_div_iff₀' hXd_pos]; linarith
  obtain ⟨_, hq_ub0⟩ := pade_q_bounds_Ioc hu0 hu12
  have hq_lb : 9 / 16 * u ^ 2 ≤ q := by
    have hlb := InformationTheory.neg_log_one_sub_ge_pade hu0.le (by linarith : u < 1)
    have h64 : 0 < 6 - 4 * u := by linarith
    have hid : u * (6 - u) / (6 - 4 * u) - u = 3 * u ^ 2 / (6 - 4 * u) := by
      rw [div_sub' h64.ne']; congr 1; ring
    have hcmp : 9 / 16 * u ^ 2 ≤ 3 * u ^ 2 / (6 - 4 * u) := by
      rw [show (9 / 16 : ℝ) * u ^ 2 = 9 * u ^ 2 / 16 by ring, div_le_div_iff₀ (by norm_num) h64]
      nlinarith [sq_nonneg u]
    dsimp only [q]; linarith
  have hq_ub : q ≤ 13 / 16 * u ^ 2 := by
    have h1u : 0 < 1 - u := by linarith
    have h3u : 0 < 3 - u := by linarith
    have hden : 0 < 2 * (1 - u) * (3 - u) := by positivity
    have h12 : 0 ≤ 1 - 2 * u := by linarith
    have h15 : 0 ≤ 15 - 6 * u := by linarith
    have hq_poly : 0 ≤ (1 - 2 * u) * (15 - 6 * u) + u ^ 2 := by positivity
    have hcmp : u ^ 2 * (3 - 2 * u) / (2 * (1 - u) * (3 - u)) ≤ 13 / 16 * u ^ 2 := by
      rw [show (13 / 16 : ℝ) * u ^ 2 = 13 * u ^ 2 / 16 by ring, div_le_div_iff₀ hden (by norm_num)]
      nlinarith [sq_nonneg u]
    dsimp only [q]; exact hq_ub0.trans hcmp
  set Q_pos := 9 * (1 + z) ^ 4; set Q_neg := 13 * (1 + z) ^ 4
  have hu2 : (1 + z) ^ 4 = 16 * u ^ 2 := by rw [hu_eq]; ring
  have hQp : 0 ≤ Q_pos := by dsimp only [Q_pos]; positivity
  have hQpQ : Q_pos ≤ 256 * q := by dsimp only [Q_pos]; rw [hu2]; linarith
  have hQQn : 256 * q ≤ Q_neg := by dsimp only [Q_neg]; rw [hu2]; linarith
  have hsigns2 : ∀ e ∈ entries2, (e.2.2.1 = true → 0 ≤ evalZ e.2.2.2 z) ∧
      (e.2.2.1 = false → evalZ e.2.2.2 z ≤ 0) := by
    have h := signs_e2
    simp only [List.all_eq_true] at h
    intro e he; refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
    · have hc := h e he; rw [ht] at hc; simp only [↓reduceIte] at hc
      exact nonneg_of_checkBernZ (by decide) (by decide) hc hz0 (by norm_num; linarith)
    · have hc := h e he; rw [hf] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
      have hnn := nonneg_of_checkBernZ (by decide) (by decide) hc hz0 (by norm_num; linarith)
      rw [evalZ_scaleZ] at hnn; norm_num at hnn; linarith
  have hle := evalEntriesHom_le_exact (fun p ↦ evalZ p z) hXp hXpX hXXn hXd_pos.le
    hQp hQpQ hQQn (by norm_num : (0 : ℝ) ≤ 256) entries2 hsigns2
  have hcoll := evalRaw_collapseEntries (fun p ↦ evalZ p z) (fun p q' ↦ evalZ_addZ p q' z)
    X Xd q 256 entries2 (by simpa [List.all_eq_true, decide_eq_true_eq] using deg_entries2)
  have hc2 : collapseEntries entries2 = scaleRaw2 := beq_iff_eq.mp collapse_entries2
  have hsc := evalRaw_scaleQuad rawGrpXq rawGrpXq_len_ok (z := z) (M := 21 ^ 16) (A := X) (B := q)
  rw [hcoll, hc2] at hle
  change evalEntriesHom (fun p ↦ evalZ p z) X_pos X_neg Xd Q_pos Q_neg 256 entries2 ≤
    Xd ^ 4 * 256 ^ 4 * evalRaw (fun p ↦ evalZ p z) X q (rawGrpXq.map fun e ↦
      (e.1, e.2.1, scaleZ (21 ^ 16 * 4 ^ (10 - e.2.2.length)) (substQuadZ e.2.2))) at hle
  rw [hsc, ← hu_eq, ← numDW_eq_evalRaw_Xq u X q, show u + q = Y by dsimp only [q]; ring] at hle
  have hlhs : evalEntriesHom (fun p ↦ evalZ p z) X_pos X_neg Xd Q_pos Q_neg 256 entries2 =
      evalZ r2Poly z := by
    have hev := (evalZ_polyEntriesHom
      (mulZ [6] (mulZ [1, -1] (mulZ [3, 1] (mulZ [1, 1] [5, 1]))))
      (mulZ [1, -1] (mulZ [7, 5] [13, 10, 1])) (mulZ (mulZ [1, 1] [5, 1]) [13, 10, 1])
      (scaleZ 9 (powZ [1, 2, 1] 2)) (scaleZ 13 (powZ [1, 2, 1] 2)) [256]
      id (fun p ↦ evalZ p z) z (fun _ ↦ rfl) entries2).symm
    have heq_arg : evalEntriesHom (fun p ↦ evalZ p z)
        (evalZ (mulZ [6] (mulZ [1, -1] (mulZ [3, 1] (mulZ [1, 1] [5, 1])))) z)
        (evalZ (mulZ [1, -1] (mulZ [7, 5] [13, 10, 1])) z)
        (evalZ (mulZ (mulZ [1, 1] [5, 1]) [13, 10, 1]) z)
        (evalZ (scaleZ 9 (powZ [1, 2, 1] 2)) z)
        (evalZ (scaleZ 13 (powZ [1, 2, 1] 2)) z) (evalZ [256] z) entries2 =
        evalEntriesHom (fun p ↦ evalZ p z) X_pos X_neg Xd Q_pos Q_neg 256 entries2 := by
      congr 1 <;> simp only [X_pos, X_neg, Xd, Q_pos, Q_neg, evalZ_scaleZ, evalZ_mulZ, evalZ_powZ,
        evalZ_cons, evalZ_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one] <;> ring
    rw [← heq_arg, hev, ← evalZ_trimZ _ z, beq_iff_eq.mp r2_raw_match]
  rw [hlhs] at hle
  have h1_pos : 0 < Xd ^ 4 * 256 ^ 4 := by positivity
  have h2_pos : 0 < ((21 ^ 16 : ℤ) : ℝ) * 4 ^ 9 := by norm_num
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right ((r2Poly_nonneg hz0 hz37).trans hle) h1_pos) h2_pos

private lemma numDW_nonneg_reg3 {u : ℝ} (hu12 : 1 / 2 ≤ u) (hu34 : u ≤ 3 / 4) :
    0 ≤ numDW u (-Real.log u) (-Real.log (1 - u)) := by
  set t := 1 - u; set X := -Real.log u; set Y := -Real.log t; set p := X - t
  have ht14 : 1 / 4 ≤ t := by dsimp only [t]; linarith
  have ht12 : t ≤ 1 / 2 := by dsimp only [t]; linarith
  have ht0 : 0 < t := by linarith
  set z := 2 * Real.sqrt t - 1
  have hz0 : 0 ≤ z := by
    have h := Real.sqrt_le_sqrt ht14
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    dsimp only [z]; linarith
  have hz37 : z ≤ 3 / 7 := by
    have hsq : Real.sqrt t ≤ 5 / 7 := le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
      (by norm_num) (by rw [Real.sq_sqrt ht0.le]; linarith)
    dsimp only [z]; linarith
  have hz1 : z < 1 := hz37.trans_lt (by norm_num)
  have ht_eq : t = (1 + z) ^ 2 / 4 := by
    have heq : 1 + z = 2 * Real.sqrt t := by dsimp only [z]; ring
    rw [heq, mul_pow, Real.sq_sqrt ht0.le]; ring
  set w := 2 / (1 + z)
  have hw0 : 0 < w := by positivity
  have hw1 : 1 ≤ w := by dsimp only [w]; rw [le_div_iff₀ (by linarith)]; linarith
  have hY_eq : Y = 2 * Real.log w := by
    have ht_inv : t = w⁻¹ ^ 2 := by dsimp only [w]; rw [inv_div, div_pow, ht_eq]; norm_num
    dsimp only [Y]; rw [ht_inv, Real.log_pow, Real.log_inv]; ring
  set Yd := 2 * (3 + z) * (1 + z)
  set Y_pos := 8 * (1 - z) * (1 + z); set Y_neg := (1 - z) * (3 + z) ^ 2
  have hYd_pos : 0 < Yd := by positivity
  have hYp : 0 ≤ Y_pos := by
    have h1z : 0 ≤ 1 - z := by linarith
    positivity
  have hYpY : Y_pos ≤ Yd * Y := by
    have h := InformationTheory.log_ge_two_mul_sub_div_add hw1
    have hw1_ne : w + 1 ≠ 0 := by positivity
    have hid : 2 * (2 * (w - 1) / (w + 1)) = Y_pos / Yd := by
      dsimp only [w, Y_pos, Yd]
      field_simp [show 1 + z ≠ 0 by linarith, hYd_pos.ne', hw1_ne]; ring
    rw [hY_eq, ← div_le_iff₀' hYd_pos]; linarith
  have hYYn : Yd * Y ≤ Y_neg := by
    have h := InformationTheory.log_le_sq_sub_div_two hw1
    have hid : 2 * ((w ^ 2 - 1) / (2 * w)) = Y_neg / Yd := by
      dsimp only [w, Y_neg, Yd]
      field_simp [show 1 + z ≠ 0 by linarith, hYd_pos.ne', hw0.ne']; ring
    rw [hY_eq, ← le_div_iff₀' hYd_pos]; linarith
  obtain ⟨_, hp_ub0⟩ := pade_q_bounds_Ioc ht0 ht12
  have hp_lb : 9 / 16 * t ^ 2 ≤ p := by
    have hlb := InformationTheory.neg_log_one_sub_ge_pade ht0.le (by linarith : t < 1)
    have h64 : 0 < 6 - 4 * t := by linarith
    have hid : t * (6 - t) / (6 - 4 * t) - t = 3 * t ^ 2 / (6 - 4 * t) := by
      rw [div_sub' h64.ne']; congr 1; ring
    have hcmp : 9 / 16 * t ^ 2 ≤ 3 * t ^ 2 / (6 - 4 * t) := by
      rw [show (9 / 16 : ℝ) * t ^ 2 = 9 * t ^ 2 / 16 by ring, div_le_div_iff₀ (by norm_num) h64]
      nlinarith [sq_nonneg t]
    have h1t : 1 - t = u := by dsimp only [t]; ring
    dsimp only [p, X]; rw [← h1t]; linarith
  have hp_ub : p ≤ 13 / 16 * t ^ 2 := by
    have h1t' : 0 < 1 - t := by linarith
    have h3t' : 0 < 3 - t := by linarith
    have hden : 0 < 2 * (1 - t) * (3 - t) := by positivity
    have h12 : 0 ≤ 1 - 2 * t := by linarith
    have h15 : 0 ≤ 15 - 6 * t := by linarith
    have hp_poly : 0 ≤ (1 - 2 * t) * (15 - 6 * t) + t ^ 2 := by positivity
    have hcmp : t ^ 2 * (3 - 2 * t) / (2 * (1 - t) * (3 - t)) ≤ 13 / 16 * t ^ 2 := by
      rw [show (13 / 16 : ℝ) * t ^ 2 = 13 * t ^ 2 / 16 by ring, div_le_div_iff₀ hden (by norm_num)]
      nlinarith [sq_nonneg t]
    have h1t : 1 - t = u := by dsimp only [t]; ring
    dsimp only [p, X]; rw [← h1t]; exact hp_ub0.trans hcmp
  set P_pos := 9 * (1 + z) ^ 4; set P_neg := 13 * (1 + z) ^ 4
  have ht2 : (1 + z) ^ 4 = 16 * t ^ 2 := by rw [ht_eq]; ring
  have hPp : 0 ≤ P_pos := by dsimp only [P_pos]; positivity
  have hPpP : P_pos ≤ 256 * p := by dsimp only [P_pos]; rw [ht2]; linarith
  have hPPn : 256 * p ≤ P_neg := by dsimp only [P_neg]; rw [ht2]; linarith
  have hsigns3 := signs_of_zipModes (by decide : (0 : ℤ) < 3) (by decide : (0 : ℤ) < 7)
    hz0 (by norm_num; linarith) entries3 entries3Modes signs_e3.2 signs_e3.1
  have hle := evalEntriesHom_le_exact (fun p' ↦ evalZ p' z) hYp hYpY hYYn hYd_pos.le
    hPp hPpP hPPn (by norm_num : (0 : ℝ) ≤ 256) entries3 hsigns3
  have hcoll := evalRaw_collapseEntries (fun p' ↦ evalZ p' z) (fun p1 p2 ↦ evalZ_addZ p1 p2 z)
    Y Yd p 256 entries3 (by simpa [List.all_eq_true, decide_eq_true_eq] using deg_entries3)
  have hc3 : collapseEntries entries3 = scaleRaw3 := beq_iff_eq.mp collapse_entries3
  have hsc := evalRaw_scaleQuad rawGrpYp rawGrpYp_len_ok (z := z) (M := 1) (A := Y) (B := p)
  have hsc3_def : scaleRaw3 = rawGrpYp.map fun e ↦
      (e.1, e.2.1, scaleZ (4 ^ (10 - e.2.2.length)) (substQuadZ e.2.2)) := rfl
  have hmap_1 : (fun e : ℕ × ℕ × PolyZ ↦
        (e.1, e.2.1, scaleZ (4 ^ (10 - e.2.2.length)) (substQuadZ e.2.2))) =
      fun e ↦ (e.1, e.2.1, scaleZ (1 * 4 ^ (10 - e.2.2.length)) (substQuadZ e.2.2)) :=
    funext fun e ↦ by simp only [one_mul]
  rw [hcoll, hc3, hsc3_def, hmap_1] at hle
  rw [hsc, ← ht_eq, ← numDW_eq_evalRaw_Yp t Y p, show 1 - t = u by dsimp only [t]; ring,
    show t + p = X by dsimp only [p]; ring] at hle
  have hlhs : evalEntriesHom (fun p' ↦ evalZ p' z) Y_pos Y_neg Yd P_pos P_neg 256 entries3 =
      evalZ r3Poly z := by
    have hev := (evalZ_polyEntriesHom (scaleZ 8 (mulZ [1, -1] [1, 1]))
      (mulZ [1, -1] (powZ [3, 1] 2)) (scaleZ 2 (mulZ [3, 1] [1, 1]))
      (scaleZ 9 (powZ [1, 2, 1] 2)) (scaleZ 13 (powZ [1, 2, 1] 2)) [256]
      id (fun p' ↦ evalZ p' z) z (fun _ ↦ rfl) entries3).symm
    have heq_arg : evalEntriesHom (fun p' ↦ evalZ p' z)
        (evalZ (scaleZ 8 (mulZ [1, -1] [1, 1])) z)
        (evalZ (mulZ [1, -1] (powZ [3, 1] 2)) z) (evalZ (scaleZ 2 (mulZ [3, 1] [1, 1])) z)
        (evalZ (scaleZ 9 (powZ [1, 2, 1] 2)) z)
        (evalZ (scaleZ 13 (powZ [1, 2, 1] 2)) z) (evalZ [256] z) entries3 =
        evalEntriesHom (fun p' ↦ evalZ p' z) Y_pos Y_neg Yd P_pos P_neg 256 entries3 := by
      congr 1 <;> simp only [Y_pos, Y_neg, Yd, P_pos, P_neg, evalZ_scaleZ, evalZ_mulZ, evalZ_powZ,
        evalZ_cons, evalZ_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one] <;> ring
    rw [← heq_arg, hev, ← evalZ_trimZ _ z, beq_iff_eq.mp r3_raw_match]
  rw [hlhs] at hle
  have h1_pos : 0 < Yd ^ 4 * 256 ^ 4 := by positivity
  have h2_pos : 0 < ((1 : ℤ) : ℝ) * 4 ^ 9 := by norm_num
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right ((r3Poly_nonneg hz0 hz37).trans hle) h1_pos) h2_pos

private lemma numDW_nonneg_reg4 {u : ℝ} (hu34 : 3 / 4 ≤ u) (hu1 : u < 1) :
    0 ≤ numDW u (-Real.log u) (-Real.log (1 - u)) := by
  set t := 1 - u; set X := -Real.log u; set Y := -Real.log t; set p := X - t
  have ht0 : 0 < t := sub_pos.mpr hu1
  have ht14 : t ≤ 1 / 4 := by dsimp only [t]; linarith
  have ht57 : t ≤ (5 / 7) ^ 4 := ht14.trans (by norm_num)
  set v := Real.sqrt (Real.sqrt t)
  have hv0 : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht0)
  have hv2 : v ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have hv4 : v ^ 4 = t := by calc v ^ 4 = (v ^ 2) ^ 2 := by ring
    _ = t := by rw [hv2, Real.sq_sqrt ht0.le]
  have hv57 : v ≤ 5 / 7 :=
    le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) (by rw [hv4]; exact ht57)
  have hv1 : v < 1 := hv57.trans_lt (by norm_num)
  have hvinv : 1 ≤ v⁻¹ := (one_le_inv₀ hv0).mpr hv1.le
  have hY_eq : Y = 4 * Real.log v⁻¹ := by
    rw [show Y = -Real.log (v ^ 4) by dsimp only [Y]; rw [hv4], Real.log_pow, Real.log_inv]; ring
  have hY_lb : 8 * (1 - v) / (1 + v) ≤ Y := by
    have h := InformationTheory.log_ge_two_mul_sub_div_add hvinv
    have hv1ne : 1 + v ≠ 0 := by positivity
    have hr : 4 * (2 * (v⁻¹ - 1) / (v⁻¹ + 1)) = 8 * (1 - v) / (1 + v) := by
      field_simp [hv0.ne', hv1ne]; ring
    linarith
  have hY_ub : Y ≤ 2 * (1 - v ^ 2) / v := by
    have h := InformationTheory.log_le_sq_sub_div_two hvinv
    have hr : 4 * (((v⁻¹) ^ 2 - 1) / (2 * v⁻¹)) = 2 * (1 - v ^ 2) / v := by
      field_simp [hv0.ne']; ring
    linarith
  obtain ⟨hp_lb0, hp_ub0⟩ := pade_q_bounds_Ioc ht0 (by linarith : t ≤ 1 / 2)
  have h1t : 1 - t = u := by dsimp only [t]; ring
  have hp_lb : 8 / 16 * t ^ 2 ≤ p := by dsimp only [p, X]; rw [← h1t]; linarith
  have hp_ub : p ≤ 11 / 16 * t ^ 2 := by
    have h1t' : 0 < 1 - t := by linarith
    have h3t' : 0 < 3 - t := by linarith
    have hden : 0 < 2 * (1 - t) * (3 - t) := by positivity
    have h13 : 0 ≤ 1 - 3 * t := by linarith
    have h92 : 0 ≤ 9 - 2 * t := by linarith
    have hp_poly : 0 ≤ (1 - 3 * t) * (9 - 2 * t) + t + 5 * t ^ 2 := by positivity
    have h1 : t ^ 2 * (3 - 2 * t) / (2 * (1 - t) * (3 - t)) ≤ 11 / 16 * t ^ 2 := by
      rw [show (11 / 16 : ℝ) * t ^ 2 = 11 * t ^ 2 / 16 by ring, div_le_div_iff₀ hden (by norm_num)]
      nlinarith [sq_nonneg t]
    dsimp only [p, X]; rw [← h1t]; exact hp_ub0.trans h1
  set Ad := v * (1 + v); set A_pos := 8 * v * (1 - v); set A_neg := 2 * (1 - v ^ 2) * (1 + v)
  set B_pos := 8 * v ^ 8; set B_neg := 11 * v ^ 8
  have hAp : 0 ≤ A_pos := mul_nonneg (mul_nonneg (by norm_num) hv0.le) (sub_nonneg.mpr hv1.le)
  have hAd : 0 ≤ Ad := by dsimp only [Ad]; positivity
  have hBp : 0 ≤ B_pos := by dsimp only [B_pos]; positivity
  have hApA : A_pos ≤ Ad * Y := by
    have h := mul_le_mul_of_nonneg_left hY_lb hAd
    have hv1ne : 1 + v ≠ 0 := by positivity
    have hid : Ad * (8 * (1 - v) / (1 + v)) = A_pos := by
      dsimp only [Ad, A_pos]; field_simp [hv1ne]
    linarith
  have hAAn : Ad * Y ≤ A_neg := by
    have h := mul_le_mul_of_nonneg_left hY_ub hAd
    have hid : Ad * (2 * (1 - v ^ 2) / v) = A_neg := by
      dsimp only [Ad, A_neg]; field_simp [hv0.ne']
    linarith
  have hv8 : v ^ 8 = t ^ 2 := by rw [← hv4]; ring
  have hBpB : B_pos ≤ 16 * p := by dsimp only [B_pos]; rw [hv8]; linarith
  have hBBn : 16 * p ≤ B_neg := by dsimp only [B_neg]; rw [hv8]; linarith
  have hsigns4 : ∀ e ∈ entries4, (e.2.2.1 = true → 0 ≤ evalZ e.2.2.2 t) ∧
      (e.2.2.1 = false → evalZ e.2.2.2 t ≤ 0) := by
    have h := signs_e4
    simp only [List.all_eq_true] at h
    intro e he; refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
    · have hc := h e he; rw [ht] at hc; simp only [↓reduceIte] at hc
      exact evalZ_nonneg_of_all_nonneg e.2.2.2 hc ht0.le
    · have hc := h e he; rw [hf] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
      exact evalZ_nonpos_of_all_nonpos e.2.2.2 hc ht0.le
  have hle := evalEntriesHom_le_exact (fun p' ↦ evalZ p' t) hAp hApA hAAn hAd
    hBp hBpB hBBn (by norm_num : (0 : ℝ) ≤ 16) entries4 hsigns4
  have hcoll := evalRaw_collapseEntries (fun p' ↦ evalZ p' t) (fun p1 p2 ↦ evalZ_addZ p1 p2 t)
    Y Ad p 16 entries4 (by simpa [List.all_eq_true, decide_eq_true_eq] using deg_entries4)
  have hc4 : collapseEntries entries4 = rawGrpYp := beq_iff_eq.mp collapse_entries4
  rw [hcoll, hc4, ← numDW_eq_evalRaw_Yp t Y p, h1t, show t + p = X by dsimp only [p]; ring] at hle
  have hlhs : evalEntriesHom (fun p' ↦ evalZ p' t) A_pos A_neg Ad B_pos B_neg 16 entries4 =
      v ^ 24 * evalZ r4Poly v := by
    have hev := (evalZ_polyEntriesHom (scaleZ 8 (mulZ [0, 1] [1, -1]))
      (scaleZ 2 (mulZ [1, 0, -1] [1, 1])) (mulZ [0, 1] [1, 1])
      (scaleZ 8 [0, 0, 0, 0, 0, 0, 0, 0, 1]) (scaleZ 11 [0, 0, 0, 0, 0, 0, 0, 0, 1]) [16]
      evalUatV4 (fun p' ↦ evalZ p' t) v (fun p' ↦ by rw [evalZ_evalUatV4, hv4]) entries4).symm
    have heq_arg : evalEntriesHom (fun p' ↦ evalZ p' t)
        (evalZ (scaleZ 8 (mulZ [0, 1] [1, -1])) v)
        (evalZ (scaleZ 2 (mulZ [1, 0, -1] [1, 1])) v) (evalZ (mulZ [0, 1] [1, 1]) v)
        (evalZ (scaleZ 8 [0, 0, 0, 0, 0, 0, 0, 0, 1]) v)
        (evalZ (scaleZ 11 [0, 0, 0, 0, 0, 0, 0, 0, 1]) v) (evalZ [16] v) entries4 =
        evalEntriesHom (fun p' ↦ evalZ p' t) A_pos A_neg Ad B_pos B_neg 16 entries4 := by
      congr 1 <;> simp only [A_pos, A_neg, Ad, B_pos, B_neg, evalZ_scaleZ, evalZ_mulZ,
        evalZ_cons, evalZ_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] <;> ring
    rw [← heq_arg, hev, evalZ_eq_pow_mul_drop 24 _ v (beq_iff_eq.mp r4_raw_drop24.1),
      ← evalZ_trimZ _ v, beq_iff_eq.mp r4_raw_drop24.2]
  rw [hlhs] at hle
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (by positivity) (r4Poly_nonneg hv0.le hv57)).trans hle)
    (by positivity : 0 < Ad ^ 4 * 16 ^ 4)

private lemma numDW_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ numDW u (-Real.log u) (-Real.log (1 - u)) := by
  by_cases h1 : u ≤ (5 / 7) ^ 4
  · exact numDW_nonneg_reg1 hu0 h1
  · by_cases h2 : u ≤ 1 / 2
    · exact numDW_nonneg_reg2 (by norm_num at h1 ⊢; linarith) h2
    · by_cases h3 : u ≤ 3 / 4
      · exact numDW_nonneg_reg3 (le_of_not_ge h2) h3
      · exact numDW_nonneg_reg4 (le_of_not_ge h3) hu1

private noncomputable def Wfun (u : ℝ) : ℝ :=
  let X := -Real.log u; let Y := -Real.log (1 - u); let H := u * X + (1 - u) * Y
  let a := (1 - u) * Y * (1 + Y) + X * (u - (1 - u) * Y)
  ((1 - u) * H ^ 2 - u * X ^ 2 * a) / (u * X ^ 4 * a)

private lemma Wfun_monoOn : MonotoneOn Wfun (Ioo 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
  · have hcX : ContinuousOn (fun x : ℝ ↦ -Real.log x) (Ioo 0 1) :=
      ContinuousOn.neg (Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne')
    have hc1x : ContinuousOn (fun x : ℝ ↦ 1 - x) (Ioo 0 1) :=
      continuousOn_const.sub continuousOn_id
    have hcY : ContinuousOn (fun x : ℝ ↦ -Real.log (1 - x)) (Ioo 0 1) :=
      ContinuousOn.neg (Real.continuousOn_log.comp hc1x fun _ hx ↦ (sub_pos.mpr hx.2).ne')
    have hcH : ContinuousOn (fun x ↦ x * (-Real.log x) + (1 - x) * (-Real.log (1 - x)))
        (Ioo 0 1) := (continuousOn_id.mul hcX).add (hc1x.mul hcY)
    have hca : ContinuousOn (fun x ↦ (1 - x) * (-Real.log (1 - x)) * (1 + -Real.log (1 - x)) +
        (-Real.log x) * (x - (1 - x) * (-Real.log (1 - x)))) (Ioo 0 1) :=
      ((hc1x.mul hcY).mul (continuousOn_const.add hcY)).add
        (hcX.mul (continuousOn_id.sub (hc1x.mul hcY)))
    refine ContinuousOn.div ?_ ?_ fun u hu ↦ ?_
    · exact (hc1x.mul (hcH.pow 2)).sub ((continuousOn_id.mul (hcX.pow 2)).mul hca)
    · exact (continuousOn_id.mul (hcX.pow 4)).mul hca
    · have hX : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
      exact mul_ne_zero (mul_ne_zero hu.1.ne' (pow_ne_zero 4 hX)) (aFun_pos hu.1 hu.2).ne'
  · intro u hu; rw [interior_Ioo] at hu
    have hu0 := hu.1; have hu1 := hu.2; have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hdX : HasDerivAt (fun x ↦ -Real.log x) (-u⁻¹) u := (Real.hasDerivAt_log hu0.ne').neg
    have hdY : HasDerivAt (fun x ↦ -Real.log (1 - x)) ((1 - u)⁻¹) u :=
      (((hasDerivAt_id' u).const_sub 1).log h1u.ne').neg.congr_deriv (by ring)
    have hdH := ((hasDerivAt_id' u).fun_mul hdX).fun_add
      (((hasDerivAt_id' u).const_sub 1).fun_mul hdY)
    have hda := ((((hasDerivAt_id' u).const_sub 1).fun_mul hdY).fun_mul (hdY.const_add 1)).fun_add
      (hdX.fun_mul ((hasDerivAt_id' u).fun_sub (((hasDerivAt_id' u).const_sub 1).fun_mul hdY)))
    have hnum := (((hasDerivAt_id' u).const_sub 1).fun_mul (hdH.fun_pow 2)).fun_sub
      (((hasDerivAt_id' u).fun_mul (hdX.fun_pow 2)).fun_mul hda)
    have hden := ((hasDerivAt_id' u).fun_mul (hdX.fun_pow 4)).fun_mul hda
    have hX_ne : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu0 hu1)).ne'
    have hden_ne := mul_ne_zero (mul_ne_zero hu0.ne' (pow_ne_zero 4 hX_ne)) (aFun_pos hu0 hu1).ne'
    exact (hnum.fun_div hden hden_ne).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ioo] at hu
    have hu0 := hu.1; have hu1 := hu.2; have h1u : 0 < 1 - u := sub_pos.mpr hu1
    set X := -Real.log u; set Y := -Real.log (1 - u); set H := u * X + (1 - u) * Y
    set a := (1 - u) * Y * (1 + Y) + X * (u - (1 - u) * Y)
    have hX_pos : 0 < X := neg_pos.mpr (Real.log_neg hu0 hu1)
    have ha_pos : 0 < a := aFun_pos hu0 hu1
    have hdX : HasDerivAt (fun x ↦ -Real.log x) (-u⁻¹) u := (Real.hasDerivAt_log hu0.ne').neg
    have hdY : HasDerivAt (fun x ↦ -Real.log (1 - x)) ((1 - u)⁻¹) u :=
      (((hasDerivAt_id' u).const_sub 1).log h1u.ne').neg.congr_deriv (by ring)
    set dH := u * (1 - u) * (X - Y)
    have hdH : HasDerivAt (fun x ↦ x * (-Real.log x) + (1 - x) * (-Real.log (1 - x)))
        (dH / (u * (1 - u))) u :=
      (((hasDerivAt_id' u).fun_mul hdX).fun_add
        (((hasDerivAt_id' u).const_sub 1).fun_mul hdY)).congr_deriv
        (by dsimp only [dH, X, Y]; field_simp [hu0.ne', h1u.ne']; ring)
    set da := Y - u * Y - u * Y ^ 2 + u * X * Y + u ^ 2 * Y ^ 2 - u ^ 2 * X * Y
    have hda : HasDerivAt (fun x ↦ (1 - x) * (-Real.log (1 - x)) * (1 + -Real.log (1 - x)) +
        (-Real.log x) * (x - (1 - x) * (-Real.log (1 - x)))) (da / (u * (1 - u))) u :=
      (((((hasDerivAt_id' u).const_sub 1).fun_mul hdY).fun_mul (hdY.const_add 1)).fun_add
        (hdX.fun_mul ((hasDerivAt_id' u).fun_sub
          (((hasDerivAt_id' u).const_sub 1).fun_mul hdY)))).congr_deriv
        (by dsimp only [da, X, Y]; field_simp [hu0.ne', h1u.ne']; ring)
    set numW := (1 - u) * H ^ 2 - u * X ^ 2 * a; set denW := u * X ^ 4 * a
    set dnumW := -u * (1 - u) * H ^ 2 + 2 * (1 - u) * H * dH -
      u * (1 - u) * X ^ 2 * a + 2 * u * (1 - u) * X * a - u * X ^ 2 * da
    set ddenW := u * (1 - u) * X ^ 4 * a - 4 * u * (1 - u) * X ^ 3 * a + u * X ^ 4 * da
    have hnum : HasDerivAt (fun x ↦
        (1 - x) * (x * (-Real.log x) + (1 - x) * (-Real.log (1 - x))) ^ 2 -
        x * (-Real.log x) ^ 2 * ((1 - x) * (-Real.log (1 - x)) * (1 + -Real.log (1 - x)) +
        (-Real.log x) * (x - (1 - x) * (-Real.log (1 - x))))) (dnumW / (u * (1 - u))) u :=
      ((((hasDerivAt_id' u).const_sub 1).fun_mul (hdH.fun_pow 2)).fun_sub
        (((hasDerivAt_id' u).fun_mul (hdX.fun_pow 2)).fun_mul hda)).congr_deriv
        (by dsimp only [dnumW, H, a, dH, da, X, Y]; field_simp [hu0.ne', h1u.ne']; ring)
    have hden : HasDerivAt (fun x ↦ x * (-Real.log x) ^ 4 *
        ((1 - x) * (-Real.log (1 - x)) * (1 + -Real.log (1 - x)) +
        (-Real.log x) * (x - (1 - x) * (-Real.log (1 - x))))) (ddenW / (u * (1 - u))) u :=
      (((hasDerivAt_id' u).fun_mul (hdX.fun_pow 4)).fun_mul hda).congr_deriv
        (by dsimp only [ddenW, a, da, X, Y]; field_simp [hu0.ne', h1u.ne']; ring)
    have hden_ne : u * (-Real.log u) ^ 4 * ((1 - u) * (-Real.log (1 - u)) *
        (1 + -Real.log (1 - u)) + (-Real.log u) * (u - (1 - u) * (-Real.log (1 - u)))) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hu0.ne' (pow_ne_zero 4 hX_pos.ne')) ha_pos.ne'
    have hW : HasDerivAt Wfun ((dnumW / (u * (1 - u)) * denW -
        numW * (ddenW / (u * (1 - u)))) / denW ^ 2) u := hnum.fun_div hden hden_ne
    have hdenW_ne : denW ≠ 0 := by
      dsimp only [denW]
      exact mul_ne_zero (mul_ne_zero hu0.ne' (pow_ne_zero 4 hX_pos.ne')) ha_pos.ne'
    rw [hW.deriv, show (dnumW / (u * (1 - u)) * denW - numW * (ddenW / (u * (1 - u)))) / denW ^ 2 =
        (dnumW * denW - numW * ddenW) / (u * (1 - u) * denW ^ 2) by
          field_simp [hu0.ne', h1u.ne', hdenW_ne],
      deriv_alg_id u X Y]
    exact div_nonneg (mul_nonneg (by positivity) (numDW_nonneg hu0 hu1)) (by positivity)

private lemma Wfun_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < Wfun u := by
  have hsmall : ∀ {v : ℝ}, 0 < v → v ≤ 1 / 100 → 0 < Wfun v := fun {v} hv0 hv1 ↦ by
    have hv_lt1 : v < 1 := by linarith
    have hX : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv0 hv_lt1)
    have ha := aFun_pos hv0 hv_lt1
    exact div_pos (numW_pos_of_le_cent hv0 hv1) (by positivity)
  by_cases hc : u ≤ 1 / 100
  · exact hsmall hu0 hc
  · exact (hsmall (by norm_num) le_rfl).trans_le
      (Wfun_monoOn ⟨by norm_num, by norm_num⟩ ⟨hu0, hu1⟩ (by linarith))

private noncomputable def Lfun (z : ℝ) : ℝ := Real.log (Real.binEntropy (Real.exp (-z)))
private noncomputable def Lp (z : ℝ) : ℝ :=
  let u := Real.exp (-z); let Y := -Real.log (1 - u); (-u) * (z - Y) / Real.binEntropy u
private noncomputable def Lpp (z : ℝ) : ℝ :=
  let u := Real.exp (-z); let Y := -Real.log (1 - u)
  let a := (1 - u) * Y * (1 + Y) + z * (u - (1 - u) * Y)
  ; (-u) * a / ((1 - u) * (Real.binEntropy u) ^ 2)

private lemma hasDerivAt_Lfun {z : ℝ} (hz : 0 < z) : HasDerivAt Lfun (Lp z) z := by
  set u := Real.exp (-z)
  have hu0 : 0 < u := Real.exp_pos (-z); have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : HasDerivAt (fun t ↦ Real.binEntropy (Real.exp (-t)))
      (-u * (z - -Real.log (1 - u))) z := by
    have hc := HasDerivAt.comp z (Real.hasDerivAt_binEntropy hu0.ne' hu1.ne) (hasDerivAt_neg z).exp
    refine hc.congr_deriv ?_; rw [Real.log_exp]; ring
  exact h1.log (Real.binEntropy_pos hu0 hu1).ne'

private lemma hasDerivAt_Lp {z : ℝ} (hz : 0 < z) : HasDerivAt Lp (Lpp z) z := by
  set u := Real.exp (-z); set Y := -Real.log (1 - u)
  have hu0 : 0 < u := Real.exp_pos (-z); have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hH_pos : 0 < Real.binEntropy u := Real.binEntropy_pos hu0 hu1
  have hdu : HasDerivAt (fun t ↦ Real.exp (-t)) (-u) z :=
    (hasDerivAt_neg z).exp.congr_deriv (by ring)
  have hdY : HasDerivAt (fun t ↦ -Real.log (1 - Real.exp (-t))) (-u / (1 - u)) z :=
    ((hdu.const_sub 1).log h1u.ne').neg.congr_deriv (by ring)
  have hdN : HasDerivAt (fun t ↦ -Real.exp (-t) * (t - -Real.log (1 - Real.exp (-t))))
      (u * (z - Y - 1 / (1 - u))) z := by
    refine ((hdu.neg).fun_mul ((hasDerivAt_id' z).fun_sub hdY)).congr_deriv ?_
    dsimp only [u] at h1u; simp only [Pi.neg_apply]; dsimp only [u, Y]
    field_simp [h1u.ne']; ring
  have hdH : HasDerivAt (fun t ↦ Real.binEntropy (Real.exp (-t))) (-u * (z - Y)) z :=
    (HasDerivAt.comp z (Real.hasDerivAt_binEntropy hu0.ne' hu1.ne) hdu).congr_deriv
      (by rw [Real.log_exp]; dsimp only [Y]; ring)
  refine (hdN.fun_div hdH hH_pos.ne').congr_deriv ?_
  have hH_eq : Real.binEntropy u = u * z + (1 - u) * Y := by
    rw [binEntropy_eq_log_terms, Real.log_exp]; ring
  dsimp only [Lpp]; change _ = (-u) * ((1 - u) * Y * (1 + Y) + z * (u - (1 - u) * Y)) /
    ((1 - u) * (Real.binEntropy u) ^ 2)
  rw [hH_eq]; field_simp [h1u.ne', show u * z + (1 - u) * Y ≠ 0 by rw [← hH_eq]; exact hH_pos.ne']
  ring

private lemma Lpp_neg {z : ℝ} (hz : 0 < z) : Lpp z < 0 := by
  set u := Real.exp (-z)
  have hu0 : 0 < u := Real.exp_pos (-z); have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1u : 0 < 1 - u := sub_pos.mpr hu1; have hH := Real.binEntropy_pos hu0 hu1
  have ha := aFun_pos hu0 hu1; rw [Real.log_exp] at ha
  dsimp only [Lpp]; rw [div_neg_iff]; exact Or.inr ⟨by nlinarith, by positivity⟩

private lemma neg_Lpp_eq_Wfun_alg {u z H a : ℝ} (hu : u ≠ 0) (h1u : 1 - u ≠ 0)
    (hz : z ≠ 0) (hH : H ≠ 0) (ha : a ≠ 0) :
    -((-u) * a / ((1 - u) * H ^ 2)) =
      1 / (z ^ 2 + z ^ 4 * (((1 - u) * H ^ 2 - u * z ^ 2 * a) / (u * z ^ 4 * a))) := by
  have hden : z ^ 2 + z ^ 4 * (((1 - u) * H ^ 2 - u * z ^ 2 * a) / (u * z ^ 4 * a)) =
      (1 - u) * H ^ 2 / (u * a) := by
    field_simp [hu, h1u, hz, hH, ha]; ring
  rw [hden, one_div_div]
  field_simp [h1u, hH]

private lemma neg_Lpp_eq_Wfun {z : ℝ} (hz : 0 < z) :
    -Lpp z = 1 / (z ^ 2 + z ^ 4 * Wfun (Real.exp (-z))) := by
  have hu0 : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hu1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1u : 0 < 1 - Real.exp (-z) := sub_pos.mpr hu1
  have hH := Real.binEntropy_pos hu0 hu1
  have hlog : -Real.log (Real.exp (-z)) = z := by rw [Real.log_exp]; ring
  have ha := aFun_pos hu0 hu1; rw [hlog] at ha
  have hH_eq : Real.binEntropy (Real.exp (-z)) =
      Real.exp (-z) * z + (1 - Real.exp (-z)) * (-Real.log (1 - Real.exp (-z))) := by
    rw [binEntropy_eq_log_terms, hlog]
  dsimp only [Lpp, Wfun]
  rw [hlog, ← hH_eq]
  exact neg_Lpp_eq_Wfun_alg hu0.ne' h1u.ne' hz.ne' hH.ne' ha.ne'

private lemma three_mul_div_le_arctan {u : ℝ} (hu : 0 ≤ u) :
    3 * u / (3 + u ^ 2) ≤ Real.arctan u := by
  rw [← sub_nonneg]
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.arctan x - 3 * x / (3 + x ^ 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact Real.continuous_arctan.continuousOn.sub
        (ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          (continuousOn_const.add (continuousOn_pow 2)) fun x hx ↦
            by have := mem_Ici.mp hx; positivity)
    · intro x _; have hden : 3 + x ^ 2 ≠ 0 := by positivity
      exact ((Real.hasDerivAt_arctan x).fun_sub
        (((hasDerivAt_id' x).const_mul 3).fun_div ((hasDerivAt_pow 2 x).const_add 3) hden)
        ).differentiableAt.differentiableWithinAt
    · intro x _; have hden : 3 + x ^ 2 ≠ 0 := by positivity
      have hd : HasDerivAt (fun t ↦ Real.arctan t - 3 * t / (3 + t ^ 2))
          (4 * x ^ 4 / ((1 + x ^ 2) * (3 + x ^ 2) ^ 2)) x :=
        ((Real.hasDerivAt_arctan x).fun_sub
          (((hasDerivAt_id' x).const_mul 3).fun_div
            ((hasDerivAt_pow 2 x).const_add 3) hden)).congr_deriv
          (by norm_num; field_simp [show 1 + x ^ 2 ≠ 0 by positivity, hden]; ring)
      rw [hd.deriv]; positivity
  simpa [Real.arctan_zero] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu

private lemma arctan_sub_arctan_eq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.arctan A - Real.arctan B = Real.arctan ((A - B) / (1 + A * B)) := by
  let f : ℝ → ℝ := fun x ↦ Real.arctan x - Real.arctan B - Real.arctan ((x - B) / (1 + x * B))
  have hf_cont : ContinuousOn f (Ici 0) :=
    (Real.continuous_arctan.continuousOn.sub continuousOn_const).sub
      (Real.continuous_arctan.comp_continuousOn
        (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun x hx ↦ ne_of_gt (by have := mem_Ici.mp hx; positivity)))
  have hf_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f 0 x := fun x hx ↦ by
    have hden : 1 + x * B ≠ 0 := by have := mem_Ici.mp hx; positivity
    have hq := ((hasDerivAt_id' x).sub_const B).fun_div
      (((hasDerivAt_id' x).mul_const B).const_add 1) hden
    refine (((Real.hasDerivAt_arctan x).sub_const _).fun_sub
      (HasDerivAt.comp x (Real.hasDerivAt_arctan _) hq)).congr_deriv ?_
    field_simp [hden, show 1 + x ^ 2 ≠ 0 by positivity, show 1 + B ^ 2 ≠ 0 by positivity]; ring
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
    (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf_deriv x (interior_subset hx)).deriv])
  have hanti : AntitoneOn f (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0) hf_cont
    (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf_deriv x (interior_subset hx)).deriv])
  have hfB : f B = 0 := by simp [f, Real.arctan_zero]
  rcases le_total A B with hAB | hBA
  · linarith [hmono hA hB hAB, hanti hA hB hAB]
  · linarith [hmono hB hA hBA, hanti hB hA hBA]

private lemma inv_sub_arctan_nonneg {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    0 ≤ 1 / S - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan S) := by
  let g : ℝ → ℝ := fun x ↦ 1 / S - 1 / x - (Real.arctan x - Real.arctan S)
  have hg_mono : MonotoneOn g (Ici S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici S) ?_ ?_ ?_
    · exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id
        fun x hx ↦ (hS.trans_le (mem_Ici.mp hx)).ne')).sub
        (Real.continuous_arctan.continuousOn.sub continuousOn_const)
    · intro x hx
      have hx0 : x ≠ 0 := (hS.trans_le (mem_Ici.mp (interior_subset hx))).ne'
      have hdinv := (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx0
      exact (((hasDerivAt_const x (1 / S)).fun_sub hdinv).fun_sub
        ((Real.hasDerivAt_arctan x).sub_const _)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_pos : 0 < x := hS.trans_le (mem_Ici.mp (interior_subset hx))
      have hdinv := (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx_pos.ne'
      have hd := ((hasDerivAt_const x (1 / S)).fun_sub hdinv).fun_sub
        ((Real.hasDerivAt_arctan x).sub_const (Real.arctan S))
      rw [hd.deriv, show 0 - (0 * x - 1 * 1) / x ^ 2 - 1 / (1 + x ^ 2) =
        1 / (x ^ 2 * (1 + x ^ 2)) by field_simp [hx_pos.ne']; ring]
      positivity
  have hle := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith : S ≤ S + T)
  dsimp only [g] at hle; linarith

private lemma arctan_sub_bound {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (1 / S - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan S)) *
      (1 / T - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan T)) ≤
      1 / ((S + T) ^ 2 * (1 + (S + T) ^ 2)) := by
  have hone : ∀ {A B : ℝ}, 0 < A → 0 < B →
      1 / A - 1 / (A + B) - (Real.arctan (A + B) - Real.arctan A) ≤
        (B / (A * (A + B))) * ((3 + 3 * A ^ 2 + 3 * A * B + B ^ 2) /
          (3 * (1 + A * (A + B)) ^ 2 + B ^ 2)) := fun {A B} hA hB ↦ by
    have h1 := three_mul_div_le_arctan (show 0 ≤ B / (1 + A * (A + B)) by positivity)
    have h_atan : Real.arctan (A + B) - Real.arctan A =
        Real.arctan (B / (1 + A * (A + B))) := by
      rw [arctan_sub_arctan_eq (by linarith) hA.le]; congr 1; ring
    rw [← h_atan] at h1
    have hden : 0 < 3 * (1 + A * (A + B)) ^ 2 + B ^ 2 := by positivity
    have hsub : 1 / A - 1 / (A + B) - 3 * (B / (1 + A * (A + B))) /
        (3 + (B / (1 + A * (A + B))) ^ 2) =
        (B / (A * (A + B))) * ((3 + 3 * A ^ 2 + 3 * A * B + B ^ 2) /
          (3 * (1 + A * (A + B)) ^ 2 + B ^ 2)) := by
      have h1A : 1 + A * (A + B) ≠ 0 := by positivity
      have h3u : 3 + (B / (1 + A * (A + B))) ^ 2 ≠ 0 := by positivity
      field_simp [hA.ne', show A + B ≠ 0 by linarith, h1A, h3u, hden.ne']; ring
    linarith
  set N1 := 3 + 3 * S ^ 2 + 3 * S * T + T ^ 2
  set D1 := 3 * (1 + S * (S + T)) ^ 2 + T ^ 2
  set N2 := 3 + 3 * T ^ 2 + 3 * S * T + S ^ 2
  set D2 := 3 * (1 + T * (S + T)) ^ 2 + S ^ 2
  have h1 := hone hS hT
  have h2 : 1 / T - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan T) ≤
      (S / (T * (S + T))) * (N2 / D2) := by
    have h2' := hone hT hS
    rw [add_comm T S] at h2'
    dsimp only [N2, D2]
    convert h2' using 4; ring
  have h02 := inv_sub_arctan_nonneg hT hS
  rw [add_comm T S] at h02
  have hmul := mul_le_mul h1 h2 h02 (by positivity)
  have hpoly : 0 ≤ D1 * D2 - (1 + (S + T) ^ 2) * N1 * N2 := by
    have hid : D1 * D2 - (1 + (S + T) ^ 2) * N1 * N2 =
      6 * S * T ^ 3 + 6 * S * T ^ 5 + 12 * S ^ 2 * T ^ 2 + 29 * S ^ 2 * T ^ 4 + 9 * S ^ 2 * T ^ 6
        + 6 * S ^ 3 * T + 46 * S ^ 3 * T ^ 3 + 36 * S ^ 3 * T ^ 5 + 29 * S ^ 4 * T ^ 2
        + 54 * S ^ 4 * T ^ 4 + 6 * S ^ 5 * T + 36 * S ^ 5 * T ^ 3 + 9 * S ^ 6 * T ^ 2 := by
      dsimp only [D1, D2, N1, N2]; ring
    rw [hid]; positivity
  have hfrac : (N1 / D1) * (N2 / D2) ≤ 1 / (1 + (S + T) ^ 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hprod : (T / (S * (S + T)) * (N1 / D1)) * (S / (T * (S + T)) * (N2 / D2)) ≤
      1 / ((S + T) ^ 2 * (1 + (S + T) ^ 2)) := by
    calc (T / (S * (S + T)) * (N1 / D1)) * (S / (T * (S + T)) * (N2 / D2))
        = (1 / (S + T) ^ 2) * ((N1 / D1) * (N2 / D2)) := by
          field_simp [hS.ne', hT.ne', show S + T ≠ 0 by linarith]
      _ ≤ (1 / (S + T) ^ 2) * (1 / (1 + (S + T) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 1 / ((S + T) ^ 2 * (1 + (S + T) ^ 2)) := by rw [div_mul_div_comm, one_mul]
  exact hmul.trans hprod

private lemma Lp_anti : AntitoneOn Lp (Ioi 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun z hz ↦ (hasDerivAt_Lp hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ by
      rw [interior_Ioi] at hz
      exact (hasDerivAt_Lp hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      rw [interior_Ioi] at hz
      rw [(hasDerivAt_Lp hz).deriv]
      exact (Lpp_neg hz).le)

private lemma K_mixed_deriv_num_nonpos {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    (Lp (z + w) - Lp z) * (Lp (z + w) - Lp w) + Lpp (z + w) ≤ 0 := by
  set A := z + w
  have hA : 0 < A := by linarith
  have huA0 : 0 < Real.exp (-A) := Real.exp_pos (-A)
  have huA1 : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set c := Wfun (Real.exp (-A))
  have hc : 0 < c := Wfun_pos huA0 huA1
  let Fc : ℝ → ℝ := fun t ↦ -Lp t + 1 / t + Real.sqrt c * Real.arctan (Real.sqrt c * t)
  have hFc_anti : AntitoneOn Fc (Ioc 0 A) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 A) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
      · exact ContinuousOn.neg fun t ht ↦ (hasDerivAt_Lp ht.1).continuousAt.continuousWithinAt
      · exact continuousOn_const.div continuousOn_id fun t ht ↦ ht.1.ne'
      · exact continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn
          (continuousOn_const.mul continuousOn_id))
    · intro t ht; rw [interior_Ioc] at ht
      have hdin : HasDerivAt (fun x ↦ 1 / x) (-(1 / t ^ 2)) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) ht.1.ne').congr_deriv (by ring)
      have harctan : HasDerivAt (fun x ↦ Real.sqrt c * Real.arctan (Real.sqrt c * x))
          (Real.sqrt c * (1 / (1 + (Real.sqrt c * t) ^ 2) * Real.sqrt c)) t := by
        simpa using (HasDerivAt.comp t (Real.hasDerivAt_arctan _)
          ((hasDerivAt_id' t).const_mul (Real.sqrt c))).const_mul (Real.sqrt c)
      have hd : HasDerivAt Fc
          (-Lpp t + -(1 / t ^ 2) +
            Real.sqrt c * (1 / (1 + (Real.sqrt c * t) ^ 2) * Real.sqrt c)) t :=
        (((hasDerivAt_Lp ht.1).fun_neg).fun_add hdin).fun_add harctan
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht
      have hdin : HasDerivAt (fun x ↦ 1 / x) (-(1 / t ^ 2)) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) ht.1.ne').congr_deriv (by ring)
      have harctan : HasDerivAt (fun x ↦ Real.sqrt c * Real.arctan (Real.sqrt c * x))
          (Real.sqrt c * (1 / (1 + (Real.sqrt c * t) ^ 2) * Real.sqrt c)) t := by
        simpa using (HasDerivAt.comp t (Real.hasDerivAt_arctan _)
          ((hasDerivAt_id' t).const_mul (Real.sqrt c))).const_mul (Real.sqrt c)
      have hd : HasDerivAt Fc
          (-Lpp t + -(1 / t ^ 2) +
            Real.sqrt c * (1 / (1 + (Real.sqrt c * t) ^ 2) * Real.sqrt c)) t :=
        (((hasDerivAt_Lp ht.1).fun_neg).fun_add hdin).fun_add harctan
      rw [hd.deriv]
      have hsc : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
      have h_id : -(1 / t ^ 2) + Real.sqrt c * (1 / (1 + (Real.sqrt c * t) ^ 2) * Real.sqrt c) =
          -(1 / (t ^ 2 + c * t ^ 4)) := by
        rw [mul_pow, hsc]; field_simp [ht.1.ne', show 1 + c * t ^ 2 ≠ 0 by positivity]
        rw [hsc]; ring
      rw [show -(Lpp t) + -(1 / t ^ 2) + Real.sqrt c *
          (1 / (1 + (Real.sqrt c * t) ^ 2) * Real.sqrt c) =
          -Lpp t + (-(1 / t ^ 2) + Real.sqrt c *
            (1 / (1 + (Real.sqrt c * t) ^ 2) * Real.sqrt c)) by ring,
        h_id, neg_Lpp_eq_Wfun ht.1]
      have hW_le : c ≤ Wfun (Real.exp (-t)) := Wfun_monoOn ⟨huA0, huA1⟩
        ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (by linarith [ht.1])⟩
        (Real.exp_le_exp.mpr (by linarith [ht.2]))
      have ht0 : 0 < t := ht.1
      have ht2 : 0 < t ^ 2 + c * t ^ 4 := by positivity
      have hdiv : 1 / (t ^ 2 + t ^ 4 * Wfun (Real.exp (-t))) ≤ 1 / (t ^ 2 + c * t ^ 4) :=
        one_div_le_one_div_of_le ht2 (by nlinarith [pow_pos ht0 4])
      linarith
  have hone_gap : ∀ {x : ℝ}, 0 < x → x ≤ A →
      0 ≤ Lp x - Lp A ∧ Lp x - Lp A ≤ (1 / x - 1 / A) -
        Real.sqrt c * (Real.arctan (Real.sqrt c * A) - Real.arctan (Real.sqrt c * x)) := by
    intro x hx hxA
    refine ⟨sub_nonneg.mpr (Lp_anti hx hA hxA), ?_⟩
    have hle := hFc_anti ⟨hx, hxA⟩ ⟨hA, le_rfl⟩ hxA
    dsimp only [Fc] at hle; linarith
  obtain ⟨hxz_nn, hxz_le⟩ := hone_gap hz (by linarith)
  obtain ⟨hxw_nn, hxw_le⟩ := hone_gap hw (by linarith)
  set S := Real.sqrt c * z; set T := Real.sqrt c * w
  have hS : 0 < S := mul_pos (Real.sqrt_pos.mpr hc) hz
  have hT : 0 < T := mul_pos (Real.sqrt_pos.mpr hc) hw
  have hST : S + T = Real.sqrt c * A := by dsimp only [S, T, A]; ring
  have hrew : ∀ {x y : ℝ}, 0 < x → y = Real.sqrt c * x →
      (1 / x - 1 / A) - Real.sqrt c * (Real.arctan (Real.sqrt c * A) - Real.arctan y) =
      Real.sqrt c * (1 / y - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan y)) := by
    intro x y hx rfl; rw [hST]; field_simp [hx.ne', hA.ne', (Real.sqrt_pos.mpr hc).ne']
  rw [hrew hz rfl] at hxz_le
  rw [hrew hw rfl] at hxw_le
  have hxz0 : 0 ≤ Real.sqrt c * (1 / S - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan S)) :=
    mul_nonneg (Real.sqrt_nonneg c) (inv_sub_arctan_nonneg hS hT)
  have hmul := mul_le_mul hxz_le hxw_le hxw_nn hxz0
  have hbound := arctan_sub_bound hS hT
  have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  have hfinal : (Lp A - Lp z) * (Lp A - Lp w) ≤ -Lpp A := by
    calc (Lp A - Lp z) * (Lp A - Lp w) = (Lp z - Lp A) * (Lp w - Lp A) := by ring
      _ ≤ (Real.sqrt c * (1 / S - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan S))) *
            (Real.sqrt c * (1 / T - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan T))) := hmul
      _ = (Real.sqrt c * Real.sqrt c) *
            ((1 / S - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan S)) *
              (1 / T - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan T))) := by ring
      _ = c * ((1 / S - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan S)) *
            (1 / T - 1 / (S + T) - (Real.arctan (S + T) - Real.arctan T))) := by
          rw [hsc]
      _ ≤ c * (1 / ((S + T) ^ 2 * (1 + (S + T) ^ 2))) := mul_le_mul_of_nonneg_left hbound hc.le
      _ = 1 / (A ^ 2 + A ^ 4 * c) := by
          rw [hST, mul_pow, Real.sq_sqrt hc.le]
          field_simp [hc.ne', hA.ne', show 1 + c * A ^ 2 ≠ 0 by positivity]
      _ = -Lpp A := (neg_Lpp_eq_Wfun hA).symm
  linarith

private noncomputable def Kfun (a b : ℝ) : ℝ := Real.exp (Lfun (a + b) - Lfun a - Lfun b)

private lemma K_submod_pos {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hwz : w ≤ z) :
    Kfun z z + Kfun w w ≤ 2 * Kfun z w := by
  have hK_deriv : ∀ a > 0, ∀ b > 0,
      HasDerivAt (fun t ↦ Kfun t b) (Kfun a b * (Lp (a + b) - Lp a)) a := fun a ha b hb ↦ by
    have hd1 := ((hasDerivAt_Lfun (add_pos ha hb)).comp a ((hasDerivAt_id' a).add_const b))
    have hd := (hd1.fun_sub (hasDerivAt_Lfun ha)).sub_const (Lfun b)
    exact (hd.exp).congr_deriv (by simp only [Function.comp_apply, Kfun]; ring)
  have hK_deriv2 : ∀ t > 0, ∀ s > 0,
      HasDerivAt (fun b ↦ Kfun t b * (Lp (t + b) - Lp t))
        (Kfun t s * ((Lp (t + s) - Lp s) * (Lp (t + s) - Lp t) + Lpp (t + s))) s := by
    intro t ht s hs
    have hdK : HasDerivAt (fun b ↦ Kfun t b) (Kfun t s * (Lp (t + s) - Lp s)) s := by
      have hc1 := (hasDerivAt_Lfun (add_pos ht hs)).comp s ((hasDerivAt_id' s).const_add t)
      have hc := (hc1.sub_const (Lfun t)).fun_sub (hasDerivAt_Lfun hs)
      exact (hc.exp).congr_deriv (by simp only [Function.comp_apply, Kfun]; ring)
    have hdLp : HasDerivAt (fun b ↦ Lp (t + b) - Lp t) (Lpp (t + s)) s := by
      have hc := (hasDerivAt_Lp (add_pos ht hs)).comp s ((hasDerivAt_id' s).const_add t)
      exact (hc.sub_const _).congr_deriv (by ring)
    exact (hdK.fun_mul hdLp).congr_deriv (by ring)
  have hG_anti : AntitoneOn (fun t ↦ Kfun t z - Kfun t w) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact ContinuousOn.sub
        (fun t ht ↦ (hK_deriv t ht z hz).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hK_deriv t ht w hw).continuousAt.continuousWithinAt)
    · intro t ht; rw [interior_Ioi] at ht
      have hderiv := (hK_deriv t ht z hz).fun_sub (hK_deriv t ht w hw)
      exact hderiv.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioi] at ht
      rw [((hK_deriv t ht z hz).fun_sub (hK_deriv t ht w hw)).deriv]
      have hpart : AntitoneOn (fun b ↦ Kfun t b * (Lp (t + b) - Lp t)) (Ioi 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
        · exact fun b hb ↦ (hK_deriv2 t ht b hb).continuousAt.continuousWithinAt
        · intro b hb; rw [interior_Ioi] at hb
          exact (hK_deriv2 t ht b hb).differentiableAt.differentiableWithinAt
        · intro b hb; rw [interior_Ioi] at hb
          rw [(hK_deriv2 t ht b hb).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (by rw [mul_comm (Lp (t + b) - Lp b)]; exact K_mixed_deriv_num_nonpos ht hb)
      exact sub_nonpos.mpr (hpart hw hz hwz)
  have hle := hG_anti hw hz hwz
  have hsym : Kfun w z = Kfun z w := by dsimp only [Kfun]; rw [add_comm w z]; ring_nf
  linarith

/-- Lemma S1 of Sawin: for all `x, y ∈ [0, 1]`,
`(Real.binEntropy x * sawinRatio y + Real.binEntropy y * sawinRatio x) / 2 ≤
  Real.binEntropy (x * y)`. -/
theorem sawinRatio_submod {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Real.binEntropy x * sawinRatio y + Real.binEntropy y * sawinRatio x) / 2 ≤
      Real.binEntropy (x * y) := by
  have hsaw0 : sawinRatio (0 : ℝ) = 0 := by
    have h0 : sawinRatio (0 : ℝ) = if (0 : ℝ) ≤ 0 then 0 else if (1 : ℝ) ≤ 0 then 2 else
        Real.binEntropy ((0 : ℝ) ^ 2) / Real.binEntropy 0 := rfl
    rw [h0]; simp only [le_rfl, ↓reduceIte]
  have hsaw1 : sawinRatio (1 : ℝ) = 2 := by
    have h1 : sawinRatio (1 : ℝ) = if (1 : ℝ) ≤ 0 then 0 else if (1 : ℝ) ≤ 1 then 2 else
        Real.binEntropy ((1 : ℝ) ^ 2) / Real.binEntropy 1 := rfl
    rw [h1]; simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_rfl, ↓reduceIte]
  obtain rfl | hx0' := hx0.eq_or_lt
  · simp [hsaw0]
  obtain rfl | hy0' := hy0.eq_or_lt
  · simp [hsaw0]
  obtain rfl | hx1' := hx1.eq_or_lt
  · simp [hsaw1]
  obtain rfl | hy1' := hy1.eq_or_lt
  · simp [hsaw1]
  have hmain : ∀ {a b : ℝ}, 0 < a → a < 1 → 0 < b → b < 1 → a ≤ b →
      (Real.binEntropy a * sawinRatio b + Real.binEntropy b * sawinRatio a) / 2 ≤
        Real.binEntropy (a * b) := fun {a b} ha0 ha1 hb0 hb1 hab ↦ by
    set z := -Real.log a; set w := -Real.log b
    have hz : 0 < z := neg_pos.mpr (Real.log_neg ha0 ha1)
    have hw : 0 < w := neg_pos.mpr (Real.log_neg hb0 hb1)
    have hwz : w ≤ z := neg_le_neg (Real.log_le_log ha0 hab)
    have hK := K_submod_pos hz hw hwz
    have hexp_a : Real.exp (-z) = a := by dsimp only [z]; rw [neg_neg, Real.exp_log ha0]
    have hexp_b : Real.exp (-w) = b := by dsimp only [w]; rw [neg_neg, Real.exp_log hb0]
    have hexp_ab : Real.exp (-(z + w)) = a * b := by
      rw [neg_add, Real.exp_add, hexp_a, hexp_b]
    have hHa : 0 < Real.binEntropy a := Real.binEntropy_pos ha0 ha1
    have hHb : 0 < Real.binEntropy b := Real.binEntropy_pos hb0 hb1
    have hHab : 0 < Real.binEntropy (a * b) :=
      Real.binEntropy_pos (mul_pos ha0 hb0) (by nlinarith)
    have hHa2 : 0 < Real.binEntropy (a ^ 2) :=
      Real.binEntropy_pos (sq_pos_of_pos ha0) (by nlinarith)
    have hHb2 : 0 < Real.binEntropy (b ^ 2) :=
      Real.binEntropy_pos (sq_pos_of_pos hb0) (by nlinarith)
    have hK_val : ∀ {u v : ℝ}, 0 < u → 0 < v →
        Real.binEntropy (Real.exp (-u)) > 0 → Real.binEntropy (Real.exp (-v)) > 0 →
        Real.binEntropy (Real.exp (-(u + v))) > 0 →
        Kfun u v = Real.binEntropy (Real.exp (-(u + v))) /
          (Real.binEntropy (Real.exp (-u)) * Real.binEntropy (Real.exp (-v))) :=
      fun {u v} _ _ hHu hHv hHuv ↦ by
        dsimp only [Kfun, Lfun]
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log hHuv, Real.exp_log hHu, Real.exp_log hHv,
          div_div]
    have hKzz : Kfun z z = sawinRatio a / Real.binEntropy a := by
      have he2 : Real.exp (-(z + z)) = a ^ 2 := by
        rw [show -(z + z) = -z + -z by ring, Real.exp_add, hexp_a]; ring
      rw [hK_val hz hz (by rwa [hexp_a]) (by rwa [hexp_a]) (by rwa [he2]), hexp_a, he2,
        sawinRatio_of_pos_of_lt_one ha0 ha1]; ring
    have hKww : Kfun w w = sawinRatio b / Real.binEntropy b := by
      have he2 : Real.exp (-(w + w)) = b ^ 2 := by
        rw [show -(w + w) = -w + -w by ring, Real.exp_add, hexp_b]; ring
      rw [hK_val hw hw (by rwa [hexp_b]) (by rwa [hexp_b]) (by rwa [he2]), hexp_b, he2,
        sawinRatio_of_pos_of_lt_one hb0 hb1]; ring
    have hKzw : Kfun z w = Real.binEntropy (a * b) / (Real.binEntropy a * Real.binEntropy b) := by
      rw [hK_val hz hw (by rwa [hexp_a]) (by rwa [hexp_b]) (by rwa [hexp_ab]), hexp_a, hexp_b,
        hexp_ab]
    rw [hKzz, hKww, hKzw] at hK
    have hmul := mul_le_mul_of_nonneg_right hK
      (show 0 ≤ Real.binEntropy a * Real.binEntropy b / 2 by positivity)
    have heq_l : (sawinRatio a / Real.binEntropy a + sawinRatio b / Real.binEntropy b) *
        (Real.binEntropy a * Real.binEntropy b / 2) =
        (Real.binEntropy a * sawinRatio b + Real.binEntropy b * sawinRatio a) / 2 := by
      field_simp [hHa.ne', hHb.ne']; ring
    have heq_r : 2 * (Real.binEntropy (a * b) / (Real.binEntropy a * Real.binEntropy b)) *
        (Real.binEntropy a * Real.binEntropy b / 2) = Real.binEntropy (a * b) := by
      field_simp [hHa.ne', hHb.ne']
    rwa [heq_l, heq_r] at hmul
  rcases le_total x y with hxy | hyx
  · exact hmain hx0' hx1' hy0' hy1' hxy
  · simpa [add_comm, mul_comm x y] using hmain hy0' hy1' hx0' hx1' hyx

end SubmodProof

end Papers.arxiv_2411_03451
