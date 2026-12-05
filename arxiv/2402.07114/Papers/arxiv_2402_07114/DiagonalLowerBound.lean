module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.DiagonalQuadratic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dimension Lower Bound for Adam on Diagonal Quadratics (`δ_k = 0`)

Formalization of `lb-diag` (`main-adam.tex` L269–275) and Appendix E (`lb-diag-pf`,
`main-adam.tex` L1177–1215) of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S.
Dhillon, *Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

## Main declarations

- `lb_diag_deterministic`: deterministic `δ_k = 0` bound `|z₀^(i)| - k α ≤ |z_k^(i)|`.
- `lb_diag_counterexample`: `O(log d)` counterexample to unguarded `Ω(d)` at `α = 2 B` with
  probability `≥ 15 / 16`.
- `lb_diag_repaired`: sharp repaired `Ω(d)` lower bound under `0 ≤ α ≤ B / (2 d)` or
  `0 ≤ α ≤ C min_j |z₀^(j)|`.

## Source correspondence

- `lb-diag`, `lb-diag-pf` (`main-adam.tex` L269–275, 1177–1215): `lb_diag_deterministic`,
  `lb_diag_counterexample`, `lb_diag_repaired`.

-/

public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset MeasureTheory ProbabilityTheory

/-! ### Dimension lower bound, unguarded counterexample, and sharp repair (`lb-diag`) -/

section DiagonalLowerBound

/-- **Deterministic per-coordinate lower bound (`eq:160-dec24`, `main-adam.tex` L1179–1194)**:
when `δ_k = 0`, `0 ≤ α`, `0 ≤ β₂`, and `0 < λ_i`, `|z₀^(i)| - k α ≤ |z_k^(i)|`. -/
theorem lb_diag_deterministic {d : ℕ} {lam : Fin d → ℝ} {i : Fin d} (hlam : 0 < lam i)
    {xStar x0 : EuclideanSpace ℝ (Fin d)} {alpha beta2 phi : ℝ}
    (hα : 0 ≤ alpha) (hβ2 : 0 ≤ beta2) {delta : ℕ → ℝ} (hδ : ∀ k, delta k = 0) (k : ℕ) :
    |x0 i - xStar i| - (k : ℝ) * alpha ≤
      |adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 k i - xStar i| := by
  induction k with
  | zero => simp [adamNoMomIter_zero]
  | succ k ih =>
    set z := adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 k i - xStar i
    set v := adamPaperV (quadGrad (diagonal lam) xStar) alpha 0 beta2 phi delta x0 k i
    have hv_ge : (lam i * z) ^ 2 ≤ v := by
      dsimp only [v]; rw [adamPaperV_eq_sum]
      have hk_le := Finset.single_le_sum (f := fun l ↦ beta2 ^ (k - l) * (quadGrad (diagonal lam)
        xStar (adamPaperIter (quadGrad (diagonal lam) xStar) alpha 0 beta2 phi delta x0 l).params
        i) ^ 2) (fun l _ ↦ mul_nonneg (pow_nonneg hβ2 _) (sq_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      simpa only [Nat.sub_self, pow_zero, one_mul, quadGrad_diagonal_apply] using hk_le
    have hstep_norm : |alpha * (lam i * z) / Real.sqrt v| ≤ alpha := by
      by_cases hz : z = 0
      · simp [hz, hα]
      · have hnum_pos : 0 < lam i * |z| := mul_pos hlam (abs_pos.mpr hz)
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_pos hlam,
          abs_of_nonneg (Real.sqrt_nonneg v)]
        exact (div_le_div_of_nonneg_left (mul_nonneg hα hnum_pos.le) hnum_pos (by
          simpa only [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hlam] using
            Real.sqrt_le_sqrt hv_ge)).trans_eq (mul_div_cancel_right₀ alpha hnum_pos.ne')
    have hsucc : adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta x0 (k + 1) i -
        xStar i = z - alpha * (lam i * z) / Real.sqrt v := by
      rw [adamNoMomIter_succ, quadGrad_diagonal_apply, hδ k]; dsimp only [z, v]
      simp only [zero_pow two_ne_zero, mul_zero, add_zero]; ring
    have hrev := abs_sub_abs_le_abs_sub z (alpha * (lam i * z) / Real.sqrt v)
    rw [← hsucc] at hrev; push_cast; linarith only [ih, hstep_norm, hrev]

private lemma lb_diag_counterexample_coord {B beta2 : ℝ} (hB : 0 < B) {K : ℕ} (hK : 1 ≤ K)
    (hβ2 : beta2 = 1 - 1 / (10 * (K : ℝ))) {z0 : ℝ} (hz0_pos : 0 < |z0|) (hz0_le : |z0| ≤ 2 * B)
    (z v : ℕ → ℝ) (hz0 : z 0 = z0)
    (hv_sum : ∀ k, v k = ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) * (z l) ^ 2)
    (hv_rec : ∀ k, v (k + 1) = beta2 * v k + (z (k + 1)) ^ 2)
    (hz_succ : ∀ k, z (k + 1) = z k - 2 * B * z k / Real.sqrt (v k)) :
    (z K) ^ 2 ≤ 4 * B ^ 2 * (9 / 25 : ℝ) ^ (K - 1) := by
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have h10_le : 1 / (10 * (K : ℝ)) ≤ 1 / 10 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hK_ge1])
  have hβ2_ge : (9 / 10 : ℝ) ≤ beta2 := by rw [hβ2]; linarith only [h10_le]
  have ⟨hβ2_lt, hβ2_pos⟩ : beta2 < 1 ∧ 0 < beta2 :=
    ⟨by rw [hβ2]; linarith only [show 0 < 1 / (10 * (K : ℝ)) by positivity], by linarith⟩
  have hv_ge_z_sq : ∀ k, (z k) ^ 2 ≤ v k := fun k ↦ by
    rw [hv_sum k]
    have hk_le := Finset.single_le_sum (f := fun l ↦ beta2 ^ (k - l) * (z l) ^ 2)
      (fun l _ ↦ mul_nonneg (pow_nonneg hβ2_pos.le _) (sq_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
    simpa only [Nat.sub_self, pow_zero, one_mul] using hk_le
  have hv0 : v 0 = z0 ^ 2 := by simp [hv_sum 0, hz0]
  have hz1_abs : |z 1| = 2 * B - |z0| := by
    have hz1 : z 1 = (1 - 2 * B / |z0|) * z0 := by
      rw [hz_succ 0, hv0, Real.sqrt_sq_eq_abs, hz0]; field_simp [hz0_pos.ne']
    rw [hz1, abs_mul, abs_of_nonpos (sub_nonpos.mpr ((one_le_div hz0_pos).mpr hz0_le)), neg_sub]
    field_simp [hz0_pos.ne']
  have hv1_bounds : (9 / 5 : ℝ) * B ^ 2 ≤ v 1 ∧ v 1 ≤ 4 * B ^ 2 := by
    have hv1 : v 1 = beta2 * |z0| ^ 2 + (2 * B - |z0|) ^ 2 := by
      rw [hv_rec 0, hv0, sq_abs z0, show z (0 + 1) = z 1 from rfl, ← sq_abs (z 1), hz1_abs]
    refine ⟨?_, ?_⟩
    · have hid : (1 + beta2) * v 1 = ((1 + beta2) * |z0| - 2 * B) ^ 2 + 4 * beta2 * B ^ 2 := by
        rw [hv1]; ring
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith only [hβ2_ge] : (9 / 5 : ℝ) * (1 + beta2) ≤ 4 * beta2) (sq_nonneg B)
      nlinarith only [hmul, hid, sq_nonneg ((1 + beta2) * |z0| - 2 * B), hβ2_pos]
    · linarith only [hv1, mul_le_mul_of_nonneg_right hβ2_lt.le (sq_nonneg |z0|),
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg z0)) (sub_nonneg.mpr hz0_le),
        show 1 * |z0| ^ 2 + (2 * B - |z0|) ^ 2 = 4 * B ^ 2 - 2 * |z0| * (2 * B - |z0|) by ring]
  have hv_pow_ge : ∀ k, 1 ≤ k → beta2 ^ (k - 1) * v 1 ≤ v k := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain rfl | hk1 : k = 0 ∨ 1 ≤ k := by omega
      · simp
      · rw [Nat.succ_sub_one, show beta2 ^ k * v 1 = beta2 * (beta2 ^ (k - 1) * v 1) by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1], hv_rec k]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih hk1) hβ2_pos.le) (sq_nonneg _)
  have hv_lo : ∀ k, 1 ≤ k → k ≤ K → (81 / 50 : ℝ) * B ^ 2 ≤ v k := fun k hk1 hkK ↦ by
    have hpow : (9 / 10 : ℝ) ≤ beta2 ^ (k - 1) := by
      have hfrac : ((k - 1 : ℕ) : ℝ) * (1 / (10 * (K : ℝ))) ≤ 1 / 10 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le k 1).trans hkK :
          ((k - 1 : ℕ) : ℝ) ≤ K) (by positivity)).trans_eq
          (by field_simp [(zero_lt_one.trans_le hK_ge1).ne'])
      rw [hβ2, show 1 - 1 / (10 * (K : ℝ)) = 1 + -(1 / (10 * (K : ℝ))) by ring]
      linarith only [one_add_mul_le_pow
        (by linarith only [h10_le] : (-2 : ℝ) ≤ -(1 / (10 * (K : ℝ)))) (k - 1), hfrac]
    exact (show (81 / 50 : ℝ) * B ^ 2 = (9 / 10 : ℝ) * ((9 / 5 : ℝ) * B ^ 2) by ring).trans_le
      ((mul_le_mul hpow hv1_bounds.1 (by positivity) (by positivity)).trans (hv_pow_ge k hk1))
  have hmain : ∀ k, 1 ≤ k → k ≤ K → v k ≤ 4 * B ^ 2 ∧ |z k| ≤ (3 / 5 : ℝ) ^ (k - 1) * (2 * B) :=
    fun k hk1 hkK ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain rfl | hk' : k = 0 ∨ 1 ≤ k := by omega
      · simpa only [Nat.sub_self, pow_zero, one_mul] using
          ⟨hv1_bounds.2, (by rw [hz1_abs]; linarith only [hz0_pos] : |z 1| ≤ 2 * B)⟩
      · obtain ⟨hv_up, hz_up⟩ := ih hk' (hkK.trans' (Nat.le_succ k))
        have hv_dn := hv_lo k hk' (hkK.trans' (Nat.le_succ k))
        have hv_nn : 0 ≤ v k := (hv_ge_z_sq k).trans' (sq_nonneg _)
        have hs_pos := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hv_dn)
        have hs_le : Real.sqrt (v k) ≤ 2 * B :=
          (Real.sqrt_le_sqrt (by linarith only [hv_up])).trans_eq (Real.sqrt_sq (by linarith))
        have hrat_ge : 1 ≤ 2 * B / Real.sqrt (v k) := (one_le_div hs_pos).mpr hs_le
        have hzk1 : |z (k + 1)| = (2 * B / Real.sqrt (v k) - 1) * |z k| := by
          rw [show z (k + 1) = -(2 * B / Real.sqrt (v k) - 1) * z k by rw [hz_succ k]; ring,
            abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hrat_ge)]
        have hdecay : |z (k + 1)| ≤ (3 / 5 : ℝ) ^ k * (2 * B) := by
          have hrat_lt : 2 * B / Real.sqrt (v k) < 8 / 5 := (div_lt_iff₀ hs_pos).mpr
            (by nlinarith only [hv_dn, sq_pos_of_pos hB, Real.sq_sqrt hv_nn, hs_pos])
          have hk_pow : (3 / 5 : ℝ) ^ k = (3 / 5 : ℝ) * (3 / 5 : ℝ) ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hk']
          rw [hzk1, hk_pow, mul_assoc]
          exact mul_le_mul (by linarith) hz_up (abs_nonneg _) (by norm_num)
        have hdiff : |z (k + 1)| ≤ 2 * B - Real.sqrt (v k) := by
          rw [hzk1]; exact (mul_le_mul_of_nonneg_left ((Real.sqrt_sq_eq_abs (z k)).symm.trans_le
            (Real.sqrt_le_sqrt (hv_ge_z_sq k))) (sub_nonneg.mpr hrat_ge)).trans_eq
            (by field_simp [hs_pos.ne'])
        have hv_next : v (k + 1) ≤ 4 * B ^ 2 := by
          rw [hv_rec k, ← sq_abs (z (k + 1))]
          linarith only [(mul_le_of_le_one_left hv_nn hβ2_lt.le).trans_eq (Real.sq_sqrt hv_nn).symm,
            pow_le_pow_left₀ (abs_nonneg _) hdiff 2, mul_nonneg (mul_nonneg zero_le_two hs_pos.le)
            (sub_nonneg.mpr hs_le), show (Real.sqrt (v k)) ^ 2 + (2 * B - Real.sqrt (v k)) ^ 2 =
            4 * B ^ 2 - 2 * Real.sqrt (v k) * (2 * B - Real.sqrt (v k)) by ring]
        simpa only [Nat.succ_sub_one] using ⟨hv_next, hdecay⟩
  have hsq := (sq_abs (z K)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hmain K hK le_rfl).2 2)
  refine hsq.trans_eq ?_; rw [mul_pow, ← pow_mul, mul_comm (K - 1) 2, pow_mul]; ring

/-- **Counterexample to unguarded `lb-diag` (`main-adam.tex` L270–273)**: for every `d ≥ 1`,
`B > 0`, `Q = 1`, `x_* = 0`, and any i.i.d. uniform box initialization `x0`, taking `α = 2 B`,
`β₂ = 1 - 1 / (10 K)`, `δ = 0`, `φ = 0`, and `K = 1 + ⌈log(257 d³) / log(25/9)⌉ = O(log d)`
achieves `f(x_K) < (1 / 2) (min_j |x₀^(j)|)²` with probability at least `15 / 16`. -/
theorem lb_diag_counterexample {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {B : ℝ}
    (hB : 0 < B) {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i) (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P) :
    let K : ℕ := 1 + Nat.ceil (Real.log (257 * (d : ℝ) ^ 3) / Real.log (25 / 9))
    let alpha : ℝ := 2 * B
    let beta2 : ℝ := 1 - 1 / (10 * (K : ℝ))
    let delta : ℕ → ℝ := fun _ ↦ 0
    0 < alpha ∧ beta2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (K : ℝ) ≤ Real.log (257 * (d : ℝ) ^ 3) / Real.log (25 / 9) + 2 ∧
      (15 / 16 : ℝ) ≤ P.real {ω | quadObj (1 : Matrix (Fin d) (Fin d) ℝ) 0
          (adamNoMomIter (quadGrad 1 0) alpha beta2 0 delta (x0 ω) K) <
        (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j|) ^ 2} := by
  intro K alpha beta2 delta
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_neZero d)
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans_le hd_ge1
  have hlog25_pos : 0 < Real.log (25 / 9 : ℝ) := Real.log_pos (by norm_num)
  have hK_ge1 : 1 ≤ K := Nat.le_add_right 1 _
  have hβ2_pos : 0 < beta2 := by
    have h10 : 1 / (10 * (K : ℝ)) ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith only [(Nat.one_le_cast.mpr hK_ge1 : (1 : ℝ) ≤ K)])
    dsimp only [beta2]; linarith only [h10]
  have hK_ub : (K : ℝ) ≤ Real.log (257 * (d : ℝ) ^ 3) / Real.log (25 / 9) + 2 := by
    have hdiv_pos : 0 < Real.log (257 * (d : ℝ) ^ 3) / Real.log (25 / 9 : ℝ) :=
      div_pos (Real.log_pos (by have : 1 ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_ge1; linarith)) hlog25_pos
    dsimp only [K]; rw [Nat.cast_add, Nat.cast_one]; linarith only [Nat.ceil_lt_add_one hdiv_pos.le]
  refine ⟨by dsimp only [alpha]; linarith, ⟨hβ2_pos, by
      dsimp only [beta2]; linarith only [show 0 < 1 / (10 * (K : ℝ)) by positivity]⟩, hK_ub,
    (lb_diag_good_event_prob hB h 0).trans (measureReal_mono ?_ (measure_ne_top P _))⟩
  intro ω ⟨hmin, hbox⟩
  have hpow_lt : (9 / 25 : ℝ) ^ (K - 1) < 1 / (256 * (d : ℝ) ^ 3) := by
    have hceil : Real.log (257 * (d : ℝ) ^ 3) / Real.log (25 / 9 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      rw [show K - 1 = Nat.ceil (Real.log (257 * (d : ℝ) ^ 3) / Real.log (25 / 9)) from
        Nat.add_sub_cancel_left 1 _]; exact Nat.le_ceil _
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog25_pos).mp hceil)
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    rw [show (9 / 25 : ℝ) ^ (K - 1) = ((25 / 9 : ℝ) ^ (K - 1))⁻¹ by rw [← inv_pow]; norm_num,
      one_div]; exact inv_strictAnti₀ (by positivity) (by linarith only [hexp, pow_pos hd_pos 3])
  have hcoord_sq : ∀ i : Fin d, (adamNoMomIter (quadGrad 1 0) alpha beta2 0 delta (x0 ω) K i) ^ 2 ≤
      4 * B ^ 2 * (9 / 25 : ℝ) ^ (K - 1) := fun i ↦ by
    let z : ℕ → ℝ := fun k ↦ adamNoMomIter (quadGrad 1 0) alpha beta2 0 delta (x0 ω) k i
    let v : ℕ → ℝ := fun k ↦ adamPaperV (quadGrad 1 0) alpha 0 beta2 0 delta (x0 ω) k i
    have hv_sum : ∀ k, v k = ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) * (z l) ^ 2 := fun k ↦ by
      dsimp only [v, z]; rw [adamPaperV_eq_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [quadGrad_def, toLpLin_one, LinearMap.id_apply, sub_zero]
    have hv_rec : ∀ k, v (k + 1) = beta2 * v k + (z (k + 1)) ^ 2 := fun k ↦ by
      rw [hv_sum (k + 1), Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, hv_sum k,
        Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun l hl ↦ by
        have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [← mul_assoc, ← pow_succ', show k - l + 1 = k + 1 - l by omega]
    have hz_succ : ∀ k, z (k + 1) = z k - 2 * B * z k / Real.sqrt (v k) := fun k ↦ by
      dsimp only [z, v]
      rw [adamNoMomIter_succ, quadGrad_def, toLpLin_one, LinearMap.id_apply, sub_zero]
      simp only [delta, zero_pow two_ne_zero, mul_zero, add_zero, alpha]
    exact lb_diag_counterexample_coord hB hK_ge1 rfl
      (lt_trans (by positivity : 0 < B / (8 * (d : ℝ)))
        (by simpa only [PiLp.zero_apply, sub_zero] using hmin i))
      (hbox i) z v rfl hv_sum hv_rec hz_succ
  have hquad_le : quadObj (1 : Matrix (Fin d) (Fin d) ℝ) 0
      (adamNoMomIter (quadGrad 1 0) alpha beta2 0 delta (x0 ω) K) ≤
      2 * (d : ℝ) * B ^ 2 * (9 / 25 : ℝ) ^ (K - 1) := by
    rw [← diagonal_one, quadObj_diagonal_eq]
    have hsum : ∑ i : Fin d, (1 : ℝ) * (adamNoMomIter (quadGrad (diagonal fun _ ↦ (1 : ℝ)) 0)
        alpha beta2 0 delta (x0 ω) K i - 0) ^ 2 ≤
        ∑ _i : Fin d, 4 * B ^ 2 * (9 / 25 : ℝ) ^ (K - 1) := Finset.sum_le_sum fun i _ ↦ by
      simpa only [one_mul, sub_zero, diagonal_one] using hcoord_sq i
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hlt_target : 2 * (d : ℝ) * B ^ 2 * (9 / 25 : ℝ) ^ (K - 1) < (1 / 2) * (B / (8 * d)) ^ 2 :=
    (mul_lt_mul_of_pos_left hpow_lt (by positivity : 0 < 2 * (d : ℝ) * B ^ 2)).trans_eq
      (by field_simp [hd_pos.ne']; ring)
  have hmin_gt : (1 / 2 : ℝ) * (B / (8 * d)) ^ 2 <
      (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j|) ^ 2 := by
    gcongr; rw [Finset.lt_inf'_iff]; exact fun j _ ↦ by simpa using hmin j
  exact hquad_le.trans_lt (hlt_target.trans hmin_gt)

/-- **Repaired lower bound (`lb-diag`, `main-adam.tex` L270–273, L1179–1214)**: for `2 ≤ d`,
`λ_min(Q) ≥ 1`, `infNorm x_* ≤ B`, i.i.d. uniform box initialization, and `δ_k = 0`, under either
`0 ≤ α ≤ B / (2 d)` or `0 ≤ α ≤ C min_j |z₀^(j)|`, achieving
`f(x_{K'}) ≤ (1 / 2) (min_j |z₀^(j)|)²` requires `K' = Ω(d)` with probability at least
`(1 / 2) * (1 - exp(-(1 / 2) * (1 - 1 / d))) ≥ (1 / 2) * (1 - exp(-(1 / 4))) > 0`. -/
theorem lb_diag_repaired {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {lam : Fin d → ℝ} (hlam : ∀ i, 1 ≤ lam i) {B : ℝ} (hB : 0 < B)
    {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i) (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : infNorm xStar ≤ B)
    {beta2 : ℝ} (hβ2 : 0 ≤ beta2) (phi : ℝ) :
    let delta : ℕ → ℝ := fun _ ↦ 0
    let pLB : ℝ := (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2 : ℝ) * (1 - 1 / (d : ℝ))))
    (0 < (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 4 : ℝ))) ∧
      (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 4 : ℝ))) ≤ pLB) ∧
      (∀ {alpha : ℝ}, 0 ≤ alpha → alpha ≤ B / (2 * d) → pLB ≤ P.real {ω | ∀ K' : ℕ,
        quadObj (diagonal lam) xStar
          (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta (x0 ω) K') ≤
          (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j - xStar j|) ^ 2 →
        d ≤ K'}) ∧
      (∀ {C : ℝ}, 0 < C → pLB ≤ P.real {ω | ∀ (alpha : ℝ) (K' : ℕ), 0 ≤ alpha →
        alpha ≤ C * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j - xStar j|) →
        quadObj (diagonal lam) xStar
          (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta (x0 ω) K') ≤
          (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j - xStar j|) ^ 2 →
        (d - 1 : ℝ) / C ≤ (K' : ℝ)}) := by
  intro delta pLB
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hd_pos : (0 : ℝ) < d := by linarith only [hd_ge2]
  have hpLB_const : 0 < (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 4 : ℝ))) ∧
      (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 4 : ℝ))) ≤ pLB := by
    have h1 := Real.exp_lt_one_iff.mpr (show -(1 / 4 : ℝ) < 0 by norm_num)
    have h2 : -(1 / 2 : ℝ) * (1 - 1 / (d : ℝ)) ≤ -(1 / 4 : ℝ) := by
      linarith only [one_div_le_one_div_of_le two_pos hd_ge2]
    exact ⟨by linarith only [h1], by dsimp only [pLB]; linarith only [Real.exp_le_exp.mpr h2]⟩
  let i0 : Fin d := ⟨d - 1, by omega⟩
  have hcoord_det : ∀ (ω : Ω) (alpha : ℝ) (K' : ℕ), 0 ≤ alpha → quadObj (diagonal lam) xStar
        (adamNoMomIter (quadGrad (diagonal lam) xStar) alpha beta2 phi delta (x0 ω) K') ≤
      (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j - xStar j|) ^ 2 →
      |x0 ω i0 - xStar i0| - (K' : ℝ) * alpha ≤
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j - xStar j| := fun ω α K' hα hobj ↦ by
    set m0 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ |x0 ω j - xStar j|
    set xK := adamNoMomIter (quadGrad (diagonal lam) xStar) α beta2 phi delta (x0 ω) K'
    have hsingle : (1 / 2 : ℝ) * (xK i0 - xStar i0) ^ 2 ≤ quadObj (diagonal lam) xStar xK := by
      rw [quadObj_diagonal_eq]
      have hterm := Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (zero_le_one.trans (hlam j)) (sq_nonneg (xK j - xStar j)))
        (Finset.mem_univ i0)
      linarith only [le_mul_of_one_le_left (sq_nonneg (xK i0 - xStar i0)) (hlam i0), hterm]
    have habs_le : |xK i0 - xStar i0| ≤ m0 := le_of_sq_le_sq
      (by rw [sq_abs]; linarith only [hsingle, hobj])
      (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ abs_nonneg _)
    exact (lb_diag_deterministic (lt_of_lt_of_le zero_lt_one (hlam i0)) hα hβ2 (fun _ ↦ rfl) K'
      (xStar := xStar) (x0 := x0 ω) (phi := phi)).trans habs_le
  refine ⟨hpLB_const, fun {alpha} hα hα_le ↦ ?_, fun {C} hC ↦ ?_⟩
  · refine (lb_diag_init_event_prob hd hB h hxStar).trans (measureReal_mono ?_ (measure_ne_top P _))
    intro ω ⟨_, h0, j, _, hj⟩ K' hobj
    set m0 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun r ↦ |x0 ω r - xStar r|
    have hm0_le : m0 ≤ B / d := (Finset.inf'_le _ (Finset.mem_univ j)).trans hj
    have hdiv : B - B / d ≤ (K' : ℝ) * (B / (2 * d)) := by
      linarith only [h0, hm0_le, hcoord_det ω alpha K' hα hobj,
        mul_le_mul_of_nonneg_left hα_le (Nat.cast_nonneg K')]
    have hk_ge : (d : ℝ) ≤ (K' : ℝ) := by
      have hdiv' := (div_le_iff₀ (by positivity : 0 < B / (2 * d))).mpr hdiv
      have hstep : (B - B / d) / (B / (2 * d)) = 2 * d - 2 := by field_simp [hB.ne', hd_pos.ne']
      linarith only [hd_ge2, hstep, hdiv']
    exact_mod_cast hk_ge
  · refine (lb_diag_init_event_prob hd hB h hxStar).trans (measureReal_mono ?_ (measure_ne_top P _))
    intro ω ⟨_, h0, j, _, hj⟩ alpha K' hα hα_le hobj
    set m0 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun r ↦ |x0 ω r - xStar r|
    have hm0_nn : 0 ≤ m0 := Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ abs_nonneg _
    have hm0_le : m0 ≤ B / d := (Finset.inf'_le _ (Finset.mem_univ j)).trans hj
    have hdet := hcoord_det ω alpha K' hα hobj
    rcases hm0_nn.eq_or_lt with hm0_zero | hm0_pos
    · have ha0 : alpha = 0 := le_antisymm (by simpa [← hm0_zero] using hα_le) hα
      rw [ha0, mul_zero, sub_zero] at hdet; change |x0 ω i0 - xStar i0| ≤ m0 at hdet
      linarith only [h0, hdet, hm0_zero, hB]
    · have hdm0 : (d : ℝ) * m0 ≤ B := by rw [mul_comm]; exact (le_div_iff₀ hd_pos).mp hm0_le
      have hmul : ((d : ℝ) - 1) * m0 ≤ (K' : ℝ) * C * m0 := by
        linarith only [h0, hdet, hdm0, mul_le_mul_of_nonneg_left hα_le (Nat.cast_nonneg K')]
      rw [div_le_iff₀ hC]; exact le_of_mul_le_mul_right hmul hm0_pos

end DiagonalLowerBound

end Papers.arxiv_2402_07114
