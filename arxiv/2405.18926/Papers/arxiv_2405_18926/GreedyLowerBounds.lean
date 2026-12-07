module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.GreedyStep

/-!
# Greedy Newton Parameterized Lower Bounds

Auxiliary third-order and second-order Greedy Newton lower bounds parameterized by `θ`
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.p3_greedy_w_lower`,
  `Papers.arxiv_2405_18926.p2_greedy_bounds`.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

section GreedyDecrease

variable {d : ℕ}

/-- Third-order Greedy Newton lower bounds parameterized by `θ` (`p = 3`). -/
theorem p3_greedy_w_lower {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf3 : IsLocalThirdDerivHolder f ν M_q) (hM : 0 < M_q) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) (hg : 0 < localDualNorm f x (gradient f x)) :
    let g := localDualNorm f x (gradient f x)
    let θ := (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))
    ((54 + 97 * θ) / (108 * (1 + θ) ^ 2)) * g ^ 2 ≤ f x - f x_next ∧
      (1 ≤ θ → θ ≤ 21 / 10 → (3 / 8 - (37 / 126 * θ ^ 2) / 24) * g ^ 2 ≤ f x - f x_next) ∧
      (1 ≤ θ → θ ≤ 21 / 10 →
        (4 / 9 - (37 / 126 * θ ^ 2) * (8 / 81)) * g ^ 2 ≤ f x - f x_next) ∧
      (θ ≤ 1 →
        (3 / 8 - ((5 / 21 * θ ^ (3 / 2 : ℝ) + 1 / 18 * θ ^ 2) / 24)) * g ^ 2 ≤ f x - f x_next) ∧
      (θ ≤ 1 →
        (4 / 9 - ((5 / 21 * θ ^ (3 / 2 : ℝ) + 1 / 18 * θ ^ 2) * (8 / 81))) * g ^ 2 ≤
          f x - f x_next) ∧
      (21 / 10 ≤ θ → g ^ 2 / (2 * θ) ≤ f x - f x_next) := by
  intro g θ
  obtain ⟨-, hmin⟩ := isGreedyNewtonStep_iff.mp hstep
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨hc₃0, hc₄0, hc₃_eq, hc₄_eq, hc₃_le, h01, h12⟩ := p3_c3_c4_bounds hf3 hM hg
  set c₃ := (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g
  set c₄ := (M_q / ((1 + ν) * (2 + ν))) * g ^ (1 + ν)
  have hdec_rn : ((54 + 97 * θ) / (108 * (1 + θ) ^ 2)) * g ^ 2 ≤ f x - f x_next := by
    let a : ℝ := 1 / (1 + θ)
    have h1θ : 0 < 1 + θ := by linarith
    have ha_pos : 0 < a := div_pos one_pos h1θ
    have ha_le : a ≤ 1 := (div_le_one h1θ).mpr (by linarith)
    have ha_mem : x - a • newtonDir f x ∈ newtonSegment f x :=
      mem_newtonSegment_iff.mpr ⟨a, ⟨ha_pos.le, ha_le⟩, rfl⟩
    have hfa := p3_damped_decrease_ge hf3 hM hg ha_pos.le ha_le
    have hopt : f x - f (x - a • newtonDir f x) ≤ f x - f x_next :=
      sub_le_sub_left (hmin ha_mem) (f x)
    have haθ : a * θ = 1 - a := by dsimp [a]; field_simp [h1θ.ne']; ring
    have ha_pow3 : c₃ * a ^ 3 ≤ (1 / 4 : ℝ) * (1 - a) * a := by
      have h1 : c₃ * a ^ 2 ≤ (1 / 4 : ℝ) * (1 - a) := by
        have ha2_eq : a ^ 2 = (a ^ (2 * (1 + ν))) ^ (1 / (1 + ν)) := by
          rw [← Real.rpow_mul ha_pos.le,
            show 2 * (1 + ν) * (1 / (1 + ν)) = (2 : ℝ) by field_simp [h1ν.ne'], Real.rpow_two]
        rw [hc₃_eq, ha2_eq]
        have h4 : (4 : ℝ) ^ (1 + ν) ≤ 9 * (1 + ν) := by
          have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hf3.nu_le_one)
            hf3.nu_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 5)
            (by norm_num : (0 : ℝ) ≤ (21 / 5) ^ 2) (by ring : (1 - ν) + ν = 1)
          rw [← Real.rpow_two] at h
          have hpow2 : (21 / 5 : ℝ) ^ (1 + ν) =
              (21 / 5 : ℝ) ^ (1 - ν) * ((21 / 5 : ℝ) ^ (2 : ℝ)) ^ ν := by
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
          have hrhs : (1 - ν) * (21 / 5 : ℝ) + ν * (21 / 5 : ℝ) ^ (2 : ℝ) ≤ 9 * (1 + ν) := by
            norm_num; nlinarith [hf3.nu_nonneg, hf3.nu_le_one]
          exact (Real.rpow_le_rpow (by norm_num) (by norm_num) h1ν.le).trans
            (hpow2.symm ▸ h.trans hrhs)
        have h1a_pos : 0 < 1 - a := by rw [← haθ]; positivity
        have hbase : θ ^ (2 + ν) / (9 * (1 + ν)) * a ^ (2 * (1 + ν)) ≤
            ((1 / 4 : ℝ) * (1 - a)) ^ (1 + ν) := by
          have haθ_le : (a * θ) ^ (2 + ν) ≤ (1 - a) ^ (1 + ν) := by
            rw [haθ]
            exact Real.rpow_le_rpow_of_exponent_ge h1a_pos
              (by linarith) (by linarith [hf3.nu_nonneg])
          have ha_split : θ ^ (2 + ν) * a ^ (2 * (1 + ν)) = (a * θ) ^ (2 + ν) * a ^ ν := by
            rw [Real.mul_rpow ha_pos.le hθ_pos.le, mul_comm (a ^ (2 + ν)), mul_assoc,
              ← Real.rpow_add ha_pos]
            congr 2; ring
          have h4_inv : (9 * (1 + ν))⁻¹ ≤ (1 / 4 : ℝ) ^ (1 + ν) := by
            rw [one_div, Real.inv_rpow (by norm_num)]
            exact inv_anti₀ (by positivity) h4
          calc θ ^ (2 + ν) / (9 * (1 + ν)) * a ^ (2 * (1 + ν))
              = (9 * (1 + ν))⁻¹ * ((a * θ) ^ (2 + ν) * a ^ ν) := by rw [← ha_split]; ring
            _ ≤ (1 / 4 : ℝ) ^ (1 + ν) * ((1 - a) ^ (1 + ν) * 1) := by
                refine mul_le_mul h4_inv (mul_le_mul haθ_le
                  (Real.rpow_le_one ha_pos.le ha_le hf3.nu_nonneg)
                  (Real.rpow_nonneg ha_pos.le ν) (by positivity))
                  (by positivity) (by positivity)
            _ = ((1 / 4 : ℝ) * (1 - a)) ^ (1 + ν) := by
                rw [mul_one, Real.mul_rpow (by positivity) (by linarith)]
        calc (θ ^ (2 + ν) / (9 * (1 + ν))) ^ (1 / (1 + ν)) *
                (a ^ (2 * (1 + ν))) ^ (1 / (1 + ν))
            = (θ ^ (2 + ν) / (9 * (1 + ν)) * a ^ (2 * (1 + ν))) ^ (1 / (1 + ν)) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ (((1 / 4 : ℝ) * (1 - a)) ^ (1 + ν)) ^ (1 / (1 + ν)) :=
              Real.rpow_le_rpow (by positivity) hbase (by positivity)
          _ = (1 / 4 : ℝ) * (1 - a) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h1ν.ne', Real.rpow_one]
      have ha_mul := mul_le_mul_of_nonneg_right h1 ha_pos.le
      linarith
    have ha_pow4 : c₄ * a ^ (3 + ν) ≤ (1 / 18 : ℝ) * (1 - a) * a := by
      rw [hc₄_eq]
      have ha_split : a ^ (3 + ν) = a ^ (2 + ν) * a := by
        rw [show (3 + ν : ℝ) = (2 + ν) + 1 by ring, Real.rpow_add ha_pos (2 + ν) 1, Real.rpow_one]
      have h1a_pos : 0 < 1 - a := by rw [← haθ]; positivity
      have haθ_le : (a * θ) ^ (2 + ν) ≤ 1 - a := by
        rw [haθ]
        calc (1 - a) ^ (2 + ν) ≤ (1 - a) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge h1a_pos (by linarith) (by linarith)
          _ = 1 - a := Real.rpow_one _
      have hden : 18 ≤ 9 * (1 + ν) * (2 + ν) := by nlinarith [hf3.nu_nonneg]
      rw [ha_split]
      calc θ ^ (2 + ν) / (9 * (1 + ν) * (2 + ν)) * (a ^ (2 + ν) * a)
          = ((a * θ) ^ (2 + ν) / (9 * (1 + ν) * (2 + ν))) * a := by
            rw [Real.mul_rpow ha_pos.le hθ_pos.le]; ring
        _ ≤ ((1 - a) / 18) * a := by
            refine mul_le_mul_of_nonneg_right ?_ ha_pos.le
            calc (a * θ) ^ (2 + ν) / (9 * (1 + ν) * (2 + ν))
                ≤ (1 - a) / (9 * (1 + ν) * (2 + ν)) :=
                  div_le_div_of_nonneg_right haθ_le (by positivity)
              _ ≤ (1 - a) / 18 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hden
        _ = (1 / 18 : ℝ) * (1 - a) * a := by ring
    have hcoeff : (54 + 97 * θ) / (108 * (1 + θ) ^ 2) ≤
        a - a ^ 2 / 2 - (c₃ / 3) * a ^ 3 - (c₄ / 3) * a ^ (3 + ν) := by
      have hid : a - a ^ 2 / 2 - ((1 / 4 : ℝ) * (1 - a) * a) / 3 -
          ((1 / 18 : ℝ) * (1 - a) * a) / 3 = (54 + 97 * θ) / (108 * (1 + θ) ^ 2) := by
        dsimp [a]; field_simp [h1θ.ne']; ring
      linarith
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg g)).trans (hfa.trans hopt)
  have hdec_const : ∀ {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1),
      (a - a ^ 2 / 2 - ((c₃ + c₄) / 3) * a ^ 3) * g ^ 2 ≤ f x - f x_next := by
    intro a ha0 ha1
    have ha_mem : x - a • newtonDir f x ∈ newtonSegment f x :=
      mem_newtonSegment_iff.mpr ⟨a, ⟨ha0, ha1⟩, rfl⟩
    have hfa := p3_damped_decrease_ge hf3 hM hg ha0 ha1
    have hopt : f x - f (x - a • newtonDir f x) ≤ f x - f x_next :=
      sub_le_sub_left (hmin ha_mem) (f x)
    have ha_rpow : a ^ (3 + ν) ≤ a ^ 3 := by
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · have h3ν : (3 + ν : ℝ) ≠ 0 := by linarith [hf3.nu_nonneg]
        rw [Real.zero_rpow h3ν]; norm_num
      · calc a ^ (3 + ν) ≤ a ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 (by linarith [hf3.nu_nonneg])
          _ = a ^ (3 : ℕ) := Real.rpow_natCast a 3
    have hmono : a - a ^ 2 / 2 - ((c₃ + c₄) / 3) * a ^ 3 ≤
        a - a ^ 2 / 2 - (c₃ / 3) * a ^ 3 - (c₄ / 3) * a ^ (3 + ν) := by
      have := mul_le_mul_of_nonneg_left ha_rpow (by positivity : 0 ≤ c₄ / 3)
      linarith
    exact ((mul_le_mul_of_nonneg_right hmono (sq_nonneg g)).trans hfa).trans hopt
  refine ⟨hdec_rn, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1θ hθ21
    obtain ⟨hc3, hc4⟩ := h12 h1θ hθ21
    have hc : 3 / 8 - (37 / 126 * θ ^ 2) / 24 ≤
        (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 / 2 - ((c₃ + c₄) / 3) * (1 / 2 : ℝ) ^ 3 := by
      have : c₃ + c₄ ≤ 37 / 126 * θ ^ 2 := by linarith
      linarith
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg g)).trans
      (hdec_const (by norm_num) (by norm_num))
  · intro h1θ hθ21
    obtain ⟨hc3, hc4⟩ := h12 h1θ hθ21
    have hc : 4 / 9 - (37 / 126 * θ ^ 2) * (8 / 81) ≤
        (2 / 3 : ℝ) - (2 / 3 : ℝ) ^ 2 / 2 - ((c₃ + c₄) / 3) * (2 / 3 : ℝ) ^ 3 := by
      have : c₃ + c₄ ≤ 37 / 126 * θ ^ 2 := by linarith
      linarith
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg g)).trans
      (hdec_const (by norm_num) (by norm_num))
  · intro hθ1
    obtain ⟨hc3, hc4⟩ := h01 hθ1
    have hc : 3 / 8 - (5 / 21 * θ ^ (3 / 2 : ℝ) + 1 / 18 * θ ^ 2) / 24 ≤
        (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 / 2 - ((c₃ + c₄) / 3) * (1 / 2 : ℝ) ^ 3 := by
      linarith
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg g)).trans
      (hdec_const (by norm_num) (by norm_num))
  · intro hθ1
    obtain ⟨hc3, hc4⟩ := h01 hθ1
    have hc : 4 / 9 - (5 / 21 * θ ^ (3 / 2 : ℝ) + 1 / 18 * θ ^ 2) * (8 / 81) ≤
        (2 / 3 : ℝ) - (2 / 3 : ℝ) ^ 2 / 2 - ((c₃ + c₄) / 3) * (2 / 3 : ℝ) ^ 3 := by
      linarith
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg g)).trans
      (hdec_const (by norm_num) (by norm_num))
  · intro h21
    have hge : 1 / (2 * θ) ≤ (54 + 97 * θ) / (108 * (1 + θ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h21]
    calc g ^ 2 / (2 * θ) = (1 / (2 * θ)) * g ^ 2 := by ring
      _ ≤ ((54 + 97 * θ) / (108 * (1 + θ) ^ 2)) * g ^ 2 :=
          mul_le_mul_of_nonneg_right hge (sq_nonneg g)
      _ ≤ f x - f x_next := hdec_rn

/-- Second-order Greedy Newton gradient and decrease bounds parameterized by `θ` (`p = 2`). -/
theorem p2_greedy_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf2 : IsLocalHessianHolder f ν M_q) (hM : 0 < M_q) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) (hg : 0 < localDualNorm f x (gradient f x)) :
    let g := localDualNorm f x (gradient f x)
    let θ := (9 * M_q) ^ (1 / (1 + ν)) * g ^ (ν / (1 + ν))
    localDualNorm f x (gradient f x_next) ≤ (θ ^ (1 + ν) / 9) * g ∧
      ((9 + 17 * θ) / (18 * (1 + θ) ^ 2)) * g ^ 2 ≤ f x - f x_next ∧
      (21 / 10 ≤ θ → g ^ 2 / (2 * θ) ≤ f x - f x_next) := by
  intro g θ
  obtain ⟨hmem, hmin⟩ := isGreedyNewtonStep_iff.mp hstep
  obtain ⟨α, hα, hx_eq⟩ := mem_newtonSegment_iff.mp hmem
  have h1ν : 0 < 1 + ν := by linarith [hf2.nu_nonneg]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_pow : θ ^ (1 + ν) = 9 * M_q * g ^ ν := by
    dsimp [θ]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hg.le, one_div_mul_cancel h1ν.ne', div_mul_cancel₀ _ h1ν.ne', Real.rpow_one]
  have hdec_rn : ((9 + 17 * θ) / (18 * (1 + θ) ^ 2)) * g ^ 2 ≤ f x - f x_next := by
    let a : ℝ := 1 / (1 + θ)
    have h1θ : 0 < 1 + θ := by linarith
    have ha_pos : 0 < a := div_pos one_pos h1θ
    have ha_le : a ≤ 1 := (div_le_one h1θ).mpr (by linarith)
    have ha_mem : x - a • newtonDir f x ∈ newtonSegment f x :=
      mem_newtonSegment_iff.mpr ⟨a, ⟨ha_pos.le, ha_le⟩, rfl⟩
    have hopt : f x - f (x - a • newtonDir f x) ≤ f x - f x_next :=
      sub_le_sub_left (hmin ha_mem) (f x)
    have hrem := (abs_le.mp (hf2.abs_sub_secondOrderTaylor_le x (x - a • newtonDir f x))).2
    rw [localNorm_dampedNewton_sub hf2.hasPosDefHessian x ha_pos.le] at hrem
    have htay : secondOrderTaylor f x (x - a • newtonDir f x) =
        f x - (a - a ^ 2 / 2) * g ^ 2 := by
      rw [secondOrderTaylor_def, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
        hf2.hasPosDefHessian.inner_gradient_newtonDir, localNorm_neg, localNorm_smul,
        abs_of_pos ha_pos, hf2.hasPosDefHessian.localNorm_newtonDir]
      dsimp [g]; ring
    have haθ : a * θ = 1 - a := by dsimp [a]; field_simp [h1θ.ne']; ring
    have hrem_le : (M_q / ((1 + ν) * (2 + ν))) * (a * g) ^ (2 + ν) ≤
        (1 / 18 : ℝ) * (1 - a) * a * g ^ 2 := by
      have ha_pow : (a * g) ^ (2 + ν) = a ^ (1 + ν) * g ^ ν * (a * g ^ 2) := by
        rw [Real.mul_rpow ha_pos.le hg.le]
        have ha_rpow : a ^ (2 + ν) = a ^ (1 + ν) * a := by
          rw [show (2 + ν : ℝ) = (1 + ν) + 1 by ring, Real.rpow_add ha_pos (1 + ν) 1,
            Real.rpow_one]
        have hg_rpow : localDualNorm f x (gradient f x) ^ (2 + ν) = g ^ ν * g ^ 2 := by
          change g ^ (2 + ν) = g ^ ν * g ^ 2
          rw [show (2 + ν : ℝ) = ν + 2 by ring, Real.rpow_add hg ν 2, Real.rpow_two]
        rw [ha_rpow, hg_rpow]; ring
      have hden : 18 ≤ 9 * (1 + ν) * (2 + ν) := by nlinarith [hf2.nu_nonneg]
      have h1a_pos : 0 < 1 - a := by rw [← haθ]; positivity
      have haθ_le : (a * θ) ^ (1 + ν) ≤ 1 - a := by
        rw [haθ]
        calc (1 - a) ^ (1 + ν) ≤ (1 - a) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge h1a_pos (by linarith)
                (by linarith [hf2.nu_nonneg])
          _ = 1 - a := Real.rpow_one _
      rw [ha_pow]
      calc (M_q / ((1 + ν) * (2 + ν))) * (a ^ (1 + ν) * g ^ ν * (a * g ^ 2))
          = ((a * θ) ^ (1 + ν) / (9 * (1 + ν) * (2 + ν))) * a * g ^ 2 := by
            rw [Real.mul_rpow ha_pos.le hθ_pos.le, hθ_pow]
            field_simp [h1ν.ne', (by linarith [hf2.nu_nonneg] : 2 + ν ≠ 0)]
        _ ≤ ((1 - a) / 18) * a * g ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ ha_pos.le) (sq_nonneg g)
            calc (a * θ) ^ (1 + ν) / (9 * (1 + ν) * (2 + ν))
                ≤ (1 - a) / (9 * (1 + ν) * (2 + ν)) :=
                  div_le_div_of_nonneg_right haθ_le (by positivity)
              _ ≤ (1 - a) / 18 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hden
        _ = (1 / 18 : ℝ) * (1 - a) * a * g ^ 2 := by ring
    have hid : a - a ^ 2 / 2 - (1 / 18 : ℝ) * (1 - a) * a =
        (9 + 17 * θ) / (18 * (1 + θ) ^ 2) := by
      dsimp [a]; field_simp [h1θ.ne']; ring
    have h1 : ((9 + 17 * θ) / (18 * (1 + θ) ^ 2)) * g ^ 2 ≤
        f x - f (x - a • newtonDir f x) := by
      rw [← hid, sub_mul, sub_mul]; linarith [htay]
    exact h1.trans hopt
  refine ⟨?_, hdec_rn, ?_⟩
  · let x_t := x - α • newtonDir f x
    have hpyth_eq : gradient f x_next - (1 - α) • gradient f x =
        gradient f x_t - gradient f x - gradHessian f x (x_t - x) := by
      rw [← hx_eq, hf2.hasPosDefHessian.grad_dampedNewton_sub_hessian x α]
    have hpyth := hstep.localDualNorm_le_residual hf2.hasPosDefHessian hα hx_eq
    rw [hpyth_eq] at hpyth
    have hrem := hf2.localDualNorm_grad_sub_hessian_le x x_t
    rw [localNorm_dampedNewton_sub hf2.hasPosDefHessian x hα.1] at hrem
    have hα_le : (α * g) ^ (1 + ν) ≤ g ^ (1 + ν) :=
      Real.rpow_le_rpow (mul_nonneg hα.1 hg.le) (by nlinarith [hα.2, hg.le]) h1ν.le
    have hM_le : M_q / (1 + ν) ≤ M_q := div_le_self hM.le (by linarith [hf2.nu_nonneg])
    have hg_split : g ^ (1 + ν) = g ^ ν * g := by
      rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hg ν 1, Real.rpow_one]
    calc localDualNorm f x (gradient f x_next)
        ≤ (M_q / (1 + ν)) * (α * g) ^ (1 + ν) := hpyth.trans hrem
      _ ≤ M_q * g ^ (1 + ν) :=
          mul_le_mul hM_le hα_le (Real.rpow_nonneg (mul_nonneg hα.1 hg.le) _) hM.le
      _ = (θ ^ (1 + ν) / 9) * g := by rw [hg_split, hθ_pow]; ring
  · intro h21
    have h1θ : 0 < 1 + θ := by linarith
    have hge : 1 / (2 * θ) ≤ (9 + 17 * θ) / (18 * (1 + θ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h21]
    calc g ^ 2 / (2 * θ) = (1 / (2 * θ)) * g ^ 2 := by ring
      _ ≤ ((9 + 17 * θ) / (18 * (1 + θ) ^ 2)) * g ^ 2 :=
          mul_le_mul_of_nonneg_right hge (sq_nonneg g)
      _ ≤ f x - f x_next := hdec_rn

end GreedyDecrease

end Papers.arxiv_2405_18926
