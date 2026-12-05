module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Aymone, "On the positivity of some
   weighted partial sums of a random multiplicative function", arXiv:2408.15589 (v3),
   https://arxiv.org/abs/2408.15589, DOI: https://doi.org/10.1007/s00209-025-03842-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15589.Defs
public import Papers.arxiv_2408_15589.MaximalMoment
public import Papers.arxiv_2408_15589.TailHoeffding
public import Papers.arxiv_2408_15589.ExplicitNumberTheory
public import Papers.arxiv_2408_15589.EulerProduct

/-!
# Tail Supremum Estimate and Main Positivity Theorem

This module formalizes Lemma 4.1 and Section 1 (Theorem 1.1 and Corollary 1.1) of
`arXiv:2408.15589v3` (`sign_changes_III_revision.tex`), together with the unboundedness sharpness
result for `billingsleyConst` as `\alpha \to 1/2^+` and the non-vacuity witness on the canonical
product space.

## Main declarations

- `Papers.arxiv_2408_15589.billingsleyConst_unbounded`: sharpness lemma showing
  `billingsleyConst \alpha` is unbounded above as `\alpha \to 1/2^+` (motivating keeping `\alpha`
  bounded away from `1/2`, as in `\alpha \ge 3/4` here and `\alpha = \beta \ge 1` in
  Section 2.2.1).
- `Papers.arxiv_2408_15589.lemma_estimate_for_the_sup_uniform` and
  `Papers.arxiv_2408_15589.lemma_estimate_for_the_sup`: Lemma 4.1 bounding the tail supremum
  probability of weighted partial sums at the critical truncation scale
  `x = \exp((\sigma - 1/2)^{-1/\theta})`.
- `Papers.arxiv_2408_15589.theorem_principal` and
  `Papers.arxiv_2408_15589.corollary_principal`: Theorem 1.1 and Corollary 1.1 on the eventual
  positivity of weighted partial sums `\sum_{n \le y} f(n) n^{-\sigma}` for all `y > x` as
  `\sigma \to 1/2^+`.
- `Papers.arxiv_2408_15589.canonical_theorem_principal_nonvacuous`: instantiation of Theorem 1.1
  on `canonicalRademacherMeasure` and `canonicalRademacherRMF`.

## Source correspondence

- `sign_changes_III_revision.tex` (`arXiv:2408.15589v3`), Section 2.2.1
  (`The constant K'_{\alpha, \beta}`), Section 4 (`Proof of the main result`, Lemma 4.1), and
  Section 1.1 (Theorem 1.1 and Corollary 1.1).
-/

@[expose] public section

namespace Papers.arxiv_2408_15589

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology

section BillingsleyUnbounded

/-- Sharpness of bounding `\alpha` away from `1/2` in Billingsley's maximal inequality
(cf. `sign_changes_III_revision.tex` Section 2.2.1, where `\alpha = \beta \ge 1`):
`billingsleyConst \alpha` is unbounded above as `\alpha \to 1/2^+`. -/
theorem billingsleyConst_unbounded (C : ℝ) :
    ∃ α : ℝ, 1 / 2 < α ∧ C < billingsleyConst α := by
  let M : ℝ := max C 1 + 1
  have hM1 : 1 < M := by
    have : (1 : ℝ) ≤ max C 1 := le_max_right C 1
    dsimp only [M]
    linarith
  have hCM : C < M := by
    have : C ≤ max C 1 := le_max_left C 1
    dsimp only [M]
    linarith
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hMinv_lt1 : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM1
  let δ : ℝ := -Real.log (1 - M⁻¹) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_neg : Real.log (1 - M⁻¹) < 0 := Real.log_neg (by linarith) (by linarith)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hlog_neg) hlog2_pos
  refine ⟨1 / 2 + δ / 2, by linarith, ?_⟩
  let α : ℝ := 1 / 2 + δ / 2
  have hα : 1 / 2 < α := by dsimp only [α]; linarith
  have hθ_pos : 0 < billingsleyTheta α := billingsleyTheta_pos
  have hθ_lt1 : billingsleyTheta α < 1 := billingsleyTheta_lt_one hα
  have hfirst_ge1 : 1 ≤ ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ :=
    (one_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr
      (Real.rpow_le_one (by linarith) (by linarith) (by linarith))
  have hexp_gt : -δ < -((2 * α - 1) / 2) := by
    dsimp only [α]
    linarith
  have hrpow_gt : 1 - M⁻¹ < (2 : ℝ) ^ (-((2 * α - 1) / 2)) := by
    have hbase : 1 - M⁻¹ = (2 : ℝ) ^ (-δ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have hmul : Real.log 2 * (-δ) = Real.log (1 - M⁻¹) := by
        dsimp only [δ]
        field_simp [hlog2_pos.ne']
      rw [hmul, Real.exp_log (by linarith)]
    rw [hbase]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_gt
  have hrpow_lt1 : (2 : ℝ) ^ (-((2 * α - 1) / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsecond_gt : M < (1 - (2 : ℝ) ^ (-((2 * α - 1) / 2)))⁻¹ := by
    rw [lt_inv_comm₀ hM_pos (by linarith)]
    linarith
  have hconst_gt : M < billingsleyConst α := by
    rw [billingsleyConst_def]
    calc M = 1 * M := (one_mul M).symm
      _ ≤ ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * M :=
          mul_le_mul_of_nonneg_right hfirst_ge1 hM_pos.le
      _ < ((1 - billingsleyTheta α) ^ (4 * α))⁻¹ * (1 - (2 : ℝ) ^ (-((2 * α - 1) / 2)))⁻¹ :=
          mul_lt_mul_of_pos_left hsecond_gt (zero_lt_one.trans_le hfirst_ge1)
  exact hCM.trans hconst_gt

end BillingsleyUnbounded

section Lemma41

private lemma exists_y_gt_iff_ge {Ω : Type*} (f : ℕ → Ω → ℝ) (σ x L : ℝ) (ω : Ω)
    (hx : 0 ≤ x) (lam : ℝ) :
    (∃ y ≥ x, lam ≤ |L - partialSum f σ y ω|) ↔
      (∃ y > x, lam ≤ |L - partialSum f σ y ω|) := by
  constructor
  · rintro ⟨y, hyx, hlam⟩
    rcases lt_or_eq_of_le hyx with hgt | rfl
    · exact ⟨y, hgt, hlam⟩
    · let y₀ : ℝ := (x + ((⌊x⌋₊ + 1 : ℕ) : ℝ)) / 2
      have hlt_succ : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one x
      have hy₀_gt : x < y₀ := by dsimp only [y₀]; linarith
      have hy₀_lt : y₀ < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by dsimp only [y₀]; linarith
      have hfloor_eq : ⌊y₀⌋₊ = ⌊x⌋₊ := by
        rw [Nat.floor_eq_iff (hx.trans hy₀_gt.le)]
        refine ⟨(Nat.floor_le hx).trans hy₀_gt.le, ?_⟩
        push_cast at hy₀_lt
        exact hy₀_lt
      refine ⟨y₀, hy₀_gt, ?_⟩
      simpa only [partialSum_def, hfloor_eq] using hlam
  · rintro ⟨y, hyx, hlam⟩
    exact ⟨y, hyx.le, hlam⟩

private lemma exists_log_tail_constants {c₅ c₇ c₈ : ℝ} (hc₅ : 0 < c₅) (hc₈ : 0 < c₈) :
    ∃ c₉ > 0, ∃ c₁₀ > 0, ∃ c₁₁ > 0,
      ∀ {σ x m : ℝ}, σ ∈ Set.Ioo (1 / 2 : ℝ) 1 → Real.exp (Real.exp 1) ≤ x → 3 ≤ m →
        m ≤ Real.log x →
        2 * m * Real.log 64 + (m / 2) * (m * Real.log c₇ + c₅ * m * Real.log m +
          c₈ * m * Real.log ((σ - 1 / 2)⁻¹) + c₅ * m * Real.log (Real.log x) -
          (2 * σ - 1) * Real.log x) ≤
        c₉ * m ^ 2 * Real.log m + c₉ * m ^ 2 * Real.log (Real.log x) +
          c₁₀ * m ^ 2 * Real.log ((σ - 1 / 2)⁻¹) - c₁₁ * m * (σ - 1 / 2) * Real.log x := by
  let c₉ : ℝ := max (2 * Real.log 64) 0 + max (Real.log c₇ / 2) 0 + c₅ / 2 + 1
  have hc₉ : 0 < c₉ := by
    have : 0 ≤ max (2 * Real.log 64) 0 := le_max_right _ _
    have : 0 ≤ max (Real.log c₇ / 2) 0 := le_max_right _ _
    dsimp only [c₉]
    linarith
  refine ⟨c₉, hc₉, c₈ / 2, half_pos hc₈, 1, zero_lt_one, ?_⟩
  intro σ x m _ hx hm _
  have hlogx_gt_e : Real.exp 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos _) hx
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hlogx_gt_e
  have hllx_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans_le hllx_ge1
  have hm_le_sq : m ≤ m ^ 2 := by nlinarith
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have h1 : 2 * m * Real.log 64 ≤ max (2 * Real.log 64) 0 * m ^ 2 * Real.log (Real.log x) := by
    calc 2 * m * Real.log 64 = (2 * Real.log 64) * m * 1 := by ring
      _ ≤ max (2 * Real.log 64) 0 * m ^ 2 * Real.log (Real.log x) := by
          gcongr; exact le_max_left _ _
  have h2 : (m / 2) * (m * Real.log c₇) ≤
      max (Real.log c₇ / 2) 0 * m ^ 2 * Real.log (Real.log x) := by
    calc (m / 2) * (m * Real.log c₇) = (Real.log c₇ / 2) * m ^ 2 * 1 := by ring
      _ ≤ max (Real.log c₇ / 2) 0 * m ^ 2 * Real.log (Real.log x) := by
          gcongr; exact le_max_left _ _
  have hc5_le : c₅ / 2 ≤ c₉ := by
    have : 0 ≤ max (2 * Real.log 64) 0 := le_max_right _ _
    have : 0 ≤ max (Real.log c₇ / 2) 0 := le_max_right _ _
    dsimp only [c₉]; linarith
  have h3 : (m / 2) * (c₅ * m * Real.log m) ≤ c₉ * m ^ 2 * Real.log m := by
    calc (m / 2) * (c₅ * m * Real.log m) = (c₅ / 2) * m ^ 2 * Real.log m := by ring
      _ ≤ c₉ * m ^ 2 * Real.log m := by gcongr
  have h4 : 2 * m * Real.log 64 + (m / 2) * (m * Real.log c₇) +
      (m / 2) * (c₅ * m * Real.log (Real.log x)) ≤
      c₉ * m ^ 2 * Real.log (Real.log x) := by
    have h4c : (m / 2) * (c₅ * m * Real.log (Real.log x)) =
        (c₅ / 2) * m ^ 2 * Real.log (Real.log x) := by ring
    have h4_sum : max (2 * Real.log 64) 0 + max (Real.log c₇ / 2) 0 + c₅ / 2 ≤ c₉ := by
      dsimp only [c₉]; linarith
    have h4_fac : (max (2 * Real.log 64) 0 + max (Real.log c₇ / 2) 0 + c₅ / 2) *
        (m ^ 2 * Real.log (Real.log x)) ≤ c₉ * (m ^ 2 * Real.log (Real.log x)) :=
      mul_le_mul_of_nonneg_right h4_sum (by positivity)
    linarith
  have hlin : 2 * m * Real.log 64 + (m / 2) * (m * Real.log c₇ + c₅ * m * Real.log m +
      c₈ * m * Real.log ((σ - 1 / 2)⁻¹) + c₅ * m * Real.log (Real.log x) -
      (2 * σ - 1) * Real.log x) =
      (2 * m * Real.log 64 + (m / 2) * (m * Real.log c₇) +
        (m / 2) * (c₅ * m * Real.log (Real.log x))) +
      (m / 2) * (c₅ * m * Real.log m) +
      (c₈ / 2) * m ^ 2 * Real.log ((σ - 1 / 2)⁻¹) -
      1 * m * (σ - 1 / 2) * Real.log x := by ring
  rw [hlin]
  linarith

/-- Uniform-in-`\lambda` version of Lemma 4.1 (`sign_changes_III_revision.tex`, Section 4): for
every `\theta \in (0, 1)`, there exist `\sigma_0 \in (1/2, 1)`, `\varepsilon > 0`, and
`\beta > 0` such that uniformly for all `\sigma \in (1/2, \sigma_0]` and all `\lambda > 0`, with
`x = \exp((\sigma - 1/2)^{-1/\theta})`, the tail supremum event has probability at most
`\exp(-\beta (\log x)^{2-2\theta}/\log\log x + (\log \lambda^{-1})\varepsilon
(\log x)^{1-\theta}/\log\log x)`. -/
theorem lemma_estimate_for_the_sup_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ₀ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ ε > 0, ∃ β > 0,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ → ∀ {lam : ℝ}, 0 < lam →
        let x := criticalScale θ σ
        μ {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
            Filter.atTop (nhds L) ∧
            ∃ y ≥ x, lam ≤ |L - partialSum f σ y ω|} ≤
          ENNReal.ofReal (Real.exp (-β * (Real.log x) ^ (2 - 2 * θ) /
              Real.log (Real.log x) +
            Real.log lam⁻¹ * ε * (Real.log x) ^ (1 - θ) /
              Real.log (Real.log x))) := by
  obtain ⟨c₃, hc₃, c₅, hc₅, hpart⟩ := lemma_explicite_estimate_partial_sum
  obtain ⟨c₇, hc₇, c₈, hc₈, heval⟩ := lemma_evaluacao_da_serie hc₅ ⟨c₃, hc₃, hpart⟩
  obtain ⟨c₉, hc₉, c₁₀, hc₁₀, c₁₁, hc₁₁, hquad_lin⟩ :=
    exists_log_tail_constants (c₇ := c₇) hc₅ hc₈
  let A : ℝ := c₉ * (1 - θ) + c₉ + c₁₀ * θ
  have hA : 0 < A := by
    have : 0 < 1 - θ := sub_pos.mpr hθ1
    dsimp only [A]
    positivity
  let ε : ℝ := min 1 (c₁₁ / (2 * A))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hc₁₁ (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le_half : ε ≤ c₁₁ / (2 * A) := min_le_right _ _
  let β : ℝ := ε * c₁₁ / 2
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  let q : ℝ := (1 - θ) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  let U₀ : ℝ := max (Real.exp 1) ((3 / (ε * q)) ^ (1 / q)) + 1
  have hU₀_gt_e : Real.exp 1 < U₀ := by
    have : Real.exp 1 ≤ max (Real.exp 1) ((3 / (ε * q)) ^ (1 / q)) := le_max_left _ _
    dsimp only [U₀]; linarith
  have hU₀_gt_pow : (3 / (ε * q)) ^ (1 / q) < U₀ := by
    have : (3 / (ε * q)) ^ (1 / q) ≤ max (Real.exp 1) ((3 / (ε * q)) ^ (1 / q)) := le_max_right _ _
    dsimp only [U₀]; linarith
  have hU₀_pos : 0 < U₀ := (Real.exp_pos 1).trans hU₀_gt_e
  let δ₀ : ℝ := min (1 / 4 : ℝ) (U₀ ^ (-θ))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos hU₀_pos _)
  refine ⟨1 / 2 + δ₀, ⟨by linarith [min_le_right (1 / 4 : ℝ) (U₀ ^ (-θ))],
    by linarith [min_le_left (1 / 4 : ℝ) (U₀ ^ (-θ))]⟩, ε, hε_pos, β, hβ_pos, ?_⟩
  intro σ hσ lam hlam
  dsimp only
  set x : ℝ := criticalScale θ σ
  have hσ_gt : 1 / 2 < σ := hσ.1
  have hσ_lt1 : σ < 1 := by linarith [hσ.2, min_le_left (1 / 4 : ℝ) (U₀ ^ (-θ))]
  have hx_gt1 : 1 < x := one_lt_criticalScale hσ_gt
  have hlogx_eq : Real.log x = (σ - 1 / 2) ^ (-(1 / θ)) := log_criticalScale θ σ
  have hU₀_le_logx : U₀ ≤ Real.log x := by
    rw [hlogx_eq]
    have hsub_pos : 0 < σ - 1 / 2 := sub_pos.mpr hσ_gt
    have hsub_le : σ - 1 / 2 ≤ U₀ ^ (-θ) := by
      linarith [hσ.2, min_le_right (1 / 4 : ℝ) (U₀ ^ (-θ))]
    have hrpow := Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le
      (show -(1 / θ) ≤ 0 by exact neg_nonpos.mpr (div_nonneg zero_le_one hθ0.le))
    have hcancel : (U₀ ^ (-θ)) ^ (-(1 / θ)) = U₀ := by
      rw [← Real.rpow_mul hU₀_pos.le]
      have hexp1 : -θ * -(1 / θ) = 1 := by field_simp [hθ0.ne']
      rw [hexp1, Real.rpow_one]
    rwa [hcancel] at hrpow
  have hexp_e_le_x : Real.exp (Real.exp 1) ≤ x := by
    calc Real.exp (Real.exp 1)
        ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (hU₀_gt_e.le.trans hU₀_le_logx)
      _ = x := Real.exp_log (zero_lt_one.trans hx_gt1)
  have hexp1_le_x : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans hexp_e_le_x
  have hlogx_gt_e : Real.exp 1 < Real.log x := hU₀_gt_e.trans_le hU₀_le_logx
  have hlogx_gt1 : 1 < Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hlogx_gt_e.le
  have hllx_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans_le hllx_ge1
  let m : ℝ := ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x)
  have hm_ge3 : 3 ≤ m := by
    have hlog_bound : Real.log (Real.log x) ≤ (Real.log x) ^ q / q :=
      log_le_rpow_div (zero_lt_one.trans hlogx_gt1) hq_pos
    have hpow_ge : 3 / (ε * q) ≤ (Real.log x) ^ q := by
      have hpos_base : 0 ≤ 3 / (ε * q) := by positivity
      calc 3 / (ε * q) = ((3 / (ε * q)) ^ (1 / q)) ^ q := by
            rw [← Real.rpow_mul hpos_base]
            have : (1 / q) * q = 1 := by field_simp [hq_pos.ne']
            rw [this, Real.rpow_one]
        _ ≤ (Real.log x) ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hpos_base _)
            (hU₀_gt_pow.le.trans hU₀_le_logx) hq_pos.le
    have hq_exp : (Real.log x) ^ (1 - θ) = (Real.log x) ^ q * (Real.log x) ^ q := by
      rw [← Real.rpow_add (zero_lt_one.trans hlogx_gt1)]
      congr 1; dsimp only [q]; ring
    have h1 : 3 ≤ ε * q * (Real.log x) ^ q := by
      have := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ ε * q by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have h2 : ε * q * (Real.log x) ^ q * Real.log (Real.log x) ≤
        ε * (Real.log x) ^ (1 - θ) := by
      calc ε * q * (Real.log x) ^ q * Real.log (Real.log x)
          ≤ ε * q * (Real.log x) ^ q * ((Real.log x) ^ q / q) :=
            mul_le_mul_of_nonneg_left hlog_bound (by positivity)
        _ = ε * ((Real.log x) ^ q * (Real.log x) ^ q) := by field_simp [hq_pos.ne']
        _ = ε * (Real.log x) ^ (1 - θ) := by rw [hq_exp]
    dsimp only [m]
    rw [le_div_iff₀ hllx_pos]
    calc 3 * Real.log (Real.log x) ≤ (ε * q * (Real.log x) ^ q) * Real.log (Real.log x) :=
          mul_le_mul_of_nonneg_right h1 hllx_pos.le
      _ ≤ ε * (Real.log x) ^ (1 - θ) := h2
  have hm_pos : 0 < m := by linarith
  have hset_eq : {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
        Filter.atTop (nhds L) ∧ ∃ y ≥ x, lam ≤ |L - partialSum f σ y ω|} =
      {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
        Filter.atTop (nhds L) ∧ ∃ y > x, lam ≤ |L - partialSum f σ y ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq,
      exists_y_gt_iff_ge f σ x _ ω (zero_le_one.trans hx_gt1.le) lam]
  rw [hset_eq]
  refine (lemma_maximal_inequality_rpow_of_three_le_tendsto hf hσ_gt hx_gt1.le hm_ge3 hlam).trans
    (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨_, heval_bound⟩ := heval ⟨hσ_gt, hσ_lt1⟩ (show 2 < m by linarith) hexp1_le_x
  have htail_eq :
      (∑' n : ℕ, if x < (n : ℝ) then
        (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * σ)) *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n else 0) =
      (∑' n : ℕ, if x < (n : ℝ) then
        (ArithmeticFunction.moebius n : ℝ) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) ^ (2 * σ) else 0) := by
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]; ring
    · rfl
  rw [htail_eq]
  have htail_nn : 0 ≤ ∑' n : ℕ, if x < (n : ℝ) then
      (ArithmeticFunction.moebius n : ℝ) ^ 2 *
        (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) ^ (2 * σ) else 0 := by
    refine tsum_nonneg fun n => ?_
    split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  let B_val : ℝ := (c₇ ^ m * m ^ (c₅ * m) / (σ - 1 / 2) ^ (c₈ * m)) *
    ((Real.log x) ^ (c₅ * m) / x ^ (2 * σ - 1))
  have hB_pos : 0 < B_val := by
    have : 0 < σ - 1 / 2 := sub_pos.mpr hσ_gt
    have : 0 < x := zero_lt_one.trans hx_gt1
    dsimp only [B_val]
    positivity
  have hstep1 : (64 : ℝ) ^ (2 * m) / lam ^ m *
      (∑' n : ℕ, if x < (n : ℝ) then
        (ArithmeticFunction.moebius n : ℝ) ^ 2 *
          (m - 1) ^ ArithmeticFunction.cardDistinctFactors n / (n : ℝ) ^ (2 * σ) else 0) ^ (m / 2) ≤
      (64 : ℝ) ^ (2 * m) / lam ^ m * B_val ^ (m / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow htail_nn heval_bound (by positivity)
  have hsub_rpow : σ - 1 / 2 = (Real.log x) ^ (-θ) := by
    rw [hlogx_eq, ← Real.rpow_mul (sub_pos.mpr hσ_gt).le]
    have : -(1 / θ) * -θ = 1 := by field_simp [hθ0.ne']
    rw [this, Real.rpow_one]
  have hsub_mul_logx : (σ - 1 / 2) * Real.log x = (Real.log x) ^ (1 - θ) := by
    rw [hsub_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add (zero_lt_one.trans hlogx_gt1)]
    congr 1; ring
  have hlog_sub_inv : Real.log ((σ - 1 / 2)⁻¹) = θ * Real.log (Real.log x) := by
    rw [hsub_rpow, ← Real.rpow_neg (zero_lt_one.trans hlogx_gt1).le, neg_neg,
      Real.log_rpow (zero_lt_one.trans hlogx_gt1)]
  have hm_le_rpow : m ≤ (Real.log x) ^ (1 - θ) := by
    dsimp only [m]
    rw [div_le_iff₀ hllx_pos]
    calc ε * (Real.log x) ^ (1 - θ) ≤ 1 * (Real.log x) ^ (1 - θ) :=
          mul_le_mul_of_nonneg_right hε_le1 (Real.rpow_nonneg (zero_lt_one.trans hlogx_gt1).le _)
      _ = (Real.log x) ^ (1 - θ) * 1 := by ring
      _ ≤ (Real.log x) ^ (1 - θ) * Real.log (Real.log x) :=
          mul_le_mul_of_nonneg_left hllx_ge1 (Real.rpow_nonneg (zero_lt_one.trans hlogx_gt1).le _)
  have hm_le_logx : m ≤ Real.log x := by
    refine hm_le_rpow.trans ?_
    exact Real.rpow_le_self_of_one_le hlogx_gt1.le (by linarith)
  have hlogm_le : Real.log m ≤ (1 - θ) * Real.log (Real.log x) := by
    calc Real.log m ≤ Real.log ((Real.log x) ^ (1 - θ)) := Real.log_le_log hm_pos hm_le_rpow
      _ = (1 - θ) * Real.log (Real.log x) :=
          Real.log_rpow (zero_lt_one.trans hlogx_gt1) (1 - θ)
  have hQ_eq : (64 : ℝ) ^ (2 * m) / lam ^ m * B_val ^ (m / 2) =
      Real.exp (m * Real.log lam⁻¹ + 2 * m * Real.log 64 +
        (m / 2) * (m * Real.log c₇ + c₅ * m * Real.log m +
          c₈ * m * Real.log ((σ - 1 / 2)⁻¹) + c₅ * m * Real.log (Real.log x) -
          (2 * σ - 1) * Real.log x)) := by
    have hpos_lhs : 0 < (64 : ℝ) ^ (2 * m) / lam ^ m * B_val ^ (m / 2) := by positivity
    rw [← Real.exp_log hpos_lhs]
    congr 1
    have hsub_pos : 0 < σ - 1 / 2 := sub_pos.mpr hσ_gt
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_rpow (by norm_num), Real.log_rpow hlam, Real.log_rpow hB_pos]
    dsimp only [B_val]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hc₇, Real.log_rpow hm_pos, Real.log_rpow hsub_pos,
      Real.log_rpow hlogx_pos, Real.log_rpow hx_pos, Real.log_inv lam, Real.log_inv (σ - 1 / 2)]
    ring
  have hm_sq_eq : m ^ 2 = ε ^ 2 * (Real.log x) ^ (2 - 2 * θ) / (Real.log (Real.log x)) ^ 2 := by
    dsimp only [m]
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((Real.log x) ^ (1 - θ)) 2,
      ← Real.rpow_mul (zero_lt_one.trans hlogx_gt1).le]
    congr 1; push_cast; ring_nf
  have hm_sq_llx : m ^ 2 * Real.log (Real.log x) =
      ε ^ 2 * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
    rw [hm_sq_eq]
    field_simp [hllx_pos.ne']
  have hquad_bound :
      2 * m * Real.log 64 + (m / 2) * (m * Real.log c₇ + c₅ * m * Real.log m +
        c₈ * m * Real.log ((σ - 1 / 2)⁻¹) + c₅ * m * Real.log (Real.log x) -
        (2 * σ - 1) * Real.log x) ≤
      -β * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
    have hstep_lin := hquad_lin ⟨hσ_gt, hσ_lt1⟩ hexp_e_le_x hm_ge3 hm_le_logx
    have ht1 : c₉ * m ^ 2 * Real.log m ≤
        c₉ * (1 - θ) * (m ^ 2 * Real.log (Real.log x)) := by
      calc c₉ * m ^ 2 * Real.log m ≤ c₉ * m ^ 2 * ((1 - θ) * Real.log (Real.log x)) := by gcongr
        _ = c₉ * (1 - θ) * (m ^ 2 * Real.log (Real.log x)) := by ring
    have ht2 : c₁₀ * m ^ 2 * Real.log ((σ - 1 / 2)⁻¹) =
        c₁₀ * θ * (m ^ 2 * Real.log (Real.log x)) := by
      rw [hlog_sub_inv]; ring
    have ht3 : c₁₁ * m * (σ - 1 / 2) * Real.log x =
        c₁₁ * ε * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
      calc c₁₁ * m * (σ - 1 / 2) * Real.log x
          = c₁₁ * m * ((σ - 1 / 2) * Real.log x) := by ring
        _ = c₁₁ * (ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x)) *
              (Real.log x) ^ (1 - θ) := by rw [hsub_mul_logx]
        _ = c₁₁ * ε * ((Real.log x) ^ (1 - θ) * (Real.log x) ^ (1 - θ)) /
              Real.log (Real.log x) := by ring
        _ = c₁₁ * ε * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
            rw [← Real.rpow_add (zero_lt_one.trans hlogx_gt1)]
            congr 1; ring_nf
    have hcomb : c₉ * m ^ 2 * Real.log m + c₉ * m ^ 2 * Real.log (Real.log x) +
        c₁₀ * m ^ 2 * Real.log ((σ - 1 / 2)⁻¹) - c₁₁ * m * (σ - 1 / 2) * Real.log x ≤
        (ε ^ 2 * A - ε * c₁₁) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
      have hA_eq : A * (m ^ 2 * Real.log (Real.log x)) =
          (c₉ * (1 - θ) + c₉ + c₁₀ * θ) * (m ^ 2 * Real.log (Real.log x)) := rfl
      have hsub1 : c₉ * m ^ 2 * Real.log m + c₉ * m ^ 2 * Real.log (Real.log x) +
          c₁₀ * m ^ 2 * Real.log ((σ - 1 / 2)⁻¹) - c₁₁ * m * (σ - 1 / 2) * Real.log x ≤
          A * (m ^ 2 * Real.log (Real.log x)) -
          c₁₁ * ε * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
        rw [hA_eq]; linarith
      refine hsub1.trans_eq ?_
      rw [hm_sq_llx]; ring
    have heps_quad : ε ^ 2 * A - ε * c₁₁ ≤ -β := by
      have hεA : ε * A ≤ c₁₁ / 2 :=
        (mul_le_mul_of_nonneg_right hε_le_half hA.le).trans_eq (by field_simp [hA.ne'])
      calc ε ^ 2 * A - ε * c₁₁ = ε * (ε * A - c₁₁) := by ring
        _ ≤ ε * (c₁₁ / 2 - c₁₁) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ = -β := by dsimp only [β]; ring
    have hfac_nn : 0 ≤ (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by positivity
    calc 2 * m * Real.log 64 + (m / 2) * (m * Real.log c₇ + c₅ * m * Real.log m +
          c₈ * m * Real.log ((σ - 1 / 2)⁻¹) + c₅ * m * Real.log (Real.log x) -
          (2 * σ - 1) * Real.log x)
        ≤ (ε ^ 2 * A - ε * c₁₁) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) :=
          hstep_lin.trans hcomb
      _ = (ε ^ 2 * A - ε * c₁₁) *
            ((Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x)) := by ring
      _ ≤ (-β) * ((Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_right heps_quad hfac_nn
      _ = -β * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by ring
  refine hstep1.trans ?_
  rw [hQ_eq]
  refine Real.exp_le_exp.mpr ?_
  have hlam_term : m * Real.log lam⁻¹ =
      Real.log lam⁻¹ * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) := by
    dsimp only [m]; ring
  linarith

/-- **Lemma 4.1** (`sign_changes_III_revision.tex`, Section 4): for any `\lambda > 0` and
`\theta \in (0, 1)`, there exist `\sigma_0 \in (1/2, 1)`, `\varepsilon > 0`, and `\beta > 0`
such that uniformly for all `\sigma \in (1/2, \sigma_0]` and `x = \exp((\sigma - 1/2)^{-1/\theta})`,
`\mathbb{P}(\sup_{y \ge x} |\sum_{n > y} f(n) n^{-\sigma}| \ge \lambda) \le
\exp(-\beta (\log x)^{2-2\theta}/\log\log x + (\log \lambda^{-1})\varepsilon
(\log x)^{1-\theta}/\log\log x)`. -/
theorem lemma_estimate_for_the_sup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {lam : ℝ} (hlam : 0 < lam) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ₀ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ ε > 0, ∃ β > 0,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ →
        let x := criticalScale θ σ
        μ {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
            Filter.atTop (nhds L) ∧
            ∃ y ≥ x, lam ≤ |L - partialSum f σ y ω|} ≤
          ENNReal.ofReal (Real.exp (-β * (Real.log x) ^ (2 - 2 * θ) /
              Real.log (Real.log x) +
            Real.log lam⁻¹ * ε * (Real.log x) ^ (1 - θ) /
              Real.log (Real.log x))) := by
  obtain ⟨σ₀, hσ₀, ε, hε, β, hβ, hunif⟩ := lemma_estimate_for_the_sup_uniform hf hθ0 hθ1
  exact ⟨σ₀, hσ₀, ε, hε, β, hβ, fun hσ => hunif hσ hlam⟩

end Lemma41

section MainTheorem

/-- **Theorem 1.1** (`sign_changes_III_revision.tex`, Section 1.1): let `f` be a Rademacher random
multiplicative function, `\delta > 0`, and `\theta \in (0, 1)`. Then there exists
`\sigma_0 \in (1/2, 1]` such that for all `1/2 < \sigma \le \sigma_0` and
`x = \exp((\sigma - 1/2)^{-1/\theta})`, the probability that the weighted partial sums
`\sum_{n \le y} f(n) n^{-\sigma}` are strictly positive for all `y > x` is at least
`1 - \exp(-\frac{1}{2\theta} \frac{(\log x)^{2-2\theta}}{(\log\log x)^{1+2\delta}})`. -/
theorem theorem_principal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ₀ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ →
        let x := criticalScale θ σ
        ENNReal.ofReal (1 - Real.exp (-(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            (Real.log (Real.log x)) ^ (1 + 2 * δ))) ≤
          μ {ω | ∀ y : ℝ, x < y → 0 < partialSum f σ y ω} := by
  obtain ⟨σ₁, hσ₁, hA_compl⟩ := euler_product_probability_half_delta_compl hf hδ hθ0 hθ1
  obtain ⟨σ₂, hσ₂, ε, hε, β, hβ, hB_sup⟩ := lemma_estimate_for_the_sup_uniform hf hθ0 hθ1
  let a₁ : ℝ := 2 - 2 * θ
  let b₁ : ℝ := 1 + 2 * δ
  let M₁ : ℝ := 2 * θ * Real.log 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  have hb₁ : 0 < b₁ := by dsimp only [b₁]; linarith
  have hM₁ : 0 < M₁ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [M₁]; positivity
  let B₁ : ℝ := (M₁ * ((a₁ / (2 * b₁)) ^ (-b₁))) ^ (1 / (a₁ / 2))
  let B₃ : ℝ := (4 * ε * Real.log 2 / β) ^ (1 / (1 - θ))
  let U₂ : ℝ := max (Real.exp 1)
    (max B₁
      (max B₃
        (max (Real.exp ((2 * ε / β) ^ (1 / (δ / 2))))
          (Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))))))) + 1
  have hU₂_gt_e : Real.exp 1 < U₂ := by
    have : Real.exp 1 ≤ max (Real.exp 1)
        (max B₁ (max B₃ (max (Real.exp ((2 * ε / β) ^ (1 / (δ / 2))))
          (Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))))))) := le_max_left _ _
    dsimp only [U₂]; linarith
  have hU₂_gt_B₁ : B₁ < U₂ := by
    have : B₁ ≤ max (Real.exp 1)
        (max B₁ (max B₃ (max (Real.exp ((2 * ε / β) ^ (1 / (δ / 2))))
          (Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))))))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [U₂]; linarith
  have hU₂_gt_B₃ : B₃ < U₂ := by
    have : B₃ ≤ max (Real.exp 1)
        (max B₁ (max B₃ (max (Real.exp ((2 * ε / β) ^ (1 / (δ / 2))))
          (Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))))))) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    dsimp only [U₂]; linarith
  have hU₂_gt_eps : Real.exp ((2 * ε / β) ^ (1 / (δ / 2))) < U₂ := by
    have : Real.exp ((2 * ε / β) ^ (1 / (δ / 2))) ≤ max (Real.exp 1)
        (max B₁ (max B₃ (max (Real.exp ((2 * ε / β) ^ (1 / (δ / 2))))
          (Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))))))) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    dsimp only [U₂]; linarith
  have hU₂_gt_3 : Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))) < U₂ := by
    have : Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))) ≤ max (Real.exp 1)
        (max B₁ (max B₃ (max (Real.exp ((2 * ε / β) ^ (1 / (δ / 2))))
          (Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ))))))) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    dsimp only [U₂]; linarith
  have hU₂_pos : 0 < U₂ := (Real.exp_pos 1).trans hU₂_gt_e
  let σ₀ : ℝ := min (min σ₁ σ₂) (1 / 2 + U₂ ^ (-θ))
  have hσ₀_gt : 1 / 2 < σ₀ := by
    refine lt_min (lt_min hσ₁.1 hσ₂.1) ?_
    linarith [Real.rpow_pos_of_pos hU₂_pos (-θ)]
  have hσ₀_le1 : σ₀ ≤ 1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans hσ₁.2.le)
  refine ⟨σ₀, ⟨hσ₀_gt, hσ₀_le1⟩, ?_⟩
  intro σ hσ
  dsimp only
  set x : ℝ := criticalScale θ σ
  have hσ_gt : 1 / 2 < σ := hσ.1
  have hσ_le_σ₁ : σ ≤ σ₁ := hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ_le_σ₂ : σ ≤ σ₂ := hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx_gt1 : 1 < x := one_lt_criticalScale hσ_gt
  have hlogx_eq : Real.log x = (σ - 1 / 2) ^ (-(1 / θ)) := log_criticalScale θ σ
  have hU₂_le_logx : U₂ ≤ Real.log x := by
    rw [hlogx_eq]
    have hsub_pos : 0 < σ - 1 / 2 := sub_pos.mpr hσ_gt
    have hsub_le : σ - 1 / 2 ≤ U₂ ^ (-θ) := by
      linarith [hσ.2, min_le_right (min σ₁ σ₂) (1 / 2 + U₂ ^ (-θ))]
    have hrpow := Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le
      (show -(1 / θ) ≤ 0 by exact neg_nonpos.mpr (div_nonneg zero_le_one hθ0.le))
    have hcancel : (U₂ ^ (-θ)) ^ (-(1 / θ)) = U₂ := by
      rw [← Real.rpow_mul hU₂_pos.le]
      have : -θ * -(1 / θ) = 1 := by field_simp [hθ0.ne']
      rw [this, Real.rpow_one]
    rwa [hcancel] at hrpow
  have hlogx_gt_e : Real.exp 1 < Real.log x := hU₂_gt_e.trans_le hU₂_le_logx
  have hlogx_gt1 : 1 < Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hlogx_gt_e.le
  have hllx_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans_le hllx_ge1
  let E_scale : ℝ := (1 / 2) * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ (δ / 2)
  let lam : ℝ := (1 / 2) * Real.exp (-E_scale)
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let A_ev : Set Ω := {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
    Filter.atTop (nhds L) ∧ Real.exp (-E_scale) ≤ L}
  let Bc_ev : Set Ω := {ω | ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => partialSum f σ N ω)
    Filter.atTop (nhds L) ∧ ∃ y ≥ x, lam ≤ |L - partialSum f σ y ω|}
  let P_ev : Set Ω := {ω | ∀ y : ℝ, x < y → 0 < partialSum f σ y ω}
  have hP_compl : P_evᶜ ⊆ A_evᶜ ∪ Bc_ev := by
    intro ω hω
    by_cases hA : ω ∈ A_ev
    · right
      obtain ⟨L, hL, hL_ge⟩ := hA
      refine ⟨L, hL, ?_⟩
      by_contra hnot
      push Not at hnot
      apply hω
      intro y hyx
      have hdiff : |L - partialSum f σ y ω| < lam := hnot y hyx.le
      have hlam2 : 2 * lam = Real.exp (-E_scale) := by dsimp only [lam]; ring
      linarith [(abs_lt.mp hdiff).2]
    · left
      exact hA
  have hlog_lam_inv : Real.log lam⁻¹ = Real.log 2 + E_scale := by
    dsimp only [lam]
    rw [mul_inv, Real.log_mul (by norm_num) (by positivity), one_div, inv_inv, Real.log_inv,
      Real.log_exp]
    ring
  have hB3_pow : 4 * ε * Real.log 2 / β ≤ (Real.log x) ^ (1 - θ) := by
    have hbase_nn : 0 ≤ 4 * ε * Real.log 2 / β := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    calc 4 * ε * Real.log 2 / β = (B₃) ^ (1 - θ) := by
          dsimp only [B₃]
          rw [← Real.rpow_mul hbase_nn]
          have : (1 / (1 - θ)) * (1 - θ) = 1 := by field_simp [h1θ.ne']
          rw [this, Real.rpow_one]
      _ ≤ (Real.log x) ^ (1 - θ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
            (hU₂_gt_B₃.le.trans hU₂_le_logx) h1θ.le
  have hllx_delta : 2 * ε / β ≤ (Real.log (Real.log x)) ^ (δ / 2) := by
    have hllx_ge : (2 * ε / β) ^ (1 / (δ / 2)) ≤ Real.log (Real.log x) := by
      calc (2 * ε / β) ^ (1 / (δ / 2)) = Real.log (Real.exp ((2 * ε / β) ^ (1 / (δ / 2)))) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (Real.log x) :=
            Real.log_le_log (Real.exp_pos _) (hU₂_gt_eps.le.trans hU₂_le_logx)
    calc 2 * ε / β = ((2 * ε / β) ^ (1 / (δ / 2))) ^ (δ / 2) := by
          rw [← Real.rpow_mul (by positivity)]
          have : (1 / (δ / 2)) * (δ / 2) = 1 := by field_simp [hδ.ne']
          rw [this, Real.rpow_one]
      _ ≤ (Real.log (Real.log x)) ^ (δ / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hllx_ge (by positivity)
  have hllx_2delta : 3 / (θ * β) ≤ (Real.log (Real.log x)) ^ (2 * δ) := by
    have hllx_ge : (3 / (θ * β)) ^ (1 / (2 * δ)) ≤ Real.log (Real.log x) := by
      calc (3 / (θ * β)) ^ (1 / (2 * δ)) =
            Real.log (Real.exp ((3 / (θ * β)) ^ (1 / (2 * δ)))) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.log x) :=
            Real.log_le_log (Real.exp_pos _) (hU₂_gt_3.le.trans hU₂_le_logx)
    calc 3 / (θ * β) = ((3 / (θ * β)) ^ (1 / (2 * δ))) ^ (2 * δ) := by
          rw [← Real.rpow_mul (by positivity)]
          have : (1 / (2 * δ)) * (2 * δ) = 1 := by field_simp [hδ.ne']
          rw [this, Real.rpow_one]
      _ ≤ (Real.log (Real.log x)) ^ (2 * δ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hllx_ge (by positivity)
  have h_term1 : Real.log 2 * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) ≤
      (β / 4) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
    have h1 : ε * Real.log 2 ≤ (β / 4) * (Real.log x) ^ (1 - θ) := by
      have := mul_le_mul_of_nonneg_left hB3_pow (show 0 ≤ β / 4 by positivity)
      have hcancel : (β / 4) * (4 * ε * Real.log 2 / β) = ε * Real.log 2 := by
        field_simp [hβ.ne']
      rwa [hcancel] at this
    have h2 : Real.log 2 * ε * (Real.log x) ^ (1 - θ) ≤
        (β / 4) * (Real.log x) ^ (2 - 2 * θ) := by
      calc Real.log 2 * ε * (Real.log x) ^ (1 - θ)
          = (ε * Real.log 2) * (Real.log x) ^ (1 - θ) := by ring
        _ ≤ ((β / 4) * (Real.log x) ^ (1 - θ)) * (Real.log x) ^ (1 - θ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (zero_lt_one.trans hlogx_gt1).le _)
        _ = (β / 4) * ((Real.log x) ^ (1 - θ) * (Real.log x) ^ (1 - θ)) := by ring
        _ = (β / 4) * (Real.log x) ^ (2 - 2 * θ) := by
            rw [← Real.rpow_add (zero_lt_one.trans hlogx_gt1)]
            congr 1; ring_nf
    exact div_le_div_of_nonneg_right h2 hllx_pos.le
  have h_term2 : E_scale * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) ≤
      (β / 4) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
    have hrew : E_scale * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) =
        ((ε / 2) / (Real.log (Real.log x)) ^ (δ / 2)) *
          ((Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x)) := by
      dsimp only [E_scale]
      have hpow_add : (Real.log x) ^ (1 - θ) * (Real.log x) ^ (1 - θ) =
          (Real.log x) ^ (2 - 2 * θ) := by
        rw [← Real.rpow_add (zero_lt_one.trans hlogx_gt1)]
        congr 1; ring_nf
      calc (1 / 2) * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ (δ / 2) * ε *
            (Real.log x) ^ (1 - θ) / Real.log (Real.log x)
          = ((ε / 2) / (Real.log (Real.log x)) ^ (δ / 2)) *
            (((Real.log x) ^ (1 - θ) * (Real.log x) ^ (1 - θ)) / Real.log (Real.log x)) := by
            ring
        _ = ((ε / 2) / (Real.log (Real.log x)) ^ (δ / 2)) *
            ((Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x)) := by rw [hpow_add]
    rw [hrew]
    have hcoeff : (ε / 2) / (Real.log (Real.log x)) ^ (δ / 2) ≤ β / 4 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hllx_pos (δ / 2))]
      have := mul_le_mul_of_nonneg_left hllx_delta (show 0 ≤ β / 4 by positivity)
      have hcancel : (β / 4) * (2 * ε / β) = ε / 2 := by
        field_simp [hβ.ne']; norm_num
      rwa [hcancel] at this
    calc ((ε / 2) / (Real.log (Real.log x)) ^ (δ / 2)) *
          ((Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x))
        ≤ (β / 4) * ((Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (β / 4) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by ring
  let T : ℝ := (1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
    (Real.log (Real.log x)) ^ (1 + 2 * δ)
  have hT_ge_log2 : Real.log 2 ≤ T := by
    have hM1_le := rpow_div_log_rpow_ge hlogx_gt1 ha₁ hb₁ hM₁
      (hU₂_gt_B₁.le.trans hU₂_le_logx)
    dsimp only [M₁, a₁, b₁, T] at hM1_le ⊢
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hllx_pos _)] at hM1_le ⊢
    have hmul := mul_le_mul_of_nonneg_left hM1_le (show 0 ≤ (2 * θ)⁻¹ by positivity)
    have hcancel : (2 * θ)⁻¹ * (2 * θ * Real.log 2 * (Real.log (Real.log x)) ^ (1 + 2 * δ)) =
        Real.log 2 * (Real.log (Real.log x)) ^ (1 + 2 * δ) := by field_simp [hθ0.ne']
    rw [hcancel] at hmul
    calc Real.log 2 * (Real.log (Real.log x)) ^ (1 + 2 * δ)
        ≤ (2 * θ)⁻¹ * (Real.log x) ^ (2 - 2 * θ) := hmul
      _ = 1 / (2 * θ) * (Real.log x) ^ (2 - 2 * θ) := by ring
  have h3T_le_beta : 3 * T ≤ (β / 2) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
    dsimp only [T]
    have hpow_split : (Real.log (Real.log x)) ^ (1 + 2 * δ) =
        Real.log (Real.log x) * (Real.log (Real.log x)) ^ (2 * δ) := by
      rw [Real.rpow_add hllx_pos, Real.rpow_one]
    rw [hpow_split]
    have hnum_nn : 0 ≤ (Real.log x) ^ (2 - 2 * θ) := by positivity
    calc 3 * ((1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
          (Real.log (Real.log x) * (Real.log (Real.log x)) ^ (2 * δ)))
        = (3 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
          (Real.log (Real.log x) * (Real.log (Real.log x)) ^ (2 * δ)) := by ring
      _ ≤ (3 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
          (Real.log (Real.log x) * (3 / (θ * β))) := by gcongr
      _ = (β / 2) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by
          field_simp [hθ0.ne', hβ.ne']
  have hB_le : μ Bc_ev ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-T)) := by
    refine (hB_sup ⟨hσ_gt, hσ_le_σ₂⟩ hlam_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have harg : -β * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) +
        Real.log lam⁻¹ * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) ≤
        -T - Real.log 2 := by
      rw [hlog_lam_inv]
      have hsplit : (Real.log 2 + E_scale) * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) =
          Real.log 2 * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) +
          E_scale * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x) := by ring
      have hneg_div : -β * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) =
          -(β * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x)) := by ring
      have hhalf : (β / 4) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) +
          (β / 4) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) =
          (β / 2) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by ring
      have hfull : (β / 2) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) +
          (β / 2) * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) =
          β * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) := by ring
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [hneg_div, hsplit]
      linarith
    calc Real.exp (-β * (Real.log x) ^ (2 - 2 * θ) / Real.log (Real.log x) +
          Real.log lam⁻¹ * ε * (Real.log x) ^ (1 - θ) / Real.log (Real.log x))
        ≤ Real.exp (-T - Real.log 2) := Real.exp_le_exp.mpr harg
      _ = Real.exp (-T) * (Real.exp (Real.log 2))⁻¹ := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log 2)]
      _ = (1 / 2) * Real.exp (-T) := by
          rw [Real.exp_log (by norm_num)]; ring
  have hA_le : μ (A_evᶜ) ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-T)) := by
    dsimp only [A_ev, E_scale]
    have hneg_eq : -(1 / 2 * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ (δ / 2)) =
        -(1 / 2) * (Real.log x) ^ (1 - θ) / (Real.log (Real.log x)) ^ (δ / 2) := by ring
    simp_rw [hneg_eq]
    refine (hA_compl ⟨hσ_gt, hσ_le_σ₁⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    have harg : -2 * T ≤ -T - Real.log 2 := by linarith
    calc Real.exp (-2 * T) ≤ Real.exp (-T - Real.log 2) := Real.exp_le_exp.mpr harg
      _ = (1 / 2) * Real.exp (-T) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
          ring
  have hP_compl_le : μ (P_evᶜ) ≤ ENNReal.ofReal (Real.exp (-T)) := by
    calc μ (P_evᶜ) ≤ μ (A_evᶜ ∪ Bc_ev) := measure_mono hP_compl
      _ ≤ μ (A_evᶜ) + μ Bc_ev := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-T)) + ENNReal.ofReal ((1 / 2) * Real.exp (-T)) :=
          add_le_add hA_le hB_le
      _ = ENNReal.ofReal (Real.exp (-T)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hnegT : -(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
      (Real.log (Real.log x)) ^ (1 + 2 * δ) = -T := by
    dsimp only [T]; ring
  rw [hnegT, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  have huniv : (1 : ℝ≥0∞) ≤ μ P_ev + μ (P_evᶜ) := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self P_ev]
    exact measure_union_le P_ev (P_evᶜ)
  exact tsub_le_iff_right.mpr (huniv.trans (add_le_add_right hP_compl_le (μ P_ev)))

/-- **Corollary 1.1**: for `\delta > 0` and `\theta \in (0, 1)`, with `\sigma_0` and
`x = \exp((\sigma - 1/2)^{-1/\theta})` as in Theorem 1.1, the probability that the weighted
partial sum `\sum_{n \le y} f(n) n^{-\sigma}` is negative for some `y > x` is at most
`\exp(-\frac{1}{2\theta} \frac{(\log x)^{2-2\theta}}{(\log\log x)^{1+2\delta}})`. -/
theorem corollary_principal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} (hf : IsRademacherRMF μ f)
    {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ₀ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ →
        let x := criticalScale θ σ
        μ {ω | ∃ y : ℝ, x < y ∧ partialSum f σ y ω < 0} ≤
          ENNReal.ofReal (Real.exp (-(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
            (Real.log (Real.log x)) ^ (1 + 2 * δ))) := by
  obtain ⟨σ₀, hσ₀, hmain⟩ := theorem_principal hf hδ hθ0 hθ1
  refine ⟨σ₀, hσ₀, fun {σ} hσ => ?_⟩
  dsimp only
  set x : ℝ := criticalScale θ σ
  let P_ev : Set Ω := {ω | ∀ y : ℝ, x < y → 0 < partialSum f σ y ω}
  let N_ev : Set Ω := {ω | ∃ y : ℝ, x < y ∧ partialSum f σ y ω < 0}
  let r : ℝ := Real.exp (-(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
    (Real.log (Real.log x)) ^ (1 + 2 * δ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hlogx_gt1 : 1 < Real.log x := by
    rw [log_criticalScale]
    have hsub_pos : 0 < σ - 1 / 2 := sub_pos.mpr hσ.1
    have hsub_lt1 : σ - 1 / 2 < 1 := by linarith [hσ.2, hσ₀.2]
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hsub_pos hsub_lt1
      (neg_neg_of_pos (div_pos zero_lt_one hθ0))
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
        (Real.log (Real.log x)) ^ (1 + 2 * δ) := by positivity
    have hneg : -(1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
        (Real.log (Real.log x)) ^ (1 + 2 * δ) =
        -((1 / (2 * θ)) * (Real.log x) ^ (2 - 2 * θ) /
          (Real.log (Real.log x)) ^ (1 + 2 * δ)) := by ring
    linarith
  have hP_meas : MeasurableSet P_ev := by
    have hP_eq : P_ev = ⋂ N : ℕ, ⋂ (_ : ⌊x⌋₊ ≤ N),
        {ω | 0 < ∑ n ∈ Finset.Icc 1 N, f n ω / (n : ℝ) ^ σ} := by
      ext ω
      simp only [P_ev, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hall N hN
        rcases eq_or_lt_of_le hN with rfl | hlt
        · let y₀ : ℝ := (x + ((⌊x⌋₊ + 1 : ℕ) : ℝ)) / 2
          have hx_nn : 0 ≤ x := (one_le_criticalScale hσ.1).trans' zero_le_one
          have hlt_succ : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
            push_cast
            exact Nat.lt_floor_add_one x
          have hy₀_gt : x < y₀ := by dsimp only [y₀]; linarith
          have hy₀_lt : y₀ < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by dsimp only [y₀]; linarith
          have hfl : ⌊y₀⌋₊ = ⌊x⌋₊ := by
            rw [Nat.floor_eq_iff (hx_nn.trans hy₀_gt.le)]
            refine ⟨(Nat.floor_le hx_nn).trans hy₀_gt.le, ?_⟩
            push_cast at hy₀_lt
            exact hy₀_lt
          have hpos := hall y₀ hy₀_gt
          simpa only [partialSum_def, hfl] using hpos
        · have hy_gt : x < (N : ℝ) := by
            have h1 : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
              push_cast
              exact Nat.lt_floor_add_one x
            have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlt
            linarith
          have hpos := hall (N : ℝ) hy_gt
          simpa only [partialSum_def, Nat.floor_natCast] using hpos
      · intro hN y hyx
        rw [partialSum_def]
        exact hN ⌊y⌋₊ (Nat.floor_le_floor hyx.le)
    rw [hP_eq]
    refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt measurable_const
      (Finset.measurable_sum (Finset.Icc 1 N) fun n _ => (hf.measurable n).div_const _)
  have hN_sub : N_ev ⊆ P_evᶜ := by
    rintro ω ⟨y, hyx, hy_neg⟩ hP_mem
    have hy_pos := hP_mem y hyx
    linarith
  calc μ N_ev ≤ μ (P_evᶜ) := measure_mono hN_sub
    _ = 1 - μ P_ev := prob_compl_eq_one_sub hP_meas
    _ ≤ 1 - ENNReal.ofReal (1 - r) := tsub_le_tsub_left (hmain hσ) 1
    _ = ENNReal.ofReal r := by
        rw [ENNReal.ofReal_sub 1 hr_pos.le, ENNReal.ofReal_one]
        exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.mpr hr_le1)

/-- Non-vacuity witness for Theorem 1.1 on the canonical product space
`CanonicalRademacherSpace` equipped with `canonicalRademacherMeasure` and
`canonicalRademacherRMF` at `\delta = 1` and `\theta = 1 / 2`. -/
theorem canonical_theorem_principal_nonvacuous :
    ∃ σ₀ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      ∀ {σ : ℝ}, σ ∈ Set.Ioc (1 / 2 : ℝ) σ₀ →
        let x := criticalScale (1 / 2) σ
        ENNReal.ofReal (1 - Real.exp (-(1 / (2 * (1 / 2 : ℝ))) *
            (Real.log x) ^ (2 - 2 * (1 / 2 : ℝ)) /
            (Real.log (Real.log x)) ^ (1 + 2 * (1 : ℝ)))) ≤
          canonicalRademacherMeasure
            {ω | ∀ y : ℝ, x < y → 0 < partialSum canonicalRademacherRMF σ y ω} := by
  let _ : IsProbabilityMeasure canonicalRademacherMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  exact theorem_principal isRademacherRMF_canonical zero_lt_one (by norm_num) (by norm_num)

end MainTheorem

end Papers.arxiv_2408_15589
end
