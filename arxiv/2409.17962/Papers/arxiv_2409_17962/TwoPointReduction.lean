module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Kleer, Johan S. H. van Leeuwaarden,
   Bas Verseveldt, "Distribution-free expectation operators for robust pricing and stocking with
   heavy-tailed demand", arXiv:2409.17962, https://arxiv.org/abs/2409.17962. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17962.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope

/-!
# Two-Point Reduction Framework

This module formalizes Section 2 of Kleer, van Leeuwaarden, and Verseveldt (`arXiv:2409.17962`):

- Normalization of dispersion functions (`prop:zero`): translating `φ` by a supporting affine
  function at `μ` yields a normalized dispersion function `IsNormalizedPhi μ φbar` preserving
  mean-dispersion ambiguity sets.
- Monotonicity and superlinearity of the two-point dispersion functional `f(v₁, v₂)`
  (`prop:f_incr`), and existence, strict monotonicity, and boundary limits of the feasible
  two-point curve `v₂(v₁)` (`prop:two_point`).
- General two-point reduction theorem (`thm:reduction_2pt`) via conditional Jensen inequalities on
  `(-∞, t)` and `[t, ∞)` and `IsCondObjective`.

## Main declarations

- `Papers.arxiv_2409_17962.exists_normalized_of_isAssPhi`
- `Papers.arxiv_2409_17962.twoPointDispersion_strictMonoOn_right`,
  `Papers.arxiv_2409_17962.hasDerivAt_twoPointDispersion_right`,
  `Papers.arxiv_2409_17962.deriv_twoPointDispersion_right_pos`,
  `Papers.arxiv_2409_17962.tendsto_twoPointDispersion_atTop`
- `Papers.arxiv_2409_17962.twoPointRight`,
  `Papers.arxiv_2409_17962.twoPointRight_def`,
  `Papers.arxiv_2409_17962.existsUnique_twoPoint_right`,
  `Papers.arxiv_2409_17962.twoPointRight_strictMonoOn`,
  `Papers.arxiv_2409_17962.tendsto_twoPointRight_nhdsLT`,
  `Papers.arxiv_2409_17962.tendsto_twoPointRight_atBot`,
  `Papers.arxiv_2409_17962.twoPointRight_continuousOn`
- `Papers.arxiv_2409_17962.ratio_mu_le_twoPointRatio_of_monotone`,
  `Papers.arxiv_2409_17962.jensen_boundary_zero_weight`,
  `Papers.arxiv_2409_17962.jensen_positive_weights_reduction`,
  `Papers.arxiv_2409_17962.exists_twoPoint_ge_fractionalObjective`,
  `Papers.arxiv_2409_17962.sSup_fractionalObjective_eq_sSup_twoPointRatio`,
  `Papers.arxiv_2409_17962.thm_reduction_2pt_erratum_counterexample`

## Source correspondence

- `TwoPointReduction.tex`:
  - Proposition `\ref{prop:zero}` (`L52`): `exists_normalized_of_isAssPhi`
  - Proposition `\ref{prop:f_incr}` (`L96`): `twoPointDispersion_strictMonoOn_right`,
    `deriv_twoPointDispersion_right_pos`, `tendsto_twoPointDispersion_atTop`
  - Proposition `\ref{prop:two_point}` (`L122`): `existsUnique_twoPoint_right`,
    `existsUnique_twoPoint_of_isNormalizedPhi`, `twoPointRight`, `twoPointRight_strictMonoOn`,
    `tendsto_twoPointRight_nhdsLT`
  - Theorem `\ref{thm:reduction_2pt}` (`L152-155, L186-196`):
    `exists_twoPoint_ge_fractionalObjective`, `sSup_fractionalObjective_eq_sSup_twoPointRatio`,
    `thm_reduction_2pt_erratum_counterexample`

## Formalization Notes

1. `TwoPointReduction.tex:152-155, 186-196` (`\ref{thm:reduction_2pt}`): the Jensen step in lines
   152-155 infers `E[ψ_u(X)] / E[ψ_l(X)] ≤ E[ψ_u(Y)] / E[ψ_l(Y)]` from `E[ψ_u(X)] ≤ E[ψ_u(Y)]`
   and `E[ψ_l(X)] ≥ E[ψ_l(Y)]`, which requires either `ψ_u ≥ 0` (with `ψ_l > 0`) or `ψ_l` affine
   on each of `(-∞, t)` and `[t, ∞)` (along with positive denominators and `BddAbove` for `sSup`).
   Without this condition (`h_sign`), Theorem `\ref{thm:reduction_2pt}` is refuted under all
   standing and explicit hypotheses in `thm_reduction_2pt_erratum_counterexample` and repaired via
   `h_sign` in `exists_twoPoint_ge_fractionalObjective` and
   `sSup_fractionalObjective_eq_sSup_twoPointRatio`.
2. Typographical note: `TwoPointReduction.tex:122` prints Assumption `\ref{ass:psi}` where
   Assumption `\ref{ass:phi}` and normalization from Proposition `\ref{prop:zero}` are meant.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2409_17962

/-! ### Auxiliary lemmas on `IsAssPhi`, limits, and conditional probability -/

/-- Continuity of any dispersion function satisfying `IsAssPhi`. -/
theorem IsAssPhi.continuous {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) : Continuous φ := by
  rw [IsAssPhi_def] at hφ
  exact continuousOn_univ.mp (hφ.1.convexOn.continuousOn isOpen_univ)

/-- Strict positivity away from `μ` for normalized dispersion functions. -/
theorem IsNormalizedPhi.pos_of_ne {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsNormalizedPhi μ φ) {x : ℝ}
    (hx : x ≠ μ) : 0 < φ x := by
  rw [IsNormalizedPhi_def, IsAssPhi_def] at hφ
  have hmid := hφ.1.1.2 (mem_univ x) (mem_univ μ) hx (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hnn : 0 ≤ φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • μ) := hφ.2.2 _
  have h0 : 0 ≤ φ x := hφ.2.2 x
  have hm : φ μ = 0 := hφ.2.1
  simp only [smul_eq_mul, hm, mul_zero, add_zero] at hmid hnn
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · linarith
  · exact hpos

/-- For `IsAssPhi μ φ`, `φ x / x → +∞` as `x → +∞`. -/
theorem IsAssPhi.tendsto_div_atTop {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    Tendsto (fun x : ℝ ↦ φ x / x) atTop atTop := by
  rw [IsAssPhi_def] at hφ
  have hconv := hφ.1.convexOn
  have hcocomp : Tendsto (fun x : ℝ ↦ |φ x / x|) atTop atTop :=
    hφ.2.2.comp (tendsto_id.mono_left (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right))
  have h_lower : ∀ x : ℝ, 1 < x → (φ 1 - φ 0) + min 0 (φ 0) ≤ φ x / x := by
    intro x hx
    have hslope : (φ 1 - φ 0) / (1 - 0) ≤ (φ x - φ 0) / (x - 0) :=
      hconv.secant_mono (mem_univ 0) (mem_univ 1) (mem_univ x) one_ne_zero
        (zero_lt_one.trans hx).ne' hx.le
    simp only [sub_zero, div_one] at hslope
    rw [sub_div] at hslope
    have h0x : min 0 (φ 0) ≤ φ 0 / x := by
      rcases le_or_gt (φ 0) 0 with hle | hgt
      · rw [min_eq_right hle]
        have hxpos : (0 : ℝ) < x := zero_lt_one.trans hx
        refine (le_div_iff₀ hxpos).mpr ?_
        rw [← sub_nonneg]
        calc (0 : ℝ) ≤ (x - 1) * (-φ 0) := mul_nonneg (by linarith) (neg_nonneg.mpr hle)
          _ = φ 0 - φ 0 * x := by ring
      · rw [min_eq_left hgt.le]
        exact div_nonneg hgt.le (zero_le_one.trans hx.le)
    linarith
  rw [tendsto_atTop_atTop] at hcocomp ⊢
  intro b
  obtain ⟨N₁, hN₁⟩ := hcocomp (max b (|((φ 1 - φ 0) + min 0 (φ 0))| + 1))
  refine ⟨max N₁ 2, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right N₁ 2]
  have hxN : N₁ ≤ x := (le_max_left N₁ 2).trans hx
  have h1 := hN₁ x hxN
  have h2 := h_lower x hx1
  rcases abs_cases (φ x / x) with ⟨habs, _⟩ | ⟨habs, _⟩
  · exact le_trans (le_max_left _ _) (habs ▸ h1)
  · exfalso
    have h3 : |((φ 1 - φ 0) + min 0 (φ 0))| + 1 ≤ -(φ x / x) :=
      (le_max_right b _).trans (habs ▸ h1)
    have h4 : -|((φ 1 - φ 0) + min 0 (φ 0))| ≤ (φ 1 - φ 0) + min 0 (φ 0) := neg_abs_le _
    linarith

/-- For `IsAssPhi μ φ`, `φ x / x → -∞` as `x → -∞`. -/
theorem IsAssPhi.tendsto_div_atBot {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    Tendsto (fun x : ℝ ↦ φ x / x) atBot atBot := by
  rw [IsAssPhi_def] at hφ
  have hconv := hφ.1.convexOn
  have hcocomp : Tendsto (fun x : ℝ ↦ |φ x / x|) atBot atTop :=
    hφ.2.2.comp (tendsto_id.mono_left (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_left))
  have h_upper : ∀ x : ℝ, x < -1 → φ x / x ≤ (φ 0 - φ (-1)) + max 0 (-φ 0) := by
    intro x hx
    have hs := hconv.secant_mono (mem_univ (0 : ℝ)) (mem_univ x) (mem_univ (-1))
      (by linarith) (by norm_num) hx.le
    have h1 : (φ 0 - φ x) / (-x) ≤ φ 0 - φ (-1) := by
      have heq1 : (φ x - φ 0) / (x - 0) = (φ 0 - φ x) / (-x) := by
        rw [← neg_div_neg_eq, neg_sub, sub_zero]
      have heq2 : (φ (-1) - φ 0) / (-1 - 0) = φ 0 - φ (-1) := by
        rw [← neg_div_neg_eq, neg_sub]
        norm_num
      rwa [heq1, heq2] at hs
    have hpos : 0 < -x := by linarith
    have h2 : φ x / x = (φ 0 - φ x) / (-x) + φ 0 / x := by
      rw [← neg_div_neg_eq (φ 0 - φ x), neg_sub]
      ring
    have h0x : φ 0 / x ≤ max 0 (-φ 0) := by
      rcases le_or_gt (φ 0) 0 with hle | hgt
      · rw [max_eq_right (neg_nonneg.mpr hle)]
        have h_eq : φ 0 / x = (-φ 0) / (-x) := by rw [← neg_div_neg_eq]
        rw [h_eq, div_le_iff₀ hpos]
        have : 0 ≤ (-x - 1) * (-φ 0) := mul_nonneg (by linarith) (neg_nonneg.mpr hle)
        linarith
      · rw [max_eq_left (neg_nonpos.mpr hgt.le)]
        exact div_nonpos_of_nonneg_of_nonpos hgt.le (by linarith)
    linarith
  rw [tendsto_atTop] at hcocomp
  rw [tendsto_atBot]
  intro b
  have h_ev := hcocomp (max (-b) (|((φ 0 - φ (-1)) + max 0 (-φ 0))| + 1))
  rw [eventually_atBot] at h_ev ⊢
  obtain ⟨N₁, hN₁⟩ := h_ev
  refine ⟨min N₁ (-2), fun x hx ↦ ?_⟩
  have hx1 : x < -1 := by linarith [hx.trans (min_le_right N₁ (-2))]
  have hxN : x ≤ N₁ := hx.trans (min_le_left N₁ (-2))
  have h1 := hN₁ x hxN
  have h2 := h_upper x hx1
  rcases abs_cases (φ x / x) with ⟨habs, _⟩ | ⟨habs, _⟩
  · exfalso
    have hgt : |((φ 0 - φ (-1)) + max 0 (-φ 0))| + 1 ≤ φ x / x :=
      (le_max_right _ _).trans (habs ▸ h1)
    have : (φ 0 - φ (-1)) + max 0 (-φ 0) ≤ |((φ 0 - φ (-1)) + max 0 (-φ 0))| := le_abs_self _
    linarith
  · have hle : max (-b) (|((φ 0 - φ (-1)) + max 0 (-φ 0))| + 1) ≤ -(φ x / x) := habs ▸ h1
    linarith [le_max_left (-b) (|((φ 0 - φ (-1)) + max 0 (-φ 0))| + 1)]

/-- For `IsAssPhi μ φ`, `φ x → +∞` as `x → +∞`. -/
theorem IsAssPhi.tendsto_atTop {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    Tendsto φ atTop atTop := by
  have h1 := hφ.tendsto_div_atTop
  have h2 : Tendsto (fun x : ℝ ↦ (φ x / x) * x) atTop atTop :=
    h1.atTop_mul_atTop₀ tendsto_id
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ hx.ne'

/-! ### Proposition 2.1 (`prop:zero`): Normalization of dispersion function -/

private lemma tendsto_abs_sub_cocompact {μ a : ℝ} {φ : ℝ → ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ |φ x / x|) (cocompact ℝ) atTop) :
    Tendsto (fun x : ℝ ↦ |(φ x - a * (x - μ) - φ μ) / x|) (cocompact ℝ) atTop := by
  have h_aux : ∀ l : Filter ℝ, Tendsto (fun x : ℝ ↦ |φ x / x|) l atTop →
      Tendsto (fun x : ℝ ↦ (a * μ - φ μ) / x) l (𝓝 0) →
      (∀ᶠ x in l, x ≠ 0) →
      Tendsto (fun x : ℝ ↦ |(φ x - a * (x - μ) - φ μ) / x|) l atTop := by
    intro l hl hzero hne
    rw [tendsto_atTop] at hl ⊢
    intro B
    have h1 := hl (B + |a| + 1)
    have h2 : ∀ᶠ x in l, |(a * μ - φ μ) / x| < 1 := by
      have := (hzero.abs.congr (fun _ ↦ rfl))
      rw [abs_zero] at this
      exact this (Iio_mem_nhds zero_lt_one)
    filter_upwards [h1, h2, hne] with x hx1 hx2 hx0
    have heq : (φ x - a * (x - μ) - φ μ) / x = φ x / x - a + (a * μ - φ μ) / x := by
      field_simp [hx0]
      ring
    have h_tri1 : |φ x / x| ≤ |(φ x - a * (x - μ) - φ μ) / x| + |a - (a * μ - φ μ) / x| := by
      have : φ x / x = (φ x - a * (x - μ) - φ μ) / x + (a - (a * μ - φ μ) / x) := by linarith
      rw [this]
      exact abs_add_le _ _
    have h_tri2 : |a - (a * μ - φ μ) / x| ≤ |a| + |(a * μ - φ μ) / x| := abs_sub _ _
    linarith
  rw [cocompact_eq_atBot_atTop]
  refine tendsto_sup.mpr ⟨h_aux atBot
    (hlim.comp (tendsto_id.mono_left (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_left)))
    (tendsto_const_nhds.div_atBot tendsto_id) (eventually_ne_atBot 0),
    h_aux atTop
    (hlim.comp (tendsto_id.mono_left (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right)))
    (tendsto_const_nhds.div_atTop tendsto_id) (eventually_ne_atTop 0)⟩

private lemma integral_mem_real_tpr {s : Set ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hs : Convex ℝ s) (h_ae : ∀ᵐ x ∂P, x ∈ s) (hid : Integrable id P) : (∫ x, x ∂P) ∈ s := by
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  set μ := ∫ x, x ∂P; by_contra hμ
  have hsplit : (∀ x ∈ s, x < μ) ∨ (∀ x ∈ s, μ < x) := by
    by_contra h; push Not at h; obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h
    exact hμ (hs.ordConnected.out hb ha ⟨hb', ha'⟩)
  have hpos : ∀ {f : ℝ → ℝ}, Integrable f P → (∀ᵐ x ∂P, 0 < f x) → 0 < ∫ x, f x ∂P := fun hf h0 ↦
    lt_of_le_of_ne (integral_nonneg_of_ae (h0.mono fun _ h ↦ h.le)) fun h ↦ by
      have h0' := (integral_eq_zero_iff_of_nonneg_ae (h0.mono fun _ h ↦ h.le) hf).mp h.symm
      obtain ⟨x, hx1, hx2⟩ := (h0.and h0').exists; exact hx1.ne' hx2
  rcases hsplit with hlt | hgt
  · linarith [hpos (f := fun x ↦ μ - x) ((integrable_const μ).sub hid')
        (h_ae.mono fun x hx ↦ sub_pos.mpr (hlt x hx)),
      show ∫ x, (μ - x) ∂P = 0 by rw [integral_sub (integrable_const μ) hid', integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]]
  · linarith [hpos (f := fun x ↦ x - μ) (hid'.sub (integrable_const μ))
        (h_ae.mono fun x hx ↦ sub_pos.mpr (hgt x hx)),
      show ∫ x, (x - μ) ∂P = 0 by rw [integral_sub hid' (integrable_const μ), integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]]

private lemma exists_affine_le_of_mem_interior_tpr {s : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ConvexOn ℝ s f) (hx₀ : x₀ ∈ interior s) :
    ∃ m : ℝ, ∀ x ∈ s, f x₀ + m * (x - x₀) ≤ f x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hl : x₀ - ε / 2 ∈ s := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hr : x₀ + ε / 2 ∈ s := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
  have hx₀s : x₀ ∈ s := interior_subset hx₀
  let S : Set ℝ := (fun y ↦ (f y - f x₀) / (y - x₀)) '' {y ∈ s | y < x₀}
  have hne : S.Nonempty := ⟨_, x₀ - ε / 2, ⟨hl, by linarith⟩, rfl⟩
  have hbdd : BddAbove S := ⟨(f (x₀ + ε / 2) - f x₀) / (x₀ + ε / 2 - x₀), by
    rintro _ ⟨y, ⟨hy, hylt⟩, rfl⟩
    exact hf.secant_mono hx₀s hy hr hylt.ne (by linarith) (by linarith)⟩
  refine ⟨sSup S, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hle : (f x - f x₀) / (x - x₀) ≤ sSup S := le_csSup hbdd ⟨x, ⟨hx, hlt⟩, rfl⟩
    have hneg : x - x₀ < 0 := sub_neg.mpr hlt
    nlinarith [mul_le_mul_of_nonpos_right hle hneg.le, div_mul_cancel₀ (f x - f x₀) hneg.ne]
  · simp
  · have hge : sSup S ≤ (f x - f x₀) / (x - x₀) := csSup_le hne <| by
      rintro _ ⟨y, ⟨hy, hylt⟩, rfl⟩
      exact hf.secant_mono hx₀s hy hx hylt.ne hgt.ne' (hylt.trans hgt).le
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    nlinarith [mul_le_mul_of_nonneg_right hge hpos.le, div_mul_cancel₀ (f x - f x₀) hpos.ne']

private lemma map_integral_le_real_tpr {s : Set ℝ} {f : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hf : ConvexOn ℝ s f) (h_ae : ∀ᵐ x ∂P, x ∈ s)
    (hid : Integrable id P) (hf_int : Integrable f P) : f (∫ x, x ∂P) ≤ ∫ x, f x ∂P := by
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  set μ := ∫ x, x ∂P
  by_cases hμi : μ ∈ interior s
  · obtain ⟨m, hm⟩ := exists_affine_le_of_mem_interior_tpr hf hμi
    have hmul : Integrable (fun x ↦ m * (x - μ)) P := (hid'.sub (integrable_const μ)).const_mul m
    have hlin : Integrable (fun x ↦ f μ + m * (x - μ)) P := (integrable_const (f μ)).add hmul
    have hle := integral_mono_ae hlin hf_int (h_ae.mono fun x hx ↦ hm x hx)
    rw [integral_add (integrable_const (f μ)) hmul, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_const_mul, integral_sub hid' (integrable_const μ), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero] at hle
    exact hle
  · have hside : (∀ x ∈ s, μ ≤ x) ∨ (∀ x ∈ s, x ≤ μ) := by
      by_contra h; push Not at h; obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h
      exact hμi (mem_interior.mpr ⟨Ioo a b, fun y hy ↦ hf.1.ordConnected.out ha hb
        ⟨hy.1.le, hy.2.le⟩, isOpen_Ioo, ⟨ha', hb'⟩⟩)
    have hae_eq : (fun x ↦ x) =ᵐ[P] fun _ ↦ μ := by
      rcases hside with hge | hle
      · exact ((integral_eq_zero_iff_of_nonneg_ae (h_ae.mono fun x hx ↦ sub_nonneg.mpr (hge x hx))
          (hid'.sub (integrable_const μ))).mp (by rw [integral_sub hid' (integrable_const μ),
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self])).mono
          fun x hx ↦ sub_eq_zero.mp hx
      · exact ((integral_eq_zero_iff_of_nonneg_ae (h_ae.mono fun x hx ↦ sub_nonneg.mpr (hle x hx))
          ((integrable_const μ).sub hid')).mp (by rw [integral_sub (integrable_const μ) hid',
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self])).mono
          fun x hx ↦ (sub_eq_zero.mp hx).symm
    rw [integral_congr_ae (hae_eq.mono fun x hx ↦ congrArg f hx), integral_const,
      probReal_univ, smul_eq_mul, one_mul]

private lemma le_map_integral_real_tpr {s : Set ℝ} {f : ℝ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hf : ConcaveOn ℝ s f) (h_ae : ∀ᵐ x ∂P, x ∈ s)
    (hid : Integrable id P) (hf_int : Integrable f P) : ∫ x, f x ∂P ≤ f (∫ x, x ∂P) := by
  simpa [integral_neg] using map_integral_le_real_tpr hf.neg h_ae hid hf_int.neg

/-- **Proposition 2.1 (`prop:zero`)**: under `IsAssPhi μ φ`, subtracting an affine supporting
function at `μ` yields a normalized dispersion function `φbar` satisfying `IsNormalizedPhi μ φbar`
and shifting `meanDispersionAmbiguity μ s φ` equivalently to `s - φ μ`. -/
theorem exists_normalized_of_isAssPhi (μ : ℝ) (φ : ℝ → ℝ) (hφ : IsAssPhi μ φ) :
    ∃ a : ℝ, let φbar : ℝ → ℝ := fun x ↦ φ x - a * (x - μ) - φ μ
      IsNormalizedPhi μ φbar ∧
      (∀ P : Measure ℝ, IsProbabilityMeasure P → Integrable id P → (∫ x, x ∂P) = μ →
        Integrable φ P → Integrable φbar P ∧ (∫ x, φbar x ∂P) = (∫ x, φ x ∂P) - φ μ) ∧
      (∀ s : ℝ, ∀ P : Measure ℝ,
        P ∈ meanDispersionAmbiguity μ s φ ↔ P ∈ meanDispersionAmbiguity μ (s - φ μ) φbar) := by
  rw [IsAssPhi_def] at hφ
  obtain ⟨a, ha⟩ := exists_affine_le_of_mem_interior_tpr hφ.1.convexOn (x₀ := μ) (by simp)
  refine ⟨a, ?_⟩; dsimp only
  set φbar : ℝ → ℝ := fun x ↦ φ x - a * (x - μ) - φ μ
  have h_strict : StrictConvexOn ℝ Set.univ φbar := by
    refine ⟨convex_univ, fun x _ y _ hxy c d hc hd hcd ↦ ?_⟩
    have hconv := hφ.1.2 (mem_univ x) (mem_univ y) hxy hc hd hcd
    simp only [φbar, smul_eq_mul] at hconv ⊢
    have hlin : c * (a * (x - μ) + φ μ) + d * (a * (y - μ) + φ μ) =
        a * (c * x + d * y - μ) + φ μ := by
      calc c * (a * (x - μ) + φ μ) + d * (a * (y - μ) + φ μ)
          = a * (c * x + d * y - (c + d) * μ) + (c + d) * φ μ := by ring
        _ = a * (c * x + d * y - μ) + φ μ := by rw [hcd]; ring
    linarith
  have h_diff : ∀ x, x ≠ μ → DifferentiableAt ℝ φbar x := fun x hx ↦
    ((hφ.2.1 x hx).sub ((differentiableAt_id.sub_const μ).const_mul a)).sub_const (φ μ)
  have h_lim : Tendsto (fun x : ℝ ↦ |φbar x / x|) (cocompact ℝ) atTop :=
    tendsto_abs_sub_cocompact hφ.2.2
  have h_zero : φbar μ = 0 := by simp [φbar]
  have h_nn : ∀ x, 0 ≤ φbar x := fun x ↦ by
    have := ha x (mem_univ x); simp only [φbar]; linarith
  have h_norm : IsNormalizedPhi μ φbar := by
    rw [IsNormalizedPhi_def, IsAssPhi_def]; exact ⟨⟨h_strict, h_diff, h_lim⟩, h_zero, h_nn⟩
  have h_int : ∀ P : Measure ℝ, IsProbabilityMeasure P → Integrable id P → (∫ x, x ∂P) = μ →
      Integrable φ P → Integrable φbar P ∧ (∫ x, φbar x ∂P) = (∫ x, φ x ∂P) - φ μ := by
    intro P _ hid hmean hφ_int
    have hid' : Integrable (fun x : ℝ ↦ x) P := hid
    have h_aff_int : Integrable (fun x ↦ a * (x - μ) + φ μ) P :=
      ((hid'.sub (integrable_const μ)).const_mul a).add (integrable_const (φ μ))
    have h_bar_int : Integrable φbar P := by
      have heq : φbar = fun x ↦ φ x - (a * (x - μ) + φ μ) := by ext x; simp only [φbar]; ring
      rw [heq]
      exact hφ_int.sub h_aff_int
    refine ⟨h_bar_int, ?_⟩
    have heq : φbar = fun x ↦ φ x - (a * (x - μ) + φ μ) := by ext x; simp only [φbar]; ring
    have h_aff_eq : (fun x ↦ a * (x - μ) + φ μ) = fun x ↦ a * x + (φ μ - a * μ) := by
      ext x; ring
    have h_aff_int' : Integrable (fun x ↦ a * x + (φ μ - a * μ)) P :=
      (hid'.const_mul a).add (integrable_const _)
    rw [heq, integral_sub hφ_int h_aff_int, h_aff_eq,
      integral_add (hid'.const_mul a) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hmean]
    ring
  refine ⟨h_norm, h_int, fun s P ↦ ?_⟩
  simp only [mem_meanDispersionAmbiguity_iff]
  refine ⟨fun ⟨hP, hid, hmean, hφ_int, hφ_s⟩ ↦ ?_, fun ⟨hP, hid, hmean, hbar_int, hbar_s⟩ ↦ ?_⟩
  · obtain ⟨hbar_int, hbar_eq⟩ := h_int P hP hid hmean hφ_int
    exact ⟨hP, hid, hmean, hbar_int, by linarith⟩
  · have h_aff_int : Integrable (fun x ↦ a * (x - μ) + φ μ) P :=
      ((hid.sub (integrable_const μ)).const_mul a).add (integrable_const (φ μ))
    have hφ_eq : φ = fun x ↦ φbar x + (a * (x - μ) + φ μ) := by ext x; simp only [φbar]; ring
    have hφ_int : Integrable φ P := by rw [hφ_eq]; exact hbar_int.add h_aff_int
    obtain ⟨_, hbar_eq⟩ := h_int P hP hid hmean hφ_int
    exact ⟨hP, hid, hmean, hφ_int, by linarith⟩

/-! ### Proposition 2.2 (`prop:f_incr`): Properties of `twoPointDispersion` -/

/-- Algebraic secant-slope representation of `twoPointDispersion μ φ v₁ v₂`. -/
theorem twoPointDispersion_eq_add_slope {μ : ℝ} {φ : ℝ → ℝ} {v₁ v₂ : ℝ} (h₁₂ : v₁ ≠ v₂) :
    twoPointDispersion μ φ v₁ v₂ = φ v₁ + (μ - v₁) * ((φ v₂ - φ v₁) / (v₂ - v₁)) := by
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
  field_simp [hne]
  ring

/-- Dual algebraic secant-slope representation of `twoPointDispersion μ φ v₁ v₂`. -/
theorem twoPointDispersion_eq_sub_slope {μ : ℝ} {φ : ℝ → ℝ} {v₁ v₂ : ℝ} (h₁₂ : v₁ ≠ v₂) :
    twoPointDispersion μ φ v₁ v₂ = φ v₂ - (v₂ - μ) * ((φ v₂ - φ v₁) / (v₂ - v₁)) := by
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
  field_simp [hne]
  ring

/-- **Proposition 2.2 (`prop:f_incr`, monotonicity)**: under strict convexity of `φ` and `v₁ < μ`,
`v₂ ↦ twoPointDispersion μ φ v₁ v₂` is strictly increasing on `(v₁, ∞)` (and hence on `[μ, ∞)`). -/
theorem twoPointDispersion_strictMonoOn_right {μ : ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) {v₁ : ℝ} (hv₁ : v₁ < μ) :
    StrictMonoOn (twoPointDispersion μ φ v₁) (Set.Ioi v₁) := by
  intro u hu w hw huw
  have hu' : v₁ < u := hu
  have hw' : v₁ < w := hw
  rw [twoPointDispersion_eq_add_slope hu'.ne, twoPointDispersion_eq_add_slope hw'.ne]
  have hslope : (φ u - φ v₁) / (u - v₁) < (φ w - φ v₁) / (w - v₁) :=
    hφ.secant_strict_mono (mem_univ v₁) (mem_univ u) (mem_univ w) hu'.ne' hw'.ne' huw
  have hmul := mul_lt_mul_of_pos_left hslope (sub_pos.mpr hv₁)
  linarith

/-- For fixed `v₂ > μ` and strictly convex `φ`, `v₁ ↦ twoPointDispersion μ φ v₁ v₂` is strictly
decreasing on `(-∞, v₂)` (and hence on `(-∞, μ)`). -/
theorem twoPointDispersion_strictAntiOn_left {μ : ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) {v₂ : ℝ} (hv₂ : μ < v₂) :
    StrictAntiOn (fun v₁ ↦ twoPointDispersion μ φ v₁ v₂) (Set.Iio v₂) := by
  intro u hu w hw huw
  have hu' : u < v₂ := hu
  have hw' : w < v₂ := hw
  dsimp only
  rw [twoPointDispersion_eq_sub_slope hu'.ne, twoPointDispersion_eq_sub_slope hw'.ne]
  have hslope : (φ v₂ - φ u) / (v₂ - u) < (φ v₂ - φ w) / (v₂ - w) := by
    have hs := hφ.secant_strict_mono (mem_univ v₂) (mem_univ u) (mem_univ w)
      hu'.ne hw'.ne huw
    have heq1 : (φ u - φ v₂) / (u - v₂) = (φ v₂ - φ u) / (v₂ - u) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have heq2 : (φ w - φ v₂) / (w - v₂) = (φ v₂ - φ w) / (v₂ - w) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rwa [heq1, heq2] at hs
  have hmul := mul_lt_mul_of_pos_left hslope (sub_pos.mpr hv₂)
  linarith

/-- Derivative formula for `v₂ ↦ twoPointDispersion μ φ v₁ v₂`. -/
theorem hasDerivAt_twoPointDispersion_right {μ : ℝ} {φ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (h₁₂ : v₁ ≠ v₂) (hdiff : DifferentiableAt ℝ φ v₂) :
    HasDerivAt (twoPointDispersion μ φ v₁)
      ((μ - v₁) / (v₂ - v₁) * (deriv φ v₂ - (φ v₂ - φ v₁) / (v₂ - v₁))) v₂ := by
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h_slope : HasDerivAt (fun x ↦ (φ x - φ v₁) / (x - v₁))
      ((deriv φ v₂ * (v₂ - v₁) - (φ v₂ - φ v₁) * 1) / (v₂ - v₁) ^ 2) v₂ :=
    (hdiff.hasDerivAt.sub_const (φ v₁)).div (hasDerivAt_id v₂ |>.sub_const v₁) hne
  have h_fun : HasDerivAt (fun x ↦ φ v₁ + (μ - v₁) * ((φ x - φ v₁) / (x - v₁)))
      ((μ - v₁) * ((deriv φ v₂ * (v₂ - v₁) - (φ v₂ - φ v₁) * 1) / (v₂ - v₁) ^ 2)) v₂ :=
    (h_slope.const_mul (μ - v₁)).const_add (φ v₁)
  have heq : (fun x ↦ φ v₁ + (μ - v₁) * ((φ x - φ v₁) / (x - v₁))) =ᶠ[𝓝 v₂]
      twoPointDispersion μ φ v₁ := by
    filter_upwards [eventually_ne_nhds h₁₂.symm] with x hx
    exact (twoPointDispersion_eq_add_slope hx.symm).symm
  refine (h_fun.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  field_simp [hne]

/-- **Proposition 2.2 (`prop:f_incr`, positive derivative)**: under strict convexity of `φ`,
`v₁ < μ`, and `v₁ < v₂` with `φ` differentiable at `v₂`,
`0 < deriv (twoPointDispersion μ φ v₁) v₂`. -/
theorem deriv_twoPointDispersion_right_pos {μ : ℝ} {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) {v₁ v₂ : ℝ} (hv₁ : v₁ < μ) (h₁₂ : v₁ < v₂)
    (hdiff : DifferentiableAt ℝ φ v₂) :
    0 < deriv (twoPointDispersion μ φ v₁) v₂ := by
  rw [(hasDerivAt_twoPointDispersion_right h₁₂.ne hdiff).deriv]
  have hlt : (φ v₂ - φ v₁) / (v₂ - v₁) < deriv φ v₂ := by
    simpa [slope_def_field] using hφ.slope_lt_deriv (mem_univ v₁) (mem_univ v₂) h₁₂ hdiff
  exact mul_pos (div_pos (sub_pos.mpr hv₁) (sub_pos.mpr h₁₂)) (sub_pos.mpr hlt)

/-- **Proposition 2.2 (`prop:f_incr`, infinite limit)**: under `IsAssPhi μ φ` and `v₁ < μ`,
`twoPointDispersion μ φ v₁ v₂ → ∞` as `v₂ → ∞`. -/
theorem tendsto_twoPointDispersion_atTop {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    {v₁ : ℝ} (hv₁ : v₁ < μ) :
    Tendsto (twoPointDispersion μ φ v₁) atTop atTop := by
  have h_slope : Tendsto (fun v₂ : ℝ ↦ (φ v₂ - φ v₁) / (v₂ - v₁)) atTop atTop := by
    have h_ratio : Tendsto (fun v₂ : ℝ ↦ v₂ / (v₂ - v₁)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun v₂ : ℝ ↦ 1 - v₁ / v₂) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h1
      have hinv : Tendsto (fun v₂ : ℝ ↦ (1 - v₁ / v₂)⁻¹) atTop (𝓝 1) := by
        simpa using h1.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 v₁)] with v₂ hv₂
      have hv₂0 : v₂ ≠ 0 := (lt_of_le_of_lt (le_max_left 0 v₁) hv₂).ne'
      have hv₂1 : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right 0 v₁) hv₂).ne'
      field_simp [hv₂0, hv₂1]
    have h_diff : Tendsto (fun v₂ : ℝ ↦ φ v₂ / v₂ - φ v₁ / v₂) atTop atTop := by
      have h1 :=
        hφ.tendsto_div_atTop.atTop_add (((tendsto_const_nhds (x := φ v₁)).div_atTop tendsto_id).neg)
      simpa only [neg_zero, sub_eq_add_neg, id_eq] using h1
    have h_prod : Tendsto (fun v₂ : ℝ ↦ (φ v₂ / v₂ - φ v₁ / v₂) * (v₂ / (v₂ - v₁))) atTop atTop :=
      h_diff.atTop_mul_pos zero_lt_one h_ratio
    refine h_prod.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 v₁)] with v₂ hv₂
    have hv₂0 : v₂ ≠ 0 := (lt_of_le_of_lt (le_max_left 0 v₁) hv₂).ne'
    have hv₂1 : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right 0 v₁) hv₂).ne'
    field_simp [hv₂0, hv₂1]
  have h_main : Tendsto (fun v₂ : ℝ ↦ φ v₁ + (μ - v₁) * ((φ v₂ - φ v₁) / (v₂ - v₁)))
      atTop atTop := by
    have h1 := (tendsto_const_nhds.pos_mul_atTop (sub_pos.mpr hv₁) h_slope).atTop_add
      (tendsto_const_nhds (x := φ v₁))
    exact h1.congr (fun _ ↦ add_comm _ _)
  refine h_main.congr' ?_
  filter_upwards [eventually_gt_atTop v₁] with v₂ hv₂
  exact (twoPointDispersion_eq_add_slope (ne_of_lt hv₂)).symm

/-! ### Proposition 2.3 (`prop:two_point`): Feasible two-point curve `v₂(v₁)` -/

/-- Continuity of `twoPointDispersion μ φ v₁` on `Set.Ici μ` when `v₁ < μ` and `φ` is
continuous. -/
private lemma continuousOn_twoPointDispersion_right {μ : ℝ} {φ : ℝ → ℝ} (hcont : Continuous φ)
    {v₁ : ℝ} (hv₁ : v₁ < μ) :
    ContinuousOn (twoPointDispersion μ φ v₁) (Set.Ici μ) := by
  refine ContinuousOn.congr (f := fun v₂ ↦ φ v₁ + (μ - v₁) * ((φ v₂ - φ v₁) / (v₂ - v₁))) ?_ ?_
  · refine continuousOn_const.add (continuousOn_const.mul ?_)
    refine (hcont.continuousOn.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      fun x hx ↦ ?_
    exact sub_ne_zero.mpr (lt_of_lt_of_le hv₁ hx).ne'
  · intro x hx
    exact twoPointDispersion_eq_add_slope (lt_of_lt_of_le hv₁ hx).ne

/-- **Proposition 2.3 (`prop:two_point`, existence and uniqueness)**: under `IsAssPhi μ φ` and
`φ μ < s`, for every `v₁ < μ` there exists a unique `v₂ > μ` solving
`twoPointDispersion μ φ v₁ v₂ = s`. -/
theorem existsUnique_twoPoint_right {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    {v₁ : ℝ} (hv₁ : v₁ < μ) :
    ∃! v₂ : ℝ, μ < v₂ ∧ twoPointDispersion μ φ v₁ v₂ = s := by
  have hcont : ContinuousOn (twoPointDispersion μ φ v₁) (Set.Ici μ) :=
    continuousOn_twoPointDispersion_right hφ.continuous hv₁
  have hlim : Tendsto (twoPointDispersion μ φ v₁) atTop atTop :=
    tendsto_twoPointDispersion_atTop hφ hv₁
  obtain ⟨R, hR_gt, hR_ge⟩ : ∃ R, μ < R ∧ s ≤ twoPointDispersion μ φ v₁ R := by
    rw [tendsto_atTop_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim s
    exact ⟨max (μ + 1) M, by linarith [le_max_left (μ + 1) M], hM _ (le_max_right _ _)⟩
  have h_mu : twoPointDispersion μ φ v₁ μ = φ μ := by
    rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
    simp [sub_ne_zero.mpr hv₁.ne']
  have hs_mem : s ∈ Set.Icc (twoPointDispersion μ φ v₁ μ) (twoPointDispersion μ φ v₁ R) :=
    ⟨h_mu.symm ▸ hs.le, hR_ge⟩
  obtain ⟨v₂, hv₂_mem, hv₂_eq⟩ := intermediate_value_Icc hR_gt.le
    (hcont.mono Set.Icc_subset_Ici_self) hs_mem
  have hv₂_gt : μ < v₂ := by
    rcases eq_or_lt_of_le hv₂_mem.1 with rfl | hgt
    · linarith
    · exact hgt
  refine ⟨v₂, ⟨hv₂_gt, hv₂_eq⟩, fun v₂' ⟨hv₂'_gt, hv₂'_eq⟩ ↦ ?_⟩
  rw [IsAssPhi_def] at hφ
  have hstrict := twoPointDispersion_strictMonoOn_right hφ.1 hv₁
  rcases lt_trichotomy v₂' v₂ with hlt | rfl | hgt
  · have := hstrict (hv₁.trans hv₂'_gt) (hv₁.trans hv₂_gt) hlt
    linarith
  · rfl
  · have := hstrict (hv₁.trans hv₂_gt) (hv₁.trans hv₂'_gt) hgt
    linarith

/-- Specialization of `existsUnique_twoPoint_right` under `IsNormalizedPhi μ φ` and `0 < s`. -/
theorem existsUnique_twoPoint_of_isNormalizedPhi {μ s : ℝ} {φ : ℝ → ℝ}
    (hφ : IsNormalizedPhi μ φ) (hs : 0 < s) {v₁ : ℝ} (hv₁ : v₁ < μ) :
    ∃! v₂ : ℝ, μ < v₂ ∧ twoPointDispersion μ φ v₁ v₂ = s := by
  rw [IsNormalizedPhi_def] at hφ
  exact existsUnique_twoPoint_right hφ.1 (hφ.2.1.symm ▸ hs) hv₁

/-- Canonical upper support point `v₂(v₁)` solving `twoPointDispersion μ φ v₁ v₂ = s` for `v₁ < μ`.
-/
def twoPointRight (μ s : ℝ) (φ : ℝ → ℝ) (v₁ : ℝ) : ℝ := by
  classical
  exact if h : ∃ v₂ : ℝ, μ < v₂ ∧ twoPointDispersion μ φ v₁ v₂ = s
    then Classical.choose h else μ

theorem twoPointRight_def (μ s : ℝ) (φ : ℝ → ℝ) (v₁ : ℝ) :
    twoPointRight μ s φ v₁ = by
      classical
      exact if h : ∃ v₂ : ℝ, μ < v₂ ∧ twoPointDispersion μ φ v₁ v₂ = s
        then Classical.choose h else μ := by
  rfl

/-- Strict inequality `μ < twoPointRight μ s φ v₁` for `v₁ < μ` and `φ μ < s`. -/
theorem twoPointRight_gt_mu {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    {v₁ : ℝ} (hv₁ : v₁ < μ) :
    μ < twoPointRight μ s φ v₁ := by
  classical
  have hex : ∃ v₂ : ℝ, μ < v₂ ∧ twoPointDispersion μ φ v₁ v₂ = s :=
    (existsUnique_twoPoint_right hφ hs hv₁).exists
  rw [twoPointRight_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Dispersion identity `twoPointDispersion μ φ v₁ (twoPointRight μ s φ v₁) = s`. -/
theorem twoPointDispersion_twoPointRight {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    {v₁ : ℝ} (hv₁ : v₁ < μ) :
    twoPointDispersion μ φ v₁ (twoPointRight μ s φ v₁) = s := by
  classical
  have hex : ∃ v₂ : ℝ, μ < v₂ ∧ twoPointDispersion μ φ v₁ v₂ = s :=
    (existsUnique_twoPoint_right hφ hs hv₁).exists
  rw [twoPointRight_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Identification of `twoPointRight μ s φ v₁` from any `v₂ > μ` solving the dispersion equation.
-/
theorem twoPointRight_eq_of_eq {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    {v₁ v₂ : ℝ} (hv₁ : v₁ < μ) (hv₂ : μ < v₂) (hdisp : twoPointDispersion μ φ v₁ v₂ = s) :
    twoPointRight μ s φ v₁ = v₂ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_twoPoint_right hφ hs hv₁
  have h1 := huniq (twoPointRight μ s φ v₁)
    ⟨twoPointRight_gt_mu hφ hs hv₁, twoPointDispersion_twoPointRight hφ hs hv₁⟩
  have h2 := huniq v₂ ⟨hv₂, hdisp⟩
  exact h1.trans h2.symm

/-- Feasibility of `twoPointLaw μ v₁ (twoPointRight μ s φ v₁)` in `meanDispersionAmbiguity μ s φ`.
-/
theorem twoPointLaw_twoPointRight_mem {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    {v₁ : ℝ} (hv₁ : v₁ < μ) :
    twoPointLaw μ v₁ (twoPointRight μ s φ v₁) ∈ meanDispersionAmbiguity μ s φ := by
  have hv₂ := twoPointRight_gt_mu hφ hs hv₁
  rw [twoPointLaw_mem_meanDispersionAmbiguity_iff hv₁.le hv₂.le (hv₁.trans hv₂)]
  exact twoPointDispersion_twoPointRight hφ hs hv₁

/-- **Proposition 2.3 (`prop:two_point`, monotonicity)**: `v₁ ↦ twoPointRight μ s φ v₁` is strictly
increasing on `(-∞, μ)`. -/
theorem twoPointRight_strictMonoOn {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    StrictMonoOn (twoPointRight μ s φ) (Set.Iio μ) := by
  intro a ha b hb hab
  have ha' : a < μ := ha
  have hb' : b < μ := hb
  set va := twoPointRight μ s φ a
  set vb := twoPointRight μ s φ b
  have hva : μ < va := twoPointRight_gt_mu hφ hs ha'
  have hvb : μ < vb := twoPointRight_gt_mu hφ hs hb'
  have hfa : twoPointDispersion μ φ a va = s := twoPointDispersion_twoPointRight hφ hs ha'
  have hfb : twoPointDispersion μ φ b vb = s := twoPointDispersion_twoPointRight hφ hs hb'
  rw [IsAssPhi_def] at hφ
  have hanti : twoPointDispersion μ φ b va < twoPointDispersion μ φ a va :=
    twoPointDispersion_strictAntiOn_left hφ.1 hva (ha'.trans hva) (hb'.trans hva) hab
  by_contra hle
  push Not at hle
  have hmono : twoPointDispersion μ φ b vb ≤ twoPointDispersion μ φ b va :=
    (twoPointDispersion_strictMonoOn_right hφ.1 hb').monotoneOn
      (hb'.trans hvb) (hb'.trans hva) hle
  linarith

/-- **Proposition 2.3 (`prop:two_point`, left-limit to `μ`)**: `twoPointRight μ s φ v₁ → ∞` as
`v₁ → μ⁻`. -/
theorem tendsto_twoPointRight_nhdsLT {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    Tendsto (twoPointRight μ s φ) (𝓝[<] μ) atTop := by
  rw [tendsto_atTop]
  intro R
  let R' := max (μ + 1) R
  have hR' : μ < R' := by linarith [le_max_left (μ + 1) R]
  have hlim : Tendsto (fun v₁ : ℝ ↦ twoPointDispersion μ φ v₁ R') (𝓝[<] μ) (𝓝 (φ μ)) := by
    have hcont : ContinuousAt (fun v₁ ↦ φ R' - (R' - μ) * ((φ R' - φ v₁) / (R' - v₁))) μ := by
      refine continuousAt_const.sub (continuousAt_const.mul ?_)
      refine (continuousAt_const.sub hφ.continuous.continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hR'.ne')
    have heval : φ R' - (R' - μ) * ((φ R' - φ μ) / (R' - μ)) = φ μ := by
      field_simp [sub_ne_zero.mpr hR'.ne']
      ring
    rw [← heval]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v₁ hv₁
    have hv₁' : v₁ < μ := hv₁
    exact (twoPointDispersion_eq_sub_slope (hv₁'.trans hR').ne).symm
  have hev : ∀ᶠ v₁ in 𝓝[<] μ, twoPointDispersion μ φ v₁ R' < s :=
    hlim (Iio_mem_nhds hs)
  filter_upwards [hev, self_mem_nhdsWithin] with v₁ hv₁_disp hv₁_lt
  have hv₁' : v₁ < μ := hv₁_lt
  have hv₂_gt : μ < twoPointRight μ s φ v₁ := twoPointRight_gt_mu hφ hs hv₁'
  have hdisp : twoPointDispersion μ φ v₁ (twoPointRight μ s φ v₁) = s :=
    twoPointDispersion_twoPointRight hφ hs hv₁'
  rw [IsAssPhi_def] at hφ
  have hR'_lt : R' < twoPointRight μ s φ v₁ := by
    by_contra hle
    push Not at hle
    have := (twoPointDispersion_strictMonoOn_right hφ.1 hv₁').monotoneOn
      (hv₁'.trans hv₂_gt) (hv₁'.trans hR') hle
    linarith
  exact (le_max_right (μ + 1) R).trans hR'_lt.le

/-- Asymptotic boundary limit as `v₁ → -∞`: `twoPointRight μ s φ v₁ → μ`. -/
theorem tendsto_twoPointRight_atBot {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    Tendsto (twoPointRight μ s φ) atBot (𝓝 μ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let y := μ + ε
  have hy : μ < y := by linarith
  have hlim_neg_slope : Tendsto (fun v₁ : ℝ ↦ -((φ y - φ v₁) / (y - v₁))) atBot atTop := by
    have h_ratio : Tendsto (fun v₁ : ℝ ↦ (-v₁) / (y - v₁)) atBot (𝓝 1) := by
      have h1 : Tendsto (fun v₁ : ℝ ↦ y / (-v₁) + 1) atBot (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp tendsto_id)).add
          tendsto_const_nhds
      rw [zero_add] at h1
      have hinv : Tendsto (fun v₁ : ℝ ↦ (y / (-v₁) + 1)⁻¹) atBot (𝓝 1) := by
        simpa using h1.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [eventually_lt_atBot (min 0 y)] with v₁ hv₁
      have hv₁0 : v₁ ≠ 0 := (lt_of_lt_of_le hv₁ (min_le_left 0 y)).ne
      rw [show y / (-v₁) + 1 = (y - v₁) / (-v₁) by field_simp [hv₁0]; ring, inv_div]
    have h_diff : Tendsto (fun v₁ : ℝ ↦ -(φ v₁ / v₁) + φ y / v₁) atBot atTop :=
      (tendsto_neg_atBot_atTop.comp hφ.tendsto_div_atBot).atTop_add
        (tendsto_const_nhds.div_atBot tendsto_id)
    have h_prod : Tendsto (fun v₁ : ℝ ↦ (-(φ v₁ / v₁) + φ y / v₁) * ((-v₁) / (y - v₁)))
        atBot atTop :=
      h_diff.atTop_mul_pos zero_lt_one h_ratio
    refine h_prod.congr' ?_
    filter_upwards [eventually_lt_atBot (min 0 y)] with v₁ hv₁
    have hv₁0 : v₁ ≠ 0 := (lt_of_lt_of_le hv₁ (min_le_left 0 y)).ne
    have hv₁y : y - v₁ ≠ 0 := sub_ne_zero.mpr (lt_of_lt_of_le hv₁ (min_le_right 0 y)).ne'
    field_simp [hv₁0, hv₁y]
    ring
  have hlim_slope : Tendsto (fun v₁ : ℝ ↦ (φ y - φ v₁) / (y - v₁)) atBot atBot := by
    simpa only [Function.comp_def, neg_neg] using tendsto_neg_atTop_atBot.comp hlim_neg_slope
  have hlim_disp : Tendsto (fun v₁ : ℝ ↦ twoPointDispersion μ φ v₁ y) atBot atTop := by
    rw [tendsto_atTop]
    intro B
    have h_ev := (tendsto_atBot.mp hlim_slope) ((φ y - B) / (y - μ))
    rw [eventually_atBot] at h_ev ⊢
    obtain ⟨M, hM⟩ := h_ev
    refine ⟨min M (y - 1), fun v₁ hv₁ ↦ ?_⟩
    have hv₁y : v₁ < y := by linarith [hv₁.trans (min_le_right M (y - 1))]
    rw [twoPointDispersion_eq_sub_slope hv₁y.ne]
    have hsl := hM v₁ (hv₁.trans (min_le_left M (y - 1)))
    have hmul := mul_le_mul_of_nonneg_left hsl (sub_pos.mpr hy).le
    rw [mul_div_cancel₀ _ (sub_pos.mpr hy).ne'] at hmul
    linarith
  rw [tendsto_atTop] at hlim_disp
  have h_ev := hlim_disp (s + 1)
  rw [eventually_atBot] at h_ev ⊢
  obtain ⟨N, hN⟩ := h_ev
  refine ⟨min N (μ - 1), fun v₁ hv₁ ↦ ?_⟩
  have hv₁_lt : v₁ < μ := by linarith [hv₁.trans (min_le_right N (μ - 1))]
  have hv₂_gt : μ < twoPointRight μ s φ v₁ := twoPointRight_gt_mu hφ hs hv₁_lt
  have hdisp_y : s < twoPointDispersion μ φ v₁ y := by
    have := hN v₁ (hv₁.trans (min_le_left N (μ - 1)))
    linarith
  have hdisp_v₂ : twoPointDispersion μ φ v₁ (twoPointRight μ s φ v₁) = s :=
    twoPointDispersion_twoPointRight hφ hs hv₁_lt
  rw [IsAssPhi_def] at hφ
  have hv₂_lt_y : twoPointRight μ s φ v₁ < y := by
    by_contra hle
    push Not at hle
    have := (twoPointDispersion_strictMonoOn_right hφ.1 hv₁_lt).monotoneOn
      (hv₁_lt.trans hy) (hv₁_lt.trans hv₂_gt) hle
    linarith
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv₂_gt)]
  linarith

/-- Continuity of `twoPointRight μ s φ` on `(-∞, μ)`. -/
theorem twoPointRight_continuousOn {μ s : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    ContinuousOn (twoPointRight μ s φ) (Set.Iio μ) := by
  rw [Metric.continuousOn_iff]
  intro v₁ hv₁ ε hε
  have hv₁' : v₁ < μ := hv₁
  set v₂ := twoPointRight μ s φ v₁
  have hv₂ : μ < v₂ := twoPointRight_gt_mu hφ hs hv₁'
  let y₁ := max ((μ + v₂) / 2) (v₂ - ε / 2)
  let y₂ := v₂ + ε / 2
  have hy₁_mu : μ < y₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy₁_lt : y₁ < v₂ := max_lt (by linarith) (by linarith)
  have hy₂_gt : v₂ < y₂ := by dsimp only [y₂]; linarith
  have hdisp_eq : twoPointDispersion μ φ v₁ v₂ = s :=
    twoPointDispersion_twoPointRight hφ hs hv₁'
  have hφ' := hφ
  rw [IsAssPhi_def] at hφ'
  have hf₁ : twoPointDispersion μ φ v₁ y₁ < s := by
    rw [← hdisp_eq]
    exact twoPointDispersion_strictMonoOn_right hφ'.1 hv₁' (hv₁'.trans hy₁_mu)
      (hv₁'.trans hv₂) hy₁_lt
  have hf₂ : s < twoPointDispersion μ φ v₁ y₂ := by
    rw [← hdisp_eq]
    exact twoPointDispersion_strictMonoOn_right hφ'.1 hv₁' (hv₁'.trans hv₂)
      (hv₁'.trans (hv₂.trans hy₂_gt)) hy₂_gt
  have hcont_fn : ∀ y, μ < y →
      ContinuousAt (fun v ↦ twoPointDispersion μ φ v y) v₁ := fun y hy ↦ by
    have hcont_rhs : ContinuousAt
        (fun v ↦ φ y - (y - μ) * ((φ y - φ v) / (y - v))) v₁ := by
      refine continuousAt_const.sub (continuousAt_const.mul ?_)
      refine (continuousAt_const.sub hφ.continuous.continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (hv₁'.trans hy).ne')
    refine hcont_rhs.congr ?_
    filter_upwards [eventually_lt_nhds (hv₁'.trans hy)] with v hv
    exact (twoPointDispersion_eq_sub_slope (v₁ := v) (v₂ := y) hv.ne).symm
  have h_open₁ : ∀ᶠ v in 𝓝 v₁, twoPointDispersion μ φ v y₁ < s :=
    (hcont_fn y₁ hy₁_mu).tendsto (Iio_mem_nhds hf₁)
  have h_open₂ : ∀ᶠ v in 𝓝 v₁, s < twoPointDispersion μ φ v y₂ :=
    (hcont_fn y₂ (hv₂.trans hy₂_gt)).tendsto (Ioi_mem_nhds hf₂)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h_open₁.and h_open₂)
  refine ⟨δ, hδ, fun v hv hdist ↦ ?_⟩
  have hv' : v < μ := hv
  obtain ⟨h1, h2⟩ := hball hdist
  have hv₂_v : μ < twoPointRight μ s φ v := twoPointRight_gt_mu hφ hs hv'
  have hdisp_v : twoPointDispersion μ φ v (twoPointRight μ s φ v) = s :=
    twoPointDispersion_twoPointRight hφ hs hv'
  have hy₁_lt_v : y₁ < twoPointRight μ s φ v := by
    by_contra hle
    push Not at hle
    have := (twoPointDispersion_strictMonoOn_right hφ'.1 hv').monotoneOn
      (hv'.trans hv₂_v) (hv'.trans hy₁_mu) hle
    linarith
  have hv_lt_y₂ : twoPointRight μ s φ v < y₂ := by
    by_contra hle
    push Not at hle
    have := (twoPointDispersion_strictMonoOn_right hφ'.1 hv').monotoneOn
      (hv'.trans (hv₂.trans hy₂_gt)) (hv'.trans hv₂_v) hle
    linarith
  rw [Real.dist_eq, abs_lt]
  have hy₁_ge : v₂ - ε / 2 ≤ y₁ := le_max_right _ _
  dsimp only [y₂] at hv_lt_y₂
  constructor <;> linarith

/-! ### Conditional-measure Jensen inequalities and Theorem 2.4 (`thm:reduction_2pt`) -/

private lemma cond_integral_eq {P : Measure ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    ∫ x, f x ∂P[|s] = (P.real s)⁻¹ * ∫ x in s, f x ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

private lemma integrable_cond {P : Measure ℝ} {s : Set ℝ} (hs_pos : P s ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f P) : Integrable f P[|s] := by
  rw [ProbabilityTheory.cond]; exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hs_pos)

private lemma piecewise_affine_cond_eq {P : Measure ℝ} [IsProbabilityMeasure P] {s : Set ℝ}
    (hs_meas : MeasurableSet s) (hs_conv : Convex ℝ s) (hs_pos : P s ≠ 0) {ψ : ℝ → ℝ}
    (hid : Integrable id P) (a b : ℝ) (haff : ∀ x ∈ s, ψ x = a * x + b) :
    ∫ x, ψ x ∂P[|s] = ψ (∫ x, x ∂P[|s]) := by
  have _ : IsProbabilityMeasure P[|s] := cond_isProbabilityMeasure hs_pos
  have h_mem : ∀ᵐ x ∂P[|s], x ∈ s := ae_cond_mem hs_meas
  have h_ae : ∀ᵐ x ∂P[|s], ψ x = a * x + b := h_mem.mono fun x hx ↦ haff x hx
  have hid' : Integrable (fun x : ℝ ↦ x) P[|s] := integrable_cond hs_pos hid
  rw [integral_congr_ae h_ae, integral_add (hid'.const_mul a) (integrable_const b),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact (haff _ (integral_mem_real_tpr hs_conv h_mem (integrable_cond hs_pos hid))).symm

private lemma twoPointWeights_of_convex {w₁ w₂ v₁ v₂ μ : ℝ}
    (hsum : w₁ + w₂ = 1) (hmean : w₁ * v₁ + w₂ * v₂ = μ) (h₁₂ : v₁ < v₂) :
    w₁ = twoPointWeight₁ μ v₁ v₂ ∧ w₂ = twoPointWeight₂ μ v₁ v₂ := by
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h₁₂.ne'
  rw [twoPointWeight₁_apply, twoPointWeight₂_apply]
  exact ⟨by rw [eq_div_iff hne]; linear_combination v₂ * hsum - hmean,
    by rw [eq_div_iff hne]; linear_combination hmean - v₁ * hsum⟩

private lemma prob_Iio_add_Ici {P : Measure ℝ} [IsProbabilityMeasure P] (t : ℝ) :
    P.real (Set.Iio t) + P.real (Set.Ici t) = 1 := by
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]; ring

private lemma integral_Iio_add_Ici {P : Measure ℝ} (t : ℝ) {f : ℝ → ℝ} (hf : Integrable f P) :
    (∫ x in Set.Iio t, f x ∂P) + ∫ x in Set.Ici t, f x ∂P = ∫ x, f x ∂P := by
  rw [← compl_Iio]; exact integral_add_compl measurableSet_Iio hf

/-- Right-limit monotonicity inequality comparing `ψ_u μ / ψ_l μ` against
`twoPointRatio μ ψ_u ψ_l v₁ v₂`. -/
theorem ratio_mu_le_twoPointRatio_of_monotone {μ : ℝ} {ψ_u ψ_l : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : v₁ < μ) (hv₂ : μ < v₂)
    (hmono : MonotoneOn (twoPointRatio μ ψ_u ψ_l v₁) (Set.Ioi μ))
    (hcont_u : ContinuousAt ψ_u μ) (hcont_l : ContinuousAt ψ_l μ) (hl_ne : ψ_l μ ≠ 0) :
    ψ_u μ / ψ_l μ ≤ twoPointRatio μ ψ_u ψ_l v₁ v₂ := by
  have h_w₁ : Tendsto (fun y ↦ twoPointWeight₁ μ v₁ y) (𝓝[>] μ) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ (y - μ) / (y - v₁)) μ :=
      (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hv₁.ne')
    rw [← show (μ - μ) / (μ - v₁) = 0 by simp]
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr
      fun y ↦ (twoPointWeight₁_apply μ v₁ y).symm
  have h_w₂ : Tendsto (fun y ↦ twoPointWeight₂ μ v₁ y) (𝓝[>] μ) (𝓝 1) := by
    have hc : ContinuousAt (fun y : ℝ ↦ (μ - v₁) / (y - v₁)) μ :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hv₁.ne')
    rw [← div_self (sub_ne_zero.mpr hv₁.ne')]
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr
      fun y ↦ (twoPointWeight₂_apply μ v₁ y).symm
  have h_num : Tendsto (fun y ↦ twoPointWeight₁ μ v₁ y * ψ_u v₁ + twoPointWeight₂ μ v₁ y * ψ_u y)
      (𝓝[>] μ) (𝓝 (ψ_u μ)) := by
    simpa only [zero_mul, one_mul, zero_add] using
      (h_w₁.mul_const (ψ_u v₁)).add (h_w₂.mul hcont_u.continuousWithinAt)
  have h_den : Tendsto (fun y ↦ twoPointWeight₁ μ v₁ y * ψ_l v₁ + twoPointWeight₂ μ v₁ y * ψ_l y)
      (𝓝[>] μ) (𝓝 (ψ_l μ)) := by
    simpa only [zero_mul, one_mul, zero_add] using
      (h_w₁.mul_const (ψ_l v₁)).add (h_w₂.mul hcont_l.continuousWithinAt)
  have h_lim : Tendsto (twoPointRatio μ ψ_u ψ_l v₁) (𝓝[>] μ) (𝓝 (ψ_u μ / ψ_l μ)) :=
    (h_num.div h_den hl_ne).congr (fun y ↦ (twoPointRatio_apply μ ψ_u ψ_l v₁ y).symm)
  refine le_of_tendsto h_lim ?_
  filter_upwards [Ioo_mem_nhdsGT hv₂] with y hy; exact hmono hy.1 hv₂ hy.2.le

private lemma continuousAt_of_assPsi_Iio {t μ : ℝ} {ψ_u ψ_l : ℝ → ℝ}
    (hψ : IsAssPsi t ψ_u ψ_l) (hμt : μ < t) :
    ContinuousAt ψ_u μ ∧ ContinuousAt ψ_l μ := by
  rw [IsAssPsi_def] at hψ
  exact ⟨(hψ.1.continuousOn isOpen_Iio).continuousAt (isOpen_Iio.mem_nhds hμt),
    (hψ.2.2.2.2.1.continuousOn isOpen_Iio).continuousAt (isOpen_Iio.mem_nhds hμt)⟩

private lemma continuousAt_of_assPsi_Ioi {t μ : ℝ} {ψ_u ψ_l : ℝ → ℝ}
    (hψ : IsAssPsi t ψ_u ψ_l) (htμ : t < μ) :
    ContinuousAt ψ_u μ ∧ ContinuousAt ψ_l μ := by
  rw [IsAssPsi_def] at hψ
  exact ⟨((hψ.2.2.1.subset Ioi_subset_Ici_self (convex_Ioi t)).continuousOn isOpen_Ioi).continuousAt
      (isOpen_Ioi.mem_nhds htμ),
    ((hψ.2.2.2.2.2.2.1.subset Ioi_subset_Ici_self (convex_Ioi t)).continuousOn
      isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds htμ)⟩

/-- Boundary reduction inequality when one side of the threshold `t` carries zero probability mass.
-/
theorem jensen_boundary_zero_weight {t μ : ℝ} {ψ_u ψ_l : ℝ → ℝ} {P : Measure ℝ}
    (hψ : IsAssPsi t ψ_u ψ_l) (h_sign : (∀ x, 0 ≤ ψ_u x ∧ 0 < ψ_l x) ∨
      (∃ a₁ b₁ a₂ b₂, (∀ x < t, ψ_l x = a₁ * x + b₁) ∧ (∀ x ≥ t, ψ_l x = a₂ * x + b₂)))
    (hP : IsProbabilityMeasure P) (hid : Integrable id P) (hmean : (∫ x, x ∂P) = μ)
    (hu_int : Integrable ψ_u P) (hl_int : Integrable ψ_l P) (hl_pos : 0 < ∫ x, ψ_l x ∂P)
    {s : ℝ} {φ : ℝ → ℝ} (hs : φ μ < s) (hφ_s : (∫ x, φ x ∂P) = s)
    (hzero : P.real (Set.Iio t) = 0 ∨ P.real (Set.Ici t) = 0) :
    fractionalObjective ψ_u ψ_l P ≤ ψ_u μ / ψ_l μ ∧
      ContinuousAt ψ_u μ ∧ ContinuousAt ψ_l μ ∧ 0 < ψ_l μ := by
  rcases hzero with hw₁0 | hw₂0
  · have h_ae : ∀ᵐ x ∂P, x ∈ Set.Ici t := by
      rw [ae_iff, show {a : ℝ | a ∉ Set.Ici t} = Set.Iio t by ext; simp]
      exact (measureReal_eq_zero_iff (measure_ne_top P (Set.Iio t))).mp hw₁0
    have htμ_le : t ≤ μ := hmean ▸ integral_mem_real_tpr (convex_Ici t) h_ae hid
    have htμ : t < μ := by
      rcases eq_or_lt_of_le htμ_le with rfl | hlt
      · exfalso
        have hid' : Integrable (fun x : ℝ ↦ x) P := hid
        have hzero_int : ∫ x, (x - t) ∂P = 0 := by
          rw [integral_sub hid' (integrable_const t), integral_const, probReal_univ, smul_eq_mul,
            one_mul, hmean, sub_self]
        have hae_eq : (fun x ↦ x) =ᵐ[P] fun _ ↦ t :=
          ((integral_eq_zero_iff_of_nonneg_ae (h_ae.mono fun x hx ↦ sub_nonneg.mpr hx)
            (hid'.sub (integrable_const t))).mp hzero_int).mono fun x hx ↦ sub_eq_zero.mp hx
        rw [integral_congr_ae (hae_eq.mono fun x hx ↦ congrArg φ hx), integral_const, probReal_univ,
          smul_eq_mul, one_mul] at hφ_s; linarith
      · exact hlt
    obtain ⟨hcu, hcl⟩ := continuousAt_of_assPsi_Ioi hψ htμ; rw [IsAssPsi_def] at hψ
    have hu_le : ∫ x, ψ_u x ∂P ≤ ψ_u μ :=
      hmean ▸ le_map_integral_real_tpr hψ.2.2.1 h_ae hid hu_int
    have hl_ge : ψ_l μ ≤ ∫ x, ψ_l x ∂P :=
      hmean ▸ map_integral_le_real_tpr hψ.2.2.2.2.2.2.1 h_ae hid hl_int
    rcases h_sign with hpos | ⟨a₁, b₁, a₂, b₂, _, haff2⟩
    · exact ⟨by rw [fractionalObjective_apply]; exact div_le_div₀ (hpos μ).1 hu_le (hpos μ).2 hl_ge,
        hcu, hcl, (hpos μ).2⟩
    · have hl_eq : ∫ x, ψ_l x ∂P = ψ_l μ := by
        have hid' : Integrable (fun x : ℝ ↦ x) P := hid
        rw [integral_congr_ae (h_ae.mono fun x hx ↦ haff2 x hx),
          integral_add (hid'.const_mul a₂) (integrable_const b₂), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul, hmean]
        exact (haff2 μ htμ_le).symm
      have hlμ : 0 < ψ_l μ := hl_eq ▸ hl_pos
      refine ⟨?_, hcu, hcl, hlμ⟩
      rw [fractionalObjective_apply, hl_eq]; exact div_le_div_of_nonneg_right hu_le hlμ.le
  · have h_ae : ∀ᵐ x ∂P, x ∈ Set.Iio t := by
      rw [ae_iff, show {a : ℝ | a ∉ Set.Iio t} = Set.Ici t by ext; simp]
      exact (measureReal_eq_zero_iff (measure_ne_top P (Set.Ici t))).mp hw₂0
    have hμt : μ < t := hmean ▸ integral_mem_real_tpr (convex_Iio t) h_ae hid
    obtain ⟨hcu, hcl⟩ := continuousAt_of_assPsi_Iio hψ hμt; rw [IsAssPsi_def] at hψ
    have hu_le : ∫ x, ψ_u x ∂P ≤ ψ_u μ := hmean ▸ le_map_integral_real_tpr hψ.1 h_ae hid hu_int
    have hl_ge : ψ_l μ ≤ ∫ x, ψ_l x ∂P :=
      hmean ▸ map_integral_le_real_tpr hψ.2.2.2.2.1 h_ae hid hl_int
    rcases h_sign with hpos | ⟨a₁, b₁, a₂, b₂, haff1, _⟩
    · exact ⟨by rw [fractionalObjective_apply]; exact div_le_div₀ (hpos μ).1 hu_le (hpos μ).2 hl_ge,
        hcu, hcl, (hpos μ).2⟩
    · have hl_eq : ∫ x, ψ_l x ∂P = ψ_l μ := by
        have hid' : Integrable (fun x : ℝ ↦ x) P := hid
        rw [integral_congr_ae (h_ae.mono fun x hx ↦ haff1 x hx),
          integral_add (hid'.const_mul a₁) (integrable_const b₁), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul, hmean]
        exact (haff1 μ hμt).symm
      have hlμ : 0 < ψ_l μ := hl_eq ▸ hl_pos
      refine ⟨?_, hcu, hcl, hlμ⟩
      rw [fractionalObjective_apply, hl_eq]; exact div_le_div_of_nonneg_right hu_le hlμ.le

/-- Conditional-Jensen two-point reduction when both `(-∞, t)` and `[t, ∞)` carry positive mass.
-/
theorem jensen_positive_weights_reduction {t μ s : ℝ} {ψ_u ψ_l φ : ℝ → ℝ}
    {P : Measure ℝ} (hψ : IsAssPsi t ψ_u ψ_l) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (h_sign : (∀ x, 0 ≤ ψ_u x ∧ 0 < ψ_l x) ∨
      (∃ a₁ b₁ a₂ b₂, (∀ x < t, ψ_l x = a₁ * x + b₁) ∧ (∀ x ≥ t, ψ_l x = a₂ * x + b₂)))
    (hP : IsProbabilityMeasure P) (hid : Integrable id P) (hmean : (∫ x, x ∂P) = μ)
    (hu_int : Integrable ψ_u P) (hl_int : Integrable ψ_l P) (hl_pos : 0 < ∫ x, ψ_l x ∂P)
    (hφ_int : Integrable φ P) (hφ_s : (∫ x, φ x ∂P) = s)
    (hw₁_pos : 0 < P.real (Set.Iio t)) (hw₂_pos : 0 < P.real (Set.Ici t)) :
    let v₁ := ∫ x, x ∂P[|Set.Iio t]
    let v₂ := ∫ x, x ∂P[|Set.Ici t]
    v₁ < t ∧ t ≤ v₂ ∧ v₁ < μ ∧ μ < v₂ ∧
      twoPointDispersion μ φ v₁ v₂ ≤ s ∧
      fractionalObjective ψ_u ψ_l P ≤ twoPointRatio μ ψ_u ψ_l v₁ v₂ := by
  have hP₁_ne : P (Set.Iio t) ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hw₁_pos
  have hP₂_ne : P (Set.Ici t) ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hw₂_pos
  have _ : IsProbabilityMeasure P[|Set.Iio t] := cond_isProbabilityMeasure hP₁_ne
  have _ : IsProbabilityMeasure P[|Set.Ici t] := cond_isProbabilityMeasure hP₂_ne
  set w₁ := P.real (Set.Iio t); set w₂ := P.real (Set.Ici t)
  set v₁ := ∫ x, x ∂P[|Set.Iio t]; set v₂ := ∫ x, x ∂P[|Set.Ici t]
  have h_mem₁ : ∀ᵐ x ∂P[|Set.Iio t], x ∈ Set.Iio t := ae_cond_mem measurableSet_Iio
  have h_mem₂ : ∀ᵐ x ∂P[|Set.Ici t], x ∈ Set.Ici t := ae_cond_mem measurableSet_Ici
  have hv₁_lt : v₁ < t := integral_mem_real_tpr (convex_Iio t) h_mem₁ (integrable_cond hP₁_ne hid)
  have hv₂_ge : t ≤ v₂ := integral_mem_real_tpr (convex_Ici t) h_mem₂ (integrable_cond hP₂_ne hid)
  have h₁₂ : v₁ < v₂ := hv₁_lt.trans_le hv₂_ge; have hw_sum : w₁ + w₂ = 1 := prob_Iio_add_Ici t
  have h_decomp : ∀ f : ℝ → ℝ, Integrable f P →
      ∫ x, f x ∂P = w₁ * (∫ x, f x ∂P[|Set.Iio t]) + w₂ * (∫ x, f x ∂P[|Set.Ici t]) := fun f hf ↦ by
    rw [cond_integral_eq, cond_integral_eq, mul_inv_cancel_left₀ hw₁_pos.ne',
      mul_inv_cancel_left₀ hw₂_pos.ne', integral_Iio_add_Ici t hf]
  have hv_mean : w₁ * v₁ + w₂ * v₂ = μ := by
    change w₁ * (∫ x, id x ∂P[|Set.Iio t]) + w₂ * (∫ x, id x ∂P[|Set.Ici t]) = μ
    rw [← h_decomp id hid]; exact hmean
  obtain ⟨hw₁_eq, hw₂_eq⟩ := twoPointWeights_of_convex hw_sum hv_mean h₁₂
  have hv₁_mu : v₁ < μ := by
    nlinarith [mul_pos hw₂_pos (sub_pos.mpr h₁₂),
      show μ - v₁ = w₂ * (v₂ - v₁) by linear_combination -hv_mean + v₁ * hw_sum]
  have hv₂_mu : μ < v₂ := by
    nlinarith [mul_pos hw₁_pos (sub_pos.mpr h₁₂),
      show v₂ - μ = w₁ * (v₂ - v₁) by linear_combination hv_mean - v₂ * hw_sum]
  rw [IsAssPsi_def] at hψ
  have hu₁ : ∫ x, ψ_u x ∂P[|Set.Iio t] ≤ ψ_u v₁ :=
    le_map_integral_real_tpr hψ.1 h_mem₁ (integrable_cond hP₁_ne hid)
      (integrable_cond hP₁_ne hu_int)
  have hu₂ : ∫ x, ψ_u x ∂P[|Set.Ici t] ≤ ψ_u v₂ :=
    le_map_integral_real_tpr hψ.2.2.1 h_mem₂ (integrable_cond hP₂_ne hid)
      (integrable_cond hP₂_ne hu_int)
  have hu_bound : ∫ x, ψ_u x ∂P ≤
      twoPointWeight₁ μ v₁ v₂ * ψ_u v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_u v₂ := by
    rw [h_decomp ψ_u hu_int, ← hw₁_eq, ← hw₂_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hu₁ hw₁_pos.le)
      (mul_le_mul_of_nonneg_left hu₂ hw₂_pos.le)
  have hl₁ : ψ_l v₁ ≤ ∫ x, ψ_l x ∂P[|Set.Iio t] :=
    map_integral_le_real_tpr hψ.2.2.2.2.1 h_mem₁ (integrable_cond hP₁_ne hid)
      (integrable_cond hP₁_ne hl_int)
  have hl₂ : ψ_l v₂ ≤ ∫ x, ψ_l x ∂P[|Set.Ici t] :=
    map_integral_le_real_tpr hψ.2.2.2.2.2.2.1 h_mem₂ (integrable_cond hP₂_ne hid)
      (integrable_cond hP₂_ne hl_int)
  have hl_bound : twoPointWeight₁ μ v₁ v₂ * ψ_l v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_l v₂ ≤
      ∫ x, ψ_l x ∂P := by
    rw [h_decomp ψ_l hl_int, ← hw₁_eq, ← hw₂_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hl₁ hw₁_pos.le)
      (mul_le_mul_of_nonneg_left hl₂ hw₂_pos.le)
  have hφ₁ : φ v₁ ≤ ∫ x, φ x ∂P[|Set.Iio t] :=
    map_integral_le_real_tpr hφ_conv (ae_of_all _ fun _ ↦ mem_univ _)
      (integrable_cond hP₁_ne hid) (integrable_cond hP₁_ne hφ_int)
  have hφ₂ : φ v₂ ≤ ∫ x, φ x ∂P[|Set.Ici t] :=
    map_integral_le_real_tpr hφ_conv (ae_of_all _ fun _ ↦ mem_univ _)
      (integrable_cond hP₂_ne hid) (integrable_cond hP₂_ne hφ_int)
  have hdisp_le : twoPointDispersion μ φ v₁ v₂ ≤ s := by
    rw [twoPointDispersion_apply, ← hw₁_eq, ← hw₂_eq, ← hφ_s, h_decomp φ hφ_int]
    exact add_le_add (mul_le_mul_of_nonneg_left hφ₁ hw₁_pos.le)
      (mul_le_mul_of_nonneg_left hφ₂ hw₂_pos.le)
  have hratio_le : fractionalObjective ψ_u ψ_l P ≤ twoPointRatio μ ψ_u ψ_l v₁ v₂ := by
    rw [fractionalObjective_apply, twoPointRatio_apply]
    rcases h_sign with hpos | ⟨a₁, b₁, a₂, b₂, haff1, haff2⟩
    · have hnum_nn : 0 ≤ twoPointWeight₁ μ v₁ v₂ * ψ_u v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_u v₂ :=
        add_nonneg (mul_nonneg (twoPointWeight₁_nonneg hv₂_mu.le h₁₂) (hpos v₁).1)
          (mul_nonneg (twoPointWeight₂_nonneg hv₁_mu.le h₁₂) (hpos v₂).1)
      have hden_pos : 0 < twoPointWeight₁ μ v₁ v₂ * ψ_l v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_l v₂ :=
        add_pos (mul_pos (twoPointWeight₁_pos hv₂_mu h₁₂) (hpos v₁).2)
          (mul_pos (twoPointWeight₂_pos hv₁_mu h₁₂) (hpos v₂).2)
      exact div_le_div₀ hnum_nn hu_bound hden_pos hl_bound
    · have hl1_eq : ∫ x, ψ_l x ∂P[|Set.Iio t] = ψ_l v₁ :=
        piecewise_affine_cond_eq measurableSet_Iio (convex_Iio t) hP₁_ne hid a₁ b₁ haff1
      have hl2_eq : ∫ x, ψ_l x ∂P[|Set.Ici t] = ψ_l v₂ :=
        piecewise_affine_cond_eq measurableSet_Ici (convex_Ici t) hP₂_ne hid a₂ b₂ haff2
      have hden_eq : twoPointWeight₁ μ v₁ v₂ * ψ_l v₁ + twoPointWeight₂ μ v₁ v₂ * ψ_l v₂ =
          ∫ x, ψ_l x ∂P := by rw [h_decomp ψ_l hl_int, ← hw₁_eq, ← hw₂_eq, hl1_eq, hl2_eq]
      rw [hden_eq]; exact div_le_div_of_nonneg_right hu_bound hl_pos.le
  exact ⟨hv₁_lt, hv₂_ge, hv₁_mu, hv₂_mu, hdisp_le, hratio_le⟩

/-- **Theorem 2.4 (`thm:reduction_2pt`, reduction bound)**: under `IsAssPsi t ψ_u ψ_l`,
`IsAssPhi μ φ` with `φ μ < s`, `IsCondObjective μ ψ_u ψ_l`, and the standard sign/denominator
regularity on `(ψ_u, ψ_l)`, every feasible distribution `P ∈ meanDispersionAmbiguity μ s φ` has
objective dominated by an explicit feasible two-point distribution `twoPointLaw μ v₁ v₂`. -/
theorem exists_twoPoint_ge_fractionalObjective {t μ s : ℝ} {ψ_u ψ_l φ : ℝ → ℝ}
    (hψ : IsAssPsi t ψ_u ψ_l) (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    (hcond : IsCondObjective μ ψ_u ψ_l)
    (h_sign : (∀ x, 0 ≤ ψ_u x ∧ 0 < ψ_l x) ∨
      (∃ a₁ b₁ a₂ b₂, (∀ x < t, ψ_l x = a₁ * x + b₁) ∧ (∀ x ≥ t, ψ_l x = a₂ * x + b₂)))
    {P : Measure ℝ} (hP : P ∈ meanDispersionAmbiguity μ s φ)
    (hu_int : Integrable ψ_u P) (hl_int : Integrable ψ_l P) (hl_pos : 0 < ∫ x, ψ_l x ∂P) :
    ∃ v₁ < μ, ∃ v₂ > μ, twoPointDispersion μ φ v₁ v₂ = s ∧
      fractionalObjective ψ_u ψ_l P ≤ twoPointRatio μ ψ_u ψ_l v₁ v₂ := by
  rw [mem_meanDispersionAmbiguity_iff] at hP
  rcases hP with ⟨hprob, hid, hmean, hφ_int, hφ_s⟩
  rw [IsCondObjective_def] at hcond
  by_cases hzero : P.real (Set.Iio t) = 0 ∨ P.real (Set.Ici t) = 0
  · obtain ⟨hfrac_le, hcu, hcl, hlμ⟩ := jensen_boundary_zero_weight hψ h_sign hprob hid hmean
      hu_int hl_int hl_pos hs hφ_s hzero
    refine ⟨μ - 1, by linarith, twoPointRight μ s φ (μ - 1),
      twoPointRight_gt_mu hφ hs (by linarith), twoPointDispersion_twoPointRight hφ hs (by linarith),
      hfrac_le.trans (ratio_mu_le_twoPointRatio_of_monotone (by linarith)
        (twoPointRight_gt_mu hφ hs (by linarith)) (hcond (μ - 1) (by linarith)) hcu hcl hlμ.ne')⟩
  · push Not at hzero
    have hw₁_pos : 0 < P.real (Set.Iio t) := lt_of_le_of_ne measureReal_nonneg hzero.1.symm
    have hw₂_pos : 0 < P.real (Set.Ici t) := lt_of_le_of_ne measureReal_nonneg hzero.2.symm
    have hφ' := hφ; rw [IsAssPhi_def] at hφ'
    obtain ⟨_, _, hv₁_mu, hv₂_mu, hdisp_le, hratio_le⟩ := jensen_positive_weights_reduction
      hψ hφ'.1.convexOn h_sign hprob hid hmean hu_int hl_int hl_pos hφ_int hφ_s hw₁_pos hw₂_pos
    set v₁ := ∫ x, x ∂P[|Set.Iio t]
    set v₂ := ∫ x, x ∂P[|Set.Ici t]
    set v₂' := twoPointRight μ s φ v₁
    have hv₂'_gt : μ < v₂' := twoPointRight_gt_mu hφ hs hv₁_mu
    have hdisp_eq : twoPointDispersion μ φ v₁ v₂' = s :=
      twoPointDispersion_twoPointRight hφ hs hv₁_mu
    have hv₂_le_v₂' : v₂ ≤ v₂' := by
      by_contra hlt; push Not at hlt
      have := twoPointDispersion_strictMonoOn_right hφ'.1 hv₁_mu
        (hv₁_mu.trans hv₂'_gt) (hv₁_mu.trans hv₂_mu) hlt
      linarith
    exact ⟨v₁, hv₁_mu, v₂', hv₂'_gt, hdisp_eq,
      hratio_le.trans (hcond v₁ hv₁_mu hv₂_mu hv₂'_gt hv₂_le_v₂')⟩

/-- **Theorem 2.4 (`thm:reduction_2pt`, supremum equality)**: when the two-point ratios are bounded
above, the supremum of `fractionalObjective ψ_u ψ_l` over admissible measures in
`meanDispersionAmbiguity μ s φ` equals the supremum of `twoPointRatio μ ψ_u ψ_l v₁ v₂` over
feasible two-point parameters. -/
theorem sSup_fractionalObjective_eq_sSup_twoPointRatio {t μ s : ℝ} {ψ_u ψ_l φ : ℝ → ℝ}
    (hψ : IsAssPsi t ψ_u ψ_l) (hφ : IsAssPhi μ φ) (hs : φ μ < s)
    (hcond : IsCondObjective μ ψ_u ψ_l)
    (h_sign : (∀ x, 0 ≤ ψ_u x ∧ 0 < ψ_l x) ∨
      (∃ a₁ b₁ a₂ b₂, (∀ x < t, ψ_l x = a₁ * x + b₁) ∧ (∀ x ≥ t, ψ_l x = a₂ * x + b₂)))
    (h_den : ∀ v₁ < μ, ∀ v₂ > μ, 0 < twoPointDispersion μ ψ_l v₁ v₂)
    (hbdd : BddAbove {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ) (_ : μ < v₂) (_ : twoPointDispersion μ φ v₁ v₂ = s)}) :
    sSup {fractionalObjective ψ_u ψ_l P |
      (P : Measure ℝ) (_ : P ∈ meanDispersionAmbiguity μ s φ)
      (_ : Integrable ψ_u P) (_ : Integrable ψ_l P) (_ : 0 < ∫ x, ψ_l x ∂P)} =
    sSup {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ) (_ : μ < v₂) (_ : twoPointDispersion μ φ v₁ v₂ = s)} := by
  let S₁ := {fractionalObjective ψ_u ψ_l P |
    (P : Measure ℝ) (_ : P ∈ meanDispersionAmbiguity μ s φ)
    (_ : Integrable ψ_u P) (_ : Integrable ψ_l P) (_ : 0 < ∫ x, ψ_l x ∂P)}
  let S₂ := {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
    (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ) (_ : μ < v₂) (_ : twoPointDispersion μ φ v₁ v₂ = s)}
  have hS₂_ne : S₂.Nonempty := ⟨twoPointRatio μ ψ_u ψ_l (μ - 1) (twoPointRight μ s φ (μ - 1)),
    μ - 1, twoPointRight μ s φ (μ - 1), by linarith, twoPointRight_gt_mu hφ hs (by linarith),
    twoPointDispersion_twoPointRight hφ hs (by linarith), rfl⟩
  have h_le : ∀ x ∈ S₁, ∃ y ∈ S₂, x ≤ y := by
    rintro _ ⟨P, hP, hu, hl, hl_pos, rfl⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, hdisp, hratio⟩ :=
      exists_twoPoint_ge_fractionalObjective hψ hφ hs hcond h_sign hP hu hl hl_pos
    exact ⟨twoPointRatio μ ψ_u ψ_l v₁ v₂, ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩, hratio⟩
  have hS₁_ne : S₁.Nonempty := by
    set v₁ := μ - 1; set v₂ := twoPointRight μ s φ v₁
    have hv₁ : v₁ < μ := by linarith
    have hv₂ : μ < v₂ := twoPointRight_gt_mu hφ hs hv₁
    refine ⟨fractionalObjective ψ_u ψ_l (twoPointLaw μ v₁ v₂), twoPointLaw μ v₁ v₂,
      twoPointLaw_twoPointRight_mem hφ hs hv₁, integrable_twoPointLaw μ v₁ v₂ ψ_u,
      integrable_twoPointLaw μ v₁ v₂ ψ_l, ?_, rfl⟩
    rw [integral_twoPointLaw_real hv₁.le hv₂.le (hv₁.trans hv₂)]
    simpa only [twoPointDispersion_apply] using h_den v₁ hv₁ v₂ hv₂
  have hS₁_le : sSup S₁ ≤ sSup S₂ := csSup_le hS₁_ne fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := h_le x hx; exact hxy.trans (le_csSup hbdd hy)
  have hS₁_bdd : BddAbove S₁ := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, fun x hx ↦ let ⟨y, hy, hxy⟩ := h_le x hx; hxy.trans (hM hy)⟩
  have hS₂_le : sSup S₂ ≤ sSup S₁ := by
    refine csSup_le hS₂_ne ?_
    rintro _ ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩
    have hmem : twoPointLaw μ v₁ v₂ ∈ meanDispersionAmbiguity μ s φ :=
      (twoPointLaw_mem_meanDispersionAmbiguity_iff hv₁.le hv₂.le (hv₁.trans hv₂)).mpr hdisp
    have hl_pos : 0 < ∫ x, ψ_l x ∂twoPointLaw μ v₁ v₂ := by
      rw [integral_twoPointLaw_real hv₁.le hv₂.le (hv₁.trans hv₂)]
      simpa only [twoPointDispersion_apply] using h_den v₁ hv₁ v₂ hv₂
    rw [← fractionalObjective_twoPointLaw hv₁.le hv₂.le (hv₁.trans hv₂) ψ_u ψ_l]
    exact le_csSup hS₁_bdd ⟨twoPointLaw μ v₁ v₂, hmem, integrable_twoPointLaw μ v₁ v₂ ψ_u,
      integrable_twoPointLaw μ v₁ v₂ ψ_l, hl_pos, rfl⟩
  exact le_antisymm hS₁_le hS₂_le

/-! ### Case 1 Erratum counterexample for Theorem 2.4 (`thm:reduction_2pt`) without `h_sign` -/

private def cexPsiU : ℝ → ℝ := fun _ ↦ -1

private def cexPsiL : ℝ → ℝ :=
  fun x ↦ max (-4 * (x - 2) + 1) (max (-2 * (x - 2) + 2) 1)

private def cexPhi : ℝ → ℝ := fun x ↦ (x - 2) ^ 2

private noncomputable def threePointCexLaw (a b c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b +
    ENNReal.ofReal (1 / 4) • Measure.dirac c

private lemma isProbabilityMeasure_threePointCexLaw (a b c : ℝ) :
    IsProbabilityMeasure (threePointCexLaw a b c) := by
  refine ⟨?_⟩
  dsimp [threePointCexLaw]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integrable_threePointCexLaw (a b c : ℝ) (f : ℝ → ℝ) :
    Integrable f (threePointCexLaw a b c) := by
  dsimp [threePointCexLaw]
  have h1 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact (h1.add_measure h2).add_measure h3

private lemma integral_threePointCexLaw (a b c : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂threePointCexLaw a b c = (1 / 4) * f a + (1 / 2) * f b + (1 / 4) * f c := by
  dsimp [threePointCexLaw]
  have h1 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]

private lemma convexOn_affine_sub (a c b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ a * (x - c) + b) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination (a * c - b) * huv)

private lemma cexPsiL_convexOn : ConvexOn ℝ Set.univ cexPsiL :=
  (convexOn_affine_sub (-4) 2 1).sup
    ((convexOn_affine_sub (-2) 2 2).sup (convexOn_const 1 convex_univ))

private lemma cexPsiL_isAssPsi : IsAssPsi 2 cexPsiU cexPsiL := by
  rw [IsAssPsi_def]
  have hanti : Antitone cexPsiL := fun x y hxy ↦
    max_le_max (by linarith) (max_le_max (by linarith) le_rfl)
  refine ⟨concaveOn_const (-1) (convex_Iio 2), monotoneOn_const,
    concaveOn_const (-1) (convex_Ici 2), monotoneOn_const,
    cexPsiL_convexOn.subset (subset_univ _) (convex_Iio 2), hanti.antitoneOn _,
    cexPsiL_convexOn.subset (subset_univ _) (convex_Ici 2), hanti.antitoneOn _⟩

private lemma cexPhi_isAssPhi : IsAssPhi 2 cexPhi := by
  rw [IsAssPhi_def]
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, fun x _ ↦ ?_, ?_⟩
  · simp only [smul_eq_mul, cexPhi]
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hb_eq : b = 1 - a := by linarith
    have hid : a * (x - 2) ^ 2 + b * (y - 2) ^ 2 - (a * x + b * y - 2) ^ 2 =
        a * b * (x - y) ^ 2 := by
      rw [hb_eq]
      ring
    linarith
  · have hsub : HasDerivAt (fun y : ℝ ↦ y - 2) 1 x := (hasDerivAt_id x).sub_const 2
    have heq : cexPhi = fun y : ℝ ↦ (y - 2) * (y - 2) := by
      ext y; dsimp [cexPhi]; ring
    rw [heq]
    exact (hsub.mul hsub).differentiableAt
  · rw [cocompact_eq_atBot_atTop, tendsto_sup]
    refine ⟨tendsto_atTop_mono' atBot (f₁ := fun x ↦ (-x) / 4) ?_ ?_,
      tendsto_atTop_mono' atTop (f₁ := fun x ↦ x / 4) ?_ ?_⟩
    · filter_upwards [eventually_le_atBot (-4 : ℝ)] with x hx
      have hxneg : x < 0 := by linarith
      rw [cexPhi, abs_div, abs_of_neg hxneg, abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by linarith)]
      nlinarith
    · refine tendsto_atTop.mpr fun B ↦ eventually_atBot.mpr ⟨-(4 * B), fun x hx ↦ by linarith⟩
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      rw [cexPhi, abs_div, abs_of_pos hxpos, abs_of_nonneg (sq_nonneg _), le_div_iff₀ hxpos]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * x - 4) (by linarith : 0 ≤ x - 4)]
    · refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨4 * B, fun x hx ↦ by linarith⟩

private lemma convexOn_isCondObjective_neg_one {μ : ℝ} {ψ_l : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ψ_l) (hpos : ∀ x, 0 < ψ_l x) :
    IsCondObjective μ (fun _ ↦ (-1 : ℝ)) ψ_l := by
  rw [IsCondObjective_def]
  intro v₁ hv₁ a ha b hb hab
  have ha' : μ < a := ha
  have hb' : μ < b := hb
  have h1a : v₁ < a := hv₁.trans ha'
  have h1b : v₁ < b := hv₁.trans hb'
  have hda : 0 < twoPointDispersion μ ψ_l v₁ a := by
    rw [twoPointDispersion_apply]
    exact add_pos (mul_pos (twoPointWeight₁_pos ha' h1a) (hpos v₁))
      (mul_pos (twoPointWeight₂_pos hv₁ h1a) (hpos a))
  have hdb : 0 < twoPointDispersion μ ψ_l v₁ b := by
    rw [twoPointDispersion_apply]
    exact add_pos (mul_pos (twoPointWeight₁_pos hb' h1b) (hpos v₁))
      (mul_pos (twoPointWeight₂_pos hv₁ h1b) (hpos b))
  have hdle : twoPointDispersion μ ψ_l v₁ a ≤ twoPointDispersion μ ψ_l v₁ b := by
    rw [twoPointDispersion_eq_add_slope h1a.ne, twoPointDispersion_eq_add_slope h1b.ne]
    have hsl := hconv.secant_mono (mem_univ v₁) (mem_univ a) (mem_univ b) h1a.ne' h1b.ne' hab
    linarith [mul_le_mul_of_nonneg_left hsl (sub_pos.mpr hv₁).le]
  have hratio : ∀ v₂, v₁ < v₂ →
      twoPointRatio μ (fun _ ↦ (-1 : ℝ)) ψ_l v₁ v₂ = -1 / twoPointDispersion μ ψ_l v₁ v₂ := by
    intro v₂ h12
    rw [twoPointRatio_apply, twoPointDispersion_apply, mul_neg_one, mul_neg_one, ← neg_add,
      twoPointWeight₁_add_twoPointWeight₂ h12.ne]
  rw [hratio a h1a, hratio b h1b, div_le_div_iff₀ hda hdb]
  linarith

private lemma cex_twoPointRatio_lt {v₁ v₂ : ℝ} (hv₁ : v₁ < 2) (hv₂ : 2 < v₂)
    (hdisp : twoPointDispersion 2 cexPhi v₁ v₂ = 1 / 2) :
    twoPointRatio 2 cexPsiU cexPsiL v₁ v₂ < -20 / 49 := by
  have h12 : v₁ < v₂ := hv₁.trans hv₂
  set u := 2 - v₁
  set v := v₂ - 2
  have hu : 0 < u := sub_pos.mpr hv₁
  have hv : 0 < v := sub_pos.mpr hv₂
  have huv_eq : u * v = 1 / 2 := by
    have hdisp_eq : twoPointDispersion 2 cexPhi v₁ v₂ = u * v := by
      have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
      rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
      dsimp [cexPhi, u, v]
      field_simp [hne]
      ring
    linarith
  have hv_inv : v = 1 / (2 * u) := by
    rw [eq_div_iff (by linarith)]
    linarith
  have hv₁_eq : v₁ = 2 - u := by dsimp [u]; ring
  have hv₂_eq : v₂ = 2 + v := by dsimp [v]; ring
  have hψ₁ : cexPsiL v₁ = max (4 * u + 1) (2 * u + 2) := by
    rw [hv₁_eq, cexPsiL]
    have h1 : (1 : ℝ) ≤ -2 * ((2 - u) - 2) + 2 := by linarith
    rw [max_eq_left h1]
    ring_nf
  have hψ₂ : cexPsiL v₂ = max (-2 * v + 2) 1 := by
    rw [hv₂_eq, cexPsiL]
    have hle : -4 * ((2 + v) - 2) + 1 ≤ max (-2 * ((2 + v) - 2) + 2) 1 :=
      le_max_of_le_left (by linarith)
    rw [max_eq_right hle]
    ring_nf
  have hD_pos : 0 < twoPointDispersion 2 cexPsiL v₁ v₂ := by
    rw [twoPointDispersion_apply]
    have hge1 : ∀ x, 1 ≤ cexPsiL x := fun x ↦ le_trans (le_max_right _ _) (le_max_right _ _)
    exact add_pos (mul_pos (twoPointWeight₁_pos hv₂ h12) (by linarith [hge1 v₁]))
      (mul_pos (twoPointWeight₂_pos hv₁ h12) (by linarith [hge1 v₂]))
  have hD_lt : twoPointDispersion 2 cexPsiL v₁ v₂ < 49 / 20 := by
    have h2u_ne : 2 * u ≠ 0 := by linarith
    have huv_pos : 0 < u + v := add_pos hu hv
    have hrew : twoPointDispersion 2 cexPsiL v₁ v₂ =
        (v * cexPsiL v₁ + u * cexPsiL v₂) / (u + v) := by
      have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
      rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply,
        show v₂ - 2 = v by rfl, show 2 - v₁ = u by rfl, show v₂ - v₁ = u + v by
          dsimp [u, v]; ring]
      ring
    rw [hrew, div_lt_div_iff₀ huv_pos (by norm_num : (0 : ℝ) < 20), hψ₁, hψ₂]
    rcases le_or_gt u (1 / 2) with hu1 | hu1
    · have hv_ge : 1 ≤ v := by
        rw [hv_inv, le_div_iff₀ (by linarith)]
        linarith
      rw [max_eq_right (by linarith : 4 * u + 1 ≤ 2 * u + 2),
        max_eq_right (by linarith : -2 * v + 2 ≤ 1), hv_inv]
      have hnum : (1 / (2 * u) * (2 * u + 2) + u * 1) * 20 < 49 * (u + 1 / (2 * u)) ↔
          0 < 58 * u ^ 2 - 40 * u + 9 := by
        field_simp [h2u_ne]
        constructor <;> intro h <;> linarith
      rw [hnum]
      nlinarith [sq_nonneg (58 * u - 20)]
    · rw [max_eq_left (by linarith : 2 * u + 2 ≤ 4 * u + 1)]
      rcases le_or_gt u 1 with hu2 | hu2
      · have hv_ge : 1 / 2 ≤ v := by
          rw [hv_inv, le_div_iff₀ (by linarith)]
          linarith
        rw [max_eq_right (by linarith : -2 * v + 2 ≤ 1), hv_inv]
        have hnum : (1 / (2 * u) * (4 * u + 1) + u * 1) * 20 < 49 * (u + 1 / (2 * u)) ↔
            0 < 58 * u ^ 2 - 80 * u + 29 := by
          field_simp [h2u_ne]
          constructor <;> intro h <;> linarith
        rw [hnum]
        nlinarith [sq_nonneg (58 * u - 40)]
      · have hv_lt : v < 1 / 2 := by
          rw [hv_inv, div_lt_iff₀ (by linarith)]
          linarith
        rw [max_eq_left (by linarith : 1 ≤ -2 * v + 2), hv_inv]
        have hnum : (1 / (2 * u) * (4 * u + 1) + u * (-2 * (1 / (2 * u)) + 2)) * 20 <
            49 * (u + 1 / (2 * u)) ↔ 0 < 18 * u ^ 2 - 40 * u + 29 := by
          field_simp [h2u_ne]
          constructor <;> intro h <;> linarith
        rw [hnum]
        nlinarith [sq_nonneg (18 * u - 20)]
  have hratio : twoPointRatio 2 cexPsiU cexPsiL v₁ v₂ =
      -1 / twoPointDispersion 2 cexPsiL v₁ v₂ := by
    rw [twoPointRatio_apply, twoPointDispersion_apply]
    dsimp [cexPsiU]
    rw [mul_neg_one, mul_neg_one, ← neg_add, twoPointWeight₁_add_twoPointWeight₂ h12.ne]
  rw [hratio, div_lt_iff₀ hD_pos]
  linarith

/-- **Case 1 Erratum counterexample for Theorem 2.4 (`thm:reduction_2pt`) without `h_sign`**:
under all standing and explicit hypotheses (`0 < μ`, `φ μ < s`, `IsAssPsi`, `IsAssPhi`,
`IsCondObjective`, positive dispersion denominators, `BddAbove`, and nonnegative-supported `P`),
omitting the sign / piecewise-affine denominator condition `h_sign` makes both the two-point
domination bound and the `sSup` equality false (`sSup S₂ ≤ -20/49 < -2/5 ≤ sSup S₁`). -/
theorem thm_reduction_2pt_erratum_counterexample :
    ∃ (t μ s : ℝ) (ψ_u ψ_l φ : ℝ → ℝ) (P : Measure ℝ),
      0 < μ ∧ φ μ < s ∧ 0 < s ∧ (∀ x, 0 < ψ_l x) ∧
      IsAssPsi t ψ_u ψ_l ∧ IsAssPhi μ φ ∧ IsCondObjective μ ψ_u ψ_l ∧
      (∀ v₁ < μ, ∀ v₂ > μ, 0 < twoPointDispersion μ ψ_l v₁ v₂) ∧
      BddAbove {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
        (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ) (_ : μ < v₂) (_ : twoPointDispersion μ φ v₁ v₂ = s)} ∧
      BddAbove {fractionalObjective ψ_u ψ_l Q |
        (Q : Measure ℝ) (_ : Q ∈ meanDispersionAmbiguity μ s φ)
        (_ : Integrable ψ_u Q) (_ : Integrable ψ_l Q) (_ : 0 < ∫ x, ψ_l x ∂Q)} ∧
      P ∈ meanDispersionAmbiguity μ s φ ∧ P (Set.Iio 0) = 0 ∧
      Integrable ψ_u P ∧ Integrable ψ_l P ∧ 0 < ∫ x, ψ_l x ∂P ∧
      (¬ ∃ v₁ < μ, ∃ v₂ > μ, twoPointDispersion μ φ v₁ v₂ = s ∧
        fractionalObjective ψ_u ψ_l P ≤ twoPointRatio μ ψ_u ψ_l v₁ v₂) ∧
      sSup {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
        (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ) (_ : μ < v₂) (_ : twoPointDispersion μ φ v₁ v₂ = s)} <
      sSup {fractionalObjective ψ_u ψ_l Q |
        (Q : Measure ℝ) (_ : Q ∈ meanDispersionAmbiguity μ s φ)
        (_ : Integrable ψ_u Q) (_ : Integrable ψ_l Q) (_ : 0 < ∫ x, ψ_l x ∂Q)} := by
  let P := threePointCexLaw 1 2 3
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_threePointCexLaw 1 2 3
  have hge1 : ∀ x, 1 ≤ cexPsiL x := fun x ↦ le_trans (le_max_right _ _) (le_max_right _ _)
  have hpos_l : ∀ x, 0 < cexPsiL x := fun x ↦ by linarith [hge1 x]
  have hcond : IsCondObjective 2 cexPsiU cexPsiL :=
    convexOn_isCondObjective_neg_one cexPsiL_convexOn hpos_l
  have hden : ∀ v₁ < (2 : ℝ), ∀ v₂ > (2 : ℝ), 0 < twoPointDispersion 2 cexPsiL v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂
    have h12 : v₁ < v₂ := hv₁.trans hv₂
    rw [twoPointDispersion_apply]
    exact add_pos (mul_pos (twoPointWeight₁_pos hv₂ h12) (hpos_l v₁))
      (mul_pos (twoPointWeight₂_pos hv₁ h12) (hpos_l v₂))
  have hbdd₂ : BddAbove {twoPointRatio 2 cexPsiU cexPsiL v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < 2) (_ : 2 < v₂)
      (_ : twoPointDispersion 2 cexPhi v₁ v₂ = 1 / 2)} := by
    refine ⟨-20 / 49, ?_⟩
    rintro _ ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩
    exact (cex_twoPointRatio_lt hv₁ hv₂ hdisp).le
  have hbdd₁ : BddAbove {fractionalObjective cexPsiU cexPsiL Q |
      (Q : Measure ℝ) (_ : Q ∈ meanDispersionAmbiguity 2 (1 / 2) cexPhi)
      (_ : Integrable cexPsiU Q) (_ : Integrable cexPsiL Q) (_ : 0 < ∫ x, cexPsiL x ∂Q)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, hQ, huQ, _, hlQ_pos, rfl⟩
    have hprobQ : IsProbabilityMeasure Q := (mem_meanDispersionAmbiguity_iff.mp hQ).1
    have hu_eq : ∫ x, cexPsiU x ∂Q = -1 := by
      simp only [cexPsiU, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [fractionalObjective_apply, hu_eq]
    exact (div_neg_of_neg_of_pos (by norm_num) hlQ_pos).le
  have hmeanP : ∫ x, x ∂P = 2 := by
    rw [integral_threePointCexLaw]
    norm_num
  have hphiP : ∫ x, cexPhi x ∂P = 1 / 2 := by
    rw [integral_threePointCexLaw]
    dsimp [cexPhi]
    norm_num
  have hP_mem : P ∈ meanDispersionAmbiguity 2 (1 / 2) cexPhi :=
    mem_meanDispersionAmbiguity_iff.mpr ⟨‹_›, integrable_threePointCexLaw 1 2 3 id, hmeanP,
      integrable_threePointCexLaw 1 2 3 cexPhi, hphiP⟩
  have hP_nonneg : P (Set.Iio 0) = 0 := by
    dsimp [P, threePointCexLaw]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' 1 measurableSet_Iio, Measure.dirac_apply' 2 measurableSet_Iio,
      Measure.dirac_apply' 3 measurableSet_Iio,
      Set.indicator_of_notMem (Set.notMem_Iio.mpr (by norm_num)),
      Set.indicator_of_notMem (Set.notMem_Iio.mpr (by norm_num)),
      Set.indicator_of_notMem (Set.notMem_Iio.mpr (by norm_num))]
    norm_num
  have hu_int : Integrable cexPsiU P := integrable_threePointCexLaw 1 2 3 cexPsiU
  have hl_int : Integrable cexPsiL P := integrable_threePointCexLaw 1 2 3 cexPsiL
  have hl_val : ∫ x, cexPsiL x ∂P = 5 / 2 := by
    rw [integral_threePointCexLaw]
    dsimp [cexPsiL]
    norm_num
  have hl_pos : 0 < ∫ x, cexPsiL x ∂P := by rw [hl_val]; norm_num
  have hobjP : fractionalObjective cexPsiU cexPsiL P = -2 / 5 := by
    have hu_val : ∫ x, cexPsiU x ∂P = -1 := by
      rw [integral_threePointCexLaw]
      dsimp [cexPsiU]
      norm_num
    rw [fractionalObjective_apply, hu_val, hl_val]
    norm_num
  have hno_dom : ¬ ∃ v₁ < (2 : ℝ), ∃ v₂ > (2 : ℝ), twoPointDispersion 2 cexPhi v₁ v₂ = 1 / 2 ∧
      fractionalObjective cexPsiU cexPsiL P ≤ twoPointRatio 2 cexPsiU cexPsiL v₁ v₂ := by
    rintro ⟨v₁, hv₁, v₂, hv₂, hdisp, hle⟩
    have hlt := cex_twoPointRatio_lt hv₁ hv₂ hdisp
    linarith
  have hS₂_ne : {twoPointRatio 2 cexPsiU cexPsiL v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < 2) (_ : 2 < v₂)
      (_ : twoPointDispersion 2 cexPhi v₁ v₂ = 1 / 2)}.Nonempty := by
    refine ⟨twoPointRatio 2 cexPsiU cexPsiL 1 (5 / 2), 1, 5 / 2, by norm_num, by norm_num, ?_, rfl⟩
    rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
    dsimp [cexPhi]
    norm_num
  have hS₂_le : sSup {twoPointRatio 2 cexPsiU cexPsiL v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < 2) (_ : 2 < v₂)
      (_ : twoPointDispersion 2 cexPhi v₁ v₂ = 1 / 2)} ≤ -20 / 49 := by
    refine csSup_le hS₂_ne ?_
    rintro _ ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩
    exact (cex_twoPointRatio_lt hv₁ hv₂ hdisp).le
  have hS₁_ge : -2 / 5 ≤ sSup {fractionalObjective cexPsiU cexPsiL Q |
      (Q : Measure ℝ) (_ : Q ∈ meanDispersionAmbiguity 2 (1 / 2) cexPhi)
      (_ : Integrable cexPsiU Q) (_ : Integrable cexPsiL Q) (_ : 0 < ∫ x, cexPsiL x ∂Q)} := by
    rw [← hobjP]
    exact le_csSup hbdd₁ ⟨P, hP_mem, hu_int, hl_int, hl_pos, rfl⟩
  refine ⟨2, 2, 1 / 2, cexPsiU, cexPsiL, cexPhi, P, by norm_num, by norm_num [cexPhi], by norm_num,
    hpos_l, cexPsiL_isAssPsi, cexPhi_isAssPhi, hcond, hden, hbdd₂, hbdd₁, hP_mem, hP_nonneg,
    hu_int, hl_int, hl_pos, hno_dom, by linarith⟩

end Papers.arxiv_2409_17962
