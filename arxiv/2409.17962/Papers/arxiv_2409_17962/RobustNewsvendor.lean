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

public import Papers.arxiv_2409_17962.MaxOperator
public import PaperLib.Probability.Decision.Newsvendor

/-!
# Robust Newsvendor Application (Section 4.1)

Formalizes Section 4.1 of Kleer, van Leeuwaarden, and Verseveldt (`arXiv:2409.17962`) using the
canonical `ProbabilityTheory.newsvendorLoss` and `ProbabilityTheory.newsvendorObj` carriers from
`PaperLib.Probability.Decision.Newsvendor`:

- Stop-loss cost decomposition (`\eqref{costnews}`) linking `newsvendorObj P h b q` to
  `∫ x, max (x - q) 0 ∂P`.
- Scarf's distribution-free mean-variance (`p = 2`) robust Newsvendor closed form (`scarfOrderQty`,
  extremal two-point law `scarfOptimalLaw`, uniqueness of global minimizer, and optimal objective
  `σ * √(b * h)` / shifted `h * μ + σ * √(b * h)`).
- Mean-MAD (`p = 1`) robust Newsvendor closed form showing `q = μ` is the unique global minimizer
  with optimal expected cost `(h + b) * d / 2` (shifted `h * μ + (h + b) * d / 2`).
- Disproof counterexamples and sharp repairs for the two printed discrepancies in Section 4.1.

## Main declarations

- `Papers.arxiv_2409_17962.newsvendorObj_eq_add_max_sub`,
  `Papers.arxiv_2409_17962.newsvendorObj_add_mean_eq`,
  `Papers.arxiv_2409_17962.sSup_newsvendorObj_eq`
- `Papers.arxiv_2409_17962.scarfOrderQty`,
  `Papers.arxiv_2409_17962.scarfOptimalLaw`,
  `Papers.arxiv_2409_17962.scarf_worstCase_newsvendorObj_eq`,
  `Papers.arxiv_2409_17962.isMinOn_scarfOrderQty`,
  `Papers.arxiv_2409_17962.scarfOrderQty_unique_min`,
  `Papers.arxiv_2409_17962.scarfOptimalLaw_mem_varianceAmbiguity`,
  `Papers.arxiv_2409_17962.scarfOptimalLaw_weights`,
  `Papers.arxiv_2409_17962.newsvendorObj_scarfOptimalLaw_eq`
- `Papers.arxiv_2409_17962.mad_worstCase_newsvendorObj_eq`,
  `Papers.arxiv_2409_17962.isMinOn_mad_newsvendor_mu`,
  `Papers.arxiv_2409_17962.isMinOn_mad_shifted_newsvendor_mu`
- `Papers.arxiv_2409_17962.scarf_newsvendor_erratum_counterexample`,
  `Papers.arxiv_2409_17962.mad_newsvendor_gt_mu_strictly_suboptimal`

## Source correspondence

- `Applications.tex`: Eq. `\eqref{costnews}` (`L26-35`), Scarf robust Newsvendor (`L48-59`),
  mean-MAD robust Newsvendor (`L59-62`).

## Formalization Notes

1. `Applications.tex:59` prints `E C(q⋆) = μ + σ √(bh)` for Scarf's optimal objective, omitting
   `h` in `hμ` for the shifted objective `hq + (b + h) E[max(D - q, 0)]` (while the unshifted
   expected cost `newsvendorObj` equals `σ √(bh)`). Refuted in
   `scarf_newsvendor_erratum_counterexample` and repaired in `newsvendorObj_scarfOptimalLaw_eq`.
2. `Applications.tex:59-62` (`L59, L61`) states that for `p = 1` (mean-MAD) any `q ≥ μ` is
   optimal; when `h > 0`, `q > μ` incurs strictly higher worst-case cost `h(q - μ) + (h + b)d/2`
   (and shifted cost `hq + (b + h)d/2`), so `q⋆ = μ` is the unique minimizer
   (`isMinOn_mad_newsvendor_mu`, `mad_newsvendor_gt_mu_strictly_suboptimal`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2409_17962

/-! ### Stop-loss decomposition and worst-case Newsvendor reduction -/

/-- Stop-loss identity (`\eqref{costnews}`) expressing `ProbabilityTheory.newsvendorObj` in terms
of the max-operator `∫ x, max (x - q) 0 ∂P`. -/
theorem newsvendorObj_eq_add_max_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hid : Integrable id P) {μ : ℝ} (hmean : (∫ x, x ∂P) = μ) (h b q : ℝ) :
    newsvendorObj P h b q = h * (q - μ) + (h + b) * ∫ x, max (x - q) 0 ∂P := by
  rw [newsvendorObj_eq_add_callPriceMeasure hid, probReal_univ, one_mul, hmean,
    callPriceMeasure_apply]
  simp only [callPayoff_apply]

/-- Shifted Newsvendor objective `h * q + (b + h) * ∫ x, max (x - q) 0 ∂P` (`Applications.tex:35`)
equals `newsvendorObj P h b q + h * μ`. -/
theorem newsvendorObj_add_mean_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hid : Integrable id P) {μ : ℝ} (hmean : (∫ x, x ∂P) = μ) (h b q : ℝ) :
    h * q + (b + h) * ∫ x, max (x - q) 0 ∂P = newsvendorObj P h b q + h * μ := by
  rw [newsvendorObj_eq_add_max_sub hid hmean]
  ring

private lemma sSup_affine_image_eq {α : Type*} {A : Set α} (hne : A.Nonempty) {f : α → ℝ}
    (hbdd : BddAbove (f '' A)) {a c : ℝ} (hc : 0 ≤ c) :
    sSup {a + c * f x | x ∈ A} = a + c * sSup {f x | x ∈ A} := by
  have hS_ne : {a + c * f x | x ∈ A}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨a + c * f x₀, x₀, hx₀, rfl⟩
  have hT_ne : {f x | x ∈ A}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨f x₀, x₀, hx₀, rfl⟩
  have hT_bdd : BddAbove {f x | x ∈ A} := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro y ⟨x, hx, rfl⟩; exact hM ⟨x, hx, rfl⟩⟩
  have hS_bdd : BddAbove {a + c * f x | x ∈ A} := by
    obtain ⟨M, hM⟩ := hT_bdd
    exact ⟨a + c * M, by
      rintro y ⟨x, hx, rfl⟩
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) hc)⟩
  apply le_antisymm
  · refine csSup_le hS_ne ?_
    rintro y ⟨x, hx, rfl⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_csSup hT_bdd ⟨x, hx, rfl⟩) hc)
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_mul, add_zero] at hS_bdd ⊢
      obtain ⟨x₀, hx₀⟩ := hne
      exact le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩
    · have h1 : sSup {f x | x ∈ A} ≤ (sSup {a + c * f x | x ∈ A} - a) / c := by
        refine csSup_le hT_ne ?_
        rintro y ⟨x, hx, rfl⟩
        exact (le_div_iff₀ hc_pos).mpr
          (by linarith [le_csSup hS_bdd ⟨x, hx, rfl⟩])
      linarith [(le_div_iff₀ hc_pos).mp h1]

/-- Worst-case `newsvendorObj` reduction over any non-empty bounded ambiguity set `A` with fixed
mean `μ`. -/
theorem sSup_newsvendorObj_eq {A : Set (Measure ℝ)} (hne : A.Nonempty) {μ h b q : ℝ}
    (hhb : 0 ≤ h + b)
    (hA : ∀ P ∈ A, IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = μ)
    (hbdd : BddAbove ((fun P : Measure ℝ ↦ ∫ x, max (x - q) 0 ∂P) '' A)) :
    sSup {newsvendorObj P h b q | P ∈ A} =
      h * (q - μ) + (h + b) * sSup {∫ x, max (x - q) 0 ∂P | P ∈ A} := by
  have heq : {newsvendorObj P h b q | P ∈ A} =
      {h * (q - μ) + (h + b) * ∫ x, max (x - q) 0 ∂P | P ∈ A} := by
    ext y
    constructor <;> rintro ⟨P, hP, rfl⟩ <;> obtain ⟨hprob, hid, hmean⟩ := hA P hP <;>
      exact ⟨P, hP, by rw [newsvendorObj_eq_add_max_sub hid hmean]⟩
  rw [heq]
  exact sSup_affine_image_eq hne hbdd hhb

/-! ### Scarf's mean-variance (`p = 2`) robust Newsvendor -/

/-- Scarf's optimal order quantity `q⋆ = μ + (σ / 2) * (√(b / h) - √(h / b))`. -/
def scarfOrderQty (μ σ h b : ℝ) : ℝ :=
  μ + (σ / 2) * (√(b / h) - √(h / b))

theorem scarfOrderQty_def (μ σ h b : ℝ) :
    scarfOrderQty μ σ h b = μ + (σ / 2) * (√(b / h) - √(h / b)) := by rfl

@[simp]
theorem scarfOrderQty_apply (μ σ h b : ℝ) :
    scarfOrderQty μ σ h b = μ + (σ / 2) * (√(b / h) - √(h / b)) := by rfl

/-- Scarf's extremal two-point demand law supported on `μ - σ √(h / b)` and `μ + σ √(b / h)`. -/
def scarfOptimalLaw (μ σ h b : ℝ) : Measure ℝ :=
  twoPointLaw μ (μ - σ * √(h / b)) (μ + σ * √(b / h))

theorem scarfOptimalLaw_def (μ σ h b : ℝ) :
    scarfOptimalLaw μ σ h b = twoPointLaw μ (μ - σ * √(h / b)) (μ + σ * √(b / h)) := by rfl

/-- Closed-form worst-case expected Newsvendor cost under mean-variance ambiguity
`varianceAmbiguity μ σ`. -/
theorem scarf_worstCase_newsvendorObj_eq {μ σ h b q : ℝ} (hσ : 0 < σ) (hh : 0 ≤ h)
    (hb : 0 ≤ b) :
    sSup {newsvendorObj P h b q | P ∈ varianceAmbiguity μ σ} =
      ((h - b) / 2) * (q - μ) + ((h + b) / 2) * √((q - μ) ^ 2 + σ ^ 2) := by
  have hne : (varianceAmbiguity μ σ).Nonempty := by
    let R := √((0 - μ) ^ 2 + σ ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have habs : |0 - μ| < R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hσ])
    have hv₁ : -R < μ := by linarith [(abs_lt.mp habs).2]
    have hv₂ : μ < R := by linarith [(abs_lt.mp habs).1]
    refine ⟨twoPointLaw μ (-R) R, ?_⟩
    rw [varianceAmbiguity_def,
      twoPointLaw_mem_meanDispersionAmbiguity_iff hv₁.le hv₂.le (hv₁.trans hv₂),
      twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
    have hRsq : R ^ 2 = (0 - μ) ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hR.ne']
    nlinarith [hRsq]
  have hbdd : BddAbove ((fun P : Measure ℝ ↦ ∫ x, max (x - q) 0 ∂P) '' varianceAmbiguity μ σ) := by
    refine ⟨(μ - q + √((q - μ) ^ 2 + σ ^ 2)) / 2, ?_⟩
    rintro y ⟨P, hP, rfl⟩
    exact scarf_maxOperator_le hσ hP
  rw [sSup_newsvendorObj_eq hne (add_nonneg hh hb)
    (fun P hP ↦ let h := mem_varianceAmbiguity_iff.mp hP; ⟨h.1, h.2.1, h.2.2.1⟩) hbdd,
    sSup_maxOperator_variance_eq hσ]
  ring

private lemma scarf_cost_ineq {σ h b u : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hb : 0 < b) :
    σ * √(b * h) ≤ ((h - b) / 2) * u + ((h + b) / 2) * √(u ^ 2 + σ ^ 2) ∧
      (((h - b) / 2) * u + ((h + b) / 2) * √(u ^ 2 + σ ^ 2) = σ * √(b * h) ↔
        u = (σ / 2) * (√(b / h) - √(h / b))) := by
  set A := (h + b) / 2
  set B := (b - h) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hu_star : (σ / 2) * (√(b / h) - √(h / b)) = B * σ / √(h * b) := by
    rw [Real.sqrt_div hb.le, Real.sqrt_div hh.le, Real.sqrt_mul hh.le]
    have hsh : √h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    have hsb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have h2 : √h ^ 2 = h := Real.sq_sqrt hh.le
    have b2 : √b ^ 2 = b := Real.sq_sqrt hb.le
    dsimp [B]
    field_simp [hsh, hsb]
    linarith [h2, b2]
  have hsqrt_pos : 0 < √(u ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq_u : (√(u ^ 2 + σ ^ 2)) ^ 2 = u ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq_hb : (√(h * b)) ^ 2 = h * b := Real.sq_sqrt (mul_pos hh hb).le
  have hsq_diff : A ^ 2 * (u ^ 2 + σ ^ 2) - (B * u + σ * √(h * b)) ^ 2 =
      (√(h * b) * u - B * σ) ^ 2 := by
    have hAB : A ^ 2 - B ^ 2 = h * b := by dsimp [A, B]; ring
    rw [show A ^ 2 = (√(h * b)) ^ 2 + B ^ 2 by linarith [hAB, hsq_hb]]
    ring
  have hineq : B * u + σ * √(h * b) ≤ A * √(u ^ 2 + σ ^ 2) := by
    by_cases hnonpos : B * u + σ * √(h * b) ≤ 0
    · exact hnonpos.trans (mul_pos hA hsqrt_pos).le
    · push Not at hnonpos
      rw [← abs_of_pos (mul_pos hA hsqrt_pos), ← abs_of_pos hnonpos]
      exact sq_le_sq.mp (by rw [mul_pow, hsq_u]; linarith [sq_nonneg (√(h * b) * u - B * σ)])
  have h_eq : A * √(u ^ 2 + σ ^ 2) = B * u + σ * √(h * b) ↔
      u = (σ / 2) * (√(b / h) - √(h / b)) := by
    rw [hu_star]
    constructor
    · intro heq
      have hsq_eq : (√(h * b) * u - B * σ) ^ 2 = 0 := by
        have hpow : (A * √(u ^ 2 + σ ^ 2)) ^ 2 = (B * u + σ * √(h * b)) ^ 2 :=
          congrArg (· ^ 2) heq
        rw [mul_pow, hsq_u] at hpow
        linarith [hsq_diff]
      have hlin := sq_eq_zero_iff.mp hsq_eq
      rw [eq_div_iff (Real.sqrt_pos.mpr (mul_pos hh hb)).ne']
      linarith
    · intro hu_eq
      have hlin : √(h * b) * u - B * σ = 0 := by
        rw [hu_eq, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos hh hb)).ne', sub_self]
      have hrhs_pos : 0 < B * u + σ * √(h * b) := by
        rw [hu_eq]
        have hden : 0 < √(h * b) := Real.sqrt_pos.mpr (mul_pos hh hb)
        rw [show B * (B * σ / √(h * b)) + σ * √(h * b) =
            σ * (B ^ 2 + (√(h * b)) ^ 2) / √(h * b) by field_simp [hden.ne']]
        exact div_pos (mul_pos hσ (by positivity)) hden
      have hsq_eq : (A * √(u ^ 2 + σ ^ 2)) ^ 2 = (B * u + σ * √(h * b)) ^ 2 := by
        have hzer : (√(h * b) * u - B * σ) ^ 2 = 0 := by rw [hlin]; ring
        rw [mul_pow, hsq_u]
        linarith [hsq_diff, hzer]
      exact (sq_eq_sq₀ (mul_pos hA hsqrt_pos).le hrhs_pos.le).mp hsq_eq
  have hrw : ((h - b) / 2) * u + ((h + b) / 2) * √(u ^ 2 + σ ^ 2) =
      A * √(u ^ 2 + σ ^ 2) - B * u := by
    dsimp [A, B]; ring
  rw [hrw, mul_comm b h]
  exact ⟨by linarith, ⟨fun h1 ↦ h_eq.mp (by linarith), fun h1 ↦ by
    have he := h_eq.mpr h1; linarith⟩⟩

/-- **Scarf's Robust Newsvendor Optimality**: `scarfOrderQty μ σ h b` minimizes the worst-case
expected Newsvendor cost over `varianceAmbiguity μ σ`, achieving optimal value `σ * √(b * h)`. -/
theorem isMinOn_scarfOrderQty {μ σ h b : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hb : 0 < b) :
    IsMinOn (fun q ↦ sSup {newsvendorObj P h b q | P ∈ varianceAmbiguity μ σ}) Set.univ
      (scarfOrderQty μ σ h b) := by
  intro q _
  simp only [Set.mem_ofPred_eq]
  rw [scarf_worstCase_newsvendorObj_eq hσ hh.le hb.le,
    scarf_worstCase_newsvendorObj_eq hσ hh.le hb.le, scarfOrderQty_apply, add_sub_cancel_left]
  obtain ⟨hle, _⟩ := scarf_cost_ineq hσ hh hb (u := q - μ)
  rw [(scarf_cost_ineq hσ hh hb).2.mpr rfl]
  exact hle

/-- Uniqueness of Scarf's optimal order quantity `scarfOrderQty μ σ h b`. -/
theorem scarfOrderQty_unique_min {μ σ h b q : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hb : 0 < b)
    (hmin : IsMinOn (fun q' ↦ sSup {newsvendorObj P h b q' | P ∈ varianceAmbiguity μ σ})
      Set.univ q) :
    q = scarfOrderQty μ σ h b := by
  have h1 := hmin (mem_univ (scarfOrderQty μ σ h b))
  have h2 := isMinOn_scarfOrderQty (μ := μ) hσ hh hb (mem_univ q)
  have heq : sSup {newsvendorObj P h b q | P ∈ varianceAmbiguity μ σ} =
      sSup {newsvendorObj P h b (scarfOrderQty μ σ h b) | P ∈ varianceAmbiguity μ σ} :=
    le_antisymm h1 h2
  rw [scarf_worstCase_newsvendorObj_eq hσ hh.le hb.le,
    scarf_worstCase_newsvendorObj_eq hσ hh.le hb.le, scarfOrderQty_apply, add_sub_cancel_left,
    (scarf_cost_ineq hσ hh hb).2.mpr rfl] at heq
  have hu := (scarf_cost_ineq hσ hh hb (u := q - μ)).2.mp heq
  rw [scarfOrderQty_apply]
  linarith

/-- Feasibility of Scarf's extremal two-point law `scarfOptimalLaw μ σ h b` in
`varianceAmbiguity μ σ`. -/
theorem scarfOptimalLaw_mem_varianceAmbiguity {μ σ h b : ℝ} (hσ : 0 < σ) (hh : 0 < h)
    (hb : 0 < b) :
    scarfOptimalLaw μ σ h b ∈ varianceAmbiguity μ σ := by
  have hv₁ : μ - σ * √(h / b) < μ := by
    linarith [mul_pos hσ (Real.sqrt_pos.mpr (div_pos hh hb))]
  have hv₂ : μ < μ + σ * √(b / h) := by
    linarith [mul_pos hσ (Real.sqrt_pos.mpr (div_pos hb hh))]
  rw [scarfOptimalLaw_def, varianceAmbiguity_def,
    twoPointLaw_mem_meanDispersionAmbiguity_iff hv₁.le hv₂.le (hv₁.trans hv₂),
    twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
  have hprod : √(h / b) * √(b / h) = 1 := by
    rw [← Real.sqrt_mul (div_pos hh hb).le,
      show h / b * (b / h) = 1 by field_simp [hh.ne', hb.ne'], Real.sqrt_one]
  have hsum_pos : 0 < √(b / h) + √(h / b) := by positivity
  have hdiff_eq : μ + σ * √(b / h) - (μ - σ * √(h / b)) = σ * (√(b / h) + √(h / b)) := by ring
  rw [show μ + σ * √(b / h) - μ = σ * √(b / h) by ring,
    show μ - (μ - σ * √(h / b)) = σ * √(h / b) by ring,
    show μ - σ * √(h / b) - μ = -(σ * √(h / b)) by ring, hdiff_eq]
  simp_rw [div_mul_eq_mul_div]
  rw [← add_div, div_eq_iff (mul_pos hσ hsum_pos).ne']
  calc σ * √(b / h) * (-(σ * √(h / b))) ^ 2 + σ * √(h / b) * (σ * √(b / h)) ^ 2
      = σ ^ 3 * (√(h / b) * √(b / h)) * (√(b / h) + √(h / b)) := by ring
    _ = σ ^ 3 * (√(b / h) + √(h / b)) := by rw [hprod, mul_one]
    _ = σ ^ 2 * (σ * (√(b / h) + √(h / b))) := by ring

/-- Probability weights of `scarfOptimalLaw μ σ h b` equal `b / (b + h)` and `h / (b + h)`. -/
theorem scarfOptimalLaw_weights {μ σ h b : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hb : 0 < b) :
    (scarfOptimalLaw μ σ h b).real {μ - σ * √(h / b)} = b / (b + h) ∧
      (scarfOptimalLaw μ σ h b).real {μ + σ * √(b / h)} = h / (b + h) := by
  set v₁ := μ - σ * √(h / b)
  set v₂ := μ + σ * √(b / h)
  have h₁₂ : v₁ < v₂ := by
    have hp1 : 0 < σ * √(h / b) := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hh hb))
    have hp2 : 0 < σ * √(b / h) := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hb hh))
    dsimp [v₁, v₂]; linarith
  have hw₁_eq : twoPointWeight₁ μ v₁ v₂ = b / (b + h) := by
    rw [twoPointWeight₁_apply]
    have hdiff : v₂ - v₁ = σ * (√(b / h) + √(h / b)) := by dsimp [v₁, v₂]; ring
    rw [show v₂ - μ = σ * √(b / h) by dsimp [v₂]; ring, hdiff,
      mul_div_mul_left _ _ hσ.ne', Real.sqrt_div hb.le, Real.sqrt_div hh.le]
    have hsh : √h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    have hsb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have hden : √b / √h + √h / √b ≠ 0 := by positivity
    rw [div_eq_div_iff hden (by linarith : b + h ≠ 0)]
    field_simp [hsh, hsb]
    rw [Real.sq_sqrt hb.le, Real.sq_sqrt hh.le]
  have hw₂_eq : twoPointWeight₂ μ v₁ v₂ = h / (b + h) := by
    have := one_sub_twoPointWeight₁ (μ := μ) h₁₂.ne
    rw [hw₁_eq] at this
    rw [← this, show 1 - b / (b + h) = h / (b + h) by field_simp [(by linarith : b + h ≠ 0)]; ring]
  have hnot_v₂ : v₂ ∉ ({v₁} : Set ℝ) := by simp [h₁₂.ne']
  have hnot_v₁ : v₁ ∉ ({v₂} : Set ℝ) := by simp [h₁₂.ne]
  have hv₁_mu : v₁ ≤ μ := by
    dsimp [v₁]; linarith [mul_pos hσ (Real.sqrt_pos.mpr (div_pos hh hb))]
  have hv₂_mu : μ ≤ v₂ := by
    dsimp [v₂]; linarith [mul_pos hσ (Real.sqrt_pos.mpr (div_pos hb hh))]
  rw [scarfOptimalLaw_def, twoPointLaw_def]
  refine ⟨?_, ?_⟩
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton v₁) rfl hnot_v₂,
      coe_twoPointUnitWeight_of_mem hv₁_mu hv₂_mu h₁₂, hw₁_eq]
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton v₂) hnot_v₁ rfl,
      coe_twoPointUnitWeight_of_mem hv₁_mu hv₂_mu h₁₂, one_sub_twoPointWeight₁ h₁₂.ne, hw₂_eq]

/-- Exact evaluation of `newsvendorObj` (equal to `σ * √(b * h)`) and the shifted objective
`h * q⋆ + (b + h) * ∫ max(x - q⋆, 0)` (equal to `h * μ + σ * √(b * h)`) at Scarf's saddle
point `(scarfOrderQty μ σ h b, scarfOptimalLaw μ σ h b)`. -/
theorem newsvendorObj_scarfOptimalLaw_eq {μ σ h b : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hb : 0 < b) :
    newsvendorObj (scarfOptimalLaw μ σ h b) h b (scarfOrderQty μ σ h b) = σ * √(b * h) ∧
      h * scarfOrderQty μ σ h b + (b + h) *
        (∫ x, max (x - scarfOrderQty μ σ h b) 0 ∂scarfOptimalLaw μ σ h b) =
        h * μ + σ * √(b * h) := by
  set v₁ := μ - σ * √(h / b)
  set v₂ := μ + σ * √(b / h)
  set q_star := scarfOrderQty μ σ h b
  have hq₁ : v₁ ≤ q_star := by
    dsimp [v₁, q_star]; rw [scarfOrderQty_apply]
    have := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hb hh))
    have := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hh hb))
    linarith
  have hq₂ : q_star ≤ v₂ := by
    dsimp [v₂, q_star]; rw [scarfOrderQty_apply]
    have := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hb hh))
    have := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hh hb))
    linarith
  have hv₁_mu : v₁ ≤ μ := by
    dsimp [v₁]; linarith [mul_pos hσ (Real.sqrt_pos.mpr (div_pos hh hb))]
  have hv₂_mu : μ ≤ v₂ := by
    dsimp [v₂]; linarith [mul_pos hσ (Real.sqrt_pos.mpr (div_pos hb hh))]
  have h₁₂ : v₁ < v₂ := hv₁_mu.trans_lt (by
    dsimp [v₂]; linarith [mul_pos hσ (Real.sqrt_pos.mpr (div_pos hb hh))])
  have hobj : newsvendorObj (scarfOptimalLaw μ σ h b) h b q_star = σ * √(b * h) := by
    rw [newsvendorObj_apply, scarfOptimalLaw_def,
      integral_twoPointLaw_real hv₁_mu hv₂_mu h₁₂, newsvendorLoss_of_ge hq₁,
      newsvendorLoss_of_le hq₂, twoPointWeight₁_apply, twoPointWeight₂_apply]
    dsimp [v₁, v₂, q_star]; rw [scarfOrderQty_apply]
    rw [Real.sqrt_div hh.le, Real.sqrt_div hb.le, Real.sqrt_mul hb.le]
    set sh := √h
    set sb := √b
    have hsh : sh ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    have hsb : sb ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have hh_eq : h = sh ^ 2 := (Real.sq_sqrt hh.le).symm
    have hb_eq : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    have hdiff_ne : (μ + σ * (sb / sh)) - (μ - σ * (sh / sb)) ≠ 0 := by
      have : 0 < σ * (sb / sh + sh / sb) := mul_pos hσ (by positivity)
      linarith
    simp_rw [div_mul_eq_mul_div]
    rw [← add_div, div_eq_iff hdiff_ne, hh_eq, hb_eq]
    field_simp [hsh, hsb]
    ring
  refine ⟨hobj, ?_⟩
  have hmem := scarfOptimalLaw_mem_varianceAmbiguity (μ := μ) hσ hh hb
  rcases mem_varianceAmbiguity_iff.mp hmem with ⟨_, hid, hmean, _⟩
  rw [newsvendorObj_add_mean_eq hid hmean, hobj, add_comm]

/-! ### Mean-MAD (`p = 1`) robust Newsvendor -/

/-- Closed-form worst-case expected Newsvendor cost under mean-MAD ambiguity `madAmbiguity μ d`. -/
theorem mad_worstCase_newsvendorObj_eq {μ d h b q : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    sSup {newsvendorObj P h b q | P ∈ madAmbiguity μ d} =
      newsvendorLoss h b μ q + (h + b) * d / 2 := by
  have hne : (madAmbiguity μ d).Nonempty := by
    rcases hd.eq_or_lt with rfl | hd_pos
    · exact ⟨Measure.dirac μ, mem_madAmbiguity_iff.mpr ⟨Measure.dirac.isProbabilityMeasure,
        integrable_dirac (by simp), by simp, integrable_dirac (by simp), by simp⟩⟩
    · exact ⟨_, twoPointLaw_madTwoPointRight_mem hd_pos (by linarith : μ - d < μ - d / 2)⟩
  have hbdd : BddAbove ((fun P : Measure ℝ ↦ ∫ x, max (x - q) 0 ∂P) '' madAmbiguity μ d) := by
    rcases lt_trichotomy q μ with hlt | rfl | hgt
    · exact ⟨μ - q + d / 2, by rintro y ⟨P, hP, rfl⟩; exact integral_max_sub_le_mad_of_lt hlt hP⟩
    · exact ⟨d / 2, by rintro y ⟨P, hP, rfl⟩; exact (integral_max_sub_mad_of_eq rfl hP).le⟩
    · exact ⟨d / 2, by rintro y ⟨P, hP, rfl⟩; exact integral_max_sub_le_mad_of_gt hgt hP⟩
  rw [sSup_newsvendorObj_eq hne (add_nonneg hh hb)
    (fun P hP ↦ let h := mem_madAmbiguity_iff.mp hP; ⟨h.1, h.2.1, h.2.2.1⟩) hbdd]
  rcases lt_trichotomy q μ with hlt | rfl | hgt
  · rw [sSup_maxOperator_mad_of_lt hlt hd, newsvendorLoss_of_le hlt.le]; ring
  · rw [sSup_maxOperator_mad_of_eq rfl hd, newsvendorLoss_self]; ring
  · rw [sSup_maxOperator_mad_of_gt hgt hd, newsvendorLoss_of_ge hgt.le]; ring

/-- For `p = 1` (mean-MAD) and `0 < h`, `0 < b`, `q = μ` is the unique global minimizer of both
the worst-case expected Newsvendor cost (optimal value `(h + b) * d / 2`) and the shifted cost
`h * q + (b + h) * sSup E[max(X - q, 0)]` (optimal value `h * μ + (h + b) * d / 2`). -/
theorem isMinOn_mad_newsvendor_mu {μ d h b : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hb : 0 < b) :
    IsMinOn (fun q ↦ sSup {newsvendorObj P h b q | P ∈ madAmbiguity μ d}) Set.univ μ ∧
      (∀ q, IsMinOn (fun q' ↦ sSup {newsvendorObj P h b q' | P ∈ madAmbiguity μ d})
        Set.univ q → q = μ) ∧
      sSup {newsvendorObj P h b μ | P ∈ madAmbiguity μ d} = (h + b) * d / 2 := by
  have hval : ∀ q, sSup {newsvendorObj P h b q | P ∈ madAmbiguity μ d} =
      newsvendorLoss h b μ q + (h + b) * d / 2 :=
    fun q ↦ mad_worstCase_newsvendorObj_eq hd hh.le hb.le
  have hμ_val : sSup {newsvendorObj P h b μ | P ∈ madAmbiguity μ d} = (h + b) * d / 2 := by
    rw [hval μ, newsvendorLoss_self, zero_add]
  refine ⟨?_, ?_, hμ_val⟩
  · rw [isMinOn_iff]
    intro q _
    rw [hval q, hμ_val]
    linarith [newsvendorLoss_nonneg hh.le hb.le μ q]
  · intro q hq
    rw [isMinOn_iff] at hq
    have hle := hq μ (mem_univ μ)
    rw [hval q, hμ_val] at hle
    rcases lt_trichotomy q μ with hlt | rfl | hgt
    · rw [newsvendorLoss_of_le hlt.le] at hle; nlinarith
    · rfl
    · rw [newsvendorLoss_of_ge hgt.le] at hle; nlinarith

/-- Shifted mean-MAD Newsvendor optimality (`Applications.tex:61`): `q = μ` uniquely minimizes
`q ↦ h * q + (b + h) * sSup E[max(X - q, 0)]`, achieving `h * μ + (b + h) * d / 2`. -/
theorem isMinOn_mad_shifted_newsvendor_mu {μ d h b : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hb : 0 < b) :
    IsMinOn (fun q ↦ h * q + (b + h) * sSup {∫ x, max (x - q) 0 ∂P | P ∈ madAmbiguity μ d})
      Set.univ μ ∧
      (∀ q, IsMinOn (fun q' ↦ h * q' + (b + h) *
        sSup {∫ x, max (x - q') 0 ∂P | P ∈ madAmbiguity μ d}) Set.univ q → q = μ) ∧
      h * μ + (b + h) * sSup {∫ x, max (x - μ) 0 ∂P | P ∈ madAmbiguity μ d} =
        h * μ + (b + h) * d / 2 := by
  have hid : ∀ q : ℝ, h * q + (b + h) * sSup {∫ x, max (x - q) 0 ∂P | P ∈ madAmbiguity μ d} =
      sSup {newsvendorObj P h b q | P ∈ madAmbiguity μ d} + h * μ := fun q ↦ by
    have hne : (madAmbiguity μ d).Nonempty := by
      rcases hd.eq_or_lt with rfl | hd_pos
      · exact ⟨Measure.dirac μ, mem_madAmbiguity_iff.mpr ⟨Measure.dirac.isProbabilityMeasure,
          integrable_dirac (by simp), by simp, integrable_dirac (by simp), by simp⟩⟩
      · exact ⟨_, twoPointLaw_madTwoPointRight_mem hd_pos (by linarith : μ - d < μ - d / 2)⟩
    have hbdd : BddAbove ((fun P : Measure ℝ ↦ ∫ x, max (x - q) 0 ∂P) '' madAmbiguity μ d) := by
      rcases lt_trichotomy q μ with hlt | rfl | hgt
      · exact ⟨μ - q + d / 2, by rintro y ⟨P, hP, rfl⟩; exact integral_max_sub_le_mad_of_lt hlt hP⟩
      · exact ⟨d / 2, by rintro y ⟨P, hP, rfl⟩; exact (integral_max_sub_mad_of_eq rfl hP).le⟩
      · exact ⟨d / 2, by rintro y ⟨P, hP, rfl⟩; exact integral_max_sub_le_mad_of_gt hgt hP⟩
    rw [sSup_newsvendorObj_eq hne (add_nonneg hh.le hb.le)
      (fun P hP ↦ let h := mem_madAmbiguity_iff.mp hP; ⟨h.1, h.2.1, h.2.2.1⟩) hbdd]
    ring
  obtain ⟨hmin, huniq, hval⟩ := isMinOn_mad_newsvendor_mu (μ := μ) hd hh hb
  rw [isMinOn_iff] at hmin
  refine ⟨?_, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro q hq
    rw [hid q, hid μ]
    linarith [hmin q hq]
  · intro q hq
    rw [isMinOn_iff] at hq
    refine huniq q ?_
    rw [isMinOn_iff]
    intro q' hq'
    have hle := hq q' hq'
    rw [hid q, hid q'] at hle
    linarith
  · rw [hid μ, hval]; ring

/-! ### Case 1 Errata counterexamples for Section 4.1 -/

/-- **Erratum #1a counterexample (`Applications.tex:59`)**: at `μ = 1, σ = 1, h = 2, b = 8`, both
Scarf's unshifted expected cost (`4`) and shifted objective (`6`) differ from the printed formula
`μ + σ √(bh) = 1 + 4 = 5`. -/
theorem scarf_newsvendor_erratum_counterexample :
    newsvendorObj (scarfOptimalLaw 1 1 2 8) 2 8 (scarfOrderQty 1 1 2 8) = 4 ∧
      2 * scarfOrderQty 1 1 2 8 + (8 + 2) *
        (∫ x, max (x - scarfOrderQty 1 1 2 8) 0 ∂scarfOptimalLaw 1 1 2 8) = 6 ∧
      (1 : ℝ) + 1 * √(8 * 2) = 5 ∧
      newsvendorObj (scarfOptimalLaw 1 1 2 8) 2 8 (scarfOrderQty 1 1 2 8) ≠ 1 + 1 * √(8 * 2) ∧
      2 * scarfOrderQty 1 1 2 8 + (8 + 2) *
        (∫ x, max (x - scarfOrderQty 1 1 2 8) 0 ∂scarfOptimalLaw 1 1 2 8) ≠
        1 + 1 * √(8 * 2) := by
  obtain ⟨h1, h2⟩ := newsvendorObj_scarfOptimalLaw_eq (μ := 1) (σ := 1) (h := 2) (b := 8)
    one_pos zero_lt_two (by norm_num)
  have hsqrt : √(8 * 2 : ℝ) = 4 := by
    rw [show (8 * 2 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1' : newsvendorObj (scarfOptimalLaw 1 1 2 8) 2 8 (scarfOrderQty 1 1 2 8) = 4 := by
    rw [h1, hsqrt]; norm_num
  have h2' : 2 * scarfOrderQty 1 1 2 8 + (8 + 2) *
      (∫ x, max (x - scarfOrderQty 1 1 2 8) 0 ∂scarfOptimalLaw 1 1 2 8) = 6 := by
    rw [h2, hsqrt]; norm_num
  have h3' : (1 : ℝ) + 1 * √(8 * 2) = 5 := by rw [hsqrt]; norm_num
  refine ⟨h1', h2', h3', ?_, ?_⟩ <;> linarith

/-- **Erratum #1b counterexample (`Applications.tex:59-62`, `L59`)**: at `μ = 1, d = 1, h = 1,
b = 10`, ordering `q = 2 ≥ μ = 1` strictly increases both the worst-case expected Newsvendor cost
and the shifted objective relative to `q = 1`. -/
theorem mad_newsvendor_gt_mu_strictly_suboptimal :
    sSup {newsvendorObj P 1 10 1 | P ∈ madAmbiguity 1 1} = 11 / 2 ∧
      sSup {newsvendorObj P 1 10 2 | P ∈ madAmbiguity 1 1} = 13 / 2 ∧
      sSup {newsvendorObj P 1 10 1 | P ∈ madAmbiguity 1 1} <
        sSup {newsvendorObj P 1 10 2 | P ∈ madAmbiguity 1 1} ∧
      1 * 1 + (10 + 1) * sSup {∫ x, max (x - 1) 0 ∂P | P ∈ madAmbiguity 1 1} = 13 / 2 ∧
      1 * 2 + (10 + 1) * sSup {∫ x, max (x - 2) 0 ∂P | P ∈ madAmbiguity 1 1} = 15 / 2 := by
  have h1 : sSup {newsvendorObj P 1 10 1 | P ∈ madAmbiguity 1 1} = 11 / 2 := by
    rw [mad_worstCase_newsvendorObj_eq (μ := 1) (d := 1) (h := 1) (b := 10) (q := 1)
      zero_le_one zero_le_one (by norm_num), newsvendorLoss_self]
    norm_num
  have h2 : sSup {newsvendorObj P 1 10 2 | P ∈ madAmbiguity 1 1} = 13 / 2 := by
    rw [mad_worstCase_newsvendorObj_eq (μ := 1) (d := 1) (h := 1) (b := 10) (q := 2)
      zero_le_one zero_le_one (by norm_num), newsvendorLoss_of_ge (by norm_num)]
    norm_num
  have hs1 : (1 : ℝ) * 1 + (10 + 1) *
      sSup {∫ x, max (x - 1) 0 ∂P | P ∈ madAmbiguity 1 1} = 13 / 2 := by
    rw [sSup_maxOperator_mad_of_eq (t := 1) (μ := 1) (d := 1) rfl zero_le_one]; norm_num
  have hs2 : (1 : ℝ) * 2 + (10 + 1) *
      sSup {∫ x, max (x - 2) 0 ∂P | P ∈ madAmbiguity 1 1} = 15 / 2 := by
    rw [sSup_maxOperator_mad_of_gt (t := 2) (μ := 1) (d := 1) (by norm_num) zero_le_one]; norm_num
  exact ⟨h1, h2, by linarith, hs1, hs2⟩

end Papers.arxiv_2409_17962
