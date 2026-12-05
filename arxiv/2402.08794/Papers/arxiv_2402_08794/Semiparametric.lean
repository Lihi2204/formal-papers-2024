module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v1),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import Papers.arxiv_2402_08794.RecipeAndLocation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Basic

/-!
# Semiparametric Lower Bounds, Parametric Models, and M-Estimators

This module formalizes Section 4.3 of `arXiv:2402.08794v1`.

## Main declarations

- `Papers.arxiv_2402_08794.qmd_submodel_lower_bound`,
  `Papers.arxiv_2402_08794.qmd_submodel_lower_bound_quarter`: time-uniform estimation lower
  bounds along a one-dimensional QMD submodel (`sections/semiparametric-example.tex:96-156`).
- `Papers.arxiv_2402_08794.semiparametric_lower_bound_of_submodel`,
  `Papers.arxiv_2402_08794.mem_semiparametricTangentSpace_of_approx`,
  `Papers.arxiv_2402_08794.semiparametric_lower_bound`: Proposition
  `\label{prop:semiparam-lb}` (`sections/semiparametric-example.tex:86-95`) via submodel realization
  and $L^2(P)$-closure approximation in `MeasureTheory.semiparametricTangentSpace`.
- `Papers.arxiv_2402_08794.paramInfluence`,
  `Papers.arxiv_2402_08794.parametric_model_influence`,
  `Papers.arxiv_2402_08794.parametric_model_lower_bound`: Example
  `\label{example:parametric-models}` (`sections/semiparametric-example.tex:38-55, 166-186`).
- `Papers.arxiv_2402_08794.mEstimatorAsympCov`, `Papers.arxiv_2402_08794.m_estimator_influence`,
  `Papers.arxiv_2402_08794.m_estimator_lower_bound`: Example
  `\label{example:risk-minimizers}` (`sections/semiparametric-example.tex:58-81, 187-202`).

## Source correspondence

- `arXiv:2402.08794v1`:
  - `sections/semiparametric-example.tex`:
    `qmd_submodel_lower_bound`, `qmd_submodel_lower_bound_quarter`,
    `semiparametric_lower_bound_of_submodel`, `semiparametric_lower_bound`.
  - `sections/semiparametric-example.tex`:
    `paramInfluence`, `inner_paramInfluence_score`, `integral_paramInfluence_sq`,
    `parametric_model_influence`, `parametric_model_lower_bound`.
  - `sections/semiparametric-example.tex`:
    `mEstimatorAsympCov`, `integral_mEstimatorInfluence_sq`, `m_estimator_influence`,
    `m_estimator_lower_bound`.

## Formalization Notes

- As in `RecipeAndLocation.lean`, `cantor_recipe_lower_bound` yields `(1 / 12)` in place of the
  paper's `(1 / 4)` due to the 1-index offset in `sections/testing-lb.tex:5-6`.
- In `sections/semiparametric-example.tex:112-119`, passing from differentiability at `h = 0` to a
  uniform remainder `|θ(P_{h₁}) - θ(P_{h₂}) - c(h₁ - h₂)| ≤ δ|h₁ - h₂|` on a neighborhood `[-r, r]`
  (omitting `|h₁ - h₂|` in `± δ` at line 118) requires local uniform linear approximation (e.g.
  `C^1` regularity of `h ↦ θ(P_h)` at `0`) so `h ↦ θ(P_h)` is bi-Lipschitz near `0`.
- In `sections/semiparametric-example.tex:148-156`, taking `δ ↘ 0` and `M ↘ (1/2) ∫ g^2 dP` yields
  `∀ η > 0, ∃ᶠ n, (1 - η) (|c| / 12) √((1 - α) / ∫ g^2 dP) √(log log n / n) ≤ t n` (and `(1 / 16)`
  at `η = 1 / 4`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2402_08794

section QMDSubmodel

private noncomputable def ratEnum : ℕ → ℚ :=
  (exists_surjective_nat ℚ).choose

private lemma ratEnum_surjective : Function.Surjective ratEnum :=
  (exists_surjective_nat ℚ).choose_spec

private noncomputable def intervalDenseSeq (r : ℝ) (m : ℕ) : ℝ :=
  max (-r) (min r (ratEnum m : ℝ))

private lemma intervalDenseSeq_mem_Icc {r : ℝ} (hr : 0 < r) (m : ℕ) :
    intervalDenseSeq r m ∈ Set.Icc (-r) r := by
  dsimp [intervalDenseSeq]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma exists_intervalDenseSeq_lt {r : ℝ} (hr : 0 < r) {h : ℝ} (hh : h ∈ Set.Icc (-r) r)
    {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, |intervalDenseSeq r m - h| < ε := by
  rcases hh with ⟨hh1, hh2⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show h - ε < h + ε by linarith)
  obtain ⟨m, hm_eq⟩ := ratEnum_surjective q
  refine ⟨m, ?_⟩
  have hclamp : |max (-r) (min r (q : ℝ)) - h| ≤ |(q : ℝ) - h| := by
    rw [abs_le]
    have hq_abs : -ε < (q : ℝ) - h ∧ (q : ℝ) - h < ε := ⟨by linarith, by linarith⟩
    constructor
    · by_cases h1 : -r ≤ min r (q : ℝ)
      · rw [max_eq_right h1]
        by_cases h2 : r ≤ (q : ℝ)
        · rw [min_eq_left h2]; linarith [abs_nonneg ((q : ℝ) - h)]
        · push Not at h2; rw [min_eq_right h2.le]; exact neg_abs_le _
      · push Not at h1
        rw [max_eq_left h1.le]
        have hq_lt_neg_r : (q : ℝ) < -r := by
          rcases min_lt_iff.mp h1 with hbad | hq
          · linarith
          · exact hq
        linarith [neg_abs_le ((q : ℝ) - h)]
    · by_cases h1 : -r ≤ min r (q : ℝ)
      · rw [max_eq_right h1]
        have hsub : min r (q : ℝ) - h ≤ (q : ℝ) - h := sub_le_sub_right (min_le_right r (q : ℝ)) h
        exact hsub.trans (le_abs_self _)
      · push Not at h1; rw [max_eq_left h1.le]; linarith [abs_nonneg ((q : ℝ) - h)]
  have hq_lt : |(q : ℝ) - h| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
  dsimp [intervalDenseSeq]
  rw [hm_eq]
  exact hclamp.trans_lt hq_lt

private lemma exists_approxSubmodelIdx {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ h ∈ Set.Icc (-r) r, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f h| < δ)
    {ε : ℝ} (hε : 0 < ε) (ϑ : ℝ) :
    ∃ m : ℕ, |ϑ - f (u m)| < (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) + ε := by
  have hne : Nonempty (Set.Icc (-r) r) := ⟨⟨0, by linarith, by linarith⟩⟩
  obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt (f := fun h : Set.Icc (-r) r ↦ |ϑ - f h.1|)
    (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨m, hm⟩ := hu h.1 h.2 (ε / 2) (half_pos hε)
  refine ⟨m, ?_⟩
  calc |ϑ - f (u m)|
      = |(ϑ - f h.1) + (f h.1 - f (u m))| := by ring_nf
    _ ≤ |ϑ - f h.1| + |f h.1 - f (u m)| := abs_add_le _ _
    _ = |ϑ - f h.1| + |f (u m) - f h.1| := by rw [abs_sub_comm (f h.1) (f (u m))]
    _ < ((⨅ w : Set.Icc (-r) r, |ϑ - f w.1|) + ε / 2) + ε / 2 := add_lt_add hh hm
    _ = (⨅ w : Set.Icc (-r) r, |ϑ - f w.1|) + ε := by ring

private noncomputable def approxSubmodelIdx {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ h ∈ Set.Icc (-r) r, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f h| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_approxSubmodelIdx hr f u hu hε ϑ)

private lemma approxSubmodelIdx_spec {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ h ∈ Set.Icc (-r) r, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f h| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) :
    |ϑ - f (u (approxSubmodelIdx hr f u hu ε hε ϑ))| <
      (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) + ε := by
  classical
  exact Nat.find_spec (exists_approxSubmodelIdx hr f u hu hε ϑ)

private lemma approxSubmodelIdx_min {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ h ∈ Set.Icc (-r) r, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f h| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) {j : ℕ}
    (hj : j < approxSubmodelIdx hr f u hu ε hε ϑ) :
    ¬ |ϑ - f (u j)| < (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) + ε := by
  classical
  exact Nat.find_min (exists_approxSubmodelIdx hr f u hu hε ϑ) hj

private lemma approxSubmodelIdx_le {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ h ∈ Set.Icc (-r) r, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f h| < δ)
    (ε : ℝ) (hε : 0 < ε) (ϑ : ℝ) {m : ℕ}
    (hm : |ϑ - f (u m)| < (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) + ε) :
    approxSubmodelIdx hr f u hu ε hε ϑ ≤ m := by
  classical
  exact Nat.find_le hm

private lemma continuous_iInf_submodel {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    Continuous (fun ϑ : ℝ ↦ ⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) := by
  let _ : Nonempty (Set.Icc (-r) r) := ⟨⟨0, by linarith, by linarith⟩⟩
  refine continuous_iff_continuousAt.mpr fun ϑ₀ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  refine ⟨δ, hδ, fun {ϑ} hϑ ↦ ?_⟩
  rw [Real.dist_eq] at hϑ ⊢
  have hbdd : ∀ x : ℝ, BddBelow (Set.range fun h : Set.Icc (-r) r ↦ |x - f h.1|) :=
    fun x ↦ ⟨0, by rintro _ ⟨h, rfl⟩; positivity⟩
  have h1 : (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) -
      (⨅ h : Set.Icc (-r) r, |ϑ₀ - f h.1|) ≤ |ϑ - ϑ₀| := by
    have hle : (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) - |ϑ - ϑ₀| ≤
        ⨅ h : Set.Icc (-r) r, |ϑ₀ - f h.1| := by
      refine le_ciInf fun h ↦ ?_
      have hv := ciInf_le (hbdd ϑ) h
      have htri : |ϑ - f h.1| ≤ |ϑ - ϑ₀| + |ϑ₀ - f h.1| := by
        calc |ϑ - f h.1| = |(ϑ - ϑ₀) + (ϑ₀ - f h.1)| := by ring_nf
          _ ≤ |ϑ - ϑ₀| + |ϑ₀ - f h.1| := abs_add_le _ _
      linarith
    linarith
  have h2 : (⨅ h : Set.Icc (-r) r, |ϑ₀ - f h.1|) -
      (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) ≤ |ϑ - ϑ₀| := by
    have hle : (⨅ h : Set.Icc (-r) r, |ϑ₀ - f h.1|) - |ϑ - ϑ₀| ≤
        ⨅ h : Set.Icc (-r) r, |ϑ - f h.1| := by
      refine le_ciInf fun h ↦ ?_
      have hv := ciInf_le (hbdd ϑ₀) h
      have htri : |ϑ₀ - f h.1| ≤ |ϑ - ϑ₀| + |ϑ - f h.1| := by
        calc |ϑ₀ - f h.1| = |(ϑ₀ - ϑ) + (ϑ - f h.1)| := by ring_nf
          _ ≤ |ϑ₀ - ϑ| + |ϑ - f h.1| := abs_add_le _ _
          _ = |ϑ - ϑ₀| + |ϑ - f h.1| := by rw [abs_sub_comm]
      linarith
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma measurable_approxSubmodelProj {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ h ∈ Set.Icc (-r) r, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f h| < δ)
    (ε : ℝ) (hε : 0 < ε) :
    Measurable (fun ϑ : ℝ ↦ u (approxSubmodelIdx hr f u hu ε hε ϑ)) := by
  let B : ℕ → Set ℝ := fun m ↦
    {ϑ : ℝ | |ϑ - f (u m)| < (⨅ h : Set.Icc (-r) r, |ϑ - f h.1|) + ε}
  have hB_open : ∀ m : ℕ, IsOpen (B m) := fun m ↦ by
    refine isOpen_lt ?_ ((continuous_iInf_submodel hr f).add continuous_const)
    exact (continuous_id.sub continuous_const).abs
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦ (hB_open m).measurableSet
  let A : ℕ → Set ℝ := fun m ↦ B m ∩ ⋂ j < m, (B j)ᶜ
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    (hB_meas m).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hB_meas j).compl)
  have hmemA : ∀ ϑ : ℝ, ϑ ∈ A (approxSubmodelIdx hr f u hu ε hε ϑ) := fun ϑ ↦
    ⟨approxSubmodelIdx_spec hr f u hu ε hε ϑ,
      Set.mem_iInter₂.mpr fun j hj ↦ approxSubmodelIdx_min hr f u hu ε hε ϑ hj⟩
  have huniq : ∀ (ϑ : ℝ) (m : ℕ), ϑ ∈ A m → approxSubmodelIdx hr f u hu ε hε ϑ = m := by
    intro ϑ m ⟨hBm, hmin⟩
    have hle : approxSubmodelIdx hr f u hu ε hε ϑ ≤ m := approxSubmodelIdx_le hr f u hu ε hε ϑ hBm
    have hge : m ≤ approxSubmodelIdx hr f u hu ε hε ϑ := by
      by_contra hlt
      push Not at hlt
      exact Set.mem_iInter₂.mp hmin (approxSubmodelIdx hr f u hu ε hε ϑ) hlt
        (approxSubmodelIdx_spec hr f u hu ε hε ϑ)
    exact le_antisymm hle hge
  intro s hs
  classical
  have hpre : (fun ϑ : ℝ ↦ u (approxSubmodelIdx hr f u hu ε hε ϑ)) ⁻¹' s =
      ⋃ m : ℕ, if u m ∈ s then A m else ∅ := by
    ext ϑ
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hϑ
      refine ⟨approxSubmodelIdx hr f u hu ε hε ϑ, ?_⟩
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hϑ hnot]
      exact hmemA ϑ
    · rintro ⟨m, hm⟩
      by_cases hum : u m ∈ s
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hum hnot] at hm
        rwa [huniq ϑ m hm]
      · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hum] at hm
        exact absurd hm (Set.notMem_empty ϑ)
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ ?_
  split_ifs
  · exact hA_meas m
  · exact MeasurableSet.empty

private lemma estimator_reparam_of_biLipschitz {𝒳 : Type*} [MeasurableSpace 𝒳]
    {model : Set (Measure 𝒳)} {P_path : ℝ → Measure 𝒳} {θ : Measure 𝒳 → ℝ}
    {r L_lo L_hi δ₂ α : ℝ} {t : ℕ → ℝ} {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hr : 0 < r) (hL_lo : 0 < L_lo) (hL_hi : 0 < L_hi) (hδ₂ : 0 < δ₂)
    (hmem : ∀ h ∈ Set.Icc (-r) r, P_path h ∈ model)
    (hprob : ∀ h ∈ Set.Icc (-r) r, IsProbabilityMeasure (P_path h))
    (hbilip : ∀ h₁ ∈ Set.Icc (-r) r, ∀ h₂ ∈ Set.Icc (-r) r,
      L_lo * |h₁ - h₂| ≤ |θ (P_path h₁) - θ (P_path h₂)| ∧
        |θ (P_path h₁) - θ (P_path h₂)| ≤ L_hi * |h₁ - h₂|)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∃ (θ' : Measure 𝒳 → ℝ) (hHat : (n : ℕ) → (Fin n → 𝒳) → ℝ),
      (∀ h ∈ Set.Icc (-r) r, θ' (P_path h) = h) ∧
        IsTimeUniformEstimator (P_path '' Set.Icc (-r) r) θ' α
          (fun n ↦ ((2 + δ₂ / L_lo) / L_lo) * t n) hHat := by
  classical
  obtain ⟨hθ_meas, hθ_cov⟩ := isTimeUniformEstimator_iff.mp hest
  let θ' : Measure 𝒳 → ℝ := fun Q ↦
    if hQ : ∃ h ∈ Set.Icc (-r) r, P_path h = Q then Classical.choose hQ else 0
  have hθ'_id : ∀ h ∈ Set.Icc (-r) r, θ' (P_path h) = h := by
    intro h hh
    have hex : ∃ h' ∈ Set.Icc (-r) r, P_path h' = P_path h := ⟨h, hh, rfl⟩
    dsimp [θ']
    simp only [hex, ↓reduceDIte]
    obtain ⟨hh'_mem, hh'_eq⟩ := Classical.choose_spec hex
    have hdiff0 : |θ (P_path (Classical.choose hex)) - θ (P_path h)| = 0 := by
      rw [hh'_eq, sub_self, abs_zero]
    have hle0 : L_lo * |Classical.choose hex - h| ≤ 0 :=
      (hbilip _ hh'_mem _ hh).1.trans_eq hdiff0
    have habs0 : |Classical.choose hex - h| = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle0 hL_lo) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  let f : ℝ → ℝ := fun h ↦ θ (P_path h)
  let u : ℕ → ℝ := intervalDenseSeq r
  have hu_mem : ∀ m : ℕ, u m ∈ Set.Icc (-r) r := intervalDenseSeq_mem_Icc hr
  have hu : ∀ h ∈ Set.Icc (-r) r, ∀ δ > 0, ∃ m : ℕ, |f (u m) - f h| < δ := by
    intro h hh δ hδ
    obtain ⟨m, hm⟩ := exists_intervalDenseSeq_lt hr hh (show 0 < δ / L_hi by positivity)
    refine ⟨m, ?_⟩
    calc |f (u m) - f h| ≤ L_hi * |u m - h| := (hbilip (u m) (hu_mem m) h hh).2
      _ < L_hi * (δ / L_hi) := mul_lt_mul_of_pos_left hm hL_hi
      _ = δ := mul_div_cancel₀ δ hL_hi.ne'
  let projPos : ℝ → ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then fun ϑ ↦ u (approxSubmodelIdx hr f u hu ε hε ϑ) else fun _ ↦ 0
  let projZero : ℝ → ℝ := fun ϑ ↦
    ENNReal.toReal
      (Filter.liminf
        (fun k : ℕ ↦
          ENNReal.ofReal
            (u (approxSubmodelIdx hr f u hu (1 / ((k : ℝ) + 1)) (by positivity) ϑ) + r))
        Filter.atTop) - r
  have hprojZero_meas : Measurable projZero := by
    refine Measurable.sub ?_ measurable_const
    refine ENNReal.measurable_toReal.comp (Measurable.liminf fun k ↦ ?_)
    exact Measurable.ennreal_ofReal
      ((measurable_approxSubmodelProj hr f u hu (1 / ((k : ℝ) + 1)) (by positivity)).add
        measurable_const)
  let proj : ℕ → ℝ → ℝ := fun n ↦
    if htn : 0 < t n then
      projPos ((δ₂ / L_lo) * t n)
    else
      projZero
  have hproj_meas : ∀ n : ℕ, Measurable (proj n) := fun n ↦ by
    dsimp [proj, projPos]
    split_ifs with htn hpos
    · exact measurable_approxSubmodelProj hr f u hu ((δ₂ / L_lo) * t n) hpos
    · exact absurd (by positivity : 0 < (δ₂ / L_lo) * t n) hpos
    · exact hprojZero_meas
  let hHat : (n : ℕ) → (Fin n → 𝒳) → ℝ := fun n x ↦ proj n (θHat n x)
  refine ⟨θ', hHat, hθ'_id, ?_⟩
  rw [isTimeUniformEstimator_iff]
  refine ⟨fun n ↦ (hproj_meas n).comp (hθ_meas n), ?_⟩
  rintro Q ⟨h, hh, rfl⟩
  have : IsProbabilityMeasure (P_path h) := hprob h hh
  rw [hθ'_id h hh]
  let E : Set (ℕ → 𝒳) :=
    {ω : ℕ → 𝒳 | ∀ n : ℕ, 1 ≤ n → |θHat n (fun i : Fin n ↦ ω i) - θ (P_path h)| ≤ t n}
  have hE_sub : E ⊆
      {ω : ℕ → 𝒳 |
        ∀ n : ℕ, 1 ≤ n → |hHat n (fun i : Fin n ↦ ω i) - h| ≤ ((2 + δ₂ / L_lo) / L_lo) * t n} := by
    intro ω hω n hn1
    have hωn : |θHat n (fun i : Fin n ↦ ω i) - f h| ≤ t n := hω n hn1
    set ϑ : ℝ := θHat n (fun i : Fin n ↦ ω i)
    have hbdd : BddBelow (Set.range fun z : Set.Icc (-r) r ↦ |ϑ - f z.1|) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩
    have hinf_le : (⨅ z : Set.Icc (-r) r, |ϑ - f z.1|) ≤ t n :=
      (ciInf_le hbdd ⟨h, hh⟩).trans hωn
    dsimp [hHat, proj, projPos]
    split_ifs with htn hε
    · set ε : ℝ := (δ₂ / L_lo) * t n
      set m : ℕ := approxSubmodelIdx hr f u hu ε hε ϑ
      have hm_lt : |ϑ - f (u m)| < (⨅ z : Set.Icc (-r) r, |ϑ - f z.1|) + ε :=
        approxSubmodelIdx_spec hr f u hu ε hε ϑ
      have hf_diff : |f (u m) - f h| ≤ 2 * t n + ε := by
        calc |f (u m) - f h|
            = |(f (u m) - ϑ) + (ϑ - f h)| := by ring_nf
          _ ≤ |f (u m) - ϑ| + |ϑ - f h| := abs_add_le _ _
          _ = |ϑ - f (u m)| + |ϑ - f h| := by rw [abs_sub_comm (f (u m)) ϑ]
          _ ≤ ((⨅ z : Set.Icc (-r) r, |ϑ - f z.1|) + ε) + t n := add_le_add hm_lt.le hωn
          _ ≤ (t n + ε) + t n := by linarith
          _ = 2 * t n + ε := by ring
      have hbilip_m := (hbilip (u m) (hu_mem m) h hh).1
      have hmul := mul_le_mul_of_nonneg_left (hbilip_m.trans hf_diff) (inv_nonneg.mpr hL_lo.le)
      have hcancel : L_lo⁻¹ * (L_lo * |u m - h|) = |u m - h| := by field_simp [hL_lo.ne']
      rw [hcancel] at hmul
      calc |u m - h| ≤ L_lo⁻¹ * (2 * t n + ε) := hmul
        _ = ((2 + δ₂ / L_lo) / L_lo) * t n := by dsimp [ε]; ring
    · exact absurd (by positivity : 0 < (δ₂ / L_lo) * t n) hε
    · push Not at htn
      have htn0 : t n = 0 := le_antisymm htn ((abs_nonneg _).trans hωn)
      have hϑ_eq : ϑ = f h := sub_eq_zero.mp (abs_nonpos_iff.mp (hωn.trans_eq htn0))
      rw [htn0, mul_zero]
      let seq : ℕ → ℝ := fun k ↦
        u (approxSubmodelIdx hr f u hu (1 / ((k : ℝ) + 1)) (by positivity) ϑ)
      have hseq_tendsto : Tendsto seq atTop (𝓝 h) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨K, hK⟩ := exists_nat_gt ((L_lo * η)⁻¹)
        refine ⟨K, fun k hk ↦ ?_⟩
        rw [Real.dist_eq]
        set mk : ℕ := approxSubmodelIdx hr f u hu (1 / ((k : ℝ) + 1)) (by positivity) ϑ
        have hmk_lt :
            |ϑ - f (u mk)| < (⨅ z : Set.Icc (-r) r, |ϑ - f z.1|) + 1 / ((k : ℝ) + 1) :=
          approxSubmodelIdx_spec hr f u hu (1 / ((k : ℝ) + 1)) (by positivity) ϑ
        have hinf0 : (⨅ z : Set.Icc (-r) r, |ϑ - f z.1|) ≤ 0 :=
          (ciInf_le hbdd ⟨h, hh⟩).trans_eq (by rw [hϑ_eq, sub_self, abs_zero])
        have hdiff_lt : |f (u mk) - f h| < 1 / ((k : ℝ) + 1) := by
          rw [abs_sub_comm, ← hϑ_eq]
          linarith
        have hbilip_k := (hbilip (u mk) (hu_mem mk) h hh).1
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hK_le : (L_lo * η)⁻¹ < (k : ℝ) + 1 := by
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h1_lt : 1 / ((k : ℝ) + 1) < L_lo * η := by
          rw [one_div, inv_lt_comm₀ hk_pos (by positivity)]
          exact hK_le
        have hmul : L_lo * |u mk - h| < L_lo * η := hbilip_k.trans_lt (hdiff_lt.trans h1_lt)
        exact lt_of_mul_lt_mul_left hmul hL_lo.le
      have hofReal_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (seq k + r)) atTop
          (𝓝 (ENNReal.ofReal (h + r))) :=
        (ENNReal.continuous_ofReal.tendsto (h + r)).comp (hseq_tendsto.add tendsto_const_nhds)
      have hliminf_eq :
          Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (seq k + r)) atTop = ENNReal.ofReal (h + r) :=
        hofReal_lim.liminf_eq
      have hproj_eq : projZero ϑ = h := by
        dsimp [projZero]
        change ENNReal.toReal (Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (seq k + r)) atTop) - r = h
        rw [hliminf_eq, ENNReal.toReal_ofReal (by linarith [hh.1])]
        ring
      rw [hproj_eq, sub_self, abs_zero]
  exact (hθ_cov (P_path h) (hmem h hh)).trans (measureReal_mono hE_sub (measure_ne_top _ _))

/-- Local uniform linear approximation implies differentiability at `0`. -/
theorem tendsto_slope_of_local_linear {f : ℝ → ℝ} {c : ℝ}
    (hlin : ∀ δ > 0, ∃ r > 0, ∀ h₁ ∈ Set.Icc (-r) r, ∀ h₂ ∈ Set.Icc (-r) r,
      |f h₁ - f h₂ - c * (h₁ - h₂)| ≤ δ * |h₁ - h₂|) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (f h - f 0)) (𝓝[≠] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r, hr, hr_bound⟩ := hlin (ε / 2) (half_pos hε)
  refine ⟨r, hr, fun {h} hh_ne hh_ball ↦ ?_⟩
  have hh0 : h ≠ 0 := hh_ne
  have hh_lt : |h| < r := by simpa [Real.dist_eq] using hh_ball
  have hh_mem : h ∈ Set.Icc (-r) r := abs_le.mp hh_lt.le
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, by linarith⟩
  have hb := hr_bound h hh_mem 0 h0_mem
  simp only [sub_zero] at hb
  rw [Real.dist_eq]
  have h_eq : h⁻¹ * (f h - f 0) - c = h⁻¹ * (f h - f 0 - c * h) := by field_simp [hh0]
  rw [h_eq, abs_mul, abs_inv]
  have hpos_h : 0 < |h| := abs_pos.mpr hh0
  calc |h|⁻¹ * |f h - f 0 - c * h|
      ≤ |h|⁻¹ * ((ε / 2) * |h|) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos_h.le)
    _ = ε / 2 := by field_simp [hpos_h.ne']
    _ < ε := half_lt_self hε

/-- Continuous differentiability near `0` implies local uniform linear approximation. -/
theorem local_linear_of_hasDerivAt_continuousAt {f f' : ℝ → ℝ}
    (hcont : ContinuousAt f' 0)
    (hderiv : ∀ᶠ h in 𝓝 0, HasDerivAt f (f' h) h) :
    ∀ δ > 0, ∃ r > 0, ∀ h₁ ∈ Set.Icc (-r) r, ∀ h₂ ∈ Set.Icc (-r) r,
      |f h₁ - f h₂ - f' 0 * (h₁ - h₂)| ≤ δ * |h₁ - h₂| := by
  intro δ hδ
  have hnear : ∀ᶠ h in 𝓝 0, |f' h - f' 0| ≤ δ := by
    have hball : ∀ᶠ h in 𝓝 0, dist (f' h) (f' 0) < δ :=
      Metric.tendsto_nhds.mp hcont.tendsto δ hδ
    exact hball.mono fun h hh ↦ by rw [Real.dist_eq] at hh; exact hh.le
  obtain ⟨r, hr, hr_all⟩ := Metric.eventually_nhds_iff.mp (hderiv.and hnear)
  refine ⟨r / 2, half_pos hr, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  let g : ℝ → ℝ := fun h ↦ f h - f' 0 * h
  have hg_deriv : ∀ h ∈ Set.Icc (-r / 2) (r / 2), HasDerivWithinAt g (f' h - f' 0)
      (Set.Icc (-r / 2) (r / 2)) h := by
    intro h hh
    have hh_ball : dist h 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hh.1, hh.2]
    have hd := ((hr_all hh_ball).1.fun_sub ((hasDerivAt_id h).const_mul (f' 0)))
    simpa [g, mul_one] using hd.hasDerivWithinAt
  have hh₁' : h₁ ∈ Set.Icc (-r / 2) (r / 2) := by simpa [neg_div] using hh₁
  have hh₂' : h₂ ∈ Set.Icc (-r / 2) (r / 2) := by simpa [neg_div] using hh₂
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
    (fun h hh ↦ by
      have hh_ball : dist h 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hh.1, hh.2]
      simpa [Real.norm_eq_abs] using (hr_all hh_ball).2)
    (convex_Icc (-r / 2) (r / 2)) hh₂' hh₁'
  have hsub : g h₁ - g h₂ = f h₁ - f h₂ - f' 0 * (h₁ - h₂) := by dsimp [g]; ring
  simpa [Real.norm_eq_abs, hsub] using hmvt

/-- **One-dimensional QMD submodel lower bound (`sections/semiparametric-example.tex:96-156`)**:
if `P_path : ℝ → Measure 𝒳` is a measurable submodel in `model` through `P` with DQM score `g`
(`0 < ∫ x, (g x) ^ 2 ∂P`), local quadratic KL growth above `(1 / 2) ∫ g^2 dP`, and local linear
functional expansion with nonzero slope `c`, then every `(α, t)` time-uniform estimator satisfies
`t n ≥ (1 - η) (|c| / 12) √((1 - α) / ∫ g^2 dP) √(log log n / n)` infinitely often for every
`η > 0`. -/
theorem qmd_submodel_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P] {θ : Measure 𝒳 → ℝ}
    {g : Lp ℝ 2 P} {c α : ℝ} {t : ℕ → ℝ} {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP_meas : Measurable P_path)
    (hmodel : HasModelDQMScoreAt model P_path P g)
    (hg_pos : 0 < ∫ x, (g x) ^ 2 ∂P)
    (hkl : ∀ M > (1 / 2 : ℝ) * ∫ x, (g x) ^ 2 ∂P, ∃ r₀ > 0,
      ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
        klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2))
    (hlin : ∀ δ > 0, ∃ r₁ > 0, ∀ h₁ ∈ Set.Icc (-r₁) r₁, ∀ h₂ ∈ Set.Icc (-r₁) r₁,
      |θ (P_path h₁) - θ (P_path h₂) - c * (h₁ - h₂)| ≤ δ * |h₁ - h₂|)
    (hc : c ≠ 0)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∀ η > 0, ∃ᶠ n : ℕ in Filter.atTop,
      (1 - η) * (|c| / 12) * Real.sqrt ((1 - α) / ∫ x, (g x) ^ 2 ∂P) *
        Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  set I_g : ℝ := ∫ x, (g x) ^ 2 ∂P
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨hmem_nhds, _, hprob_nhds, _⟩ := hasModelDQMScoreAt_iff.mp hmodel
  have hstep : ∀ (δ M : ℝ), 0 < δ → δ < |c| → (1 / 2 : ℝ) * I_g < M →
      ∃ᶠ n : ℕ in Filter.atTop,
        ((|c| - δ) / 2) * Real.sqrt ((1 - α) / (72 * M)) *
          Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
    intro δ M hδ0 hδc hM_gt
    have hM_pos : 0 < M := by linarith
    let δ₁ : ℝ := δ / 2
    have hδ₁0 : 0 < δ₁ := half_pos hδ0
    have hδ₁c : δ₁ < |c| := by dsimp [δ₁]; linarith
    let δ₂ : ℝ := δ * (|c| - δ₁) / (|c| - δ)
    have hδ₂0 : 0 < δ₂ := by dsimp [δ₂]; positivity
    obtain ⟨r₀, hr₀, hkl_r₀⟩ := hkl M hM_gt
    obtain ⟨r₁, hr₁, hlin_r₁⟩ := hlin δ₁ hδ₁0
    obtain ⟨r₂, hr₂, hr₂_all⟩ := Metric.eventually_nhds_iff.mp (hmem_nhds.and hprob_nhds)
    let r : ℝ := min (min r₀ r₁) (r₂ / 2)
    have hr : 0 < r := by positivity
    have hr_le_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le_r₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hr_lt_r₂ : r < r₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂)
    have hmem_r : ∀ h ∈ Set.Icc (-r) r, P_path h ∈ model := fun h hh ↦
      (hr₂_all (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.mpr hh).trans_lt hr_lt_r₂)).1
    have hprob_r : ∀ h ∈ Set.Icc (-r) r, IsProbabilityMeasure (P_path h) := fun h hh ↦
      (hr₂_all (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.mpr hh).trans_lt hr_lt_r₂)).2
    have hbilip : ∀ h₁ ∈ Set.Icc (-r) r, ∀ h₂ ∈ Set.Icc (-r) r,
        (|c| - δ₁) * |h₁ - h₂| ≤ |θ (P_path h₁) - θ (P_path h₂)| ∧
          |θ (P_path h₁) - θ (P_path h₂)| ≤ (|c| + δ₁) * |h₁ - h₂| := by
      intro h₁ hh₁ h₂ hh₂
      have hh₁' : h₁ ∈ Set.Icc (-r₁) r₁ := ⟨by linarith [hh₁.1], by linarith [hh₁.2]⟩
      have hh₂' : h₂ ∈ Set.Icc (-r₁) r₁ := ⟨by linarith [hh₂.1], by linarith [hh₂.2]⟩
      have hb := hlin_r₁ h₁ hh₁' h₂ hh₂'
      constructor
      · have htri : |c| * |h₁ - h₂| - |θ (P_path h₁) - θ (P_path h₂)| ≤
            |θ (P_path h₁) - θ (P_path h₂) - c * (h₁ - h₂)| := by
          rw [← abs_mul]
          exact abs_sub_abs_le_abs_sub (c * (h₁ - h₂)) (θ (P_path h₁) - θ (P_path h₂)) |>.trans_eq
            (abs_sub_comm _ _)
        linarith
      · have htri : |θ (P_path h₁) - θ (P_path h₂)| - |c| * |h₁ - h₂| ≤
            |θ (P_path h₁) - θ (P_path h₂) - c * (h₁ - h₂)| := by
          rw [← abs_mul]
          exact abs_sub_abs_le_abs_sub (θ (P_path h₁) - θ (P_path h₂)) (c * (h₁ - h₂))
        linarith
    obtain ⟨θ', hHat, hθ'_id, hest'⟩ := estimator_reparam_of_biLipschitz hr
      (by linarith : 0 < |c| - δ₁) (by linarith : 0 < |c| + δ₁) hδ₂0 hmem_r hprob_r hbilip hest
    have hsub_eq : Set.Icc (-r) (-r + 2 * r) = Set.Icc (-r) r := by ring_nf
    have hkl_r : ∀ h₁ ∈ Set.Icc (-r) (-r + 2 * r), ∀ h₂ ∈ Set.Icc (-r) (-r + 2 * r),
        klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2) := by
      intro h₁ hh₁ h₂ hh₂
      rw [hsub_eq] at hh₁ hh₂
      exact hkl_r₀ h₁ ⟨by linarith [hh₁.1], by linarith [hh₁.2]⟩
        h₂ ⟨by linarith [hh₂.1], by linarith [hh₂.2]⟩
    have hcantor := cantor_recipe_lower_bound (Θ := Set.Icc (-r) r) (hsub_eq ▸ Set.Subset.rfl)
      (by positivity : 0 < 2 * r)
      (fun h (hh : h ∈ Set.Icc (-r) r) ↦ (⟨h, hh, rfl⟩ : P_path h ∈ P_path '' Set.Icc (-r) r))
      hprob_r hθ'_id hP_meas hM_pos hα1 hkl_r hest'
    refine hcantor.mono fun n hn ↦ ?_
    have hscale : ((2 + δ₂ / (|c| - δ₁)) / (|c| - δ₁)) = 2 / (|c| - δ) := by
      have h1 : |c| - δ₁ ≠ 0 := by dsimp [δ₁]; linarith
      have h2 : |c| - δ ≠ 0 := by linarith
      have hδ₂_div : δ₂ / (|c| - δ₁) = δ / (|c| - δ) := by
        dsimp [δ₂]
        rw [div_div, mul_comm (|c| - δ), ← div_div, mul_div_cancel_right₀ _ h1]
      have hnum : 2 + δ₂ / (|c| - δ₁) = (2 * (|c| - δ₁)) / (|c| - δ) := by
        rw [hδ₂_div, add_div' _ _ _ h2, eq_div_iff h2, div_mul_cancel₀ _ h2]
        dsimp [δ₁]
        ring
      rw [hnum, div_div, mul_comm (|c| - δ), ← div_div, mul_div_cancel_right₀ _ h1]
    rw [hscale] at hn
    have hpos_fac : 0 < (|c| - δ) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hn hpos_fac.le
    have hcancel : ((|c| - δ) / 2) * ((2 / (|c| - δ)) * t n) = t n := by
      have h2 : |c| - δ ≠ 0 := by linarith
      field_simp [h2]
    rwa [hcancel, ← mul_assoc] at hmul
  intro η hη
  by_cases hη1 : η < 1
  · have h1η : 0 < 1 - η := sub_pos.mpr hη1
    let δ : ℝ := (1 - Real.sqrt (1 - η)) * |c|
    let M : ℝ := I_g / (2 * (1 - η))
    have hsqrt_lt1 : Real.sqrt (1 - η) < 1 :=
      (Real.sqrt_lt_sqrt h1η.le (sub_lt_self 1 hη)).trans_eq Real.sqrt_one
    have hδ0 : 0 < δ := mul_pos (sub_pos.mpr hsqrt_lt1) hc_pos
    have hδc : δ < |c| := by
      dsimp [δ]
      nlinarith [Real.sqrt_pos.mpr h1η]
    have hM_gt : (1 / 2 : ℝ) * I_g < M := by
      have hhalf : (1 / 2 : ℝ) * I_g = I_g / 2 := by ring
      rw [hhalf]
      dsimp [M]
      exact div_lt_div_of_pos_left hg_pos (by positivity) (by linarith)
    refine (hstep δ M hδ0 hδc hM_gt).mono fun n hn ↦ ?_
    refine le_trans ?_ hn
    have h_eq : (1 - η) * (|c| / 12) * Real.sqrt ((1 - α) / I_g) =
        ((|c| - δ) / 2) * Real.sqrt ((1 - α) / (72 * M)) := by
      have hcd : |c| - δ = Real.sqrt (1 - η) * |c| := by dsimp [δ]; ring
      have h72M : (1 - α) / (72 * M) = (1 - η) * ((1 - α) / (36 * I_g)) := by
        dsimp [M]
        field_simp [h1η.ne', hg_pos.ne']
        ring
      have h36 : Real.sqrt ((1 - α) / (36 * I_g)) = (1 / 6) * Real.sqrt ((1 - α) / I_g) := by
        rw [show (1 - α) / (36 * I_g) = ((1 / 6 : ℝ) ^ 2) * ((1 - α) / I_g) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [hcd, h72M, Real.sqrt_mul h1η.le, h36]
      calc (1 - η) * (|c| / 12) * Real.sqrt ((1 - α) / I_g)
          = (Real.sqrt (1 - η) ^ 2) * (|c| / 12) * Real.sqrt ((1 - α) / I_g) := by
            rw [Real.sq_sqrt h1η.le]
        _ = Real.sqrt (1 - η) * |c| / 2 *
              (Real.sqrt (1 - η) * (1 / 6 * Real.sqrt ((1 - α) / I_g))) := by ring
    rw [h_eq]
  · push Not at hη1
    have hhalf_c : 0 < |c| - |c| / 2 := by linarith
    refine (hstep (|c| / 2) I_g (half_pos hc_pos) (half_lt_self hc_pos) (by linarith)).mono
      fun n hn ↦ ?_
    have hnonpos : (1 - η) * (|c| / 12) * Real.sqrt ((1 - α) / I_g) *
        Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
          (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    exact hnonpos.trans ((by positivity : 0 ≤ ((|c| - |c| / 2) / 2) *
      Real.sqrt ((1 - α) / (72 * I_g)) *
      Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))).trans hn)

/-- Instantiation of `qmd_submodel_lower_bound` at `η = 1 / 4`, giving constant `1 / 16`. -/
theorem qmd_submodel_lower_bound_quarter {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P] {θ : Measure 𝒳 → ℝ}
    {g : Lp ℝ 2 P} {c α : ℝ} {t : ℕ → ℝ} {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP_meas : Measurable P_path)
    (hmodel : HasModelDQMScoreAt model P_path P g)
    (hg_pos : 0 < ∫ x, (g x) ^ 2 ∂P)
    (hkl : ∀ M > (1 / 2 : ℝ) * ∫ x, (g x) ^ 2 ∂P, ∃ r₀ > 0,
      ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
        klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2))
    (hlin : ∀ δ > 0, ∃ r₁ > 0, ∀ h₁ ∈ Set.Icc (-r₁) r₁, ∀ h₂ ∈ Set.Icc (-r₁) r₁,
      |θ (P_path h₁) - θ (P_path h₂) - c * (h₁ - h₂)| ≤ δ * |h₁ - h₂|)
    (hc : c ≠ 0)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 16 : ℝ) * |c| * Real.sqrt ((1 - α) / ∫ x, (g x) ^ 2 ∂P) *
        Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  refine (qmd_submodel_lower_bound hP_meas hmodel hg_pos hkl hlin hc hα1 hest (1 / 4)
    (by norm_num)).mono fun n hn ↦ ?_
  convert hn using 1
  ring

end QMDSubmodel

section SemiparametricBound

private lemma inner_lp_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (f g : Lp ℝ 2 P) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂P := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm])

private lemma norm_sq_lp_eq_integral_sq {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (f : Lp ℝ 2 P) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_lp_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private lemma inner_self_lp_eq_integral_sq {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    (f : Lp ℝ 2 P) : ⟪f, f⟫_ℝ = ∫ x, (f x) ^ 2 ∂P := by
  rw [real_inner_self_eq_norm_sq, norm_sq_lp_eq_integral_sq]

/-- **Semiparametric lower bound when the influence function is
realized by a QMD submodel**: if `θ` has influence `θ_dot` realized as the DQM score of a
measurable submodel `P_path` in `model` through `P` with local quadratic KL growth and local
linear expansion, then every `(α, t)` time-uniform estimator satisfies
`t n ≥ (1 - η) (1 / 12) √((1 - α) ∫ θ_dot^2 dP) √(log log n / n)` infinitely often for every
`η > 0`. -/
theorem semiparametric_lower_bound_of_submodel {𝒳 : Type*} [MeasurableSpace 𝒳]
    {model : Set (Measure 𝒳)} {P_path : ℝ → Measure 𝒳} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {θ : Measure 𝒳 → ℝ} {θ_dot : Lp ℝ 2 P} {α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP_meas : Measurable P_path)
    (hmodel : HasModelDQMScoreAt model P_path P θ_dot)
    (hθ_dot_pos : 0 < ∫ x, (θ_dot x) ^ 2 ∂P)
    (hkl : ∀ M > (1 / 2 : ℝ) * ∫ x, (θ_dot x) ^ 2 ∂P, ∃ r₀ > 0,
      ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
        klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2))
    (hlin : ∀ δ > 0, ∃ r₁ > 0, ∀ h₁ ∈ Set.Icc (-r₁) r₁, ∀ h₂ ∈ Set.Icc (-r₁) r₁,
      |θ (P_path h₁) - θ (P_path h₂) - (∫ x, (θ_dot x) ^ 2 ∂P) * (h₁ - h₂)| ≤ δ * |h₁ - h₂|)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∀ η > 0, ∃ᶠ n : ℕ in Filter.atTop,
      (1 - η) * (1 / 12 : ℝ) * Real.sqrt ((1 - α) * ∫ x, (θ_dot x) ^ 2 ∂P) *
        Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  set I_θ : ℝ := ∫ x, (θ_dot x) ^ 2 ∂P
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  intro η hη
  refine (qmd_submodel_lower_bound hP_meas hmodel hθ_dot_pos hkl hlin hθ_dot_pos.ne' hα1 hest
    η hη).mono fun n hn ↦ ?_
  have h_id : (|I_θ| / 12) * Real.sqrt ((1 - α) / I_θ) =
      (1 / 12 : ℝ) * Real.sqrt ((1 - α) * I_θ) := by
    rw [abs_of_pos hθ_dot_pos, Real.sqrt_div h1α.le, Real.sqrt_mul h1α.le]
    have hsq : Real.sqrt I_θ * Real.sqrt I_θ = I_θ := Real.mul_self_sqrt hθ_dot_pos.le
    have hsqrt_ne : Real.sqrt I_θ ≠ 0 := (Real.sqrt_pos.mpr hθ_dot_pos).ne'
    calc (I_θ / 12) * (Real.sqrt (1 - α) / Real.sqrt I_θ)
        = ((Real.sqrt I_θ * Real.sqrt I_θ) / 12) * (Real.sqrt (1 - α) / Real.sqrt I_θ) := by
          rw [hsq]
      _ = (1 / 12 : ℝ) * (Real.sqrt (1 - α) * Real.sqrt I_θ) := by
          field_simp [hsqrt_ne]
  change (1 - η) * (|I_θ| / 12) * Real.sqrt ((1 - α) / I_θ) *
    Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n at hn
  change (1 - η) * (1 / 12 : ℝ) * Real.sqrt ((1 - α) * I_θ) *
    Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n
  rw [mul_assoc (1 - η), h_id, ← mul_assoc] at hn
  exact hn

/-- Any element `θ_dot : Lp ℝ 2 P` approximated in `L^2(P)` by DQM scores of submodels in
`model` belongs to `MeasureTheory.semiparametricTangentSpace model P`. -/
theorem mem_semiparametricTangentSpace_of_approx {𝒳 : Type*} [MeasurableSpace 𝒳]
    {model : Set (Measure 𝒳)} {P : Measure 𝒳} [IsProbabilityMeasure P] {θ_dot : Lp ℝ 2 P}
    (happrox : ∀ ε > 0, ∃ (P_path : ℝ → Measure 𝒳) (g : Lp ℝ 2 P),
      HasModelDQMScoreAt model P_path P g ∧ ‖g - θ_dot‖ < ε) :
    θ_dot ∈ MeasureTheory.semiparametricTangentSpace model P := by
  rw [← SetLike.mem_coe,
    ← (MeasureTheory.isClosed_semiparametricTangentSpace model P).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨P_path, g, hmodel, hdist⟩ := happrox ε hε
  refine ⟨g, MeasureTheory.mem_semiparametricTangentSpace_of_mem_tangentSet hmodel.mem_tangentSet,
    ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hdist

/-- **Proposition (`\label{prop:semiparam-lb}`, `sections/semiparametric-example.tex:86-95`)**:
for a functional `θ : Measure 𝒳 → ℝ` with influence function `θ_dot : Lp ℝ 2 P`
(`0 < ∫ x, (θ_dot x) ^ 2 ∂P`) approximated in `Lp ℝ 2 P` by QMD submodel scores in `model`
satisfying the local quadratic KL bound and local linear functional expansion with slope
`⟪θ_dot, g⟫_ℝ`, `θ_dot` lies in `MeasureTheory.semiparametricTangentSpace model P` and every
`(α, t)` time-uniform estimator satisfies
`t n ≥ (1 - η) (1 / 12) √((1 - α) ∫ θ_dot^2 dP) √(log log n / n)` infinitely often for every
`η ∈ (0, 1)`. -/
theorem semiparametric_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {model : Set (Measure 𝒳)} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {θ : Measure 𝒳 → ℝ} {θ_dot : Lp ℝ 2 P} {α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hθ_dot_pos : 0 < ∫ x, (θ_dot x) ^ 2 ∂P)
    (happrox : ∀ ε > 0, ∃ (P_path : ℝ → Measure 𝒳) (g : Lp ℝ 2 P),
      Measurable P_path ∧ HasModelDQMScoreAt model P_path P g ∧ ‖g - θ_dot‖ < ε ∧
        (∀ M > (1 / 2 : ℝ) * ∫ x, (g x) ^ 2 ∂P, ∃ r₀ > 0,
          ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
            klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2)) ∧
        (∀ δ > 0, ∃ r₁ > 0, ∀ h₁ ∈ Set.Icc (-r₁) r₁, ∀ h₂ ∈ Set.Icc (-r₁) r₁,
          |θ (P_path h₁) - θ (P_path h₂) - ⟪θ_dot, g⟫_ℝ * (h₁ - h₂)| ≤ δ * |h₁ - h₂|))
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ n : ℕ in Filter.atTop,
      (1 - η) * (1 / 12 : ℝ) * Real.sqrt ((1 - α) * ∫ x, (θ_dot x) ^ 2 ∂P) *
        Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  intro η hη
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hnorm_sq : ‖θ_dot‖ ^ 2 = ∫ x, (θ_dot x) ^ 2 ∂P := norm_sq_lp_eq_integral_sq θ_dot
  have hnorm_pos : 0 < ‖θ_dot‖ := by
    nlinarith [norm_nonneg θ_dot, hnorm_sq, hθ_dot_pos]
  let η₁ : ℝ := η / 2
  have hη₁_pos : 0 < η₁ := half_pos hη.1
  have h1η₁_pos : 0 < 1 - η₁ := by dsimp [η₁]; linarith [hη.2]
  let γ : ℝ := (1 - η) / (1 - η₁)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity [sub_pos.mpr hη.2]
  have hγ_lt1 : γ < 1 := by
    dsimp [γ, η₁]
    rw [div_lt_one (by linarith [hη.2])]
    linarith [hη.1]
  let ε : ℝ := ((1 - γ) / (1 + γ)) * ‖θ_dot‖
  have hε_pos : 0 < ε := by dsimp [ε]; positivity [sub_pos.mpr hγ_lt1]
  have hε_lt : ε < ‖θ_dot‖ := by
    dsimp [ε]
    have hfrac : (1 - γ) / (1 + γ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact mul_lt_of_lt_one_left hnorm_pos hfrac
  obtain ⟨P_path, g, hP_meas, hmodel, hg_close, hkl, hlin⟩ := happrox ε hε_pos
  have hg_norm_ge : ‖θ_dot‖ - ε ≤ ‖g‖ := by
    have htri : ‖θ_dot‖ ≤ ‖g‖ + ‖g - θ_dot‖ := by
      calc ‖θ_dot‖ = ‖g - (g - θ_dot)‖ := by abel_nf
        _ ≤ ‖g‖ + ‖g - θ_dot‖ := norm_sub_le _ _
    linarith
  have hg_norm_le : ‖g‖ ≤ ‖θ_dot‖ + ε := by
    have htri : ‖g‖ ≤ ‖θ_dot‖ + ‖g - θ_dot‖ := by
      calc ‖g‖ = ‖θ_dot + (g - θ_dot)‖ := by abel_nf
        _ ≤ ‖θ_dot‖ + ‖g - θ_dot‖ := norm_add_le _ _
    linarith
  have hg_norm_pos : 0 < ‖g‖ := by linarith
  have hg_pos : 0 < ∫ x, (g x) ^ 2 ∂P := by
    rw [← norm_sq_lp_eq_integral_sq]
    exact sq_pos_of_pos hg_norm_pos
  have hinner_ge : ‖θ_dot‖ * (‖θ_dot‖ - ε) ≤ |⟪θ_dot, g⟫_ℝ| := by
    have hsplit : ⟪θ_dot, g⟫_ℝ = ‖θ_dot‖ ^ 2 + ⟪θ_dot, g - θ_dot⟫_ℝ := by
      have hg_eq : g = θ_dot + (g - θ_dot) := by abel
      conv_lhs => rw [hg_eq, inner_add_right, real_inner_self_eq_norm_sq]
    have hcs : |⟪θ_dot, g - θ_dot⟫_ℝ| ≤ ‖θ_dot‖ * ε :=
      (abs_real_inner_le_norm θ_dot (g - θ_dot)).trans
        (mul_le_mul_of_nonneg_left hg_close.le (norm_nonneg θ_dot))
    have htri : ‖θ_dot‖ ^ 2 - |⟪θ_dot, g - θ_dot⟫_ℝ| ≤ |⟪θ_dot, g⟫_ℝ| := by
      rw [hsplit]
      have h1 := abs_sub_abs_le_abs_sub (‖θ_dot‖ ^ 2) (-⟪θ_dot, g - θ_dot⟫_ℝ)
      rw [abs_neg, abs_of_nonneg (sq_nonneg _), sub_neg_eq_add] at h1
      exact h1
    nlinarith [norm_nonneg θ_dot]
  have hc_ne : ⟪θ_dot, g⟫_ℝ ≠ 0 := by
    intro hc0
    rw [hc0, abs_zero] at hinner_ge
    nlinarith [sub_pos.mpr hε_lt]
  refine (qmd_submodel_lower_bound hP_meas hmodel hg_pos hkl hlin hc_ne hα1 hest η₁ hη₁_pos).mono
    fun n hn ↦ ?_
  refine le_trans ?_ hn
  have hsqrt_g : Real.sqrt ((1 - α) / ∫ x, (g x) ^ 2 ∂P) = Real.sqrt (1 - α) / ‖g‖ := by
    rw [← norm_sq_lp_eq_integral_sq, Real.sqrt_div h1α.le, Real.sqrt_sq hg_norm_pos.le]
  have hsqrt_θ : Real.sqrt ((1 - α) * ∫ x, (θ_dot x) ^ 2 ∂P) = Real.sqrt (1 - α) * ‖θ_dot‖ := by
    rw [← norm_sq_lp_eq_integral_sq, Real.sqrt_mul h1α.le, Real.sqrt_sq hnorm_pos.le]
  rw [hsqrt_g, hsqrt_θ]
  have hratio : γ * ‖θ_dot‖ ≤ |⟪θ_dot, g⟫_ℝ| / ‖g‖ := by
    rw [le_div_iff₀ hg_norm_pos]
    calc γ * ‖θ_dot‖ * ‖g‖ ≤ γ * ‖θ_dot‖ * (‖θ_dot‖ + ε) :=
          mul_le_mul_of_nonneg_left hg_norm_le (by positivity)
      _ = ‖θ_dot‖ * (‖θ_dot‖ - ε) := by
          have h1γ : 1 + γ ≠ 0 := by linarith
          dsimp [ε]
          field_simp [h1γ]
          ring
      _ ≤ |⟪θ_dot, g⟫_ℝ| := hinner_ge
  have hconst_le : (1 - η) * (1 / 12 : ℝ) * (Real.sqrt (1 - α) * ‖θ_dot‖) ≤
      (1 - η₁) * (|⟪θ_dot, g⟫_ℝ| / 12) * (Real.sqrt (1 - α) / ‖g‖) := by
    have h1 : (1 - η) * ‖θ_dot‖ ≤ (1 - η₁) * (|⟪θ_dot, g⟫_ℝ| / ‖g‖) := by
      calc (1 - η) * ‖θ_dot‖ = (1 - η₁) * (γ * ‖θ_dot‖) := by
            dsimp [γ]
            field_simp [h1η₁_pos.ne']
        _ ≤ (1 - η₁) * (|⟪θ_dot, g⟫_ℝ| / ‖g‖) :=
            mul_le_mul_of_nonneg_left hratio h1η₁_pos.le
    calc (1 - η) * (1 / 12 : ℝ) * (Real.sqrt (1 - α) * ‖θ_dot‖)
        = (1 / 12 : ℝ) * Real.sqrt (1 - α) * ((1 - η) * ‖θ_dot‖) := by ring
      _ ≤ (1 / 12 : ℝ) * Real.sqrt (1 - α) * ((1 - η₁) * (|⟪θ_dot, g⟫_ℝ| / ‖g‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 - η₁) * (|⟪θ_dot, g⟫_ℝ| / 12) * (Real.sqrt (1 - α) / ‖g‖) := by ring
  exact mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _)

end SemiparametricBound

section ParametricModels

/-- Coordinate score operator `(Fin d → ℝ) →L[ℝ] Lp ℝ 2 μ` induced by a score operator on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def paramCoordScoreOp {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {μ : Measure 𝒳} (S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 μ) :
    (Fin d → ℝ) →L[ℝ] Lp ℝ 2 μ :=
  S.comp ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))

lemma paramCoordScoreOp_def {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ} {μ : Measure 𝒳}
    (S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 μ) :
    paramCoordScoreOp S =
      S.comp
        ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  rfl

@[simp]
theorem paramCoordScoreOp_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ} {μ : Measure 𝒳}
    (S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 μ) (w : Fin d → ℝ) :
    paramCoordScoreOp S w = S ((EuclideanSpace.equiv (Fin d) ℝ).symm w) := rfl

/-- Influence function `∇φ(β)^T I_β⁻¹ ℓ̇_β` of a smooth parametric functional `φ(β)`
(`\label{example:parametric-models}`, `sections/semiparametric-example.tex:53`). -/
@[expose] noncomputable def paramInfluence {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → Measure 𝒳} {β : EuclideanSpace ℝ (Fin d)}
    (S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 (P β)) (grad_φ : Fin d → ℝ) :
    Lp ℝ 2 (P β) :=
  let I_β := InformationTheory.fisherMatrix (paramCoordScoreOp S)
  ∑ i : Fin d, (I_β⁻¹ *ᵥ grad_φ) i • S (EuclideanSpace.single i 1)

lemma paramInfluence_def {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → Measure 𝒳} {β : EuclideanSpace ℝ (Fin d)}
    (S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 (P β)) (grad_φ : Fin d → ℝ) :
    paramInfluence S grad_φ =
      ∑ i : Fin d, ((InformationTheory.fisherMatrix (paramCoordScoreOp S))⁻¹ *ᵥ grad_φ) i •
        S (EuclideanSpace.single i 1) := rfl

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i 1 := by
  ext i
  simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]

private lemma euclideanSpace_symm_eq_sum_single {d : ℕ} (w : Fin d → ℝ) :
    ((EuclideanSpace.equiv (Fin d) ℝ).symm w : EuclideanSpace ℝ (Fin d)) =
      ∑ i : Fin d, w i • EuclideanSpace.single i 1 := by
  ext i
  simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]

private lemma paramInfluence_eq_score_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → Measure 𝒳} {β : EuclideanSpace ℝ (Fin d)}
    (S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 (P β)) (grad_φ : Fin d → ℝ) :
    paramInfluence S grad_φ =
      S ((EuclideanSpace.equiv (Fin d) ℝ).symm
        ((InformationTheory.fisherMatrix (paramCoordScoreOp S))⁻¹ *ᵥ grad_φ)) := by
  rw [paramInfluence_def, euclideanSpace_symm_eq_sum_single, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_smul S _ _).symm

/-- Inner product identity `⟪paramInfluence S grad_φ, S v⟫_ℝ = grad_φ ⬝ᵥ v.ofLp` for a
positive-definite Fisher information matrix `I_β`. -/
theorem inner_paramInfluence_score {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → Measure 𝒳} {β : EuclideanSpace ℝ (Fin d)}
    {S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 (P β)}
    (hI : (InformationTheory.fisherMatrix (paramCoordScoreOp S)).PosDef)
    (grad_φ : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪paramInfluence S grad_φ, S v⟫_ℝ = grad_φ ⬝ᵥ v.ofLp := by
  set I_β : Matrix (Fin d) (Fin d) ℝ := InformationTheory.fisherMatrix (paramCoordScoreOp S)
  have hI_symm : I_β.IsSymm := InformationTheory.isSymm_fisherMatrix (paramCoordScoreOp S)
  have hI_unit : IsUnit I_β.det := hI.det_pos.ne'.isUnit
  have hS_v : S v = paramCoordScoreOp S v.ofLp := by
    rw [paramCoordScoreOp_apply]
    congr 1
  rw [paramInfluence_eq_score_apply, ← paramCoordScoreOp_apply, hS_v,
    ← InformationTheory.fisherBilin_apply, ← InformationTheory.dotProduct_mulVec_fisherMatrix,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hI_symm,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv I_β hI_unit, Matrix.one_mulVec]

/-- Quadratic variance identity `∫ x, (paramInfluence S grad_φ x) ^ 2 ∂(P β) =
grad_φ ⬝ᵥ (I_β⁻¹ *ᵥ grad_φ)` (`sections/semiparametric-example.tex:171-175`). -/
theorem integral_paramInfluence_sq {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → Measure 𝒳} {β : EuclideanSpace ℝ (Fin d)}
    {S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 (P β)}
    (hI : (InformationTheory.fisherMatrix (paramCoordScoreOp S)).PosDef)
    (grad_φ : Fin d → ℝ) :
    ∫ x, (paramInfluence S grad_φ x) ^ 2 ∂(P β) =
      grad_φ ⬝ᵥ ((InformationTheory.fisherMatrix (paramCoordScoreOp S))⁻¹ *ᵥ grad_φ) := by
  rw [← inner_self_lp_eq_integral_sq]
  have h1 := inner_paramInfluence_score hI grad_φ
    ((EuclideanSpace.equiv (Fin d) ℝ).symm
      ((InformationTheory.fisherMatrix (paramCoordScoreOp S))⁻¹ *ᵥ grad_φ))
  rw [← paramInfluence_eq_score_apply] at h1
  exact h1

/-- **Example (`\label{example:parametric-models}`, `sections/semiparametric-example.tex:38-55`)**:
for a parametric family `P : EuclideanSpace ℝ (Fin d) → Measure 𝒳` with linear score operator `S`
at `β`, positive-definite Fisher information `I_β`, and differentiable `φ` at `β` with gradient
`grad_φ`, `paramInfluence S grad_φ` lies in `semiparametricTangentSpace (Set.range P) (P β)` and
satisfies `h⁻¹ * (θ (P (β + h • v)) - θ (P β)) → ⟪paramInfluence S grad_φ, S v⟫_ℝ` along every
direction `v`. -/
theorem parametric_model_influence {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → Measure 𝒳} {β : EuclideanSpace ℝ (Fin d)}
    [IsProbabilityMeasure (P β)]
    {S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 (P β)}
    {θ : Measure 𝒳 → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_φ_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hS : InformationTheory.HasLinearScoreOpAt P β S)
    (hI : (InformationTheory.fisherMatrix (paramCoordScoreOp S)).PosDef)
    (hφ : HasFDerivAt φ grad_φ_lin β)
    (hθ_eq : ∀ β' : EuclideanSpace ℝ (Fin d), θ (P β') = φ β') :
    let grad_φ : Fin d → ℝ := fun i ↦ grad_φ_lin (EuclideanSpace.single i 1)
    paramInfluence S grad_φ ∈ MeasureTheory.semiparametricTangentSpace (Set.range P) (P β) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        Tendsto (fun h : ℝ ↦ h⁻¹ * (θ (P (β + h • v)) - θ (P β))) (𝓝[≠] 0)
          (𝓝 ⟪paramInfluence S grad_φ, S v⟫_ℝ) := by
  intro grad_φ
  refine ⟨?_, ?_⟩
  · rw [paramInfluence_eq_score_apply]
    exact hS.range_le_semiparametricTangentSpace_range ⟨_, rfl⟩
  · intro v
    have hdir : HasDerivAt (fun h : ℝ ↦ φ (β + h • v)) (grad_φ_lin v) 0 := by
      have hline : HasDerivAt (fun h : ℝ ↦ β + h • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add β
      have hφ0 : HasFDerivAt φ grad_φ_lin (β + (0 : ℝ) • v) := by simpa using hφ
      have hcomp := hφ0.comp_hasDerivAt (0 : ℝ) hline
      change HasDerivAt (fun h : ℝ ↦ φ (β + h • v)) (grad_φ_lin v) 0 at hcomp
      exact hcomp
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (β + h • v) - φ β)) (𝓝[≠] 0)
        (𝓝 (grad_φ_lin v)) := by
      have hs := hdir.tendsto_slope_zero
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp [smul_eq_mul]
    have hgrad_dot : grad_φ_lin v = grad_φ ⬝ᵥ v.ofLp := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, grad_φ]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp_rw [hθ_eq]
    rw [inner_paramInfluence_score hI, ← hgrad_dot]
    exact hslope

/-- **Parametric model lower bound (`sections/semiparametric-example.tex:166-186`)**:
for a parametric family `P : EuclideanSpace ℝ (Fin d) → Measure 𝒳` with linear score operator `S`
at `β`, positive-definite Fisher information `I_β`, `C^1` parameter `φ` with nonzero gradient
`grad_φ` at `β`, and local quadratic KL growth along the efficient direction
`v_star = I_β⁻¹ grad_φ`, every `(α, t)` time-uniform estimator satisfies
`t n ≥ (1 - η) (1 / 12) √((1 - α) (grad_φ ⬝ᵥ (I_β⁻¹ *ᵥ grad_φ))) √(log log n / n)` infinitely
often for every `η > 0`. -/
theorem parametric_model_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {model : Set (Measure 𝒳)} {P : EuclideanSpace ℝ (Fin d) → Measure 𝒳}
    {β : EuclideanSpace ℝ (Fin d)} [IsProbabilityMeasure (P β)]
    {S : EuclideanSpace ℝ (Fin d) →L[ℝ] Lp ℝ 2 (P β)}
    {θ : Measure 𝒳 → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_φ_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hS : InformationTheory.HasLinearScoreOpAt P β S)
    (hI : (InformationTheory.fisherMatrix (paramCoordScoreOp S)).PosDef)
    (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_deriv : HasFDerivAt φ grad_φ_lin β)
    (hgrad_ne : (fun i : Fin d ↦ grad_φ_lin (EuclideanSpace.single i 1)) ≠ 0)
    (hθ_eq : ∀ β' : EuclideanSpace ℝ (Fin d), θ (P β') = φ β')
    (hP_mem : ∀ᶠ β' in 𝓝 β, P β' ∈ model)
    (hP_meas : Measurable (fun h : ℝ ↦
      P (β + h • (EuclideanSpace.equiv (Fin d) ℝ).symm
        ((InformationTheory.fisherMatrix (paramCoordScoreOp S))⁻¹ *ᵥ
          fun i : Fin d ↦ grad_φ_lin (EuclideanSpace.single i 1)))))
    (hkl : let I_β := InformationTheory.fisherMatrix (paramCoordScoreOp S)
      let grad_φ : Fin d → ℝ := fun i ↦ grad_φ_lin (EuclideanSpace.single i 1)
      let v_star : EuclideanSpace ℝ (Fin d) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm (I_β⁻¹ *ᵥ grad_φ)
      ∀ M > (1 / 2 : ℝ) * (grad_φ ⬝ᵥ (I_β⁻¹ *ᵥ grad_φ)), ∃ r₀ > 0,
        ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
          klDiv (P (β + h₁ • v_star)) (P (β + h₂ • v_star)) ≤
            ENNReal.ofReal (M * (h₁ - h₂) ^ 2))
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model θ α t θHat) :
    let I_β := InformationTheory.fisherMatrix (paramCoordScoreOp S)
    let grad_φ : Fin d → ℝ := fun i ↦ grad_φ_lin (EuclideanSpace.single i 1)
    ∀ η > 0, ∃ᶠ n : ℕ in Filter.atTop,
      (1 - η) * (1 / 12 : ℝ) * Real.sqrt ((1 - α) * (grad_φ ⬝ᵥ (I_β⁻¹ *ᵥ grad_φ))) *
        Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  intro I_β grad_φ
  let v_star : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (I_β⁻¹ *ᵥ grad_φ)
  let P_path : ℝ → Measure 𝒳 := fun h ↦ P (β + h • v_star)
  let θ_dot : Lp ℝ 2 (P β) := paramInfluence S grad_φ
  have hθ_dot_eq : S v_star = θ_dot := (paramInfluence_eq_score_apply S grad_φ).symm
  have hI_unit : IsUnit I_β.det := hI.det_pos.ne'.isUnit
  have hw_ne : I_β⁻¹ *ᵥ grad_φ ≠ 0 := by
    intro hw0
    have hmul := congrArg (fun u ↦ I_β *ᵥ u) hw0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv I_β hI_unit, Matrix.one_mulVec] at hmul
    exact hgrad_ne (hmul.trans (Matrix.mulVec_zero I_β))
  have hquad_pos : 0 < grad_φ ⬝ᵥ (I_β⁻¹ *ᵥ grad_φ) := by
    have hquad_eq : grad_φ ⬝ᵥ (I_β⁻¹ *ᵥ grad_φ) =
        (I_β⁻¹ *ᵥ grad_φ) ⬝ᵥ (I_β *ᵥ (I_β⁻¹ *ᵥ grad_φ)) := by
      have h1 : I_β *ᵥ (I_β⁻¹ *ᵥ grad_φ) = grad_φ := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv I_β hI_unit, Matrix.one_mulVec]
      rw [h1, dotProduct_comm]
    rw [hquad_eq]
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hI).2 hw_ne
  have hθ_dot_sq : ∫ x, (θ_dot x) ^ 2 ∂(P β) = grad_φ ⬝ᵥ (I_β⁻¹ *ᵥ grad_φ) :=
    integral_paramInfluence_sq hI grad_φ
  have hθ_dot_pos : 0 < ∫ x, (θ_dot x) ^ 2 ∂(P β) := hθ_dot_sq ▸ hquad_pos
  have hcont_line : Continuous (fun h : ℝ ↦ β + h • v_star) := by fun_prop
  have hmem_nhds : ∀ᶠ h in 𝓝 (0 : ℝ), P_path h ∈ model := by
    have h0 : Tendsto (fun h : ℝ ↦ β + h • v_star) (𝓝 0) (𝓝 β) := by
      simpa using hcont_line.tendsto 0
    exact h0.eventually hP_mem
  have hdqm : HasModelDQMScoreAt model P_path (P β) θ_dot := by
    rw [hasModelDQMScoreAt_iff]
    refine ⟨hmem_nhds, ?_⟩
    rw [← hθ_dot_eq]
    exact (InformationTheory.hasLinearScoreOpAt_iff.mp hS v_star).hasDQMScoreAt
  have hf_c1 : ∀ h : ℝ, HasDerivAt (fun s : ℝ ↦ θ (P_path s))
      (fderiv ℝ φ (β + h • v_star) v_star) h := fun h ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ β + s • v_star) v_star h := by
      simpa using ((hasDerivAt_id h).smul_const v_star).const_add β
    have h2 : HasFDerivAt φ (fderiv ℝ φ (β + h • v_star)) (β + h • v_star) :=
      (hφ_c1.differentiable (by norm_num) _).hasFDerivAt
    have hcomp := h2.comp_hasDerivAt h h1
    change HasDerivAt (fun s : ℝ ↦ φ (β + s • v_star))
      (fderiv ℝ φ (β + h • v_star) v_star) h at hcomp
    simpa [P_path, hθ_eq] using hcomp
  have hf'_cont : ContinuousAt (fun h : ℝ ↦ fderiv ℝ φ (β + h • v_star) v_star) 0 := by
    have hfd : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv (by norm_num)
    exact ((hfd.comp hcont_line).clm_apply continuous_const).continuousAt
  have hf'_zero : fderiv ℝ φ (β + (0 : ℝ) • v_star) v_star = ∫ x, (θ_dot x) ^ 2 ∂(P β) := by
    simp only [zero_smul, add_zero, hφ_deriv.fderiv]
    have hgrad_dot : grad_φ_lin v_star = grad_φ ⬝ᵥ v_star.ofLp := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v_star]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, grad_φ]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hgrad_dot, hθ_dot_sq]
    rfl
  have hlin : ∀ δ > 0, ∃ r₁ > 0, ∀ h₁ ∈ Set.Icc (-r₁) r₁, ∀ h₂ ∈ Set.Icc (-r₁) r₁,
      |θ (P_path h₁) - θ (P_path h₂) - (∫ x, (θ_dot x) ^ 2 ∂(P β)) * (h₁ - h₂)| ≤
        δ * |h₁ - h₂| := by
    rw [← hf'_zero]
    exact local_linear_of_hasDerivAt_continuousAt hf'_cont (Eventually.of_forall hf_c1)
  have hkl' : ∀ M > (1 / 2 : ℝ) * ∫ x, (θ_dot x) ^ 2 ∂(P β), ∃ r₀ > 0,
      ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
        klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2) := by
    rw [hθ_dot_sq]
    exact hkl
  have hres := semiparametric_lower_bound_of_submodel hP_meas hdqm hθ_dot_pos hkl' hlin hα1 hest
  simpa only [hθ_dot_sq] using hres

end ParametricModels

section MEstimators

/-- Asymptotic sandwich covariance `Σ_P = H⁻¹ Cov(∇ℓ(θ(P), X)) H⁻¹` for an M-estimator
(`\label{example:risk-minimizers}`, `sections/semiparametric-example.tex:190-191`). -/
@[expose] noncomputable def mEstimatorAsympCov {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : Measure 𝒳} (H : Matrix (Fin d) (Fin d) ℝ) (g_ℓ : Fin d → Lp ℝ 2 P) :
    Matrix (Fin d) (Fin d) ℝ :=
  H⁻¹ * (Matrix.of fun i j : Fin d ↦ ⟪g_ℓ i, g_ℓ j⟫_ℝ) * H⁻¹

lemma mEstimatorAsympCov_def {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : Measure 𝒳} (H : Matrix (Fin d) (Fin d) ℝ) (g_ℓ : Fin d → Lp ℝ 2 P) :
    mEstimatorAsympCov H g_ℓ =
      (H⁻¹ * (Matrix.of fun i j : Fin d ↦ ⟪g_ℓ i, g_ℓ j⟫_ℝ)) * H⁻¹ := rfl

/-- Variance formula `∫ x, ((∑ i, grad_φ i • θ_dot i) x) ^ 2 ∂P = grad_φ ⬝ᵥ (Σ_P *ᵥ grad_φ)` for
smooth scalar functions `φ(θ(P))` of an M-estimator (`sections/semiparametric-example.tex:78-80,
189-200`). -/
theorem integral_mEstimatorInfluence_sq {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {P : Measure 𝒳} {θ : Measure 𝒳 → EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH_symm : H.IsSymm)
    {θ_dot g_ℓ : Fin d → Lp ℝ 2 P}
    {grad_ℓ : Fin d → EuclideanSpace ℝ (Fin d) → 𝒳 → ℝ}
    (hθ_dot : ∀ i : Fin d, θ_dot i =ᵐ[P] fun x ↦ -((H⁻¹ *ᵥ (fun j ↦ grad_ℓ j (θ P) x)) i))
    (hg_ℓ : ∀ j : Fin d, (g_ℓ j : 𝒳 → ℝ) =ᵐ[P] grad_ℓ j (θ P))
    (grad_φ : Fin d → ℝ) :
    ∫ x, ((∑ i : Fin d, grad_φ i • θ_dot i) x) ^ 2 ∂P =
      grad_φ ⬝ᵥ (mEstimatorAsympCov H g_ℓ *ᵥ grad_φ) := by
  have hH_inv_symm : (H⁻¹)ᵀ = H⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH_symm]
  have hθ_lp : ∀ i : Fin d, θ_dot i = -∑ j : Fin d, H⁻¹ i j • g_ℓ j := by
    intro i
    refine Lp.ext ?_
    have hsum_pt : ∀ (s : Finset (Fin d)),
        ((∑ j ∈ s, H⁻¹ i j • g_ℓ j : Lp ℝ 2 P) : 𝒳 → ℝ) =ᵐ[P]
          fun y ↦ ∑ j ∈ s, H⁻¹ i j * g_ℓ j y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2 P] with y hy
        rw [hy]; rfl
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (H⁻¹ i a • g_ℓ a) (∑ j ∈ s, H⁻¹ i j • g_ℓ j),
          Lp.coeFn_smul (H⁻¹ i a) (g_ℓ a), ih] with y hadd hsmul hih
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]
    have hg_all : ∀ᵐ y ∂P, ∀ j : Fin d, g_ℓ j y = grad_ℓ j (θ P) y :=
      ae_all_iff.mpr hg_ℓ
    filter_upwards [hθ_dot i, Lp.coeFn_neg (∑ j : Fin d, H⁻¹ i j • g_ℓ j),
      hsum_pt Finset.univ, hg_all] with y hθy hnegy hsumy hgy
    rw [hθy, hnegy, Pi.neg_apply, hsumy]
    simp only [Matrix.mulVec, dotProduct, hgy]
  let w : Fin d → ℝ := H⁻¹ *ᵥ grad_φ
  have hψ_eq : ∑ i : Fin d, grad_φ i • θ_dot i = -∑ j : Fin d, w j • g_ℓ j := by
    simp_rw [hθ_lp, smul_neg, Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    dsimp [w, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : H⁻¹ j i = H⁻¹ i j := congrFun (congrFun hH_inv_symm i) j
    rw [hij, mul_comm]
  rw [← inner_self_lp_eq_integral_sq, hψ_eq, inner_neg_left, inner_neg_right, neg_neg,
    sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hquad : (∑ i : Fin d, ∑ j : Fin d, w j * (w i * ⟪g_ℓ i, g_ℓ j⟫_ℝ)) =
      w ⬝ᵥ ((Matrix.of fun i j : Fin d ↦ ⟪g_ℓ i, g_ℓ j⟫_ℝ) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  dsimp [w, mEstimatorAsympCov]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_inv_symm,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma hasPathwiseDerivativeAt_comp_fderiv {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {model : Set (Measure 𝒳)} {ψ : Measure 𝒳 → EuclideanSpace ℝ (Fin d)}
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {A : MeasureTheory.semiparametricTangentSpace model P →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {grad_φ_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hψ : MeasureTheory.HasPathwiseDerivativeAt model ψ P A)
    (hφ : HasFDerivAt φ grad_φ_lin (ψ P)) :
    MeasureTheory.HasPathwiseDerivativeAt model (fun Q ↦ φ (ψ Q)) P (grad_φ_lin.comp A) := by
  rw [MeasureTheory.hasPathwiseDerivativeAt_iff]
  intro P_path g hg
  have hlim_ψ := hψ P_path g hg
  set v : EuclideanSpace ℝ (Fin d) :=
    A ⟨g, MeasureTheory.mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩
  have hy_lim : Tendsto (fun t : ℝ ↦ ψ (P_path t) - ψ P) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hsm : Tendsto (fun t : ℝ ↦ t • (t⁻¹ • (ψ (P_path t) - ψ P))) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_smul] using ht.smul hlim_ψ
    refine hsm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hrem_lim : Tendsto
      (fun t : ℝ ↦ t⁻¹ * (φ (ψ (P_path t)) - φ (ψ P) - grad_φ_lin (ψ (P_path t) - ψ P)))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hnorm_v : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (ψ (P_path t) - ψ P)‖ ≤ ‖v‖ + 1 := by
      have hb := Metric.tendsto_nhds.mp hlim_ψ.norm 1 zero_lt_one
      exact hb.mono fun t ht ↦ by
        rw [Real.dist_eq, abs_lt] at ht
        linarith
    have ho := Asymptotics.isLittleO_iff.mp hφ.isLittleO
      (show 0 < ε / (‖v‖ + 2) by positivity)
    have hy_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ‖φ (ψ (P_path t)) - φ (ψ P) - grad_φ_lin (ψ (P_path t) - ψ P)‖ ≤
          (ε / (‖v‖ + 2)) * ‖ψ (P_path t) - ψ P‖ := by
      have hψ_tendsto : Tendsto (fun t : ℝ ↦ ψ (P_path t)) (𝓝[≠] 0) (𝓝 (ψ P)) := by
        simpa using hy_lim.add_const (ψ P)
      exact hψ_tendsto.eventually ho
    have hcomb := hnorm_v.and hy_ev
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
    obtain ⟨r, hr, hr_all⟩ := hcomb
    refine ⟨r, hr, fun {t} ht_ne ht_ball ↦ ?_⟩
    have ht0 : t ≠ 0 := ht_ne
    obtain ⟨hvn, hyb⟩ := hr_all ht_ball ht_ne
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
    have hnorm_y : ‖ψ (P_path t) - ψ P‖ = |t| * ‖t⁻¹ • (ψ (P_path t) - ψ P)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ht0),
        one_mul]
    rw [hnorm_y] at hyb
    have hpos_t : 0 < |t| := abs_pos.mpr ht0
    have h1 : |t|⁻¹ * ‖φ (ψ (P_path t)) - φ (ψ P) - grad_φ_lin (ψ (P_path t) - ψ P)‖ ≤
        (ε / (‖v‖ + 2)) * (‖v‖ + 1) := by
      calc |t|⁻¹ * ‖φ (ψ (P_path t)) - φ (ψ P) - grad_φ_lin (ψ (P_path t) - ψ P)‖
          ≤ |t|⁻¹ * ((ε / (‖v‖ + 2)) * (|t| * ‖t⁻¹ • (ψ (P_path t) - ψ P)‖)) :=
            mul_le_mul_of_nonneg_left hyb (inv_nonneg.mpr hpos_t.le)
        _ = (ε / (‖v‖ + 2)) * ‖t⁻¹ • (ψ (P_path t) - ψ P)‖ := by field_simp [hpos_t.ne']
        _ ≤ (ε / (‖v‖ + 2)) * (‖v‖ + 1) :=
            mul_le_mul_of_nonneg_left hvn (by positivity)
    have hlt : (ε / (‖v‖ + 2)) * (‖v‖ + 1) < ε := by
      have hden : 0 < ‖v‖ + 2 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    exact h1.trans_lt hlt
  have hlin_lim : Tendsto (fun t : ℝ ↦ grad_φ_lin (t⁻¹ • (ψ (P_path t) - ψ P)))
      (𝓝[≠] 0) (𝓝 (grad_φ_lin v)) :=
    (grad_φ_lin.continuous.tendsto v).comp hlim_ψ
  have hsum := hlin_lim.add hrem_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [smul_eq_mul, map_smul]
  ring

/-- **Example (`\label{example:risk-minimizers}`, `sections/semiparametric-example.tex:58-81`)**:
for an M-estimator `θ : Measure 𝒳 → EuclideanSpace ℝ (Fin d)` with pathwise derivative
`gradientOperator P (semiparametricTangentSpace model P) θ_dot` and differentiable `φ` at `θ P`
with gradient `grad_φ`, the scalar functional `fun Q ↦ φ (θ Q)` has influence function
`∑ i : Fin d, grad_φ i • θ_dot i`. -/
theorem m_estimator_influence {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {model : Set (Measure 𝒳)} {θ : Measure 𝒳 → EuclideanSpace ℝ (Fin d)}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {θ_dot : Fin d → Lp ℝ 2 P}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {grad_φ_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hθ_deriv : MeasureTheory.HasPathwiseDerivativeAt model θ P
      (MeasureTheory.gradientOperator P (MeasureTheory.semiparametricTangentSpace model P) θ_dot))
    (hφ : HasFDerivAt φ grad_φ_lin (θ P)) :
    let grad_φ : Fin d → ℝ := fun i ↦ grad_φ_lin (EuclideanSpace.single i 1)
    MeasureTheory.HasPathwiseDerivativeAt model (fun Q ↦ φ (θ Q)) P
      ((innerSL ℝ (∑ i : Fin d, grad_φ i • θ_dot i)).comp
        (MeasureTheory.semiparametricTangentSpace model P).subtypeL) := by
  intro grad_φ
  have hcomp := hasPathwiseDerivativeAt_comp_fderiv hθ_deriv hφ
  have hop_eq : grad_φ_lin.comp
      (MeasureTheory.gradientOperator P (MeasureTheory.semiparametricTangentSpace model P) θ_dot) =
      (innerSL ℝ (∑ i : Fin d, grad_φ i • θ_dot i)).comp
        (MeasureTheory.semiparametricTangentSpace model P).subtypeL := by
    ext g
    have hgrad_vec : MeasureTheory.gradientOperator P
        (MeasureTheory.semiparametricTangentSpace model P) θ_dot g =
        ∑ i : Fin d, ⟪θ_dot i, (g : Lp ℝ 2 P)⟫_ℝ • EuclideanSpace.single i 1 := by
      ext i
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply,
        MeasureTheory.gradientOperator_apply_apply]
    change grad_φ_lin
      (MeasureTheory.gradientOperator P
        (MeasureTheory.semiparametricTangentSpace model P) θ_dot g) =
      ⟪∑ i : Fin d, grad_φ i • θ_dot i, (g : Lp ℝ 2 P)⟫_ℝ
    rw [hgrad_vec, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left, smul_eq_mul, mul_comm]
  rwa [hop_eq] at hcomp

/-- **M-estimator lower bound (`sections/semiparametric-example.tex:187-202`)**:
for an M-estimator `θ : Measure 𝒳 → EuclideanSpace ℝ (Fin d)` with coordinate influence `θ_dot`
satisfying `θ_dot i =ᵐ[P] -((H⁻¹ *ᵥ (fun j ↦ grad_ℓ j (θ P) ·)) i)` for symmetric invertible `H`
and asymptotic sandwich covariance `Σ_P = mEstimatorAsympCov H g_ℓ`, when the scalar influence
`∑ i, grad_φ i • θ_dot i` has positive variance `grad_φ ⬝ᵥ (Σ_P *ᵥ grad_φ) > 0` and is realized
by a measurable QMD submodel in `model` through `P` with local quadratic KL growth and local
linear expansion, every `(α, t)` time-uniform estimator of `fun Q ↦ φ (θ Q)` satisfies
`t n ≥ (1 - η) (1 / 12) √((1 - α) (grad_φ ⬝ᵥ (Σ_P *ᵥ grad_φ))) √(log log n / n)` infinitely often
for every `η > 0`. -/
theorem m_estimator_lower_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {model : Set (Measure 𝒳)} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {θ : Measure 𝒳 → EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH_symm : H.IsSymm)
    {θ_dot g_ℓ : Fin d → Lp ℝ 2 P}
    {grad_ℓ : Fin d → EuclideanSpace ℝ (Fin d) → 𝒳 → ℝ}
    (hθ_dot : ∀ i : Fin d, θ_dot i =ᵐ[P] fun x ↦ -((H⁻¹ *ᵥ (fun j ↦ grad_ℓ j (θ P) x)) i))
    (hg_ℓ : ∀ j : Fin d, (g_ℓ j : 𝒳 → ℝ) =ᵐ[P] grad_ℓ j (θ P))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {grad_φ : Fin d → ℝ} {α : ℝ} {t : ℕ → ℝ}
    {ψHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    (hP_meas : Measurable P_path)
    (hmodel : HasModelDQMScoreAt model P_path P (∑ i : Fin d, grad_φ i • θ_dot i))
    (hvar_pos : 0 < grad_φ ⬝ᵥ (mEstimatorAsympCov H g_ℓ *ᵥ grad_φ))
    (hkl : ∀ M > (1 / 2 : ℝ) * (grad_φ ⬝ᵥ (mEstimatorAsympCov H g_ℓ *ᵥ grad_φ)), ∃ r₀ > 0,
      ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
        klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2))
    (hlin : ∀ δ > 0, ∃ r₁ > 0, ∀ h₁ ∈ Set.Icc (-r₁) r₁, ∀ h₂ ∈ Set.Icc (-r₁) r₁,
      |φ (θ (P_path h₁)) - φ (θ (P_path h₂)) -
        (grad_φ ⬝ᵥ (mEstimatorAsympCov H g_ℓ *ᵥ grad_φ)) * (h₁ - h₂)| ≤ δ * |h₁ - h₂|)
    (hα1 : α < 1)
    (hest : IsTimeUniformEstimator model (fun Q ↦ φ (θ Q)) α t ψHat) :
    ∀ η > 0, ∃ᶠ n : ℕ in Filter.atTop,
      (1 - η) * (1 / 12 : ℝ) *
        Real.sqrt ((1 - α) * (grad_φ ⬝ᵥ (mEstimatorAsympCov H g_ℓ *ᵥ grad_φ))) *
        Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ t n := by
  have hvar_eq : ∫ x, ((∑ i : Fin d, grad_φ i • θ_dot i) x) ^ 2 ∂P =
      grad_φ ⬝ᵥ (mEstimatorAsympCov H g_ℓ *ᵥ grad_φ) :=
    integral_mEstimatorInfluence_sq hH_symm hθ_dot hg_ℓ grad_φ
  have hψ_pos : 0 < ∫ x, ((∑ i : Fin d, grad_φ i • θ_dot i) x) ^ 2 ∂P := hvar_eq ▸ hvar_pos
  have hkl' : ∀ M > (1 / 2 : ℝ) * ∫ x, ((∑ i : Fin d, grad_φ i • θ_dot i) x) ^ 2 ∂P, ∃ r₀ > 0,
      ∀ h₁ ∈ Set.Icc (-r₀) r₀, ∀ h₂ ∈ Set.Icc (-r₀) r₀,
        klDiv (P_path h₁) (P_path h₂) ≤ ENNReal.ofReal (M * (h₁ - h₂) ^ 2) := by
    rw [hvar_eq]
    exact hkl
  have hlin' : ∀ δ > 0, ∃ r₁ > 0, ∀ h₁ ∈ Set.Icc (-r₁) r₁, ∀ h₂ ∈ Set.Icc (-r₁) r₁,
      |φ (θ (P_path h₁)) - φ (θ (P_path h₂)) -
        (∫ x, ((∑ i : Fin d, grad_φ i • θ_dot i) x) ^ 2 ∂P) * (h₁ - h₂)| ≤ δ * |h₁ - h₂| := by
    rw [hvar_eq]
    exact hlin
  have hres := semiparametric_lower_bound_of_submodel (θ := fun Q ↦ φ (θ Q))
    hP_meas hmodel hψ_pos hkl' hlin' hα1 hest
  simpa only [hvar_eq] using hres

end MEstimators

end Papers.arxiv_2402_08794
