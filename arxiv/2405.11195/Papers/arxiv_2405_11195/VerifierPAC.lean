module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.LipschitzCoveringExt
public import Papers.arxiv_2405_11195.VerifierTelescoping

/-!
# Verifier PAC Generalization Bounds Across Dimensions and Erratum 2 Refutation

Euclidean Lipschitz bridges, countable pointwise-dense subclass extraction, repaired PAC
generalization bounds for `verifierGenGap` across dimensions `d ≥ 3` (including the `n = k * m`
total-sample form), `d = 1`, and `d = 2`, a Khintchine/Paley–Zygmund counterexample refuting
the paper's literal `O(k / n)` confidence and `d = 1` claims, Remark 2.4 denominator and
sample-complexity inequalities, and a joint non-vacuity witness in `EuclideanSpace ℝ (Fin 3)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_11195.measurable_symVerifierLoss_of_lipschitz`: joint product measurability
  of `symVerifierLoss l b (V p.1 p.2)` on `↥Ω × ↥Ω`.
- `Papers.arxiv_2405_11195.isCoordLipschitzClass_diffRightClass`,
  `Papers.arxiv_2405_11195.isCoordLipschitzClass_diffLeftMeanClass`,
  `Papers.arxiv_2405_11195.isCoordLipschitzClass_sameRightClass`,
  `Papers.arxiv_2405_11195.isCoordLipschitzClass_sameLeftMeanClass`:
  `IsCoordLipschitzClass` and `HasCountablePointwiseDense` bridges for all four univariate classes.
- `Papers.arxiv_2405_11195.exists_countable_pointwiseDense_verifierClass`: countable
  pointwise-dense subclass extraction for Lipschitz `[0, 1]`-valued verifier classes on `↥Ω`.
- `Papers.arxiv_2405_11195.verifierGenGap_pac_bound_dim_ge_three`,
  `Papers.arxiv_2405_11195.verifierGenGap_pac_bound_of_total_samples`,
  `Papers.arxiv_2405_11195.verifierGenGap_pac_bound_dim_one`,
  `Papers.arxiv_2405_11195.verifierGenGap_pac_bound_dim_two`:
  repaired PAC generalization bounds for `d ≥ 3`, `d = 1`, and `d = 2`.
- `Papers.arxiv_2405_11195.erratum2_verifierGenGap_lower_bound`,
  `Papers.arxiv_2405_11195.literal_eq43_confidence_and_dim1_refutation`:
  refutation of any `O(k / n)` bound for `d = 1` or fixed-`δ` confidence term on a singleton
  Lipschitz verifier class.
- `Papers.arxiv_2405_11195.remark_2_4_denominator_pos`,
  `Papers.arxiv_2405_11195.exists_verifier_pac_dim_three_witness`:
  Remark 2.4 arithmetic inequalities and joint three-dimensional non-vacuity witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11195v1`):
- Theorem `\label{theorem_PAC}` and Eq. `\label{eq:PAC}` (Eq. (6), lines 307–314), Remark 2.4
  (lines 320–329), and Appendix `\label{APP_PAC}`, Eq. (39) and Eqs. (41)–(43) (lines 1066–1090).

## Formalization Notes

See `README.md#formalization-notes`: literal Eq. (39) and Eqs. (41)–(43) (lines 1067–1087) and
Remark 2.4 (lines 320–329) claim an `O(k / n)` confidence term and an `O(k / n)` rate in `d = 1`.
`literal_eq43_confidence_and_dim1_refutation` proves that even for a singleton Lipschitz verifier
class on the closed unit ball in `d = 1` with `k = 2` and quadratic loss, the generalization gap
is at least `3 / (64 * √m)` with probability at least `3 / 32` for every `m ≥ 2`. The repaired
bounds establish the corrected `O((k / n)^{1/d} + √(log(1/δ) / n))` (`d ≥ 3`),
`O(√(k / n) + √(log(1/δ) / n))` (`d = 1`), and `O(log(n/k + 2) * √(k/n) + √(log(1/δ)/n))` (`d = 2`)
rates.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_11195

/-! ### 1. Univariate Class Lipschitz and Pointwise Separability Bridges on Euclidean Subtypes -/

section EuclideanBridges

private lemma euclidean_coord_abs_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |x.ofLp j| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [show (x.ofLp j) ^ 2 = ‖x.ofLp j‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i‖) (Finset.mem_univ j)

private lemma euclidean_dist_le_sum_abs {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ≤ ∑ j : Fin d, |x.ofLp j - y.ofLp j| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun k : Fin d ↦ |x.ofLp k - y.ofLp k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)

private lemma continuous_pair_of_lipschitz {α : Type*} [PseudoMetricSpace α]
    {V : α → α → ℝ} {L_V : ℝ} (hLV : 0 ≤ L_V)
    (hV_lip : ∀ x₁ x₂ y₁ y₂ : α, |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) :
    Continuous fun p : α × α ↦ V p.1 p.2 := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (2 * L_V + 1), div_pos hε (by positivity), fun q hqp ↦ ?_⟩
  have h1 : dist q.1 p.1 < ε / (2 * L_V + 1) := (le_max_left _ _).trans_lt hqp
  have h2 : dist q.2 p.2 < ε / (2 * L_V + 1) := (le_max_right _ _).trans_lt hqp
  rw [Real.dist_eq]
  calc |V q.1 q.2 - V p.1 p.2|
      ≤ L_V * (dist q.1 p.1 + dist q.2 p.2) := hV_lip q.1 p.1 q.2 p.2
    _ ≤ L_V * (2 * (ε / (2 * L_V + 1))) := mul_le_mul_of_nonneg_left (by linarith) hLV
    _ = (2 * L_V / (2 * L_V + 1)) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := one_mul ε

private lemma continuousOn_Icc_of_lipschitz {l : ℝ → ℝ} {L_ℓ : ℝ} (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|) :
    ContinuousOn l (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  refine ⟨ε / (L_ℓ + 1), div_pos hε (by positivity), fun u hu huu₀ ↦ ?_⟩
  rw [Real.dist_eq] at huu₀ ⊢
  calc |l u - l u₀| ≤ L_ℓ * |u - u₀| := hl_lip u hu u₀ hu₀
    _ ≤ L_ℓ * (ε / (L_ℓ + 1)) := mul_le_mul_of_nonneg_left huu₀.le hLℓ
    _ = (L_ℓ / (L_ℓ + 1)) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := one_mul ε

/-- Product Borel measurability of the symmetric verifier loss composed with a jointly Lipschitz
`[0, 1]`-valued verifier on a Euclidean subtype. -/
theorem measurable_symVerifierLoss_of_lipschitz {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {l : ℝ → ℝ} {L_ℓ L_V : ℝ}
    (hLℓ : 0 ≤ L_ℓ) (hLV : 0 ≤ L_V)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {V : ↥Ω → ↥Ω → ℝ} (hV_rng : ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    (hV_lip : ∀ x₁ x₂ y₁ y₂ : ↥Ω, |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    (b : Bool) :
    Measurable fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V p.1 p.2) := by
  have hV_cont : Continuous fun p : ↥Ω × ↥Ω ↦ V p.1 p.2 :=
    continuous_pair_of_lipschitz hLV hV_lip
  have hl_cont : ContinuousOn l (Icc (0 : ℝ) 1) := continuousOn_Icc_of_lipschitz hLℓ hl_lip
  have hcont : Continuous fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V p.1 p.2) := by
    cases b
    · simp_rw [symVerifierLoss_false]
      exact hl_cont.comp_continuous (continuous_const.sub hV_cont) fun p ↦
        ⟨by linarith [(hV_rng p.1 p.2).2], by linarith [(hV_rng p.1 p.2).1]⟩
    · simp_rw [symVerifierLoss_true]
      exact hl_cont.comp_continuous hV_cont fun p ↦ hV_rng p.1 p.2
  exact hcont.measurable

private lemma abs_symVerifierLoss_comp_sub_le {α : Type*} [PseudoMetricSpace α]
    {l : ℝ → ℝ} {L_ℓ L_V : ℝ} (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {V : α → α → ℝ} (hV_rng : ∀ x y : α, V x y ∈ Icc (0 : ℝ) 1)
    (hV_lip : ∀ x₁ x₂ y₁ y₂ : α, |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    (b : Bool) (x₁ x₂ y₁ y₂ : α) :
    |symVerifierLoss l b (V x₁ y₁) - symVerifierLoss l b (V x₂ y₂)| ≤
      (L_ℓ * L_V) * (dist x₁ x₂ + dist y₁ y₂) := by
  calc |symVerifierLoss l b (V x₁ y₁) - symVerifierLoss l b (V x₂ y₂)|
      ≤ L_ℓ * |V x₁ y₁ - V x₂ y₂| :=
        abs_symVerifierLoss_sub_le hl_lip b (hV_rng x₁ y₁) (hV_rng x₂ y₂)
    _ ≤ L_ℓ * (L_V * (dist x₁ x₂ + dist y₁ y₂)) :=
        mul_le_mul_of_nonneg_left (hV_lip x₁ x₂ y₁ y₂) hLℓ
    _ = (L_ℓ * L_V) * (dist x₁ x₂ + dist y₁ y₂) := by ring

/-- Coordinate-Lipschitz property of `diffRightClass (symVerifierLoss l) 𝒱` on a bounded
Euclidean subtype. -/
theorem isCoordLipschitzClass_diffRightClass {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R)
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B) (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) :
    IsCoordLipschitzClass (fun x : ↥Ω ↦ (x : EuclideanSpace ℝ (Fin d)).ofLp) Set.univ R B
      (L_ℓ * L_V) (diffRightClass (symVerifierLoss l) 𝒱) := by
  refine isCoordLipschitzClass_of_lipschitz_euclideanSubtype (fun x ↦ hΩ x.1 x.2) ?_ ?_
  · intro g hg y
    obtain ⟨V, hV, x, rfl⟩ := mem_diffRightClass_iff.mp hg
    exact abs_symVerifierLoss_le hl_bdd false (hV_rng V hV x y)
  · intro g hg y₁ y₂
    obtain ⟨V, hV, x, rfl⟩ := mem_diffRightClass_iff.mp hg
    have h := abs_symVerifierLoss_comp_sub_le hLℓ hl_lip (hV_rng V hV) (hV_lip V hV)
      false x x y₁ y₂
    rwa [dist_self, zero_add] at h

/-- Coordinate-Lipschitz property of `sameRightClass (symVerifierLoss l) 𝒱` on a bounded
Euclidean subtype. -/
theorem isCoordLipschitzClass_sameRightClass {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R)
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B) (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) :
    IsCoordLipschitzClass (fun x : ↥Ω ↦ (x : EuclideanSpace ℝ (Fin d)).ofLp) Set.univ R B
      (L_ℓ * L_V) (sameRightClass (symVerifierLoss l) 𝒱) := by
  refine isCoordLipschitzClass_of_lipschitz_euclideanSubtype (fun x ↦ hΩ x.1 x.2) ?_ ?_
  · intro g hg y
    obtain ⟨V, hV, x, rfl⟩ := mem_sameRightClass_iff.mp hg
    exact abs_symVerifierLoss_le hl_bdd true (hV_rng V hV x y)
  · intro g hg y₁ y₂
    obtain ⟨V, hV, x, rfl⟩ := mem_sameRightClass_iff.mp hg
    have h := abs_symVerifierLoss_comp_sub_le hLℓ hl_lip (hV_rng V hV) (hV_lip V hV)
      true x x y₁ y₂
    rwa [dist_self, zero_add] at h

private lemma isCoordLipschitzClass_leftMeanClass {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B) (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    (b : Bool) (t : Fin k) :
    IsCoordLipschitzClass (fun x : ↥Ω ↦ (x : EuclideanSpace ℝ (Fin d)).ofLp) Set.univ R B
      (L_ℓ * L_V) {g : ↥Ω → ℝ | ∃ V ∈ 𝒱, g = fun x ↦ ∫ y, symVerifierLoss l b (V x y) ∂(D t)} := by
  refine isCoordLipschitzClass_of_lipschitz_euclideanSubtype (fun x ↦ hΩ x.1 x.2) ?_ ?_
  · rintro _ ⟨V, hV, rfl⟩ x
    have hm : Measurable fun y : ↥Ω ↦ symVerifierLoss l b (V x y) :=
      (measurable_symVerifierLoss_of_lipschitz hLℓ hLV hl_lip (hV_rng V hV) (hV_lip V hV) b).comp
        (measurable_const.prodMk measurable_id)
    have hint : Integrable (fun y : ↥Ω ↦ symVerifierLoss l b (V x y)) (D t) :=
      Integrable.of_bound hm.aestronglyMeasurable B
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le
          (abs_symVerifierLoss_le hl_bdd b (hV_rng V hV x y)))
    calc |∫ y, symVerifierLoss l b (V x y) ∂(D t)|
        ≤ ∫ y, |symVerifierLoss l b (V x y)| ∂(D t) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ symVerifierLoss l b (V x y))
      _ ≤ ∫ _ : ↥Ω, B ∂(D t) :=
          integral_mono hint.abs (integrable_const B) fun y ↦
            abs_symVerifierLoss_le hl_bdd b (hV_rng V hV x y)
      _ = B := by simp
  · rintro _ ⟨V, hV, rfl⟩ x₁ x₂
    have hint : ∀ x : ↥Ω, Integrable (fun y : ↥Ω ↦ symVerifierLoss l b (V x y)) (D t) := fun x ↦
      Integrable.of_bound
        ((measurable_symVerifierLoss_of_lipschitz hLℓ hLV hl_lip (hV_rng V hV)
          (hV_lip V hV) b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        B (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le
          (abs_symVerifierLoss_le hl_bdd b (hV_rng V hV x y)))
    have hdiff_int : Integrable
        (fun y : ↥Ω ↦ symVerifierLoss l b (V x₁ y) - symVerifierLoss l b (V x₂ y)) (D t) :=
      (hint x₁).sub (hint x₂)
    calc |∫ y, symVerifierLoss l b (V x₁ y) ∂(D t) - ∫ y, symVerifierLoss l b (V x₂ y) ∂(D t)|
        = |∫ y, (symVerifierLoss l b (V x₁ y) - symVerifierLoss l b (V x₂ y)) ∂(D t)| := by
          rw [integral_sub (hint x₁) (hint x₂)]
      _ ≤ ∫ y, |symVerifierLoss l b (V x₁ y) - symVerifierLoss l b (V x₂ y)| ∂(D t) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y ↦ symVerifierLoss l b (V x₁ y) - symVerifierLoss l b (V x₂ y))
      _ ≤ ∫ _ : ↥Ω, (L_ℓ * L_V) * dist x₁ x₂ ∂(D t) := by
          refine integral_mono hdiff_int.abs (integrable_const _) fun y ↦ ?_
          have h := abs_symVerifierLoss_comp_sub_le hLℓ hl_lip (hV_rng V hV) (hV_lip V hV)
            b x₁ x₂ y y
          rwa [dist_self, add_zero] at h
      _ = (L_ℓ * L_V) * dist x₁ x₂ := by simp

/-- Coordinate-Lipschitz property of `diffLeftMeanClass D (symVerifierLoss l) 𝒱 j` on a bounded
Euclidean subtype. -/
theorem isCoordLipschitzClass_diffLeftMeanClass {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B) (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    (j : Fin k) :
    IsCoordLipschitzClass (fun x : ↥Ω ↦ (x : EuclideanSpace ℝ (Fin d)).ofLp) Set.univ R B
      (L_ℓ * L_V) (diffLeftMeanClass D (symVerifierLoss l) 𝒱 j) := by
  rw [diffLeftMeanClass_def]
  exact isCoordLipschitzClass_leftMeanClass hΩ D hl_bdd hLℓ hl_lip hV_rng hLV hV_lip false j

/-- Coordinate-Lipschitz property of `sameLeftMeanClass D (symVerifierLoss l) 𝒱 i` on a bounded
Euclidean subtype. -/
theorem isCoordLipschitzClass_sameLeftMeanClass {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B) (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    (i : Fin k) :
    IsCoordLipschitzClass (fun x : ↥Ω ↦ (x : EuclideanSpace ℝ (Fin d)).ofLp) Set.univ R B
      (L_ℓ * L_V) (sameLeftMeanClass D (symVerifierLoss l) 𝒱 i) := by
  rw [sameLeftMeanClass_def]
  exact isCoordLipschitzClass_leftMeanClass hΩ D hl_bdd hLℓ hl_lip hV_rng hLV hV_lip true i

/-- Countable pointwise-dense subclass existence for `diffRightClass (symVerifierLoss l) 𝒱`. -/
theorem hasCountablePointwiseDense_diffRightClass {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) :
    HasCountablePointwiseDense (diffRightClass (symVerifierLoss l) 𝒱) :=
  (isCoordLipschitzClass_diffRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
    hV_lip).hasCountablePointwiseDense hR hB (mul_nonneg hLℓ hLV)

/-- Countable pointwise-dense subclass existence for `diffLeftMeanClass`. -/
theorem hasCountablePointwiseDense_diffLeftMeanClass {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) (j : Fin k) :
    HasCountablePointwiseDense (diffLeftMeanClass D (symVerifierLoss l) 𝒱 j) :=
  (isCoordLipschitzClass_diffLeftMeanClass hΩ D hl_bdd hLℓ hl_lip hV_rng hLV
    hV_lip j).hasCountablePointwiseDense hR hB (mul_nonneg hLℓ hLV)

/-- Countable pointwise-dense subclass existence for `sameRightClass (symVerifierLoss l) 𝒱`. -/
theorem hasCountablePointwiseDense_sameRightClass {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) :
    HasCountablePointwiseDense (sameRightClass (symVerifierLoss l) 𝒱) :=
  (isCoordLipschitzClass_sameRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
    hV_lip).hasCountablePointwiseDense hR hB (mul_nonneg hLℓ hLV)

/-- Countable pointwise-dense subclass existence for `sameLeftMeanClass`. -/
theorem hasCountablePointwiseDense_sameLeftMeanClass {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) (i : Fin k) :
    HasCountablePointwiseDense (sameLeftMeanClass D (symVerifierLoss l) 𝒱 i) :=
  (isCoordLipschitzClass_sameLeftMeanClass hΩ D hl_bdd hLℓ hl_lip hV_rng hLV
    hV_lip i).hasCountablePointwiseDense hR hB (mul_nonneg hLℓ hLV)

/-- Existence of a countable pointwise-dense subclass `𝒱₀ ⊆ 𝒱` preserving pointwise convergence
through the Lipschitz verifier loss `symVerifierLoss l`. -/
theorem exists_countable_pointwiseDense_verifierClass {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    {l : ℝ → ℝ} {L_ℓ : ℝ}
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    {L_V : ℝ} (hLV : 0 ≤ L_V) (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) :
    ∃ 𝒱₀ : Set (↥Ω → ↥Ω → ℝ), 𝒱₀ ⊆ 𝒱 ∧ 𝒱₀.Countable ∧
      ∀ V ∈ 𝒱, ∃ u : ℕ → ↥Ω → ↥Ω → ℝ, (∀ r, u r ∈ 𝒱₀) ∧
        ∀ b x y, Tendsto (fun r ↦ symVerifierLoss l b (u r x y)) atTop
          (𝓝 (symVerifierLoss l b (V x y))) := by
  let coord₂ : ↥Ω × ↥Ω → Fin (d + d) → ℝ := fun p j ↦
    if h : (j : ℕ) < d then (p.1 : EuclideanSpace ℝ (Fin d)).ofLp ⟨j, h⟩
    else (p.2 : EuclideanSpace ℝ (Fin d)).ofLp ⟨(j : ℕ) - d, by omega⟩
  let 𝒢 : Set (↥Ω × ↥Ω → ℝ) := Function.uncurry '' 𝒱
  have hcoord : IsCoordLipschitzClass coord₂ Set.univ R 1 L_V 𝒢 := by
    rw [isCoordLipschitzClass_iff]
    refine ⟨fun p _ j ↦ ?_, ?_, ?_⟩
    · by_cases hj : (j : ℕ) < d
      · simp only [coord₂, hj, ↓reduceDIte]
        exact (euclidean_coord_abs_le p.1.1 ⟨j, hj⟩).trans (hΩ p.1.1 p.1.2)
      · simp only [coord₂, hj, ↓reduceDIte]
        exact (euclidean_coord_abs_le p.2.1 ⟨(j : ℕ) - d, by omega⟩).trans (hΩ p.2.1 p.2.2)
    · rintro _ ⟨V, hV, rfl⟩ p _
      have hr := hV_rng V hV p.1 p.2
      dsimp only [Function.uncurry]
      exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rintro _ ⟨V, hV, rfl⟩ p₁ _ p₂ _
      have hleft : ∀ p : ↥Ω × ↥Ω, ∀ i : Fin d,
          coord₂ p (Fin.castAdd d i) = (p.1 : EuclideanSpace ℝ (Fin d)).ofLp i := fun p i ↦ by
        simp only [coord₂, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
      have hright : ∀ p : ↥Ω × ↥Ω, ∀ i : Fin d,
          coord₂ p (Fin.natAdd d i) = (p.2 : EuclideanSpace ℝ (Fin d)).ofLp i := fun p i ↦ by
        have hnot : ¬ (d + (i : ℕ) < d) := by omega
        simp only [coord₂, Fin.val_natAdd, hnot, ↓reduceDIte]
        exact congrArg (p.2 : EuclideanSpace ℝ (Fin d)).ofLp (Fin.ext (by simp))
      have hsum : ∑ j : Fin (d + d), |coord₂ p₁ j - coord₂ p₂ j| =
          (∑ i : Fin d, |p₁.1.1.ofLp i - p₂.1.1.ofLp i|) +
            (∑ i : Fin d, |p₁.2.1.ofLp i - p₂.2.1.ofLp i|) := by
        rw [Fin.sum_univ_add]
        simp_rw [hleft, hright]
      have hdist : dist p₁.1 p₂.1 + dist p₁.2 p₂.2 ≤
          ∑ j : Fin (d + d), |coord₂ p₁ j - coord₂ p₂ j| := by
        rw [hsum]
        exact add_le_add (euclidean_dist_le_sum_abs p₁.1.1 p₂.1.1)
          (euclidean_dist_le_sum_abs p₁.2.1 p₂.2.1)
      exact (hV_lip V hV p₁.1 p₂.1 p₁.2 p₂.2).trans (mul_le_mul_of_nonneg_left hdist hLV)
  obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, h𝒢₀_lim⟩ :=
    hcoord.hasCountablePointwiseDense hR zero_lt_one hLV
  refine ⟨Function.curry '' 𝒢₀, ?_, h𝒢₀_cnt.image _, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩; obtain ⟨V, hV, rfl⟩ := h𝒢₀_sub hg; exact hV
  · intro V hV
    obtain ⟨w, hw_mem, hw_lim⟩ := h𝒢₀_lim (Function.uncurry V) ⟨V, hV, rfl⟩
    refine ⟨fun r ↦ Function.curry (w r), fun r ↦ mem_image_of_mem _ (hw_mem r),
      fun b x y ↦ ?_⟩
    have hwu : ∀ r, Function.curry (w r) ∈ 𝒱 := fun r ↦ by
      obtain ⟨V', hV', heq⟩ := h𝒢₀_sub (hw_mem r)
      simpa [← heq] using hV'
    have hnorm : Tendsto (fun r ↦ ‖symVerifierLoss l b (w r (x, y)) -
        symVerifierLoss l b (V x y)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (by simpa [mul_zero] using
          ((tendsto_iff_norm_sub_tendsto_zero.mp (hw_lim (x, y))).const_mul L_ℓ))
      simp only [Real.norm_eq_abs]
      exact abs_symVerifierLoss_sub_le hl_lip b
        (hV_rng (Function.curry (w r)) (hwu r) x y) (hV_rng V hV x y)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end EuclideanBridges

/-! ### 2. Repaired Verifier PAC Generalization Bounds Across Dimensions -/

section RepairedPACBounds

private lemma measurable_univariate_classes {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (D : Fin k → Measure ↥Ω)
    [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {L_ℓ L_V : ℝ} (hLℓ : 0 ≤ L_ℓ) (hLV : 0 ≤ L_V)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1)
    (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂)) :
    (∀ g ∈ diffRightClass (symVerifierLoss l) 𝒱, Measurable g) ∧
      (∀ j, ∀ g ∈ diffLeftMeanClass D (symVerifierLoss l) 𝒱 j, Measurable g) ∧
      (∀ g ∈ sameRightClass (symVerifierLoss l) 𝒱, Measurable g) ∧
      (∀ i, ∀ g ∈ sameLeftMeanClass D (symVerifierLoss l) 𝒱 i, Measurable g) := by
  have hm : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V p.1 p.2) :=
    fun V hV b ↦ measurable_symVerifierLoss_of_lipschitz hLℓ hLV hl_lip (hV_rng V hV)
      (hV_lip V hV) b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg; obtain ⟨V, hV, x, rfl⟩ := mem_diffRightClass_iff.mp hg
    exact (hm V hV false).comp (measurable_const.prodMk measurable_id)
  · intro j g hg; obtain ⟨V, hV, rfl⟩ := mem_diffLeftMeanClass_iff.mp hg
    exact (hm V hV false).stronglyMeasurable.integral_prod_right'.measurable
  · intro g hg; obtain ⟨V, hV, x, rfl⟩ := mem_sameRightClass_iff.mp hg
    exact (hm V hV true).comp (measurable_const.prodMk measurable_id)
  · intro i g hg; obtain ⟨V, hV, rfl⟩ := mem_sameLeftMeanClass_iff.mp hg
    exact (hm V hV true).stronglyMeasurable.integral_prod_right'.measurable

private lemma measureReal_verifierGenGap_le_uniform_rad_bound {d k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1) {L_V : ℝ} (hLV : 0 ≤ L_V)
    (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    {δ C_rad : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h_all_dr : ∀ j : Fin k, absPopulationRademacherComplexity (Fin m) (D j)
      (diffRightClass (symVerifierLoss l) 𝒱) ≤ C_rad)
    (h_all_dl : ∀ i j : Fin k, absPopulationRademacherComplexity (Fin m) (D i)
      (diffLeftMeanClass D (symVerifierLoss l) 𝒱 j) ≤ C_rad)
    (h_all_sr : ∀ i : Fin k, absPopulationRademacherComplexity (Fin m) (D i)
      (sameRightClass (symVerifierLoss l) 𝒱) ≤ C_rad)
    (h_all_sl : ∀ i : Fin k, absPopulationRademacherComplexity (Fin m) (D i)
      (sameLeftMeanClass D (symVerifierLoss l) 𝒱 i) ≤ C_rad) :
    1 - δ ≤ (stratifiedSampleMeasure D m).real
      {S | verifierGenGap D (symVerifierLoss l) 𝒱 S ≤
        2 * B / (m : ℝ) + 8 * C_rad + 4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))} := by
  obtain ⟨𝒱₀, hsub, hcount, hdense⟩ := exists_countable_pointwiseDense_verifierClass hΩ hR
    hl_lip hV_rng hLV hV_lip
  have hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V p.1 p.2) :=
    fun V hV b ↦ measurable_symVerifierLoss_of_lipschitz hLℓ hLV hl_lip (hV_rng V hV)
      (hV_lip V hV) b
  have hbdd : ∀ V ∈ 𝒱, ∀ b x y, |symVerifierLoss l b (V x y)| ≤ B := fun V hV b x y ↦
    abs_symVerifierLoss_le hl_bdd b (hV_rng V hV x y)
  have hsep_dr := hasCountablePointwiseDense_diffRightClass hΩ hR hB hl_bdd hLℓ hl_lip hV_rng
    hLV hV_lip
  have hsep_dl := fun j ↦ hasCountablePointwiseDense_diffLeftMeanClass hΩ hR D hB hl_bdd hLℓ
    hl_lip hV_rng hLV hV_lip j
  have hsep_sr := hasCountablePointwiseDense_sameRightClass hΩ hR hB hl_bdd hLℓ hl_lip hV_rng
    hLV hV_lip
  have hsep_sl := fun i ↦ hasCountablePointwiseDense_sameLeftMeanClass hΩ hR D hB hl_bdd hLℓ
    hl_lip hV_rng hLV hV_lip i
  have hconc := measureReal_verifierGenGap_le_rad_add_ge hk hm D (symVerifierLoss l) h𝒱 hsub hcount
    hmeas hbdd hdense hsep_dr hsep_dl hsep_sr hsep_sl hδ hδ1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have hk_ne : (k : ℝ) ≠ 0 := hk0.ne'
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1.ne'
  have hdiff_le : ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      (absPopulationRademacherComplexity (Fin m) (D j) (diffRightClass (symVerifierLoss l) 𝒱) +
       absPopulationRademacherComplexity (Fin m) (D i)
         (diffLeftMeanClass D (symVerifierLoss l) 𝒱 j)) ≤ 2 * C_rad := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      add_le_add (h_all_dr j) (h_all_dl i j)) (inv_nonneg.mpr (mul_pos hk0 hk1).le)).trans_eq ?_
    have hinner : ∀ i : Fin k, ∑ _j ∈ Finset.univ.erase i, (C_rad + C_rad) =
        ((k : ℝ) - 1) * (C_rad + C_rad) := fun i ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast (by omega : 1 ≤ k)]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hsame_le : (k : ℝ)⁻¹ * ∑ i : Fin k,
      (absPopulationRademacherComplexity (Fin m) (D i) (sameRightClass (symVerifierLoss l) 𝒱) +
       absPopulationRademacherComplexity (Fin m) (D i)
         (sameLeftMeanClass D (symVerifierLoss l) 𝒱 i)) ≤ 2 * C_rad := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      add_le_add (h_all_sr i) (h_all_sl i)) (inv_nonneg.mpr hk0.le)).trans_eq ?_
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  refine hconc.trans (measureReal_mono fun S hS ↦ ?_)
  change verifierGenGap D (symVerifierLoss l) 𝒱 S ≤ _ at hS ⊢
  linarith

/-- Repaired high-probability PAC generalization bound for `verifierGenGap` in dimension `d ≥ 3`
as a function of per-class sample count `m`. -/
theorem verifierGenGap_pac_bound_dim_ge_three {d k m : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1) {L_V : ℝ} (hLV : 0 ≤ L_V)
    (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure D m).real
      {S | verifierGenGap D (symVerifierLoss l) 𝒱 S ≤
        2 * B / (m : ℝ) +
        8 * lipschitzRadConst d R B (L_ℓ * L_V) * (m : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
        4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))} := by
  have hm_pos : 0 < m := by omega
  obtain ⟨hm_dr, hm_dl, hm_sr, hm_sl⟩ :=
    measurable_univariate_classes D hLℓ hLV hl_lip hV_rng hV_lip
  have hbound := measureReal_verifierGenGap_le_uniform_rad_bound hk hm hΩ hR D hB hl_bdd hLℓ hl_lip
    h𝒱 hV_rng hLV hV_lip hδ hδ1
    (C_rad := lipschitzRadConst d R B (L_ℓ * L_V) * (m : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
    (fun j ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass (D j) hd hm_pos hR hB
      (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_diffRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
        hV_lip) hm_dr)
    (fun i j ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass (D i) hd hm_pos hR hB
      (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_diffLeftMeanClass hΩ D hl_bdd hLℓ hl_lip hV_rng
        hLV hV_lip j) (hm_dl j))
    (fun i ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass (D i) hd hm_pos hR hB
      (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_sameRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
        hV_lip) hm_sr)
    (fun i ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass (D i) hd hm_pos hR hB
      (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_sameLeftMeanClass hΩ D hl_bdd hLℓ hl_lip hV_rng
        hLV hV_lip i) (hm_sl i))
  simpa only [mul_assoc] using hbound

/-- Repaired high-probability PAC generalization bound in dimension `d ≥ 3` written in terms of
the total sample size `n = k * m`. -/
theorem verifierGenGap_pac_bound_of_total_samples {d k m n : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k)
    (hm : 2 ≤ m) (hn : n = k * m)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1) {L_V : ℝ} (hLV : 0 ≤ L_V)
    (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure D m).real
      {S | verifierGenGap D (symVerifierLoss l) 𝒱 S ≤
        (2 * B + 8 * lipschitzRadConst d R B (L_ℓ * L_V)) *
          ((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) +
        4 * B * √(2 * Real.log (1 / δ) / (n : ℝ))} := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn_eq : (n : ℝ) = (k : ℝ) * (m : ℝ) := by subst hn; push_cast; rfl
  have hm_eq : (m : ℝ) = (n : ℝ) / (k : ℝ) := by rw [hn_eq, mul_div_cancel_left₀ _ hk_pos.ne']
  have hrpow_eq : (m : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = ((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [show -(1 : ℝ) / (d : ℝ) = -((1 : ℝ) / (d : ℝ)) by ring, Real.rpow_neg hm_pos.le,
      ← Real.inv_rpow hm_pos.le, hm_eq, inv_div]
  have hdiag_le : 2 * B / (m : ℝ) ≤ 2 * B * ((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hexp : (-1 : ℝ) ≤ -(1 : ℝ) / (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ hd1 hd_pos.le
    have hpow : (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_neg_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp
    rw [div_eq_mul_inv, ← hrpow_eq]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hbound := verifierGenGap_pac_bound_dim_ge_three hd hk hm hΩ hR D hB hl_bdd hLℓ hl_lip h𝒱
    hV_rng hLV hV_lip hδ hδ1
  refine hbound.trans (measureReal_mono fun S hS ↦ ?_)
  change verifierGenGap D (symVerifierLoss l) 𝒱 S ≤ _ at hS ⊢
  calc verifierGenGap D (symVerifierLoss l) 𝒱 S
      ≤ 2 * B / (m : ℝ) +
          8 * lipschitzRadConst d R B (L_ℓ * L_V) * (m : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
          4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ))) := hS
    _ ≤ 2 * B * ((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) +
          8 * lipschitzRadConst d R B (L_ℓ * L_V) * ((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) +
          4 * B * √(2 * Real.log (1 / δ) / (n : ℝ)) :=
        add_le_add (add_le_add hdiag_le (le_of_eq (by rw [hrpow_eq]))) (le_of_eq (by rw [hn_eq]))
    _ = (2 * B + 8 * lipschitzRadConst d R B (L_ℓ * L_V)) *
          ((k : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) +
          4 * B * √(2 * Real.log (1 / δ) / (n : ℝ)) := by ring

/-- Repaired high-probability PAC generalization bound for `verifierGenGap` in dimension `d = 1`
with rate `O(m^{-1/2} + √(log(1 / δ) / (k * m)))`. -/
theorem verifierGenGap_pac_bound_dim_one {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1) {L_V : ℝ} (hLV : 0 ≤ L_V)
    (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure D m).real
      {S | verifierGenGap D (symVerifierLoss l) 𝒱 S ≤
        2 * B / (m : ℝ) +
        8 * lipschitzRadConst1 R B (L_ℓ * L_V) / √(m : ℝ) +
        4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))} := by
  have hm_pos : 0 < m := by omega
  obtain ⟨hm_dr, hm_dl, hm_sr, hm_sl⟩ :=
    measurable_univariate_classes D hLℓ hLV hl_lip hV_rng hV_lip
  have hbound := measureReal_verifierGenGap_le_uniform_rad_bound hk hm hΩ hR D hB hl_bdd hLℓ hl_lip
    h𝒱 hV_rng hLV hV_lip hδ hδ1 (C_rad := lipschitzRadConst1 R B (L_ℓ * L_V) / √(m : ℝ))
    (fun j ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_one (D j) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_diffRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
        hV_lip) hm_dr)
    (fun i j ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_one (D i) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_diffLeftMeanClass hΩ D hl_bdd hLℓ hl_lip
        hV_rng hLV hV_lip j) (hm_dl j))
    (fun i ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_one (D i) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_sameRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
        hV_lip) hm_sr)
    (fun i ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_one (D i) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_sameLeftMeanClass hΩ D hl_bdd hLℓ hl_lip
        hV_rng hLV hV_lip i) (hm_sl i))
  simpa only [mul_div_assoc'] using hbound

/-- Repaired high-probability PAC generalization bound for `verifierGenGap` in dimension `d = 2`
with rate `O(log(m + 2) / √m + √(log(1 / δ) / (k * m)))`. -/
theorem verifierGenGap_pac_bound_dim_two {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) (hR : 0 ≤ R)
    (D : Fin k → Measure ↥Ω) [∀ i, IsProbabilityMeasure (D i)]
    {l : ℝ → ℝ} {B L_ℓ : ℝ} (hB : 0 < B) (hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (hLℓ : 0 ≤ L_ℓ)
    (hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L_ℓ * |u₁ - u₂|)
    {𝒱 : Set (↥Ω → ↥Ω → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1) {L_V : ℝ} (hLV : 0 ≤ L_V)
    (hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ L_V * (dist x₁ x₂ + dist y₁ y₂))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure D m).real
      {S | verifierGenGap D (symVerifierLoss l) 𝒱 S ≤
        2 * B / (m : ℝ) +
        8 * lipschitzRadConst2 R B (L_ℓ * L_V) * (Real.log ((m : ℝ) + 2) / √(m : ℝ)) +
        4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))} := by
  have hm_pos : 0 < m := by omega
  obtain ⟨hm_dr, hm_dl, hm_sr, hm_sl⟩ :=
    measurable_univariate_classes D hLℓ hLV hl_lip hV_rng hV_lip
  have hbound := measureReal_verifierGenGap_le_uniform_rad_bound hk hm hΩ hR D hB hl_bdd hLℓ hl_lip
    h𝒱 hV_rng hLV hV_lip hδ hδ1
    (C_rad := lipschitzRadConst2 R B (L_ℓ * L_V) * (Real.log ((m : ℝ) + 2) / √(m : ℝ)))
    (fun j ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_two (D j) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_diffRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
        hV_lip) hm_dr)
    (fun i j ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_two (D i) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_diffLeftMeanClass hΩ D hl_bdd hLℓ hl_lip
        hV_rng hLV hV_lip j) (hm_dl j))
    (fun i ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_two (D i) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_sameRightClass hΩ hl_bdd hLℓ hl_lip hV_rng
        hV_lip) hm_sr)
    (fun i ↦ absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_two (D i) hm_pos
      hR hB (mul_nonneg hLℓ hLV) (isCoordLipschitzClass_sameLeftMeanClass hΩ D hl_bdd hLℓ hl_lip
        hV_rng hLV hV_lip i) (hm_sl i))
  simpa only [mul_assoc] using hbound

end RepairedPACBounds

/-! ### 3. Erratum 2 Counterexample: Refuting the `O(k / n)` Confidence Term and `d = 1` Rate -/

section Erratum2Counterexample

private lemma expect_units_fin_succ {n : ℕ} (φ : (Fin (n + 1) → ℤˣ) → ℝ) :
    (𝔼 ε : Fin (n + 1) → ℤˣ, φ ε) =
      (1 / 2 : ℝ) * (𝔼 ε : Fin n → ℤˣ, (φ (Fin.cons 1 ε) + φ (Fin.cons (-1) ε))) := by
  let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun ε ↦ (ε 0, Fin.tail ε),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ε ↦ Fin.cons_self_tail ε }
  rw [← Fintype.expect_equiv e _ φ (fun _ ↦ rfl)]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod,
    show Fintype.card ℤˣ = 2 by decide, Nat.cast_mul, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type_right]
  simp_rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
  simp only [e, Equiv.coe_fn_mk]; ring

private lemma expect_rademacher_sq_and_fourth (n : ℕ) :
    (𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ)) ^ 2) = (n : ℝ) ∧
      (𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ)) ^ 4) ≤ 3 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih2, ih4⟩
    let S : (Fin n → ℤˣ) → ℝ := fun ε ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ)
    have hcons : ∀ (u : ℤˣ) (ε : Fin n → ℤˣ),
        (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) u ε i : ℤ) : ℝ)) =
          ((u : ℤ) : ℝ) + S ε := fun u ε ↦ by rw [Fin.sum_univ_succ]; simp [S]
    refine ⟨?_, ?_⟩ <;> rw [expect_units_fin_succ]
    · have hsq : (fun ε : Fin n → ℤˣ ↦
          (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε i : ℤ) : ℝ)) ^ 2 +
            (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε i : ℤ) : ℝ)) ^ 2) =
          fun ε ↦ 2 + 2 * (S ε) ^ 2 := funext fun ε ↦ by rw [hcons 1, hcons (-1)]; push_cast; ring
      rw [hsq, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect, ih2]
      push_cast; ring
    · have h4 : (fun ε : Fin n → ℤˣ ↦
          (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε i : ℤ) : ℝ)) ^ 4 +
            (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε i : ℤ) : ℝ)) ^ 4) =
          fun ε ↦ 2 + 12 * (S ε) ^ 2 + 2 * (S ε) ^ 4 := funext fun ε ↦ by
        rw [hcons 1, hcons (-1)]; push_cast; ring
      rw [h4, Finset.expect_add_distrib, Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect, ih2, ← Finset.mul_expect]
      push_cast; linarith

private lemma card_rademacher_neg_tail_ge {m : ℕ} (hm : 1 ≤ m) :
    (3 / 32 : ℝ) * (2 : ℝ) ^ m ≤
      ((Finset.univ.filter fun ε : Fin m → ℤˣ ↦
        ∑ q : Fin m, ((ε q : ℤ) : ℝ) ≤ -√(m : ℝ) / 2).card : ℝ) := by
  classical
  let S : (Fin m → ℤˣ) → ℝ := fun ε ↦ ∑ q : Fin m, ((ε q : ℤ) : ℝ)
  let A : Finset (Fin m → ℤˣ) := Finset.univ.filter fun ε ↦ (m : ℝ) / 4 ≤ (S ε) ^ 2
  let A_neg : Finset (Fin m → ℤˣ) := Finset.univ.filter fun ε ↦ S ε ≤ -√(m : ℝ) / 2
  let A_pos : Finset (Fin m → ℤˣ) := Finset.univ.filter fun ε ↦ √(m : ℝ) / 2 ≤ S ε
  have hcard : (Fintype.card (Fin m → ℤˣ) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 by decide]; push_cast; rfl
  obtain ⟨h2_exp, h4_exp⟩ := expect_rademacher_sq_and_fourth m
  have hsum2 : ∑ ε : Fin m → ℤˣ, (S ε) ^ 2 = (2 : ℝ) ^ m * (m : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, hcard, div_eq_iff (by positivity)] at h2_exp; linarith
  have hsum4 : ∑ ε : Fin m → ℤˣ, (S ε) ^ 4 ≤ (2 : ℝ) ^ m * (3 * (m : ℝ) ^ 2) := by
    rw [Fintype.expect_eq_sum_div_card, hcard, div_le_iff₀ (by positivity)] at h4_exp; linarith
  have hsplit := Finset.sum_sdiff (f := fun ε ↦ (S ε) ^ 2) (Finset.subset_univ A)
  have hcompl_le : ∑ ε ∈ Finset.univ \ A, (S ε) ^ 2 ≤ (2 : ℝ) ^ m * ((m : ℝ) / 4) := by
    have hpt : ∀ ε ∈ Finset.univ \ A, (S ε) ^ 2 ≤ (m : ℝ) / 4 := fun ε hε ↦ by
      have hnot : ¬ (m : ℝ) / 4 ≤ (S ε) ^ 2 := by simpa [A] using (Finset.mem_sdiff.mp hε).2
      linarith
    calc ∑ ε ∈ Finset.univ \ A, (S ε) ^ 2
        ≤ ∑ _ε ∈ Finset.univ \ A, ((m : ℝ) / 4) := Finset.sum_le_sum hpt
      _ = ((Finset.univ \ A).card : ℝ) * ((m : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (Fin m → ℤˣ) : ℝ) * ((m : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)
      _ = (2 : ℝ) ^ m * ((m : ℝ) / 4) := by rw [hcard]
  have hA_sum : (3 / 4 : ℝ) * (2 : ℝ) ^ m * (m : ℝ) ≤ ∑ ε ∈ A, (S ε) ^ 2 := by linarith
  have hcs : (∑ ε ∈ A, (S ε) ^ 2) ^ 2 ≤ (A.card : ℝ) * (∑ ε ∈ A, (S ε) ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun ε ↦ (S ε) ^ 2)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using h
  have hsumA4 : ∑ ε ∈ A, (S ε) ^ 4 ≤ (2 : ℝ) ^ m * (3 * (m : ℝ) ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦ by positivity).trans
      hsum4
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hA_card : (3 / 16 : ℝ) * (2 : ℝ) ^ m ≤ (A.card : ℝ) := by
    have hsq_le : ((3 / 4 : ℝ) * (2 : ℝ) ^ m * (m : ℝ)) ^ 2 ≤
        (A.card : ℝ) * ((2 : ℝ) ^ m * (3 * (m : ℝ) ^ 2)) :=
      (pow_le_pow_left₀ (by positivity) hA_sum 2).trans
        (hcs.trans (mul_le_mul_of_nonneg_left hsumA4 (Nat.cast_nonneg _)))
    have hden_pos : 0 < (2 : ℝ) ^ m * (3 * (m : ℝ) ^ 2) := by positivity
    rw [← div_le_iff₀ hden_pos] at hsq_le
    refine le_trans ?_ hsq_le
    rw [le_div_iff₀ hden_pos]; nlinarith
  have hsub : A ⊆ A_neg ∪ A_pos := fun ε hε ↦ by
    have hsq : (√(m : ℝ) / 2) ^ 2 ≤ (S ε) ^ 2 := by
      have heq : (√(m : ℝ) / 2) ^ 2 = (m : ℝ) / 4 := by
        rw [div_pow, Real.sq_sqrt hm_pos.le]; norm_num
      rw [heq]; exact (Finset.mem_filter.mp hε).2
    have habs : √(m : ℝ) / 2 ≤ |S ε| := by
      rw [← abs_of_nonneg (show 0 ≤ √(m : ℝ) / 2 by positivity)]; exact sq_le_sq.mp hsq
    rcases le_abs.mp habs with hpos | hneg
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hcard_eq : A_pos.card = A_neg.card := by
    refine Finset.card_bij (fun ε _ ↦ -ε) (fun ε hε ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun ε hε ↦ ?_)
    · have hSneg : S (-ε) = -S ε := by
        simp only [S, Pi.neg_apply, Units.val_neg, Int.cast_neg, Finset.sum_neg_distrib]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linarith [(Finset.mem_filter.mp hε).2, hSneg]
    · have hSneg : S (-ε) = -S ε := by
        simp only [S, Pi.neg_apply, Units.val_neg, Int.cast_neg, Finset.sum_neg_distrib]
      refine ⟨-ε, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg ε⟩
      linarith [(Finset.mem_filter.mp hε).2, hSneg]
  have hcard_un : (A.card : ℝ) ≤ 2 * (A_neg.card : ℝ) := by
    have hnat : A.card ≤ A_neg.card + A_pos.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hcard_eq] at hnat
    exact_mod_cast hnat.trans_eq (by ring)
  linarith

private lemma isProbabilityMeasure_half_dirac {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma integral_half_dirac_add {α : Type*} [MeasurableSpace α] (a b : α)
    {φ : α → ℝ} (hφ : Measurable φ) {C : ℝ} (hbdd : ∀ x, |φ x| ≤ C) :
    ∫ x, φ x ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b)) =
      (φ a + φ b) / 2 := by
  have ha : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    ⟨by simp⟩
  have hb : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    ⟨by simp⟩
  have hint_a : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    Integrable.of_bound hφ.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd x))
  have hint_b : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    Integrable.of_bound hφ.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd x))
  rw [integral_add_measure hint_a hint_b, integral_smul_measure, integral_smul_measure,
    integral_dirac' φ a hφ.stronglyMeasurable, integral_dirac' φ b hφ.stronglyMeasurable,
    smul_eq_mul, smul_eq_mul]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = 1 / 2 := by simp
  rw [hhalf]; ring

/-- Uniform `m ≥ 2` lower bound for the one-dimensional quadratic-loss counterexample on the unit
closed ball with two classes and a singleton Lipschitz verifier class. -/
theorem erratum2_verifierGenGap_lower_bound {m : ℕ} (hm : 2 ≤ m) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ePlusVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let eMinusVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
    let ePlus : ↥Ω := ⟨ePlusVec, by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [ePlusVec]⟩
    let eMinus : ↥Ω := ⟨eMinusVec, by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [eMinusVec]⟩
    let z₀ : ↥Ω := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let D : Fin 2 → Measure ↥Ω := fun i ↦
      if i = 0 then (1 / 2 : ℝ≥0∞) • Measure.dirac eMinus + (1 / 2 : ℝ≥0∞) • Measure.dirac ePlus
      else Measure.dirac z₀
    let l : ℝ → ℝ := fun u ↦ u ^ 2
    let V₀ : ↥Ω → ↥Ω → ℝ := fun x y ↦
      3 / 4 + ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0 + (y : EuclideanSpace ℝ (Fin 1)).ofLp 0) / 8
    (∀ x ∈ Ω, ‖x‖ ≤ 1) ∧
      (∀ x y : ↥Ω, V₀ x y ∈ Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ y₁ y₂ : ↥Ω, |V₀ x₁ y₁ - V₀ x₂ y₂| ≤ (1 / 4 : ℝ) * (dist x₁ x₂ + dist y₁ y₂)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ 1) ∧
      (∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ 2 * |u₁ - u₂|) ∧
      (∀ i : Fin 2, IsProbabilityMeasure (D i)) ∧
      (3 / 32 : ℝ) ≤ (stratifiedSampleMeasure D m).real
        {S | 3 / (64 * √(m : ℝ)) ≤ verifierGenGap D (symVerifierLoss l) {V₀} S} := by
  intro Ω ePlusVec eMinusVec ePlus eMinus z₀ D l V₀
  have hΩ_bdd : ∀ x ∈ Ω, ‖x‖ ≤ 1 := fun x hx ↦ by
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hV_rng : ∀ x y : ↥Ω, V₀ x y ∈ Icc (0 : ℝ) 1 := fun x y ↦ by
    have hx := abs_le.mp ((euclidean_coord_abs_le x.1 0).trans (hΩ_bdd x.1 x.2))
    have hy := abs_le.mp ((euclidean_coord_abs_le y.1 0).trans (hΩ_bdd y.1 y.2))
    dsimp [V₀]; exact ⟨by linarith, by linarith⟩
  have hV_lip : ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V₀ x₁ y₁ - V₀ x₂ y₂| ≤ (1 / 4 : ℝ) * (dist x₁ x₂ + dist y₁ y₂) := fun x₁ x₂ y₁ y₂ ↦ by
    have hdiff : V₀ x₁ y₁ - V₀ x₂ y₂ =
        ((x₁.1.ofLp 0 - x₂.1.ofLp 0) + (y₁.1.ofLp 0 - y₂.1.ofLp 0)) / 8 := by
      dsimp [V₀]; ring
    have h1 : |x₁.1.ofLp 0 - x₂.1.ofLp 0| ≤ dist x₁ x₂ := by
      rw [← PiLp.sub_apply]
      exact (euclidean_coord_abs_le (x₁.1 - x₂.1) 0).trans_eq
        ((dist_eq_norm x₁.1 x₂.1).symm.trans (Subtype.dist_eq x₁ x₂).symm)
    have h2 : |y₁.1.ofLp 0 - y₂.1.ofLp 0| ≤ dist y₁ y₂ := by
      rw [← PiLp.sub_apply]
      exact (euclidean_coord_abs_le (y₁.1 - y₂.1) 0).trans_eq
        ((dist_eq_norm y₁.1 y₂.1).symm.trans (Subtype.dist_eq y₁ y₂).symm)
    rw [hdiff, abs_div, show |(8 : ℝ)| = 8 by norm_num]
    linarith [abs_add_le (x₁.1.ofLp 0 - x₂.1.ofLp 0) (y₁.1.ofLp 0 - y₂.1.ofLp 0),
      show 0 ≤ dist x₁ x₂ + dist y₁ y₂ from add_nonneg dist_nonneg dist_nonneg]
  have hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ 1 := fun u hu ↦ by
    dsimp [l]; rw [abs_of_nonneg (sq_nonneg u)]; nlinarith [hu.1, hu.2]
  have hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1,
      |l u₁ - l u₂| ≤ 2 * |u₁ - u₂| := fun u₁ hu₁ u₂ hu₂ ↦ by
    dsimp [l]; rw [show u₁ ^ 2 - u₂ ^ 2 = (u₁ + u₂) * (u₁ - u₂) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith [hu₁.1, hu₂.1])]; linarith [hu₁.2, hu₂.2]
  have hD0_eq : D 0 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac eMinus + (1 / 2 : ℝ≥0∞) • Measure.dirac ePlus :=
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hD1_eq : D 1 = Measure.dirac z₀ := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hD_prob : ∀ i : Fin 2, IsProbabilityMeasure (D i) := fun i ↦ by
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hD0_eq]
      exact isProbabilityMeasure_half_dirac eMinus ePlus
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hD1_eq]
      infer_instance
  have hmeas_sym : ∀ b, Measurable fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V₀ p.1 p.2) :=
    measurable_symVerifierLoss_of_lipschitz (by norm_num) (by norm_num) hl_lip hV_rng hV_lip
  have hbdd_sym : ∀ b x y, |symVerifierLoss l b (V₀ x y)| ≤ 1 := fun b x y ↦
    abs_symVerifierLoss_le hl_bdd b (hV_rng x y)
  have hint_prod_D01 : ∀ b : Bool,
      ∫ p : ↥Ω × ↥Ω, symVerifierLoss l b (V₀ p.1 p.2) ∂((D 0).prod (D 1)) =
        (symVerifierLoss l b (V₀ eMinus z₀) + symVerifierLoss l b (V₀ ePlus z₀)) / 2 := fun b ↦ by
    have hint : Integrable (fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V₀ p.1 p.2))
        ((D 0).prod (D 1)) :=
      Integrable.of_bound (hmeas_sym b).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd_sym b p.1 p.2))
    rw [integral_prod _ hint]
    have hD1 : ∀ x : ↥Ω,
        ∫ y, symVerifierLoss l b (V₀ x y) ∂(D 1) = symVerifierLoss l b (V₀ x z₀) := fun x ↦ by
      rw [hD1_eq]
      exact integral_dirac' _ z₀
        ((hmeas_sym b).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    simp_rw [hD1, hD0_eq]
    exact integral_half_dirac_add eMinus ePlus
      ((hmeas_sym b).comp (measurable_id.prodMk measurable_const)) (fun x ↦ hbdd_sym b x z₀)
  have hint_prod_D10 : ∀ b : Bool,
      ∫ p : ↥Ω × ↥Ω, symVerifierLoss l b (V₀ p.1 p.2) ∂((D 1).prod (D 0)) =
        (symVerifierLoss l b (V₀ z₀ eMinus) + symVerifierLoss l b (V₀ z₀ ePlus)) / 2 := fun b ↦ by
    have hint : Integrable (fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V₀ p.1 p.2))
        ((D 1).prod (D 0)) :=
      Integrable.of_bound (hmeas_sym b).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd_sym b p.1 p.2))
    rw [integral_prod _ hint, hD1_eq, hD0_eq,
      integral_dirac' _ z₀ ((hmeas_sym b).stronglyMeasurable.integral_prod_right')]
    exact integral_half_dirac_add eMinus ePlus
      ((hmeas_sym b).comp (measurable_const.prodMk measurable_id)) (fun y ↦ hbdd_sym b z₀ y)
  have hint_prod_D00 :
      ∫ p : ↥Ω × ↥Ω, symVerifierLoss l true (V₀ p.1 p.2) ∂((D 0).prod (D 0)) =
        (symVerifierLoss l true (V₀ eMinus eMinus) + symVerifierLoss l true (V₀ eMinus ePlus) +
          symVerifierLoss l true (V₀ ePlus eMinus) + symVerifierLoss l true (V₀ ePlus ePlus)) /
          4 := by
    have hint : Integrable (fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l true (V₀ p.1 p.2))
        ((D 0).prod (D 0)) :=
      Integrable.of_bound (hmeas_sym true).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd_sym true p.1 p.2))
    rw [integral_prod _ hint, hD0_eq]
    have hinner : ∀ x : ↥Ω, ∫ y, symVerifierLoss l true (V₀ x y) ∂
        ((1 / 2 : ℝ≥0∞) • Measure.dirac eMinus + (1 / 2 : ℝ≥0∞) • Measure.dirac ePlus) =
        (symVerifierLoss l true (V₀ x eMinus) + symVerifierLoss l true (V₀ x ePlus)) / 2 :=
      fun x ↦ integral_half_dirac_add eMinus ePlus
        ((hmeas_sym true).comp (measurable_const.prodMk measurable_id))
        (fun y ↦ hbdd_sym true x y)
    simp_rw [hinner]
    have hm_outer : Measurable fun x : ↥Ω ↦
        (symVerifierLoss l true (V₀ x eMinus) + symVerifierLoss l true (V₀ x ePlus)) / 2 :=
      (((hmeas_sym true).comp (measurable_id.prodMk measurable_const)).add
        ((hmeas_sym true).comp (measurable_id.prodMk measurable_const))).div_const 2
    have houter := integral_half_dirac_add eMinus ePlus hm_outer (C := 1) fun x ↦ by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith [abs_add_le (symVerifierLoss l true (V₀ x eMinus))
        (symVerifierLoss l true (V₀ x ePlus)), hbdd_sym true x eMinus, hbdd_sym true x ePlus]
    linarith
  have hint_prod_D11 :
      ∫ p : ↥Ω × ↥Ω, symVerifierLoss l true (V₀ p.1 p.2) ∂((D 1).prod (D 1)) =
        symVerifierLoss l true (V₀ z₀ z₀) := by
    have hint : Integrable (fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l true (V₀ p.1 p.2))
        ((D 1).prod (D 1)) :=
      Integrable.of_bound (hmeas_sym true).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd_sym true p.1 p.2))
    rw [integral_prod _ hint, hD1_eq]
    have hinner : ∀ x : ↥Ω,
        ∫ y, symVerifierLoss l true (V₀ x y) ∂Measure.dirac z₀ =
          symVerifierLoss l true (V₀ x z₀) := fun x ↦
      integral_dirac' _ z₀
        ((hmeas_sym true).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    simp_rw [hinner]
    exact integral_dirac' _ z₀
      ((hmeas_sym true).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hePlus_val : (ePlus : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 := by simp [ePlus, ePlusVec]
  have heMinus_val : (eMinus : EuclideanSpace ℝ (Fin 1)).ofLp 0 = -1 := by simp [eMinus, eMinusVec]
  have hz₀_val : (z₀ : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := by simp [z₀]
  have htrue : trueVerifierRisk D (symVerifierLoss l) V₀ = 21 / 32 := by
    rw [trueVerifierRisk_def, trueDiffRisk_def, trueSameRisk_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [her0, her1, Finset.sum_singleton, Finset.sum_singleton,
      hint_prod_D01, hint_prod_D10, hint_prod_D00, hint_prod_D11]
    simp only [symVerifierLoss_false, symVerifierLoss_true, l, V₀, hePlus_val, heMinus_val,
      hz₀_val]
    norm_num
  let S_of : (Fin m → ℤˣ) → Fin 2 → Fin m → ↥Ω := fun ε i q ↦
    if i = 0 then (if ε q = 1 then ePlus else eMinus) else z₀
  have hS_of_coord : ∀ (ε : Fin m → ℤˣ) (q : Fin m),
      ((S_of ε 0 q : ↥Ω) : EuclideanSpace ℝ (Fin 1)).ofLp 0 = ((ε q : ℤ) : ℝ) := fun ε q ↦ by
    rcases Int.units_eq_one_or (ε q) with h | h <;> simp [S_of, h, hePlus_val, heMinus_val]
  have hS_of_z : ∀ (ε : Fin m → ℤˣ) (q : Fin m),
      ((S_of ε 1 q : ↥Ω) : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := fun ε q ↦ by
    simp [S_of, hz₀_val]
  have hunit_sq : ∀ u : ℤˣ, (((u : ℤ) : ℝ)) ^ 2 = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hemp_diff : ∀ ε : Fin m → ℤˣ,
      let sumS : ℝ := ∑ q : Fin m, ((ε q : ℤ) : ℝ)
      empVerifierRisk (symVerifierLoss l) (S_of ε) V₀ -
          trueVerifierRisk D (symVerifierLoss l) V₀ =
        sumS / (8 * (m : ℝ)) + (sumS ^ 2 - (m : ℝ)) / (64 * (m : ℝ) * ((m : ℝ) - 1)) := by
    intro ε; dsimp only
    let s : Fin m → ℝ := fun q ↦ ((ε q : ℤ) : ℝ)
    let sumS : ℝ := ∑ q : Fin m, s q
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
    have hV01 : ∀ q r : Fin m,
        symVerifierLoss l false (V₀ (S_of ε 0 q) (S_of ε 1 r)) = (1 / 4 - s q / 8) ^ 2 :=
      fun q r ↦ by simp only [symVerifierLoss_false, l, V₀, hS_of_coord, hS_of_z, s]; ring
    have hV10 : ∀ q r : Fin m,
        symVerifierLoss l false (V₀ (S_of ε 1 q) (S_of ε 0 r)) = (1 / 4 - s r / 8) ^ 2 :=
      fun q r ↦ by simp only [symVerifierLoss_false, l, V₀, hS_of_coord, hS_of_z, s]; ring
    have hV00 : ∀ q r : Fin m,
        symVerifierLoss l true (V₀ (S_of ε 0 q) (S_of ε 0 r)) =
          (3 / 4 + (s q + s r) / 8) ^ 2 := fun q r ↦ by
      simp only [symVerifierLoss_true, l, V₀, hS_of_coord, s]
    have hV11 : ∀ q r : Fin m,
        symVerifierLoss l true (V₀ (S_of ε 1 q) (S_of ε 1 r)) = (3 / 4) ^ 2 := fun q r ↦ by
      simp only [symVerifierLoss_true, l, V₀, hS_of_z]; norm_num
    have hsum_01 : ∑ q : Fin m, ∑ _r : Fin m, (1 / 4 - s q / 8) ^ 2 =
        (m : ℝ) ^ 2 * (5 / 64) - (m : ℝ) * sumS / 16 := by
      have hq : ∀ q : Fin m, (1 / 4 - s q / 8) ^ 2 = 5 / 64 - s q / 16 := fun q ↦ by
        have hs2 : s q ^ 2 = 1 := hunit_sq (ε q)
        calc (1 / 4 - s q / 8) ^ 2 = 1 / 16 - s q / 16 + s q ^ 2 / 64 := by ring
          _ = 5 / 64 - s q / 16 := by rw [hs2]; ring
      have hinner : ∀ q : Fin m, ∑ _r : Fin m, (1 / 4 - s q / 8) ^ 2 =
          (m : ℝ) * (5 / 64) - (m : ℝ) * (s q / 16) := fun q ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq]; ring
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
      change (m : ℝ) * ((m : ℝ) * (5 / 64)) - (m : ℝ) * (sumS / 16) = _
      ring
    have hsum_10 : ∑ _q : Fin m, ∑ r : Fin m, (1 / 4 - s r / 8) ^ 2 =
        (m : ℝ) ^ 2 * (5 / 64) - (m : ℝ) * sumS / 16 := by
      rw [Finset.sum_comm]; exact hsum_01
    have hsum_11 : ∑ _q : Fin m, ∑ _r ∈ Finset.univ.erase _q, ((3 / 4 : ℝ) ^ 2) =
        (m : ℝ) * ((m : ℝ) - 1) * (9 / 16) := by
      have hi : ∀ q : Fin m,
          ∑ _r ∈ Finset.univ.erase q, ((3 / 4 : ℝ) ^ 2) = ((m : ℝ) - 1) * (3 / 4) ^ 2 :=
        fun q ↦ by rw [Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast (by omega : 1 ≤ m)]
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have herase_sum : ∀ q : Fin m, ∑ r ∈ Finset.univ.erase q, s r = sumS - s q := fun q ↦ by
      have h := Finset.add_sum_erase Finset.univ s (Finset.mem_univ q)
      change s q + ∑ r ∈ Finset.univ.erase q, s r = sumS at h; linarith
    have hsum_00 : ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, (3 / 4 + (s q + s r) / 8) ^ 2 =
        (m : ℝ) * ((m : ℝ) - 1) * (38 / 64) + (3 / 8) * ((m : ℝ) - 1) * sumS +
          (sumS ^ 2 - (m : ℝ)) / 32 := by
      have hexp : ∀ q r : Fin m, (3 / 4 + (s q + s r) / 8) ^ 2 =
          38 / 64 + (3 / 16) * s q + (3 / 16) * s r + (s q * s r) / 32 := fun q r ↦ by
        have hsq : s q ^ 2 = 1 := hunit_sq (ε q)
        have hsr : s r ^ 2 = 1 := hunit_sq (ε r)
        calc (3 / 4 + (s q + s r) / 8) ^ 2
            = 9 / 16 + (3 / 16) * s q + (3 / 16) * s r +
                (s q ^ 2 + s r ^ 2 + 2 * (s q * s r)) / 64 := by ring
          _ = 38 / 64 + (3 / 16) * s q + (3 / 16) * s r + (s q * s r) / 32 := by
              rw [hsq, hsr]; ring
      have hinner : ∀ q : Fin m,
          ∑ r ∈ Finset.univ.erase q, (3 / 4 + (s q + s r) / 8) ^ 2 =
            ((m : ℝ) - 1) * (38 / 64) + (3 / 16) * ((m : ℝ) - 1) * s q +
              (3 / 16) * (sumS - s q) + s q * (sumS - s q) / 32 := fun q ↦ by
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          card_erase_univ_cast (by omega : 1 ≤ m)]
        rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, herase_sum q]; ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
      have hsub_sum : ∑ q : Fin m, (sumS - s q) = ((m : ℝ) - 1) * sumS := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        change (m : ℝ) * sumS - sumS = _; ring
      have hsq_sum : ∑ q : Fin m, s q * (sumS - s q) = sumS ^ 2 - (m : ℝ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          show ∀ q, s q * s q = (1 : ℝ) from fun q ↦ by rw [← sq, hunit_sq (ε q)],
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        change sumS * sumS - (m : ℝ) = _; ring
      rw [hsub_sum, hsq_sum]; change _ + _ * sumS + _ + _ = _; ring
    rw [htrue, empVerifierRisk_def, empDiffRisk_def, empSameRisk_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [her0, her1, Finset.sum_singleton, Finset.sum_singleton]
    simp_rw [hV01, hV10, hV00, hV11]
    rw [hsum_01, hsum_10, hsum_00, hsum_11]
    field_simp; ring
  have hePlus_ne_eMinus : ePlus ≠ eMinus := fun h ↦ by
    have hv := congrArg (fun x : ↥Ω ↦ (x : EuclideanSpace ℝ (Fin 1)).ofLp 0) h
    rw [hePlus_val, heMinus_val] at hv; norm_num at hv
  have hS_of_inj : Function.Injective S_of := fun ε₁ ε₂ h ↦ by
    ext q
    have hq := congrArg (fun S : Fin 2 → Fin m → ↥Ω ↦ S 0 q) h
    dsimp only [S_of] at hq
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc] at hq
    rcases Int.units_eq_one_or (ε₁ q) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε₂ q) with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (by decide)] at hq
      exact absurd hq hePlus_ne_eMinus
    · rw [h1, h2, ite_eq_right_iff.mpr fun hc ↦ absurd hc (by decide),
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc] at hq
      exact absurd hq.symm hePlus_ne_eMinus
    · rw [h1, h2]
  let A_neg : Finset (Fin m → ℤˣ) := Finset.univ.filter fun ε : Fin m → ℤˣ ↦
    ∑ q : Fin m, ((ε q : ℤ) : ℝ) ≤ -√(m : ℝ) / 2
  have hmem_event : ∀ ε ∈ A_neg,
      3 / (64 * √(m : ℝ)) ≤ verifierGenGap D (symVerifierLoss l) {V₀} (S_of ε) := by
    intro ε hε
    have hsum_le : ∑ q : Fin m, ((ε q : ℤ) : ℝ) ≤ -√(m : ℝ) / 2 := (Finset.mem_filter.mp hε).2
    have hsum_abs_le : |∑ q : Fin m, ((ε q : ℤ) : ℝ)| ≤ (m : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun q _ ↦ ?_).trans_eq (by simp))
      rcases Int.units_eq_one_or (ε q) with h | h <;> simp [h]
    let c : ℝ := -(∑ q : Fin m, ((ε q : ℤ) : ℝ))
    have hc_ge : √(m : ℝ) / 2 ≤ c := by dsimp [c]; linarith
    have hc_le : c ≤ (m : ℝ) := by dsimp [c]; linarith [(abs_le.mp hsum_abs_le).1]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
    have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hnum_ge : 3 * ((m : ℝ) - 1) * √(m : ℝ) ≤ 8 * ((m : ℝ) - 1) * c - c ^ 2 + (m : ℝ) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmul : 3 * ((m : ℝ) - 1) * √(m : ℝ) ≤ (8 * ((m : ℝ) - 1) - c) * c := by
        calc 3 * ((m : ℝ) - 1) * √(m : ℝ)
            = (6 * ((m : ℝ) - 1)) * (√(m : ℝ) / 2) := by ring
          _ ≤ (8 * ((m : ℝ) - 1) - c) * c :=
              mul_le_mul (by linarith) hc_ge (by positivity) (by linarith)
      linarith
    have heq := hemp_diff ε; dsimp only at heq
    have hsub_eq : trueVerifierRisk D (symVerifierLoss l) V₀ -
          empVerifierRisk (symVerifierLoss l) (S_of ε) V₀ =
        (8 * ((m : ℝ) - 1) * c - c ^ 2 + (m : ℝ)) / (64 * (m : ℝ) * ((m : ℝ) - 1)) := by
      rw [show trueVerifierRisk D (symVerifierLoss l) V₀ -
            empVerifierRisk (symVerifierLoss l) (S_of ε) V₀ =
          -(empVerifierRisk (symVerifierLoss l) (S_of ε) V₀ -
            trueVerifierRisk D (symVerifierLoss l) V₀) by ring, heq]
      dsimp [c]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have htrue_sub_emp : 3 / (64 * √(m : ℝ)) ≤
        trueVerifierRisk D (symVerifierLoss l) V₀ -
          empVerifierRisk (symVerifierLoss l) (S_of ε) V₀ := by
      rw [hsub_eq]
      have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc 3 / (64 * √(m : ℝ))
          = (3 * ((m : ℝ) - 1) * √(m : ℝ)) / (64 * (√(m : ℝ) * √(m : ℝ)) * ((m : ℝ) - 1)) := by
              field_simp [hsqrt_pos.ne', hm1_pos.ne']
        _ = (3 * ((m : ℝ) - 1) * √(m : ℝ)) / (64 * (m : ℝ) * ((m : ℝ) - 1)) := by rw [hsq]
        _ ≤ (8 * ((m : ℝ) - 1) * c - c ^ 2 + (m : ℝ)) / (64 * (m : ℝ) * ((m : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
    rw [verifierGenGap_def, Set.image_singleton, csSup_singleton]
    exact htrue_sub_emp.trans (le_abs_self _)
  have hD0_ePlus : D 0 {ePlus} = (1 / 2 : ℝ≥0∞) := by simp [D, hePlus_ne_eMinus]
  have hD0_eMinus : D 0 {eMinus} = (1 / 2 : ℝ≥0∞) := by simp [D, hePlus_ne_eMinus.symm]
  have hD1_z0 : D 1 {z₀} = 1 := by simp [D]
  have hsing_meas : ∀ ε : Fin m → ℤˣ,
      stratifiedSampleMeasure D m {S_of ε} = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := fun ε ↦ by
    have : ∀ i, IsProbabilityMeasure (D i) := hD_prob
    rw [stratifiedSampleMeasure_def, Measure.pi_singleton, Fin.prod_univ_two,
      Measure.pi_singleton, Measure.pi_singleton]
    have hp0 : ∏ q : Fin m, D 0 {S_of ε 0 q} = (1 / 2 : ℝ≥0∞) ^ m := by
      refine (Finset.prod_congr rfl fun q _ ↦ ?_).trans
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      by_cases hq : ε q = 1 <;> simp [S_of, hq, hD0_ePlus, hD0_eMinus]
    have hp1 : ∏ q : Fin m, D 1 {S_of ε 1 q} = 1 := by
      refine (Finset.prod_congr rfl fun q _ ↦ ?_).trans
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow])
      simp [S_of, hD1_z0]
    rw [hp0, hp1, mul_one, one_div, ← ENNReal.inv_pow]; push_cast; rfl
  have himg_sub : (↑(A_neg.image S_of) : Set (Fin 2 → Fin m → ↥Ω)) ⊆
      {S | 3 / (64 * √(m : ℝ)) ≤ verifierGenGap D (symVerifierLoss l) {V₀} S} := fun S hS ↦ by
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
    exact hmem_event ε hε
  have hdisj : (A_neg.image S_of : Set (Fin 2 → Fin m → ↥Ω)).PairwiseDisjoint
      (fun S ↦ ({S} : Set (Fin 2 → Fin m → ↥Ω))) := fun S _ S' _ hne ↦
    Set.disjoint_singleton.mpr hne
  have hunion : (↑(A_neg.image S_of) : Set (Fin 2 → Fin m → ↥Ω)) =
      ⋃ S ∈ A_neg.image S_of, {S} := by ext S; simp [eq_comm]
  have hm_set : (A_neg.card : ℝ≥0∞) * ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≤
      stratifiedSampleMeasure D m
        {S | 3 / (64 * √(m : ℝ)) ≤ verifierGenGap D (symVerifierLoss l) {V₀} S} := by
    refine le_trans ?_ (measure_mono himg_sub)
    rw [hunion, measure_biUnion_finset hdisj (fun S _ ↦ MeasurableSet.singleton S),
      Finset.sum_image (fun ε₁ _ ε₂ _ h ↦ hS_of_inj h)]
    simp_rw [hsing_meas, Finset.sum_const, nsmul_eq_mul, rfl.le]
  have : ∀ i, IsProbabilityMeasure (D i) := hD_prob
  have hreal_mono : ((A_neg.card : ℝ) / ((2 : ℝ) ^ m)) ≤
      (stratifiedSampleMeasure D m).real
        {S | 3 / (64 * √(m : ℝ)) ≤ verifierGenGap D (symVerifierLoss l) {V₀} S} := by
    have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hm_set
    have hlhs : ((A_neg.card : ℝ≥0∞) * ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal =
        (A_neg.card : ℝ) / ((2 : ℝ) ^ m) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
    exact hlhs ▸ htoReal
  have htail := card_rademacher_neg_tail_ge (by omega : 1 ≤ m)
  have hdiv_ge : (3 / 32 : ℝ) ≤ (A_neg.card : ℝ) / ((2 : ℝ) ^ m) :=
    (le_div_iff₀ (by positivity)).mpr htail
  exact ⟨hΩ_bdd, hV_rng, hV_lip, hl_bdd, hl_lip, hD_prob, hdiv_ge.trans hreal_mono⟩

/-- Refutation of any `O(k / n)` confidence term or `d = 1` generalization rate for
`verifierGenGap`: even for a singleton Lipschitz verifier class `{V₀}` (whose one-sided empirical
Rademacher complexity is identically `0`) on the unit closed ball in `d = 1` with `k = 2` and
quadratic loss `u ↦ u ^ 2`, for every `C > 0` there exists `m ≥ 3` (`n = 2 * m > 4`) such that
with probability at least `3 / 32`, `verifierGenGap > C * (k / n)`, refuting any `(1 - δ')`-bound
`≤ C * (k / n)` with `δ' < 3 / 32`. -/
theorem literal_eq43_confidence_and_dim1_refutation (C : ℝ) (hC : 0 < C) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ePlusVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let eMinusVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
    let ePlus : ↥Ω := ⟨ePlusVec, by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [ePlusVec]⟩
    let eMinus : ↥Ω := ⟨eMinusVec, by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [eMinusVec]⟩
    let z₀ : ↥Ω := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let D : Fin 2 → Measure ↥Ω := fun i ↦
      if i = 0 then (1 / 2 : ℝ≥0∞) • Measure.dirac eMinus + (1 / 2 : ℝ≥0∞) • Measure.dirac ePlus
      else Measure.dirac z₀
    let l : ℝ → ℝ := fun u ↦ u ^ 2
    let V₀ : ↥Ω → ↥Ω → ℝ := fun x y ↦
      3 / 4 + ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0 + (y : EuclideanSpace ℝ (Fin 1)).ofLp 0) / 8
    (∀ (r : ℕ) (b : Bool) (x : Fin r → ↥Ω × ↥Ω),
      empiricalRademacherComplexity {fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V₀ p.1 p.2)} x = 0) ∧
    ∃ m : ℕ, 3 ≤ m ∧
      let n : ℕ := 2 * m
      4 < n ∧
      (3 / 32 : ℝ) ≤ (stratifiedSampleMeasure D m).real
        {S | C * ((2 : ℝ) / (n : ℝ)) < verifierGenGap D (symVerifierLoss l) {V₀} S} ∧
      ∀ δ' : ℝ, 0 < δ' → δ' < 3 / 32 →
        ¬ (1 - δ' ≤ (stratifiedSampleMeasure D m).real
          {S | verifierGenGap D (symVerifierLoss l) {V₀} S ≤ C * ((2 : ℝ) / (n : ℝ))}) := by
  intro Ω ePlusVec eMinusVec ePlus eMinus z₀ D l V₀
  refine ⟨fun r b x ↦ ?_, ?_⟩
  · rw [empiricalRademacherComplexity_def]
    let _ := Classical.decEq (Fin r)
    simp only [Set.image_singleton, csSup_singleton]
    let rad : (Fin r → ℤˣ) → ℝ := fun ε ↦
      (Fintype.card (Fin r) : ℝ)⁻¹ *
        ∑ i : Fin r, ((ε i : ℤ) : ℝ) * symVerifierLoss l b (V₀ (x i).1 (x i).2)
    have hneg : ∀ ε, rad (-ε) = -rad ε := fun ε ↦ by
      simp [rad, mul_neg, Finset.sum_neg_distrib]
    have hexp_eq : (𝔼 ε : Fin r → ℤˣ, rad (-ε)) = 𝔼 ε : Fin r → ℤˣ, rad ε :=
      Fintype.expect_equiv (Equiv.neg (Fin r → ℤˣ)) _ _ fun _ ↦ rfl
    have h1 : (𝔼 ε : Fin r → ℤˣ, rad (-ε)) = -(𝔼 ε : Fin r → ℤˣ, rad ε) := by
      simp_rw [hneg, Fintype.expect_eq_sum_div_card, Finset.sum_neg_distrib, neg_div]
    change (𝔼 ε : Fin r → ℤˣ, rad ε) = 0
    linarith
  · let m : ℕ := max 3 (⌈(64 * C / 3) ^ 2⌉₊ + 1)
    have hm3 : 3 ≤ m := le_max_left _ _
    have hm2 : 2 ≤ m := by omega
    have hm_gt : (64 * C / 3) ^ 2 < (m : ℝ) := by
      have hceil : (64 * C / 3) ^ 2 ≤ (⌈(64 * C / 3) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hle_r : (⌈(64 * C / 3) ^ 2⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast le_max_right 3 _
      linarith
    have hsqrt_gt : 64 * C / 3 < √(m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 64 * C / 3)]
      exact Real.sqrt_lt_sqrt (by positivity) hm_gt
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hgap_lt : C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ)) < 3 / (64 * √(m : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show C * (2 / (2 * (m : ℝ))) = C / (m : ℝ) by ring,
        div_lt_div_iff₀ hm_pos (by positivity)]
      have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith
    obtain ⟨_, hV_rng, hV_lip, hl_bdd, hl_lip, hD_prob, hlow⟩ :=
      erratum2_verifierGenGap_lower_bound hm2
    have hsub : {S : Fin 2 → Fin m → ↥Ω |
          3 / (64 * √(m : ℝ)) ≤ verifierGenGap D (symVerifierLoss l) {V₀} S} ⊆
        {S : Fin 2 → Fin m → ↥Ω |
          C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ)) < verifierGenGap D (symVerifierLoss l) {V₀} S} :=
      fun S hS ↦ hgap_lt.trans_le (by simpa only [Set.mem_ofPred_eq] using hS)
    have htail_prob : (3 / 32 : ℝ) ≤ (stratifiedSampleMeasure D m).real
        {S | C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ)) <
          verifierGenGap D (symVerifierLoss l) {V₀} S} :=
      hlow.trans (measureReal_mono hsub)
    refine ⟨m, hm3, by omega, htail_prob, fun δ' _ hδ' hle ↦ ?_⟩
    have : ∀ i, IsProbabilityMeasure (D i) := hD_prob
    have hdisj : Disjoint
        {S : Fin 2 → Fin m → ↥Ω |
          verifierGenGap D (symVerifierLoss l) {V₀} S ≤ C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ))}
        {S : Fin 2 → Fin m → ↥Ω |
          C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ)) < verifierGenGap D (symVerifierLoss l) {V₀} S} :=
      Set.disjoint_left.mpr fun S h1 h2 ↦
        not_lt_of_ge (by simpa only [Set.mem_ofPred_eq] using h1)
          (by simpa only [Set.mem_ofPred_eq] using h2)
    have hmeas_V : ∀ V ∈ ({V₀} : Set (↥Ω → ↥Ω → ℝ)), ∀ b,
        Measurable fun p : ↥Ω × ↥Ω ↦ symVerifierLoss l b (V p.1 p.2) := by
      rintro V rfl b
      exact measurable_symVerifierLoss_of_lipschitz (by norm_num) (by norm_num) hl_lip hV_rng
        hV_lip b
    have hbdd_V : ∀ V ∈ ({V₀} : Set (↥Ω → ↥Ω → ℝ)), ∀ b x y,
        |symVerifierLoss l b (V x y)| ≤ 1 := by
      rintro V rfl b x y; exact abs_symVerifierLoss_le hl_bdd b (hV_rng x y)
    have hmeas_gap : Measurable (verifierGenGap D (symVerifierLoss l) {V₀} :
        (Fin 2 → Fin m → ↥Ω) → ℝ) :=
      measurable_verifierGenGap (by decide) hm2 D (symVerifierLoss l) Subset.rfl
        (Set.countable_singleton V₀) hmeas_V hbdd_V
        fun V hV ↦ ⟨fun _ ↦ V, fun _ ↦ hV, fun _ _ _ ↦ tendsto_const_nhds⟩
    have hmB : MeasurableSet
        {S | C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ)) <
          verifierGenGap D (symVerifierLoss l) {V₀} S} :=
      measurableSet_lt measurable_const hmeas_gap
    have hsum1 : (stratifiedSampleMeasure D m).real
          {S | verifierGenGap D (symVerifierLoss l) {V₀} S ≤ C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ))} +
        (stratifiedSampleMeasure D m).real
          {S | C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ)) <
            verifierGenGap D (symVerifierLoss l) {V₀} S} = 1 := by
      rw [← measureReal_union hdisj hmB,
        show {S : Fin 2 → Fin m → ↥Ω |
              verifierGenGap D (symVerifierLoss l) {V₀} S ≤
                C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ))} ∪
            {S : Fin 2 → Fin m → ↥Ω |
              C * ((2 : ℝ) / ((2 * m : ℕ) : ℝ)) <
                verifierGenGap D (symVerifierLoss l) {V₀} S} = Set.univ from
          Set.eq_univ_iff_forall.mpr fun S ↦ by
            simp only [Set.mem_union, Set.mem_ofPred_eq]
            exact le_or_gt _ _,
        probReal_univ]
    linarith

end Erratum2Counterexample

/-! ### 4. Remark 2.4 Inequalities and Joint Non-Vacuity Witness -/

section RemarkAndWitness

/-- Arithmetic inequalities for sample-size denominator positivity (`n > k ^ 2`) and
inverse-power target-accuracy rate comparisons. -/
theorem remark_2_4_denominator_pos {k n d : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 < n) (hd : 1 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) (hn_θ : k * ⌈θ ^ (-(d : ℝ))⌉₊ ≤ n) :
    0 < (n : ℝ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) ∧
      (k : ℝ) / √((n : ℝ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ)) < 1 ∧
      ((n : ℝ) / (k : ℝ)) ^ (-(1 : ℝ) / (d : ℝ)) ≤ θ := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_sq : (k : ℝ) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k ^ 2 + 1 ≤ n)
  have hden_gt : (k : ℝ) ^ 2 < (n : ℝ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) ^ 2 := by linarith
    have h2 : (n : ℝ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) * ((n : ℝ) - (k : ℝ) ^ 2) := by ring
    nlinarith
  have hden_pos : 0 < (n : ℝ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) :=
    lt_of_le_of_lt (sq_nonneg _) hden_gt
  have hk_lt_sqrt : (k : ℝ) < √((n : ℝ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ)) := by
    conv_lhs => rw [← Real.sqrt_sq hk_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hden_gt
  have hdiv_lt : (k : ℝ) / √((n : ℝ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ)) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr hden_pos)).mpr hk_lt_sqrt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hceil : θ ^ (-(d : ℝ)) ≤ (n : ℝ) / (k : ℝ) := by
    have h1 : (k : ℝ) * (⌈θ ^ (-(d : ℝ))⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_θ
    have h2 : θ ^ (-(d : ℝ)) ≤ (⌈θ ^ (-(d : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    rw [le_div_iff₀ hk_pos]
    nlinarith
  have hpow : (θ ^ (-(d : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) ≤
      ((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hθ.le _) hceil (by positivity)
  have hlhs : (θ ^ (-(d : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) = θ⁻¹ := by
    rw [← Real.rpow_mul hθ.le, neg_mul, mul_div_cancel₀ _ hd_pos.ne', Real.rpow_neg_one]
  rw [hlhs] at hpow
  have hinv : (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ ≤ θ := by
    calc (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))⁻¹
        ≤ (θ⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hθ) hpow
      _ = θ := inv_inv θ
  have hrpow : ((n : ℝ) / (k : ℝ)) ^ (-(1 : ℝ) / (d : ℝ)) =
      (((n : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (div_nonneg hn_pos.le hk_pos.le)]
  exact ⟨hden_pos, hdiv_lt, hrpow ▸ hinv⟩

/-- Explicit three-dimensional Euclidean non-vacuity witness jointly satisfying all hypotheses of
`verifierGenGap_pac_bound_dim_ge_three` with a non-degenerate mixture distribution and a
two-element non-constant Lipschitz verifier class. -/
theorem exists_verifier_pac_dim_three_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    let e0Vec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 else 0)
    let e0 : ↥Ω := ⟨e0Vec, by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [e0Vec]⟩
    let z₀ : ↥Ω := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let D : Fin 2 → Measure ↥Ω := fun i ↦
      if i = 0 then (1 / 2 : ℝ≥0∞) • Measure.dirac z₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e0
      else Measure.dirac z₀
    let l : ℝ → ℝ := fun u ↦ u ^ 2
    let V₁ : ↥Ω → ↥Ω → ℝ := fun x y ↦
      1 / 2 + ((x : EuclideanSpace ℝ (Fin 3)).ofLp 0 + (y : EuclideanSpace ℝ (Fin 3)).ofLp 0) / 4
    let V₂ : ↥Ω → ↥Ω → ℝ := fun x y ↦
      1 / 2 + ((x : EuclideanSpace ℝ (Fin 3)).ofLp 1 - (y : EuclideanSpace ℝ (Fin 3)).ofLp 1) / 4
    let 𝒱 : Set (↥Ω → ↥Ω → ℝ) := {V₁, V₂}
    (∀ x ∈ Ω, ‖x‖ ≤ 1) ∧
      (∀ i : Fin 2, IsProbabilityMeasure (D i)) ∧
      𝒱.Nonempty ∧
      (∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1) ∧
      (∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω, |V x₁ y₁ - V x₂ y₂| ≤ 1 * (dist x₁ x₂ + dist y₁ y₂)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ 1) ∧
      (∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ 2 * |u₁ - u₂|) ∧
      (1 / 2 : ℝ) ≤ (stratifiedSampleMeasure D 2).real
        {S | verifierGenGap D (symVerifierLoss l) 𝒱 S ≤
          2 * 1 / (2 : ℝ) +
          8 * lipschitzRadConst 3 1 1 (2 * 1) * (2 : ℝ) ^ (-(1 : ℝ) / (3 : ℝ)) +
          4 * 1 * √(2 * Real.log (1 / (1 / 2 : ℝ)) / ((2 : ℝ) * (2 : ℝ)))} := by
  intro Ω e0Vec e0 z₀ D l V₁ V₂ 𝒱
  have hΩ : ∀ x ∈ Ω, ‖x‖ ≤ 1 := fun x hx ↦ by
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hD : ∀ i : Fin 2, IsProbabilityMeasure (D i) := fun i ↦ by
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show D 0 =
        (1 / 2 : ℝ≥0∞) • Measure.dirac z₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e0 from
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact isProbabilityMeasure_half_dirac z₀ e0
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, show D 1 = Measure.dirac z₀ from
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      infer_instance
  have h𝒱 : 𝒱.Nonempty := ⟨V₁, Or.inl rfl⟩
  have hV_rng : ∀ V ∈ 𝒱, ∀ x y : ↥Ω, V x y ∈ Icc (0 : ℝ) 1 := by
    rintro V (rfl | rfl) x y
    · have hx := abs_le.mp ((euclidean_coord_abs_le x.1 0).trans (hΩ x.1 x.2))
      have hy := abs_le.mp ((euclidean_coord_abs_le y.1 0).trans (hΩ y.1 y.2))
      dsimp [V₁]; exact ⟨by linarith, by linarith⟩
    · have hx := abs_le.mp ((euclidean_coord_abs_le x.1 1).trans (hΩ x.1 x.2))
      have hy := abs_le.mp ((euclidean_coord_abs_le y.1 1).trans (hΩ y.1 y.2))
      dsimp [V₂]; exact ⟨by linarith, by linarith⟩
  have hV_lip : ∀ V ∈ 𝒱, ∀ x₁ x₂ y₁ y₂ : ↥Ω,
      |V x₁ y₁ - V x₂ y₂| ≤ 1 * (dist x₁ x₂ + dist y₁ y₂) := by
    rintro V (rfl | rfl) x₁ x₂ y₁ y₂
    · have hd : V₁ x₁ y₁ - V₁ x₂ y₂ =
          ((x₁.1.ofLp 0 - x₂.1.ofLp 0) + (y₁.1.ofLp 0 - y₂.1.ofLp 0)) / 4 := by
        dsimp [V₁]; ring
      have h1 : |x₁.1.ofLp 0 - x₂.1.ofLp 0| ≤ dist x₁ x₂ := by
        rw [← PiLp.sub_apply]
        exact (euclidean_coord_abs_le (x₁.1 - x₂.1) 0).trans_eq
          ((dist_eq_norm x₁.1 x₂.1).symm.trans (Subtype.dist_eq x₁ x₂).symm)
      have h2 : |y₁.1.ofLp 0 - y₂.1.ofLp 0| ≤ dist y₁ y₂ := by
        rw [← PiLp.sub_apply]
        exact (euclidean_coord_abs_le (y₁.1 - y₂.1) 0).trans_eq
          ((dist_eq_norm y₁.1 y₂.1).symm.trans (Subtype.dist_eq y₁ y₂).symm)
      rw [hd, abs_div, show |(4 : ℝ)| = 4 by norm_num, one_mul]
      have hnn : 0 ≤ dist x₁ x₂ + dist y₁ y₂ := add_nonneg dist_nonneg dist_nonneg
      linarith [abs_add_le (x₁.1.ofLp 0 - x₂.1.ofLp 0) (y₁.1.ofLp 0 - y₂.1.ofLp 0)]
    · have hd : V₂ x₁ y₁ - V₂ x₂ y₂ =
          ((x₁.1.ofLp 1 - x₂.1.ofLp 1) - (y₁.1.ofLp 1 - y₂.1.ofLp 1)) / 4 := by
        dsimp [V₂]; ring
      have h1 : |x₁.1.ofLp 1 - x₂.1.ofLp 1| ≤ dist x₁ x₂ := by
        rw [← PiLp.sub_apply]
        exact (euclidean_coord_abs_le (x₁.1 - x₂.1) 1).trans_eq
          ((dist_eq_norm x₁.1 x₂.1).symm.trans (Subtype.dist_eq x₁ x₂).symm)
      have h2 : |y₁.1.ofLp 1 - y₂.1.ofLp 1| ≤ dist y₁ y₂ := by
        rw [← PiLp.sub_apply]
        exact (euclidean_coord_abs_le (y₁.1 - y₂.1) 1).trans_eq
          ((dist_eq_norm y₁.1 y₂.1).symm.trans (Subtype.dist_eq y₁ y₂).symm)
      rw [hd, abs_div, show |(4 : ℝ)| = 4 by norm_num, one_mul]
      have hnn : 0 ≤ dist x₁ x₂ + dist y₁ y₂ := add_nonneg dist_nonneg dist_nonneg
      linarith [abs_sub (x₁.1.ofLp 1 - x₂.1.ofLp 1) (y₁.1.ofLp 1 - y₂.1.ofLp 1)]
  have hl_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ 1 := fun u hu ↦ by
    dsimp [l]; rw [abs_of_nonneg (sq_nonneg u)]; nlinarith [hu.1, hu.2]
  have hl_lip : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ 2 * |u₁ - u₂| :=
    fun u₁ hu₁ u₂ hu₂ ↦ by
      dsimp [l]; rw [show u₁ ^ 2 - u₂ ^ 2 = (u₁ + u₂) * (u₁ - u₂) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith [hu₁.1, hu₂.1])]; linarith [hu₁.2, hu₂.2]
  have : ∀ i : Fin 2, IsProbabilityMeasure (D i) := hD
  have hpac := verifierGenGap_pac_bound_dim_ge_three (d := 3) (k := 2) (m := 2) le_rfl le_rfl
    le_rfl hΩ zero_le_one D zero_lt_one hl_bdd (by norm_num) hl_lip h𝒱 hV_rng zero_le_one
    hV_lip (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpac
  exact ⟨hΩ, hD, h𝒱, hV_rng, hV_lip, hl_bdd, hl_lip, by
    simpa only [Nat.cast_ofNat] using hpac⟩

end RemarkAndWitness

end Papers.arxiv_2405_11195
