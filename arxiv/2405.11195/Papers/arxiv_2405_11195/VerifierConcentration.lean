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

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2405_11195.VerifierRisk

import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Worst-Case Verifier Generalization Gap, Triangle Decomposition, and McDiarmid Concentration

Worst-case generalization gap $\phi(\mathcal{S})$ (Eq. 33), class-pair triangle decomposition
(Eqs. 35–36, 38), countable pointwise-dense measurability reduction, single-coordinate
bounded-difference stability, and McDiarmid sub-Gaussian and high-probability concentration
inequalities on `Fin k → Fin m → 𝒳` from Appendix A.2 of `arXiv:2405.11195v1`.

## Main declarations

- `Papers.arxiv_2405_11195.verifierGenGap`,
  `Papers.arxiv_2405_11195.verifierGenGap_le_sum_pair_sup`,
  `Papers.arxiv_2405_11195.verifierGenGap_eq_of_pointwiseDense`,
  `Papers.arxiv_2405_11195.measurable_verifierGenGap`: worst-case generalization gap
  $\phi(\mathcal{S})$, triangle decomposition, and countable reduction.
- `Papers.arxiv_2405_11195.abs_empDiffRisk_sub_le_of_coord`,
  `Papers.arxiv_2405_11195.abs_empSameRisk_sub_le_of_coord`,
  `Papers.arxiv_2405_11195.abs_empVerifierRisk_sub_le_of_coord`,
  `Papers.arxiv_2405_11195.abs_verifierGenGap_sub_le_of_coord`,
  `Papers.arxiv_2405_11195.hasSubgaussianMGF_verifierGenGap`,
  `Papers.arxiv_2405_11195.measureReal_verifierGenGap_sub_integral_ge_le`,
  `Papers.arxiv_2405_11195.measureReal_verifierGenGap_le_integral_add_ge`: McDiarmid
  bounded-difference stability and exponential concentration on the $k \cdot m$ coordinates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11195v1`), Appendix
`\label{APP_PAC}` (lines 1023–1065), Equations (33) and (35)–(38).

## Formalization Notes

See `README.md#formalization-notes`: generalization gap uses the repaired unbiased
$U$-statistic `empSameRisk` (denominator $m(m-1)$) in place of literal Eq. (32) ($(n/k)^2 - n$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_11195

/-! ### 1. Worst-Case Generalization Gap and Triangle Decomposition -/

section VerifierGenGapAndDecomposition

/-- Worst-case verifier generalization gap $\phi(\mathcal{S}) =
\sup_{V \in \mathcal{V}} |R(V) - \hat{R}_{\mathcal{S}}(V)|$ from Eq. (33). -/
def verifierGenGap {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ))
    (S : Fin k → Fin m → 𝒳) : ℝ :=
  sSup ((fun V ↦ |trueVerifierRisk D ell V - empVerifierRisk ell S V|) '' 𝒱)

/-- Definitional expansion of `verifierGenGap`. -/
theorem verifierGenGap_def {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ))
    (S : Fin k → Fin m → 𝒳) :
    verifierGenGap D ell 𝒱 S =
      sSup ((fun V ↦ |trueVerifierRisk D ell V - empVerifierRisk ell S V|) '' 𝒱) := by rfl

/-- Nonnegativity of `verifierGenGap`. -/
theorem verifierGenGap_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ))
    (S : Fin k → Fin m → 𝒳) : 0 ≤ verifierGenGap D ell 𝒱 S := by
  rw [verifierGenGap_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Upper boundedness of the image defining `verifierGenGap` under uniform measurability and
boundedness by `B`. -/
theorem bddAbove_verifierGenGap {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) (S : Fin k → Fin m → 𝒳)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B) :
    BddAbove ((fun V ↦ |trueVerifierRisk D ell V - empVerifierRisk ell S V|) '' 𝒱) := by
  refine ⟨4 * B, ?_⟩; rintro _ ⟨V, hV, rfl⟩
  exact (abs_sub _ _).trans ((add_le_add (abs_trueVerifierRisk_le hk D (hmeas V hV) (hbdd V hV))
    (abs_empVerifierRisk_le hk hm ell S V (hbdd V hV))).trans_eq (by ring))

/-- Pointwise generalization error bound for any `V ∈ 𝒱` in terms of `verifierGenGap`. -/
theorem abs_trueVerifierRisk_sub_empVerifierRisk_le_verifierGenGap {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (S : Fin k → Fin m → 𝒳)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B) {V : 𝒳 → 𝒳 → ℝ} (hV : V ∈ 𝒱) :
    |trueVerifierRisk D ell V - empVerifierRisk ell S V| ≤ verifierGenGap D ell 𝒱 S := by
  rw [verifierGenGap_def]
  exact le_csSup (bddAbove_verifierGenGap hk hm D ell 𝒱 S hmeas hbdd) ⟨V, hV, rfl⟩

/-- Uniform `4 * B` upper bound on `verifierGenGap`. -/
theorem verifierGenGap_le_of_bdd {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (h𝒱 : 𝒱.Nonempty) (S : Fin k → Fin m → 𝒳)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B) :
    verifierGenGap D ell 𝒱 S ≤ 4 * B := by
  rw [verifierGenGap_def]
  refine csSup_le (h𝒱.image _) ?_; rintro _ ⟨V, hV, rfl⟩
  exact (abs_sub _ _).trans ((add_le_add (abs_trueVerifierRisk_le hk D (hmeas V hV) (hbdd V hV))
    (abs_empVerifierRisk_le hk hm ell S V (hbdd V hV))).trans_eq (by ring))

private lemma bddAbove_pair_diff_sup {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hm : 1 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) (S : Fin k → Fin m → 𝒳)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B) (i j : Fin k) :
    BddAbove ((fun V ↦ |∫ p, ell false (V p.1 p.2) ∂((D i).prod (D j)) -
      ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell false (V (S i q) (S j r))|) '' 𝒱) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨2 * B, ?_⟩; rintro _ ⟨V, hV, rfl⟩
  have h1 := abs_integral_prod_le (D i) (D j) (hmeas V hV false) (hbdd V hV false)
  have h2 : |((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell false (V (S i q) (S j r))| ≤ B := by
    rw [show ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell false (V (S i q) (S j r)) =
        (m : ℝ)⁻¹ * ∑ q : Fin m, (m : ℝ)⁻¹ * ∑ r : Fin m, ell false (V (S i q) (S j r)) by
      simp_rw [← Finset.mul_sum]; ring]
    exact abs_avg_le_const Finset.univ hm0 (by simp) _ fun q _ ↦
      abs_avg_le_const Finset.univ hm0 (by simp) _ fun r _ ↦ hbdd V hV false (S i q) (S j r)
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma bddAbove_pair_same_sup {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) (𝒱 : Set (𝒳 → 𝒳 → ℝ)) (S : Fin k → Fin m → 𝒳)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B) (i : Fin k) :
    BddAbove ((fun V ↦ |∫ p, ell true (V p.1 p.2) ∂((D i).prod (D i)) -
      ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q,
        ell true (V (S i q) (S i r))|) '' 𝒱) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  refine ⟨2 * B, ?_⟩; rintro _ ⟨V, hV, rfl⟩
  have h1 := abs_integral_prod_le (D i) (D i) (hmeas V hV true) (hbdd V hV true)
  have h2 : |((m : ℝ) * ((m : ℝ) - 1))⁻¹ *
      ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r))| ≤ B := by
    rw [show ((m : ℝ) * ((m : ℝ) - 1))⁻¹ *
          ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r)) =
        (m : ℝ)⁻¹ * ∑ q : Fin m, ((m : ℝ) - 1)⁻¹ *
          ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r)) by
      simp_rw [← Finset.mul_sum]; have hm_ne := hm0.ne'; have hm1_ne := hm1.ne'; field_simp]
    exact abs_avg_le_const Finset.univ hm0 (by simp) _ fun q _ ↦
      abs_avg_le_const (Finset.univ.erase q) hm1 (card_erase_univ_cast (by omega : 1 ≤ m) q) _
        fun r _ ↦ hbdd V hV true (S i q) (S i r)
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Eqs. (35)–(36) & Eq. (38) triangle decomposition of `verifierGenGap` into class-pair suprema.
-/
theorem verifierGenGap_le_sum_pair_sup {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (h𝒱 : 𝒱.Nonempty) (S : Fin k → Fin m → 𝒳)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B) :
    verifierGenGap D ell 𝒱 S ≤
      ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        sSup ((fun V ↦ |∫ p, ell false (V p.1 p.2) ∂((D i).prod (D j)) -
          ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m,
            ell false (V (S i q) (S j r))|) '' 𝒱) +
      (k : ℝ)⁻¹ * ∑ i : Fin k,
        sSup ((fun V ↦ |∫ p, ell true (V p.1 p.2) ∂((D i).prod (D i)) -
          ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q,
            ell true (V (S i q) (S i r))|) '' 𝒱) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have hkk1_nn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hk0 hk1).le
  have hk_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk0.le
  rw [verifierGenGap_def]; refine csSup_le (h𝒱.image _) ?_; rintro _ ⟨V, hV, rfl⟩
  have hdiff_le : |trueDiffRisk D ell V - empDiffRisk ell S V| ≤
      ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        sSup ((fun V ↦ |∫ p, ell false (V p.1 p.2) ∂((D i).prod (D j)) -
          ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m,
            ell false (V (S i q) (S j r))|) '' 𝒱) := by
    rw [trueDiffRisk_def, empDiffRisk_def, ← mul_sub, abs_mul, abs_of_nonneg hkk1_nn]
    refine mul_le_mul_of_nonneg_left ?_ hkk1_nn
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ le_csSup
      (bddAbove_pair_diff_sup (by omega : 1 ≤ m) D ell 𝒱 S hmeas hbdd i j) ⟨V, hV, rfl⟩)
  have hsame_le : |trueSameRisk D ell V - empSameRisk ell S V| ≤
      (k : ℝ)⁻¹ * ∑ i : Fin k,
        sSup ((fun V ↦ |∫ p, ell true (V p.1 p.2) ∂((D i).prod (D i)) -
          ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q,
            ell true (V (S i q) (S i r))|) '' 𝒱) := by
    rw [trueSameRisk_def, empSameRisk_def, ← mul_sub, abs_mul, abs_of_nonneg hk_nn]
    refine mul_le_mul_of_nonneg_left ?_ hk_nn
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      le_csSup (bddAbove_pair_same_sup hm D ell 𝒱 S hmeas hbdd i) ⟨V, hV, rfl⟩)
  dsimp only
  rw [trueVerifierRisk_def, empVerifierRisk_def,
    show (trueDiffRisk D ell V + trueSameRisk D ell V) -
        (empDiffRisk ell S V + empSameRisk ell S V) =
      (trueDiffRisk D ell V - empDiffRisk ell S V) +
        (trueSameRisk D ell V - empSameRisk ell S V) by ring]
  exact (abs_add_le _ _).trans (add_le_add hdiff_le hsame_le)

/-- Countable pointwise-dense reduction invariance for `verifierGenGap`. -/
theorem verifierGenGap_eq_of_pointwiseDense {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 𝒱₀ : Set (𝒳 → 𝒳 → ℝ)} (hsub : 𝒱₀ ⊆ 𝒱)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    (hdense : ∀ V ∈ 𝒱, ∃ u : ℕ → 𝒳 → 𝒳 → ℝ, (∀ r, u r ∈ 𝒱₀) ∧
      ∀ b x y, Tendsto (fun r ↦ ell b (u r x y)) atTop (𝓝 (ell b (V x y))))
    (S : Fin k → Fin m → 𝒳) :
    verifierGenGap D ell 𝒱 S = verifierGenGap D ell 𝒱₀ S := by
  rcases 𝒱.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
  · simp [subset_empty_iff.mp hsub]
  obtain ⟨u₀, hu₀, _⟩ := hdense V₀ hV₀
  have hbdd𝒱 := bddAbove_verifierGenGap hk hm D ell 𝒱 S hmeas hbdd
  have hbdd₀ := hbdd𝒱.mono (image_mono hsub)
  rw [verifierGenGap_def, verifierGenGap_def]
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨V₀, hV₀⟩) ?_)
    (csSup_le_csSup hbdd𝒱 (Set.Nonempty.image _ ⟨u₀ 0, hu₀ 0⟩) (image_mono hsub))
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨u, hu_mem, hlim⟩ := hdense V hV
  have htend_int : ∀ (b : Bool) (i j : Fin k),
      Tendsto (fun r ↦ ∫ p : 𝒳 × 𝒳, ell b (u r p.1 p.2) ∂((D i).prod (D j)))
        atTop (𝓝 (∫ p : 𝒳 × 𝒳, ell b (V p.1 p.2) ∂((D i).prod (D j)))) := fun b i j ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun r ↦ (hmeas (u r) (hsub (hu_mem r)) b).aestronglyMeasurable) (integrable_const B)
      (fun r ↦ ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le
        (hbdd (u r) (hsub (hu_mem r)) b p.1 p.2))
      (ae_of_all _ fun p ↦ hlim b p.1 p.2)
  have ht_td : Tendsto (fun r ↦ trueDiffRisk D ell (u r)) atTop (𝓝 (trueDiffRisk D ell V)) := by
    simp_rw [trueDiffRisk_def]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ htend_int false i j)
  have ht_ts : Tendsto (fun r ↦ trueSameRisk D ell (u r)) atTop (𝓝 (trueSameRisk D ell V)) := by
    simp_rw [trueSameRisk_def]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ htend_int true i i)
  have ht_ed : Tendsto (fun r ↦ empDiffRisk ell S (u r)) atTop (𝓝 (empDiffRisk ell S V)) := by
    simp_rw [empDiffRisk_def]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetSum Finset.univ fun q _ ↦ tendsto_finsetSum Finset.univ fun s _ ↦
          hlim false (S i q) (S j s)))
  have ht_es : Tendsto (fun r ↦ empSameRisk ell S (u r)) atTop (𝓝 (empSameRisk ell S V)) := by
    simp_rw [empSameRisk_def]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun q _ ↦ tendsto_finsetSum (Finset.univ.erase q) fun s _ ↦
        hlim true (S i q) (S i s)))
  have hlim_gap : Tendsto (fun r ↦ |trueVerifierRisk D ell (u r) - empVerifierRisk ell S (u r)|)
      atTop (𝓝 |trueVerifierRisk D ell V - empVerifierRisk ell S V|) := by
    simp_rw [trueVerifierRisk_def, empVerifierRisk_def]
    exact ((ht_td.add ht_ts).sub (ht_ed.add ht_es)).abs
  exact le_of_tendsto hlim_gap
    (Eventually.of_forall fun r ↦ le_csSup hbdd₀ ⟨u r, hu_mem r, rfl⟩)

/-- Product Borel measurability of `verifierGenGap` whenever `𝒱` admits a countable
pointwise-dense witness `𝒱₀`. -/
theorem measurable_verifierGenGap {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 𝒱₀ : Set (𝒳 → 𝒳 → ℝ)} (hsub : 𝒱₀ ⊆ 𝒱) (hcount : 𝒱₀.Countable)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    (hdense : ∀ V ∈ 𝒱, ∃ u : ℕ → 𝒳 → 𝒳 → ℝ, (∀ r, u r ∈ 𝒱₀) ∧
      ∀ b x y, Tendsto (fun r ↦ ell b (u r x y)) atTop (𝓝 (ell b (V x y)))) :
    Measurable (verifierGenGap D ell 𝒱 : (Fin k → Fin m → 𝒳) → ℝ) := by
  have heq : (verifierGenGap D ell 𝒱 : (Fin k → Fin m → 𝒳) → ℝ) = verifierGenGap D ell 𝒱₀ :=
    funext fun S ↦ verifierGenGap_eq_of_pointwiseDense hk hm D ell hsub hmeas hbdd hdense S
  rw [heq, show (verifierGenGap D ell 𝒱₀ : (Fin k → Fin m → 𝒳) → ℝ) =
      fun S ↦ sSup ((fun V ↦ |trueVerifierRisk D ell V - empVerifierRisk ell S V|) '' 𝒱₀) from
    funext fun S ↦ verifierGenGap_def D ell 𝒱₀ S]
  refine Measurable.sSup hcount fun V hV ↦ ?_
  have hpair : ∀ (b : Bool) (i j : Fin k) (q r : Fin m),
      Measurable (fun S : Fin k → Fin m → 𝒳 ↦ ell b (V (S i q) (S j r))) := fun b i j q r ↦ by
    have hm_pair : Measurable (fun S : Fin k → Fin m → 𝒳 ↦ (S i q, S j r)) :=
      ((measurable_pi_apply q).comp (measurable_pi_apply i)).prodMk
        ((measurable_pi_apply r).comp (measurable_pi_apply j))
    exact (hmeas V (hsub hV) b).comp hm_pair
  have hempDiff : Measurable (fun S : Fin k → Fin m → 𝒳 ↦ empDiffRisk ell S V) := by
    simp_rw [empDiffRisk_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦ measurable_const.mul
        (Finset.measurable_sum Finset.univ fun q _ ↦
          Finset.measurable_sum Finset.univ fun r _ ↦ hpair false i j q r))
  have hempSame : Measurable (fun S : Fin k → Fin m → 𝒳 ↦ empSameRisk ell S V) := by
    simp_rw [empSameRisk_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      (Finset.measurable_sum Finset.univ fun q _ ↦
        Finset.measurable_sum (Finset.univ.erase q) fun r _ ↦ hpair true i i q r))
  simp_rw [empVerifierRisk_def]
  exact continuous_abs.measurable.comp (measurable_const.sub (hempDiff.add hempSame))

end VerifierGenGapAndDecomposition

/-! ### 2. Bounded Differences and McDiarmid Concentration on `k * m` Coordinates -/

section McDiarmidConcentration

/-- Single-coordinate stability of `empDiffRisk` with bounded-difference constant
`4 * B / ((k : ℝ) * (m : ℝ))`. -/
theorem abs_empDiffRisk_sub_le_of_coord {𝒳 : Type*} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) {B : ℝ} (hbdd : ∀ b x y, |ell b (V x y)| ≤ B)
    {S S' : Fin k → Fin m → 𝒳} {i₀ : Fin k} {q₀ : Fin m}
    (hSS' : ∀ i q, (i, q) ≠ (i₀, q₀) → S i q = S' i q) :
    |empDiffRisk ell S V - empDiffRisk ell S' V| ≤ 4 * B / ((k : ℝ) * (m : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbdd false (S i₀ q₀) (S' i₀ q₀))
  let d : Fin k → Fin k → Fin m → Fin m → ℝ := fun i j q r ↦
    ell false (V (S i q) (S j r)) - ell false (V (S' i q) (S' j r))
  have hd_le : ∀ i j q r, |d i j q r| ≤
      (if i = i₀ ∧ q = q₀ then 2 * B else 0) + (if j = i₀ ∧ r = q₀ then 2 * B else 0) := by
    intro i j q r
    by_cases hiq : i = i₀ ∧ q = q₀
    · have h2B : |d i j q r| ≤ 2 * B := (abs_sub _ _).trans
        (by linarith [hbdd false (S i q) (S j r), hbdd false (S' i q) (S' j r)])
      rw [ite_eq_left hiq]; split_ifs <;> linarith
    · by_cases hjr : j = i₀ ∧ r = q₀
      · have h2B : |d i j q r| ≤ 2 * B := (abs_sub _ _).trans
          (by linarith [hbdd false (S i q) (S j r), hbdd false (S' i q) (S' j r)])
        rw [ite_eq_left hjr, ite_eq_right hiq]; linarith
      · have hd0 : d i j q r = 0 := by
          simp [d, hSS' i q (fun h ↦ hiq (Prod.ext_iff.mp h)),
            hSS' j r (fun h ↦ hjr (Prod.ext_iff.mp h))]
        rw [hd0, abs_zero, ite_eq_right hiq, ite_eq_right hjr]; norm_num
  have hs1 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ q : Fin m, ∑ r : Fin m,
      if i = i₀ ∧ q = q₀ then 2 * B else 0) = ((k : ℝ) - 1) * ((m : ℝ) * (2 * B)) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp_rw [true_and]
    rw [Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast (by omega : 1 ≤ k)]
    congr 1
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_univ q₀) h)]
    simp
  have hs2 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ q : Fin m, ∑ r : Fin m,
      if j = i₀ ∧ r = q₀ then 2 * B else 0) = ((k : ℝ) - 1) * ((m : ℝ) * (2 * B)) := by
    have hi : ∀ i : Fin k, (∑ j ∈ Finset.univ.erase i, ∑ q : Fin m, ∑ r : Fin m,
        if j = i₀ ∧ r = q₀ then 2 * B else 0) = if i = i₀ then 0 else (m : ℝ) * (2 * B) := by
      intro i; by_cases hii : i = i₀
      · subst hii; rw [ite_eq_left rfl]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      · rw [ite_eq_right hii, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ _⟩) h)]
        simp [Finset.sum_ite_eq']
    calc (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ q : Fin m, ∑ r : Fin m,
          if j = i₀ ∧ r = q₀ then 2 * B else 0)
        = ∑ i : Fin k, if i = i₀ then 0 else (m : ℝ) * (2 * B) :=
            Finset.sum_congr rfl fun i _ ↦ hi i
      _ = (if i₀ = i₀ then 0 else (m : ℝ) * (2 * B)) +
            ∑ i ∈ Finset.univ.erase i₀, if i = i₀ then 0 else (m : ℝ) * (2 * B) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      _ = ∑ _i ∈ Finset.univ.erase i₀, ((m : ℝ) * (2 * B)) := by
            rw [ite_eq_left rfl, zero_add]
            exact Finset.sum_congr rfl fun i hi' ↦ ite_eq_right (Finset.mem_erase.mp hi').1
      _ = ((k : ℝ) - 1) * ((m : ℝ) * (2 * B)) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast (by omega : 1 ≤ k)]
  have hfac : ∀ U : Fin k → Fin m → 𝒳,
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ((m : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin m, ∑ r : Fin m, ell false (V (U i q) (U j r))) =
      ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        ∑ q : Fin m, ∑ r : Fin m, ell false (V (U i q) (U j r)) := fun U ↦ by
    simp_rw [← Finset.mul_sum]
  have hsum_eq : empDiffRisk ell S V - empDiffRisk ell S' V =
      ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ((m : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ q : Fin m, ∑ r : Fin m, d i j q r := by
    rw [empDiffRisk_def, empDiffRisk_def, hfac S, hfac S', ← mul_sub, ← mul_sub, mul_assoc]
    congr 2
    simp_rw [← Finset.sum_sub_distrib]
    rfl
  have hc_nn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * ((m : ℝ) ^ 2)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (mul_pos hk0 hk1).le) (inv_nonneg.mpr (sq_nonneg _))
  rw [hsum_eq, abs_mul, abs_of_nonneg hc_nn]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun q _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ ↦ hd_le i j q r))))) hc_nn).trans ?_
  simp_rw [Finset.sum_add_distrib, hs1, hs2]
  have hk_ne := hk0.ne'; have hk1_ne := hk1.ne'; have hm_ne := hm0.ne'
  refine le_of_eq (by field_simp; ring)

/-- Single-coordinate stability of `empSameRisk` with bounded-difference constant
`4 * B / ((k : ℝ) * (m : ℝ))`. -/
theorem abs_empSameRisk_sub_le_of_coord {𝒳 : Type*} {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) {B : ℝ} (hbdd : ∀ b x y, |ell b (V x y)| ≤ B)
    {S S' : Fin k → Fin m → 𝒳} {i₀ : Fin k} {q₀ : Fin m}
    (hSS' : ∀ i q, (i, q) ≠ (i₀, q₀) → S i q = S' i q) :
    |empSameRisk ell S V - empSameRisk ell S' V| ≤ 4 * B / ((k : ℝ) * (m : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbdd true (S i₀ q₀) (S' i₀ q₀))
  let d : Fin k → Fin m → Fin m → ℝ := fun i q r ↦
    ell true (V (S i q) (S i r)) - ell true (V (S' i q) (S' i r))
  have hd_le : ∀ i q r, |d i q r| ≤
      (if i = i₀ ∧ q = q₀ then 2 * B else 0) + (if i = i₀ ∧ r = q₀ then 2 * B else 0) := by
    intro i q r
    by_cases hiq : i = i₀ ∧ q = q₀
    · have h2B : |d i q r| ≤ 2 * B := (abs_sub _ _).trans
        (by linarith [hbdd true (S i q) (S i r), hbdd true (S' i q) (S' i r)])
      rw [ite_eq_left hiq]; split_ifs <;> linarith
    · by_cases hir : i = i₀ ∧ r = q₀
      · have h2B : |d i q r| ≤ 2 * B := (abs_sub _ _).trans
          (by linarith [hbdd true (S i q) (S i r), hbdd true (S' i q) (S' i r)])
        rw [ite_eq_left hir, ite_eq_right hiq]; linarith
      · have hd0 : d i q r = 0 := by
          simp [d, hSS' i q (fun h ↦ hiq (Prod.ext_iff.mp h)),
            hSS' i r (fun h ↦ hir (Prod.ext_iff.mp h))]
        rw [hd0, abs_zero, ite_eq_right hiq, ite_eq_right hir]; norm_num
  have hs1 : (∑ i : Fin k, ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q,
      if i = i₀ ∧ q = q₀ then 2 * B else 0) = ((m : ℝ) - 1) * (2 * B) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp_rw [true_and]
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_univ q₀) h),
      Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast (by omega : 1 ≤ m), ite_eq_left rfl]
  have hs2 : (∑ i : Fin k, ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q,
      if i = i₀ ∧ r = q₀ then 2 * B else 0) = ((m : ℝ) - 1) * (2 * B) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp_rw [true_and]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
    have hq₀ : (∑ r ∈ Finset.univ.erase q₀, if r = q₀ then 2 * B else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ ite_eq_right (Finset.mem_erase.mp hr).1
    have hrest : ∀ q ∈ Finset.univ.erase q₀,
        (∑ r ∈ Finset.univ.erase q, if r = q₀ then 2 * B else 0) = 2 * B := fun q hq ↦ by
      rw [Finset.sum_eq_single q₀ (fun r _ hr ↦ ite_eq_right hr)
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm,
          Finset.mem_univ _⟩) h), ite_eq_left rfl]
    rw [hq₀, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
      card_erase_univ_cast (by omega : 1 ≤ m)]
  have hfac : ∀ U : Fin k → Fin m → 𝒳,
      (∑ i : Fin k, ((m : ℝ) * ((m : ℝ) - 1))⁻¹ *
        ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (U i q) (U i r))) =
      ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ∑ i : Fin k,
        ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (U i q) (U i r)) := fun U ↦ by
    rw [← Finset.mul_sum]
  have hsum_eq : empSameRisk ell S V - empSameRisk ell S' V =
      (k : ℝ)⁻¹ * ((m : ℝ) * ((m : ℝ) - 1))⁻¹ *
        ∑ i : Fin k, ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, d i q r := by
    rw [empSameRisk_def, empSameRisk_def, hfac S, hfac S', ← mul_sub, ← mul_sub, mul_assoc]
    congr 2
    simp_rw [← Finset.sum_sub_distrib]
    rfl
  have hc_nn : 0 ≤ (k : ℝ)⁻¹ * ((m : ℝ) * ((m : ℝ) - 1))⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hk0.le) (inv_nonneg.mpr (mul_pos hm0 hm1).le)
  rw [hsum_eq, abs_mul, abs_of_nonneg hc_nn]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun q _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ ↦ hd_le i q r)))) hc_nn).trans ?_
  simp_rw [Finset.sum_add_distrib, hs1, hs2]
  have hk_ne := hk0.ne'; have hm_ne := hm0.ne'; have hm1_ne := hm1.ne'
  refine le_of_eq (by field_simp; ring)

/-- Single-coordinate stability of `empVerifierRisk` with bounded-difference constant
`8 * B / ((k : ℝ) * (m : ℝ))`. -/
theorem abs_empVerifierRisk_sub_le_of_coord {𝒳 : Type*} {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) {B : ℝ} (hbdd : ∀ b x y, |ell b (V x y)| ≤ B)
    {S S' : Fin k → Fin m → 𝒳} {i₀ : Fin k} {q₀ : Fin m}
    (hSS' : ∀ i q, (i, q) ≠ (i₀, q₀) → S i q = S' i q) :
    |empVerifierRisk ell S V - empVerifierRisk ell S' V| ≤ 8 * B / ((k : ℝ) * (m : ℝ)) := by
  rw [empVerifierRisk_def, empVerifierRisk_def,
    show (empDiffRisk ell S V + empSameRisk ell S V) -
        (empDiffRisk ell S' V + empSameRisk ell S' V) =
      (empDiffRisk ell S V - empDiffRisk ell S' V) +
        (empSameRisk ell S V - empSameRisk ell S' V) by ring]
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_empDiffRisk_sub_le_of_coord hk (by omega : 1 ≤ m) ell V hbdd hSS')
    (abs_empSameRisk_sub_le_of_coord (by omega : 1 ≤ k) hm ell V hbdd hSS')).trans_eq (by ring))

private lemma abs_csSup_image_sub_le {ι : Type*} {S : Set ι} {u v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : BddAbove (u '' S)) (hv : BddAbove (v '' S)) (hdiff : ∀ f ∈ S, |u f - v f| ≤ c) :
    |sSup (u '' S) - sSup (v '' S)| ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  · refine abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (csSup_le (hne.image u) fun _ ⟨f, hf, h⟩ ↦
          h ▸ (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).1] : u f ≤ c + v f).trans
            (add_le_add_right (le_csSup hv ⟨f, hf, rfl⟩) c)),
       sub_le_iff_le_add.mpr (csSup_le (hne.image v) fun _ ⟨f, hf, h⟩ ↦
          h ▸ (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).2] : v f ≤ c + u f).trans
            (add_le_add_right (le_csSup hu ⟨f, hf, rfl⟩) c))⟩

/-- Single-coordinate stability of `verifierGenGap` with bounded-difference constant
`8 * B / ((k : ℝ) * (m : ℝ))`. -/
theorem abs_verifierGenGap_sub_le_of_coord {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    {S S' : Fin k → Fin m → 𝒳} {i₀ : Fin k} {q₀ : Fin m}
    (hSS' : ∀ i q, (i, q) ≠ (i₀, q₀) → S i q = S' i q) :
    |verifierGenGap D ell 𝒱 S - verifierGenGap D ell 𝒱 S'| ≤ 8 * B / ((k : ℝ) * (m : ℝ)) := by
  obtain ⟨V₀, hV₀⟩ := h𝒱
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbdd V₀ hV₀ false (S i₀ q₀) (S i₀ q₀))
  rw [verifierGenGap_def, verifierGenGap_def]
  refine abs_csSup_image_sub_le (by positivity)
    (bddAbove_verifierGenGap hk hm D ell 𝒱 S hmeas hbdd)
    (bddAbove_verifierGenGap hk hm D ell 𝒱 S' hmeas hbdd) fun V hV ↦ ?_
  calc abs (|trueVerifierRisk D ell V - empVerifierRisk ell S V| -
          |trueVerifierRisk D ell V - empVerifierRisk ell S' V|)
      ≤ |(trueVerifierRisk D ell V - empVerifierRisk ell S V) -
          (trueVerifierRisk D ell V - empVerifierRisk ell S' V)| := abs_abs_sub_abs_le _ _
    _ = |empVerifierRisk ell S V - empVerifierRisk ell S' V| := by
          rw [show (trueVerifierRisk D ell V - empVerifierRisk ell S V) -
              (trueVerifierRisk D ell V - empVerifierRisk ell S' V) =
            -(empVerifierRisk ell S V - empVerifierRisk ell S' V) by ring, abs_neg]
    _ ≤ 8 * B / ((k : ℝ) * (m : ℝ)) :=
          abs_empVerifierRisk_sub_le_of_coord hk hm ell V (hbdd V hV) hSS'

/-- Centered `verifierGenGap` has a sub-Gaussian moment-generating function under
`stratifiedSampleMeasure D m` with variance proxy
`∑ _ : Fin k × Fin m, ((8 * B / ((k : ℝ) * (m : ℝ))).toNNReal) ^ 2 / 4`. -/
theorem hasSubgaussianMGF_verifierGenGap {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    (hmeas_gap : Measurable (verifierGenGap D ell 𝒱 : (Fin k → Fin m → 𝒳) → ℝ)) :
    HasSubgaussianMGF
      (fun S ↦ verifierGenGap D ell 𝒱 S -
        ∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m)
      (∑ _ : Fin k × Fin m, ((8 * B / ((k : ℝ) * (m : ℝ))).toNNReal) ^ 2 / 4)
      (stratifiedSampleMeasure D m) := by
  let Φ := flatSampleEquiv 𝒳 k m
  let μ_flat : Measure (Fin k × Fin m → 𝒳) := Measure.pi fun p : Fin k × Fin m ↦ D p.1
  have mp : MeasurePreserving Φ μ_flat (stratifiedSampleMeasure D m) :=
    measurePreserving_flatSampleEquiv D
  have hbd : HasBoundedDifferences (fun x ↦ verifierGenGap D ell 𝒱 (Φ x))
      (fun _ : Fin k × Fin m ↦ 8 * B / ((k : ℝ) * (m : ℝ))) :=
    hasBoundedDifferences_iff.mpr fun p x x' hxx' ↦
      abs_verifierGenGap_sub_le_of_coord hk hm D ell h𝒱 hmeas hbdd fun i q hne ↦ by
        rw [flatSampleEquiv_apply, flatSampleEquiv_apply, hxx' (i, q) hne]
  have hsubG := hbd.hasSubgaussianMGF_sub_integral (fun p : Fin k × Fin m ↦ D p.1)
    (hmeas_gap.comp Φ.measurable)
  let I : ℝ := ∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m
  have hI : (∫ x', verifierGenGap D ell 𝒱 (Φ x') ∂μ_flat) = I :=
    mp.integral_comp' (g := verifierGenGap D ell 𝒱)
  let g : (Fin k → Fin m → 𝒳) → ℝ := fun S ↦ verifierGenGap D ell 𝒱 S - I
  have hm_exp : ∀ t : ℝ, Measurable (fun S ↦ Real.exp (t * g S)) := fun t ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul (hmeas_gap.sub measurable_const))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · change Integrable (fun S ↦ Real.exp (t * g S)) (stratifiedSampleMeasure D m)
    conv_rhs => rw [← mp.map_eq]
    rw [integrable_map_measure (hm_exp t).aestronglyMeasurable Φ.measurable.aemeasurable]
    have hint := hsubG.integrable_exp_mul t
    dsimp only [Function.comp_def] at hint
    change Integrable (fun x ↦ Real.exp (t * (verifierGenGap D ell 𝒱 (Φ x) -
      ∫ x', verifierGenGap D ell 𝒱 (Φ x') ∂μ_flat))) μ_flat at hint
    rw [hI] at hint
    exact hint
  · rw [mgf, ← mp.integral_comp' (g := fun S ↦ Real.exp (t * g S))]
    have hmgf := hsubG.mgf_le t
    rw [mgf] at hmgf
    dsimp only [Function.comp_def] at hmgf
    change (∫ x, Real.exp (t * (verifierGenGap D ell 𝒱 (Φ x) -
      ∫ x', verifierGenGap D ell 𝒱 (Φ x') ∂μ_flat)) ∂μ_flat) ≤ _ at hmgf
    rw [hI] at hmgf
    exact hmgf

/-- One-sided McDiarmid upper tail inequality for `verifierGenGap` under
`stratifiedSampleMeasure D m`. -/
theorem measureReal_verifierGenGap_sub_integral_ge_le {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    (hmeas_gap : Measurable (verifierGenGap D ell 𝒱 : (Fin k → Fin m → 𝒳) → ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    (stratifiedSampleMeasure D m).real
        {S | t ≤ verifierGenGap D ell 𝒱 S -
          ∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m} ≤
      Real.exp (-(k : ℝ) * (m : ℝ) * t ^ 2 / (32 * B ^ 2)) := by
  obtain ⟨V₀, hV₀⟩ := h𝒱
  have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure (D ⟨0, by omega⟩)
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hbdd V₀ hV₀ false (Classical.arbitrary 𝒳) (Classical.arbitrary 𝒳))
  refine ((hasSubgaussianMGF_verifierGenGap hk hm D ell ⟨V₀, hV₀⟩ hmeas hbdd
    hmeas_gap).measure_ge_le ht).trans_eq ?_
  congr 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_nn : 0 ≤ 8 * B / ((k : ℝ) * (m : ℝ)) := by positivity
  have hv_coe :
      ((∑ _ : Fin k × Fin m, ((8 * B / ((k : ℝ) * (m : ℝ))).toNNReal) ^ 2 / 4 : ℝ≥0) : ℝ) =
        16 * B ^ 2 / ((k : ℝ) * (m : ℝ)) := by
    push_cast
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Real.coe_toNNReal _ hc_nn]
    field_simp; ring
  rw [hv_coe]
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · simp
  · have hB_ne : B ≠ 0 := hB_pos.ne'
    field_simp; ring

/-- High-probability McDiarmid bound for `verifierGenGap` around its expectation under
`stratifiedSampleMeasure D m`. -/
theorem measureReal_verifierGenGap_le_integral_add_ge {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    (ell : Bool → ℝ → ℝ) {𝒱 : Set (𝒳 → 𝒳 → ℝ)} (h𝒱 : 𝒱.Nonempty)
    (hmeas : ∀ V ∈ 𝒱, ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ V ∈ 𝒱, ∀ b x y, |ell b (V x y)| ≤ B)
    (hmeas_gap : Measurable (verifierGenGap D ell 𝒱 : (Fin k → Fin m → 𝒳) → ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure D m).real
      {S | verifierGenGap D ell 𝒱 S ≤
        (∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m) +
          4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))} := by
  obtain ⟨V₀, hV₀⟩ := h𝒱
  have : Nonempty 𝒳 := nonempty_of_isProbabilityMeasure (D ⟨0, by omega⟩)
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hbdd V₀ hV₀ false (Classical.arbitrary 𝒳) (Classical.arbitrary 𝒳))
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hgap0 : ∀ S : Fin k → Fin m → 𝒳, verifierGenGap D ell 𝒱 S = 0 := fun S ↦
      le_antisymm ((verifierGenGap_le_of_bdd hk hm D ell ⟨V₀, hV₀⟩ S hmeas hbdd).trans_eq
        (mul_zero 4)) (verifierGenGap_nonneg D ell 𝒱 S)
    have huniv : {S : Fin k → Fin m → 𝒳 | verifierGenGap D ell 𝒱 S ≤
        (∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m) +
          4 * 0 * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))} = Set.univ := by
      ext S; simp [hgap0]
    rw [huniv, probReal_univ]; linarith
  · let t : ℝ := 4 * B * √(2 * Real.log (1 / δ) / ((k : ℝ) * (m : ℝ)))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have ht_nn : 0 ≤ t := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hexp_eq : Real.exp (-(k : ℝ) * (m : ℝ) * t ^ 2 / (32 * B ^ 2)) = δ := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hB_ne : B ≠ 0 := hB_pos.ne'
      have harg : -(k : ℝ) * (m : ℝ) * t ^ 2 / (32 * B ^ 2) = -Real.log (1 / δ) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nn) (by positivity))]
        field_simp; ring
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]; field_simp
    have htail := (measureReal_verifierGenGap_sub_integral_ge_le hk hm D ell ⟨V₀, hV₀⟩
      hmeas hbdd hmeas_gap ht_nn).trans_eq hexp_eq
    have huniv : Set.univ ⊆
        {S : Fin k → Fin m → 𝒳 | verifierGenGap D ell 𝒱 S ≤
          (∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m) + t} ∪
        {S : Fin k → Fin m → 𝒳 | t ≤ verifierGenGap D ell 𝒱 S -
          ∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m} := fun S _ ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases le_total (verifierGenGap D ell 𝒱 S)
          ((∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m) + t) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hun : (1 : ℝ) ≤ (stratifiedSampleMeasure D m).real
        {S | verifierGenGap D ell 𝒱 S ≤
          (∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m) + t} +
        (stratifiedSampleMeasure D m).real
          {S | t ≤ verifierGenGap D ell 𝒱 S -
            ∫ S', verifierGenGap D ell 𝒱 S' ∂stratifiedSampleMeasure D m} :=
      (probReal_univ (μ := stratifiedSampleMeasure D m)).symm.le.trans
        ((measureReal_mono huniv).trans (measureReal_union_le _ _))
    linarith

end McDiarmidConcentration

end Papers.arxiv_2405_11195
