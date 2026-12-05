module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.ConsistencyPropBar
public import Papers.arxiv_2405_17318.OrthogonalChiModel
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Consistency of Extremal Covariance and Correlation Estimators

Formalizes Proposition `p:hat`, Theorem `t:cs`, and Corollary `c:cs` of `arXiv:2405.17318`
(under standard Lean axioms), building on `ConsistencyPropBar` (`quantileQuad`, `condQuad`,
additive `MartingaleBernstein` bounds, `proposition_bar_of_quadratic`, and `proposition_bar`):

1. Convergence-in-probability (Slutsky) helpers for products, quotients, and square roots.
2. Proposition `p:hat` (`ecc.tex:1298-1339`): asymptotic equivalence `|σ̂_{n,k} - σ_{n,k}| →_P 0`
   via the `P₁ + P₂` decomposition, Lemma `l:R` (iii), and Lemma `l:22`.
3. Theorem `t:cs` (`ecc.tex:559-564`), marginal extremal variance and standard deviation
   consistency, and Corollary `c:cs` (`ecc.tex:569-574`) for `ρ̂_{n,k} →_P ρ_{XY}`.

Note on Assumption `a:L2L2` (`ecc.tex:550-552`): the mean-zero condition is not used in the
consistency proofs and is omitted from the hypotheses; sample-size conditions `1 ≤ k m ≤ n m`,
`k m → ∞`, `k m / n m → 0`, and positive marginal variances `0 < extremalVarFst μ`,
`0 < extremalVarSnd μ` (or non-degenerate marginals) are stated explicitly.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Topology ProbabilityTheory

namespace Papers.arxiv_2405_17318

/-! ### 1. Convergence-in-probability and Slutsky helpers -/

section SlutskyHelpers

private lemma map_comp_eq_of_map_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {Z₁ Z₂ : Ω → α} (hZ₁ : AEMeasurable Z₁ P)
    (hZ₂ : AEMeasurable Z₂ P) (hlaw : P.map Z₁ = P.map Z₂) {g : α → β} (hg : Measurable g) :
    P.map (fun ω ↦ g (Z₁ ω)) = P.map (fun ω ↦ g (Z₂ ω)) := by
  ext s hs
  change (P.map (g ∘ Z₁)) s = (P.map (g ∘ Z₂)) s
  rw [Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hZ₁) hs,
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hZ₂) hs,
    Set.preimage_comp, Set.preimage_comp,
    ← Measure.map_apply_of_aemeasurable hZ₁ (hg hs), hlaw,
    Measure.map_apply_of_aemeasurable hZ₂ (hg hs)]

private lemma tendstoInMeasure_const_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) _ ↦ c) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; simp [hε.not_ge]

private lemma tendstoInMeasure_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Ω → ℝ} {a : ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a)) (c : ℝ) :
    TendstoInMeasure P (fun m ω ↦ c * A m ω) atTop (fun _ ↦ c * a) := by
  simpa only [zero_add] using tendstoInMeasure_add_mul (tendstoInMeasure_const_fn 0) hA c

private lemma tendstoInMeasure_abs_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → ℝ} (hA : TendstoInMeasure P A atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun m ω ↦ |A m ω|) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_dist] at hA ⊢
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hA

private lemma tendstoInMeasure_abs_sub_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℕ → Ω → ℝ} :
    TendstoInMeasure P (fun m ω ↦ |A m ω - B m ω|) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun m ω ↦ A m ω - B m ω) atTop (fun _ ↦ 0) := by
  simp only [tendstoInMeasure_iff_dist, Real.dist_eq, sub_zero, abs_abs]

private lemma tendstoInMeasure_of_sub_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ} {L : ℝ}
    (hsub : TendstoInMeasure P (fun m ω ↦ A m ω - B m ω) atTop (fun _ ↦ 0))
    (hB : TendstoInMeasure P B atTop (fun _ ↦ L)) :
    TendstoInMeasure P A atTop (fun _ ↦ L) := by
  simpa only [one_mul, add_sub_cancel, add_zero] using tendstoInMeasure_add_mul hB hsub 1

private lemma tendstoInMeasure_mul_const_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ} {a b : ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a))
    (hB : TendstoInMeasure P B atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun m ω ↦ A m ω * B m ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hA hB ⊢; intro ε hε
  have ha1 : 0 < |a| + 1 := by positivity
  have hb1 : 0 < |b| + 1 := by positivity
  refine tendsto_measureReal_union2
    (hA (ε / (2 * (|b| + 1))) (div_pos hε (by positivity)))
    (hB (min 1 (ε / (2 * (|a| + 1)))) (lt_min one_pos (div_pos hε (by positivity))))
    (Eventually.of_forall fun m ↦ subset_union2_of_not fun ω hω h1 h2 ↦ ?_)
  simp only [mem_ofPred_eq, not_le, Real.dist_eq, lt_min_iff] at hω h1 h2
  have hB_lt : |B m ω| < |b| + 1 := by
    have := abs_sub_abs_le_abs_sub (B m ω) b; linarith [h2.1]
  have h1' : |A m ω - a| * |B m ω| < ε / 2 := by
    calc |A m ω - a| * |B m ω| ≤ |A m ω - a| * (|b| + 1) :=
          mul_le_mul_of_nonneg_left hB_lt.le (abs_nonneg _)
      _ < (ε / (2 * (|b| + 1))) * (|b| + 1) := mul_lt_mul_of_pos_right h1 hb1
      _ = ε / 2 := by field_simp [hb1.ne']
  have h2' : |a| * |B m ω - b| < ε / 2 := by
    calc |a| * |B m ω - b| ≤ (|a| + 1) * |B m ω - b| := by gcongr; linarith
      _ < (|a| + 1) * (ε / (2 * (|a| + 1))) := mul_lt_mul_of_pos_left h2.2 ha1
      _ = ε / 2 := by field_simp [ha1.ne']
  have hid : A m ω * B m ω - a * b = (A m ω - a) * B m ω + a * (B m ω - b) := by ring
  have htri := (abs_add_le ((A m ω - a) * B m ω) (a * (B m ω - b))).trans_eq
    (by rw [abs_mul, abs_mul])
  rw [← hid] at htri; linarith

private lemma tendstoInMeasure_inv_const_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℝ} {b : ℝ}
    (hB : TendstoInMeasure P B atTop (fun _ ↦ b)) (hb : b ≠ 0) :
    TendstoInMeasure P (fun m ω ↦ (B m ω)⁻¹) atTop (fun _ ↦ b⁻¹) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hB ⊢; intro ε hε
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  let η : ℝ := min (|b| / 2) (ε * b ^ 2 / 2)
  have hη : 0 < η := lt_min (half_pos hb_pos) (by positivity)
  refine tendsto_measureReal_eventually_le (hB η hη) (Eventually.of_forall fun m ↦ ?_)
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  by_contra hlt; simp only [mem_ofPred_eq, not_le, Real.dist_eq] at hω hlt
  have hlt1 : |B m ω - b| < |b| / 2 := hlt.trans_le (min_le_left _ _)
  have hlt2 : |B m ω - b| < ε * b ^ 2 / 2 := hlt.trans_le (min_le_right _ _)
  have hB_gt : |b| / 2 < |B m ω| := by
    have := abs_sub_abs_le_abs_sub b (B m ω); rw [abs_sub_comm] at this; linarith
  have hB_pos : 0 < |B m ω| := (half_pos hb_pos).trans hB_gt
  have hB_ne : B m ω ≠ 0 := abs_pos.mp hB_pos
  have heq : (B m ω)⁻¹ - b⁻¹ = (b - B m ω) / (B m ω * b) := by field_simp [hB_ne, hb]
  rw [heq, abs_div, abs_mul, abs_sub_comm] at hω
  have hden : b ^ 2 / 2 < |B m ω| * |b| := by
    have hmul := mul_lt_mul_of_pos_right hB_gt hb_pos
    rwa [div_mul_eq_mul_div, ← sq, sq_abs] at hmul
  have hdiv : |B m ω - b| / (|B m ω| * |b|) < (ε * b ^ 2 / 2) / (b ^ 2 / 2) :=
    (div_lt_div_of_pos_right hlt2 (by positivity)).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden.le)
  have hcalc : (ε * b ^ 2 / 2) / (b ^ 2 / 2) = ε := by field_simp [hb]
  linarith

private lemma tendstoInMeasure_div_const_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ} {a b : ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a))
    (hB : TendstoInMeasure P B atTop (fun _ ↦ b)) (hb : b ≠ 0) :
    TendstoInMeasure P (fun m ω ↦ A m ω / B m ω) atTop (fun _ ↦ a / b) := by
  simpa only [div_eq_mul_inv] using
    tendstoInMeasure_mul_const_limit hA (tendstoInMeasure_inv_const_limit hB hb)

private lemma tendstoInMeasure_sqrt_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Ω → ℝ} {a : ℝ}
    (hA_nn : ∀ m ω, 0 ≤ A m ω) (ha_nn : 0 ≤ a)
    (hA : TendstoInMeasure P A atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun m ω ↦ √(A m ω)) atTop (fun _ ↦ √a) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hA ⊢; intro ε hε
  refine tendsto_measureReal_eventually_le (hA (ε ^ 2) (sq_pos_of_pos hε))
    (Eventually.of_forall fun m ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have h1 : |√(A m ω) - √a| ≤ √(A m ω) + √a :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (A m ω), Real.sqrt_nonneg a],
      by linarith [Real.sqrt_nonneg (A m ω), Real.sqrt_nonneg a]⟩
  have h2 : |√(A m ω) - √a| ^ 2 ≤ |√(A m ω) - √a| * (√(A m ω) + √a) :=
    (sq |√(A m ω) - √a|).symm ▸ mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h3 : |√(A m ω) - √a| * (√(A m ω) + √a) = |A m ω - a| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (A m ω)) (Real.sqrt_nonneg a)), ← abs_mul]
    exact congrArg abs (by nlinarith [Real.mul_self_sqrt (hA_nn m ω), Real.mul_self_sqrt ha_nn])
  exact (pow_le_pow_left₀ hε.le hω 2).trans (h3 ▸ h2)

private lemma tendstoInMeasure_congr_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ} {E : ℕ → Set Ω} {L : ℝ}
    (hB : TendstoInMeasure P B atTop (fun _ ↦ L))
    (hE : Tendsto (fun m ↦ P.real (E m)) atTop (𝓝 0))
    (heq : ∀ᶠ m in atTop, ∀ ω, ω ∉ E m → A m ω = B m ω) :
    TendstoInMeasure P A atTop (fun _ ↦ L) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hB ⊢; intro ε hε
  refine tendsto_measureReal_union2 (hB ε hε) hE (heq.mono fun m hm ↦ ?_)
  exact subset_union2_of_not fun ω hω hB_lt hEm ↦ by
    simp only [mem_ofPred_eq, not_le] at hω hB_lt
    exact hB_lt.not_ge (by rwa [← hm ω hEm])


end SlutskyHelpers

/-! ### 2. Proposition `p:hat`, Theorem `t:cs`, and Corollary `c:cs` -/

section PropositionHatAndConsistency

/-- Self-normalized empirical tail quadratic sum
`k⁻¹ ∑_{i=1}^n 1_{R_{(k)} ≤ ‖Z i‖} Φ (R_{(k)}⁻¹ • Z i)` (`eq:ec`, `ecc.tex:538`). -/
def selfNormalizedQuad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (Z : Fin n → E) : ℝ :=
  let rk : ℝ := topKthOrderStat k hk1 hkn (fun i ↦ ‖Z i‖)
  (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ ‖Z i‖ then Φ (rk⁻¹ • Z i) else 0

/-- Definitional unfolding of `selfNormalizedQuad`. -/
theorem selfNormalizedQuad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (Z : Fin n → E) :
    selfNormalizedQuad Φ k n hk1 hkn Z =
      let rk : ℝ := topKthOrderStat k hk1 hkn (fun i ↦ ‖Z i‖)
      (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ ‖Z i‖ then Φ (rk⁻¹ • Z i) else 0 := by rfl

/-- Evaluation of `selfNormalizedQuad`. -/
@[simp, grind =]
theorem selfNormalizedQuad_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ)
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (Z : Fin n → E) :
    selfNormalizedQuad Φ k n hk1 hkn Z =
      let rk : ℝ := topKthOrderStat k hk1 hkn (fun i ↦ ‖Z i‖)
      (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ ‖Z i‖ then Φ (rk⁻¹ • Z i) else 0 := by rfl

/-- Identification of `estExtremalCov` as `selfNormalizedQuad` for `⟪p.1, p.2⟫_ℝ`. -/
theorem estExtremalCov_eq_selfNormalizedQuad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalCov k n hk1 hkn X Y =
      selfNormalizedQuad (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) k n hk1 hkn (fun i ↦ (X i, Y i)) := by
  simp only [estExtremalCov_def, selfNormalizedQuad_def, norm_prod_eq_max, Prod.smul_fst,
    Prod.smul_snd]

/-- Identification of `estExtremalVarFst` as `selfNormalizedQuad` for `‖p.1‖ ^ 2`. -/
theorem estExtremalVarFst_eq_selfNormalizedQuad {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalVarFst k n hk1 hkn X Y =
      selfNormalizedQuad (fun p : H × H ↦ ‖p.1‖ ^ 2) k n hk1 hkn (fun i ↦ (X i, Y i)) := by
  simp only [estExtremalVarFst_def, selfNormalizedQuad_def, norm_prod_eq_max, Prod.smul_fst]

/-- Identification of `estExtremalVarSnd` as `selfNormalizedQuad` for `‖p.2‖ ^ 2`. -/
theorem estExtremalVarSnd_eq_selfNormalizedQuad {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalVarSnd k n hk1 hkn X Y =
      selfNormalizedQuad (fun p : H × H ↦ ‖p.2‖ ^ 2) k n hk1 hkn (fun i ↦ (X i, Y i)) := by
  simp only [estExtremalVarSnd_def, selfNormalizedQuad_def, norm_prod_eq_max, Prod.smul_snd]

private lemma proposition_hat_pointwise_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x)
    {C : ℝ} (hΦ_le : ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) {k n : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (Z : Fin n → E) {bq : ℝ} (hbq : 0 < bq)
    (hrk : 0 < topKthOrderStat k hk1 hkn (fun i ↦ ‖Z i‖)) :
    let rk : ℝ := topKthOrderStat k hk1 hkn (fun i ↦ ‖Z i‖)
    let S_k : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin n,
      (Set.Ici rk).indicator (fun t : ℝ ↦ (t / rk) ^ 2) ‖Z i‖
    let S_b : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin n,
      (Set.Ici bq).indicator (fun t : ℝ ↦ (t / bq) ^ 2) ‖Z i‖
    |selfNormalizedQuad Φ k n hk1 hkn Z - quantileQuad Φ k n bq Z| ≤
      C * |S_k - (bq / rk) ^ 2 * S_b| + C * (|(bq / rk) ^ 2 - 1| * S_b) := by
  intro rk S_k S_b
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk1)
  have hdecomp : selfNormalizedQuad Φ k n hk1 hkn Z - quantileQuad Φ k n bq Z =
      (k : ℝ)⁻¹ * ∑ i : Fin n,
        (((if rk ≤ ‖Z i‖ then (1 : ℝ) else 0) - (if bq ≤ ‖Z i‖ then 1 else 0)) *
          Φ (rk⁻¹ • Z i)) +
      (k : ℝ)⁻¹ * ∑ i : Fin n,
        (if bq ≤ ‖Z i‖ then Φ (rk⁻¹ • Z i) - Φ (bq⁻¹ • Z i) else 0) := by
    simp only [selfNormalizedQuad_def, quantileQuad_def]
    dsimp only [rk]
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  have hP₁_le : |(k : ℝ)⁻¹ * ∑ i : Fin n,
      (((if rk ≤ ‖Z i‖ then (1 : ℝ) else 0) - (if bq ≤ ‖Z i‖ then 1 else 0)) *
        Φ (rk⁻¹ • Z i))| ≤ C * |S_k - (bq / rk) ^ 2 * S_b| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    have htri : |∑ i : Fin n, (((if rk ≤ ‖Z i‖ then (1 : ℝ) else 0) -
        (if bq ≤ ‖Z i‖ then 1 else 0)) * Φ (rk⁻¹ • Z i))| ≤
        C * ∑ i : Fin n, |(if rk ≤ ‖Z i‖ then (1 : ℝ) else 0) -
          (if bq ≤ ‖Z i‖ then 1 else 0)| * (‖Z i‖ / rk) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (hΦ_le _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le), inv_mul_eq_div]
    let s : Fin n → ℝ := fun i ↦ ((if rk ≤ ‖Z i‖ then (1 : ℝ) else 0) -
      (if bq ≤ ‖Z i‖ then 1 else 0)) * (‖Z i‖ / rk) ^ 2
    have hsign : ∑ i : Fin n, |(if rk ≤ ‖Z i‖ then (1 : ℝ) else 0) -
        (if bq ≤ ‖Z i‖ then 1 else 0)| * (‖Z i‖ / rk) ^ 2 = |∑ i : Fin n, s i| := by
      rcases le_or_gt rk bq with hle | hgt
      · have hnn : ∀ i : Fin n, 0 ≤ s i := fun i ↦ by
          dsimp only [s]; by_cases h1 : rk ≤ ‖Z i‖ <;> by_cases h2 : bq ≤ ‖Z i‖
          · simp only [h1, h2, ite_true, sub_self, zero_mul, le_refl]
          · simp only [h1, h2, ite_true, ite_false, sub_zero, one_mul]; positivity
          · exact absurd (hle.trans h2) h1
          · simp only [h1, h2, ite_false, sub_self, zero_mul, le_refl]
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [s]; by_cases h1 : rk ≤ ‖Z i‖ <;> by_cases h2 : bq ≤ ‖Z i‖
        · simp only [h1, h2, ite_true, sub_self, abs_zero, zero_mul]
        · simp only [h1, h2, ite_true, ite_false, sub_zero, abs_one]
        · exact absurd (hle.trans h2) h1
        · simp only [h1, h2, ite_false, sub_self, abs_zero, zero_mul]
      · have hnp : ∀ i : Fin n, s i ≤ 0 := fun i ↦ by
          dsimp only [s]; by_cases h1 : rk ≤ ‖Z i‖ <;> by_cases h2 : bq ≤ ‖Z i‖
          · simp only [h1, h2, ite_true, sub_self, zero_mul, le_refl]
          · exact absurd (hgt.le.trans h1) h2
          · simp only [h1, h2, ite_false, ite_true, zero_sub, neg_one_mul, neg_nonpos]; positivity
          · simp only [h1, h2, ite_false, sub_self, zero_mul, le_refl]
        rw [abs_of_nonpos (Finset.sum_nonpos fun i _ ↦ hnp i), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [s]; by_cases h1 : rk ≤ ‖Z i‖ <;> by_cases h2 : bq ≤ ‖Z i‖
        · simp only [h1, h2, ite_true, sub_self, abs_zero, zero_mul, neg_zero]
        · exact absurd (hgt.le.trans h1) h2
        · simp only [h1, h2, ite_false, ite_true, zero_sub, abs_neg, abs_one, neg_one_mul,
            neg_neg, one_mul]
        · simp only [h1, h2, ite_false, sub_self, abs_zero, zero_mul, neg_zero]
    have heq_Sk : (k : ℝ)⁻¹ * ∑ i : Fin n, s i = S_k - (bq / rk) ^ 2 * S_b := by
      dsimp only [S_k, S_b, s]
      rw [mul_left_comm ((bq / rk) ^ 2) (k : ℝ)⁻¹, ← mul_sub]
      congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : rk ≤ ‖Z i‖ <;> by_cases h2 : bq ≤ ‖Z i‖
      · simp only [h1, h2, ite_true, sub_self, zero_mul, Set.mem_Ici, indicator_of_mem]
        field_simp [hrk.ne', hbq.ne']; ring
      · simp only [h1, h2, ite_true, ite_false, sub_zero, one_mul, Set.mem_Ici, indicator_of_mem,
          not_false_eq_true, indicator_of_notMem, mul_zero, sub_zero]
      · simp only [h1, h2, ite_false, ite_true, zero_sub, neg_one_mul, Set.mem_Ici,
          not_false_eq_true, indicator_of_notMem, indicator_of_mem, zero_sub]
        field_simp [hrk.ne', hbq.ne']
      · simp only [h1, h2, ite_false, sub_self, zero_mul, Set.mem_Ici, not_false_eq_true,
          indicator_of_notMem, mul_zero]
    have hle1 := mul_le_mul_of_nonneg_left (htri.trans_eq (congrArg (C * ·) hsign))
      (inv_nonneg.mpr hk_pos.le)
    have hcalc : (k : ℝ)⁻¹ * (C * |∑ i : Fin n, s i|) = C * |(k : ℝ)⁻¹ * ∑ i : Fin n, s i| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]; ring
    rwa [hcalc, heq_Sk] at hle1
  have hP₂_le : |(k : ℝ)⁻¹ * ∑ i : Fin n,
      (if bq ≤ ‖Z i‖ then Φ (rk⁻¹ • Z i) - Φ (bq⁻¹ • Z i) else 0)| ≤
      C * (|(bq / rk) ^ 2 - 1| * S_b) := by
    have hhom_diff (x : E) :
        Φ (rk⁻¹ • x) - Φ (bq⁻¹ • x) = ((bq / rk) ^ 2 - 1) * Φ (bq⁻¹ • x) := by
      rw [hΦ_hom rk⁻¹ (inv_pos.mpr hrk) x, hΦ_hom bq⁻¹ (inv_pos.mpr hbq) x]
      field_simp [hrk.ne', hbq.ne']
    have hfact : (k : ℝ)⁻¹ * ∑ i : Fin n,
        (if bq ≤ ‖Z i‖ then Φ (rk⁻¹ • Z i) - Φ (bq⁻¹ • Z i) else 0) =
        ((bq / rk) ^ 2 - 1) *
          ((k : ℝ)⁻¹ * ∑ i : Fin n, if bq ≤ ‖Z i‖ then Φ (bq⁻¹ • Z i) else 0) := by
      rw [mul_left_comm ((bq / rk) ^ 2 - 1) (k : ℝ)⁻¹]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · exact hhom_diff (Z i)
      · exact (mul_zero _).symm
    rw [hfact, abs_mul, mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    dsimp only [S_b]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk_pos.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · rw [indicator_of_mem h]
      refine (hΦ_le _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbq.le), inv_mul_eq_div]
    · rw [indicator_of_notMem h, abs_zero, mul_zero]
  rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add hP₁_le hP₂_le)

/-- **Proposition `p:hat` (general homogeneous quadratic functional, `ecc.tex:1298-1339`)**:
replacing the unknown threshold `b (n_m / k_m)` by `R_{(k), m}` is asymptotically negligible in
probability, proved via the `P₁ + P₂` decomposition, Lemma `l:R` (iii), and Lemma `l:22`. -/
theorem proposition_hat_of_quadratic {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → E}
    {Z₀ : Ω → E} (hZ₀ : AEMeasurable Z₀ P) (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = P.map Z₀)
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure E}
    (hAlong : IsRegularlyVaryingAlong P Z₀ α b μ)
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {Φ : E → ℝ} (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x)
    (hΦ_bd : ∃ C ≥ 0, ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) :
    TendstoInMeasure P
      (fun m ω ↦ |selfNormalizedQuad Φ (k m) (n m) (hk1 m) (hkn m) (fun i ↦ Z i ω) -
        quantileQuad Φ (k m) (n m)
          (tailQuantile (P.map fun ω ↦ ‖Z₀ ω‖) ((n m : ℝ) / (k m : ℝ)))
          (fun i ↦ Z i ω)|)
      atTop (fun _ ↦ 0) := by
  obtain ⟨C₀, _, hΦ_le₀⟩ := hΦ_bd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hΦ_le : ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2 := fun x ↦
    (hΦ_le₀ x).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (sq_nonneg _))
  have hR₀ : AEMeasurable (fun ω ↦ ‖Z₀ ω‖) P := hZ₀.norm
  have hR_meas : ∀ i, AEMeasurable (fun ω ↦ ‖Z i ω‖) P := fun i ↦ (hZ_meas i).norm
  have hR_indep : iIndepFun (fun i ω ↦ ‖Z i ω‖) P :=
    hZ_indep.comp (fun _ (x : E) ↦ ‖x‖) (fun _ ↦ continuous_norm.measurable)
  have hR_law : ∀ i, P.map (fun ω ↦ ‖Z i ω‖) = P.map (fun ω ↦ ‖Z₀ ω‖) := fun i ↦
    map_comp_eq_of_map_eq (hZ_meas i) hZ₀ (hZ_law i) continuous_norm.measurable
  have hRV_norm := hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ₀
  let bq : ℕ → ℝ := fun m ↦ tailQuantile (P.map fun ω ↦ ‖Z₀ ω‖) ((n m : ℝ) / (k m : ℝ))
  let Rk : ℕ → Ω → ℝ := fun m ω ↦
    topKthOrderStat (k m) (hk1 m) (hkn m) (fun i : Fin (n m) ↦ ‖Z i ω‖)
  have hb_top : Tendsto bq atTop atTop := (tailQuantile_nk_spec hR₀ hRV_norm
    (Eventually.of_forall hk1) (Eventually.of_forall hkn) hkn_zero).1
  have hRk_div : TendstoInMeasure P (fun m ω ↦ Rk m ω / bq m) atTop (fun _ ↦ 1) :=
    lemma_R_part_iii hR₀ hR_meas hR_indep hR_law (by linarith) hRV_norm hk1 hkn hk_top hkn_zero
  have hbq_div : TendstoInMeasure P (fun m ω ↦ bq m / Rk m ω) atTop (fun _ ↦ 1) := by
    have hinv := tendstoInMeasure_inv_const_limit hRk_div one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr_left fun m ↦ ae_of_all P fun ω ↦ by rw [inv_div]
  have hbq_div_sq : TendstoInMeasure P (fun m ω ↦ (bq m / Rk m ω) ^ 2) atTop (fun _ ↦ 1) := by
    simpa only [sq, mul_one] using tendstoInMeasure_mul_const_limit hbq_div hbq_div
  obtain ⟨hSk_lim, hSb_lim⟩ := lemma_22 hR₀ (fun _ ↦ norm_nonneg _) hR_meas hR_indep hR_law hα
    hRV_norm hk1 hkn hk_top hkn_zero
  let S_k : ℕ → Ω → ℝ := fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
    (Set.Ici (Rk m ω)).indicator (fun t : ℝ ↦ (t / Rk m ω) ^ 2) ‖Z i ω‖
  let S_b : ℕ → Ω → ℝ := fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
    (Set.Ici (bq m)).indicator (fun t : ℝ ↦ (t / bq m) ^ 2) ‖Z i ω‖
  have hP₁_lim : TendstoInMeasure P
      (fun m ω ↦ C * |S_k m ω - (bq m / Rk m ω) ^ 2 * S_b m ω|) atTop (fun _ ↦ 0) := by
    have hdiff : TendstoInMeasure P (fun m ω ↦ S_k m ω - (bq m / Rk m ω) ^ 2 * S_b m ω)
        atTop (fun _ ↦ 0) := by
      simpa only [sub_eq_add_neg, neg_one_mul, one_mul, add_neg_cancel] using
        tendstoInMeasure_add_mul hSk_lim (tendstoInMeasure_mul_const_limit hbq_div_sq hSb_lim) (-1)
    simpa only [mul_zero] using tendstoInMeasure_const_mul (tendstoInMeasure_abs_zero hdiff) C
  have hP₂_lim : TendstoInMeasure P
      (fun m ω ↦ C * (|(bq m / Rk m ω) ^ 2 - 1| * S_b m ω)) atTop (fun _ ↦ 0) := by
    have hdiff : TendstoInMeasure P (fun m ω ↦ (bq m / Rk m ω) ^ 2 - 1) atTop (fun _ ↦ 0) := by
      simpa only [sub_eq_add_neg, neg_one_mul, add_neg_cancel] using
        tendstoInMeasure_add_mul hbq_div_sq (tendstoInMeasure_const_fn 1) (-1)
    have hmul := tendstoInMeasure_mul_const_limit (tendstoInMeasure_abs_zero hdiff) hSb_lim
    rw [zero_mul] at hmul
    simpa only [mul_zero] using tendstoInMeasure_const_mul hmul C
  have hsum_lim : TendstoInMeasure P
      (fun m ω ↦ C * |S_k m ω - (bq m / Rk m ω) ^ 2 * S_b m ω| +
        C * (|(bq m / Rk m ω) ^ 2 - 1| * S_b m ω)) atTop (fun _ ↦ 0) := by
    simpa only [one_mul, add_zero] using tendstoInMeasure_add_mul hP₁_lim hP₂_lim 1
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine tendsto_measureReal_union2
    ((tendstoInMeasure_iff_measureReal_dist.mp hRk_div) (1 / 2) (by norm_num))
    ((tendstoInMeasure_iff_measureReal_dist.mp hsum_lim) ε hε) ?_
  filter_upwards [hb_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hbm
  refine subset_union2_of_not fun ω hω hratio hsum ↦ ?_
  simp only [mem_ofPred_eq, not_le, Real.dist_eq, sub_zero, abs_lt, abs_abs] at hω hratio hsum
  have h1 : 1 / 2 < Rk m ω / bq m := by linarith [hratio.1]
  have hRk_pos : 0 < Rk m ω :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hbm).trans ((lt_div_iff₀ hbm).mp h1)
  have hdist_le := proposition_hat_pointwise_bound hΦ_hom hΦ_le (hk1 m) (hkn m)
    (fun i ↦ Z i ω) hbm hRk_pos
  exact absurd (hdist_le.trans_lt hsum.2) (not_lt.mpr hω)

/-- **Proposition `p:hat` (`ecc.tex:1298-1303`)**: `|σ̂_{n,k} - σ_{n,k}| →_P 0`. -/
theorem proposition_hat {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → H} {X₀ Y₀ : Ω → H}
    (hXY₀ : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) P)
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_law : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω)))
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X₀ ω, Y₀ ω)) α b μ)
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ |estExtremalCov (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω) -
        quantileQuad (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) (k m) (n m)
          (tailQuantile (P.map fun ω ↦ max ‖X₀ ω‖ ‖Y₀ ω‖) ((n m : ℝ) / (k m : ℝ)))
          (fun i : Fin (n m) ↦ (X i ω, Y i ω))|)
      atTop (fun _ ↦ 0) := by
  have hbd : ∃ C ≥ 0, ∀ p : H × H, |⟪p.1, p.2⟫_ℝ| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, sq]
    exact (abs_real_inner_le_norm p.1 p.2).trans
      (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))⟩
  simpa only [estExtremalCov_eq_selfNormalizedQuad, norm_prod_eq_max] using
    proposition_hat_of_quadratic hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hk1 hkn hk_top hkn_zero
      (fun t _ p ↦ by
        simp [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right, sq]
        ring)
      hbd

/-- General consistency theorem for `selfNormalizedQuad` under unit-ball regular variation and
`α > 2`. -/
theorem theorem_cs_of_quadratic {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → E} {Z₀ : Ω → E}
    (hZ₀ : AEMeasurable Z₀ P) (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, P.map (Z i) = P.map Z₀)
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure E}
    (hAlong : IsRegularlyVaryingAlong P Z₀ α b μ) (hμ1 : μ (openAnnulusSet E 1) = 1)
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x)
    (hΦ_bd : ∃ C ≥ 0, ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) :
    TendstoInMeasure P
      (fun m ω ↦ selfNormalizedQuad Φ (k m) (n m) (hk1 m) (hkn m) (fun i ↦ Z i ω))
      atTop (fun _ ↦ ∫ x in openAnnulusSet E 1, Φ x ∂μ) :=
  tendstoInMeasure_of_sub_zero
    (tendstoInMeasure_abs_sub_zero_iff.mp
      (proposition_hat_of_quadratic hZ₀ hZ_meas hZ_indep hZ_law hα hAlong hk1 hkn hk_top hkn_zero
        hΦ_hom hΦ_bd))
    (proposition_bar_of_quadratic hZ₀ hZ_meas hZ_indep hZ_law hα hAlong hμ1
      (Eventually.of_forall hk1) (Eventually.of_forall hkn) hk_top hkn_zero hΦ_cont hΦ_bd)

/-- **Theorem `t:cs` (`ecc.tex:559-564`)**: consistency in probability of the empirical extremal
covariance estimator `estExtremalCov` for `extremalCov μ` when `α > 2`. -/
theorem theorem_cs {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → H} {X₀ Y₀ : Ω → H}
    (hXY₀ : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) P)
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_law : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω)))
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X₀ ω, Y₀ ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1)
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ estExtremalCov (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
      atTop (fun _ ↦ extremalCov μ) :=
  tendstoInMeasure_of_sub_zero
    (tendstoInMeasure_abs_sub_zero_iff.mp
      (proposition_hat hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hk1 hkn hk_top hkn_zero))
    (by
      simpa only [norm_prod_eq_max] using
        proposition_bar hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hμ1
          (Eventually.of_forall hk1) (Eventually.of_forall hkn) hk_top hkn_zero)

/-- Consistency in probability of the marginal extremal variance and standard deviation estimators
`estExtremalVarFst`, `estExtremalVarSnd`, `estExtremalStdFst`, and `estExtremalStdSnd`. -/
theorem theorem_cs_marginal_vars {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → H} {X₀ Y₀ : Ω → H}
    (hXY₀ : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) P)
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_law : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω)))
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X₀ ω, Y₀ ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1)
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
        (fun m ω ↦ estExtremalVarFst (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
        atTop (fun _ ↦ extremalVarFst μ) ∧
      TendstoInMeasure P
        (fun m ω ↦ estExtremalVarSnd (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
        atTop (fun _ ↦ extremalVarSnd μ) ∧
      TendstoInMeasure P
        (fun m ω ↦ estExtremalStdFst (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
        atTop (fun _ ↦ extremalStdFst μ) ∧
      TendstoInMeasure P
        (fun m ω ↦ estExtremalStdSnd (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
        atTop (fun _ ↦ extremalStdSnd μ) := by
  have hvar1 : TendstoInMeasure P
      (fun m ω ↦ estExtremalVarFst (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
      atTop (fun _ ↦ extremalVarFst μ) := by
    have hbd : ∃ C ≥ 0, ∀ p : H × H, |‖p.1‖ ^ 2| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2⟩
    simpa only [estExtremalVarFst_eq_selfNormalizedQuad, extremalVarFst_def] using
      theorem_cs_of_quadratic hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hμ1 hk1 hkn hk_top
        hkn_zero (by fun_prop : Continuous fun p : H × H ↦ ‖p.1‖ ^ 2)
        (fun t ht p ↦ by simp [Prod.smul_fst, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]) hbd
  have hvar2 : TendstoInMeasure P
      (fun m ω ↦ estExtremalVarSnd (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
      atTop (fun _ ↦ extremalVarSnd μ) := by
    have hbd : ∃ C ≥ 0, ∀ p : H × H, |‖p.2‖ ^ 2| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2⟩
    simpa only [estExtremalVarSnd_eq_selfNormalizedQuad, extremalVarSnd_def] using
      theorem_cs_of_quadratic hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hμ1 hk1 hkn hk_top
        hkn_zero (by fun_prop : Continuous fun p : H × H ↦ ‖p.2‖ ^ 2)
        (fun t ht p ↦ by simp [Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]) hbd
  have hstd1 : TendstoInMeasure P
      (fun m ω ↦ estExtremalStdFst (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
      atTop (fun _ ↦ extremalStdFst μ) := by
    simpa only [estExtremalStdFst_def, extremalStdFst_def] using
      tendstoInMeasure_sqrt_nonneg (fun m ω ↦ estExtremalVarFst_nonneg _ _ _ _ _ _)
        (extremalVarFst_nonneg μ) hvar1
  have hstd2 : TendstoInMeasure P
      (fun m ω ↦ estExtremalStdSnd (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
      atTop (fun _ ↦ extremalStdSnd μ) := by
    simpa only [estExtremalStdSnd_def, extremalStdSnd_def] using
      tendstoInMeasure_sqrt_nonneg (fun m ω ↦ estExtremalVarSnd_nonneg _ _ _ _ _ _)
        (extremalVarSnd_nonneg μ) hvar2
  exact ⟨hvar1, hvar2, hstd1, hstd2⟩

/-- **Corollary `c:cs` (`ecc.tex:569-574`)**: under positive marginal extremal variances
`0 < extremalVarFst μ` and `0 < extremalVarSnd μ`, the empirical extremal correlation estimator
`estExtremalCorr` converges in probability to `extremalCorr μ` via Slutsky's theorem. -/
theorem corollary_cs {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → H} {X₀ Y₀ : Ω → H}
    (hXY₀ : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) P)
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_law : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω)))
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X₀ ω, Y₀ ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1)
    (hvar1 : 0 < extremalVarFst μ) (hvar2 : 0 < extremalVarSnd μ)
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ estExtremalCorr (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
      atTop (fun _ ↦ extremalCorr μ) := by
  have hcov := theorem_cs hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hμ1 hk1 hkn hk_top hkn_zero
  obtain ⟨_, _, hstd1, hstd2⟩ :=
    theorem_cs_marginal_vars hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hμ1 hk1 hkn hk_top hkn_zero
  have hden_ne : extremalStdFst μ * extremalStdSnd μ ≠ 0 := by
    rw [extremalStdFst_def, extremalStdSnd_def]
    exact (mul_pos (Real.sqrt_pos.mpr hvar1) (Real.sqrt_pos.mpr hvar2)).ne'
  have hdiv : TendstoInMeasure P
      (fun m ω ↦ estExtremalCov (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω) /
        (estExtremalStdFst (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω) *
          estExtremalStdSnd (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω)))
      atTop (fun _ ↦ extremalCorr μ) := by
    rw [extremalCorr_def]
    exact tendstoInMeasure_div_const_limit hcov
      (tendstoInMeasure_mul_const_limit hstd1 hstd2) hden_ne
  let R : ℕ → Ω → ℝ := fun i ω ↦ max ‖X i ω‖ ‖Y i ω‖
  let R₀ : Ω → ℝ := fun ω ↦ max ‖X₀ ω‖ ‖Y₀ ω‖
  have hR₀ : AEMeasurable R₀ P := by simpa only [R₀, ← norm_prod_eq_max] using hXY₀.norm
  have hR_meas : ∀ i, AEMeasurable (R i) P := fun i ↦ by
    simpa only [R, ← norm_prod_eq_max] using (hXY_meas i).norm
  have hR_indep : iIndepFun R P :=
    hXY_indep.comp (fun _ (p : H × H) ↦ max ‖p.1‖ ‖p.2‖)
      (fun _ ↦ ((continuous_norm.comp continuous_fst).max
        (continuous_norm.comp continuous_snd)).measurable)
  have hR_law : ∀ i, P.map (R i) = P.map R₀ :=
    fun i ↦ map_comp_eq_of_map_eq (hXY_meas i) hXY₀ (hXY_law i)
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)).measurable
  have hRV_norm : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α) := by
    simpa only [R₀, ← norm_prod_eq_max] using
      hAlong.isRegularlyVarying.norm_isRegularlyVarying hXY₀
  let bq : ℕ → ℝ := fun m ↦ tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ))
  let Rk : ℕ → Ω → ℝ := fun m ω ↦
    topKthOrderStat (k m) (hk1 m) (hkn m) (fun i : Fin (n m) ↦ R i ω)
  have hb_top : Tendsto bq atTop atTop := (tailQuantile_nk_spec hR₀ hRV_norm
    (Eventually.of_forall hk1) (Eventually.of_forall hkn) hkn_zero).1
  have hRk_div : TendstoInMeasure P (fun m ω ↦ Rk m ω / bq m) atTop (fun _ ↦ 1) :=
    lemma_R_part_iii hR₀ hR_meas hR_indep hR_law (by linarith) hRV_norm hk1 hkn hk_top hkn_zero
  let E : ℕ → Set Ω := fun m ↦ {ω | 1 / 2 ≤ dist (Rk m ω / bq m) 1}
  refine tendstoInMeasure_congr_event hdiv
    ((tendstoInMeasure_iff_measureReal_dist.mp hRk_div) (1 / 2) (by norm_num)) ?_
  filter_upwards [hb_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hbm ω hω
  simp only [not_le, Real.dist_eq, abs_lt] at hω
  have h1 : 1 / 2 < Rk m ω / bq m := by linarith [hω.1]
  have hRk_pos : 0 < Rk m ω :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hbm).trans ((lt_div_iff₀ hbm).mp h1)
  exact estExtremalCorr_eq_div (k m) (n m) (hk1 m) (hkn m) _ _ hRk_pos

/-- **Corollary `c:cs` (non-degenerate marginal form)**: under `marginalFstMeasure μ ≠ 0` and
`marginalSndMeasure μ ≠ 0`, `estExtremalCorr` converges in probability to `extremalCorr μ`. -/
theorem corollary_cs_of_marginal {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → H} {X₀ Y₀ : Ω → H}
    (hXY₀ : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) P)
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_law : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X₀ ω, Y₀ ω)))
    {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X₀ ω, Y₀ ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1)
    (hmarg1 : marginalFstMeasure μ ≠ 0) (hmarg2 : marginalSndMeasure μ ≠ 0)
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ estExtremalCorr (k m) (n m) (hk1 m) (hkn m) (fun i ↦ X i ω) (fun i ↦ Y i ω))
      atTop (fun _ ↦ extremalCorr μ) :=
  corollary_cs hXY₀ hXY_meas hXY_indep hXY_law hα hAlong hμ1
    (extremalVarFst_pos_of_marginal hα hAlong.isFiniteAwayFromZero_limit
      hAlong.isHomogeneousAwayFromZero_limit hmarg1)
    (extremalVarSnd_pos_of_marginal hα hAlong.isFiniteAwayFromZero_limit
      hAlong.isHomogeneousAwayFromZero_limit hmarg2)
    hk1 hkn hk_top hkn_zero

/-- Concrete `L^2([0, 1])` joint-hypothesis witness for `theorem_cs` and `corollary_cs`, using an
i.i.d. sequence drawn from the `sim1` Gaussian–Pareto law (`α = 3`, `ρ = 1 / 2`) with `k m = m + 1`
and `n m = (m + 1) ^ 2`. -/
theorem corollary_cs_concrete_L2_witness :
    let H := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let _ : MeasurableSpace H := borel H
    let P₀ : Measure (ℝ × ℝ × (Fin 3 → ℝ)) :=
      (symmParetoMeasure 3).prod
        ((symmParetoMeasure 3).prod (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (1 / 2)))
    let P : Measure (ℕ → ℝ × ℝ × (Fin 3 → ℝ)) := Measure.infinitePi (fun _ : ℕ ↦ P₀)
    let φ₁ : H := sinBasisLp 0
    let φ₂ : H := sinBasisLp 1
    let φ₃ : H := sinBasisLp 2
    let X : ℕ → (ℕ → ℝ × ℝ × (Fin 3 → ℝ)) → H := fun i ω ↦
      sim1X φ₁ φ₂ φ₃ Prod.fst (fun x ↦ x.2.2 0) (fun x ↦ x.2.2 1) (ω i)
    let Y : ℕ → (ℕ → ℝ × ℝ × (Fin 3 → ℝ)) → H := fun i ω ↦
      sim1Y φ₁ φ₂ φ₃ (1 / 2) Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2 2) (ω i)
    let hρ : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    let μ : Measure (H × H) :=
      sim1ExponentMeasure φ₁ φ₂ (orthonormal_sinBasisLp.norm_eq_one 0)
        (orthonormal_sinBasisLp.norm_eq_one 1) hρ 3 (1 / 2) (1 / 2)
    let hk1 : ∀ m, 1 ≤ m + 1 := fun m ↦ Nat.succ_le_succ (Nat.zero_le m)
    let hkn : ∀ m, m + 1 ≤ (m + 1) ^ 2 := fun m ↦ by nlinarith
    IsProbabilityMeasure P ∧ 0 < extremalCov μ ∧ 0 < extremalCorr μ ∧
      TendstoInMeasure P
        (fun m ω ↦ estExtremalCov (m + 1) ((m + 1) ^ 2) (hk1 m) (hkn m)
          (fun i ↦ X i ω) (fun i ↦ Y i ω))
        atTop (fun _ ↦ extremalCov μ) ∧
      TendstoInMeasure P
        (fun m ω ↦ estExtremalCorr (m + 1) ((m + 1) ^ 2) (hk1 m) (hkn m)
          (fun i ↦ X i ω) (fun i ↦ Y i ω))
        atTop (fun _ ↦ extremalCorr μ) := by
  intro H _ P₀ P φ₁ φ₂ φ₃ X Y hρ μ hk1 hkn
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : BorelSpace H := ⟨rfl⟩
  have hα3 : (2 : ℝ) < 3 := by norm_num
  have hα0 : (0 : ℝ) < 3 := by norm_num
  have : IsProbabilityMeasure P₀ := by
    have := isProbabilityMeasure_symmParetoMeasure hα0; infer_instance
  let X₀ : (ℝ × ℝ × (Fin 3 → ℝ)) → H :=
    sim1X φ₁ φ₂ φ₃ Prod.fst (fun x ↦ x.2.2 0) (fun x ↦ x.2.2 1)
  let Y₀ : (ℝ × ℝ × (Fin 3 → ℝ)) → H :=
    sim1Y φ₁ φ₂ φ₃ (1 / 2) Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2 2)
  have hX₀_cont : Continuous X₀ := by
    dsimp only [X₀]; rw [sim1X_def]
    exact ((continuous_fst.smul continuous_const).add
      (((continuous_apply 0).comp continuous_snd.snd).smul continuous_const)).add
      (((continuous_apply 1).comp continuous_snd.snd).smul continuous_const)
  have hY₀_cont : Continuous Y₀ := by
    dsimp only [Y₀]; rw [sim1Y_def]
    exact (((continuous_const.mul continuous_fst).smul continuous_const).add
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).smul continuous_const)).add
      (((continuous_apply 2).comp continuous_snd.snd).smul continuous_const)
  have hXY₀_meas : Measurable (fun x : ℝ × ℝ × (Fin 3 → ℝ) ↦ (X₀ x, Y₀ x)) :=
    (hX₀_cont.prodMk hY₀_cont).measurable
  have hXY_meas : ∀ i : ℕ, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P := fun i ↦
    (hXY₀_meas.comp (measurable_pi_apply i)).aemeasurable
  have hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P₀) (fun _ ↦ hXY₀_meas)
  have hXY_law : ∀ i : ℕ,
      P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)) := fun i ↦ by
    have hmap (j : ℕ) : P.map (fun ω ↦ (X j ω, Y j ω)) = P₀.map (fun x ↦ (X₀ x, Y₀ x)) := by
      change P.map ((fun x ↦ (X₀ x, Y₀ x)) ∘ fun ω ↦ ω j) = _
      rw [← Measure.map_map hXY₀_meas (measurable_pi_apply j),
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) j]
    rw [hmap i, hmap 0]
  obtain ⟨_, _, hrv₀, hcorr_eq⟩ := lemma_sim1_gaussian_witness hα3 hρ
  have hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X 0 ω, Y 0 ω)) 3
      (fun n : ℕ ↦ ((1 + (1 - (1 / 2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) * (n : ℝ)) ^ (3 : ℝ)⁻¹) μ := by
    have hmp : P.map (fun ω : ℕ → ℝ × ℝ × (Fin 3 → ℝ) ↦ ω 0) =
        (symmParetoMeasure 3).prod
          ((symmParetoMeasure 3).prod (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (1 / 2))) :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) 0
    rw [← hmp] at hrv₀
    exact isRegularlyVaryingAlong_of_map (measurable_pi_apply 0).aemeasurable hrv₀
  have h0 := orthonormal_sinBasisLp.norm_eq_one 0
  have h1 := orthonormal_sinBasisLp.norm_eq_one 1
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcs : (0 : ℝ) < 1 / 2 + 1 / 2 := by norm_num
  have _ : IsProbabilityMeasure (sim1AngularMeasure φ₁ φ₂ h0 h1 hρ 3 (1 / 2) (1 / 2)) :=
    isProbabilityMeasure_sim1AngularMeasure φ₁ φ₂ h0 h1 hρ hc hc hcs
  have hμ1 : μ (openAnnulusSet (H × H) 1) = 1 := by
    rw [openAnnulusSet_def]; dsimp only [μ]; rw [sim1ExponentMeasure_def]
    simpa only [ENNReal.ofReal_one] using polarLimitMeasure_norm_gt_one hα0 zero_le_one _
  obtain ⟨hcov_eq, hfst_eq, hsnd_eq⟩ :=
    lemma_sim1_variances φ₁ φ₂ h0 h1 hρ hα3 hc hc hcs
  have h1m : 0 < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
  have hc_pos : 0 < (1 + (1 - (1 / 2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2))⁻¹ :=
    inv_pos.mpr (by positivity)
  have hcov_pos : 0 < extremalCov μ := by rw [hcov_eq]; positivity
  have hvar1 : 0 < extremalVarFst μ := by rw [hfst_eq]; positivity
  have hvar2 : 0 < extremalVarSnd μ := by rw [hsnd_eq]; positivity
  have hcorr_pos : 0 < extremalCorr μ := by rw [hcorr_eq]; positivity
  have hk_top : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hkn_zero : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hinv.congr fun m ↦ ?_
    push_cast; rw [sq, div_mul_eq_div_div, div_self (by positivity : (m : ℝ) + 1 ≠ 0), one_div]
  exact ⟨inferInstance, hcov_pos, hcorr_pos,
    theorem_cs (hXY_meas 0) hXY_meas hXY_indep hXY_law hα3 hAlong hμ1 hk1 hkn hk_top hkn_zero,
    corollary_cs (hXY_meas 0) hXY_meas hXY_indep hXY_law hα3 hAlong hμ1 hvar1 hvar2 hk1 hkn
      hk_top hkn_zero⟩

end PropositionHatAndConsistency


end Papers.arxiv_2405_17318

end
end
