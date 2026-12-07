module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v2),
   https://arxiv.org/abs/2406.03072v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03072.GradientFlow2D

/-!
# 2D Gradient-Flow Basins of Attraction, Gaussian Initialization, and Data-Agnostic Convergence

This module formalizes, under standard Lean axioms, the exact global basin-of-attraction partitions
for the 2D canonical transformer gradient flow `IsGradientFlow2D` on `EuclideanSpace ℝ (Fin 2)` in
both the high-switching (`1 < p + q`) and low-switching (`p + q < 1`) Markov regimes (`p, q ∈
(0, 1)`, `1 ≤ N`), the opposite small-variance isotropic Gaussian `N(0, σ ^ 2 I_2)` concentration
laws as `σ → 0⁺`, and the data-agnostic initialization region `initCommonGlobalMin` above the
saddle asymptote in `{w < 0}` guaranteeing global-minimum convergence for every `p + q ≠ 1`.

## Main declarations

- `initLocalMinHigh`, `initSaddleHigh`, `initLocalMaxHigh`, `initGlobalMinHigh`,
  `union_basins_high`: the four pairwise-disjoint initialization basins partitioning `ℝ²` in the
  high-switching regime `1 < p + q`.
- `mem_thetaLocalMinSet_lim_iff_initLocalMinHigh`, `mem_thetaSaddleSet_lim_iff_initSaddleHigh`,
  `mem_thetaLocalMaxSet_lim_iff_initLocalMaxHigh`, `mem_thetaGlobalSet_lim_iff_initGlobalMinHigh`,
  `lim_eq_zero_of_mem_yAxis2D_highswitch`, `gf_highswitch`: exact necessary and sufficient basin
  classifications and main convergence theorem for `1 < p + q`.
- `initLocalMinHigh_mem_nhds_zero`, `tendsto_isotropicGaussian_initLocalMinHigh`,
  `tendsto_isotropicGaussian_converges_localMin_highswitch`: small-variance Gaussian initialization
  concentration on bad local minima when `1 < p + q`.
- `initLocalMinLow`, `initSaddleLow`, `initLocalMaxLow`, `initGlobalMinLow`, `union_basins_low`:
  the four pairwise-disjoint initialization basins partitioning `ℝ²` in the low-switching regime
  `p + q < 1`.
- `mem_thetaLocalMinSet_lim_iff_initLocalMinLow`, `mem_thetaSaddleSet_lim_iff_initSaddleLow`,
  `mem_thetaLocalMaxSet_lim_iff_initLocalMaxLow`, `mem_thetaGlobalSet_lim_iff_initGlobalMinLow`,
  `gf_lowswitch`: exact necessary and sufficient basin classifications and main convergence theorem
  for `p + q < 1`.
- `tendsto_isotropicGaussian_initGlobalMinLow`,
  `tendsto_isotropicGaussian_converges_globalMin_lowswitch`: small-variance Gaussian initialization
  concentration on global minima when `p + q < 1`.
- `initCommonGlobalMin`, `initCommonGlobalMin_subset_initGlobalMinHigh`,
  `initCommonGlobalMin_subset_initGlobalMinLow`, `converges_globalMin_of_mem_initCommonGlobalMin`,
  `gradientFlow2DBasins_nonvacuity_witness`: data-agnostic global-minimum initialization region for
  all `p + q ≠ 1` and concrete non-vacuity witnesses across all basins and regimes.

## Source correspondence

- `arXiv:2406.03072v2`, `learning_dynamics.tex` (`\label{thm:gf_highswitch}`,
  `\calI_{\mathrm{common}}` at line 69).
- `arXiv:2406.03072v2`, `gf_analysis.tex` (`\label{thm:gf_highswitch}` proof at lines 68-163,
  `\label{thm:gf_lowswitch}` and proof at lines 168-197).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_03072

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace InnerProductSpace

/-! ### Private algebraic, barrier, and critical-set helpers -/

section PrivateBasinHelpers

private lemma neg_one_div_sqrt_two_lt_zero' : (-1 / Real.sqrt 2 : ℝ) < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

private lemma neg_one_div_sqrt_two_lt_neg_quarter : (-1 / Real.sqrt 2 : ℝ) < -1 / 4 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 4 := by
    calc Real.sqrt 2 < Real.sqrt (4 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hquarter : (1 / 4 : ℝ) < 1 / Real.sqrt 2 :=
    one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  rw [neg_div, neg_div]
  linarith

private lemma neg_one_lt_neg_one_div_sqrt_two : (-1 : ℝ) < -1 / Real.sqrt 2 := by
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv : (1 / Real.sqrt 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr hsqrt_gt
  rw [neg_div]
  linarith

private lemma strictMono_one_add_two_mul_abs :
    StrictMono (fun w : ℝ ↦ 1 + 2 * w * |w|) := by
  intro a b hab
  have hmul : a * |a| < b * |b| := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      nlinarith
    · rw [abs_of_nonpos ha, abs_of_pos hb]
      nlinarith [sq_nonneg a, sq_nonneg b]
    · exact absurd (ha.trans hab) (not_lt.mpr hb)
    · rw [abs_of_pos ha, abs_of_pos hb]
      nlinarith
  linarith

private lemma one_add_two_mul_abs_saddle :
    1 + 2 * (-1 / Real.sqrt 2 : ℝ) * |-1 / Real.sqrt 2| = 0 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [abs_of_neg neg_one_div_sqrt_two_lt_zero']
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hsqrt_pos.ne']
  linarith

private lemma one_add_two_mul_abs_pos_iff (w : ℝ) :
    0 < 1 + 2 * w * |w| ↔ -1 / Real.sqrt 2 < w := by
  rw [← one_add_two_mul_abs_saddle]
  exact strictMono_one_add_two_mul_abs.lt_iff_lt

private lemma one_add_two_mul_abs_neg_iff (w : ℝ) :
    1 + 2 * w * |w| < 0 ↔ w < -1 / Real.sqrt 2 := by
  rw [← one_add_two_mul_abs_saddle]
  exact strictMono_one_add_two_mul_abs.lt_iff_lt

private lemma eStar_pos_of_lt_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) : 0 < eStar p q := by
  rw [eStar_def]
  exact Real.log_pos ((one_lt_div (mul_pos hp.1 hq.1)).mpr (by nlinarith))

private lemma eStar_neg_of_one_lt {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) : eStar p q < 0 := by
  rw [eStar_def]
  exact Real.log_neg (div_pos (mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2))
    (mul_pos hp.1 hq.1)) ((div_lt_one (mul_pos hp.1 hq.1)).mpr (by nlinarith))

private lemma phi_lt_marginalEntropy_of_neg {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {S : ℝ}
    (hle : eStar p q ≤ S) (hneg : S < 0) :
    phi p q S < marginalEntropy p q := by
  have he_neg : eStar p q < 0 := eStar_neg_of_one_lt hp hq hpq
  rcases eq_or_lt_of_le hle with rfl | hgt
  · rw [phi_eStar_eq_entropyRate hp hq]
    exact entropyRate_lt_marginalEntropy hp hq (by linarith)
  · rw [← phi_zero_eq_marginalEntropy hp hq]
    let a : ℝ := S / eStar p q
    have ha0 : 0 < a := div_pos_of_neg_of_neg hneg he_neg
    have ha1 : a < 1 := by
      have h1 : (-S) / (-eStar p q) < 1 :=
        (div_lt_one (neg_pos.mpr he_neg)).mpr (by linarith)
      rwa [neg_div_neg_eq] at h1
    have hconv := (strictConvexOn_phi hp hq).2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (eStar p q)) he_neg.ne' (sub_pos.mpr ha1) ha0 (by ring)
    have hcomb : (1 - a) • (0 : ℝ) + a • eStar p q = S := by
      simp only [smul_eq_mul, mul_zero, zero_add, a]
      exact div_mul_cancel₀ S he_neg.ne
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hmin : phi p q (eStar p q) ≤ phi p q 0 := isMinOn_phi_eStar hp hq (Set.mem_univ 0)
    nlinarith

private lemma phi_lt_marginalEntropy_of_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) {S : ℝ}
    (hpos : 0 < S) (hle : S ≤ eStar p q) :
    phi p q S < marginalEntropy p q := by
  have he_pos : 0 < eStar p q := eStar_pos_of_lt_one hp hq hpq
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [phi_eStar_eq_entropyRate hp hq]
    exact entropyRate_lt_marginalEntropy hp hq (by linarith)
  · rw [← phi_zero_eq_marginalEntropy hp hq]
    let a : ℝ := S / eStar p q
    have ha0 : 0 < a := div_pos hpos he_pos
    have ha1 : a < 1 := (div_lt_one he_pos).mpr hlt
    have hconv := (strictConvexOn_phi hp hq).2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (eStar p q)) he_pos.ne (sub_pos.mpr ha1) ha0 (by ring)
    have hcomb : (1 - a) • (0 : ℝ) + a • eStar p q = S := by
      simp only [smul_eq_mul, mul_zero, zero_add, a]
      exact div_mul_cancel₀ S he_pos.ne'
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hmin : phi p q (eStar p q) ≤ phi p q 0 := isMinOn_phi_eStar hp hq (Set.mem_univ 0)
    nlinarith

private lemma mem_thetaSaddleSet_iff_eq_vec (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ thetaSaddleSet p q ↔ θ = !₂[0, -1 / Real.sqrt 2] := by
  rw [mem_thetaSaddleSet_iff]
  constructor
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    exact ⟨rfl, rfl⟩

private lemma mem_thetaLocalMaxSet_high_iff {p q : ℝ} (hpq : 1 < p + q)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ thetaLocalMaxSet p q ↔ θ 0 = 0 ∧ θ 1 < -1 / Real.sqrt 2 := by
  rw [mem_thetaLocalMaxSet_iff, ← one_add_two_mul_abs_neg_iff]
  exact and_congr_right' ⟨fun h ↦ neg_of_mul_neg_right h (by linarith),
    fun h ↦ mul_neg_of_pos_of_neg (by linarith) h⟩

private lemma mem_thetaLocalMaxSet_low_iff {p q : ℝ} (hpq : p + q < 1)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ thetaLocalMaxSet p q ↔ θ 0 = 0 ∧ -1 / Real.sqrt 2 < θ 1 := by
  rw [mem_thetaLocalMaxSet_iff, ← one_add_two_mul_abs_pos_iff]
  exact and_congr_right' ⟨fun h ↦ pos_of_mul_neg_right h (by linarith),
    fun h ↦ mul_neg_of_neg_of_pos (by linarith) h⟩

private lemma coord0_ne_and_coord1_lt_of_mem_thetaGlobalSet_high {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaGlobalSet p q) :
    θ 0 ≠ 0 ∧ θ 1 < -1 / Real.sqrt 2 := by
  rw [mem_thetaGlobalSet_iff, ← eStar_def] at hθ
  have he_neg : eStar p q < 0 := eStar_neg_of_one_lt hp hq hpq
  rw [← hθ] at he_neg
  have he0 : θ 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_mul] at he_neg
    exact lt_irrefl 0 he_neg
  have h1w : 1 + 2 * θ 1 * |θ 1| < 0 :=
    neg_of_mul_neg_right he_neg (sq_nonneg (θ 0))
  exact ⟨he0, (one_add_two_mul_abs_neg_iff (θ 1)).mp h1w⟩

private lemma coord0_ne_and_coord1_gt_of_mem_thetaGlobalSet_low {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaGlobalSet p q) :
    θ 0 ≠ 0 ∧ -1 / Real.sqrt 2 < θ 1 := by
  rw [mem_thetaGlobalSet_iff, ← eStar_def] at hθ
  have he_pos : 0 < eStar p q := eStar_pos_of_lt_one hp hq hpq
  rw [← hθ] at he_pos
  have he0 : θ 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_mul] at he_pos
    exact lt_irrefl 0 he_pos
  have h1w : 0 < 1 + 2 * θ 1 * |θ 1| :=
    pos_of_mul_pos_right he_pos (sq_nonneg (θ 0))
  exact ⟨he0, (one_add_two_mul_abs_pos_iff (θ 1)).mp h1w⟩

private lemma disjoint_critical_sets {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) :
    Disjoint (thetaLocalMinSet p q) (thetaSaddleSet p q) ∧
      Disjoint (thetaLocalMinSet p q) (thetaLocalMaxSet p q) ∧
      Disjoint (thetaLocalMinSet p q) (thetaGlobalSet p q) ∧
      Disjoint (thetaSaddleSet p q) (thetaLocalMaxSet p q) ∧
      Disjoint (thetaSaddleSet p q) (thetaGlobalSet p q) ∧
      Disjoint (thetaLocalMaxSet p q) (thetaGlobalSet p q) := by
  have he_ne : eStar p q ≠ 0 := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact (eStar_pos_of_lt_one hp hq h).ne'
    · exact (eStar_neg_of_one_lt hp hq h).ne
  have hglob_ne0 : ∀ θ ∈ thetaGlobalSet p q, θ 0 ≠ 0 := fun θ hθ h0 ↦ by
    rw [mem_thetaGlobalSet_iff, ← eStar_def, h0, zero_pow two_ne_zero, zero_mul] at hθ
    exact he_ne hθ.symm
  refine ⟨Set.disjoint_left.mpr fun θ h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun θ h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun θ h1 h2 ↦ hglob_ne0 θ h2 h1.1,
    Set.disjoint_left.mpr fun θ h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun θ h1 h2 ↦ hglob_ne0 θ h2 h1.1,
    Set.disjoint_left.mpr fun θ h1 h2 ↦ hglob_ne0 θ h2 h1.1⟩
  · have h := h1.2
    rw [h2.2, one_add_two_mul_abs_saddle, mul_zero] at h
    exact lt_irrefl 0 h
  · exact not_lt_of_gt h1.2 h2.2
  · have h := h2.2
    rw [h1.2, one_add_two_mul_abs_saddle, mul_zero] at h
    exact lt_irrefl 0 h

private lemma four_way_iff_of_forward {α : Type*} {I₁ I₂ I₃ I₄ C₁ C₂ C₃ C₄ : Set α}
    (huniv : I₁ ∪ I₂ ∪ I₃ ∪ I₄ = Set.univ)
    (hd12 : Disjoint C₁ C₂) (hd13 : Disjoint C₁ C₃) (hd14 : Disjoint C₁ C₄)
    (hd23 : Disjoint C₂ C₃) (hd24 : Disjoint C₂ C₄) (hd34 : Disjoint C₃ C₄)
    {x y : α}
    (hf1 : x ∈ I₁ → y ∈ C₁) (hf2 : x ∈ I₂ → y ∈ C₂)
    (hf3 : x ∈ I₃ → y ∈ C₃) (hf4 : x ∈ I₄ → y ∈ C₄) :
    (x ∈ I₁ ↔ y ∈ C₁) ∧ (x ∈ I₂ ↔ y ∈ C₂) ∧ (x ∈ I₃ ↔ y ∈ C₃) ∧ (x ∈ I₄ ↔ y ∈ C₄) := by
  have hx : x ∈ I₁ ∪ I₂ ∪ I₃ ∪ I₄ := huniv.symm ▸ Set.mem_univ x
  refine ⟨⟨hf1, fun hy ↦ ?_⟩, ⟨hf2, fun hy ↦ ?_⟩, ⟨hf3, fun hy ↦ ?_⟩, ⟨hf4, fun hy ↦ ?_⟩⟩
  · rcases hx with ((h | h) | h) | h
    · exact h
    · exact absurd (hf2 h) (Set.disjoint_left.mp hd12 hy)
    · exact absurd (hf3 h) (Set.disjoint_left.mp hd13 hy)
    · exact absurd (hf4 h) (Set.disjoint_left.mp hd14 hy)
  · rcases hx with ((h | h) | h) | h
    · exact absurd (hf1 h) (Set.disjoint_right.mp hd12 hy)
    · exact h
    · exact absurd (hf3 h) (Set.disjoint_left.mp hd23 hy)
    · exact absurd (hf4 h) (Set.disjoint_left.mp hd24 hy)
  · rcases hx with ((h | h) | h) | h
    · exact absurd (hf1 h) (Set.disjoint_right.mp hd13 hy)
    · exact absurd (hf2 h) (Set.disjoint_right.mp hd23 hy)
    · exact h
    · exact absurd (hf4 h) (Set.disjoint_left.mp hd34 hy)
  · rcases hx with ((h | h) | h) | h
    · exact absurd (hf1 h) (Set.disjoint_right.mp hd14 hy)
    · exact absurd (hf2 h) (Set.disjoint_right.mp hd24 hy)
    · exact absurd (hf3 h) (Set.disjoint_right.mp hd34 hy)
    · exact h

private lemma eq_init_of_isGradientFlow2D_of_hasGradientAt_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ₀)
    (hlim : Tendsto θ atTop (𝓝 θ_lim)) :
    θ_lim = θ₀ := by
  have hconst_gf : IsGradientFlow2D p q hp hq N θ₀ (fun _ ↦ θ₀) := by
    refine ⟨rfl, fun t _ ↦ ?_⟩
    rw [hgrad.gradient, neg_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) θ₀
  obtain ⟨γ, _, huniq⟩ := existsUnique_gradientFlow2D hp hq hN θ₀
  have hθ_eq : ∀ t ≥ (0 : ℝ), θ t = θ₀ := fun t ht ↦
    (huniq θ hθ ht).trans (huniq (fun _ ↦ θ₀) hconst_gf ht).symm
  have htend0 : Tendsto θ atTop (𝓝 θ₀) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hθ_eq t ht).symm)
  exact tendsto_nhds_unique hlim htend0

private lemma canonicalLoss_lim_le_init {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim)) :
    canonicalLoss p q hp hq N θ_lim ≤ canonicalLoss p q hp hq N θ₀ := by
  have hcont : Continuous (canonicalLoss p q hp hq N) :=
    (differentiable_canonicalLoss hp hq hN).continuous
  exact le_of_tendsto (hcont.tendsto θ_lim |>.comp hlim)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      canonicalLoss_le_init_of_isGradientFlow2D hp hq hN hθ ht)

private lemma mem_thetaGlobalSet_of_init_scalar_neg {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim)
    (hS : θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|) < 0) :
    θ_lim ∈ thetaGlobalSet p q := by
  have hcrit : θ_lim ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
      thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
    rw [← setOf_hasGradientAt_canonicalLoss hp hq (by linarith) hN]
    exact hgrad
  rcases le_or_gt (eStar p q) (θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|)) with hge | hlt
  · have hlt_loss : canonicalLoss p q hp hq N θ_lim < marginalEntropy p q := by
      refine (canonicalLoss_lim_le_init hp hq hN hθ hlim).trans_lt ?_
      rw [canonicalLoss_eq_phi hp hq hN θ₀]
      exact phi_lt_marginalEntropy_of_neg hp hq hpq hge hS
    rcases hcrit with ((h | h) | h) | h
    · exact h
    · rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMinSet hp hq hN h] at hlt_loss
      exact absurd hlt_loss (lt_irrefl _)
    · rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMaxSet hp hq hN h] at hlt_loss
      exact absurd hlt_loss (lt_irrefl _)
    · rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaSaddleSet hp hq hN h] at hlt_loss
      exact absurd hlt_loss (lt_irrefl _)
  · have hcS : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
        v 0 ^ 2 * (1 + 2 * v 1 * |v 1|)) :=
      ((PiLp.continuous_apply 2 _ 0).pow 2).mul
        (continuous_const.add ((continuous_const.mul (PiLp.continuous_apply 2 _ 1)).mul
          (PiLp.continuous_apply 2 _ 1).abs))
    have hSlim : θ_lim 0 ^ 2 * (1 + 2 * θ_lim 1 * |θ_lim 1|) ≤ eStar p q :=
      le_of_tendsto (hcS.tendsto θ_lim |>.comp hlim)
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
          effectiveScalar_le_eStar_of_isGradientFlow2D hp hq hN hθ hlt.le ht)
    have hSlim_neg : θ_lim 0 ^ 2 * (1 + 2 * θ_lim 1 * |θ_lim 1|) < 0 :=
      hSlim.trans_lt (eStar_neg_of_one_lt hp hq hpq)
    have he0 : θ_lim 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, zero_mul] at hSlim_neg
      exact lt_irrefl 0 hSlim_neg
    rcases hcrit with ((h | h) | h) | h
    · exact h
    · exact absurd h.1 he0
    · exact absurd h.1 he0
    · exact absurd h.1 he0

private lemma mem_thetaGlobalSet_of_init_scalar_pos {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim)
    (hS : 0 < θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|)) :
    θ_lim ∈ thetaGlobalSet p q := by
  have hcrit : θ_lim ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
      thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
    rw [← setOf_hasGradientAt_canonicalLoss hp hq (by linarith) hN]
    exact hgrad
  rcases le_or_gt (θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|)) (eStar p q) with hle | hgt
  · have hlt_loss : canonicalLoss p q hp hq N θ_lim < marginalEntropy p q := by
      refine (canonicalLoss_lim_le_init hp hq hN hθ hlim).trans_lt ?_
      rw [canonicalLoss_eq_phi hp hq hN θ₀]
      exact phi_lt_marginalEntropy_of_pos hp hq hpq hS hle
    rcases hcrit with ((h | h) | h) | h
    · exact h
    · rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMinSet hp hq hN h] at hlt_loss
      exact absurd hlt_loss (lt_irrefl _)
    · rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMaxSet hp hq hN h] at hlt_loss
      exact absurd hlt_loss (lt_irrefl _)
    · rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaSaddleSet hp hq hN h] at hlt_loss
      exact absurd hlt_loss (lt_irrefl _)
  · have hcS : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
        v 0 ^ 2 * (1 + 2 * v 1 * |v 1|)) :=
      ((PiLp.continuous_apply 2 _ 0).pow 2).mul
        (continuous_const.add ((continuous_const.mul (PiLp.continuous_apply 2 _ 1)).mul
          (PiLp.continuous_apply 2 _ 1).abs))
    have hSlim : eStar p q ≤ θ_lim 0 ^ 2 * (1 + 2 * θ_lim 1 * |θ_lim 1|) :=
      ge_of_tendsto (hcS.tendsto θ_lim |>.comp hlim)
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
          eStar_le_effectiveScalar_of_isGradientFlow2D hp hq hN hθ hgt.le ht)
    have hSlim_pos : 0 < θ_lim 0 ^ 2 * (1 + 2 * θ_lim 1 * |θ_lim 1|) :=
      (eStar_pos_of_lt_one hp hq hpq).trans_le hSlim
    have he0 : θ_lim 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, zero_mul] at hSlim_pos
      exact lt_irrefl 0 hSlim_pos
    rcases hcrit with ((h | h) | h) | h
    · exact h
    · exact absurd h.1 he0
    · exact absurd h.1 he0
    · exact absurd h.1 he0

private lemma mem_thetaGlobalSet_of_energy_gt_saddle {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim)
    (hw0 : θ₀ 1 < 0) (hE : energySaddle < flowEnergy2D (θ₀ 0) (θ₀ 1)) :
    θ_lim ∈ thetaGlobalSet p q := by
  have hnot_y : θ₀ ∉ yAxis2D := hw0.ne
  obtain ⟨hlim_not_y, hElim⟩ := flowEnergy2D_lim_of_not_mem_yAxis2D hp hq hN hθ hnot_y hlim
  have hw_lim_le : θ_lim 1 ≤ 0 :=
    le_of_tendsto ((PiLp.continuous_apply 2 _ 1).tendsto θ_lim |>.comp hlim)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
        (coord1_neg_of_isGradientFlow2D hp hq hN hθ hw0 ht).le)
  have hw_lim_neg : θ_lim 1 < 0 := lt_of_le_of_ne hw_lim_le hlim_not_y
  have he_lim_ne : θ_lim 0 ≠ 0 := fun h0 ↦ by
    rw [← hElim, h0, ← xAxisEnergy_def] at hE
    exact not_lt_of_ge (xAxisEnergy_le_energySaddle hw_lim_neg) hE
  have hcrit : θ_lim ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
      thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
    rw [← setOf_hasGradientAt_canonicalLoss hp hq hpq hN]
    exact hgrad
  rcases hcrit with ((h | h) | h) | h
  · exact h
  · exact absurd h.1 he_lim_ne
  · exact absurd h.1 he_lim_ne
  · exact absurd h.1 he_lim_ne

private lemma coord1_ne_saddle_of_barrier {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hw0 : θ₀ 1 < 0)
    (hbar : flowEnergy2D (θ₀ 0) (θ₀ 1) < energySaddle ∨
      (flowEnergy2D (θ₀ 0) (θ₀ 1) = energySaddle ∧ θ₀ 0 ≠ 0))
    {t : ℝ} (ht : 0 ≤ t) :
    θ t 1 ≠ -1 / Real.sqrt 2 := by
  intro htsad
  have hfe := flowEnergy2D_eq_init_of_isGradientFlow2D hp hq hN hθ hw0.ne ht
  rw [htsad, flowEnergy2D_eq_sq_add_xAxisEnergy, xAxisEnergy_saddle] at hfe
  rcases hbar with hlt | ⟨heq, he0⟩
  · linarith [sq_nonneg (θ t 0)]
  · have ht0_ne : θ t 0 ≠ 0 := not_mem_xAxis2D_of_isGradientFlow2D hp hq hN hθ he0 ht
    have hpos : 0 < θ t 0 ^ 2 := sq_pos_of_ne_zero ht0_ne
    linarith

private lemma coord1_lim_ge_saddle_of_gt {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hw0 : θ₀ 1 ∈ Set.Ioo (-1 / Real.sqrt 2) 0)
    (hbar : flowEnergy2D (θ₀ 0) (θ₀ 1) < energySaddle ∨
      (flowEnergy2D (θ₀ 0) (θ₀ 1) = energySaddle ∧ θ₀ 0 ≠ 0)) :
    -1 / Real.sqrt 2 ≤ θ_lim 1 ∧ θ_lim 1 < 0 ∧
      flowEnergy2D (θ_lim 0) (θ_lim 1) = flowEnergy2D (θ₀ 0) (θ₀ 1) := by
  have hw_gt : ∀ t ≥ (0 : ℝ), -1 / Real.sqrt 2 < θ t 1 := fun t ht ↦ by
    by_contra hle
    push Not at hle
    have hne := coord1_ne_saddle_of_barrier hp hq hN hθ hw0.2 hbar ht
    have hlt : θ t 1 < -1 / Real.sqrt 2 := lt_of_le_of_ne hle hne
    have hcont : ContinuousOn (fun s ↦ θ s 1) (Set.Icc 0 t) :=
      ((PiLp.continuous_apply 2 _ 1).comp_continuousOn (continuousOn_of_isGradientFlow2D hθ)).mono
        Set.Icc_subset_Ici_self
    obtain ⟨s, hs, hws⟩ := intermediate_value_Icc' ht hcont ⟨hlt.le, hθ.1.symm ▸ hw0.1.le⟩
    exact coord1_ne_saddle_of_barrier hp hq hN hθ hw0.2 hbar hs.1 hws
  obtain ⟨hlim_not_y, hElim⟩ := flowEnergy2D_lim_of_not_mem_yAxis2D hp hq hN hθ hw0.2.ne hlim
  have hw_lim_ge : -1 / Real.sqrt 2 ≤ θ_lim 1 :=
    ge_of_tendsto ((PiLp.continuous_apply 2 _ 1).tendsto θ_lim |>.comp hlim)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hw_gt _ ht).le)
  have hw_lim_le0 : θ_lim 1 ≤ 0 :=
    le_of_tendsto ((PiLp.continuous_apply 2 _ 1).tendsto θ_lim |>.comp hlim)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
        (coord1_neg_of_isGradientFlow2D hp hq hN hθ hw0.2 ht).le)
  exact ⟨hw_lim_ge, lt_of_le_of_ne hw_lim_le0 hlim_not_y, hElim⟩

private lemma coord1_lim_le_saddle_of_lt {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hw0 : θ₀ 1 < -1 / Real.sqrt 2)
    (hbar : flowEnergy2D (θ₀ 0) (θ₀ 1) < energySaddle ∨
      (flowEnergy2D (θ₀ 0) (θ₀ 1) = energySaddle ∧ θ₀ 0 ≠ 0)) :
    θ_lim 1 ≤ -1 / Real.sqrt 2 ∧
      flowEnergy2D (θ_lim 0) (θ_lim 1) = flowEnergy2D (θ₀ 0) (θ₀ 1) := by
  have hw0_neg : θ₀ 1 < 0 := hw0.trans neg_one_div_sqrt_two_lt_zero'
  have hw_lt : ∀ t ≥ (0 : ℝ), θ t 1 < -1 / Real.sqrt 2 := fun t ht ↦ by
    by_contra hge
    push Not at hge
    have hne := coord1_ne_saddle_of_barrier hp hq hN hθ hw0_neg hbar ht
    have hgt : -1 / Real.sqrt 2 < θ t 1 := lt_of_le_of_ne hge hne.symm
    have hcont : ContinuousOn (fun s ↦ θ s 1) (Set.Icc 0 t) :=
      ((PiLp.continuous_apply 2 _ 1).comp_continuousOn (continuousOn_of_isGradientFlow2D hθ)).mono
        Set.Icc_subset_Ici_self
    obtain ⟨s, hs, hws⟩ := intermediate_value_Icc ht hcont ⟨hθ.1.symm ▸ hw0.le, hgt.le⟩
    exact coord1_ne_saddle_of_barrier hp hq hN hθ hw0_neg hbar hs.1 hws
  obtain ⟨_, hElim⟩ := flowEnergy2D_lim_of_not_mem_yAxis2D hp hq hN hθ hw0_neg.ne hlim
  have hw_lim_le : θ_lim 1 ≤ -1 / Real.sqrt 2 :=
    le_of_tendsto ((PiLp.continuous_apply 2 _ 1).tendsto θ_lim |>.comp hlim)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hw_lt _ ht).le)
  exact ⟨hw_lim_le, hElim⟩

end PrivateBasinHelpers

/-! ### High-switching regime (`1 < p + q`): basins, exact equivalences, and Gaussian limit -/

section HighSwitchingBasins

/-- Local-minimum initialization basin `I_min` in the high-switching regime `1 < p + q`. -/
noncomputable def initLocalMinHigh : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | (θ 1 ∈ Set.Ioo (-1 / Real.sqrt 2) 0 ∧ |θ 0| < saddleAsymptote (θ 1)) ∨ 0 ≤ θ 1}

/-- Unfolding identity for `initLocalMinHigh`. -/
theorem initLocalMinHigh_def :
    initLocalMinHigh =
      {θ : EuclideanSpace ℝ (Fin 2) |
        (θ 1 ∈ Set.Ioo (-1 / Real.sqrt 2) 0 ∧ |θ 0| < saddleAsymptote (θ 1)) ∨ 0 ≤ θ 1} := by
  ext; rfl

/-- Membership characterization for `initLocalMinHigh`. -/
@[simp, grind =]
theorem mem_initLocalMinHigh_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initLocalMinHigh ↔
      (θ 1 ∈ Set.Ioo (-1 / Real.sqrt 2) 0 ∧ |θ 0| < saddleAsymptote (θ 1)) ∨ 0 ≤ θ 1 :=
  Iff.rfl

/-- Saddle-point initialization basin `I_sad` in the high-switching regime `1 < p + q`. -/
noncomputable def initSaddleHigh : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 1 ∈ Set.Ico (-1 / Real.sqrt 2) 0 ∧ |θ 0| = saddleAsymptote (θ 1)}

/-- Unfolding identity for `initSaddleHigh`. -/
theorem initSaddleHigh_def :
    initSaddleHigh =
      {θ : EuclideanSpace ℝ (Fin 2) |
        θ 1 ∈ Set.Ico (-1 / Real.sqrt 2) 0 ∧ |θ 0| = saddleAsymptote (θ 1)} := by
  ext; rfl

/-- Membership characterization for `initSaddleHigh`. -/
@[simp, grind =]
theorem mem_initSaddleHigh_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initSaddleHigh ↔
      θ 1 ∈ Set.Ico (-1 / Real.sqrt 2) 0 ∧ |θ 0| = saddleAsymptote (θ 1) :=
  Iff.rfl

/-- Local-maximum initialization basin `I_max` in the high-switching regime `1 < p + q`. -/
noncomputable def initLocalMaxHigh : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 = 0 ∧ θ 1 < -1 / Real.sqrt 2}

/-- Unfolding identity for `initLocalMaxHigh`. -/
theorem initLocalMaxHigh_def :
    initLocalMaxHigh = {θ : EuclideanSpace ℝ (Fin 2) | θ 0 = 0 ∧ θ 1 < -1 / Real.sqrt 2} := by
  ext; rfl

/-- Membership characterization for `initLocalMaxHigh`. -/
@[simp, grind =]
theorem mem_initLocalMaxHigh_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initLocalMaxHigh ↔ θ 0 = 0 ∧ θ 1 < -1 / Real.sqrt 2 :=
  Iff.rfl

/-- Global-minimum initialization basin `I_*` in the high-switching regime `1 < p + q`. -/
noncomputable def initGlobalMinHigh : Set (EuclideanSpace ℝ (Fin 2)) :=
  (initLocalMinHigh ∪ initSaddleHigh ∪ initLocalMaxHigh)ᶜ

/-- Unfolding identity for `initGlobalMinHigh`. -/
theorem initGlobalMinHigh_def :
    initGlobalMinHigh = (initLocalMinHigh ∪ initSaddleHigh ∪ initLocalMaxHigh)ᶜ := by
  ext; rfl

/-- Membership characterization for `initGlobalMinHigh`. -/
@[simp, grind =]
theorem mem_initGlobalMinHigh_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initGlobalMinHigh ↔ θ ∉ initLocalMinHigh ∪ initSaddleHigh ∪ initLocalMaxHigh :=
  Iff.rfl

/-- Pairwise disjointness of `initLocalMinHigh` and `initSaddleHigh`. -/
theorem disjoint_initLocalMinHigh_initSaddleHigh :
    Disjoint initLocalMinHigh initSaddleHigh :=
  Set.disjoint_left.mpr fun _ hmin hsad ↦
    hmin.elim (fun ⟨_, hlt⟩ ↦ hlt.ne hsad.2) (fun hge ↦ not_lt_of_ge hge hsad.1.2)

/-- Pairwise disjointness of `initLocalMinHigh` and `initLocalMaxHigh`. -/
theorem disjoint_initLocalMinHigh_initLocalMaxHigh :
    Disjoint initLocalMinHigh initLocalMaxHigh :=
  Set.disjoint_left.mpr fun _ hmin hmax ↦
    hmin.elim (fun ⟨hIoo, _⟩ ↦ not_lt_of_gt hIoo.1 hmax.2)
      (fun hge ↦ not_lt_of_ge hge (hmax.2.trans neg_one_div_sqrt_two_lt_zero'))

/-- Pairwise disjointness of `initSaddleHigh` and `initLocalMaxHigh`. -/
theorem disjoint_initSaddleHigh_initLocalMaxHigh :
    Disjoint initSaddleHigh initLocalMaxHigh :=
  Set.disjoint_left.mpr fun _ hsad hmax ↦ not_lt_of_ge hsad.1.1 hmax.2

/-- Pairwise disjointness of `initLocalMinHigh`, `initSaddleHigh`, `initLocalMaxHigh`, and
`initGlobalMinHigh`. -/
theorem disjoint_basins_high :
    Disjoint initLocalMinHigh initSaddleHigh ∧
      Disjoint initLocalMinHigh initLocalMaxHigh ∧
      Disjoint initLocalMinHigh initGlobalMinHigh ∧
      Disjoint initSaddleHigh initLocalMaxHigh ∧
      Disjoint initSaddleHigh initGlobalMinHigh ∧
      Disjoint initLocalMaxHigh initGlobalMinHigh :=
  ⟨disjoint_initLocalMinHigh_initSaddleHigh,
    disjoint_initLocalMinHigh_initLocalMaxHigh,
    Set.disjoint_left.mpr fun _ h hnot ↦ hnot (Or.inl (Or.inl h)),
    disjoint_initSaddleHigh_initLocalMaxHigh,
    Set.disjoint_left.mpr fun _ h hnot ↦ hnot (Or.inl (Or.inr h)),
    Set.disjoint_left.mpr fun _ h hnot ↦ hnot (Or.inr h)⟩

/-- The four high-switching initialization basins cover `Set.univ`. -/
theorem union_basins_high :
    initLocalMinHigh ∪ initSaddleHigh ∪ initLocalMaxHigh ∪ initGlobalMinHigh = Set.univ :=
  Set.union_compl_self _

private lemma forward_basins_high {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    (θ₀ ∈ initLocalMinHigh → θ_lim ∈ thetaLocalMinSet p q) ∧
      (θ₀ ∈ initSaddleHigh → θ_lim ∈ thetaSaddleSet p q) ∧
      (θ₀ ∈ initLocalMaxHigh → θ_lim ∈ thetaLocalMaxSet p q) ∧
      (θ₀ ∈ initGlobalMinHigh → θ_lim ∈ thetaGlobalSet p q) := by
  have hcrit : θ_lim ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
      thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
    rw [← setOf_hasGradientAt_canonicalLoss hp hq (by linarith) hN]
    exact hgrad
  have hmin_of_gt_saddle : -1 / Real.sqrt 2 < θ_lim 1 → θ_lim ∈ thetaLocalMinSet p q :=
    fun hw_gt ↦ by
      rcases hcrit with ((h | h) | h) | h
      · exact absurd (coord0_ne_and_coord1_lt_of_mem_thetaGlobalSet_high hp hq hpq h).2
          (not_lt.mpr hw_gt.le)
      · exact h
      · exact absurd ((mem_thetaLocalMaxSet_high_iff hpq θ_lim).mp h).2 (not_lt.mpr hw_gt.le)
      · rw [h.2] at hw_gt
        exact absurd hw_gt (lt_irrefl _)
  refine ⟨fun hinit ↦ ?_, fun hinit ↦ ?_, fun hinit ↦ ?_, fun hinit ↦ ?_⟩
  · rcases hinit with ⟨hwIoo, he_lt⟩ | hw_nonneg
    · have hE_lt : flowEnergy2D (θ₀ 0) (θ₀ 1) < energySaddle :=
        (flowEnergy2D_lt_energySaddle_iff hwIoo.2).mpr he_lt
      obtain ⟨hw_ge, _, hElim⟩ :=
        coord1_lim_ge_saddle_of_gt hp hq hN hθ hlim hwIoo (Or.inl hE_lt)
      have hw_ne : θ_lim 1 ≠ -1 / Real.sqrt 2 := fun hsad ↦ by
        rw [← hElim, hsad, flowEnergy2D_eq_sq_add_xAxisEnergy, xAxisEnergy_saddle] at hE_lt
        linarith [sq_nonneg (θ_lim 0)]
      exact hmin_of_gt_saddle (lt_of_le_of_ne hw_ge hw_ne.symm)
    · rcases eq_or_lt_of_le hw_nonneg with hw0 | hw_pos
      · have hy : θ_lim ∈ yAxis2D := mem_yAxis2D_lim_of_mem_yAxis2D hp hq hN hθ hw0.symm hlim
        rw [mem_yAxis2D_iff] at hy
        exact hmin_of_gt_saddle (hy ▸ neg_one_div_sqrt_two_lt_zero')
      · obtain ⟨hlim_not_y, _⟩ :=
          flowEnergy2D_lim_of_not_mem_yAxis2D hp hq hN hθ hw_pos.ne' hlim
        have hw_lim_nonneg : 0 ≤ θ_lim 1 :=
          ge_of_tendsto ((PiLp.continuous_apply 2 _ 1).tendsto θ_lim |>.comp hlim)
            ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
              (coord1_pos_of_isGradientFlow2D hp hq hN hθ hw_pos ht).le)
        exact hmin_of_gt_saddle (neg_one_div_sqrt_two_lt_zero'.trans_le hw_lim_nonneg)
  · rcases eq_or_lt_of_le hinit.1.1 with hwsad | hw_gt
    · have he0 : θ₀ 0 = 0 := by
        have h := hinit.2
        rw [← hwsad, saddleAsymptote_saddle] at h
        exact abs_eq_zero.mp h
      have hsad0 : θ₀ ∈ thetaSaddleSet p q := ⟨he0, hwsad.symm⟩
      have hgrad0 := (saddle_of_mem_thetaSaddleSet hp hq (by linarith) hN hsad0).1
      rwa [eq_init_of_isGradientFlow2D_of_hasGradientAt_zero hp hq hN hθ hgrad0 hlim]
    · have hwIoo : θ₀ 1 ∈ Set.Ioo (-1 / Real.sqrt 2) 0 := ⟨hw_gt, hinit.1.2⟩
      have hE_eq : flowEnergy2D (θ₀ 0) (θ₀ 1) = energySaddle :=
        (flowEnergy2D_eq_energySaddle_iff hwIoo.2).mpr hinit.2
      have hrad_pos : 0 < saddleAsymptote (θ₀ 1) := by
        rw [saddleAsymptote_def]
        exact Real.sqrt_pos.mpr
          ((saddleAsymptote_radicand_pos_iff hwIoo.2).mpr hw_gt.ne')
      have he0_ne : θ₀ 0 ≠ 0 := abs_pos.mp (hinit.2.symm ▸ hrad_pos)
      obtain ⟨hw_ge, hw_neg, hElim⟩ :=
        coord1_lim_ge_saddle_of_gt hp hq hN hθ hlim hwIoo (Or.inr ⟨hE_eq, he0_ne⟩)
      have he_lim0 : θ_lim 0 = 0 := by
        rcases hcrit with ((h | h) | h) | h
        · exact absurd (coord0_ne_and_coord1_lt_of_mem_thetaGlobalSet_high hp hq hpq h).2
            (not_lt.mpr hw_ge)
        · exact h.1
        · exact h.1
        · exact h.1
      rw [hE_eq, he_lim0, ← xAxisEnergy_def] at hElim
      exact ⟨he_lim0, (xAxisEnergy_eq_energySaddle_iff hw_neg).mp hElim⟩
  · have hmax0 : θ₀ ∈ thetaLocalMaxSet p q := (mem_thetaLocalMaxSet_high_iff hpq θ₀).mpr hinit
    have hset := setOf_hasGradientAt_canonicalLoss hp hq (by linarith) hN
    have hgrad0 : HasGradientAt (canonicalLoss p q hp hq N) 0 θ₀ :=
      Set.mem_ofPred_eq.mp (hset.symm ▸ Or.inl (Or.inr hmax0))
    rwa [eq_init_of_isGradientFlow2D_of_hasGradientAt_zero hp hq hN hθ hgrad0 hlim]
  · rw [mem_initGlobalMinHigh_iff] at hinit
    have hw_neg : θ₀ 1 < 0 := by
      by_contra hge
      exact hinit (Or.inl (Or.inl (Or.inr (not_lt.mp hge))))
    rcases lt_or_ge (θ₀ 1) (-1 / Real.sqrt 2) with hw_lt | hw_ge
    · have he0_ne : θ₀ 0 ≠ 0 := fun he0 ↦ hinit (Or.inr ⟨he0, hw_lt⟩)
      have h1w : 1 + 2 * θ₀ 1 * |θ₀ 1| < 0 := (one_add_two_mul_abs_neg_iff (θ₀ 1)).mpr hw_lt
      have hS_neg : θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he0_ne) h1w
      exact mem_thetaGlobalSet_of_init_scalar_neg hp hq hpq hN hθ hlim hgrad hS_neg
    · have hgt_asym : saddleAsymptote (θ₀ 1) < |θ₀ 0| := by
        rcases lt_trichotomy |θ₀ 0| (saddleAsymptote (θ₀ 1)) with hlt | heq | hgt
        · rcases eq_or_lt_of_le hw_ge with hwsad | hw_strict
          · rw [← hwsad, saddleAsymptote_saddle] at hlt
            exact absurd hlt (not_lt_of_ge (abs_nonneg _))
          · exact absurd (Or.inl (Or.inl (Or.inl ⟨⟨hw_strict, hw_neg⟩, hlt⟩))) hinit
        · exact absurd (Or.inl (Or.inr ⟨⟨hw_ge, hw_neg⟩, heq⟩)) hinit
        · exact hgt
      exact mem_thetaGlobalSet_of_energy_gt_saddle hp hq (by linarith) hN hθ hlim hgrad hw_neg
        ((energySaddle_lt_flowEnergy2D_iff hw_neg).mpr hgt_asym)

/-- On `yAxis2D` (`θ₀ 1 = 0`), every gradient-flow trajectory in the high-switching regime
`1 < p + q` (`1 ≤ N`) converges to the origin `0 ∈ thetaLocalMinSet p q`. -/
theorem lim_eq_zero_of_mem_yAxis2D_highswitch {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hθ₀ : θ₀ ∈ yAxis2D)
    (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ_lim = 0 ∧ θ_lim ∈ thetaLocalMinSet p q := by
  have hw0 : θ₀ 1 = 0 := hθ₀
  have hmem : θ_lim ∈ thetaLocalMinSet p q :=
    (forward_basins_high hp hq hpq hN hθ hlim hgrad).1 (Or.inr hw0.ge)
  have hy : θ_lim 1 = 0 := mem_yAxis2D_lim_of_mem_yAxis2D hp hq hN hθ hθ₀ hlim
  refine ⟨?_, hmem⟩
  ext i
  fin_cases i
  · exact hmem.1
  · exact hy

/-- Exact local-minimum basin equivalence for `1 < p + q` (`1 ≤ N`). -/
theorem mem_thetaLocalMinSet_lim_iff_initLocalMinHigh {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initLocalMinHigh ↔ θ_lim ∈ thetaLocalMinSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_high hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_high hd12 hd13 hd14 hd23 hd24 hd34 hf1 hf2 hf3 hf4).1

/-- Exact saddle-point basin equivalence for `1 < p + q` (`1 ≤ N`). -/
theorem mem_thetaSaddleSet_lim_iff_initSaddleHigh {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initSaddleHigh ↔ θ_lim ∈ thetaSaddleSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_high hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_high hd12 hd13 hd14 hd23 hd24 hd34
    hf1 hf2 hf3 hf4).2.1

/-- Exact local-maximum basin equivalence for `1 < p + q` (`1 ≤ N`). -/
theorem mem_thetaLocalMaxSet_lim_iff_initLocalMaxHigh {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initLocalMaxHigh ↔ θ_lim ∈ thetaLocalMaxSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_high hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_high hd12 hd13 hd14 hd23 hd24 hd34
    hf1 hf2 hf3 hf4).2.2.1

/-- Exact global-minimum basin equivalence for `1 < p + q` (`1 ≤ N`). -/
theorem mem_thetaGlobalSet_lim_iff_initGlobalMinHigh {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initGlobalMinHigh ↔ θ_lim ∈ thetaGlobalSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_high hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_high hd12 hd13 hd14 hd23 hd24 hd34
    hf1 hf2 hf3 hf4).2.2.2

/-- Complete 2D gradient-flow dynamics in the high-switching regime `1 < p + q` (`1 ≤ N`): for
every initialization `θ₀ : EuclideanSpace ℝ (Fin 2)` and gradient-flow trajectory `θ`, `θ`
converges as `t → ∞` to a critical point `θ_lim` (`gradient L θ_lim = 0`), with exact four-basin
characterizations across suboptimal local minima, the strict saddle `(0, -1 / √2)`, local maxima,
and global minima. -/
theorem gf_highswitch {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    ∃ θ_lim : EuclideanSpace ℝ (Fin 2),
      Tendsto θ atTop (𝓝 θ_lim) ∧
      gradient (canonicalLoss p q hp hq N) θ_lim = 0 ∧
      HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim ∧
      (θ₀ ∈ initLocalMinHigh ↔ θ_lim ∈ thetaLocalMinSet p q) ∧
      (θ₀ ∈ initLocalMinHigh ↔
        IsLocalMin (canonicalLoss p q hp hq N) θ_lim ∧
          entropyRate p q < canonicalLoss p q hp hq N θ_lim) ∧
      (θ₀ ∈ initSaddleHigh ↔ θ_lim ∈ thetaSaddleSet p q) ∧
      (θ₀ ∈ initSaddleHigh ↔ θ_lim = !₂[0, -1 / Real.sqrt 2]) ∧
      (θ₀ ∈ initLocalMaxHigh ↔ θ_lim ∈ thetaLocalMaxSet p q) ∧
      (θ₀ ∈ initLocalMaxHigh ↔ IsLocalMax (canonicalLoss p q hp hq N) θ_lim) ∧
      (θ₀ ∈ initGlobalMinHigh ↔ θ_lim ∈ thetaGlobalSet p q) ∧
      (θ₀ ∈ initGlobalMinHigh ↔ IsMinOn (canonicalLoss p q hp hq N) Set.univ θ_lim) := by
  obtain ⟨_, θ_lim, hlim, _, hgrad_eq, hgrad, _⟩ := gradientFlow2D_convergence hp hq hN hθ
  have h1 := mem_thetaLocalMinSet_lim_iff_initLocalMinHigh hp hq hpq hN hθ hlim hgrad
  have h2 := mem_thetaSaddleSet_lim_iff_initSaddleHigh hp hq hpq hN hθ hlim hgrad
  have h3 := mem_thetaLocalMaxSet_lim_iff_initLocalMaxHigh hp hq hpq hN hθ hlim hgrad
  have h4 := mem_thetaGlobalSet_lim_iff_initGlobalMinHigh hp hq hpq hN hθ hlim hgrad
  have hpq_ne : p + q ≠ 1 := by linarith
  exact ⟨θ_lim, hlim, hgrad_eq, hgrad,
    h1, h1.trans (isBadLocalMin_canonicalLoss_iff hp hq hpq_ne hN θ_lim).symm,
    h2, h2.trans (mem_thetaSaddleSet_iff_eq_vec p q θ_lim),
    h3, h3.trans (isLocalMax_canonicalLoss_iff hp hq hpq_ne hN θ_lim).symm,
    h4, h4.trans (isMinOn_canonicalLoss_iff hp hq hN θ_lim).symm⟩

/-- `initLocalMinHigh` is a neighborhood of the origin `0 : EuclideanSpace ℝ (Fin 2)`. -/
theorem initLocalMinHigh_mem_nhds_zero :
    initLocalMinHigh ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := by
  have h0 : {θ : EuclideanSpace ℝ (Fin 2) | |θ 0| < 1 / 4} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
    ((PiLp.continuous_apply 2 _ 0).abs.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
  have h1 : {θ : EuclideanSpace ℝ (Fin 2) | |θ 1| < 1 / 4} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
    ((PiLp.continuous_apply 2 _ 1).abs.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
  refine Filter.mem_of_superset (Filter.inter_mem h0 h1)
    fun θ ⟨(he : |θ 0| < 1 / 4), (hw : |θ 1| < 1 / 4)⟩ ↦ ?_
  rcases le_or_gt 0 (θ 1) with hw_nn | hw_neg
  · exact Or.inr hw_nn
  · have hw_gt_q : -1 / 4 < θ 1 := by rw [neg_div]; exact (abs_lt.mp hw).1
    have hw_gt_sad : -1 / Real.sqrt 2 < θ 1 :=
      neg_one_div_sqrt_two_lt_neg_quarter.trans hw_gt_q
    exact Or.inl ⟨⟨hw_gt_sad, hw_neg⟩,
      he.trans (quarter_lt_saddleAsymptote ⟨hw_gt_q, hw_neg⟩)⟩

/-- Under isotropic Gaussian initialization `N(0, σ ^ 2 I_2)`, the probability of landing in
`initLocalMinHigh` converges to `1` as `σ → 0⁺`. -/
theorem tendsto_isotropicGaussian_initLocalMinHigh :
    Tendsto (fun σ : ℝ ↦ isotropicGaussian 2 σ initLocalMinHigh) (𝓝[>] 0) (𝓝 1) :=
  tendsto_isotropicGaussian_of_mem_nhds_zero initLocalMinHigh_mem_nhds_zero

/-- Under isotropic Gaussian initialization `θ₀ ~ N(0, σ ^ 2 I_2)` in the high-switching regime
`1 < p + q` (`1 ≤ N`), the probability that the unique gradient-flow trajectory starting from `θ₀`
converges to a suboptimal local minimum (`thetaLocalMinSet p q`) tends to `1` as `σ → 0⁺`. -/
theorem tendsto_isotropicGaussian_converges_localMin_highswitch {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun σ : ℝ ↦ isotropicGaussian 2 σ
      {θ₀ : EuclideanSpace ℝ (Fin 2) |
        (∃ θ, IsGradientFlow2D p q hp hq N θ₀ θ) ∧
        ∀ θ, IsGradientFlow2D p q hp hq N θ₀ θ →
          ∃ θ_lim ∈ thetaLocalMinSet p q,
            Tendsto θ atTop (𝓝 θ_lim) ∧
            IsLocalMin (canonicalLoss p q hp hq N) θ_lim ∧
            entropyRate p q < canonicalLoss p q hp hq N θ_lim})
      (𝓝[>] 0) (𝓝 1) := by
  have hset : {θ₀ : EuclideanSpace ℝ (Fin 2) |
      (∃ θ, IsGradientFlow2D p q hp hq N θ₀ θ) ∧
      ∀ θ, IsGradientFlow2D p q hp hq N θ₀ θ →
        ∃ θ_lim ∈ thetaLocalMinSet p q,
          Tendsto θ atTop (𝓝 θ_lim) ∧
          IsLocalMin (canonicalLoss p q hp hq N) θ_lim ∧
          entropyRate p q < canonicalLoss p q hp hq N θ_lim} = initLocalMinHigh := by
    ext θ₀
    obtain ⟨θ_ex, hθ_ex, _⟩ := existsUnique_gradientFlow2D hp hq hN θ₀
    constructor
    · rintro ⟨_, hall⟩
      obtain ⟨θ_lim, hmem, hlim, _, _⟩ := hall θ_ex hθ_ex
      obtain ⟨_, θ_lim', hlim', _, _, hgrad', _⟩ := gradientFlow2D_convergence hp hq hN hθ_ex
      have heq : θ_lim = θ_lim' := tendsto_nhds_unique hlim hlim'
      rw [heq] at hmem
      exact (mem_thetaLocalMinSet_lim_iff_initLocalMinHigh hp hq hpq hN hθ_ex hlim' hgrad').mpr hmem
    · intro hinit
      refine ⟨⟨θ_ex, hθ_ex⟩, fun θ hθ ↦ ?_⟩
      obtain ⟨θ_lim, hlim, _, _, h1, hbad, _⟩ := gf_highswitch hp hq hpq hN hθ
      exact ⟨θ_lim, h1.mp hinit, hlim, (hbad.mp hinit).1, (hbad.mp hinit).2⟩
  rw [hset]
  exact tendsto_isotropicGaussian_initLocalMinHigh

end HighSwitchingBasins

/-! ### Low-switching regime (`p + q < 1`): basins, exact equivalences, and Gaussian limit -/

section LowSwitchingBasins

/-- Local-minimum initialization basin `I_min` in the low-switching regime `p + q < 1`. -/
noncomputable def initLocalMinLow : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 1 < -1 / Real.sqrt 2 ∧ |θ 0| < saddleAsymptote (θ 1)}

/-- Unfolding identity for `initLocalMinLow`. -/
theorem initLocalMinLow_def :
    initLocalMinLow =
      {θ : EuclideanSpace ℝ (Fin 2) |
        θ 1 < -1 / Real.sqrt 2 ∧ |θ 0| < saddleAsymptote (θ 1)} := by
  ext; rfl

/-- Membership characterization for `initLocalMinLow`. -/
@[simp, grind =]
theorem mem_initLocalMinLow_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initLocalMinLow ↔ θ 1 < -1 / Real.sqrt 2 ∧ |θ 0| < saddleAsymptote (θ 1) :=
  Iff.rfl

/-- Saddle-point initialization basin `I_sad` in the low-switching regime `p + q < 1`. -/
noncomputable def initSaddleLow : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 1 ≤ -1 / Real.sqrt 2 ∧ |θ 0| = saddleAsymptote (θ 1)}

/-- Unfolding identity for `initSaddleLow`. -/
theorem initSaddleLow_def :
    initSaddleLow =
      {θ : EuclideanSpace ℝ (Fin 2) |
        θ 1 ≤ -1 / Real.sqrt 2 ∧ |θ 0| = saddleAsymptote (θ 1)} := by
  ext; rfl

/-- Membership characterization for `initSaddleLow`. -/
@[simp, grind =]
theorem mem_initSaddleLow_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initSaddleLow ↔ θ 1 ≤ -1 / Real.sqrt 2 ∧ |θ 0| = saddleAsymptote (θ 1) :=
  Iff.rfl

/-- Local-maximum initialization basin `I_max` in the low-switching regime `p + q < 1`. -/
noncomputable def initLocalMaxLow : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 = 0 ∧ -1 / Real.sqrt 2 < θ 1}

/-- Unfolding identity for `initLocalMaxLow`. -/
theorem initLocalMaxLow_def :
    initLocalMaxLow = {θ : EuclideanSpace ℝ (Fin 2) | θ 0 = 0 ∧ -1 / Real.sqrt 2 < θ 1} := by
  ext; rfl

/-- Membership characterization for `initLocalMaxLow`. -/
@[simp, grind =]
theorem mem_initLocalMaxLow_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initLocalMaxLow ↔ θ 0 = 0 ∧ -1 / Real.sqrt 2 < θ 1 :=
  Iff.rfl

/-- Global-minimum initialization basin `I_*` in the low-switching regime `p + q < 1`. -/
noncomputable def initGlobalMinLow : Set (EuclideanSpace ℝ (Fin 2)) :=
  (initLocalMinLow ∪ initSaddleLow ∪ initLocalMaxLow)ᶜ

/-- Unfolding identity for `initGlobalMinLow`. -/
theorem initGlobalMinLow_def :
    initGlobalMinLow = (initLocalMinLow ∪ initSaddleLow ∪ initLocalMaxLow)ᶜ := by
  ext; rfl

/-- Membership characterization for `initGlobalMinLow`. -/
@[simp, grind =]
theorem mem_initGlobalMinLow_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initGlobalMinLow ↔ θ ∉ initLocalMinLow ∪ initSaddleLow ∪ initLocalMaxLow :=
  Iff.rfl

/-- Pairwise disjointness of `initLocalMinLow` and `initSaddleLow`. -/
theorem disjoint_initLocalMinLow_initSaddleLow :
    Disjoint initLocalMinLow initSaddleLow :=
  Set.disjoint_left.mpr fun _ hmin hsad ↦ hmin.2.ne hsad.2

/-- Pairwise disjointness of `initLocalMinLow` and `initLocalMaxLow`. -/
theorem disjoint_initLocalMinLow_initLocalMaxLow :
    Disjoint initLocalMinLow initLocalMaxLow :=
  Set.disjoint_left.mpr fun _ hmin hmax ↦ not_lt_of_gt hmax.2 hmin.1

/-- Pairwise disjointness of `initSaddleLow` and `initLocalMaxLow`. -/
theorem disjoint_initSaddleLow_initLocalMaxLow :
    Disjoint initSaddleLow initLocalMaxLow :=
  Set.disjoint_left.mpr fun _ hsad hmax ↦ not_lt_of_ge hsad.1 hmax.2

/-- Pairwise disjointness of `initLocalMinLow`, `initSaddleLow`, `initLocalMaxLow`, and
`initGlobalMinLow`. -/
theorem disjoint_basins_low :
    Disjoint initLocalMinLow initSaddleLow ∧
      Disjoint initLocalMinLow initLocalMaxLow ∧
      Disjoint initLocalMinLow initGlobalMinLow ∧
      Disjoint initSaddleLow initLocalMaxLow ∧
      Disjoint initSaddleLow initGlobalMinLow ∧
      Disjoint initLocalMaxLow initGlobalMinLow :=
  ⟨disjoint_initLocalMinLow_initSaddleLow,
    disjoint_initLocalMinLow_initLocalMaxLow,
    Set.disjoint_left.mpr fun _ h hnot ↦ hnot (Or.inl (Or.inl h)),
    disjoint_initSaddleLow_initLocalMaxLow,
    Set.disjoint_left.mpr fun _ h hnot ↦ hnot (Or.inl (Or.inr h)),
    Set.disjoint_left.mpr fun _ h hnot ↦ hnot (Or.inr h)⟩

/-- The four low-switching initialization basins cover `Set.univ`. -/
theorem union_basins_low :
    initLocalMinLow ∪ initSaddleLow ∪ initLocalMaxLow ∪ initGlobalMinLow = Set.univ :=
  Set.union_compl_self _

private lemma forward_basins_low {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    (θ₀ ∈ initLocalMinLow → θ_lim ∈ thetaLocalMinSet p q) ∧
      (θ₀ ∈ initSaddleLow → θ_lim ∈ thetaSaddleSet p q) ∧
      (θ₀ ∈ initLocalMaxLow → θ_lim ∈ thetaLocalMaxSet p q) ∧
      (θ₀ ∈ initGlobalMinLow → θ_lim ∈ thetaGlobalSet p q) := by
  have hcrit : θ_lim ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
      thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
    rw [← setOf_hasGradientAt_canonicalLoss hp hq (by linarith) hN]
    exact hgrad
  refine ⟨fun hinit ↦ ?_, fun hinit ↦ ?_, fun hinit ↦ ?_, fun hinit ↦ ?_⟩
  · have hw0_neg : θ₀ 1 < 0 := hinit.1.trans neg_one_div_sqrt_two_lt_zero'
    have hE_lt : flowEnergy2D (θ₀ 0) (θ₀ 1) < energySaddle :=
      (flowEnergy2D_lt_energySaddle_iff hw0_neg).mpr hinit.2
    obtain ⟨hw_le, hElim⟩ :=
      coord1_lim_le_saddle_of_lt hp hq hN hθ hlim hinit.1 (Or.inl hE_lt)
    have hw_ne : θ_lim 1 ≠ -1 / Real.sqrt 2 := fun hsad ↦ by
      rw [← hElim, hsad, flowEnergy2D_eq_sq_add_xAxisEnergy, xAxisEnergy_saddle] at hE_lt
      linarith [sq_nonneg (θ_lim 0)]
    have hw_lt : θ_lim 1 < -1 / Real.sqrt 2 := lt_of_le_of_ne hw_le hw_ne
    rcases hcrit with ((h | h) | h) | h
    · exact absurd (coord0_ne_and_coord1_gt_of_mem_thetaGlobalSet_low hp hq hpq h).2
        (not_lt.mpr hw_lt.le)
    · exact h
    · exact absurd ((mem_thetaLocalMaxSet_low_iff hpq θ_lim).mp h).2 (not_lt.mpr hw_lt.le)
    · rw [h.2] at hw_lt
      exact absurd hw_lt (lt_irrefl _)
  · rcases eq_or_lt_of_le hinit.1 with hwsad | hw_lt
    · have he0 : θ₀ 0 = 0 := by
        have h := hinit.2
        rw [hwsad, saddleAsymptote_saddle] at h
        exact abs_eq_zero.mp h
      have hsad0 : θ₀ ∈ thetaSaddleSet p q := ⟨he0, hwsad⟩
      have hgrad0 := (saddle_of_mem_thetaSaddleSet hp hq (by linarith) hN hsad0).1
      rwa [eq_init_of_isGradientFlow2D_of_hasGradientAt_zero hp hq hN hθ hgrad0 hlim]
    · have hw0_neg : θ₀ 1 < 0 := hw_lt.trans neg_one_div_sqrt_two_lt_zero'
      have hE_eq : flowEnergy2D (θ₀ 0) (θ₀ 1) = energySaddle :=
        (flowEnergy2D_eq_energySaddle_iff hw0_neg).mpr hinit.2
      have hrad_pos : 0 < saddleAsymptote (θ₀ 1) := by
        rw [saddleAsymptote_def]
        exact Real.sqrt_pos.mpr
          ((saddleAsymptote_radicand_pos_iff hw0_neg).mpr hw_lt.ne)
      have he0_ne : θ₀ 0 ≠ 0 := abs_pos.mp (hinit.2.symm ▸ hrad_pos)
      obtain ⟨hw_le, hElim⟩ :=
        coord1_lim_le_saddle_of_lt hp hq hN hθ hlim hw_lt (Or.inr ⟨hE_eq, he0_ne⟩)
      have hw_lim_neg : θ_lim 1 < 0 := hw_le.trans_lt neg_one_div_sqrt_two_lt_zero'
      have he_lim0 : θ_lim 0 = 0 := by
        rcases hcrit with ((h | h) | h) | h
        · exact absurd (coord0_ne_and_coord1_gt_of_mem_thetaGlobalSet_low hp hq hpq h).2
            (not_lt.mpr hw_le)
        · exact h.1
        · exact h.1
        · exact h.1
      rw [hE_eq, he_lim0, ← xAxisEnergy_def] at hElim
      exact ⟨he_lim0, (xAxisEnergy_eq_energySaddle_iff hw_lim_neg).mp hElim⟩
  · have hmax0 : θ₀ ∈ thetaLocalMaxSet p q := (mem_thetaLocalMaxSet_low_iff hpq θ₀).mpr hinit
    have hset := setOf_hasGradientAt_canonicalLoss hp hq (by linarith) hN
    have hgrad0 : HasGradientAt (canonicalLoss p q hp hq N) 0 θ₀ :=
      Set.mem_ofPred_eq.mp (hset.symm ▸ Or.inl (Or.inr hmax0))
    rwa [eq_init_of_isGradientFlow2D_of_hasGradientAt_zero hp hq hN hθ hgrad0 hlim]
  · rw [mem_initGlobalMinLow_iff] at hinit
    rcases lt_or_ge (-1 / Real.sqrt 2) (θ₀ 1) with hw_gt | hw_le
    · have he0_ne : θ₀ 0 ≠ 0 := fun he0 ↦ hinit (Or.inr ⟨he0, hw_gt⟩)
      have h1w : 0 < 1 + 2 * θ₀ 1 * |θ₀ 1| := (one_add_two_mul_abs_pos_iff (θ₀ 1)).mpr hw_gt
      have hS_pos : 0 < θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|) :=
        mul_pos (sq_pos_of_ne_zero he0_ne) h1w
      exact mem_thetaGlobalSet_of_init_scalar_pos hp hq hpq hN hθ hlim hgrad hS_pos
    · have hw0_neg : θ₀ 1 < 0 := hw_le.trans_lt neg_one_div_sqrt_two_lt_zero'
      have hgt_asym : saddleAsymptote (θ₀ 1) < |θ₀ 0| := by
        rcases lt_trichotomy |θ₀ 0| (saddleAsymptote (θ₀ 1)) with hlt | heq | hgt
        · rcases eq_or_lt_of_le hw_le with hwsad | hw_strict
          · rw [hwsad, saddleAsymptote_saddle] at hlt
            exact absurd hlt (not_lt_of_ge (abs_nonneg _))
          · exact absurd (Or.inl (Or.inl ⟨hw_strict, hlt⟩)) hinit
        · exact absurd (Or.inl (Or.inr ⟨hw_le, heq⟩)) hinit
        · exact hgt
      exact mem_thetaGlobalSet_of_energy_gt_saddle hp hq (by linarith) hN hθ hlim hgrad hw0_neg
        ((energySaddle_lt_flowEnergy2D_iff hw0_neg).mpr hgt_asym)

/-- Exact local-minimum basin equivalence for `p + q < 1` (`1 ≤ N`). -/
theorem mem_thetaLocalMinSet_lim_iff_initLocalMinLow {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initLocalMinLow ↔ θ_lim ∈ thetaLocalMinSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_low hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_low hd12 hd13 hd14 hd23 hd24 hd34 hf1 hf2 hf3 hf4).1

/-- Exact saddle-point basin equivalence for `p + q < 1` (`1 ≤ N`). -/
theorem mem_thetaSaddleSet_lim_iff_initSaddleLow {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initSaddleLow ↔ θ_lim ∈ thetaSaddleSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_low hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_low hd12 hd13 hd14 hd23 hd24 hd34 hf1 hf2 hf3 hf4).2.1

/-- Exact local-maximum basin equivalence for `p + q < 1` (`1 ≤ N`). -/
theorem mem_thetaLocalMaxSet_lim_iff_initLocalMaxLow {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initLocalMaxLow ↔ θ_lim ∈ thetaLocalMaxSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_low hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_low hd12 hd13 hd14 hd23 hd24 hd34
    hf1 hf2 hf3 hf4).2.2.1

/-- Exact global-minimum basin equivalence for `p + q < 1` (`1 ≤ N`). -/
theorem mem_thetaGlobalSet_lim_iff_initGlobalMinLow {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) (hlim : Tendsto θ atTop (𝓝 θ_lim))
    (hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim) :
    θ₀ ∈ initGlobalMinLow ↔ θ_lim ∈ thetaGlobalSet p q := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_critical_sets hp hq (by linarith)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := forward_basins_low hp hq hpq hN hθ hlim hgrad
  exact (four_way_iff_of_forward union_basins_low hd12 hd13 hd14 hd23 hd24 hd34
    hf1 hf2 hf3 hf4).2.2.2

/-- Complete 2D gradient-flow dynamics in the low-switching regime `p + q < 1` (`1 ≤ N`): for
every initialization `θ₀ : EuclideanSpace ℝ (Fin 2)` and gradient-flow trajectory `θ`, `θ`
converges as `t → ∞` to a critical point `θ_lim` (`gradient L θ_lim = 0`), with exact four-basin
characterizations across suboptimal local minima, the strict saddle `(0, -1 / √2)`, local maxima,
and global minima. -/
theorem gf_lowswitch {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    ∃ θ_lim : EuclideanSpace ℝ (Fin 2),
      Tendsto θ atTop (𝓝 θ_lim) ∧
      gradient (canonicalLoss p q hp hq N) θ_lim = 0 ∧
      HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim ∧
      (θ₀ ∈ initLocalMinLow ↔ θ_lim ∈ thetaLocalMinSet p q) ∧
      (θ₀ ∈ initLocalMinLow ↔
        IsLocalMin (canonicalLoss p q hp hq N) θ_lim ∧
          entropyRate p q < canonicalLoss p q hp hq N θ_lim) ∧
      (θ₀ ∈ initSaddleLow ↔ θ_lim ∈ thetaSaddleSet p q) ∧
      (θ₀ ∈ initSaddleLow ↔ θ_lim = !₂[0, -1 / Real.sqrt 2]) ∧
      (θ₀ ∈ initLocalMaxLow ↔ θ_lim ∈ thetaLocalMaxSet p q) ∧
      (θ₀ ∈ initLocalMaxLow ↔ IsLocalMax (canonicalLoss p q hp hq N) θ_lim) ∧
      (θ₀ ∈ initGlobalMinLow ↔ θ_lim ∈ thetaGlobalSet p q) ∧
      (θ₀ ∈ initGlobalMinLow ↔ IsMinOn (canonicalLoss p q hp hq N) Set.univ θ_lim) := by
  obtain ⟨_, θ_lim, hlim, _, hgrad_eq, hgrad, _⟩ := gradientFlow2D_convergence hp hq hN hθ
  have h1 := mem_thetaLocalMinSet_lim_iff_initLocalMinLow hp hq hpq hN hθ hlim hgrad
  have h2 := mem_thetaSaddleSet_lim_iff_initSaddleLow hp hq hpq hN hθ hlim hgrad
  have h3 := mem_thetaLocalMaxSet_lim_iff_initLocalMaxLow hp hq hpq hN hθ hlim hgrad
  have h4 := mem_thetaGlobalSet_lim_iff_initGlobalMinLow hp hq hpq hN hθ hlim hgrad
  have hpq_ne : p + q ≠ 1 := by linarith
  exact ⟨θ_lim, hlim, hgrad_eq, hgrad,
    h1, h1.trans (isBadLocalMin_canonicalLoss_iff hp hq hpq_ne hN θ_lim).symm,
    h2, h2.trans (mem_thetaSaddleSet_iff_eq_vec p q θ_lim),
    h3, h3.trans (isLocalMax_canonicalLoss_iff hp hq hpq_ne hN θ_lim).symm,
    h4, h4.trans (isMinOn_canonicalLoss_iff hp hq hN θ_lim).symm⟩

/-- Under isotropic Gaussian initialization `N(0, σ ^ 2 I_2)`, the probability of landing in
`initGlobalMinLow` converges to `1` as `σ → 0⁺`. -/
theorem tendsto_isotropicGaussian_initGlobalMinLow :
    Tendsto (fun σ : ℝ ↦ isotropicGaussian 2 σ initGlobalMinLow) (𝓝[>] 0) (𝓝 1) := by
  have h0 : {θ : EuclideanSpace ℝ (Fin 2) | |θ 0| < 1 / 4} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
    ((PiLp.continuous_apply 2 _ 0).abs.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
  have h1 : {θ : EuclideanSpace ℝ (Fin 2) | |θ 1| < 1 / 4} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
    ((PiLp.continuous_apply 2 _ 1).abs.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
  refine tendsto_isotropicGaussian_of_sdiff_hyperplane_subset 0 (Filter.inter_mem h0 h1) ?_
  rintro θ ⟨⟨_, (hw : |θ 1| < 1 / 4)⟩, he_ne⟩
  have hw_gt_sad : -1 / Real.sqrt 2 < θ 1 :=
    neg_one_div_sqrt_two_lt_neg_quarter.trans (by rw [neg_div]; exact (abs_lt.mp hw).1)
  rw [mem_initGlobalMinLow_iff]
  rintro ((hmin | hsad) | hmax)
  · exact not_lt_of_gt hw_gt_sad hmin.1
  · exact not_lt_of_ge hsad.1 hw_gt_sad
  · exact he_ne hmax.1

/-- Under isotropic Gaussian initialization `θ₀ ~ N(0, σ ^ 2 I_2)` in the low-switching regime
`p + q < 1` (`1 ≤ N`), the probability that the unique gradient-flow trajectory starting from `θ₀`
converges to a global minimum (`thetaGlobalSet p q`) tends to `1` as `σ → 0⁺`. -/
theorem tendsto_isotropicGaussian_converges_globalMin_lowswitch {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun σ : ℝ ↦ isotropicGaussian 2 σ
      {θ₀ : EuclideanSpace ℝ (Fin 2) |
        (∃ θ, IsGradientFlow2D p q hp hq N θ₀ θ) ∧
        ∀ θ, IsGradientFlow2D p q hp hq N θ₀ θ →
          ∃ θ_lim ∈ thetaGlobalSet p q,
            Tendsto θ atTop (𝓝 θ_lim) ∧
            IsMinOn (canonicalLoss p q hp hq N) Set.univ θ_lim ∧
            canonicalLoss p q hp hq N θ_lim = entropyRate p q})
      (𝓝[>] 0) (𝓝 1) := by
  have hset : {θ₀ : EuclideanSpace ℝ (Fin 2) |
      (∃ θ, IsGradientFlow2D p q hp hq N θ₀ θ) ∧
      ∀ θ, IsGradientFlow2D p q hp hq N θ₀ θ →
        ∃ θ_lim ∈ thetaGlobalSet p q,
          Tendsto θ atTop (𝓝 θ_lim) ∧
          IsMinOn (canonicalLoss p q hp hq N) Set.univ θ_lim ∧
          canonicalLoss p q hp hq N θ_lim = entropyRate p q} = initGlobalMinLow := by
    ext θ₀
    obtain ⟨θ_ex, hθ_ex, _⟩ := existsUnique_gradientFlow2D hp hq hN θ₀
    constructor
    · rintro ⟨_, hall⟩
      obtain ⟨θ_lim, hmem, hlim, _, _⟩ := hall θ_ex hθ_ex
      obtain ⟨_, θ_lim', hlim', _, _, hgrad', _⟩ := gradientFlow2D_convergence hp hq hN hθ_ex
      have heq : θ_lim = θ_lim' := tendsto_nhds_unique hlim hlim'
      rw [heq] at hmem
      exact (mem_thetaGlobalSet_lim_iff_initGlobalMinLow hp hq hpq hN hθ_ex hlim' hgrad').mpr hmem
    · intro hinit
      refine ⟨⟨θ_ex, hθ_ex⟩, fun θ hθ ↦ ?_⟩
      obtain ⟨θ_lim, hlim, _, _, _, _, _, _, _, _, h4, hglob⟩ := gf_lowswitch hp hq hpq hN hθ
      have hmem : θ_lim ∈ thetaGlobalSet p q := h4.mp hinit
      exact ⟨θ_lim, hmem, hlim, hglob.mp hinit,
        canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN hmem⟩
  rw [hset]
  exact tendsto_isotropicGaussian_initGlobalMinLow

end LowSwitchingBasins

/-! ### Data-agnostic global-minimum initialization region (`I_common`) and non-vacuity -/

section CommonGlobalMinBasin

/-- Data-agnostic initialization region `I_common = {θ | θ 1 < 0 ∧ saddleAsymptote (θ 1) < |θ 0|}`
above the saddle asymptote in the negative `w` half-plane, guaranteeing convergence to global
minima across both switching regimes `p + q < 1` and `1 < p + q`. -/
noncomputable def initCommonGlobalMin : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 1 < 0 ∧ saddleAsymptote (θ 1) < |θ 0|}

/-- Unfolding identity for `initCommonGlobalMin`. -/
theorem initCommonGlobalMin_def :
    initCommonGlobalMin =
      {θ : EuclideanSpace ℝ (Fin 2) | θ 1 < 0 ∧ saddleAsymptote (θ 1) < |θ 0|} := by
  ext; rfl

/-- Membership characterization for `initCommonGlobalMin`. -/
@[simp, grind =]
theorem mem_initCommonGlobalMin_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initCommonGlobalMin ↔ θ 1 < 0 ∧ saddleAsymptote (θ 1) < |θ 0| :=
  Iff.rfl

/-- Energy-superlevel characterization of `initCommonGlobalMin`:
`θ ∈ initCommonGlobalMin ↔ θ 1 < 0 ∧ energySaddle < flowEnergy2D (θ 0) (θ 1)`. -/
theorem mem_initCommonGlobalMin_iff_energy (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ initCommonGlobalMin ↔ θ 1 < 0 ∧ energySaddle < flowEnergy2D (θ 0) (θ 1) :=
  and_congr_right fun hw ↦ (energySaddle_lt_flowEnergy2D_iff hw).symm

/-- `initCommonGlobalMin` is contained in the high-switching global-minimum basin
`initGlobalMinHigh`. -/
theorem initCommonGlobalMin_subset_initGlobalMinHigh :
    initCommonGlobalMin ⊆ initGlobalMinHigh := by
  rintro θ ⟨hw_neg, hgt⟩
  have he_ne : θ 0 ≠ 0 := abs_pos.mp ((Real.sqrt_nonneg _).trans_lt hgt)
  rw [mem_initGlobalMinHigh_iff]
  rintro ((hmin | hsad) | hmax)
  · rcases hmin with ⟨_, hlt⟩ | hw_nn
    · exact not_lt_of_gt hgt hlt
    · exact not_lt_of_ge hw_nn hw_neg
  · exact hgt.ne' hsad.2
  · exact he_ne hmax.1

/-- `initCommonGlobalMin` is contained in the low-switching global-minimum basin
`initGlobalMinLow`. -/
theorem initCommonGlobalMin_subset_initGlobalMinLow :
    initCommonGlobalMin ⊆ initGlobalMinLow := by
  rintro θ ⟨_, hgt⟩
  have he_ne : θ 0 ≠ 0 := abs_pos.mp ((Real.sqrt_nonneg _).trans_lt hgt)
  rw [mem_initGlobalMinLow_iff]
  rintro ((hmin | hsad) | hmax)
  · exact not_lt_of_gt hgt hmin.2
  · exact hgt.ne' hsad.2
  · exact he_ne hmax.1

/-- Exact intersection identity: `initGlobalMinHigh ∩ initGlobalMinLow = initCommonGlobalMin`. -/
theorem initGlobalMinHigh_inter_initGlobalMinLow :
    initGlobalMinHigh ∩ initGlobalMinLow = initCommonGlobalMin := by
  refine Subset.antisymm ?_ (subset_inter initCommonGlobalMin_subset_initGlobalMinHigh
    initCommonGlobalMin_subset_initGlobalMinLow)
  rintro θ ⟨hhigh, hlow⟩
  rw [mem_initGlobalMinHigh_iff] at hhigh
  rw [mem_initGlobalMinLow_iff] at hlow
  have hw_neg : θ 1 < 0 := by
    by_contra hge
    exact hhigh (Or.inl (Or.inl (Or.inr (not_lt.mp hge))))
  refine ⟨hw_neg, ?_⟩
  rcases lt_trichotomy |θ 0| (saddleAsymptote (θ 1)) with hlt | heq | hgt
  · rcases lt_trichotomy (θ 1) (-1 / Real.sqrt 2) with hw1 | hweq | hw2
    · exact absurd (Or.inl (Or.inl ⟨hw1, hlt⟩)) hlow
    · rw [hweq, saddleAsymptote_saddle] at hlt
      exact absurd hlt (not_lt_of_ge (abs_nonneg _))
    · exact absurd (Or.inl (Or.inl (Or.inl ⟨⟨hw2, hw_neg⟩, hlt⟩))) hhigh
  · rcases le_or_gt (θ 1) (-1 / Real.sqrt 2) with hw_le | hw_gt
    · exact absurd (Or.inl (Or.inr ⟨hw_le, heq⟩)) hlow
    · exact absurd (Or.inl (Or.inr ⟨⟨hw_gt.le, hw_neg⟩, heq⟩)) hhigh
  · exact hgt

/-- Data-agnostic global-minimum convergence: for every `p, q ∈ (0, 1)` with `p + q ≠ 1`,
`1 ≤ N`, and initialization `θ₀ ∈ initCommonGlobalMin`, every gradient-flow trajectory `θ`
converges to a global minimum `θ_lim ∈ thetaGlobalSet p q` achieving `entropyRate p q`. -/
theorem converges_globalMin_of_mem_initCommonGlobalMin {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : θ₀ ∈ initCommonGlobalMin)
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    ∃ θ_lim ∈ thetaGlobalSet p q,
      Tendsto θ atTop (𝓝 θ_lim) ∧
      IsMinOn (canonicalLoss p q hp hq N) Set.univ θ_lim ∧
      canonicalLoss p q hp hq N θ_lim = entropyRate p q := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hinit := initCommonGlobalMin_subset_initGlobalMinLow hθ₀
    obtain ⟨θ_lim, hlim, _, _, _, _, _, _, _, _, h4, hglob⟩ := gf_lowswitch hp hq hlt hN hθ
    have hmem : θ_lim ∈ thetaGlobalSet p q := h4.mp hinit
    exact ⟨θ_lim, hmem, hlim, hglob.mp hinit,
      canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN hmem⟩
  · have hinit := initCommonGlobalMin_subset_initGlobalMinHigh hθ₀
    obtain ⟨θ_lim, hlim, _, _, _, _, _, _, _, _, h4, hglob⟩ := gf_highswitch hp hq hgt hN hθ
    have hmem : θ_lim ∈ thetaGlobalSet p q := h4.mp hinit
    exact ⟨θ_lim, hmem, hlim, hglob.mp hinit,
      canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN hmem⟩

/-- Concrete non-vacuity witness across all 2D basins, `initCommonGlobalMin`, and both switching
regimes (`(p, q) = (3 / 4, 3 / 4)` with `1 < p + q`, and `(p, q) = (1 / 4, 1 / 4)` with
`p + q < 1`, at context length `N = 2`). -/
theorem gradientFlow2DBasins_nonvacuity_witness :
    (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initCommonGlobalMin ∧
      (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMinHigh ∧
      (!₂[(0 : ℝ), -1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2)) ∈ initSaddleHigh ∧
      (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMaxHigh ∧
      (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initGlobalMinHigh ∧
      (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMinLow ∧
      (!₂[(0 : ℝ), -1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2)) ∈ initSaddleLow ∧
      (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMaxLow ∧
      (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initGlobalMinLow ∧
      (∃ θ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ θ_lim ∈ thetaGlobalSet (3 / 4) (3 / 4),
        IsGradientFlow2D (3 / 4) (3 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          2 !₂[(1 : ℝ), -1] θ ∧
        Tendsto θ atTop (𝓝 θ_lim)) ∧
      (∃ θ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ θ_lim ∈ thetaGlobalSet (1 / 4) (1 / 4),
        IsGradientFlow2D (1 / 4) (1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          2 !₂[(1 : ℝ), -1] θ ∧
        Tendsto θ atTop (𝓝 θ_lim)) := by
  have hcommon : (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initCommonGlobalMin := by
    rw [mem_initCommonGlobalMin_iff_energy]
    have hc0 : (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
    have hc1 : (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 1 = -1 := rfl
    rw [hc0, hc1, flowEnergy2D_of_neg (by norm_num : (-1 : ℝ) < 0)]
    refine ⟨by norm_num, ?_⟩
    simp only [one_pow, neg_sq, sub_self, neg_neg, Real.log_one, add_zero]
    exact energySaddle_neg
  have hmin_high : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMinHigh :=
    Or.inr (show (0 : ℝ) ≤ 1 by norm_num)
  have hsad_high :
      (!₂[(0 : ℝ), -1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2)) ∈ initSaddleHigh := by
    refine ⟨⟨le_rfl, neg_one_div_sqrt_two_lt_zero'⟩, ?_⟩
    change |(0 : ℝ)| = saddleAsymptote (-1 / Real.sqrt 2)
    rw [abs_zero, saddleAsymptote_saddle]
  have hmax_high : (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMaxHigh :=
    ⟨rfl, neg_one_lt_neg_one_div_sqrt_two⟩
  have hglob_high : (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initGlobalMinHigh :=
    initCommonGlobalMin_subset_initGlobalMinHigh hcommon
  have hmin_low : (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMinLow := by
    refine ⟨neg_one_lt_neg_one_div_sqrt_two, ?_⟩
    change |(0 : ℝ)| < saddleAsymptote (-1)
    rw [abs_zero, saddleAsymptote_def]
    exact Real.sqrt_pos.mpr
      ((saddleAsymptote_radicand_pos_iff (by norm_num : (-1 : ℝ) < 0)).mpr
        neg_one_lt_neg_one_div_sqrt_two.ne)
  have hsad_low :
      (!₂[(0 : ℝ), -1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2)) ∈ initSaddleLow := by
    refine ⟨le_rfl, ?_⟩
    change |(0 : ℝ)| = saddleAsymptote (-1 / Real.sqrt 2)
    rw [abs_zero, saddleAsymptote_saddle]
  have hmax_low : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ initLocalMaxLow :=
    ⟨rfl, neg_one_div_sqrt_two_lt_zero'.trans (by norm_num)⟩
  have hglob_low : (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∈ initGlobalMinLow :=
    initCommonGlobalMin_subset_initGlobalMinLow hcommon
  have hp_hi : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp_lo : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨θ_hi, hθ_hi, _⟩ := existsUnique_gradientFlow2D hp_hi hp_hi (by decide : 1 ≤ 2)
    !₂[(1 : ℝ), -1]
  obtain ⟨θ_lim_hi, hmem_hi, hlim_hi, _, _⟩ :=
    converges_globalMin_of_mem_initCommonGlobalMin hp_hi hp_hi (by norm_num) (by decide)
      hcommon hθ_hi
  obtain ⟨θ_lo, hθ_lo, _⟩ := existsUnique_gradientFlow2D hp_lo hp_lo (by decide : 1 ≤ 2)
    !₂[(1 : ℝ), -1]
  obtain ⟨θ_lim_lo, hmem_lo, hlim_lo, _, _⟩ :=
    converges_globalMin_of_mem_initCommonGlobalMin hp_lo hp_lo (by norm_num) (by decide)
      hcommon hθ_lo
  exact ⟨hcommon, hmin_high, hsad_high, hmax_high, hglob_high,
    hmin_low, hsad_low, hmax_low, hglob_low,
    ⟨θ_hi, θ_lim_hi, hmem_hi, hθ_hi, hlim_hi⟩,
    ⟨θ_lo, θ_lim_lo, hmem_lo, hθ_lo, hlim_lo⟩⟩

end CommonGlobalMinBasin

end Papers.arxiv_2406_03072
