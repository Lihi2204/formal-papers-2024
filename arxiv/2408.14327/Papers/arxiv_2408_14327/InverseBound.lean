module

public import Papers.arxiv_2408_14327.Defs
public import Papers.arxiv_2408_14327.Trees
public import Papers.arxiv_2408_14327.TopicHierarchies
public import PaperLib.Probability.Distributions.DirichletSmallBall
public import PaperLib.MeasureTheory.OptimalTransport.TotalVariationBound
public import TauCeti.Probability.Moments.Pi
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Multinomial.Moments

import PaperLib.InformationTheory.KullbackLeibler.AbsLogRatio
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.Compact

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Inverse Bound for Union Hausdorff Distance and Matched `L₂` Comparison

Formalization of Section 5.2 and Appendix D of `arXiv:2408.14327` under standard Lean axioms:
1. **Lemma 5.2 (`lemma:lb_mass_small_ball`)**: small-ball mass lower bounds for
   `componentMixingMeasure`, including the affine-dimension exponent, worst-case exponent, and
   uniform-depth corollaries (`componentMixingMeasure_ball_inter_ge` and variants).
2. **Multinomial Hoeffding concentration**: sub-Gaussian tail bound for the empirical
   word-frequency vector `docEmpiricalMean` under i.i.d. categorical draws
   (`measureReal_pi_catMeasure_norm_sub_ge_le`).
3. **Theorem 4 (`thm: inverse bound`)**: total variation inverse lower bound in terms of
   `unionHausdorff` for small separation (`statTV_modelDocMeasure_ge_inverse_bound`) and uniform
   bound for large separation (`statTV_modelDocMeasure_ge_of_le_unionHausdorff`).
4. **Appendix D**: comparison `unionHausdorff ≤ treeHausdorff ≤ matchedL2Dist`
   (`unionHausdorff_le_matchedL2Dist`).

## Source correspondence
- `body.tex`: Section 5.2 (Definition 5.2, Lemma 5.2 `lemma:lb_mass_small_ball`, Theorem 4
  `thm: inverse bound`).
- `appendix.tex`: Sections C.1–C.2 (Proofs of Lemma 5.2 and Theorem 4) and Section D
  (`Relation between d_{UH} and d_{L_2}`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal

/-! ### 1. Lemma 5.2: Small-Ball Mass Lower Bounds for `componentMixingMeasure` -/

section ComponentSmallBall

private lemma componentMixingMeasure_eq_map_dirichletLinearMap {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) (α : ℝ) :
    componentMixingMeasure T ρ l α =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α)).map
        (dirichletLinearMap fun j : Fin (T.pathLength l.1) ↦ ρ (T.pathVertex l.1 j)) := by
  rw [componentMixingMeasure_def]
  congr 1
  funext β
  rw [componentLinearMap_apply, dirichletLinearMap_apply]

private lemma componentPolytope_eq_convexHull_range {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) :
    componentPolytope T ρ l =
      convexHull ℝ (Set.range fun j : Fin (T.pathLength l.1) ↦ ρ (T.pathVertex l.1 j)) := by
  rw [componentPolytope_def, componentVertices_def]

private lemma toReal_ge_of_ennreal_ge {x : ℝ} {e : ℝ≥0∞} (he : e ≠ ⊤)
    (hle : ENNReal.ofReal x ≤ e) : x ≤ e.toReal := by
  by_cases hx : 0 ≤ x
  · exact (ENNReal.toReal_ofReal hx) ▸ ENNReal.toReal_mono he hle
  · exact (le_of_not_ge hx).trans ENNReal.toReal_nonneg

private lemma componentVertices_norm_le_one {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (j : Fin (T.pathLength l.1)) : ‖ρ (T.pathVertex l.1 j)‖ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := Metric.mem_euclideanStdSimplex_iff.mp (ρ.mem_simplex (T.pathVertex l.1 j))
  exact (Metric.norm_le_sum_abs _).trans_eq <|
    (Finset.sum_congr rfl fun v _ ↦ abs_of_nonneg (hnn v)).trans hsum

/-- **Lemma 5.2 (`lemma:lb_mass_small_ball`, open ball, affine-dimension exponent)**:
for `0 < α`, `η ∈ componentPolytope T ρ l`, and `0 < ε ≤ 1 / (T.pathLength l.1 : ℝ)`, the mass
placed by `componentMixingMeasure T ρ l α` on `Metric.ball η ε ∩ componentPolytope T ρ l` is at
least `dirichletSmallBallConst J_l p_l α 1 * ε ^ dirichletBallExponent J_l p_l α`. -/
theorem componentMixingMeasure_ball_inter_ge {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) {α : ℝ} (hα : 0 < α) {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ componentPolytope T ρ l) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε ≤ 1 / (T.pathLength l.1 : ℝ)) :
    dirichletSmallBallConst (T.pathLength l.1) (Convex.affineDim (componentPolytope T ρ l)) α 1 *
        ε ^ dirichletBallExponent (T.pathLength l.1)
          (Convex.affineDim (componentPolytope T ρ l)) α ≤
      (componentMixingMeasure T ρ l α (Metric.ball η ε ∩ componentPolytope T ρ l)).toReal := by
  have := isFiniteMeasure_componentMixingMeasure T ρ l α
  let θ : Fin (T.pathLength l.1) → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ (T.pathVertex l.1 j)
  have hη' : η ∈ convexHull ℝ (Set.range θ) := componentPolytope_eq_convexHull_range T ρ l ▸ hη
  have hbound := map_dirichletLinearMap_ball_inter_stdSimplex_ge (T.pathLength_pos l.1) θ
    (fun j ↦ ρ.mem_simplex _) hα hη' hε hεK
  rw [← componentPolytope_eq_convexHull_range T ρ l,
    ← componentMixingMeasure_eq_map_dirichletLinearMap T ρ l α] at hbound
  exact toReal_ge_of_ennreal_ge (measure_ne_top _ _) hbound

/-- **Lemma 5.2 (closed ball, affine-dimension exponent)**. -/
theorem componentMixingMeasure_closedBall_inter_ge {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) {α : ℝ} (hα : 0 < α) {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ componentPolytope T ρ l) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε ≤ 1 / (T.pathLength l.1 : ℝ)) :
    dirichletSmallBallConst (T.pathLength l.1) (Convex.affineDim (componentPolytope T ρ l)) α 1 *
        ε ^ dirichletBallExponent (T.pathLength l.1)
          (Convex.affineDim (componentPolytope T ρ l)) α ≤
      (componentMixingMeasure T ρ l α
        (Metric.closedBall η ε ∩ componentPolytope T ρ l)).toReal := by
  have := isFiniteMeasure_componentMixingMeasure T ρ l α
  let θ : Fin (T.pathLength l.1) → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ (T.pathVertex l.1 j)
  have hη' : η ∈ convexHull ℝ (Set.range θ) := componentPolytope_eq_convexHull_range T ρ l ▸ hη
  have hbound := map_dirichletLinearMap_closedBall_inter_stdSimplex_ge (T.pathLength_pos l.1) θ
    (fun j ↦ ρ.mem_simplex _) hα hη' hε hεK
  rw [← componentPolytope_eq_convexHull_range T ρ l,
    ← componentMixingMeasure_eq_map_dirichletLinearMap T ρ l α] at hbound
  exact toReal_ge_of_ennreal_ge (measure_ne_top _ _) hbound

/-- **Lemma 5.2 (open ball, worst-case exponent `max 1 α * J_l - 1`)**. -/
theorem componentMixingMeasure_ball_inter_worst_ge {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) {α : ℝ} (hα : 0 < α) {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ componentPolytope T ρ l) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε ≤ 1 / (T.pathLength l.1 : ℝ)) :
    dirichletSmallBallConst (T.pathLength l.1) (T.pathLength l.1 - 1) α 1 *
        ε ^ (max 1 α * (T.pathLength l.1 : ℝ) - 1) ≤
      (componentMixingMeasure T ρ l α (Metric.ball η ε ∩ componentPolytope T ρ l)).toReal := by
  have := isFiniteMeasure_componentMixingMeasure T ρ l α
  let θ : Fin (T.pathLength l.1) → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ (T.pathVertex l.1 j)
  have hη' : η ∈ convexHull ℝ (Set.range θ) := componentPolytope_eq_convexHull_range T ρ l ▸ hη
  have hbound := map_dirichletLinearMap_ball_inter_worst_ge (T.pathLength_pos l.1) θ zero_lt_one
    (componentVertices_norm_le_one T ρ l) hα hη' hε hεK
  rw [← componentPolytope_eq_convexHull_range T ρ l,
    ← componentMixingMeasure_eq_map_dirichletLinearMap T ρ l α] at hbound
  exact toReal_ge_of_ennreal_ge (measure_ne_top _ _) hbound

/-- **Lemma 5.2 (closed ball, worst-case exponent `max 1 α * J_l - 1`)**. -/
theorem componentMixingMeasure_closedBall_inter_worst_ge {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) {α : ℝ} (hα : 0 < α) {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ componentPolytope T ρ l) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε ≤ 1 / (T.pathLength l.1 : ℝ)) :
    dirichletSmallBallConst (T.pathLength l.1) (T.pathLength l.1 - 1) α 1 *
        ε ^ (max 1 α * (T.pathLength l.1 : ℝ) - 1) ≤
      (componentMixingMeasure T ρ l α
        (Metric.closedBall η ε ∩ componentPolytope T ρ l)).toReal := by
  have := isFiniteMeasure_componentMixingMeasure T ρ l α
  let θ : Fin (T.pathLength l.1) → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ (T.pathVertex l.1 j)
  have hη' : η ∈ convexHull ℝ (Set.range θ) := componentPolytope_eq_convexHull_range T ρ l ▸ hη
  have hbound := map_dirichletLinearMap_closedBall_inter_worst_ge (T.pathLength_pos l.1) θ
    zero_lt_one (componentVertices_norm_le_one T ρ l) hα hη' hε hεK
  rw [← componentPolytope_eq_convexHull_range T ρ l,
    ← componentMixingMeasure_eq_map_dirichletLinearMap T ρ l α] at hbound
  exact toReal_ge_of_ennreal_ge (measure_ne_top _ _) hbound

/-- **Lemma 5.2 (uniform-depth open-ball corollary)**: when `T` has uniform path length `J`,
every component mixing measure places at least `dirichletSmallBallConst J (J - 1) α₀ 1 * ε ^ ...`
mass in `Metric.ball η ε ∩ componentPolytope T ρ l`. -/
theorem componentMixingMeasure_ball_inter_uniform_ge {K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (ρ : TopicMap K V) (l : T.Leaf) {α₀ : ℝ} (hα₀ : 0 < α₀)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ componentPolytope T ρ l) {ε : ℝ} (hε : 0 < ε)
    (hεJ : ε ≤ 1 / (J : ℝ)) :
    dirichletSmallBallConst J (J - 1) α₀ 1 * ε ^ (max 1 α₀ * (J : ℝ) - 1) ≤
      (componentMixingMeasure T ρ l α₀ (Metric.ball η ε ∩ componentPolytope T ρ l)).toReal := by
  have hlen : T.pathLength l.1 = J := hJ.eq l
  have hbound := componentMixingMeasure_ball_inter_worst_ge T ρ l hα₀ hη hε (hlen.symm ▸ hεJ)
  rwa [hlen] at hbound

/-- **Lemma 5.2 (uniform-depth closed-ball corollary)**. -/
theorem componentMixingMeasure_closedBall_inter_uniform_ge {K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (ρ : TopicMap K V) (l : T.Leaf) {α₀ : ℝ} (hα₀ : 0 < α₀)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ componentPolytope T ρ l) {ε : ℝ} (hε : 0 < ε)
    (hεJ : ε ≤ 1 / (J : ℝ)) :
    dirichletSmallBallConst J (J - 1) α₀ 1 * ε ^ (max 1 α₀ * (J : ℝ) - 1) ≤
      (componentMixingMeasure T ρ l α₀
        (Metric.closedBall η ε ∩ componentPolytope T ρ l)).toReal := by
  have hlen : T.pathLength l.1 = J := hJ.eq l
  have hbound := componentMixingMeasure_closedBall_inter_worst_ge T ρ l hα₀ hη hε
    (hlen.symm ▸ hεJ)
  rwa [hlen] at hbound

end ComponentSmallBall

/-! ### 2. Multinomial Hoeffding Concentration for Empirical Word Means -/

section MultinomialHoeffding

/-- For `η ∈ Metric.euclideanStdSimplex V`, `catMeasure V η` is a probability measure. -/
theorem isProbabilityMeasure_catMeasure {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) : IsProbabilityMeasure (catMeasure V η) := by
  rw [isProbabilityMeasure_iff, catMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [Metric.mem_euclideanStdSimplex_iff] at hη
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hη.1 v, hη.2, ENNReal.ofReal_one]

private lemma dim_pos_of_mem_euclideanStdSimplex {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) : 0 < V := by
  by_contra h
  have hV0 : V = 0 := Nat.eq_zero_of_not_pos h
  subst hV0
  rw [Metric.euclideanStdSimplex_zero] at hη
  exact hη

private lemma integral_indicator_catMeasure {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) (v : Fin V) :
    ∫ w : Fin V, (if w = v then (1 : ℝ) else 0) ∂(catMeasure V η) = η v := by
  have hnn := (Metric.mem_euclideanStdSimplex_iff.mp hη).1
  rw [catMeasure_def, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hnn _), mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ v (fun w ↦ η w)]
    simp
  · exact fun w _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

private lemma measureReal_pi_catMeasure_coord_abs_ge_le {n V : ℕ} (hn : 0 < n)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V) (v : Fin V)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ catMeasure V η).real
        {x | δ ≤ |docEmpiricalMean n V x v - η v|} ≤
      2 * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  have := isProbabilityMeasure_catMeasure hη
  let ν := catMeasure V η
  let μ := Measure.pi fun _ : Fin n ↦ ν
  let f : Fin V → ℝ := fun w ↦ if w = v then (1 : ℝ) else 0
  let gPos : Fin V → ℝ := fun w ↦ f w - η v
  let gNeg : Fin V → ℝ := fun w ↦ -(f w - η v)
  have hf_meas : AEMeasurable f ν := (measurable_of_countable f).aemeasurable
  have hf_Icc : ∀ᵐ w ∂ν, f w ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun w ↦ by dsimp [f]; split_ifs <;> norm_num
  have hsg0 := hasSubgaussianMGF_of_mem_Icc hf_meas hf_Icc
  rw [integral_indicator_catMeasure hη v] at hsg0
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hc_real : (c : ℝ) = 1 / 4 := by norm_num [c]
  have hsgPos_ν : HasSubgaussianMGF gPos c ν := hsg0
  have hsgNeg_ν : HasSubgaussianMGF gNeg c ν := hsg0.neg
  have hgPos_meas : AEMeasurable gPos ν := (measurable_of_countable gPos).aemeasurable
  have hgNeg_meas : AEMeasurable gNeg ν := (measurable_of_countable gNeg).aemeasurable
  have hsgPos_pi : ∀ j : Fin n, HasSubgaussianMGF (fun x : Fin n → Fin V ↦ gPos (x j)) c μ :=
    fun j ↦ HasSubgaussianMGF.of_map (Y := fun x : Fin n → Fin V ↦ x j) (X := gPos)
      (measurable_pi_apply j).aemeasurable
      (by rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) j).map_eq]; exact hsgPos_ν)
  have hsgNeg_pi : ∀ j : Fin n, HasSubgaussianMGF (fun x : Fin n → Fin V ↦ gNeg (x j)) c μ :=
    fun j ↦ HasSubgaussianMGF.of_map (Y := fun x : Fin n → Fin V ↦ x j) (X := gNeg)
      (measurable_pi_apply j).aemeasurable
      (by rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) j).map_eq]; exact hsgNeg_ν)
  have hindPos := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (fun _ ↦ hgPos_meas)
  have hindNeg := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (fun _ ↦ hgNeg_meas)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htailPos : μ.real {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gPos (x j)} ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindPos
      (fun j _ ↦ hsgPos_pi j) (mul_pos hn_pos hδ).le).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc_real]
    congr 1; field_simp; ring
  have htailNeg : μ.real {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gNeg (x j)} ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindNeg
      (fun j _ ↦ hsgNeg_pi j) (mul_pos hn_pos hδ).le).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc_real]
    congr 1; field_simp; ring
  have hdiff_eq : ∀ x : Fin n → Fin V,
      (n : ℝ) * (docEmpiricalMean n V x v - η v) = ∑ j : Fin n, gPos (x j) := fun x ↦ by
    rw [docEmpiricalMean_apply, docWordCounts_def, Finset.card_filter]
    have hsum_cast : ((∑ j : Fin n, if x j = v then 1 else 0 : ℕ) : ℝ) =
        ∑ j : Fin n, f (x j) := by
      push_cast; rfl
    rw [hsum_cast, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
    simp only [gPos, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsub : {x : Fin n → Fin V | δ ≤ |docEmpiricalMean n V x v - η v|} ⊆
      {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gPos (x j)} ∪
        {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gNeg (x j)} := by
    intro x hx
    change δ ≤ |docEmpiricalMean n V x v - η v| at hx
    have hmul : (n : ℝ) * δ ≤ |(n : ℝ) * (docEmpiricalMean n V x v - η v)| := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left hx hn_pos.le
    rw [hdiff_eq x] at hmul
    rcases le_abs.mp hmul with h | h
    · exact .inl h
    · exact .inr (by simpa [gNeg, gPos, Finset.sum_neg_distrib] using h)
  have hmeas_union : μ {x | δ ≤ |docEmpiricalMean n V x v - η v|} ≤
      μ {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gPos (x j)} +
        μ {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gNeg (x j)} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hreal_union : μ.real {x | δ ≤ |docEmpiricalMean n V x v - η v|} ≤
      μ.real {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gPos (x j)} +
        μ.real {x | (n : ℝ) * δ ≤ ∑ j : Fin n, gNeg (x j)} := by
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmeas_union
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  linarith

/-- **Multinomial Hoeffding concentration**: under `n` i.i.d. categorical draws from
`η ∈ Metric.euclideanStdSimplex V`, the empirical word-proportion vector `docEmpiricalMean n V x`
deviates from `η` in Euclidean norm by at least `ε > 0` with probability at most
`2 * V * Real.exp (-2 * n * ε ^ 2 / V)`. -/
theorem measureReal_pi_catMeasure_norm_sub_ge_le (n : ℕ) {V : ℕ}
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ catMeasure V η).real
        {x | ε ≤ ‖docEmpiricalMean n V x - η‖} ≤
      2 * (V : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (V : ℝ)) := by
  have := isProbabilityMeasure_catMeasure hη
  have hV_pos : 0 < V := dim_pos_of_mem_euclideanStdSimplex hη
  have hV_real : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_pos
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hexp0 : -2 * ((0 : ℕ) : ℝ) * ε ^ 2 / (V : ℝ) = 0 := by simp
    rw [hexp0, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by linarith)
  · let μ := Measure.pi fun _ : Fin n ↦ catMeasure V η
    let δ : ℝ := ε / Real.sqrt (V : ℝ)
    have hδ_pos : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hV_real)
    have hsub : {x : Fin n → Fin V | ε ≤ ‖docEmpiricalMean n V x - η‖} ⊆
        ⋃ v : Fin V, {x | δ ≤ |docEmpiricalMean n V x v - η v|} := by
      intro x hx
      change ε ≤ ‖docEmpiricalMean n V x - η‖ at hx
      rw [Set.mem_iUnion]
      by_contra hnone
      push Not at hnone
      let z := docEmpiricalMean n V x - η
      have hV_ne : Nonempty (Fin V) := ⟨⟨0, hV_pos⟩⟩
      have hsq_lt : ∀ v : Fin V, ‖z v‖ ^ 2 < δ ^ 2 := fun v ↦ by
        have hv : |z v| < δ := by simpa [z] using hnone v
        rw [Real.norm_eq_abs]
        exact pow_lt_pow_left₀ hv (abs_nonneg _) (by norm_num)
      have hsum_lt : ‖z‖ ^ 2 < (V : ℝ) * δ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ v : Fin V, ‖z v‖ ^ 2
            < ∑ _ : Fin V, δ ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              fun v _ ↦ hsq_lt v
          _ = (V : ℝ) * δ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hVδ : (V : ℝ) * δ ^ 2 = ε ^ 2 := by
        dsimp [δ]
        rw [div_pow, Real.sq_sqrt hV_real.le]
        field_simp [hV_real.ne']
      rw [hVδ] at hsum_lt
      have hnorm_lt : ‖z‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le hsum_lt
      exact (not_le_of_gt hnorm_lt) hx
    have hmeas_union : μ {x | ε ≤ ‖docEmpiricalMean n V x - η‖} ≤
        ∑ v : Fin V, μ {x | δ ≤ |docEmpiricalMean n V x v - η v|} := by
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq ?_)
      exact tsum_fintype _
    have hreal_union : μ.real {x | ε ≤ ‖docEmpiricalMean n V x - η‖} ≤
        ∑ v : Fin V, μ.real {x | δ ≤ |docEmpiricalMean n V x v - η v|} := by
      have hr := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hmeas_union
      rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at hr
    have hδ_sq : -2 * (n : ℝ) * δ ^ 2 = -2 * (n : ℝ) * ε ^ 2 / (V : ℝ) := by
      dsimp [δ]
      rw [div_pow, Real.sq_sqrt hV_real.le]
      field_simp [hV_real.ne']
    calc μ.real {x | ε ≤ ‖docEmpiricalMean n V x - η‖}
        ≤ ∑ _ : Fin V, 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2) :=
          hreal_union.trans (Finset.sum_le_sum fun v _ ↦
            measureReal_pi_catMeasure_coord_abs_ge_le hn hη v hδ_pos)
      _ = 2 * (V : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (V : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ_sq]; ring

end MultinomialHoeffding

/-! ### 3. Total Variation Inverse Bound (Theorem 4) -/

section Theorem4InverseBound

/-- On probability measures, `|P.real E - Q.real E| ≤ statTV P Q` for every measurable event
`E`. -/
theorem abs_measureReal_sub_le_statTV {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set α} (hE : MeasurableSet E) :
    |P.real E - Q.real E| ≤ statTV P Q := by
  rw [statTV_def, one_div, mul_comm]
  exact InformationTheory.abs_measureReal_sub_le_half_tvDist (by simp) hE

private lemma integrable_docLikelihood_mixing (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (x : Fin n → Fin V) :
    Integrable (fun η ↦ docLikelihood n η x) (mixingMeasure ω α) := by
  have := isFiniteMeasure_mixingMeasure ω α
  have hc : Continuous fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood n η x := by
    simp only [docLikelihood_def]
    exact continuous_finsetProd _ fun j _ ↦ (EuclideanSpace.proj (x j)).continuous
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_simplex_mixingMeasure ω α] with η hη
  rw [Real.norm_of_nonneg (docLikelihood_nonneg n hη x)]
  exact docLikelihood_le_one n hη x

private lemma modelDocMeasure_real_eq_sum (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (E : Set (Fin n → Fin V)) :
    (modelDocMeasure n ω α).real E =
      ∑ x ∈ @Finset.filter (Fin n → Fin V) (· ∈ E) (fun _ ↦ Classical.propDecidable _)
        Finset.univ, modelDocPMF n ω α x := by
  let F := @Finset.filter (Fin n → Fin V) (· ∈ E) (fun _ ↦ Classical.propDecidable _)
    Finset.univ
  have hE_eq : E = ⋃ x ∈ F, ({x} : Set (Fin n → Fin V)) := by
    ext x
    simp [F]
  have hmeas : modelDocMeasure n ω α E = ∑ x ∈ F, ENNReal.ofReal (modelDocPMF n ω α x) := by
    conv_lhs => rw [hE_eq]
    rw [measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun x _ ↦ modelDocMeasure_singleton n ω α x
    · exact fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    · exact fun x _ ↦ measurableSet_singleton x
  rw [measureReal_def, hmeas, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (modelDocPMF_nonneg n ω α x)

private lemma pi_catMeasure_singleton (n : ℕ) {V : ℕ}
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V)
    (x : Fin n → Fin V) :
    (Measure.pi fun _ : Fin n ↦ catMeasure V η) {x} = ENNReal.ofReal (docLikelihood n η x) := by
  have := isProbabilityMeasure_catMeasure hη
  have hcat_sing (w : Fin V) : catMeasure V η {w} = ENNReal.ofReal (η w) := by
    rw [catMeasure_def, _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton w),
      Set.indicator_singleton]
    rw [Finset.sum_eq_single w (fun _ _ hvw ↦ by simp [hvw.symm])
      (fun hw ↦ absurd (Finset.mem_univ w) hw)]
    simp
  rw [Measure.pi_singleton]
  simp_rw [hcat_sing]
  rw [docLikelihood_def, ← ENNReal.ofReal_prod_of_nonneg]
  intro j _
  exact (Metric.mem_euclideanStdSimplex_iff.mp hη).1 (x j)

private lemma pi_catMeasure_real_eq_sum (n : ℕ) {V : ℕ}
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V)
    (E : Set (Fin n → Fin V)) :
    (Measure.pi fun _ : Fin n ↦ catMeasure V η).real E =
      ∑ x ∈ @Finset.filter (Fin n → Fin V) (· ∈ E) (fun _ ↦ Classical.propDecidable _)
        Finset.univ, docLikelihood n η x := by
  let F := @Finset.filter (Fin n → Fin V) (· ∈ E) (fun _ ↦ Classical.propDecidable _)
    Finset.univ
  have hE_eq : E = ⋃ x ∈ F, ({x} : Set (Fin n → Fin V)) := by
    ext x
    simp [F]
  have hmeas : (Measure.pi fun _ : Fin n ↦ catMeasure V η) E =
      ∑ x ∈ F, ENNReal.ofReal (docLikelihood n η x) := by
    conv_lhs => rw [hE_eq]
    rw [measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun x _ ↦ pi_catMeasure_singleton n hη x
    · exact fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    · exact fun x _ ↦ measurableSet_singleton x
  rw [measureReal_def, hmeas, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (docLikelihood_nonneg n hη x)

/-- Disintegration of `(modelDocMeasure n ω α).real E` over the latent mixing measure
`mixingMeasure ω α`. -/
theorem modelDocMeasure_real_eq_integral (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (E : Set (Fin n → Fin V)) :
    (modelDocMeasure n ω α).real E =
      ∫ η, (Measure.pi fun _ : Fin n ↦ catMeasure V η).real E ∂(mixingMeasure ω α) := by
  let F := @Finset.filter (Fin n → Fin V) (· ∈ E) (fun _ ↦ Classical.propDecidable _)
    Finset.univ
  rw [modelDocMeasure_real_eq_sum]
  simp_rw [modelDocPMF_def]
  rw [← integral_finsetSum F fun x _ ↦ integrable_docLikelihood_mixing n ω α x]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_simplex_mixingMeasure ω α] with η hη
  exact (pi_catMeasure_real_eq_sum n hη E).symm

private lemma integrable_pi_catMeasure_real (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (E : Set (Fin n → Fin V)) :
    Integrable (fun η ↦ (Measure.pi fun _ : Fin n ↦ catMeasure V η).real E)
      (mixingMeasure ω α) := by
  let F := @Finset.filter (Fin n → Fin V) (· ∈ E) (fun _ ↦ Classical.propDecidable _)
    Finset.univ
  have hint : Integrable (fun η ↦ ∑ x ∈ F, docLikelihood n η x) (mixingMeasure ω α) :=
    integrable_finsetSum F fun x _ ↦ integrable_docLikelihood_mixing n ω α x
  refine hint.congr ?_
  filter_upwards [ae_mem_simplex_mixingMeasure ω α] with η hη
  exact (pi_catMeasure_real_eq_sum n hη E).symm

/-- Explicit positive prefactor `C₁(c₁, J, α₀)` for the Theorem 4 inverse bound. -/
noncomputable def inverseBoundConst (c₁ : ℝ) (J : ℕ) (α₀ : ℝ) : ℝ :=
  c₁ * dirichletSmallBallConst J (J - 1) α₀ 1 / (4 : ℝ) ^ (max 1 α₀ * (J : ℝ) - 1)

/-- Definitional unfolding of `inverseBoundConst`. -/
theorem inverseBoundConst_def (c₁ : ℝ) (J : ℕ) (α₀ : ℝ) :
    inverseBoundConst c₁ J α₀ =
      c₁ * dirichletSmallBallConst J (J - 1) α₀ 1 / (4 : ℝ) ^ (max 1 α₀ * (J : ℝ) - 1) := by
  rfl

/-- Positivity of `inverseBoundConst c₁ J α₀` whenever `0 < c₁`, `1 ≤ J`, and `0 < α₀`. -/
theorem inverseBoundConst_pos {c₁ : ℝ} (hc₁ : 0 < c₁) {J : ℕ} (hJ : 1 ≤ J) {α₀ : ℝ}
    (hα₀ : 0 < α₀) : 0 < inverseBoundConst c₁ J α₀ := by
  rw [inverseBoundConst_def]
  exact div_pos (mul_pos hc₁ (dirichletSmallBallConst_pos hJ (J - 1) hα₀ 1))
    (Real.rpow_pos_of_pos (by norm_num) _)

private lemma uniformDepth_pos {K : ℕ} (T : DRT (Fin K)) {J : ℕ} (hJ : T.HasUniformDepth J) :
    0 < J := by
  obtain ⟨l⟩ := T.leaf_nonempty
  exact hJ.eq l ▸ T.pathLength_pos l.1

private lemma unionTopicPolytopes_nonempty {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    (unionTopicPolytopes T ρ).Nonempty := by
  obtain ⟨l⟩ := T.leaf_nonempty
  obtain ⟨x, hx⟩ := componentPolytope_nonempty T ρ l
  exact ⟨x, (mem_unionTopicPolytopes_iff T ρ).mpr ⟨l, hx⟩⟩

private lemma exists_infDist_ge_unionHausdorff {K V : ℕ} (T : DRT (Fin K))
    (ρ ρ' : TopicMap K V) :
    (∃ x₀ ∈ unionTopicPolytopes T ρ,
        unionHausdorff T ρ ρ' ≤ Metric.infDist x₀ (unionTopicPolytopes T ρ')) ∨
      (∃ x₀' ∈ unionTopicPolytopes T ρ',
        unionHausdorff T ρ ρ' ≤ Metric.infDist x₀' (unionTopicPolytopes T ρ)) := by
  let S := unionTopicPolytopes T ρ
  let S' := unionTopicPolytopes T ρ'
  obtain ⟨x₀, hx₀, hx₀_max⟩ := (isCompact_unionTopicPolytopes T ρ).exists_isMaxOn
    (unionTopicPolytopes_nonempty T ρ) (Metric.continuous_infDist_pt S').continuousOn
  obtain ⟨y₀, hy₀, hy₀_max⟩ := (isCompact_unionTopicPolytopes T ρ').exists_isMaxOn
    (unionTopicPolytopes_nonempty T ρ') (Metric.continuous_infDist_pt S).continuousOn
  let r : ℝ := max (Metric.infDist x₀ S') (Metric.infDist y₀ S)
  have hr_nn : 0 ≤ r := le_max_of_le_left Metric.infDist_nonneg
  have hhd : unionHausdorff T ρ ρ' ≤ r := by
    rw [unionHausdorff_def]
    refine Metric.hausdorffDist_le_of_infDist hr_nn ?_ ?_
    · exact fun x hx ↦ (isMaxOn_iff.mp hx₀_max x hx).trans (le_max_left _ _)
    · exact fun y hy ↦ (isMaxOn_iff.mp hy₀_max y hy).trans (le_max_right _ _)
  rcases le_max_iff.mp hhd with hx | hy
  · exact .inl ⟨x₀, hx₀, hx⟩
  · exact .inr ⟨y₀, hy₀, hy⟩

private lemma statTV_modelDocMeasure_ge_of_exists_infDist (n : ℕ) {K V J : ℕ} {T : DRT (Fin K)}
    (hJ : T.HasUniformDepth J) {α₀ c₁ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (ω ω' : FixedTreeParam T V) (hC2 : AssumpC2 c₁ ω.pathProb)
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / (J : ℝ))
    (hx₀ : ∃ x₀ ∈ unionTopicPolytopes T ω.topicMap,
      4 * ε₁ ≤ Metric.infDist x₀ (unionTopicPolytopes T ω'.topicMap)) :
    c₁ * dirichletSmallBallConst J (J - 1) α₀ 1 * ε₁ ^ (max 1 α₀ * (J : ℝ) - 1) ≤
      statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
        4 * (V : ℝ) * Real.exp (-2 * (n : ℝ) * ε₁ ^ 2 / (V : ℝ)) := by
  obtain ⟨x₀, hx₀S, hinf⟩ := hx₀
  obtain ⟨l₀, hx₀l₀⟩ := (mem_unionTopicPolytopes_iff T ω.topicMap).mp hx₀S
  let G := mixingMeasure ω (fun _ ↦ α₀)
  let G' := mixingMeasure ω' (fun _ ↦ α₀)
  have := isProbabilityMeasure_mixingMeasure ω (fun _ ↦ hα₀)
  have := isProbabilityMeasure_mixingMeasure ω' (fun _ ↦ hα₀)
  have := isProbabilityMeasure_modelDocMeasure n ω (fun _ ↦ hα₀)
  have := isProbabilityMeasure_modelDocMeasure n ω' (fun _ ↦ hα₀)
  let E : Set (Fin n → Fin V) := {x | docEmpiricalMean n V x ∈ Metric.ball x₀ (2 * ε₁)}
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have htv : (modelDocMeasure n ω (fun _ ↦ α₀)).real E -
      (modelDocMeasure n ω' (fun _ ↦ α₀)).real E ≤
      statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) :=
    (le_abs_self _).trans (abs_measureReal_sub_le_statTV hE_meas)
  rw [modelDocMeasure_real_eq_integral, modelDocMeasure_real_eq_integral] at htv
  let tail : ℝ := 2 * (V : ℝ) * Real.exp (-2 * (n : ℝ) * ε₁ ^ 2 / (V : ℝ))
  have htail_nn : 0 ≤ tail := by positivity
  have hG'_ub : ∫ η, (Measure.pi fun _ : Fin n ↦ catMeasure V η).real E ∂G' ≤ tail := by
    have hae : ∀ᵐ η' ∂G',
        (Measure.pi fun _ : Fin n ↦ catMeasure V η').real E ≤ tail := by
      filter_upwards [ae_mem_unionTopicPolytopes_mixingMeasure ω' (fun _ ↦ α₀)] with η' hη'
      have hη'_simp : η' ∈ Metric.euclideanStdSimplex V :=
        unionTopicPolytopes_subset_simplex T ω'.topicMap hη'
      have := isProbabilityMeasure_catMeasure hη'_simp
      have hdist_η' : 4 * ε₁ ≤ ‖η' - x₀‖ := by
        calc 4 * ε₁ ≤ Metric.infDist x₀ (unionTopicPolytopes T ω'.topicMap) := hinf
          _ ≤ dist x₀ η' := Metric.infDist_le_dist_of_mem hη'
          _ = ‖η' - x₀‖ := by rw [dist_eq_norm, norm_sub_rev]
      have hE_sub : E ⊆ {x | ε₁ ≤ ‖docEmpiricalMean n V x - η'‖} := by
        intro x hx
        have hbx : ‖docEmpiricalMean n V x - x₀‖ < 2 * ε₁ := by
          simpa [E, Metric.mem_ball, dist_eq_norm] using hx
        have htri : ‖η' - x₀‖ ≤ ‖docEmpiricalMean n V x - η'‖ +
            ‖docEmpiricalMean n V x - x₀‖ := by
          calc ‖η' - x₀‖
              = ‖(η' - docEmpiricalMean n V x) + (docEmpiricalMean n V x - x₀)‖ := by
                congr 1; abel
            _ ≤ ‖η' - docEmpiricalMean n V x‖ + ‖docEmpiricalMean n V x - x₀‖ :=
                norm_add_le _ _
            _ = ‖docEmpiricalMean n V x - η'‖ + ‖docEmpiricalMean n V x - x₀‖ := by
                rw [norm_sub_rev]
        change ε₁ ≤ ‖docEmpiricalMean n V x - η'‖
        linarith
      exact (measureReal_mono hE_sub).trans
        (measureReal_pi_catMeasure_norm_sub_ge_le n hη'_simp hε₁_pos)
    calc ∫ η, (Measure.pi fun _ : Fin n ↦ catMeasure V η).real E ∂G'
        ≤ ∫ _, tail ∂G' := integral_mono_ae
          (integrable_pi_catMeasure_real n ω' (fun _ ↦ α₀) E) (integrable_const tail) hae
      _ = tail := by simp
  let A : Set (EuclideanSpace ℝ (Fin V)) := Metric.ball x₀ ε₁ ∩ componentPolytope T ω.topicMap l₀
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.inter
      (isCompact_componentPolytope T ω.topicMap l₀).measurableSet
  have hG_lb : G.real A - tail ≤
      ∫ η, (Measure.pi fun _ : Fin n ↦ catMeasure V η).real E ∂G := by
    let f : EuclideanSpace ℝ (Fin V) → ℝ :=
      fun η ↦ (Measure.pi fun _ : Fin n ↦ catMeasure V η).real E
    have hf_int : Integrable f G := integrable_pi_catMeasure_real n ω (fun _ ↦ α₀) E
    have hset_le : ∫ η in A, f η ∂G ≤ ∫ η, f η ∂G := by
      rw [← integral_indicator hA_meas]
      exact integral_mono (hf_int.indicator hA_meas) hf_int
        fun η ↦ by by_cases hηA : η ∈ A <;> simp [hηA, f, measureReal_nonneg]
    have hconst_le : ∫ η in A, (1 - tail) ∂G ≤ ∫ η in A, f η ∂G := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_lt_top G A |>.ne))
        hf_int.integrableOn hA_meas fun η hη ↦ ?_
      have hη_simp : η ∈ Metric.euclideanStdSimplex V :=
        componentPolytope_subset_simplex T ω.topicMap l₀ hη.2
      have := isProbabilityMeasure_catMeasure hη_simp
      have hη_ball : ‖η - x₀‖ < ε₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hη.1
      let B : Set (Fin n → Fin V) := {x | ‖docEmpiricalMean n V x - η‖ < ε₁}
      have hB_sub : B ⊆ E := fun x hx ↦ by
        change ‖docEmpiricalMean n V x - η‖ < ε₁ at hx
        change docEmpiricalMean n V x ∈ Metric.ball x₀ (2 * ε₁)
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖docEmpiricalMean n V x - x₀‖
            = ‖(docEmpiricalMean n V x - η) + (η - x₀)‖ := by congr 1; abel
          _ ≤ ‖docEmpiricalMean n V x - η‖ + ‖η - x₀‖ := norm_add_le _ _
          _ < 2 * ε₁ := by linarith
      have hB_compl : Bᶜ = {x | ε₁ ≤ ‖docEmpiricalMean n V x - η‖} := by
        ext x; simp [B]
      have hcompl_le : (Measure.pi fun _ : Fin n ↦ catMeasure V η).real Bᶜ ≤ tail :=
        hB_compl ▸ measureReal_pi_catMeasure_norm_sub_ge_le n hη_simp hε₁_pos
      have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
      have hB_prob : (Measure.pi fun _ : Fin n ↦ catMeasure V η).real B =
          1 - (Measure.pi fun _ : Fin n ↦ catMeasure V η).real Bᶜ := by
        rw [measureReal_compl hB_meas, probReal_univ]; ring
      have hf_ge : 1 - tail ≤ f η := by
        calc 1 - tail ≤ (Measure.pi fun _ : Fin n ↦ catMeasure V η).real B := by linarith
          _ ≤ f η := measureReal_mono hB_sub
      exact hf_ge
    have hset_const : ∫ _ in A, (1 - tail) ∂G = G.real A * (1 - tail) := by
      rw [setIntegral_const, smul_eq_mul]
    have hGA_le : G.real A * (1 - tail) ≥ G.real A - tail := by
      have h1 : G.real A * tail ≤ 1 * tail :=
        mul_le_mul_of_nonneg_right measureReal_le_one htail_nn
      linarith
    linarith
  have hG_A_lb :
      c₁ * dirichletSmallBallConst J (J - 1) α₀ 1 * ε₁ ^ (max 1 α₀ * (J : ℝ) - 1) ≤
        G.real A := by
    have := isFiniteMeasure_componentMixingMeasure T ω.topicMap l₀ α₀
    have hmass_le : ENNReal.ofReal c₁ * componentMixingMeasure T ω.topicMap l₀ α₀ A ≤ G A := by
      have h1 : ENNReal.ofReal c₁ * componentMixingMeasure T ω.topicMap l₀ α₀ A ≤
          ENNReal.ofReal (ω.pathProb.weights l₀) *
            componentMixingMeasure T ω.topicMap l₀ α₀ A :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (assumpC2_iff.mp hC2 l₀)) le_rfl
      refine h1.trans ?_
      dsimp [G]
      rw [mixingMeasure_def, _root_.sum_apply]
      simpa only [smul_apply, smul_eq_mul] using Finset.single_le_sum
        (f := fun l ↦ ENNReal.ofReal (ω.pathProb.weights l) *
          componentMixingMeasure T ω.topicMap l α₀ A)
        (fun _ _ ↦ zero_le) (DRT.mem_leafFinset T l₀)
    have hmass_real : c₁ * (componentMixingMeasure T ω.topicMap l₀ α₀ A).toReal ≤ G.real A := by
      have hr := ENNReal.toReal_mono (measure_ne_top G A) hmass_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₁.le, ← measureReal_def] at hr
    have hball := componentMixingMeasure_ball_inter_uniform_ge T hJ ω.topicMap l₀ hα₀ hx₀l₀
      hε₁_pos hε₁_le
    nlinarith
  linarith

private lemma statTV_comm {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    statTV P Q = statTV Q P := by
  rw [statTV_def, statTV_def, MeasureTheory.tvDist_comm]

private lemma assumpC2_le_one {K : ℕ} {T : DRT (Fin K)} {c₁ : ℝ}
    {π : Convexity.StdSimplex ℝ T.Leaf} (hC2 : AssumpC2 c₁ π) : c₁ ≤ 1 := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  obtain ⟨l⟩ := T.leaf_nonempty
  have h1 : π.weights l ≤ ∑ l' : T.Leaf, π.weights l' :=
    Finset.single_le_sum (fun l' _ ↦ π.weights_nonneg l') (Finset.mem_univ l)
  rw [π.total_of_fintype] at h1
  exact (assumpC2_iff.mp hC2 l).trans h1

/-- **Theorem 4 (`thm: inverse bound`, small-distance regime `d_{𝒰ℋ} ≤ 4 / J`)**:
under uniform depth `J` and path-probability lower bound `AssumpC2 c₁` for both `ω` and `ω'`,
whenever `unionHausdorff T ω.topicMap ω'.topicMap ≤ 4 / J`,
`inverseBoundConst c₁ J α₀ * d_{𝒰ℋ}^(max 1 α₀ * J - 1)` is bounded above by
`statTV (...) + 6 * V * exp(-n d_{𝒰ℋ}^2 / (8V))`. -/
theorem statTV_modelDocMeasure_ge_inverse_bound (n : ℕ) {K V J : ℕ} {T : DRT (Fin K)}
    (hJ : T.HasUniformDepth J) {α₀ c₁ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (ω ω' : FixedTreeParam T V) (hC2 : AssumpC2 c₁ ω.pathProb)
    (hC2' : AssumpC2 c₁ ω'.pathProb)
    (hd_le : unionHausdorff T ω.topicMap ω'.topicMap ≤ 4 / (J : ℝ)) :
    inverseBoundConst c₁ J α₀ *
        (unionHausdorff T ω.topicMap ω'.topicMap) ^ (max 1 α₀ * (J : ℝ) - 1) ≤
      statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
        6 * (V : ℝ) * Real.exp
          (-((n : ℝ) * (unionHausdorff T ω.topicMap ω'.topicMap) ^ 2 / (8 * (V : ℝ)))) := by
  have hJ_pos : 0 < J := uniformDepth_pos T hJ
  have hJ_real : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  let d : ℝ := unionHausdorff T ω.topicMap ω'.topicMap
  have hd_nn : 0 ≤ d := by
    dsimp [d]; rw [unionHausdorff_def]; exact Metric.hausdorffDist_nonneg
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · obtain ⟨r⟩ := T.nonempty
    have hV_pos : 0 < V := dim_pos_of_mem_euclideanStdSimplex (ω.topicMap.mem_simplex r)
    have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_pos
    have htv_nn : 0 ≤ statTV (modelDocMeasure n ω (fun _ ↦ α₀))
        (modelDocMeasure n ω' (fun _ ↦ α₀)) := by
      rw [statTV_def]; exact mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg
    change inverseBoundConst c₁ J α₀ * d ^ (max 1 α₀ * (J : ℝ) - 1) ≤
      statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
        6 * (V : ℝ) * Real.exp (-((n : ℝ) * d ^ 2 / (8 * (V : ℝ))))
    rw [← hd0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    by_cases hexp : max 1 α₀ * (J : ℝ) - 1 = 0
    · rw [hexp, Real.rpow_zero, mul_one]
      have hJ1 : J = 1 := by
        have h1 : (1 : ℝ) ≤ max 1 α₀ := le_max_left _ _
        have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        have hmul : (J : ℝ) ≤ max 1 α₀ * (J : ℝ) := by nlinarith
        have hJr : (J : ℝ) = 1 := le_antisymm (by linarith) hJ_ge1
        exact_mod_cast hJr
      have hc1_le : c₁ ≤ 1 := assumpC2_le_one hC2
      have hinv_le : inverseBoundConst c₁ J α₀ ≤ 1 := by
        rw [inverseBoundConst_def, hexp, Real.rpow_zero, div_one, hJ1, Nat.sub_self]
        exact (mul_le_mul_of_nonneg_right hc1_le
          (dirichletSmallBallConst_pos (K := 1) le_rfl 0 hα₀ 1).le).trans
          (by simpa using dirichletSmallBallConst_le_one_of_one hα₀ 1)
      linarith
    · rw [Real.zero_rpow hexp, mul_zero]
      linarith
  · let ε₁ : ℝ := d / 4
    have hε₁_pos : 0 < ε₁ := div_pos hd_pos (by norm_num)
    have hε₁_le : ε₁ ≤ 1 / (J : ℝ) :=
      (div_le_div_of_nonneg_right (hd_le : d ≤ 4 / (J : ℝ)) (by norm_num)).trans_eq (by ring)
    have h4ε₁ : 4 * ε₁ = d := by dsimp [ε₁]; ring
    have hC1_eq : inverseBoundConst c₁ J α₀ * d ^ (max 1 α₀ * (J : ℝ) - 1) =
        c₁ * dirichletSmallBallConst J (J - 1) α₀ 1 * ε₁ ^ (max 1 α₀ * (J : ℝ) - 1) := by
      rw [inverseBoundConst_def, show d = ε₁ * 4 by dsimp [ε₁]; ring,
        Real.mul_rpow hε₁_pos.le (by norm_num)]
      have hpow_ne : (4 : ℝ) ^ (max 1 α₀ * (J : ℝ) - 1) ≠ 0 :=
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [hpow_ne]
    have hexp_eq : -2 * (n : ℝ) * ε₁ ^ 2 / (V : ℝ) = -((n : ℝ) * d ^ 2 / (8 * (V : ℝ))) := by
      dsimp [ε₁]; ring
    have hexp_nn : 0 ≤ (V : ℝ) * Real.exp (-((n : ℝ) * d ^ 2 / (8 * (V : ℝ)))) := by positivity
    rcases exists_infDist_ge_unionHausdorff T ω.topicMap ω'.topicMap with
        ⟨x₀, hx₀, hx₀_inf⟩ | ⟨x₀', hx₀', hx₀'_inf⟩
    · have hb := statTV_modelDocMeasure_ge_of_exists_infDist n hJ hα₀ hc₁ ω ω' hC2 hε₁_pos hε₁_le
        ⟨x₀, hx₀, h4ε₁.symm ▸ hx₀_inf⟩
      change inverseBoundConst c₁ J α₀ * d ^ (max 1 α₀ * (J : ℝ) - 1) ≤
        statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
          6 * (V : ℝ) * Real.exp (-((n : ℝ) * d ^ 2 / (8 * (V : ℝ))))
      rw [hC1_eq]; rw [hexp_eq] at hb; linarith
    · have hb := statTV_modelDocMeasure_ge_of_exists_infDist n hJ hα₀ hc₁ ω' ω hC2' hε₁_pos hε₁_le
        ⟨x₀', hx₀', h4ε₁.symm ▸ hx₀'_inf⟩
      change inverseBoundConst c₁ J α₀ * d ^ (max 1 α₀ * (J : ℝ) - 1) ≤
        statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
          6 * (V : ℝ) * Real.exp (-((n : ℝ) * d ^ 2 / (8 * (V : ℝ))))
      rw [hC1_eq, statTV_comm]; rw [hexp_eq] at hb; linarith

/-- **Theorem 4 (large-distance uniform regime `4 / J ≤ d_{𝒰ℋ}`)**:
when `4 / J ≤ unionHausdorff T ω.topicMap ω'.topicMap`, evaluating Lemma 5.2 at radius `1 / J`
yields a uniform inverse lower bound at `ε₀ = 4 / J`. -/
theorem statTV_modelDocMeasure_ge_of_le_unionHausdorff (n : ℕ) {K V J : ℕ} {T : DRT (Fin K)}
    (hJ : T.HasUniformDepth J) {α₀ c₁ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (ω ω' : FixedTreeParam T V) (hC2 : AssumpC2 c₁ ω.pathProb)
    (hC2' : AssumpC2 c₁ ω'.pathProb)
    (hle_d : 4 / (J : ℝ) ≤ unionHausdorff T ω.topicMap ω'.topicMap) :
    inverseBoundConst c₁ J α₀ * (4 / (J : ℝ)) ^ (max 1 α₀ * (J : ℝ) - 1) ≤
      statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
        6 * (V : ℝ) * Real.exp (-((n : ℝ) * (4 / (J : ℝ)) ^ 2 / (8 * (V : ℝ)))) := by
  have hJ_pos : 0 < J := uniformDepth_pos T hJ
  have hJ_real : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  let ε₁ : ℝ := 1 / (J : ℝ)
  have hε₁_pos : 0 < ε₁ := div_pos one_pos hJ_real
  have h4ε₁ : 4 * ε₁ = 4 / (J : ℝ) := by dsimp [ε₁]; ring
  have hC1_eq : inverseBoundConst c₁ J α₀ * (4 / (J : ℝ)) ^ (max 1 α₀ * (J : ℝ) - 1) =
      c₁ * dirichletSmallBallConst J (J - 1) α₀ 1 * ε₁ ^ (max 1 α₀ * (J : ℝ) - 1) := by
    rw [inverseBoundConst_def, show 4 / (J : ℝ) = ε₁ * 4 by dsimp [ε₁]; ring,
      Real.mul_rpow hε₁_pos.le (by norm_num)]
    have hpow_ne : (4 : ℝ) ^ (max 1 α₀ * (J : ℝ) - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hpow_ne]
  have hexp_eq : -2 * (n : ℝ) * ε₁ ^ 2 / (V : ℝ) =
      -((n : ℝ) * (4 / (J : ℝ)) ^ 2 / (8 * (V : ℝ))) := by
    dsimp [ε₁]; ring
  have hexp_nn :
      0 ≤ (V : ℝ) * Real.exp (-((n : ℝ) * (4 / (J : ℝ)) ^ 2 / (8 * (V : ℝ)))) := by positivity
  rcases exists_infDist_ge_unionHausdorff T ω.topicMap ω'.topicMap with ⟨x₀, hx₀, hx₀_inf⟩ |
      ⟨x₀', hx₀', hx₀'_inf⟩
  · have hb := statTV_modelDocMeasure_ge_of_exists_infDist n hJ hα₀ hc₁ ω ω' hC2 hε₁_pos le_rfl
      ⟨x₀, hx₀, (h4ε₁ ▸ hle_d).trans hx₀_inf⟩
    rw [hC1_eq]; rw [hexp_eq] at hb; linarith
  · have hb := statTV_modelDocMeasure_ge_of_exists_infDist n hJ hα₀ hc₁ ω' ω hC2' hε₁_pos le_rfl
      ⟨x₀', hx₀', (h4ε₁ ▸ hle_d).trans hx₀'_inf⟩
    rw [hC1_eq, statTV_comm]; rw [hexp_eq] at hb; linarith

/-- **Theorem 4 (unified global truncated form)**: for every pair `ω, ω'` satisfying `(C2)`, the
truncated radius `r := min (unionHausdorff T ω.topicMap ω'.topicMap) (4 / J)` obeys the inverse
lower bound without case-splitting on `d_{𝒰ℋ} ≤ 4 / J`. -/
theorem statTV_modelDocMeasure_ge_min_unionHausdorff (n : ℕ) {K V J : ℕ} {T : DRT (Fin K)}
    (hJ : T.HasUniformDepth J) {α₀ c₁ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (ω ω' : FixedTreeParam T V) (hC2 : AssumpC2 c₁ ω.pathProb)
    (hC2' : AssumpC2 c₁ ω'.pathProb) :
    let r := min (unionHausdorff T ω.topicMap ω'.topicMap) (4 / (J : ℝ))
    inverseBoundConst c₁ J α₀ * r ^ (max 1 α₀ * (J : ℝ) - 1) ≤
      statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
        6 * (V : ℝ) * Real.exp (-((n : ℝ) * r ^ 2 / (8 * (V : ℝ)))) := by
  intro r
  rcases le_total (unionHausdorff T ω.topicMap ω'.topicMap) (4 / (J : ℝ)) with hd | hd
  · simpa [r, min_eq_left hd] using
      statTV_modelDocMeasure_ge_inverse_bound n hJ hα₀ hc₁ ω ω' hC2 hC2' hd
  · simpa [r, min_eq_right hd] using
      statTV_modelDocMeasure_ge_of_le_unionHausdorff n hJ hα₀ hc₁ ω ω' hC2 hC2' hd

/-- **Theorem 4 (`thm: inverse bound`, existential constant quantifier form)**. -/
theorem exists_inverseBound_consts {J : ℕ} (hJ_pos : 1 ≤ J) :
    ∃ ε₀ > 0, ∀ {c₁ α₀ : ℝ}, 0 < c₁ → 0 < α₀ → ∃ C₁ > 0,
      ∀ {K V : ℕ} (n : ℕ) (T : DRT (Fin K)), T.HasUniformDepth J →
        ∀ (ω ω' : FixedTreeParam T V), AssumpC2 c₁ ω.pathProb → AssumpC2 c₁ ω'.pathProb →
          ∀ {ε : ℝ}, ε ≤ ε₀ → unionHausdorff T ω.topicMap ω'.topicMap < ε →
            C₁ * (unionHausdorff T ω.topicMap ω'.topicMap) ^ (max 1 α₀ * (J : ℝ) - 1) ≤
              statTV (modelDocMeasure n ω (fun _ ↦ α₀)) (modelDocMeasure n ω' (fun _ ↦ α₀)) +
                6 * (V : ℝ) * Real.exp (-((n : ℝ) *
                  (unionHausdorff T ω.topicMap ω'.topicMap) ^ 2 / (8 * (V : ℝ)))) := by
  refine ⟨4 / (J : ℝ), div_pos (by norm_num) (Nat.cast_pos.mpr hJ_pos), fun hc₁ hα₀ ↦
    ⟨inverseBoundConst _ J _, inverseBoundConst_pos hc₁ hJ_pos hα₀, ?_⟩⟩
  intro K V n T hJ ω ω' hC2 hC2' ε hε hd
  exact statTV_modelDocMeasure_ge_inverse_bound n hJ hα₀ hc₁ ω ω' hC2 hC2' (hd.le.trans hε)

end Theorem4InverseBound

/-! ### 4. Appendix D: Union Hausdorff Bound via Matched `L₂` Distance -/

section AppendixDComparison

private lemma hd_polytope_ne_top {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V)
    (l l' : T.Leaf) :
    Metric.hausdorffEDist (componentPolytope T ρ l) (componentPolytope T ρ' l') ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (componentPolytope_nonempty T ρ l) (componentPolytope_nonempty T ρ' l')
    (isCompact_componentPolytope T ρ l).isBounded (isCompact_componentPolytope T ρ' l').isBounded

/-- **Appendix D (intermediate comparison)**: the union Hausdorff distance `unionHausdorff` is
at most the tree-directed Hausdorff distance `treeHausdorff`. -/
theorem unionHausdorff_le_treeHausdorff {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) :
    unionHausdorff T ρ ρ' ≤ treeHausdorff T ρ ρ' := by
  rw [treeHausdorff_def]
  refine le_csInf ⟨_, 1, rfl⟩ ?_
  rintro _ ⟨σ, rfl⟩
  let r : ℝ := ∑ l ∈ T.leafFinset,
    Metric.hausdorffDist (componentPolytope T ρ l) (componentPolytope T ρ' (σ l))
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ Metric.hausdorffDist_nonneg
  rw [unionHausdorff_def]
  refine Metric.hausdorffDist_le_of_infDist hr_nn ?_ ?_
  · intro x hx
    obtain ⟨l, hl⟩ := (mem_unionTopicPolytopes_iff T ρ).mp hx
    have hsub : componentPolytope T ρ' (σ l) ⊆ unionTopicPolytopes T ρ' :=
      fun z hz ↦ (mem_unionTopicPolytopes_iff T ρ').mpr ⟨σ l, hz⟩
    have h1 := Metric.infDist_le_infDist_of_subset (x := x) hsub
      (componentPolytope_nonempty T ρ' (σ l))
    have h2 := Metric.infDist_le_hausdorffDist_of_mem hl (hd_polytope_ne_top T ρ ρ' l (σ l))
    have h3 := Finset.single_le_sum
      (f := fun l' ↦ Metric.hausdorffDist (componentPolytope T ρ l')
        (componentPolytope T ρ' (σ l')))
      (fun _ _ ↦ Metric.hausdorffDist_nonneg) (DRT.mem_leafFinset T l)
    exact (h1.trans h2).trans h3
  · intro y hy
    obtain ⟨l', hl'⟩ := (mem_unionTopicPolytopes_iff T ρ').mp hy
    let l := σ.symm l'
    have hσl : σ l = l' := σ.apply_symm_apply l'
    have hsub : componentPolytope T ρ l ⊆ unionTopicPolytopes T ρ :=
      fun z hz ↦ (mem_unionTopicPolytopes_iff T ρ).mpr ⟨l, hz⟩
    have h1 := Metric.infDist_le_infDist_of_subset (x := y) hsub
      (componentPolytope_nonempty T ρ l)
    have h2 := Metric.infDist_le_hausdorffDist_of_mem (hσl ▸ hl')
      (Metric.hausdorffEDist_comm (s := componentPolytope T ρ l)
        (t := componentPolytope T ρ' (σ l)) ▸ (hd_polytope_ne_top T ρ ρ' l (σ l)))
    rw [Metric.hausdorffDist_comm] at h2
    have h3 := Finset.single_le_sum
      (f := fun l₁ ↦ Metric.hausdorffDist (componentPolytope T ρ l₁)
        (componentPolytope T ρ' (σ l₁)))
      (fun _ _ ↦ Metric.hausdorffDist_nonneg) (DRT.mem_leafFinset T l)
    exact (h1.trans h2).trans h3

private lemma hausdorffDist_componentPolytope_le_sum_perm {K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (ρ ρ' : TopicMap K V) (l l' : T.Leaf)
    (τ : Equiv.Perm (Fin J)) :
    Metric.hausdorffDist (componentPolytope T ρ l) (componentPolytope T ρ' l') ≤
      ∑ j : Fin J,
        ‖ρ (T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j)) -
          ρ' (T.pathVertex l'.1 (Fin.cast (hJ.eq l').symm (τ j)))‖ := by
  have hJ_pos : 0 < J := uniformDepth_pos T hJ
  have : Nonempty (Fin J) := ⟨⟨0, hJ_pos⟩⟩
  let f : Fin J → EuclideanSpace ℝ (Fin V) :=
    fun j ↦ ρ (T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j))
  let g : Fin J → EuclideanSpace ℝ (Fin V) :=
    fun j ↦ ρ' (T.pathVertex l'.1 (Fin.cast (hJ.eq l').symm (τ j)))
  have hrf : Set.range f = componentVertices T ρ l := by
    ext θ; simp only [Set.mem_range, componentVertices_def]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨k, hk⟩ ↦ ⟨Fin.cast (hJ.eq l) k, by simpa [f] using hk⟩⟩
  have hrg : Set.range g = componentVertices T ρ' l' := by
    ext θ; simp only [Set.mem_range, componentVertices_def]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨k, hk⟩ ↦ ⟨τ.symm (Fin.cast (hJ.eq l') k), ?_⟩⟩
    simpa [g] using hk
  rw [componentPolytope_def, componentPolytope_def, ← hrf, ← hrg]
  refine (Metric.hausdorffDist_convexHull_image_le f g).trans (ciSup_le fun j₀ ↦ ?_)
  rw [dist_eq_norm]
  exact Finset.single_le_sum (f := fun j ↦ ‖f j - g j‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ j₀)

/-- **Appendix D**: `treeHausdorff T ρ ρ' ≤ matchedL2Dist T hJ ρ ρ'` under uniform depth `J`. -/
theorem treeHausdorff_le_matchedL2Dist {K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (ρ ρ' : TopicMap K V) :
    treeHausdorff T ρ ρ' ≤ matchedL2Dist T hJ ρ ρ' := by
  rw [matchedL2Dist_def]
  refine le_csInf ⟨_, 1, rfl⟩ ?_
  rintro _ ⟨σ, rfl⟩
  rw [treeHausdorff_def]
  refine (csInf_le (Set.finite_range _).bddBelow ⟨σ, rfl⟩).trans ?_
  refine Finset.sum_le_sum fun l _ ↦ le_csInf ⟨_, 1, rfl⟩ ?_
  rintro _ ⟨τ, rfl⟩
  exact hausdorffDist_componentPolytope_le_sum_perm T hJ ρ ρ' l (σ l) τ

/-- **Appendix D (`Relation between d_{UH} and d_{L_2}`)**:
under uniform depth `J`, the union Hausdorff metric is bounded above by the matched `L₂` distance:
`unionHausdorff T ρ ρ' ≤ matchedL2Dist T hJ ρ ρ'`. -/
theorem unionHausdorff_le_matchedL2Dist {K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (ρ ρ' : TopicMap K V) :
    unionHausdorff T ρ ρ' ≤ matchedL2Dist T hJ ρ ρ' :=
  (unionHausdorff_le_treeHausdorff T ρ ρ').trans (treeHausdorff_le_matchedL2Dist T hJ ρ ρ')

end AppendixDComparison

end Papers.arxiv_2408_14327
