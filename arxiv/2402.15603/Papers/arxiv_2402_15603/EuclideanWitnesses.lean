module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_15603.Proposition4Guarantees
public import Papers.arxiv_2402_15603.Theorem3Guarantees

/-!
# Euclidean Joint Non-Vacuity Witnesses for Algorithms 1 and 2

Formalizes non-degenerate joint-distribution witnesses on `EuclideanSpace ℝ (Fin 2)` confirming
that all standing and hypothesis assumptions in Theorem 2,
Theorem 3, and Proposition 4 hold simultaneously on real
intended-domain objects in `arXiv:2402.15603v2` (`second_version_arXiv_new_template.tex`):

1. **Joint Algorithm 1 Euclidean witness** (`exists_euclidean_optimalFairClassifier_witness`):
   constructs a joint probability law $\mu$ on `EuclideanSpace ℝ (Fin 2) × Bool × Bool` with
   non-null demographic subgroups ($\mu(A = 0) = \mu(A = 1) = 1 / 2$) and distinct non-constant
   halfspace classifiers $h_0, h_1$ ($\alpha = 3 / 4$, $\beta = 1 / 4$, $\Delta_{SP}(h_0, h_1) =
   1 / 2$), instantiating `algorithm1_guarantees_joint` and $\mathrm{err}^*(\mu_0, \mu_1, h_0, h_1,
   0) = 1 / 2$.
2. **End-to-end Algorithm 2 Euclidean witness** (`exists_euclidean_algorithm2_witness`):
   constructs a joint distribution $\mu$, an $8$-sample dataset $D$, subgroup-partitioning
   embeddings $\iota_0, \iota_1 : \mathrm{Fin}\,4 \hookrightarrow \mathrm{Fin}\,8$, a single
   all-feature parameter family `eval : Bool → EuclideanSpace ℝ (Fin 2) × Bool → Bool`
   (non-trivial in both $\theta$ and $a$), and a genuinely approximate-DP mechanism $M$ with
   $\varepsilon = \log 2$ and $\delta = 1 / 4 > 0$ (provably not $(\log 2, 0)$-DP), establishing
   equality of `algorithm2ByAttrClassifierMeasure` and `algorithm2ClassifierMeasure`, $(\log 2 +
   1 + 1, 1 / 4)$-DP of `algorithm2ByAttrClassifierMeasure`, and every privacy, fairness, and
   utility part of `theorem3_guarantees_joint_prop` and `proposition4_guarantees_joint_prop` at
   $n_{\mathrm{post}} = 8$, $\theta = 1 / 2$, $\varepsilon_0 = \varepsilon_1 = 1$, $\eta = 1 / 2$.

## Main declarations

- `Papers.arxiv_2402_15603.exists_euclidean_optimalFairClassifier_witness`: joint-distribution
  non-vacuity witness for Theorem 2 on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2402_15603.exists_euclidean_algorithm2_witness`: end-to-end non-vacuity witness
  for Algorithm 2, Theorem 3 (Parts 1–3), and Proposition 4 (Parts 1–2) on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section III-A, Theorem 2 (`\label{algorithm1guarantees}`, lines 331–338):
    `exists_euclidean_optimalFairClassifier_witness`.
  - Section III-B, Algorithm 2 (`\label{algorithm2}`, lines 378–440), Theorem 3
    (`\label{alg2WHP}`, lines 442–472), and Proposition 4 (`\label{alg2Exp}`, lines 486–504):
    `exists_euclidean_algorithm2_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

section EuclideanWitnesses

private def vec2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, v]

@[simp]
private lemma vec2_zero (u v : ℝ) : vec2 u v 0 = u := by
  simp [vec2]

@[simp]
private lemma vec2_one (u v : ℝ) : vec2 u v 1 = v := by
  simp [vec2]

private lemma measurable_decide_nonneg_coord (k : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ decide (0 ≤ x k)) := by
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
    (EuclideanSpace.proj k).continuous.measurable
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun x : EuclideanSpace ℝ (Fin 2) ↦ decide (0 ≤ x k)) ⁻¹' {false} =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) ⁻¹' Set.Iio 0 := by
      ext x; simp
    rw [hset]
    exact hcoord measurableSet_Iio
  · have hset : (fun x : EuclideanSpace ℝ (Fin 2) ↦ decide (0 ≤ x k)) ⁻¹' {true} =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) ⁻¹' Set.Ici 0 := by
      ext x; simp
    rw [hset]
    exact hcoord measurableSet_Ici

private lemma measurable_decide_coord_sub :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ decide (0 ≤ x 0 - x 1)) := by
  have hc0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hc1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hdiff : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - x 1) := hc0.sub hc1
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun x : EuclideanSpace ℝ (Fin 2) ↦ decide (0 ≤ x 0 - x 1)) ⁻¹' {false} =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - x 1) ⁻¹' Set.Iio 0 := by
      ext x; simp
    rw [hset]
    exact hdiff measurableSet_Iio
  · have hset : (fun x : EuclideanSpace ℝ (Fin 2) ↦ decide (0 ≤ x 0 - x 1)) ⁻¹' {true} =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - x 1) ⁻¹' Set.Ici 0 := by
      ext x; simp
    rw [hset]
    exact hdiff measurableSet_Ici

private def witnessSample8 : Fin 8 → EuclideanSpace ℝ (Fin 2) × Bool × Bool
  | 0 => (vec2 1 1, false, true)
  | 1 => (vec2 1 1, false, true)
  | 2 => (vec2 1 (-1), false, true)
  | 3 => (vec2 (-1) (-1), false, false)
  | 4 => (vec2 (-1) 1, true, false)
  | 5 => (vec2 1 (-1), true, true)
  | 6 => (vec2 (-1) (-1), true, false)
  | 7 => (vec2 (-1) (-1), true, false)

private def embSub0 : Fin 4 ↪ Fin 8 where
  toFun i := ⟨i.1, by omega⟩
  inj' a b h := by ext; exact Fin.mk.inj h

private def embSub1 : Fin 4 ↪ Fin 8 where
  toFun i := ⟨i.1 + 4, by omega⟩
  inj' a b h := by
    ext
    have h1 := Fin.mk.inj h
    omega

private lemma witnessSample8_subgroup_false_prob :
    ((TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool))
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false)) = (2 : ℝ≥0∞)⁻¹ := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
    (measurableSet_subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false)]
  rw [Fin.sum_univ_eight]
  have hF : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, false, y) = 1 :=
    fun x y ↦ Set.indicator_of_mem
      (show (x, false, y) ∈ subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false by simp) _
  have hT : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, true, y) = 0 :=
    fun _ _ ↦ Set.indicator_of_notMem (by simp) _
  dsimp [witnessSample8]
  simp only [hF, hT]
  simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma witnessSample8_subgroup_true_prob :
    ((TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool))
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true)) = (2 : ℝ≥0∞)⁻¹ := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
    (measurableSet_subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true)]
  rw [Fin.sum_univ_eight]
  have hT : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, true, y) = 1 :=
    fun x y ↦ Set.indicator_of_mem
      (show (x, true, y) ∈ subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true by simp) _
  have hF : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, false, y) = 0 :=
    fun _ _ ↦ Set.indicator_of_notMem (by simp) _
  dsimp [witnessSample8]
  simp only [hF, hT]
  simp only [Fintype.card_fin, Nat.cast_ofNat, zero_add]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma condFeatureMarginal_witnessSample8_false :
    condFeatureMarginal
        (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
          Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) false =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (subdatasetOfEmb Prod.fst embSub0 witnessSample8) :
          Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine Measure.ext fun S hS ↦ ?_
  rw [condFeatureMarginal_eq_map, Measure.map_apply measurable_fst hS,
    ProbabilityTheory.cond_apply (measurableSet_subgroupEvent false),
    witnessSample8_subgroup_false_prob, inv_inv]
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      ((measurableSet_subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false).inter
        (measurable_fst hS)),
    TauCeti.Probability.empiricalMeasureOfFintype_apply hS]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [Fin.sum_univ_eight, Fin.sum_univ_four]
  have hF : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false ∩ Prod.fst ⁻¹' S).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, false, y) =
        S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x := by
    intro x _
    by_cases hx : x ∈ S <;> simp [mem_subgroupEvent_iff, hx]
  have hT : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false ∩ Prod.fst ⁻¹' S).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, true, y) = 0 :=
    fun _ _ ↦ Set.indicator_of_notMem (by simp [mem_subgroupEvent_iff]) _
  have he0 : embSub0 0 = 0 := rfl
  have he1 : embSub0 1 = 1 := rfl
  have he2 : embSub0 2 = 2 := rfl
  have he3 : embSub0 3 = 3 := rfl
  rw [subdatasetOfEmb_apply, subdatasetOfEmb_apply, subdatasetOfEmb_apply,
    subdatasetOfEmb_apply, he0, he1, he2, he3]
  dsimp [witnessSample8]
  simp only [hF, hT]
  simp only [add_zero]
  have h8 : (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [← mul_assoc, h8]

private lemma condFeatureMarginal_witnessSample8_true :
    condFeatureMarginal
        (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
          Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) true =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (subdatasetOfEmb Prod.fst embSub1 witnessSample8) :
          Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine Measure.ext fun S hS ↦ ?_
  rw [condFeatureMarginal_eq_map, Measure.map_apply measurable_fst hS,
    ProbabilityTheory.cond_apply (measurableSet_subgroupEvent true),
    witnessSample8_subgroup_true_prob, inv_inv]
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      ((measurableSet_subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true).inter
        (measurable_fst hS)),
    TauCeti.Probability.empiricalMeasureOfFintype_apply hS]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [Fin.sum_univ_eight, Fin.sum_univ_four]
  have hT : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true ∩ Prod.fst ⁻¹' S).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, true, y) =
        S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x := by
    intro x _
    by_cases hx : x ∈ S <;> simp [mem_subgroupEvent_iff, hx]
  have hF : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Bool),
      (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true ∩ Prod.fst ⁻¹' S).indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × Bool × Bool) → ℝ≥0∞) (x, false, y) = 0 :=
    fun _ _ ↦ Set.indicator_of_notMem (by simp [mem_subgroupEvent_iff]) _
  have he0 : embSub1 0 = 4 := rfl
  have he1 : embSub1 1 = 5 := rfl
  have he2 : embSub1 2 = 6 := rfl
  have he3 : embSub1 3 = 7 := rfl
  rw [subdatasetOfEmb_apply, subdatasetOfEmb_apply, subdatasetOfEmb_apply,
    subdatasetOfEmb_apply, he0, he1, he2, he3]
  dsimp [witnessSample8]
  simp only [hF, hT]
  simp only [zero_add]
  have h8 : (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [← mul_assoc, h8]

/-- **Intended-domain joint-distribution witness on `EuclideanSpace ℝ (Fin 2)` for Proposition 1,
Theorem 2 (Algorithm 1), and $\mathrm{err}^*$**: constructs a joint probability distribution $\mu$
over `(EuclideanSpace ℝ (Fin 2)) × Bool × Bool` with $\mu(A = 0) = \mu(A = 1) = 1 / 2$ and two
distinct non-constant measurable halfspace classifiers $h_0, h_1$ attaining subgroup positive rates
$\alpha = 3 / 4$ and $\beta = 1 / 4$ ($\Delta_{SP}(h_0, h_1) = 1 / 2$), satisfying all conclusions
of `algorithm1_guarantees_joint` and `errStar_zero_eq`. -/
theorem exists_euclidean_optimalFairClassifier_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool))
      (_ : IsProbabilityMeasure μ)
      (h₀ h₁ : EuclideanSpace ℝ (Fin 2) → Bool),
      Measurable h₀ ∧ Measurable h₁ ∧
      μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false) ≠ 0 ∧
      μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true) ≠ 0 ∧
      subPosProb (condFeatureMarginal μ false) h₀ = 3 / 4 ∧
      subPosProb (condFeatureMarginal μ true) h₁ = 1 / 4 ∧
      statParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
        (combineDecoupled h₀ h₁) = 1 / 2 ∧
      randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
        (optimalFairClassifier (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          h₀ h₁) = 0 ∧
      randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
        (optimalFairClassifier (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          h₀ h₁) h₀ h₁ = 1 / 2 ∧
      errStar (condFeatureMarginal μ false) (condFeatureMarginal μ true) h₀ h₁ 0 = 1 / 2 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool) :=
    (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
      Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool))
  let h₀ : EuclideanSpace ℝ (Fin 2) → Bool := fun x ↦ decide (0 ≤ x 0)
  let h₁ : EuclideanSpace ℝ (Fin 2) → Bool := fun x ↦ decide (0 ≤ x 1)
  have hh₀ : Measurable h₀ := measurable_decide_nonneg_coord 0
  have hh₁ : Measurable h₁ := measurable_decide_nonneg_coord 1
  have hA₀ : μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false) ≠ 0 := by
    rw [show μ = (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) from rfl,
      witnessSample8_subgroup_false_prob]
    norm_num
  have hA₁ : μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true) ≠ 0 := by
    rw [show μ = (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) from rfl,
      witnessSample8_subgroup_true_prob]
    norm_num
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₀
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₁
  let D₀ := subdatasetOfEmb Prod.fst embSub0 witnessSample8
  let D₁ := subdatasetOfEmb Prod.fst embSub1 witnessSample8
  have hα : subPosProb (condFeatureMarginal μ false) h₀ = 3 / 4 := by
    have he0 : embSub0 0 = 0 := rfl
    have he1 : embSub0 1 = 1 := rfl
    have he2 : embSub0 2 = 2 := rfl
    have he3 : embSub0 3 = 3 := rfl
    rw [show μ = (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) from rfl,
      condFeatureMarginal_witnessSample8_false,
      subPosProb_empiricalMeasureOfFintype D₀ h₀ (hh₀ (MeasurableSet.singleton true)),
      empiricalPosRate_def, Fin.sum_univ_four]
    have hv0 : h₀ (D₀ 0) = true := by simp [D₀, he0, witnessSample8, h₀]
    have hv1 : h₀ (D₀ 1) = true := by simp [D₀, he1, witnessSample8, h₀]
    have hv2 : h₀ (D₀ 2) = true := by simp [D₀, he2, witnessSample8, h₀]
    have hv3 : h₀ (D₀ 3) = false := by simp [D₀, he3, witnessSample8, h₀]
    simp_rw [hv0, hv1, hv2, hv3]
    norm_num
  have hβ : subPosProb (condFeatureMarginal μ true) h₁ = 1 / 4 := by
    have he0 : embSub1 0 = 4 := rfl
    have he1 : embSub1 1 = 5 := rfl
    have he2 : embSub1 2 = 6 := rfl
    have he3 : embSub1 3 = 7 := rfl
    rw [show μ = (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) from rfl,
      condFeatureMarginal_witnessSample8_true,
      subPosProb_empiricalMeasureOfFintype D₁ h₁ (hh₁ (MeasurableSet.singleton true)),
      empiricalPosRate_def, Fin.sum_univ_four]
    have hv0 : h₁ (D₁ 0) = true := by simp [D₁, he0, witnessSample8, h₁]
    have hv1 : h₁ (D₁ 1) = false := by simp [D₁, he1, witnessSample8, h₁]
    have hv2 : h₁ (D₁ 2) = false := by simp [D₁, he2, witnessSample8, h₁]
    have hv3 : h₁ (D₁ 3) = false := by simp [D₁, he3, witnessSample8, h₁]
    simp_rw [hv0, hv1, hv2, hv3]
    norm_num
  have hSP0 : statParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
      (combineDecoupled h₀ h₁) = 1 / 2 := by
    rw [statParityGap_def, groupPosProb_combineDecoupled_false,
      groupPosProb_combineDecoupled_true, hα, hβ]
    norm_num
  have hAlg1 := algorithm1_guarantees_joint μ hA₀ hA₁ h₀ h₁ hh₀ hh₁
  have herr := errStar_zero_eq (condFeatureMarginal μ false) (condFeatureMarginal μ true)
    h₀ h₁ hh₀ hh₁
  rw [hα, hβ] at hAlg1 herr
  norm_num at hAlg1 herr
  exact ⟨μ, inferInstance, h₀, h₁, hh₀, hh₁, hA₀, hA₁, hα, hβ, hSP0, hAlg1.1, hAlg1.2, herr⟩

private noncomputable def rrBool (b : Bool) : Measure Bool :=
  if b then
    (ENNReal.ofReal (2 / 3)) • Measure.dirac true +
      (ENNReal.ofReal (1 / 3)) • Measure.dirac false
  else
    (ENNReal.ofReal (1 / 3)) • Measure.dirac true +
      (ENNReal.ofReal (2 / 3)) • Measure.dirac false

private noncomputable def approxRR {Z : Type*} {n : ℕ} (s : (Fin n → Z) → Bool)
    (D : Fin n → Z) : Measure Bool :=
  (ENNReal.ofReal (3 / 4)) • rrBool (s D) + (ENNReal.ofReal (1 / 4)) • Measure.dirac (s D)

private lemma rrBool_univ (b : Bool) : rrBool b Set.univ = 1 := by
  cases b
  · simp only [rrBool, Bool.false_eq_true, ite_false, add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  · simp only [rrBool, ite_true, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num

private lemma isProbabilityMeasure_approxRR {Z : Type*} {n : ℕ} (s : (Fin n → Z) → Bool)
    (D : Fin n → Z) :
    IsProbabilityMeasure (approxRR s D) := by
  refine ⟨?_⟩
  simp only [approxRR, add_apply, smul_apply, smul_eq_mul, rrBool_univ, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

private lemma approxRR_real_singleton_true {Z : Type*} {n : ℕ} (s : (Fin n → Z) → Bool)
    (D : Fin n → Z) :
    (approxRR s D).real {true} = if s D then 3 / 4 else 1 / 4 := by
  have hdt : Measure.dirac true ({true} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
  have hdf : Measure.dirac false ({true} : Set Bool) = 0 := by
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    exact Set.indicator_of_notMem (by decide) _
  cases hD : s D
  · simp only [MeasureTheory.measureReal_def, approxRR, rrBool, hD, Bool.false_eq_true, ite_false,
      add_apply, smul_apply, smul_eq_mul, hdt, hdf, mul_one, mul_zero, add_zero]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · simp only [MeasureTheory.measureReal_def, approxRR, rrBool, hD, ite_true,
      add_apply, smul_apply, smul_eq_mul, hdt, hdf, mul_one, mul_zero, add_zero]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num

private lemma approxRR_real_singleton_false {Z : Type*} {n : ℕ} (s : (Fin n → Z) → Bool)
    (D : Fin n → Z) :
    (approxRR s D).real {false} = if s D then 1 / 4 else 3 / 4 := by
  have hdt : Measure.dirac true ({false} : Set Bool) = 0 := by
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton false)]
    exact Set.indicator_of_notMem (by decide) _
  have hdf : Measure.dirac false ({false} : Set Bool) = 1 := Measure.dirac_apply_of_mem rfl
  cases hD : s D
  · simp only [MeasureTheory.measureReal_def, approxRR, rrBool, hD, Bool.false_eq_true, ite_false,
      add_apply, smul_apply, smul_eq_mul, hdt, hdf, mul_one, mul_zero, zero_add]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · simp only [MeasureTheory.measureReal_def, approxRR, rrBool, hD, ite_true,
      add_apply, smul_apply, smul_eq_mul, hdt, hdf, mul_one, mul_zero, zero_add, add_zero]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num

private lemma approxRR_real_bound {Z : Type*} {n : ℕ} (s : (Fin n → Z) → Bool)
    (D D' : Fin n → Z) (E : Set Bool) :
    (approxRR s D).real E ≤ Real.exp (Real.log 2) * (approxRR s D').real E + 1 / 4 := by
  have _ := isProbabilityMeasure_approxRR s D
  have _ := isProbabilityMeasure_approxRR s D'
  rw [Real.exp_log (by norm_num)]
  by_cases ht : true ∈ E <;> by_cases hf : false ∈ E
  · have hE : E = Set.univ := by
      ext b; cases b <;> simp [ht, hf]
    rw [hE, probReal_univ, probReal_univ]
    norm_num
  · have hE : E = {true} := by
      ext b; cases b <;> simp [ht, hf]
    rw [hE, approxRR_real_singleton_true, approxRR_real_singleton_true]
    cases s D <;> cases s D' <;> norm_num
  · have hE : E = {false} := by
      ext b; cases b <;> simp [ht, hf]
    rw [hE, approxRR_real_singleton_false, approxRR_real_singleton_false]
    cases s D <;> cases s D' <;> norm_num
  · have hE : E = ∅ := by
      ext b; cases b <;> simp [ht, hf]
    rw [hE, measureReal_empty]
    norm_num

private lemma isDifferentiallyPrivate_approxRR {Z : Type*} {n : ℕ} (s : (Fin n → Z) → Bool) :
    InformationTheory.IsDifferentiallyPrivate (approxRR s) (Real.log 2) (1 / 4) := by
  have _ := isProbabilityMeasure_approxRR s
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro D D' _
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E _
  rw [InformationTheory.approxIndistinguishableReal_iff]
  exact ⟨approxRR_real_bound s D D' E, approxRR_real_bound s D' D E⟩

private lemma not_pure_dp_approxRR {Z : Type*} {n : ℕ} {s : (Fin n → Z) → Bool}
    {D D' : Fin n → Z} (hAdj : InformationTheory.AdjacentDatasets D D')
    (hD : s D = true) (hD' : s D' = false) :
    ¬ InformationTheory.IsDifferentiallyPrivate (approxRR s) (Real.log 2) 0 := by
  intro hPure
  have hInd := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hPure D D' hAdj
  have hIne := (hInd.approxIndistinguishableReal (MeasurableSet.singleton true)).1
  rw [Real.exp_log (by norm_num), add_zero, approxRR_real_singleton_true,
    approxRR_real_singleton_true, hD, hD'] at hIne
  norm_num at hIne

/-- **End-to-end non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for Algorithm 2, Theorem 3,
and Proposition 4** (`arXiv:2402.15603v2`): constructs a joint probability distribution $\mu$ on
`(EuclideanSpace ℝ (Fin 2)) × Bool × Bool`, an $8$-sample dataset $D$, subgroup-partitioning
embeddings $\iota_0, \iota_1 : \mathrm{Fin}\,4 \hookrightarrow \mathrm{Fin}\,8$, a single
all-feature classifier family `eval : Bool → EuclideanSpace ℝ (Fin 2) × Bool → Bool`
(non-trivial in both the parameter $\theta$ and sensitive attribute $a$), and a genuinely
approximate-DP mechanism $M$ satisfying $(\log 2, 1 / 4)$-differential privacy (and provably not
$(\log 2, 0)$-DP) such that `algorithm2ByAttrClassifierMeasure` matches
`algorithm2ClassifierMeasure` on $D$, `algorithm2ByAttrClassifierMeasure` is
$(\log 2 + 1 + 1, 1 / 4)$-DP, every part of `theorem3_guarantees_joint_prop` holds at
$n_{\mathrm{post}} = 8$, $\theta = 1 / 2$, $\varepsilon_0 = \varepsilon_1 = 1$, $\eta = 1 / 2$,
and every part of `proposition4_guarantees_joint_prop` holds at $n = 8$, $\theta = 1 / 2$,
$\varepsilon_0 = \varepsilon_1 = 1$. -/
theorem exists_euclidean_algorithm2_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool))
      (_ : IsProbabilityMeasure μ)
      (D : Fin 8 → EuclideanSpace ℝ (Fin 2) × Bool × Bool)
      (ι₀ ι₁ : Fin 4 ↪ Fin 8)
      (M : (Fin 8 → EuclideanSpace ℝ (Fin 2) × Bool × Bool) → Measure Bool)
      (_ : ∀ D', IsProbabilityMeasure (M D'))
      (eval : Bool → EuclideanSpace ℝ (Fin 2) × Bool → Bool)
      (heval : Measurable (fun p : Bool × (EuclideanSpace ℝ (Fin 2) × Bool) ↦ eval p.1 p.2)),
      (∃ x a, eval true (x, a) ≠ eval false (x, a)) ∧
      (∃ θ x, eval θ (x, false) ≠ eval θ (x, true)) ∧
      μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false) ≠ 0 ∧
      μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true) ≠ 0 ∧
      (∀ i : Fin 8, (∃ j : Fin 4, ι₀ j = i) ↔ (D i).2.1 = false) ∧
      (∀ i : Fin 8, (∃ j : Fin 4, ι₁ j = i) ↔ (D i).2.1 = true) ∧
      InformationTheory.IsDifferentiallyPrivate M (Real.log 2) (1 / 4) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate M (Real.log 2) 0 ∧
      algorithm2ByAttrClassifierMeasure M Prod.fst (fun t ↦ t.2.1) 4 4 eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) 1 1 D =
        algorithm2ClassifierMeasure M Prod.fst ι₀ ι₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) 1 1 D ∧
      InformationTheory.IsDifferentiallyPrivate
        (algorithm2ByAttrClassifierMeasure M Prod.fst (fun t ↦ t.2.1) 4 4 eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) 1 1)
        (Real.log 2 + 1 + 1) (1 / 4) ∧
      InformationTheory.IsDifferentiallyPrivate
        (algorithm2ClassifierMeasure M Prod.fst ι₀ ι₁ eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) 1 1)
        (Real.log 2 + 1 + 1) (1 / 4) ∧
      ProbLe ((M D).prod ((sampleMeasure (condFeatureMarginal μ false)
        (condFeatureMarginal μ true) 4 4).prod (laplacePairMeasure 4 4 1 1))) (1 / 2)
        (fun q ↦ randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2))
        (fun _ ↦
          Real.log (4 / (1 / 2)) / ((8 : ℝ) * (1 / 2) * 1) +
            Real.log (4 / (1 / 2)) / ((8 : ℝ) * (1 - 1 / 2) * 1) +
            Real.sqrt (Real.log (8 / (1 / 2)) * (1 / (2 * (8 : ℝ) * (1 / 2)))) +
            Real.sqrt (Real.log (8 / (1 / 2)) * (1 / (2 * (8 : ℝ) * (1 - 1 / 2))))) ∧
      ProbLe ((M D).prod ((sampleMeasure (condFeatureMarginal μ false)
        (condFeatureMarginal μ true) 4 4).prod (laplacePairMeasure 4 4 1 1))) (1 / 2)
        (fun q ↦ randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true))
        (fun q ↦ alg2ErrStar (condFeatureMarginal μ false) (condFeatureMarginal μ true)
            q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2 +
          (5 / 2 : ℝ) *
            (Real.log (4 / (1 / 2)) / ((8 : ℝ) * (1 / 2) * 1) +
              Real.log (4 / (1 / 2)) / ((8 : ℝ) * (1 - 1 / 2) * 1) +
              Real.sqrt (Real.log (8 / (1 / 2)) * (1 / (2 * (8 : ℝ) * (1 / 2)))) +
              Real.sqrt (Real.log (8 / (1 / 2)) * (1 / (2 * (8 : ℝ) * (1 - 1 / 2)))))) ∧
      ∫ q, randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          ∂((M D).prod ((sampleMeasure (condFeatureMarginal μ false)
            (condFeatureMarginal μ true) 4 4).prod (laplacePairMeasure 4 4 1 1))) ≤
        1 / ((8 : ℝ) * (1 / 2) * 1) + 1 / ((8 : ℝ) * (1 - 1 / 2) * 1) +
          Real.sqrt (1 / (4 * (8 : ℝ) * (1 / 2))) +
          Real.sqrt (1 / (4 * (8 : ℝ) * (1 - 1 / 2))) ∧
      ∫ q, randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
          (privateFairClassifier q.2.1.1 q.2.1.2
            (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2)
          (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true)
          ∂((M D).prod ((sampleMeasure (condFeatureMarginal μ false)
            (condFeatureMarginal μ true) 4 4).prod (laplacePairMeasure 4 4 1 1))) ≤
        (∫ q, alg2ErrStar (condFeatureMarginal μ false) (condFeatureMarginal μ true)
              q.2.1.1 q.2.1.2
              (restrictGroup (eval q.1) false) (restrictGroup (eval q.1) true) q.2.2
            ∂((M D).prod ((sampleMeasure (condFeatureMarginal μ false)
              (condFeatureMarginal μ true) 4 4).prod (laplacePairMeasure 4 4 1 1)))) +
          (5 / 2 : ℝ) *
            (1 / ((8 : ℝ) * (1 / 2) * 1) + 1 / ((8 : ℝ) * (1 - 1 / 2) * 1) +
              Real.sqrt (1 / (4 * (8 : ℝ) * (1 / 2))) +
              Real.sqrt (1 / (4 * (8 : ℝ) * (1 - 1 / 2)))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool) :=
    (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
      Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool))
  let s : (Fin 8 → EuclideanSpace ℝ (Fin 2) × Bool × Bool) → Bool :=
    fun D' ↦ decide (0 ≤ (D' 0).1 0) && !(D' 0).2.1
  let M := approxRR s
  let _ : ∀ D', IsProbabilityMeasure (M D') := isProbabilityMeasure_approxRR s
  let eval : Bool → EuclideanSpace ℝ (Fin 2) × Bool → Bool :=
    fun θ xa ↦
      if θ then (if xa.2 then decide (0 ≤ xa.1 1) else decide (0 ≤ xa.1 0))
      else (if xa.2 then decide (0 ≤ xa.1 0 - xa.1 1) else decide (0 ≤ xa.1 1))
  have heval : Measurable (fun p : Bool × (EuclideanSpace ℝ (Fin 2) × Bool) ↦ eval p.1 p.2) := by
    refine Measurable.ite (measurable_fst (MeasurableSet.singleton true)) ?_ ?_
    · refine Measurable.ite ((measurable_snd.comp measurable_snd) (MeasurableSet.singleton true))
        ?_ ?_
      · exact (measurable_decide_nonneg_coord 1).comp (measurable_fst.comp measurable_snd)
      · exact (measurable_decide_nonneg_coord 0).comp (measurable_fst.comp measurable_snd)
    · refine Measurable.ite ((measurable_snd.comp measurable_snd) (MeasurableSet.singleton true))
        ?_ ?_
      · exact measurable_decide_coord_sub.comp (measurable_fst.comp measurable_snd)
      · exact (measurable_decide_nonneg_coord 1).comp (measurable_fst.comp measurable_snd)
  have hNeθ : ∃ x a, eval true (x, a) ≠ eval false (x, a) :=
    ⟨vec2 1 (-1), false, by simp [eval]⟩
  have hNeA : ∃ θ x, eval θ (x, false) ≠ eval θ (x, true) :=
    ⟨true, vec2 1 (-1), by simp [eval]⟩
  have hA₀ : μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) false) ≠ 0 := by
    rw [show μ = (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) from rfl,
      witnessSample8_subgroup_false_prob]
    norm_num
  have hA₁ : μ (subgroupEvent (X := EuclideanSpace ℝ (Fin 2)) true) ≠ 0 := by
    rw [show μ = (TauCeti.Probability.empiricalMeasureOfFintype witnessSample8 :
        Measure (EuclideanSpace ℝ (Fin 2) × Bool × Bool)) from rfl,
      witnessSample8_subgroup_true_prob]
    norm_num
  have hSub₀ : ∀ i : Fin 8, (∃ j : Fin 4, embSub0 j = i) ↔ (witnessSample8 i).2.1 = false := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> rfl
    · intro hi
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      all_goals cases hi
  have hSub₁ : ∀ i : Fin 8, (∃ j : Fin 4, embSub1 j = i) ↔ (witnessSample8 i).2.1 = true := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> rfl
    · intro hi
      fin_cases i
      · cases hi
      · cases hi
      · cases hi
      · cases hi
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hM : InformationTheory.IsDifferentiallyPrivate M (Real.log 2) (1 / 4) :=
    isDifferentiallyPrivate_approxRR s
  let D' : Fin 8 → EuclideanSpace ℝ (Fin 2) × Bool × Bool :=
    Function.update witnessSample8 0 (vec2 (-1) 1, false, true)
  have hAdj : InformationTheory.AdjacentDatasets witnessSample8 D' := by
    rw [InformationTheory.adjacentDatasets_iff]
    exact ⟨0, fun i hi ↦ (Function.update_of_ne hi _ _).symm⟩
  have hnot : ¬ InformationTheory.IsDifferentiallyPrivate M (Real.log 2) 0 :=
    not_pure_dp_approxRR hAdj
      (by simp only [s, witnessSample8, vec2_zero]; norm_num)
      (by simp only [s, D', Function.update_self, vec2_zero]; norm_num)
  have hByAttrEq :
      algorithm2ByAttrClassifierMeasure M Prod.fst (fun t ↦ t.2.1) 4 4 eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) 1 1 witnessSample8 =
        algorithm2ClassifierMeasure M Prod.fst embSub0 embSub1 eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) 1 1 witnessSample8 :=
    algorithm2ByAttrClassifierMeasure_eq_algorithm2ClassifierMeasure M Prod.fst (fun t ↦ t.2.1)
      embSub0 embSub1 eval (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const))
      1 1 witnessSample8 hSub₀ hSub₁
  have hByAttrDP :
      InformationTheory.IsDifferentiallyPrivate
        (algorithm2ByAttrClassifierMeasure M Prod.fst (fun t ↦ t.2.1) 4 4 eval
          (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) 1 1)
        (Real.log 2 + 1 + 1) (1 / 4) :=
    isDifferentiallyPrivate_algorithm2ByAttr Prod.fst (fun t ↦ t.2.1) 4 4 eval
      (fun _ _ ↦ heval.comp (measurable_id.prodMk measurable_const)) hM zero_lt_one zero_lt_one
  have hThm3 := theorem3_guarantees_joint_prop μ hA₀ hA₁ 8 (1 / 2)
    (by norm_num) (by norm_num) (M witnessSample8) Prod.fst embSub0 embSub1 eval heval hM
    zero_lt_one zero_lt_one (η := 1 / 2) (by norm_num) (by norm_num)
  have hProp4 := proposition4_guarantees_joint_prop (n₀ := 4) (n₁ := 4) μ hA₀ hA₁
    (M witnessSample8) 8 (1 / 2) (by norm_num) (by norm_num) eval heval zero_lt_one zero_lt_one
  simp only [Nat.cast_ofNat] at hThm3 hProp4
  exact ⟨μ, inferInstance, witnessSample8, embSub0, embSub1, M, inferInstance,
    eval, heval, hNeθ, hNeA, hA₀, hA₁, hSub₀, hSub₁, hM, hnot, hByAttrEq, hByAttrDP,
    hThm3.1, hThm3.2.1, hThm3.2.2, hProp4.1, hProp4.2⟩

end EuclideanWitnesses

end Papers.arxiv_2402_15603
