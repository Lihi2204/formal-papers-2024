module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, Shay Sadovsky,
   "A refinement of the \v{S}id\'ak-Khatri inequality and a strong Gaussian correlation
   conjecture", arXiv:2407.15684, https://arxiv.org/abs/2407.15684. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, and Shay Sadovsky,
"A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture",
arXiv:2407.15684 (v1), https://arxiv.org/abs/2407.15684. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_15684/README.md.
-/

public import Papers.arxiv_2407_15684.Defs
public import Papers.arxiv_2407_15684.RefinedSidak

import PaperLib.Probability.GaussianCorrelation.Anderson
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Probabilistic Refined Šidák–Khatri Inequality and Confidence-Rectangle Rescaling

Formalization of Section 1 (`Theorem 1`, Equations (1)–(2)) and
Section 3.1 (`Remark 10`) of Assouline, Chor, and Sadovsky,
*A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture*
(`arXiv:2407.15684v1`):

1. **Single-coordinate refined Šidák–Khatri inequality (`HasGaussianLaw.refined_sidak_single`,
   Equation (1))**: for any centered jointly Gaussian real random variables `X : Fin n → Ω → ℝ`,
   any coordinate `k : Fin n`, and any `a : ℝ≥0∞`,
   `P {|X k| ≤ 1} * P {|X k| ≤ 1 + a ∧ ∀ j ≠ k, |X j| ≤ 1} ≤`
   `P {|X k| ≤ 1 + a} * P {∀ i, |X i| ≤ 1}`.
2. **Iterated product and supremum-ratio refinements (`HasGaussianLaw.refined_sidak_prod`,
   `HasGaussianLaw.refined_sidak_ratio_le`, `HasGaussianLaw.iSup_refined_sidak_ratio_le`,
   Equation (2))**: iterates the single-coordinate inequality across coordinates to obtain
   `(∏ i, P {|X i| ≤ 1}) * P {∀ i, |X i| ≤ 1 + a i} ≤`
   `(∏ i, P {|X i| ≤ 1 + a i}) * P {∀ i, |X i| ≤ 1}`, recovers the classical Šidák–Khatri
   inequality at `a = ∞` (`HasGaussianLaw.sidak_khatri_le`), and proves positivity of
   orthant-rectangle probabilities (`HasGaussianLaw.pos_measureReal_abs_le`) to state the
   real-valued ratio and supremum bounds.
3. **Confidence-rectangle rescaling (`HasGaussianLaw.refined_sidak_rescaled_ratio_le`,
   `HasGaussianLaw.confidence_rectangle_level_ge`, Remark 10 `\label{rem:confidence-interval}`) and
   correlated bivariate witness (`refined_sidak_fin_two_witness`)**: rescales `Y_i = X_i / c_i` to
   show that `P {∀ i, |X i| ≤ c i} / ∏ i, P {|X i| ≤ c i}` is antitone in each `c_i > 0` and
   that any `a ≥ 0` with ratio `A` improves a Šidák confidence level `1 - α` to at least
   `A * (1 - α)`.

## Main declarations

- `HasGaussianLaw.refined_sidak_single`
- `HasGaussianLaw.refined_sidak_prod`, `HasGaussianLaw.sidak_khatri_le`
- `HasGaussianLaw.pos_measureReal_abs_le`, `HasGaussianLaw.refined_sidak_ratio_le`,
  `HasGaussianLaw.iSup_refined_sidak_ratio_le`
- `HasGaussianLaw.refined_sidak_rescaled_ratio_le`,
  `HasGaussianLaw.confidence_rectangle_level_ge`
- `refined_sidak_fin_two_witness`

## Source correspondence

- Source file: `Arxiv-Note.tex` (`arXiv:2407.15684v1`)
  - Theorem 1 (`\label{thm:refined-sidak-prob}`, lines 240–252 and 397–415):
    `HasGaussianLaw.refined_sidak_single`, `HasGaussianLaw.refined_sidak_prod`,
    `HasGaussianLaw.refined_sidak_ratio_le`, `HasGaussianLaw.iSup_refined_sidak_ratio_le`,
    `HasGaussianLaw.sidak_khatri_le`, `refined_sidak_fin_two_witness`
  - Remark 10 (`\label{rem:confidence-interval}`, lines 417–428):
    `HasGaussianLaw.refined_sidak_rescaled_ratio_le`,
    `HasGaussianLaw.confidence_rectangle_level_ge`
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2407_15684

/-! ### 1. Single-Coordinate Refined Šidák–Khatri Inequality (Equation (1)) -/

section SingleCoordinate

private lemma measurableSet_euclidean_ofReal_abs_le' {n : ℕ} (r : Fin n → ℝ≥0∞) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, ENNReal.ofReal |x i| ≤ r i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, ENNReal.ofReal |x i| ≤ r i} =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal |x i| ≤ r i} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (ENNReal.continuous_ofReal.comp
      (continuous_abs.comp (EuclideanSpace.proj i).continuous)) continuous_const).measurableSet

private lemma convex_euclidean_ofReal_abs_le' {n : ℕ} (r : Fin n → ℝ≥0∞) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, ENNReal.ofReal |x i| ≤ r i} := by
  intro x hx y hy a b ha hb hab i
  change ENNReal.ofReal |a * x i + b * y i| ≤ r i
  have habs : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
    calc
      |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    ENNReal.ofReal |a * x i + b * y i|
        ≤ ENNReal.ofReal (a * |x i| + b * |y i|) := ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal a * ENNReal.ofReal |x i| + ENNReal.ofReal b * ENNReal.ofReal |y i| := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    _ ≤ ENNReal.ofReal a * r i + ENNReal.ofReal b * r i :=
          add_le_add (mul_le_mul_right (hx i) _) (mul_le_mul_right (hy i) _)
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * r i := (add_mul _ _ _).symm
    _ = r i := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- **Single-coordinate refined Šidák–Khatri inequality** (`\label{thm:refined-sidak-prob}`,
Equation (1)): for any centered jointly Gaussian family `X : Fin n → Ω → ℝ`, any coordinate
`k : Fin n`, and any `a : ℝ≥0∞`,
`P {|X k| ≤ 1} * P {|X k| ≤ 1 + a ∧ ∀ j ≠ k, |X j| ≤ 1} ≤`
`P {|X k| ≤ 1 + a} * P {∀ i, |X i| ≤ 1}`. -/
theorem HasGaussianLaw.refined_sidak_single
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (k : Fin n) (a : ℝ≥0∞) :
    P {ω | ENNReal.ofReal |X k ω| ≤ 1} *
        P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a ∧ ∀ j ≠ k, ENNReal.ofReal |X j ω| ≤ 1} ≤
      P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a} *
        P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1} := by
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω
  have hΦ : HasGaussianLaw Φ P := hX.toLp_pi 2
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := P.map Φ
  have : IsGaussian μ := hΦ.isGaussian_map
  have hμ_mean : ∫ x, x ∂μ = 0 := by
    ext i
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integral_comp_id_comm
      (IsGaussian.hasGaussianLaw_id (μ := μ)).integrable
    have hmap : ∫ x, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x ∂μ = 0 := by
      rw [integral_map hΦ.aemeasurable (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
      exact hmean i
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (∫ x, x ∂μ) = 0
    exact hproj.symm.trans hmap
  obtain ⟨L, hL⟩ := IsGaussian.exists_stdGaussian_map μ hμ_mean
  let E₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
  let Box : (Fin n → ℝ≥0∞) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun r ↦ {x | ∀ i, ENNReal.ofReal |x i| ≤ r i}
  have hpull : ∀ r : Fin n → ℝ≥0∞,
      P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ r i} = stdGaussian E₀ (L ⁻¹' Box r) := fun r ↦ by
    have hm : MeasurableSet (Box r) := measurableSet_euclidean_ofReal_abs_le' r
    have h1 : P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ r i} = μ (Box r) := by
      rw [Measure.map_apply_of_aemeasurable hΦ.aemeasurable hm]
      rfl
    rw [h1, hL, Measure.map_apply L.continuous.measurable hm]
  let s : Fin n → ℝ≥0∞ := Function.update (fun _ ↦ 1) k (1 + a)
  let topBox : ℝ≥0∞ → (Fin n → ℝ≥0∞) := fun b ↦ Function.update (fun _ ↦ ⊤) k b
  have hsingle_eq : ∀ b : ℝ≥0∞,
      {ω | ENNReal.ofReal |X k ω| ≤ b} = {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ topBox b i} := by
    intro b
    ext ω
    simp only [mem_ofPred_eq, topBox]
    constructor
    · intro hk i
      by_cases hik : i = k
      · subst hik
        simpa using hk
      · simp [hik]
    · intro hall
      simpa using hall k
  have hjoint_eq :
      {ω | ENNReal.ofReal |X k ω| ≤ 1 + a ∧ ∀ j ≠ k, ENNReal.ofReal |X j ω| ≤ 1} =
        {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ s i} := by
    ext ω
    simp only [mem_ofPred_eq, s]
    constructor
    · rintro ⟨hk, hrest⟩ i
      by_cases hik : i = k
      · subst hik
        simpa using hk
      · simpa [hik] using hrest i hik
    · intro hall
      exact ⟨by simpa using hall k, fun j hjk ↦ by simpa [hjk] using hall j⟩
  let K : Set E₀ := L ⁻¹' Box s
  let u : E₀ := (InnerProductSpace.toDual ℝ E₀).symm ((EuclideanSpace.proj k).comp L)
  let T : Set E₀ := {y | |⟪y, u⟫| ≤ 1}
  have hu_apply : ∀ y : E₀, ⟪y, u⟫ = (L y) k := fun y ↦ by
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ E₀) u y = (L y) k
    simp [u]
  have hK_conv : Convex ℝ K := (convex_euclidean_ofReal_abs_le' s).linear_preimage L.toLinearMap
  have hK_sym : ∀ y ∈ K, -y ∈ K := fun y hy i ↦ by
    simpa only [K, Box, mem_preimage, mem_ofPred_eq, map_neg, PiLp.neg_apply, abs_neg] using hy i
  have hT_eq : T = L ⁻¹' Box (topBox 1) := by
    ext y
    simp only [T, Box, topBox, mem_ofPred_eq, mem_preimage, hu_apply]
    constructor
    · intro hy i
      by_cases hik : i = k
      · subst hik
        simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hy
      · simp [hik]
    · intro hall
      have hk := hall k
      simp only [Function.update_self] at hk
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hk
      exact hk
  have hKT_inter : K ∩ T = L ⁻¹' Box (fun _ ↦ 1) := by
    ext y
    simp only [K, T, Box, mem_inter_iff, mem_preimage, mem_ofPred_eq, hu_apply, s]
    constructor
    · rintro ⟨hyK, hyT⟩ i
      by_cases hik : i = k
      · subst hik
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hyT
      · simpa [hik] using hyK i
    · intro hall
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hik : i = k
        · rw [hik]
          simp only [Function.update_self]
          exact (hall k).trans le_self_add
        · simpa [hik] using hall i
      · have hk := hall k
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hk
        exact hk
  have hKT_hull : convexHull ℝ (K ∪ T) ⊆ L ⁻¹' Box (topBox (1 + a)) := by
    refine convexHull_min (Set.union_subset ?_ ?_)
      ((convex_euclidean_ofReal_abs_le' (topBox (1 + a))).linear_preimage L.toLinearMap)
    · intro y hy i
      simp only [topBox]
      by_cases hik : i = k
      · rw [hik]
        simpa [s] using hy k
      · simp [hik]
    · intro y hy i
      simp only [T, topBox, mem_ofPred_eq, hu_apply] at hy ⊢
      by_cases hik : i = k
      · rw [hik]
        simp only [Function.update_self]
        have h1 : ENNReal.ofReal |(L y) k| ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hy
        exact h1.trans le_self_add
      · simp [hik]
  rw [hsingle_eq 1, hjoint_eq, hsingle_eq (1 + a),
    hpull (topBox 1), hpull s, hpull (topBox (1 + a)), hpull (fun _ ↦ 1),
    mul_comm (stdGaussian E₀ (L ⁻¹' Box (topBox 1))) (stdGaussian E₀ (L ⁻¹' Box s)),
    ← hT_eq]
  calc
    stdGaussian E₀ K * stdGaussian E₀ T
        ≤ stdGaussian E₀ (convexHull ℝ (K ∪ T)) * stdGaussian E₀ (K ∩ T) :=
          stdGaussian_mul_le_convexHull_union_mul_inter_slab hK_conv hK_sym u
    _ ≤ stdGaussian E₀ (L ⁻¹' Box (topBox (1 + a))) * stdGaussian E₀ (L ⁻¹' Box (fun _ ↦ 1)) := by
          rw [hKT_inter]
          exact mul_le_mul' (measure_mono hKT_hull) le_rfl

end SingleCoordinate

/-! ### 2. Iterated Product and Supremum-Ratio Refined Šidák–Khatri Inequalities -/

section IteratedSidak

private lemma hasGaussianLaw_rescale_subset
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    {m : ℕ} (e : Fin m → Fin n) (c : Fin m → ℝ) :
    HasGaussianLaw (fun ω (j : Fin m) ↦ (c j)⁻¹ * X (e j) ω) P := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin m ↦ (c j)⁻¹ • ContinuousLinearMap.proj (e j)
  exact hX.map_fun L

/-- **Iterated product refined Šidák–Khatri inequality** (`\label{thm:refined-sidak-prob}`,
Equation (2) in `ℝ≥0∞` product form): for any centered jointly Gaussian family `X : Fin n → Ω → ℝ`
and any `a : Fin n → ℝ≥0∞`,
`(∏ i, P {|X i| ≤ 1}) * P {∀ i, |X i| ≤ 1 + a i} ≤`
`(∏ i, P {|X i| ≤ 1 + a i}) * P {∀ i, |X i| ≤ 1}`. -/
theorem HasGaussianLaw.refined_sidak_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (a : Fin n → ℝ≥0∞) :
    (∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ 1}) *
        P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1 + a i} ≤
      (∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ 1 + a i}) *
        P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1} := by
  let b : ℕ → Fin n → ℝ≥0∞ := fun m i ↦ if i.1 < m then 1 + a i else 1
  have hbn : ∀ i : Fin n, 1 + a i = b n i := fun i ↦ by simp [b, i.2]
  simp_rw [hbn]
  have hind : ∀ m : ℕ, m ≤ n →
      (∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ 1}) *
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ b m i} ≤
        (∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ b m i}) *
          P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1} := by
    intro m
    induction m with
    | zero =>
      intro _
      have hb0 : b 0 = fun _ ↦ 1 := by
        ext i
        simp [b]
      rw [hb0, mul_comm]
    | succ m ih =>
      intro hm1
      classical
      have hm : m < n := Nat.lt_of_succ_le hm1
      let k : Fin n := ⟨m, hm⟩
      let I : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬(i.1 < m ∧ a i = ⊤)
      let e : Fin I.card ≃ I := I.equivFin.symm
      have hkI : k ∈ I := by
        simp [I, k]
      let j₀ : Fin I.card := e.symm ⟨k, hkI⟩
      have he_j₀ : (e j₀).1 = k := by
        simp [j₀]
      let c : Fin I.card → ℝ := fun j ↦ if (e j).1.1 < m then 1 + (a (e j)).toReal else 1
      have hc_ge_one : ∀ j : Fin I.card, 1 ≤ c j := fun j ↦ by
        dsimp only [c]
        split_ifs
        · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
        · exact le_rfl
      have hc_pos : ∀ j : Fin I.card, 0 < c j := fun j ↦ zero_lt_one.trans_le (hc_ge_one j)
      have hc_j₀ : c j₀ = 1 := by
        simp [c, he_j₀, k]
      let Y : Fin I.card → Ω → ℝ := fun j ω ↦ (c j)⁻¹ * X (e j) ω
      have hY : HasGaussianLaw (fun ω j ↦ Y j ω) P :=
        hasGaussianLaw_rescale_subset hX (fun j ↦ (e j).1) c
      have hY_mean : ∀ j : Fin I.card, ∫ ω, Y j ω ∂P = 0 := fun j ↦ by
        simp only [Y, integral_const_mul, hmean, mul_zero]
      have hY_coord_eq : ∀ (j : Fin I.card) (ω : Ω),
          (ENNReal.ofReal |Y j ω| ≤ 1) ↔ (ENNReal.ofReal |X (e j) ω| ≤ b m (e j)) := by
        intro j ω
        simp only [Y, b]
        by_cases hjm : (e j).1.1 < m
        · have ha_ne_top : a (e j) ≠ ⊤ := by
            have hmem : (e j).1 ∈ I := (e j).2
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hmem
            exact hmem hjm
          have hcj : c j = 1 + (a (e j)).toReal := by simp [c, hjm]
          have h1a : (1 : ℝ≥0∞) + a (e j) = ENNReal.ofReal (c j) := by
            rw [hcj, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
              ENNReal.ofReal_one, ENNReal.ofReal_toReal ha_ne_top]
          simp only [hjm, ↓reduceIte]
          rw [h1a, abs_mul, abs_of_pos (inv_pos.mpr (hc_pos j)),
            ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
            ENNReal.ofReal_le_ofReal_iff (hc_pos j).le,
            inv_mul_le_iff₀ (hc_pos j), mul_one]
        · have hcj : c j = 1 := by simp [c, hjm]
          simp [hjm, hcj]
      have hset_bm : {ω | ∀ j : Fin I.card, ENNReal.ofReal |Y j ω| ≤ 1} =
          {ω | ∀ i : Fin n, ENNReal.ofReal |X i ω| ≤ b m i} := by
        ext ω
        simp only [mem_ofPred_eq, hY_coord_eq]
        constructor
        · intro hall i
          by_cases hiI : i ∈ I
          · have h := hall (e.symm ⟨i, hiI⟩)
            rwa [Equiv.apply_symm_apply] at h
          · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
            push Not at hiI
            obtain ⟨him, hatop⟩ := hiI
            simp [b, him, hatop]
        · intro hall j
          exact hall (e j).1
      have hset_bm1 :
          {ω | ENNReal.ofReal |Y j₀ ω| ≤ 1 + a k ∧ ∀ j ≠ j₀, ENNReal.ofReal |Y j ω| ≤ 1} =
            {ω | ∀ i : Fin n, ENNReal.ofReal |X i ω| ≤ b (m + 1) i} := by
        ext ω
        simp only [mem_ofPred_eq, hY_coord_eq, Y, hc_j₀, inv_one, one_mul, he_j₀]
        constructor
        · rintro ⟨hk, hrest⟩ i
          by_cases hik : i = k
          · rw [hik]
            simp only [b, k, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
            exact hk
          · have hlt_iff : (i.1 < m + 1) ↔ (i.1 < m) := by
              have hne_val : i.1 ≠ m := fun h ↦ hik (Fin.ext h)
              omega
            by_cases hiI : i ∈ I
            · have hjne : e.symm ⟨i, hiI⟩ ≠ j₀ := by
                intro h
                apply hik
                have := congrArg (fun j ↦ (e j).1) h
                simpa [he_j₀] using this
              have hbi := hrest (e.symm ⟨i, hiI⟩) hjne
              rw [Equiv.apply_symm_apply] at hbi
              simpa [b, hlt_iff] using hbi
            · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
              push Not at hiI
              obtain ⟨him, hatop⟩ := hiI
              simp [b, hlt_iff.mpr him, hatop]
        · intro hall
          refine ⟨?_, fun j hj ↦ ?_⟩
          · have hk := hall k
            simpa [b, k] using hk
          · have hne : (e j).1 ≠ k := by
              intro h
              apply hj
              apply e.injective
              exact Subtype.ext (h.trans he_j₀.symm)
            have hlt_iff : ((e j).1.1 < m + 1) ↔ ((e j).1.1 < m) := by
              have hne_val : (e j).1.1 ≠ m := fun h ↦ hne (Fin.ext h)
              omega
            have hbi := hall (e j).1
            simpa [b, hlt_iff] using hbi
      have hsingle := HasGaussianLaw.refined_sidak_single hY hY_mean j₀ (a k)
      have hsingle' :
          P {ω | ENNReal.ofReal |X k ω| ≤ 1} *
              P {ω | ∀ i : Fin n, ENNReal.ofReal |X i ω| ≤ b (m + 1) i} ≤
            P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a k} *
              P {ω | ∀ i : Fin n, ENNReal.ofReal |X i ω| ≤ b m i} := by
        rw [hset_bm, hset_bm1] at hsingle
        simpa only [Y, hc_j₀, inv_one, one_mul, he_j₀] using hsingle
      let P1 : ℝ≥0∞ := ∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ 1}
      let Pm : ℝ≥0∞ := ∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ b m i}
      let Pm1 : ℝ≥0∞ := ∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ b (m + 1) i}
      have hprod_rel : Pm1 * P {ω | ENNReal.ofReal |X k ω| ≤ 1} =
          Pm * P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a k} := by
        dsimp only [Pm1, Pm]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have herase : ∏ i ∈ Finset.univ.erase k, P {ω | ENNReal.ofReal |X i ω| ≤ b (m + 1) i} =
            ∏ i ∈ Finset.univ.erase k, P {ω | ENNReal.ofReal |X i ω| ≤ b m i} := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hik : i ≠ k := (Finset.mem_erase.mp hi).1
          have hlt_iff : (i.1 < m + 1) ↔ (i.1 < m) := by
            have hne_val : i.1 ≠ m := fun h ↦ hik (Fin.ext h)
            omega
          simp [b, hlt_iff]
        have hbmk : b m k = 1 := by simp [b, k]
        have hbm1k : b (m + 1) k = 1 + a k := by simp [b, k]
        rw [herase, hbmk, hbm1k]
        ring
      have hih := ih hm.le
      change P1 * P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ b (m + 1) i} ≤
        Pm1 * P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1}
      by_cases hPk0 : P {ω | ENNReal.ofReal |X k ω| ≤ 1} = 0
      · have hP10 : P1 = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hPk0
        rw [hP10, zero_mul]
        exact zero_le
      · have hPk_top : P {ω | ENNReal.ofReal |X k ω| ≤ 1} ≠ ⊤ := measure_ne_top _ _
        refine (ENNReal.mul_le_mul_iff_left hPk0 hPk_top).mp ?_
        calc
          P1 * P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ b (m + 1) i} *
                P {ω | ENNReal.ofReal |X k ω| ≤ 1}
              = P1 * (P {ω | ENNReal.ofReal |X k ω| ≤ 1} *
                  P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ b (m + 1) i}) := by ring
          _ ≤ P1 * (P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a k} *
                  P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ b m i}) :=
                mul_le_mul' le_rfl hsingle'
          _ = P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a k} *
                (P1 * P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ b m i}) := by ring
          _ ≤ P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a k} *
                (Pm * P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1}) :=
                mul_le_mul' le_rfl hih
          _ = (Pm * P {ω | ENNReal.ofReal |X k ω| ≤ 1 + a k}) *
                P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1} := by ring
          _ = Pm1 * P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1} *
                P {ω | ENNReal.ofReal |X k ω| ≤ 1} := by rw [← hprod_rel]; ring
  exact hind n le_rfl

/-- **Classical Šidák–Khatri inequality** (recovered from `HasGaussianLaw.refined_sidak_prod` at
`a i = ⊤`): for any centered jointly Gaussian family `X : Fin n → Ω → ℝ`,
`∏ i, P {|X i| ≤ 1} ≤ P {∀ i, |X i| ≤ 1}`. -/
theorem HasGaussianLaw.sidak_khatri_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∏ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ 1} ≤
      P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1} := by
  have h := HasGaussianLaw.refined_sidak_prod hX hmean (fun _ ↦ ⊤)
  have huniv : ∀ i : Fin n, P {ω | ENNReal.ofReal |X i ω| ≤ 1 + (⊤ : ℝ≥0∞)} = 1 := fun i ↦ by
    have heq : {ω | ENNReal.ofReal |X i ω| ≤ 1 + (⊤ : ℝ≥0∞)} = Set.univ := by
      ext ω
      simp
    rw [heq, measure_univ]
  have hall : P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1 + (⊤ : ℝ≥0∞)} = 1 := by
    have heq : {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1 + (⊤ : ℝ≥0∞)} = Set.univ := by
      ext ω
      simp
    rw [heq, measure_univ]
  simpa only [huniv, Finset.prod_const_one, hall, mul_one, one_mul] using h

/-- **Strict positivity of centered orthant-rectangle Gaussian probabilities**: for any centered
jointly Gaussian family `X : Fin n → Ω → ℝ` and strictly positive radii `r : Fin n → ℝ`,
`0 < P.real {ω | ∀ i, |X i ω| ≤ r i}`. -/
theorem HasGaussianLaw.pos_measureReal_abs_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    0 < P.real {ω | ∀ i, |X i ω| ≤ r i} := by
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω
  have hΦ : HasGaussianLaw Φ P := hX.toLp_pi 2
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := P.map Φ
  have : IsGaussian μ := hΦ.isGaussian_map
  have hμ_mean : ∫ x, x ∂μ = 0 := by
    ext i
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integral_comp_id_comm
      (IsGaussian.hasGaussianLaw_id (μ := μ)).integrable
    have hmap : ∫ x, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x ∂μ = 0 := by
      rw [integral_map hΦ.aemeasurable (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
      exact hmean i
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (∫ x, x ∂μ) = 0
    exact hproj.symm.trans hmap
  obtain ⟨L, hL⟩ := IsGaussian.exists_stdGaussian_map μ hμ_mean
  let E₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
  let Box : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i| ≤ r i}
  let OpenBox : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i| < r i}
  have hBox_meas : MeasurableSet Box := by
    have heq : Box = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| ≤ r i} := by
      ext x
      simp [Box]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous)
        continuous_const).measurableSet
  have hOpen_open : IsOpen OpenBox := by
    have heq : OpenBox = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| < r i} := by
      ext x
      simp [OpenBox]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const
  have h0_mem : (0 : E₀) ∈ L ⁻¹' OpenBox := by
    intro i
    simp [hr i]
  have hsupp : (0 : E₀) ∈ (stdGaussian E₀).support := by
    simp [TauCeti.Probability.support_stdGaussian]
  have hpos_open : 0 < stdGaussian E₀ (L ⁻¹' OpenBox) :=
    (Measure.mem_support_iff_forall (0 : E₀)).mp hsupp _
      ((hOpen_open.preimage L.continuous).mem_nhds h0_mem)
  have hpos_box : 0 < P {ω | ∀ i, |X i ω| ≤ r i} := by
    have h1 : P {ω | ∀ i, |X i ω| ≤ r i} = μ Box := by
      rw [Measure.map_apply_of_aemeasurable hΦ.aemeasurable hBox_meas]
      rfl
    rw [h1, hL, Measure.map_apply L.continuous.measurable hBox_meas]
    exact hpos_open.trans_le (measure_mono fun y hy i ↦ (hy i).le)
  exact ENNReal.toReal_pos hpos_box.ne' (measure_ne_top _ _)

/-- **Real-valued refined Šidák–Khatri ratio inequality** (`\label{thm:refined-sidak-prob}`,
Equation (2)): for any centered jointly Gaussian family `X : Fin n → Ω → ℝ` and any
`a : Fin n → ℝ` with `∀ i, 0 ≤ a i`,
`P.real {ω | ∀ i, |X i ω| ≤ 1 + a i} / (∏ i, P.real {|X i| ≤ 1 + a i}) ≤`
`P.real {ω | ∀ i, |X i ω| ≤ 1} / (∏ i, P.real {|X i| ≤ 1})`. -/
theorem HasGaussianLaw.refined_sidak_ratio_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    P.real {ω | ∀ i, |X i ω| ≤ 1 + a i} / (∏ i : Fin n, P.real {ω | |X i ω| ≤ 1 + a i}) ≤
      P.real {ω | ∀ i, |X i ω| ≤ 1} / (∏ i : Fin n, P.real {ω | |X i ω| ≤ 1}) := by
  have henn := HasGaussianLaw.refined_sidak_prod hX hmean (fun i ↦ ENNReal.ofReal (a i))
  have h1a : ∀ i : Fin n, (1 : ℝ≥0∞) + ENNReal.ofReal (a i) = ENNReal.ofReal (1 + a i) := fun i ↦ by
    rw [ENNReal.ofReal_add zero_le_one (ha i), ENNReal.ofReal_one]
  have hset1 : ∀ i : Fin n,
      {ω | ENNReal.ofReal |X i ω| ≤ 1} = {ω | |X i ω| ≤ 1} := fun i ↦ by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
  have hset1a : ∀ i : Fin n,
      {ω | ENNReal.ofReal |X i ω| ≤ 1 + ENNReal.ofReal (a i)} =
        {ω | |X i ω| ≤ 1 + a i} := fun i ↦ by
    ext ω
    simp only [mem_ofPred_eq, h1a i]
    exact ENNReal.ofReal_le_ofReal_iff (by linarith [ha i])
  have hall1 : {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1} = {ω | ∀ i, |X i ω| ≤ 1} := by
    ext ω
    simp only [mem_ofPred_eq]
    exact forall_congr' fun i ↦ by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
  have hall1a : {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ 1 + ENNReal.ofReal (a i)} =
      {ω | ∀ i, |X i ω| ≤ 1 + a i} := by
    ext ω
    simp only [mem_ofPred_eq]
    exact forall_congr' fun i ↦ by
      rw [h1a i]
      exact ENNReal.ofReal_le_ofReal_iff (by linarith [ha i])
  simp_rw [hset1, hset1a, hall1, hall1a] at henn
  have hrhs_top :
      (∏ i : Fin n, P {ω | |X i ω| ≤ 1 + a i}) * P {ω | ∀ i, |X i ω| ≤ 1} ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _) (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hrhs_top henn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_prod] at hreal
  have hpos_marg : ∀ (r : Fin n → ℝ), (∀ i, 0 < r i) →
      0 < ∏ i : Fin n, P.real {ω | |X i ω| ≤ r i} := by
    intro r hr
    refine Finset.prod_pos fun i _ ↦ ?_
    let Xi : Fin 1 → Ω → ℝ := fun _ ω ↦ X i ω
    have hXi : HasGaussianLaw (fun ω (_ : Fin 1) ↦ 1⁻¹ * X i ω) P :=
      hasGaussianLaw_rescale_subset hX (fun _ ↦ i) (fun _ ↦ 1)
    have hXi' : HasGaussianLaw (fun ω (_ : Fin 1) ↦ Xi 0 ω) P := by
      simpa [Xi] using hXi
    have hpos := HasGaussianLaw.pos_measureReal_abs_le hXi' (fun _ ↦ hmean i)
      (r := fun _ ↦ r i) (fun _ ↦ hr i)
    have heq : {ω | ∀ _ : Fin 1, |Xi 0 ω| ≤ r i} = {ω | |X i ω| ≤ r i} := by
      ext ω
      simp [Xi]
    rwa [heq] at hpos
  have hp1 : 0 < ∏ i : Fin n, P.real {ω | |X i ω| ≤ 1} := hpos_marg _ (fun _ ↦ zero_lt_one)
  have hp1a : 0 < ∏ i : Fin n, P.real {ω | |X i ω| ≤ 1 + a i} :=
    hpos_marg _ (fun i ↦ by linarith [ha i])
  rw [div_le_div_iff₀ hp1a hp1]
  dsimp only [Measure.real] at hp1 hp1a ⊢
  linarith [mul_comm (∏ i : Fin n, (P {ω | |X i ω| ≤ 1}).toReal)
    (P {ω | ∀ i, |X i ω| ≤ 1 + a i}).toReal,
    mul_comm (∏ i : Fin n, (P {ω | |X i ω| ≤ 1 + a i}).toReal)
    (P {ω | ∀ i, |X i ω| ≤ 1}).toReal]

/-- **Supremum form of the refined Šidák–Khatri inequality** (`\label{thm:refined-sidak-prob}`,
Equation (2)): for any centered jointly Gaussian family `X : Fin n → Ω → ℝ`,
`⨆ a : {a : Fin n → ℝ // ∀ i, 0 < a i},`
`P.real {∀ i, |X i| ≤ 1 + a.1 i} / ∏ i, P.real {|X i| ≤ 1 + a.1 i}`
is bounded above by `P.real {∀ i, |X i| ≤ 1} / ∏ i, P.real {|X i| ≤ 1}`. -/
theorem HasGaussianLaw.iSup_refined_sidak_ratio_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) :
    (⨆ a : {a : Fin n → ℝ // ∀ i, 0 < a i},
        P.real {ω | ∀ i, |X i ω| ≤ 1 + a.1 i} /
          (∏ i : Fin n, P.real {ω | |X i ω| ≤ 1 + a.1 i})) ≤
      P.real {ω | ∀ i, |X i ω| ≤ 1} / (∏ i : Fin n, P.real {ω | |X i ω| ≤ 1}) := by
  let _ : Nonempty {a : Fin n → ℝ // ∀ i, 0 < a i} := ⟨⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩⟩
  exact ciSup_le fun a ↦ HasGaussianLaw.refined_sidak_ratio_le hX hmean (fun i ↦ (a.2 i).le)

end IteratedSidak

/-! ### 3. Confidence-Rectangle Rescaling (Remark 9) and Bivariate Witness -/

section ConfidenceRectangle

/-- **Rescaled refined Šidák–Khatri monotonicity**:
for any centered jointly Gaussian family `X : Fin n → Ω → ℝ`, positive thresholds `c : Fin n → ℝ`,
and nonnegative increments `a : Fin n → ℝ`,
`P.real {∀ i, |X i| ≤ c i + a i} / ∏ i, P.real {|X i| ≤ c i + a i} ≤`
`P.real {∀ i, |X i| ≤ c i} / ∏ i, P.real {|X i| ≤ c i}`. -/
theorem HasGaussianLaw.refined_sidak_rescaled_ratio_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {c a : Fin n → ℝ} (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) :
    P.real {ω | ∀ i, |X i ω| ≤ c i + a i} / (∏ i : Fin n, P.real {ω | |X i ω| ≤ c i + a i}) ≤
      P.real {ω | ∀ i, |X i ω| ≤ c i} / (∏ i : Fin n, P.real {ω | |X i ω| ≤ c i}) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (c i)⁻¹ * X i ω
  have hY : HasGaussianLaw (fun ω i ↦ Y i ω) P :=
    hasGaussianLaw_rescale_subset hX id c
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    simp only [Y, integral_const_mul, hmean, mul_zero]
  have hratio := HasGaussianLaw.refined_sidak_ratio_le hY hY_mean (a := fun i ↦ a i / c i)
    (fun i ↦ div_nonneg (ha i) (hc i).le)
  have hset_c : ∀ i : Fin n, {ω | |Y i ω| ≤ 1} = {ω | |X i ω| ≤ c i} := fun i ↦ by
    ext ω
    simp only [Y, mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr (hc i)),
      inv_mul_le_iff₀ (hc i), mul_one]
  have hset_ca : ∀ i : Fin n,
      {ω | |Y i ω| ≤ 1 + a i / c i} = {ω | |X i ω| ≤ c i + a i} := fun i ↦ by
    ext ω
    simp only [Y, mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr (hc i)),
      inv_mul_le_iff₀ (hc i)]
    have hmul : c i * (1 + a i / c i) = c i + a i := by
      field_simp [(hc i).ne']
    rw [hmul]
  have hall_c : {ω | ∀ i, |Y i ω| ≤ 1} = {ω | ∀ i, |X i ω| ≤ c i} := by
    ext ω
    simp only [mem_ofPred_eq]
    exact forall_congr' fun i ↦ by
      have h := Set.ext_iff.mp (hset_c i) ω
      simpa using h
  have hall_ca : {ω | ∀ i, |Y i ω| ≤ 1 + a i / c i} = {ω | ∀ i, |X i ω| ≤ c i + a i} := by
    ext ω
    simp only [mem_ofPred_eq]
    exact forall_congr' fun i ↦ by
      have h := Set.ext_iff.mp (hset_ca i) ω
      simpa using h
  simpa only [hset_c, hset_ca, hall_c, hall_ca] using hratio

/-- **Confidence-rectangle coverage bound**: if
`c : Fin n → ℝ` has `0 < c i` and `∏ i, P.real {|X i| ≤ c i} = 1 - α`, then for any `a : Fin n → ℝ`
with `0 ≤ a i`, setting `A = P.real {∀ i, |X i| ≤ c i + a i} / ∏ i, P.real {|X i| ≤ c i + a i}`,
the simultaneous coverage probability satisfies `A * (1 - α) ≤ P.real {∀ i, |X i| ≤ c i}`. -/
theorem HasGaussianLaw.confidence_rectangle_level_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {c a : Fin n → ℝ} (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i)
    {α : ℝ} (hlevel : ∏ i : Fin n, P.real {ω | |X i ω| ≤ c i} = 1 - α) :
    let A := P.real {ω | ∀ i, |X i ω| ≤ c i + a i} / (∏ i : Fin n, P.real {ω | |X i ω| ≤ c i + a i})
    A * (1 - α) ≤ P.real {ω | ∀ i, |X i ω| ≤ c i} := by
  intro A
  have hratio := HasGaussianLaw.refined_sidak_rescaled_ratio_le hX hmean hc ha
  have hpos : 0 < 1 - α := by
    rw [← hlevel]
    refine Finset.prod_pos fun i _ ↦ ?_
    let Xi : Fin 1 → Ω → ℝ := fun _ ω ↦ X i ω
    have hXi : HasGaussianLaw (fun ω (_ : Fin 1) ↦ 1⁻¹ * X i ω) P :=
      hasGaussianLaw_rescale_subset hX (fun _ ↦ i) (fun _ ↦ 1)
    have hXi' : HasGaussianLaw (fun ω (_ : Fin 1) ↦ Xi 0 ω) P := by
      simpa [Xi] using hXi
    have hp := HasGaussianLaw.pos_measureReal_abs_le hXi' (fun _ ↦ hmean i)
      (r := fun _ ↦ c i) (fun _ ↦ hc i)
    have heq : {ω | ∀ _ : Fin 1, |Xi 0 ω| ≤ c i} = {ω | |X i ω| ≤ c i} := by
      ext ω
      simp [Xi]
    rwa [heq] at hp
  rw [hlevel] at hratio
  exact (le_div_iff₀ hpos).mp hratio

/-- **Concrete bivariate correlated Gaussian witness**:
on `EuclideanSpace ℝ (Fin 2)` equipped with `stdGaussian (EuclideanSpace ℝ (Fin 2))`, the
centered jointly Gaussian pair `X 0 x = x 0`, `X 1 x = (x 0 + x 1) / √2` satisfies the refined
Šidák–Khatri ratio inequality at `a = ![1, 1]`. -/
theorem refined_sidak_fin_two_witness :
    let γ₂ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ x 0, fun x ↦ (x 0 + x 1) / √2]
    HasGaussianLaw (fun x i ↦ X i x) γ₂ ∧
      (∀ i, ∫ x, X i x ∂γ₂ = 0) ∧
      γ₂.real {x | ∀ i, |X i x| ≤ 1 + (![1, 1] : Fin 2 → ℝ) i} /
          (∏ i : Fin 2, γ₂.real {x | |X i x| ≤ 1 + (![1, 1] : Fin 2 → ℝ) i}) ≤
        γ₂.real {x | ∀ i, |X i x| ≤ 1} / (∏ i : Fin 2, γ₂.real {x | |X i x| ≤ 1}) := by
  intro γ₂ X
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![EuclideanSpace.proj (0 : Fin 2),
      (√2)⁻¹ • (EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2))]
  have hLX : ∀ x i, L x i = X i x := by
    intro x i
    fin_cases i
    · rfl
    · change (√2)⁻¹ * (x 0 + x 1) = (x 0 + x 1) / √2
      ring
  have hX : HasGaussianLaw (fun x i ↦ X i x) γ₂ := by
    have hL := (IsGaussian.hasGaussianLaw_id (μ := γ₂)).map_fun L
    have heq : (fun x ↦ L (id x)) = (fun x i ↦ X i x) := funext fun x ↦ funext (hLX x)
    rwa [heq] at hL
  have hmean : ∀ i, ∫ x, X i x ∂γ₂ = 0 := fun i ↦ by
    have hcomm := (ContinuousLinearMap.proj i ∘L L).integral_comp_id_comm
      (IsGaussian.hasGaussianLaw_id (μ := γ₂)).integrable
    have heq : (fun x ↦ (ContinuousLinearMap.proj i ∘L L) x) = X i := funext fun x ↦ hLX x i
    rw [heq, integral_id_stdGaussian, map_zero] at hcomm
    exact hcomm
  exact ⟨hX, hmean, HasGaussianLaw.refined_sidak_ratio_le hX hmean
    (fun i ↦ by fin_cases i <;> norm_num)⟩

end ConfidenceRectangle

end Papers.arxiv_2407_15684

end
