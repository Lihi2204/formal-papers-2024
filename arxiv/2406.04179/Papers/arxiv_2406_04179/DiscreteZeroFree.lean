module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04179.AngleInequalities
public import Papers.arxiv_2406_04179.CondMarginal
public import Papers.arxiv_2406_04179.TrigGaussianBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Probability.Distributions.Uniform

/-!
# Discrete Multi-Spin Partition Function Zero-Free Region and Modulus Bounds

Formalization of Section 2.3 and Theorem 1.1 of Alexander Barvinok, *On the zeros of partition
functions with multi-spin interactions* (`arXiv:2406.04179`,
`main.tex`), establishing the angular-stability induction along
finite coordinate marginalizations and the resulting zero-free disc and quantitative modulus
bounds for partition functions of multi-spin systems on finite products of probability spaces.

## Main declarations

* `Papers.arxiv_2406_04179.discreteAngleThreshold`,
  `Papers.arxiv_2406_04179.discreteAngleThreshold_def`,
  `Papers.arxiv_2406_04179.discreteAngleThreshold_pos`,
  `Papers.arxiv_2406_04179.discreteAngleThreshold_le_pi_div_two`,
  `Papers.arxiv_2406_04179.discreteAngleThreshold_lt_two_pi_div_three`,
  `Papers.arxiv_2406_04179.cos_half_discreteAngleThreshold_pos`: angular rotation threshold
  `π / (2 √(r - 1))` and its elementary trigonometric bounds.
* `Papers.arxiv_2406_04179.measurable_update_coord`,
  `Papers.arxiv_2406_04179.integrable_exp_sum_updateFinset`,
  `Papers.arxiv_2406_04179.integrable_exp_sum_of_isHammingOneLipschitz`: measurability of
  single-coordinate updates and automatic slice and global integrability of exponentials of finite
  sums of Hamming `1`-Lipschitz potentials.
* `Papers.arxiv_2406_04179.condExpFinset_exp_sum_ne_zero_and_angle_le`,
  `Papers.arxiv_2406_04179.condExpFinset_exp_sum_ne_zero`,
  `Papers.arxiv_2406_04179.condExpFinset_exp_sum_angle_le`,
  `Papers.arxiv_2406_04179.norm_condExpFinset_exp_sum_ge`: inductive nonvanishing, single-spin
  angular rotation bound, and iterated cosine contraction bound along `condExpFinset`.
* `Papers.arxiv_2406_04179.integral_exp_sum_ne_zero_of_isHammingOneLipschitz`,
  `Papers.arxiv_2406_04179.norm_integral_exp_sum_bounds_of_isHammingOneLipschitz`,
  `Papers.arxiv_2406_04179.integral_exp_sum_ne_zero_fin`,
  `Papers.arxiv_2406_04179.norm_integral_exp_sum_bounds_fin`: discrete multi-spin partition
  function zero-free region and quantitative upper and lower modulus bounds.
* `Papers.arxiv_2406_04179.exists_nondegenerate_multiSpin_zeroFree_witness`: concrete
  three-spin Boolean witness verifying joint satisfiability and positive quantitative bounds.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Section `(2.3)` Equation `(2.3.1)` (lines 216–217): `discreteAngleThreshold`,
  `discreteAngleThreshold_def`, `discreteAngleThreshold_pos`,
  `discreteAngleThreshold_le_pi_div_two`, `discreteAngleThreshold_lt_two_pi_div_three`,
  `cos_half_discreteAngleThreshold_pos`.
* Section `(2.3)` Statement `(2.3.2)` and Equations `(2.3.3)`–`(2.3.9)` (lines 218–301):
  `condExpFinset_exp_sum_ne_zero_and_angle_le`, `condExpFinset_exp_sum_ne_zero`,
  `condExpFinset_exp_sum_angle_le`, `norm_condExpFinset_exp_sum_ge`.
* Section `1` Theorem `(1.1)` and Equations `(1.1.1)`–`(1.1.2)` (lines 39–62, 303–309):
  `integral_exp_sum_ne_zero_of_isHammingOneLipschitz`,
  `norm_integral_exp_sum_bounds_of_isHammingOneLipschitz`, `integral_exp_sum_ne_zero_fin`,
  `norm_integral_exp_sum_bounds_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open MeasureTheory

/-! ### 1. Angular Rotation Threshold -/

section AngleThreshold

/-- Angular rotation threshold `π / (2 √(r - 1))` controlling coordinate perturbations of
conditional expectations of discrete multi-spin partition functions. -/
noncomputable def discreteAngleThreshold (r : ℕ) : ℝ :=
  Real.pi / (2 * Real.sqrt ((r : ℝ) - 1))

/-- Definitional equation for `discreteAngleThreshold`. -/
theorem discreteAngleThreshold_def (r : ℕ) :
    discreteAngleThreshold r = Real.pi / (2 * Real.sqrt ((r : ℝ) - 1)) := by
  rfl

/-- For `2 ≤ r`, `discreteAngleThreshold r` is strictly positive. -/
theorem discreteAngleThreshold_pos {r : ℕ} (hr : 2 ≤ r) : 0 < discreteAngleThreshold r := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hs_pos : 0 < Real.sqrt ((r : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  rw [discreteAngleThreshold_def]; positivity

/-- For `2 ≤ r`, `discreteAngleThreshold r` is at most `π / 2`. -/
theorem discreteAngleThreshold_le_pi_div_two {r : ℕ} (hr : 2 ≤ r) :
    discreteAngleThreshold r ≤ Real.pi / 2 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hs_ge : 1 ≤ Real.sqrt ((r : ℝ) - 1) := Real.one_le_sqrt.mpr (by linarith)
  rw [discreteAngleThreshold_def]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

/-- For `2 ≤ r`, `discreteAngleThreshold r` is strictly less than `2π / 3`. -/
theorem discreteAngleThreshold_lt_two_pi_div_three {r : ℕ} (hr : 2 ≤ r) :
    discreteAngleThreshold r < 2 * Real.pi / 3 := by
  have hle := discreteAngleThreshold_le_pi_div_two hr
  linarith [Real.pi_pos]

/-- For `2 ≤ r`, `Real.cos (discreteAngleThreshold r / 2)` is strictly positive. -/
theorem cos_half_discreteAngleThreshold_pos {r : ℕ} (hr : 2 ≤ r) :
    0 < Real.cos (discreteAngleThreshold r / 2) := by
  have hpos := discreteAngleThreshold_pos hr
  have hle := discreteAngleThreshold_le_pi_div_two hr
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

end AngleThreshold

/-! ### 2. Measurable Coordinate Updates and Automatic Exponential Integrability -/

section Integrability

/-- Fixing coordinate `k` to `v` is measurable on any product of measurable spaces. -/
theorem measurable_update_coord {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (k : ι) (v : X k) :
    Measurable (fun x : ∀ j, X j ↦ Function.update x k v) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp
  · simpa [Function.update_of_ne hjk] using measurable_pi_apply j

private lemma measurable_update_val {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (x : ∀ j, X j) (k : ι) :
    Measurable (fun v : X k ↦ Function.update x k v) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp only [Function.update_self]; exact measurable_id
  · simp [Function.update_of_ne hjk]

private lemma norm_exp_sum_le_of_agree_outside {ι κ : Type*} {X : ι → Type*}
    {s : Finset κ} {φ : κ → (∀ j, X j) → ℂ} (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i))
    (z : ℂ) (S : Finset ι) (x y : ∀ j, X j) (hagree : ∀ j ∉ S, y j = x j) :
    ‖Complex.exp (z * ∑ i ∈ s, φ i y)‖ ≤
      Real.exp (‖z‖ * ∑ i ∈ s, (‖φ i x‖ + (S.card : ℝ))) := by
  have hsum_norm : ‖∑ i ∈ s, φ i y‖ ≤ ∑ i ∈ s, (‖φ i x‖ + (S.card : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hosc := (hlip i hi).norm_sub_le_card_of_agree_outside S y x hagree
    calc
      ‖φ i y‖ = ‖(φ i y - φ i x) + φ i x‖ := by abel_nf
      _ ≤ ‖φ i y - φ i x‖ + ‖φ i x‖ := norm_add_le _ _
      _ ≤ ‖φ i x‖ + (S.card : ℝ) := by linarith
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg z)

private lemma measurable_exp_sum {ι κ : Type*} {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    {s : Finset κ} {φ : κ → (∀ j, X j) → ℂ} (hmeas : ∀ i ∈ s, Measurable (φ i)) (z : ℂ) :
    Measurable (fun x : ∀ j, X j ↦ Complex.exp (z * ∑ i ∈ s, φ i x)) :=
  Complex.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum s hmeas))

/-- On every finite coordinate slice `S`, `y ↦ Complex.exp (z * ∑ i ∈ s, φ i (updateFinset x S y))`
is bounded and integrable under the product probability measure whenever each `φ i` is measurable
and Hamming `1`-Lipschitz. -/
theorem integrable_exp_sum_updateFinset {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (s : Finset κ) (φ : κ → (∀ j, X j) → ℂ) (hmeas : ∀ i ∈ s, Measurable (φ i))
    (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i)) (z : ℂ) (S : Finset ι) (x : ∀ j, X j) :
    Integrable (fun y : ∀ j : S, X j ↦ Complex.exp (z * ∑ i ∈ s, φ i (Function.updateFinset x S y)))
      (Measure.pi fun j : S ↦ μ j) :=
  Integrable.of_bound
    (((measurable_exp_sum hmeas z).comp measurable_updateFinset).aestronglyMeasurable)
    (Real.exp (‖z‖ * ∑ i ∈ s, (‖φ i x‖ + (S.card : ℝ))))
    (ae_of_all _ fun y ↦ norm_exp_sum_le_of_agree_outside hlip z S x _ fun j hj ↦ by
      simp [Function.updateFinset_def, hj])

/-- On a finite product of probability spaces, `x ↦ Complex.exp (z * ∑ i ∈ s, φ i x)` is
globally integrable whenever each `φ i` is measurable and Hamming `1`-Lipschitz. -/
theorem integrable_exp_sum_of_isHammingOneLipschitz {ι κ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (s : Finset κ) (φ : κ → (∀ j, X j) → ℂ) (hmeas : ∀ i ∈ s, Measurable (φ i))
    (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i)) (z : ℂ) :
    Integrable (fun x : ∀ j, X j ↦ Complex.exp (z * ∑ i ∈ s, φ i x)) (Measure.pi μ) := by
  obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (Measure.pi μ)
  refine Integrable.of_bound (measurable_exp_sum hmeas z).aestronglyMeasurable
    (Real.exp (‖z‖ * ∑ i ∈ s, (‖φ i x₀‖ + (Fintype.card ι : ℝ)))) (ae_of_all _ fun x ↦ ?_)
  have hsum_norm : ‖∑ i ∈ s, φ i x‖ ≤ ∑ i ∈ s, (‖φ i x₀‖ + (Fintype.card ι : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hosc := (hlip i hi).norm_sub_le_card x x₀
    calc
      ‖φ i x‖ = ‖(φ i x - φ i x₀) + φ i x₀‖ := by abel_nf
      _ ≤ ‖φ i x - φ i x₀‖ + ‖φ i x₀‖ := norm_add_le _ _
      _ ≤ ‖φ i x₀‖ + (Fintype.card ι : ℝ) := by linarith
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg z)

end Integrability

/-! ### 3. Inductive Angular Stability and Contraction along Marginalizations -/

section Induction

private lemma norm_condExpFinset_exp_sum_le {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (s : Finset κ) (φ : κ → (∀ j, X j) → ℂ) (hmeas : ∀ i ∈ s, Measurable (φ i))
    (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i)) (z : ℂ) (S₁ T : Finset ι)
    (x y : ∀ j, X j) (hagree : ∀ j ∉ S₁, y j = x j) :
    ‖condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u)) y‖ ≤
      Real.exp (‖z‖ * ∑ i ∈ s, (‖φ i x‖ + ((S₁ ∪ T).card : ℝ))) := by
  let C : ℝ := Real.exp (‖z‖ * ∑ i ∈ s, (‖φ i x‖ + ((S₁ ∪ T).card : ℝ)))
  refine (norm_condExpFinset_le μ T _ y).trans ?_
  rw [condExpFinset_def]
  have hle : ∫ v : ∀ l : ↥T, X l,
      ‖Complex.exp (z * ∑ i ∈ s, φ i (Function.updateFinset y T v))‖
      ∂Measure.pi (fun l : ↥T ↦ μ l) ≤ ∫ _ : ∀ l : ↥T, X l, C ∂Measure.pi (fun l : ↥T ↦ μ l) :=
    integral_mono (integrable_exp_sum_updateFinset μ s φ hmeas hlip z T y).norm
      (integrable_const C) fun v ↦ norm_exp_sum_le_of_agree_outside hlip z (S₁ ∪ T) x _
        fun j hj ↦ by
          rw [Finset.mem_union, not_or] at hj
          simp [Function.updateFinset_def, hj.2, hagree j hj.1]
  simpa using hle

private lemma integrable_condExpFinset_norm_slice {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (s : Finset κ) (φ : κ → (∀ j, X j) → ℂ) (hmeas : ∀ i ∈ s, Measurable (φ i))
    (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i)) (z : ℂ) (S₁ T : Finset ι) (x : ∀ j, X j) :
    Integrable
      (fun w : ∀ l : ↥S₁, X l ↦
        ‖condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u))
          (Function.updateFinset x S₁ w)‖)
      (Measure.pi fun l : ↥S₁ ↦ μ l) := by
  have hsm : StronglyMeasurable
      (fun u : ∀ j, X j ↦ ‖condExpFinset μ T (fun v ↦ Complex.exp (z * ∑ i ∈ s, φ i v)) u‖) :=
    (stronglyMeasurable_condExpFinset T (measurable_exp_sum hmeas z).stronglyMeasurable).norm
  refine Integrable.of_bound (hsm.comp_measurable measurable_updateFinset).aestronglyMeasurable
    (Real.exp (‖z‖ * ∑ i ∈ s, (‖φ i x‖ + ((S₁ ∪ T).card : ℝ)))) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_condExpFinset_exp_sum_le μ s φ hmeas hlip z S₁ T x _ fun j hj ↦ by
    simp [Function.updateFinset_def, hj]

private lemma single_coord_peel_step {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {s : Finset κ} {φ : κ → (∀ j, X j) → ℂ} {r : ℕ} (hr : 2 ≤ r) {z : ℂ}
    (hmeas : ∀ i ∈ s, Measurable (φ i)) (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i))
    {T : Finset ι} {j : ι} (hj : j ∈ T)
    (hih_ne : ∀ y, condExpFinset μ (T.erase j) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u)) y ≠ 0)
    (hih_ang : ∀ y v₁ v₂,
      InnerProductGeometry.angle
        (condExpFinset μ (T.erase j) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u))
          (Function.update y j v₁))
        (condExpFinset μ (T.erase j) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u))
          (Function.update y j v₂)) ≤ discreteAngleThreshold r)
    (x : ∀ l, X l) :
    condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u)) x ≠ 0 ∧
      Real.cos (discreteAngleThreshold r / 2) *
        condExpFinset μ {j}
          (fun y ↦ ‖condExpFinset μ (T.erase j) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u)) y‖)
          x ≤
        ‖condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u)) x‖ := by
  let g : X j → ℂ := fun v ↦
    condExpFinset μ (T.erase j) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u)) (Function.update x j v)
  have herase :
      condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ i u)) x = ∫ v : X j, g v ∂μ j :=
    condExpFinset_erase μ hj (integrable_exp_sum_updateFinset μ s φ hmeas hlip z T x)
  have hg_sm : StronglyMeasurable g :=
    (stronglyMeasurable_condExpFinset (T.erase j)
      (measurable_exp_sum hmeas z).stronglyMeasurable).comp_measurable (measurable_update_val x j)
  have hg_int : Integrable g (μ j) := Integrable.of_bound hg_sm.aestronglyMeasurable
    (Real.exp (‖z‖ * ∑ i ∈ s, (‖φ i x‖ + (({j} ∪ T.erase j).card : ℝ))))
    (ae_of_all _ fun v ↦ norm_condExpFinset_exp_sum_le μ s φ hmeas hlip z {j} (T.erase j) x _
      fun l hl ↦ by simp [Function.update_of_ne (Finset.notMem_singleton.mp hl)])
  have hg_ang : ∀ v₁ v₂ : X j,
      InnerProductGeometry.angle (g v₁) (g v₂) ≤ discreteAngleThreshold r := fun v₁ v₂ ↦ by
    have h1 : Function.update (Function.update x j v₁) j v₁ = Function.update x j v₁ := by
      ext l; by_cases hlj : l = j <;> simp [hlj]
    have h2 : Function.update (Function.update x j v₁) j v₂ = Function.update x j v₂ := by
      ext l; by_cases hlj : l = j <;> simp [hlj]
    simpa only [g, h1, h2] using hih_ang (Function.update x j v₁) v₁ v₂
  have hθ₀ := (discreteAngleThreshold_pos hr).le
  have hθ := discreteAngleThreshold_lt_two_pi_div_three hr
  refine ⟨?_, ?_⟩
  · rw [herase]; exact integral_ne_zero_of_angle_le hg_int (fun v ↦ hih_ne _) hθ₀ hθ hg_ang
  · rw [herase, condExpFinset_singleton]
    exact norm_integral_ge_cos_half_mul_integral_norm hg_int (fun v ↦ hih_ne _) hθ₀ hθ hg_ang

private abbrev IHCondExp {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) (s : Finset κ)
    (T : Finset ι) (φ' : κ → (∀ j, X j) → ℂ) (r : ℕ) (z : ℂ) : Prop :=
  (∀ x, condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) x ≠ 0) ∧
    (∀ k ∉ T, ∀ x v₁ v₂,
      InnerProductGeometry.angle
        (condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) (Function.update x k v₁))
        (condExpFinset μ T (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) (Function.update x k v₂)) ≤
        discreteAngleThreshold r)

private lemma norm_condExpFinset_ge_of_ih {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {s : Finset κ} {J : κ → Finset ι} {r : ℕ} (hr : 2 ≤ r) {z : ℂ} {S : Finset ι}
    (hih : ∀ {T : Finset ι}, T.card < S.card →
      ∀ (φ' : κ → (∀ j, X j) → ℂ),
        (∀ i ∈ s, Measurable (φ' i)) → (∀ i ∈ s, IsHammingOneLipschitz (φ' i)) →
        (∀ i ∈ s, DependsOnCoords (J i) (φ' i)) → IHCondExp μ s T φ' r z)
    {φ' : κ → (∀ j, X j) → ℂ} (hmeas : ∀ i ∈ s, Measurable (φ' i))
    (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ' i)) (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ' i))
    {S₀ : Finset ι} (hS₀ : S₀ ⊆ S) (x : ∀ j, X j) :
    Real.cos (discreteAngleThreshold r / 2) ^ S₀.card *
      condExpFinset μ S₀
        (fun y ↦ ‖condExpFinset μ (S \ S₀) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) y‖) x ≤
      ‖condExpFinset μ S (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) x‖ := by
  induction S₀ using Finset.induction_on generalizing x with
  | empty => simp [condExpFinset_empty]
  | @insert j S₀ hj ihS₀ =>
    have hS₀_sub : S₀ ⊆ S := (Finset.insert_subset_iff.mp hS₀).2
    have hjS : j ∈ S := (Finset.insert_subset_iff.mp hS₀).1
    have herase_eq : (S \ S₀).erase j = S \ insert j S₀ := by
      ext l; simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, and_left_comm]
    have hcard_lt : ((S \ S₀).erase j).card < S.card :=
      Finset.card_lt_card ⟨(Finset.erase_subset _ _).trans Finset.sdiff_subset,
        fun hsub ↦ Finset.notMem_erase j (S \ S₀) (hsub hjS)⟩
    obtain ⟨hih_ne, hih_ang⟩ := hih hcard_lt φ' hmeas hlip hdep
    let g : (∀ l, X l) → ℝ := fun w ↦
      ‖condExpFinset μ (S \ insert j S₀) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) w‖
    have hstep : ∀ y : ∀ l, X l, Real.cos (discreteAngleThreshold r / 2) * condExpFinset μ {j} g y ≤
        ‖condExpFinset μ (S \ S₀) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) y‖ := fun y ↦ by
      have h := (single_coord_peel_step μ hr hmeas hlip (Finset.mem_sdiff.mpr ⟨hjS, hj⟩) hih_ne
        (hih_ang j (Finset.notMem_erase j (S \ S₀))) y).2
      simpa only [g, herase_eq] using h
    have hdisj : Disjoint S₀ {j} := Finset.disjoint_singleton_right.mpr hj
    have hunion : S₀ ∪ {j} = insert j S₀ := by ext l; simp
    have hfub :
        condExpFinset μ (insert j S₀) g x = condExpFinset μ S₀ (condExpFinset μ {j} g) x := by
      rw [← hunion]
      exact condExpFinset_union μ hdisj
        (integrable_condExpFinset_norm_slice μ s φ' hmeas hlip z (S₀ ∪ {j}) (S \ insert j S₀) x)
    have hint_lhs : Integrable
        (fun y : ∀ l : ↥S₀, X l ↦ condExpFinset μ {j} g (Function.updateFinset x S₀ y))
        (Measure.pi fun l : ↥S₀ ↦ μ l) := by
      have hG₁_sm : StronglyMeasurable (condExpFinset μ {j} g) :=
        stronglyMeasurable_condExpFinset {j}
          (stronglyMeasurable_condExpFinset (S \ insert j S₀)
            (measurable_exp_sum hmeas z).stronglyMeasurable).norm
      let C₁ : ℝ := Real.exp
        (‖z‖ * ∑ i ∈ s, (‖φ' i x‖ + (((S₀ ∪ {j}) ∪ (S \ insert j S₀)).card : ℝ)))
      refine Integrable.of_bound
        (hG₁_sm.comp_measurable measurable_updateFinset).aestronglyMeasurable C₁
        (ae_of_all _ fun y ↦ ?_)
      have hnn : 0 ≤ condExpFinset μ {j} g (Function.updateFinset x S₀ y) := by
        rw [condExpFinset_def]; exact integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn, condExpFinset_def]
      have hle : ∫ v : ∀ l : ↥({j} : Finset ι), X l,
          g (Function.updateFinset (Function.updateFinset x S₀ y) {j} v)
          ∂Measure.pi (fun l : ↥({j} : Finset ι) ↦ μ l) ≤
          ∫ _ : ∀ l : ↥({j} : Finset ι), X l, C₁ ∂Measure.pi (fun l : ↥({j} : Finset ι) ↦ μ l) :=
        integral_mono
          (integrable_condExpFinset_norm_slice μ s φ' hmeas hlip z {j} (S \ insert j S₀) _)
          (integrable_const C₁) fun v ↦ norm_condExpFinset_exp_sum_le μ s φ' hmeas hlip z
            (S₀ ∪ {j}) (S \ insert j S₀) x _ fun l hl ↦ by
              rw [Finset.mem_union, Finset.mem_singleton, not_or] at hl
              simp [Function.updateFinset_def, hl.1, hl.2]
      simpa using hle
    have hmono : Real.cos (discreteAngleThreshold r / 2) * condExpFinset μ (insert j S₀) g x ≤
        condExpFinset μ S₀
          (fun y ↦ ‖condExpFinset μ (S \ S₀) (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ' i u)) y‖) x := by
      rw [hfub, condExpFinset_def, condExpFinset_def, ← integral_const_mul]
      exact integral_mono (hint_lhs.const_mul _)
        (integrable_condExpFinset_norm_slice μ s φ' hmeas hlip z S₀ (S \ S₀) x) fun y ↦ hstep _
    have hpow : Real.cos (discreteAngleThreshold r / 2) ^ (insert j S₀).card *
        condExpFinset μ (insert j S₀) g x =
        Real.cos (discreteAngleThreshold r / 2) ^ S₀.card *
          (Real.cos (discreteAngleThreshold r / 2) * condExpFinset μ (insert j S₀) g x) := by
      rw [Finset.card_insert_of_notMem hj, pow_succ']; ring
    rw [hpow]
    exact (mul_le_mul_of_nonneg_left hmono
      (pow_nonneg (cos_half_discreteAngleThreshold_pos hr).le _)).trans (ihS₀ hS₀_sub x)

private lemma single_potential_hybrid_angle_step {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {s : Finset κ} {J : κ → Finset ι} {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hcard : ∀ i ∈ s, (J i).card ≤ r) {S : Finset ι} {k : ι} (hkS : k ∉ S)
    (hih : ∀ {T : Finset ι}, T.card < S.card →
      ∀ (φ' : κ → (∀ j, X j) → ℂ),
        (∀ i ∈ s, Measurable (φ' i)) → (∀ i ∈ s, IsHammingOneLipschitz (φ' i)) →
        (∀ i ∈ s, DependsOnCoords (J i) (φ' i)) → IHCondExp μ s T φ' r z)
    {φ₁ φ₂ : κ → (∀ j, X j) → ℂ}
    (hmeas₁ : ∀ i ∈ s, Measurable (φ₁ i)) (hlip₁ : ∀ i ∈ s, IsHammingOneLipschitz (φ₁ i))
    (hdep₁ : ∀ i ∈ s, DependsOnCoords (J i) (φ₁ i))
    (hmeas₂ : ∀ i ∈ s, Measurable (φ₂ i)) (hlip₂ : ∀ i ∈ s, IsHammingOneLipschitz (φ₂ i))
    {m : κ} (hm : m ∈ s) (hkm : k ∈ J m)
    (hagree_other : ∀ i ∈ s, i ≠ m → φ₂ i = φ₁ i)
    (hdiff_m : ∀ y : ∀ j, X j, ‖φ₂ m y - φ₁ m y‖ ≤ 1)
    (hdep_m : DependsOnCoords ((J m).erase k) (fun y ↦ φ₂ m y - φ₁ m y))
    (hA_ne : ∀ x, condExpFinset μ S (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ₁ i u)) x ≠ 0)
    (x : ∀ j, X j) :
    InnerProductGeometry.angle
      (condExpFinset μ S (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ₁ i u)) x)
      (condExpFinset μ S (fun u ↦ Complex.exp (z * ∑ i ∈ s, φ₂ i u)) x) ≤
      discreteAngleThreshold r / (c : ℝ) := by
  let S₀ : Finset ι := S ∩ (J m).erase k
  have hS₀_sub : S₀ ⊆ S := Finset.inter_subset_left
  have hS₀_card : S₀.card ≤ r - 1 := by
    have hsub : insert k S₀ ⊆ J m := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hkm
      · exact Finset.mem_of_mem_erase (Finset.mem_inter.mp hj').2
    have hle := (Finset.card_le_card hsub).trans (hcard m hm)
    rw [Finset.card_insert_of_notMem (fun h ↦ hkS (hS₀_sub h))] at hle; omega
  have hdisj : Disjoint S₀ (S \ S₀) := Finset.disjoint_sdiff
  have hunion : S₀ ∪ (S \ S₀) = S := Finset.union_sdiff_of_subset hS₀_sub
  let δ : (∀ j, X j) → ℂ := fun u ↦ φ₂ m u - φ₁ m u
  have hdisj_m : Disjoint ((J m).erase k) (S \ S₀) := Finset.disjoint_left.mpr fun j hjm hjs ↦
    (Finset.mem_sdiff.mp hjs).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hjs).1, hjm⟩)
  let F₁ : (∀ j, X j) → ℂ := fun u ↦ Complex.exp (z * ∑ i ∈ s, φ₁ i u)
  let F₂ : (∀ j, X j) → ℂ := fun u ↦ Complex.exp (z * ∑ i ∈ s, φ₂ i u)
  let A : ℂ := condExpFinset μ S F₁ x
  let B : ℂ := condExpFinset μ S F₂ x
  have hF₂_eq : F₂ = fun u ↦ Complex.exp (z * δ u) * F₁ u := by
    ext u; dsimp [F₁, F₂, δ]; rw [← Complex.exp_add]; congr 1
    have hsum_diff : (∑ i ∈ s, φ₂ i u) - (∑ i ∈ s, φ₁ i u) = φ₂ m u - φ₁ m u := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_single_of_mem m hm fun i hi him ↦ by rw [hagree_other i hi him, sub_self]
    linear_combination z * hsum_diff
  let H₁ : (∀ j, X j) → ℂ := condExpFinset μ (S \ S₀) F₁
  have hA_eq : A = condExpFinset μ S₀ H₁ x := by
    have hAu : condExpFinset μ S F₁ x = condExpFinset μ (S₀ ∪ (S \ S₀)) F₁ x := by rw [hunion]
    dsimp [A, H₁]; rw [hAu]
    exact condExpFinset_union μ hdisj
      (hunion.symm ▸ integrable_exp_sum_updateFinset μ s φ₁ hmeas₁ hlip₁ z S x)
  have hB_eq : B = condExpFinset μ S₀ (fun y ↦ Complex.exp (z * δ y) * H₁ y) x := by
    have hBu : condExpFinset μ S F₂ x = condExpFinset μ (S₀ ∪ (S \ S₀)) F₂ x := by rw [hunion]
    dsimp [B, H₁]; rw [hBu, condExpFinset_union μ hdisj
      (hunion.symm ▸ integrable_exp_sum_updateFinset μ s φ₂ hmeas₂ hlip₂ z S x)]
    congr 1; ext y; rw [hF₂_eq]
    exact condExpFinset_mul_of_dependsOnCoords μ
      (hdep_m.comp (fun w : ℂ ↦ Complex.exp (z * w))) hdisj_m y
  have hH₁_sm : StronglyMeasurable H₁ :=
    stronglyMeasurable_condExpFinset (S \ S₀) (measurable_exp_sum hmeas₁ z).stronglyMeasurable
  let C₁ : ℝ := Real.exp (‖z‖ * ∑ i ∈ s, (‖φ₁ i x‖ + ((S₀ ∪ (S \ S₀)).card : ℝ)))
  have hint_H₁ : Integrable (fun y : ∀ l : ↥S₀, X l ↦ H₁ (Function.updateFinset x S₀ y))
      (Measure.pi fun l : ↥S₀ ↦ μ l) :=
    Integrable.of_bound (hH₁_sm.comp_measurable measurable_updateFinset).aestronglyMeasurable C₁
      (ae_of_all _ fun y ↦ norm_condExpFinset_exp_sum_le μ s φ₁ hmeas₁ hlip₁ z S₀ (S \ S₀) x _
        fun j hj ↦ by simp [Function.updateFinset_def, hj])
  have hint_expH₁ : Integrable
      (fun y : ∀ l : ↥S₀, X l ↦
        Complex.exp (z * δ (Function.updateFinset x S₀ y)) * H₁ (Function.updateFinset x S₀ y))
      (Measure.pi fun l : ↥S₀ ↦ μ l) := by
    have hsm : StronglyMeasurable (fun u ↦ Complex.exp (z * δ u) * H₁ u) :=
      ((Complex.measurable_exp.comp
        (measurable_const.mul ((hmeas₂ m hm).sub (hmeas₁ m hm)))).stronglyMeasurable).mul hH₁_sm
    refine Integrable.of_bound (hsm.comp_measurable measurable_updateFinset).aestronglyMeasurable
      (Real.exp ‖z‖ * C₁) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul]
    have hexp_le : ‖Complex.exp (z * δ (Function.updateFinset x S₀ y))‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left (hdiff_m _) (norm_nonneg z)
    exact mul_le_mul hexp_le
      (norm_condExpFinset_exp_sum_le μ s φ₁ hmeas₁ hlip₁ z S₀ (S \ S₀) x _
        fun j hj ↦ by simp [Function.updateFinset_def, hj])
      (norm_nonneg _) (Real.exp_pos _).le
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hs_ge : 1 ≤ Real.sqrt ((r : ℝ) - 1) := Real.one_le_sqrt.mpr (by linarith)
  have hs_pos : 0 < Real.sqrt ((r : ℝ) - 1) := by linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hz_le_one : ‖z‖ ≤ 1 := hz.trans ((div_le_one (by positivity)).mpr (by nlinarith))
  have hB_sub_A_norm : ‖B - A‖ ≤ (2 * ‖z‖) * condExpFinset μ S₀ (fun y ↦ ‖H₁ y‖) x := by
    rw [hB_eq, hA_eq, ← condExpFinset_sub μ S₀ hint_expH₁ hint_H₁]
    refine (norm_condExpFinset_le μ S₀ _ x).trans ?_
    rw [condExpFinset_def, condExpFinset_def, ← integral_const_mul]
    refine integral_mono (hint_expH₁.sub hint_H₁).norm (hint_H₁.norm.const_mul _) fun y ↦ ?_
    have hfac : Complex.exp (z * δ (Function.updateFinset x S₀ y)) *
        H₁ (Function.updateFinset x S₀ y) - H₁ (Function.updateFinset x S₀ y) =
        (Complex.exp (z * δ (Function.updateFinset x S₀ y)) - 1) *
          H₁ (Function.updateFinset x S₀ y) := by ring
    rw [hfac, norm_mul]
    have hzd : ‖z * δ (Function.updateFinset x S₀ y)‖ ≤ ‖z‖ := by
      rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left (hdiff_m _) (norm_nonneg z)
    exact mul_le_mul_of_nonneg_right
      ((norm_exp_sub_one_le_two_mul (hzd.trans hz_le_one)).trans (by linarith)) (norm_nonneg _)
  have hA_lb : (Real.sqrt 2 / 2) * condExpFinset μ S₀ (fun y ↦ ‖H₁ y‖) x ≤ ‖A‖ := by
    have hpow1 := pow_le_pow_of_le_one (cos_half_discreteAngleThreshold_pos hr).le
      (Real.cos_le_one _) hS₀_card
    have hpow2 : Real.sqrt 2 / 2 ≤ Real.cos (discreteAngleThreshold r / 2) ^ (r - 1) := by
      have hr1 : 1 ≤ r := by omega
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; norm_num
      have hdiv : discreteAngleThreshold r / 2 = (Real.pi / 4) / Real.sqrt ((r - 1 : ℕ) : ℝ) := by
        rw [discreteAngleThreshold_def, hcast]; ring
      rw [← Real.cos_pi_div_four, hdiv]
      exact pow_cos_div_sqrt_ge_cos (by positivity) (by linarith [Real.pi_pos]) (by omega)
    have hM_nn : 0 ≤ condExpFinset μ S₀ (fun y ↦ ‖H₁ y‖) x := by
      rw [condExpFinset_def]; exact integral_nonneg fun _ ↦ norm_nonneg _
    exact (mul_le_mul_of_nonneg_right (hpow2.trans hpow1) hM_nn).trans
      (norm_condExpFinset_ge_of_ih μ hr hih hmeas₁ hlip₁ hdep₁ hS₀_sub x)
  have hA_ne' : A ≠ 0 := hA_ne x
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne'
  have hdiv_lt : ‖B - A‖ / ‖A‖ < 1 / ((c : ℝ) * Real.sqrt ((r : ℝ) - 1)) := by
    have hsqrt2_pos : 0 < Real.sqrt 2 / 2 := by positivity
    have hratio1 : ‖B - A‖ / ‖A‖ ≤ (2 * ‖z‖) / (Real.sqrt 2 / 2) := by
      rw [div_le_div_iff₀ hA_pos hsqrt2_pos]
      have hm1 := mul_le_mul_of_nonneg_right hB_sub_A_norm hsqrt2_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hA_lb (by positivity : (0 : ℝ) ≤ 2 * ‖z‖)
      linarith
    have hid : (2 * ‖z‖) / (Real.sqrt 2 / 2) = (2 * Real.sqrt 2) * ‖z‖ := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsqrt2_pos.ne']; nlinarith
    have h2s2_lt : 2 * Real.sqrt 2 < 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hratio2 : (2 * Real.sqrt 2) / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)) <
        1 / ((c : ℝ) * Real.sqrt ((r : ℝ) - 1)) := by
      rw [show 3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1) =
        3 * ((c : ℝ) * Real.sqrt ((r : ℝ) - 1)) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hc_pos hs_pos]
    exact lt_of_le_of_lt (hratio1.trans <| by
      rw [hid]; exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by ring)) hratio2
  have hdiv_le1 : 1 / ((c : ℝ) * Real.sqrt ((r : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨_, hang_lt, hsin_le⟩ :=
    angle_lt_pi_div_two_and_sin_le hA_ne' ((div_lt_one hA_pos).mp (lt_of_lt_of_le hdiv_lt hdiv_le1))
  let τ : ℝ := 1 / ((c : ℝ) * Real.sqrt ((r : ℝ) - 1))
  have hsin_dil : τ ≤ Real.sin (discreteAngleThreshold r / (c : ℝ)) := by
    have hdil := mul_sin_le_sin_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2) le_rfl
      (by positivity) hdiv_le1
    rw [Real.sin_pi_div_two, mul_one] at hdil
    have hτ_eq : τ * (Real.pi / 2) = discreteAngleThreshold r / (c : ℝ) := by
      dsimp [τ]; rw [discreteAngleThreshold_def]; field_simp [hc_pos.ne', hs_pos.ne']
    rwa [hτ_eq] at hdil
  exact le_of_sin_le (InnerProductGeometry.angle_nonneg A B) hang_lt.le
    (div_nonneg (discreteAngleThreshold_pos hr).le hc_pos.le)
    (((div_le_div_of_nonneg_left (discreteAngleThreshold_pos hr).le zero_lt_one hc1).trans
      (by simp)).trans (discreteAngleThreshold_le_pi_div_two hr))
    (hsin_le.trans (hdiv_lt.le.trans hsin_dil))

/-- Inductive nonvanishing and angular-stability theorem along finite coordinate marginalizations:
under `‖z‖ ≤ 1 / (3 c √(r - 1))`, for every coordinate subset `S`, the conditional expectation
`condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y))` is everywhere nonzero, and changing
any unmarginalized coordinate `k ∉ S` rotates its value by at most `discreteAngleThreshold r`. -/
theorem condExpFinset_exp_sum_ne_zero_and_angle_le {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {s : Finset κ} (S : Finset ι) (φ : κ → (∀ j, X j) → ℂ) (J : κ → Finset ι)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i ∈ s, Measurable (φ i)) (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i ∈ s, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c) :
    (∀ x : ∀ j, X j, condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x ≠ 0) ∧
      (∀ k ∉ S, ∀ x : ∀ j, X j, ∀ v₁ v₂ : X k,
        InnerProductGeometry.angle
          (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y))
            (Function.update x k v₁))
          (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y))
            (Function.update x k v₂)) ≤ discreteAngleThreshold r) := by
  classical
  suffices hmain : ∀ (N : ℕ) (S : Finset ι), S.card = N →
      ∀ (φ' : κ → (∀ j, X j) → ℂ),
        (∀ i ∈ s, Measurable (φ' i)) → (∀ i ∈ s, IsHammingOneLipschitz (φ' i)) →
        (∀ i ∈ s, DependsOnCoords (J i) (φ' i)) → IHCondExp μ s S φ' r z from
    hmain S.card S rfl φ hmeas hlip hdep
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S hS_card φ' hmeas' hlip' hdep'
    have hih_sub : ∀ {T : Finset ι}, T.card < S.card →
        ∀ (ψ : κ → (∀ j, X j) → ℂ),
          (∀ i ∈ s, Measurable (ψ i)) → (∀ i ∈ s, IsHammingOneLipschitz (ψ i)) →
          (∀ i ∈ s, DependsOnCoords (J i) (ψ i)) → IHCondExp μ s T ψ r z :=
      fun hlt ψ hψm hψl hψd ↦ ih _ (hS_card ▸ hlt) _ rfl ψ hψm hψl hψd
    have hS_ne_all : ∀ (ψ : κ → (∀ j, X j) → ℂ),
        (∀ i ∈ s, Measurable (ψ i)) → (∀ i ∈ s, IsHammingOneLipschitz (ψ i)) →
        (∀ i ∈ s, DependsOnCoords (J i) (ψ i)) →
        ∀ x : ∀ j, X j, condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ i y)) x ≠ 0 := by
      intro ψ hψm hψl hψd x
      rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · rw [condExpFinset_empty]; exact Complex.exp_ne_zero _
      · obtain ⟨hne_er, hang_er⟩ := hih_sub (Finset.card_erase_lt_of_mem hj) ψ hψm hψl hψd
        exact (single_coord_peel_step μ hr hψm hψl hj hne_er
          (hang_er j (Finset.notMem_erase j S)) x).1
    refine ⟨hS_ne_all φ' hmeas' hlip' hdep', ?_⟩
    intro k hkS x v₁ v₂
    let I : Finset κ := s.filter (fun i ↦ k ∈ J i)
    let ψ_hyb : Finset κ → κ → (∀ j, X j) → ℂ := fun I' i y ↦
      if i ∈ I' then φ' i (Function.update y k v₂) else φ' i (Function.update y k v₁)
    have hψ_meas : ∀ I' : Finset κ, ∀ i ∈ s, Measurable (ψ_hyb I' i) := fun I' i hi ↦ by
      dsimp [ψ_hyb]; split_ifs
      · exact (hmeas' i hi).comp (measurable_update_coord k v₂)
      · exact (hmeas' i hi).comp (measurable_update_coord k v₁)
    have hψ_lip : ∀ I' : Finset κ, ∀ i ∈ s, IsHammingOneLipschitz (ψ_hyb I' i) := fun I' i hi ↦ by
      dsimp [ψ_hyb]; split_ifs
      · exact (hlip' i hi).fix_coord k v₂
      · exact (hlip' i hi).fix_coord k v₁
    have hψ_dep : ∀ I' : Finset κ, ∀ i ∈ s, DependsOnCoords (J i) (ψ_hyb I' i) := fun I' i hi ↦ by
      dsimp [ψ_hyb]; split_ifs
      · exact ((hdep' i hi).fix_coord k v₂).mono (Finset.erase_subset k (J i))
      · exact ((hdep' i hi).fix_coord k v₁).mono (Finset.erase_subset k (J i))
    have hupd_comm : ∀ (v : X k) (w : ∀ l : S, X l),
        Function.updateFinset (Function.update x k v) S w =
          Function.update (Function.updateFinset x S w) k v := fun v w ↦ by
      ext j
      by_cases hjs : j ∈ S
      · have hjk : j ≠ k := by rintro rfl; exact hkS hjs
        simp [Function.updateFinset_def, hjs, Function.update_of_ne hjk]
      · by_cases hjk : j = k
        · subst hjk; simp [Function.updateFinset_def, hjs]
        · simp [Function.updateFinset_def, hjs, Function.update_of_ne hjk]
    have h_start :
        condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ' i y)) (Function.update x k v₁) =
          condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ_hyb ∅ i y)) x := by
      rw [condExpFinset_def, condExpFinset_def]; congr 1; ext w; congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ψ_hyb, hupd_comm v₁ w]
    have h_end :
        condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ' i y)) (Function.update x k v₂) =
          condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ_hyb I i y)) x := by
      rw [condExpFinset_def, condExpFinset_def]; congr 1; ext w; congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [ψ_hyb]; rw [hupd_comm v₂ w]
      by_cases hiI : i ∈ I
      · simp [hiI]
      · simp only [hiI, ↓reduceIte]
        have hkJi : k ∉ J i := fun h ↦ hiI (Finset.mem_filter.mpr ⟨hi, h⟩)
        rw [(hdep' i hi).apply_update_of_notMem hkJi _ v₂,
          (hdep' i hi).apply_update_of_notMem hkJi _ v₁]
    have hchain : ∀ I' : Finset κ, (∀ m ∈ I', m ∈ s ∧ k ∈ J m) →
        InnerProductGeometry.angle
          (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ_hyb ∅ i y)) x)
          (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ_hyb I' i y)) x) ≤
          (I'.card : ℝ) * (discreteAngleThreshold r / (c : ℝ)) := by
      intro I'
      induction I' using Finset.induction_on with
      | empty =>
        intro _
        rw [InnerProductGeometry.angle_self
          (hS_ne_all (ψ_hyb ∅) (hψ_meas ∅) (hψ_lip ∅) (hψ_dep ∅) x)]
        simp
      | @insert m I' hmI' ihI' =>
        intro hmem
        have hm_all := hmem m (Finset.mem_insert_self m I')
        have hstep := single_potential_hybrid_angle_step μ hr hc hz hcard hkS hih_sub
          (hψ_meas I') (hψ_lip I') (hψ_dep I') (hψ_meas (insert m I')) (hψ_lip (insert m I'))
          hm_all.1 hm_all.2
          (fun i _ him ↦ by dsimp [ψ_hyb]; simp [Finset.mem_insert, him])
          (fun y ↦ by
            dsimp [ψ_hyb]; simp only [Finset.mem_insert_self, ↓reduceIte, hmI']
            refine ((isHammingOneLipschitz_iff _).mp (hlip' m hm_all.1))
              fun (j : ι) (hj : j ≠ k) ↦ ?_
            simp [Function.update_of_ne hj])
          (by
            have h1 : (fun y ↦ ψ_hyb (insert m I') m y - ψ_hyb I' m y) =
                fun y ↦ φ' m (Function.update y k v₂) - φ' m (Function.update y k v₁) := by
              ext y; dsimp [ψ_hyb]; simp [hmI']
            rw [h1]
            exact ((hdep' m hm_all.1).fix_coord k v₂).sub ((hdep' m hm_all.1).fix_coord k v₁))
          (hS_ne_all (ψ_hyb I') (hψ_meas I') (hψ_lip I') (hψ_dep I')) x
        have htri := InnerProductGeometry.angle_le_angle_add_angle
          (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ_hyb ∅ i y)) x)
          (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ_hyb I' i y)) x)
          (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, ψ_hyb (insert m I') i y)) x)
        have hsum := add_le_add (ihI' fun m' hm' ↦ hmem m' (Finset.mem_insert_of_mem hm')) hstep
        rw [Finset.card_insert_of_notMem hmI', Nat.cast_add, Nat.cast_one]
        linarith
    rw [h_start, h_end]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hc)
    have hI_le : (I.card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hdeg k
    have hch := hchain I fun m hm ↦ Finset.mem_filter.mp hm
    have hmul := mul_le_mul_of_nonneg_right hI_le
      (div_nonneg (discreteAngleThreshold_pos hr).le hc_pos.le)
    rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
    exact hch.trans hmul

/-- Nonvanishing projection of `condExpFinset_exp_sum_ne_zero_and_angle_le`. -/
theorem condExpFinset_exp_sum_ne_zero {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {s : Finset κ} (S : Finset ι) (φ : κ → (∀ j, X j) → ℂ) (J : κ → Finset ι)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i ∈ s, Measurable (φ i)) (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i ∈ s, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c)
    (x : ∀ j, X j) :
    condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x ≠ 0 :=
  (condExpFinset_exp_sum_ne_zero_and_angle_le μ S φ J hr hc hz hmeas hlip hdep hcard hdeg).1 x

/-- Single-coordinate angular rotation bound from `condExpFinset_exp_sum_ne_zero_and_angle_le`. -/
theorem condExpFinset_exp_sum_angle_le {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {s : Finset κ} (S : Finset ι) (φ : κ → (∀ j, X j) → ℂ) (J : κ → Finset ι)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i ∈ s, Measurable (φ i)) (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i ∈ s, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c)
    {k : ι} (hk : k ∉ S) (x : ∀ j, X j) (v₁ v₂ : X k) :
    InnerProductGeometry.angle
      (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k v₁))
      (condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k v₂)) ≤
      discreteAngleThreshold r :=
  (condExpFinset_exp_sum_ne_zero_and_angle_le μ S φ J hr hc hz hmeas hlip hdep hcard hdeg).2
    k hk x v₁ v₂

/-- Iterated cosine contraction lower bound for conditional expectations of discrete multi-spin
partition functions: for any `S₀ ⊆ S`, `Real.cos (discreteAngleThreshold r / 2) ^ S₀.card` times
the `S₀`-marginal of `‖condExpFinset μ (S \ S₀) (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ i w))‖` is at
most `‖condExpFinset μ S (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ i w)) x‖`. -/
theorem norm_condExpFinset_exp_sum_ge {ι κ : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    {s : Finset κ} {S S₀ : Finset ι} (hS₀ : S₀ ⊆ S)
    (φ : κ → (∀ j, X j) → ℂ) (J : κ → Finset ι)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i ∈ s, Measurable (φ i)) (hlip : ∀ i ∈ s, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i ∈ s, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c)
    (x : ∀ j, X j) :
    Real.cos (discreteAngleThreshold r / 2) ^ S₀.card *
      condExpFinset μ S₀
        (fun y ↦ ‖condExpFinset μ (S \ S₀) (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ i w)) y‖) x ≤
      ‖condExpFinset μ S (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ i w)) x‖ :=
  norm_condExpFinset_ge_of_ih μ hr
    (fun _ φ' hψm hψl hψd ↦
      condExpFinset_exp_sum_ne_zero_and_angle_le μ _ φ' J hr hc hz hψm hψl hψd hcard hdeg)
    hmeas hlip hdep hS₀ x

end Induction

/-! ### 4. Discrete Multi-Spin Zero-Free Region and Quantitative Modulus Bounds -/

section MainTheorem

/-- Discrete multi-spin partition function zero-free region: on a finite product of probability
spaces, if each measurable potential `φ i` is Hamming `1`-Lipschitz and depends on at most `r ≥ 2`
coordinates with each coordinate appearing in at most `c ≥ 1` potentials, then
`∫ x, Complex.exp (z * ∑ i : κ, φ i x) ∂Measure.pi μ ≠ 0` whenever
`‖z‖ ≤ 1 / (3 c √(r - 1))`. -/
theorem integral_exp_sum_ne_zero_of_isHammingOneLipschitz {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (φ : κ → (∀ j, X j) → ℂ) (J : κ → Finset ι)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i : κ, Measurable (φ i)) (hlip : ∀ i : κ, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i : κ, DependsOnCoords (J i) (φ i)) (hcard : ∀ i : κ, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈ J i).card ≤ c) :
    ∫ x, Complex.exp (z * ∑ i : κ, φ i x) ∂Measure.pi μ ≠ 0 := by
  obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (Measure.pi μ)
  have hne := condExpFinset_exp_sum_ne_zero μ Finset.univ φ J hr hc hz
    (fun i _ ↦ hmeas i) (fun i _ ↦ hlip i) (fun i _ ↦ hdep i) (fun i _ ↦ hcard i) hdeg x₀
  rwa [condExpFinset_univ] at hne

/-- Quantitative upper and lower modulus bounds for discrete multi-spin partition functions:
under the hypotheses of `integral_exp_sum_ne_zero_of_isHammingOneLipschitz` together with
`0 ≤ L` and `‖φ i x‖ ≤ L` for all `i` and `x`, the modulus
`‖∫ x, Complex.exp (z * ∑ i : κ, φ i x) ∂Measure.pi μ‖` is bounded below by
`Real.exp (-‖z‖ * Fintype.card κ * L) *`
`Real.cos (Real.pi / (4 * Real.sqrt (r - 1))) ^ Fintype.card ι`
and above by `Real.exp (‖z‖ * Fintype.card κ * L)`. -/
theorem norm_integral_exp_sum_bounds_of_isHammingOneLipschitz {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (φ : κ → (∀ j, X j) → ℂ) (J : κ → Finset ι)
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i : κ, Measurable (φ i)) (hlip : ∀ i : κ, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i : κ, DependsOnCoords (J i) (φ i)) (hcard : ∀ i : κ, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈ J i).card ≤ c)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ i x, ‖φ i x‖ ≤ L) :
    Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) *
        Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) - 1))) ^ Fintype.card ι ≤
      ‖∫ x, Complex.exp (z * ∑ i : κ, φ i x) ∂Measure.pi μ‖ ∧
      ‖∫ x, Complex.exp (z * ∑ i : κ, φ i x) ∂Measure.pi μ‖ ≤
        Real.exp (‖z‖ * (Fintype.card κ : ℝ) * L) := by
  have hsum_bound : ∀ x : ∀ j, X j, ‖z * ∑ i : κ, φ i x‖ ≤ ‖z‖ * (Fintype.card κ : ℝ) * L :=
    fun x ↦ by
      rw [norm_mul]
      have hcardL_nn : 0 ≤ (Fintype.card κ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL
      have h1 : ‖∑ i : κ, φ i x‖ ≤ (Fintype.card κ : ℝ) * L :=
        (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hbound i x).trans (by simp [nsmul_eq_mul]))
      nlinarith [norm_nonneg z, norm_nonneg (∑ i : κ, φ i x)]
  have hpt_ub : ∀ x : ∀ j, X j,
      ‖Complex.exp (z * ∑ i : κ, φ i x)‖ ≤ Real.exp (‖z‖ * (Fintype.card κ : ℝ) * L) := fun x ↦ by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hsum_bound x))
  have hpt_lb : ∀ x : ∀ j, X j,
      Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) ≤ ‖Complex.exp (z * ∑ i : κ, φ i x)‖ := fun x ↦ by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre_abs := neg_le_of_abs_le (Complex.abs_re_le_norm (z * ∑ i : κ, φ i x))
    linarith [hsum_bound x]
  have hint := integrable_exp_sum_of_isHammingOneLipschitz μ Finset.univ φ
    (fun i _ ↦ hmeas i) (fun i _ ↦ hlip i) z
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (Measure.pi μ)
    have hge := norm_condExpFinset_exp_sum_ge μ (Finset.Subset.refl Finset.univ) φ J hr hc hz
      (fun i _ ↦ hmeas i) (fun i _ ↦ hlip i) (fun i _ ↦ hdep i) (fun i _ ↦ hcard i) hdeg x₀
    rw [Finset.sdiff_self] at hge
    simp only [condExpFinset_empty, condExpFinset_univ, Finset.card_univ] at hge
    have hdiv_eq : discreteAngleThreshold r / 2 = Real.pi / (4 * Real.sqrt ((r : ℝ) - 1)) := by
      rw [discreteAngleThreshold_def]; ring
    rw [hdiv_eq] at hge
    have hint_lb : Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) ≤
        ∫ x, ‖Complex.exp (z * ∑ i : κ, φ i x)‖ ∂Measure.pi μ := by
      simpa using integral_mono (integrable_const _) hint.norm hpt_lb
    have hcos_pow_nn : 0 ≤ Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) - 1))) ^ Fintype.card ι := by
      rw [← hdiv_eq]; exact pow_nonneg (cos_half_discreteAngleThreshold_pos hr).le _
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hint_lb hcos_pow_nn).trans hge
  · refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono hint.norm (integrable_const _) hpt_ub

/-- `Fin n` / `Fin m` specialization of `integral_exp_sum_ne_zero_of_isHammingOneLipschitz`. -/
theorem integral_exp_sum_ne_zero_fin {n m : ℕ} {X : Fin n → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (φ : Fin m → (∀ j, X j) → ℂ) (J : Fin m → Finset (Fin n))
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i : Fin m, Measurable (φ i)) (hlip : ∀ i : Fin m, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i : Fin m, DependsOnCoords (J i) (φ i)) (hcard : ∀ i : Fin m, (J i).card ≤ r)
    (hdeg : ∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ j ∈ J i).card ≤ c) :
    ∫ x, Complex.exp (z * ∑ i : Fin m, φ i x) ∂Measure.pi μ ≠ 0 :=
  integral_exp_sum_ne_zero_of_isHammingOneLipschitz μ φ J hr hc hz hmeas hlip hdep hcard hdeg

/-- `Fin n` / `Fin m` specialization of `norm_integral_exp_sum_bounds_of_isHammingOneLipschitz`. -/
theorem norm_integral_exp_sum_bounds_fin {n m : ℕ} {X : Fin n → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (φ : Fin m → (∀ j, X j) → ℂ) (J : Fin m → Finset (Fin n))
    {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hmeas : ∀ i : Fin m, Measurable (φ i)) (hlip : ∀ i : Fin m, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i : Fin m, DependsOnCoords (J i) (φ i)) (hcard : ∀ i : Fin m, (J i).card ≤ r)
    (hdeg : ∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ j ∈ J i).card ≤ c)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ i x, ‖φ i x‖ ≤ L) :
    Real.exp (-‖z‖ * (m : ℝ) * L) *
        Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) - 1))) ^ n ≤
      ‖∫ x, Complex.exp (z * ∑ i : Fin m, φ i x) ∂Measure.pi μ‖ ∧
      ‖∫ x, Complex.exp (z * ∑ i : Fin m, φ i x) ∂Measure.pi μ‖ ≤
        Real.exp (‖z‖ * (m : ℝ) * L) := by
  simpa only [Fintype.card_fin] using
    norm_integral_exp_sum_bounds_of_isHammingOneLipschitz μ φ J hr hc hz hmeas hlip hdep hcard hdeg
      hL hbound

end MainTheorem

/-! ### 5. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate three-spin Boolean witness (`r = 3`, `c = 2`, `n = 3`, `m = 2`,
`z = 1 / 12 ≠ 0`, `L = 1`) satisfying every hypothesis of
`norm_integral_exp_sum_bounds_of_isHammingOneLipschitz` simultaneously with nonvanishing partition
function and positive lower modulus bound. -/
theorem exists_nondegenerate_multiSpin_zeroFree_witness :
    ∃ (μ : Fin 3 → Measure Bool) (_ : ∀ j, IsProbabilityMeasure (μ j))
      (φ : Fin 2 → (Fin 3 → Bool) → ℂ) (J : Fin 2 → Finset (Fin 3)) (z : ℂ),
      z ≠ 0 ∧ ‖z‖ ≤ 1 / (3 * (2 : ℝ) * Real.sqrt ((3 : ℝ) - 1)) ∧
      (∀ i, Measurable (φ i)) ∧ (∀ i, IsHammingOneLipschitz (φ i)) ∧
      (∀ i, DependsOnCoords (J i) (φ i)) ∧ (∀ i, (J i).card ≤ 3) ∧
      (∀ j, (Finset.univ.filter fun i : Fin 2 ↦ j ∈ J i).card ≤ 2) ∧
      (∀ i x, ‖φ i x‖ ≤ (1 : ℝ)) ∧
      ∫ x, Complex.exp (z * ∑ i : Fin 2, φ i x) ∂Measure.pi μ ≠ 0 ∧
      0 < Real.exp (-‖z‖ * (2 : ℝ) * 1) *
        Real.cos (Real.pi / (4 * Real.sqrt ((3 : ℝ) - 1))) ^ 3 ∧
      Real.exp (-‖z‖ * (2 : ℝ) * 1) *
          Real.cos (Real.pi / (4 * Real.sqrt ((3 : ℝ) - 1))) ^ 3 ≤
        ‖∫ x, Complex.exp (z * ∑ i : Fin 2, φ i x) ∂Measure.pi μ‖ ∧
      ‖∫ x, Complex.exp (z * ∑ i : Fin 2, φ i x) ∂Measure.pi μ‖ ≤
        Real.exp (‖z‖ * (2 : ℝ) * 1) := by
  let μ₀ : Measure Bool := Measure.uniformOfFinset Finset.univ
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    dsimp [μ₀]; rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  let μ : Fin 3 → Measure Bool := fun _ ↦ μ₀
  let J : Fin 2 → Finset (Fin 3) := ![{0, 1, 2}, {0, 1}]
  let φ : Fin 2 → (Fin 3 → Bool) → ℂ :=
    ![fun x ↦ if x 0 && x 1 && x 2 then 1 else 0,
      fun x ↦ if x 0 != x 1 then Complex.I else 0]
  let z : ℂ := (1 / 12 : ℂ)
  have hz_ne : z ≠ 0 := by norm_num [z]
  have hz_norm : ‖z‖ = 1 / 12 := by
    dsimp [z]; rw [show (1 / 12 : ℂ) = ((1 / 12 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hz_bound : ‖z‖ ≤ 1 / (3 * (2 : ℝ) * Real.sqrt ((3 : ℝ) - 1)) := by
    rw [hz_norm]
    have hsqrt_le : Real.sqrt ((3 : ℝ) - 1) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hden_pos : 0 < 3 * (2 : ℝ) * Real.sqrt ((3 : ℝ) - 1) := by
      have : 0 < Real.sqrt ((3 : ℝ) - 1) := Real.sqrt_pos.mpr (by norm_num)
      positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
  have hmeas : ∀ i : Fin 2, Measurable (φ i) := fun _ ↦ Measurable.of_discrete
  have hbound : ∀ i x, ‖φ i x‖ ≤ (1 : ℝ) := fun i x ↦ by
    fin_cases i <;> dsimp [φ] <;> split_ifs <;> simp
  have hlip : ∀ i : Fin 2, IsHammingOneLipschitz (φ i) := fun i ↦ by
    rw [isHammingOneLipschitz_iff]; intro x y _ _
    fin_cases i <;> dsimp [φ] <;> split_ifs <;> simp
  have hdep : ∀ i : Fin 2, DependsOnCoords (J i) (φ i) := fun i ↦ by
    rw [dependsOnCoords_iff]; intro x y hxy; fin_cases i
    · simp [φ, hxy 0 (by simp [J]), hxy 1 (by simp [J]), hxy 2 (by simp [J])]
    · simp [φ, hxy 0 (by simp [J]), hxy 1 (by simp [J])]
  have hcard : ∀ i : Fin 2, (J i).card ≤ 3 := fun i ↦ by fin_cases i <;> decide
  have hdeg : ∀ j : Fin 3, (Finset.univ.filter fun i : Fin 2 ↦ j ∈ J i).card ≤ 2 := fun j ↦ by
    fin_cases j <;> decide
  have hne := integral_exp_sum_ne_zero_fin μ φ J (by norm_num) (by norm_num) hz_bound
    hmeas hlip hdep hcard hdeg
  obtain ⟨hlb, hub⟩ := norm_integral_exp_sum_bounds_fin μ φ J (by norm_num) (by norm_num) hz_bound
    hmeas hlip hdep hcard hdeg zero_le_one hbound
  have hpos_lb : 0 < Real.exp (-‖z‖ * (2 : ℝ) * 1) *
      Real.cos (Real.pi / (4 * Real.sqrt ((3 : ℝ) - 1))) ^ 3 := by
    have hcos_pos : 0 < Real.cos (Real.pi / (4 * Real.sqrt ((3 : ℝ) - 1))) := by
      have heq : Real.pi / (4 * Real.sqrt ((3 : ℝ) - 1)) = discreteAngleThreshold 3 / 2 := by
        rw [discreteAngleThreshold_def]; ring
      rw [heq]; exact cos_half_discreteAngleThreshold_pos (by norm_num)
    positivity
  exact ⟨μ, fun _ ↦ hμ₀, φ, J, z, hz_ne, hz_bound, hmeas, hlip, hdep, hcard, hdeg, hbound,
    hne, hpos_lb, hlb, hub⟩

end NonVacuity

end Papers.arxiv_2406_04179
