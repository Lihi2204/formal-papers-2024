module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinpeng Li, Jingxu Niu, Ke Zhou, "On the upper and lower covariances under multiple
probabilities", arXiv:2402.17462 (v1), https://arxiv.org/abs/2402.17462. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2402.17462/README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance

/-!
# Sublinear Variance and the Variance Envelope Theorem

Credal convex hulls, observables with finite upper second moment, upper/lower means and
mean-uncertainty intervals, upper/lower variances, strict convexity, domain enlargement, and the
Variance Envelope Theorem under multiple probability measures.

## Main declarations

`credalConvexHull`, `subset_credalConvexHull`, `nonempty_credalConvexHull`,
`isProbabilityMeasure_of_mem_credalConvexHull`, `integrable_of_mem_credalConvexHull`,
`memLp_two_of_mem_credalConvexHull`, `integral_of_mem_credalConvexHull`,
`convexComb_mem_credalConvexHull`, `upperExpectation_credalConvexHull_eq`,
`lowerExpectationMeasure_credalConvexHull_eq`, `HasFiniteUpperSqMoment`,
`HasFiniteUpperSqMoment.integrable`, `HasFiniteUpperSqMoment.bddAbove_integral`,
`HasFiniteUpperSqMoment.bddBelow_integral`, `HasFiniteUpperSqMoment.bddAbove_integral_neg`,
`HasFiniteUpperSqMoment.mem_credalConvexHull`, `HasFiniteUpperSqMoment.upperExpectation_mono`,
`upperExpectation_const`, `upperExpectation_add_le`, `upperExpectation_smul_of_nonneg`,
`upperExpectation_add_const`, `upperMean`, `lowerMean`, `meanUncertainty`,
`nonempty_meanUncertainty`, `integral_mem_meanUncertainty`,
`integral_mem_meanUncertainty_of_mem_credalConvexHull`, `integral_sub_sq_eq_variance_add_sq`,
`isLeast_range_integral_sub_sq`, `upperVariance`, `lowerVariance`,
`exists_isLeast_image_meanUncertainty_upperVariance`,
`exists_isLeast_image_meanUncertainty_lowerVariance`, `strictConvexOn_upperExpectation_sub_sq`,
`existsUnique_isMinOn_meanUncertainty_upperVariance`, `upperVariance_eq_sInf_range`,
`lowerVariance_eq_sInf_range`, `upperVariance_eq_sSup_credalConvexHull`,
`lowerVariance_eq_sInf_credalConvexHull`, `lowerVariance_eq_sInf`, `upperVariance_nonneg`,
`lowerVariance_nonneg`, `lowerVariance_le_upperVariance`, `upperVariance_singleton`,
`lowerVariance_singleton`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`, Section 2):
lines 179–191 (`credalConvexHull`, `upperExpectation_credalConvexHull_eq`, sublinear calculus),
line 194 (`upperMean`, `lowerMean`, `meanUncertainty`), `\label{eq1}` lines 201–205
(`integral_sub_sq_eq_variance_add_sq`, `isLeast_range_integral_sub_sq`), `\label{def21}` lines
208–218 (`upperVariance`, `lowerVariance`, `strictConvexOn_upperExpectation_sub_sq`,
`existsUnique_isMinOn_meanUncertainty_upperVariance`, `upperVariance_eq_sInf_range`,
`lowerVariance_eq_sInf_range`), `\label{vpt}` lines 221–228
(`upperVariance_eq_sSup_credalConvexHull`, `lowerVariance_eq_sInf_credalConvexHull`,
`lowerVariance_eq_sInf`).
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Optimization Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Credal convex hull -/

section CredalConvexHull
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite convex hull `\mathrm{co}(\mathcal{P})` of a family of measures `𝓟`. -/
def credalConvexHull (𝓟 : Set (Measure Ω)) : Set (Measure Ω) :=
  {Q : Measure Ω | ∃ (n : ℕ) (P : Fin n → Measure Ω) (w : Fin n → ℝ),
    (∀ i, P i ∈ 𝓟) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ Q = ∑ i, ENNReal.ofReal (w i) • P i}
theorem credalConvexHull_def (𝓟 : Set (Measure Ω)) : credalConvexHull 𝓟 =
    {Q : Measure Ω | ∃ (n : ℕ) (P : Fin n → Measure Ω) (w : Fin n → ℝ), (∀ i, P i ∈ 𝓟) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ Q = ∑ i, ENNReal.ofReal (w i) • P i} := rfl
@[simp, grind =] theorem mem_credalConvexHull_iff {𝓟 : Set (Measure Ω)} {Q : Measure Ω} :
    Q ∈ credalConvexHull 𝓟 ↔ ∃ (n : ℕ) (P : Fin n → Measure Ω) (w : Fin n → ℝ),
      (∀ i, P i ∈ 𝓟) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        Q = ∑ i, ENNReal.ofReal (w i) • P i := Iff.rfl
/-- Every measure in `𝓟` belongs to `credalConvexHull 𝓟`. -/
theorem subset_credalConvexHull (𝓟 : Set (Measure Ω)) : 𝓟 ⊆ credalConvexHull 𝓟 := fun P hP ↦
  ⟨1, fun _ ↦ P, fun _ ↦ 1, fun _ ↦ hP, fun _ ↦ zero_le_one, by simp, by simp⟩
/-- The convex hull of a nonempty credal set is nonempty. -/
theorem nonempty_credalConvexHull {𝓟 : Set (Measure Ω)} (h𝓟 : 𝓟.Nonempty) :
    (credalConvexHull 𝓟).Nonempty := h𝓟.mono (subset_credalConvexHull 𝓟)
/-- Every convex combination of probability measures in `𝓟` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_credalConvexHull {𝓟 : Set (Measure Ω)}
    (h𝓟 : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {Q : Measure Ω} (hQ : Q ∈ credalConvexHull 𝓟) :
    IsProbabilityMeasure Q := by
  obtain ⟨_, P, w, hP, hw0, hw1, rfl⟩ := mem_credalConvexHull_iff.mp hQ
  refine ⟨?_⟩; simp only [sum_apply, smul_apply, smul_eq_mul]
  have h1 : ∀ i, ENNReal.ofReal (w i) * P i Set.univ = ENNReal.ofReal (w i) :=
    fun i ↦ by have := h𝓟 (P i) (hP i); rw [measure_univ, mul_one]
  simp_rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw0 i), hw1, ENNReal.ofReal_one]
/-- Integrability under all `P ∈ 𝓟` transfers to `credalConvexHull 𝓟`. -/
theorem integrable_of_mem_credalConvexHull {𝓟 : Set (Measure Ω)} {Q : Measure Ω} {f : Ω → ℝ}
    (hQ : Q ∈ credalConvexHull 𝓟) (hf : ∀ P ∈ 𝓟, Integrable f P) : Integrable f Q := by
  obtain ⟨_, P, _, hP, _, _, rfl⟩ := mem_credalConvexHull_iff.mp hQ
  exact integrable_finsetSum_measure.mpr fun i _ ↦ (hf _ (hP i)).smul_measure ENNReal.ofReal_ne_top
/-- `L^2`-membership under all `P ∈ 𝓟` transfers to `credalConvexHull 𝓟`. -/
theorem memLp_two_of_mem_credalConvexHull {𝓟 : Set (Measure Ω)} {Q : Measure Ω} {f : Ω → ℝ}
    (hQ : Q ∈ credalConvexHull 𝓟) (hf : ∀ P ∈ 𝓟, MemLp f 2 P) : MemLp f 2 Q := by
  classical
  obtain ⟨n, P, w, hP, _, _, rfl⟩ := mem_credalConvexHull_iff.mp hQ
  suffices h : ∀ s : Finset (Fin n), MemLp f 2 (∑ i ∈ s, ENNReal.ofReal (w i) • P i) from h _
  intro s; induction s using Finset.induction_on with
  | empty => simp [MemLp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hf (P i) (hP i)).smul_measure ENNReal.ofReal_ne_top).add_measure ih
/-- Integration against a finite convex combination `Q = ∑ i, w_i P_i` expands linearly. -/
theorem integral_of_mem_credalConvexHull {Q : Measure Ω} {n : ℕ} {P : Fin n → Measure Ω}
    {w : Fin n → ℝ} {f : Ω → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hQ : Q = ∑ i, ENNReal.ofReal (w i) • P i) (hf : ∀ i, Integrable f (P i)) :
    ∫ ω, f ω ∂Q = ∑ i, w i * ∫ ω, f ω ∂P i := by
  rw [hQ, integral_finsetSum_measure fun i _ ↦ (hf i).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw0 i)]
/-- `credalConvexHull 𝓟` is closed under binary convex combinations of measures. -/
theorem convexComb_mem_credalConvexHull {𝓟 : Set (Measure Ω)} {Q₁ Q₂ : Measure Ω}
    (hQ₁ : Q₁ ∈ credalConvexHull 𝓟) (hQ₂ : Q₂ ∈ credalConvexHull 𝓟) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂ ∈ credalConvexHull 𝓟 := by
  obtain ⟨n₁, P₁, w₁, hP₁, hw₁0, hw₁1, rfl⟩ := mem_credalConvexHull_iff.mp hQ₁
  obtain ⟨n₂, P₂, w₂, hP₂, hw₂0, hw₂1, rfl⟩ := mem_credalConvexHull_iff.mp hQ₂
  refine ⟨n₁ + n₂, Fin.addCases P₁ P₂, Fin.addCases (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j),
    fun k ↦ by induction k using Fin.addCases <;> simp [hP₁, hP₂],
    fun k ↦ by induction k using Fin.addCases <;> simp [mul_nonneg, ha, hb, hw₁0, hw₂0], ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
  · rw [Fin.sum_univ_add, Finset.smul_sum, Finset.smul_sum]
    simp only [Fin.addCases_left, Fin.addCases_right, smul_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.ofReal_mul (by assumption)]

private lemma sum_mul_le_of_sum_one {n : ℕ} {w v : Fin n → ℝ} {B : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hv : ∀ i, v i ≤ B) : ∑ i, w i * v i ≤ B :=
  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hw0 i)).trans_eq
    (by rw [← Finset.sum_mul, hw1, one_mul])

private lemma le_sum_mul_of_sum_one {n : ℕ} {w v : Fin n → ℝ} {b : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hv : ∀ i, b ≤ v i) : b ≤ ∑ i, w i * v i :=
  (by rw [← Finset.sum_mul, hw1, one_mul] : b = ∑ i, w i * b).trans_le
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hw0 i))

/-- Upper expectations over `credalConvexHull 𝓟` and `𝓟` agree. -/
theorem upperExpectation_credalConvexHull_eq {𝓟 : Set (Measure Ω)} {X : Ω → ℝ}
    (h𝓟_ne : 𝓟.Nonempty) (hX_int : ∀ P ∈ 𝓟, Integrable X P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)) :
    upperExpectation (credalConvexHull 𝓟) X = upperExpectation 𝓟 X := by
  have hle : ∀ Q ∈ credalConvexHull 𝓟, ∫ ω, X ω ∂Q ≤ upperExpectation 𝓟 X := fun Q hQ ↦ by
    obtain ⟨_, P, w, hP, hw0, hw1, rfl⟩ := mem_credalConvexHull_iff.mp hQ
    rw [integral_of_mem_credalConvexHull hw0 rfl fun i ↦ hX_int _ (hP i)]
    exact sum_mul_le_of_sum_one hw0 hw1 fun i ↦ le_upperExpectation_of_mem hbdd (hP i)
  refine le_antisymm ?_ ?_
  · rw [upperExpectation_apply]
    exact csSup_le ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hle Q hQ
  · simp only [upperExpectation_apply]
    exact csSup_le_csSup ⟨upperExpectation 𝓟 X, by rintro _ ⟨Q, hQ, rfl⟩; exact hle Q hQ⟩
      (h𝓟_ne.image _) (image_mono (subset_credalConvexHull 𝓟))
/-- Lower expectations over `credalConvexHull 𝓟` and `𝓟` agree. -/
theorem lowerExpectationMeasure_credalConvexHull_eq {𝓟 : Set (Measure Ω)} {X : Ω → ℝ}
    (h𝓟_ne : 𝓟.Nonempty) (hX_int : ∀ P ∈ 𝓟, Integrable X P)
    (hbdd : BddBelow ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)) :
    lowerExpectationMeasure (credalConvexHull 𝓟) X = lowerExpectationMeasure 𝓟 X := by
  have hge : ∀ Q ∈ credalConvexHull 𝓟, lowerExpectationMeasure 𝓟 X ≤ ∫ ω, X ω ∂Q := fun Q hQ ↦ by
    obtain ⟨_, P, w, hP, hw0, hw1, rfl⟩ := mem_credalConvexHull_iff.mp hQ
    rw [integral_of_mem_credalConvexHull hw0 rfl fun i ↦ hX_int _ (hP i)]
    exact le_sum_mul_of_sum_one hw0 hw1 fun i ↦ lowerExpectationMeasure_le_of_mem hbdd (hP i)
  refine le_antisymm ?_ ?_
  · simp only [lowerExpectationMeasure_apply]
    exact csInf_le_csInf ⟨lowerExpectationMeasure 𝓟 X, by rintro _ ⟨Q, hQ, rfl⟩; exact hge Q hQ⟩
      (h𝓟_ne.image _) (image_mono (subset_credalConvexHull 𝓟))
  · rw [lowerExpectationMeasure_apply (𝓟 := credalConvexHull 𝓟)]
    exact le_csInf ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hge Q hQ
end CredalConvexHull

/-! ### 2. Finite upper second moment and sublinear expectation calculus -/

section FiniteUpperSqMoment
variable {Ω : Type*} [MeasurableSpace Ω] {𝓟 : Set (Measure Ω)}

/-- `X` has finite upper second moment under `𝓟` when `X ∈ L^2(P)` for `P ∈ 𝓟` and
`{∫ ω, X ω ^ 2 ∂P | P ∈ 𝓟}` is bounded above. -/
def HasFiniteUpperSqMoment (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : Prop :=
  (∀ P ∈ 𝓟, MemLp X 2 P) ∧ BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ^ 2 ∂P) '' 𝓟)
theorem hasFiniteUpperSqMoment_def (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : HasFiniteUpperSqMoment 𝓟 X =
    ((∀ P ∈ 𝓟, MemLp X 2 P) ∧ BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ^ 2 ∂P) '' 𝓟)) := rfl
@[simp, grind =] theorem hasFiniteUpperSqMoment_iff {𝓟 : Set (Measure Ω)} {X : Ω → ℝ} :
    HasFiniteUpperSqMoment 𝓟 X ↔
      (∀ P ∈ 𝓟, MemLp X 2 P) ∧ BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ^ 2 ∂P) '' 𝓟) := Iff.rfl
/-- Under a probability family `𝓟`, `HasFiniteUpperSqMoment 𝓟 X` implies `P`-integrability. -/
theorem HasFiniteUpperSqMoment.integrable (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) {P : Measure Ω} (hP : P ∈ 𝓟) :
    Integrable X P := by have := h𝓟_prob P hP; exact (hX.1 P hP).integrable one_le_two
/-- Negation preserves `HasFiniteUpperSqMoment 𝓟`. -/
theorem HasFiniteUpperSqMoment.neg {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    HasFiniteUpperSqMoment 𝓟 (-X) := ⟨fun P hP ↦ (hX.1 P hP).neg, by simpa using hX.2⟩

private lemma integral_le_one_add_sq_half {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) : ∫ ω, X ω ∂P ≤ (1 + ∫ ω, X ω ^ 2 ∂P) / 2 := by
  have h1 : Integrable (fun ω ↦ (1 + X ω ^ 2) / 2) P :=
    ((integrable_const (1 : ℝ)).add hX.integrable_sq).div_const 2
  have hle := integral_mono (hX.integrable one_le_two) h1 fun ω ↦ by nlinarith [sq_nonneg (X ω - 1)]
  rwa [integral_div, integral_add (integrable_const (1 : ℝ)) hX.integrable_sq,
    integral_const, probReal_univ, one_smul] at hle

private lemma abs_integral_le_of_sq_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) {B : ℝ} (hB : ∫ ω, X ω ^ 2 ∂P ≤ B) : |∫ ω, X ω ∂P| ≤ (1 + B) / 2 := by
  have hpos := integral_le_one_add_sq_half hX; have hneg := integral_le_one_add_sq_half hX.neg
  have hnsq : ∫ ω, (-X) ω ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P := by simp
  have hneq : ∫ ω, (-X) ω ∂P = -∫ ω, X ω ∂P := integral_neg X
  rw [hneq, hnsq] at hneg; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- First-moment upper boundedness from `HasFiniteUpperSqMoment 𝓟 X`. -/
theorem HasFiniteUpperSqMoment.bddAbove_integral (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) := by
  obtain ⟨B, hB⟩ := hX.2; refine ⟨(1 + B) / 2, ?_⟩; rintro _ ⟨P, hP, rfl⟩; dsimp only
  have := h𝓟_prob P hP; exact (le_abs_self _).trans (abs_integral_le_of_sq_le (hX.1 P hP)
    (hB ⟨P, hP, rfl⟩))
/-- Upper boundedness of `{∫ ω, -X ω ∂P | P ∈ 𝓟}` from `HasFiniteUpperSqMoment 𝓟 X`. -/
theorem HasFiniteUpperSqMoment.bddAbove_integral_neg (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, -X ω ∂P) '' 𝓟) := hX.neg.bddAbove_integral h𝓟_prob
/-- First-moment lower boundedness from `HasFiniteUpperSqMoment 𝓟 X`. -/
theorem HasFiniteUpperSqMoment.bddBelow_integral (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    BddBelow ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟) :=
  bddBelow_image_integral_of_bddAbove_neg (hX.bddAbove_integral_neg h𝓟_prob)

private lemma hasFiniteUpperSqMoment_const (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (c : ℝ) :
    HasFiniteUpperSqMoment 𝓟 (fun _ ↦ c) :=
  ⟨fun P hP ↦ by have := h𝓟_prob P hP; exact memLp_const c,
    ⟨c ^ 2, by rintro _ ⟨P, hP, rfl⟩; dsimp only; have := h𝓟_prob P hP; simp [probReal_univ]⟩⟩

/-- Addition preserves `HasFiniteUpperSqMoment 𝓟`. -/
theorem HasFiniteUpperSqMoment.add {X Y : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    (hY : HasFiniteUpperSqMoment 𝓟 Y) : HasFiniteUpperSqMoment 𝓟 (X + Y) := by
  obtain ⟨BX, hBX⟩ := hX.2; obtain ⟨BY, hBY⟩ := hY.2
  refine ⟨fun P hP ↦ (hX.1 P hP).add (hY.1 P hP), ⟨2 * (BX + BY), ?_⟩⟩
  rintro _ ⟨P, hP, rfl⟩; dsimp only
  have hXsq := (hX.1 P hP).integrable_sq; have hYsq := (hY.1 P hP).integrable_sq
  have hadd : Integrable (fun ω ↦ X ω ^ 2 + Y ω ^ 2) P := hXsq.add hYsq
  have hle := integral_mono ((hX.1 P hP).add (hY.1 P hP)).integrable_sq (hadd.const_mul 2)
    fun ω ↦ by change (X ω + Y ω) ^ 2 ≤ 2 * (X ω ^ 2 + Y ω ^ 2); nlinarith [sq_nonneg (X ω - Y ω)]
  rw [integral_const_mul, integral_add hXsq hYsq] at hle
  linarith [show ∫ ω, X ω ^ 2 ∂P ≤ BX from hBX ⟨P, hP, rfl⟩,
    show ∫ ω, Y ω ^ 2 ∂P ≤ BY from hBY ⟨P, hP, rfl⟩]
/-- Subtraction preserves `HasFiniteUpperSqMoment 𝓟`. -/
theorem HasFiniteUpperSqMoment.sub {X Y : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    (hY : HasFiniteUpperSqMoment 𝓟 Y) : HasFiniteUpperSqMoment 𝓟 (X - Y) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg
/-- Scalar multiplication preserves `HasFiniteUpperSqMoment 𝓟`. -/
theorem HasFiniteUpperSqMoment.smul {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (c : ℝ) :
    HasFiniteUpperSqMoment 𝓟 (c • X) := by
  obtain ⟨B, hB⟩ := hX.2; refine ⟨fun P hP ↦ (hX.1 P hP).const_smul c, ⟨c ^ 2 * B, ?_⟩⟩
  rintro _ ⟨P, hP, rfl⟩; dsimp only
  rw [show (fun ω ↦ (c • X) ω ^ 2) = fun ω ↦ c ^ 2 * X ω ^ 2 by ext; simp [mul_pow],
    integral_const_mul]; exact mul_le_mul_of_nonneg_left (hB ⟨P, hP, rfl⟩) (sq_nonneg c)
/-- Pointwise multiplication by a constant preserves `HasFiniteUpperSqMoment 𝓟`. -/
theorem HasFiniteUpperSqMoment.const_mul {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (c : ℝ) :
    HasFiniteUpperSqMoment 𝓟 (fun ω ↦ c * X ω) := hX.smul c
/-- Adding a constant preserves `HasFiniteUpperSqMoment 𝓟` under a probability family `𝓟`. -/
theorem HasFiniteUpperSqMoment.add_const (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (c : ℝ) :
    HasFiniteUpperSqMoment 𝓟 (fun ω ↦ X ω + c) := hX.add (hasFiniteUpperSqMoment_const h𝓟_prob c)
/-- Subtracting a constant preserves `HasFiniteUpperSqMoment 𝓟` under a probability family. -/
theorem HasFiniteUpperSqMoment.sub_const (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (c : ℝ) :
    HasFiniteUpperSqMoment 𝓟 (fun ω ↦ X ω - c) := by
  simpa only [sub_eq_add_neg] using hX.add_const h𝓟_prob (-c)
/-- Products of observables with finite upper second moment are `P`-integrable for `P ∈ 𝓟`. -/
theorem HasFiniteUpperSqMoment.integrable_mul {X Y : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    (hY : HasFiniteUpperSqMoment 𝓟 Y) {P : Measure Ω} (hP : P ∈ 𝓟) :
    Integrable (fun ω ↦ X ω * Y ω) P := (hX.1 P hP).integrable_mul (hY.1 P hP)
/-- Cross products `{∫ ω, X ω * Y ω ∂P | P ∈ 𝓟}` are bounded above. -/
theorem HasFiniteUpperSqMoment.bddAbove_integral_mul {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω * Y ω ∂P) '' 𝓟) := by
  obtain ⟨BX, hBX⟩ := hX.2; obtain ⟨BY, hBY⟩ := hY.2; refine ⟨(BX + BY) / 2, ?_⟩
  rintro _ ⟨P, hP, rfl⟩; dsimp only
  have hXsq := (hX.1 P hP).integrable_sq; have hYsq := (hY.1 P hP).integrable_sq
  have hadd : Integrable (fun ω ↦ X ω ^ 2 + Y ω ^ 2) P := hXsq.add hYsq
  have hle := integral_mono (hX.integrable_mul hY hP) (hadd.div_const 2)
    fun ω ↦ by nlinarith [sq_nonneg (X ω - Y ω)]
  rw [integral_div, integral_add hXsq hYsq] at hle
  linarith [show ∫ ω, X ω ^ 2 ∂P ≤ BX from hBX ⟨P, hP, rfl⟩,
    show ∫ ω, Y ω ^ 2 ∂P ≤ BY from hBY ⟨P, hP, rfl⟩]
/-- For any `μ : ℝ`, `{∫ ω, (X ω - μ) ^ 2 ∂P | P ∈ 𝓟}` is bounded above. -/
theorem HasFiniteUpperSqMoment.bddAbove_integral_sub_sq (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (μ : ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) '' 𝓟) := (hX.sub_const h𝓟_prob μ).2
/-- For any `μ : ℝ`, `{∫ ω, -(X ω - μ) ^ 2 ∂P | P ∈ 𝓟}` is bounded above. -/
theorem HasFiniteUpperSqMoment.bddAbove_integral_neg_sub_sq
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (μ : ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, -(X ω - μ) ^ 2 ∂P) '' 𝓟) := by
  refine ⟨0, ?_⟩; rintro _ ⟨P, hP, rfl⟩; dsimp only; have := h𝓟_prob P hP
  have hint : Integrable (fun ω ↦ -(X ω - μ) ^ 2) P :=
    ((hX.sub_const h𝓟_prob μ).1 P hP).integrable_sq.neg
  simpa only [integral_const, smul_zero] using
    integral_mono hint (integrable_const (0 : ℝ)) fun _ ↦ neg_nonpos.mpr (sq_nonneg _)
/-- `HasFiniteUpperSqMoment` transfers from `𝓟` to `credalConvexHull 𝓟`. -/
theorem HasFiniteUpperSqMoment.mem_credalConvexHull {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) : HasFiniteUpperSqMoment (credalConvexHull 𝓟) X := by
  obtain ⟨B, hB⟩ := hX.2; refine ⟨fun Q hQ ↦ memLp_two_of_mem_credalConvexHull hQ hX.1, ⟨B, ?_⟩⟩
  rintro _ ⟨Q, hQ, rfl⟩; dsimp only
  obtain ⟨_, P, w, hP, hw0, hw1, rfl⟩ := mem_credalConvexHull_iff.mp hQ
  rw [integral_of_mem_credalConvexHull hw0 rfl fun i ↦ (hX.1 _ (hP i)).integrable_sq]
  exact sum_mul_le_of_sum_one hw0 hw1 fun i ↦ hB ⟨P i, hP i, rfl⟩
/-- Monotonicity of `upperExpectation 𝓟` on `HasFiniteUpperSqMoment 𝓟` observables. -/
theorem HasFiniteUpperSqMoment.upperExpectation_mono (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    (hY : HasFiniteUpperSqMoment 𝓟 Y) (hXY : X ≤ Y) :
    upperExpectation 𝓟 X ≤ upperExpectation 𝓟 Y :=
  ProbabilityTheory.upperExpectation_mono h𝓟_ne hXY (fun _ hP ↦ hX.integrable h𝓟_prob hP)
    (fun _ hP ↦ hY.integrable h𝓟_prob hP) (hY.bddAbove_integral h𝓟_prob)
/-- Constant preservation `upperExpectation 𝓟 (fun _ ↦ c) = c`. -/
theorem upperExpectation_const (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    (c : ℝ) : upperExpectation 𝓟 (fun _ ↦ c) = c := by
  have hint : ∀ P ∈ 𝓟, ∫ _ : Ω, c ∂P = c :=
    fun P hP ↦ by have := h𝓟_prob P hP; simp [integral_const, probReal_univ]
  rw [upperExpectation_apply]
  refine le_antisymm (csSup_le (h𝓟_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ (hint Q hQ).le) ?_
  obtain ⟨P, hP⟩ := h𝓟_ne
  exact le_csSup ⟨c, by rintro _ ⟨Q, hQ, rfl⟩; exact (hint Q hQ).le⟩ ⟨P, hP, hint P hP⟩
/-- Subadditivity of `upperExpectation 𝓟` on `HasFiniteUpperSqMoment 𝓟` observables. -/
theorem upperExpectation_add_le (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X Y : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperExpectation 𝓟 (X + Y) ≤ upperExpectation 𝓟 X + upperExpectation 𝓟 Y := by
  rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; dsimp only; change ∫ ω, X ω + Y ω ∂P ≤ _
  rw [integral_add (hX.integrable h𝓟_prob hP) (hY.integrable h𝓟_prob hP)]
  exact add_le_add (le_upperExpectation_of_mem (hX.bddAbove_integral h𝓟_prob) hP)
    (le_upperExpectation_of_mem (hY.bddAbove_integral h𝓟_prob) hP)

private lemma upperExpectation_smul_le (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    {c : ℝ} (hc : 0 ≤ c) : upperExpectation 𝓟 (c • X) ≤ c * upperExpectation 𝓟 X := by
  rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; dsimp only; change ∫ ω, c * X ω ∂P ≤ _; rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_upperExpectation_of_mem (hX.bddAbove_integral h𝓟_prob) hP) hc

/-- Positive homogeneity of `upperExpectation 𝓟` for `c ≥ 0`. -/
theorem upperExpectation_smul_of_nonneg (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    {c : ℝ} (hc : 0 ≤ c) : upperExpectation 𝓟 (c • X) = c * upperExpectation 𝓟 X := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using upperExpectation_const h𝓟_ne h𝓟_prob 0
  · refine le_antisymm (upperExpectation_smul_le h𝓟_ne h𝓟_prob hX hc) ?_
    have hle := upperExpectation_smul_le h𝓟_ne h𝓟_prob (hX.smul c) (inv_nonneg.mpr hc)
    rw [show c⁻¹ • (c • X) = X by ext ω; simp [smul_eq_mul, hc_pos.ne']] at hle
    exact (le_inv_mul_iff₀ hc_pos).mp hle
/-- Cash-additivity `upperExpectation 𝓟 (fun ω ↦ X ω + c) = upperExpectation 𝓟 X + c`. -/
theorem upperExpectation_add_const (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (c : ℝ) :
    upperExpectation 𝓟 (fun ω ↦ X ω + c) = upperExpectation 𝓟 X + c := by
  have h1 := upperExpectation_add_le h𝓟_ne h𝓟_prob hX (hasFiniteUpperSqMoment_const h𝓟_prob c)
  change upperExpectation 𝓟 (fun ω ↦ X ω + c) ≤ upperExpectation 𝓟 X + _ at h1
  rw [upperExpectation_const h𝓟_ne h𝓟_prob c] at h1
  have h2 := upperExpectation_add_le h𝓟_ne h𝓟_prob (hX.add_const h𝓟_prob c)
    (hasFiniteUpperSqMoment_const h𝓟_prob (-c))
  rw [show (fun ω ↦ X ω + c) + (fun _ : Ω ↦ -c) = X by ext ω; simp [Pi.add_apply],
    upperExpectation_const h𝓟_ne h𝓟_prob (-c)] at h2; linarith
end FiniteUpperSqMoment

/-! ### 3. Upper mean, lower mean, and mean-uncertainty interval -/

section MeanUncertainty
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper mean `\overline{\mu}_X = \mathbb{E}^{\mathcal{P}}[X]`. -/
noncomputable def upperMean (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : ℝ := upperExpectation 𝓟 X
theorem upperMean_def (𝓟 : Set (Measure Ω)) : upperMean 𝓟 = fun X ↦ upperExpectation 𝓟 X := rfl
@[simp, grind =] theorem upperMean_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    upperMean 𝓟 X = upperExpectation 𝓟 X := rfl
/-- Lower mean `\underline{\mu}_X = -\mathbb{E}^{\mathcal{P}}[-X]`. -/
noncomputable def lowerMean (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : ℝ := lowerExpectationMeasure 𝓟 X
theorem lowerMean_def (𝓟 : Set (Measure Ω)) :
    lowerMean 𝓟 = fun X ↦ lowerExpectationMeasure 𝓟 X := rfl
@[simp, grind =] theorem lowerMean_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    lowerMean 𝓟 X = lowerExpectationMeasure 𝓟 X := rfl
/-- Conjugate representation `lowerMean 𝓟 X = -upperExpectation 𝓟 (-X)`. -/
theorem lowerMean_eq_neg_upperExpectation_neg {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    lowerMean 𝓟 X = -upperExpectation 𝓟 (-X) :=
  lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne (hX.bddAbove_integral_neg h𝓟_prob)
/-- Sandwich `lowerMean 𝓟 X ≤ upperMean 𝓟 X`. -/
theorem lowerMean_le_upperMean {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    lowerMean 𝓟 X ≤ upperMean 𝓟 X :=
  lowerExpectationMeasure_le_upperExpectation h𝓟_ne (hX.bddBelow_integral h𝓟_prob)
    (hX.bddAbove_integral h𝓟_prob)
/-- Mean-uncertainty interval `M_X = [\underline{\mu}_X, \overline{\mu}_X]`. -/
noncomputable def meanUncertainty (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : Set ℝ :=
  Set.Icc (lowerMean 𝓟 X) (upperMean 𝓟 X)
theorem meanUncertainty_def (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    meanUncertainty 𝓟 X = Set.Icc (lowerMean 𝓟 X) (upperMean 𝓟 X) := rfl
@[simp, grind =] theorem mem_meanUncertainty_iff {𝓟 : Set (Measure Ω)} {X : Ω → ℝ} {μ : ℝ} :
    μ ∈ meanUncertainty 𝓟 X ↔ lowerMean 𝓟 X ≤ μ ∧ μ ≤ upperMean 𝓟 X := Iff.rfl
/-- `meanUncertainty 𝓟 X` is nonempty for a nonempty probability family `𝓟`. -/
theorem nonempty_meanUncertainty {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    (meanUncertainty 𝓟 X).Nonempty := Set.nonempty_Icc.mpr (lowerMean_le_upperMean h𝓟_ne h𝓟_prob hX)
/-- `meanUncertainty 𝓟 X` is compact. -/
theorem isCompact_meanUncertainty (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    IsCompact (meanUncertainty 𝓟 X) := isCompact_Icc
/-- `meanUncertainty 𝓟 X` is convex. -/
theorem convex_meanUncertainty (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    Convex ℝ (meanUncertainty 𝓟 X) := convex_Icc _ _
/-- For every `P ∈ 𝓟`, `∫ ω, X ω ∂P ∈ meanUncertainty 𝓟 X`. -/
theorem integral_mem_meanUncertainty {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    {P : Measure Ω} (hP : P ∈ 𝓟) : ∫ ω, X ω ∂P ∈ meanUncertainty 𝓟 X :=
  ⟨lowerExpectationMeasure_le_of_mem (hX.bddBelow_integral h𝓟_prob) hP,
    le_upperExpectation_of_mem (hX.bddAbove_integral h𝓟_prob) hP⟩
/-- For every `Q ∈ credalConvexHull 𝓟`, `∫ ω, X ω ∂Q ∈ meanUncertainty 𝓟 X`. -/
theorem integral_mem_meanUncertainty_of_mem_credalConvexHull {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) {Q : Measure Ω} (hQ : Q ∈ credalConvexHull 𝓟) :
    ∫ ω, X ω ∂Q ∈ meanUncertainty 𝓟 X := by
  have hQ_prob : ∀ R ∈ credalConvexHull 𝓟, IsProbabilityMeasure R :=
    fun _ hR ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hR
  have hlow := lowerExpectationMeasure_le_of_mem
    (hX.mem_credalConvexHull.bddBelow_integral hQ_prob) hQ
  have hup := le_upperExpectation_of_mem (hX.mem_credalConvexHull.bddAbove_integral hQ_prob) hQ
  rw [lowerExpectationMeasure_credalConvexHull_eq h𝓟_ne (fun _ hP ↦ hX.integrable h𝓟_prob hP)
    (hX.bddBelow_integral h𝓟_prob)] at hlow
  rw [upperExpectation_credalConvexHull_eq h𝓟_ne (fun _ hP ↦ hX.integrable h𝓟_prob hP)
    (hX.bddAbove_integral h𝓟_prob)] at hup
  exact ⟨hlow, hup⟩
end MeanUncertainty

/-! ### 4. Variance shift identity and upper/lower variances -/

section VarianceDefsAndConvexity
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_sub_sq_eq_quad {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) (μ : ℝ) :
    ∫ ω, (X ω - μ) ^ 2 ∂P = μ ^ 2 - 2 * μ * ∫ ω, X ω ∂P + ∫ ω, X ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω ↦ μ ^ 2 - 2 * μ * X ω) P :=
    (integrable_const (μ ^ 2)).sub ((hX.integrable one_le_two).const_mul (2 * μ))
  rw [show (fun ω ↦ (X ω - μ) ^ 2) = fun ω ↦ (μ ^ 2 - 2 * μ * X ω) + X ω ^ 2 by ext; ring,
    integral_add h1 hX.integrable_sq, integral_sub (integrable_const (μ ^ 2))
    ((hX.integrable one_le_two).const_mul (2 * μ)), integral_const_mul, integral_const,
    probReal_univ, one_smul]

/-- Classical variance shift identity `E_P[(X - μ)^2] = V_P(X) + (E_P[X] - μ)^2`. -/
theorem integral_sub_sq_eq_variance_add_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) (μ : ℝ) :
    ∫ ω, (X ω - μ) ^ 2 ∂P = Var[X; P] + (∫ ω, X ω ∂P - μ) ^ 2 := by
  rw [integral_sub_sq_eq_quad hX μ, variance_eq_sub hX]
  change _ = (∫ ω, X ω ^ 2 ∂P - (∫ ω, X ω ∂P) ^ 2) + (∫ ω, X ω ∂P - μ) ^ 2; ring
/-- Variational characterization of classical variance: `V_P(X)` minimizes
`μ ↦ E_P[(X - μ)^2]` over `μ : ℝ`. -/
theorem isLeast_range_integral_sub_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    IsLeast (Set.range fun μ : ℝ ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) Var[X; P] :=
  ⟨⟨∫ ω, X ω ∂P, by dsimp only; rw [integral_sub_sq_eq_variance_add_sq hX]; simp⟩,
    by rintro _ ⟨μ, rfl⟩; dsimp only
       rw [integral_sub_sq_eq_variance_add_sq hX]; linarith [sq_nonneg (∫ ω, X ω ∂P - μ)]⟩
/-- Upper variance `\overline{V}(X) = \inf_{\mu \in M_X} \mathbb{E}^{\mathcal{P}}[(X - \mu)^2]`. -/
noncomputable def upperVariance (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  sInf ((fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) '' meanUncertainty 𝓟 X)
theorem upperVariance_def (𝓟 : Set (Measure Ω)) : upperVariance 𝓟 = fun X ↦
    sInf ((fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) '' meanUncertainty 𝓟 X) := rfl
theorem upperVariance_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : upperVariance 𝓟 X =
    sInf ((fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) '' meanUncertainty 𝓟 X) := rfl
/-- Lower variance
`\underline{V}(X) = \inf_{\mu \in M_X} (-\mathbb{E}^{\mathcal{P}}[-(X - \mu)^2])`. -/
noncomputable def lowerVariance (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  sInf ((fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) '' meanUncertainty 𝓟 X)
theorem lowerVariance_def (𝓟 : Set (Measure Ω)) : lowerVariance 𝓟 = fun X ↦
    sInf ((fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) ''
      meanUncertainty 𝓟 X) := rfl
theorem lowerVariance_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : lowerVariance 𝓟 X =
    sInf ((fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) ''
      meanUncertainty 𝓟 X) := rfl

private lemma bddBelow_integral_sub_sq (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) (μ : ℝ) :
    BddBelow ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) '' 𝓟) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩

private lemma bddBelow_upperExp_sub_sq {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X)
    (s : Set ℝ) : BddBelow ((fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) '' s) := by
  refine ⟨0, ?_⟩; rintro _ ⟨μ, _, rfl⟩; dsimp only
  exact upperExpectation_nonneg h𝓟_ne (fun _ ↦ sq_nonneg _)
    (hX.bddAbove_integral_sub_sq h𝓟_prob μ)

private lemma bddBelow_lowerExp_sub_sq (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) (s : Set ℝ) :
    BddBelow ((fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) '' s) := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; dsimp only; rw [lowerExpectationMeasure_apply]
  exact Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _)

private lemma continuous_of_local_lip {F : ℝ → ℝ}
    (hF : ∀ μ₀ : ℝ, ∃ K > 0, ∀ μ : ℝ, |μ - μ₀| ≤ 1 → |F μ - F μ₀| ≤ K * |μ - μ₀|) :
    Continuous F := by
  rw [continuous_iff_continuousAt]; intro μ₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨K, hKpos, hK⟩ := hF μ₀
  refine ⟨min 1 (ε / (2 * K)), lt_min one_pos (div_pos hε (by positivity)), fun {μ} hμ ↦ ?_⟩
  rw [Real.dist_eq] at hμ ⊢
  calc |F μ - F μ₀| ≤ K * |μ - μ₀| := hK μ (lt_of_lt_of_le hμ (min_le_left _ _)).le
    _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hμ (min_le_right _ _)) hKpos
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma continuous_sub_sq_envelopes {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    Continuous (fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) ∧
      Continuous (fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) := by
  obtain ⟨B, hB⟩ := hX.2
  have hB0 : 0 ≤ B := let ⟨P, hP⟩ := h𝓟_ne
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hB ⟨P, hP, rfl⟩)
  have hLip : ∀ μ₀ μ : ℝ, |μ - μ₀| ≤ 1 → ∀ P ∈ 𝓟,
      |∫ ω, (X ω - μ) ^ 2 ∂P - ∫ ω, (X ω - μ₀) ^ 2 ∂P| ≤ (2 + B + 2 * |μ₀|) * |μ - μ₀| := by
    intro μ₀ μ hμ P hP; have := h𝓟_prob P hP
    rw [integral_sub_sq_eq_quad (hX.1 P hP) μ, integral_sub_sq_eq_quad (hX.1 P hP) μ₀,
      show (μ ^ 2 - 2 * μ * ∫ ω, X ω ∂P + ∫ ω, X ω ^ 2 ∂P) -
        (μ₀ ^ 2 - 2 * μ₀ * ∫ ω, X ω ∂P + ∫ ω, X ω ^ 2 ∂P) =
        (μ - μ₀) * (μ + μ₀ - 2 * ∫ ω, X ω ∂P) by ring, abs_mul, mul_comm |μ - μ₀|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := abs_integral_le_of_sq_le (hX.1 P hP) (hB ⟨P, hP, rfl⟩)
    rw [abs_le] at h1 hμ ⊢; constructor <;> linarith [le_abs_self μ₀, neg_le_abs μ₀]
  refine ⟨continuous_of_local_lip fun μ₀ ↦ ⟨2 + B + 2 * |μ₀|, by positivity, fun μ hμ ↦ ?_⟩,
    continuous_of_local_lip fun μ₀ ↦ ⟨2 + B + 2 * |μ₀|, by positivity, fun μ hμ ↦ ?_⟩⟩
  · simp only [upperExpectation_apply]; rw [abs_sub_le_iff]
    have h1 : sSup ((fun P ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) '' 𝓟) ≤
        sSup ((fun P ↦ ∫ ω, (X ω - μ₀) ^ 2 ∂P) '' 𝓟) + (2 + B + 2 * |μ₀|) * |μ - μ₀| :=
      csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
        linarith [le_csSup (hX.bddAbove_integral_sub_sq h𝓟_prob μ₀) ⟨P, hP, rfl⟩,
          (abs_le.mp (hLip μ₀ μ hμ P hP)).2]
    have h2 : sSup ((fun P ↦ ∫ ω, (X ω - μ₀) ^ 2 ∂P) '' 𝓟) ≤
        sSup ((fun P ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) '' 𝓟) + (2 + B + 2 * |μ₀|) * |μ - μ₀| :=
      csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
        linarith [le_csSup (hX.bddAbove_integral_sub_sq h𝓟_prob μ) ⟨P, hP, rfl⟩,
          (abs_le.mp (hLip μ₀ μ hμ P hP)).1]
    exact ⟨by linarith, by linarith⟩
  · simp only [lowerExpectationMeasure_apply]; rw [abs_sub_le_iff]
    have h1 : sInf ((fun P ↦ ∫ ω, (X ω - μ₀) ^ 2 ∂P) '' 𝓟) - (2 + B + 2 * |μ₀|) * |μ - μ₀| ≤
        sInf ((fun P ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) '' 𝓟) :=
      le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
        linarith [csInf_le (bddBelow_integral_sub_sq 𝓟 X μ₀) ⟨P, hP, rfl⟩,
          (abs_le.mp (hLip μ₀ μ hμ P hP)).1]
    have h2 : sInf ((fun P ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) '' 𝓟) - (2 + B + 2 * |μ₀|) * |μ - μ₀| ≤
        sInf ((fun P ↦ ∫ ω, (X ω - μ₀) ^ 2 ∂P) '' 𝓟) :=
      le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
        linarith [csInf_le (bddBelow_integral_sub_sq 𝓟 X μ) ⟨P, hP, rfl⟩,
          (abs_le.mp (hLip μ₀ μ hμ P hP)).2]
    exact ⟨by linarith, by linarith⟩

/-- Attainment of `upperVariance 𝓟 X` on `meanUncertainty 𝓟 X`. -/
theorem exists_isLeast_image_meanUncertainty_upperVariance {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    ∃ μStar ∈ meanUncertainty 𝓟 X,
      IsLeast ((fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) ''
        meanUncertainty 𝓟 X) (upperExpectation 𝓟 (fun ω ↦ (X ω - μStar) ^ 2)) := by
  obtain ⟨μStar, hμStar, hmin⟩ := (isCompact_meanUncertainty 𝓟 X).exists_isMinOn
    (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX)
    (continuous_sub_sq_envelopes h𝓟_ne h𝓟_prob hX).1.continuousOn
  exact ⟨μStar, hμStar, ⟨μStar, hμStar, rfl⟩, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hmin hμ⟩
/-- Attainment of `lowerVariance 𝓟 X` on `meanUncertainty 𝓟 X`. -/
theorem exists_isLeast_image_meanUncertainty_lowerVariance {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    ∃ μStar ∈ meanUncertainty 𝓟 X,
      IsLeast ((fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) ''
        meanUncertainty 𝓟 X) (lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μStar) ^ 2)) := by
  obtain ⟨μStar, hμStar, hmin⟩ := (isCompact_meanUncertainty 𝓟 X).exists_isMinOn
    (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX)
    (continuous_sub_sq_envelopes h𝓟_ne h𝓟_prob hX).2.continuousOn
  exact ⟨μStar, hμStar, ⟨μStar, hμStar, rfl⟩, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hmin hμ⟩
/-- Strict convexity of `μ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)` on `ℝ`. -/
theorem strictConvexOn_upperExpectation_sub_sq {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    StrictConvexOn ℝ Set.univ (fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hpos : 0 < a * b * (μ₁ - μ₂) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hsup : upperExpectation 𝓟 (fun ω ↦ (X ω - (a • μ₁ + b • μ₂)) ^ 2) ≤
      a * upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) ^ 2) +
        b * upperExpectation 𝓟 (fun ω ↦ (X ω - μ₂) ^ 2) - a * b * (μ₁ - μ₂) ^ 2 := by
    rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; dsimp only; have := h𝓟_prob P hP
    have hP1 := ((hX.sub_const h𝓟_prob μ₁).1 P hP).integrable_sq.const_mul a
    have hP2 := ((hX.sub_const h𝓟_prob μ₂).1 P hP).integrable_sq.const_mul b
    have hsum : Integrable (fun ω ↦ a * (X ω - μ₁) ^ 2 + b * (X ω - μ₂) ^ 2) P := hP1.add hP2
    rw [show (fun ω ↦ (X ω - (a • μ₁ + b • μ₂)) ^ 2) = fun ω ↦ a * (X ω - μ₁) ^ 2 +
        b * (X ω - μ₂) ^ 2 - a * b * (μ₁ - μ₂) ^ 2 by
          ext; simp only [smul_eq_mul]; rw [hb_eq]; ring,
      integral_sub hsum (integrable_const _), integral_add hP1 hP2, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith [mul_le_mul_of_nonneg_left (le_upperExpectation_of_mem
      (hX.bddAbove_integral_sub_sq h𝓟_prob μ₁) hP) ha.le, mul_le_mul_of_nonneg_left
      (le_upperExpectation_of_mem (hX.bddAbove_integral_sub_sq h𝓟_prob μ₂) hP) hb.le]
  simpa only [smul_eq_mul] using hsup.trans_lt (by linarith)
/-- Unique minimizer in `meanUncertainty 𝓟 X` attaining `upperVariance 𝓟 X`. -/
theorem existsUnique_isMinOn_meanUncertainty_upperVariance {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    ∃! μStar, μStar ∈ meanUncertainty 𝓟 X ∧
      IsMinOn (fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2))
        (meanUncertainty 𝓟 X) μStar := by
  obtain ⟨μStar, hμStar, _, hmin⟩ :=
    exists_isLeast_image_meanUncertainty_upperVariance h𝓟_ne h𝓟_prob hX
  refine ⟨μStar, ⟨hμStar, fun μ hμ ↦ hmin ⟨μ, hμ, rfl⟩⟩, fun μ' ⟨hμ', hmin'⟩ ↦ ?_⟩
  by_contra hne
  have hmid : (1 / 2 : ℝ) • μ' + (1 / 2 : ℝ) • μStar ∈ meanUncertainty 𝓟 X :=
    (convex_meanUncertainty 𝓟 X) hμ' hμStar (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_upperExpectation_sub_sq h𝓟_ne h𝓟_prob hX).2
    trivial trivial hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : upperExpectation 𝓟 (fun ω ↦ (X ω - μ') ^ 2) ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - μStar) ^ 2) := hmin' hμStar
  have hle2 := hmin ⟨_, hmid, rfl⟩
  simp only [smul_eq_mul] at hlt hle2; linarith

private lemma exists_mem_meanUncertainty_integral_sub_sq_le {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) (μ : ℝ) :
    ∃ μ₀ ∈ meanUncertainty 𝓟 X, ∀ P ∈ 𝓟, ∫ ω, (X ω - μ₀) ^ 2 ∂P ≤ ∫ ω, (X ω - μ) ^ 2 ∂P := by
  rcases lt_or_ge μ (lowerMean 𝓟 X) with hlt | hge
  · refine ⟨lowerMean 𝓟 X, ⟨le_rfl, lowerMean_le_upperMean h𝓟_ne h𝓟_prob hX⟩, fun P hP ↦ ?_⟩
    have := h𝓟_prob P hP; have := (integral_mem_meanUncertainty h𝓟_prob hX hP).1
    rw [integral_sub_sq_eq_variance_add_sq (hX.1 P hP),
      integral_sub_sq_eq_variance_add_sq (hX.1 P hP)]; nlinarith
  · rcases lt_or_ge (upperMean 𝓟 X) μ with hgt | hle
    · refine ⟨upperMean 𝓟 X, ⟨lowerMean_le_upperMean h𝓟_ne h𝓟_prob hX, le_rfl⟩, fun P hP ↦ ?_⟩
      have := h𝓟_prob P hP; have := (integral_mem_meanUncertainty h𝓟_prob hX hP).2
      rw [integral_sub_sq_eq_variance_add_sq (hX.1 P hP),
        integral_sub_sq_eq_variance_add_sq (hX.1 P hP)]; nlinarith
    · exact ⟨μ, ⟨hge, hle⟩, fun _ _ ↦ le_rfl⟩

/-- Enlarging the optimization domain from `meanUncertainty 𝓟 X` to `ℝ` preserves
`upperVariance 𝓟 X`. -/
theorem upperVariance_eq_sInf_range {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    upperVariance 𝓟 X =
      sInf (Set.range fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) := by
  have hbdd : BddBelow (Set.range fun μ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) := by
    simpa only [← Set.image_univ] using bddBelow_upperExp_sub_sq h𝓟_ne h𝓟_prob hX Set.univ
  rw [upperVariance_apply]; refine le_antisymm ?_
    (csInf_le_csInf hbdd ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).image _)
      (Set.image_subset_range _ _))
  refine le_csInf (Set.range_nonempty _) fun _ ⟨μ, hμ⟩ ↦ hμ ▸ ?_
  obtain ⟨μ₀, hμ₀, hle⟩ := exists_mem_meanUncertainty_integral_sub_sq_le h𝓟_ne h𝓟_prob hX μ
  have hsup : upperExpectation 𝓟 (fun ω ↦ (X ω - μ₀) ^ 2) ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2) := by
    rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
    exact (hle P hP).trans (le_upperExpectation_of_mem (hX.bddAbove_integral_sub_sq h𝓟_prob μ) hP)
  exact (csInf_le (bddBelow_upperExp_sub_sq h𝓟_ne h𝓟_prob hX _) ⟨μ₀, hμ₀, rfl⟩).trans hsup
/-- Enlarging the optimization domain from `meanUncertainty 𝓟 X` to `ℝ` preserves
`lowerVariance 𝓟 X`. -/
theorem lowerVariance_eq_sInf_range {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    lowerVariance 𝓟 X =
      sInf (Set.range fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) := by
  have hbdd : BddBelow (Set.range fun μ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) :=
    by simpa only [← Set.image_univ] using bddBelow_lowerExp_sub_sq 𝓟 X Set.univ
  rw [lowerVariance_apply]; refine le_antisymm ?_
    (csInf_le_csInf hbdd ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).image _)
      (Set.image_subset_range _ _))
  refine le_csInf (Set.range_nonempty _) fun _ ⟨μ, hμ⟩ ↦ hμ ▸ ?_
  obtain ⟨μ₀, hμ₀, hle⟩ := exists_mem_meanUncertainty_integral_sub_sq_le h𝓟_ne h𝓟_prob hX μ
  have hinf : lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₀) ^ 2) ≤
      lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ) ^ 2) := by
    rw [lowerExpectationMeasure_apply (X := fun ω ↦ (X ω - μ) ^ 2)]
    exact le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸
      (lowerExpectationMeasure_le_of_mem (bddBelow_integral_sub_sq 𝓟 X μ₀) hP).trans (hle P hP)
  exact (csInf_le (bddBelow_lowerExp_sub_sq 𝓟 X _) ⟨μ₀, hμ₀, rfl⟩).trans hinf
end VarianceDefsAndConvexity

/-! ### 5. Variance Envelope Theorem and basic properties -/

section VarianceEnvelope
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sInf_neg_image_eq {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (f '' s)) : sInf ((fun x ↦ -f x) '' s) = -sSup (f '' s) := by
  obtain ⟨B, hB⟩ := hbdd
  have hlow : BddBelow ((fun y ↦ -f y) '' s) :=
    ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hB ⟨y, hy, rfl⟩)⟩
  refine le_antisymm ?_ (le_csInf (hs.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ neg_le_neg
    (le_csSup ⟨B, hB⟩ ⟨x, hx, rfl⟩))
  rw [← neg_le_neg_iff, neg_neg]
  exact csSup_le (hs.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [csInf_le hlow ⟨x, hx, rfl⟩]

private lemma sSup_neg_image_eq {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (f '' s)) : sSup ((fun x ↦ -f x) '' s) = -sInf (f '' s) := by
  obtain ⟨b, hb⟩ := hbdd
  have hup : BddAbove ((fun y ↦ -f y) '' s) :=
    ⟨-b, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hb ⟨y, hy, rfl⟩)⟩
  have h := sInf_neg_image_eq hs hup; rw [show (fun x ↦ -(-f x)) '' s = f '' s by simp] at h
  linarith

private lemma integral_binary_comb {Q₁ Q₂ : Measure Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : Ω → ℝ} (hf₁ : Integrable f Q₁) (hf₂ : Integrable f Q₂) :
    ∫ ω, f ω ∂(ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      a * ∫ ω, f ω ∂Q₁ + b * ∫ ω, f ω ∂Q₂ := by
  rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- **Variance Envelope Theorem (upper variance)**:
`upperVariance 𝓟 X = sSup ((fun P ↦ Var[X; P]) '' credalConvexHull 𝓟)`. -/
theorem upperVariance_eq_sSup_credalConvexHull {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    upperVariance 𝓟 X = sSup ((fun P : Measure Ω ↦ Var[X; P]) '' credalConvexHull 𝓟) := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull
  let S : Set (ℝ × ℝ) :=
    (fun Q : Measure Ω ↦ (∫ ω, X ω ∂Q, ∫ ω, X ω ^ 2 ∂Q)) '' credalConvexHull 𝓟
  let Y : Set ℝ := meanUncertainty 𝓟 X
  let L : (ℝ × ℝ) → ℝ → ℝ := fun p μ ↦ -(μ ^ 2 - 2 * μ * p.1 + p.2)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂,
      convexComb_mem_credalConvexHull hQ₁ hQ₂ ha hb hab, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · exact integral_binary_comb ha hb (hco_X.integrable hco_prob hQ₁)
        (hco_X.integrable hco_prob hQ₂)
    · exact integral_binary_comb ha hb (hco_X.1 Q₁ hQ₁).integrable_sq
        (hco_X.1 Q₂ hQ₂).integrable_sq
  have hL_eval : ∀ {Q : Measure Ω}, Q ∈ credalConvexHull 𝓟 → ∀ μ : ℝ,
      L (∫ ω, X ω ∂Q, ∫ ω, X ω ^ 2 ∂Q) μ = -∫ ω, (X ω - μ) ^ 2 ∂Q :=
    fun hQ μ ↦ by have := hco_prob _ hQ; rw [integral_sub_sq_eq_quad (hco_X.1 _ hQ) μ]
  have hbdd_below : ∀ μ ∈ Y, BddBelow ((fun p ↦ L p μ) '' S) := fun μ _ ↦ by
    obtain ⟨B, hB⟩ := hco_X.bddAbove_integral_sub_sq hco_prob μ
    refine ⟨-B, ?_⟩; rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩; dsimp only
    rw [hL_eval hQ μ]; exact neg_le_neg (hB ⟨Q, hQ, rfl⟩)
  have hconv : ∀ μ ∈ Y, ConvexOn ℝ S (fun p : ℝ × ℝ ↦ L p μ) := fun μ _ ↦
    ⟨hS_conv, fun p₁ _ p₂ _ a b _ _ hab ↦ by
      dsimp only [L]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]; rw [show b = 1 - a by linarith]; exact le_of_eq (by ring)⟩
  have hconc : ∀ p ∈ S, ConcaveOn ℝ Y (fun μ : ℝ ↦ L p μ) := fun p _ ↦
    ⟨convex_meanUncertainty 𝓟 X, fun μ₁ _ μ₂ _ a b ha _ hab ↦ by
      dsimp only [L]; have hb_eq : b = 1 - a := by linarith
      have hsq : 0 ≤ a * (1 - a) * (μ₁ - μ₂) ^ 2 :=
        mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
      have hid : a * -(μ₁ ^ 2 - 2 * μ₁ * p.1 + p.2) + (1 - a) * -(μ₂ ^ 2 - 2 * μ₂ * p.1 + p.2) +
          a * (1 - a) * (μ₁ - μ₂) ^ 2 =
          -((a * μ₁ + (1 - a) * μ₂) ^ 2 - 2 * (a * μ₁ + (1 - a) * μ₂) * p.1 + p.2) := by ring
      simp only [smul_eq_mul]; rw [hb_eq]; linarith⟩
  have hY_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX
  have hSion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn (hco_ne.image _)
    hY_ne (isCompact_meanUncertainty 𝓟 X) hbdd_below
    (fun μ _ ↦ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ L p μ).continuousOn) hconv
    (fun p _ ↦ (by fun_prop : Continuous fun μ : ℝ ↦ L p μ).continuousOn) hconc
  have hmaximin : GameTheory.maximinValue S Y L = -upperVariance 𝓟 X := by
    rw [GameTheory.maximinValue_def, upperVariance_apply]
    have himg : (fun μ ↦ sInf ((fun p ↦ L p μ) '' S)) '' Y =
        (fun μ ↦ -upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2)) '' Y := by
      refine Set.image_congr fun μ _ ↦ ?_
      have himg_S : (fun p ↦ L p μ) '' S =
          (fun Q : Measure Ω ↦ -∫ ω, (X ω - μ) ^ 2 ∂Q) '' credalConvexHull 𝓟 := by
        simp only [S, Set.image_image]; exact Set.image_congr fun _ hQ ↦ hL_eval hQ μ
      rw [himg_S, sInf_neg_image_eq hco_ne (hco_X.bddAbove_integral_sub_sq hco_prob μ),
        ← upperExpectation_apply, upperExpectation_credalConvexHull_eq h𝓟_ne
        (fun P hP ↦ ((hX.sub_const h𝓟_prob μ).1 P hP).integrable_sq)
        (hX.bddAbove_integral_sub_sq h𝓟_prob μ)]
    rw [himg, sSup_neg_image_eq hY_ne (bddBelow_upperExp_sub_sq h𝓟_ne h𝓟_prob hX Y)]
  have hminimax : GameTheory.minimaxValue S Y L =
      -sSup ((fun P : Measure Ω ↦ Var[X; P]) '' credalConvexHull 𝓟) := by
    rw [GameTheory.minimaxValue_def]
    have hslice : ∀ {Q : Measure Ω} (hQ : Q ∈ credalConvexHull 𝓟),
        sSup ((fun μ ↦ L (∫ ω, X ω ∂Q, ∫ ω, X ω ^ 2 ∂Q) μ) '' Y) = -Var[X; Q] := by
      intro Q hQ; have := hco_prob Q hQ
      have hle : ∀ μ : ℝ, L (∫ ω, X ω ∂Q, ∫ ω, X ω ^ 2 ∂Q) μ ≤ -Var[X; Q] := fun μ ↦ by
        rw [hL_eval hQ μ, integral_sub_sq_eq_variance_add_sq (hco_X.1 Q hQ)]
        linarith [sq_nonneg (∫ ω, X ω ∂Q - μ)]
      exact le_antisymm (csSup_le (hY_ne.image _) fun _ ⟨μ, _, h⟩ ↦ h ▸ hle μ)
        (le_csSup ⟨-Var[X; Q], fun _ ⟨μ, _, h⟩ ↦ h ▸ hle μ⟩ ⟨∫ ω, X ω ∂Q,
          integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ,
          by dsimp only; rw [hL_eval hQ, integral_sub_sq_eq_variance_add_sq (hco_X.1 Q hQ)]; simp⟩)
    have himg : (fun p ↦ sSup ((fun μ ↦ L p μ) '' Y)) '' S =
        (fun Q : Measure Ω ↦ -Var[X; Q]) '' credalConvexHull 𝓟 := by
      simp only [S, Set.image_image]; exact Set.image_congr fun _ hQ ↦ hslice hQ
    obtain ⟨B, hB⟩ := hco_X.2
    rw [himg, sInf_neg_image_eq hco_ne ⟨B, by
      rintro _ ⟨Q, hQ, rfl⟩; have := hco_prob Q hQ
      exact (variance_le_expectation_sq (hco_X.1 Q hQ).aestronglyMeasurable).trans
        (hB ⟨Q, hQ, rfl⟩)⟩]
  exact neg_inj.mp (hmaximin.symm.trans (hSion.trans hminimax))
/-- **Variance Envelope Theorem (lower variance on `𝓟`)**:
`lowerVariance 𝓟 X = sInf ((fun P ↦ Var[X; P]) '' 𝓟)`. -/
theorem lowerVariance_eq_sInf {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    lowerVariance 𝓟 X = sInf ((fun P : Measure Ω ↦ Var[X; P]) '' 𝓟) := by
  have hvar_bdd : BddBelow ((fun P : Measure Ω ↦ Var[X; P]) '' 𝓟) :=
    ⟨0, by rintro _ ⟨P, _, rfl⟩; exact variance_nonneg X P⟩
  rw [lowerVariance_apply]; refine le_antisymm ?_ ?_
  · refine le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
    have := h𝓟_prob P hP
    refine (csInf_le (bddBelow_lowerExp_sub_sq 𝓟 X (meanUncertainty 𝓟 X))
      ⟨∫ ω, X ω ∂P, integral_mem_meanUncertainty h𝓟_prob hX hP, rfl⟩).trans ?_
    have hle := lowerExpectationMeasure_le_of_mem (bddBelow_integral_sub_sq 𝓟 X (∫ ω, X ω ∂P)) hP
    rwa [integral_sub_sq_eq_variance_add_sq (hX.1 P hP), sub_self, sq, mul_zero, add_zero] at hle
  · refine le_csInf ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).image _) ?_
    rintro _ ⟨μ, _, rfl⟩; dsimp only; rw [lowerExpectationMeasure_apply]
    refine le_csInf (h𝓟_ne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only; have := h𝓟_prob P hP
    exact (csInf_le hvar_bdd ⟨P, hP, rfl⟩).trans (by
      rw [integral_sub_sq_eq_variance_add_sq (hX.1 P hP)]; linarith [sq_nonneg (∫ ω, X ω ∂P - μ)])
/-- **Variance Envelope Theorem (lower variance on `credalConvexHull 𝓟`)**:
`lowerVariance 𝓟 X = sInf ((fun P ↦ Var[X; P]) '' credalConvexHull 𝓟)`. -/
theorem lowerVariance_eq_sInf_credalConvexHull {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    lowerVariance 𝓟 X = sInf ((fun P : Measure Ω ↦ Var[X; P]) '' credalConvexHull 𝓟) := by
  have hco_eq : lowerVariance (credalConvexHull 𝓟) X = lowerVariance 𝓟 X := by
    rw [lowerVariance_apply, lowerVariance_apply, show meanUncertainty (credalConvexHull 𝓟) X =
        meanUncertainty 𝓟 X by
      rw [meanUncertainty_def, meanUncertainty_def, lowerMean_apply, upperMean_apply,
        lowerMean_apply, upperMean_apply,
        lowerExpectationMeasure_credalConvexHull_eq h𝓟_ne
          (fun _ hP ↦ hX.integrable h𝓟_prob hP) (hX.bddBelow_integral h𝓟_prob),
        upperExpectation_credalConvexHull_eq h𝓟_ne
          (fun _ hP ↦ hX.integrable h𝓟_prob hP) (hX.bddAbove_integral h𝓟_prob)]]
    congr 1; exact Set.image_congr fun μ _ ↦ lowerExpectationMeasure_credalConvexHull_eq h𝓟_ne
      (fun P hP ↦ ((hX.sub_const h𝓟_prob μ).1 P hP).integrable_sq)
      (bddBelow_integral_sub_sq 𝓟 X μ)
  rw [← hco_eq]; exact lowerVariance_eq_sInf (nonempty_credalConvexHull h𝓟_ne)
    (fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ) hX.mem_credalConvexHull
/-- Upper variance is always nonnegative. -/
theorem upperVariance_nonneg (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : 0 ≤ upperVariance 𝓟 X := by
  rw [upperVariance_apply]; refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, rfl⟩; dsimp only; rw [upperExpectation_apply]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _)
/-- Lower variance is always nonnegative. -/
theorem lowerVariance_nonneg (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : 0 ≤ lowerVariance 𝓟 X := by
  rw [lowerVariance_apply]; refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, rfl⟩; dsimp only; rw [lowerExpectationMeasure_apply]
  exact Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _)
/-- Lower variance never exceeds upper variance. -/
theorem lowerVariance_le_upperVariance {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hX : HasFiniteUpperSqMoment 𝓟 X) :
    lowerVariance 𝓟 X ≤ upperVariance 𝓟 X := by
  rw [lowerVariance_apply, upperVariance_apply]
  refine le_csInf ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).image _) fun _ ⟨μ, hμ, h⟩ ↦ h ▸ ?_
  exact (csInf_le (bddBelow_lowerExp_sub_sq 𝓟 X (meanUncertainty 𝓟 X)) ⟨μ, hμ, rfl⟩).trans
    (lowerExpectationMeasure_le_upperExpectation h𝓟_ne (bddBelow_integral_sub_sq 𝓟 X μ)
      (hX.bddAbove_integral_sub_sq h𝓟_prob μ))
/-- On a singleton probability family `{P}`, `upperVariance {P} X = Var[X; P]`. -/
theorem upperVariance_singleton (P : Measure Ω)
    {X : Ω → ℝ} (hX : MemLp X 2 P) : upperVariance {P} X = Var[X; P] := by
  have hmean : meanUncertainty {P} X = {∫ ω, X ω ∂P} := by
    rw [meanUncertainty_def, lowerMean_apply, upperMean_apply, lowerExpectationMeasure_singleton,
      upperExpectation_singleton, Set.Icc_self]
  rw [upperVariance_apply, hmean, Set.image_singleton, csInf_singleton,
    upperExpectation_singleton, variance_eq_integral hX.aemeasurable]
/-- On a singleton probability family `{P}`, `lowerVariance {P} X = Var[X; P]`. -/
theorem lowerVariance_singleton (P : Measure Ω)
    {X : Ω → ℝ} (hX : MemLp X 2 P) : lowerVariance {P} X = Var[X; P] := by
  have hmean : meanUncertainty {P} X = {∫ ω, X ω ∂P} := by
    rw [meanUncertainty_def, lowerMean_apply, upperMean_apply, lowerExpectationMeasure_singleton,
      upperExpectation_singleton, Set.Icc_self]
  rw [lowerVariance_apply, hmean, Set.image_singleton, csInf_singleton,
    lowerExpectationMeasure_singleton, variance_eq_integral hX.aemeasurable]
end VarianceEnvelope

end Papers.arxiv_2402_17462
