module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fourth-Order Moment Assumption, Product Measures, and Non-Gaussian Witnesses

Formalization of the fourth-order Gaussian moment assumption, centering/isotropy consequences,
closure under product measures and convex mixtures, and Gaussian vs. non-Gaussian discrete product
witnesses for Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn inequality*
(`arXiv:2405.01441v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_01441.MomentAssumption`: Borel probability measures on
  `EuclideanSpace ℝ (Fin n)` with finite fourth moment matching $\mathcal{N}(0, I_n)$ on first,
  second, and third coordinate moments plus $\int (x_i^2 + x_j^2) x_j^2\,d\mu = 4$ for $i \neq j$.
- `Papers.arxiv_2405_01441.momentAssumption_iff_of_two_le`: in dimension $n \ge 2$, the $L^4$
  integrability condition follows automatically from the mixed fourth-moment equation.
- `Papers.arxiv_2405_01441.MomentAssumption.isCenteredMeasure`,
  `Papers.arxiv_2405_01441.MomentAssumption.isProbIsotropicMeasure`,
  `Papers.arxiv_2405_01441.MomentAssumption.integral_norm_sq`: centering and isotropy.
- `Papers.arxiv_2405_01441.momentAssumption_map_pi`,
  `Papers.arxiv_2405_01441.momentAssumption_smul_add_smul`: closure under products of
  four-moment-matching 1D laws and convex mixtures.
- `Papers.arxiv_2405_01441.momentAssumption_stdGaussian`: positive Gaussian witness.
- `Papers.arxiv_2405_01441.threePointMeasure1D`,
  `Papers.arxiv_2405_01441.threePointProductMeasure`,
  `Papers.arxiv_2405_01441.momentAssumption_threePointProductMeasure`,
  `Papers.arxiv_2405_01441.ae_eval_mul_sq_sub_three_eq_zero_threePointProductMeasure`,
  `Papers.arxiv_2405_01441.threePointProductMeasure_ne_stdGaussian`,
  `Papers.arxiv_2405_01441.not_momentAssumption_dirac_zero`: concrete non-Gaussian discrete
  product witness, algebraic support identity, separation from `stdGaussian`, and negative witness.

## Source correspondence

- `main.tex`, Definition 2 (`lines 127--138`), Remark 1
  (`lines 139--141`), and product-measure and mixture examples (`line 143`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

private lemma integrable_norm_pow_of_memLp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {k : ℕ} (hk : k ≠ 0) (hμ : MemLp (id : E → E) k μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k) μ := by
  have hk' : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simpa [ENNReal.toReal_natCast, Real.rpow_natCast] using
    (integrable_norm_rpow_iff hμ.aestronglyMeasurable hk' (ENNReal.natCast_ne_top k)).mpr hμ

private lemma euc_norm_pow_four_le_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 4 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 4 := by
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin n, (1 : ℝ) * x i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
    _ = (∑ i : Fin n, (1 : ℝ) * x i ^ 2) ^ 2 := by rw [hsq]
    _ ≤ (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, (x i ^ 2) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ x i ^ 2)
    _ = (n : ℝ) * ∑ i : Fin n, x i ^ 4 := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A Borel probability measure $\mu$ on $\mathbb{R}^n$ satisfies the **moment assumption** if it
has finite fourth moment and matches the standard Gaussian measure on all first, second, and third
coordinate moments together with $\int (x_i^2 + x_j^2) x_j^2\,d\mu = 4$ for $i \neq j$. -/
def MomentAssumption {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧
  MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 4 μ ∧
  (∀ i : Fin n, ∫ x, x i ∂μ = 0) ∧
  (∀ i j : Fin n, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) ∧
  (∀ i j k : Fin n, ∫ x, x i * x j * x k ∂μ = 0) ∧
  (∀ i j : Fin n, i ≠ j → ∫ x, (x i ^ 2 + x j ^ 2) * x j ^ 2 ∂μ = 4)

/-- Definitional unfolding of `MomentAssumption`. -/
theorem momentAssumption_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    MomentAssumption μ ↔
      IsProbabilityMeasure μ ∧
      MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 4 μ ∧
      (∀ i : Fin n, ∫ x, x i ∂μ = 0) ∧
      (∀ i j : Fin n, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) ∧
      (∀ i j k : Fin n, ∫ x, x i * x j * x k ∂μ = 0) ∧
      (∀ i j : Fin n, i ≠ j → ∫ x, (x i ^ 2 + x j ^ 2) * x j ^ 2 ∂μ = 4) :=
  Iff.rfl

@[simp, grind =]
theorem momentAssumption_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    MomentAssumption μ ↔
      IsProbabilityMeasure μ ∧
      MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 4 μ ∧
      (∀ i : Fin n, ∫ x, x i ∂μ = 0) ∧
      (∀ i j : Fin n, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) ∧
      (∀ i j k : Fin n, ∫ x, x i * x j * x k ∂μ = 0) ∧
      (∀ i j : Fin n, i ≠ j → ∫ x, (x i ^ 2 + x j ^ 2) * x j ^ 2 ∂μ = 4) :=
  Iff.rfl

/-- In dimension $n \ge 2$, any probability measure satisfying the four coordinate moment
identities automatically belongs to $L^4$ (since a non-integrable nonnegative function has
Bochner integral $0 \neq 4$), so `MomentAssumption` is equivalent to the four moment identities
alone. -/
theorem momentAssumption_iff_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] :
    MomentAssumption μ ↔
      (∀ i : Fin n, ∫ x, x i ∂μ = 0) ∧
      (∀ i j : Fin n, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) ∧
      (∀ i j k : Fin n, ∫ x, x i * x j * x k ∂μ = 0) ∧
      (∀ i j : Fin n, i ≠ j → ∫ x, (x i ^ 2 + x j ^ 2) * x j ^ 2 ∂μ = 4) := by
  rw [momentAssumption_iff]
  refine ⟨fun h ↦ h.2.2, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨inferInstance, ?_, h1, h2, h3, h4⟩⟩
  have hcoord4 (j : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x j ^ 4) μ := by
    obtain ⟨i, hij⟩ : ∃ i : Fin n, i ≠ j := by
      by_cases hj0 : j.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hj0] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 (congrArg Fin.val h).symm⟩
    have hint :
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i ^ 2 + x j ^ 2) * x j ^ 2) μ := by
      by_contra hni
      have hzero := integral_undef hni
      rw [h4 i j hij] at hzero
      norm_num at hzero
    refine hint.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (x i * x j)]
  rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by norm_num)]
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) * ∑ j : Fin n, x j ^ 4) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hcoord4 j).const_mul (n : ℝ)
  refine hsum.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, ENNReal.toReal_ofNat, Real.rpow_ofNat,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 4)]
  exact euc_norm_pow_four_le_sum x

/-- Projection of `IsProbabilityMeasure` from `MomentAssumption`. -/
theorem MomentAssumption.isProbabilityMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    IsProbabilityMeasure μ := hμ.1

/-- Projection of `MemLp id 4` from `MomentAssumption`. -/
theorem MomentAssumption.memLp_id_four {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 4 μ := hμ.2.1

/-- Any measure satisfying the moment assumption has finite third moment. -/
theorem MomentAssumption.memLp_id_three {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 3 μ := by
  have := hμ.isProbabilityMeasure
  exact hμ.memLp_id_four.mono_exponent (by norm_num)

/-- Any measure satisfying the moment assumption has finite second moment. -/
theorem MomentAssumption.memLp_id_two {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 μ := by
  have := hμ.isProbabilityMeasure
  exact hμ.memLp_id_four.mono_exponent (by norm_num)

/-- Any measure satisfying the moment assumption has integrable identity. -/
theorem MomentAssumption.integrable_id {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) μ := by
  have := hμ.isProbabilityMeasure
  exact hμ.memLp_id_four.integrable (by norm_num)

/-- First coordinate moment under `MomentAssumption`. -/
theorem MomentAssumption.integral_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i : Fin n) :
    ∫ x, x i ∂μ = 0 := hμ.2.2.1 i

/-- Second coordinate moments under `MomentAssumption`. -/
theorem MomentAssumption.integral_mul_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i j : Fin n) :
    ∫ x, x i * x j ∂μ = if i = j then 1 else 0 := hμ.2.2.2.1 i j

/-- Third coordinate moments under `MomentAssumption`. -/
theorem MomentAssumption.integral_mul_three_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i j k : Fin n) :
    ∫ x, x i * x j * x k ∂μ = 0 := hμ.2.2.2.2.1 i j k

/-- Mixed square-times-linear third coordinate moment under `MomentAssumption`. -/
theorem MomentAssumption.integral_sq_mul_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i j : Fin n) :
    ∫ x, x i ^ 2 * x j ∂μ = 0 := by
  simpa [sq] using hμ.integral_mul_three_eval i i j

/-- Mixed fourth-moment identity $\int (x_i^2 + x_j^2) x_j^2\,d\mu = 4$ for $i \neq j$. -/
theorem MomentAssumption.integral_add_sq_mul_sq_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    {i j : Fin n} (hij : i ≠ j) :
    ∫ x, (x i ^ 2 + x j ^ 2) * x j ^ 2 ∂μ = 4 := hμ.2.2.2.2.2 i j hij

/-- Coordinate projections are integrable under `MomentAssumption`. -/
theorem MomentAssumption.integrable_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hμ.integrable_id

/-- Products of two coordinates are integrable under `MomentAssumption`. -/
theorem MomentAssumption.integrable_mul_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) μ := by
  refine (integrable_norm_pow_of_memLp two_ne_zero hμ.memLp_id_two).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  simpa [sq] using mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)

/-- Products of three coordinates are integrable under `MomentAssumption`. -/
theorem MomentAssumption.integrable_mul_three_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i j k : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j * x k) μ := by
  refine (integrable_norm_pow_of_memLp (by norm_num) hμ.memLp_id_three).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  have hk : |x k| ≤ ‖x‖ := PiLp.norm_apply_le x k
  have hij : |x i| * |x j| ≤ ‖x‖ * ‖x‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  calc |x i| * |x j| * |x k| ≤ (‖x‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul hij hk (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖x‖ ^ 3 := by ring

/-- Fourth powers of coordinates are integrable under `MomentAssumption`. -/
theorem MomentAssumption.integrable_pow_four_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i ^ 4) μ := by
  refine (integrable_norm_pow_of_memLp (by norm_num) hμ.memLp_id_four).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  calc x i ^ 4 = (x i ^ 2) ^ 2 := by ring
    _ = (|x i| ^ 2) ^ 2 := by rw [sq_abs]
    _ = |x i| ^ 4 := by ring
    _ ≤ ‖x‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hi 4

/-- Products $x_i^2 x_j^2$ are integrable under `MomentAssumption`. -/
theorem MomentAssumption.integrable_sq_mul_sq_eval {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i ^ 2 * x j ^ 2) μ := by
  refine (integrable_norm_pow_of_memLp (by norm_num) hμ.memLp_id_four).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hi : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x i) 2
  have hj : x j ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x j) 2
  calc x i ^ 2 * x j ^ 2 ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul hi hj (sq_nonneg _) (sq_nonneg _)
    _ = ‖x‖ ^ 4 := by ring

/-- Every coordinate has unit second moment $\int x_i^2\,d\mu = 1$ under `MomentAssumption`. -/
theorem MomentAssumption.integral_eval_sq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) (i : Fin n) :
    ∫ x, x i ^ 2 ∂μ = 1 := by
  simpa [sq] using hμ.integral_mul_eval i i

/-- Any measure satisfying `MomentAssumption` is centered (`IsCenteredMeasure`). -/
theorem MomentAssumption.isCenteredMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    IsCenteredMeasure μ := by
  rw [isCenteredMeasure_iff]
  refine ⟨hμ.isProbabilityMeasure, hμ.integrable_id, ?_⟩
  ext i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hμ.integrable_id
  simpa [hμ.integral_eval i] using hproj.symm

/-- Any measure satisfying `MomentAssumption` is probabilistically isotropic
(`IsProbIsotropicMeasure`). -/
theorem MomentAssumption.isProbIsotropicMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    IsProbIsotropicMeasure μ := by
  rw [isProbIsotropicMeasure_iff]
  refine ⟨hμ.isCenteredMeasure, hμ.memLp_id_two, fun v ↦ ?_⟩
  have hexp (x : EuclideanSpace ℝ (Fin n)) :
      ⟪x, v⟫ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (x i * x j) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hμ.integrable_mul_eval i j).const_mul _]
  calc ∑ i : Fin n, ∫ x, ∑ j : Fin n, (v i * v j) * (x i * x j) ∂μ
      = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * ∫ x, x i * x j ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ (hμ.integrable_mul_eval i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ = ∑ i : Fin n, v i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hμ.integral_mul_eval, sq]
    _ = ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm

/-- Under `MomentAssumption`, $\int \|x\|^2\,d\mu = n$. -/
theorem MomentAssumption.integral_norm_sq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    ∫ x, ‖x‖ ^ 2 ∂μ = n := by
  simpa [finrank_euclideanSpace_fin] using hμ.isProbIsotropicMeasure.integral_norm_sq

/-! ### Product Measures, Convex Mixtures, Gaussian, and Three-Point Witnesses -/

/-- Any product probability measure on $\mathbb{R}^n$ whose individual 1D factors have finite
fourth moment and match the first four moments $(0, 1, 0, 3)$ of $\mathcal{N}(0, 1)$ satisfies
`MomentAssumption`. -/
theorem momentAssumption_map_pi {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    (h4_int : ∀ i, Integrable (fun t : ℝ ↦ t ^ 4) (ν i))
    (hm1 : ∀ i, ∫ t, t ∂ν i = 0)
    (hm2 : ∀ i, ∫ t, t ^ 2 ∂ν i = 1)
    (hm3 : ∀ i, ∫ t, t ^ 3 ∂ν i = 0)
    (hm4 : ∀ i, ∫ t, t ^ 4 ∂ν i = 3) :
    MomentAssumption ((Measure.pi ν).map (WithLp.toLp 2)) := by
  let e : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have hm_toLp : Measurable e := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hprob : IsProbabilityMeasure ((Measure.pi ν).map e) :=
    (Measure.isProbabilityMeasure_map_iff hm_toLp.aemeasurable).mpr inferInstance
  have hpi4 (i : Fin n) : Integrable (fun y : Fin n → ℝ ↦ y i ^ 4) (Measure.pi ν) :=
    (measurePreserving_eval ν i).integrable_comp_of_integrable (h4_int i)
  have hmem4 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 4
      ((Measure.pi ν).map e) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hm_toLp.aemeasurable,
      ← integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)]
    have hsum : Integrable (fun y : Fin n → ℝ ↦ (n : ℝ) * ∑ i : Fin n, y i ^ 4) (Measure.pi ν) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hpi4 i).const_mul (n : ℝ)
    refine hsum.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, id_eq, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact euc_norm_pow_four_le_sum (e y)
  have heval (i : Fin n) (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ y : Fin n → ℝ, g (y i) ∂Measure.pi ν = ∫ t, g t ∂ν i := by
    rw [← (measurePreserving_eval ν i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
  have hmon (d : Fin n → ℕ) :
      ∫ y : Fin n → ℝ, (∏ r : Fin n, y r ^ d r) ∂Measure.pi ν =
        ∏ r : Fin n, ∫ t : ℝ, t ^ d r ∂ν r :=
    integral_fintype_prod_eq_prod (f := fun r (t : ℝ) ↦ t ^ d r)
  rw [momentAssumption_iff]
  refine ⟨hprob, hmem4, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [integral_map hm_toLp.aemeasurable (by fun_prop)]
    exact (heval i (fun t ↦ t) measurable_id).trans (hm1 i)
  · intro i j
    rw [integral_map hm_toLp.aemeasurable (by fun_prop)]
    by_cases hij : i = j
    · subst hij
      simpa [sq] using (heval i (fun t ↦ t ^ 2) (by fun_prop)).trans (hm2 i)
    · simp only [hij, ↓reduceIte]
      let d : Fin n → ℕ := fun r ↦ (if r = i then 1 else 0) + (if r = j then 1 else 0)
      have hprod (y : Fin n → ℝ) : y i * y j = ∏ r : Fin n, y r ^ d r := by
        rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)
          (fun r _ hr ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp [d, hr.1, hr.2]),
          Finset.prod_pair hij]
        simp [d, hij, Ne.symm hij]
      simp_rw [hprod]
      rw [hmon d]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [d, hij, hm1 i]
  · intro i j k
    rw [integral_map hm_toLp.aemeasurable (by fun_prop)]
    let d : Fin n → ℕ := fun r ↦
      (if r = i then 1 else 0) + (if r = j then 1 else 0) + (if r = k then 1 else 0)
    have hprod (y : Fin n → ℝ) : y i * y j * y k = ∏ r : Fin n, y r ^ d r := by
      simp only [d, pow_add]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hsingle (a : Fin n) : (∏ r : Fin n, y r ^ (if r = a then 1 else 0)) = y a := by
        rw [Finset.prod_eq_single a (fun r _ hr ↦ by simp [hr])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]
        simp
      rw [hsingle i, hsingle j, hsingle k]
    simp_rw [hprod]
    rw [hmon d]
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, d r₀ = 1 ∨ d r₀ = 3 := by
      by_cases hij : i = j
      · by_cases hik : i = k
        · subst hij; subst hik; exact ⟨i, Or.inr (by simp [d])⟩
        · refine ⟨k, Or.inl ?_⟩; simp [d, Ne.symm hik, show k ≠ j by rintro rfl; exact hik hij]
      · by_cases hik : i = k
        · refine ⟨j, Or.inl ?_⟩; simp [d, Ne.symm hij, show j ≠ k by rintro rfl; exact hij hik]
        · refine ⟨i, Or.inl ?_⟩; simp [d, hij, hik]
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rcases hr₀ with h1 | h3
    · simp [h1, hm1 r₀]
    · rw [h3, hm3 r₀]
  · intro i j hij
    have hint22 : Integrable (fun y : Fin n → ℝ ↦ y i ^ 2 * y j ^ 2) (Measure.pi ν) := by
      refine ((hpi4 i).add (hpi4 j)).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp
      nlinarith [sq_nonneg (y i ^ 2 - y j ^ 2)]
    rw [integral_map hm_toLp.aemeasurable (by fun_prop)]
    have hexp : (fun y : Fin n → ℝ ↦ ((e y) i ^ 2 + (e y) j ^ 2) * (e y) j ^ 2) =
        fun y ↦ y i ^ 2 * y j ^ 2 + y j ^ 4 := by
      ext y; simp [e]; ring
    rw [hexp, integral_add hint22 (hpi4 j)]
    have hj4 : ∫ y : Fin n → ℝ, y j ^ 4 ∂Measure.pi ν = 3 :=
      (heval j (fun t ↦ t ^ 4) (by fun_prop)).trans (hm4 j)
    let d : Fin n → ℕ := fun r ↦ (if r = i then 2 else 0) + (if r = j then 2 else 0)
    have hprod22 (y : Fin n → ℝ) : y i ^ 2 * y j ^ 2 = ∏ r : Fin n, y r ^ d r := by
      simp only [d, pow_add]
      rw [Finset.prod_mul_distrib]
      have hsingle2 (a : Fin n) : (∏ r : Fin n, y r ^ (if r = a then 2 else 0)) = y a ^ 2 := by
        rw [Finset.prod_eq_single a (fun r _ hr ↦ by simp [hr])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]
        simp
      rw [hsingle2 i, hsingle2 j]
    have hij22 : ∫ y : Fin n → ℝ, y i ^ 2 * y j ^ 2 ∂Measure.pi ν = 1 := by
      simp_rw [hprod22]
      rw [hmon d]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp [d, hij, hm2 r]
      · by_cases hrj : r = j
        · subst hrj; simp [d, hri, hm2 r]
        · simp [d, hri, hrj]
    linarith

/-- Convex combinations (mixtures) of probability measures preserve `MomentAssumption`. -/
theorem momentAssumption_smul_add_smul {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) (hν : MomentAssumption ν)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    MomentAssumption (ENNReal.ofReal p • μ + ENNReal.ofReal q • ν) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let μ' := ENNReal.ofReal p • μ + ENNReal.ofReal q • ν
  have hprob : IsProbabilityMeasure μ' := by
    refine ⟨?_⟩
    simp only [μ', add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]
  have hmem4 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 4 μ' :=
    (hμ.memLp_id_four.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hν.memLp_id_four.smul_measure ENNReal.ofReal_ne_top)
  have hint_combo {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfμ : Integrable f μ)
      (hfν : Integrable f ν) :
      ∫ x, f x ∂μ' = p * ∫ x, f x ∂μ + q * ∫ x, f x ∂ν := by
    rw [integral_add_measure (hfμ.smul_measure ENNReal.ofReal_ne_top)
      (hfν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
  rw [momentAssumption_iff]
  refine ⟨hprob, hmem4, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hint_combo (hμ.integrable_eval i) (hν.integrable_eval i),
      hμ.integral_eval i, hν.integral_eval i]
    ring
  · intro i j
    rw [hint_combo (hμ.integrable_mul_eval i j) (hν.integrable_mul_eval i j),
      hμ.integral_mul_eval i j, hν.integral_mul_eval i j]
    split_ifs <;> linarith
  · intro i j k
    rw [hint_combo (hμ.integrable_mul_three_eval i j k) (hν.integrable_mul_three_eval i j k),
      hμ.integral_mul_three_eval i j k, hν.integral_mul_three_eval i j k]
    ring
  · intro i j hij
    have hfμ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i ^ 2 + x j ^ 2) * x j ^ 2) μ :=
      ((hμ.integrable_sq_mul_sq_eval i j).add (hμ.integrable_pow_four_eval j)).congr
        (ae_of_all _ fun x ↦ by dsimp; ring)
    have hfν : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i ^ 2 + x j ^ 2) * x j ^ 2) ν :=
      ((hν.integrable_sq_mul_sq_eval i j).add (hν.integrable_pow_four_eval j)).congr
        (ae_of_all _ fun x ↦ by dsimp; ring)
    rw [hint_combo hfμ hfν, hμ.integral_add_sq_mul_sq_eval hij,
      hν.integral_add_sq_mul_sq_eval hij]
    linarith

/-- Positive witness: the standard Gaussian measure $\gamma = \mathcal{N}(0, I_n)$ on
`EuclideanSpace ℝ (Fin n)` satisfies `MomentAssumption`. -/
theorem momentAssumption_stdGaussian (n : ℕ) :
    MomentAssumption (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [← map_pi_eq_stdGaussian]
  refine momentAssumption_map_pi (fun _ : Fin n ↦ gaussianReal 0 1)
    (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · have hmem4 := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
    refine (integrable_norm_pow_of_memLp (by norm_num) hmem4).congr (ae_of_all _ fun t ↦ ?_)
    have h4 : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = t ^ 4 := by ring
    simp [Real.norm_eq_abs, h4]
  · exact integral_id_gaussianReal
  · simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · have h3 := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    simpa [centralMoment, integral_id_gaussianReal] using h3
  · simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

/-- The symmetric three-point probability measure
$\frac{2}{3}\delta_0 + \frac{1}{6}\delta_{\sqrt{3}} + \frac{1}{6}\delta_{-\sqrt{3}}$ on
$\mathbb{R}$, matching the first four moments $(0, 1, 0, 3)$ of $\mathcal{N}(0, 1)$. -/
def threePointMeasure1D : Measure ℝ :=
  ENNReal.ofReal (2 / 3) • Measure.dirac 0 +
  ENNReal.ofReal (1 / 6) • Measure.dirac (Real.sqrt 3) +
  ENNReal.ofReal (1 / 6) • Measure.dirac (-Real.sqrt 3)

/-- Definitional unfolding of `threePointMeasure1D`. -/
theorem threePointMeasure1D_def :
    threePointMeasure1D =
      ENNReal.ofReal (2 / 3) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 6) • Measure.dirac (Real.sqrt 3) +
      ENNReal.ofReal (1 / 6) • Measure.dirac (-Real.sqrt 3) := by rfl

/-- `threePointMeasure1D` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_threePointMeasure1D :
    IsProbabilityMeasure threePointMeasure1D := by
  refine ⟨?_⟩
  rw [threePointMeasure1D_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

private lemma integrable_threePointMeasure1D (f : ℝ → ℝ) :
    Integrable f threePointMeasure1D := by
  rw [threePointMeasure1D_def]
  exact (((integrable_dirac (a := (0 : ℝ)) (f := f) eNorm_lt_top).smul_measure
      ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (a := Real.sqrt 3) (f := f) eNorm_lt_top).smul_measure
      ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (a := -Real.sqrt 3) (f := f) eNorm_lt_top).smul_measure
      ENNReal.ofReal_ne_top)

/-- Explicit evaluation of integrals against `threePointMeasure1D`. -/
theorem integral_threePointMeasure1D (f : ℝ → ℝ) :
    ∫ t, f t ∂threePointMeasure1D =
      (2 / 3) * f 0 + (1 / 6) * f (Real.sqrt 3) + (1 / 6) * f (-Real.sqrt 3) := by
  have hd0 : Integrable f (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  have hd1 : Integrable f (Measure.dirac (Real.sqrt 3)) := integrable_dirac eNorm_lt_top
  have hd2 : Integrable f (Measure.dirac (-Real.sqrt 3)) := integrable_dirac eNorm_lt_top
  rw [threePointMeasure1D_def,
    integral_add_measure
      ((hd0.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hd1.smul_measure ENNReal.ofReal_ne_top))
      (hd2.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hd0.smul_measure ENNReal.ofReal_ne_top)
      (hd1.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 / 3),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 6)]

/-- Support identity for `threePointMeasure1D`: $t (t^2 - 3) = 0$ almost everywhere. -/
theorem ae_mul_sq_sub_three_eq_zero_threePointMeasure1D :
    ∀ᵐ t ∂threePointMeasure1D, t * (t ^ 2 - 3) = 0 := by
  rw [ae_iff, threePointMeasure1D_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [hsq]

/-- The $n$-fold product of `threePointMeasure1D` on `EuclideanSpace ℝ (Fin n)`. -/
def threePointProductMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ threePointMeasure1D).map (WithLp.toLp 2)

/-- Definitional unfolding of `threePointProductMeasure`. -/
theorem threePointProductMeasure_def (n : ℕ) :
    threePointProductMeasure n =
      (Measure.pi fun _ : Fin n ↦ threePointMeasure1D).map (WithLp.toLp 2) := by rfl

/-- `threePointProductMeasure n` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance isProbabilityMeasure_threePointProductMeasure (n : ℕ) :
    IsProbabilityMeasure (threePointProductMeasure n) := by
  rw [threePointProductMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.aemeasurable).mpr inferInstance

/-- Non-Gaussian witness: `threePointProductMeasure n` satisfies `MomentAssumption` in every
dimension $n$. -/
theorem momentAssumption_threePointProductMeasure (n : ℕ) :
    MomentAssumption (threePointProductMeasure n) := by
  rw [threePointProductMeasure_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine momentAssumption_map_pi (fun _ : Fin n ↦ threePointMeasure1D)
    (fun _ ↦ integrable_threePointMeasure1D _)
    (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · rw [integral_threePointMeasure1D]; ring
  · rw [integral_threePointMeasure1D]; nlinarith [hsq]
  · rw [integral_threePointMeasure1D]; ring
  · rw [integral_threePointMeasure1D]
    calc (2 / 3) * (0 : ℝ) ^ 4 + (1 / 6) * Real.sqrt 3 ^ 4 + (1 / 6) * (-Real.sqrt 3) ^ 4
        = (1 / 3) * (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 := by rw [hsq]; norm_num

/-- Support characterization of `threePointProductMeasure n`: almost everywhere, every coordinate
belongs to $\{0, \sqrt{3}, -\sqrt{3}\}$, expressed algebraically as $x_i (x_i^2 - 3) = 0$. -/
theorem ae_eval_mul_sq_sub_three_eq_zero_threePointProductMeasure (n : ℕ) :
    ∀ᵐ x ∂threePointProductMeasure n, ∀ i : Fin n, x i * (x i ^ 2 - 3) = 0 := by
  have hclosed :
      IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i * (x i ^ 2 - 3) = 0} := by
    have : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i * (x i ^ 2 - 3) = 0} =
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i * (x i ^ 2 - 3) = 0} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
  rw [threePointProductMeasure_def,
    ae_map_iff (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.aemeasurable
      hclosed.measurableSet, ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n ↦ threePointMeasure1D) i).quasiMeasurePreserving.ae
    ae_mul_sq_sub_three_eq_zero_threePointMeasure1D

/-- For $n \ge 1$, `threePointProductMeasure n` is strictly distinct from the standard Gaussian
measure (separated by the sixth coordinate moment $9 \neq 15$). -/
theorem threePointProductMeasure_ne_stdGaussian {n : ℕ} (hn : 1 ≤ n) :
    threePointProductMeasure n ≠ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  intro heq
  let i₀ : Fin n := ⟨0, hn⟩
  let e : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have hm_toLp : Measurable e := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have heval6 (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      ∫ y : Fin n → ℝ, y i₀ ^ 6 ∂Measure.pi (fun _ : Fin n ↦ ν) = ∫ t, t ^ 6 ∂ν := by
    calc ∫ y : Fin n → ℝ, y i₀ ^ 6 ∂Measure.pi (fun _ : Fin n ↦ ν)
        = ∫ t, t ^ 6 ∂Measure.map (Function.eval i₀) (Measure.pi (fun _ : Fin n ↦ ν)) := by
          rw [integral_map (measurable_pi_apply i₀).aemeasurable
            (by fun_prop : Measurable fun t : ℝ ↦ t ^ 6).aestronglyMeasurable]
      _ = ∫ t, t ^ 6 ∂ν := by rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i₀).map_eq]
  have h3p : ∫ x, x i₀ ^ 6 ∂threePointProductMeasure n = 9 := by
    rw [threePointProductMeasure_def, integral_map hm_toLp.aemeasurable (by fun_prop)]
    dsimp [e]
    rw [heval6 threePointMeasure1D, integral_threePointMeasure1D]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (2 / 3) * (0 : ℝ) ^ 6 + (1 / 6) * Real.sqrt 3 ^ 6 + (1 / 6) * (-Real.sqrt 3) ^ 6
        = (1 / 3) * (Real.sqrt 3 ^ 2) ^ 3 := by ring
      _ = 9 := by rw [hsq]; norm_num
  have hgauss : ∫ x, x i₀ ^ 6 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 15 := by
    rw [← map_pi_eq_stdGaussian,
      integral_map hm_toLp.aemeasurable (by fun_prop)]
    dsimp [e]
    rw [heval6 (gaussianReal 0 1)]
    have h6 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3
    have hdf : Nat.doubleFactorial (2 * 3 - 1) = 15 := by decide
    simpa [hdf] using h6
  rw [heq, hgauss] at h3p
  norm_num at h3p

/-- Negative witness: for $n \ge 1$, the Dirac mass at the origin fails `MomentAssumption`
(its second coordinate moments vanish rather than equal $1$). -/
theorem not_momentAssumption_dirac_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ MomentAssumption (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) := by
  intro h0
  let i₀ : Fin n := ⟨0, hn⟩
  have hsq := h0.integral_eval_sq i₀
  simp at hsq

end Papers.arxiv_2405_01441
