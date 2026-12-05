module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02951.Defs

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration

/-!
# Bias Bounds for Bartlett and Welch Spectrum Estimators

Proves the autocovariance decay bound `‖R[d]‖₂ ≤ M₂(y) γ₂(|d|, y)`, summability of the spectral
norms of autocovariances under discrete-time $L$-mixing, the Bartlett bias bound (`K = M`, `1 ≤ k`,
`2 ≤ q`), and the repaired Welch bias bound (`1 - welchLagWeight v |d|`) corresponding to
`\label{prop:bias}` of `arXiv:2410.02951v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_02951.welchLagWeight`: normalized real window lag autocorrelation
  `(∑ i ≥ m, v_{i - m} v_i) / ‖v‖₂²`.
- `Papers.arxiv_2410_02951.spectralNorm_autocovariance_le`:
  `spectralNorm (R d) ≤ discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 d.natAbs`.
- `Papers.arxiv_2410_02951.summable_spectralNorm_autocovariance`:
  `Summable (fun d : ℤ ↦ spectralNorm (R d))` derived automatically from `IsDiscLMixing`.
- `Papers.arxiv_2410_02951.prop_bias_bartlett`: Bartlett bias bound for `1 ≤ M`, `1 ≤ k`,
  `2 ≤ q`.
- `Papers.arxiv_2410_02951.prop_bias_welch_sharp`,
  `Papers.arxiv_2410_02951.prop_bias_welch`, `Papers.arxiv_2410_02951.prop_bias`:
  repaired Welch bias bounds and combined bias theorem.

## Source correspondence

Corresponds to Proposition 2 and Section 5.2 of
`main.tex` (`arXiv:2410.02951v2`).

## Formalization notes

Literal `\label{prop:bias}` omits the conditions `k ≥ 1` and `q ≥ 2` (or `M_2(y)` in place of
`M_q(y)`) and writes `∑_{i=|d|}^{M-1} v_{i-|d|} v_i / ‖v‖₂²` instead of
`1 - ∑_{i=|d|}^{M-1} v_{i-|d|} v_i / ‖v‖₂²` for the Welch in-window lag weight. Those literal
statements are refuted in `ErrataEstimatorCounterexamples.lean`; this module proves the sharp and
repaired bounds.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_02951

/-! ### Section 1: Lag weights and sum-of-squares positivity -/

section LagWeights

/-- Normalized lag-`m` autocorrelation weight of a real window `v : Fin M → ℝ`:
`welchLagWeight v m = (∑ i ≥ m, v_{i - m} v_i) / ‖v‖₂²`. -/
noncomputable def welchLagWeight {M : ℕ} (v : Fin M → ℝ) (m : ℕ) : ℝ :=
  (∑ i : Fin M, if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ * v i else 0) /
    ‖WithLp.toLp 2 v‖ ^ 2

/-- Definitional unfolding of `welchLagWeight`. -/
lemma welchLagWeight_def {M : ℕ} (v : Fin M → ℝ) (m : ℕ) :
    welchLagWeight v m =
      (∑ i : Fin M, if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ * v i else 0) /
        ‖WithLp.toLp 2 v‖ ^ 2 := by rfl

private lemma norm_toLp_sq_pos {M : ℕ} {v : Fin M → ℝ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hne : WithLp.toLp 2 v ≠ 0 := by
    intro h0
    apply hv
    ext i
    simpa using congrFun (congrArg WithLp.ofLp h0) i
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-- Exact sum-of-squares identity showing `2 * (‖v‖₂² - ∑_{i ≥ m} v_{i-m} v_i) ≥ 0`. -/
lemma two_mul_norm_sq_sub_lagSum_eq {M : ℕ} (v : Fin M → ℝ) (m : ℕ) :
    let u : ℕ → ℝ := fun i ↦ if h : i < M then v ⟨i, h⟩ else 0
    2 * (‖WithLp.toLp 2 v‖ ^ 2 -
        ∑ i : Fin M, if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ * v i else 0) =
      ∑ i ∈ Finset.range (M + m), (u i - (if m ≤ i then u (i - m) else 0)) ^ 2 := by
  intro u
  have hu_sq_M : ∑ i ∈ Finset.range M, u i ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ u i ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [u]
    simp [i.isLt]
  have hsum1 : ∑ i ∈ Finset.range (M + m), u i ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [Finset.sum_range_add]
    have htail : ∑ i ∈ Finset.range m, u (M + i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by dsimp [u]; simp
    rw [htail, add_zero, hu_sq_M]
  have hsum2 : ∑ i ∈ Finset.range (M + m), (if m ≤ i then u (i - m) else 0) ^ 2 =
      ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [add_comm M m, Finset.sum_range_add]
    have hhead : ∑ i ∈ Finset.range m, (if m ≤ i then u (i - m) else 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        simp [not_le.mpr hi]
    have htail : ∑ i ∈ Finset.range M,
        (if m ≤ m + i then u (m + i - m) else 0) ^ 2 = ∑ i ∈ Finset.range M, u i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hhead, zero_add, htail, hu_sq_M]
  have hsum3 : ∑ i ∈ Finset.range (M + m), u i * (if m ≤ i then u (i - m) else 0) =
      ∑ i : Fin M, if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ * v i else 0 := by
    rw [Finset.sum_range_add]
    have htail : ∑ i ∈ Finset.range m, u (M + i) *
        (if m ≤ M + i then u (M + i - m) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by dsimp [u]; simp
    rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [u]
    simp only [i.isLt, ite_true]
    by_cases hm : m ≤ i.1
    · have him : i.1 - m < M := by omega
      simp [hm, him, mul_comm]
    · simp [hm]
  have hexp : ∑ i ∈ Finset.range (M + m), (u i - (if m ≤ i then u (i - m) else 0)) ^ 2 =
      ∑ i ∈ Finset.range (M + m), u i ^ 2 +
        ∑ i ∈ Finset.range (M + m), (if m ≤ i then u (i - m) else 0) ^ 2 -
        2 * ∑ i ∈ Finset.range (M + m), u i * (if m ≤ i then u (i - m) else 0) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hexp, hsum1, hsum2, hsum3]
  ring

/-- Nonnegativity of `1 - welchLagWeight v m` for every window `v : Fin M → ℝ` and lag `m`. -/
lemma one_sub_welchLagWeight_nonneg {M : ℕ} (v : Fin M → ℝ) (m : ℕ) :
    0 ≤ 1 - welchLagWeight v m := by
  by_cases hv : v = 0
  · subst hv
    simp [welchLagWeight_def]
  · have hnorm_pos := norm_toLp_sq_pos hv
    have h2 : 0 ≤ 2 * (‖WithLp.toLp 2 v‖ ^ 2 -
        ∑ i : Fin M, if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ * v i else 0) := by
      rw [two_mul_norm_sq_sub_lagSum_eq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnum : 0 ≤ ‖WithLp.toLp 2 v‖ ^ 2 -
        ∑ i : Fin M, if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ * v i else 0 := by linarith
    rw [welchLagWeight_def, one_sub_div hnorm_pos.ne']
    exact div_nonneg hnum hnorm_pos.le

/-- Exact Bartlett lag bias factor `1 - welchLagWeight (fun _ ↦ 1) m = m / M` for `m ≤ M`. -/
lemma one_sub_welchLagWeight_const_one {M m : ℕ} (hM : 1 ≤ M) (hm : m ≤ M) :
    1 - welchLagWeight (fun _ : Fin M ↦ (1 : ℝ)) m = (m : ℝ) / M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hnorm2 : ‖WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))‖ ^ 2 = M := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hsum : (∑ i : Fin M, if h : m ≤ i.1 then (1 : ℝ) * 1 else 0) = (M : ℝ) - m := by
    have h1 : (∑ i : Fin M, if h : m ≤ i.1 then (1 : ℝ) * 1 else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i.1), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hcard : (Finset.univ.filter (fun i : Fin M ↦ m ≤ i.1)).card = M - m := by
      have heq : Finset.univ.filter (fun i : Fin M ↦ m ≤ i.1) =
          (Finset.Ico m M).attach.image fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hi; exact ⟨i.1, ⟨hi, i.isLt⟩, rfl⟩
        · rintro ⟨a, ⟨ha, _⟩, rfl⟩; exact ha
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
        ext; exact congrArg Fin.val h), Finset.card_attach, Nat.card_Ico]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub hm]
  rw [welchLagWeight_def, hnorm2, hsum]
  field_simp [hMpos.ne']; ring

/-- For `1 ≤ M`, `bartlettFourierWeight M s = welchFourierWeight (fun _ ↦ 1) s`. -/
lemma bartlettFourierWeight_eq_welchFourierWeight {M : ℕ} (_hM : 1 ≤ M) (s : ℝ) :
    bartlettFourierWeight M s = welchFourierWeight (fun _ : Fin M ↦ (1 : ℝ)) s := by
  ext k
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))‖ = Real.sqrt M := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [bartlettFourierWeight_def, welchFourierWeight_def, hnorm, one_div, Complex.ofReal_inv]

end LagWeights

/-! ### Section 2: Spectral norm bounds on autocovariances and matrix series -/

section AutocovarianceAndMatrixNorms

private lemma memLp_two_of_isDiscLMixing {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → E} (hy : IsDiscLMixing μ ℱ ℱplus y) (r : ℕ) :
    MemLp (y r) (ENNReal.ofReal 2) μ := by
  rw [memLp_iff]
  refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hy.mBounded 2 one_le_two)
  rw [discMomentBoundENN_def]
  exact le_iSup (fun s : ℕ ↦ eLpNorm (y s) (ENNReal.ofReal 2) μ) r

private lemma integrable_mul_of_isDiscLMixing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (i j : ℕ) (a b : Fin n) :
    Integrable (fun ω ↦ y i ω a * y j ω b) μ := by
  have hy_int2 : ∀ r : ℕ, MemLp (y r) 2 μ := fun r ↦ by
    simpa using memLp_two_of_isDiscLMixing hy r
  have hci : MemLp (fun ω ↦ y i ω a) 2 μ := by
    have hsm : StronglyMeasurable (fun ω ↦ y i ω a) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).comp_stronglyMeasurable
        ((hy.adapted i).mono (hy.pastFuture.le_past i))
    exact (hy_int2 i).norm.mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa using PiLp.norm_apply_le (y i ω) a)
  have hcj : MemLp (fun ω ↦ y j ω b) 2 μ := by
    have hsm : StronglyMeasurable (fun ω ↦ y j ω b) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) b).comp_stronglyMeasurable
        ((hy.adapted j).mono (hy.pastFuture.le_past j))
    exact (hy_int2 j).norm.mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa using PiLp.norm_apply_le (y j ω) b)
  exact hci.integrable_mul hcj

private noncomputable def euclInnerCLM {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ a : Fin n, u a * x a
      map_add' := fun x y ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring }
    ‖u‖ fun x ↦ by
      have hsq : |∑ a : Fin n, u a * x a| ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 := by
        calc |∑ a : Fin n, u a * x a| ^ 2
            ≤ (∑ a : Fin n, |u a * x a|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
          _ = (∑ a : Fin n, |u a| * |x a|) ^ 2 := by simp_rw [abs_mul]
          _ ≤ (∑ a : Fin n, |u a| ^ 2) * ∑ a : Fin n, |x a| ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ |u a|) (fun a ↦ |x a|)
          _ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
              simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
          _ = (‖u‖ * ‖x‖) ^ 2 := by ring
      rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _),
        ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg x))]
      exact Real.sqrt_le_sqrt hsq

private lemma norm_euclInnerCLM_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ‖euclInnerCLM u‖ ≤ ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

private lemma euclInnerCLM_apply {n : ℕ} (u x : EuclideanSpace ℝ (Fin n)) :
    euclInnerCLM u x = ∑ a : Fin n, u a * x a := by rfl

private lemma euclInnerCLM_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    euclInnerCLM u u = ‖u‖ ^ 2 := by
  rw [euclInnerCLM_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma euclInnerCLM_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    euclInnerCLM u ((Matrix.toEuclideanLin (𝕜 := ℝ) A) v) =
      ∑ a : Fin n, ∑ b : Fin n, u a * A a b * v b := by
  rw [euclInnerCLM_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma spectralNorm_transpose_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm A.transpose ≤ spectralNorm A := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (spectralNorm_nonneg A) fun v ↦ ?_
  let u := (Matrix.toEuclideanLin (𝕜 := ℝ) A.transpose) v
  have hsym : euclInnerCLM u ((Matrix.toEuclideanLin (𝕜 := ℝ) A.transpose) v) =
      euclInnerCLM v ((Matrix.toEuclideanLin (𝕜 := ℝ) A) u) := by
    rw [euclInnerCLM_matrix, euclInnerCLM_matrix, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Matrix.transpose_apply]; ring
  have hAu : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) u‖ ≤ spectralNorm A * ‖u‖ := by
    have h := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap.le_opNorm u
    rwa [LinearMap.coe_toContinuousLinearMap', ← spectralNorm_def] at h
  have hvu : euclInnerCLM v ((Matrix.toEuclideanLin (𝕜 := ℝ) A) u) ≤
      ‖v‖ * ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) u‖ := by
    calc euclInnerCLM v ((Matrix.toEuclideanLin (𝕜 := ℝ) A) u)
        ≤ ‖euclInnerCLM v ((Matrix.toEuclideanLin (𝕜 := ℝ) A) u)‖ := le_abs_self _
      _ ≤ ‖euclInnerCLM v‖ * ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) u‖ :=
          (euclInnerCLM v).le_opNorm _
      _ ≤ ‖v‖ * ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) u‖ :=
          mul_le_mul_of_nonneg_right (norm_euclInnerCLM_le v) (norm_nonneg _)
  have hsq : ‖u‖ ^ 2 ≤ spectralNorm A * ‖v‖ * ‖u‖ := by
    calc ‖u‖ ^ 2 = euclInnerCLM u u := (euclInnerCLM_self u).symm
      _ = euclInnerCLM v ((Matrix.toEuclideanLin (𝕜 := ℝ) A) u) := hsym
      _ ≤ ‖v‖ * ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) u‖ := hvu
      _ ≤ ‖v‖ * (spectralNorm A * ‖u‖) := mul_le_mul_of_nonneg_left hAu (norm_nonneg v)
      _ = spectralNorm A * ‖v‖ * ‖u‖ := by ring
  by_cases hu : ‖u‖ = 0
  · change ‖u‖ ≤ spectralNorm A * ‖v‖
    rw [hu]
    exact mul_nonneg (spectralNorm_nonneg A) (norm_nonneg v)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    change ‖u‖ ≤ spectralNorm A * ‖v‖
    nlinarith

private lemma l2_inner_norm_mul_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {e g : Ω → E}
    (he : MemLp e (ENNReal.ofReal 2) μ) (hg : MemLp g (ENNReal.ofReal 2) μ) :
    ∫ ω, ‖e ω‖ * ‖g ω‖ ∂μ ≤ lpNorm μ 2 e * lpNorm μ 2 g := by
  have h_holder : ENNReal.HolderTriple (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 := by
    have hr : Real.HolderTriple 2 2 1 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa using hr.ennrealOfReal
  have he_n : MemLp (fun ω ↦ ‖e ω‖) (ENNReal.ofReal 2) μ := he.norm
  have hg_n : MemLp (fun ω ↦ ‖g ω‖) (ENNReal.ofReal 2) μ := hg.norm
  have hint : Integrable (fun ω ↦ ‖e ω‖ * ‖g ω‖) μ := he_n.integrable_mul hg_n
  have hel : eLpNorm (fun ω ↦ ‖e ω‖ * ‖g ω‖) 1 μ ≤
      eLpNorm e (ENNReal.ofReal 2) μ * eLpNorm g (ENNReal.ofReal 2) μ := by
    have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ ↦ a * b) 1 continuous_mul
      he_n.aestronglyMeasurable hg_n.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simp) (hpqr := h_holder)
    calc eLpNorm (fun ω ↦ ‖e ω‖ * ‖g ω‖) 1 μ
        ≤ eLpNorm (fun ω ↦ ‖e ω‖) (ENNReal.ofReal 2) μ *
            eLpNorm (fun ω ↦ ‖g ω‖) (ENNReal.ofReal 2) μ := by
          rw [ENNReal.coe_one, one_mul] at h1
          exact h1
      _ = eLpNorm e (ENNReal.ofReal 2) μ * eLpNorm g (ENNReal.ofReal 2) μ := by
          rw [eLpNorm_norm e he.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable]
  have hl1 : ENNReal.ofReal (∫ ω, ‖e ω‖ * ‖g ω‖ ∂μ) ≤
      eLpNorm (fun ω ↦ ‖e ω‖ * ‖g ω‖) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    have hnn : 0 ≤ ∫ ω, ‖e ω‖ * ‖g ω‖ ∂μ :=
      integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ENNReal.ofReal (∫ ω, ‖e ω‖ * ‖g ω‖ ∂μ)
        = ENNReal.ofReal ‖∫ ω, ‖e ω‖ * ‖g ω‖ ∂μ‖ := by rw [Real.norm_of_nonneg hnn]
      _ ≤ ENNReal.ofReal (∫ ω, ‖‖e ω‖ * ‖g ω‖‖ ∂μ) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ ω, ‖‖e ω‖ * ‖g ω‖‖ₑ ∂μ := ofReal_integral_norm_eq_lintegral_eNorm hint
  have hfin1 : eLpNorm e (ENNReal.ofReal 2) μ ≠ ⊤ := he.eLpNorm_lt_top.ne
  have hfin2 : eLpNorm g (ENNReal.ofReal 2) μ ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) (hl1.trans hel)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ENNReal.toReal_mul, ← lpNorm_def, ← lpNorm_def] at hto

private lemma spectralNorm_autocovariance_nat {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (m : ℕ) :
    spectralNorm (R (m : ℤ)) ≤ discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 m := by
  borelize (EuclideanSpace ℝ (Fin n))
  rw [spectralNorm_def]
  have hC_nn : 0 ≤ discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 m :=
    mul_nonneg (discMomentBound_nonneg _ _ _) (discMixingCoeff_nonneg _ _ _ _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := (Matrix.toEuclideanLin (𝕜 := ℝ) (R (m : ℤ))) v
  have hym_mem : MemLp (y m) (ENNReal.ofReal 2) μ := memLp_two_of_isDiscLMixing hy m
  have hy0_mem : MemLp (y 0) (ENNReal.ofReal 2) μ := memLp_two_of_isDiscLMixing hy 0
  have h21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_one]; norm_num
  let c : Ω → EuclideanSpace ℝ (Fin n) := μ[y m | ℱplus 0]
  let e : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ y m ω - c ω
  have hc_mem : MemLp c (ENNReal.ofReal 2) μ := MemLp.condExp h21 hym_mem
  have he_mem : MemLp e (ENNReal.ofReal 2) μ := hym_mem.sub hc_mem
  have hc_int : Integrable c μ := integrable_condExp
  have hym_int : Integrable (y m) μ := memLp_one_iff_integrable.mp (hym_mem.mono_exponent h21)
  have hy0_int : Integrable (y 0) μ := memLp_one_iff_integrable.mp (hy0_mem.mono_exponent h21)
  have huc_int : Integrable (fun ω ↦ euclInnerCLM u (c ω)) μ :=
    (euclInnerCLM u).integrable_comp hc_int
  have hvy_int : Integrable (fun ω ↦ euclInnerCLM v (y 0 ω)) μ :=
    (euclInnerCLM v).integrable_comp hy0_int
  have hprod_mem : ∀ f : Ω → EuclideanSpace ℝ (Fin n), MemLp f (ENNReal.ofReal 2) μ →
      Integrable (fun ω ↦ euclInnerCLM u (f ω) * euclInnerCLM v (y 0 ω)) μ := fun f hf ↦ by
    have hf1 : MemLp (fun ω ↦ euclInnerCLM u (f ω)) (ENNReal.ofReal 2) μ :=
      (euclInnerCLM u).comp_memLp' hf
    have hg1 : MemLp (fun ω ↦ euclInnerCLM v (y 0 ω)) (ENNReal.ofReal 2) μ :=
      (euclInnerCLM v).comp_memLp' hy0_mem
    have hf2 : MemLp (fun ω ↦ euclInnerCLM u (f ω)) 2 μ := by simpa using hf1
    have hg2 : MemLp (fun ω ↦ euclInnerCLM v (y 0 ω)) 2 μ := by simpa using hg1
    exact hf2.integrable_mul hg2
  have hez_int := hprod_mem e he_mem
  have hcz_int := hprod_mem c hc_mem
  have hy_prod := integrable_mul_of_isDiscLMixing hy
  have hbillin_eq : ‖u‖ ^ 2 =
      ∫ ω, euclInnerCLM u (y m ω) * euclInnerCLM v (y 0 ω) ∂μ := by
    rw [← euclInnerCLM_self u]
    change euclInnerCLM u ((Matrix.toEuclideanLin (𝕜 := ℝ) (R (m : ℤ))) v) = _
    rw [euclInnerCLM_matrix]
    have hR_eq : ∀ a b : Fin n, R (m : ℤ) a b = ∫ ω, y m ω a * y 0 ω b ∂μ := fun a b ↦ by
      have h := (isSecondOrderStationary_iff.mp hstat m 0 a b).symm
      simpa using h
    simp_rw [hR_eq]
    have hpt : (fun ω ↦ euclInnerCLM u (y m ω) * euclInnerCLM v (y 0 ω)) =
        fun ω ↦ ∑ a : Fin n, ∑ b : Fin n, u a * (y m ω a * y 0 ω b) * v b := by
      ext ω
      rw [euclInnerCLM_apply, euclInnerCLM_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hpt, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      ((hy_prod m 0 a b).const_mul (u a)).mul_const (v b)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ ((hy_prod m 0 a b).const_mul (u a)).mul_const (v b)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
  have hcz_zero : ∫ ω, euclInnerCLM u (c ω) * euclInnerCLM v (y 0 ω) ∂μ = 0 := by
    have hc_meas : Measurable[ℱplus 0] (fun ω ↦ euclInnerCLM u (c ω)) :=
      (euclInnerCLM u).continuous.measurable.comp stronglyMeasurable_condExp.measurable
    have hy0_meas : Measurable[ℱ 0] (fun ω ↦ euclInnerCLM v (y 0 ω)) :=
      (euclInnerCLM v).continuous.measurable.comp (hy.adapted 0).measurable
    have hind : (fun ω ↦ euclInnerCLM u (c ω)) ⟂ᵢ[μ] (fun ω ↦ euclInnerCLM v (y 0 ω)) := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (hy.pastFuture.indep 0).symm
          (measurable_iff_comap_le.mp hc_meas))
        (measurable_iff_comap_le.mp hy0_meas)
    have hmean : ∫ ω, euclInnerCLM u (c ω) ∂μ = 0 := by
      rw [(euclInnerCLM u).integral_comp_comm hc_int,
        integral_condExp (hy.pastFuture.le_future 0), isZeroMeanDisc_iff.mp hzero m, map_zero]
    rw [hind.integral_fun_mul_eq_mul_integral huc_int.aestronglyMeasurable
      hvy_int.aestronglyMeasurable, hmean, zero_mul]
  have hsplit : (fun ω ↦ euclInnerCLM u (y m ω) * euclInnerCLM v (y 0 ω)) =
      fun ω ↦ euclInnerCLM u (e ω) * euclInnerCLM v (y 0 ω) +
        euclInnerCLM u (c ω) * euclInnerCLM v (y 0 ω) := by
    ext ω
    have hyc : y m ω = e ω + c ω := (sub_add_cancel (y m ω) (c ω)).symm
    conv_lhs => rw [hyc, map_add]
    ring
  have hnorm_sq : ‖u‖ ^ 2 = ∫ ω, euclInnerCLM u (e ω) * euclInnerCLM v (y 0 ω) ∂μ := by
    rw [hbillin_eq, hsplit, integral_add hez_int hcz_int, hcz_zero, add_zero]
  have hpt_bd : ∀ ω, |euclInnerCLM u (e ω) * euclInnerCLM v (y 0 ω)| ≤
      (‖u‖ * ‖v‖) * (‖e ω‖ * ‖y 0 ω‖) := fun ω ↦ by
    rw [abs_mul]
    have h1' : |euclInnerCLM u (e ω)| ≤ ‖euclInnerCLM u‖ * ‖e ω‖ := by
      simpa [Real.norm_eq_abs] using (euclInnerCLM u).le_opNorm (e ω)
    have h1 : |euclInnerCLM u (e ω)| ≤ ‖u‖ * ‖e ω‖ :=
      h1'.trans (mul_le_mul_of_nonneg_right (norm_euclInnerCLM_le u) (norm_nonneg _))
    have h2' : |euclInnerCLM v (y 0 ω)| ≤ ‖euclInnerCLM v‖ * ‖y 0 ω‖ := by
      simpa [Real.norm_eq_abs] using (euclInnerCLM v).le_opNorm (y 0 ω)
    have h2 : |euclInnerCLM v (y 0 ω)| ≤ ‖v‖ * ‖y 0 ω‖ :=
      h2'.trans (mul_le_mul_of_nonneg_right (norm_euclInnerCLM_le v) (norm_nonneg _))
    calc |euclInnerCLM u (e ω)| * |euclInnerCLM v (y 0 ω)|
        ≤ (‖u‖ * ‖e ω‖) * (‖v‖ * ‖y 0 ω‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg _))
      _ = (‖u‖ * ‖v‖) * (‖e ω‖ * ‖y 0 ω‖) := by ring
  have he2 : MemLp (fun ω ↦ ‖e ω‖) 2 μ := by simpa using he_mem.norm
  have hy02 : MemLp (fun ω ↦ ‖y 0 ω‖) 2 μ := by simpa using hy0_mem.norm
  have hint_norm : Integrable (fun ω ↦ ‖e ω‖ * ‖y 0 ω‖) μ :=
    he2.integrable_mul hy02
  have hsq_bound : ‖u‖ ^ 2 ≤
      ‖u‖ * ‖v‖ * (discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 m) := by
    calc ‖u‖ ^ 2 = ∫ ω, euclInnerCLM u (e ω) * euclInnerCLM v (y 0 ω) ∂μ := hnorm_sq
      _ ≤ |∫ ω, euclInnerCLM u (e ω) * euclInnerCLM v (y 0 ω) ∂μ| := le_abs_self _
      _ ≤ ∫ ω, |euclInnerCLM u (e ω) * euclInnerCLM v (y 0 ω)| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun ω ↦ euclInnerCLM u (e ω) * euclInnerCLM v (y 0 ω))
      _ ≤ ∫ ω, (‖u‖ * ‖v‖) * (‖e ω‖ * ‖y 0 ω‖) ∂μ :=
          integral_mono hez_int.abs (hint_norm.const_mul (‖u‖ * ‖v‖)) hpt_bd
      _ = (‖u‖ * ‖v‖) * ∫ ω, ‖e ω‖ * ‖y 0 ω‖ ∂μ := integral_const_mul _ _
      _ ≤ (‖u‖ * ‖v‖) * (lpNorm μ 2 e * lpNorm μ 2 (y 0)) :=
          mul_le_mul_of_nonneg_left (l2_inner_norm_mul_le he_mem hy0_mem) (by positivity)
      _ ≤ (‖u‖ * ‖v‖) * (discMixingCoeff μ ℱplus y 2 m * discMomentBound μ y 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have he_bd : lpNorm μ 2 e ≤ discMixingCoeff μ ℱplus y 2 m := by
            simpa [e, c, Nat.sub_self] using
              lpNorm_sub_condExp_le_discMixingCoeff hy one_le_two (le_refl m)
          have hy0_bd : lpNorm μ 2 (y 0) ≤ discMomentBound μ y 2 :=
            lpNorm_le_discMomentBound hy.mBounded one_le_two 0
          exact mul_le_mul he_bd hy0_bd (lpNorm_nonneg _ _ _) (discMixingCoeff_nonneg _ _ _ _ _)
      _ = ‖u‖ * ‖v‖ * (discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 m) := by ring
  by_cases hu : ‖u‖ = 0
  · change ‖u‖ ≤ discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 m * ‖v‖
    rw [hu]
    exact mul_nonneg hC_nn (norm_nonneg v)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    change ‖u‖ ≤ discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 m * ‖v‖
    nlinarith

/-- Autocovariance spectral norm bound:
`spectralNorm (R d) ≤ discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 d.natAbs`. -/
theorem spectralNorm_autocovariance_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (d : ℤ) :
    spectralNorm (R d) ≤ discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 d.natAbs := by
  by_cases hd : 0 ≤ d
  · have hdn : d = (d.natAbs : ℤ) := (Int.natAbs_of_nonneg hd).symm
    rw [hdn]
    exact spectralNorm_autocovariance_nat hy hzero hstat d.natAbs
  · have hd_lt : d < 0 := lt_of_not_ge hd
    have hT : R d = (R (d.natAbs : ℤ)).transpose := by
      ext a b
      rw [Matrix.transpose_apply]
      have hdn : d = -(d.natAbs : ℤ) := by omega
      have h1 := (isSecondOrderStationary_iff.mp hstat 0 d.natAbs a b).symm
      have h2 := (isSecondOrderStationary_iff.mp hstat d.natAbs 0 b a).symm
      simp only [CharP.cast_eq_zero, zero_sub, sub_zero] at h1 h2
      conv_lhs => rw [hdn, h1]
      conv_rhs => rw [h2]
      congr 1 with ω
      ring
    rw [hT]
    exact (spectralNorm_transpose_le (R (d.natAbs : ℤ))).trans
      (spectralNorm_autocovariance_nat hy hzero hstat d.natAbs)

private lemma summable_int_natAbs {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun d : ℤ ↦ f d.natAbs) := by
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa using hf
  · simpa using hf

/-- Summability of `d ↦ discMixingCoeff μ ℱplus y 2 d.natAbs` over `d : ℤ`. -/
lemma summable_discMixingCoeff_int {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) :
    Summable (fun d : ℤ ↦ discMixingCoeff μ ℱplus y 2 d.natAbs) :=
  summable_int_natAbs (hy.gammaSummable 2 one_le_two)

/-- Summability of `d ↦ spectralNorm (R d)` over `d : ℤ` holds automatically for every
second-order stationary zero-mean $L$-mixing process. -/
theorem summable_spectralNorm_autocovariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) :
    Summable (fun d : ℤ ↦ spectralNorm (R d)) := by
  have hdom := (summable_discMixingCoeff_int hy).mul_left (discMomentBound μ y 2)
  exact Summable.of_nonneg_of_le (fun _ ↦ spectralNorm_nonneg _)
    (spectralNorm_autocovariance_le hy hzero hstat) hdom

private lemma discMomentBound_two_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {y : ℕ → Ω → E}
    (hy : IsDiscMBounded μ y) {q : ℝ} (hq : 2 ≤ q) :
    discMomentBound μ y 2 ≤ discMomentBound μ y q := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hfin := isDiscMBounded_iff.mp hy q hq1
  rw [discMomentBoundENN_def] at hfin
  rw [discMomentBound_def, discMomentBound_def, discMomentBoundENN_def, discMomentBoundENN_def]
  refine ENNReal.toReal_mono hfin.ne (iSup_le fun r ↦ ?_)
  have hle : (ENNReal.ofReal 2) ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hq
  exact (eLpNorm_le_eLpNorm_of_exponent_le hle).trans
    (le_iSup (fun s : ℕ ↦ eLpNorm (y s) (ENNReal.ofReal q) μ) r)

/-- Spectral norm bound for complexification `(A.map Complex.ofReal)` of a real matrix `A`. -/
lemma spectralNorm_map_ofReal_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (A.map Complex.ofReal) ≤ spectralNorm A := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (spectralNorm_nonneg A) fun z ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ (z j).re)
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ (z j).im)
  have hnorm_z : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, x, y, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcoord : ∀ i : Fin n,
      ((Matrix.toEuclideanLin (𝕜 := ℂ) (A.map Complex.ofReal)) z) i =
        ((((Matrix.toEuclideanLin (𝕜 := ℝ) A) x) i : ℝ) : ℂ) +
          Complex.I * ((((Matrix.toEuclideanLin (𝕜 := ℝ) A) y) i : ℝ) : ℂ) := fun i ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hsplit : ∀ j : Fin n, (A i j : ℂ) * z j =
        ((A i j * (z j).re : ℝ) : ℂ) + Complex.I * ((A i j * (z j).im : ℝ) : ℂ) := fun j ↦ by
      apply Complex.ext <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.ofReal_sum]
    rfl
  have hnorm_lhs : ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (A.map Complex.ofReal)) z‖ ^ 2 =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ^ 2 + ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoord i, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hsq : ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (A.map Complex.ofReal)) z‖ ^ 2 ≤
      (spectralNorm A * ‖z‖) ^ 2 := by
    have hx : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ≤ spectralNorm A * ‖x‖ := by
      have h := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap.le_opNorm x
      rwa [LinearMap.coe_toContinuousLinearMap', ← spectralNorm_def] at h
    have hy' : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) y‖ ≤ spectralNorm A * ‖y‖ := by
      have h := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap.le_opNorm y
      rwa [LinearMap.coe_toContinuousLinearMap', ← spectralNorm_def] at h
    calc ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (A.map Complex.ofReal)) z‖ ^ 2
        = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ^ 2 +
            ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) y‖ ^ 2 := hnorm_lhs
      _ ≤ (spectralNorm A * ‖x‖) ^ 2 + (spectralNorm A * ‖y‖) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
            (pow_le_pow_left₀ (norm_nonneg _) hy' 2)
      _ = spectralNorm A ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (spectralNorm A * ‖z‖) ^ 2 := by rw [← hnorm_z]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (spectralNorm_nonneg A)
    (norm_nonneg z))]
  exact Real.sqrt_le_sqrt hsq

private lemma norm_matrix_entry_le_spectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) :
    ‖A a b‖ ≤ spectralNorm A := by
  let eb : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ if j = b then 1 else 0)
  have heb : ‖eb‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ j : Fin n, ‖eb j‖ ^ 2) = 1 := by
      have hterm : ∀ j : Fin n, ‖eb j‖ ^ 2 = if j = b then 1 else 0 := fun j ↦ by
        dsimp [eb]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, Real.sqrt_one]
  have hcoord : ((Matrix.toEuclideanLin (𝕜 := ℂ) A) eb) a = A a b := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, eb]
  have hop : ‖(Matrix.toEuclideanLin (𝕜 := ℂ) A) eb‖ ≤ spectralNorm A * ‖eb‖ := by
    have h := (Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap.le_opNorm eb
    rwa [LinearMap.coe_toContinuousLinearMap', ← spectralNorm_def] at h
  calc ‖A a b‖ = ‖((Matrix.toEuclideanLin (𝕜 := ℂ) A) eb) a‖ := by rw [hcoord]
    _ ≤ ‖(Matrix.toEuclideanLin (𝕜 := ℂ) A) eb‖ := PiLp.norm_apply_le _ a
    _ ≤ spectralNorm A * ‖eb‖ := hop
    _ = spectralNorm A := by rw [heb, mul_one]

private noncomputable def matToCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun A ↦ (Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap
      map_add' := fun A B ↦ by ext x; simp [map_add]
      map_smul' := fun c A ↦ by ext x; simp [map_smul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma summable_matrix_of_summable_spectralNorm {n : ℕ}
    {F : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hF : Summable (fun d : ℤ ↦ spectralNorm (F d))) :
    Summable F := by
  change Summable (fun d (a : Fin n) ↦ F d a)
  rw [Pi.summable]
  intro a
  change Summable (fun d (b : Fin n) ↦ F d a b)
  rw [Pi.summable]
  intro b
  exact Summable.of_norm_bounded hF (fun d ↦ norm_matrix_entry_le_spectralNorm (F d) a b)

/-- Subadditivity of `spectralNorm` over infinite series in `Matrix (Fin n) (Fin n) ℂ`. -/
lemma spectralNorm_tsum_le {n : ℕ} {F : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hF : Summable (fun d : ℤ ↦ spectralNorm (F d))) :
    spectralNorm (∑' d : ℤ, F d) ≤ ∑' d : ℤ, spectralNorm (F d) := by
  have hsum : Summable F := summable_matrix_of_summable_spectralNorm hF
  have hnorm_sum : Summable (fun d : ℤ ↦ ‖matToCLM n (F d)‖) := by
    have heq : (fun d : ℤ ↦ ‖matToCLM n (F d)‖) = fun d ↦ spectralNorm (F d) := by
      ext d; rw [spectralNorm_def]; rfl
    simpa [heq] using hF
  have hmap := (matToCLM n).map_tsum hsum
  have hL : spectralNorm (∑' d : ℤ, F d) = ‖matToCLM n (∑' d : ℤ, F d)‖ := by
    rw [spectralNorm_def]; rfl
  have hR : ∑' d : ℤ, ‖matToCLM n (F d)‖ = ∑' d : ℤ, spectralNorm (F d) :=
    tsum_congr fun d ↦ by rw [spectralNorm_def]; rfl
  rw [hL, hmap, ← hR]
  exact norm_tsum_le_tsum_norm hnorm_sum

end AutocovarianceAndMatrixNorms

/-! ### Section 3: Estimator expectation decomposition and bias bounds -/

section PropBias

private lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = (-r : ℝ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma star_welchFourierWeight_mul {M : ℕ} (v : Fin M → ℝ) (s : ℝ) (k₁ k₂ : Fin M) :
    welchFourierWeight v s k₁ * star (welchFourierWeight v s k₂) =
      (((v k₁ * v k₂) / ‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi * s * ((k₁ : ℤ) - (k₂ : ℤ)))) := by
  have hconj : (starRingEnd ℂ) (Complex.exp (-Complex.I * (2 * Real.pi * s * (k₂ : ℕ)))) =
      Complex.exp (Complex.I * (2 * Real.pi * s * (k₂ : ℕ))) := by
    rw [show (-Complex.I * (2 * Real.pi * s * (k₂ : ℕ))) =
        ((-(2 * Real.pi * s * (k₂ : ℕ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [welchFourierWeight_def, welchFourierWeight_def, Complex.star_def, map_mul,
    Complex.conj_ofReal, hconj, mul_mul_mul_comm, ← Complex.exp_add]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

private lemma sum_welch_pair_eq_welchLagWeight {M : ℕ} (v : Fin M → ℝ) (d : ℤ)
    (hd : d.natAbs < M) :
    ((∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ (p.1 : ℤ) - (p.2 : ℤ) = d),
        v p.1 * v p.2) / ‖WithLp.toLp 2 v‖ ^ 2) = welchLagWeight v d.natAbs := by
  rw [welchLagWeight_def]
  congr 1
  have hite : (∑ i : Fin M, if h : d.natAbs ≤ i.1 then v ⟨i.1 - d.natAbs, by omega⟩ * v i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ d.natAbs ≤ i.1),
        v ⟨i.1 - d.natAbs, by omega⟩ * v i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [hite]
  by_cases h0 : 0 ≤ d
  · refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      omega
    · intro p₁ hp₁ p₂ hp₂ h1
      rw [Finset.mem_filter] at hp₁ hp₂
      ext
      · exact congrArg Fin.val h1
      · have := congrArg Fin.val h1; omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨(i, ⟨i.1 - d.natAbs, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp; omega⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hidx : (⟨p.1.1 - d.natAbs, by omega⟩ : Fin M) = p.2 := by ext; simp; omega
      rw [hidx, mul_comm]
  · refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      omega
    · intro p₁ hp₁ p₂ hp₂ h2
      rw [Finset.mem_filter] at hp₁ hp₂
      ext
      · have := congrArg Fin.val h2; omega
      · exact congrArg Fin.val h2
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨(⟨i.1 - d.natAbs, by omega⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp; omega⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hidx : (⟨p.2.1 - d.natAbs, by omega⟩ : Fin M) = p.1 := by ext; simp; omega
      rw [hidx]

private lemma finset_sum_matrix_apply {ι m n R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → Matrix m n R) (a : m) (b : n) :
    (∑ x ∈ s, f x) a b = ∑ x ∈ s, f x a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx]

private lemma expEst_welch_eq_tsum {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n M K k : ℕ} (hk : 1 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hstat : IsSecondOrderStationary μ y R) (v : Fin M → ℝ) (s : ℝ) :
    let w := welchFourierWeight v s
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    expEst = ∑' d : ℤ, if d.natAbs < M then
      ((welchLagWeight v d.natAbs : ℝ) : ℂ) •
        (Complex.exp (-Complex.I * (2 * Real.pi * s * d)) • (R d).map Complex.ofReal)
      else 0 := by
  intro w expEst
  have hy_prod := integrable_mul_of_isDiscLMixing hy
  have hz_int : ∀ i : ℕ, ∀ a b : Fin n,
      Integrable (fun ω ↦ spectralMatrix y M K w i ω a b) μ := fun i a b ↦ by
    have hexp : (fun ω ↦ spectralMatrix y M K w i ω a b) = fun ω ↦
        ∑ k₁ : Fin M, ∑ k₂ : Fin M,
          (w k₁ * star (w k₂)) * ((y (i * K + k₁) ω a * y (i * K + k₂) ω b : ℝ) : ℂ) := by
      ext ω
      rw [spectralMatrix_def, outerProd_apply, spectralVec_def]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        toComplexVec_apply, star_sum, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hexp]
    exact integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
      (hy_prod (i * K + k₁) (i * K + k₂) a b).ofReal.const_mul _
  let S : Finset ℤ := Finset.Ioo (-(M : ℤ)) (M : ℤ)
  have hmem_S : ∀ d : ℤ, d ∈ S ↔ d.natAbs < M := fun d ↦ by
    simp only [S, Finset.mem_Ioo]
    omega
  have htsum_eq : (∑' d : ℤ, if d.natAbs < M then
      ((welchLagWeight v d.natAbs : ℝ) : ℂ) •
        (Complex.exp (-Complex.I * (2 * Real.pi * s * d)) • (R d).map Complex.ofReal)
      else 0) = ∑ d ∈ S, ((welchLagWeight v d.natAbs : ℝ) : ℂ) •
        (Complex.exp (-Complex.I * (2 * Real.pi * s * d)) • (R d).map Complex.ofReal) := by
    rw [tsum_eq_sum (s := S) (fun d hd ↦ by simp [(hmem_S d).not.mp hd])]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp [(hmem_S d).mp hd]
  rw [htsum_eq]
  ext a b
  have hexp_ab : expEst a b = ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ := by
    dsimp only [expEst]
    rw [Matrix.of_apply]
    simp_rw [spectralEstimator_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum (Finset.range k) fun i _ ↦ hz_int i a b]
    have hterm : ∀ i ∈ Finset.range k,
        ∫ ω, spectralMatrix y M K w i ω a b ∂μ =
          ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ := fun i _ ↦ by
      have h := congrFun (congrFun (hstat.integral_spectralMatrix_eq_zero hy_prod M K w i) a) b
      simpa only [Matrix.of_apply] using h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, inv_mul_cancel₀ hkC, one_mul]
  rw [hexp_ab, hstat.integral_spectralMatrix_apply hy_prod M K w 0 a b]
  have hrhs : (∑ d ∈ S, ((welchLagWeight v d.natAbs : ℝ) : ℂ) •
      (Complex.exp (-Complex.I * (2 * Real.pi * s * d)) • (R d).map Complex.ofReal)) a b =
      ∑ d ∈ S, ((welchLagWeight v d.natAbs : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (2 * Real.pi * s * d)) * (R d a b : ℂ)) := by
    rw [finset_sum_matrix_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul]
  rw [hrhs]
  have hgroup : (∑ k₁ : Fin M, ∑ k₂ : Fin M,
      (w k₁ * star (w k₂)) * (R ((k₁ : ℤ) - (k₂ : ℤ)) a b : ℂ)) =
      ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)),
        (w p.1 * star (w p.2)) * (R ((p.1 : ℤ) - (p.2 : ℤ)) a b : ℂ) := by
    rw [Fintype.sum_prod_type]
  rw [hgroup]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M × Fin M)))
    (t := S) (g := fun p : Fin M × Fin M ↦ (p.1 : ℤ) - (p.2 : ℤ))
    (f := fun p : Fin M × Fin M ↦ (w p.1 * star (w p.2)) * (R ((p.1 : ℤ) - (p.2 : ℤ)) a b : ℂ))
    (fun p _ ↦ by rw [hmem_S]; have := p.1.isLt; have := p.2.isLt; omega)
  rw [← hpart]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_lt : d.natAbs < M := (hmem_S d).mp hd
  have hterm : ∀ p ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ (p.1 : ℤ) - (p.2 : ℤ) = d),
      (w p.1 * star (w p.2)) * (R ((p.1 : ℤ) - (p.2 : ℤ)) a b : ℂ) =
        (((v p.1 * v p.2) / ‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (2 * Real.pi * s * d)) * (R d a b : ℂ)) := by
    intro p hp
    have hdp : (p.1 : ℤ) - (p.2 : ℤ) = d := (Finset.mem_filter.mp hp).2
    have hdpC : ((p.1 : ℤ) : ℂ) - ((p.2 : ℤ) : ℂ) = (d : ℂ) := by exact_mod_cast hdp
    rw [hdp]
    dsimp only [w]
    rw [star_welchFourierWeight_mul, hdpC, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hnorm_sum : (∑ x ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ (p.1 : ℤ) - (p.2 : ℤ) = d),
      v x.1 * v x.2 / ‖WithLp.toLp 2 v‖ ^ 2) = welchLagWeight v d.natAbs := by
    rw [← Finset.sum_div, sum_welch_pair_eq_welchLagWeight v d hd_lt]
  rw [hnorm_sum]

/-- Sharp Welch bias bound (`1 - welchLagWeight v d.natAbs`, using `M_2(y)` without an extra
factor of `2`, valid for all `1 ≤ k`, `v : Fin M → ℝ`, `s : ℝ`). -/
theorem prop_bias_welch_sharp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 1 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (v : Fin M → ℝ) (s : ℝ) :
    let w := welchFourierWeight v s
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    spectralNorm (powerSpectralDensity R s - expEst) ≤
      discMomentBound μ y 2 *
        (∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0) +
      discMomentBound μ y 2 *
        ∑' d : ℤ, if d.natAbs < M then
          (1 - welchLagWeight v d.natAbs) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0 := by
  intro w expEst
  let F : ℤ → Matrix (Fin n) (Fin n) ℂ := fun d ↦
    Complex.exp (-Complex.I * (2 * Real.pi * s * d)) • (R d).map Complex.ofReal
  let G : ℤ → Matrix (Fin n) (Fin n) ℂ := fun d ↦
    if d.natAbs < M then ((welchLagWeight v d.natAbs : ℝ) : ℂ) • F d else 0
  let H : ℤ → Matrix (Fin n) (Fin n) ℂ := fun d ↦
    ((if d.natAbs < M then 1 - welchLagWeight v d.natAbs else 1 : ℝ) : ℂ) • F d
  have hF_norm : ∀ d : ℤ, spectralNorm (F d) ≤
      discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 d.natAbs := fun d ↦ by
    dsimp only [F]
    rw [spectralNorm_smul]
    have hexp : ‖Complex.exp (-Complex.I * (2 * Real.pi * s * (d : ℤ)))‖ = 1 := by
      simpa [mul_assoc] using norm_exp_neg_I_mul_real (2 * Real.pi * s * d)
    rw [hexp, one_mul]
    exact (spectralNorm_map_ofReal_le (R d)).trans (spectralNorm_autocovariance_le hy hzero hstat d)
  have hF_norm_sum : Summable (fun d : ℤ ↦ spectralNorm (F d)) :=
    Summable.of_nonneg_of_le (fun _ ↦ spectralNorm_nonneg _) hF_norm
      ((summable_discMixingCoeff_int hy).mul_left (discMomentBound μ y 2))
  have hF_sum : Summable F := summable_matrix_of_summable_spectralNorm hF_norm_sum
  let S : Finset ℤ := Finset.Ioo (-(M : ℤ)) (M : ℤ)
  have hmem_S : ∀ d : ℤ, d ∈ S ↔ d.natAbs < M := fun d ↦ by
    simp only [S, Finset.mem_Ioo]
    omega
  have hG_sum : Summable G :=
    summable_of_ne_finset_zero (s := S) fun d hd ↦ by
      dsimp only [G]
      simp [(hmem_S d).not.mp hd]
  have hF_eq : powerSpectralDensity R s = ∑' d : ℤ, F d := by
    rw [powerSpectralDensity_def]
  have hG_eq : expEst = ∑' d : ℤ, G d := expEst_welch_eq_tsum hk hy hstat v s
  have hH_eq : ∀ d : ℤ, F d - G d = H d := fun d ↦ by
    dsimp only [G, H]
    by_cases hd : d.natAbs < M
    · simp [hd, sub_smul]
    · simp [hd]
  have hsub_eq : powerSpectralDensity R s - expEst = ∑' d : ℤ, H d := by
    rw [hF_eq, hG_eq, ← hF_sum.tsum_sub hG_sum]
    exact tsum_congr hH_eq
  let aTerm : ℤ → ℝ := fun d ↦
    if M ≤ d.natAbs then discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 d.natAbs else 0
  let bTerm : ℤ → ℝ := fun d ↦
    if d.natAbs < M then
      (1 - welchLagWeight v d.natAbs) *
        (discMomentBound μ y 2 * discMixingCoeff μ ℱplus y 2 d.natAbs)
    else 0
  have ha_nn : ∀ d : ℤ, 0 ≤ aTerm d := fun d ↦ by
    dsimp only [aTerm]
    split_ifs
    · exact mul_nonneg (discMomentBound_nonneg _ _ _) (discMixingCoeff_nonneg _ _ _ _ _)
    · exact le_rfl
  have hb_nn : ∀ d : ℤ, 0 ≤ bTerm d := fun d ↦ by
    dsimp only [bTerm]
    split_ifs
    · exact mul_nonneg (one_sub_welchLagWeight_nonneg v d.natAbs)
        (mul_nonneg (discMomentBound_nonneg _ _ _) (discMixingCoeff_nonneg _ _ _ _ _))
    · exact le_rfl
  have ha_sum : Summable aTerm :=
    Summable.of_nonneg_of_le ha_nn (fun d ↦ by
      dsimp only [aTerm]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (discMomentBound_nonneg _ _ _) (discMixingCoeff_nonneg _ _ _ _ _))
      ((summable_discMixingCoeff_int hy).mul_left (discMomentBound μ y 2))
  have hb_sum : Summable bTerm :=
    summable_of_ne_finset_zero (s := S) fun d hd ↦ by
      dsimp only [bTerm]
      simp [(hmem_S d).not.mp hd]
  have hH_norm : ∀ d : ℤ, spectralNorm (H d) ≤ aTerm d + bTerm d := fun d ↦ by
    dsimp only [H, aTerm, bTerm]
    rw [spectralNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by
      split_ifs
      · exact one_sub_welchLagWeight_nonneg v d.natAbs
      · exact zero_le_one)]
    by_cases hd : d.natAbs < M
    · have hnot : ¬ M ≤ d.natAbs := not_le.mpr hd
      simp only [hd, ↓reduceIte, hnot, zero_add]
      exact mul_le_mul_of_nonneg_left (hF_norm d) (one_sub_welchLagWeight_nonneg v d.natAbs)
    · have hge : M ≤ d.natAbs := not_lt.mp hd
      simp only [hd, ↓reduceIte, hge, add_zero, one_mul]
      exact hF_norm d
  have hH_norm_sum : Summable (fun d : ℤ ↦ spectralNorm (H d)) :=
    Summable.of_nonneg_of_le (fun _ ↦ spectralNorm_nonneg _) hH_norm (ha_sum.add hb_sum)
  have hspec_le : spectralNorm (powerSpectralDensity R s - expEst) ≤
      (∑' d : ℤ, aTerm d) + ∑' d : ℤ, bTerm d := by
    rw [hsub_eq]
    calc spectralNorm (∑' d : ℤ, H d)
        ≤ ∑' d : ℤ, spectralNorm (H d) := spectralNorm_tsum_le hH_norm_sum
      _ ≤ ∑' d : ℤ, (aTerm d + bTerm d) := hH_norm_sum.tsum_le_tsum hH_norm (ha_sum.add hb_sum)
      _ = (∑' d : ℤ, aTerm d) + ∑' d : ℤ, bTerm d := ha_sum.tsum_add hb_sum
  have ha_fac : ∑' d : ℤ, aTerm d = discMomentBound μ y 2 *
      ∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    dsimp only [aTerm]
    split_ifs <;> ring
  have hb_fac : ∑' d : ℤ, bTerm d = discMomentBound μ y 2 *
      ∑' d : ℤ, if d.natAbs < M then
        (1 - welchLagWeight v d.natAbs) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    dsimp only [bTerm]
    split_ifs <;> ring
  linarith [hspec_le, ha_fac, hb_fac]

/-- Repaired Welch bias bound for `1 ≤ k` and `2 ≤ q`, replacing the false
literal in-window lag factor `welchLagWeight v |d|` with `1 - welchLagWeight v |d|`. -/
theorem prop_bias_welch {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 1 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (v : Fin M → ℝ) (s : ℝ)
    {q : ℝ} (hq : 2 ≤ q) :
    let w := welchFourierWeight v s
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    spectralNorm (powerSpectralDensity R s - expEst) ≤
      discMomentBound μ y q *
        (∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0) +
      discMomentBound μ y q *
        ∑' d : ℤ, if d.natAbs < M then
          (1 - welchLagWeight v d.natAbs) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0 := by
  have hsharp := prop_bias_welch_sharp (K := K) hk hy hzero hstat v s
  have hM_le : discMomentBound μ y 2 ≤ discMomentBound μ y q :=
    discMomentBound_two_le hy.mBounded hq
  have htail_nn : 0 ≤ ∑' d : ℤ,
      if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0 :=
    tsum_nonneg fun d ↦ by split_ifs <;> [exact discMixingCoeff_nonneg _ _ _ _ _; exact le_rfl]
  have hhead_nn : 0 ≤ ∑' d : ℤ, if d.natAbs < M then
      (1 - welchLagWeight v d.natAbs) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0 :=
    tsum_nonneg fun d ↦ by
      split_ifs
      · exact mul_nonneg (one_sub_welchLagWeight_nonneg v d.natAbs)
          (discMixingCoeff_nonneg _ _ _ _ _)
      · exact le_rfl
  dsimp only at hsharp ⊢
  exact hsharp.trans (add_le_add (mul_le_mul_of_nonneg_right hM_le htail_nn)
    (mul_le_mul_of_nonneg_right hM_le hhead_nn))

/-- Bartlett bias bound for `1 ≤ M`, `1 ≤ k`, `2 ≤ q`. -/
theorem prop_bias_bartlett {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (s : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    let w := bartlettFourierWeight M s
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M M w k ω a b ∂μ
    spectralNorm (powerSpectralDensity R s - expEst) ≤
      discMomentBound μ y q *
        (∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0) +
      (discMomentBound μ y q / M) *
        ∑' d : ℤ, if d.natAbs < M then
          (d.natAbs : ℝ) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0 := by
  have hwelch := prop_bias_welch (K := M) hk hy hzero hstat (fun _ : Fin M ↦ (1 : ℝ)) s hq
  dsimp only at hwelch ⊢
  rw [bartlettFourierWeight_eq_welchFourierWeight hM s]
  refine hwelch.trans_eq ?_
  congr 1
  have hterm : ∀ d : ℤ, (if d.natAbs < M then
      (1 - welchLagWeight (fun _ : Fin M ↦ (1 : ℝ)) d.natAbs) *
        discMixingCoeff μ ℱplus y 2 d.natAbs else 0) =
      (M : ℝ)⁻¹ * (if d.natAbs < M then
        (d.natAbs : ℝ) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0) := fun d ↦ by
    by_cases hd : d.natAbs < M
    · simp only [hd, ↓reduceIte]
      rw [one_sub_welchLagWeight_const_one hM hd.le, div_eq_mul_inv]
      ring
    · simp [hd]
  rw [tsum_congr hterm, tsum_mul_left, div_eq_mul_inv]
  ring

/-- Combined repaired statement of Proposition 2 covering both the
Bartlett estimator (`K = M ≥ 1`) and the Welch estimator for `1 ≤ k` and `2 ≤ q`. -/
theorem prop_bias {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (s : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    (let wB := bartlettFourierWeight M s
     let expB : Matrix (Fin n) (Fin n) ℂ :=
       Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M M wB k ω a b ∂μ
     spectralNorm (powerSpectralDensity R s - expB) ≤
       discMomentBound μ y q *
         (∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0) +
       (discMomentBound μ y q / M) *
         ∑' d : ℤ, if d.natAbs < M then
           (d.natAbs : ℝ) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0) ∧
    (∀ v : Fin M → ℝ,
      let wW := welchFourierWeight v s
      let expW : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K wW k ω a b ∂μ
      spectralNorm (powerSpectralDensity R s - expW) ≤
        discMomentBound μ y q *
          (∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0) +
        discMomentBound μ y q *
          ∑' d : ℤ, if d.natAbs < M then
            (1 - welchLagWeight v d.natAbs) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0) :=
  ⟨prop_bias_bartlett hM hk hy hzero hstat s hq,
   fun v ↦ prop_bias_welch (K := K) hk hy hzero hstat v s hq⟩

end PropBias

end Papers.arxiv_2410_02951
