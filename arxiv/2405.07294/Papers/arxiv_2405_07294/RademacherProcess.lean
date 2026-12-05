module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.VectorConsistency
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Genuine Rademacher Processes, $L^2(\mu)$ Causal Realization, and Erratum 1

This module constructs genuine Rademacher infinite product spaces (`μBool`, `rademacherMeasure`,
`rademacherArray`), proves $L^2(\mu)$-existence of causal linear processes from any square-summable
filter (`exists_causalLinearProcess_of_summable_sq`), provides orthonormal column matrices
(`basisMat`, `basisMat_ortho`) and the unit-impulse causal filter (`erratum1Filter`,
`isCausalLinearProcess_diracFilter`), and establishes the stochastic counterexample for Erratum 1
(`main.tex` lines 429--434, 1108--1125) in Weilin Chen and Clifford Lam, *Factor Strength
Estimation in Vector and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».μBool`, `Papers.«arxiv-2405.07294».rademacherVal`,
  `Papers.«arxiv-2405.07294».rademacherMeasure`, `Papers.«arxiv-2405.07294».rademacherArray`,
  `Papers.«arxiv-2405.07294».isIidStdInnovation_rademacherArray`: genuine i.i.d. Rademacher
  innovation arrays.
* `Papers.«arxiv-2405.07294».exists_causalLinearProcess_of_summable_sq`: $L^2(\mu)$-convergent
  causal linear processes for arbitrary square-summable causal filters.
* `Papers.«arxiv-2405.07294».basisMat`, `Papers.«arxiv-2405.07294».basisMat_ortho`,
  `Papers.«arxiv-2405.07294».erratum1Filter`,
  `Papers.«arxiv-2405.07294».isCausalLinearProcess_diracFilter`: reusable two-column orthonormal
  matrices and unit-impulse causal linear process lemma.
* `Papers.«arxiv-2405.07294».erratum1Model`,
  `Papers.«arxiv-2405.07294».thm_vector_v4_without_lower_guard_counterexample`: Erratum 1
  counterexample (`main.tex` lines 429--434, 1108--1125) showing Theorem 1 under `(V4)` requires a
  lower-tail positivity guard on $(\hat{\mathbf{S}}_n)_{jj}$.

## Source correspondence

* Section 2, Assumption `(V2)` (`main.tex` lines 327, 359):
  `isIidStdInnovation_rademacherArray`, `exists_causalLinearProcess_of_summable_sq`.
* Section 2.2, Theorem 1 (`main.tex` lines 429--434, 1108--1125): `erratum1Model`,
  `thm_vector_v4_without_lower_guard_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Genuine Rademacher Product Measure Infrastructure -/

/-- Symmetric Rademacher probability measure on `Bool` with mass $1/2$ on `true` and `false`. -/
noncomputable def μBool : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)

scoped instance instIsProbabilityMeasureμBool : IsProbabilityMeasure μBool where
  measure_univ := by simp [μBool, ENNReal.inv_two_add_inv_two]

/-- Symmetric $\pm 1$ Rademacher evaluation on `Bool`. -/
def rademacherVal (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `rademacherVal`. -/
theorem rademacherVal_def (b : Bool) : rademacherVal b = if b then 1 else -1 := by rfl

@[simp]
theorem rademacherVal_sq (b : Bool) : (rademacherVal b) ^ 2 = 1 := by
  cases b <;> norm_num [rademacherVal]

@[simp]
theorem rademacherVal_pow_four (b : Bool) : (rademacherVal b) ^ 4 = 1 := by
  cases b <;> norm_num [rademacherVal]

/-- Integration formula against `μBool`. -/
theorem integral_μBool (f : Bool → ℝ) :
    ∫ b, f b ∂μBool = (1 / 2 : ℝ) * (f true + f false) := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [μBool, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]; ring

/-- The Rademacher coordinate has mean $0$ under `μBool`. -/
theorem integral_rademacherVal : ∫ b, rademacherVal b ∂μBool = 0 := by
  rw [integral_μBool, rademacherVal_def, rademacherVal_def]; norm_num

/-- The squared Rademacher coordinate has expectation $1$ under `μBool`. -/
theorem integral_rademacherVal_sq : ∫ b, (rademacherVal b) ^ 2 ∂μBool = 1 := by
  rw [integral_μBool]; simp [rademacherVal_sq]; norm_num

/-- The fourth power of the Rademacher coordinate has expectation $1$ under `μBool`. -/
theorem integral_rademacherVal_pow_four : ∫ b, (rademacherVal b) ^ 4 ∂μBool = 1 := by
  rw [integral_μBool]; simp [rademacherVal_pow_four]; norm_num

/-- Infinite product Rademacher probability measure on `(ℤ × Fin r) → Bool`. -/
noncomputable def rademacherMeasure (r : ℕ) : Measure ((ℤ × Fin r) → Bool) :=
  Measure.infinitePi (fun _ : ℤ × Fin r ↦ μBool)

scoped instance instIsProbabilityMeasureRademacherMeasure (r : ℕ) :
    IsProbabilityMeasure (rademacherMeasure r) := by
  rw [rademacherMeasure]; infer_instance

/-- Coordinate Rademacher array $z_{t,j}(\omega) = \pm 1$ on `(ℤ × Fin r) → Bool`. -/
def rademacherArray (r : ℕ) (t : ℤ) (j : Fin r) (ω : (ℤ × Fin r) → Bool) : ℝ :=
  rademacherVal (ω (t, j))

/-- Definitional unfolding of `rademacherArray`. -/
theorem rademacherArray_def (r : ℕ) (t : ℤ) (j : Fin r) (ω : (ℤ × Fin r) → Bool) :
    rademacherArray r t j ω = rademacherVal (ω (t, j)) := by rfl

@[simp]
theorem rademacherArray_sq (r : ℕ) (t : ℤ) (j : Fin r) (ω : (ℤ × Fin r) → Bool) :
    (rademacherArray r t j ω) ^ 2 = 1 := rademacherVal_sq (ω (t, j))

@[simp]
theorem rademacherArray_pow_four (r : ℕ) (t : ℤ) (j : Fin r) (ω : (ℤ × Fin r) → Bool) :
    (rademacherArray r t j ω) ^ 4 = 1 := rademacherVal_pow_four (ω (t, j))

/-- The infinite product Rademacher array is a genuine i.i.d. standardized innovation array with
fourth-moment bound $M_4 = 1$. -/
theorem isIidStdInnovation_rademacherArray (r : ℕ) :
    IsIidStdInnovation (rademacherMeasure r) 1 (rademacherArray r) := by
  have hmeas_val : Measurable rademacherVal := Measurable.of_discrete
  have hmp (p : ℤ × Fin r) : MeasurePreserving (Function.eval p) (rademacherMeasure r) μBool :=
    measurePreserving_eval_infinitePi (fun _ : ℤ × Fin r ↦ μBool) p
  have hmeas_arr (t : ℤ) (j : Fin r) : Measurable (rademacherArray r t j) :=
    hmeas_val.comp (measurable_pi_apply (t, j))
  refine
    { indep := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℤ × Fin r ↦ μBool)
        (X := fun _ ↦ rademacherVal) (fun _ ↦ hmeas_val)
      ident := fun p q ↦
        { aemeasurable_fst := (hmeas_arr p.1 p.2).aemeasurable
          aemeasurable_snd := (hmeas_arr q.1 q.2).aemeasurable
          map_eq := by
            have hmap (u : ℤ × Fin r) :
                (rademacherMeasure r).map (rademacherArray r u.1 u.2) =
                  μBool.map rademacherVal := by
              change (rademacherMeasure r).map (rademacherVal ∘ Function.eval u) = _
              rw [← Measure.map_map hmeas_val (measurable_pi_apply u), (hmp u).map_eq]
            rw [hmap p, hmap q] }
      memLp_four := fun t j ↦ MemLp.of_bound (hmeas_arr t j).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, rademacherArray_def, rademacherVal_def]
          cases ω (t, j) <;> norm_num)
      mean_zero := fun t j ↦ by
        have h_eq : ∫ ω, rademacherArray r t j ω ∂rademacherMeasure r =
            ∫ b, rademacherVal b ∂((rademacherMeasure r).map (Function.eval (t, j))) := by
          rw [integral_map (measurable_pi_apply (t, j)).aemeasurable
            hmeas_val.aestronglyMeasurable]; rfl
        rw [h_eq, (hmp (t, j)).map_eq, integral_rademacherVal]
      sq_mean_one := fun t j ↦ by simp_rw [rademacherArray_sq]; simp
      fourth_moment_le := fun t j ↦ by simp_rw [rademacherArray_pow_four]; simp }

/-- Any square-summable causal filter with $\sum_{q=0}^\infty a_q^2 = 1$ admits a genuine
$L^2(\mu)$-convergent causal linear process `f` by completeness of $L^2(\mu)$. -/
theorem exists_causalLinearProcess_of_summable_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M₄ : ℝ} {z : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) {a : ℕ → ℝ}
    (ha_sum : Summable (fun q ↦ (a q) ^ 2)) (ha_one : ∑' q, (a q) ^ 2 = 1) :
    ∃ f : ℤ → ι → Ω → ℝ, IsCausalLinearProcess μ a z f := by
  have h_exists (t : ℤ) (j : ι) :
      ∃ g : Ω → ℝ, MemLp g 2 μ ∧ Filter.Tendsto
        (fun N : ℕ ↦ ∫ ω, (g ω - ∑ q ∈ Finset.range N, a q * z (t - (q : ℤ)) j ω) ^ 2 ∂μ)
        Filter.atTop (nhds 0) := by
    let S (N : ℕ) (ω : Ω) : ℝ := ∑ q ∈ Finset.range N, a q * z (t - (q : ℤ)) j ω
    have hS_L2 (N : ℕ) : MemLp (S N) 2 μ := memLp_finsetSum _ fun q _ ↦
      ((hz.memLp_four (t - (q : ℤ)) j).mono_exponent (by norm_num)).const_mul (a q)
    let S_Lp (N : ℕ) : Lp ℝ 2 μ := (hS_L2 N).toLp (S N)
    have hdist (u : Lp ℝ 2 μ) (N : ℕ) :
        dist u (S_Lp N) ^ 2 = ∫ ω, ((u : Ω → ℝ) ω - S N ω) ^ 2 ∂μ := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u (S_Lp N), (hS_L2 N).coeFn_toLp] with ω hs hN
      simp only [Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hs ⊢
      rw [hs, hN]
    have h_dist_sq (M N : ℕ) (hMN : M ≤ N) :
        dist (S_Lp N) (S_Lp M) ^ 2 = ∑ q ∈ Finset.Ico M N, (a q) ^ 2 := by
      rw [hdist (S_Lp N) M]
      have h_eq : (fun ω ↦ ((S_Lp N : Ω → ℝ) ω - S M ω) ^ 2) =ᵐ[μ]
          fun ω ↦ (∑ q ∈ Finset.Ico M N, a q * z (t - (q : ℤ)) j ω) ^ 2 := by
        filter_upwards [(hS_L2 N).coeFn_toLp] with ω hN
        rw [hN]; dsimp [S]; rw [← Finset.sum_range_add_sum_Ico _ hMN, add_sub_cancel_left]
      rw [integral_congr_ae h_eq]; simp_rw [sq]
      exact integral_sum_mul_sum_eq (Finset.Ico M N) a a
        (hz.indep.precomp (g := fun q : ℕ ↦ (t - (q : ℤ), j)) fun _ _ h ↦ by
          have := Prod.mk.inj h; omega)
        (fun q _ ↦ (hz.memLp_four _ j).mono_exponent (by norm_num))
        (fun q _ ↦ hz.mean_zero _ j) (fun q _ ↦ hz.sq_mean_one _ j)
    have h_cauchy : CauchySeq S_Lp := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp
        ha_sum.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨K, fun M hMK N hNK ↦ ?_⟩
      wlog hMN : M ≤ N generalizing M N
      · rw [dist_comm]; exact this N hNK M hMK (le_of_not_ge hMN)
      have h1 := hK N hNK M hMK
      rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico (fun q ↦ (a q) ^ 2) hMN,
        add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← h_dist_sq M N hMN, dist_comm] at h1
      nlinarith [dist_nonneg (x := S_Lp M) (y := S_Lp N)]
    obtain ⟨g_Lp, hg_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
    refine ⟨(g_Lp : Ω → ℝ), Lp.memLp g_Lp, ?_⟩
    simpa only [dist_comm, zero_pow two_ne_zero, hdist g_Lp] using
      (tendsto_iff_dist_tendsto_zero.mp hg_lim).pow 2
  choose f hf_mem hf_tend using h_exists
  exact ⟨f, ⟨ha_sum, ha_one, hf_mem, hf_tend⟩⟩

/-! ### Section 2: Orthonormal Two-Column Basis, Dirac Filter, and Erratum 1 Counterexample -/

/-- Two-column standard-basis matrix in $\mathbb{R}^{d \times 2}$ selecting rows `c₀` and `c₁`.
-/
def basisMat (d c₀ c₁ : ℕ) : Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = 0 then (if i.1 = c₀ then 1 else 0) else (if i.1 = c₁ then 1 else 0)

/-- Entrywise evaluation of `basisMat`. -/
@[simp]
theorem basisMat_apply (d c₀ c₁ : ℕ) (i : Fin d) (j : Fin 2) :
    basisMat d c₀ c₁ i j =
      if j.1 = 0 then (if i.1 = c₀ then 1 else 0) else (if i.1 = c₁ then 1 else 0) := by rfl

/-- When $c_0 \ne c_1 < d$, the columns of `basisMat d c₀ c₁` are orthonormal. -/
theorem basisMat_ortho {d c₀ c₁ : ℕ} (hc₀ : c₀ < d) (hc₁ : c₁ < d) (hne : c₀ ≠ c₁) :
    (basisMat d c₀ c₁)ᵀ * basisMat d c₀ c₁ = 1 := by
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases j <;> fin_cases k
  · rw [Finset.sum_eq_single ⟨c₀, hc₀⟩]
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.transpose_apply, basisMat_apply,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, mul_one]
    · intro i _ hi
      have hne' : i.1 ≠ c₀ := fun h ↦ hi (Fin.ext h)
      simp only [Fin.zero_eta, Fin.isValue, Matrix.transpose_apply, basisMat_apply,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, hne', mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun i _ ↦ by dsimp [basisMat]; split_ifs <;> simp_all
  · exact Finset.sum_eq_zero fun i _ ↦ by dsimp [basisMat]; split_ifs <;> simp_all
  · rw [Finset.sum_eq_single ⟨c₁, hc₁⟩]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.transpose_apply, basisMat_apply,
        Fin.coe_ofNat_eq_mod, Nat.mod_succ, one_ne_zero, ↓reduceIte, mul_one]
    · intro i _ hi
      have hne' : i.1 ≠ c₁ := fun h ↦ hi (Fin.ext h)
      simp only [Fin.mk_one, Fin.isValue, Matrix.transpose_apply, basisMat_apply,
        Fin.coe_ofNat_eq_mod, Nat.mod_succ, one_ne_zero, ↓reduceIte, hne', mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Unit-impulse Dirac causal filter $a_0 = 1$, $a_q = 0$ for $q \ge 1$. -/
def erratum1Filter (q : ℕ) : ℝ := if q = 0 then 1 else 0

/-- Definitional unfolding of `erratum1Filter`. -/
theorem erratum1Filter_def (q : ℕ) : erratum1Filter q = if q = 0 then 1 else 0 := by rfl

/-- Any i.i.d. standardized innovation array is a causal linear process under the unit-impulse
Dirac filter `erratum1Filter`. -/
theorem isCausalLinearProcess_diracFilter {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M₄ : ℝ} {z : ℤ → ι → Ω → ℝ}
    (hz : IsIidStdInnovation μ M₄ z) :
    IsCausalLinearProcess μ erratum1Filter z z := by
  have hsq : (fun q : ℕ ↦ (erratum1Filter q) ^ 2) = fun q ↦ if q = 0 then (1 : ℝ) else 0 := by
    ext q; rw [erratum1Filter_def]; split_ifs <;> norm_num
  refine
    { summable_sq := by
        rw [hsq]
        exact summable_of_ne_finset_zero (s := {0}) fun q hq ↦
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.notMem_singleton.mp hq)
      tsum_sq_eq_one := by
        rw [hsq, tsum_eq_single 0 fun q hq ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hq]; simp
      memLp_two := fun t j ↦ (hz.memLp_four t j).mono_exponent (by norm_num)
      l2_tendsto := fun t j ↦ by
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
        have hsum (ω : Ω) :
            ∑ q ∈ Finset.range N, erratum1Filter q * z (t - (q : ℤ)) j ω = z t j ω := by
          rw [Finset.sum_eq_single 0]
          · simp [erratum1Filter_def]
          · intro q _ hq0; simp [erratum1Filter_def, hq0]
          · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
        simp [hsum] }

private def erratum1D (n : ℕ) : ℕ := n + 4
private def erratum1T (n : ℕ) : ℕ := n + 1
private def erratum1Alpha : Fin 2 → ℝ := fun _ ↦ 1
private def erratum1C : Fin 2 → ℝ := fun _ ↦ 1

private def erratum1Q (n : ℕ) : Matrix (Fin (erratum1D n)) (Fin 2) ℝ :=
  basisMat (erratum1D n) 0 1

private noncomputable def erratum1A (n : ℕ) : Matrix (Fin (erratum1D n)) (Fin 2) ℝ :=
  erratum1Q n * diagSqrt (fun j ↦ erratum1C j * (erratum1D n : ℝ) ^ (erratum1Alpha j))

private def erratum1QHat (n : ℕ) (_ : (ℤ × Fin 2) → Bool) :
    Matrix (Fin (erratum1D n)) (Fin 2) ℝ :=
  basisMat (erratum1D n) 2 1

private noncomputable def erratum1E (n : ℕ) (_ : (ℤ × Fin 2) → Bool) :
    Matrix (Fin (erratum1T n)) (Fin (erratum1D n)) ℝ :=
  Matrix.of fun _ i ↦ if i.1 = 2 then (erratum1D n : ℝ) ^ (- (1 / 2 : ℝ)) else 0

private theorem erratum1Q_ortho (n : ℕ) : (erratum1Q n)ᵀ * erratum1Q n = 1 :=
  basisMat_ortho (by dsimp [erratum1D]; omega) (by dsimp [erratum1D]; omega) (by omega)

private theorem erratum1QHat_ortho (n : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    (erratum1QHat n ω)ᵀ * erratum1QHat n ω = 1 :=
  basisMat_ortho (by dsimp [erratum1D]; omega) (by dsimp [erratum1D]; omega) (by omega)

private theorem erratum1V1 :
    VectorAssumptionV1 erratum1D erratum1Alpha erratum1C erratum1A erratum1Q :=
  { hd_gt_one := fun n ↦ by dsimp [erratum1D]; omega
    hα_pos := fun _ ↦ zero_lt_one
    hα_le_one := fun _ ↦ le_rfl
    hα_antitone := fun _ _ _ ↦ le_rfl
    hC_pos := fun _ ↦ zero_lt_one
    hQ_ortho := erratum1Q_ortho
    hA_eq := fun _ ↦ rfl }

private theorem erratum1E_cov_entry (n : ℕ) (ω : (ℤ × Fin 2) → Bool) (i k : Fin (erratum1D n)) :
    ((1 / (erratum1T n : ℝ)) • ((erratum1E n ω)ᵀ * erratum1E n ω)) i k =
      if i.1 = 2 ∧ k.1 = 2 then (erratum1D n : ℝ)⁻¹ else 0 := by
  have hd_pos : (0 : ℝ) < (erratum1D n : ℝ) := by dsimp [erratum1D]; positivity
  have hT_pos : (0 : ℝ) < (erratum1T n : ℝ) := by dsimp [erratum1T]; positivity
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    erratum1E, Matrix.of_apply]
  by_cases hi : i.1 = 2 <;> by_cases hk : k.1 = 2
  · simp only [hi, hk, ↓reduceIte, one_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, and_self]
    rw [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul, ← Real.rpow_add hd_pos]
    norm_num; exact Real.rpow_neg_one _
  · simp [hi, hk]
  · simp [hi, hk]
  · simp [hi, hk]

private theorem erratum1V3 :
    VectorAssumptionV3 (rademacherMeasure 2) erratum1D erratum1T erratum1E := by
  rw [vectorAssumptionV3_iff]
  refine isBigOInProb_of_bdd zero_le_one (Filter.Eventually.of_forall fun n ω ↦ ?_)
  have hd_pos : (0 : ℝ) < (erratum1D n : ℝ) := by dsimp [erratum1D]; positivity
  have hd_ge : (1 : ℝ) ≤ (erratum1D n : ℝ) := by
    dsimp [erratum1D]; exact_mod_cast (by omega : 1 ≤ n + 4)
  let i₂ : Fin (erratum1D n) := ⟨2, by dsimp [erratum1D]; omega⟩
  have hnorm : ‖(1 / (erratum1T n : ℝ)) • ((erratum1E n ω)ᵀ * erratum1E n ω)‖ ≤ 1 := by
    refine (l2_opNorm_le_sum_abs _).trans ?_
    rw [Finset.sum_eq_single i₂, Finset.sum_eq_single i₂]
    · rw [erratum1E_cov_entry, ite_eq_left ⟨rfl, rfl⟩, abs_of_pos (inv_pos.mpr hd_pos)]
      exact inv_le_one_of_one_le₀ hd_ge
    · intro k _ hk
      rw [erratum1E_cov_entry, ite_eq_right (fun h ↦ hk (Fin.ext h.2)), abs_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₂) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [erratum1E_cov_entry, ite_eq_right (fun h ↦ hi (Fin.ext h.1)), abs_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₂) h
  rw [abs_of_nonneg (norm_nonneg _), one_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (erratum1D n : ℝ) / (erratum1T n : ℝ))]
  linarith [show (0 : ℝ) ≤ (erratum1D n : ℝ) / (erratum1T n : ℝ) by positivity]

private theorem erratum1T_tendsto :
    Filter.Tendsto (fun n ↦ (erratum1T n : ℝ)) Filter.atTop Filter.atTop :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl

/-- Concrete `VectorFactorModelSeq` counterexample demonstrating that Theorem 1 fails under
$O_{\mathbb{P}}$ Assumption `(V4)` without a lower-tail positivity guard on
$(\hat{\mathbf{S}}_n)_{jj}$. -/
noncomputable def erratum1Model :
    VectorFactorModelSeq ((ℤ × Fin 2) → Bool) (rademacherMeasure 2) 2 :=
  VectorFactorModelSeq.ofCausal (by norm_num : 0 < 2) (fun n ↦ by dsimp [erratum1T]; omega)
    erratum1T_tendsto erratum1V1 (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_diracFilter (isIidStdInnovation_rademacherArray 2))
    erratum1V3 erratum1QHat_ortho

/-- `erratum1Model` satisfies Assumption `(V4)`. -/
theorem erratum1Model_hasVectorV4 : HasVectorV4 erratum1Model := by
  refine HasVectorV4.of_causal_assumption (by norm_num : 0 < 2)
    (fun n ↦ by dsimp [erratum1T]; omega) erratum1T_tendsto erratum1V1
    (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_diracFilter (isIidStdInnovation_rademacherArray 2))
    erratum1V3 ⟨erratum1QHat_ortho, ?_⟩
  rw [isBigOInProb_iff]; intro ε hε
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hemp : {ω | 4 * |(erratum1D n : ℝ) ^ (erratum1Alpha (vecWeakIdx (by norm_num : 0 < 2)) -
      erratum1Alpha (vecStrongIdx (by norm_num : 0 < 2)))| <
      |‖erratum1QHat n ω - erratum1Q n‖|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have h1 : ∀ j : Fin 2, erratum1Alpha j = 1 := fun _ ↦ rfl
    rw [h1, h1, sub_self, Real.rpow_zero, abs_one, mul_one, abs_of_nonneg (norm_nonneg _)]
    have ⟨hQh, _⟩ := l2_opNorm_of_orthonormalCols (erratum1QHat_ortho n ω)
    have ⟨hQ, _⟩ := l2_opNorm_of_orthonormalCols (erratum1Q_ortho n)
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hemp, measureReal_empty]; exact hε.le

/-- `erratum1Model` satisfies Assumption `(V5)`. -/
theorem erratum1Model_hasVectorV5 : HasVectorV5 erratum1Model := by
  refine HasVectorV5.of_causal_assumption (by norm_num : 0 < 2)
    (fun n ↦ by dsimp [erratum1T]; omega) erratum1T_tendsto erratum1V1
    (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_diracFilter (isIidStdInnovation_rademacherArray 2))
    erratum1V3 erratum1QHat_ortho ⟨fun n ↦ by dsimp [erratum1T]; omega, by norm_num [erratum1Alpha],
      1, zero_le_one, fun n ↦ ?_⟩
  norm_num [erratum1Alpha, Real.rpow_zero]
  exact inv_le_one_of_one_le₀ (by dsimp [erratum1T]; exact_mod_cast (by omega : 1 ≤ n + 1))

/-- Exact projected variance entry $(\hat{\mathbf{S}}_n)_{00} = d_n^{-1}$ in `erratum1Model`. -/
theorem erratum1Model_projS_eq (n : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    erratum1Model.projS n ω 0 0 = (erratum1Model.d n : ℝ)⁻¹ := by
  rw [VectorFactorModelSeq.projS_def, VectorFactorModelSeq.obsX_def,
    VectorFactorModelSeq.loadingA_def, vectorProjectedCov_eq_add]
  have hQ0 (k : Fin 2) : ((erratum1Model.Q_hat n ω)ᵀ * erratum1Model.Q n ω) 0 k = 0 := by
    change ((erratum1QHat n ω)ᵀ * erratum1Q n) 0 k = 0
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    fin_cases k <;> dsimp [erratum1QHat, erratum1Q, basisMat] <;> split_ifs <;> simp_all
  have hQ0' (k : Fin 2) : ((erratum1Model.Q n ω)ᵀ * erratum1Model.Q_hat n ω) k 0 = 0 := by
    simpa [Matrix.mul_apply, mul_comm] using hQ0 k
  have hS11_0 : vectorS11 (erratum1Model.Q_hat n ω) (erratum1Model.Q n ω)
      (erratum1Model.dDiag n) (erratum1Model.F n ω) 0 0 = 0 := by
    rw [vectorS11_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hQ0 k, zero_mul]
  have hS12_0 : vectorS12 (erratum1Model.Q_hat n ω) (erratum1Model.Q n ω)
      (erratum1Model.dDiag n) (erratum1Model.F n ω) (erratum1Model.E n ω) 0 0 = 0 := by
    rw [vectorS12_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hQ0 k, zero_mul]
  have hS21_0 : vectorS21 (erratum1Model.Q_hat n ω) (erratum1Model.Q n ω)
      (erratum1Model.dDiag n) (erratum1Model.F n ω) (erratum1Model.E n ω) 0 0 = 0 := by
    rw [vectorS21_def, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hQ0' k, mul_zero]
  have hS22_0 : vectorS22 (erratum1Model.Q_hat n ω) (erratum1Model.E n ω) 0 0 =
      (erratum1Model.d n : ℝ)⁻¹ := by
    rw [vectorS22_def, Matrix.mul_apply]
    change ∑ x : Fin (erratum1D n), ((erratum1QHat n ω)ᵀ * ((1 / (erratum1T n : ℝ)) •
        ((erratum1E n ω)ᵀ * erratum1E n ω))) 0 x * erratum1QHat n ω x 0 = (erratum1D n : ℝ)⁻¹
    let i₂ : Fin (erratum1D n) := ⟨2, by dsimp [erratum1D]; omega⟩
    rw [Finset.sum_eq_single i₂]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i₂]
      · simp only [Matrix.transpose_apply, erratum1QHat, basisMat, Matrix.of_apply, i₂,
          Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, one_mul, mul_one]
        rw [erratum1E_cov_entry, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
      · intro y _ hy; simp [erratum1QHat, basisMat, show y.1 ≠ 2 from fun h ↦ hy (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ i₂) h
    · intro x _ hx; simp [erratum1QHat, basisMat, show x.1 ≠ 2 from fun h ↦ hx (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ i₂) h
  simp only [Matrix.add_apply, hS11_0, hS12_0, hS21_0, hS22_0, zero_add]

/-- Strict positivity $(\hat{\mathbf{S}}_n)_{00} > 0$ holds everywhere in `erratum1Model`. -/
theorem erratum1Model_projS_pos (n : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    0 < erratum1Model.projS n ω 0 0 := by
  rw [erratum1Model_projS_eq]
  exact inv_pos.mpr (by exact_mod_cast zero_lt_one.trans (erratum1Model.hd_gt_one n))

/-- The estimated factor strength satisfies $\hat{\alpha}_{n,0} = -1$ everywhere in
`erratum1Model`. -/
theorem erratum1Model_estAlpha_eq (n : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    erratum1Model.estAlpha n ω 0 = -1 := by
  rw [VectorFactorModelSeq.estAlpha_def, vectorEstStrength_def, erratum1Model_projS_eq,
    Real.log_inv, neg_div,
    div_self (Real.log_pos (by exact_mod_cast erratum1Model.hd_gt_one n)).ne']

/-- **Erratum 1 counterexample**: Under `(V1)`--`(V5)` and strict positivity
$(\hat{\mathbf{S}}_n)_{00} > 0$ without the lower-tail guard
$d_n^{\alpha_j} / (\hat{\mathbf{S}}_n)_{jj} = O_{\mathbb{P}}(1)$, Theorem 1 fails. -/
theorem thm_vector_v4_without_lower_guard_counterexample :
    ¬ IsBigOInProb (rademacherMeasure 2)
      (fun n ω ↦ |erratum1Model.estAlpha n ω 0 - erratum1Model.α 0|)
      (fun n ↦ 1 / Real.log (erratum1Model.d n : ℝ)) := by
  intro hbig
  obtain ⟨M, hM, hMe⟩ := (isBigOInProb_iff _ _ _).mp hbig (1 / 2) (by norm_num)
  have hlog_top : Filter.Tendsto (fun n ↦ Real.log (erratum1Model.d n : ℝ))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp <|
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)).congr fun _ ↦ rfl
  have h_small : ∀ᶠ n in Filter.atTop, M * |1 / Real.log (erratum1Model.d n : ℝ)| < 2 :=
    ((tendsto_const_nhds.div_atTop hlog_top).abs.const_mul M).eventually
      (gt_mem_nhds (by rw [abs_zero, mul_zero]; norm_num : M * |0| < 2))
  obtain ⟨n, hn1, hn2⟩ := (hMe.and h_small).exists
  have hα0 : erratum1Model.α 0 = 1 := rfl
  have huniv : {ω : (ℤ × Fin 2) → Bool |
      M * |1 / Real.log (erratum1Model.d n : ℝ)| <
        |(|erratum1Model.estAlpha n ω 0 - erratum1Model.α 0|)|} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, abs_abs]
    rw [erratum1Model_estAlpha_eq, hα0]; norm_num; simpa [one_div] using hn2
  rw [huniv, probReal_univ] at hn1; norm_num at hn1

end Papers.arxiv_2405_07294

end
