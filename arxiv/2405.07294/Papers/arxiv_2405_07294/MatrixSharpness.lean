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

public import Papers.arxiv_2405_07294.CausalSharpness
public import Papers.arxiv_2405_07294.MatrixConsistency

/-!
# Matrix Rate Sharpness (Erratum 4), Simulation/Empirical Sections, and Joint Witnesses

This module formalizes:
1. **Erratum 4 (`main.tex` lines 629--630)**: a concrete causal `MatrixFactorModelSeq`
   (`erratum4Model`) satisfying `(M1)`--`(M5)` and `(IC)` with $\alpha_{k,1} = 3/4 < 1$ and
   $\alpha_{k,2} = 7/16$, where the paper's `matrixRateC1` and `matrixRateC2` diverge to
   $+\infty$ (`thm_matrix_rateC_not_tendsto_zero`) while `matrixSharpRateC1` and
   `matrixSharpRateC2` still vanish unconditionally.
2. **Sections 3.1, 4.1, and 4.3 (`main.tex` lines 546, 549, 656--674, 962--994)**: simulation
   exponent identity $\alpha_j = 1 - 2\zeta_j$, Settings (I) and (II), `(IC)` equal-dimension
   trace symmetry, and NYC taxi traffic strength properties.
3. **Non-degenerate joint intended-domain witnesses**: nontrivial causal 2-tap MA(1) Rademacher
   factor models with nonzero noise and nonzero planar-rotation loading error ($\hat{\mathbf{Q}}
   \ne \mathbf{Q}$) jointly instantiating Theorems 1 and 2 (`vectorWitnessModel_thm1_and_thm2`)
   and Theorem 3 Parts 1 and 2 (`matrixWitnessModel_thm3`).

## Main declarations

* `Papers.«arxiv-2405.07294».twoTapFilter`, `Papers.«arxiv-2405.07294».twoTapProcess`,
  `Papers.«arxiv-2405.07294».isCausalLinearProcess_twoTapProcess`,
  `Papers.«arxiv-2405.07294».rotBasisMat`,
  `Papers.«arxiv-2405.07294».rademacherArrayProd22`: reusable short-memory causal MA(1) filter,
  orthonormal planar rotation matrices, and 4-factor Rademacher arrays.
* `Papers.«arxiv-2405.07294».erratum4Model`,
  `Papers.«arxiv-2405.07294».thm_matrix_rateC_not_tendsto_zero`: Erratum 4 counterexample to
  $c_{k,j} = o(1)$ in `main.tex` lines 629--630.
* `Papers.«arxiv-2405.07294».sim_loading_col_norm_exp`,
  `Papers.«arxiv-2405.07294».sim_settings_strength_values`,
  `Papers.«arxiv-2405.07294».holdsIdentifiabilityCondition_trace_eq_of_eq_dims`,
  `Papers.«arxiv-2405.07294».realizedFactorStrength_gt_one_of_C_gt_one`,
  `Papers.«arxiv-2405.07294».nyc_taxi_strength_analysis`: Section 3.1, 4.1, and 4.3 results.
* `Papers.«arxiv-2405.07294».vectorWitnessModel`,
  `Papers.«arxiv-2405.07294».vectorWitnessModel_thm1_and_thm2`,
  `Papers.«arxiv-2405.07294».vectorWitnessModel_thm1_of_V4`,
  `Papers.«arxiv-2405.07294».matrixWitnessModel`,
  `Papers.«arxiv-2405.07294».matrixWitnessModel_thm3`:
  non-degenerate intended-domain witnesses.

## Source correspondence

* Section 3.1 (`main.tex` lines 546, 549), Section 3.2 (`main.tex` lines 629--630), Section 4.1
  (`main.tex` lines 656--674), and Section 4.3 (`main.tex` lines 962--994, `table_nyc`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Reusable 2-Tap Causal MA(1) Filter, 4-Factor Array, and Planar Rotations -/

/-- Two-tap MA(1) unit-$\ell^2$ causal filter $a_0 = \sqrt{3}/2$, $a_1 = 1/2$, $a_q = 0$
for $q \ge 2$. -/
noncomputable def twoTapFilter (q : ℕ) : ℝ :=
  if q = 0 then Real.sqrt 3 / 2 else if q = 1 then 1 / 2 else 0

/-- Definitional unfolding of `twoTapFilter`. -/
theorem twoTapFilter_def (q : ℕ) :
    twoTapFilter q = if q = 0 then Real.sqrt 3 / 2 else if q = 1 then 1 / 2 else 0 := by rfl

/-- Explicit two-tap MA(1) causal linear process $f_{t,j} = (\sqrt{3}/2) z_{t,j} + (1/2)
z_{t-1,j}$. -/
noncomputable def twoTapProcess {Ω ι : Type*} (z : ℤ → ι → Ω → ℝ)
    (t : ℤ) (j : ι) (ω : Ω) : ℝ :=
  (Real.sqrt 3 / 2) * z t j ω + (1 / 2) * z (t - 1) j ω

/-- Definitional unfolding of `twoTapProcess`. -/
theorem twoTapProcess_def {Ω ι : Type*} (z : ℤ → ι → Ω → ℝ) (t : ℤ) (j : ι) (ω : Ω) :
    twoTapProcess z t j ω = (Real.sqrt 3 / 2) * z t j ω + (1 / 2) * z (t - 1) j ω := by rfl

theorem summable_sq_twoTapFilter : Summable (fun q : ℕ ↦ (twoTapFilter q) ^ 2) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun q hq ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  rw [twoTapFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq.1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hq.2, zero_pow two_ne_zero]

theorem tsum_sq_twoTapFilter : ∑' q : ℕ, (twoTapFilter q) ^ 2 = 1 := by
  rw [tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair (by omega), twoTapFilter_def, twoTapFilter_def]
    simp only [↓reduceIte, one_ne_zero]; norm_num [div_pow]
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [twoTapFilter_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hq.2, zero_pow two_ne_zero]

/-- For lags $h \ge 2$, the MA(1) autocovariance $\gamma_a(h)$ vanishes identically. -/
theorem linearFilterAutocov_twoTapFilter_eq_zero {h : ℕ} (hh : 2 ≤ h) :
    linearFilterAutocov twoTapFilter h = 0 := by
  rw [linearFilterAutocov_def]
  have hzero (q : ℕ) : twoTapFilter q * twoTapFilter (q + h) = 0 := by
    have h1 : q + h ≠ 0 := by omega
    have h2 : q + h ≠ 1 := by omega
    rw [twoTapFilter_def (q + h), ite_eq_right h1, ite_eq_right h2, mul_zero]
  simp_rw [hzero]
  exact tsum_zero

theorem summable_sq_linearFilterAutocov_twoTapFilter :
    Summable (fun h : ℕ ↦ (linearFilterAutocov twoTapFilter h) ^ 2) := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun h hh ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
  rw [linearFilterAutocov_twoTapFilter_eq_zero (by omega), zero_pow two_ne_zero]

/-- `twoTapProcess z` is a genuine $L^2(\mu)$-convergent causal linear process under
`twoTapFilter`. -/
theorem isCausalLinearProcess_twoTapProcess {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M₄ : ℝ} {z : ℤ → ι → Ω → ℝ} (hz : IsIidStdInnovation μ M₄ z) :
    IsCausalLinearProcess μ twoTapFilter z (twoTapProcess z) := by
  refine
    { summable_sq := summable_sq_twoTapFilter
      tsum_sq_eq_one := tsum_sq_twoTapFilter
      memLp_two := fun t j ↦
        (((hz.memLp_four t j).mono_exponent (by norm_num)).const_mul _).add
          (((hz.memLp_four (t - 1) j).mono_exponent (by norm_num)).const_mul _)
      l2_tendsto := fun t j ↦ by
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
        have hsum (ω : Ω) :
            ∑ q ∈ Finset.range N, twoTapFilter q * z (t - (q : ℤ)) j ω =
              twoTapProcess z t j ω := by
          rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_succ, Finset.sum_range_one]
          have h0 : ∑ q ∈ Finset.Ico 2 N, twoTapFilter q * z (t - (q : ℤ)) j ω = 0 :=
            Finset.sum_eq_zero fun q hq ↦ by
              have hq2 := (Finset.mem_Ico.mp hq).1
              rw [twoTapFilter_def, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
          rw [h0, add_zero, twoTapFilter_def, twoTapFilter_def, twoTapProcess_def]
          simp
        simp [hsum] }

/-- Pointwise lower and upper magnitude bounds $1/4 \le |f_{t,j}(\omega)| \le 3/2$ whenever the
innovations satisfy $z_{s,j}(\omega) = \pm 1$. -/
theorem twoTapProcess_pm_one_abs_bounds {Ω ι : Type*} {z : ℤ → ι → Ω → ℝ}
    (hz : ∀ t j ω, z t j ω = 1 ∨ z t j ω = -1) (t : ℤ) (j : ι) (ω : Ω) :
    (1 / 4 : ℝ) ≤ |twoTapProcess z t j ω| ∧ |twoTapProcess z t j ω| ≤ 3 / 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlt : 3 / 2 < Real.sqrt 3 := by nlinarith
  have hgt : Real.sqrt 3 < 2 := by nlinarith
  rw [twoTapProcess_def]
  rcases hz t j ω with h1 | h1 <;> rcases hz (t - 1) j ω with h2 | h2 <;>
    rw [h1, h2] <;> simp only [mul_one, mul_neg]
  · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩

/-- $2 \times 2$ product-indexed Rademacher innovation array on `rademacherMeasure 4`. -/
def rademacherArrayProd22 (t : ℤ) (p : Fin 2 × Fin 2) (ω : (ℤ × Fin 4) → Bool) : ℝ :=
  rademacherArray 4 t (finProdFinEquiv p) ω

/-- Definitional unfolding of `rademacherArrayProd22`. -/
theorem rademacherArrayProd22_def (t : ℤ) (p : Fin 2 × Fin 2) (ω : (ℤ × Fin 4) → Bool) :
    rademacherArrayProd22 t p ω = rademacherArray 4 t (finProdFinEquiv p) ω := by rfl

theorem rademacherArrayProd22_pm_one (t : ℤ) (p : Fin 2 × Fin 2) (ω : (ℤ × Fin 4) → Bool) :
    rademacherArrayProd22 t p ω = 1 ∨ rademacherArrayProd22 t p ω = -1 := by
  rw [rademacherArrayProd22_def, rademacherArray_def, rademacherVal_def]
  cases ω (t, finProdFinEquiv p) <;> simp

theorem rademacherArray_pm_one (r : ℕ) (t : ℤ) (j : Fin r) (ω : (ℤ × Fin r) → Bool) :
    rademacherArray r t j ω = 1 ∨ rademacherArray r t j ω = -1 := by
  rw [rademacherArray_def, rademacherVal_def]
  cases ω (t, j) <;> simp

theorem isIidStdInnovation_rademacherArrayProd22 :
    IsIidStdInnovation (rademacherMeasure 4) 1 rademacherArrayProd22 := by
  have hz := isIidStdInnovation_rademacherArray 4
  refine
    { indep := hz.indep.precomp (g := fun u : ℤ × (Fin 2 × Fin 2) ↦ (u.1, finProdFinEquiv u.2))
        fun u₁ u₂ h ↦ by
          have h1 := Prod.mk.inj h
          exact Prod.ext h1.1 (finProdFinEquiv.injective h1.2)
      ident := fun p q ↦ hz.ident (p.1, finProdFinEquiv p.2) (q.1, finProdFinEquiv q.2)
      memLp_four := fun t p ↦ hz.memLp_four t (finProdFinEquiv p)
      mean_zero := fun t p ↦ hz.mean_zero t (finProdFinEquiv p)
      sq_mean_one := fun t p ↦ hz.sq_mean_one t (finProdFinEquiv p)
      fourth_moment_le := fun t p ↦ hz.fourth_moment_le t (finProdFinEquiv p) }

/-- Orthonormal two-column planar rotation matrix supported on rows `{0, 1}` with sine parameter
`s` ($|s| \le 1$). At $s = 0$ this coincides with `basisMat d 0 1`. -/
noncomputable def rotBasisMat (d : ℕ) (s : ℝ) : Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then Real.sqrt (1 - s ^ 2) else -s)
    else if i.1 = 1 then (if j.1 = 0 then s else Real.sqrt (1 - s ^ 2))
    else 0

/-- Entrywise evaluation of `rotBasisMat`. -/
@[simp]
theorem rotBasisMat_apply (d : ℕ) (s : ℝ) (i : Fin d) (j : Fin 2) :
    rotBasisMat d s i j =
      if i.1 = 0 then (if j.1 = 0 then Real.sqrt (1 - s ^ 2) else -s)
      else if i.1 = 1 then (if j.1 = 0 then s else Real.sqrt (1 - s ^ 2))
      else 0 := by rfl

theorem rotBasisMat_ortho {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : s ^ 2 ≤ 1) :
    (rotBasisMat d s)ᵀ * rotBasisMat d s = 1 := by
  have h1s : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs
  have hsum (f : Fin d → ℝ) (hf : ∀ i : Fin d, i.1 ≠ 0 → i.1 ≠ 1 → f i = 0) :
      ∑ i : Fin d, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)
      (fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hf i (fun h ↦ hi.1 (Fin.ext h)) (fun h ↦ hi.2 (Fin.ext h))),
      Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases j <;> fin_cases k <;>
    rw [hsum _ (fun i hi0 hi1 ↦ by simp [rotBasisMat_apply, hi0, hi1])] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.transpose_apply, rotBasisMat_apply,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, one_ne_zero, ↓reduceIte, ← sq,
      Real.sq_sqrt h1s] <;>
    (try rw [ite_eq_right (by decide)]) <;>
    ring

theorem rotBasisMat_ne_basisMat {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : s ≠ 0) :
    rotBasisMat d s ≠ basisMat d 0 1 := by
  intro h
  have h10 := congr_fun (congr_fun h ⟨1, by omega⟩) ⟨0, by omega⟩
  simp only [rotBasisMat_apply, basisMat_apply, Nat.one_ne_zero, ↓reduceIte] at h10
  exact hs h10

theorem l2_opNorm_rotBasisMat_sub_basisMat_le {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    ‖rotBasisMat d s - basisMat d 0 1‖ ≤ 4 * s := by
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hsqrt_le1 : Real.sqrt (1 - s ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
  have h1ms_le : 1 - s ≤ Real.sqrt (1 - s ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hs1 hs0])
  have hc_abs : |Real.sqrt (1 - s ^ 2) - 1| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
  refine (l2_opNorm_le_sum_abs _).trans ?_
  have hsum_rows :
      ∑ i : Fin d, ∑ j : Fin 2, |(rotBasisMat d s - basisMat d 0 1) i j| =
        (∑ j : Fin 2, |(rotBasisMat d s - basisMat d 0 1) ⟨0, by omega⟩ j|) +
          (∑ j : Fin 2, |(rotBasisMat d s - basisMat d 0 1) ⟨1, by omega⟩ j|) := by
    rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)
      (fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
        have hi1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [Matrix.sub_apply, rotBasisMat_apply, basisMat_apply, hi0, hi1]),
      Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  rw [hsum_rows, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, rotBasisMat_apply, basisMat_apply, Fin.val_zero, Fin.val_one,
    Nat.one_ne_zero, Nat.zero_ne_one, ↓reduceIte, sub_zero, abs_of_nonneg hs0]
  have hneg : |-s| = s := by rw [abs_neg, abs_of_nonneg hs0]
  linarith

private theorem rotBasisMat_transpose_mul_basisMat {d : ℕ} (hd : 2 ≤ d) (s : ℝ) :
    (rotBasisMat d s)ᵀ * basisMat d 0 1 =
      Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => Real.sqrt (1 - s ^ 2)
        | 0, 1 => s
        | 1, 0 => -s
        | _, _ => Real.sqrt (1 - s ^ 2) := by
  have hsum (f : Fin d → ℝ) (hf : ∀ i : Fin d, i.1 ≠ 0 → i.1 ≠ 1 → f i = 0) :
      ∑ i : Fin d, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)
      (fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hf i (fun h ↦ hi.1 (Fin.ext h)) (fun h ↦ hi.2 (Fin.ext h))),
      Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  ext i j; rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    rw [hsum _ (fun k hk0 hk1 ↦ by simp [rotBasisMat_apply, hk0, hk1])] <;>
    simp [rotBasisMat_apply, basisMat_apply]

/-! ### Section 2: Erratum 4 Counterexample (`main.tex` lines 629--630) -/

private def erratum4D (n : ℕ) : ℕ := n + 4
private noncomputable def erratum4Alpha : Fin 2 → ℝ := ![3 / 4, 7 / 16]
private def erratum4C : Fin 2 → ℝ := ![1, 1]

private def erratum4Q (n : ℕ) : Matrix (Fin (erratum4D n)) (Fin 2) ℝ :=
  basisMat (erratum4D n) 0 1

private noncomputable def erratum4A (n : ℕ) : Matrix (Fin (erratum4D n)) (Fin 2) ℝ :=
  erratum4Q n * diagSqrt (fun j ↦ erratum4C j * (erratum4D n : ℝ) ^ (erratum4Alpha j))

private theorem erratum4Q_ortho (n : ℕ) : (erratum4Q n)ᵀ * erratum4Q n = 1 :=
  basisMat_ortho (by dsimp [erratum4D]; omega) (by dsimp [erratum4D]; omega) (by omega)

private theorem erratum4M1 :
    MatrixAssumptionM1 erratum4D erratum4D erratum4Alpha erratum4C erratum4Alpha erratum4C
      erratum4A erratum4Q erratum4A erratum4Q := by
  have hV1 : VectorAssumptionV1 erratum4D erratum4Alpha erratum4C erratum4A erratum4Q :=
    { hd_gt_one := fun n ↦ by dsimp [erratum4D]; omega
      hα_pos := fun j ↦ by fin_cases j <;> norm_num [erratum4Alpha]
      hα_le_one := fun j ↦ by fin_cases j <;> norm_num [erratum4Alpha]
      hα_antitone := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [erratum4Alpha]
      hC_pos := fun j ↦ by fin_cases j <;> norm_num [erratum4C]
      hQ_ortho := erratum4Q_ortho
      hA_eq := fun _ ↦ rfl }
  exact ⟨hV1, hV1⟩

private theorem erratum4M3 :
    MatrixAssumptionM3 (rademacherMeasure 4) erratum4D erratum4D erratum4D (fun _ _ _ ↦ 0) := by
  rw [matrixAssumptionM3_iff]
  constructor <;> exact isBigOInProb_of_bdd zero_le_one (Filter.Eventually.of_forall fun _ _ ↦ by
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Finset.sum_const_zero, smul_zero,
      norm_zero, abs_zero]; positivity)

private theorem erratum4D_tendsto :
    Filter.Tendsto (fun n ↦ (erratum4D n : ℝ)) Filter.atTop Filter.atTop :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)).congr fun _ ↦ rfl

/-- Concrete causal `MatrixFactorModelSeq` satisfying `(M1)`--`(M5)` and `(IC)` with
$\alpha_{k,1} = 3/4 < 1$ and $\alpha_{k,2} = 7/16$, refuting $c_{k,j} = o(1)$ in `main.tex`
lines 629--630. -/
noncomputable def erratum4Model :
    MatrixFactorModelSeq ((ℤ × Fin 4) → Bool) (rademacherMeasure 4) 2 2 :=
  MatrixFactorModelSeq.ofCausal (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    (fun n ↦ by dsimp [erratum4D]; omega) erratum4D_tendsto erratum4M1
    (fun _ ↦ isIidStdInnovation_rademacherArrayProd22)
    (fun _ ↦ isCausalLinearProcess_diracFilter isIidStdInnovation_rademacherArrayProd22)
    erratum4M3 (fun n _ ↦ erratum4Q_ortho n) (fun n _ ↦ erratum4Q_ortho n)

private theorem erratum4Model_i_eq :
    erratum4Model.i1_max = 0 ∧ erratum4Model.i1_min = 1 ∧
      erratum4Model.i2_max = 0 ∧ erratum4Model.i2_min = 1 := by
  have hi0 : vecStrongIdx (by norm_num : 0 < 2) = 0 := by rw [vecStrongIdx_def]; rfl
  have hi1 : vecWeakIdx (by norm_num : 0 < 2) = 1 := by rw [vecWeakIdx_def]; rfl
  exact ⟨hi0, hi1, hi0, hi1⟩

/-- `erratum4Model` satisfies `(IC)`, `(M4)`, and `(M5)`. -/
theorem erratum4Model_assumptions :
    HasMatrixIC erratum4Model ∧ HasMatrixM4 erratum4Model ∧ HasMatrixM5 erratum4Model := by
  have hIC : HasMatrixIC erratum4Model := fun n ↦ by
    rw [holdsIdentifiabilityCondition_iff, Matrix.trace_diagonal, Matrix.trace_diagonal]; rfl
  have hM4 : HasMatrixM4 erratum4Model := by
    refine ⟨?_, ?_⟩ <;> exact isLittleOInProb_of_tendsto_zero (rademacherMeasure 4)
      (g := fun _ ↦ 0) tendsto_const_nhds (Filter.Eventually.of_forall fun n _ ↦ by
        have h0 : erratum4Q n - erratum4Q n = 0 := sub_self _
        change |‖erratum4Q n - erratum4Q n‖| ≤ _
        rw [h0, norm_zero, abs_zero]; simp)
  have hrpow_to_zero {c : ℝ} (hc : c < 0) :
      Filter.Tendsto (fun n ↦ (erratum4D n : ℝ) ^ c) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n ↦ (erratum4D n : ℝ) ^ (- (- c))) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp erratum4D_tendsto)
    simpa only [neg_neg, Function.comp_def] using h0
  have hdiv_to_zero :
      Filter.Tendsto
        (fun n ↦ (erratum4D n : ℝ) / ((erratum4D n : ℝ) ^ (3 / 4 : ℝ) * (erratum4D n : ℝ)))
        Filter.atTop (nhds 0) := by
    have h_eq :
        (fun n ↦ (erratum4D n : ℝ) / ((erratum4D n : ℝ) ^ (3 / 4 : ℝ) * (erratum4D n : ℝ))) =
          fun n ↦ (erratum4D n : ℝ) ^ (- (3 / 4 : ℝ)) := by
      ext n
      have hpos : (0 : ℝ) < (erratum4D n : ℝ) := by dsimp [erratum4D]; positivity
      rw [Real.rpow_neg hpos.le]; field_simp [hpos.ne']
    rw [h_eq]; exact hrpow_to_zero (by norm_num)
  have hcross_to_zero :
      Filter.Tendsto
        (fun n ↦ (erratum4D n : ℝ) ^ (1 - (3 / 4 : ℝ)) / (erratum4D n : ℝ) ^ (7 / 16 : ℝ))
        Filter.atTop (nhds 0) := by
    have h_eq :
        (fun n ↦ (erratum4D n : ℝ) ^ (1 - (3 / 4 : ℝ)) / (erratum4D n : ℝ) ^ (7 / 16 : ℝ)) =
          fun n ↦ (erratum4D n : ℝ) ^ (- (3 / 16 : ℝ)) := by
      ext n
      have hpos : (0 : ℝ) < (erratum4D n : ℝ) := by dsimp [erratum4D]; positivity
      rw [← Real.rpow_sub hpos]; congr 1; norm_num
    rw [h_eq]; exact hrpow_to_zero (by norm_num)
  obtain ⟨hi1M, hi1m, hi2M, hi2m⟩ := erratum4Model_i_eq
  have hd1 : erratum4Model.d1 = erratum4D := rfl
  have hd2 : erratum4Model.d2 = erratum4D := rfl
  have hT : erratum4Model.T = erratum4D := rfl
  have hα1_0 : erratum4Model.α1 0 = 3 / 4 := by rfl
  have hα1_1 : erratum4Model.α1 1 = 7 / 16 := by rfl
  have hα2_0 : erratum4Model.α2 0 = 3 / 4 := by rfl
  have hα2_1 : erratum4Model.α2 1 = 7 / 16 := by rfl
  have hM5 : HasMatrixM5 erratum4Model := by
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [hi1M, hi1m, hi2M, hi2m, hd1, hd2, hT, hα1_0, hα1_1, hα2_0, hα2_1]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      hdiv_to_zero, hdiv_to_zero, hcross_to_zero, hcross_to_zero⟩
  exact ⟨hIC, hM4, hM5⟩

/-- **Erratum 4 (`main.tex` lines 629--630)**: Under `(M1)`--`(M5)` and `(IC)`, `matrixRateC1` and
`matrixRateC2` diverge to $+\infty$ (hence fail $o(1)$) when $\alpha_{k,1} = 3/4 < 1$, whereas
`matrixSharpRateC1` and `matrixSharpRateC2` converge unconditionally to $0$. -/
theorem thm_matrix_rateC_not_tendsto_zero :
    HasMatrixIC erratum4Model ∧ HasMatrixM4 erratum4Model ∧ HasMatrixM5 erratum4Model ∧
      Filter.Tendsto (fun n ↦ matrixRateC1 erratum4Model.d1 erratum4Model.d2 erratum4Model.T
        erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max erratum4Model.i2_max 1 n)
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto (fun n ↦ matrixRateC1 erratum4Model.d1 erratum4Model.d2 erratum4Model.T
        erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max erratum4Model.i2_max 1 n)
        Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun n ↦ matrixRateC2 erratum4Model.d1 erratum4Model.d2 erratum4Model.T
        erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max erratum4Model.i2_max 1 n)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ matrixSharpRateC1 erratum4Model.d1 erratum4Model.d2
        erratum4Model.T erratum4Model.α1 erratum4Model.α2 erratum4Model.i2_max 1 n)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ matrixSharpRateC2 erratum4Model.d1 erratum4Model.d2
        erratum4Model.T erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max 1 n)
        Filter.atTop (nhds 0) := by
  obtain ⟨hIC, hM4, hM5⟩ := erratum4Model_assumptions
  obtain ⟨hi1M, _, hi2M, _⟩ := erratum4Model_i_eq
  have hα1_0 : erratum4Model.α1 0 = 3 / 4 := by rfl
  have hα1_1 : erratum4Model.α1 1 = 7 / 16 := by rfl
  have hα2_0 : erratum4Model.α2 0 = 3 / 4 := by rfl
  have h_lower (n : ℕ) :
      (erratum4D n : ℝ) ^ (1 / 16 : ℝ) ≤
        matrixRateC1 erratum4Model.d1 erratum4Model.d2 erratum4Model.T
          erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max erratum4Model.i2_max 1 n := by
    rw [matrixRateC1_def, hi1M, hi2M]
    have hd_pos : (0 : ℝ) < (erratum4D n : ℝ) := by dsimp [erratum4D]; positivity
    change (erratum4D n : ℝ) ^ (1 / 16 : ℝ) ≤
      (erratum4D n : ℝ) ^ (erratum4Model.α1 0 / 2 - erratum4Model.α1 1) *
        (erratum4D n : ℝ) ^ ((1 - erratum4Model.α2 0) / 2) *
        Real.sqrt (1 + (erratum4D n : ℝ) / ((erratum4D n : ℝ) * (erratum4D n : ℝ))) + _
    rw [hα1_0, hα1_1, hα2_0, ← Real.rpow_add hd_pos]
    have h_exp : (3 / 4 / 2 - 7 / 16 + (1 - 3 / 4) / 2 : ℝ) = 1 / 16 := by norm_num
    have h_sqrt : 1 ≤ Real.sqrt (1 + (erratum4D n : ℝ) / ((erratum4D n : ℝ) * (erratum4D n : ℝ))) :=
      Real.one_le_sqrt.mpr (by linarith [show (0 : ℝ) ≤ (erratum4D n : ℝ) /
        ((erratum4D n : ℝ) * (erratum4D n : ℝ)) by positivity])
    rw [h_exp]
    have h1 : (erratum4D n : ℝ) ^ (1 / 16 : ℝ) ≤ (erratum4D n : ℝ) ^ (1 / 16 : ℝ) *
        Real.sqrt (1 + (erratum4D n : ℝ) / ((erratum4D n : ℝ) * (erratum4D n : ℝ))) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hd_pos.le _) h_sqrt
    exact le_add_of_le_of_nonneg h1 (by positivity)
  have h_top :
      Filter.Tendsto (fun n ↦ matrixRateC1 erratum4Model.d1 erratum4Model.d2 erratum4Model.T
        erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max erratum4Model.i2_max 1 n)
        Filter.atTop Filter.atTop :=
    tendsto_atTop_mono h_lower
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp erratum4D_tendsto)
  have h_not0 : ¬ Filter.Tendsto (fun n ↦ matrixRateC1 erratum4Model.d1 erratum4Model.d2
      erratum4Model.T erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max
      erratum4Model.i2_max 1 n) Filter.atTop (nhds 0) :=
    not_tendsto_nhds_of_tendsto_atTop h_top 0
  have hC2_eq : (fun n ↦ matrixRateC2 erratum4Model.d1 erratum4Model.d2 erratum4Model.T
        erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max erratum4Model.i2_max 1 n) =
      (fun n ↦ matrixRateC1 erratum4Model.d1 erratum4Model.d2 erratum4Model.T
        erratum4Model.α1 erratum4Model.α2 erratum4Model.i1_max erratum4Model.i2_max 1 n) := by
    ext n; rw [matrixRateC2_def]; rfl
  exact ⟨hIC, hM4, hM5, h_top, h_not0, hC2_eq ▸ h_not0,
    erratum4Model.sharpRateC1_tendsto_zero hM5 _, erratum4Model.sharpRateC2_tendsto_zero hM5 _⟩

/-! ### Section 3: Simulation Settings, `(IC)` Symmetry, and NYC Taxi Analysis -/

/-- Simulation loading column norm scaling exponent (`main.tex` line 656): when
$\mathbf{A} = \mathbf{B} \mathbf{R}$ with $\mathrm{var}(B_{ij}) = 1$ and $R_{jj} = d^{-\zeta}$,
$d \cdot (d^{-\zeta})^2 = d^{1 - 2\zeta}$. -/
theorem sim_loading_col_norm_exp {d : ℝ} (hd : 0 < d) (ζ : ℝ) :
    d * (d ^ (-ζ)) ^ 2 = d ^ simStrengthFromZeta ζ := by
  rw [simStrengthFromZeta_def, ← Real.rpow_natCast (d ^ (-ζ)) 2, ← Real.rpow_mul hd.le]
  nth_rw 1 [← Real.rpow_one d]
  rw [← Real.rpow_add hd]
  congr 1; ring

/-- Simulation Settings (I) and (II) (`main.tex` lines 658, 663--674): $\zeta \in \{0, 0.2\}$
gives $\alpha = (1, 0.6)$, $\zeta \in \{0.1, 0.2\}$ gives $\alpha = (0.8, 0.6)$, and SNR
$\delta = 2$ gives noise variance target $1/\delta^2 = 1/4$. -/
theorem sim_settings_strength_values :
    simStrengthFromZeta 0 = 1 ∧ simStrengthFromZeta (1 / 5) = 3 / 5 ∧
      simStrengthFromZeta (1 / 10) = 4 / 5 ∧ (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 := by
  simp only [simStrengthFromZeta_def]; norm_num

/-- Equal-dimension `(IC)` symmetry (`main.tex` line 549): when $d_1 = d_2 > 0$ and
$r_1 = r_2 > 0$, identifiability forces $\mathrm{tr}(\mathbf{D}_1) = \mathrm{tr}(\mathbf{D}_2)$.
-/
theorem holdsIdentifiabilityCondition_trace_eq_of_eq_dims {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    {D1 D2 : Matrix (Fin r) (Fin r) ℝ}
    (hic : HoldsIdentifiabilityCondition r d r d D1 D2) : D1.trace = D2.trace := by
  rw [holdsIdentifiabilityCondition_iff] at hic
  have hpos : (r : ℝ) * (d : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr hd).ne'
  exact (div_left_inj₀ hpos).mp hic

/-- Strictly pervasive realization (`main.tex` lines 612, 992): when $d > 1$ and $C > 1$, the
realized strength satisfies $\tilde{\alpha} = \log(C d) / \log(d) > 1$. -/
theorem realizedFactorStrength_gt_one_of_C_gt_one {d : ℕ} {C : ℝ} (hd : 1 < d) (hC : 1 < C) :
    1 < realizedFactorStrength d (C * (d : ℝ) ^ (1 : ℝ)) := by
  rw [realizedFactorStrength_eq_add_log_div hd (zero_lt_one.trans hC) rfl]
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  linarith [div_pos (Real.log_pos hC) hlogd]

/-- NYC taxi traffic empirical summary properties (`main.tex` lines 962--994, `table_nyc`):
Manhattan zone grid $d_1 = d_2 = 69$, $T = 1248$, $r_1 = r_2 = 3$, equal-dimension `(IC)` trace
symmetry, pervasive strongest estimates ($1.39 > 1$ pickup, $1.40 > 1$ dropoff), and weak
second/third factor estimates ($0.50 < 0.65 < 1$ pickup, $0.63 < 0.82 < 1$ dropoff). -/
theorem nyc_taxi_strength_analysis (D1 D2 : Matrix (Fin 3) (Fin 3) ℝ)
    (hic : HoldsIdentifiabilityCondition 3 69 3 69 D1 D2) :
    D1.trace = D2.trace ∧ 0 < (69 : ℕ) ∧ 0 < (1248 : ℕ) ∧
      1 < (1.39 : ℝ) ∧ 1 < (1.40 : ℝ) ∧
      0 < (0.50 : ℝ) ∧ (0.50 : ℝ) < (0.65 : ℝ) ∧ (0.65 : ℝ) < 1 ∧
      0 < (0.63 : ℝ) ∧ (0.63 : ℝ) < (0.82 : ℝ) ∧ (0.82 : ℝ) < 1 :=
  ⟨holdsIdentifiabilityCondition_trace_eq_of_eq_dims (by norm_num) (by norm_num) hic,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Section 4: Non-Degenerate Joint Intended-Domain Witnesses (Vector & Matrix) -/

private def witnessDim (n : ℕ) : ℕ := n + 64
private noncomputable def witnessAlpha : Fin 2 → ℝ := ![1, 3 / 4]
private def witnessC : Fin 2 → ℝ := ![1, 1]

private def witnessQ (n : ℕ) : Matrix (Fin (witnessDim n)) (Fin 2) ℝ :=
  basisMat (witnessDim n) 0 1

private noncomputable def witnessQHat (n : ℕ) : Matrix (Fin (witnessDim n)) (Fin 2) ℝ :=
  rotBasisMat (witnessDim n) (witnessDim n : ℝ)⁻¹

private noncomputable def witnessA (n : ℕ) : Matrix (Fin (witnessDim n)) (Fin 2) ℝ :=
  witnessQ n * diagSqrt (fun j ↦ witnessC j * (witnessDim n : ℝ) ^ (witnessAlpha j))

private theorem witnessQ_ortho (n : ℕ) : (witnessQ n)ᵀ * witnessQ n = 1 :=
  basisMat_ortho (by dsimp [witnessDim]; omega) (by dsimp [witnessDim]; omega) (by omega)

private theorem witnessQHat_ortho (n : ℕ) : (witnessQHat n)ᵀ * witnessQHat n = 1 := by
  have hs0 : (0 : ℝ) ≤ (witnessDim n : ℝ)⁻¹ := by positivity
  have hs1 : (witnessDim n : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by dsimp [witnessDim]; exact_mod_cast (by omega : 1 ≤ n + 64))
  exact rotBasisMat_ortho (by dsimp [witnessDim]; omega)
    (by nlinarith [mul_le_mul_of_nonneg_left hs1 hs0])

private theorem witnessV1 :
    VectorAssumptionV1 witnessDim witnessAlpha witnessC witnessA witnessQ :=
  { hd_gt_one := fun n ↦ by dsimp [witnessDim]; omega
    hα_pos := fun j ↦ by fin_cases j <;> norm_num [witnessAlpha]
    hα_le_one := fun j ↦ by fin_cases j <;> norm_num [witnessAlpha]
    hα_antitone := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [witnessAlpha]
    hC_pos := fun j ↦ by fin_cases j <;> norm_num [witnessC]
    hQ_ortho := witnessQ_ortho
    hA_eq := fun _ ↦ rfl }

private theorem witnessDim_tendsto :
    Filter.Tendsto (fun n ↦ (witnessDim n : ℝ)) Filter.atTop Filter.atTop :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 64)).congr fun _ ↦ rfl

private theorem witnessQHat_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    IsLittleOInProb μ (fun n (_ : Ω) ↦ ‖witnessQHat n - witnessQ n‖)
      (fun n ↦ (witnessDim n : ℝ) ^
        (witnessAlpha (vecWeakIdx (by norm_num : 0 < 2)) -
          witnessAlpha (vecStrongIdx (by norm_num : 0 < 2)))) := by
  have hi0 : vecStrongIdx (by norm_num : 0 < 2) = 0 := by rw [vecStrongIdx_def]; rfl
  have hi1 : vecWeakIdx (by norm_num : 0 < 2) = 1 := by rw [vecWeakIdx_def]; rfl
  rw [hi0, hi1]
  have hα_diff : witnessAlpha 1 - witnessAlpha 0 = - (1 / 4 : ℝ) := by
    norm_num [witnessAlpha]
  rw [hα_diff]
  refine isLittleOInProb_of_tendsto_zero μ
      (g := fun n ↦ 4 * (witnessDim n : ℝ) ^ (- (3 / 4 : ℝ))) ?_
      (Filter.Eventually.of_forall fun n _ ↦ ?_)
  · have h_rpow :
        Filter.Tendsto (fun n ↦ (witnessDim n : ℝ) ^ (- (3 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp witnessDim_tendsto).congr
        fun _ ↦ rfl
    simpa only [mul_zero] using h_rpow.const_mul 4
  · have hd_pos : (0 : ℝ) < (witnessDim n : ℝ) := by dsimp [witnessDim]; positivity
    have hs1 : (witnessDim n : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by dsimp [witnessDim]; exact_mod_cast (by omega : 1 ≤ n + 64))
    have hnorm := l2_opNorm_rotBasisMat_sub_basisMat_le (d := witnessDim n)
      (s := (witnessDim n : ℝ)⁻¹) (by dsimp [witnessDim]; omega) (by positivity) hs1
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hd_pos.le _)),
      abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
    refine hnorm.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hd_pos, show (- (3 / 4 : ℝ) + - (1 / 4 : ℝ)) = -1 by norm_num,
      Real.rpow_neg_one]

private def vecWitnessE (n : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    Matrix (Fin (witnessDim n)) (Fin (witnessDim n)) ℝ :=
  Matrix.of fun t i ↦ if i.1 = 2 then rademacherArray 2 (t : ℤ) 0 ω else 0

private theorem vecWitnessE_cov_entry (n : ℕ) (ω : (ℤ × Fin 2) → Bool)
    (i k : Fin (witnessDim n)) :
    ((1 / (witnessDim n : ℝ)) • ((vecWitnessE n ω)ᵀ * vecWitnessE n ω)) i k =
      if i.1 = 2 ∧ k.1 = 2 then 1 else 0 := by
  have hT_pos : (0 : ℝ) < (witnessDim n : ℝ) := by dsimp [witnessDim]; positivity
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    vecWitnessE, Matrix.of_apply]
  by_cases hi : i.1 = 2 <;> by_cases hk : k.1 = 2
  · simp only [hi, hk, ↓reduceIte, ← sq, rademacherArray_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, and_self, one_div]
    exact inv_mul_cancel₀ hT_pos.ne'
  · simp [hi, hk]
  · simp [hi, hk]
  · simp [hi, hk]

private theorem vecWitnessV3 :
    VectorAssumptionV3 (rademacherMeasure 2) witnessDim witnessDim vecWitnessE := by
  rw [vectorAssumptionV3_iff]
  refine isBigOInProb_of_bdd zero_le_one (Filter.Eventually.of_forall fun n ω ↦ ?_)
  let i₂ : Fin (witnessDim n) := ⟨2, by dsimp [witnessDim]; omega⟩
  have hnorm : ‖(1 / (witnessDim n : ℝ)) • ((vecWitnessE n ω)ᵀ * vecWitnessE n ω)‖ ≤ 1 := by
    refine (l2_opNorm_le_sum_abs _).trans ?_
    rw [Finset.sum_eq_single i₂, Finset.sum_eq_single i₂]
    · rw [vecWitnessE_cov_entry]; simp [i₂]
    · intro k _ hk
      rw [vecWitnessE_cov_entry, ite_eq_right (fun h ↦ hk (Fin.ext h.2)), abs_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₂) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [vecWitnessE_cov_entry, ite_eq_right (fun h ↦ hi (Fin.ext h.1)), abs_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₂) h
  rw [abs_of_nonneg (norm_nonneg _), one_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (witnessDim n : ℝ) / (witnessDim n : ℝ))]
  linarith [show (0 : ℝ) ≤ (witnessDim n : ℝ) / (witnessDim n : ℝ) by positivity]

/-- Non-degenerate causal `VectorFactorModelSeq` witness using the 2-tap MA(1) filter
`twoTapFilter`, nonzero stochastic Rademacher noise `vecWitnessE`, and nontrivial planar-rotated
estimator `witnessQHat` ($\hat{\mathbf{Q}}_n \ne \mathbf{Q}_n$), satisfying `(V1)`--`(V5)`,
`(V4')`, `(V5')`, `HasVectorFactorSqRate`, and $C_j = 1$. -/
noncomputable def vectorWitnessModel :
    VectorFactorModelSeq ((ℤ × Fin 2) → Bool) (rademacherMeasure 2) 2 :=
  VectorFactorModelSeq.ofCausal (by norm_num : 0 < 2) (fun n ↦ by dsimp [witnessDim]; omega)
    witnessDim_tendsto witnessV1 (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_twoTapProcess (isIidStdInnovation_rademacherArray 2))
    vecWitnessV3 (fun n _ ↦ witnessQHat_ortho n)

theorem vectorWitnessModel_nontrivial (n : ℕ) (ω : (ℤ × Fin 2) → Bool) :
    vectorWitnessModel.Q_hat n ω ≠ vectorWitnessModel.Q n ω ∧
      vectorWitnessModel.E n ω ≠ 0 := by
  refine ⟨rotBasisMat_ne_basisMat (by dsimp [witnessDim]; omega)
    (inv_ne_zero (by dsimp [witnessDim]; positivity)), fun h ↦ ?_⟩
  have ht0 : 0 < vectorWitnessModel.T n := vectorWitnessModel.hT_pos n
  have hd2 : 2 < vectorWitnessModel.d n := by
    change 2 < witnessDim n; dsimp [witnessDim]; omega
  have h02 := congr_fun (congr_fun h ⟨0, ht0⟩) ⟨2, hd2⟩
  change vecWitnessE n ω ⟨0, ht0⟩ ⟨2, hd2⟩ = 0 at h02
  simp only [vecWitnessE, Matrix.of_apply, Nat.cast_zero, ↓reduceIte] at h02
  rcases rademacherArray_pm_one 2 0 0 ω with h1 | h1 <;> linarith

theorem vectorWitnessModel_hasVectorV4Prime : HasVectorV4Prime vectorWitnessModel :=
  HasVectorV4Prime.of_causal_assumption (by norm_num : 0 < 2)
    (fun n ↦ by dsimp [witnessDim]; omega) witnessDim_tendsto witnessV1
    (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_twoTapProcess (isIidStdInnovation_rademacherArray 2))
    vecWitnessV3 ⟨fun n _ ↦ witnessQHat_ortho n, witnessQHat_rate (rademacherMeasure 2)⟩

theorem vectorWitnessModel_hasVectorV5Prime : HasVectorV5Prime vectorWitnessModel := by
  refine HasVectorV5Prime.of_causal_assumption (by norm_num : 0 < 2)
    (fun n ↦ by dsimp [witnessDim]; omega) witnessDim_tendsto witnessV1
    (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_twoTapProcess (isIidStdInnovation_rademacherArray 2))
    vecWitnessV3 (fun n _ ↦ witnessQHat_ortho n) witnessDim_tendsto
    ⟨fun n ↦ by dsimp [witnessDim]; omega, ?_, ?_⟩
  · have hi0 : vecStrongIdx (by norm_num : 0 < 2) = 0 := by rw [vecStrongIdx_def]; rfl
    have hi1 : vecWeakIdx (by norm_num : 0 < 2) = 1 := by rw [vecWeakIdx_def]; rfl
    rw [hi0, hi1]; norm_num [witnessAlpha]
  · have hi0 : vecStrongIdx (by norm_num : 0 < 2) = 0 := by rw [vecStrongIdx_def]; rfl
    have hi1 : vecWeakIdx (by norm_num : 0 < 2) = 1 := by rw [vecWeakIdx_def]; rfl
    rw [hi0, hi1]
    have h_eq :
        (fun n ↦ (witnessDim n : ℝ) ^ (1 + witnessAlpha 0 - 2 * witnessAlpha 1) /
          (witnessDim n : ℝ)) = fun n ↦ (witnessDim n : ℝ) ^ (- (1 / 2 : ℝ)) := by
      ext n
      have hd_pos : (0 : ℝ) < (witnessDim n : ℝ) := by dsimp [witnessDim]; positivity
      have hexp : 1 + witnessAlpha 0 - 2 * witnessAlpha 1 = (1 / 2 : ℝ) := by
        norm_num [witnessAlpha]
      nth_rw 2 [← Real.rpow_one (witnessDim n : ℝ)]
      rw [hexp, ← Real.rpow_sub hd_pos]; congr 1; norm_num
    rw [h_eq]
    exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      witnessDim_tendsto).congr fun _ ↦ rfl

theorem vectorWitnessModel_projS_lower :
    (∀ j : Fin 2, ∀ᶠ n in Filter.atTop, ∀ ω, 0 < vectorWitnessModel.projS n ω j j) ∧
      (∀ j : Fin 2, IsBigOInProb (rademacherMeasure 2)
        (fun n ω ↦ (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j) /
          vectorWitnessModel.projS n ω j j) (fun _ ↦ 1)) := by
  have h_pt (j : Fin 2) (n : ℕ) (ω : (ℤ × Fin 2) → Bool) :
      (1 / 256 : ℝ) * (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j) ≤
        vectorWitnessModel.projS n ω j j := by
    have hd_eq : vectorWitnessModel.d n = witnessDim n := rfl
    have hT_eq : vectorWitnessModel.T n = witnessDim n := rfl
    have hd_ge64 : (64 : ℝ) ≤ (witnessDim n : ℝ) := by
      dsimp [witnessDim]; exact_mod_cast (by omega : 64 ≤ n + 64)
    have hd_pos : (0 : ℝ) < (witnessDim n : ℝ) := by linarith
    have hT_pos : (0 : ℝ) < (vectorWitnessModel.T n : ℝ) := by rw [hT_eq]; exact hd_pos
    have hE_orth : vectorWitnessModel.E n ω * vectorWitnessModel.Q_hat n ω = 0 := by
      ext t k; rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hEi : vectorWitnessModel.E n ω t i =
            if i.1 = 2 then rademacherArray 2 (t : ℤ) 0 ω else 0 := rfl
        have hQi : vectorWitnessModel.Q_hat n ω i k =
            if i.1 = 0 then (if k.1 = 0 then Real.sqrt (1 - (witnessDim n : ℝ)⁻¹ ^ 2)
              else -(witnessDim n : ℝ)⁻¹)
            else if i.1 = 1 then (if k.1 = 0 then (witnessDim n : ℝ)⁻¹
              else Real.sqrt (1 - (witnessDim n : ℝ)⁻¹ ^ 2))
            else 0 := rfl
        rw [hEi, hQi]
        by_cases hi2 : i.1 = 2
        · have hi0 : i.1 ≠ 0 := by omega
          have hi1 : i.1 ≠ 1 := by omega
          simp [hi0, hi1]
        · simp [hi2]
    have hQtE : (vectorWitnessModel.Q_hat n ω)ᵀ * (vectorWitnessModel.E n ω)ᵀ = 0 := by
      rw [← Matrix.transpose_mul, hE_orth, Matrix.transpose_zero]
    have hS_eq : vectorWitnessModel.projS n ω =
        vectorS11 (vectorWitnessModel.Q_hat n ω) (vectorWitnessModel.Q n ω)
          (vectorWitnessModel.dDiag n) (vectorWitnessModel.F n ω) := by
      rw [VectorFactorModelSeq.projS_def, VectorFactorModelSeq.obsX_def,
        VectorFactorModelSeq.loadingA_def, vectorProjectedCov_eq_add]
      have hS12 : vectorS12 (vectorWitnessModel.Q_hat n ω) (vectorWitnessModel.Q n ω)
          (vectorWitnessModel.dDiag n) (vectorWitnessModel.F n ω)
          (vectorWitnessModel.E n ω) = 0 := by
        simp only [vectorS12_def, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
          hE_orth, Matrix.mul_zero, smul_zero]
      have hS21 : vectorS21 (vectorWitnessModel.Q_hat n ω) (vectorWitnessModel.Q n ω)
          (vectorWitnessModel.dDiag n) (vectorWitnessModel.F n ω)
          (vectorWitnessModel.E n ω) = 0 := by
        rw [vectorS21_def, Matrix.mul_smul, ← Matrix.mul_assoc (vectorWitnessModel.Q_hat n ω)ᵀ,
          hQtE, Matrix.zero_mul, smul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      have hS22 : vectorS22 (vectorWitnessModel.Q_hat n ω) (vectorWitnessModel.E n ω) = 0 := by
        rw [vectorS22_def, Matrix.mul_smul, ← Matrix.mul_assoc (vectorWitnessModel.Q_hat n ω)ᵀ,
          hQtE, Matrix.zero_mul, smul_zero, Matrix.zero_mul]
      rw [hS12, hS21, hS22, add_zero, add_zero, add_zero]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (vectorWitnessModel.Q_hat n ω)ᵀ * vectorWitnessModel.Q n ω *
        diagSqrt (vectorWitnessModel.dDiag n)
    have h_entry :
        vectorWitnessModel.projS n ω j j =
          (1 / (vectorWitnessModel.T n : ℝ)) * ∑ t : Fin (vectorWitnessModel.T n),
            (∑ k : Fin 2, M j k * vectorWitnessModel.F n ω t k) ^ 2 := by
      rw [hS_eq, vectorS11_def]
      have h_eq : (vectorWitnessModel.Q_hat n ω)ᵀ * vectorWitnessModel.Q n ω *
          diagSqrt (vectorWitnessModel.dDiag n) *
          ((1 / (vectorWitnessModel.T n : ℝ)) •
            ((vectorWitnessModel.F n ω)ᵀ * vectorWitnessModel.F n ω)) *
          diagSqrt (vectorWitnessModel.dDiag n) * (vectorWitnessModel.Q n ω)ᵀ *
          vectorWitnessModel.Q_hat n ω =
          (1 / (vectorWitnessModel.T n : ℝ)) •
            ((M * (vectorWitnessModel.F n ω)ᵀ) * (M * (vectorWitnessModel.F n ω)ᵀ)ᵀ) := by
        dsimp [M]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, diagSqrt_transpose, Matrix.mul_assoc]
      rw [h_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.transpose_apply, ← sq, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    let s : ℝ := (witnessDim n : ℝ)⁻¹
    let c : ℝ := Real.sqrt (1 - s ^ 2)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_le : s ≤ 1 / 64 := by
      dsimp [s]; rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hd_ge64
    have hc_ge : 1 / 2 ≤ c := by
      dsimp [c]; exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hQtQ : (vectorWitnessModel.Q_hat n ω)ᵀ * vectorWitnessModel.Q n ω =
        Matrix.of fun i k : Fin 2 ↦
          match i.1, k.1 with
          | 0, 0 => c | 0, 1 => s | 1, 0 => -s | _, _ => c := by
      change (rotBasisMat (witnessDim n) s)ᵀ * basisMat (witnessDim n) 0 1 = _
      exact rotBasisMat_transpose_mul_basisMat (by dsimp [witnessDim]; omega) s
    have hM_eq : M = (Matrix.of fun i k : Fin 2 ↦
        match i.1, k.1 with
        | 0, 0 => c | 0, 1 => s | 1, 0 => -s | _, _ => c) *
        diagSqrt (vectorWitnessModel.dDiag n) := by
      dsimp [M]; rw [hQtQ]
    have hdDiag0 : vectorWitnessModel.dDiag n 0 = (witnessDim n : ℝ) ^ (1 : ℝ) := by
      rw [VectorFactorModelSeq.dDiag_def, hd_eq]
      have hC0 : vectorWitnessModel.C_const 0 = 1 := rfl
      have hα0 : vectorWitnessModel.α 0 = 1 := rfl
      rw [hC0, hα0, one_mul]
    have hdDiag1 : vectorWitnessModel.dDiag n 1 = (witnessDim n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [VectorFactorModelSeq.dDiag_def, hd_eq]
      have hC1 : vectorWitnessModel.C_const 1 = 1 := rfl
      have hα1 : vectorWitnessModel.α 1 = 3 / 4 := rfl
      rw [hC1, hα1, one_mul]
    have hd1_ge16 : (16 : ℝ) ≤ (witnessDim n : ℝ) ^ (3 / 4 : ℝ) := by
      have h64 : (16 : ℝ) ≤ (64 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [show (64 : ℝ) = 16 * 4 by norm_num]
        have h2 : (16 : ℝ) ^ 4 ≤ (64 : ℝ) ^ 3 := by norm_num
        refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
          (Real.rpow_nonneg (by positivity) _) ?_
        rw [← Real.rpow_natCast ((16 * 4 : ℝ) ^ (3 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by positivity)]
        norm_num [Real.rpow_natCast]
      exact h64.trans (Real.rpow_le_rpow (by positivity) hd_ge64 (by norm_num))
    have hsqrt_d1_ge4 : 4 ≤ Real.sqrt (vectorWitnessModel.dDiag n 1) := by
      rw [hdDiag1]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hsqrt_d1_le_d0 :
        Real.sqrt (vectorWitnessModel.dDiag n 1) ≤ Real.sqrt (vectorWitnessModel.dDiag n 0) :=
      Real.sqrt_le_sqrt (by
        rw [hdDiag0, hdDiag1]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h_sd0_le : s * Real.sqrt (vectorWitnessModel.dDiag n 0) ≤ 1 / 8 := by
      rw [hdDiag0, Real.rpow_one]
      have hsq : (s * Real.sqrt (witnessDim n : ℝ)) ^ 2 = s := by
        dsimp [s]; rw [mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith)
    have h_term_sq (t : Fin (vectorWitnessModel.T n)) :
        (1 / 256 : ℝ) * vectorWitnessModel.dDiag n j ≤
          (∑ k : Fin 2, M j k * vectorWitnessModel.F n ω t k) ^ 2 := by
      have hF0 := twoTapProcess_pm_one_abs_bounds (rademacherArray_pm_one 2) (t : ℤ) 0 ω
      have hF1 := twoTapProcess_pm_one_abs_bounds (rademacherArray_pm_one 2) (t : ℤ) 1 ω
      have hF0_eq : vectorWitnessModel.F n ω t 0 =
          twoTapProcess (rademacherArray 2) (t : ℤ) 0 ω := rfl
      have hF1_eq : vectorWitnessModel.F n ω t 1 =
          twoTapProcess (rademacherArray 2) (t : ℤ) 1 ω := rfl
      rw [← hF0_eq] at hF0; rw [← hF1_eq] at hF1
      rw [Fin.sum_univ_two, hM_eq]
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · have h00 : ((Matrix.of fun i k : Fin 2 ↦ match i.1, k.1 with
            | 0, 0 => c | 0, 1 => s | 1, 0 => -s | _, _ => c) *
            diagSqrt (vectorWitnessModel.dDiag n)) 0 0 =
            c * Real.sqrt (vectorWitnessModel.dDiag n 0) := by
          simp [Matrix.mul_apply]
        have h01 : ((Matrix.of fun i k : Fin 2 ↦ match i.1, k.1 with
            | 0, 0 => c | 0, 1 => s | 1, 0 => -s | _, _ => c) *
            diagSqrt (vectorWitnessModel.dDiag n)) 0 1 =
            s * Real.sqrt (vectorWitnessModel.dDiag n 1) := by
          simp [Matrix.mul_apply]
        rw [h00, h01]
        have h_abs : (1 / 16 : ℝ) * Real.sqrt (vectorWitnessModel.dDiag n 0) ≤
            |c * Real.sqrt (vectorWitnessModel.dDiag n 0) * vectorWitnessModel.F n ω t 0 +
              s * Real.sqrt (vectorWitnessModel.dDiag n 1) * vectorWitnessModel.F n ω t 1| := by
          have h1 : (1 / 8 : ℝ) * Real.sqrt (vectorWitnessModel.dDiag n 0) ≤
              |c * Real.sqrt (vectorWitnessModel.dDiag n 0) * vectorWitnessModel.F n ω t 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
            have hstep := mul_le_mul hc_ge hF0.1 (by norm_num) (by linarith)
            nlinarith [Real.sqrt_nonneg (vectorWitnessModel.dDiag n 0)]
          have h2 : |s * Real.sqrt (vectorWitnessModel.dDiag n 1) * vectorWitnessModel.F n ω t 1| ≤
              (3 / 128 : ℝ) * Real.sqrt (vectorWitnessModel.dDiag n 0) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs_pos.le, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hstep1 : s * Real.sqrt (vectorWitnessModel.dDiag n 1) *
                |vectorWitnessModel.F n ω t 1| ≤
                (1 / 64) * Real.sqrt (vectorWitnessModel.dDiag n 0) * (3 / 2) :=
              mul_le_mul (mul_le_mul hs_le hsqrt_d1_le_d0 (Real.sqrt_nonneg _) (by positivity))
                hF1.2 (abs_nonneg _) (by positivity)
            linarith
          have hrev := abs_sub_abs_le_abs_add
            (c * Real.sqrt (vectorWitnessModel.dDiag n 0) * vectorWitnessModel.F n ω t 0)
            (s * Real.sqrt (vectorWitnessModel.dDiag n 1) * vectorWitnessModel.F n ω t 1)
          linarith [Real.sqrt_nonneg (vectorWitnessModel.dDiag n 0)]
        have hsq := pow_le_pow_left₀ (by positivity) h_abs 2
        rw [mul_pow, Real.sq_sqrt (vectorWitnessModel.dDiag_nonneg n 0), sq_abs] at hsq
        linarith [vectorWitnessModel.dDiag_nonneg n 0]
      · have h10 : ((Matrix.of fun i k : Fin 2 ↦ match i.1, k.1 with
            | 0, 0 => c | 0, 1 => s | 1, 0 => -s | _, _ => c) *
            diagSqrt (vectorWitnessModel.dDiag n)) 1 0 =
            -s * Real.sqrt (vectorWitnessModel.dDiag n 0) := by
          simp [Matrix.mul_apply]
        have h11 : ((Matrix.of fun i k : Fin 2 ↦ match i.1, k.1 with
            | 0, 0 => c | 0, 1 => s | 1, 0 => -s | _, _ => c) *
            diagSqrt (vectorWitnessModel.dDiag n)) 1 1 =
            c * Real.sqrt (vectorWitnessModel.dDiag n 1) := by
          simp [Matrix.mul_apply]
        rw [h10, h11]
        have h_abs : (1 / 16 : ℝ) * Real.sqrt (vectorWitnessModel.dDiag n 1) ≤
            |-s * Real.sqrt (vectorWitnessModel.dDiag n 0) * vectorWitnessModel.F n ω t 0 +
              c * Real.sqrt (vectorWitnessModel.dDiag n 1) * vectorWitnessModel.F n ω t 1| := by
          have h1 : (1 / 8 : ℝ) * Real.sqrt (vectorWitnessModel.dDiag n 1) ≤
              |c * Real.sqrt (vectorWitnessModel.dDiag n 1) * vectorWitnessModel.F n ω t 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
            have hstep := mul_le_mul hc_ge hF1.1 (by norm_num) (by linarith)
            nlinarith [Real.sqrt_nonneg (vectorWitnessModel.dDiag n 1)]
          have h2 : |-s * Real.sqrt (vectorWitnessModel.dDiag n 0) * vectorWitnessModel.F n ω t 0| ≤
              (3 / 64 : ℝ) * Real.sqrt (vectorWitnessModel.dDiag n 1) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs_pos.le,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            have hstep1 : s * Real.sqrt (vectorWitnessModel.dDiag n 0) *
                |vectorWitnessModel.F n ω t 0| ≤ (1 / 8) * (3 / 2) :=
              mul_le_mul h_sd0_le hF0.2 (abs_nonneg _) (by positivity)
            linarith
          have hrev := abs_sub_abs_le_abs_add
            (c * Real.sqrt (vectorWitnessModel.dDiag n 1) * vectorWitnessModel.F n ω t 1)
            (-s * Real.sqrt (vectorWitnessModel.dDiag n 0) * vectorWitnessModel.F n ω t 0)
          rw [add_comm] at hrev; linarith
        have hsq := pow_le_pow_left₀ (by positivity) h_abs 2
        rw [mul_pow, Real.sq_sqrt (vectorWitnessModel.dDiag_nonneg n 1), sq_abs] at hsq
        linarith [vectorWitnessModel.dDiag_nonneg n 1]
    have hsum_le :
        (vectorWitnessModel.T n : ℝ) * ((1 / 256 : ℝ) * vectorWitnessModel.dDiag n j) ≤
          ∑ t : Fin (vectorWitnessModel.T n),
            (∑ k : Fin 2, M j k * vectorWitnessModel.F n ω t k) ^ 2 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ h_term_sq t
    have hdDiag_eq : vectorWitnessModel.dDiag n j =
        (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j) := by
      rw [VectorFactorModelSeq.dDiag_def]
      have hCj : vectorWitnessModel.C_const j = 1 := by fin_cases j <;> rfl
      rw [hCj, one_mul]
    rw [h_entry, ← hdDiag_eq]
    calc (1 / 256 : ℝ) * vectorWitnessModel.dDiag n j
        = (1 / (vectorWitnessModel.T n : ℝ)) *
            ((vectorWitnessModel.T n : ℝ) * ((1 / 256 : ℝ) * vectorWitnessModel.dDiag n j)) := by
          field_simp [hT_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  refine ⟨fun j ↦ Filter.Eventually.of_forall fun n ω ↦ ?_, fun j ↦ ?_⟩
  · have hd_pos : (0 : ℝ) < (vectorWitnessModel.d n : ℝ) := by
      exact_mod_cast zero_lt_one.trans (vectorWitnessModel.hd_gt_one n)
    exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hd_pos _)) (h_pt j n ω)
  · refine isBigOInProb_of_bdd (C := 256) (by norm_num)
      (Filter.Eventually.of_forall fun n ω ↦ ?_)
    have hd_pos : (0 : ℝ) < (vectorWitnessModel.d n : ℝ) := by
      exact_mod_cast zero_lt_one.trans (vectorWitnessModel.hd_gt_one n)
    have hnum_pos : 0 < (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j) :=
      Real.rpow_pos_of_pos hd_pos _
    have hden_pos : 0 < vectorWitnessModel.projS n ω j j :=
      lt_of_lt_of_le (mul_pos (by norm_num) hnum_pos) (h_pt j n ω)
    rw [abs_of_pos (div_pos hnum_pos hden_pos), abs_one, mul_one,
      div_le_iff₀ hden_pos]
    linarith [h_pt j n ω]

/-- Joint instantiation of **Theorem 1** (`thm_vector_consistency`,
`thm_vector_consistency_of_littleO`) and **Theorem 2** (`thm_vector_improved_rate_part1`,
`thm_vector_improved_rate_part2`) on the non-degenerate intended-domain witness
`vectorWitnessModel`. -/
theorem vectorWitnessModel_thm1_and_thm2 :
    (∀ j : Fin 2, IsBigOInProb (rademacherMeasure 2)
        (fun n ω ↦ |vectorWitnessModel.estAlpha n ω j - vectorWitnessModel.α j|)
        (fun n ↦ 1 / Real.log (vectorWitnessModel.d n : ℝ))) ∧
      (IsBigOInProb (rademacherMeasure 2)
        (fun n ω ↦ |vectorWitnessModel.estAlpha n ω 0 - vectorWitnessModel.α 0|)
        (fun n ↦ (vectorRateC vectorWitnessModel.d vectorWitnessModel.T vectorWitnessModel.α
          vectorWitnessModel.i_max 0 n +
          (vectorWitnessModel.d n : ℝ) ^
            (vectorWitnessModel.α vectorWitnessModel.i_min - vectorWitnessModel.α 0)) /
          Real.log (vectorWitnessModel.d n : ℝ))) ∧
      (∀ j : Fin 2, ∃ U V : ℕ → ((ℤ × Fin 2) → Bool) → ℝ,
        (∀ n ω, vectorWitnessModel.estAlpha n ω j - vectorWitnessModel.α j = U n ω + V n ω) ∧
        (∀ n ω, |vectorWitnessModel.estAlpha n ω j - vectorWitnessModel.α j| ≤
          |U n ω| + |V n ω|) ∧
        IsBigOInProb (rademacherMeasure 2) U
          (fun n ↦ vectorRateC vectorWitnessModel.d vectorWitnessModel.T vectorWitnessModel.α
            vectorWitnessModel.i_max j n / Real.log (vectorWitnessModel.d n : ℝ)) ∧
        IsLittleOInProb (rademacherMeasure 2) V
          (fun n ↦ (vectorWitnessModel.d n : ℝ) ^
            (vectorWitnessModel.α vectorWitnessModel.i_min - vectorWitnessModel.α j) /
            Real.log (vectorWitnessModel.d n : ℝ))) := by
  have hV4P := vectorWitnessModel_hasVectorV4Prime
  have hV5P := vectorWitnessModel_hasVectorV5Prime
  have hF_rate : HasVectorFactorSqRate vectorWitnessModel :=
    HasVectorFactorSqRate.of_causal_summable_sq_autocov (by norm_num : 0 < 2)
      (fun n ↦ by dsimp [witnessDim]; omega) witnessDim_tendsto witnessV1
      (fun _ ↦ isIidStdInnovation_rademacherArray 2)
      (fun _ ↦ isCausalLinearProcess_twoTapProcess (isIidStdInnovation_rademacherArray 2))
      summable_sq_linearFilterAutocov_twoTapFilter vecWitnessV3 (fun n _ ↦ witnessQHat_ortho n)
  have hC1_0 : vectorWitnessModel.C_const 0 = 1 := rfl
  have hC1_j (j : Fin 2) : vectorWitnessModel.C_const j = 1 := by
    fin_cases j <;> rfl
  have hi0 : vectorWitnessModel.i_max = 0 := by
    change vecStrongIdx _ = 0; rw [vecStrongIdx_def]; rfl
  have hi1 : vectorWitnessModel.i_min = 1 := by
    change vecWeakIdx _ = 1; rw [vecWeakIdx_def]; rfl
  have hα0 : vectorWitnessModel.α 0 = 1 := rfl
  have hα1 : vectorWitnessModel.α 1 = 3 / 4 := rfl
  have hα_gt : vectorWitnessModel.α vectorWitnessModel.i_min < vectorWitnessModel.α 0 := by
    rw [hi1, hα0, hα1]; norm_num
  exact ⟨fun j ↦ thm_vector_consistency_of_littleO vectorWitnessModel hV4P hV5P j,
    thm_vector_improved_rate_part1 vectorWitnessModel hF_rate hV4P.toV4 hV5P 0 hC1_0 hα_gt,
    fun j ↦ thm_vector_improved_rate_part2 vectorWitnessModel hF_rate hV4P hV5P j (hC1_j j)⟩

/-- Direct instantiation of lower-tail guarded **Theorem 1** (`thm_vector_consistency`) on
`vectorWitnessModel` using the uniform lower bound `vectorWitnessModel_projS_lower`. -/
theorem vectorWitnessModel_thm1_of_V4 :
    ∀ j : Fin 2, IsBigOInProb (rademacherMeasure 2)
      (fun n ω ↦ |vectorWitnessModel.estAlpha n ω j - vectorWitnessModel.α j|)
      (fun n ↦ 1 / Real.log (vectorWitnessModel.d n : ℝ)) := by
  have hV4P := vectorWitnessModel_hasVectorV4Prime
  have hV5P := vectorWitnessModel_hasVectorV5Prime
  obtain ⟨hS_pos, hS_inv⟩ := vectorWitnessModel_projS_lower
  have hS_lower (j : Fin 2) :
      IsBoundedAwayFromZeroInProb (rademacherMeasure 2)
        (fun n ω ↦ vectorWitnessModel.projS n ω j j /
          (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j)) (fun _ ↦ 1) := by
    rw [isBoundedAwayFromZeroInProb_iff]
    intro ε hε
    obtain ⟨M, hM, hMe⟩ := (isBigOInProb_iff _ _ _).mp (hS_inv j) ε hε
    refine ⟨1 / (2 * M), by positivity, ((hS_pos j).and hMe).mono fun n ⟨hn_pos, hn_M⟩ ↦ ?_⟩
    refine (measureReal_mono fun ω hω ↦ ?_).trans hn_M
    simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    have hd_pos : (0 : ℝ) < (vectorWitnessModel.d n : ℝ) := by
      exact_mod_cast zero_lt_one.trans (vectorWitnessModel.hd_gt_one n)
    have hpow_pos : 0 < (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j) :=
      Real.rpow_pos_of_pos hd_pos _
    have hs_pos : 0 < vectorWitnessModel.projS n ω j j := hn_pos ω
    have hinv_ge : 2 * M ≤
        (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j) /
          vectorWitnessModel.projS n ω j j := by
      rw [le_div_iff₀ hs_pos]
      have h1 : vectorWitnessModel.projS n ω j j ≤
          (1 / (2 * M)) * (vectorWitnessModel.d n : ℝ) ^ (vectorWitnessModel.α j) :=
        (div_le_iff₀ hpow_pos).mp hω
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * M ≠ 0), one_mul] at h2
    rw [abs_of_pos (div_pos hpow_pos hs_pos)]
    linarith
  exact fun j ↦ thm_vector_consistency vectorWitnessModel hV4P.toV4 hV5P.toV5 j (hS_lower j)

private theorem witnessM1 :
    MatrixAssumptionM1 witnessDim witnessDim witnessAlpha witnessC witnessAlpha witnessC
      witnessA witnessQ witnessA witnessQ :=
  ⟨witnessV1, witnessV1⟩

private def matWitnessE (n : ℕ) (ω : (ℤ × Fin 4) → Bool) (t : Fin (witnessDim n)) :
    Matrix (Fin (witnessDim n)) (Fin (witnessDim n)) ℝ :=
  Matrix.of fun i₁ i₂ ↦
    if i₁.1 = 2 ∧ i₂.1 = 2 then rademacherArray 4 (t : ℤ) 0 ω else 0

private theorem matWitnessM3 :
    MatrixAssumptionM3 (rademacherMeasure 4) witnessDim witnessDim witnessDim matWitnessE := by
  have hentry1 (n : ℕ) (ω : (ℤ × Fin 4) → Bool) (i k : Fin (witnessDim n)) :
      ((1 / ((witnessDim n : ℝ) * (witnessDim n : ℝ))) •
        ∑ t : Fin (witnessDim n), matWitnessE n ω t * (matWitnessE n ω t)ᵀ) i k =
        if i.1 = 2 ∧ k.1 = 2 then (witnessDim n : ℝ)⁻¹ else 0 := by
    have hd_pos : (0 : ℝ) < (witnessDim n : ℝ) := by dsimp [witnessDim]; positivity
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, matWitnessE, Matrix.of_apply]
    by_cases hi : i.1 = 2 <;> by_cases hk : k.1 = 2
    · simp only [hi, hk, true_and, and_self, ↓reduceIte]
      have hterm (t : Fin (witnessDim n)) :
          ∑ x : Fin (witnessDim n),
            (if x.1 = 2 then rademacherArray 4 (t : ℤ) 0 ω else 0) *
              (if x.1 = 2 then rademacherArray 4 (t : ℤ) 0 ω else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨2, by dsimp [witnessDim]; omega⟩]
        · simp [← sq]
        · intro x _ hx; simp [show x.1 ≠ 2 from fun h ↦ hx (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, one_div]
      field_simp [hd_pos.ne']
    · simp [hi, hk]
    · simp [hi, hk]
    · simp [hi, hk]
  have hentry2 (n : ℕ) (ω : (ℤ × Fin 4) → Bool) (i k : Fin (witnessDim n)) :
      ((1 / ((witnessDim n : ℝ) * (witnessDim n : ℝ))) •
        ∑ t : Fin (witnessDim n), (matWitnessE n ω t)ᵀ * matWitnessE n ω t) i k =
        if i.1 = 2 ∧ k.1 = 2 then (witnessDim n : ℝ)⁻¹ else 0 := by
    have htr (t : Fin (witnessDim n)) : (matWitnessE n ω t)ᵀ = matWitnessE n ω t := by
      ext i₁ i₂; simp [matWitnessE, and_comm]
    have h1 := hentry1 n ω i k
    simp_rw [htr] at h1 ⊢
    exact h1
  have hbnd (f : ∀ n, (ℤ × Fin 4 → Bool) →
      Matrix (Fin (witnessDim n)) (Fin (witnessDim n)) ℝ)
      (hf : ∀ n ω i k, f n ω i k = if i.1 = 2 ∧ k.1 = 2 then (witnessDim n : ℝ)⁻¹ else 0) :
      IsBigOInProb (rademacherMeasure 4) (fun n ω ↦ ‖f n ω‖)
        (fun n ↦ 1 + (witnessDim n : ℝ) / ((witnessDim n : ℝ) * (witnessDim n : ℝ))) := by
    refine isBigOInProb_of_bdd zero_le_one (Filter.Eventually.of_forall fun n ω ↦ ?_)
    have hd_pos : (0 : ℝ) < (witnessDim n : ℝ) := by dsimp [witnessDim]; positivity
    have hd_ge1 : (1 : ℝ) ≤ (witnessDim n : ℝ) := by
      dsimp [witnessDim]; exact_mod_cast (by omega : 1 ≤ n + 64)
    let i₂ : Fin (witnessDim n) := ⟨2, by dsimp [witnessDim]; omega⟩
    have hnorm : ‖f n ω‖ ≤ 1 := by
      refine (l2_opNorm_le_sum_abs _).trans ?_
      rw [Finset.sum_eq_single i₂, Finset.sum_eq_single i₂]
      · rw [hf, ite_eq_left ⟨rfl, rfl⟩, abs_of_pos (inv_pos.mpr hd_pos)]
        exact inv_le_one_of_one_le₀ hd_ge1
      · intro k _ hk; rw [hf, ite_eq_right (fun h ↦ hk (Fin.ext h.2)), abs_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i₂) h
      · intro i _ hi
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [hf, ite_eq_right (fun h ↦ hi (Fin.ext h.1)), abs_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i₂) h
    rw [abs_of_nonneg (norm_nonneg _), one_mul,
      abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 1 + (witnessDim n : ℝ) / ((witnessDim n : ℝ) * (witnessDim n : ℝ)))]
    linarith [show (0 : ℝ) ≤ (witnessDim n : ℝ) / ((witnessDim n : ℝ) * (witnessDim n : ℝ)) by
      positivity]
  rw [matrixAssumptionM3_iff]
  exact ⟨hbnd _ hentry1, hbnd _ hentry2⟩

/-- Non-degenerate causal `MatrixFactorModelSeq` witness using the 2-tap MA(1) filter
`twoTapFilter`, nonzero stochastic noise `matWitnessE`, and nontrivial planar-rotated estimators
$\hat{\mathbf{Q}}_{k,n} \ne \mathbf{Q}_{k,n}$, satisfying `(M1)`--`(M5)`, `(IC)`,
`HasMatrixFactorSqRate`, and $C_{k,j} = 1$. -/
noncomputable def matrixWitnessModel :
    MatrixFactorModelSeq ((ℤ × Fin 4) → Bool) (rademacherMeasure 4) 2 2 :=
  MatrixFactorModelSeq.ofCausal (by norm_num : 0 < 2) (by norm_num : 0 < 2)
    (fun n ↦ by dsimp [witnessDim]; omega) witnessDim_tendsto witnessM1
    (fun _ ↦ isIidStdInnovation_rademacherArrayProd22)
    (fun _ ↦ isCausalLinearProcess_twoTapProcess isIidStdInnovation_rademacherArrayProd22)
    matWitnessM3 (fun n _ ↦ witnessQHat_ortho n) (fun n _ ↦ witnessQHat_ortho n)

theorem matrixWitnessModel_nontrivial (n : ℕ) (ω : (ℤ × Fin 4) → Bool) :
    matrixWitnessModel.Q1_hat n ω ≠ matrixWitnessModel.Q1 n ω ∧
      matrixWitnessModel.Q2_hat n ω ≠ matrixWitnessModel.Q2 n ω ∧
      matrixWitnessModel.E n ω ⟨0, matrixWitnessModel.hT_pos n⟩ ≠ 0 := by
  refine ⟨rotBasisMat_ne_basisMat (by dsimp [witnessDim]; omega)
      (inv_ne_zero (by dsimp [witnessDim]; positivity)),
    rotBasisMat_ne_basisMat (by dsimp [witnessDim]; omega)
      (inv_ne_zero (by dsimp [witnessDim]; positivity)), fun h ↦ ?_⟩
  have hd1_2 : 2 < matrixWitnessModel.d1 n := by
    change 2 < witnessDim n; dsimp [witnessDim]; omega
  have hd2_2 : 2 < matrixWitnessModel.d2 n := by
    change 2 < witnessDim n; dsimp [witnessDim]; omega
  have h22 := congr_fun (congr_fun h ⟨2, hd1_2⟩) ⟨2, hd2_2⟩
  change matWitnessE n ω ⟨0, matrixWitnessModel.hT_pos n⟩ ⟨2, hd1_2⟩ ⟨2, hd2_2⟩ = 0 at h22
  simp only [matWitnessE, Matrix.of_apply, Nat.cast_zero, and_self, ↓reduceIte] at h22
  rcases rademacherArray_pm_one 4 0 0 ω with h1 | h1 <;> linarith

private theorem matrixWitnessModel_assumptions :
    HasMatrixIC matrixWitnessModel ∧ HasMatrixM4 matrixWitnessModel ∧
      HasMatrixM5 matrixWitnessModel ∧ HasMatrixFactorSqRate matrixWitnessModel := by
  have hi0 : vecStrongIdx (by norm_num : 0 < 2) = 0 := by rw [vecStrongIdx_def]; rfl
  have hi1 : vecWeakIdx (by norm_num : 0 < 2) = 1 := by rw [vecWeakIdx_def]; rfl
  have hIC : HasMatrixIC matrixWitnessModel := fun n ↦ by
    rw [holdsIdentifiabilityCondition_iff, Matrix.trace_diagonal, Matrix.trace_diagonal]; rfl
  have hM4 : HasMatrixM4 matrixWitnessModel :=
    ⟨witnessQHat_rate (rademacherMeasure 4), witnessQHat_rate (rademacherMeasure 4)⟩
  have hrpow_to_zero {c : ℝ} (hc : c < 0) :
      Filter.Tendsto (fun n ↦ (witnessDim n : ℝ) ^ c) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n ↦ (witnessDim n : ℝ) ^ (- (- c))) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp witnessDim_tendsto)
    simpa only [neg_neg, Function.comp_def] using h0
  have hdiv_to_zero :
      Filter.Tendsto
        (fun n ↦ (witnessDim n : ℝ) / ((witnessDim n : ℝ) ^ (1 : ℝ) * (witnessDim n : ℝ)))
        Filter.atTop (nhds 0) := by
    have h_eq :
        (fun n ↦ (witnessDim n : ℝ) / ((witnessDim n : ℝ) ^ (1 : ℝ) * (witnessDim n : ℝ))) =
          fun n ↦ (witnessDim n : ℝ) ^ (- (1 : ℝ)) := by
      ext n
      have hpos : (0 : ℝ) < (witnessDim n : ℝ) := by dsimp [witnessDim]; positivity
      rw [Real.rpow_one, Real.rpow_neg hpos.le, Real.rpow_one]; field_simp [hpos.ne']
    rw [h_eq]; exact hrpow_to_zero (by norm_num)
  have hcross_to_zero :
      Filter.Tendsto
        (fun n ↦ (witnessDim n : ℝ) ^ (1 - (1 : ℝ)) / (witnessDim n : ℝ) ^ (3 / 4 : ℝ))
        Filter.atTop (nhds 0) := by
    have h_eq :
        (fun n ↦ (witnessDim n : ℝ) ^ (1 - (1 : ℝ)) / (witnessDim n : ℝ) ^ (3 / 4 : ℝ)) =
          fun n ↦ (witnessDim n : ℝ) ^ (- (3 / 4 : ℝ)) := by
      ext n
      have hpos : (0 : ℝ) < (witnessDim n : ℝ) := by dsimp [witnessDim]; positivity
      rw [sub_self, Real.rpow_zero, Real.rpow_neg hpos.le, one_div]
    rw [h_eq]; exact hrpow_to_zero (by norm_num)
  have hM5 : HasMatrixM5 matrixWitnessModel := by
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    have hd1 : matrixWitnessModel.d1 = witnessDim := rfl
    have hd2 : matrixWitnessModel.d2 = witnessDim := rfl
    have hT : matrixWitnessModel.T = witnessDim := rfl
    have hα1_0 : matrixWitnessModel.α1 0 = 1 := by rfl
    have hα1_1 : matrixWitnessModel.α1 1 = 3 / 4 := by rfl
    have hα2_0 : matrixWitnessModel.α2 0 = 1 := by rfl
    have hα2_1 : matrixWitnessModel.α2 1 = 3 / 4 := by rfl
    have hi1M : matrixWitnessModel.i1_max = 0 := hi0
    have hi1m : matrixWitnessModel.i1_min = 1 := hi1
    have hi2M : matrixWitnessModel.i2_max = 0 := hi0
    have hi2m : matrixWitnessModel.i2_min = 1 := hi1
    rw [hi1M, hi1m, hi2M, hi2m, hd1, hd2, hT, hα1_0, hα1_1, hα2_0, hα2_1]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      hdiv_to_zero, hdiv_to_zero, hcross_to_zero, hcross_to_zero⟩
  have hF_rate : HasMatrixFactorSqRate matrixWitnessModel :=
    HasMatrixFactorSqRate.of_causal_summable_sq_autocov (by norm_num : 0 < 2)
      (by norm_num : 0 < 2) (fun n ↦ by dsimp [witnessDim]; omega) witnessDim_tendsto witnessM1
      (fun _ ↦ isIidStdInnovation_rademacherArrayProd22)
      (fun _ ↦ isCausalLinearProcess_twoTapProcess isIidStdInnovation_rademacherArrayProd22)
      summable_sq_linearFilterAutocov_twoTapFilter matWitnessM3
      (fun n _ ↦ witnessQHat_ortho n) (fun n _ ↦ witnessQHat_ortho n)
  exact ⟨hIC, hM4, hM5, hF_rate⟩

/-- Joint instantiation of **Theorem 3** (Part 1 consistency and sharp Part 2 improved rate
bounds `thm_matrix_improved_rate_mode1`, `thm_matrix_improved_rate_mode2`) on the
non-degenerate intended-domain witness `matrixWitnessModel`. -/
theorem matrixWitnessModel_thm3 :
    (∀ j : Fin 2, IsBigOInProb (rademacherMeasure 4)
        (fun n ω ↦ |matrixWitnessModel.estAlpha1 n ω j - matrixWitnessModel.α1 j|)
        (fun n ↦ 1 / Real.log (matrixWitnessModel.d1 n : ℝ))) ∧
      (∀ i : Fin 2, IsBigOInProb (rademacherMeasure 4)
        (fun n ω ↦ |matrixWitnessModel.estAlpha2 n ω i - matrixWitnessModel.α2 i|)
        (fun n ↦ 1 / Real.log (matrixWitnessModel.d2 n : ℝ))) ∧
      (∀ j : Fin 2, ∃ U V : ℕ → ((ℤ × Fin 4) → Bool) → ℝ,
        (∀ n ω, matrixWitnessModel.estAlpha1 n ω j - matrixWitnessModel.α1 j = U n ω + V n ω) ∧
        (∀ n ω, |matrixWitnessModel.estAlpha1 n ω j - matrixWitnessModel.α1 j| ≤
          |U n ω| + |V n ω|) ∧
        IsBigOInProb (rademacherMeasure 4) U (fun n ↦
          (matrixSharpRateC1 matrixWitnessModel.d1 matrixWitnessModel.d2 matrixWitnessModel.T
              matrixWitnessModel.α1 matrixWitnessModel.α2 matrixWitnessModel.i2_max j n +
            matrixSharpRateC2 matrixWitnessModel.d1 matrixWitnessModel.d2 matrixWitnessModel.T
              matrixWitnessModel.α1 matrixWitnessModel.α2 matrixWitnessModel.i1_max
              matrixWitnessModel.i2_max n +
            (matrixWitnessModel.T n : ℝ) ^ (-(1 / 2 : ℝ))) /
            Real.log (matrixWitnessModel.d1 n : ℝ)) ∧
        IsLittleOInProb (rademacherMeasure 4) V (fun n ↦
          ((matrixWitnessModel.d1 n : ℝ) ^
              (matrixWitnessModel.α1 matrixWitnessModel.i1_min - matrixWitnessModel.α1 j) +
            (matrixWitnessModel.d2 n : ℝ) ^
              (2 * (matrixWitnessModel.α2 matrixWitnessModel.i2_min -
                matrixWitnessModel.α2 matrixWitnessModel.i2_max))) /
            Real.log (matrixWitnessModel.d1 n : ℝ))) ∧
      (∀ i : Fin 2, ∃ U V : ℕ → ((ℤ × Fin 4) → Bool) → ℝ,
        (∀ n ω, matrixWitnessModel.estAlpha2 n ω i - matrixWitnessModel.α2 i = U n ω + V n ω) ∧
        (∀ n ω, |matrixWitnessModel.estAlpha2 n ω i - matrixWitnessModel.α2 i| ≤
          |U n ω| + |V n ω|) ∧
        IsBigOInProb (rademacherMeasure 4) U (fun n ↦
          (matrixSharpRateC2 matrixWitnessModel.d1 matrixWitnessModel.d2 matrixWitnessModel.T
              matrixWitnessModel.α1 matrixWitnessModel.α2 matrixWitnessModel.i1_max i n +
            matrixSharpRateC1 matrixWitnessModel.d1 matrixWitnessModel.d2 matrixWitnessModel.T
              matrixWitnessModel.α1 matrixWitnessModel.α2 matrixWitnessModel.i2_max
              matrixWitnessModel.i1_max n +
            (matrixWitnessModel.T n : ℝ) ^ (-(1 / 2 : ℝ))) /
            Real.log (matrixWitnessModel.d2 n : ℝ)) ∧
        IsLittleOInProb (rademacherMeasure 4) V (fun n ↦
          ((matrixWitnessModel.d2 n : ℝ) ^
              (matrixWitnessModel.α2 matrixWitnessModel.i2_min - matrixWitnessModel.α2 i) +
            (matrixWitnessModel.d1 n : ℝ) ^
              (2 * (matrixWitnessModel.α1 matrixWitnessModel.i1_min -
                matrixWitnessModel.α1 matrixWitnessModel.i1_max))) /
            Real.log (matrixWitnessModel.d2 n : ℝ))) := by
  obtain ⟨hIC, hM4, hM5, hF_rate⟩ := matrixWitnessModel_assumptions
  have hcons := thm_matrix_consistency matrixWitnessModel hIC hM4 hM5
  exact ⟨hcons.1, hcons.2,
    fun j ↦ thm_matrix_improved_rate_mode1 matrixWitnessModel hF_rate hIC hM4 hM5 j
      (by fin_cases j <;> rfl),
    fun i ↦ thm_matrix_improved_rate_mode2 matrixWitnessModel hF_rate hIC hM4 hM5 i
      (by fin_cases i <;> rfl)⟩

end Papers.arxiv_2405_07294

end
