module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v3),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.Assumptions

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2412_05673.GaussianProcesses
import Papers.arxiv_2412_05673.MixingAndSpectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Joint Serially Correlated Non-Vacuity Witness

Constructs a single nontrivial probability space `(maOmega, maMeasure)` supporting a serially
correlated Gaussian MA(1) predictor array (`Γ n 1 = (1/4) • 1 ≠ 0`) and an independent
1-dependent, non-independent MA(1) error process satisfying `AssumptionA1`–`AssumptionA5`,
`ErrorUniformNonDegenerate`, `AssumptionB1`–`AssumptionB4`, and nonempty
`trueSupport ∈ realisticPatterns` simultaneously (`arXiv:2412.05673v3`).

## Main declarations

* `Papers.arxiv_2412_05673.joint_nonvacuity_witness`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v3`): Assumptions A1–A5
  and B1–B4 in Section 3 (lines 373–557).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

private instance instIsProbabilityMeasureGpMeasure : IsProbabilityMeasure gpMeasure :=
  isProbabilityMeasure_gpMeasure

private abbrev maOmega : Type := gpOmega × (ℕ → ℝ)

private def maErrorMeasure : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureMaErrorMeasure :
    IsProbabilityMeasure maErrorMeasure := by dsimp [maErrorMeasure]; infer_instance

private def maMeasure : Measure maOmega := gpMeasure.prod maErrorMeasure

private instance instIsProbabilityMeasureMaMeasure : IsProbabilityMeasure maMeasure := by
  dsimp [maMeasure]; infer_instance

private lemma measurable_flatGaussian (p : ℕ → ℕ) (n m : ℕ) :
    Measurable (fun z : gpOmega ↦
      WithLp.toLp 2 fun kj : Fin m × Fin (p n) ↦ z (kj.1.1, kj.2.1)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun (kj : Fin m × Fin (p n)) ↦ measurable_pi_apply (kj.1.1, kj.2.1))

private lemma toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ κ) (i : ι) :
    (M.toEuclideanLin u).ofLp i = ∑ k : κ, M i k * u.ofLp k := by
  rw [congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) M u) i]
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma l2_opNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp

private def maStep (i j : ℕ) : ℝ :=
  if i = j then 1 else if i + 1 = j then 1 / 4 else 0

private lemma sum_maStep_mul {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ k : Fin (n + 1), maStep i k.1 * maStep j k.1 =
      if (i : ℤ) - j = 0 then 17 / 16 else if |(i : ℤ) - j| = 1 then 1 / 4 else 0 := by
  rw [Finset.sum_eq_add ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Fin.ext_iff])]
  · rcases eq_or_ne i j with rfl | hij
    · simp [maStep]; norm_num
    · by_cases h1 : i + 1 = j
      · subst h1; rw [show ((i : ℤ) - ((i + 1 : ℕ) : ℤ)) = -1 by push_cast; ring]
        simp [maStep, show i + 1 + 1 ≠ i by omega]
      · by_cases h2 : j + 1 = i
        · subst h2; rw [show (((j + 1 : ℕ) : ℤ) - j) = 1 by push_cast; ring]
          simp [maStep, show j ≠ j + 1 + 1 by omega]
        · have hd1 : |(i : ℤ) - j| ≠ 1 := fun h ↦ by
            rcases abs_eq zero_le_one |>.mp h with h' | h' <;> omega
          simp [maStep, h2, show j ≠ i by omega, show j ≠ i + 1 by omega,
            show (i : ℤ) - j ≠ 0 by omega, hd1]
  · intro k _ ⟨hk1, hk2⟩; simp [maStep, show i ≠ k.1 from fun h ↦ hk1 (Fin.ext h.symm),
      show i + 1 ≠ k.1 from fun h ↦ hk2 (Fin.ext h.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma ma_x_assumptionA2 :
    let p := pLog
    let ε : ∀ n : ℕ, Fin n → maOmega → ℝ :=
      prefixProcess fun k (ω : maOmega) ↦ ω.2 k + (1 / 2 : ℝ) * ω.2 (k + 1)
    let X : ∀ n : ℕ, Fin n → maOmega → EuclideanSpace ℝ (Fin (p n)) := fun n i ω ↦
      WithLp.toLp 2 fun j : Fin (p n) ↦ ω.1 (i.1, j.1) + (1 / 4 : ℝ) * ω.1 (i.1 + 1, j.1)
    let Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ h ↦
      if h = 0 then (17 / 16 : ℝ) • 1 else if |h| = 1 then (1 / 4 : ℝ) • 1 else 0
    AssumptionA2 maMeasure X ε Γ (1 / 2) 2 ∧
      (∀ n : ℕ, 1 ≤ n → ∀ u : EuclideanSpace ℝ (Fin n × Fin (p n)),
        (9 / 16 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, (blockToeplitzCov n (p n) (Γ n)).toEuclideanLin u⟫) := by
  intro p ε X Γ
  have hind_fs : IndepFun (Prod.fst : maOmega → gpOmega) Prod.snd maMeasure :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        rw [show (fun ω : maOmega ↦ (ω.1, ω.2)) = id from funext fun _ ↦ rfl, Measure.map_id,
          maMeasure, (measurePreserving_fst (μ := gpMeasure) (ν := maErrorMeasure)).map_eq,
          (measurePreserving_snd (μ := gpMeasure) (ν := maErrorMeasure)).map_eq])
  have hX_meas : ∀ n i, Measurable (X n i) := fun n i ↦
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun (j : Fin (p n)) ↦
      ((measurable_pi_apply (i.1, j.1)).comp measurable_fst).add
        (((measurable_pi_apply (i.1 + 1, j.1)).comp measurable_fst).const_mul _))
  have hε_meas : ∀ n i, Measurable (ε n i) := fun n i ↦ by
    rw [show ε n i = fun ω : maOmega ↦ ω.2 i.1 + (1 / 2 : ℝ) * ω.2 (i.1 + 1) from
      funext fun ω ↦ prefixProcess_apply _ n i ω]
    exact ((measurable_pi_apply i.1).comp measurable_snd).add
      (((measurable_pi_apply (i.1 + 1)).comp measurable_snd).const_mul _)
  let L : ∀ n : ℕ, Matrix (Fin n × Fin (p n)) (Fin (n + 1) × Fin (p n)) ℝ :=
    fun n ↦ Matrix.of fun ik jl ↦ if ik.2 = jl.2 then maStep ik.1.1 jl.1.1 else 0
  have hL_cov : ∀ n, L n * (L n)ᵀ = blockToeplitzCov n (p n) (Γ n) := fun n ↦ by
    ext ik jl; simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply,
      blockToeplitzCov_apply, Γ, Fintype.sum_prod_type]
    by_cases hij2 : ik.2 = jl.2
    · have hterm : ∀ k₁ : Fin (n + 1), (∑ k₂ : Fin (p n),
          (if ik.2 = k₂ then maStep ik.1.1 k₁.1 else 0) *
          (if jl.2 = k₂ then maStep jl.1.1 k₁.1 else 0)) =
          maStep ik.1.1 k₁.1 * maStep jl.1.1 k₁.1 := fun k₁ ↦ by
        rw [Finset.sum_eq_single ik.2 (fun k₂ _ hk₂ ↦ by simp [hk₂.symm])
          (fun h ↦ absurd (Finset.mem_univ ik.2) h)]
        simp [hij2]
      simp_rw [hterm, sum_maStep_mul ik.1.2 jl.1.2]; split_ifs <;> simp [hij2]
    · simp [ite_mul, zero_mul, hij2]
      split_ifs <;> simp [hij2]
  have hΘ_psd : ∀ n, (blockToeplitzCov n (p n) (Γ n)).PosSemidef := fun n ↦ by
    rw [← hL_cov n]
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin (n + 1) × Fin (p n))).mul_mul_conjTranspose_same (L n)
  have hLaw : ∀ n, HasLaw (stackPredictors (X n))
      (multivariateGaussian 0 (blockToeplitzCov n (p n) (Γ n))) maMeasure := fun n ↦ by
    have hZ := hasLaw_toEuclideanLin_flatGaussian (p := p) n (n + 1) (L n) (hL_cov n)
    have heq : stackPredictors (X n) =
        (fun z : gpOmega ↦ (L n).toEuclideanLin (WithLp.toLp 2
          fun kj : Fin (n + 1) × Fin (p n) ↦ z (kj.1.1, kj.2.1))) ∘ Prod.fst := by
      ext ω ik
      change (stackPredictors (X n) ω).ofLp ik = ((L n).toEuclideanLin _).ofLp ik
      rw [stackPredictors_apply, toEuclideanLin_apply]
      simp only [L, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_eq_add ⟨ik.1.1, by omega⟩ ⟨ik.1.1 + 1, by omega⟩ (by simp [Fin.ext_iff])]
      · simp [maStep, X]
      · intro k _ ⟨hk1, hk2⟩; simp [maStep, show ik.1.1 ≠ k.1 from fun h ↦ hk1 (Fin.ext h.symm),
          show ik.1.1 + 1 ≠ k.1 from fun h ↦ hk2 (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hf : Measurable (fun z : gpOmega ↦ (L n).toEuclideanLin
        (WithLp.toLp 2 fun kj : Fin (n + 1) × Fin (p n) ↦ z (kj.1.1, kj.2.1))) :=
      (L n).toEuclideanLin.toContinuousLinearMap.measurable.comp
        (measurable_flatGaussian p n (n + 1))
    rw [heq]
    exact ⟨(hf.comp measurable_fst).aemeasurable, by
      rw [← Measure.map_map hf measurable_fst, maMeasure,
        (measurePreserving_fst (μ := gpMeasure) (ν := maErrorMeasure)).map_eq, hZ.map_eq]⟩
  rw [assumptionA2_def]
  refine ⟨⟨by norm_num, by norm_num, hX_meas, hε_meas, fun n _ ↦ ?_, fun n _ ↦ hΘ_psd n,
      fun n _ ↦ hLaw n, fun n _ u hu ↦ ?_, fun n hn ↦ ?_⟩, fun n _ u ↦ ?_⟩
  · let φX : gpOmega → Fin n → EuclideanSpace ℝ (Fin (p n)) :=
      fun z i ↦ WithLp.toLp 2 fun j : Fin (p n) ↦ z (i.1, j.1) + (1 / 4 : ℝ) * z (i.1 + 1, j.1)
    let φε : (ℕ → ℝ) → Fin n → ℝ := fun w i ↦ w i.1 + (1 / 2 : ℝ) * w (i.1 + 1)
    have hφX : Measurable φX := measurable_pi_iff.mpr fun i ↦
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun (j : Fin (p n)) ↦
        (measurable_pi_apply (i.1, j.1)).add ((measurable_pi_apply (i.1 + 1, j.1)).const_mul _))
    have hφε : Measurable φε := measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i.1).add ((measurable_pi_apply (i.1 + 1)).const_mul _)
    exact (hind_fs.comp hφX hφε).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun ω ↦ funext fun i ↦
        (prefixProcess_apply (fun k (ω : maOmega) ↦ ω.2 k + (1 / 2 : ℝ) * ω.2 (k + 1))
          n i ω).symm)
  · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    dsimp only [Γ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_smul, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    exact ⟨by linarith, by linarith⟩
  · have hsum_le : ∑ h ∈ Finset.range n, ‖Γ n (h : ℤ)‖ ≤ ‖Γ n 0‖ + ‖Γ n 1‖ := by
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := fun h hh ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          exact Finset.mem_range.mpr (by rcases hh with rfl | rfl <;> omega)
        rw [← Finset.sum_subset hsub (fun h _ hh ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
          dsimp only [Γ]; simp [hh.1, hh.2]), Finset.sum_pair (by decide)]; rfl
    have h0_le : ‖Γ n 0‖ ≤ 17 / 16 := by
      dsimp only [Γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      simpa using mul_le_mul_of_nonneg_left (l2_opNorm_one_le (Fin (p n)))
        (by norm_num : (0 : ℝ) ≤ 17 / 16)
    have h1_le : ‖Γ n 1‖ ≤ 1 / 4 := by
      dsimp only [Γ]; have h1z : |(1 : ℤ)| = 1 := by norm_num
      rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr fun h ↦ absurd h1z h,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      simpa using mul_le_mul_of_nonneg_left (l2_opNorm_one_le (Fin (p n)))
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  · have hmul_lin : (L n * (L n)ᵀ).toEuclideanLin u =
        (L n).toEuclideanLin ((L n)ᵀ.toEuclideanLin u) := by
      ext ik
      have h1 := Matrix.ofLp_toLpLin (p := 2) (q := 2) (L n * (L n)ᵀ) u
      have h2 := Matrix.ofLp_toLpLin (p := 2) (q := 2) (L n) ((L n)ᵀ.toEuclideanLin u)
      have h3 := Matrix.ofLp_toLpLin (p := 2) (q := 2) (L n)ᵀ u
      change ((L n * (L n)ᵀ).toEuclideanLin u).ofLp ik =
        ((L n).toEuclideanLin ((L n)ᵀ.toEuclideanLin u)).ofLp ik
      rw [h1, h2, h3]; simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← hL_cov n, hmul_lin, ← Matrix.conjTranspose_eq_transpose_of_trivial (L n),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    have hLtu : ‖(L n).toEuclideanLin.adjoint u‖ ^ 2 =
        ∑ k : Fin (n + 1), ∑ j : Fin (p n),
          ((if hk : k.1 < n then u (⟨k.1, hk⟩, j) else 0) +
            (1 / 4 : ℝ) * (if hk0 : 0 < k.1 then u (⟨k.1 - 1, by omega⟩, j) else 0)) ^ 2 := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      change (((L n)ᵀ.toEuclideanLin u).ofLp (k, j)) ^ 2 = _
      rw [toEuclideanLin_apply]
      simp only [Matrix.transpose_apply, L, Matrix.of_apply, Fintype.sum_prod_type,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hsplit : (∑ i : Fin n, maStep i.1 k.1 * u (i, j)) =
          (∑ i : Fin n, if i.1 = k.1 then u (i, j) else 0) +
            (1 / 4 : ℝ) * ∑ i : Fin n, if i.1 + 1 = k.1 then u (i, j) else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : i.1 = k.1
        · simp [maStep, h1]
        · by_cases h2 : i.1 + 1 = k.1 <;> simp [maStep, h1, h2]
      have ht1 : (∑ i : Fin n, if i.1 = k.1 then u (i, j) else 0) =
          if hk : k.1 < n then u (⟨k.1, hk⟩, j) else 0 := by
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k.1, hk⟩
            (fun i _ hi ↦ by simp [show i.1 ≠ k.1 from fun h ↦ hi (Fin.ext h)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ k.1 by omega]
      have ht2 : (∑ i : Fin n, if i.1 + 1 = k.1 then u (i, j) else 0) =
          if hk0 : 0 < k.1 then u (⟨k.1 - 1, by omega⟩, j) else 0 := by
        split_ifs with hk0
        · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩
            (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hi)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [show k.1 - 1 + 1 = k.1 by omega]
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 + 1 ≠ k.1 by omega]
      rw [hsplit, ht1, ht2]
    rw [hLtu, EuclideanSpace.norm_sq_eq, (Fintype.sum_prod_type _).trans Finset.sum_comm,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let a : Fin (n + 1) → ℝ := fun k ↦ if hk : k.1 < n then u (⟨k.1, hk⟩, j) else 0
    let b : Fin (n + 1) → ℝ := fun k ↦ if hk0 : 0 < k.1 then u (⟨k.1 - 1, by omega⟩, j) else 0
    have hsum_a : ∑ k : Fin (n + 1), a k ^ 2 = ∑ i : Fin n, ‖u (i, j)‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc]; simp [a, Real.norm_eq_abs, sq_abs]
    have hsum_b : ∑ k : Fin (n + 1), b k ^ 2 = ∑ i : Fin n, ‖u (i, j)‖ ^ 2 := by
      rw [Fin.sum_univ_succ]; simp [b, Real.norm_eq_abs, sq_abs]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin (n + 1)) _ ↦
      show (3 / 4 : ℝ) * a k ^ 2 - (3 / 16 : ℝ) * b k ^ 2 ≤ (a k + (1 / 4 : ℝ) * b k) ^ 2 by
        nlinarith [sq_nonneg (a k + b k)]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [hsum_a, hsum_b] at hsum; linarith

/-- **Joint non-vacuity witness**: constructs a single nontrivial probability space `(maOmega,
maMeasure)` with genuinely serially correlated MA(1) Gaussian predictors (`Γ n 1 = (1/4) • 1 ≠ 0`)
and an independent 1-dependent, non-independent MA(1) error process satisfying all standing
assumptions (`AssumptionA1`–`AssumptionA5`, `ErrorUniformNonDegenerate`, `AssumptionB1`–
`AssumptionB4`, and nonempty `trueSupport ∈ realisticPatterns`) simultaneously. -/
theorem joint_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (p : ℕ → ℕ) (α τ_sq : ℕ → ℝ) (β₀_seq : ℕ → ℝ)
      (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
      (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
      (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ)
      (κ₁ κ₂ κ₃ K_ε δ : ℝ) (q : ℕ → ℝ) (τ : ℝ),
      AssumptionA1 p α ∧ AssumptionA2 P₀ X ε Γ κ₁ κ₂ ∧ AssumptionA3 P₀ ε κ₁ K_ε ∧
      ErrorUniformNonDegenerate P₀ ε κ₁ ∧
      AssumptionA4 α τ_sq (fun n ↦ embedTrueCoeffs β₀_seq (p n)) ∧
      AssumptionA5 P₀ α τ_sq (fun n ↦ embedTrueCoeffs β₀_seq (p n)) ε Γ κ₃ ∧
      AssumptionB1 p α δ ∧ AssumptionB2 P₀ X ε Γ κ₁ κ₂ ∧ AssumptionB3 P₀ ε ∧
      AssumptionB4 p α δ q τ ∧
      (∀ᶠ n : ℕ in atTop,
        trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) δ ∧
          (trueSupport (embedTrueCoeffs β₀_seq (p n))).Nonempty) ∧
      (∀ n : ℕ, 1 ≤ n → Γ n 1 ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → IsMDependent P₀ 1 (ε n)) ∧
      (∀ n : ℕ, 2 ≤ n → ¬ IsMDependent P₀ 0 (ε n)) := by
  let p := pLog; let α := alphaLog; let τ_sq : ℕ → ℝ := fun _ ↦ 1; let β₀_seq := eZeroSeq
  let ε_seq : ℕ → maOmega → ℝ := fun k ω ↦ ω.2 k + (1 / 2 : ℝ) * ω.2 (k + 1)
  let ε : ∀ n : ℕ, Fin n → maOmega → ℝ := prefixProcess ε_seq
  let X : ∀ n : ℕ, Fin n → maOmega → EuclideanSpace ℝ (Fin (p n)) := fun n i ω ↦
    WithLp.toLp 2 fun j : Fin (p n) ↦ ω.1 (i.1, j.1) + (1 / 4 : ℝ) * ω.1 (i.1 + 1, j.1)
  let Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ h ↦
    if h = 0 then (17 / 16 : ℝ) • 1 else if |h| = 1 then (1 / 4 : ℝ) • 1 else 0
  let q : ℕ → ℝ := fun n ↦ (p n : ℝ) ^ (-(α n) ^ (2 + (1 : ℝ)))
  have hW_meas : ∀ k : ℕ, Measurable (fun ω : maOmega ↦ ω.2 k) := fun k ↦
    (measurable_pi_apply k).comp measurable_snd
  have hW_law : ∀ k : ℕ, HasLaw (fun ω : maOmega ↦ ω.2 k) (gaussianReal 0 1) maMeasure := fun k ↦
    ⟨(hW_meas k).aemeasurable, by
      rw [show (fun ω : maOmega ↦ ω.2 k) = (Function.eval k) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_snd, maMeasure,
        (measurePreserving_snd (μ := gpMeasure) (ν := maErrorMeasure)).map_eq,
        maErrorMeasure, Measure.infinitePi_map_eval]⟩
  have hW_indep : iIndepFun (fun k (ω : maOmega) ↦ ω.2 k) maMeasure :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hW_law (Measurable.of_eval hW_meas).aemeasurable).mpr
      ⟨(Measurable.of_eval hW_meas).aemeasurable, by
        rw [show (fun (ω : maOmega) k ↦ ω.2 k) = Prod.snd from rfl, maMeasure,
          (measurePreserving_snd (μ := gpMeasure) (ν := maErrorMeasure)).map_eq,
          maErrorMeasure]⟩
  have hε_seq_meas : ∀ k : ℕ, Measurable (ε_seq k) := fun k ↦
    (hW_meas k).add ((hW_meas (k + 1)).const_mul _)
  have hW_stat : IsStationaryProcess (fun k (ω : maOmega) ↦ ω.2 k) maMeasure :=
    (isErgodicProcess_of_iIndepFun_identDistrib hW_indep fun k ↦
      ⟨(hW_meas k).aemeasurable, (hW_meas 0).aemeasurable,
        (hW_law k).map_eq.trans (hW_law 0).map_eq.symm⟩).isStationaryProcess
  have hε_stat_proc : IsStationaryProcess ε_seq maMeasure := by
    let Φ : (ℕ → ℝ) → ℝ := fun x ↦ x 0 + (1 / 2 : ℝ) * x 1
    have hΦ : Measurable Φ := (measurable_pi_apply 0).add ((measurable_pi_apply 1).const_mul _)
    have h := hW_stat.slidingBlockFactor hΦ
    rwa [show slidingBlockFactor Φ (fun k (ω : maOmega) ↦ ω.2 k) = ε_seq from funext fun k ↦
      funext fun ω ↦ by
        simp [slidingBlockFactor_apply, Φ, TauCeti.Probability.processShift_apply, ε_seq]] at h
  have hε_eq : ∀ n (i : Fin n), ε n i = ε_seq i.1 := fun n i ↦
    funext fun ω ↦ prefixProcess_apply ε_seq n i ω
  have hε_mdep : ∀ n : ℕ, 1 ≤ n → IsMDependent maMeasure 1 (ε n) := fun n _ ↦ by
    rw [isMDependent_iff]; intro A B hsep
    let SA : Finset ℕ := A.biUnion fun a : Fin n ↦ {a.1, a.1 + 1}
    let SB : Finset ℕ := B.biUnion fun b : Fin n ↦ {b.1, b.1 + 1}
    have hdisj : Disjoint SA SB := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
      rcases Finset.mem_biUnion.mp hkA with ⟨a, ha, hka⟩
      rcases Finset.mem_biUnion.mp hkB with ⟨b, hb, hkb⟩
      have h := hsep a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hka hkb
      omega
    let fA : (SA → ℝ) → (A → ℝ) := fun g a ↦
      g ⟨a.1.1, Finset.mem_biUnion.mpr ⟨a.1, a.2, by simp⟩⟩ +
        (1 / 2 : ℝ) * g ⟨a.1.1 + 1, Finset.mem_biUnion.mpr ⟨a.1, a.2, by simp⟩⟩
    let fB : (SB → ℝ) → (B → ℝ) := fun g b ↦
      g ⟨b.1.1, Finset.mem_biUnion.mpr ⟨b.1, b.2, by simp⟩⟩ +
        (1 / 2 : ℝ) * g ⟨b.1.1 + 1, Finset.mem_biUnion.mpr ⟨b.1, b.2, by simp⟩⟩
    have hfA : Measurable fA := measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply _).add ((measurable_pi_apply _).const_mul _)
    have hfB : Measurable fB := measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply _).add ((measurable_pi_apply _).const_mul _)
    exact ((hW_indep.indepFun_finset SA SB hdisj hW_meas).comp hfA hfB).congr
      (Filter.Eventually.of_forall fun ω ↦
        funext fun a ↦ (prefixProcess_apply ε_seq n a.1 ω).symm)
      (Filter.Eventually.of_forall fun ω ↦
        funext fun b ↦ (prefixProcess_apply ε_seq n b.1 ω).symm)
  have hW_lp : ∀ k : ℕ, MemLp (fun ω : maOmega ↦ ω.2 k) 2 maMeasure := fun k ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hW_meas k).aemeasurable).mp
      ((hW_law k).map_eq.symm ▸ memLp_id_gaussianReal 2)
  have hε_not_zero : ∀ n : ℕ, 2 ≤ n → ¬ IsMDependent maMeasure 0 (ε n) := fun n hn h0 ↦ by
    have hind01 := h0.indepFun (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
    have hW1s := (hW_lp 1).const_smul (1 / 2 : ℝ)
    have hW2s := (hW_lp 2).const_smul (1 / 2 : ℝ)
    have hε0_lp : MemLp (ε n ⟨0, by omega⟩) 2 maMeasure := by
      rw [hε_eq]; exact (hW_lp 0).add ((hW_lp 1).const_mul (1 / 2))
    have hε1_lp : MemLp (ε n ⟨1, by omega⟩) 2 maMeasure := by
      rw [hε_eq]; exact (hW_lp 1).add ((hW_lp 2).const_mul (1 / 2))
    have hcov0 := hind01.covariance_eq_zero hε0_lp hε1_lp
    have hcov_ij : ∀ i j : ℕ, i ≠ j →
        cov[fun ω : maOmega ↦ ω.2 i, fun ω : maOmega ↦ ω.2 j; maMeasure] = 0 := fun i j hij ↦
      (hW_indep.indepFun hij).covariance_eq_zero (hW_lp i) (hW_lp j)
    have hvar1 : cov[fun ω : maOmega ↦ ω.2 1, fun ω : maOmega ↦ ω.2 1; maMeasure] = 1 := by
      rw [covariance_self (hW_meas 1).aemeasurable, (hW_law 1).variance_eq,
        variance_id_gaussianReal]; simp
    have hε0_eq : ε n ⟨0, by omega⟩ =
        (fun ω : maOmega ↦ ω.2 0) + (1 / 2 : ℝ) • (fun ω : maOmega ↦ ω.2 1) :=
      funext fun ω ↦ by simp [hε_eq, ε_seq]
    have hε1_eq : ε n ⟨1, by omega⟩ =
        (fun ω : maOmega ↦ ω.2 1) + (1 / 2 : ℝ) • (fun ω : maOmega ↦ ω.2 2) :=
      funext fun ω ↦ by simp [hε_eq, ε_seq]
    have hcov_val : cov[ε n ⟨0, by omega⟩, ε n ⟨1, by omega⟩; maMeasure] = 1 / 2 := by
      rw [hε0_eq, hε1_eq, covariance_add_left (hW_lp 0) hW1s ((hW_lp 1).add hW2s),
        covariance_add_right (hW_lp 0) (hW_lp 1) hW2s,
        covariance_add_right hW1s (hW_lp 1) hW2s,
        covariance_smul_left, covariance_smul_left, covariance_smul_right, covariance_smul_right,
        hcov_ij 0 1 (by decide), hcov_ij 0 2 (by decide), hvar1, hcov_ij 1 2 (by decide)]
      norm_num
    linarith
  have hB3 : AssumptionB3 maMeasure ε := (assumptionB3_def _ _).mpr
    ⟨fun n _ ↦ isFiniteStationary_prefixProcess hε_stat_proc hε_seq_meas n, Or.inl ⟨1, hε_mdep⟩⟩
  obtain ⟨K_ε, _, hA3⟩ := assumptionB3_implies_assumptionA3 (κ₁ := 1 / 2) (by norm_num) hB3
  rcases ma_x_assumptionA2 with ⟨hA2, hΘ_min⟩
  have hEUN : ErrorUniformNonDegenerate maMeasure ε (1 / 2) :=
    errorUniformNonDegenerate_of_prefixProcess (by norm_num) (hε_seq_meas 0)
  have hp1 : ∀ n, 1 ≤ p n := fun n ↦ by dsimp [p]; have := pLog_ge_two n; omega
  have hp_bd : ∀ n : ℕ, 1 ≤ n → p n ≤ 4 * n ^ 2 := fun n hn ↦ by
    rcases lt_or_ge n 4 with hn4 | hn4
    · dsimp only [p]; rw [pLog_def]; interval_cases n <;> decide
    · have hp_r := pLog_le_real n
      have hlog_le : Real.log ((n : ℝ) + 4) ≤ (n : ℝ) + 3 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      exact_mod_cast (by nlinarith : (p n : ℝ) ≤ 4 * (n : ℝ) ^ 2)
  have hnp_ge : ∀ n : ℕ, 1 ≤ n → 1 ≤ Real.sqrt ((n : ℝ) * (p n : ℝ)) := fun n hn ↦ by
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp_r : (1 : ℝ) ≤ p n := by exact_mod_cast hp1 n
    exact Real.one_le_sqrt.mpr (by nlinarith)
  have hA4 : AssumptionA4 α τ_sq (fun n ↦ embedTrueCoeffs β₀_seq (p n)) := by
    rw [assumptionA4_def]; refine ⟨fun _ _ ↦ by dsimp [τ_sq]; norm_num, 1, one_pos, fun n hn ↦ ?_⟩
    rw [norm_embedTrueCoeffs_eZero (hp1 n)]; have ha1 := alphaLog_ge_one n
    have hnp := hnp_ge n hn
    dsimp [τ_sq]; nlinarith
  have hA5 : AssumptionA5 maMeasure α τ_sq (fun n ↦ embedTrueCoeffs β₀_seq (p n)) ε Γ
      (9 / 16) := by
    rw [assumptionA5_def]
    refine ⟨⟨4, by norm_num, fun n hn ↦ ?_⟩, ⟨fun n hn ↦ ?_, ∫ ω, |ε_seq 0 ω| ∂maMeasure,
      integral_nonneg fun _ ↦ abs_nonneg _, fun n hn ↦ by rw [hε_eq]⟩, ⟨by norm_num, hΘ_min⟩⟩
    · rw [norm_embedTrueCoeffs_eZero (hp1 n)]; have ha1 := alphaLog_ge_one n
      have hnp := hnp_ge n hn
      have hpb : (p n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast hp_bd n hn
      have hp_pos : (0 : ℝ) < p n := by exact_mod_cast hp1 n
      exact ⟨by dsimp [τ_sq]; nlinarith, by dsimp [τ_sq]; rw [le_div_iff₀ hp_pos]; linarith⟩
    · rw [hε_eq]
      exact ((hW_lp 0).integrable one_le_two).add
        (((hW_lp 1).integrable one_le_two).const_mul (1 / 2))
  have hΓ1_ne : ∀ n : ℕ, 1 ≤ n → Γ n 1 ≠ 0 := fun n _ h ↦ by
    have h00 := congr_fun (congr_fun h ⟨0, hp1 n⟩) ⟨0, hp1 n⟩; simp [Γ] at h00
  exact ⟨maOmega, inferInstance, maMeasure, inferInstance, p, α, τ_sq, β₀_seq, ε, X, Γ,
    1 / 2, 2, 9 / 16, K_ε, 1, q, 1, assumptionA1_pLog_alphaLog, hA2, hA3, hEUN, hA4, hA5,
    assumptionB1_pLog_alphaLog, (assumptionB2_iff_assumptionA2 _ _ _ _ _ _).mpr hA2, hB3,
    (assumptionB4_def p α 1 q 1).mpr ⟨one_pos, fun _ _ ↦ rfl⟩,
    pLog_two_cards_mem_realisticPatterns.mono (fun _ h ↦ h.1), hΓ1_ne, hε_mdep, hε_not_zero⟩

end Papers.arxiv_2412_05673
