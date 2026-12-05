module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16734.NonlinearRadius

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# High-Probability Contraction and $n$-Step Jacobian Bounds (`arXiv:2403.16734v1`, Section 4.3)

Formalization of `Lemma 4.10` Part 2 (`\label{lem:rr}`, `\label{eq:rr_b}`), `Lemma 4.11` Parts 1a
and 1b (`\label{eq:sig_rs}`, `\label{eq:sig_rs_1}`), the deterministic matrix-norm bound of
`Lemma 4.11` Part 2 (`main.tex:1079`--`1086`), and the Gaussian norm-squared tail bounds
(`main.tex:1090`--`1095`) from Ye, Lin, Chang, and Zhang (`arXiv:2403.16734v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16734.random_radius_contraction_high_prob`: `Lemma 4.10` Part 2
  (`\label{lem:rr}`, `\label{eq:rr_b}`).
* `Papers.arxiv_2403_16734.greedy_jacErr_repeat_bound`: `Lemma 4.11` Part 1a (`\label{eq:sig_rs}`).
* `Papers.arxiv_2403_16734.greedy_jacErr_n_step_bound`: `Lemma 4.11` Part 1b
  (`\label{eq:sig_rs_1}`).
* `Papers.arxiv_2403_16734.random_jacErr_n_step_det_bound`: deterministic matrix-norm bound in
  `Lemma 4.11` Part 2 (`main.tex:1079`--`1086`).
* `Papers.«arxiv-2403.16734».chi_sq_tail_bound`: Chi-square upper tail bound (`main.tex:1090`).
* `Papers.«arxiv-2403.16734».gaussian_norm_sq_tail_bound`: union Gaussian norm-squared tail bound
  (`main.tex:1093`--`1095`).

## Source correspondence

* `main.tex`:
  * `\label{lem:rr}`, `\label{eq:rr_b}`: `random_radius_contraction_high_prob`.
  * `\label{eq:sig_rs}`: `greedy_jacErr_repeat_bound`.
  * `\label{eq:sig_rs_1}`: `greedy_jacErr_n_step_bound`.
  * `main.tex:1079`--`1086`: `random_jacErr_n_step_det_bound`.
  * `main.tex:1090`--`1095`: `chi_sq_tail_bound`, `gaussian_norm_sq_tail_bound`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16734

section RandomRadiusTail

variable {n : ℕ}

private lemma one_le_cast_of_nonempty' [Nonempty (Fin n)] : (1 : ℝ) ≤ n := by
  have h := Fintype.card_pos (α := Fin n); rw [Fintype.card_fin] at h; exact Nat.one_le_cast.mpr h

private lemma geom_sum_half_le' (k : ℕ) : ∑ t ∈ Finset.range k, (1 / 2 : ℝ) ^ t ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  norm_num; linarith

private lemma measurable_sum {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ S, Measurable (f i)) : Measurable (fun a ↦ ∑ i ∈ S, f i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_prod {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ S, Measurable (f i)) : Measurable (fun a ↦ ∏ i ∈ S, f i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_matrix_inv_entry (i j : Fin n) :
    Measurable (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B⁻¹ i j) := by
  have hdet : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det) := by
    simp_rw [Matrix.det_apply]
    exact measurable_sum Finset.univ _ fun σ _ ↦ Measurable.const_smul (measurable_prod Finset.univ
      _ fun k _ ↦ (measurable_pi_apply k).comp (measurable_pi_apply (σ k))) _
  have hadj : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate i j) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine measurable_sum Finset.univ _ fun σ _ ↦ Measurable.const_smul
      (measurable_prod Finset.univ _ fun k _ ↦ ?_) _
    simp only [Matrix.updateRow_apply]
    by_cases hk : σ k = j
    · subst hk; simp [measurable_const]
    · simp only [hk, ↓reduceIte]; exact (measurable_pi_apply k).comp (measurable_pi_apply (σ k))
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact hdet.inv.mul hadj

private lemma measurable_aaaUpdate :
    Measurable (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) ↦ aaaUpdate q.1.1 q.1.2 q.2) := by
  simp only [aaaUpdate_def]
  have hB : ∀ i j, Measurable (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) ↦ q.1.1 i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hJ : ∀ i j, Measurable (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) ↦ q.1.2 i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hR : ∀ i j, Measurable (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) ↦ (q.1.2 - q.1.1) i j) := fun i j ↦ by
    simp only [Matrix.sub_apply]; exact (hJ i j).sub (hB i j)
  have hs : ∀ j, Measurable (fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) ↦ q.2.ofLp j) := fun j ↦
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp measurable_snd)
  have hcond : MeasurableSet {q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) | (q.1.2 - q.1.1) *ᵥ q.2.ofLp ≠ 0} :=
    isClosed_singleton.measurableSet.compl.preimage (measurable_pi_iff.mpr fun i ↦
      measurable_sum Finset.univ _ fun j _ ↦ (hR i j).mul (hs j))
  refine Measurable.ite hcond (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_fst.comp measurable_fst)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  refine (hB i j).add (Measurable.mul ?_ ?_)
  · refine (measurable_sum Finset.univ _ fun a _ ↦ (hs a).mul
      (measurable_sum Finset.univ _ fun b _ ↦
        (measurable_sum Finset.univ _ fun c _ ↦ (hR c a).mul (hR c b)).mul (hs b))).inv
  · exact measurable_sum Finset.univ _ fun a _ ↦ (measurable_sum Finset.univ _ fun b _ ↦
      (measurable_sum Finset.univ _ fun c _ ↦ (hR i c).mul ((hs c).mul (hs b))).mul (hR a b)).mul
      (hR a j)

private lemma randomAAAStep_measurable
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hF : HasDifferentiableJacobian F J) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) ↦ randomAAAStep F J p.1 p.2) := by
  have hF' := (hasDifferentiableJacobian_iff F J).mp hF
  have hF_meas : Measurable F :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hF' x).continuousAt).measurable
  have hJ_meas : Measurable J := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hentry : (fun x ↦ J x i j) = fun x ↦ (fderiv ℝ F x (stdBasisVec j)).ofLp i := by
      ext x; rw [(hF' x).fderiv, Matrix.ofLp_toEuclideanCLM, stdBasisVec_def, WithLp.ofLp_toLp]
      simp [Matrix.mulVec_single]
    rw [hentry]; exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp
      (measurable_fderiv_apply_const ℝ F (stdBasisVec j)))
  simp only [randomAAAStep_def]
  refine Measurable.prodMk ?_ (measurable_aaaUpdate.comp (Measurable.prodMk
    (Measurable.prodMk (measurable_snd.comp measurable_fst)
      (hJ_meas.comp (measurable_fst.comp measurable_fst))) measurable_snd))
  refine (measurable_fst.comp measurable_fst).sub
    ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_))
  simp only [Matrix.mulVec, dotProduct]
  exact measurable_sum Finset.univ _ fun j _ ↦
    ((measurable_matrix_inv_entry i j).comp (measurable_snd.comp measurable_fst)).mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp
        (hF_meas.comp (measurable_fst.comp measurable_fst))))

private lemma randomAAAIter_factor_prefix
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hF : HasDifferentiableJacobian F J)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) →
        EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ,
      Measurable g ∧
      ∀ ω : ℕ → EuclideanSpace ℝ (Fin n),
        randomAAAIter F J x₀ B₀ ω k = g (fun i : Fin k ↦ ω i.1) := by
  induction k with
  | zero => exact ⟨fun _ ↦ (x₀, B₀), measurable_const, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨g, hg_meas, hg_eq⟩ := ih
    let proj : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) →
        Fin k → EuclideanSpace ℝ (Fin n) := fun v i ↦ v i.castSucc
    have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    refine ⟨fun v ↦ randomAAAStep F J (g (proj v)) (v (Fin.last k)), ?_, fun ω ↦ ?_⟩
    · exact (randomAAAStep_measurable hF).comp
        (Measurable.prodMk (hg_meas.comp hproj) (measurable_pi_apply _))
    · rw [randomAAAIter_succ, hg_eq]; rfl

private lemma indepFun_randomAAAIter_coord
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hF : HasDifferentiableJacobian F J)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    IndepFun (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ randomAAAIter F J x₀ B₀ ω k)
      (fun ω ↦ ω k) (gaussSeqMeasure n) := by
  obtain ⟨g, hg_meas, hg_eq⟩ := randomAAAIter_factor_prefix hF x₀ B₀ k
  have hpi : iIndepFun (fun (m : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) ↦ ω m)
      (gaussSeqMeasure n) := by
    rw [gaussSeqMeasure_def]; exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  let S : Finset ℕ := Finset.univ.image (fun i : Fin k ↦ i.1); let T : Finset ℕ := {k}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]; rintro ⟨i, _, hi⟩; omega
  have hind_ST := hpi.indepFun_finset S T hdisj (fun m ↦ measurable_pi_apply m)
  let φ₁ : (S → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
    fun v ↦ g (fun i : Fin k ↦ v ⟨i.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  let φ₂ : (T → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ w ⟨k, Finset.mem_singleton_self k⟩
  have hφ₁ : Measurable φ₁ :=
    hg_meas.comp (measurable_pi_iff.mpr fun i : Fin k ↦
      measurable_pi_apply (⟨i.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S))
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : T)
  have hcomp := hind_ST.comp hφ₁ hφ₂
  have hL : (φ₁ ∘ fun (ω : ℕ → EuclideanSpace ℝ (Fin n)) (m : S) ↦ ω m.1) =
      fun ω ↦ randomAAAIter F J x₀ B₀ ω k :=
    funext fun ω ↦ (hg_eq ω).symm
  have hR : (φ₂ ∘ fun (ω : ℕ → EuclideanSpace ℝ (Fin n)) (m : T) ↦ ω m.1) = fun ω ↦ ω k := rfl
  rwa [hL, hR] at hcomp

/-- Measurability of the `k`-th iterate of `randomAAAIter` when `F` has differentiable Jacobian
`J`. -/
theorem measurable_randomAAAIter
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hF : HasDifferentiableJacobian F J)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ randomAAAIter F J x₀ B₀ ω k) := by
  obtain ⟨g, hg_meas, hg_eq⟩ := randomAAAIter_factor_prefix hF x₀ B₀ k
  have hfun : (fun ω ↦ randomAAAIter F J x₀ B₀ ω k) = g ∘ fun ω (i : Fin k) ↦ ω i.1 := by
    funext ω; exact hg_eq ω
  rw [hfun]; exact hg_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)

/-- Measurability of the iterate error radius `errRadius (iter k).1 x*` along `randomAAAIter`. -/
theorem measurable_errRadius_randomAAAIter
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hF : HasDifferentiableJacobian F J)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦
      errRadius (randomAAAIter F J x₀ B₀ ω k).1 xStar) := by
  simp_rw [errRadius_def]
  exact measurable_norm.comp ((measurable_fst.comp (measurable_randomAAAIter hF x₀ B₀ k)).sub
    measurable_const)

/-- Measurability of the Jacobian error `jacErrNorm (iter k).2 JStar` along `randomAAAIter`. -/
theorem measurable_jacErrNorm_randomAAAIter
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hF : HasDifferentiableJacobian F J)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ JStar : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦
      jacErrNorm (randomAAAIter F J x₀ B₀ ω k).2 JStar) := by
  simp_rw [jacErrNorm_def, frobeniusNorm_def]
  refine Real.continuous_sqrt.measurable.comp (measurable_sum Finset.univ _ fun i _ ↦
    measurable_sum Finset.univ _ fun j _ ↦ ?_)
  simp only [Matrix.sub_apply]
  have hij : Measurable (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i j) :=
    Measurable.comp (g := fun row : Fin n → ℝ ↦ row j)
      (measurable_pi_apply j) (measurable_pi_apply i)
  exact ((hij.comp (measurable_snd.comp (measurable_randomAAAIter hF x₀ B₀ k))).sub
    measurable_const).pow_const 2

/-- **Lemma 4.10, Part 2 (`\label{lem:rr}`, `\label{eq:rr_b}`)**: Under `n c M r_0 ≤ 1 / 24`,
`c (σ_0 + 4 M r_0) ≤ 1 / 3`, and `0 < δ < 1`, random Gaussian `AAA` satisfies
`r_{k+1} ≤ 24 n² δ⁻¹ (1 - 1 / (4 n + 1))^k c (σ_0 + 3 M r_0) r_k` for all `k` simultaneously with
probability at least `1 - δ`. -/
theorem random_radius_contraction_high_prob [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (gaussSeqMeasure n).real {ω | ∀ k,
      errRadius (randomAAAIter F J x₀ B₀ ω (k + 1)).1 xStar ≤
        24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k *
          invJacNorm (J xStar) * (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar) *
          errRadius (randomAAAIter F J x₀ B₀ ω k).1 xStar} ≥ 1 - δ := by
  set P := gaussSeqMeasure n; set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set c := invJacNorm (J xStar); set r₀ := errRadius x₀ xStar; set σ₀ := jacErrNorm B₀ (J xStar)
  have hc : 0 ≤ c := by dsimp only [c]; rw [invJacNorm_def]; exact opNorm_nonneg _
  have hr₀ : 0 ≤ r₀ := by dsimp only [r₀]; rw [errRadius_def]; exact norm_nonneg _
  have hσ₀ : 0 ≤ σ₀ := by dsimp only [σ₀]; rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty'
  have hn_pos : (0 : ℝ) < n := by linarith
  let r : (ℕ → EuclideanSpace ℝ (Fin n)) → ℕ → ℝ :=
    fun ω k ↦ errRadius (randomAAAIter F J x₀ B₀ ω k).1 xStar
  let σ : (ℕ → EuclideanSpace ℝ (Fin n)) → ℕ → ℝ :=
    fun ω k ↦ jacErrNorm (randomAAAIter F J x₀ B₀ ω k).2 (J xStar)
  let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → ℝ := fun k ω ↦ σ ω k + 3 * M * r ω k
  have hr_nn : ∀ ω k, 0 ≤ r ω k := fun ω k ↦ by
    dsimp only [r]; rw [errRadius_def]; exact norm_nonneg _
  have hσ_nn : ∀ ω k, 0 ≤ σ ω k := fun ω k ↦ by
    dsimp only [σ]; rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _
  have hY_nn : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦ by positivity [hσ_nn ω k, hr_nn ω k]
  have hhalf := fun ω k ↦ radius_halving_of_init hF hLip hRoot x₀ B₀ ω hInit k
  have hr_le_r₀ : ∀ ω k, r ω k ≤ r₀ := fun ω k ↦ by
    induction k with
    | zero => simp [r, r₀]
    | succ k ih => linarith [(hhalf ω k).1, hr_nn ω k]
  have hY_le_C : ∀ k ω, Y k ω ≤ σ₀ + 5 * M * r₀ := fun k ω ↦ by
    have hpow : ∀ t, r ω t ≤ (1 / 2 : ℝ) ^ t * r₀ := fun t ↦ by
      induction t with
      | zero => simp [r, r₀]
      | succ t iht =>
        exact (hhalf ω t).1.trans ((div_le_div_of_nonneg_right iht zero_le_two).trans_eq (by ring))
    have hsum : ∑ t ∈ Finset.range k, r ω t ≤ 2 * r₀ :=
      (Finset.sum_le_sum fun t _ ↦ hpow t).trans ((Finset.sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (geom_sum_half_le' k) hr₀))
    have hσ0_eq : σ ω 0 = σ₀ := by simp [σ, σ₀]
    have hσk : σ ω k ≤ σ₀ + 2 * M * r₀ := by
      have := mul_le_mul_of_nonneg_left hsum hM; linarith [(hhalf ω k).2.1]
    have hrk := hr_le_r₀ ω k; have hMr : 0 ≤ M * r₀ := mul_nonneg hM hr₀
    dsimp only [Y]; nlinarith
  have hiter_meas : ∀ k, Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦
      randomAAAIter F J x₀ B₀ ω k) := fun k ↦ by
    obtain ⟨g, hg_meas, hg_eq⟩ := randomAAAIter_factor_prefix hF x₀ B₀ k
    have hfun : (fun ω ↦ randomAAAIter F J x₀ B₀ ω k) = g ∘ fun ω (i : Fin k) ↦ ω i.1 := by
      funext ω; exact hg_eq ω
    rw [hfun]; exact hg_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  have hfrob_sub_meas : Measurable (fun B : Matrix (Fin n) (Fin n) ℝ ↦
      frobeniusNorm (B - J xStar)) := by
    simp_rw [frobeniusNorm_def]
    refine Real.continuous_sqrt.measurable.comp (measurable_sum Finset.univ _ fun i _ ↦
      measurable_sum Finset.univ _ fun j _ ↦ ?_)
    simp only [Matrix.sub_apply]
    have hij : Measurable (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i j) :=
      Measurable.comp (g := fun row : Fin n → ℝ ↦ row j)
        (measurable_pi_apply j) (measurable_pi_apply i)
    exact (hij.sub measurable_const).pow_const 2
  have hr_meas : ∀ k, Measurable (fun ω ↦ r ω k) := fun k ↦ by
    simp_rw [r, errRadius_def]
    exact measurable_norm.comp ((measurable_fst.comp (hiter_meas k)).sub measurable_const)
  have hσ_meas : ∀ k, Measurable (fun ω ↦ σ ω k) := fun k ↦ by
    simp_rw [σ, jacErrNorm_def]; exact hfrob_sub_meas.comp (measurable_snd.comp (hiter_meas k))
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ (hσ_meas k).add ((hr_meas k).const_mul _)
  set C := σ₀ + 5 * M * r₀
  have hY_int : ∀ k, Integrable (Y k) P := fun k ↦
    Integrable.of_bound (hY_meas k).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hY_nn k ω)]; exact hY_le_C k ω)
  have hr_int : ∀ k, Integrable (fun ω ↦ r ω k) P := fun k ↦
    Integrable.of_bound (hr_meas k).aestronglyMeasurable r₀
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn ω k)]; exact hr_le_r₀ ω k)
  have hσ_int : ∀ k, Integrable (fun ω ↦ σ ω k) P := fun k ↦
    Integrable.of_bound (hσ_meas k).aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hσ_nn ω k)]
      have : 0 ≤ 3 * M * r ω k := by positivity [hr_nn ω k]
      linarith [hY_le_C k ω])
  have hr_step_pt : ∀ ω k,
      r ω (k + 1) ≤ ((3 * c * M * r ω k / 2 + c * σ ω k) /
        (1 - c * (σ ω k + M * r ω k))) * r ω k := fun ω k ↦ by
    have h1 := (one_step_radius_bound hF hLip hRoot
      (randomAAAIter F J x₀ B₀ ω k).1 (randomAAAIter F J x₀ B₀ ω k).2
      (lt_of_le_of_lt (hhalf ω k).2.2 (by norm_num))).2
    simpa only [r, σ, randomAAAIter_succ, randomAAAStep_def] using h1
  let Φ : (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ jacErrNorm (aaaUpdate p.1.2 (J p.1.1) p.2) (J xStar)
  have hΦ_meas : Measurable Φ := by
    have h2 : Φ = fun p ↦ frobeniusNorm ((randomAAAStep F J p.1 p.2).2 - J xStar) :=
      funext fun p ↦ by simp [Φ, jacErrNorm_def, randomAAAStep_def]
    rw [h2]; exact hfrob_sub_meas.comp (measurable_snd.comp (randomAAAStep_measurable hF))
  have hcond_exp : ∀ k, ∫ ω, σ ω (k + 1) ∂P ≤
      (1 - 1 / (2 * (n : ℝ))) * (∫ ω, σ ω k ∂P) +
        (2 - 1 / (2 * (n : ℝ))) * M * (∫ ω, r ω k ∂P) := fun k ↦ by
    let Ψ : (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) ×
        EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ min (Φ p) C
    have hΨ_meas : Measurable Ψ := hΦ_meas.min measurable_const
    have hΨ_nn : ∀ p, 0 ≤ Ψ p := fun p ↦ le_min
      (by dsimp only [Φ]; rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _)
      (by dsimp only [C]; positivity)
    have hΨ_bound : ∀ p, ‖Ψ p‖ ≤ C := fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_nn p)]; exact min_le_right _ _
    have hΨ_eq_σ : ∀ ω, Ψ (randomAAAIter F J x₀ B₀ ω k, ω k) = σ ω (k + 1) := fun ω ↦ by
      have hΦ_eq : Φ (randomAAAIter F J x₀ B₀ ω k, ω k) = σ ω (k + 1) := by
        simp only [Φ, σ, randomAAAIter_succ, randomAAAStep_def]
      dsimp only [Ψ]; rw [hΦ_eq]; refine min_eq_left ?_
      have : 0 ≤ 3 * M * r ω (k + 1) := by positivity [hr_nn ω (k + 1)]
      linarith [hY_le_C (k + 1) ω]
    have hind := indepFun_randomAAAIter_coord hF x₀ B₀ k
    have hprod_map : P.map (fun ω ↦ (randomAAAIter F J x₀ B₀ ω k, ω k)) =
        (P.map (fun ω ↦ randomAAAIter F J x₀ B₀ ω k)).prod μ := by
      rw [hind.map_prod_eq_prod_map_map
        (hiter_meas k).aemeasurable (measurable_pi_apply k).aemeasurable]
      congr 1; rw [gaussSeqMeasure_def, Measure.infinitePi_map_eval]
    have hΨ_int_prod : Integrable Ψ ((P.map (fun ω ↦ randomAAAIter F J x₀ B₀ ω k)).prod μ) :=
      Integrable.of_bound hΨ_meas.aestronglyMeasurable C (ae_of_all _ hΨ_bound)
    have hFubini : ∫ ω, σ ω (k + 1) ∂P =
        ∫ ω, (∫ s, Ψ (randomAAAIter F J x₀ B₀ ω k, s) ∂μ) ∂P := by
      calc ∫ ω, σ ω (k + 1) ∂P
          = ∫ ω, Ψ (randomAAAIter F J x₀ B₀ ω k, ω k) ∂P := by simp_rw [hΨ_eq_σ]
        _ = ∫ p, Ψ p ∂(P.map (fun ω ↦ (randomAAAIter F J x₀ B₀ ω k, ω k))) :=
            (integral_map (Measurable.prodMk (hiter_meas k) (measurable_pi_apply k)).aemeasurable
              hΨ_meas.aestronglyMeasurable).symm
        _ = ∫ st, (∫ s, Ψ (st, s) ∂μ) ∂(P.map (fun ω ↦ randomAAAIter F J x₀ B₀ ω k)) := by
            rw [hprod_map]; exact MeasureTheory.integral_prod Ψ hΨ_int_prod
        _ = ∫ ω, (∫ s, Ψ (randomAAAIter F J x₀ B₀ ω k, s) ∂μ) ∂P :=
            integral_map (hiter_meas k).aemeasurable
              (hΨ_int_prod.integral_prod_left.aestronglyMeasurable)
    rw [hFubini, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hσ_int k).const_mul _) ((hr_int k).const_mul _)]
    refine integral_mono ((hΨ_int_prod.integral_prod_left).comp_measurable (hiter_meas k))
      (((hσ_int k).const_mul _).add ((hr_int k).const_mul _)) fun ω ↦ ?_
    set st := randomAAAIter F J x₀ B₀ ω k
    have hΦs_int : Integrable (fun s ↦ Φ (st, s)) μ :=
      Integrable.of_bound
        (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (jacErrNorm st.2 (J xStar) + M * errRadius st.1 xStar) (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (by dsimp only [Φ]; rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _)]
          exact jacErr_step_le hLip st.1 st.2 s)
    have hΨs_int : Integrable (fun s ↦ Ψ (st, s)) μ :=
      Integrable.of_bound
        (hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (ae_of_all _ fun s ↦ hΨ_bound (st, s))
    exact (integral_mono hΨs_int hΦs_int fun s ↦ min_le_left _ _).trans
      (random_jacErr_cond_exp_bound hLip st.1 st.2)
  have hY_exp_step : ∀ k, ∫ ω, Y (k + 1) ω ∂P ≤ (1 - 1 / (4 * (n : ℝ))) * ∫ ω, Y k ω ∂P :=
    fun k ↦ by
      have hpt : ∀ ω, ((1 - 1 / (2 * (n : ℝ))) * σ ω k + (2 - 1 / (2 * (n : ℝ))) * M * r ω k) +
          (3 * M) * r ω (k + 1) ≤ (1 - 1 / (4 * (n : ℝ))) * Y k ω := fun ω ↦
        (combined_step_algebra hc hM (hσ_nn ω k) (hr_nn ω k)
          ((mul_le_mul_of_nonneg_left (hr_le_r₀ ω k) (by positivity)).trans hSmall)
          (hhalf ω k).2.2 (hr_step_pt ω k) le_rfl).2
      have hmono : ∫ ω, (((1 - 1 / (2 * (n : ℝ))) * σ ω k +
            (2 - 1 / (2 * (n : ℝ))) * M * r ω k) + (3 * M) * r ω (k + 1)) ∂P ≤
          ∫ ω, (1 - 1 / (4 * (n : ℝ))) * Y k ω ∂P :=
        integral_mono ((((hσ_int k).const_mul _).add ((hr_int k).const_mul _)).add
          ((hr_int (k + 1)).const_mul _)) ((hY_int k).const_mul _) hpt
      rw [integral_add
          (f := fun ω ↦ (1 - 1 / (2 * (n : ℝ))) * σ ω k + (2 - 1 / (2 * (n : ℝ))) * M * r ω k)
          (g := fun ω ↦ (3 * M) * r ω (k + 1))
          (((hσ_int k).const_mul _).add ((hr_int k).const_mul _)) ((hr_int (k + 1)).const_mul _),
        integral_add (f := fun ω ↦ (1 - 1 / (2 * (n : ℝ))) * σ ω k)
          (g := fun ω ↦ (2 - 1 / (2 * (n : ℝ))) * M * r ω k)
          ((hσ_int k).const_mul _) ((hr_int k).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have h3 : ∫ ω, Y (k + 1) ω ∂P = (∫ ω, σ ω (k + 1) ∂P) + 3 * M * (∫ ω, r ω (k + 1) ∂P) := by
        simp only [Y]
        rw [integral_add (hσ_int (k + 1)) ((hr_int (k + 1)).const_mul _), integral_const_mul]
      linarith [hcond_exp k, h3]
  set S₀ := σ₀ + 3 * M * r₀
  have hY_exp : ∀ k, ∫ ω, Y k ω ∂P ≤ (1 - 1 / (4 * (n : ℝ))) ^ k * S₀ := fun k ↦ by
    induction k with
    | zero =>
      have h0 : Y 0 = fun _ ↦ S₀ := by ext ω; simp [Y, S₀, σ, r, σ₀, r₀]
      rw [h0, integral_const]; simp
    | succ k ih =>
      have hnn : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := by
        have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        linarith
      exact (hY_exp_step k).trans ((mul_le_mul_of_nonneg_left ih hnn).trans_eq (by ring))
  have hstep_from_Y : ∀ ω k, r ω (k + 1) ≤ (3 / 2 : ℝ) * c * Y k ω * r ω k := fun ω k ↦
    (combined_step_algebra hc hM (hσ_nn ω k) (hr_nn ω k)
      ((mul_le_mul_of_nonneg_left (hr_le_r₀ ω k) (by positivity)).trans hSmall)
      (hhalf ω k).2.2 (hr_step_pt ω k) le_rfl).1
  by_cases hS₀ : S₀ = 0
  · have hsub : Set.univ ⊆ {ω | ∀ k,
        r ω (k + 1) ≤ 24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k *
          c * S₀ * r ω k} := fun ω _ k ↦ by
      have hY0 : Y k ω = 0 := by
        have : 0 ≤ 3 * M * r₀ := by positivity
        have hC0 : C = 0 := by dsimp only [C]; linarith
        linarith [hY_nn k ω, hY_le_C k ω]
      have hr1 : r ω (k + 1) ≤ 0 := (hstep_from_Y ω k).trans_eq (by rw [hY0]; ring)
      rw [hS₀]; linarith [show 24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k *
        c * 0 * r ω k = 0 by ring]
    calc 1 - δ ≤ 1 := by linarith
      _ = P.real Set.univ := by simp [measureReal_def]
      _ ≤ P.real _ := measureReal_mono hsub
  · have hS₀_pos : 0 < S₀ := lt_of_le_of_ne (by dsimp only [S₀]; positivity) (Ne.symm hS₀)
    let T : ℕ → ℝ := fun k ↦ 16 * (n : ℝ) ^ 2 * δ⁻¹ * S₀ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k
    have h4n1_pos : 0 < 1 - 1 / (4 * (n : ℝ) + 1) := by
      have : 1 / (4 * (n : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hT_pos : ∀ k, 0 < T k := fun k ↦ by dsimp only [T]; positivity [pow_pos h4n1_pos k]
    let E : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin n)) := fun k ↦ {ω | T k ≤ Y k ω}
    have hratio : (1 - 1 / (4 * (n : ℝ))) / (1 - 1 / (4 * (n : ℝ) + 1)) =
        1 - 1 / (16 * (n : ℝ) ^ 2) := by
      have h4n : 4 * (n : ℝ) ≠ 0 := by positivity
      have h4n1 : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
      have h16n : 16 * (n : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    let q : ℝ := 1 - 1 / (16 * (n : ℝ) ^ 2)
    have hq_nn : 0 ≤ q := by
      dsimp only [q]; have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have : 1 / (16 * (n : ℝ) ^ 2) ≤ 1 / 16 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hq_lt_one : q < 1 := sub_lt_self 1 (by positivity)
    have hE_bound : ∀ k, P.real (E k) ≤ (δ / (16 * (n : ℝ) ^ 2)) * q ^ k := fun k ↦ by
      have hdiv := (le_div_iff₀' (hT_pos k)).mpr
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hY_nn k)) (hY_int k) (T k))
      calc P.real (E k) ≤ (∫ ω, Y k ω ∂P) / T k := hdiv
        _ ≤ ((1 - 1 / (4 * (n : ℝ))) ^ k * S₀) / T k :=
            div_le_div_of_nonneg_right (hY_exp k) (hT_pos k).le
        _ = (δ / (16 * (n : ℝ) ^ 2)) * q ^ k := by
            dsimp only [q]; rw [← hratio]; dsimp only [T]; rw [div_pow]
            have := hS₀_pos.ne'; have := hn_pos.ne'; have := hδ₀.ne'
            have := (pow_pos h4n1_pos k).ne'; field_simp
    have hunion_le : P.real (⋃ k : ℕ, E k) ≤ δ := by
      have htsum_eq : ∑' k : ℕ, (δ / (16 * (n : ℝ) ^ 2)) * q ^ k = δ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt_one,
          show 1 - q = 1 / (16 * (n : ℝ) ^ 2) by dsimp only [q]; ring]
        have := hn_pos.ne'; field_simp
      have hsummable : Summable (fun k : ℕ ↦ (δ / (16 * (n : ℝ) ^ 2)) * q ^ k) :=
        (summable_geometric_of_lt_one hq_nn hq_lt_one).mul_left _
      have hmeas_union : P (⋃ k : ℕ, E k) ≤ ENNReal.ofReal δ := by
        calc P (⋃ k : ℕ, E k) ≤ ∑' k : ℕ, P (E k) := measure_iUnion_le E
          _ ≤ ∑' k : ℕ, ENNReal.ofReal ((δ / (16 * (n : ℝ) ^ 2)) * q ^ k) :=
              tsum_le_tsum fun k ↦ by
                rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hE_bound k)
          _ = ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsummable, htsum_eq]
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_union).trans_eq
        (ENNReal.toReal_ofReal hδ₀.le)
    have hcompl_sub : (⋃ k : ℕ, E k)ᶜ ⊆ {ω | ∀ k,
        r ω (k + 1) ≤ 24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k *
          c * S₀ * r ω k} := fun ω hω k ↦ by
      rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
      calc r ω (k + 1) ≤ (3 / 2 : ℝ) * c * Y k ω * r ω k := hstep_from_Y ω k
        _ ≤ (3 / 2 : ℝ) * c * T k * r ω k := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_of_not_ge (hω k)) (by positivity)) (hr_nn ω k)
        _ = 24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k *
              c * S₀ * r ω k := by dsimp only [T]; ring
    have hE_meas : MeasurableSet (⋃ k : ℕ, E k) :=
      MeasurableSet.iUnion fun k ↦ (hY_meas k) measurableSet_Ici
    have hcompl_real : P.real (⋃ k : ℕ, E k)ᶜ = 1 - P.real (⋃ k : ℕ, E k) := by
      rw [measureReal_def, measure_compl hE_meas (measure_ne_top P _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        measureReal_def]
    linarith [measureReal_mono (μ := P) hcompl_sub]

end RandomRadiusTail

section Lemma48Tail

variable {n : ℕ}

private lemma frobeniusNorm_le_sqrt_mul_of_col_le (A : Matrix (Fin n) (Fin n) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hcol : ∀ l : Fin n, ‖WithLp.toLp 2 (A *ᵥ Pi.single l 1)‖ ≤ B) :
    frobeniusNorm A ≤ Real.sqrt n * B := by
  have hsq : frobeniusNorm A ^ 2 ≤ (Real.sqrt n * B) ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_col_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ l : Fin n, ‖WithLp.toLp 2 (A *ᵥ Pi.single l 1)‖ ^ 2
        ≤ ∑ _l : Fin n, B ^ 2 := Finset.sum_le_sum fun l _ ↦ sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB]; exact hcol l)
      _ = (n : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [frobeniusNorm_nonneg A, mul_nonneg (Real.sqrt_nonneg n) hB]

private def rankOneProj' (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((u ⬝ᵥ u)⁻¹) • vecMulVec u u

private lemma aaaUpdate_sub_mulVec_norm_le
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (s v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 ((aaaUpdate B (J x) s - J xStar) *ᵥ v.ofLp)‖ ≤
      ‖WithLp.toLp 2 ((B - J xStar) *ᵥ v.ofLp)‖ + M * errRadius x xStar * ‖v‖ := by
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  set u := (J x - B) *ᵥ s.ofLp; have hproj := opNorm_orthProj_rankOne_le u
  change opNorm (rankOneProj' u) ≤ 1 ∧ opNorm (1 - rankOneProj' u) ≤ 1 at hproj
  have hupd : aaaUpdate B (J x) s - J xStar =
      (1 - rankOneProj' u) * (B - J xStar) + rankOneProj' u * (J x - J xStar) := by
    rw [aaaUpdate_def]; dsimp only [u]
    by_cases hu : (J x - B) *ᵥ s.ofLp = 0
    · simp [hu, rankOneProj']
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
      have hdot : s.ofLp ⬝ᵥ (((J x - B)ᵀ * (J x - B)) *ᵥ s.ofLp) =
          ((J x - B) *ᵥ s.ofLp) ⬝ᵥ ((J x - B) *ᵥ s.ofLp) := by
        simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hmat : (J x - B) * vecMulVec s.ofLp s.ofLp * (J x - B)ᵀ =
          vecMulVec ((J x - B) *ᵥ s.ofLp) ((J x - B) *ᵥ s.ofLp) := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hdot, hmat, ← Matrix.smul_mul]
      change B + rankOneProj' ((J x - B) *ᵥ s.ofLp) * (J x - B) - J xStar = _
      rw [show J x - B = (J x - J xStar) - (B - J xStar) by abel, mul_sub, sub_mul, one_mul]
      abel
  have hsplit : WithLp.toLp 2 ((aaaUpdate B (J x) s - J xStar) *ᵥ v.ofLp) =
      WithLp.toLp 2 ((1 - rankOneProj' u) *ᵥ ((B - J xStar) *ᵥ v.ofLp)) +
        WithLp.toLp 2 (rankOneProj' u *ᵥ ((J x - J xStar) *ᵥ v.ofLp)) := by
    ext i; rw [hupd]; simp [Matrix.add_mulVec, Matrix.mulVec_mulVec]
  rw [hsplit]
  have h1 : ‖WithLp.toLp 2 ((1 - rankOneProj' u) *ᵥ ((B - J xStar) *ᵥ v.ofLp))‖ ≤
      ‖WithLp.toLp 2 ((B - J xStar) *ᵥ v.ofLp)‖ :=
    (opNorm_mulVec_le (1 - rankOneProj' u) (WithLp.toLp 2 ((B - J xStar) *ᵥ v.ofLp))).trans
      (by simpa using mul_le_mul_of_nonneg_right hproj.2 (norm_nonneg _))
  have h2 : ‖WithLp.toLp 2 (rankOneProj' u *ᵥ ((J x - J xStar) *ᵥ v.ofLp))‖ ≤
      M * errRadius x xStar * ‖v‖ := by
    calc ‖WithLp.toLp 2 (rankOneProj' u *ᵥ (WithLp.toLp 2 ((J x - J xStar) *ᵥ v.ofLp)).ofLp)‖
        ≤ opNorm (rankOneProj' u) * ‖WithLp.toLp 2 ((J x - J xStar) *ᵥ v.ofLp)‖ :=
          opNorm_mulVec_le _ _
      _ ≤ 1 * (opNorm (J x - J xStar) * ‖v‖) :=
          mul_le_mul hproj.1 (opNorm_mulVec_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (M * errRadius x xStar) * ‖v‖ := by
          rw [one_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [errRadius_def]; exact (opNorm_le_frobeniusNorm _).trans (hLip'.2 x)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Past-direction error accumulation bound along any `randomAAAIter` trajectory
(`main.tex:1043`): `‖(B_{m} - J*) s_a‖ ≤ ∑_{t=a}^{m-1} M r_t ‖s_a‖` for `a < m`. -/
theorem random_past_direction_bound
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) {a m : ℕ} (ham : a < m) :
    let iter := randomAAAIter F J x₀ B₀ ω
    let r := fun t ↦ errRadius (iter t).1 xStar
    ‖WithLp.toLp 2 (((iter m).2 - J xStar) *ᵥ (ω a).ofLp)‖ ≤
      (∑ t ∈ Finset.Ico a m, M * r t) * ‖ω a‖ := by
  intro iter r
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  have hstep : ∀ q, a + 1 ≤ q →
      ‖WithLp.toLp 2 (((iter q).2 - J xStar) *ᵥ (ω a).ofLp)‖ ≤
        (∑ t ∈ Finset.Ico a q, M * r t) * ‖ω a‖ := by
    intro q hq; induction q, hq using Nat.le_induction with
    | base =>
      have hsec : ((iter (a + 1)).2 - J xStar) *ᵥ (ω a).ofLp =
          (J (iter a).1 - J xStar) *ᵥ (ω a).ofLp := by
        simpa only [iter, randomAAAIter_succ, randomAAAStep_def] using
          aaa_nonlinear_secant (iter a).2 J (J xStar) (iter a).1 (ω a)
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      have hvec : WithLp.toLp 2 (((iter (a + 1)).2 - J xStar) *ᵥ (ω a).ofLp) =
          WithLp.toLp 2 ((J (iter a).1 - J xStar) *ᵥ (ω a).ofLp) := by
        ext i; exact congr_fun hsec i
      rw [hvec]; dsimp only [r]; rw [errRadius_def]
      calc ‖WithLp.toLp 2 ((J (iter a).1 - J xStar) *ᵥ (ω a).ofLp)‖
          ≤ opNorm (J (iter a).1 - J xStar) * ‖ω a‖ := opNorm_mulVec_le _ _
        _ ≤ (M * ‖(iter a).1 - xStar‖) * ‖ω a‖ := mul_le_mul_of_nonneg_right
            ((opNorm_le_frobeniusNorm _).trans (hLip'.2 (iter a).1)) (norm_nonneg _)
    | succ q hq ih =>
      have hupd : (iter (q + 1)).2 = aaaUpdate (iter q).2 (J (iter q).1) (ω q) := by
        simp only [iter, randomAAAIter_succ, randomAAAStep_def]
      have h1 := aaaUpdate_sub_mulVec_norm_le hLip (iter q).1 (iter q).2 (ω q) (ω a)
      rw [← hupd] at h1
      rw [Finset.sum_Ico_succ_top (by omega : a ≤ q), add_mul]; dsimp only [r] at ih ⊢; linarith
  exact hstep m ham

private lemma greedy_past_direction_bound [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    {a m : ℕ} (ham : a < m) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let s := fun t ↦ greedyDirection (iter t).2 (J (iter t).1)
    ‖WithLp.toLp 2 (((iter m).2 - J xStar) *ᵥ (s a).ofLp)‖ ≤ ∑ t ∈ Finset.Ico a m, M * r t := by
  intro iter r s
  set ω_g : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ greedyDirection (iter t).2 (J (iter t).1)
  have h := random_past_direction_bound hLip F x₀ B₀ ω_g ham
  have heq : ∀ q, randomAAAIter F J x₀ B₀ ω_g q = iter q :=
    fun q ↦ (greedyAAAIter_eq_randomAAAIter F J x₀ B₀ q).symm
  dsimp only at h
  simp_rw [heq] at h
  simpa [s, ω_g, norm_greedyDirection] using h

/-- **Lemma 4.11, Part 1a (`\label{eq:sig_rs}`)**: Along the greedy `AAA` trajectory, if the
search direction repeats (`s_{k+i} = s_{k+j}` with `i < j`), then
`σ_{k+j} ≤ √n ∑_{t=k+i}^{k+j} M r_t + 2 √n M r_{k+j}`. -/
theorem greedy_jacErr_repeat_bound [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (k i j : ℕ) (hij : i < j)
    (hrep : greedyDirection (greedyAAAIter F J x₀ B₀ (k + i)).2
        (J (greedyAAAIter F J x₀ B₀ (k + i)).1) =
      greedyDirection (greedyAAAIter F J x₀ B₀ (k + j)).2
        (J (greedyAAAIter F J x₀ B₀ (k + j)).1)) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let σ := fun t ↦ jacErrNorm (iter t).2 (J xStar)
    σ (k + j) ≤ Real.sqrt n * (∑ t ∈ Finset.Icc (k + i) (k + j), M * r t) +
      2 * Real.sqrt n * M * r (k + j) := by
  intro iter r σ; set m := k + j
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  set s := fun t ↦ greedyDirection (iter t).2 (J (iter t).1)
  have hM : 0 ≤ M := hLip'.1
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ by dsimp only [r]; rw [errRadius_def]; exact norm_nonneg _
  let R_rhs : ℝ := (∑ t ∈ Finset.Icc (k + i) m, M * r t) + 2 * M * r m
  have hR_nn : 0 ≤ R_rhs :=
    add_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg hM (hr_nn t)) (by positivity [hr_nn m])
  have hJm_bound : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ‖WithLp.toLp 2 ((J (iter m).1 - J xStar) *ᵥ v.ofLp)‖ ≤ M * r m := fun v hv ↦
    (opNorm_mulVec_le _ _).trans ((mul_le_mul_of_nonneg_right
      ((opNorm_le_frobeniusNorm _).trans (hLip'.2 _)) (norm_nonneg _)).trans_eq
      (by dsimp only [r]; rw [hv, mul_one, errRadius_def]))
  have hcol_bound : ∀ l : Fin n,
      ‖WithLp.toLp 2 (((iter m).2 - J xStar) *ᵥ Pi.single l 1)‖ ≤ R_rhs := fun l ↦ by
    have hsplit1 : WithLp.toLp 2 (((iter m).2 - J xStar) *ᵥ Pi.single l 1) =
        WithLp.toLp 2 (((iter m).2 - J (iter m).1) *ᵥ Pi.single l 1) +
          WithLp.toLp 2 ((J (iter m).1 - J xStar) *ᵥ Pi.single l 1) := by ext a; simp
    have hgreedy : ‖WithLp.toLp 2 (((iter m).2 - J (iter m).1) *ᵥ Pi.single l 1)‖ ≤
        ‖WithLp.toLp 2 (((iter m).2 - J (iter m).1) *ᵥ (s m).ofLp)‖ := by
      have hneg1 : WithLp.toLp 2 (((iter m).2 - J (iter m).1) *ᵥ Pi.single l 1) =
          -WithLp.toLp 2 ((J (iter m).1 - (iter m).2) *ᵥ (stdBasisVec l).ofLp) := by
        ext a; simp only [WithLp.ofLp_neg, Pi.neg_apply, stdBasisVec_def,
          Matrix.sub_mulVec, Pi.sub_apply]; ring
      have hneg2 : WithLp.toLp 2 (((iter m).2 - J (iter m).1) *ᵥ (s m).ofLp) =
          -WithLp.toLp 2 ((J (iter m).1 - (iter m).2) *ᵥ (s m).ofLp) := by
        ext a; simp only [WithLp.ofLp_neg, Pi.neg_apply, Matrix.sub_mulVec, Pi.sub_apply]; ring
      rw [hneg1, hneg2, norm_neg, norm_neg]
      exact norm_mulVec_le_greedyDirection (iter m).2 (J (iter m).1) l
    have hsplit2 : WithLp.toLp 2 (((iter m).2 - J (iter m).1) *ᵥ (s (k + i)).ofLp) =
        WithLp.toLp 2 (((iter m).2 - J xStar) *ᵥ (s (k + i)).ofLp) -
          WithLp.toLp 2 ((J (iter m).1 - J xStar) *ᵥ (s (k + i)).ofLp) := by
      ext a; simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.sub_mulVec]; ring
    have hpast := greedy_past_direction_bound (F := F) hLip x₀ B₀ (by omega : k + i < m)
    have hIco_le_Icc := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Icc_self (a := k + i) (b := m)) (fun t _ _ ↦ mul_nonneg hM (hr_nn t))
    have hJm_s := hJm_bound (s (k + i)) (norm_greedyDirection _ _)
    have hJm_e : ‖WithLp.toLp 2 ((J (iter m).1 - J xStar) *ᵥ Pi.single l 1)‖ ≤ M * r m := by
      simpa only [stdBasisVec_def] using hJm_bound (stdBasisVec l) (norm_stdBasisVec l)
    have htri1 := (norm_add_le _ _).trans (add_le_add hgreedy hJm_e)
    have hsm_eq : s m = s (k + i) := hrep.symm
    rw [← hsplit1, hsm_eq] at htri1; rw [hsplit2] at htri1
    have htri2 := (norm_sub_le _ _).trans (add_le_add hpast hJm_s)
    dsimp only [R_rhs]; linarith
  dsimp only [σ]; rw [jacErrNorm_def]
  exact (frobeniusNorm_le_sqrt_mul_of_col_le _ hR_nn hcol_bound).trans_eq
    (by dsimp only [R_rhs, m]; ring)

/-- **Lemma 4.11, Part 1b (`\label{eq:sig_rs_1}`)**: Along the greedy `AAA` trajectory, if the
`n` search directions `s_k, ..., s_{k+n-1}` are pairwise distinct, then
`σ_{k+n} ≤ √n ∑_{t=k}^{k+n-1} M r_t`. -/
theorem greedy_jacErr_n_step_bound [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (hdist : ∀ i < n, ∀ j < n, i ≠ j →
      greedyDirection (greedyAAAIter F J x₀ B₀ (k + i)).2
          (J (greedyAAAIter F J x₀ B₀ (k + i)).1) ≠
        greedyDirection (greedyAAAIter F J x₀ B₀ (k + j)).2
          (J (greedyAAAIter F J x₀ B₀ (k + j)).1)) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let σ := fun t ↦ jacErrNorm (iter t).2 (J xStar)
    σ (k + n) ≤ Real.sqrt n * ∑ t ∈ Finset.Ico k (k + n), M * r t := by
  intro iter r σ; set s := fun t ↦ greedyDirection (iter t).2 (J (iter t).1)
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ by dsimp only [r]; rw [errRadius_def]; exact norm_nonneg _
  let idx : Fin n → Fin n := fun i ↦
    Classical.choose (greedyDirection_mem_basis (iter (k + i.1)).2 (J (iter (k + i.1)).1))
  have hidx_spec : ∀ i : Fin n, s (k + i.1) = stdBasisVec (idx i) := fun i ↦
    Classical.choose_spec (greedyDirection_mem_basis (iter (k + i.1)).2 (J (iter (k + i.1)).1))
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    by_contra hne; apply hdist i.1 i.2 j.1 j.2 (Fin.val_ne_of_ne hne)
    change s (k + i.1) = s (k + j.1); rw [hidx_spec i, hidx_spec j, hij]
  let e : Fin n ≃ Fin n := Equiv.ofBijective idx
    ((Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩)
  set S_rhs : ℝ := ∑ t ∈ Finset.Ico k (k + n), M * r t
  have hS_nn : 0 ≤ S_rhs := Finset.sum_nonneg fun t _ ↦ mul_nonneg hM (hr_nn t)
  dsimp only [σ]; rw [jacErrNorm_def]
  refine frobeniusNorm_le_sqrt_mul_of_col_le _ hS_nn fun l ↦ ?_
  obtain ⟨i, rfl⟩ := e.surjective l
  have hei : Pi.single (e i) (1 : ℝ) = (s (k + i.1)).ofLp := by
    rw [hidx_spec i, stdBasisVec_def]; rfl
  rw [hei]
  exact (greedy_past_direction_bound hLip x₀ B₀ (by omega : k + i.1 < k + n)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.le_add_right k i.1))
      (fun t _ _ ↦ mul_nonneg hM (hr_nn t)))

/-- **Lemma 4.11, Part 2 deterministic matrix-norm bound (`main.tex:1079`--`1086`)**:
If `S_k = [s_k, ..., s_{k+n-1}]` has inverse `S_k⁻¹` and `‖s_{k+i}‖ ≤ B` for all `0 ≤ i < n`,
then `σ_{k+n} ≤ √n * (opNorm S_k⁻¹ * (∑_{t=k}^{k+n-1} M r_t) * B)`. -/
theorem random_jacErr_n_step_det_bound
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (Sk : Matrix (Fin n) (Fin n) ℝ)
    (hSk_cols : ∀ i : Fin n, Sk *ᵥ Pi.single i 1 = (ω (k + i.1)).ofLp)
    (hSk_inv : Sk * Sk⁻¹ = 1)
    {B : ℝ} (hB : 0 ≤ B) (hnorm_le : ∀ i : Fin n, ‖ω (k + i.1)‖ ≤ B) :
    let iter := randomAAAIter F J x₀ B₀ ω
    let r := fun t ↦ errRadius (iter t).1 xStar
    let σ := fun t ↦ jacErrNorm (iter t).2 (J xStar)
    σ (k + n) ≤ Real.sqrt n * (opNorm Sk⁻¹ * (∑ t ∈ Finset.Ico k (k + n), M * r t) * B) := by
  intro iter r σ
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ by dsimp only [r]; rw [errRadius_def]; exact norm_nonneg _
  set R_rhs : ℝ := (∑ t ∈ Finset.Ico k (k + n), M * r t) * B
  have hR_nn : 0 ≤ R_rhs :=
    mul_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg hM (hr_nn t)) hB
  have hfac : (iter (k + n)).2 - J xStar = (((iter (k + n)).2 - J xStar) * Sk) * Sk⁻¹ := by
    rw [Matrix.mul_assoc, hSk_inv, Matrix.mul_one]
  have hfrob_prod : frobeniusNorm (((iter (k + n)).2 - J xStar) * Sk) ≤ Real.sqrt n * R_rhs := by
    refine frobeniusNorm_le_sqrt_mul_of_col_le _ hR_nn fun i ↦ ?_
    rw [← Matrix.mulVec_mulVec, hSk_cols i]
    have hpast := random_past_direction_bound hLip F x₀ B₀ ω (by omega : k + i.1 < k + n)
    have hsum_le : ∑ t ∈ Finset.Ico (k + i.1) (k + n), M * r t ≤
        ∑ t ∈ Finset.Ico k (k + n), M * r t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.le_add_right k i.1))
        (fun t _ _ ↦ mul_nonneg hM (hr_nn t))
    exact hpast.trans (mul_le_mul hsum_le (hnorm_le i) (norm_nonneg _)
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg hM (hr_nn t)))
  dsimp only [σ]; rw [jacErrNorm_def, hfac]
  calc frobeniusNorm ((((iter (k + n)).2 - J xStar) * Sk) * Sk⁻¹)
      ≤ frobeniusNorm (((iter (k + n)).2 - J xStar) * Sk) * opNorm Sk⁻¹ :=
          frobeniusNorm_mul_le_mul_opNorm _ _
    _ ≤ (Real.sqrt n * R_rhs) * opNorm Sk⁻¹ :=
          mul_le_mul_of_nonneg_right hfrob_prod (opNorm_nonneg _)
    _ = Real.sqrt n * (opNorm Sk⁻¹ * (∑ t ∈ Finset.Ico k (k + n), M * r t) * B) := by
          dsimp only [R_rhs]; ring

private lemma gaussianPDF_quarter_pt (x : ℝ) :
    Real.exp ((1 / 4 : ℝ) * x ^ 2) * gaussianPDFReal 0 1 x =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
  rw [mul_comm]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, NNReal.coe_ofNat]
  have hsqrt : Real.sqrt (2 * Real.pi * 2) = Real.sqrt (2 * Real.pi) * Real.sqrt 2 :=
    Real.sqrt_mul (by positivity) 2
  have hexp : Real.exp (-x ^ 2 / 2) * Real.exp ((1 / 4 : ℝ) * x ^ 2) =
      Real.exp (-x ^ 2 / (2 * 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hsqrt, _root_.mul_inv_rev, ← mul_assoc, mul_comm (Real.sqrt 2) _, mul_assoc, hexp]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- **Chi-square tail bound (`main.tex:1090`, Wainwright 2019 Eq. (2.18))**: For `s ~ N(0, I_n)` and
`t ≥ 1`, `ℙ(‖s‖² ≥ (t + 1) n) ≤ exp(- n t / 8)`. -/
theorem chi_sq_tail_bound {t : ℝ} (ht : 1 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {s | (t + 1) * (n : ℝ) ≤ ‖s‖ ^ 2} ≤
      Real.exp (-(n : ℝ) * t / 8) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun s ↦ Real.exp ((1 / 4 : ℝ) * ‖s‖ ^ 2)
  have h1d_int : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, gaussianPDF_quarter_pt]
    exact (integrable_gaussianPDFReal 0 2).const_mul _
  have h1d_val : ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂gaussianReal 0 1 = Real.sqrt 2 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul]
    have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.exp ((1 / 4 : ℝ) * x ^ 2)) =
        fun x ↦ Real.sqrt 2 * gaussianPDFReal 0 2 x := funext fun x ↦ by
      rw [mul_comm]; exact gaussianPDF_quarter_pt x
    rw [hfun, integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : ℝ≥0) ≠ 0), mul_one]
  have hf_int : Integrable f μ ∧ ∫ s, f s ∂μ = (Real.sqrt 2) ^ n := by
    let g : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i : Fin n, Real.exp ((1 / 4 : ℝ) * x i ^ 2)
    have hcomp : f ∘ WithLp.toLp 2 = g := by
      ext x; simp only [Function.comp_apply, f, g, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
        Real.exp_sum, Real.norm_eq_abs, sq_abs]
    have hmap : μ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
      map_pi_eq_stdGaussian.symm
    refine ⟨?_, ?_⟩
    · rw [hmap, integrable_map_measure (by fun_prop) (by fun_prop), hcomp]
      exact Integrable.fintype_prod fun _ ↦ h1d_int
    · rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      change (∫ x : Fin n → ℝ, (f ∘ WithLp.toLp 2) x ∂Measure.pi fun _ ↦ gaussianReal 0 1) = _
      rw [hcomp]
      have hprod := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin n)
        (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2)) (μ := gaussianReal 0 1)
      rwa [Fintype.card_fin, h1d_val] at hprod
  let ε : ℝ := Real.exp ((1 / 4 : ℝ) * ((t + 1) * (n : ℝ)))
  have hset_eq : {s : EuclideanSpace ℝ (Fin n) | (t + 1) * (n : ℝ) ≤ ‖s‖ ^ 2} = {s | ε ≤ f s} := by
    ext s; simp only [Set.mem_ofPred_eq, ε, f, Real.exp_le_exp]
    constructor <;> intro h <;> linarith
  have hsqrt2 : Real.sqrt 2 ≤ Real.exp (3 / 8 : ℝ) := by
    have h34 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have hsq := Real.sqrt_le_sqrt h34; rw [← Real.exp_half] at hsq
    linarith [show (3 / 4 : ℝ) / 2 = 3 / 8 by ring]
  rw [hset_eq]
  calc μ.real {s | ε ≤ f s} ≤ (∫ s, f s ∂μ) / ε :=
        (le_div_iff₀' (Real.exp_pos _)).mpr
          (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf_int.1 ε)
    _ = (Real.sqrt 2) ^ n * Real.exp (-((1 / 4 : ℝ) * ((t + 1) * (n : ℝ)))) := by
        rw [hf_int.2, div_eq_mul_inv, ← Real.exp_neg]
    _ ≤ Real.exp ((3 / 8 : ℝ) * (n : ℝ)) * Real.exp (-((1 / 4 : ℝ) * ((t + 1) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt2 n).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)) (Real.exp_pos _).le
    _ = Real.exp ((3 / 8 : ℝ) * (n : ℝ) + -((1 / 4 : ℝ) * ((t + 1) * (n : ℝ)))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(n : ℝ) * t / 8) := by
        rw [Real.exp_le_exp]; nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

/-- **Gaussian norm-squared tail bound (`main.tex:1093-1095`)**: For `0 < δ < 1` and
`n ≤ 8 log(2 n / δ)`, the probability that `‖s_{k+i}‖² ≥ 8 log(2 n / δ) + n` for some
`0 ≤ i < n` is at most `δ / 2`. -/
theorem gaussian_norm_sq_tail_bound [Nonempty (Fin n)]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hn : (n : ℝ) ≤ 8 * Real.log (2 * (n : ℝ) / δ)) (k : ℕ) :
    (gaussSeqMeasure n).real {ω | ∃ i : Fin n,
      8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) ≤ ‖ω (k + i.1)‖ ^ 2} ≤ δ / 2 := by
  set P := gaussSeqMeasure n; set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty'
  have hn_pos : (0 : ℝ) < n := by linarith
  set t : ℝ := 8 * Real.log (2 * (n : ℝ) / δ) / (n : ℝ)
  have ht_ge_one : 1 ≤ t := (one_le_div hn_pos).mpr hn
  have hsingle : ∀ i : Fin n,
      P.real {ω | 8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) ≤ ‖ω (k + i.1)‖ ^ 2} ≤
        δ / (2 * (n : ℝ)) := fun i ↦ by
    have hmap : P.map (fun ω ↦ ω (k + i.1)) = μ := by
      dsimp only [P, μ]; rw [gaussSeqMeasure_def, Measure.infinitePi_map_eval]
    have hset : {ω : ℕ → EuclideanSpace ℝ (Fin n) |
        8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) ≤ ‖ω (k + i.1)‖ ^ 2} =
        (fun ω ↦ ω (k + i.1)) ⁻¹' {s | (t + 1) * (n : ℝ) ≤ ‖s‖ ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, t]; have := hn_pos.ne'
      rw [show (8 * Real.log (2 * (n : ℝ) / δ) / (n : ℝ) + 1) * (n : ℝ) =
        8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) by field_simp]
    have hmset : MeasurableSet {s : EuclideanSpace ℝ (Fin n) | (t + 1) * (n : ℝ) ≤ ‖s‖ ^ 2} :=
      (measurable_norm.pow_const 2) measurableSet_Ici
    have hpre : P.real ((fun ω ↦ ω (k + i.1)) ⁻¹' {s | (t + 1) * (n : ℝ) ≤ ‖s‖ ^ 2}) =
        μ.real {s | (t + 1) * (n : ℝ) ≤ ‖s‖ ^ 2} := by
      simp only [measureReal_def]; rw [← hmap]
      exact congrArg ENNReal.toReal (Measure.map_apply (measurable_pi_apply (k + i.1)) hmset).symm
    rw [hset, hpre]
    have hexp_eq : Real.exp (-(n : ℝ) * t / 8) = δ / (2 * (n : ℝ)) := by
      have := hn_pos.ne'
      rw [show -(n : ℝ) * t / 8 = -Real.log (2 * (n : ℝ) / δ) by dsimp only [t]; field_simp,
        Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact (chi_sq_tail_bound (n := n) ht_ge_one).trans_eq hexp_eq
  have hunion : {ω : ℕ → EuclideanSpace ℝ (Fin n) | ∃ i : Fin n,
      8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) ≤ ‖ω (k + i.1)‖ ^ 2} =
      ⋃ i : Fin n, {ω | 8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) ≤ ‖ω (k + i.1)‖ ^ 2} := by
    ext ω; simp
  rw [hunion]
  calc P.real (⋃ i : Fin n, {ω | 8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) ≤ ‖ω (k + i.1)‖ ^ 2})
      ≤ ∑ i : Fin n, P.real {ω | 8 * Real.log (2 * (n : ℝ) / δ) + (n : ℝ) ≤ ‖ω (k + i.1)‖ ^ 2} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, δ / (2 * (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = (n : ℝ) * (δ / (2 * (n : ℝ))) := by simp
    _ = δ / 2 := by have := hn_pos.ne'; field_simp

end Lemma48Tail

end Papers.arxiv_2403_16734
