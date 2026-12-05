module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.LowRankTVD

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Low-Rank Residual Error Estimation: Lower Bounds (`arXiv:2408.08494`)

This module formalizes the remaining lower bounds in Section 3 of Li–Lin–Woodruff
(`arXiv:2408.08494`):

* `conditional_tvd_given_B_counterexample`: refutes the fixed-`B` conditional TV step on
  `main.tex:428–429`, showing that fixing a rank-`(k - 1)` matrix `B` leaks `v ∈ ker(B)` up to
  sign and enables an `s = Θ(1 / ε^2) < c₁ k^2 / ε^2` linear sketch with TV distance `> 1 / 9`.
* Theorem 3.3 (`thm_lower_bound_one_side`): `Ω(k^2 / ε^2)` sketching-dimension lower bound for
  arbitrary vectorized linear sketches estimating `‖A - A_k‖_F` within `1 ± ε`.
* Theorem 3.1 (`thm_lower_bound`): `Ω(k / ε^2)` lower bound on both `s` and `t` for bilinear
  sketches `S A T` estimating `‖A - A_k‖_F` within `1 ± ε`.

## Main definitions

* `Papers.arxiv_2408_08494.embedTopLeft`: zero-padded top-left embedding of an `N × k'` matrix
  into `n × n`.

## Main results

* `Papers.arxiv_2408_08494.conditional_tvd_given_B_counterexample`: counterexample to
  `main.tex:428–429`.
* `Papers.arxiv_2408_08494.thm_lower_bound_one_side`: Theorem 3.3 (`s = Ω(k^2 / ε^2)`).
* `Papers.arxiv_2408_08494.thm_lower_bound`: Theorem 3.1 (`s, t = Ω(k / ε^2)`).
-/

public section

namespace Papers.arxiv_2408_08494

open MeasureTheory ProbabilityTheory Real Matrix Matrix.OrderedSVD
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

/-! ### Measurability of matrix entries, singular values, and residual error -/

private theorem measurable_matEntry_lb {m n : ℕ} (i : Fin m) (j : Fin n) :
    Measurable fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j := by
  have heq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) =
      (fun v : EuclideanSpace ℝ (Fin n × Fin m) ↦ v (j, i)) ∘
        (TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2) := by
    ext M; simp [TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
  rw [heq]
  exact (PiLp.continuous_apply 2 (fun _ : Fin n × Fin m ↦ ℝ) (j, i)).measurable.comp
    (TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2).measurable

private theorem measurable_singVal {m n : ℕ} (idx : Fin (min m n)) :
    Measurable fun G : Matrix (Fin m) (Fin n) ℝ ↦ singVal G idx := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2
  have he_entry : ∀ (w : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin m) (j : Fin n),
      (e.symm w) i j = w (j, i) := by
    intro w i j
    have hw := e.apply_symm_apply w
    have hji := congrFun (congrArg WithLp.ofLp hw) (j, i)
    simp only [e, TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec] at hji
    exact hji
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n × Fin m) ↦ singVal (e.symm v) idx := by
    refine Metric.continuous_iff.mpr fun v η hη ↦ ⟨η, hη, fun w hwv ↦ ?_⟩
    have hlip := abs_singVal_sub_le_spectralOpNorm (e.symm w) (e.symm v) idx
    have hop_le : spectralOpNorm (e.symm w - e.symm v) ≤ ‖w - v‖ := by
      rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      change ‖Matrix.toEuclideanLin (e.symm w - e.symm v) x‖ ≤ ‖w - v‖ * ‖x‖
      have hsq : ‖Matrix.toEuclideanLin (e.symm w - e.symm v) x‖ ^ 2 ≤ (‖w - v‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.sub_apply, he_entry, Real.norm_eq_abs, sq_abs]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j ↦ (w - v) (j, i)) (fun j ↦ x j)
        simpa [PiLp.sub_apply] using hcs
      nlinarith [norm_nonneg (Matrix.toEuclideanLin (e.symm w - e.symm v) x),
        mul_nonneg (norm_nonneg (w - v)) (norm_nonneg x)]
    have hdist : spectralOpNorm (e.symm w - e.symm v) ≤ dist w v := by
      rwa [dist_eq_norm]
    simpa [Real.dist_eq] using (hlip.trans hdist).trans_lt hwv
  have hcomp : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ singVal G idx) =
      (fun v : EuclideanSpace ℝ (Fin n × Fin m) ↦ singVal (e.symm v) idx) ∘ ⇑e := by
    ext G; simp
  rw [hcomp]
  exact hcont.measurable.comp e.measurable

private theorem measurable_rankKResidual {m n : ℕ} (k : ℕ) :
    Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦ rankKResidual A k := by
  simp_rw [rankKResidual_eq_sqrt, rankKResidualSq_eq_sum]
  refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  split_ifs
  · exact (measurable_singVal i).pow_const 2
  · exact measurable_const

/-! ### Counterexample to the fixed-`B` conditional TV claim (`main.tex:428–429`) -/

/-- Helper for `conditional_tvd_given_B_counterexample`: concentration of the first `r` squared
coordinates of a uniform unit sphere vector in `ℝ^N`. -/
private theorem counterexample_sphere_proj_prob {N r : ℕ} (hr1000 : 1000 ≤ r) (hrN : r + 2 ≤ N) :
    99 / 100 ≤ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).real
      { u | (r : ℝ) / (2 * (N : ℝ)) ≤ ∑ a : Fin r, (u.1 ⟨a.val, by omega⟩) ^ 2 } := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u ⟨0, by omega⟩) h; simp at this
  let U_good : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    { u | (r : ℝ) / (2 * (N : ℝ)) ≤ ∑ a : Fin r, (u.1 ⟨a.val, by omega⟩) ^ 2 }
  have hU_good_meas : MeasurableSet U_good :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  let idxSet : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < r
  have hidx_card : idxSet.card = r := by
    rw [← Finset.card_fin r]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ ↦ ⟨⟨a.val, by omega⟩, by simp [idxSet, a.isLt], Fin.ext rfl⟩)
  have hidx_ne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
  have hidx_c_card : idxSetᶜ.card = N - r := by
    have := Finset.card_compl idxSet; rw [Fintype.card_fin, hidx_card] at this; omega
  have hidx_c_ne : idxSetᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∑ a : Fin r, (u.1 ⟨a.val, by omega⟩) ^ 2 = ∑ i ∈ idxSet, (u.1 i) ^ 2 := by
    intro u
    refine Finset.sum_bij (fun a _ ↦ ⟨a.val, by omega⟩)
      (fun a _ ↦ by simp [idxSet, a.isLt])
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hlaw := TauCeti.Probability.map_sum_sq_uniformSphereMeasure hidx_ne hidx_c_ne
  rw [hidx_card, hidx_c_card] at hlaw
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ha_pos : 0 < (r : ℝ) / 2 := by positivity
  have hb_pos : 0 < ((N - r : ℕ) : ℝ) / 2 := by
    have : 0 < N - r := by omega
    positivity
  have hsub : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hsum_half : (r : ℝ) / 2 + ((N : ℝ) - (r : ℝ)) / 2 = (N : ℝ) / 2 := by ring
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmean : ∫ x : ℝ, x ∂betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2) =
      (r : ℝ) / (N : ℝ) := by
    rw [TauCeti.Probability.integral_id_betaMeasure ha_pos hb_pos, hsub, hsum_half]
    field_simp [hN_pos.ne']
  have hvar : variance id
      (betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)) ≤ 2 * (r : ℝ) / (N : ℝ) ^ 2 := by
    rw [TauCeti.Probability.variance_id_betaMeasure ha_pos hb_pos, hsub, hsum_half]
    have heq : (r : ℝ) / 2 * (((N : ℝ) - (r : ℝ)) / 2) /
        (((N : ℝ) / 2) ^ 2 * ((N : ℝ) / 2 + 1)) =
        2 * (r : ℝ) * ((N : ℝ) - (r : ℝ)) / ((N : ℝ) ^ 2 * ((N : ℝ) + 2)) := by
      field_simp [hN_pos.ne']
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff_nn : 0 ≤ 2 * (r : ℝ) * (N : ℝ) ^ 2 * ((r : ℝ) + 2) := by positivity
    linarith
  have hbad_le : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).real
      U_goodᶜ ≤ 1 / 100 := by
    have hmeas_sum : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        ∑ i ∈ idxSet, (u.1 i) ^ 2 :=
      Finset.measurable_sum idxSet fun i _ ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp
          continuous_subtype_val).measurable).pow_const 2
    have hcomp_eq : U_goodᶜ = (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        ∑ i ∈ idxSet, (u.1 i) ^ 2) ⁻¹' Set.Iio ((r : ℝ) / (2 * (N : ℝ))) := by
      ext u; simp [U_good, hsum_eq u]
    have hmap_real : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).real
        U_goodᶜ = (betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)).real
          (Set.Iio ((r : ℝ) / (2 * (N : ℝ)))) := by
      rw [hcomp_eq, Measure.real, Measure.real, ← hlaw,
        Measure.map_apply hmeas_sum measurableSet_Iio]
    rw [hmap_real]
    have hsub_cheb : Set.Iio ((r : ℝ) / (2 * (N : ℝ))) ⊆
        { x : ℝ | (r : ℝ) / (2 * (N : ℝ)) ≤ |x - ∫ y, y ∂betaMeasure
          ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)| } := by
      intro x hx
      simp only [Set.mem_Iio, Set.mem_ofPred_eq, hmean] at hx ⊢
      have h1 : (r : ℝ) / (2 * (N : ℝ)) ≤ (r : ℝ) / (N : ℝ) - x := by
        have : (r : ℝ) / (N : ℝ) - (r : ℝ) / (2 * (N : ℝ)) = (r : ℝ) / (2 * (N : ℝ)) := by ring
        linarith
      exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have : IsProbabilityMeasure
        (betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)) := by
      rw [← hlaw]
      exact (Measure.isProbabilityMeasure_map_iff hmeas_sum.aemeasurable).mpr inferInstance
    have hint_sq : Integrable (fun x : ℝ ↦ (x - ∫ y, y ∂betaMeasure
        ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)) ^ 2)
        (betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)) := by
      have h1 : Integrable (fun x : ℝ ↦ x)
          (betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)) := by
        simpa using TauCeti.Probability.integrable_pow_betaMeasure ha_pos hb_pos 1
      have h2 := TauCeti.Probability.integrable_pow_betaMeasure ha_pos hb_pos 2
      have hexp : (fun x : ℝ ↦ (x - ∫ y, y ∂betaMeasure
          ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)) ^ 2) =
          fun x ↦ x ^ 2 - (2 * (r : ℝ) / (N : ℝ)) * x + ((r : ℝ) / (N : ℝ)) ^ 2 := by
        ext x; rw [hmean]; ring
      rw [hexp]
      exact (h2.sub (h1.const_mul _)).add (integrable_const _)
    have hcheb := probReal_abs_sub_ge_le_variance_div_sq measurable_id hint_sq
      (by positivity : 0 < (r : ℝ) / (2 * (N : ℝ)))
    calc (betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)).real
          (Set.Iio ((r : ℝ) / (2 * (N : ℝ))))
        ≤ _ := measureReal_mono hsub_cheb
      _ ≤ variance id (betaMeasure ((r : ℝ) / 2) (((N - r : ℕ) : ℝ) / 2)) /
            ((r : ℝ) / (2 * (N : ℝ))) ^ 2 := hcheb
      _ ≤ (2 * (r : ℝ) / (N : ℝ) ^ 2) / ((r : ℝ) / (2 * (N : ℝ))) ^ 2 := by gcongr
      _ = 8 / (r : ℝ) := by field_simp [hN_pos.ne']; ring
      _ ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (1000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1000
          linarith
  have hcompl := probReal_compl_eq_one_sub
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) hU_good_meas
  linarith

/-- Helper for `conditional_tvd_given_B_counterexample`: for any shift vector `w : Fin r → ℝ`
with `c^2 ε r / 8 ≤ ∑ a, w a ^ 2`, a standard Gaussian `g ~ N(0, I_r)` satisfies
`r + c^2 ε r / 16 ≤ ‖g + w‖^2` with probability at least `98 / 100`. -/
private theorem counterexample_shifted_gaussian_prob {r : ℕ} {c ε : ℝ}
    (_ : 1 ≤ c) (_ : 0 < ε) (hc2ε : 20000000 < c ^ 2 * ε * (r : ℝ))
    (hHW_tail : (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).real
      { g | c ^ 2 * ε * (r : ℝ) / 32 < |∑ a : Fin r, g a ^ 2 - (r : ℝ)| } ≤ 1 / 100)
    (w : Fin r → ℝ) (hw_sq : c ^ 2 * ε * (r : ℝ) / 8 ≤ ∑ a : Fin r, w a ^ 2) :
    (98 / 100 : ℝ) ≤ (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).real
      { g | (r : ℝ) + c ^ 2 * ε * (r : ℝ) / 16 ≤ ∑ a : Fin r, (g a + w a) ^ 2 } := by
  have hw_pos : 0 < ∑ a : Fin r, w a ^ 2 := lt_of_lt_of_le (by positivity) hw_sq
  let ν := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1
  let Bad1 : Set (Fin r → ℝ) :=
    { g | c ^ 2 * ε * (r : ℝ) / 32 < |∑ a : Fin r, g a ^ 2 - (r : ℝ)| }
  let Bad2 : Set (Fin r → ℝ) := { g | (∑ a : Fin r, w a ^ 2) / 8 ≤ |∑ a : Fin r, g a * w a| }
  have hBad2_le : ν.real Bad2 ≤ 1 / 100 := by
    let W_mat : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ a ↦ w a
    let v_var : ℝ≥0 := ⟨∑ a : Fin r, w a ^ 2, hw_pos.le⟩
    have hlin_law : ν.map (fun g : Fin r → ℝ ↦ ∑ a : Fin r, g a * w a) =
        gaussianReal 0 v_var := by
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin r)) Matrix.PosSemidef.one W_mat 0
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
        Measure.map_map (by fun_prop) (by fun_prop)] at haff
      have hWWT : W_mat * (1 : Matrix (Fin r) (Fin r) ℝ) * W_matᵀ =
          Matrix.of fun (_ _ : Fin 1) ↦ ∑ a : Fin r, w a ^ 2 := by
        ext i j; simp [W_mat, Matrix.mul_apply, sq]
      rw [hWWT, map_zero, add_zero] at haff
      have hev := (measurePreserving_eval_multivariateGaussian (μ :=
        (0 : EuclideanSpace ℝ (Fin 1)))
        (S := Matrix.of fun (_ _ : Fin 1) ↦ ∑ a : Fin r, w a ^ 2)
        (by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by ext i j; simp, fun x ↦ ?_⟩
          have : star x ⬝ᵥ (Matrix.of fun (_ _ : Fin 1) ↦ ∑ a : Fin r, w a ^ 2) *ᵥ x =
              (∑ a : Fin r, w a ^ 2) * (x 0) ^ 2 := by
            simp [dotProduct, Matrix.mulVec, sq]; ring
          rw [this]; positivity) (i := (0 : Fin 1))).map_eq
      rw [← haff, Measure.map_map (by fun_prop) (by fun_prop)] at hev
      have hcomp : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
          (fun x : EuclideanSpace ℝ (Fin r) ↦ W_mat.toEuclideanLin x + 0) ∘
          WithLp.toLp 2) = fun g : Fin r → ℝ ↦ ∑ a : Fin r, g a * w a := by
        ext g
        simp only [Function.comp_apply, add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, W_mat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hcomp] at hev
      have hnn : Real.toNNReal (∑ a : Fin r, w a ^ 2) = v_var := by
        ext; exact Real.coe_toNNReal _ hw_pos.le
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = (0 : ℝ) := rfl
      have hS0 : (Matrix.of fun (_ _ : Fin 1) ↦ ∑ a : Fin r, w a ^ 2) 0 0 =
          ∑ a : Fin r, w a ^ 2 := rfl
      rw [h0, hS0, hnn] at hev
      exact hev
    have hBad2_eq : ν.real Bad2 =
        (gaussianReal 0 v_var).real { z : ℝ | (∑ a : Fin r, w a ^ 2) / 8 ≤ |z| } := by
      rw [Measure.real, Measure.real, ← hlin_law, Measure.map_apply (by fun_prop)
        (isClosed_le continuous_const continuous_abs).measurableSet]
      rfl
    rw [hBad2_eq]
    have hmean0 : ∫ z : ℝ, z ∂gaussianReal 0 v_var = 0 := by
      simp [ProbabilityTheory.integral_id_gaussianReal]
    have hint_sq : Integrable (fun z : ℝ ↦ (z - ∫ y, y ∂gaussianReal 0 v_var) ^ 2)
        (gaussianReal 0 v_var) := by
      rw [hmean0]
      simpa using (memLp_id_gaussianReal (2 : ℝ≥0)).integrable_sq
    have hcheb := probReal_abs_sub_ge_le_variance_div_sq
      (μ := gaussianReal 0 v_var) measurable_id hint_sq
      (by positivity : 0 < (∑ a : Fin r, w a ^ 2) / 8)
    dsimp only [id_eq] at hcheb
    rw [hmean0, ProbabilityTheory.variance_id_gaussianReal] at hcheb
    have hv_coe : (v_var : ℝ) = ∑ a : Fin r, w a ^ 2 := rfl
    rw [hv_coe] at hcheb
    simp only [sub_zero] at hcheb
    refine hcheb.trans ?_
    have heq : (∑ a : Fin r, w a ^ 2) / ((∑ a : Fin r, w a ^ 2) / 8) ^ 2 =
        64 / (∑ a : Fin r, w a ^ 2) := by field_simp [hw_pos.ne']; ring
    rw [heq, div_le_div_iff₀ hw_pos (by norm_num)]
    linarith
  have hsub : { g : Fin r → ℝ | (r : ℝ) + c ^ 2 * ε * (r : ℝ) / 16 ≤
      ∑ a : Fin r, (g a + w a) ^ 2 }ᶜ ⊆ Bad1 ∪ Bad2 := by
    intro g hg
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hg
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Bad1, Bad2, not_lt, not_le] at hnot
    have hexp : ∑ a : Fin r, (g a + w a) ^ 2 =
        ∑ a : Fin r, g a ^ 2 + 2 * ∑ a : Fin r, g a * w a + ∑ a : Fin r, w a ^ 2 := by
      simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1; refine Finset.sum_congr rfl fun a _ ↦ by ring
    have h1 : (r : ℝ) - c ^ 2 * ε * (r : ℝ) / 32 ≤ ∑ a : Fin r, g a ^ 2 := by
      linarith [(abs_le.mp hnot.1).1]
    have h2 : -((∑ a : Fin r, w a ^ 2) / 8) ≤ ∑ a : Fin r, g a * w a := by
      linarith [(abs_le.mp hnot.2.le).1]
    linarith
  have hmeas_good : MeasurableSet
      { g : Fin r → ℝ | (r : ℝ) + c ^ 2 * ε * (r : ℝ) / 16 ≤ ∑ a : Fin r, (g a + w a) ^ 2 } :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  have hcompl := probReal_compl_eq_one_sub (μ := ν) hmeas_good
  have hle := (measureReal_mono hsub).trans (measureReal_union_le (μ := ν) Bad1 Bad2)
  linarith

/-- **Counterexample to `main.tex:428–429`**:
When a rank-`(k - 1)` matrix `B` is fixed so that a unit vector `v ∈ ker(B)` (`B *ᵥ v = 0`) is
determined up to sign, the linear sketch `S` reading `(M *ᵥ v) i` for `i < r` (sketching dimension
`s = r = Θ(1 / ε^2)`) distinguishes `G + c √ε B` from `G + c √ε B + c α √ε u vᵀ` (with
independent `u ~ Unif(S^{N-1})` and `α ≥ √N / 2`) with total variation distance `> 1 / 9`, even when
`s < c₁ k^2 / ε^2` for any prescribed `c₁ > 0` and sufficiently large `k`. -/
theorem conditional_tvd_given_B_counterexample {c₁ c ε : ℝ} (hc1 : 0 < c₁) (hc : 1 ≤ c)
    (hε0 : 0 < ε) :
    ∃ (k N s : ℕ) (_hk : 2 ≤ k) (_hN : 2 ≤ N)
      (B : Matrix (Fin N) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k))
      (S : Matrix (Fin s) (Fin N × Fin k) ℝ) (α : ℝ),
      B.rank = k - 1 ∧ ‖v‖ = 1 ∧ B *ᵥ v.ofLp = 0 ∧ Real.sqrt N / 2 ≤ α ∧
      (s : ℝ) < c₁ * (k : ℝ) ^ 2 / ε ^ 2 ∧
      let μ₁ := (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
        fun G ↦ sketchApply S (G + (c * Real.sqrt ε) • B)
      let μ₂ := ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))).map
        fun p ↦ sketchApply S (p.1 + (c * Real.sqrt ε) • B +
          (c * α * Real.sqrt ε) • Matrix.of fun i j ↦ p.2.1 i * v j)
      (1 / 9 : ℝ) < tvDistance μ₁ μ₂ := by
  let r : ℕ := max 1000
    (max (Nat.ceil (20000000 / (c ^ 4 * ε ^ 2)) + 1) (Nat.ceil (20000000 / (c ^ 2 * ε)) + 1))
  have hr1000 : 1000 ≤ r := le_max_left _ _
  have hr1 : 1 ≤ r := by omega
  have hc4ε2 : 20000000 < c ^ 4 * ε ^ 2 * (r : ℝ) := by
    have h1 : (Nat.ceil (20000000 / (c ^ 4 * ε ^ 2)) : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right 1000 _)
    have h2 : 20000000 / (c ^ 4 * ε ^ 2) < (r : ℝ) := by
      linarith [Nat.le_ceil (20000000 / (c ^ 4 * ε ^ 2))]
    linarith [(div_lt_iff₀ (by positivity : 0 < c ^ 4 * ε ^ 2)).mp h2]
  have hc2ε : 20000000 < c ^ 2 * ε * (r : ℝ) := by
    have h1 : (Nat.ceil (20000000 / (c ^ 2 * ε)) : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right 1000 _)
    have h2 : 20000000 / (c ^ 2 * ε) < (r : ℝ) := by
      linarith [Nat.le_ceil (20000000 / (c ^ 2 * ε))]
    linarith [(div_lt_iff₀ (by positivity : 0 < c ^ 2 * ε)).mp h2]
  let k : ℕ := max 2 (Nat.ceil (Real.sqrt ((r : ℝ) * ε ^ 2 / c₁)) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hr_lt_k : (r : ℝ) < c₁ * (k : ℝ) ^ 2 / ε ^ 2 := by
    have hk_gt : Real.sqrt ((r : ℝ) * ε ^ 2 / c₁) < (k : ℝ) := by
      have h1 : (Nat.ceil (Real.sqrt ((r : ℝ) * ε ^ 2 / c₁)) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast le_max_right 2 _
      linarith [Nat.le_ceil (Real.sqrt ((r : ℝ) * ε ^ 2 / c₁))]
    have hsq : (r : ℝ) * ε ^ 2 / c₁ < (k : ℝ) ^ 2 := by
      have hnn : 0 ≤ (r : ℝ) * ε ^ 2 / c₁ := by positivity
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((r : ℝ) * ε ^ 2 / c₁)]) hk_gt
      rwa [Real.sq_sqrt hnn] at this
    have hmul := (div_lt_iff₀ hc1).mp hsq
    exact (lt_div_iff₀ (sq_pos_of_pos hε0)).mpr (by linarith)
  let N : ℕ := max (r + 2) k
  have hN2 : 2 ≤ N := by omega
  have hrN : r + 2 ≤ N := le_max_left _ _
  have hkN : k ≤ N := le_max_right _ _
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u ⟨0, by omega⟩) h; simp at this
  let v : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨k - 1, by omega⟩ 1
  have hv1 : ‖v‖ = 1 := by simp [v]
  let B : Matrix (Fin N) (Fin k) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) ∧ (j : ℕ) < k - 1 then 1 else 0
  have hB_rank : B.rank = k - 1 := by
    have hle : B.rank ≤ k - 1 := by
      let colFn : Fin (k - 1) → (Fin N → ℝ) :=
        fun j i ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
      let S_col : Set (Fin N → ℝ) := Set.range colFn
      have hsub : LinearMap.range B.mulVecLin ≤ Submodule.span ℝ S_col := by
        rintro _ ⟨x, rfl⟩
        have hlin : B *ᵥ x = ∑ j : Fin (k - 1), x ⟨j.val, by omega⟩ • colFn j := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B,
            Matrix.of_apply, colFn]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ (j : ℕ) < k - 1)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ (j : ℕ) < k - 1),
              (if (i : ℕ) = (j : ℕ) ∧ (j : ℕ) < k - 1 then (1 : ℝ) else 0) * x j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp [(Finset.mem_filter.mp hj).2]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
            (fun j hj ↦ by
              have hlt : (j : ℕ) < k - 1 := (Finset.mem_filter.mp hj).2
              by_cases hi : (i : ℕ) = (j : ℕ) <;> simp [hlt, hi])
        rw [Matrix.mulVecLin_apply, hlin]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hcard_S : S_col.toFinset.card ≤ k - 1 := by
        classical
        calc S_col.toFinset.card = (Finset.univ.image colFn).card := by
              congr 1; ext y; simp [S_col]
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = k - 1 := by simp
      calc B.rank = Module.finrank ℝ (LinearMap.range B.mulVecLin) := rfl
        _ ≤ Module.finrank ℝ (Submodule.span ℝ S_col) := Submodule.finrank_mono hsub
        _ ≤ S_col.toFinset.card := finrank_span_le_card S_col
        _ ≤ k - 1 := hcard_S
    have hge : k - 1 ≤ B.rank := by
      let pad : (Fin (k - 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
        { toFun := fun w j ↦ if hj : (j : ℕ) < k - 1 then w ⟨j, hj⟩ else 0
          map_add' := fun w₁ w₂ ↦ by ext j; by_cases hj : (j : ℕ) < k - 1 <;> simp [hj]
          map_smul' := fun a w ↦ by ext j; by_cases hj : (j : ℕ) < k - 1 <;> simp [hj] }
      let f_inj : (Fin (k - 1) → ℝ) →ₗ[ℝ] LinearMap.range B.mulVecLin :=
        (B.mulVecLin.comp pad).codRestrict (LinearMap.range B.mulVecLin) fun w ↦ ⟨pad w, rfl⟩
      have hf_inj : Function.Injective f_inj := by
        intro w₁ w₂ h
        have hval : B *ᵥ pad w₁ = B *ᵥ pad w₂ := congrArg Subtype.val h
        ext j
        have hi : (B *ᵥ pad w₁) ⟨j.val, by omega⟩ = (B *ᵥ pad w₂) ⟨j.val, by omega⟩ :=
          congrFun hval ⟨j.val, by omega⟩
        have hsimp : ∀ w : Fin (k - 1) → ℝ, (B *ᵥ pad w) ⟨j.val, by omega⟩ = w j := by
          intro w
          simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, pad, LinearMap.coe_mk,
            AddHom.coe_mk]
          rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
          · simp [j.isLt]
          · intro l _ hne
            have hne' : j.val ≠ (l : ℕ) := fun heq ↦ hne (Fin.ext heq.symm)
            simp [hne']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rwa [hsimp w₁, hsimp w₂] at hi
      calc k - 1 = Module.finrank ℝ (Fin (k - 1) → ℝ) := by simp
        _ ≤ Module.finrank ℝ (LinearMap.range B.mulVecLin) :=
          LinearMap.finrank_le_finrank_of_injective hf_inj
        _ = B.rank := rfl
    omega
  have hBv : B *ᵥ v.ofLp = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B, Matrix.of_apply, v,
      EuclideanSpace.single]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = ⟨k - 1, by omega⟩
    · subst hj; simp
    · simp [hj]
  let S : Matrix (Fin r) (Fin N × Fin k) ℝ :=
    Matrix.of fun a p ↦ if (p.1 : ℕ) = (a : ℕ) then v p.2 else 0
  let α : ℝ := Real.sqrt N / 2
  refine ⟨k, N, r, hk2, hN2, B, v, S, α, hB_rank, hv1, hBv, le_rfl, hr_lt_k, ?_⟩
  have hS_apply : ∀ M : Matrix (Fin N) (Fin k) ℝ,
      sketchApply S M = fun a : Fin r ↦ (M *ᵥ v.ofLp) ⟨a.val, by omega⟩ := by
    intro M; ext a
    simp only [sketchApply_apply, S, Matrix.of_apply, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨a.val, by omega⟩]
    · simp [mul_comm]
    · intro i _ hne
      have hne' : (i : ℕ) ≠ (a : ℕ) := fun heq ↦ hne (Fin.ext heq)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  let R_top : Matrix (Fin r) (Fin N) ℝ :=
    Matrix.of fun a i ↦ if (a : ℕ) = (i : ℕ) then 1 else 0
  let V_col : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
  have hG_proj : (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
      (fun G ↦ fun a : Fin r ↦ (G *ᵥ v.ofLp) ⟨a.val, by omega⟩) =
      Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 := by
    have hmap := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
      (M := (0 : Matrix (Fin N) (Fin k) ℝ)) Matrix.PosSemidef.one Matrix.PosSemidef.one
      R_top V_col 0
    have hRR : R_top * (1 : Matrix (Fin N) (Fin N) ℝ) * R_topᵀ = 1 := by
      ext a b
      simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, R_top, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
      · by_cases hab : a = b
        · subst hab; simp
        · have hne : (b : ℕ) ≠ (a : ℕ) := fun h ↦ hab (Fin.ext h.symm)
          simp [hab, hne]
      · intro i _ hne
        have hne' : (a : ℕ) ≠ (i : ℕ) := fun h ↦ hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hVV : V_colᵀ * (1 : Matrix (Fin k) (Fin k) ℝ) * V_col = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi hj
      simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, V_col, Matrix.of_apply,
        Matrix.one_apply_eq]
      have hsq := EuclideanSpace.norm_sq_eq v
      rw [hv1, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs, sq] using hsq.symm
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hRR, hVV] at hmap
    have hcol := TauCeti.Probability.map_col_matrixNormalMeasure
      (M := (0 : Matrix (Fin r) (Fin 1) ℝ)) Matrix.PosSemidef.one Matrix.PosSemidef.one (0 : Fin 1)
    simp only [Matrix.zero_apply, Matrix.one_apply_eq, one_smul] at hcol
    have hpi := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin r))
    have hzero : WithLp.toLp 2 (fun _ : Fin r ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin r)) := rfl
    rw [hzero, hpi] at hcol
    have hcomp : (fun G : Matrix (Fin N) (Fin k) ℝ ↦
          fun a : Fin r ↦ (G *ᵥ v.ofLp) ⟨a.val, by omega⟩) =
        (WithLp.ofLp (p := 2)) ∘
        (fun M : Matrix (Fin r) (Fin 1) ℝ ↦ WithLp.toLp 2 (fun a : Fin r ↦ M a 0)) ∘
        (fun G : Matrix (Fin N) (Fin k) ℝ ↦ R_top * G * V_col) := by
      ext G a
      symm
      simp only [Function.comp_apply, Matrix.mul_apply, R_top, V_col, Matrix.of_apply,
        Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single ⟨a.val, by omega⟩]
      · simp
      · intro i _ hne
        have hne' : (a : ℕ) ≠ (i : ℕ) := fun h ↦ hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_meas : Measurable (fun G : Matrix (Fin N) (Fin k) ℝ ↦ R_top * G * V_col) := by
      refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      simp only [Matrix.mul_apply]
      refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
      exact (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul (measurable_matEntry_lb l c)).mul measurable_const
    have hM_meas : Measurable (fun M : Matrix (Fin r) (Fin 1) ℝ ↦
        WithLp.toLp 2 (fun a : Fin r ↦ M a 0)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun a ↦ measurable_matEntry_lb a 0)
    have hofLp_meas : Measurable (WithLp.ofLp (p := 2) (V := Fin r → ℝ)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin r ↦ ℝ)).measurable
    have htoLp_meas : Measurable (WithLp.toLp (p := 2) (V := Fin r → ℝ)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable
    rw [hcomp, ← Measure.map_map hofLp_meas (hM_meas.comp hR_meas),
      ← Measure.map_map hM_meas hR_meas, hmap, hcol, Measure.map_map hofLp_meas htoLp_meas]
    have hid : (WithLp.ofLp (p := 2) ∘ WithLp.toLp (p := 2) (V := Fin r → ℝ)) = id := rfl
    rw [hid, Measure.map_id]
    rfl
  let T : ℝ := (r : ℝ) + c ^ 2 * ε * (r : ℝ) / 16
  let E_hi : Set (Fin r → ℝ) := { y | T ≤ ∑ a : Fin r, y a ^ 2 }
  have hE_hi_meas : MeasurableSet E_hi :=
    isClosed_le continuous_const (by fun_prop : Continuous fun y : Fin r → ℝ ↦ ∑ a, y a ^ 2)
      |>.measurableSet
  have hHW_tail : (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).real
      { g | c ^ 2 * ε * (r : ℝ) / 32 < |∑ a : Fin r, g a ^ 2 - (r : ℝ)| } ≤ 1 / 100 := by
    have h1 := pi_gaussian_normSq_tail hr1 (t := c ^ 2 * ε * (r : ℝ) / 32) (by positivity)
    refine h1.trans ?_
    have hmin6 : (6 : ℝ) ≤ (1 / 3200 : ℝ) *
        min ((c ^ 2 * ε * (r : ℝ) / 32) ^ 2 / (r : ℝ)) (c ^ 2 * ε * (r : ℝ) / 32) := by
      have hr_pos : (0 : ℝ) < r := by positivity
      have hleft : (6 : ℝ) ≤ (1 / 3200 : ℝ) * ((c ^ 2 * ε * (r : ℝ) / 32) ^ 2 / (r : ℝ)) := by
        have heq : (1 / 3200 : ℝ) * ((c ^ 2 * ε * (r : ℝ) / 32) ^ 2 / (r : ℝ)) =
            c ^ 4 * ε ^ 2 * (r : ℝ) / 3276800 := by field_simp; ring
        rw [heq]; linarith
      have hright : (6 : ℝ) ≤ (1 / 3200 : ℝ) * (c ^ 2 * ε * (r : ℝ) / 32) := by linarith
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact le_min hleft hright
    have hexp6 : 2 * Real.exp (-6 : ℝ) ≤ 1 / 100 := by
      have he4 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have h200 : (200 : ℝ) ≤ Real.exp 6 := by
        calc (200 : ℝ) ≤ (5 / 4 : ℝ) ^ (24 : ℕ) := by norm_num
          _ ≤ (Real.exp (1 / 4)) ^ (24 : ℕ) := pow_le_pow_left₀ (by norm_num) he4 24
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, show 2 * (Real.exp 6)⁻¹ = 2 / Real.exp 6 by ring,
        div_le_iff₀ (Real.exp_pos _)]
      linarith
    calc 2 * Real.exp (-(1 / 3200 : ℝ) *
            min ((c ^ 2 * ε * (r : ℝ) / 32) ^ 2 / (r : ℝ)) (c ^ 2 * ε * (r : ℝ) / 32))
        ≤ 2 * Real.exp (-6 : ℝ) := by gcongr; linarith
      _ ≤ 1 / 100 := hexp6
  have hμ1_eq : (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
      (fun G ↦ sketchApply S (G + (c * Real.sqrt ε) • B)) =
      Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 := by
    have hfun : (fun G : Matrix (Fin N) (Fin k) ℝ ↦ sketchApply S (G + (c * Real.sqrt ε) • B)) =
        fun G ↦ fun a : Fin r ↦ (G *ᵥ v.ofLp) ⟨a.val, by omega⟩ := by
      ext G a
      rw [hS_apply, Matrix.add_mulVec, Matrix.smul_mulVec, hBv, smul_zero, add_zero]
    rw [hfun, hG_proj]
  have hμ1_hi : ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
      (fun G ↦ sketchApply S (G + (c * Real.sqrt ε) • B))).real E_hi ≤ 1 / 100 := by
    rw [hμ1_eq]
    refine (measureReal_mono ?_).trans hHW_tail
    intro g hg
    simp only [Set.mem_ofPred_eq, E_hi, T] at hg ⊢
    have hpos : 0 < c ^ 2 * ε * (r : ℝ) := by positivity
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  let U_good : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    { u | (r : ℝ) / (2 * (N : ℝ)) ≤ ∑ a : Fin r, (u.1 ⟨a.val, by omega⟩) ^ 2 }
  have hU_good_meas : MeasurableSet U_good :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  have hU_prob : 99 / 100 ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).real U_good :=
    counterexample_sphere_proj_prob hr1000 hrN
  have hcond_good : ∀ u ∈ U_good,
      (98 / 100 : ℝ) ≤
        (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).real
          { g | T ≤ ∑ a : Fin r, (g a + c * α * Real.sqrt ε * u.1 ⟨a.val, by omega⟩) ^ 2 } := by
    intro u hu
    let w : Fin r → ℝ := fun a ↦ c * α * Real.sqrt ε * u.1 ⟨a.val, by omega⟩
    have hw_sq : c ^ 2 * ε * (r : ℝ) / 8 ≤ ∑ a : Fin r, w a ^ 2 := by
      have hsum : ∑ a : Fin r, w a ^ 2 =
          (c ^ 2 * ε * (N : ℝ) / 4) * ∑ a : Fin r, (u.1 ⟨a.val, by omega⟩) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [w, α]
        have hN_sq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
        have hε_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
        ring_nf
        rw [hN_sq, hε_sq]; ring
      rw [hsum]
      calc c ^ 2 * ε * (r : ℝ) / 8
          = (c ^ 2 * ε * (N : ℝ) / 4) * ((r : ℝ) / (2 * (N : ℝ))) := by
            have hN0 : (N : ℝ) ≠ 0 := by positivity
            field_simp; ring
        _ ≤ (c ^ 2 * ε * (N : ℝ) / 4) * ∑ a : Fin r, (u.1 ⟨a.val, by omega⟩) ^ 2 :=
            mul_le_mul_of_nonneg_left hu (by positivity)
    exact counterexample_shifted_gaussian_prob hc hε0 hc2ε hHW_tail w hw_sq
  have hμ2_hi : (9 / 10 : ℝ) ≤
      (((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))).map
        fun p ↦ sketchApply S (p.1 + (c * Real.sqrt ε) • B +
          (c * α * Real.sqrt ε) • Matrix.of fun i j ↦ p.2.1 i * v j)).real E_hi := by
    let f₂ : Matrix (Fin N) (Fin k) ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 →
        Fin r → ℝ :=
      fun p ↦ sketchApply S (p.1 + (c * Real.sqrt ε) • B +
        (c * α * Real.sqrt ε) • Matrix.of fun i j ↦ p.2.1 i * v j)
    have hf2_eq : ∀ p, f₂ p = fun a : Fin r ↦
        (p.1 *ᵥ v.ofLp) ⟨a.val, by omega⟩ + c * α * Real.sqrt ε * p.2.1 ⟨a.val, by omega⟩ := by
      intro p; ext a
      dsimp [f₂]
      rw [hS_apply, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hBv, smul_zero,
        add_zero]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      have hvv : ∑ j : Fin k, v j * v j = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq v
        rw [hv1, one_pow] at hsq
        simpa [Real.norm_eq_abs, sq_abs, sq] using hsq.symm
      calc ∑ j : Fin k, c * α * Real.sqrt ε * (p.2.1 ⟨a.val, by omega⟩ * v j) * v j
          = c * α * Real.sqrt ε * p.2.1 ⟨a.val, by omega⟩ * ∑ j : Fin k, v j * v j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c * α * Real.sqrt ε * p.2.1 ⟨a.val, by omega⟩ := by rw [hvv, mul_one]
    have hf2_meas : Measurable f₂ := by
      refine Measurable.of_eval fun a ↦ ?_
      simp_rw [hf2_eq]
      have h1 : Measurable fun p : Matrix (Fin N) (Fin k) ℝ ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          (p.1 *ᵥ v.ofLp) ⟨a.val, by omega⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_matEntry_lb ⟨a.val, by omega⟩ j).comp measurable_fst).mul measurable_const
      have h2 : Measurable fun p : Matrix (Fin N) (Fin k) ℝ ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          c * α * Real.sqrt ε * p.2.1 ⟨a.val, by omega⟩ :=
        measurable_const.mul
          (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) ⟨a.val, by omega⟩).comp
            continuous_subtype_val).measurable.comp measurable_snd)
      exact h1.add h2
    let P_G := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1
    let σ_N := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
    have hprod_ge : ENNReal.ofReal (9 / 10 : ℝ) ≤ (P_G.prod σ_N) (f₂ ⁻¹' E_hi) := by
      rw [Measure.prod_apply_symm (hf2_meas hE_hi_meas)]
      have hsec : ∀ u ∈ U_good,
          ENNReal.ofReal (98 / 100 : ℝ) ≤ P_G ((Prod.mk · u) ⁻¹' (f₂ ⁻¹' E_hi)) := by
        intro u hu
        have hsec_eq : P_G ((Prod.mk · u) ⁻¹' (f₂ ⁻¹' E_hi)) =
            (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)
              { g | T ≤ ∑ a : Fin r, (g a + c * α * Real.sqrt ε * u.1 ⟨a.val, by omega⟩) ^ 2 } := by
          have hGv_meas : Measurable fun G : Matrix (Fin N) (Fin k) ℝ ↦
              fun a : Fin r ↦ (G *ᵥ v.ofLp) ⟨a.val, by omega⟩ := by
            refine Measurable.of_eval fun a ↦ ?_
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_matEntry_lb ⟨a.val, by omega⟩ j).mul measurable_const
          rw [← hG_proj, Measure.map_apply hGv_meas
            (isClosed_le continuous_const (by fun_prop) |>.measurableSet)]
          congr 1
          ext G
          simp [hf2_eq, E_hi]
        rw [hsec_eq]
        have hle := hcond_good u hu
        rw [Measure.real] at hle
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hle
      calc ENNReal.ofReal (9 / 10 : ℝ)
          ≤ ENNReal.ofReal ((98 / 100 : ℝ) * (99 / 100 : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by norm_num)
        _ = ENNReal.ofReal (98 / 100 : ℝ) * ENNReal.ofReal (99 / 100 : ℝ) :=
            ENNReal.ofReal_mul (by norm_num)
        _ ≤ ENNReal.ofReal (98 / 100 : ℝ) * σ_N U_good := by
            have hσ_ge : ENNReal.ofReal (99 / 100 : ℝ) ≤ σ_N U_good := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top σ_N _)]
              exact ENNReal.ofReal_le_ofReal hU_prob
            exact mul_le_mul_of_nonneg_left hσ_ge zero_le
        _ = ∫⁻ _u in U_good, ENNReal.ofReal (98 / 100 : ℝ) ∂σ_N := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in U_good, P_G ((Prod.mk · u) ⁻¹' (f₂ ⁻¹' E_hi)) ∂σ_N :=
            setLIntegral_mono' hU_good_meas hsec
        _ ≤ ∫⁻ u, P_G ((Prod.mk · u) ⁻¹' (f₂ ⁻¹' E_hi)) ∂σ_N :=
            setLIntegral_le_lintegral U_good _
    rw [Measure.real, Measure.map_apply hf2_meas hE_hi_meas]
    calc (9 / 10 : ℝ) = (ENNReal.ofReal (9 / 10 : ℝ)).toReal :=
          (ENNReal.toReal_ofReal (by norm_num)).symm
      _ ≤ ((P_G.prod σ_N) (f₂ ⁻¹' E_hi)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) hprod_ge
  have : IsProbabilityMeasure
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
        fun G ↦ sketchApply S (G + (c * Real.sqrt ε) • B)) := by
    rw [hμ1_eq]; infer_instance
  have : IsProbabilityMeasure
      (((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))).map
        fun p ↦ sketchApply S (p.1 + (c * Real.sqrt ε) • B +
          (c * α * Real.sqrt ε) • Matrix.of fun i j ↦ p.2.1 i * v j)) := by
    have hmeas : Measurable fun p : Matrix (Fin N) (Fin k) ℝ ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        sketchApply S (p.1 + (c * Real.sqrt ε) • B +
          (c * α * Real.sqrt ε) • Matrix.of fun i j ↦ p.2.1 i * v j) := by
      refine Measurable.of_eval fun a ↦ ?_
      simp_rw [sketchApply_apply]
      refine Finset.measurable_sum Finset.univ fun q _ ↦ measurable_const.mul ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      refine (((measurable_matEntry_lb q.1 q.2).comp measurable_fst).add measurable_const).add
        (measurable_const.mul ?_)
      exact (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) q.1).comp
        continuous_subtype_val).measurable.comp measurable_snd).mul measurable_const
    exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  dsimp only
  set μ₁ := (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
    fun G ↦ sketchApply S (G + (c * Real.sqrt ε) • B)
  set μ₂ := ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))).map
    fun p ↦ sketchApply S (p.1 + (c * Real.sqrt ε) • B +
      (c * α * Real.sqrt ε) • Matrix.of fun i j ↦ p.2.1 i * v j)
  have habs := abs_measureReal_sub_le_tvDistance (μ := μ₁) (ν := μ₂) hE_hi_meas
  have hdiff : μ₂.real E_hi - μ₁.real E_hi ≤ |μ₁.real E_hi - μ₂.real E_hi| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith

/-! ### Yao's minimax principle and Theorems 3.3 & 3.1 -/

/-- Yao's minimax averaging lemma: if every fixed input `A` succeeds with probability at least `p`
over `ω ~ P`, then for any input distribution `μ`, some deterministic `ω₀` achieves success
probability at least `p` under `μ`. -/
private theorem yao_minimax_exists {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set (Ω × α)} (hE : MeasurableSet E) {p : ℝ}
    (hpoint : ∀ A : α, p ≤ P.real { ω | (ω, A) ∈ E }) :
    ∃ ω₀ : Ω, p ≤ μ.real { A | (ω₀, A) ∈ E } := by
  by_contra hnone
  push Not at hnone
  have hp_lt : ∀ ω : Ω, μ { A | (ω, A) ∈ E } < ENNReal.ofReal p := by
    intro ω
    have hlt := hnone ω
    rw [Measure.real] at hlt
    have hne : μ { A | (ω, A) ∈ E } ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt) |>.mpr hlt
  have hLHS : ENNReal.ofReal p ≤ (P.prod μ) E := by
    rw [Measure.prod_apply_symm hE]
    calc ENNReal.ofReal p
        = ∫⁻ _A, ENNReal.ofReal p ∂μ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ A, P ((Prod.mk · A) ⁻¹' E) ∂μ := by
          refine lintegral_mono fun A ↦ ?_
          have h := hpoint A
          rw [Measure.real] at h
          calc ENNReal.ofReal p
              ≤ ENNReal.ofReal (P { ω | (ω, A) ∈ E }).toReal := ENNReal.ofReal_le_ofReal h
            _ = P ((Prod.mk · A) ⁻¹' E) := ENNReal.ofReal_toReal (measure_ne_top P _)
  have hRHS : (P.prod μ) E < ENNReal.ofReal p := by
    rw [Measure.prod_apply hE]
    have hlt_top : ∫⁻ ω, μ (Prod.mk ω ⁻¹' E) ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∫⁻ ω, μ (Prod.mk ω ⁻¹' E) ∂P ≤ ∫⁻ _ω, 1 ∂P := lintegral_mono fun _ ↦ prob_le_one
        _ = 1 := by simp
    have hstrict := MeasureTheory.lintegral_strict_mono (IsProbabilityMeasure.ne_zero P)
      (f := fun ω ↦ μ (Prod.mk ω ⁻¹' E)) (g := fun _ ↦ ENNReal.ofReal p)
      aemeasurable_const hlt_top (Filter.Eventually.of_forall hp_lt)
    simpa [lintegral_const, measure_univ] using hstrict
  exact not_lt_of_ge hLHS hRHS

/-- Equal-weight 50/50 mixture of two probability measures. -/
private noncomputable def halfMix {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α) :
    Measure α :=
  (ENNReal.ofReal (1 / 2 : ℝ)) • μ₁ + (ENNReal.ofReal (1 / 2 : ℝ)) • μ₂

private instance isProbabilityMeasure_halfMix {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (halfMix μ₁ μ₂) := by
  constructor
  simp only [halfMix, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem halfMix_real {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (s : Set α) :
    (halfMix μ₁ μ₂).real s = (1 / 2 : ℝ) * μ₁.real s + (1 / 2 : ℝ) * μ₂.real s := by
  simp only [halfMix, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₁ s))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₂ s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]

/-- Embed an `N × k'` matrix into an `n × n` matrix by zero-padding on the right and bottom. -/
def embedTopLeft {N k' n : ℕ} (M : Matrix (Fin N) (Fin k') ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if hr : (r : ℕ) < N then if hc : (c : ℕ) < k' then M ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0

theorem rankKResidual_embedTopLeft {N k' n : ℕ} (hNn : N ≤ n) (hkn : k' ≤ n)
    (M : Matrix (Fin N) (Fin k') ℝ) (r : ℕ) :
    rankKResidual (embedTopLeft (n := n) M) r = rankKResidual M r := by
  let M1 : Matrix (Fin N) (Fin n) ℝ :=
    Matrix.of fun row (col : Fin n) ↦ if hc : (col : ℕ) < k' then M row ⟨col, hc⟩ else 0
  have heq : embedTopLeft (n := n) M =
      Matrix.of fun (row : Fin n) col ↦ if hr : (row : ℕ) < N then M1 ⟨row, hr⟩ col else 0 := by
    ext row col; simp [embedTopLeft, M1]
  rw [heq, rankKResidual_padBottom_zero hNn M1 r, rankKResidual_padRight_zero hkn M r]

/-- Core deterministic distinguishing lower bound: given constants `C_G, c_G > 0` from Lemma 2.1,
if `4 * (C_G + √(5/c_G))^2 * (k + 1) / ε^2 ≤ N` and `k + 1 ≤ N`, and a deterministic linear sketch
`S : Matrix (Fin s) (Fin N × Fin (k + 1)) ℝ` plus measurable estimator `alg` achieve combined
`(1 ± ε)` accuracy at least `4/3` on `distRankDeficient` and `distFull`, then
`(450000000)⁻¹ * (k + 1)^2 / ε^2 < s`. -/
private theorem det_sketch_dim_lb_core
    {C_G c_G : ℝ} (hCG : 0 < C_G) (hcG : 0 < c_G)
    (hG_sv : ∀ {m n : ℕ} (_hn : 1 ≤ n) (_hmn : n ≤ m) {t : ℝ} (_ht : 0 ≤ t),
      1 - Real.exp (-c_G * t ^ 2) ≤
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin m) (Fin n) ℝ) 1 1).real
          { G | Real.sqrt m - C_G * Real.sqrt n - t ≤ singVal G ⟨n - 1, by omega⟩ ∧
                singVal G ⟨n - 1, by omega⟩ ≤ singVal G ⟨0, by omega⟩ ∧
                singVal G ⟨0, by omega⟩ ≤ Real.sqrt m + C_G * Real.sqrt n + t })
    {k s : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (N : ℕ)
    (hN : 4 * (C_G + Real.sqrt (5 / c_G)) ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2 ≤ (N : ℝ))
    (hNk : k + 1 ≤ N)
    (S : Matrix (Fin s) (Fin N × Fin (k + 1)) ℝ)
    (alg : (Fin s → ℝ) → ℝ) (halg : Measurable alg)
    (hacc : (4 / 3 : ℝ) ≤
      (distRankDeficient N (k + 1) 10 ε).real
        { M | (1 - ε) * rankKResidual M k ≤ alg (sketchApply S M) ∧
              alg (sketchApply S M) ≤ (1 + ε) * rankKResidual M k } +
      (distFull N (k + 1) 10 ε).real
        { M | (1 - ε) * rankKResidual M k ≤ alg (sketchApply S M) ∧
              alg (sketchApply S M) ≤ (1 + ε) * rankKResidual M k }) :
    (450000000 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 < (s : ℝ) := by
  by_contra hs_le
  push Not at hs_le
  have hk2 : 2 ≤ k + 1 := by omega
  have : NeZero (k + 1) := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (k + 1))) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h; have :=
      congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v ⟨0, by omega⟩) h; simp at this
  let μ₁ := distRankDeficient N (k + 1) 10 ε
  let μ₂ := distFull N (k + 1) 10 ε
  let t : ℝ := Real.sqrt (5 / c_G) * Real.sqrt ((k + 1 : ℕ) : ℝ)
  let M_sv : ℝ := C_G + Real.sqrt (5 / c_G)
  have hM_pos : 0 < M_sv := by positivity
  have hα_le : M_sv * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (ε / 2) * Real.sqrt (N : ℝ) := by
    have hsq : (M_sv * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ ((ε / 2) * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ ε ^ 2 / 4)
      have h2 : ε ^ 2 / 4 * (4 * M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2) =
          M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) := by field_simp [hε0.ne']
      linarith
    nlinarith [mul_nonneg hM_pos.le (Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)),
      mul_nonneg (by positivity : 0 ≤ ε / 2) (Real.sqrt_nonneg (N : ℝ))]
  have hexp_le : Real.exp (-c_G * t ^ 2) ≤ 1 / 100 := by
    have hct : c_G * t ^ 2 ≥ 10 := by
      have htsq : t ^ 2 = (5 / c_G) * ((k + 1 : ℕ) : ℝ) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [htsq, show c_G * (5 / c_G * ((k + 1 : ℕ) : ℝ)) = 5 * ((k + 1 : ℕ) : ℝ) by
        field_simp [hcG.ne']]
      have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith
    have h10 : Real.exp (-10 : ℝ) ≤ 1 / 100 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (1 / 100 : ℝ)⁻¹ = (100 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.exp_le_exp.mpr (by linarith)).trans h10
  let τ : ℝ := (1 + ε) * ((1 + ε / 2) * Real.sqrt (N : ℝ))
  have hgap : τ < (1 - ε) * (Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt (N : ℝ))) := by
    have hN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by
      have : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      exact lt_of_lt_of_le (by positivity) hN)
    have hLHS_nn : 0 ≤ (1 + ε) * (1 + ε / 2) := by positivity
    have hRHS_nn : 0 ≤ (1 - ε) * (1 - ε / 2) * Real.sqrt (1 + 100 * ε) := by
      have : 0 ≤ 1 - ε := by linarith
      have : 0 ≤ 1 - ε / 2 := by linarith
      positivity
    have hsq_lt : ((1 + ε) * (1 + ε / 2)) ^ 2 <
        ((1 - ε) * (1 - ε / 2) * Real.sqrt (1 + 100 * ε)) ^ 2 := by
      rw [mul_pow ((1 - ε) * (1 - ε / 2)), Real.sq_sqrt (by positivity)]
      have hL1 : (1 + ε) * (1 + ε / 2) ≤ 1 + (5 / 3 : ℝ) * ε := by nlinarith
      have hL : ((1 + ε) * (1 + ε / 2)) ^ 2 ≤ 1 + 5 * ε := by
        calc ((1 + ε) * (1 + ε / 2)) ^ 2 ≤ (1 + (5 / 3 : ℝ) * ε) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hL1 2
          _ ≤ 1 + 5 * ε := by nlinarith
      rcases le_or_gt ε (1 / 6) with hsmall | hbig
      · have hR0 : 1 - (3 / 2) * ε ≤ (1 - ε) * (1 - ε / 2) := by nlinarith
        have hR1 : 1 - 3 * ε ≤ ((1 - ε) * (1 - ε / 2)) ^ 2 := by
          calc 1 - 3 * ε ≤ (1 - (3 / 2) * ε) ^ 2 := by nlinarith
            _ ≤ ((1 - ε) * (1 - ε / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) hR0 2
        have hR2 : (1 - 3 * ε) * (1 + 100 * ε) ≤ ((1 - ε) * (1 - ε / 2)) ^ 2 * (1 + 100 * ε) :=
          mul_le_mul_of_nonneg_right hR1 (by positivity)
        have hstrict : 1 + 5 * ε < (1 - 3 * ε) * (1 + 100 * ε) := by nlinarith
        linarith
      · have hR0 : (1 / 2 : ℝ) ≤ (1 - ε) * (1 - ε / 2) := by nlinarith
        have hR1 : (1 / 4 : ℝ) ≤ ((1 - ε) * (1 - ε / 2)) ^ 2 := by
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
            _ ≤ ((1 - ε) * (1 - ε / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hR0 2
        have hR2 : (1 / 4 : ℝ) * (1 + 100 * ε) ≤ ((1 - ε) * (1 - ε / 2)) ^ 2 * (1 + 100 * ε) :=
          mul_le_mul_of_nonneg_right hR1 (by positivity)
        linarith
    have hbase : (1 + ε) * (1 + ε / 2) < (1 - ε) * (1 - ε / 2) * Real.sqrt (1 + 100 * ε) := by
      nlinarith
    dsimp [τ]
    have hmul := mul_lt_mul_of_pos_right hbase hN_pos
    linarith
  let E_hi : Set (Fin s → ℝ) := { y | τ < alg y }
  have hE_hi_meas : MeasurableSet E_hi := measurableSet_lt measurable_const halg
  have hS_meas : Measurable (sketchApply S) := by
    refine Measurable.of_eval fun a ↦ ?_
    simp_rw [sketchApply_apply]
    exact Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul (measurable_matEntry_lb p.1 p.2)
  let G_sv_set : Set (Matrix (Fin N) (Fin (k + 1)) ℝ) :=
    { G | Real.sqrt N - C_G * Real.sqrt (k + 1 : ℕ) - t ≤ singVal G ⟨(k + 1) - 1, by omega⟩ ∧
          singVal G ⟨(k + 1) - 1, by omega⟩ ≤ singVal G ⟨0, by omega⟩ ∧
          singVal G ⟨0, by omega⟩ ≤ Real.sqrt N + C_G * Real.sqrt (k + 1 : ℕ) + t }
  have hG_meas : MeasurableSet G_sv_set :=
    (measurableSet_le measurable_const (measurable_singVal _)).inter
      ((measurableSet_le (measurable_singVal _) (measurable_singVal _)).inter
        (measurableSet_le (measurable_singVal _) measurable_const))
  have hG_prob : 1 - 1 / 100 ≤
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1).real
        G_sv_set := by
    have h := hG_sv (m := N) (n := k + 1) (by omega) hNk (t := t) (by positivity)
    linarith
  have hres_le_meas : MeasurableSet { M : Matrix (Fin N) (Fin (k + 1)) ℝ |
      rankKResidual M k ≤ (1 + ε / 2) * Real.sqrt N } :=
    measurableSet_le (measurable_rankKResidual k) measurable_const
  have hres_ge_meas : MeasurableSet { M : Matrix (Fin N) (Fin (k + 1)) ℝ |
      Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt N) ≤ rankKResidual M k } :=
    measurableSet_le measurable_const (measurable_rankKResidual k)
  have hμ1_res : 1 - 1 / 100 ≤ μ₁.real { M | rankKResidual M k ≤ (1 + ε / 2) * Real.sqrt N } := by
    let P_base := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (k + 1)))).prod
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1))
    let f₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        Matrix (Fin N) (Fin (k + 1)) ℝ × Matrix (Fin N) (Fin (k + 1)) ℝ →
        Matrix (Fin N) (Fin (k + 1)) ℝ :=
      fun q ↦ q.2.1 + (10 * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1))
    have hf1_meas : Measurable f₁ := by
      have hv : ∀ a : Fin (k + 1), Measurable
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
            Matrix (Fin N) (Fin (k + 1)) ℝ × Matrix (Fin N) (Fin (k + 1)) ℝ ↦ q.1.1 a) := fun a ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) a).comp
          continuous_subtype_val).measurable.comp measurable_fst
      refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      simp only [f₁, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.one_apply, outerProd_apply, smul_eq_mul]
      refine ((measurable_matEntry_lb i j).comp
        (measurable_fst.comp measurable_snd)).add (measurable_const.mul ?_)
      refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
      exact ((measurable_matEntry_lb i l).comp
        (measurable_snd.comp measurable_snd)).mul (measurable_const.sub ((hv l).mul (hv j)))
    have hsub : { q | q.2.1 ∈ G_sv_set } ⊆
        f₁ ⁻¹' { M | rankKResidual M k ≤ (1 + ε / 2) * Real.sqrt N } := by
      intro q hq
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hres_eq : rankKResidual (f₁ q) k = singVal (f₁ q) ⟨k, by omega⟩ := by
        simpa using rankKResidual_eq_minSingVal_of_le (m := N) (k := k + 1) (by omega) hNk (f₁ q)
      rw [hres_eq]
      have hweyl := lem_weyl q.2.1 ((10 * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1)))
        (i := ⟨0, by omega⟩) (j := ⟨k, by omega⟩) (by dsimp only; omega)
      have hidx : (⟨0 + k, by omega⟩ : Fin (min N (k + 1))) = ⟨k, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx] at hweyl
      have hrank_smul : ∀ (a : ℝ) (X : Matrix (Fin N) (Fin (k + 1)) ℝ), (a • X).rank ≤ X.rank := by
        intro a X
        refine Submodule.finrank_mono ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨a • x, by simp⟩
      have hrank : ((10 * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1))).rank ≤ k := by
        calc ((10 * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1))).rank
            ≤ (q.2.2 * (1 - outerProd q.1.1)).rank := hrank_smul _ _
          _ ≤ (1 - outerProd q.1.1).rank := Matrix.rank_mul_le_right _ _
          _ ≤ (k + 1) - 1 :=
              rank_one_sub_outerProd_le (by omega) (mem_sphere_zero_iff_norm.mp q.1.2)
          _ = k := by omega
      have hsv0 : singVal ((10 * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1)))
          ⟨k, by omega⟩ = 0 :=
        (singVal_eq_zero_iff_rank_le _ _).mpr hrank
      rw [hsv0, add_zero] at hweyl
      have hGhi : singVal q.2.1 ⟨0, by omega⟩ ≤ Real.sqrt N + C_G * Real.sqrt (k + 1 : ℕ) + t :=
        hq.2.2
      have hM_eq : C_G * Real.sqrt (k + 1 : ℕ) + t = M_sv * Real.sqrt (k + 1 : ℕ) := by
        dsimp [M_sv, t]; ring
      linarith
    have hPbase_G : P_base.real { q | q.2.1 ∈ G_sv_set } =
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1).real
          G_sv_set := by
      have hproj : P_base.map (Prod.fst ∘ Prod.snd) =
          TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1 := by
        rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
      rw [Measure.real, Measure.real, ← hproj,
        Measure.map_apply (measurable_fst.comp measurable_snd) hG_meas]
      rfl
    calc 1 - 1 / 100
        ≤ P_base.real { q | q.2.1 ∈ G_sv_set } := by rw [hPbase_G]; exact hG_prob
      _ ≤ P_base.real (f₁ ⁻¹' { M | rankKResidual M k ≤ (1 + ε / 2) * Real.sqrt N }) :=
          measureReal_mono hsub
      _ = μ₁.real { M | rankKResidual M k ≤ (1 + ε / 2) * Real.sqrt N } := by
          rw [Measure.real, Measure.real]; dsimp only [μ₁]; rw [distRankDeficient_eq_map]
          rw [Measure.map_apply hf1_meas hres_le_meas]
  have hμ2_res : 1 - 1 / 100 ≤
      μ₂.real { M | Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt N) ≤
        rankKResidual M k } := by
    have hμ2_eq : μ₂ =
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1).map
          fun Z ↦ Real.sqrt (1 + 10 ^ 2 * ε) • Z := distFull_eq_smul_matrixNormal hε0.le
    have hsub : G_sv_set ⊆
        (fun Z : Matrix (Fin N) (Fin (k + 1)) ℝ ↦ Real.sqrt (1 + 10 ^ 2 * ε) • Z) ⁻¹'
          { M | Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt N) ≤ rankKResidual M k } := by
      intro Z hZ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hres_eq : rankKResidual (Real.sqrt (1 + 10 ^ 2 * ε) • Z) k =
          singVal (Real.sqrt (1 + 10 ^ 2 * ε) • Z) ⟨k, by omega⟩ := by
        simpa using rankKResidual_eq_minSingVal_of_le (m := N) (k := k + 1) (by omega) hNk _
      rw [hres_eq, singVal_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        show (10 : ℝ) ^ 2 = 100 by norm_num]
      have hZlo : Real.sqrt N - C_G * Real.sqrt (k + 1 : ℕ) - t ≤ singVal Z ⟨k, by omega⟩ := by
        simpa using hZ.1
      have hM_eq : C_G * Real.sqrt (k + 1 : ℕ) + t = M_sv * Real.sqrt (k + 1 : ℕ) := by
        dsimp [M_sv, t]; ring
      have hlo : (1 - ε / 2) * Real.sqrt N ≤ singVal Z ⟨k, by omega⟩ := by linarith
      exact mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg _)
    calc 1 - 1 / 100
        ≤ (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1).real
            G_sv_set := hG_prob
      _ ≤ (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin (k + 1)) ℝ) 1 1).real
            ((fun Z ↦ Real.sqrt (1 + 10 ^ 2 * ε) • Z) ⁻¹'
              { M | Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt N) ≤ rankKResidual M k }) :=
          measureReal_mono hsub
      _ = μ₂.real { M | Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt N) ≤
            rankKResidual M k } := by
          have hsmul_m : Measurable (fun Z : Matrix (Fin N) (Fin (k + 1)) ℝ ↦
              Real.sqrt (1 + 10 ^ 2 * ε) • Z) := by
            refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
            simp only [Matrix.smul_apply, smul_eq_mul]
            exact measurable_const.mul (measurable_matEntry_lb i j)
          rw [Measure.real, Measure.real, hμ2_eq, Measure.map_apply hsmul_m hres_ge_meas]
  let Good : Set (Matrix (Fin N) (Fin (k + 1)) ℝ) :=
    { M | (1 - ε) * rankKResidual M k ≤ alg (sketchApply S M) ∧
          alg (sketchApply S M) ≤ (1 + ε) * rankKResidual M k }
  have hGood_m : MeasurableSet Good :=
    (measurableSet_le ((measurable_rankKResidual k).const_mul _)
      (halg.comp hS_meas)).inter
      (measurableSet_le (halg.comp hS_meas)
        ((measurable_rankKResidual k).const_mul _))
  have hmeas_pre : MeasurableSet (sketchApply S ⁻¹' E_hi) := hS_meas hE_hi_meas
  have h1_hi : (μ₁.map (sketchApply S)).real E_hi ≤ 1 - μ₁.real Good + 1 / 100 := by
    have hsub_c : sketchApply S ⁻¹' E_hi ⊆
        Goodᶜ ∪ { M | rankKResidual M k ≤ (1 + ε / 2) * Real.sqrt N }ᶜ := by
      intro M hM
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_hi] at hM
      have h1 : alg (sketchApply S M) ≤ (1 + ε) * ((1 + ε / 2) * Real.sqrt N) :=
        hnot.1.2.trans (mul_le_mul_of_nonneg_left hnot.2 (by positivity))
      dsimp only [τ] at hM; linarith
    have hle := (measureReal_mono (μ := μ₁) hsub_c).trans (measureReal_union_le (μ := μ₁) _ _)
    rw [probReal_compl_eq_one_sub hGood_m, probReal_compl_eq_one_sub hres_le_meas] at hle
    have hmap_eq : (μ₁.map (sketchApply S)).real E_hi = μ₁.real (sketchApply S ⁻¹' E_hi) := by
      rw [Measure.real, Measure.real, Measure.map_apply hS_meas hE_hi_meas]
    rw [hmap_eq]; linarith
  have h2_hi : μ₂.real Good - 1 / 100 ≤ (μ₂.map (sketchApply S)).real E_hi := by
    have hsub_c : (sketchApply S ⁻¹' E_hi)ᶜ ⊆
        Goodᶜ ∪ { M | Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt N) ≤
          rankKResidual M k }ᶜ := by
      intro M hM
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, E_hi, not_lt] at hM
      have h1 : (1 - ε) * (Real.sqrt (1 + 100 * ε) * ((1 - ε / 2) * Real.sqrt N)) ≤
          alg (sketchApply S M) :=
        (mul_le_mul_of_nonneg_left hnot.2 (by linarith)).trans hnot.1.1
      linarith
    have hle := (measureReal_mono (μ := μ₂) hsub_c).trans (measureReal_union_le (μ := μ₂) _ _)
    rw [probReal_compl_eq_one_sub hmeas_pre, probReal_compl_eq_one_sub hGood_m,
      probReal_compl_eq_one_sub hres_ge_meas] at hle
    have hmap_eq : (μ₂.map (sketchApply S)).real E_hi = μ₂.real (sketchApply S ⁻¹' E_hi) := by
      rw [Measure.real, Measure.real, Measure.map_apply hS_meas hE_hi_meas]
    rw [hmap_eq]; linarith
  have htv_ge : (4 / 3 : ℝ) - 1 - 2 / 100 ≤
      tvDistance (μ₁.map (sketchApply S)) (μ₂.map (sketchApply S)) := by
    have habs := abs_measureReal_sub_le_tvDistance
      (μ := μ₁.map (sketchApply S)) (ν := μ₂.map (sketchApply S)) hE_hi_meas
    have hdiff : (μ₂.map (sketchApply S)).real E_hi - (μ₁.map (sketchApply S)).real E_hi ≤
        |(μ₁.map (sketchApply S)).real E_hi - (μ₂.map (sketchApply S)).real E_hi| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have htv_le : tvDistance (μ₁.map (sketchApply S)) (μ₂.map (sketchApply S)) ≤ 1 / 8 :=
    lem_lb_tvd_explicit hk2 hε0 hε1 S hs_le
  linarith

/-- Helper computing the embedded matrix height `N` from `n ≥ (8 M_sv^2 + 1) k / ε^2`. -/
private lemma embed_dims_of_ge {M_sv C_G c_G ε : ℝ} {n k : ℕ}
    (hCG : 0 < C_G) (hcG : 0 < c_G) (hM_ge1 : 1 ≤ M_sv)
    (hM_ge : C_G + Real.sqrt (5 / c_G) ≤ M_sv)
    (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (hn : (8 * M_sv ^ 2 + 1) * (k : ℝ) / ε ^ 2 ≤ (n : ℝ)) :
    ∃ N : ℕ,
      4 * (C_G + Real.sqrt (5 / c_G)) ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2 ≤ (N : ℝ) ∧
      k + 1 ≤ N ∧ N ≤ n := by
  let N : ℕ := Nat.ceil (4 * M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2)
  have hN_ge : 4 * M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_ge' : 4 * (C_G + Real.sqrt (5 / c_G)) ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2 ≤ (N : ℝ) := by
    refine le_trans ?_ hN_ge
    have h0 : 0 ≤ C_G + Real.sqrt (5 / c_G) := by positivity
    gcongr
  have hNk : k + 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ 4 * M_sv ^ 2 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((k + 1 : ℕ) : ℝ) = 1 * ((k + 1 : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ (4 * M_sv ^ 2 / ε ^ 2) * ((k + 1 : ℕ) : ℝ) := by gcongr
        _ = 4 * M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2 := by ring
        _ ≤ (N : ℝ) := hN_ge
    exact_mod_cast h2
  have hNn : N ≤ n := by
    have hlt : (N : ℝ) < 4 * M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
    have h1 : 4 * M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2 ≤ 8 * M_sv ^ 2 * (k : ℝ) / ε ^ 2 := by
      calc 4 * M_sv ^ 2 * ((k + 1 : ℕ) : ℝ) / ε ^ 2
          ≤ 4 * M_sv ^ 2 * (2 * (k : ℝ)) / ε ^ 2 := by gcongr
        _ = 8 * M_sv ^ 2 * (k : ℝ) / ε ^ 2 := by ring
    have h2 : (1 : ℝ) ≤ (k : ℝ) / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
    have h3 : 8 * M_sv ^ 2 * (k : ℝ) / ε ^ 2 + 1 ≤ (8 * M_sv ^ 2 + 1) * (k : ℝ) / ε ^ 2 := by
      have : (8 * M_sv ^ 2 + 1) * (k : ℝ) / ε ^ 2 =
          8 * M_sv ^ 2 * (k : ℝ) / ε ^ 2 + (k : ℝ) / ε ^ 2 := by ring
      linarith
    exact_mod_cast (by linarith : (N : ℝ) ≤ (n : ℝ))
  exact ⟨N, hN_ge', hNk, hNn⟩

private lemma sum_fin_lt_eq {m n : ℕ} (hmn : m ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, ¬ (i : ℕ) < m → f i = 0) :
    ∑ i : Fin n, f i = ∑ j : Fin m, f ⟨j.val, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m),
    Finset.sum_eq_zero (fun i hi ↦ hf i (Finset.mem_filter.mp hi).2), add_zero]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
    fun _ _ ↦ rfl

private theorem measurable_embedTopLeft {N k' n : ℕ} :
    Measurable (embedTopLeft (N := N) (k' := k') (n := n)) := by
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_
  simp only [embedTopLeft, Matrix.of_apply]
  split_ifs
  · exact measurable_matEntry_lb _ _
  · exact measurable_const
  · exact measurable_const

/-- **Theorem 3.3** (`thm:lower_bound_one_side`):
For any random linear sketch `S : Ω → Matrix (Fin s) (Fin n × Fin n) ℝ` and measurable estimator
`alg` that approximates the rank-`k` Frobenius residual error `‖A - A_k‖_F` within a `(1 ± ε)`
factor with probability at least `2 / 3` for every `A ∈ ℝ^{n × n}`, we must have
`s ≥ c₁ * k^2 / ε^2` whenever `n ≥ C₀ * k / ε^2` (`k ≥ 1`, `0 < ε ≤ 1/3`). -/
theorem thm_lower_bound_one_side :
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n k s : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
        C₀ * (k : ℝ) / ε ^ 2 ≤ (n : ℝ) →
        ∀ (S : Ω → Matrix (Fin s) (Fin n × Fin n) ℝ), Measurable S →
        ∀ (alg : Matrix (Fin s) (Fin n × Fin n) ℝ → (Fin s → ℝ) → ℝ),
          Measurable (Function.uncurry alg) →
        (∀ A : Matrix (Fin n) (Fin n) ℝ,
          (2 / 3 : ℝ) ≤ P.real { ω |
            (1 - ε) * rankKResidual A k ≤ alg (S ω) (sketchApply (S ω) A) ∧
            alg (S ω) (sketchApply (S ω) A) ≤ (1 + ε) * rankKResidual A k }) →
        c₁ * (k : ℝ) ^ 2 / ε ^ 2 ≤ (s : ℝ) := by
  obtain ⟨C_G, c_G, hCG, hcG, hG_sv⟩ := lem_gaussian_singular_values
  let M_sv : ℝ := max 1 (C_G + Real.sqrt (5 / c_G))
  refine ⟨8 * M_sv ^ 2 + 1, (450000000 : ℝ)⁻¹, by positivity, by positivity, ?_⟩
  intro Ω _ P _ n k s hk ε hε0 hε1 hn S hS alg halg hsucc
  obtain ⟨N, hN_ge', hNk, hNn⟩ := embed_dims_of_ge hCG hcG (le_max_left _ _) (le_max_right _ _) hk
    hε0 hε1 hn
  have hkn : k + 1 ≤ n := hNk.trans hNn
  have : NeZero (k + 1) := ⟨by omega⟩
  -- Apply Yao's minimax to the 50/50 mixture `halfMix μ₁ μ₂` on `N × (k + 1)` matrices.
  let μ₁ := distRankDeficient N (k + 1) 10 ε
  let μ₂ := distFull N (k + 1) 10 ε
  let E_succ : Set (Ω × Matrix (Fin N) (Fin (k + 1)) ℝ) :=
    { p | (1 - ε) * rankKResidual p.2 k ≤ alg (S p.1) (sketchApply (S p.1) (embedTopLeft p.2)) ∧
          alg (S p.1) (sketchApply (S p.1) (embedTopLeft p.2)) ≤ (1 + ε) * rankKResidual p.2 k }
  have hE_meas : MeasurableSet E_succ := by
    have h_sk : Measurable fun p : Ω × Matrix (Fin N) (Fin (k + 1)) ℝ ↦
        sketchApply (S p.1) (embedTopLeft p.2) := by
      have h1 : Measurable fun q : Matrix (Fin s) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
          sketchApply q.1 q.2 := by
        refine Measurable.of_eval fun a ↦ ?_
        simp_rw [sketchApply_apply]
        exact Finset.measurable_sum Finset.univ fun idx _ ↦
          Measurable.mul
            (show Measurable fun q :
                Matrix (Fin s) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ q.1 a idx from
              Measurable.comp
                (show Measurable fun M : Matrix (Fin s) (Fin n × Fin n) ℝ ↦ M a idx from
                  (measurable_pi_apply idx).comp (measurable_pi_apply a))
                measurable_fst)
            (show Measurable fun q :
                Matrix (Fin s) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ q.2 idx.1 idx.2 from
              Measurable.comp
                (show Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦ M idx.1 idx.2 from
                  (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1))
                measurable_snd)
      exact h1.comp ((hS.comp measurable_fst).prodMk (measurable_embedTopLeft.comp measurable_snd))
    have h_alg : Measurable fun p : Ω × Matrix (Fin N) (Fin (k + 1)) ℝ ↦
        alg (S p.1) (sketchApply (S p.1) (embedTopLeft p.2)) :=
      halg.comp ((hS.comp measurable_fst).prodMk h_sk)
    have h_res : Measurable fun p : Ω × Matrix (Fin N) (Fin (k + 1)) ℝ ↦
        rankKResidual p.2 k := (measurable_rankKResidual k).comp measurable_snd
    exact (measurableSet_le (h_res.const_mul _) h_alg).inter
      (measurableSet_le h_alg (h_res.const_mul _))
  have hpoint : ∀ M : Matrix (Fin N) (Fin (k + 1)) ℝ,
      (2 / 3 : ℝ) ≤ P.real { ω | (ω, M) ∈ E_succ } := by
    intro M
    have hA := hsucc (embedTopLeft (n := n) M)
    rwa [rankKResidual_embedTopLeft hNn hkn M k] at hA
  obtain ⟨ω₀, hω₀⟩ := yao_minimax_exists P (halfMix μ₁ μ₂) hE_meas hpoint
  -- Restrict `S ω₀` to the top-left `N × (k + 1)` entries.
  let S_sub : Matrix (Fin s) (Fin N × Fin (k + 1)) ℝ :=
    Matrix.of fun a p ↦ S ω₀ a (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  have hS_sub_eq : ∀ M : Matrix (Fin N) (Fin (k + 1)) ℝ,
      sketchApply (S ω₀) (embedTopLeft (n := n) M) = sketchApply S_sub M := by
    intro M; ext a
    simp only [sketchApply_apply, embedTopLeft, S_sub, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
      sum_fin_lt_eq hNn _ fun r hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hr]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_fin_lt_eq hkn _ fun c hc ↦ by simp [r.isLt, hc]]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [r.isLt, c.isLt]
  rw [halfMix_real] at hω₀
  have hacc : (4 / 3 : ℝ) ≤
      μ₁.real { M | (1 - ε) * rankKResidual M k ≤ alg (S ω₀) (sketchApply S_sub M) ∧
                    alg (S ω₀) (sketchApply S_sub M) ≤ (1 + ε) * rankKResidual M k } +
      μ₂.real { M | (1 - ε) * rankKResidual M k ≤ alg (S ω₀) (sketchApply S_sub M) ∧
                    alg (S ω₀) (sketchApply S_sub M) ≤ (1 + ε) * rankKResidual M k } := by
    have hset : { M : Matrix (Fin N) (Fin (k + 1)) ℝ | (ω₀, M) ∈ E_succ } =
        { M | (1 - ε) * rankKResidual M k ≤ alg (S ω₀) (sketchApply S_sub M) ∧
              alg (S ω₀) (sketchApply S_sub M) ≤ (1 + ε) * rankKResidual M k } := by
      ext M; simp [E_succ, hS_sub_eq M]
    rw [hset] at hω₀
    linarith
  have hhalg : Measurable (alg (S ω₀)) :=
    halg.comp (measurable_const.prodMk measurable_id)
  have hlt := det_sketch_dim_lb_core hCG hcG hG_sv hk hε0 hε1 N hN_ge' hNk S_sub
    (alg (S ω₀)) hhalg hacc
  have hk_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    nlinarith
  calc (450000000 : ℝ)⁻¹ * (k : ℝ) ^ 2 / ε ^ 2
      ≤ (450000000 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by gcongr
    _ ≤ (s : ℝ) := hlt.le

/-- Low-rank factorization of any `k' × t` matrix `T'` through a basis of its column space of
dimension `t' = T'.rank ≤ k'`: `T' = T'' * C` with `T'' : Matrix (Fin k') (Fin t') ℝ`. -/
private theorem exists_col_factorization {k' t : ℕ} (T' : Matrix (Fin k') (Fin t) ℝ) :
    ∃ (t' : ℕ) (_ : t' ≤ k') (T'' : Matrix (Fin k') (Fin t') ℝ) (C : Matrix (Fin t') (Fin t) ℝ),
      T' = T'' * C := by
  let U : Submodule ℝ (Fin k' → ℝ) := LinearMap.range T'.mulVecLin
  let t' : ℕ := Module.finrank ℝ U
  have ht' : t' ≤ k' := by
    calc t' ≤ Module.finrank ℝ (Fin k' → ℝ) := Submodule.finrank_le U
      _ = k' := by simp
  let b : Module.Basis (Fin t') ℝ U := Module.finBasis ℝ U
  let T'' : Matrix (Fin k') (Fin t') ℝ := Matrix.of fun i j ↦ (b j : Fin k' → ℝ) i
  have hcol_mem : ∀ c : Fin t, (fun i : Fin k' ↦ T' i c) ∈ U := fun c ↦
    ⟨Pi.single c 1, by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  let C : Matrix (Fin t') (Fin t) ℝ :=
    Matrix.of fun j c ↦ b.repr ⟨fun i ↦ T' i c, hcol_mem c⟩ j
  refine ⟨t', ht', T'', C, ?_⟩
  ext i c
  simp only [Matrix.mul_apply, T'', C, Matrix.of_apply]
  have hrepr := b.sum_repr ⟨fun i' ↦ T' i' c, hcol_mem c⟩
  have hi : (∑ j : Fin t', (b.repr ⟨fun i' ↦ T' i' c, hcol_mem c⟩) j • (b j : Fin k' → ℝ)) i =
      T' i c := by
    have h := congrFun (congrArg Subtype.val hrepr) i
    simp only [Submodule.coe_sum, SetLike.val_smul] at h
    exact h
  rw [← hi]
  simp [Finset.sum_apply, mul_comm]

/-- **Theorem 3.1** (`thm:lower_bound`):
For any random bilinear sketching matrices `S : Ω → Matrix (Fin s) (Fin n) ℝ` and
`T : Ω → Matrix (Fin n) (Fin t) ℝ` and measurable estimator `alg`, if
`alg (S ω) (T ω) (S ω * A * T ω)` approximates `‖A - A_k‖_F` within `1 ± ε` with probability at
least `2 / 3` for every `A ∈ ℝ^{n × n}`, then `s ≥ c₁ * k / ε^2` and `t ≥ c₁ * k / ε^2`
whenever `n ≥ C₀ * k / ε^2` (`k ≥ 1`, `0 < ε ≤ 1/3`). -/
theorem thm_lower_bound :
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n k s t : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
        C₀ * (k : ℝ) / ε ^ 2 ≤ (n : ℝ) →
        ∀ (S : Ω → Matrix (Fin s) (Fin n) ℝ), Measurable S →
        ∀ (T : Ω → Matrix (Fin n) (Fin t) ℝ), Measurable T →
        ∀ (alg : Matrix (Fin s) (Fin n) ℝ → Matrix (Fin n) (Fin t) ℝ →
          Matrix (Fin s) (Fin t) ℝ → ℝ),
        Measurable (fun p : (Matrix (Fin s) (Fin n) ℝ × Matrix (Fin n) (Fin t) ℝ) ×
          Matrix (Fin s) (Fin t) ℝ ↦ alg p.1.1 p.1.2 p.2) →
        (∀ A : Matrix (Fin n) (Fin n) ℝ,
          (2 / 3 : ℝ) ≤ P.real { ω |
            (1 - ε) * rankKResidual A k ≤ alg (S ω) (T ω) (S ω * A * T ω) ∧
            alg (S ω) (T ω) (S ω * A * T ω) ≤ (1 + ε) * rankKResidual A k }) →
        c₁ * (k : ℝ) / ε ^ 2 ≤ (s : ℝ) ∧ c₁ * (k : ℝ) / ε ^ 2 ≤ (t : ℝ) := by
  obtain ⟨C_G, c_G, hCG, hcG, hG_sv⟩ := lem_gaussian_singular_values
  let M_sv : ℝ := max 1 (C_G + Real.sqrt (5 / c_G))
  refine ⟨8 * M_sv ^ 2 + 1, (450000000 : ℝ)⁻¹, by positivity, by positivity, ?_⟩
  intro Ω _ P _ n k s t hk ε hε0 hε1 hn S hS T hT alg halg hsucc
  -- Prove the one-sided lower bound `c₁ * k / ε^2 ≤ s'` for any bilinear sketch on `(Ω, P)`,
  -- then apply it directly and to `(Tᵀ, Sᵀ)` via `A ↦ Aᵀ` to obtain the symmetric bound on `t`.
  have hone_side : ∀ {s' t' : ℕ}
      (S₀ : Ω → Matrix (Fin s') (Fin n) ℝ), Measurable S₀ →
      ∀ (T₀ : Ω → Matrix (Fin n) (Fin t') ℝ), Measurable T₀ →
      ∀ (alg₀ : Matrix (Fin s') (Fin n) ℝ → Matrix (Fin n) (Fin t') ℝ →
        Matrix (Fin s') (Fin t') ℝ → ℝ),
      Measurable (fun p : (Matrix (Fin s') (Fin n) ℝ × Matrix (Fin n) (Fin t') ℝ) ×
        Matrix (Fin s') (Fin t') ℝ ↦ alg₀ p.1.1 p.1.2 p.2) →
      (∀ A : Matrix (Fin n) (Fin n) ℝ,
        (2 / 3 : ℝ) ≤ P.real { ω |
          (1 - ε) * rankKResidual A k ≤ alg₀ (S₀ ω) (T₀ ω) (S₀ ω * A * T₀ ω) ∧
          alg₀ (S₀ ω) (T₀ ω) (S₀ ω * A * T₀ ω) ≤ (1 + ε) * rankKResidual A k }) →
      (450000000 : ℝ)⁻¹ * (k : ℝ) / ε ^ 2 ≤ (s' : ℝ) := by
    intro s' t' S₀ hS₀ T₀ hT₀ alg₀ halg₀ hsucc₀
    obtain ⟨N, hN_ge', hNk, hNn⟩ := embed_dims_of_ge hCG hcG (le_max_left _ _) (le_max_right _ _) hk
      hε0 hε1 hn
    have hkn : k + 1 ≤ n := hNk.trans hNn
    have : NeZero (k + 1) := ⟨by omega⟩
    let μ₁ := distRankDeficient N (k + 1) 10 ε
    let μ₂ := distFull N (k + 1) 10 ε
    let E_succ : Set (Ω × Matrix (Fin N) (Fin (k + 1)) ℝ) :=
      { p | (1 - ε) * rankKResidual p.2 k ≤
              alg₀ (S₀ p.1) (T₀ p.1) (S₀ p.1 * embedTopLeft (n := n) p.2 * T₀ p.1) ∧
            alg₀ (S₀ p.1) (T₀ p.1) (S₀ p.1 * embedTopLeft (n := n) p.2 * T₀ p.1) ≤
              (1 + ε) * rankKResidual p.2 k }
    have hE_meas : MeasurableSet E_succ := by
      have h_bilin : Measurable fun p : Ω × Matrix (Fin N) (Fin (k + 1)) ℝ ↦
          S₀ p.1 * embedTopLeft (n := n) p.2 * T₀ p.1 := by
        have hmul_meas : Measurable fun q : (Matrix (Fin s') (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ×
            Matrix (Fin n) (Fin t') ℝ ↦ q.1.1 * q.1.2 * q.2 := by
          refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
          simp only [Matrix.mul_apply]
          refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
          exact (Finset.measurable_sum Finset.univ fun r _ ↦
            ((measurable_matEntry_lb i r).comp (measurable_fst.comp measurable_fst)).mul
              ((measurable_matEntry_lb r c).comp (measurable_snd.comp measurable_fst))).mul
            ((measurable_matEntry_lb c j).comp measurable_snd)
        exact hmul_meas.comp
          (((hS₀.comp measurable_fst).prodMk (measurable_embedTopLeft.comp measurable_snd)).prodMk
            (hT₀.comp measurable_fst))
      have h_alg : Measurable fun p : Ω × Matrix (Fin N) (Fin (k + 1)) ℝ ↦
          alg₀ (S₀ p.1) (T₀ p.1) (S₀ p.1 * embedTopLeft (n := n) p.2 * T₀ p.1) :=
        halg₀.comp (((hS₀.comp measurable_fst).prodMk (hT₀.comp measurable_fst)).prodMk h_bilin)
      have h_res : Measurable fun p : Ω × Matrix (Fin N) (Fin (k + 1)) ℝ ↦
          rankKResidual p.2 k := (measurable_rankKResidual k).comp measurable_snd
      exact (measurableSet_le (h_res.const_mul _) h_alg).inter
        (measurableSet_le h_alg (h_res.const_mul _))
    have hpoint : ∀ M : Matrix (Fin N) (Fin (k + 1)) ℝ,
        (2 / 3 : ℝ) ≤ P.real { ω | (ω, M) ∈ E_succ } := by
      intro M
      have hA := hsucc₀ (embedTopLeft (n := n) M)
      rwa [rankKResidual_embedTopLeft hNn hkn M k] at hA
    obtain ⟨ω₀, hω₀⟩ := yao_minimax_exists P (halfMix μ₁ μ₂) hE_meas hpoint
    let S' : Matrix (Fin s') (Fin N) ℝ := Matrix.of fun i r ↦ S₀ ω₀ i ⟨r.val, by omega⟩
    let T' : Matrix (Fin (k + 1)) (Fin t') ℝ := Matrix.of fun c j ↦ T₀ ω₀ ⟨c.val, by omega⟩ j
    have hSAT_eq : ∀ M : Matrix (Fin N) (Fin (k + 1)) ℝ,
        S₀ ω₀ * embedTopLeft (n := n) M * T₀ ω₀ = S' * M * T' := by
      intro M; ext i j
      simp only [Matrix.mul_apply, embedTopLeft, S', T', Matrix.of_apply]
      rw [sum_fin_lt_eq hkn _ fun r hr ↦ by
        have hz : ∑ c : Fin n, S₀ ω₀ i c * (if h1 : (c : ℕ) < N then
            if h2 : (r : ℕ) < k + 1 then M ⟨c, h1⟩ ⟨r, h2⟩ else 0 else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by split_ifs <;> simp
        rw [hz, zero_mul]]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [sum_fin_lt_eq hNn _ fun c hc ↦ by simp [hc]]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [c.isLt, r.isLt]
    obtain ⟨t'', ht'_le, T'', C, hT'_eq⟩ := exists_col_factorization T'
    let L_vec : Matrix (Fin (s' * t'')) (Fin N × Fin (k + 1)) ℝ :=
      Matrix.of fun idx p ↦
        let q := finProdFinEquiv.symm idx
        S' q.1 p.1 * T'' p.2 q.2
    let decodeMat : (Fin (s' * t'') → ℝ) → Matrix (Fin s') (Fin t'') ℝ :=
      fun y ↦ Matrix.of fun i j ↦ y (finProdFinEquiv (i, j))
    have hdecode_eq : ∀ M : Matrix (Fin N) (Fin (k + 1)) ℝ,
        decodeMat (sketchApply L_vec M) = S' * M * T'' := by
      intro M; ext i j
      simp only [decodeMat, sketchApply_apply, L_vec, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.mul_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    let alg' : (Fin (s' * t'') → ℝ) → ℝ := fun y ↦ alg₀ (S₀ ω₀) (T₀ ω₀) (decodeMat y * C)
    have halg'_meas : Measurable alg' := by
      have hdec_meas : Measurable fun y : Fin (s' * t'') → ℝ ↦ decodeMat y * C := by
        refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
        simp only [Matrix.mul_apply, decodeMat, Matrix.of_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          (measurable_pi_apply _).mul measurable_const
      exact halg₀.comp ((measurable_const.prodMk measurable_const).prodMk hdec_meas)
    have halg'_eq : ∀ M : Matrix (Fin N) (Fin (k + 1)) ℝ,
        alg' (sketchApply L_vec M) =
          alg₀ (S₀ ω₀) (T₀ ω₀) (S₀ ω₀ * embedTopLeft (n := n) M * T₀ ω₀) := by
      intro M
      dsimp [alg']
      rw [hdecode_eq M, hSAT_eq M, hT'_eq, Matrix.mul_assoc]
    rw [halfMix_real] at hω₀
    have hacc : (4 / 3 : ℝ) ≤
        μ₁.real { M | (1 - ε) * rankKResidual M k ≤ alg' (sketchApply L_vec M) ∧
                      alg' (sketchApply L_vec M) ≤ (1 + ε) * rankKResidual M k } +
        μ₂.real { M | (1 - ε) * rankKResidual M k ≤ alg' (sketchApply L_vec M) ∧
                      alg' (sketchApply L_vec M) ≤ (1 + ε) * rankKResidual M k } := by
      have hset : { M : Matrix (Fin N) (Fin (k + 1)) ℝ | (ω₀, M) ∈ E_succ } =
          { M | (1 - ε) * rankKResidual M k ≤ alg' (sketchApply L_vec M) ∧
                alg' (sketchApply L_vec M) ≤ (1 + ε) * rankKResidual M k } := by
        ext M; simp [E_succ, halg'_eq M]
      rw [hset] at hω₀; linarith
    have hst'_gt := det_sketch_dim_lb_core hCG hcG hG_sv hk hε0 hε1 N hN_ge' hNk L_vec alg'
      halg'_meas hacc
    have hprod_le : ((s' * t'' : ℕ) : ℝ) ≤ (s' : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht'_le) (Nat.cast_nonneg s')
    have hdiv : (450000000 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) / ε ^ 2 ≤ (s' : ℝ) := by
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hmul : (450000000 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) / ε ^ 2 * ((k + 1 : ℕ) : ℝ) ≤
          (s' : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        calc (450000000 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) / ε ^ 2 * ((k + 1 : ℕ) : ℝ)
            = (450000000 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by ring
          _ ≤ ((s' * t'' : ℕ) : ℝ) := hst'_gt.le
          _ ≤ (s' : ℝ) * ((k + 1 : ℕ) : ℝ) := hprod_le
      exact le_of_mul_le_mul_right hmul hk1_pos
    calc (450000000 : ℝ)⁻¹ * (k : ℝ) / ε ^ 2
        ≤ (450000000 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) / ε ^ 2 := by
          gcongr; exact_mod_cast Nat.le_succ k
      _ ≤ (s' : ℝ) := hdiv
  refine ⟨hone_side S hS T hT alg halg hsucc, ?_⟩
  have htr_meas : ∀ {a b : ℕ}, Measurable (Matrix.transpose : Matrix (Fin a) (Fin b) ℝ →
    Matrix (Fin b) (Fin a) ℝ) := by
    intro a b
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.transpose_apply]
    exact measurable_matEntry_lb j i
  let algT : Matrix (Fin t) (Fin n) ℝ → Matrix (Fin n) (Fin s) ℝ →
      Matrix (Fin t) (Fin s) ℝ → ℝ :=
    fun T' S' M ↦ alg S'ᵀ T'ᵀ Mᵀ
  have halgT : Measurable fun p : (Matrix (Fin t) (Fin n) ℝ × Matrix (Fin n) (Fin s) ℝ) ×
      Matrix (Fin t) (Fin s) ℝ ↦ algT p.1.1 p.1.2 p.2 :=
    halg.comp (((htr_meas.comp (measurable_snd.comp measurable_fst)).prodMk
      (htr_meas.comp (measurable_fst.comp measurable_fst))).prodMk
      (htr_meas.comp measurable_snd))
  refine hone_side (fun ω ↦ (T ω)ᵀ) (htr_meas.comp hT)
    (fun ω ↦ (S ω)ᵀ) (htr_meas.comp hS) algT halgT fun A ↦ ?_
  have hA := hsucc Aᵀ
  rw [rankKResidual_transpose] at hA
  refine hA.trans_eq ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, algT, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.mul_assoc]

end Papers.arxiv_2408_08494
