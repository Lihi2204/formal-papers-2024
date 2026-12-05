module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09754.SpsvdBreakdown
public import Papers.arxiv_2402_09754.StatisticalAccuracy
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Sample-Matrix and ELSVD Counterexamples (`Appendix A.1` & `Equation (4)`)

This module constructs genuine sample-matrix and objective counterexamples witnessing statement
boundaries documented in `README.md#formalization-notes` for Han, Kim, and Jung, *"Robust SVD Made
Easy: A fast and
reliable algorithm for large-scale data analysis"* (`arXiv:2402.09754v1`):

## Main declarations

* `Papers.«arxiv-2402.09754».not_consistency_without_sign_alignment_ellipticalCircle`: sample-matrix
  counterexample on the i.i.d. product space `(ℕ → ℝ)` with marginal `ellipticalCircleMeasure`
  (`S = diag(4, 1)`), showing that for the ordered orthonormal eigenbasis `bAlt := ![-e₀, e₁]` of
  `S`, the rank-1 SpSVD estimator `(spsvd (Xmat (n + 1) ω) 1 ...).v 0` converges almost surely up
  to sign to `bAlt 0` while failing to converge almost surely without `±1` sign alignment.
* `Papers.«arxiv-2402.09754».not_exists_elSvdStep_min_without_lsc_or_lower_bound`: counterexamples
  showing that `Equation (4)` (`argmin`) need not attain a minimum when either sphere lower
  boundedness or lower semicontinuity is omitted, even with `ρ_{ij}(z) = z²` and sphere-bounded
  (or sphere-upper-bounded) regularizers.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2402_09754

noncomputable section

/-! ### 1. Sample-Matrix Sign-Alignment Counterexample (`Appendix A.1 Theorem`) -/

section SignAlignmentCounterexample

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ ellipticalCircleMeasure)`, the coordinate random
vectors `X i ω := ellipticalCircleMap (ω i)` satisfy all hypotheses of the consistency theorem
with scatter matrix `ellipticalCircleMatrix = diag(4, 1)`. For the ordered orthonormal eigenbasis
`bAlt := ![-e₀, e₁]` of `ellipticalCircleMatrix`, `(spsvd (Xmat (n + 1) ω) 1 ...).v 0` converges
almost surely up to sign to `bAlt 0`, while `¬ Tendsto (fun n ↦ ‖vhat n ω - bAlt 0‖) atTop (𝓝 0)`
almost surely. -/
theorem not_consistency_without_sign_alignment_ellipticalCircle :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ellipticalCircleMeasure)
    let X : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ellipticalCircleMap (ω i)
    let Xmat : (n : ℕ) → (ℕ → ℝ) → Matrix (Fin n) (Fin 2) ℝ :=
      fun n ω ↦ sampleDataMatrix (fun i : Fin n ↦ X i.1 ω)
    let vhat : (n : ℕ) → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun n ω ↦ (spsvd (Xmat (n + 1) ω) 1 (Nat.succ_pos n) (by omega)).v 0
    let bAlt : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ if j = 0 then -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
              else EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧
      IsElliptical μ (X 0) ellipticalCircleMatrix ∧
      μ {ω | X 0 ω = 0} = 0 ∧
      (∃ hS : ellipticalCircleMatrix.PosSemidef,
        StrictAnti
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
            finrank_euclideanSpace_fin)) ∧
      Orthonormal ℝ bAlt ∧
      (∀ j : Fin 2, ellipticalCircleMatrix.toEuclideanLin (bAlt j) =
        ((![4, 1] : Fin 2 → ℝ) j) • bAlt j) ∧
      (∀ᵐ ω ∂μ,
        Filter.Tendsto
          (fun n : ℕ ↦ min ‖vhat n ω - bAlt 0‖ ‖vhat n ω + bAlt 0‖)
          Filter.atTop (nhds 0) ∧
        ¬ Filter.Tendsto
          (fun n : ℕ ↦ ‖vhat n ω - bAlt 0‖) Filter.atTop (nhds 0)) := by
  intro μ X Xmat vhat bAlt
  obtain ⟨hprob_marg, hmeas_map, hell_marg, hzero_marg, hS, hstrict⟩ := ellipticalCircle_witness
  have : IsProbabilityMeasure ellipticalCircleMeasure := hprob_marg
  have hprob_prod : IsProbabilityMeasure μ := inferInstance
  have hX_meas : ∀ i : ℕ, Measurable (X i) := fun i ↦ hmeas_map.comp (measurable_pi_apply i)
  have hX_ind : ProbabilityTheory.iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ hmeas_map
  have hX_law : ∀ i : ℕ, μ.map (X i) = ellipticalCircleMeasure.map ellipticalCircleMap := fun i ↦ by
    change Measure.map (ellipticalCircleMap ∘ fun ω : ℕ → ℝ ↦ ω i) μ = _
    have hmarg : μ.map (fun ω : ℕ → ℝ ↦ ω i) = ellipticalCircleMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ellipticalCircleMeasure) i
    rw [← Measure.map_map hmeas_map (measurable_pi_apply i), hmarg]
  have hX_id : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, by rw [hX_law i, hX_law 0]⟩
  have hX_ell : IsElliptical μ (X 0) ellipticalCircleMatrix := by
    intro t₁ t₂ ht
    change MeasureTheory.charFun (μ.map (X 0)) t₁ = MeasureTheory.charFun (μ.map (X 0)) t₂
    rw [hX_law 0]
    exact hell_marg t₁ t₂ ht
  have hX0_zero : μ {ω | X 0 ω = 0} = 0 := by
    have hpre : {ω : ℕ → ℝ | X 0 ω = 0} =
        (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' (ellipticalCircleMap ⁻¹' {(0 : EuclideanSpace ℝ (Fin 2))}) :=
      rfl
    have hmset : MeasurableSet (ellipticalCircleMap ⁻¹' {(0 : EuclideanSpace ℝ (Fin 2))}) :=
      hmeas_map (measurableSet_singleton 0)
    have hmarg0 : μ.map (fun ω : ℕ → ℝ ↦ ω 0) = ellipticalCircleMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ellipticalCircleMeasure) 0
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hmset, hmarg0]
    exact hzero_marg
  have hbAlt_orth : Orthonormal ℝ bAlt := by
    refine orthonormal_iff_ite.2 fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp [bAlt, PiLp.inner_apply, PiLp.single_apply]
  have hbAlt_eig : ∀ j : Fin 2, ellipticalCircleMatrix.toEuclideanLin (bAlt j) =
      ((![4, 1] : Fin 2 → ℝ) j) • bAlt j := fun j ↦ by
    rw [ellipticalCircleMatrix_def]
    ext k; fin_cases j <;> fin_cases k <;>
      simp [bAlt, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  let bOnb : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk hbAlt_orth (by
      have hli := hbAlt_orth.linearIndependent
      have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range bAlt)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
      exact (Submodule.eq_top_of_finrank_eq hfin).ge)
  have hcons := consistency_spsvd_rankOne μ le_rfl X hX_ind hX_meas hX_id hX_ell hX0_zero hS hstrict
  let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
    finrank_euclideanSpace_fin
  have hv0_span : v 0 = bAlt 0 ∨ v 0 = -bAlt 0 := by
    have hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
    have heig0 : hSymm.eigenvalues finrank_euclideanSpace_fin 0 = 4 := by
      have hanti : Antitone (![4, 1] : Fin 2 → ℝ) := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
      rw [hSymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin bOnb hanti fun j ↦ by
        simpa [bOnb] using hbAlt_eig j]
      rfl
    have heig_v0 := hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin 0
    rw [RCLike.ofReal_real_eq_id, id_eq, heig0] at heig_v0
    have hcoord1 : (v 0).ofLp 1 = 0 := by
      have hlhs : (ellipticalCircleMatrix.toEuclideanLin (v 0)).ofLp 1 = (v 0).ofLp 1 := by
        rw [ellipticalCircleMatrix_def]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hrhs : (ellipticalCircleMatrix.toEuclideanLin (v 0)).ofLp 1 = 4 * (v 0).ofLp 1 :=
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) heig_v0
      linarith
    have hnorm1 : ‖v 0‖ = 1 := (hSymm.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 0
    have hns := congrArg (· ^ 2) hnorm1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hns
    have hsq : (v 0).ofLp 0 ^ 2 = 1 := by
      have h0 : ‖(v 0).ofLp 0‖ ^ 2 = (v 0).ofLp 0 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have h1 : ‖(v 0).ofLp 1‖ ^ 2 = 0 := by simp [hcoord1]
      linarith
    rcases sq_eq_one_iff.1 hsq with hpos | hneg
    · right; ext k; fin_cases k <;> simp [bAlt, hpos, hcoord1]
    · left; ext k; fin_cases k <;> simp [bAlt, hneg, hcoord1]
  refine ⟨hprob_prod, hX_ind, hX_meas, hX_id, hX_ell, hX0_zero, ⟨hS, hstrict⟩,
    hbAlt_orth, hbAlt_eig, ?_⟩
  filter_upwards [hcons] with ω ⟨hmin, _⟩
  have hmin' : Filter.Tendsto
      (fun n : ℕ ↦ min ‖vhat n ω - v 0‖ ‖vhat n ω + v 0‖) Filter.atTop (nhds 0) := by
    exact hmin
  have hmin_alt : Filter.Tendsto
      (fun n : ℕ ↦ min ‖vhat n ω - bAlt 0‖ ‖vhat n ω + bAlt 0‖)
      Filter.atTop (nhds 0) := by
    rcases hv0_span with hv0 | hv0
    · simpa [hv0] using hmin'
    · have hswap : (fun n : ℕ ↦ min ‖vhat n ω - bAlt 0‖ ‖vhat n ω + bAlt 0‖) =
          fun n : ℕ ↦ min ‖vhat n ω - v 0‖ ‖vhat n ω + v 0‖ := by
        ext n; rw [hv0, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
      rw [hswap]; exact hmin'
  refine ⟨hmin_alt, fun hlim ↦ ?_⟩
  have hdist_ge : ∀ n : ℕ, 1 ≤ ‖vhat n ω - bAlt 0‖ := fun n ↦ by
    have hv_eq : vhat n ω = rightSingularVec (rowNormalize (Xmat (n + 1) ω)) 0 :=
      spsvd_rankOne_v_eq (Xmat (n + 1) ω) (Nat.succ_pos n) (by omega)
    have h0_nn : 0 ≤ (vhat n ω).ofLp 0 := by
      rw [hv_eq]
      exact rightSingularVec_zero_coord_zero_nonneg (by omega) (rowNormalize (Xmat (n + 1) ω))
    have hcoord0 : (bAlt 0).ofLp 0 = -1 := by simp [bAlt]
    have hle_norm : |(vhat n ω - bAlt 0).ofLp 0| ≤ ‖vhat n ω - bAlt 0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vhat n ω - bAlt 0) 0
    have hdiff_ge : 1 ≤ |(vhat n ω - bAlt 0).ofLp 0| := by
      rw [PiLp.sub_apply, hcoord0, sub_neg_eq_add]
      exact le_trans (by linarith) (le_abs_self _)
    exact hdiff_ge.trans hle_norm
  have hzero_ge : 1 ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hdist_ge
  norm_num at hzero_ge

end SignAlignmentCounterexample

/-! ### 2. Non-Existence of `Equation (4)` Minimizers Without Lower Bound or Semicontinuity -/

section ElSvdArgminCounterexample

private lemma norm_toLp_two_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y))]

private lemma no_elSvdStep_min_unbdd :
    let F := elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0) (n := 2) (p := 2)
    let P2_unbdd : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
      if v.ofLp 1 = 1 then 0 else -1 / (1 - |v.ofLp 1|)
    (∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → P2_unbdd v ≤ 0) ∧
    (¬ ∃ t ∈ F, IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      elSvdObjective 0 (fun _ _ z ↦ z ^ 2) (fun _ ↦ 0) P2_unbdd t.1 t.2.1 t.2.2) F t) := by
  intro F P2_unbdd
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · have h1 : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hv
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    have habs_le : |v.ofLp 1| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (v.ofLp 0)]
    dsimp only [P2_unbdd]; split_ifs
    · exact le_rfl
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.2 habs_le)
  · rintro ⟨⟨d, u, v⟩, ⟨_, hu, _, _, _⟩, hmin⟩
    obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (-elSvdObjective 0 (fun _ _ z ↦ z ^ 2)
      (fun _ ↦ 0) P2_unbdd d u v + 1)
    let δ : ℝ := 1 / ((m : ℝ) + 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 := by rw [div_lt_one (by positivity)]; linarith
    let y : ℝ := 1 - δ
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have hy_lt : y < 1 := by dsimp [y]; linarith
    have hx_nn : 0 ≤ 1 - y ^ 2 := by nlinarith
    let v' : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then √(1 - y ^ 2) else y)
    have hv'_norm : ‖v'‖ = 1 := norm_toLp_two_unit (by rw [Real.sq_sqrt hx_nn]; ring)
    have hmem' : (0, u, v') ∈ F := ⟨le_rfl, hu, hv'_norm, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
    have hle := isMinOn_iff.1 hmin _ hmem'
    dsimp only at hle
    have hsum0 : ∑ i : Fin 2, ∑ j : Fin 2,
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) i j - 0 * u.ofLp i * v'.ofLp j) ^ 2 = 0 := by
      simp only [Matrix.zero_apply, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
    have hv'1 : v'.ofLp 1 = y := rfl
    have hP2v' : P2_unbdd v' = -((m : ℝ) + 2) := by
      dsimp only [P2_unbdd]
      rw [hv'1, ite_eq_right hy_lt.ne, abs_of_pos hy_pos]
      have h1my : 1 - y = δ := by dsimp [y]; ring
      rw [h1my]
      dsimp only [δ]
      field_simp
    have hobj' : elSvdObjective 0 (fun _ _ z ↦ z ^ 2) (fun _ ↦ 0) P2_unbdd 0 u v' =
        -((m : ℝ) + 2) := by rw [elSvdObjective_def, hsum0, zero_add, zero_add, hP2v']
    rw [hobj'] at hle; linarith [hm, hle]

private lemma no_elSvdStep_min_nonlsc :
    let F := elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0) (n := 2) (p := 2)
    let P1_nonlsc : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
      if u.ofLp 0 = 1 then 1 else 1 - u.ofLp 0
    (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → 0 ≤ P1_nonlsc u ∧ P1_nonlsc u ≤ 2) ∧
    (¬ ∃ t ∈ F, IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      elSvdObjective 0 (fun _ _ z ↦ z ^ 2) P1_nonlsc (fun _ ↦ 0) t.1 t.2.1 t.2.2) F t) := by
  intro F P1_nonlsc
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have h1 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    have hu0_lo : -1 ≤ u.ofLp 0 := by nlinarith [sq_nonneg (u.ofLp 1)]
    have hu0_hi : u.ofLp 0 ≤ 1 := by nlinarith [sq_nonneg (u.ofLp 1)]
    dsimp only [P1_nonlsc]; split_ifs
    · exact ⟨zero_le_one, by norm_num⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨⟨d, u, v⟩, ⟨_, hu, hv, _, _⟩, hmin⟩
    have h1 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    have hsum_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) i j - d * u.ofLp i * v.ofLp j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hP1_pos : 0 < P1_nonlsc u := by
      dsimp only [P1_nonlsc]; split_ifs with hu0
      · norm_num
      · have hu0_le : u.ofLp 0 ≤ 1 := by nlinarith [sq_nonneg (u.ofLp 1)]
        linarith [lt_of_le_of_ne hu0_le hu0]
    have hobj_pos : 0 < elSvdObjective 0 (fun _ _ z ↦ z ^ 2) P1_nonlsc (fun _ ↦ 0) d u v := by
      rw [elSvdObjective_def, add_zero]; linarith
    let δ : ℝ := min (1 / 2)
      (elSvdObjective 0 (fun _ _ z ↦ z ^ 2) P1_nonlsc (fun _ ↦ 0) d u v / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hobj_pos)
    have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let x : ℝ := 1 - δ
    have hx_lt : x < 1 := by dsimp [x]; linarith
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hy_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
    let u' : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else √(1 - x ^ 2))
    have hu'_norm : ‖u'‖ = 1 := norm_toLp_two_unit (by rw [Real.sq_sqrt hy_nn]; ring)
    have hmem' : (0, u', v) ∈ F := ⟨le_rfl, hu'_norm, hv, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
    have hle := isMinOn_iff.1 hmin _ hmem'
    dsimp only at hle
    have hsum0 : ∑ i : Fin 2, ∑ j : Fin 2,
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) i j - 0 * u'.ofLp i * v.ofLp j) ^ 2 = 0 := by
      simp only [Matrix.zero_apply, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
    have hu'0 : u'.ofLp 0 = x := rfl
    have hP1u' : P1_nonlsc u' = δ := by
      dsimp only [P1_nonlsc]; rw [hu'0, ite_eq_right hx_lt.ne]; dsimp [x]; ring
    have hobj' : elSvdObjective 0 (fun _ _ z ↦ z ^ 2) P1_nonlsc (fun _ ↦ 0) 0 u' v = δ := by
      rw [elSvdObjective_def, hsum0, zero_add, add_zero, hP1u']
    have hδ_lt_obj : δ < elSvdObjective 0 (fun _ _ z ↦ z ^ 2) P1_nonlsc (fun _ ↦ 0) d u v :=
      (min_le_right (1 / 2) _).trans_lt (half_lt_self hobj_pos)
    rw [hobj'] at hle; linarith

/-- Counterexamples showing that `Equation (4)` (`argmin`) need not attain a minimum without
regularity or sphere lower-boundedness even under coercive nonnegative `ρ_{ij}(z) = z²` and
sphere-upper-bounded `P₁, P₂`:
1. With continuous `P₁ = 0` and unbounded-below `P₂(v) = -1 / (1 - |v₁|)` on `(2 × 2)`, the
   objective has no minimizer on the feasible set;
2. With bounded sphere regularizers `P₁(u) = if u₀ = 1 then 1 else 1 - u₀` (not lower
   semicontinuous at `e₀`) and `P₂ = 0`, the objective takes values in `(0, ∞)` with infimum `0`,
   so no minimizer exists on the feasible set. -/
theorem not_exists_elSvdStep_min_without_lsc_or_lower_bound :
    let F := elSvdFeasible (fun l : Fin 0 ↦ l.elim0) (fun l : Fin 0 ↦ l.elim0)
      (n := 2) (p := 2)
    let P1_unbdd : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let P2_unbdd : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
      if v.ofLp 1 = 1 then 0 else -1 / (1 - |v.ofLp 1|)
    (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → P1_unbdd u ≤ 0) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → P2_unbdd v ≤ 0) ∧
    (¬ ∃ t ∈ F, IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      elSvdObjective 0 (fun _ _ z ↦ z ^ 2) P1_unbdd P2_unbdd t.1 t.2.1 t.2.2) F t) ∧
    let P1_nonlsc : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
      if u.ofLp 0 = 1 then 1 else 1 - u.ofLp 0
    let P2_zero : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → 0 ≤ P1_nonlsc u ∧ P1_nonlsc u ≤ 2) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → 0 ≤ P2_zero v ∧ P2_zero v ≤ 0) ∧
    (¬ ∃ t ∈ F, IsMinOn (fun t : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      elSvdObjective 0 (fun _ _ z ↦ z ^ 2) P1_nonlsc P2_zero t.1 t.2.1 t.2.2) F t) :=
  ⟨fun _ _ ↦ le_rfl, no_elSvdStep_min_unbdd.1, no_elSvdStep_min_unbdd.2,
    no_elSvdStep_min_nonlsc.1, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, no_elSvdStep_min_nonlsc.2⟩

end ElSvdArgminCounterexample

end

end Papers.arxiv_2402_09754
