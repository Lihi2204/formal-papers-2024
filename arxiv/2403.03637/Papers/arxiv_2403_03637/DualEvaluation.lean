module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03637.ScalarVariational

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random Dual Concentration, Expectation Evaluation, and Truncated CGMT Transfer

This module formalizes in Lean under standard Lean axioms the random-dual evaluation,
concentration, and truncated convex Gaussian min-max transfer underlying Theorem 1 and Lemma 2
of Stojnic (`arXiv:2403.03637v1`), establishing the deterministic sandwich
`abs_rlpTruncAuxVal_sub_rlpTruncScalarVal_le`, proportional-regime net concentration, profile
equicontinuity upgrade, sub-gamma expectation convergence (`eq:lemma2ta16a0`, `eq:ta16a0`), and
relative concentration (`eq:lemma2ta17`, `eq:ta17`) at `rlpOptObjectiveOfProfile F`.

## Source correspondence

* Theorem 1 (`eq:ta16`, `eq:ta16a0`, `eq:ta17`) and Lemma 2 (`eq:lemma2ta16a0`, `eq:lemma2ta17`)
  of `randlppltwdth.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2403_03637

/-! ### 1. Deterministic sandwich of `rlpTruncAuxVal` around `rlpTruncScalarVal` -/

section DeterministicSandwich

private lemma inner_posPartVec_self {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ⟪posPartVec v, v⟫_ℝ = ‖posPartVec v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [posPartVec_apply]; rcases le_total (v i) 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h]

private lemma inner_le_norm_mul_norm_posPartVec {m : ℕ}
    {y : EuclideanSpace ℝ (Fin m)} (hy : ∀ i, 0 ≤ y i) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪y, v⟫_ℝ ≤ ‖y‖ * ‖posPartVec v‖ := by
  refine (?_ : ⟪y, v⟫_ℝ ≤ ⟪y, posPartVec v⟫_ℝ).trans (real_inner_le_norm y (posPartVec v))
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [posPartVec_apply]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hy i)

private lemma gordonAuxKernel_rlpPsi_eq {m n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (g : Fin m → ℝ) (h : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ProbabilityTheory.gordonAuxKernel (rlpPsi c a) g h x y =
      (Real.sqrt (n : ℝ))⁻¹ * ⟪c + (Real.sqrt (n : ℝ) * ‖y‖) • WithLp.toLp 2 h, x⟫_ℝ +
        ⟪y, WithLp.toLp 2 (fun i ↦ ‖x‖ * g i - a i)⟫_ℝ := by
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [ProbabilityTheory.gordonAuxKernel_def, rlpPsi_def, rlpScaledLinearObj_def]
  have h1 : ‖y‖ * ⟪x, WithLp.toLp 2 h⟫_ℝ + (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ =
      (Real.sqrt (n : ℝ))⁻¹ * ⟪c + (Real.sqrt (n : ℝ) * ‖y‖) • WithLp.toLp 2 h, x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (WithLp.toLp 2 h) x]
    field_simp [hsqrt_ne]; ring
  have h2 : ‖x‖ * ⟪y, WithLp.toLp 2 g⟫_ℝ - ∑ i : Fin m, y i * a i =
      ⟪y, WithLp.toLp 2 (fun i ↦ ‖x‖ * g i - a i)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma bddAbove_gordonAuxKernel_rlpPsi {m n : ℕ} (hn : 0 < n) {r_y : ℝ}
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (g : Fin m → ℝ) (h : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range fun y : nonnegClosedBall m r_y ↦
      ProbabilityTheory.gordonAuxKernel (rlpPsi c a) g h x y.1) := by
  let v := WithLp.toLp 2 (fun i ↦ ‖x‖ * g i - a i)
  refine ⟨(Real.sqrt (n : ℝ))⁻¹ * (‖c‖ + Real.sqrt (n : ℝ) * r_y * ‖WithLp.toLp 2 h‖) * ‖x‖ +
      r_y * ‖posPartVec v‖, Set.forall_mem_range.mpr fun y ↦ ?_⟩
  rw [gordonAuxKernel_rlpPsi_eq hn]
  have hnorm_u : ‖c + (Real.sqrt (n : ℝ) * ‖y.1‖) • WithLp.toLp 2 h‖ ≤
      ‖c‖ + Real.sqrt (n : ℝ) * r_y * ‖WithLp.toLp 2 h‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left y.2.2 (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hcs := (real_inner_le_norm _ x).trans (mul_le_mul_of_nonneg_right hnorm_u (norm_nonneg x))
  exact add_le_add
    ((mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring))
    ((inner_le_norm_mul_norm_posPartVec y.2.1 v).trans
      (mul_le_mul_of_nonneg_right y.2.2 (norm_nonneg _)))

private lemma bddAbove_rlpScalarSaddle_Icc (F : ℝ → ℝ) (x R_y : ℝ) :
    BddAbove (rlpScalarSaddle F x '' Icc 0 R_y) :=
  isCompact_Icc.bddAbove_image
    ((funext (rlpScalarSaddle_def F x)) ▸ (by fun_prop : Continuous _).continuousOn)

private lemma bddBelow_sSup_rlpScalarSaddle_Icc (F : ℝ → ℝ) {R_x R_y : ℝ} (hRy : 0 ≤ R_y) :
    BddBelow ((fun x ↦ sSup (rlpScalarSaddle F x '' Icc 0 R_y)) '' Icc 0 R_x) :=
  ⟨-R_x, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ by
    have h0 : -x ≤ sSup (rlpScalarSaddle F x '' Icc 0 R_y) := by
      simpa using le_csSup (bddAbove_rlpScalarSaddle_Icc F x R_y) ⟨0, ⟨le_rfl, hRy⟩, rfl⟩
    linarith [hx.2]⟩

/-- Deterministic perturbation sandwich between `rlpTruncAuxVal` and
`rlpTruncScalarVal (rlpEmpiricalProfile n a)`. -/
theorem abs_rlpTruncAuxVal_sub_rlpTruncScalarVal_le {m n : ℕ} (hn : 0 < n)
    {R_x R_y : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (g : Fin m → ℝ) (h : Fin n → ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_lt : δ < 1 / 2)
    (h_norm : ∀ l ∈ Icc 0 R_y,
      |(Real.sqrt (n : ℝ))⁻¹ * ‖c + l • WithLp.toLp 2 h‖ - Real.sqrt (1 + l ^ 2)| ≤ δ)
    (hg_norm : ∀ r ∈ Icc 0 R_x,
      |(Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (fun i ↦ r * g i - a i))‖ -
        rlpEmpiricalProfile n a r| ≤ δ) :
    |rlpTruncAuxVal R_x R_y c a g h -
        rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y| ≤ (R_x + R_y) * δ := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let S_x : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_x
  let r_y := (Real.sqrt (n : ℝ))⁻¹ * R_y
  have hry : 0 ≤ r_y := mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) hRy.le
  let S_y : Set (EuclideanSpace ℝ (Fin m)) := nonnegClosedBall m r_y
  have : Nonempty S_x := (Metric.nonempty_closedBall.mpr hRx.le).to_subtype
  have : Nonempty S_y := (nonempty_nonnegClosedBall_iff.mpr hry).to_subtype
  let hE := WithLp.toLp 2 h
  have hlow_pt : ∀ x : S_x,
      rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y - (R_x + R_y) * δ ≤
        ⨆ y : S_y, ProbabilityTheory.gordonAuxKernel (rlpPsi c a) g h x.1 y.1 := fun x ↦ by
    let r := ‖x.1‖
    have hr : r ∈ Icc 0 R_x := ⟨norm_nonneg x.1, mem_closedBall_zero_iff.mp x.2⟩
    have hbdd_y := bddAbove_gordonAuxKernel_rlpPsi (r_y := r_y) hn c a g h x.1
    have hval_le : rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y ≤
        sSup (rlpScalarSaddle (rlpEmpiricalProfile n a) r '' Icc 0 R_y) := by
      rw [rlpTruncScalarVal_def]
      exact csInf_le (bddBelow_sSup_rlpScalarSaddle_Icc _ hRy.le) ⟨r, hr, rfl⟩
    suffices hsSup : sSup (rlpScalarSaddle (rlpEmpiricalProfile n a) r '' Icc 0 R_y) -
        (R_x + R_y) * δ ≤ ⨆ y : S_y,
          ProbabilityTheory.gordonAuxKernel (rlpPsi c a) g h x.1 y.1 by linarith
    rw [sub_le_iff_le_add]
    refine csSup_le ((nonempty_Icc.mpr hRy.le).image _) fun _ ⟨l, hl, hle⟩ ↦ ?_
    rw [← hle, ← sub_le_iff_le_add]
    let v := WithLp.toLp 2 (fun i ↦ r * g i - a i)
    let p := posPartVec v
    have hrd : r * δ ≤ R_x * δ := mul_le_mul_of_nonneg_right hr.2 hδ0
    have hld : l * δ ≤ R_y * δ := mul_le_mul_of_nonneg_right hl.2 hδ0
    by_cases hp : p = 0
    · have hF_le : rlpEmpiricalProfile n a r ≤ δ := by
        simpa [p, v, hp] using (abs_sub_le_iff.mp (hg_norm r hr)).2
      refine le_trans ?_ (le_ciSup hbdd_y ⟨0, fun _ ↦ le_rfl, by simpa using hry⟩)
      rw [gordonAuxKernel_rlpPsi_eq hn, rlpScalarSaddle_def]
      simp only [norm_zero, mul_zero, zero_smul, add_zero, inner_zero_left]
      have hc_le : (Real.sqrt (n : ℝ))⁻¹ * ‖c‖ ≤ 1 + δ := by
        linarith [(by simpa using (abs_sub_le_iff.mp (h_norm 0 ⟨le_rfl, hRy.le⟩)).1 :
          (Real.sqrt (n : ℝ))⁻¹ * ‖c‖ - 1 ≤ δ)]
      have hcs := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm c x.1)) (inv_nonneg.mpr hsqrt_pos.le)
      have h1_sqrt : 1 ≤ Real.sqrt (1 + l ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg l])
      have hrx : -r * Real.sqrt (1 + l ^ 2) ≤ -r := by nlinarith [hr.1]
      linarith [(mul_le_mul_of_nonneg_left hF_le hl.1).trans hld,
        mul_le_mul_of_nonneg_left hc_le hr.1]
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      let s := ((Real.sqrt (n : ℝ))⁻¹ * l) / ‖p‖
      have hs_nn : 0 ≤ s := div_nonneg (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) hl.1) hp_pos.le
      let y : EuclideanSpace ℝ (Fin m) := s • p
      have hy_norm : ‖y‖ = (Real.sqrt (n : ℝ))⁻¹ * l := by
        rw [norm_smul, Real.norm_of_nonneg hs_nn]; exact div_mul_cancel₀ _ hp_pos.ne'
      have hy_mem : y ∈ S_y := ⟨fun i ↦ mul_nonneg hs_nn (nonneg_posPartVec v i),
        hy_norm ▸ mul_le_mul_of_nonneg_left hl.2 (inv_nonneg.mpr hsqrt_pos.le)⟩
      refine le_trans ?_ (le_ciSup hbdd_y ⟨y, hy_mem⟩)
      rw [gordonAuxKernel_rlpPsi_eq hn, hy_norm, mul_inv_cancel_left₀ hsqrt_pos.ne' l,
        rlpScalarSaddle_def]
      have hinner_yv : ⟪y, v⟫_ℝ = l * ((Real.sqrt (n : ℝ))⁻¹ * ‖p‖) := by
        change ⟪s • p, v⟫_ℝ = _
        rw [real_inner_smul_left]; dsimp only [s, p]; rw [inner_posPartVec_self]
        field_simp [hp_pos.ne']
      have hg_ge : rlpEmpiricalProfile n a r - δ ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖p‖ := by
        linarith [(abs_sub_le_iff.mp (hg_norm r hr)).2]
      have hu_le : (Real.sqrt (n : ℝ))⁻¹ * ‖c + l • hE‖ ≤ Real.sqrt (1 + l ^ 2) + δ := by
        linarith [(abs_sub_le_iff.mp (h_norm l hl)).1]
      have hcs := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm (c + l • hE) x.1))
        (inv_nonneg.mpr hsqrt_pos.le)
      linarith [mul_le_mul_of_nonneg_left hg_ge hl.1, mul_le_mul_of_nonneg_left hu_le hr.1]
  have hbdd_outer : BddBelow (Set.range fun x : S_x ↦
      ⨆ y : S_y, ProbabilityTheory.gordonAuxKernel (rlpPsi c a) g h x.1 y.1) :=
    ⟨_, Set.forall_mem_range.mpr hlow_pt⟩
  have hlow : rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y - (R_x + R_y) * δ ≤
      rlpTruncAuxVal R_x R_y c a g h := by
    rw [rlpTruncAuxVal_def, ProbabilityTheory.gordonAuxVal_def, ProbabilityTheory.gordonMinMax_def]
    exact le_ciInf hlow_pt
  have hhigh : rlpTruncAuxVal R_x R_y c a g h ≤
      rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y + (R_x + R_y) * δ := by
    rw [← sub_le_iff_le_add, rlpTruncScalarVal_def]
    refine le_csInf ((nonempty_Icc.mpr hRx.le).image _) fun _ ⟨r, hr, hre⟩ ↦ ?_
    rw [← hre, sub_le_iff_le_add]
    let f := rlpEmpiricalProfile n a r
    let ψ : ℝ → ℝ := fun l ↦ -r * ((Real.sqrt (n : ℝ))⁻¹ * ‖c + l • hE‖) + l * f
    obtain ⟨l_star, hl_star, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hRy.le)
      (by dsimp only [ψ]; fun_prop : Continuous ψ).continuousOn
    let u_star := c + l_star • hE
    have hu_star_pos : 0 < ‖u_star‖ := by
      have h1 : 1 ≤ Real.sqrt (1 + l_star ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg l_star])
      have hpos : 0 < (Real.sqrt (n : ℝ))⁻¹ * ‖u_star‖ := by
        linarith [(abs_sub_le_iff.mp (h_norm l_star hl_star)).2]
      exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos
    let x_star : EuclideanSpace ℝ (Fin n) := -((r / ‖u_star‖) • u_star)
    have hx_star_norm : ‖x_star‖ = r := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hr.1 hu_star_pos.le),
        div_mul_cancel₀ r hu_star_pos.ne']
    have hx_star_mem : x_star ∈ S_x := by
      simp [S_x, Metric.mem_closedBall, dist_zero_right, hx_star_norm, hr.2]
    have hstep1 : rlpTruncAuxVal R_x R_y c a g h ≤
        ⨆ y : S_y, ProbabilityTheory.gordonAuxKernel (rlpPsi c a) g h x_star y.1 := by
      rw [rlpTruncAuxVal_def, ProbabilityTheory.gordonAuxVal_def,
        ProbabilityTheory.gordonMinMax_def]
      exact ciInf_le hbdd_outer ⟨x_star, hx_star_mem⟩
    have hinner_u : ⟪u_star, x_star⟫_ℝ = -r * ‖u_star‖ := by
      dsimp only [x_star]
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hu_star_pos.ne']
    let ell : ℝ → ℝ := fun l ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪c + l • hE, x_star⟫_ℝ + l * f
    have hell_star : ell l_star = ψ l_star := by dsimp only [ell, ψ, u_star]; rw [hinner_u]; ring
    have hell_le : ∀ l ∈ Icc 0 R_y, ell l ≤ ψ l_star := by
      intro l hl
      let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
      have ht_tendsto : Tendsto t atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let φ : ℝ → ℝ := fun s ↦ r * (Real.sqrt (n : ℝ))⁻¹ *
          (2 * (l - l_star) * ⟪u_star, hE⟫_ℝ + s * (l - l_star) ^ 2 * ‖hE‖ ^ 2) -
        (l - l_star) * f * (‖u_star + (s * (l - l_star)) • hE‖ + ‖u_star‖)
      have hφ_nn : ∀ k : ℕ, 0 ≤ φ (t k) := fun k ↦ by
        have htk_pos : 0 < t k := by dsimp only [t]; positivity
        have htk_lt1 : t k < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (k : ℝ) + 2)
        let lt := l_star + t k * (l - l_star)
        have hψ_le : ψ lt ≤ ψ l_star := hmax
          ⟨by dsimp only [lt]; nlinarith [hl.1, hl.2, hl_star.1, hl_star.2],
           by dsimp only [lt]; nlinarith [hl.1, hl.2, hl_star.1, hl_star.2]⟩
        let ut := u_star + (t k * (l - l_star)) • hE
        have hut_eq : c + lt • hE = ut := by dsimp only [ut, u_star, lt]; rw [add_assoc, ← add_smul]
        have hdiff_le : t k * (l - l_star) * f ≤
            r * (Real.sqrt (n : ℝ))⁻¹ * (‖ut‖ - ‖u_star‖) := by
          dsimp only [ψ] at hψ_le; rw [hut_eq] at hψ_le; linarith
        have hmul := mul_le_mul_of_nonneg_right hdiff_le (by positivity : 0 ≤ ‖ut‖ + ‖u_star‖)
        have hsq : (‖ut‖ - ‖u_star‖) * (‖ut‖ + ‖u_star‖) =
            2 * t k * (l - l_star) * ⟪u_star, hE⟫_ℝ + (t k * (l - l_star)) ^ 2 * ‖hE‖ ^ 2 := by
          rw [show (‖ut‖ - ‖u_star‖) * (‖ut‖ + ‖u_star‖) = ‖ut‖ ^ 2 - ‖u_star‖ ^ 2 by ring]
          dsimp only [ut]
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        have hrhs : (r * (Real.sqrt (n : ℝ))⁻¹ * (‖ut‖ - ‖u_star‖)) * (‖ut‖ + ‖u_star‖) =
            t k * (r * (Real.sqrt (n : ℝ))⁻¹ *
              (2 * (l - l_star) * ⟪u_star, hE⟫_ℝ + t k * (l - l_star) ^ 2 * ‖hE‖ ^ 2)) := by
          rw [mul_assoc, hsq]; ring
        exact sub_nonneg.mpr (le_of_mul_le_mul_left (by linarith) htk_pos)
      have hφ0 : 0 ≤ φ 0 :=
        ge_of_tendsto' (((by dsimp only [φ]; fun_prop : Continuous φ).tendsto 0).comp ht_tendsto)
          hφ_nn
      dsimp only [φ] at hφ0; simp only [zero_mul, zero_smul, add_zero] at hφ0
      have hdiv : (l - l_star) * f ≤
          (l - l_star) * (r * (Real.sqrt (n : ℝ))⁻¹ * ⟪u_star, hE⟫_ℝ / ‖u_star‖) := by
        refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * ‖u_star‖)
        have hrhs : (l - l_star) * (r * (Real.sqrt (n : ℝ))⁻¹ * ⟪u_star, hE⟫_ℝ / ‖u_star‖) *
            (2 * ‖u_star‖) = r * (Real.sqrt (n : ℝ))⁻¹ * (2 * (l - l_star) * ⟪u_star, hE⟫_ℝ) := by
          field_simp [hu_star_pos.ne']
        linarith
      have hx_inner : (Real.sqrt (n : ℝ))⁻¹ * ⟪hE, x_star⟫_ℝ =
          -(r * (Real.sqrt (n : ℝ))⁻¹ * ⟪u_star, hE⟫_ℝ / ‖u_star‖) := by
        dsimp only [x_star]; rw [inner_neg_right, real_inner_smul_right, real_inner_comm hE u_star]
        ring
      have hell_diff : ell l - ell l_star =
          (l - l_star) * ((Real.sqrt (n : ℝ))⁻¹ * ⟪hE, x_star⟫_ℝ + f) := by
        dsimp only [ell]
        rw [show c + l • hE = (c + l_star • hE) + (l - l_star) • hE by
          rw [add_assoc, ← add_smul, add_sub_cancel], inner_add_left, real_inner_smul_left]; ring
      rw [← hell_star, ← sub_nonpos, hell_diff, hx_inner]; linarith
    have hsup_le : (⨆ y : S_y, ProbabilityTheory.gordonAuxKernel (rlpPsi c a) g h x_star y.1) ≤
        ψ l_star + R_y * δ := by
      refine ciSup_le fun y ↦ ?_
      let l := Real.sqrt (n : ℝ) * ‖y.1‖
      have hl_mem : l ∈ Icc 0 R_y := ⟨by positivity,
        (mul_le_mul_of_nonneg_left y.2.2 hsqrt_pos.le).trans_eq
          (mul_inv_cancel_left₀ hsqrt_pos.ne' R_y)⟩
      rw [gordonAuxKernel_rlpPsi_eq hn, hx_star_norm]
      let v := WithLp.toLp 2 (fun i ↦ r * g i - a i)
      have h1 := inner_le_norm_mul_norm_posPartVec y.2.1 v
      have h2 : ‖y.1‖ * ‖posPartVec v‖ = l * ((Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec v‖) := by
        dsimp only [l]; field_simp [hsqrt_pos.ne']
      have hg_le : (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec v‖ ≤ f + δ := by
        linarith [(abs_sub_le_iff.mp (hg_norm r hr)).1]
      have hell_y := hell_le l hl_mem
      dsimp only [ell, l] at hell_y ⊢
      linarith [mul_le_mul_of_nonneg_left hg_le hl_mem.1,
        mul_le_mul_of_nonneg_right hl_mem.2 hδ0]
    have hh_ge : Real.sqrt (1 + l_star ^ 2) - δ ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖u_star‖ := by
      linarith [(abs_sub_le_iff.mp (h_norm l_star hl_star)).2]
    have hsSup := le_csSup (bddAbove_rlpScalarSaddle_Icc (rlpEmpiricalProfile n a) r R_y)
      ⟨l_star, hl_star, rfl⟩
    dsimp only [ψ, u_star, f] at hsup_le; rw [rlpScalarSaddle_def] at hsSup
    linarith [mul_le_mul_of_nonneg_left hh_ge hr.1, mul_le_mul_of_nonneg_right hr.2 hδ0]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end DeterministicSandwich

/-! ### 2. Uniform net concentration of `rlpTruncAuxVal` -/

section UniformNetConcentration

private abbrev rlpAuxLaw (m n : ℕ) : Measure ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)

private lemma measureReal_fst_ge_eq {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Continuous f) (t : ℝ) :
    (rlpAuxLaw m n).real {p | t ≤ f (WithLp.toLp 2 p.1)} =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).real {g | t ≤ f g} :=
  ((⟨by fun_prop, ProbabilityTheory.map_pi_eq_stdGaussian⟩ :
    MeasurePreserving (WithLp.toLp 2) _ _).comp measurePreserving_fst).measureReal_preimage
    (isClosed_le continuous_const hf).measurableSet.nullMeasurableSet

private lemma measureReal_snd_ge_eq {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous f) (t : ℝ) :
    (rlpAuxLaw m n).real {p | t ≤ f (WithLp.toLp 2 p.2)} =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real {h | t ≤ f h} :=
  ((⟨by fun_prop, ProbabilityTheory.map_pi_eq_stdGaussian⟩ :
    MeasurePreserving (WithLp.toLp 2) _ _).comp measurePreserving_snd).measureReal_preimage
    (isClosed_le continuous_const hf).measurableSet.nullMeasurableSet

private lemma tendsto_const_mul_exp_neg_mul_sqrt (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ C * Real.exp (-κ * Real.sqrt (n : ℝ))) atTop (nhds 0) := by
  have hneg : Tendsto (fun n : ℕ ↦ -κ * Real.sqrt (n : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C

private lemma tendsto_const_mul_exp_poincare_sqrt {C r t : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ C * Real.exp (-(t - r / Real.sqrt (n : ℝ)) ^ 2 /
      ((r / Real.sqrt (n : ℝ)) ^ 2 + (r / Real.sqrt (n : ℝ)) * t))) atTop (nhds 0) := by
  have hs0 : Tendsto (fun n : ℕ ↦ r / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity)
    (((hs0.eventually (gt_mem_nhds (half_pos ht))).and (eventually_gt_atTop 0)).mono
      fun n ⟨hsn, hn⟩ ↦ ?_)
    (tendsto_const_mul_exp_neg_mul_sqrt C (by positivity : 0 < t / (6 * r)))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set s := r / Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := div_pos hr hsqrt_pos
  have hdiv : ((t / 2) ^ 2) / ((3 / 2) * t * s) ≤ (t - s) ^ 2 / (s ^ 2 + s * t) :=
    div_le_div₀ (by positivity) (by nlinarith [hsn.le]) (by positivity) (by nlinarith [hsn.le])
  have heq : ((t / 2) ^ 2) / ((3 / 2) * t * s) = (t / (6 * r)) * Real.sqrt (n : ℝ) := by
    dsimp only [s]; field_simp [ht.ne', hr.ne', hsqrt_pos.ne']; ring
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith [heq ▸ hdiv])) hC

private lemma tendsto_two_mul_exp_norm_g_bound :
    Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(Real.sqrt (n : ℝ) - 1) ^ 2 /
      (1 + Real.sqrt (n : ℝ)))) atTop (nhds 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 4).mono fun n hn ↦ ?_)
    (tendsto_const_mul_exp_neg_mul_sqrt 2 (by positivity : (0 : ℝ) < 1 / 8))
  have hsqrt_ge2 : 2 ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 4 ≤ n by omega))
  have hdiv : ((Real.sqrt (n : ℝ) / 2) ^ 2) / (2 * Real.sqrt (n : ℝ)) ≤
      (Real.sqrt (n : ℝ) - 1) ^ 2 / (1 + Real.sqrt (n : ℝ)) :=
    div_le_div₀ (by positivity) (by nlinarith) (by linarith) (by linarith)
  have heq : ((Real.sqrt (n : ℝ) / 2) ^ 2) / (2 * Real.sqrt (n : ℝ)) =
      (1 / 8) * Real.sqrt (n : ℝ) := by
    have hne : Real.sqrt (n : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by rw [neg_div]; linarith [heq ▸ hdiv])) zero_le_two

private lemma abs_sub_le_three (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  linarith [abs_sub_le a b d, abs_sub_le b c d]

private lemma measureReal_div_sqrt_norm_g_ge_le {m n : ℕ} (hn : 0 < n) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).real
        {g | Real.sqrt ((m : ℝ) / n) + 1 ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖g‖} ≤
      2 * Real.exp (-(Real.sqrt (n : ℝ) - 1) ^ 2 / (1 + Real.sqrt (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : {g : EuclideanSpace ℝ (Fin 0) |
        Real.sqrt (((0 : ℕ) : ℝ) / n) + 1 ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖g‖} = ∅ := by
      ext g; simp [Subsingleton.elim g 0]
    rw [hemp, measureReal_empty]; positivity
  · have hsqrt_n : 1 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let t := Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)
    have ht_ge : (Real.sqrt (m : ℝ))⁻¹ ≤ t :=
      one_div (Real.sqrt (m : ℝ)) ▸ div_le_div_of_nonneg_right hsqrt_n hsqrt_m_pos.le
    refine (measureReal_mono fun g hg ↦ ?_).trans
      ((measureReal_abs_div_sqrt_norm_sub_one_ge_le hm ht_ge).trans_eq
        (by congr 2; dsimp only [t]; field_simp [hsqrt_m_pos.ne']))
    simp only [mem_ofPred_eq] at hg ⊢
    rw [Real.sqrt_div (Nat.cast_nonneg m)] at hg
    have hmul := mul_le_mul_of_nonneg_left hg (div_nonneg hsqrt_n_pos.le hsqrt_m_pos.le)
    have hlhs : (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) *
        (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) + 1) = 1 + t := by
      dsimp only [t]; field_simp [hsqrt_m_pos.ne', hsqrt_n_pos.ne']
    have hrhs : (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) * ((Real.sqrt (n : ℝ))⁻¹ * ‖g‖) =
        (Real.sqrt (m : ℝ))⁻¹ * ‖g‖ := by field_simp [hsqrt_m_pos.ne', hsqrt_n_pos.ne']
    exact (show t ≤ (Real.sqrt (m : ℝ))⁻¹ * ‖g‖ - 1 by linarith).trans (le_abs_self _)

private lemma tendsto_sum_nhds_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_sqrt_one_add_sq_sub_le (l₁ l₂ : ℝ) :
    |Real.sqrt (1 + l₁ ^ 2) - Real.sqrt (1 + l₂ ^ 2)| ≤ |l₁ - l₂| := by
  set s₁ := Real.sqrt (1 + l₁ ^ 2); set s₂ := Real.sqrt (1 + l₂ ^ 2)
  have hs₁ : |l₁| ≤ s₁ := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hs₂ : |l₂| ≤ s₂ := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hpos : 0 < s₁ + s₂ := by
    linarith [Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg l₁] : 1 ^ 2 ≤ 1 + l₁ ^ 2),
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg l₂] : 1 ^ 2 ≤ 1 + l₂ ^ 2)]
  have hprod : (s₁ - s₂) * (s₁ + s₂) = (l₁ - l₂) * (l₁ + l₂) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + l₁ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + l₂ ^ 2)]
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← abs_of_pos hpos, ← abs_mul, hprod, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le l₁ l₂]) (abs_nonneg _)

private def gridPt (R : ℝ) (N : ℕ) (k : Fin N) : ℝ := ((k.1 : ℝ) + 1) / (N : ℝ) * R

private lemma gridPt_pos {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (k : Fin N) :
    0 < gridPt R N k := by
  dsimp only [gridPt]; have : 0 < (N : ℝ) := Nat.cast_pos.mpr hN; positivity

private lemma gridPt_mem_Icc {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (k : Fin N) :
    gridPt R N k ∈ Icc 0 R :=
  ⟨(gridPt_pos hR hN k).le, mul_le_of_le_one_left hR.le
    ((div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast Nat.succ_le_of_lt k.2))⟩

private lemma exists_gridPt_sub_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Icc 0 R) :
    ∃ k : Fin N, |x - gridPt R N k| ≤ R / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let s := x * (N : ℝ) / R
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hx.1 hN_pos.le) hR.le
  have hsN : s ≤ (N : ℝ) := by dsimp only [s]; rw [div_le_iff₀ hR]; nlinarith [hx.2]
  let j := min (N - 1) ⌊s⌋₊
  have hj_lt : j < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)
  refine ⟨⟨j, hj_lt⟩, ?_⟩
  have hj_dist : |s - ((j : ℝ) + 1)| ≤ 1 := by
    by_cases hfl : ⌊s⌋₊ ≤ N - 1
    · rw [show j = ⌊s⌋₊ from min_eq_right hfl]
      exact abs_le.mpr ⟨by linarith [Nat.floor_le hs0], by linarith [Nat.lt_floor_add_one s]⟩
    · have h1 : (N : ℝ) ≤ s :=
        (show (N : ℝ) ≤ (⌊s⌋₊ : ℝ) by exact_mod_cast (show N ≤ ⌊s⌋₊ by omega)).trans
          (Nat.floor_le hs0)
      have hj1 : (j : ℝ) + 1 = (N : ℝ) := by
        rw [show j = N - 1 from min_eq_left (by omega), Nat.cast_sub hN, Nat.cast_one,
          sub_add_cancel]
      simp [le_antisymm hsN h1, hj1]
  have hdiff : x - gridPt R N ⟨j, hj_lt⟩ = (R / (N : ℝ)) * (s - ((j : ℝ) + 1)) := by
    dsimp only [gridPt, s]; field_simp [hR.ne', hN_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos (div_pos hR hN_pos)]
  exact mul_le_of_le_one_right (div_pos hR hN_pos).le hj_dist

/-- Right-hand-side-uniform net concentration bound for `rlpTruncAuxVal` around
`rlpTruncScalarVal (rlpEmpiricalProfile n a)` in the proportional regime `m(n) / n → α`. -/
theorem exists_tendsto_zero_measureReal_abs_rlpTruncAuxVal_sub_emp_gt
    {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {R_x R_y ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) (hε : 0 < ε) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧ ∀ n (a : Fin (m n) → ℝ),
      ((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | ε < |rlpTruncAuxVal R_x R_y (c n) a p.1 p.2 -
          rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y|} ≤ b n := by
  let δ := min (1 / 4 : ℝ) (ε / (2 * (R_x + R_y)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hRδ_lt : (R_x + R_y) * δ < ε :=
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [(by positivity : R_x + R_y ≠ 0)])).trans_lt (half_lt_self hε)
  let M := Real.sqrt (α + 1) + 1
  have hM_pos : 0 < M := by positivity
  let N := Nat.ceil (max (6 * R_y / δ) (4 * M * R_x / δ)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hmesh_y : 3 * (R_y / (N : ℝ)) ≤ δ / 2 := by
    have hge : 6 * R_y / δ ≤ (N : ℝ) :=
      (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    linarith [(div_le_iff₀ hδ_pos).mp hge]
  have hmesh_x : (2 * M) * (R_x / (N : ℝ)) ≤ δ / 2 := by
    have hge : 4 * M * R_x / δ ≤ (N : ℝ) :=
      (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    linarith [(div_le_iff₀ hδ_pos).mp hge]
  let bh : ℕ → ℝ := fun n ↦ 2 * Real.exp (-(1 - 1 / Real.sqrt (n : ℝ)) ^ 2 /
    ((1 / Real.sqrt (n : ℝ)) ^ 2 + (1 / Real.sqrt (n : ℝ)) * 1))
  let bg : ℕ → ℝ := fun n ↦ 2 * Real.exp (-(Real.sqrt (n : ℝ) - 1) ^ 2 / (1 + Real.sqrt (n : ℝ)))
  let by_k : Fin N → ℕ → ℝ := fun k n ↦
    2 * Real.exp (-(δ / 2 - gridPt R_y N k / Real.sqrt (n : ℝ)) ^ 2 /
      ((gridPt R_y N k / Real.sqrt (n : ℝ)) ^ 2 +
        (gridPt R_y N k / Real.sqrt (n : ℝ)) * (δ / 2)))
  let bx_k : Fin N → ℕ → ℝ := fun k n ↦
    2 * Real.exp (-(δ / 2 - gridPt R_x N k / Real.sqrt (n : ℝ)) ^ 2 /
      ((gridPt R_x N k / Real.sqrt (n : ℝ)) ^ 2 +
        (gridPt R_x N k / Real.sqrt (n : ℝ)) * (δ / 2)))
  let rawB : ℕ → ℝ := fun n ↦ (bh n + bg n) + ((∑ k : Fin N, by_k k n) + ∑ k : Fin N, bx_k k n)
  have hrawB_tendsto : Tendsto rawB atTop (nhds 0) := by
    have hbh := tendsto_const_mul_exp_poincare_sqrt zero_le_two zero_lt_one zero_lt_one
    have hby := tendsto_sum_nhds_zero Finset.univ fun k _ ↦
      tendsto_const_mul_exp_poincare_sqrt zero_le_two (gridPt_pos hRy hN_pos k) (half_pos hδ_pos)
    have hbx := tendsto_sum_nhds_zero Finset.univ fun k _ ↦
      tendsto_const_mul_exp_poincare_sqrt zero_le_two (gridPt_pos hRx hN_pos k) (half_pos hδ_pos)
    simpa only [rawB, add_zero] using (hbh.add tendsto_two_mul_exp_norm_g_bound).add (hby.add hbx)
  have hsqrt_div_zero (r : ℝ) : Tendsto (fun n : ℕ ↦ r / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let good : ℕ → Prop := fun n ↦
    0 < n ∧ (m n : ℝ) / (n : ℝ) < α + 1 ∧ 1 / Real.sqrt (n : ℝ) < 1 ∧
      R_y / Real.sqrt (n : ℝ) < δ / 2 ∧ R_x / Real.sqrt (n : ℝ) < δ / 2
  have hev_good : ∀ᶠ n : ℕ in atTop, good n :=
    (eventually_gt_atTop 0).and <| (hm.eventually (gt_mem_nhds (by linarith : α < α + 1))).and <|
      ((hsqrt_div_zero 1).eventually (gt_mem_nhds zero_lt_one)).and <|
        ((hsqrt_div_zero R_y).eventually (gt_mem_nhds (half_pos hδ_pos))).and <|
          ((hsqrt_div_zero R_x).eventually (gt_mem_nhds (half_pos hδ_pos)))
  classical
  let b : ℕ → ℝ := fun n ↦ if good n then rawB n else 1
  refine ⟨b, hrawB_tendsto.congr' (hev_good.mono fun n hn ↦ by simp only [b, hn, ↓reduceIte]),
    fun n a ↦ ?_⟩
  by_cases hn_good : good n
  · simp only [b, hn_good, ↓reduceIte]
    obtain ⟨hn_pos, hmn_lt, h1_lt, hry_lt, hrx_lt⟩ := hn_good
    let μ := rlpAuxLaw (m n) n
    let Eh : Set ((Fin (m n) → ℝ) × (Fin n → ℝ)) :=
      {p | 1 ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 p.2‖ - 1|}
    let Eg : Set ((Fin (m n) → ℝ) × (Fin n → ℝ)) :=
      {p | Real.sqrt ((m n : ℝ) / n) + 1 ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 p.1‖}
    let Ey : Fin N → Set ((Fin (m n) → ℝ) × (Fin n → ℝ)) := fun k ↦
      {p | δ / 2 ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖c n + gridPt R_y N k • WithLp.toLp 2 p.2‖ -
        Real.sqrt (1 + gridPt R_y N k ^ 2)|}
    let Ex : Fin N → Set ((Fin (m n) → ℝ) × (Fin n → ℝ)) := fun k ↦
      {p | δ / 2 ≤ |(Real.sqrt (n : ℝ))⁻¹ *
          ‖posPartVec (WithLp.toLp 2 (fun i ↦ gridPt R_x N k * p.1 i - a i))‖ -
        rlpEmpiricalProfile n a (gridPt R_x N k)|}
    have hsub : {p : (Fin (m n) → ℝ) × (Fin n → ℝ) |
          ε < |rlpTruncAuxVal R_x R_y (c n) a p.1 p.2 -
            rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y|} ⊆
        (Eh ∪ Eg) ∪ ((⋃ k ∈ (Finset.univ : Finset (Fin N)), Ey k) ∪
          (⋃ k ∈ (Finset.univ : Finset (Fin N)), Ex k)) := by
      intro p hp
      by_contra hp_good
      simp only [mem_union, mem_iUnion, Finset.mem_univ, exists_true_left, not_or,
        not_exists, Eh, Eg, Ey, Ex, mem_ofPred_eq, not_le] at hp_good
      obtain ⟨⟨hh_norm, hg_norm0⟩, hy_grid, hx_grid⟩ := hp_good
      have hhE_le : (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 p.2‖ ≤ 2 := by
        linarith [(abs_lt.mp hh_norm).2]
      have hgE_le : (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 p.1‖ ≤ M := by
        dsimp only [M]; linarith [Real.sqrt_le_sqrt hmn_lt.le]
      have h_all_l : ∀ l ∈ Icc 0 R_y,
          |(Real.sqrt (n : ℝ))⁻¹ * ‖c n + l • WithLp.toLp 2 p.2‖ -
            Real.sqrt (1 + l ^ 2)| ≤ δ := by
        intro l hl; obtain ⟨k, hk_dist⟩ := exists_gridPt_sub_le hRy hN_pos hl
        set lk := gridPt R_y N k
        have hlip1 : |(Real.sqrt (n : ℝ))⁻¹ * ‖c n + l • WithLp.toLp 2 p.2‖ -
            (Real.sqrt (n : ℝ))⁻¹ * ‖c n + lk • WithLp.toLp 2 p.2‖| ≤ 2 * |l - lk| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have htri : |‖c n + l • WithLp.toLp 2 p.2‖ - ‖c n + lk • WithLp.toLp 2 p.2‖| ≤
              |l - lk| * ‖WithLp.toLp 2 p.2‖ :=
            (abs_norm_sub_norm_le _ _).trans_eq (by
              rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs])
          exact ((mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
            (by ring)).trans (mul_le_mul_of_nonneg_right hhE_le (abs_nonneg _))
        have hlip2 : |Real.sqrt (1 + lk ^ 2) - Real.sqrt (1 + l ^ 2)| ≤ |l - lk| :=
          abs_sub_comm (Real.sqrt (1 + lk ^ 2)) _ ▸ abs_sqrt_one_add_sq_sub_le l lk
        linarith [(hy_grid k).le, abs_sub_le_three
          ((Real.sqrt (n : ℝ))⁻¹ * ‖c n + l • WithLp.toLp 2 p.2‖)
          ((Real.sqrt (n : ℝ))⁻¹ * ‖c n + lk • WithLp.toLp 2 p.2‖)
          (Real.sqrt (1 + lk ^ 2)) (Real.sqrt (1 + l ^ 2))]
      have h_all_r : ∀ r ∈ Icc 0 R_x,
          |(Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (fun i ↦ r * p.1 i - a i))‖ -
            rlpEmpiricalProfile n a r| ≤ δ := by
        intro r hr; obtain ⟨k, hk_dist⟩ := exists_gridPt_sub_le hRx hN_pos hr
        set rk := gridPt R_x N k
        have hlip1 : |(Real.sqrt (n : ℝ))⁻¹ *
              ‖posPartVec (WithLp.toLp 2 (fun i ↦ r * p.1 i - a i))‖ -
            (Real.sqrt (n : ℝ))⁻¹ *
              ‖posPartVec (WithLp.toLp 2 (fun i ↦ rk * p.1 i - a i))‖| ≤ M * |r - rk| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have hpos_diff : |‖posPartVec (WithLp.toLp 2 (fun i ↦ r * p.1 i - a i))‖ -
                ‖posPartVec (WithLp.toLp 2 (fun i ↦ rk * p.1 i - a i))‖| ≤
              |r - rk| * ‖WithLp.toLp 2 p.1‖ := by
            refine (abs_norm_sub_norm_le _ _).trans ((norm_posPartVec_sub_le _ _).trans ?_)
            have hv : WithLp.toLp 2 (fun i ↦ r * p.1 i - a i) -
                WithLp.toLp 2 (fun i ↦ rk * p.1 i - a i) = (r - rk) • WithLp.toLp 2 p.1 := by
              ext i; simp [sub_mul]
            rw [hv, norm_smul, Real.norm_eq_abs]
          exact ((mul_le_mul_of_nonneg_left hpos_diff
            (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hgE_le (abs_nonneg _))
        have hlip2 : |rlpEmpiricalProfile n a rk - rlpEmpiricalProfile n a r| ≤ M * |r - rk| :=
          abs_sub_comm (rlpEmpiricalProfile n a rk) _ ▸
            (abs_rlpEmpiricalProfile_sub_le n a r rk).trans (mul_le_mul_of_nonneg_right
              (by dsimp only [M]; linarith [Real.sqrt_le_sqrt hmn_lt.le]) (abs_nonneg _))
        have hm_dist := mul_le_mul_of_nonneg_left hk_dist hM_pos.le
        linarith [(hx_grid k).le, abs_sub_le_three
          ((Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (fun i ↦ r * p.1 i - a i))‖)
          ((Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (fun i ↦ rk * p.1 i - a i))‖)
          (rlpEmpiricalProfile n a rk) (rlpEmpiricalProfile n a r)]
      exact hp.not_ge ((abs_rlpTruncAuxVal_sub_rlpTruncScalarVal_le hn_pos hRx hRy (c n) a p.1 p.2
        hδ_pos.le hδ_lt_half h_all_l h_all_r).trans hRδ_lt.le)
    have hEh_le : μ.real Eh ≤ bh n := by
      rw [measureReal_snd_ge_eq (fun h ↦ |(Real.sqrt (n : ℝ))⁻¹ * ‖h‖ - 1|) (by fun_prop) 1]
      exact (measureReal_abs_div_sqrt_norm_sub_one_ge_le hn_pos
        (by simpa [one_div] using h1_lt.le)).trans_eq (by simp [bh, one_div])
    have hEg_le : μ.real Eg ≤ bg n := by
      rw [measureReal_fst_ge_eq (fun g ↦ (Real.sqrt (n : ℝ))⁻¹ * ‖g‖) (by fun_prop) _]
      exact measureReal_div_sqrt_norm_g_ge_le hn_pos
    have hEy_le : ∀ k : Fin N, μ.real (Ey k) ≤ by_k k n := fun k ↦ by
      set lk := gridPt R_y N k
      have hlk_pos : 0 < lk := gridPt_pos hRy hN_pos k
      rw [measureReal_snd_ge_eq
        (fun h ↦ |(Real.sqrt (n : ℝ))⁻¹ * ‖c n + lk • h‖ - Real.sqrt (1 + lk ^ 2)|)
        (by fun_prop) (δ / 2)]
      have ht : |lk| / Real.sqrt (n : ℝ) ≤ δ / 2 := (abs_of_pos hlk_pos).symm ▸
        (div_le_div_of_nonneg_right (gridPt_mem_Icc hRy hN_pos k).2
          (Real.sqrt_nonneg _)).trans hry_lt.le
      exact (measureReal_abs_div_sqrt_norm_add_smul_sub_ge_le hn_pos (hc n) lk ht).trans_eq
        (by dsimp only [by_k, lk]; rw [abs_of_pos hlk_pos])
    have hEx_le : ∀ k : Fin N, μ.real (Ex k) ≤ bx_k k n := fun k ↦ by
      set rk := gridPt R_x N k
      have hrk_pos : 0 < rk := gridPt_pos hRx hN_pos k
      have hpos_cont : Continuous (posPartVec (m := m n)) := lipschitzWith_one_posPartVec.continuous
      let f : EuclideanSpace ℝ (Fin (m n)) → ℝ := fun g ↦
        |(Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (rk • g - WithLp.toLp 2 a)‖ -
          rlpEmpiricalProfile n a rk|
      have hEx_eq : Ex k = {p | δ / 2 ≤ f (WithLp.toLp 2 p.1)} := by
        ext p; simp only [Ex, f, mem_ofPred_eq]
        rw [show WithLp.toLp 2 (fun i ↦ rk * p.1 i - a i) =
          rk • WithLp.toLp 2 p.1 - WithLp.toLp 2 a by ext i; simp]
      rw [hEx_eq, measureReal_fst_ge_eq f (by dsimp only [f]; fun_prop) (δ / 2)]
      refine (measureReal_mono fun g hg ↦ ?_).trans
        (measureReal_abs_div_sqrt_norm_posPart_sub_ge_le hrk_pos a
          ((div_le_div_of_nonneg_right (gridPt_mem_Icc hRx hN_pos k).2
            (Real.sqrt_nonneg _)).trans hrx_lt.le))
      simp only [f, mem_ofPred_eq] at hg ⊢
      have hv : posPartVec (rk • g - WithLp.toLp 2 a) =
          WithLp.toLp 2 (fun i ↦ max (rk * g i - a i) 0) := by ext i; simp [posPartVec_apply]
      have hprof : rlpEmpiricalProfile n a rk = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin (m n),
          rk ^ 2 * gaussianPosPartSqMean (a i / rk)) := by
        rw [rlpEmpiricalProfile_eq_of_pos n a hrk_pos, ← Finset.mul_sum,
          show (n : ℝ)⁻¹ * (rk ^ 2 * ∑ i : Fin (m n), gaussianPosPartSqMean (a i / rk)) =
            rk ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin (m n), gaussianPosPartSqMean (a i / rk)) by ring,
          Real.sqrt_mul (sq_nonneg rk), Real.sqrt_sq hrk_pos.le]
      rwa [hv, hprof] at hg
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans ?_
    refine (add_le_add (add_le_add hEh_le hEg_le)
      (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))).trans ?_
    exact add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun k _ ↦ hEy_le k)
      (Finset.sum_le_sum fun k _ ↦ hEx_le k))
  · simp only [b, hn_good, ↓reduceIte]; exact measureReal_le_one

/-- Convergence in probability of `rlpTruncAuxVal` to the finite-`n` empirical scalar minimax
value `rlpTruncScalarVal (rlpEmpiricalProfile n (a n)) R_x R_y`. -/
theorem tendsto_measureReal_abs_rlpTruncAuxVal_sub_emp_gt {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    (a : ∀ n, Fin (m n) → ℝ) {R_x R_y ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) (hε : 0 < ε) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
      {p | ε < |rlpTruncAuxVal R_x R_y (c n) (a n) p.1 p.2 -
        rlpTruncScalarVal (rlpEmpiricalProfile n (a n)) R_x R_y|}) atTop (nhds 0) := by
  obtain ⟨b, hb_tendsto, hb_le⟩ :=
    exists_tendsto_zero_measureReal_abs_rlpTruncAuxVal_sub_emp_gt hα hm hc hRx hRy hε
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ hb_le n (a n)) hb_tendsto

end UniformNetConcentration

/-! ### 3. Equicontinuity upgrade and scalar minimax convergence -/

section EquicontinuityUpgrade

/-- Pointwise convergence of `rlpEmpiricalProfile n (a n)` on `(0, ∞)` plus right-continuity of
`F` at `0` upgrades to convergence at `0` as well. -/
theorem tendsto_rlpEmpiricalProfile_zero_of_pos {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) {a : ∀ n, Fin (m n) → ℝ}
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) :
    Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) 0) atTop (nhds (F 0)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousWithinAt_iff.mp hF0 (ε / 3) (by positivity)
  let M := Real.sqrt (α + 1) + 1
  have hM_pos : 0 < M := by positivity
  let η := min (δ₀ / 2) (ε / (3 * M))
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (div_pos hε (by positivity))
  have hFη : |F η - F 0| < ε / 3 := by
    have hd : dist η 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    simpa [Real.dist_eq] using hδ₀ hη_pos.le hd
  have hMη : M * η ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hm.eventually (gt_mem_nhds (by linarith : α < α + 1))).and
      ((hF η hη_pos).eventually (Metric.ball_mem_nhds (F η) (by positivity : 0 < ε / 3))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hmn, hη_n⟩ := hN₀ n hn
  rw [Real.dist_eq] at hη_n ⊢
  have hlip : |rlpEmpiricalProfile n (a n) 0 - rlpEmpiricalProfile n (a n) η| ≤ M * η := by
    refine (abs_rlpEmpiricalProfile_sub_le n (a n) 0 η).trans ?_
    rw [zero_sub, abs_neg, abs_of_pos hη_pos]
    exact mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [Real.sqrt_le_sqrt hmn.le])
      hη_pos.le
  linarith [abs_sub_le_three (rlpEmpiricalProfile n (a n) 0)
    (rlpEmpiricalProfile n (a n) η) (F η) (F 0)]

private lemma tendsto_rlpEmpiricalProfile_of_nonneg {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) {a : ∀ n, Fin (m n) → ℝ}
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact tendsto_rlpEmpiricalProfile_zero_of_pos hα hm hF hF0
  · exact hF x hpos

/-- Any pointwise limit `F` of `rlpEmpiricalProfile n (a n)` on `[0, ∞)` is nonnegative and
`√α`-Lipschitz on `[0, ∞)`. -/
theorem abs_sub_le_of_tendsto_rlpEmpiricalProfile {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) {a : ∀ n, Fin (m n) → ℝ}
    {F : ℝ → ℝ} (hF : ∀ x ≥ 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x))) :
    (∀ x ≥ 0, 0 ≤ F x) ∧ ∀ x ≥ 0, ∀ y ≥ 0, |F x - F y| ≤ Real.sqrt α * |x - y| :=
  ⟨fun x hx ↦ ge_of_tendsto' (hF x hx) (fun n ↦ rlpEmpiricalProfile_nonneg n (a n) x),
    fun x hx y hy ↦ le_of_tendsto_of_tendsto' (((hF x hx).sub (hF y hy)).abs)
      ((hm.sqrt).mul_const |x - y|) (fun n ↦ abs_rlpEmpiricalProfile_sub_le n (a n) x y)⟩

private lemma bddAbove_abs_rlpEmpiricalProfile_sub_Icc {n m : ℕ} (a : Fin m → ℝ)
    {F : ℝ → ℝ} {α R_x : ℝ} (hF_lip : ∀ x ≥ 0, ∀ y ≥ 0, |F x - F y| ≤ Real.sqrt α * |x - y|) :
    BddAbove ((fun x ↦ |rlpEmpiricalProfile n a x - F x|) '' Icc 0 R_x) := by
  refine ⟨|rlpEmpiricalProfile n a 0 - F 0| +
      (Real.sqrt ((m : ℝ) / n) + Real.sqrt α) * R_x, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ ?_⟩
  have h1 := abs_rlpEmpiricalProfile_sub_le n a x 0
  have h2 : |F 0 - F x| ≤ Real.sqrt α * |x - 0| := abs_sub_comm (F 0) (F x) ▸ hF_lip x hx.1 0 le_rfl
  simp only [sub_zero, abs_of_nonneg hx.1] at h1 h2
  have hm1 := mul_le_mul_of_nonneg_left hx.2
    (by positivity : 0 ≤ Real.sqrt ((m : ℝ) / n) + Real.sqrt α)
  linarith [abs_sub_le_three (rlpEmpiricalProfile n a x) (rlpEmpiricalProfile n a 0) (F 0) (F x)]

/-- Equicontinuity upgrade: pointwise convergence of `rlpEmpiricalProfile n (a n)` on `(0, ∞)`
plus right-continuity of `F` at `0` implies uniform convergence on `[0, R_x]`. -/
theorem tendsto_sSup_abs_rlpEmpiricalProfile_sub {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) {a : ∀ n, Fin (m n) → ℝ}
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {R_x : ℝ} (hRx : 0 ≤ R_x) :
    Tendsto (fun n ↦ sSup ((fun x ↦ |rlpEmpiricalProfile n (a n) x - F x|) '' Icc 0 R_x))
      atTop (nhds 0) := by
  have hF_all : ∀ x ≥ 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)) :=
    fun _ ↦ tendsto_rlpEmpiricalProfile_of_nonneg hα hm hF hF0
  have hF_lip := (abs_sub_le_of_tendsto_rlpEmpiricalProfile hm hF_all).2
  rcases eq_or_lt_of_le hRx with rfl | hRx_pos
  · have heq : (fun n ↦ sSup ((fun x ↦ |rlpEmpiricalProfile n (a n) x - F x|) '' Icc 0 0)) =
        fun n ↦ |rlpEmpiricalProfile n (a n) 0 - F 0| := by ext n; simp
    simpa [heq, Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp (hF_all 0 le_rfl)
  · rw [Metric.tendsto_atTop]; intro ε hε
    let L := 2 * (Real.sqrt (α + 1) + 1)
    have hL_pos : 0 < L := by positivity
    let N := Nat.ceil (4 * L * R_x / ε) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hmesh : L * (R_x / (N : ℝ)) ≤ ε / 4 := by
      have hge : 4 * L * R_x / ε ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
      linarith [(div_le_iff₀ hε).mp hge]
    have hev_grid : ∀ᶠ n in atTop, ∀ k : Fin N,
        |rlpEmpiricalProfile n (a n) (gridPt R_x N k) - F (gridPt R_x N k)| < ε / 4 :=
      Filter.eventually_all.mpr fun k ↦
        ((hF (gridPt R_x N k) (gridPt_pos hRx_pos hN_pos k)).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))).mono fun _ hk ↦
          Real.dist_eq _ _ ▸ hk
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((hm.eventually (gt_mem_nhds (by linarith : α < α + 1))).and hev_grid)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨hmn, hgrid⟩ := hN₀ n hn
    have hnn : 0 ≤ sSup ((fun x ↦ |rlpEmpiricalProfile n (a n) x - F x|) '' Icc 0 R_x) :=
      le_trans (abs_nonneg _) (le_csSup
        (bddAbove_abs_rlpEmpiricalProfile_sub_Icc (a n) hF_lip) ⟨0, ⟨le_rfl, hRx_pos.le⟩, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    refine (csSup_le ((nonempty_Icc.mpr hRx_pos.le).image _) ?_).trans_lt (by linarith : ε / 2 < ε)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk_dist⟩ := exists_gridPt_sub_le hRx_pos hN_pos hx
    set xk := gridPt R_x N k
    have hlip_emp : |rlpEmpiricalProfile n (a n) x - rlpEmpiricalProfile n (a n) xk| ≤
        (Real.sqrt (α + 1) + 1) * |x - xk| :=
      (abs_rlpEmpiricalProfile_sub_le n (a n) x xk).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_le_sqrt hmn.le]) (abs_nonneg _))
    have hlip_F : |F xk - F x| ≤ (Real.sqrt (α + 1) + 1) * |x - xk| := by
      rw [abs_sub_comm]
      exact (hF_lip x hx.1 xk (gridPt_mem_Icc hRx_pos hN_pos k).1).trans
        (mul_le_mul_of_nonneg_right
          (by linarith [Real.sqrt_le_sqrt (by linarith : α ≤ α + 1)]) (abs_nonneg _))
    have h1 : L * |x - xk| ≤ L * (R_x / (N : ℝ)) := mul_le_mul_of_nonneg_left hk_dist hL_pos.le
    dsimp only [L] at h1
    linarith [(hgrid k).le, abs_sub_le_three (rlpEmpiricalProfile n (a n) x)
      (rlpEmpiricalProfile n (a n) xk) (F xk) (F x)]

/-- Convergence of `rlpTruncScalarVal (rlpEmpiricalProfile n (a n)) R_x R_y` to
`rlpTruncScalarVal F R_x R_y` from pointwise profile convergence on `(0, ∞)` and right-continuity
of `F` at `0`. -/
theorem tendsto_rlpTruncScalarVal_emp {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) {a : ∀ n, Fin (m n) → ℝ}
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) :
    Tendsto (fun n ↦ rlpTruncScalarVal (rlpEmpiricalProfile n (a n)) R_x R_y)
      atTop (nhds (rlpTruncScalarVal F R_x R_y)) := by
  have hsSup := tendsto_sSup_abs_rlpEmpiricalProfile_sub hα hm hF hF0 hRx
  have hF_lip := (abs_sub_le_of_tendsto_rlpEmpiricalProfile hm
    (fun _ ↦ tendsto_rlpEmpiricalProfile_of_nonneg hα hm hF hF0)).2
  have hdist : Tendsto (fun n ↦ |rlpTruncScalarVal (rlpEmpiricalProfile n (a n)) R_x R_y -
      rlpTruncScalarVal F R_x R_y|) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ abs_rlpTruncScalarVal_sub_le (rlpEmpiricalProfile n (a n)) F hRx hRy fun x hx ↦
        le_csSup (bddAbove_abs_rlpEmpiricalProfile_sub_Icc (a n) hF_lip) ⟨x, hx, rfl⟩)
      (by simpa [mul_zero] using hsSup.const_mul R_y)
  rwa [tendsto_iff_norm_sub_tendsto_zero]

end EquicontinuityUpgrade

/-! ### 4. Truncated auxiliary & primal expectation and CGMT concentration -/

section TruncatedDualAndPrimal

private lemma tendsto_cgmt_exp_bound {C A B R_x R_y t : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hB : 0 < B) (hRx : 0 < R_x) (hRy : 0 < R_y) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ C * Real.exp (-t ^ 2 /
      (A * R_x ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * R_y) ^ 2 +
        B * R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) * t))) atTop (nhds 0) := by
  have hu0 : Tendsto (fun n : ℕ ↦ (R_x * R_y) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity)
    (((hu0.eventually (gt_mem_nhds (by positivity : 0 < B * t / A))).and
      (eventually_gt_atTop 0)).mono fun n ⟨hun, hn⟩ ↦ ?_)
    (tendsto_const_mul_exp_neg_mul_sqrt C (by positivity : 0 < t / (2 * B * R_x * R_y)))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set u := (R_x * R_y) / Real.sqrt (n : ℝ)
  have hu_pos : 0 < u := div_pos (mul_pos hRx hRy) hsqrt_pos
  have hu_eq : R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) = u := by dsimp only [u]; ring
  have hAu : A * u ≤ B * t := by linarith [(lt_div_iff₀ hA).mp hun]
  have hden_eq : A * R_x ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * R_y) ^ 2 +
      B * R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) * t = A * u ^ 2 + B * u * t := by
    rw [← hu_eq]; ring
  have hdiv : t ^ 2 / (2 * B * t * u) ≤ t ^ 2 / (A * u ^ 2 + B * u * t) :=
    div_le_div₀ (by positivity) le_rfl (by positivity) (by nlinarith)
  have heq : t ^ 2 / (2 * B * t * u) = (t / (2 * B * R_x * R_y)) * Real.sqrt (n : ℝ) := by
    dsimp only [u]; field_simp [ht.ne', hB.ne', hRx.ne', hRy.ne', hsqrt_pos.ne']
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by rw [hden_eq, neg_div]; linarith [heq ▸ hdiv])) hC

private lemma abs_sub_le_of_measureReal_abs_sub_gt_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) {u v ε : ℝ}
    (hu : μ.real {ω | ε / 2 < |X ω - u|} < 1 / 4) (hv : μ.real {ω | ε / 2 < |X ω - v|} < 1 / 4) :
    |u - v| ≤ ε := by
  obtain ⟨ω, hω⟩ : ({ω | ε / 2 < |X ω - u|} ∪ {ω | ε / 2 < |X ω - v|})ᶜ.Nonempty :=
    nonempty_compl.mpr fun huniv ↦ by
      have h1 : (1 : ℝ) ≤ μ.real {ω | ε / 2 < |X ω - u|} + μ.real {ω | ε / 2 < |X ω - v|} :=
        (probReal_univ (μ := μ)).symm.trans_le (huniv ▸ measureReal_union_le _ _)
      linarith
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt] at hω
  linarith [hω.1, hω.2, abs_sub_comm (X ω) u ▸ abs_sub_le u (X ω) v]

private lemma tendsto_sub_nhds_zero_of_eventually_abs_le {u v : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, |u n - v n| ≤ ε) :
    Tendsto (fun n ↦ u n - v n) atTop (nhds 0) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h (ε / 2) (half_pos hε))
    ⟨N₀, fun n hn ↦ by rw [Real.dist_eq, sub_zero]; exact (hN₀ n hn).trans_lt (half_lt_self hε)⟩

private lemma tendsto_measureReal_abs_sub_gt_of_emp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (X : ∀ n, Ω n → ℝ)
    {u : ℕ → ℝ} {v ε : ℝ} (hε : 0 < ε)
    (hemp : Tendsto (fun n ↦ (μ n).real {ω | ε / 2 < |X n ω - u n|}) atTop (nhds 0))
    (hu : Tendsto u atTop (nhds v)) :
    Tendsto (fun n ↦ (μ n).real {ω | ε < |X n ω - v|}) atTop (nhds 0) := by
  have hval : Tendsto (fun n ↦ |u n - v|) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hu
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    ((hval.eventually (gt_mem_nhds (half_pos hε))).mono fun n hn ↦ measureReal_mono fun ω hω ↦ ?_)
    hemp
  simp only [mem_ofPred_eq] at hω ⊢
  linarith [abs_sub_le (X n ω) (u n) v]

/-- Right-hand-side-uniform convergence of the expected auxiliary min-max value `rlpTruncAuxVal`
to `rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y`. -/
theorem eventually_abs_integral_rlpTruncAuxVal_sub_emp_le {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {R_x R_y ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Fin (m n) → ℝ,
      |(∫ p, rlpTruncAuxVal R_x R_y (c n) a p.1 p.2
          ∂((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))) -
        rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y| ≤ ε := by
  obtain ⟨b_emp, hb_emp0, hb_emp⟩ :=
    exists_tendsto_zero_measureReal_abs_rlpTruncAuxVal_sub_emp_gt hα hm hc hRx hRy (half_pos hε)
  have hb_conc0 := tendsto_cgmt_exp_bound zero_le_two (by positivity : (0 : ℝ) < 4)
    (Real.sqrt_pos.mpr zero_lt_two) hRx hRy (half_pos hε)
  refine ((eventually_gt_atTop 0).and <|
    (hb_conc0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 4))).and
      (hb_emp0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 4)))).mono
    fun n ⟨hn, hconc_lt, hemp_lt⟩ a ↦ ?_
  let rx : ℝ≥0 := ⟨R_x, hRx.le⟩
  let ry : ℝ≥0 := ⟨(Real.sqrt (n : ℝ))⁻¹ * R_y,
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy.le⟩
  have hry_pos : 0 < (ry : ℝ) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) hRy
  have hconc := ProbabilityTheory.measureReal_abs_gordonAuxVal_sub_integral_gt_le (R_x := rx)
    (R_y := ry) (isCompact_closedBall 0 (rx : ℝ)) (Metric.nonempty_closedBall.mpr hRx.le)
    (isCompact_nonnegClosedBall (m n) (ry : ℝ)) (nonempty_nonnegClosedBall_iff.mpr hry_pos.le)
    (continuous_rlpPsi (c n) a).continuousOn Subset.rfl
    (fun _ hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2)
    (half_pos hε).le
  have hconc' : (rlpAuxLaw (m n) n).real {p | ε / 2 < |rlpTruncAuxVal R_x R_y (c n) a p.1 p.2 -
      ∫ q, rlpTruncAuxVal R_x R_y (c n) a q.1 q.2 ∂(rlpAuxLaw (m n) n)|} < 1 / 4 := by
    simp_rw [rlpTruncAuxVal_def]; exact hconc.trans_lt hconc_lt
  exact abs_sub_le_of_measureReal_abs_sub_gt_lt (rlpAuxLaw (m n) n)
    (fun p ↦ rlpTruncAuxVal R_x R_y (c n) a p.1 p.2) hconc' ((hb_emp n a).trans_lt hemp_lt)

/-- Right-hand-side-uniform CGMT concentration bound for `rlpTruncPrimalVal` around
`rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y`. -/
theorem exists_tendsto_zero_measureReal_abs_rlpTruncPrimalVal_sub_emp_gt
    {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {R_x R_y ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) (hε : 0 < ε) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧ ∀ n (a : Fin (m n) → ℝ),
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | ε < |rlpTruncPrimalVal R_x R_y (c n) a A -
          rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y|} ≤ b n := by
  have hev_int := eventually_abs_integral_rlpTruncAuxVal_sub_emp_le hα hm hc hRx hRy (half_pos hε)
  let rawC : ℕ → ℝ := fun n ↦ 4 * Real.exp (-(ε / 2) ^ 2 /
    (4 * R_x ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * R_y) ^ 2 +
      Real.sqrt 2 * R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) * (ε / 2)))
  have hrawC0 : Tendsto rawC atTop (nhds 0) :=
    tendsto_cgmt_exp_bound (by positivity) (by positivity) (Real.sqrt_pos.mpr zero_lt_two)
      hRx hRy (half_pos hε)
  let good : ℕ → Prop := fun n ↦ 0 < n ∧ ∀ a : Fin (m n) → ℝ,
    |(∫ p, rlpTruncAuxVal R_x R_y (c n) a p.1 p.2 ∂(rlpAuxLaw (m n) n)) -
      rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y| ≤ ε / 2
  have hev : ∀ᶠ n in atTop, good n := (eventually_gt_atTop 0).and hev_int
  classical
  let b : ℕ → ℝ := fun n ↦ if good n then rawC n else 1
  refine ⟨b, hrawC0.congr' (hev.mono fun n hn ↦ by simp only [b, hn, ↓reduceIte]), fun n a ↦ ?_⟩
  by_cases hn_good : good n
  · simp only [b, hn_good, ↓reduceIte]
    refine (measureReal_mono fun A hA ↦ ?_).trans
      (rlpTrunc_cgmt_measureReal_abs_sub_integral_gt_le hn_good.1 hRx hRy (c n) a (half_pos hε).le)
    simp only [mem_ofPred_eq] at hA ⊢
    linarith [hn_good.2 a, abs_sub_le (rlpTruncPrimalVal R_x R_y (c n) a A)
      (∫ p, rlpTruncAuxVal R_x R_y (c n) a p.1 p.2 ∂(rlpAuxLaw (m n) n))
      (rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y)]
  · simp only [b, hn_good, ↓reduceIte]; exact measureReal_le_one

/-- Right-hand-side-uniform convergence of the expected truncated primal value `rlpTruncPrimalVal`
to `rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y`. -/
theorem eventually_abs_integral_rlpTruncPrimalVal_sub_emp_le {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {R_x R_y ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Fin (m n) → ℝ,
      |(∫ A, rlpTruncPrimalVal R_x R_y (c n) a A
          ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) -
        rlpTruncScalarVal (rlpEmpiricalProfile n a) R_x R_y| ≤ ε := by
  obtain ⟨b_emp, hb_emp0, hb_emp⟩ :=
    exists_tendsto_zero_measureReal_abs_rlpTruncPrimalVal_sub_emp_gt hα hm hc hRx hRy (half_pos hε)
  have hb_conc0 := tendsto_cgmt_exp_bound zero_le_two zero_lt_two zero_lt_one hRx hRy (half_pos hε)
  refine ((eventually_gt_atTop 0).and <|
    (hb_conc0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 4))).and
      (hb_emp0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 4)))).mono
    fun n ⟨hn, hconc_lt, hemp_lt⟩ a ↦ ?_
  let rx : ℝ≥0 := ⟨R_x, hRx.le⟩
  let ry : ℝ≥0 := ⟨(Real.sqrt (n : ℝ))⁻¹ * R_y,
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy.le⟩
  have hry_pos : 0 < (ry : ℝ) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) hRy
  have hconc := ProbabilityTheory.measureReal_abs_gordonPrimalVal_sub_integral_gt_le (R_x := rx)
    (R_y := ry) (isCompact_closedBall 0 (rx : ℝ)) (Metric.nonempty_closedBall.mpr hRx.le)
    (isCompact_nonnegClosedBall (m n) (ry : ℝ)) (nonempty_nonnegClosedBall_iff.mpr hry_pos.le)
    (continuous_rlpPsi (c n) a).continuousOn Subset.rfl
    (fun _ hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2)
    (half_pos hε).le
  have hconc' : (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ε / 2 < |rlpTruncPrimalVal R_x R_y (c n) a A -
        ∫ A', rlpTruncPrimalVal R_x R_y (c n) a A'
          ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)|} < 1 / 4 := by
    simp_rw [rlpTruncPrimalVal_def]
    exact (hconc.trans_eq (by dsimp only [rx, ry]; rw [one_mul]; rfl)).trans_lt hconc_lt
  exact abs_sub_le_of_measureReal_abs_sub_gt_lt (TauCeti.Probability.stdGaussianMatrix (m n) n)
    (rlpTruncPrimalVal R_x R_y (c n) a) hconc' ((hb_emp n a).trans_lt hemp_lt)

/-- Convergence in probability of `rlpTruncAuxVal` to `rlpTruncScalarVal F R_x R_y`. -/
theorem tendsto_measureReal_abs_rlpTruncAuxVal_sub_gt {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {R_x R_y ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hε : 0 < ε) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
      {p | ε < |rlpTruncAuxVal R_x R_y (c n) (a n) p.1 p.2 - rlpTruncScalarVal F R_x R_y|})
      atTop (nhds 0) :=
  tendsto_measureReal_abs_sub_gt_of_emp (fun n ↦ rlpAuxLaw (m n) n)
    (fun n p ↦ rlpTruncAuxVal R_x R_y (c n) (a n) p.1 p.2) hε
    (tendsto_measureReal_abs_rlpTruncAuxVal_sub_emp_gt hα hm hc a hRx hRy (half_pos hε))
    (tendsto_rlpTruncScalarVal_emp hα hm hF hF0 hRx.le hRy.le)

/-- Expectation convergence of `rlpTruncAuxVal` to `rlpTruncScalarVal F R_x R_y` (`eq:lemma2ta16a0`
in truncated form, proved via sub-gamma concentration without uniform integrability). -/
theorem tendsto_integral_rlpTruncAuxVal {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {R_x R_y : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) :
    Tendsto (fun n ↦ ∫ p, rlpTruncAuxVal R_x R_y (c n) (a n) p.1 p.2
      ∂((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
      atTop (nhds (rlpTruncScalarVal F R_x R_y)) := by
  have hdiff := tendsto_sub_nhds_zero_of_eventually_abs_le fun ε hε ↦
    (eventually_abs_integral_rlpTruncAuxVal_sub_emp_le hα hm hc hRx hRy hε).mono fun n h ↦ h (a n)
  simpa using hdiff.add (tendsto_rlpTruncScalarVal_emp hα hm hF hF0 hRx.le hRy.le)

/-- Convergence in probability of `rlpTruncPrimalVal` to `rlpTruncScalarVal F R_x R_y`. -/
theorem tendsto_measureReal_abs_rlpTruncPrimalVal_sub_gt {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {R_x R_y ε : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hε : 0 < ε) :
    Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ε < |rlpTruncPrimalVal R_x R_y (c n) (a n) A - rlpTruncScalarVal F R_x R_y|})
      atTop (nhds 0) := by
  obtain ⟨b, hb0, hb⟩ :=
    exists_tendsto_zero_measureReal_abs_rlpTruncPrimalVal_sub_emp_gt hα hm hc hRx hRy (half_pos hε)
  exact tendsto_measureReal_abs_sub_gt_of_emp
    (fun n ↦ TauCeti.Probability.stdGaussianMatrix (m n) n)
    (fun n ↦ rlpTruncPrimalVal R_x R_y (c n) (a n)) hε
    (squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ hb n (a n)) hb0)
    (tendsto_rlpTruncScalarVal_emp hα hm hF hF0 hRx.le hRy.le)

/-- Expectation convergence of `rlpTruncPrimalVal` to `rlpTruncScalarVal F R_x R_y`. -/
theorem tendsto_integral_rlpTruncPrimalVal {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {R_x R_y : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y) :
    Tendsto (fun n ↦ ∫ A, rlpTruncPrimalVal R_x R_y (c n) (a n) A
      ∂(TauCeti.Probability.stdGaussianMatrix (m n) n))
      atTop (nhds (rlpTruncScalarVal F R_x R_y)) := by
  have hdiff := tendsto_sub_nhds_zero_of_eventually_abs_le fun ε hε ↦
    (eventually_abs_integral_rlpTruncPrimalVal_sub_emp_le hα hm hc hRx hRy hε).mono
      fun n h ↦ h (a n)
  simpa using hdiff.add (tendsto_rlpTruncScalarVal_emp hα hm hF hF0 hRx.le hRy.le)

end TruncatedDualAndPrimal

/-! ### 5. Asymptotic Theorem 1 and Lemma 2 at `rlpOptObjectiveOfProfile` -/

section AsymptoticDualAndLemma2

private lemma tendsto_measureReal_eq_one_of_compl {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {E : ∀ n, Set (Ω n)}
    (h : Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (nhds 0)) :
    Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub h)
    tendsto_const_nhds (fun n ↦ by
      have h1 : (1 : ℝ) ≤ (μ n).real (E n) + (μ n).real (E n)ᶜ :=
        (probReal_univ (μ := μ n)).symm.trans_le (union_compl_self (E n) ▸ measureReal_union_le _ _)
      linarith) (fun _ ↦ measureReal_le_one)

private lemma rlpOptObjectiveOfProfile_stabilization {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) {a : ∀ n, Fin (m n) → ℝ}
    {F : ℝ → ℝ} (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {x₀ R_x R_y : ℝ} (hx₀ : 0 < x₀) (hx₀R : x₀ ≤ R_x)
    (hFx₀ : F x₀ < x₀) (hout : ∀ x, R_x < x → x < F x)
    (hRy : 2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y) :
    0 < R_x ∧ 0 < R_y ∧ rlpOptObjectiveOfProfile F < 0 ∧
      rlpTruncScalarVal F R_x R_y = rlpOptObjectiveOfProfile F := by
  have hF_nn := (abs_sub_le_of_tendsto_rlpEmpiricalProfile hm
    (fun _ ↦ tendsto_rlpEmpiricalProfile_of_nonneg hα hm hF hF0)).1
  have hv_neg : rlpOptObjectiveOfProfile F < 0 :=
    (rlpOptObjectiveOfProfile_le_of_slater hx₀ (hF_nn x₀ hx₀.le) hFx₀
      (bddBelow_rlpOptObjectiveOfProfile_of_out hout)).2
  exact ⟨hx₀.trans_le hx₀R,
    (div_pos (mul_pos zero_lt_two (hx₀.trans_le hx₀R)) (neg_pos.mpr hv_neg)).trans_le hRy,
    hv_neg, rlpTruncScalarVal_eq_rlpOptObjectiveOfProfile hF_nn hx₀ hx₀R hFx₀ hout hRy⟩

/-- Lemma 2 (`eq:lemma2ta16a0`): under a Slater point `0 < x₀ ≤ R_x` with `F x₀ < x₀`, radial
growth `x < F x` for `x > R_x`, and `2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y`, the expected
random dual `rlpTruncAuxVal` converges to `rlpOptObjectiveOfProfile F < 0`. -/
theorem tendsto_integral_rlpTruncAuxVal_eq_rlpOptObjectiveOfProfile
    {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {x₀ R_x R_y : ℝ} (hx₀ : 0 < x₀) (hx₀R : x₀ ≤ R_x)
    (hFx₀ : F x₀ < x₀) (hout : ∀ x, R_x < x → x < F x)
    (hRy : 2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y) :
    rlpOptObjectiveOfProfile F < 0 ∧
      Tendsto (fun n ↦ ∫ p, rlpTruncAuxVal R_x R_y (c n) (a n) p.1 p.2
        ∂((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
        atTop (nhds (rlpOptObjectiveOfProfile F)) := by
  obtain ⟨hRx_pos, hRy_pos, hv_neg, hstab⟩ :=
    rlpOptObjectiveOfProfile_stabilization hα hm hF hF0 hx₀ hx₀R hFx₀ hout hRy
  exact ⟨hv_neg, hstab ▸ tendsto_integral_rlpTruncAuxVal hα hm hc hF hF0 hRx_pos hRy_pos⟩

/-- Lemma 2 (`eq:lemma2ta17`): relative concentration `ℙ(|f_rd - ξ_rd| ≤ ε * |ξ_rd|) → 1`
(equivalently `(1 + ε) * ξ_rd ≤ f_rd ≤ (1 - ε) * ξ_rd` since `ξ_rd < 0`) around
`ξ_rd = rlpOptObjectiveOfProfile F`. -/
theorem tendsto_measureReal_abs_rlpTruncAuxVal_sub_le_mul_abs {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {x₀ R_x R_y ε : ℝ} (hx₀ : 0 < x₀) (hx₀R : x₀ ≤ R_x)
    (hFx₀ : F x₀ < x₀) (hout : ∀ x, R_x < x → x < F x)
    (hRy : 2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y) (hε : 0 < ε) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
      {p | |rlpTruncAuxVal R_x R_y (c n) (a n) p.1 p.2 - rlpOptObjectiveOfProfile F| ≤
        ε * |rlpOptObjectiveOfProfile F|}) atTop (nhds 1) := by
  obtain ⟨hRx_pos, hRy_pos, hv_neg, hstab⟩ :=
    rlpOptObjectiveOfProfile_stabilization hα hm hF hF0 hx₀ hx₀R hFx₀ hout hRy
  have htail := hstab ▸ tendsto_measureReal_abs_rlpTruncAuxVal_sub_gt hα hm hc hF hF0
    hRx_pos hRy_pos (mul_pos hε (abs_pos.mpr hv_neg.ne))
  exact tendsto_measureReal_eq_one_of_compl (fun n ↦ rlpAuxLaw (m n) n)
    (htail.congr fun _ ↦ by congr 1; ext; simp [not_le])

/-- Asymptotic Theorem 1 (`eq:ta16a0`) and CGMT expectation equality: both the expected random
dual `rlpTruncAuxVal` and expected truncated primal `rlpTruncPrimalVal` converge to
`rlpOptObjectiveOfProfile F`. -/
theorem tendsto_integral_rlpTruncPrimalVal_eq_rlpOptObjectiveOfProfile
    {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {x₀ R_x R_y : ℝ} (hx₀ : 0 < x₀) (hx₀R : x₀ ≤ R_x)
    (hFx₀ : F x₀ < x₀) (hout : ∀ x, R_x < x → x < F x)
    (hRy : 2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y) :
    Tendsto (fun n ↦ ∫ A, rlpTruncPrimalVal R_x R_y (c n) (a n) A
      ∂(TauCeti.Probability.stdGaussianMatrix (m n) n))
      atTop (nhds (rlpOptObjectiveOfProfile F)) := by
  obtain ⟨hRx_pos, hRy_pos, _, hstab⟩ :=
    rlpOptObjectiveOfProfile_stabilization hα hm hF hF0 hx₀ hx₀R hFx₀ hout hRy
  exact hstab ▸ tendsto_integral_rlpTruncPrimalVal hα hm hc hF hF0 hRx_pos hRy_pos

/-- Asymptotic Theorem 1 (`eq:ta17`) and relative truncated primal concentration:
`ℙ_A(|rlpTruncPrimalVal - ξ_rd| ≤ ε * |ξ_rd|) → 1`, so in particular for every `0 < ε`,
`ℙ_{g, h}((1 + ε) * ξ_rd ≤ f_rd) → 1` and `ℙ_A((1 + ε) * ξ_rd ≤ f_rp) → 1`. -/
theorem tendsto_measureReal_abs_rlpTruncPrimalVal_sub_le_mul_abs {m : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α))
    {c : ∀ n, EuclideanSpace ℝ (Fin n)} (hc : ∀ n, ‖c n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n, Fin (m n) → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x > 0, Tendsto (fun n ↦ rlpEmpiricalProfile n (a n) x) atTop (nhds (F x)))
    (hF0 : ContinuousWithinAt F (Ici 0) 0) {x₀ R_x R_y ε : ℝ} (hx₀ : 0 < x₀) (hx₀R : x₀ ≤ R_x)
    (hFx₀ : F x₀ < x₀) (hout : ∀ x, R_x < x → x < F x)
    (hRy : 2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y) (hε : 0 < ε) :
    Tendsto (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | |rlpTruncPrimalVal R_x R_y (c n) (a n) A - rlpOptObjectiveOfProfile F| ≤
        ε * |rlpOptObjectiveOfProfile F|}) atTop (nhds 1) := by
  obtain ⟨hRx_pos, hRy_pos, hv_neg, hstab⟩ :=
    rlpOptObjectiveOfProfile_stabilization hα hm hF hF0 hx₀ hx₀R hFx₀ hout hRy
  have htail := hstab ▸ tendsto_measureReal_abs_rlpTruncPrimalVal_sub_gt hα hm hc hF hF0
    hRx_pos hRy_pos (mul_pos hε (abs_pos.mpr hv_neg.ne))
  exact tendsto_measureReal_eq_one_of_compl
    (fun n ↦ TauCeti.Probability.stdGaussianMatrix (m n) n)
    (htail.congr fun _ ↦ by congr 1; ext; simp [not_le])

end AsymptoticDualAndLemma2

end Papers.arxiv_2403_03637
