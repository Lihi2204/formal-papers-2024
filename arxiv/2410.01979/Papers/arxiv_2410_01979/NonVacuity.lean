module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_01979.ADMM
public import Papers.arxiv_2410_01979.ADMMAdaptive
public import Papers.arxiv_2410_01979.AcceleratedPDHG
public import Papers.arxiv_2410_01979.AveragingAndStepsize
public import Papers.arxiv_2410_01979.Basic
public import Papers.arxiv_2410_01979.Errata
public import Papers.arxiv_2410_01979.PDHG
public import Papers.arxiv_2410_01979.PDHGLinearConstrained

import Papers.arxiv_2410_01979.AcceleratedPDHGAdaptive

/-!
# Intended-Domain Joint-Satisfiability Witnesses (`arXiv:2410.01979v1`)

Concrete multi-dimensional Hilbert-space witnesses on `EuclideanSpace ℝ (Fin 2)` with
anisotropic (`fin2DiagScaleCLM 2`, `fin2DiagScaleCLM (1 / 2)`) and rectangular
(`fin2Coord1CLM : ℝ² →L[ℝ] ℝ`) coupling operators, jointly inhabiting all standing and theorem
hypotheses of AC-PDHG, linearly constrained AC-PDHG (+ guess-and-check), two-block AC-ADMM
(+ guess-and-check), and AC-APDHG. (The AC-AADMM witness `nonvacuity_acAadmm` lives in
`AcceleratedADMM.lean`.)
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

section NonVacuity

private lemma fin2_norm_sq_nv (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma fin2_inner_nv (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma one_sixth_le_beta_cap_nv : (1 / 6 : ℝ) ≤ 1 - Real.sqrt 6 / 3 := by
  have hsq : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma fin2Coord1CLM_ne_zero_nv : fin2Coord1CLM ≠ 0 := by
  intro h; have h1 : fin2Coord1CLM !₂[0, 1] = 0 := by rw [h]; rfl
  simp at h1

private lemma fin2DiagScaleCLM_ne_zero_nv (c : ℝ) : fin2DiagScaleCLM c ≠ 0 := by
  intro h; have h1 : fin2DiagScaleCLM c !₂[1, 0] 0 = 0 := by rw [h]; rfl
  simp at h1

private lemma isSmoothConvexOn_fin2_quad_linear (X : Set (EuclideanSpace ℝ (Fin 2)))
    (hX : Convex ℝ X) (a0 a1 : ℝ) :
    IsSmoothConvexOn X 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2) + a0 * x 0 + a1 * x 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0 + a0, x 1 + a1]) := by
  refine ⟨hX, zero_lt_one, fun x _ y _ ↦ ?_⟩
  rw [fin2_inner_nv, fin2_norm_sq_nv, fin2_norm_sq_nv]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> nlinarith

private lemma convexOn_fin2_half_norm_sq (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2)) := by
  simpa using (isSmoothConvexOn_fin2_quad_linear S hS 0 0).convexOn

private lemma fin2_box_norm_sq_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 ∈ Set.Icc (-2 : ℝ) 2) (hu1 : u 1 ∈ Set.Icc (-2 : ℝ) 2) :
    ‖u‖ ^ 2 ≤ 3 ^ 2 := by
  rw [fin2_norm_sq_nv]
  nlinarith [hu0.1, hu0.2, hu1.1, hu1.2]

private lemma fin2_box_norm_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 ∈ Set.Icc (-2 : ℝ) 2) (hu1 : u 1 ∈ Set.Icc (-2 : ℝ) 2) :
    ‖u‖ ≤ 3 := by
  rw [← Real.sqrt_sq (norm_nonneg u), Real.sqrt_le_iff]
  exact ⟨by norm_num, fin2_box_norm_sq_le hu0 hu1⟩

private lemma fin2_diagScale_half_norm : ‖fin2DiagScaleCLM (1 / 2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (fin2DiagScaleCLM (1 / 2) x)),
    ← Real.sqrt_sq (mul_nonneg zero_le_one (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [fin2DiagScaleCLM_apply, fin2_norm_sq_nv, mul_pow, fin2_norm_sq_nv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma fin2_coord1_norm : ‖fin2Coord1CLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [one_mul, fin2Coord1CLM_apply, ← Real.sqrt_sq (norm_nonneg x), Real.norm_eq_abs,
    ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [fin2_norm_sq_nv]
  nlinarith [sq_nonneg (x 0)]

private lemma fin2_box_bilinear_saddle :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2) + x 0
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2)
    IsBilinearSaddlePoint X X f g (fin2DiagScaleCLM 2) (!₂[-1 / 2, 0], !₂[-1 / 2, 0]) := by
  intro X f g
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, fun v _ ↦ ?_, fun u _ ↦ ?_⟩
  · dsimp only [f, g]; rw [fin2_inner_nv, fin2_inner_nv]
    simp only [fin2DiagScaleCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0 + 1 / 2), sq_nonneg (v 1)]
  · dsimp only [f, g]; rw [fin2_inner_nv, fin2_inner_nv]
    simp only [fin2DiagScaleCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (u 0 + 1 / 2), sq_nonneg (u 1)]

private lemma fin2_box_lc_saddle :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    IsLinearConstrainedSaddlePoint X f fin2Coord1CLM 1 (!₂[0, 1]) (-1) := by
  intro X f
  rw [isLinearConstrainedSaddlePoint_iff_isBilinearSaddlePoint]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, Set.mem_univ _,
    fun v _ ↦ ?_, fun u _ ↦ ?_⟩
  · dsimp only [f]; simp only [fin2Coord1CLM_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; norm_num
  · dsimp only [f]
    simp only [fin2Coord1CLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]

private lemma coord1_guess_init_and_L {μ : ℕ → ℝ} (hμ : ∀ i, 0 < μ i) (y : ℕ → ℕ → ℝ) :
    (∀ i, 5 * localOpNormEst fin2Coord1CLM (y i 0) (y i 1) ^ 2 * ((2 / 5) * μ i) ≤ 2 * μ i) ∧
    (∀ i, max (Real.sqrt (μ i / (4 * (1 - (1 / 6 : ℝ)) * ((2 / 5) * μ i))))
        ‖fin2Coord1CLM‖ ≤ 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hL : localOpNormEst fin2Coord1CLM (y i 0) (y i 1) ≤ 1 :=
      (localOpNormEst_le_opNorm fin2Coord1CLM (y i 0) (y i 1)).trans fin2_coord1_norm
    have hsq : localOpNormEst fin2Coord1CLM (y i 0) (y i 1) ^ 2 ≤ 1 := by
      nlinarith [localOpNormEst_nonneg fin2Coord1CLM (y i 0) (y i 1)]
    nlinarith [(hμ i).le]
  · refine max_le ?_ fin2_coord1_norm
    have hrat : μ i / (4 * (1 - (1 / 6 : ℝ)) * ((2 / 5) * μ i)) = 3 / 4 := by
      field_simp [(hμ i).ne']; ring
    rw [hrat, Real.sqrt_le_one]; norm_num

private lemma diagScaleHalf_guess_init_and_L {μ : ℕ → ℝ} (hμ : ∀ i, 0 < μ i)
    (y : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)) :
    (∀ i, 5 * localOpNormEst (fin2DiagScaleCLM (1 / 2)) (y i 0) (y i 1) ^ 2 *
        ((2 / 5) * μ i) ≤ 2 * μ i) ∧
    (∀ i, max (Real.sqrt (μ i / (4 * (1 - (1 / 6 : ℝ)) * ((2 / 5) * μ i))))
        ‖fin2DiagScaleCLM (1 / 2)‖ ≤ 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hL : localOpNormEst (fin2DiagScaleCLM (1 / 2)) (y i 0) (y i 1) ≤ 1 :=
      (localOpNormEst_le_opNorm _ (y i 0) (y i 1)).trans fin2_diagScale_half_norm
    have hsq : localOpNormEst (fin2DiagScaleCLM (1 / 2)) (y i 0) (y i 1) ^ 2 ≤ 1 := by
      nlinarith [localOpNormEst_nonneg (fin2DiagScaleCLM (1 / 2)) (y i 0) (y i 1)]
    nlinarith [(hμ i).le]
  · refine max_le ?_ fin2_diagScale_half_norm
    have hrat : μ i / (4 * (1 - (1 / 6 : ℝ)) * ((2 / 5) * μ i)) = 3 / 4 := by
      field_simp [(hμ i).ne']; ring
    rw [hrat, Real.sqrt_le_one]; norm_num

private lemma isClosed_fin2_box :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2} :=
  IsClosed.inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma convex_fin2_box :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2} :=
  fun u hu v hv p q hp hq hpq ↦ by
    change (p • u + q • v) 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ (p • u + q • v) 1 ∈ Set.Icc (-2 : ℝ) 2
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_Icc]
    exact ⟨⟨by nlinarith [hu.1.1, hv.1.1], by nlinarith [hu.1.2, hv.1.2]⟩,
      ⟨by nlinarith [hu.2.1, hv.2.1], by nlinarith [hu.2.2, hv.2.2]⟩⟩

private lemma zero_mem_fin2_box :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2} :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private lemma continuous_fin2_half_sq_plus_x0 :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2) + x 0) :=
  (continuous_const.mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2))).add
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)

private lemma continuous_fin2_half_sq :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)) :=
  continuous_const.mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2))

/-- Intended-domain joint-satisfiability witness for bilinear AC-PDHG on a strongly
convex-concave quadratic problem in `EuclideanSpace ℝ (Fin 2)` with anisotropic operator
`A = fin2DiagScaleCLM 2` and nonzero saddle point `(!₂[-1/2, 0], !₂[-1/2, 0])`, invoking
`acPdhg_bounded_saddle_gap_complexity`. -/
theorem nonvacuity_acPdhg_bilinear :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2) + x 0
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fin2DiagScaleCLM 2
    ∃ (x xBar y : ℕ → EuclideanSpace ℝ (Fin 2)) (η τ : ℕ → ℝ) (k : ℕ),
      A ≠ 0 ∧ 1 ≤ k ∧ IsBilinearSaddlePoint X X f g A (!₂[-1 / 2, 0], !₂[-1 / 2, 0]) ∧
      IsAcPdhgTraj X X f g A 0 (1 / 9) (acPdhgBeta (1 / 6)) η τ x xBar y ∧
      IsAcPdhgAdaptiveParam A (1 / 9) (1 / 6) 1 (1 / 10) (acPdhgBeta (1 / 6)) η τ y ∧
      IsAcPdhgStepCond A (1 / 9) (1 / 6) (acPdhgBeta (1 / 6)) η τ y ∧
      ergodicIterate η x k ∈ X ∧ ergodicIterate η y k ∈ X ∧
      ∀ z ∈ X ×ˢ X, primalDualGap f g A (ergodicIterate η x k, ergodicIterate η y k) z ≤ 1 := by
  intro X f g A
  have hf : ConvexOn ℝ X f := by
    simpa [f, one_mul, zero_mul, add_zero] using
      (isSmoothConvexOn_fin2_quad_linear X convex_fin2_box 1 0).convexOn
  have hg : ConvexOn ℝ X g := convexOn_fin2_half_norm_sq X convex_fin2_box
  obtain ⟨⟨x, xBar, y, η, τ⟩, ⟨hx0, hTraj, hAdapt⟩, _⟩ :=
    acPdhg_existsUnique_adaptive_traj (μ_d := (1 / 9 : ℝ)) (β₀ := (1 / 6 : ℝ)) (α := 1)
      (η₁ := (1 / 10 : ℝ)) isClosed_fin2_box isClosed_fin2_box hf
      continuous_fin2_half_sq_plus_x0.continuousOn.lowerSemicontinuousOn hg
      continuous_fin2_half_sq.continuousOn.lowerSemicontinuousOn A zero_mem_fin2_box
      zero_mem_fin2_box (by norm_num) (by norm_num) one_sixth_le_beta_cap_nv zero_lt_one le_rfl
      (by norm_num)
  dsimp only at hx0 hTraj hAdapt
  set T : ℝ := Real.sqrt (24 * (1 / (1 / 6 : ℝ) + 5 / 8) / 1) *
    max (Real.sqrt ((1 / 9 : ℝ) / (4 * (1 - 1 / 6) * (1 / 10)))) ‖A‖ * 3 * 3 / 1
  obtain ⟨hxH, hyH, hgap⟩ := acPdhg_bounded_saddle_gap_complexity hTraj hf hg hAdapt
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 3) zero_lt_one (by norm_num)
    (fun u hu ↦ by rw [hx0, sub_zero]; exact fin2_box_norm_sq_le hu.1 hu.2)
    (fun v hv ↦ by rw [sub_zero]; exact fin2_box_norm_sq_le hv.1 hv.2)
    (le_max_left 1 ⌈T⌉₊) ((Nat.le_ceil T).trans (Nat.cast_le.2 (le_max_right 1 ⌈T⌉₊)))
  exact ⟨x, xBar, y, η, τ, max 1 ⌈T⌉₊, fin2DiagScaleCLM_ne_zero_nv 2, le_max_left 1 ⌈T⌉₊,
    fin2_box_bilinear_saddle, hTraj, hAdapt, acPdhgAdaptiveParam_toStepCond hAdapt, hxH, hyH,
    hgap⟩

/-- Intended-domain joint-satisfiability witness for linearly constrained AC-PDHG and the
guess-and-check outer procedure in `EuclideanSpace ℝ (Fin 2)` with rectangular coupling
`A = fin2Coord1CLM : ℝ² →L[ℝ] ℝ`, `b = 1`, and nonzero saddle point `(!₂[0, 1], -1)`. -/
theorem nonvacuity_acPdhg_linearConstrained_and_guess :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fin2Coord1CLM
    ∃ (η₁ : ℕ → ℝ) (η τ : ℕ → ℕ → ℝ) (x xBar : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (y : ℕ → ℕ → ℝ) (iStar : ℕ) (kHat : ℕ → ℕ),
      A ≠ 0 ∧ IsLinearConstrainedSaddlePoint X f A 1 (!₂[0, 1]) (-1) ∧
      (∀ i, IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪(1 : ℝ), u⟫_ℝ) A 0
        (acPdhgGuessMu (1 / 2) (1 / 2) i) (acPdhgBeta (1 / 6)) (η i) (τ i) (x i) (xBar i) (y i)) ∧
      (∀ i, IsAcPdhgAdaptiveParam A (acPdhgGuessMu (1 / 2) (1 / 2) i) (1 / 6) 1 (η₁ i)
        (acPdhgBeta (1 / 6)) (η i) (τ i) (y i)) ∧
      acPdhgGuessDHat (1 / 2) iStar ≤ 2 * 1 ∧
      ergodicIterate (η iStar) (x iStar) (kHat iStar) ∈ X ∧
      f (ergodicIterate (η iStar) (x iStar) (kHat iStar)) - f (!₂[0, 1]) ≤ 1 / 2 ∧
      ‖A (ergodicIterate (η iStar) (x iStar) (kHat iStar)) - 1‖ ≤ 1 / 2 := by
  intro X f A
  have hf : ConvexOn ℝ X f := convexOn_fin2_half_norm_sq X convex_fin2_box
  have hg : ConvexOn ℝ Set.univ (fun u : ℝ ↦ ⟪(1 : ℝ), u⟫_ℝ) :=
    ⟨convex_univ, fun u _ v _ p q _ _ _ ↦ by simp [RCLike.inner_apply]⟩
  let μ : ℕ → ℝ := fun i ↦ acPdhgGuessMu (1 / 2) (1 / 2) i
  have hμ : ∀ i, 0 < μ i := fun i ↦ acPdhgGuessMu_pos (by norm_num) (by norm_num) i
  have hex : ∀ i, ∃ r : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → EuclideanSpace ℝ (Fin 2)) ×
      (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ),
      r.1 0 = 0 ∧
      IsAcPdhgTraj X Set.univ f (fun u ↦ ⟪(1 : ℝ), u⟫_ℝ) A 0 (μ i)
        (acPdhgBeta (1 / 6)) r.2.2.2.1 r.2.2.2.2 r.1 r.2.1 r.2.2.1 ∧
      IsAcPdhgAdaptiveParam A (μ i) (1 / 6) 1 ((2 / 5) * μ i)
        (acPdhgBeta (1 / 6)) r.2.2.2.1 r.2.2.2.2 r.2.2.1 := fun i ↦
    (acPdhg_existsUnique_adaptive_traj isClosed_fin2_box isClosed_univ hf
      continuous_fin2_half_sq.continuousOn.lowerSemicontinuousOn hg
      (continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn A
      zero_mem_fin2_box (Set.mem_univ 0) (hμ i) (by norm_num) one_sixth_le_beta_cap_nv zero_lt_one
      le_rfl (mul_pos (by norm_num) (hμ i))).exists
  choose roll hroll using hex
  have ⟨hInit, hL⟩ := coord1_guess_init_and_L hμ (fun i ↦ (roll i).2.2.1)
  obtain ⟨iStar, kHat, _, _, hD, _, hxH, hgap, hviol, _⟩ :=
    acPdhg_guess_outer_terminates_and_complexity (D_X := 6) (D_y := 1) (ε₁ := 1 / 2) (ε₂ := 1 / 2)
      (L := 1) (fun i ↦ (hroll i).2.1) hf (fun i ↦ (hroll i).2.2) fin2_box_lc_saddle hInit
      (fun x₁ h1 x₂ h2 ↦ (norm_sub_le x₁ x₂).trans
        (by linarith [fin2_box_norm_le h1.1 h1.2, fin2_box_norm_le h2.1 h2.2]))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL
  exact ⟨fun i ↦ (2 / 5) * μ i, fun i ↦ (roll i).2.2.2.1, fun i ↦ (roll i).2.2.2.2,
    fun i ↦ (roll i).1, fun i ↦ (roll i).2.1, fun i ↦ (roll i).2.2.1, iStar, kHat,
    fin2Coord1CLM_ne_zero_nv, fin2_box_lc_saddle, fun i ↦ (hroll i).2.1, fun i ↦ (hroll i).2.2,
    hD, hxH, hgap, hviol⟩

/-- Intended-domain joint-satisfiability witness for two-block AC-ADMM and its guess-and-check
outer procedure in `EuclideanSpace ℝ (Fin 2)` with anisotropic coupling operators
`K = fin2DiagScaleCLM (1 / 2)` and `B = fin2DiagScaleCLM 2`, `b = !₂[1, 2]`, and nonzero
saddle point `(!₂[-1/2, -4/17], !₂[1/2, 16/17], !₂[1/2, 8/17])`. -/
theorem nonvacuity_acAdmm_and_guess :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let fF : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let gG : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2) * (w 0 ^ 2 + w 1 ^ 2)
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fin2DiagScaleCLM (1 / 2)
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fin2DiagScaleCLM 2
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, -4 / 17]
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 16 / 17]
    let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 8 / 17]
    ∃ (η₁ : ℕ → ℝ) (η τ : ℕ → ℕ → ℝ) (x xBar w y : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (iStar : ℕ) (kHat : ℕ → ℕ),
      K ≠ 0 ∧ B ≠ 0 ∧ IsAdmmBilinearSaddlePoint X X fF gG K B b xStar wStar yStar ∧
      (∀ i, IsAcAdmmTraj X X fF gG K B b (acAdmmGuessMu (1 / 10) (1 / 2) i)
        (acAdmmBeta (1 / 6)) (η i) (τ i) (x i) (xBar i) (w i) (y i)) ∧
      (∀ i, IsAcAdmmAdaptiveParam K (acAdmmGuessMu (1 / 10) (1 / 2) i) (1 / 6) 1 (η₁ i)
        (acAdmmBeta (1 / 6)) (η i) (τ i) (y i)) ∧
      (∀ i, IsAcAdmmStepCond K (acAdmmGuessMu (1 / 10) (1 / 2) i) (1 / 6)
        (acAdmmBeta (1 / 6)) (η i) (τ i) (y i)) ∧
      acAdmmGuessDHat (1 / 10) iStar ≤ 2 * 1 ∧
      ergodicIterate (η iStar) (x iStar) (kHat iStar) ∈ X ∧
      ergodicIterate (η iStar) (w iStar) (kHat iStar) ∈ X ∧
      fF (ergodicIterate (η iStar) (x iStar) (kHat iStar)) +
        gG (ergodicIterate (η iStar) (w iStar) (kHat iStar)) - (fF xStar + gG wStar) ≤ 1 / 2 ∧
      ‖K (ergodicIterate (η iStar) (x iStar) (kHat iStar)) -
        B (ergodicIterate (η iStar) (w iStar) (kHat iStar)) + b‖ ≤ 1 / 2 := by
  intro X fF gG K B b xStar wStar yStar
  have hf : ConvexOn ℝ X fF := convexOn_fin2_half_norm_sq X convex_fin2_box
  have hg : ConvexOn ℝ X gG := convexOn_fin2_half_norm_sq X convex_fin2_box
  have hSaddle : IsAdmmBilinearSaddlePoint X X fF gG K B b xStar wStar yStar := by
    refine ⟨⟨⟨by norm_num [xStar], by norm_num [xStar]⟩,
        ⟨by norm_num [xStar], by norm_num [xStar]⟩⟩,
      ⟨⟨by norm_num [wStar], by norm_num [wStar]⟩,
        ⟨by norm_num [wStar], by norm_num [wStar]⟩⟩, fun v ↦ ?_, fun u _ v _ ↦ ?_⟩
    · dsimp only [fF, gG, K, B, b, xStar, wStar, yStar]
      rw [fin2_inner_nv, fin2_inner_nv]
      simp only [fin2DiagScaleCLM_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
        Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · dsimp only [fF, gG, K, B, b, xStar, wStar, yStar]
      rw [fin2_inner_nv, fin2_inner_nv]
      simp only [fin2DiagScaleCLM_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
        Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (u 0 + 1 / 2), sq_nonneg (u 1 + 4 / 17),
        sq_nonneg (v 0 - 1 / 2), sq_nonneg (v 1 - 16 / 17)]
  have hB_coer : ∀ w₁ ∈ X, ∀ w₂ ∈ X, (1 : ℝ) * ‖w₁ - w₂‖ ≤ ‖B (w₁ - w₂)‖ := by
    intro w₁ _ w₂ _
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (w₁ - w₂)),
      ← Real.sqrt_sq (norm_nonneg (B (w₁ - w₂)))]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [B]
    rw [fin2DiagScaleCLM_apply, fin2_norm_sq_nv, fin2_norm_sq_nv]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg ((w₁ - w₂) 1)]
  let μ : ℕ → ℝ := fun i ↦ acAdmmGuessMu (1 / 10) (1 / 2) i
  have hμ : ∀ i, 0 < μ i := fun i ↦ acAdmmGuessMu_pos (by norm_num) (by norm_num) i
  have hex : ∀ i, ∃ t : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → EuclideanSpace ℝ (Fin 2)) ×
      (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → EuclideanSpace ℝ (Fin 2)),
      t.1 0 = 0 ∧
      IsAcAdmmTraj X X fF gG K B b (μ i) (acAdmmBeta (1 / 6))
        (adaptiveEta (μ i) (1 / 6) 1 ((2 / 5) * μ i) (acAdmmEstSeq K (μ i) t.2.2.2))
        (adaptiveTau (μ i) (1 / 6) 1 ((2 / 5) * μ i) (acAdmmEstSeq K (μ i) t.2.2.2))
        t.1 t.2.1 t.2.2.1 t.2.2.2 := fun i ↦
    (acAdmm_existsUnique_adaptive_rollout (m := 1) isClosed_fin2_box isClosed_fin2_box
      ⟨0, zero_mem_fin2_box⟩ hf continuous_fin2_half_sq.continuousOn.lowerSemicontinuousOn hg
      continuous_fin2_half_sq.continuousOn.lowerSemicontinuousOn K B b zero_lt_one hB_coer
      (hμ i) (by norm_num) zero_lt_one le_rfl (mul_pos (by norm_num) (hμ i))
      zero_mem_fin2_box).exists
  choose traj htraj using hex
  let η : ℕ → ℕ → ℝ := fun i ↦
    adaptiveEta (μ i) (1 / 6) 1 ((2 / 5) * μ i) (acAdmmEstSeq K (μ i) (traj i).2.2.2)
  let τ : ℕ → ℕ → ℝ := fun i ↦
    adaptiveTau (μ i) (1 / 6) 1 ((2 / 5) * μ i) (acAdmmEstSeq K (μ i) (traj i).2.2.2)
  have hAdapt : ∀ i, IsAcAdmmAdaptiveParam K (μ i) (1 / 6) 1 ((2 / 5) * μ i)
      (acAdmmBeta (1 / 6)) (η i) (τ i) (traj i).2.2.2 := fun i ↦
    ⟨hμ i, by norm_num, one_sixth_le_beta_cap_nv, zero_lt_one, le_rfl,
      mul_pos (by norm_num) (hμ i), acAdmmBeta_one _,
      fun t ht ↦ acAdmmBeta_of_two_le _ ht, rfl, rfl⟩
  have ⟨hInit, hL⟩ := diagScaleHalf_guess_init_and_L hμ (fun i ↦ (traj i).2.2.2)
  have hyStar_ge : (1 / 10 : ℝ) ≤ ‖yStar‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), Real.le_sqrt (by norm_num) (sq_nonneg _)]
    dsimp only [yStar]; rw [fin2_norm_sq_nv]; norm_num
  have hyStar_le : ‖yStar‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    dsimp only [yStar]; rw [fin2_norm_sq_nv]; norm_num
  obtain ⟨iStar, kHat, _, _, hD, _, hxH, hwH, hgap, hviol, _⟩ :=
    acAdmm_guess_outer_terminates_and_complexity (D_X := 6) (D_y := 1) (ε₁ := 1 / 2) (ε₂ := 1 / 2)
      (L := 1) hf hg (fun i ↦ (htraj i).2) hAdapt hSaddle hInit
      (fun x₁ h1 x₂ h2 ↦ (norm_sub_le x₁ x₂).trans
        (by linarith [fin2_box_norm_le h1.1 h1.2, fin2_box_norm_le h2.1 h2.2]))
      (by norm_num) hyStar_ge hyStar_le (by norm_num) (by norm_num) hL
  exact ⟨fun i ↦ (2 / 5) * μ i, η, τ, fun i ↦ (traj i).1, fun i ↦ (traj i).2.1,
    fun i ↦ (traj i).2.2.1, fun i ↦ (traj i).2.2.2, iStar, kHat,
    fin2DiagScaleCLM_ne_zero_nv (1 / 2), fin2DiagScaleCLM_ne_zero_nv 2, hSaddle,
    fun i ↦ (htraj i).2, hAdapt, fun i ↦ acAdmm_adaptive_satisfies_stepCond (hAdapt i),
    hD, hxH, hwH, hgap, hviol⟩

/-- Intended-domain joint-satisfiability witness for AC-APDHG in `EuclideanSpace ℝ (Fin 2)` on
both a smooth bilinear saddle-point problem with `A = fin2DiagScaleCLM 2` (invoking
`acApdhg_bounded_complexity`) and a smooth linearly constrained problem with rectangular
`A = fin2Coord1CLM` (invoking `acApdhg_linear_constrained_adaptive_bounds`), each with positive
curvature `Lf = 1` and nonzero saddle-point multipliers. -/
theorem nonvacuity_acApdhg_bilinear_and_linearConstrained :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
    let fB : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2) + x 0
    let gradfB : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0 + 1, x 1]
    let gB : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2)
    let A_B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fin2DiagScaleCLM 2
    let fL : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let gradfL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0, x 1]
    let A_L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fin2Coord1CLM
    (∃ (x xBar xTilde y : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ),
      1 ≤ k ∧ A_B ≠ 0 ∧ IsSmoothConvexOn X 1 fB gradfB ∧
      IsBilinearSaddlePoint X X fB gB A_B (!₂[-1 / 2, 0], !₂[-1 / 2, 0]) ∧
      (let M := acApdhgCombinedEst fB gradfB A_B (1 / 9) xTilde y
        let η := adaptiveEta (1 / 9) (1 / 6) 1 (1 / 10) M
        let τ := adaptiveTau (1 / 9) (1 / 6) 1 (1 / 10) M
        let τT := adaptiveTauTilde (1 / 9) (1 / 6) 1 (1 / 10) M
        IsAcApdhgTraj X X gradfB gB A_B 0 (1 / 9) (acApdhgBeta (1 / 6)) η τ τT x xBar xTilde y ∧
        IsAcApdhgStepCond fB gradfB A_B (1 / 9) (1 / 6) (acApdhgBeta (1 / 6)) η τ τT xTilde y ∧
        ergodicIterate η x k ∈ X ∧ ergodicIterate η y k ∈ X ∧
        ∀ z ∈ X ×ˢ X, primalDualGap fB gB A_B (ergodicIterate η x k, ergodicIterate η y k) z ≤ 1)) ∧
    (∃ (x xBar xTilde : ℕ → EuclideanSpace ℝ (Fin 2)) (y : ℕ → ℝ),
      A_L ≠ 0 ∧ IsSmoothConvexOn X 1 fL gradfL ∧
      IsLinearConstrainedSaddlePoint X fL A_L 1 (!₂[0, 1]) (-1) ∧
      let M := acApdhgCombinedEst fL gradfL A_L (1 / 4) xTilde y
      let η := adaptiveEta (1 / 4) (1 / 6) 1 (1 / 10) M
      let τ := adaptiveTau (1 / 4) (1 / 6) 1 (1 / 10) M
      let τT := adaptiveTauTilde (1 / 4) (1 / 6) 1 (1 / 10) M
      IsAcApdhgTraj X Set.univ gradfL (fun u ↦ ⟪(1 : ℝ), u⟫_ℝ) A_L 0 (1 / 4)
        (acApdhgBeta (1 / 6)) η τ τT x xBar xTilde y ∧
      IsAcApdhgStepCond fL gradfL A_L (1 / 4) (1 / 6) (acApdhgBeta (1 / 6)) η τ τT xTilde y ∧
      fL (ergodicIterate η x 2) - fL (!₂[0, 1]) ≤
        (12 * acApdhgMaxEst fL gradfL A_L (1 / 4) (1 / 6) (1 / 10) xTilde y 2 /
            (6 * 2 + 1 * 2 * (2 - 3))) *
          max (‖x 0 - !₂[0, 1]‖ ^ 2 / (1 / 6) +
            (5 * η 2 * localOpNormEst A_L (y 0) (y 1) ^ 2 / (2 * (1 / 4)) +
              5 * η 2 * localSmoothEst fL gradfL xTilde 1 / 2 - η 2 / (1 / 10)) *
                ‖x 1 - x 0‖ ^ 2) 0) := by
  intro X fB gradfB gB A_B fL gradfL A_L
  have hSB : IsSmoothConvexOn X 1 fB gradfB := by
    simpa [fB, gradfB, one_mul, zero_mul, add_zero] using
      isSmoothConvexOn_fin2_quad_linear X convex_fin2_box 1 0
  have hSL : IsSmoothConvexOn X 1 fL gradfL := by
    simpa [fL, gradfL, zero_mul, add_zero] using
      isSmoothConvexOn_fin2_quad_linear X convex_fin2_box 0 0
  have hgB : ConvexOn ℝ X gB := convexOn_fin2_half_norm_sq X convex_fin2_box
  constructor
  · obtain ⟨x, xBar, xTilde, y, hx0, hTraj⟩ :=
      acApdhg_exists_adaptive_traj (A := A_B) (μ_d := (1 / 9 : ℝ)) (β₀ := (1 / 6 : ℝ)) (α := 1)
        (η₁ := (1 / 10 : ℝ)) isClosed_fin2_box hSB isClosed_fin2_box hgB
        continuous_fin2_half_sq.continuousOn.lowerSemicontinuousOn zero_mem_fin2_box
        zero_mem_fin2_box (by norm_num) (by norm_num) zero_lt_one le_rfl (by norm_num)
    have hxT := adaptive_xTilde_mem_of_smooth (μ_d := (1 / 9 : ℝ)) (β₀ := (1 / 6 : ℝ)) (α := 1)
      (η₁ := (1 / 10 : ℝ)) hSB A_B (by norm_num) (by norm_num) zero_lt_one le_rfl (by norm_num)
      hTraj.x_mem hTraj.2.2.1 (fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.2.1)
    have hStep := acApdhg_adaptive_satisfies_stepCond (μ_d := (1 / 9 : ℝ)) (β₀ := (1 / 6 : ℝ))
      (α := 1) (η₁ := (1 / 10 : ℝ)) hSB A_B (by norm_num) (by norm_num) one_sixth_le_beta_cap_nv
      zero_lt_one le_rfl (by norm_num) hxT y
    set T : ℝ := Real.sqrt (24 * (1 / (1 / 6 : ℝ) + 5 / 8) / 1) *
      (Real.sqrt ((3 : ℝ) ^ 2 / (4 * (1 - 1 / 6) * (1 / 10) * 1)) +
        Real.sqrt (1 * (3 : ℝ) ^ 2 / 1) + ‖A_B‖ * 3 * 3 / 1)
    have hμ_eq : (1 : ℝ) / (3 : ℝ) ^ 2 = 1 / 9 := by norm_num
    obtain ⟨hxH, hyH, hgap⟩ := acApdhg_bounded_complexity (x := x) (xBar := xBar)
      (xTilde := xTilde) (y := y) (yTilde₀ := 0) hSB hgB (by norm_num)
      one_sixth_le_beta_cap_nv zero_lt_one le_rfl (by norm_num) (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) < 3) zero_lt_one
      (fun u hu ↦ by rw [hx0, sub_zero]; exact fin2_box_norm_sq_le hu.1 hu.2)
      (fun v hv ↦ by rw [sub_zero]; exact fin2_box_norm_sq_le hv.1 hv.2)
      (by simpa only [hμ_eq] using hTraj) (le_max_left 1 ⌈T⌉₊)
      ((Nat.le_ceil T).trans (Nat.cast_le.2 (le_max_right 1 ⌈T⌉₊)))
    rw [hμ_eq] at hxH hyH hgap
    exact ⟨x, xBar, xTilde, y, max 1 ⌈T⌉₊, le_max_left 1 ⌈T⌉₊, fin2DiagScaleCLM_ne_zero_nv 2, hSB,
      fin2_box_bilinear_saddle, hTraj, hStep, hxH, hyH, hgap⟩
  · have hgL : ConvexOn ℝ Set.univ (fun u : ℝ ↦ ⟪(1 : ℝ), u⟫_ℝ) :=
      ⟨convex_univ, fun u _ v _ p q _ _ _ ↦ by simp [RCLike.inner_apply]⟩
    obtain ⟨x, xBar, xTilde, y, _, hTraj⟩ :=
      acApdhg_exists_adaptive_traj (A := A_L) (μ_d := (1 / 4 : ℝ)) (β₀ := (1 / 6 : ℝ)) (α := 1)
        (η₁ := (1 / 10 : ℝ)) isClosed_fin2_box hSL isClosed_univ hgL
        (continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn
        zero_mem_fin2_box (Set.mem_univ 0) (by norm_num) (by norm_num) zero_lt_one le_rfl
        (by norm_num)
    have hxT := adaptive_xTilde_mem_of_smooth (μ_d := (1 / 4 : ℝ)) (β₀ := (1 / 6 : ℝ)) (α := 1)
      (η₁ := (1 / 10 : ℝ)) hSL A_L (by norm_num) (by norm_num) zero_lt_one le_rfl (by norm_num)
      hTraj.x_mem hTraj.2.2.1 (fun t ht ↦ (hTraj.2.2.2.2.2 t ht).2.2.1)
    have hStep := acApdhg_adaptive_satisfies_stepCond (μ_d := (1 / 4 : ℝ)) (β₀ := (1 / 6 : ℝ))
      (α := 1) (η₁ := (1 / 10 : ℝ)) hSL A_L (by norm_num) (by norm_num) one_sixth_le_beta_cap_nv
      zero_lt_one le_rfl (by norm_num) hxT y
    exact ⟨x, xBar, xTilde, y, fin2Coord1CLM_ne_zero_nv, hSL, fin2_box_lc_saddle, hTraj, hStep,
      (acApdhg_linear_constrained_adaptive_bounds hSL fin2_box_lc_saddle (by norm_num) (by norm_num)
        one_sixth_le_beta_cap_nv zero_lt_one le_rfl (by norm_num) hTraj (by norm_num : 1 ≤ 2)).1⟩

end NonVacuity

end Papers.arxiv_2410_01979
