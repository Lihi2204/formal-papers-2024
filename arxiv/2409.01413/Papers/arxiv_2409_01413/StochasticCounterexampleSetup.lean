module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.DriftTheoremSetup
public import Papers.arxiv_2409_01413.TwoStageBernoulliSpace

/-!
# Counterexample Objective, Schedule, and Adapted Process

Defines the smooth bounded objective `ceObj`, the excursion block schedule (`blockWindows`,
`blockLen`, `blockStart`), and the adapted `1`-sparse two-stage stochastic process (`ceX`,
`ceG`, `ceDelta`, `ceI`, `ceF0`, `ceFs`, `ceAcc`) used by `StochasticCounterexampleDyn` and
`StochasticCounterexample` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal ENNReal Papers.arxiv_2409_01413

section Objective

/-- Two-dimensional Euclidean vector with coordinates `a` and `b`. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

/-- First coordinate of `vec2 a b`. -/
lemma vec2_ofLp_zero (a b : ℝ) : (vec2 a b).ofLp 0 = a := by rfl

/-- Second coordinate of `vec2 a b`. -/
lemma vec2_ofLp_one (a b : ℝ) : (vec2 a b).ofLp 1 = b := by rfl

/-- Euclidean norm of `vec2 a 0`. -/
lemma norm_vec2_zero (a : ℝ) : ‖vec2 a 0‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [vec2_ofLp_zero, vec2_ofLp_one, Real.sqrt_sq_eq_abs]

/-- Inner product of `vec2 a 0` with `v`. -/
lemma inner_vec2_zero (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪vec2 a 0, v⟫_ℝ = a * v.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2_ofLp_zero, vec2_ofLp_one, mul_comm]

/-- Smooth bounded counterexample objective `(1 / 2) * sin (u 0)`. -/
noncomputable def ceObj (u : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * Real.sin (u.ofLp 0)

/-- Evaluation formula for `ceObj`. -/
lemma ceObj_apply (u : EuclideanSpace ℝ (Fin 2)) :
    ceObj u = (1 / 2 : ℝ) * Real.sin (u.ofLp 0) := by rfl

private lemma hasGradientAt_ceObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ceObj (vec2 ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsin : HasFDerivAt (Real.sin ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
      (Real.cos (x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    (Real.hasDerivAt_sin (x.ofLp 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h2 : HasFDerivAt ceObj
      (((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    convert hsin.const_mul (1 / 2 : ℝ) using 1
    · ext v; simp [ceObj]
    · rw [smul_smul]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (vec2 ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) 0) = ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
    ext v; simp [inner_vec2_zero]
  rwa [hdual]

/-- Exact gradient formula for `ceObj`. -/
lemma gradient_ceObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ceObj x = vec2 ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) 0 :=
  (hasGradientAt_ceObj x).gradient

private lemma scalar_sin_taylor_aux (a b s : ℝ) (hs : |s| ≤ 1) :
    s * ((1 / 2 : ℝ) * Real.sin b - (1 / 2 : ℝ) * Real.sin a -
      (1 / 2 : ℝ) * Real.cos a * (b - a)) ≤ (1 / 4 : ℝ) * (b - a) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.sin t
  let c : ℝ := (1 / 2 : ℝ) * Real.cos a
  let φ : ℝ → ℝ := fun t ↦ s * (g t - g a - c * (t - a)) - (1 / 4 : ℝ) * (t - a) ^ 2
  have hcos : ∀ t : ℝ, |s * ((1 / 2 : ℝ) * Real.cos t - c)| ≤ (1 / 2 : ℝ) * |t - a| := by
    intro t
    have hl := Real.lipschitzWith_cos.dist_le_mul t a
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hl
    rw [abs_mul]
    calc |s| * |(1 / 2 : ℝ) * Real.cos t - c|
        ≤ 1 * ((1 / 2 : ℝ) * |Real.cos t - Real.cos a|) := by
          refine mul_le_mul hs ?_ (abs_nonneg _) zero_le_one
          rw [show (1 / 2 : ℝ) * Real.cos t - c = (1 / 2 : ℝ) * (Real.cos t - Real.cos a) by
            dsimp [c]; ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * |t - a| := by linarith
  have hd : ∀ t : ℝ, HasDerivAt φ
      (s * ((1 / 2 : ℝ) * Real.cos t - c) - (1 / 2 : ℝ) * (t - a)) t := by
    intro t
    have h1 := ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).sub_const (g a)
    have h2 := ((hasDerivAt_id' t).sub_const a).const_mul c
    have h3 := (((hasDerivAt_id' t).sub_const a).pow 2).const_mul (1 / 4 : ℝ)
    have h4 := ((h1.fun_sub h2).const_mul s).fun_sub h3
    convert h4 using 1
    dsimp [c]; ring
  have hCont : Continuous φ := by continuity
  have hφa : φ a = 0 := by simp [φ]
  suffices φ b ≤ φ a by dsimp [φ, g, c] at this; linarith
  rcases le_total a b with hab | hba
  · refine antitoneOn_of_deriv_nonpos (convex_Ici a) hCont.continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_) le_rfl hab hab
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have hct := (abs_le.mp (hcos t)).2
    rw [abs_of_pos (sub_pos.mpr ht)] at hct; linarith
  · refine monotoneOn_of_deriv_nonneg (convex_Iic a) hCont.continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_) hba le_rfl hba
    rw [interior_Iic] at ht
    rw [(hd t).deriv]
    have hct := (abs_le.mp (hcos t)).1
    rw [abs_of_neg (sub_neg.mpr ht)] at hct; linarith

/-- Quadratic first-order Taylor remainder bound for `ceObj`. -/
lemma ceObj_taylor_bound (x y : EuclideanSpace ℝ (Fin 2)) :
    |ceObj y - ceObj x - ⟪gradient ceObj x, y - x⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [gradient_ceObj, inner_vec2_zero]
  have hcoord : (y.ofLp 0 - x.ofLp 0) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hle : |y.ofLp 0 - x.ofLp 0| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (y.ofLp 0 - x.ofLp 0)]) hle
  have hb : |(1 / 2 : ℝ) * Real.sin (y.ofLp 0) - (1 / 2 : ℝ) * Real.sin (x.ofLp 0) -
      (1 / 2 : ℝ) * Real.cos (x.ofLp 0) * (y.ofLp 0 - x.ofLp 0)| ≤
      (1 / 4 : ℝ) * (y.ofLp 0 - x.ofLp 0) ^ 2 := by
    rw [abs_le]
    exact ⟨by linarith [scalar_sin_taylor_aux (x.ofLp 0) (y.ofLp 0) (-1) (by norm_num)],
      by linarith [scalar_sin_taylor_aux (x.ofLp 0) (y.ofLp 0) 1 (by norm_num)]⟩
  calc |ceObj y - ceObj x - (1 / 2 : ℝ) * Real.cos (x.ofLp 0) * (y - x).ofLp 0|
      = |(1 / 2 : ℝ) * Real.sin (y.ofLp 0) - (1 / 2 : ℝ) * Real.sin (x.ofLp 0) -
          (1 / 2 : ℝ) * Real.cos (x.ofLp 0) * (y.ofLp 0 - x.ofLp 0)| := rfl
    _ ≤ (1 / 4 : ℝ) * (y.ofLp 0 - x.ofLp 0) ^ 2 := hb
    _ ≤ (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by gcongr

private lemma norm_grad_ceObj_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient ceObj y - gradient ceObj x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ := by
  have hdiff : gradient ceObj y - gradient ceObj x =
      vec2 ((1 / 2 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0))) 0 := by
    ext i; fin_cases i <;> simp [gradient_ceObj, vec2_ofLp_zero, vec2_ofLp_one]; ring
  rw [hdiff, norm_vec2_zero, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hl := Real.lipschitzWith_cos.dist_le_mul (y.ofLp 0) (x.ofLp 0)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hl
  have hle : |y.ofLp 0 - x.ofLp 0| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
  linarith

/-- First-order accuracy of the exact gradient of `ceObj`. -/
lemma isFirstOrderAccurate_ceObj_grad (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsFirstOrderAccurate (1 / 2 : ℝ) 1 δ ceObj x (gradient ceObj x) := by
  rw [isFirstOrderAccurate_iff]
  intro y hy
  refine ⟨by linarith [norm_grad_ceObj_sub_le x y], ?_⟩
  have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ * (2 * δ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  linarith [ceObj_taylor_bound x y]

/-- `ceObj` satisfies `HasBoundedSmoothTrajectory` with Lipschitz constant `1` on any sequence. -/
lemma hasBoundedSmoothTrajectory_ceObj {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) :
    HasBoundedSmoothTrajectory 1 ceObj X 1 := by
  rw [hasBoundedSmoothTrajectory_def]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (Real.continuous_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  · have hgrad : gradient ceObj = fun u ↦ vec2 ((1 / 2 : ℝ) * Real.cos (u.ofLp 0)) 0 := by
      ext u i; fin_cases i <;> simp [gradient_ceObj, vec2_ofLp_zero, vec2_ofLp_one]
    rw [hgrad]
    have hcont : Continuous (fun r : ℝ ↦ vec2 ((1 / 2 : ℝ) * r) 0) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> [exact continuous_const.mul continuous_id; exact continuous_const]
    exact hcont.comp (Real.continuous_cos.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  · refine ⟨1 / 2, fun x _ ↦ ?_⟩
    rw [ceObj, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [Real.abs_sin_le_one (x.ofLp 0)]
  · intro y _; rw [gradient_ceObj]; exact hasGradientAt_ceObj y
  · have hLip : LipschitzWith (1 : ℝ≥0) ceObj := by
      refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      have hl := Real.lipschitzWith_sin.dist_le_mul (y.ofLp 0) (x.ofLp 0)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hl
      have hle : |y.ofLp 0 - x.ofLp 0| ≤ dist y x := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
      calc |(1 / 2 : ℝ) * Real.sin (y.ofLp 0) - (1 / 2 : ℝ) * Real.sin (x.ofLp 0)|
          = (1 / 2 : ℝ) * |Real.sin (y.ofLp 0) - Real.sin (x.ofLp 0)| := by
            rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← abs_mul]; ring_nf
        _ ≤ (1 / 2 : ℝ) * |y.ofLp 0 - x.ofLp 0| := by linarith
        _ ≤ dist y x := by linarith [dist_nonneg (x := y) (y := x)]
    simpa [Real.toNNReal_one] using hLip.lipschitzOnWith (s := iterateNeighborhood X 1)
  · have hLipG : LipschitzWith (1 : ℝ≥0) (gradient ceObj) := by
      refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      linarith [norm_grad_ceObj_sub_le x y, norm_nonneg (y - x),
        norm_sub_rev (gradient ceObj y) (gradient ceObj x)]
    simpa [Real.toNNReal_one] using hLipG.lipschitzOnWith (s := iterateNeighborhood X 1)

end Objective

section ScheduleAndProcess

/-- Number of 7-step excursion windows inside block `m`. -/
def blockWindows (R₀ m : ℕ) : ℕ := R₀ * (m + 1)

/-- Unfolding of `blockWindows`. -/
lemma blockWindows_def (R₀ m : ℕ) : blockWindows R₀ m = R₀ * (m + 1) := by rfl

/-- Length in iterations of excursion block `m`. -/
def blockLen (R₀ m : ℕ) : ℕ := 1 + 7 * blockWindows R₀ m

/-- Unfolding of `blockLen`. -/
lemma blockLen_def (R₀ m : ℕ) : blockLen R₀ m = 1 + 7 * blockWindows R₀ m := by rfl

/-- Start iteration index of excursion block `m`. -/
def blockStart (R₀ : ℕ) : ℕ → ℕ
  | 0 => blockLen R₀ 0 + 10
  | m + 1 => blockStart R₀ m + blockLen R₀ m + (blockLen R₀ (m + 1) + 10)

/-- Start iteration of block `0`. -/
lemma blockStart_zero (R₀ : ℕ) : blockStart R₀ 0 = blockLen R₀ 0 + 10 := by rfl

/-- Recurrence for the start iteration of block `m + 1`. -/
lemma blockStart_succ (R₀ m : ℕ) :
    blockStart R₀ (m + 1) = blockStart R₀ m + blockLen R₀ m + (blockLen R₀ (m + 1) + 10) := by rfl

/-- Strict separation between consecutive excursion blocks. -/
lemma blockStart_lt_succ (R₀ m : ℕ) : blockStart R₀ m + blockLen R₀ m < blockStart R₀ (m + 1) := by
  simp only [blockStart]; omega

/-- Strict monotonicity of the block start schedule. -/
lemma blockStart_strictMono (R₀ : ℕ) : StrictMono (blockStart R₀) :=
  strictMono_nat_of_lt_succ fun m ↦ by have := blockStart_lt_succ R₀ m; omega

/-- No block starts strictly before `blockStart R₀ 0`. -/
lemma not_exists_blockStart_lt (R₀ k : ℕ) (hk : k < blockStart R₀ 0) :
    ¬ ∃ m, k = blockStart R₀ m := by
  rintro ⟨m, rfl⟩
  exact absurd ((blockStart_strictMono R₀).monotone (Nat.zero_le m)) (not_le.mpr hk)

/-- No block starts strictly between `blockStart R₀ m` and `blockStart R₀ (m + 1)`. -/
lemma not_exists_blockStart_between (R₀ m j : ℕ)
    (hj1 : blockStart R₀ m < j) (hj2 : j < blockStart R₀ (m + 1)) :
    ¬ ∃ m', j = blockStart R₀ m' := by
  rintro ⟨m', rfl⟩
  rcases le_or_gt m' m with hm' | hm'
  · exact absurd ((blockStart_strictMono R₀).monotone hm') (not_le.mpr hj1)
  · exact absurd ((blockStart_strictMono R₀).monotone (Nat.succ_le_of_lt hm')) (not_le.mpr hj2)

private noncomputable def ceSupportAt (R₀ k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : Finset (Fin 2) :=
  @ite (Finset (Fin 2)) (x = 0 ∧ ¬ ∃ m, k = blockStart R₀ m) (Classical.propDecidable _) {1} {0}

private noncomputable def ceGradAt (k : ℕ) (ω : ℕ → Bool) (S : Finset (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if S = {1} then vec2 (1 / 2) 0
  else if ω (2 * k) = true then gradient ceObj x
  else if -x.ofLp 0 = 0 then 0
  else if d / 2 ≤ -x.ofLp 0 ∧ -x.ofLp 0 ≤ d then vec2 (-2 * -x.ofLp 0) 0
  else if 2 * d ≤ -x.ofLp 0 ∧ -x.ofLp 0 < 3 * d then vec2 (-2 * d) 0
  else if 3 * d ≤ -x.ofLp 0 then gradient ceObj x else 0

private noncomputable def ceF0At (k : ℕ) (ω : ℕ → Bool) (S : Finset (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  if S = {0} ∧ ω (2 * k) = false ∧ ω (2 * k + 1) = false ∧
      ((d / 2 ≤ -x.ofLp 0 ∧ -x.ofLp 0 ≤ d) ∨ (2 * d ≤ -x.ofLp 0 ∧ -x.ofLp 0 < 3 * d)) then 1
  else ceObj x

private noncomputable def ceFsAt (k : ℕ) (ω : ℕ → Bool) (S : Finset (Fin 2))
    (x xHat : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  if S = {0} ∧ ω (2 * k) = false ∧ ω (2 * k + 1) = false ∧
      ((d / 2 ≤ -x.ofLp 0 ∧ -x.ofLp 0 ≤ d) ∨ (2 * d ≤ -x.ofLp 0 ∧ -x.ofLp 0 < 3 * d)) then 0
  else ceObj xHat

private noncomputable def ceAccAt (d : ℝ) (S : Finset (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2)) (f0 fs : ℝ) : Bool :=
  @decide (IsAcceptedLiteral (3 / 4) 1 d S g f0 fs) (Classical.propDecidable _)

private lemma ceAccAt_eq_true_iff (d : ℝ) (S : Finset (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2)) (f0 fs : ℝ) :
    ceAccAt d S g f0 fs = true ↔ IsAcceptedLiteral (3 / 4) 1 d S g f0 fs :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private noncomputable def ceStep (R₀ k : ℕ) (ω : ℕ → Bool)
    (st : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  let S := ceSupportAt R₀ k st.1
  let g := ceGradAt k ω S st.1 st.2
  let xHat := subspaceClippedTrialPoint (1 / 2) st.2 S st.1 g
  let f0 := ceF0At k ω S st.1 st.2
  let fs := ceFsAt k ω S st.1 xHat st.2
  let acc := ceAccAt st.2 S g f0 fs
  (nextIterate st.1 xHat acc, nextRadius 2 1 st.2 acc)

private noncomputable def ceState (R₀ : ℕ) : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0, _ => (0, 1 / 2)
  | k + 1, ω => ceStep R₀ k ω (ceState R₀ k ω)

/-- Counterexample iterate sequence `X k ω`. -/
noncomputable def ceX (R₀ k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  (ceState R₀ k ω).1

/-- Counterexample trust-region radius sequence `Δ k ω`. -/
noncomputable def ceDelta (R₀ k : ℕ) (ω : ℕ → Bool) : ℝ := (ceState R₀ k ω).2

/-- Counterexample active support sequence `I k ω`. -/
noncomputable def ceI (R₀ k : ℕ) (ω : ℕ → Bool) : Finset (Fin 2) :=
  ceSupportAt R₀ k (ceX R₀ k ω)

/-- Counterexample stochastic gradient estimate sequence `G k ω`. -/
noncomputable def ceG (R₀ k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  ceGradAt k ω (ceI R₀ k ω) (ceX R₀ k ω) (ceDelta R₀ k ω)

/-- Counterexample initial function estimate sequence `F0 k ω`. -/
noncomputable def ceF0 (R₀ k : ℕ) (ω : ℕ → Bool) : ℝ :=
  ceF0At k ω (ceI R₀ k ω) (ceX R₀ k ω) (ceDelta R₀ k ω)

/-- Counterexample trial function estimate sequence `Fs k ω`. -/
noncomputable def ceFs (R₀ k : ℕ) (ω : ℕ → Bool) : ℝ :=
  let xHat := subspaceClippedTrialPoint (1 / 2) (ceDelta R₀ k ω) (ceI R₀ k ω)
    (ceX R₀ k ω) (ceG R₀ k ω)
  ceFsAt k ω (ceI R₀ k ω) (ceX R₀ k ω) xHat (ceDelta R₀ k ω)

/-- Counterexample literal acceptance flag sequence `Acc k ω`. -/
noncomputable def ceAcc (R₀ k : ℕ) (ω : ℕ → Bool) : Bool :=
  ceAccAt (ceDelta R₀ k ω) (ceI R₀ k ω) (ceG R₀ k ω) (ceF0 R₀ k ω) (ceFs R₀ k ω)

/-- Initial iterate `ceX R₀ 0 ω = 0`. -/
lemma ceX_zero (R₀ : ℕ) (ω : ℕ → Bool) : ceX R₀ 0 ω = 0 := by rfl

/-- Initial trust-region radius `ceDelta R₀ 0 ω = 1 / 2`. -/
lemma ceDelta_zero (R₀ : ℕ) (ω : ℕ → Bool) : ceDelta R₀ 0 ω = 1 / 2 := by rfl

/-- Step recurrence for `ceX`. -/
lemma ceX_succ (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceX R₀ (k + 1) ω = nextIterate (ceX R₀ k ω) (subspaceClippedTrialPoint (1 / 2)
      (ceDelta R₀ k ω) (ceI R₀ k ω) (ceX R₀ k ω) (ceG R₀ k ω)) (ceAcc R₀ k ω) := by rfl

/-- Step recurrence for `ceDelta`. -/
lemma ceDelta_succ (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceDelta R₀ (k + 1) ω = nextRadius 2 1 (ceDelta R₀ k ω) (ceAcc R₀ k ω) := by rfl

/-- Unfolding of `ceI`. -/
lemma ceI_def (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceI R₀ k ω = @ite (Finset (Fin 2)) (ceX R₀ k ω = 0 ∧ ¬ ∃ m, k = blockStart R₀ m)
      (Classical.propDecidable _) {1} {0} := by rfl

/-- Unfolding of `ceG`. -/
lemma ceG_def (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceG R₀ k ω =
      if ceI R₀ k ω = {1} then vec2 (1 / 2) 0
      else if ω (2 * k) = true then gradient ceObj (ceX R₀ k ω)
      else if -(ceX R₀ k ω).ofLp 0 = 0 then 0
      else if ceDelta R₀ k ω / 2 ≤ -(ceX R₀ k ω).ofLp 0 ∧
          -(ceX R₀ k ω).ofLp 0 ≤ ceDelta R₀ k ω then vec2 (-2 * -(ceX R₀ k ω).ofLp 0) 0
      else if 2 * ceDelta R₀ k ω ≤ -(ceX R₀ k ω).ofLp 0 ∧
          -(ceX R₀ k ω).ofLp 0 < 3 * ceDelta R₀ k ω then vec2 (-2 * ceDelta R₀ k ω) 0
      else if 3 * ceDelta R₀ k ω ≤ -(ceX R₀ k ω).ofLp 0 then gradient ceObj (ceX R₀ k ω)
      else 0 := by rfl

/-- Unfolding of `ceF0`. -/
lemma ceF0_def (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceF0 R₀ k ω =
      if ceI R₀ k ω = {0} ∧ ω (2 * k) = false ∧ ω (2 * k + 1) = false ∧
          ((ceDelta R₀ k ω / 2 ≤ -(ceX R₀ k ω).ofLp 0 ∧
              -(ceX R₀ k ω).ofLp 0 ≤ ceDelta R₀ k ω) ∨
            (2 * ceDelta R₀ k ω ≤ -(ceX R₀ k ω).ofLp 0 ∧
              -(ceX R₀ k ω).ofLp 0 < 3 * ceDelta R₀ k ω)) then 1
      else ceObj (ceX R₀ k ω) := by rfl

/-- Unfolding of `ceFs`. -/
lemma ceFs_def (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceFs R₀ k ω =
      if ceI R₀ k ω = {0} ∧ ω (2 * k) = false ∧ ω (2 * k + 1) = false ∧
          ((ceDelta R₀ k ω / 2 ≤ -(ceX R₀ k ω).ofLp 0 ∧
              -(ceX R₀ k ω).ofLp 0 ≤ ceDelta R₀ k ω) ∨
            (2 * ceDelta R₀ k ω ≤ -(ceX R₀ k ω).ofLp 0 ∧
              -(ceX R₀ k ω).ofLp 0 < 3 * ceDelta R₀ k ω)) then 0
      else ceObj (subspaceClippedTrialPoint (1 / 2) (ceDelta R₀ k ω) (ceI R₀ k ω)
        (ceX R₀ k ω) (ceG R₀ k ω)) := by rfl

/-- Acceptance characterization of `ceAcc`. -/
lemma ceAcc_eq_true_iff (R₀ k : ℕ) (ω : ℕ → Bool) :
    ceAcc R₀ k ω = true ↔ IsAcceptedLiteral (3 / 4) 1 (ceDelta R₀ k ω) (ceI R₀ k ω)
      (ceG R₀ k ω) (ceF0 R₀ k ω) (ceFs R₀ k ω) :=
  by exact ceAccAt_eq_true_iff _ _ _ _ _

private lemma ceState_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k, ω₁ j = ω₂ j) : ceState R₀ k ω₁ = ceState R₀ k ω₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih fun j hj ↦ h j (by omega)
    have h2k : ω₁ (2 * k) = ω₂ (2 * k) := h (2 * k) (by omega)
    have h2k1 : ω₁ (2 * k + 1) = ω₂ (2 * k + 1) := h (2 * k + 1) (by omega)
    dsimp only [ceState, ceStep]
    rw [hk]
    have hg : ceGradAt k ω₁ (ceSupportAt R₀ k (ceState R₀ k ω₂).1) (ceState R₀ k ω₂).1
        (ceState R₀ k ω₂).2 = ceGradAt k ω₂ (ceSupportAt R₀ k (ceState R₀ k ω₂).1)
        (ceState R₀ k ω₂).1 (ceState R₀ k ω₂).2 := by simp only [ceGradAt, h2k]
    have hf0 : ceF0At k ω₁ (ceSupportAt R₀ k (ceState R₀ k ω₂).1) (ceState R₀ k ω₂).1
        (ceState R₀ k ω₂).2 = ceF0At k ω₂ (ceSupportAt R₀ k (ceState R₀ k ω₂).1)
        (ceState R₀ k ω₂).1 (ceState R₀ k ω₂).2 := by simp only [ceF0At, h2k, h2k1]
    have hfs : ∀ xHat, ceFsAt k ω₁ (ceSupportAt R₀ k (ceState R₀ k ω₂).1) (ceState R₀ k ω₂).1
        xHat (ceState R₀ k ω₂).2 = ceFsAt k ω₂ (ceSupportAt R₀ k (ceState R₀ k ω₂).1)
        (ceState R₀ k ω₂).1 xHat (ceState R₀ k ω₂).2 := fun xHat ↦ by simp only [ceFsAt, h2k, h2k1]
    simp only [hg, hf0, hfs]

/-- `ceX R₀ k` depends only on coordinates `< 2 * k`. -/
lemma ceX_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k, ω₁ j = ω₂ j) : ceX R₀ k ω₁ = ceX R₀ k ω₂ :=
  congrArg Prod.fst (ceState_dependsOnLt R₀ k ω₁ ω₂ h)

/-- `ceDelta R₀ k` depends only on coordinates `< 2 * k`. -/
lemma ceDelta_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k, ω₁ j = ω₂ j) : ceDelta R₀ k ω₁ = ceDelta R₀ k ω₂ :=
  congrArg Prod.snd (ceState_dependsOnLt R₀ k ω₁ ω₂ h)

/-- `ceI R₀ k` depends only on coordinates `< 2 * k`. -/
lemma ceI_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k, ω₁ j = ω₂ j) : ceI R₀ k ω₁ = ceI R₀ k ω₂ := by
  simp only [ceI, ceX_dependsOnLt R₀ k ω₁ ω₂ h]

/-- `ceG R₀ k` depends only on coordinates `< 2 * k + 1`. -/
lemma ceG_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k + 1, ω₁ j = ω₂ j) : ceG R₀ k ω₁ = ceG R₀ k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [ceG, ceGradAt, ceI_dependsOnLt R₀ k ω₁ ω₂ hk, ceX_dependsOnLt R₀ k ω₁ ω₂ hk,
    ceDelta_dependsOnLt R₀ k ω₁ ω₂ hk, h (2 * k) (by omega)]

/-- `ceF0 R₀ k` depends only on coordinates `< 2 * (k + 1)`. -/
lemma ceF0_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * (k + 1), ω₁ j = ω₂ j) : ceF0 R₀ k ω₁ = ceF0 R₀ k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [ceF0, ceF0At, ceI_dependsOnLt R₀ k ω₁ ω₂ hk, ceX_dependsOnLt R₀ k ω₁ ω₂ hk,
    ceDelta_dependsOnLt R₀ k ω₁ ω₂ hk, h (2 * k) (by omega), h (2 * k + 1) (by omega)]

/-- `ceFs R₀ k` depends only on coordinates `< 2 * (k + 1)`. -/
lemma ceFs_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * (k + 1), ω₁ j = ω₂ j) : ceFs R₀ k ω₁ = ceFs R₀ k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  have hk1 : ∀ j < 2 * k + 1, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [ceFs, ceFsAt, ceI_dependsOnLt R₀ k ω₁ ω₂ hk, ceX_dependsOnLt R₀ k ω₁ ω₂ hk,
    ceDelta_dependsOnLt R₀ k ω₁ ω₂ hk, ceG_dependsOnLt R₀ k ω₁ ω₂ hk1,
    h (2 * k) (by omega), h (2 * k + 1) (by omega)]

private lemma ceAcc_dependsOnLt (R₀ k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * (k + 1), ω₁ j = ω₂ j) : ceAcc R₀ k ω₁ = ceAcc R₀ k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  have hk1 : ∀ j < 2 * k + 1, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [ceAcc, ceDelta_dependsOnLt R₀ k ω₁ ω₂ hk, ceI_dependsOnLt R₀ k ω₁ ω₂ hk,
    ceG_dependsOnLt R₀ k ω₁ ω₂ hk1, ceF0_dependsOnLt R₀ k ω₁ ω₂ h, ceFs_dependsOnLt R₀ k ω₁ ω₂ h]

/-- Invariant `(ceX R₀ k ω).ofLp 1 = 0` and bounds `0 < ceDelta R₀ k ω ≤ 1`. -/
lemma ceX_ofLp_one_and_delta (R₀ k : ℕ) (ω : ℕ → Bool) :
    (ceX R₀ k ω).ofLp 1 = 0 ∧ 0 < ceDelta R₀ k ω ∧ ceDelta R₀ k ω ≤ 1 := by
  induction k with
  | zero => simp [ceX, ceDelta, ceState]; norm_num
  | succ k ih =>
    rcases ih with ⟨hx1, hdpos, hdle⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [ceX_succ]
      cases hacc : ceAcc R₀ k ω
      · simp [nextIterate_false, hx1]
      · simp only [nextIterate_true, subspaceClippedTrialPoint_apply]
        by_cases h1 : (1 : Fin 2) ∈ ceI R₀ k ω
        · have hI1 : ceI R₀ k ω = {1} := by
            dsimp [ceI, ceSupportAt] at h1 ⊢; split_ifs at h1 ⊢ <;> simp_all
          have hg1 : (ceG R₀ k ω).ofLp 1 = 0 := by simp [ceG, ceGradAt, hI1, vec2_ofLp_one]
          simp [h1, hx1, hg1]
        · simp [h1]
    · rw [ceDelta_succ]; exact nextRadius_pos (by norm_num : (1 : ℝ) < 2) hdpos hdle _
    · rw [ceDelta_succ]; exact nextRadius_le_max (by norm_num : (1 : ℝ) < 2) hdpos hdle _

private lemma ceI_card_eq_one (R₀ k : ℕ) (ω : ℕ → Bool) : (ceI R₀ k ω).card = 1 := by
  dsimp [ceI, ceSupportAt]; split_ifs <;> simp

private lemma inactiveSet_ceX_subset (R₀ k : ℕ) (ω : ℕ → Bool) :
    inactiveSet (ceX R₀ k ω) ⊆ ceI R₀ k ω := by
  intro i hi
  rw [mem_inactiveSet_iff] at hi
  have hx0 : ceX R₀ k ω ≠ 0 := fun h0 ↦ by simp [h0] at hi
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · exact absurd (ceX_ofLp_one_and_delta R₀ k ω).1 hi
  subst hi0
  dsimp [ceI, ceSupportAt]
  split_ifs with hcond
  · exact absurd hcond.1 hx0
  · simp

/-- Adaptedness and algorithmic consistency of the counterexample process. -/
lemma isAdaptedSubspacePIHT_ce (R₀ : ℕ) :
    IsAdaptedSubspacePIHT 1 twoStageFiltration (ceX R₀) (ceG R₀) (ceDelta R₀)
      (ceF0 R₀) (ceFs R₀) (ceI R₀) (ceAcc R₀) (1 / 2) 2 1 (3 / 4) 1 := by
  rw [isAdaptedSubspacePIHT_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [twoStageFiltration_start_apply]; exact stronglyMeasurable_of_dependsOnLt
      (ceX_dependsOnLt R₀ k)
  · intro k; rw [twoStageFiltration_mid_apply]; exact stronglyMeasurable_of_dependsOnLt
      (ceG_dependsOnLt R₀ k)
  · intro k; rw [twoStageFiltration_start_apply]; exact stronglyMeasurable_of_dependsOnLt
      (ceDelta_dependsOnLt R₀ k)
  · intro k; rw [twoStageFiltration_start_apply]; exact measurable_of_dependsOnLt
      (ceI_dependsOnLt R₀ k)
  · intro k; rw [twoStageFiltration_start_apply]; exact stronglyMeasurable_of_dependsOnLt
      (ceF0_dependsOnLt R₀ k)
  · intro k; rw [twoStageFiltration_start_apply]; exact stronglyMeasurable_of_dependsOnLt
      (ceFs_dependsOnLt R₀ k)
  · intro k; rw [twoStageFiltration_start_apply]; exact measurable_of_dependsOnLt
      (ceAcc_dependsOnLt R₀ k)
  · intro _; exact zero_mem_sparseSet 2 1
  · intro k ω; simp [ceI_card_eq_one]
  · exact inactiveSet_ceX_subset R₀
  · intro k ω; exact (ceX_ofLp_one_and_delta R₀ k ω).2
  · intro k ω; exact ceAccAt_eq_true_iff _ _ _ _ _
  · exact fun k ω ↦ ceX_succ R₀ k ω
  · exact fun k ω ↦ ceDelta_succ R₀ k ω

end ScheduleAndProcess

end Papers.arxiv_2409_01413
