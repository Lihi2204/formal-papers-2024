module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.Defs

/-!
# Nonsmooth Subdifferential-Calculus Counterexample 2 (`absShiftProb`, `arXiv:2406.17107`)

Constructs the concrete 1D nonsmooth optimization problem `absShiftProb` (`f(x) = ½ x²`,
`g(x) = |x| - 10`, `r = I_{[-1, 1]}`, `λ₀ = 1/1000`, `λ₁ < 0`) satisfying all standing
assumptions (`Assumptions 1–6`, including `HasBoundedMultipliers`, valid initialization, and
both `IsPLADATrajectory` and `IsPLADATrajectoryLit`), refuting the limiting-subdifferential
inclusion `∇f(x_{k+1}) + ∂r(x_{k+1}) + ∂g(x_{k+1})ᵀ λ_{k+1} ⊆ ∂_x ℒ_{αβ}(w_{k+1})` at
`arxiv.tex:925` (`refute_plada_subdiff_calc_step2`).
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

section AbsShiftHelpers

private noncomputable def vec1AS (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ s)

@[simp]
private theorem vec1AS_apply (s : ℝ) (i : Fin 1) : vec1AS s i = s := rfl

private theorem norm_fin1AS (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private theorem norm_sq_fin1AS (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

private theorem inner_fin1AS (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem vec1AS_norm (s : ℝ) : ‖vec1AS s‖ = |s| := by
  rw [norm_fin1AS, vec1AS_apply]

private theorem vec1AS_smul (t s : ℝ) : t • vec1AS s = vec1AS (t * s) := by
  ext i; simp [vec1AS]

private theorem vec1AS_neg (t : ℝ) : vec1AS (-t) = -vec1AS t := by
  ext i; simp [vec1AS]

private def unitBoxAS : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1}

private theorem unitBoxAS_eq_productSet :
    unitBoxAS = Optimization.productSet (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
  ext x; rw [Optimization.mem_productSet_iff]
  exact ⟨fun hx k ↦ by fin_cases k; exact hx, fun hx ↦ hx 0⟩

private theorem unitBoxAS_isClosed : IsClosed unitBoxAS := by
  rw [unitBoxAS_eq_productSet]
  exact Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

private theorem unitBoxAS_convex : Convex ℝ unitBoxAS := by
  rw [unitBoxAS_eq_productSet]
  exact Optimization.convex_productSet fun _ ↦ convex_Icc (-1 : ℝ) 1

private theorem unitBoxAS_isCompact : IsCompact unitBoxAS := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    unitBoxAS_isClosed fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin1AS]
  exact abs_le.mpr hx

private theorem unitBoxAS_isProperClosedConvex :
    IsProperClosedConvex (Optimization.erealIndicator unitBoxAS) := by
  rw [isProperClosedConvex_iff]
  refine ⟨TauCeti.isProper_iff.mpr
    ⟨fun x ↦ Optimization.erealIndicator_ne_bot unitBoxAS x,
     ⟨0, by
       rw [Optimization.erealIndicator_of_mem (by simp [unitBoxAS])]
       exact EReal.coe_ne_top 0⟩⟩,
    ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    rcases eq_or_ne a ⊤ with rfl | hatop
    · convert isClosed_univ using 1; ext x; simp
    · by_cases ha : (0 : EReal) ≤ a
      · convert unitBoxAS_isClosed using 1
        ext x; by_cases hx : x ∈ unitBoxAS <;> simp [ha, hatop, hx]
      · convert isClosed_empty using 1
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        by_cases hx : x ∈ unitBoxAS
        · rw [Optimization.erealIndicator_of_mem hx]; exact ha
        · rw [Optimization.erealIndicator_of_notMem hx]
          exact not_le_of_gt (lt_top_iff_ne_top.mpr hatop)
  · intro p hp q hq a b ha hb hab
    have hp_mem : p.1 ∈ unitBoxAS := by
      by_contra h
      change Optimization.erealIndicator unitBoxAS p.1 ≤ (p.2 : EReal) at hp
      rw [Optimization.erealIndicator_of_notMem h] at hp
      exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top p.2)).not_ge hp
    have hq_mem : q.1 ∈ unitBoxAS := by
      by_contra h
      change Optimization.erealIndicator unitBoxAS q.1 ≤ (q.2 : EReal) at hq
      rw [Optimization.erealIndicator_of_notMem h] at hq
      exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top q.2)).not_ge hq
    have hp0 : (0 : EReal) ≤ (p.2 : EReal) := by
      change Optimization.erealIndicator unitBoxAS p.1 ≤ (p.2 : EReal) at hp
      rwa [Optimization.erealIndicator_of_mem hp_mem] at hp
    have hq0 : (0 : EReal) ≤ (q.2 : EReal) := by
      change Optimization.erealIndicator unitBoxAS q.1 ≤ (q.2 : EReal) at hq
      rwa [Optimization.erealIndicator_of_mem hq_mem] at hq
    rw [EReal.coe_nonneg] at hp0 hq0
    have hm : a • p.1 + b • q.1 ∈ unitBoxAS := unitBoxAS_convex hp_mem hq_mem ha hb hab
    change Optimization.erealIndicator unitBoxAS (a • p.1 + b • q.1) ≤
      ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [Optimization.erealIndicator_of_mem hm, EReal.coe_nonneg]
    exact add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0)

private theorem effDom_erealIndicator_unitBoxAS :
    effDom (Optimization.erealIndicator unitBoxAS) = unitBoxAS := by
  ext x
  rw [mem_effDom_iff, ne_eq, Optimization.erealIndicator_eq_top_iff, not_not]

private theorem hasBoundedDom_unitBoxAS (P : FuncConstrainedProb 1 1)
    (hP : P.r = Optimization.erealIndicator unitBoxAS) :
    HasBoundedDom P 2 := by
  rw [hasBoundedDom_iff, hP, effDom_erealIndicator_unitBoxAS]
  refine ⟨⟨0, by simp [unitBoxAS]⟩, unitBoxAS_isCompact, fun x hx x' hx' ↦ ?_⟩
  rw [norm_fin1AS, PiLp.sub_apply]
  exact abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩

private theorem convexSubdiff_unitBoxAS_zero :
    convexSubdiff (Optimization.erealIndicator unitBoxAS) 0 = {0} := by
  ext v
  rw [mem_convexSubdiff_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, h⟩
    have hpos := h (vec1AS (1 / 2))
    have hneg := h (vec1AS (-(1 / 2)))
    have hp_mem : vec1AS (1 / 2) ∈ unitBoxAS := by simp [unitBoxAS]; norm_num
    have hn_mem : vec1AS (-(1 / 2)) ∈ unitBoxAS := by simp [unitBoxAS]; norm_num
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitBoxAS := by simp [unitBoxAS]
    rw [Optimization.erealIndicator_of_mem h0_mem, Optimization.erealIndicator_of_mem hp_mem,
      zero_add, EReal.coe_nonpos] at hpos
    rw [Optimization.erealIndicator_of_mem h0_mem, Optimization.erealIndicator_of_mem hn_mem,
      zero_add, EReal.coe_nonpos] at hneg
    have hip : ⟪vec1AS (1 / 2) - 0, v⟫_ℝ = (1 / 2 : ℝ) * v 0 := by
      rw [sub_zero, inner_fin1AS, vec1AS_apply]
    have hin : ⟪vec1AS (-(1 / 2)) - 0, v⟫_ℝ = -(1 / 2 : ℝ) * v 0 := by
      rw [sub_zero, inner_fin1AS, vec1AS_apply]
    rw [hip] at hpos
    rw [hin] at hneg
    ext i; fin_cases i; change v 0 = 0; linarith
  · rintro rfl
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitBoxAS := by simp [unitBoxAS]
    refine ⟨Optimization.erealIndicator_ne_bot _ _, ?_, fun y ↦ ?_⟩
    · rw [Optimization.erealIndicator_of_mem h0_mem]; exact EReal.coe_ne_top 0
    · rw [Optimization.erealIndicator_of_mem h0_mem, inner_zero_right, EReal.coe_zero, add_zero]
      by_cases hy : y ∈ unitBoxAS
      · rw [Optimization.erealIndicator_of_mem hy]
      · rw [Optimization.erealIndicator_of_notMem hy]; exact le_top

private theorem hasGradientAt_quadAS (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * (z 0) ^ 2)
      (vec1AS (a * x 0)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * (z 0) ^ 2)
      ((a / 2) • (x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) +
        x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))) x := by
    refine ((hp.mul hp).const_mul (a / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  refine hsq.congr_fderiv ?_
  ext z
  simp only [smul_apply, add_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  change (a / 2) * (x 0 * z 0 + x 0 * z 0) = ⟪vec1AS (a * x 0), z⟫_ℝ
  rw [inner_fin1AS, vec1AS_apply]; ring

private theorem quad_min_Icc_AS {c lin x0 a b : ℝ} (ha : a ≤ b) (hc : 0 < c) :
    let u := max a (min b (x0 - lin / (2 * c)))
    ∀ s ∈ Set.Icc a b,
      lin * u + c * (u - x0) ^ 2 ≤ lin * s + c * (s - x0) ^ 2 := by
  intro u s hs
  set center : ℝ := x0 - lin / (2 * c)
  have hcomp : ∀ t : ℝ, lin * t + c * (t - x0) ^ 2 =
      c * (t - center) ^ 2 + (lin * x0 - lin ^ 2 / (4 * c)) := by
    intro t; dsimp only [center]; field_simp [hc.ne']; ring
  rw [hcomp u, hcomp s]
  have hprod : 0 ≤ (u - center) * (s - u) := by
    by_cases h1 : center ≤ a
    · have hu_eq : u = a := by
        dsimp only [u]; rw [min_eq_right (h1.trans ha), max_eq_left h1]
      rw [hu_eq]
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hs.1)
    · push Not at h1
      by_cases h2 : b ≤ center
      · have hu_eq : u = b := by
          dsimp only [u]; rw [min_eq_left h2, max_eq_right ha]
        rw [hu_eq]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2) (sub_nonpos.mpr hs.2)
      · push Not at h2
        have hu_eq : u = center := by
          dsimp only [u]; rw [min_eq_right h2.le, max_eq_right h1.le]
        rw [hu_eq, sub_self, zero_mul]
  have hid : (s - center) ^ 2 - (u - center) ^ 2 =
      (s - u) ^ 2 + 2 * ((u - center) * (s - u)) := by ring
  nlinarith [sq_nonneg (s - u)]

end AbsShiftHelpers

section AbsShiftCounterexample

/-- Second nonsmooth counterexample problem (`n = 1`, `m = 1`):
`f(x) = ½ x²`, `g(x) = |x| - 10`, `r = I_{[-1, 1]}`. -/
noncomputable def absShiftProb : FuncConstrainedProb 1 1 where
  f x := (1 / 2 : ℝ) * (x 0) ^ 2
  g x := WithLp.toLp 2 (fun _ : Fin 1 ↦ |x 0| - 10)
  r x := Optimization.erealIndicator unitBoxAS x

/-- PLADA parameters for `absShiftProb`: `α = 2`, `β = 1/2` (`ρ = 1`), `η = 1/5`, `τ = 1/4`,
`σ₀ = 1`, `κ = 1/50`, `Lf = 1`, `Mg = 1`. -/
noncomputable def absShiftPLADAParams : PLADAParams (1 : ℝ) (1 : ℝ) where
  alpha := 2
  beta := 1 / 2
  eta := 1 / 5
  tau := 1 / 4
  sigma0 := 1
  kappa := 1 / 50
  alpha_gt_one := by norm_num
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  eta_pos := by norm_num
  eta_lt := by rw [rhoParam_def]; norm_num
  tau_pos := by norm_num
  tau_lt := by rw [rhoParam_def]; norm_num
  sigma0_pos := by norm_num
  kappa_pos := by norm_num
  delta0_le_one := by norm_num

/-- Initial state `w₀ = (0, 0, z₀, 1/1000, 10 + 1/1000)` for `absShiftProb`. -/
noncomputable def absShiftW0 : AlgoState 1 1 where
  x := 0
  u := 0
  z := optZ 2 (vec1AS (1 / 1000)) (vec1AS (10 + 1 / 1000))
  lam := vec1AS (1 / 1000)
  mu := vec1AS (10 + 1 / 1000)

private noncomputable def absShiftObj1D (x0 lam0 s : ℝ) : ℝ :=
  x0 * s + lam0 * (|s| - 10) + (5 / 2 : ℝ) * (s - x0) ^ 2

private noncomputable def absShiftArgmin1D (x0 lam0 : ℝ) : ℝ :=
  let sp := max (0 : ℝ) (min (1 : ℝ) (x0 - (1 / 5 : ℝ) * (x0 + lam0)))
  let sn := max (-1 : ℝ) (min (0 : ℝ) (x0 - (1 / 5 : ℝ) * (x0 - lam0)))
  if absShiftObj1D x0 lam0 sp ≤ absShiftObj1D x0 lam0 sn then sp else sn

private theorem absShiftArgmin1D_mem (x0 lam0 : ℝ) :
    absShiftArgmin1D x0 lam0 ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [absShiftArgmin1D]
  split_ifs
  · exact ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (le_trans (min_le_left _ _) (by norm_num))⟩

private theorem absShiftArgmin1D_zero_of_nonneg {lam0 : ℝ} (hlam : 0 ≤ lam0) :
    absShiftArgmin1D 0 lam0 = 0 := by
  dsimp only [absShiftArgmin1D]
  have h1 : 0 - (1 / 5 : ℝ) * (0 + lam0) ≤ 0 := by linarith
  have h2 : 0 ≤ 0 - (1 / 5 : ℝ) * (0 - lam0) := by linarith
  have hsp : max (0 : ℝ) (min (1 : ℝ) (0 - (1 / 5 : ℝ) * (0 + lam0))) = 0 := by
    rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1]
  have hsn : max (-1 : ℝ) (min (0 : ℝ) (0 - (1 / 5 : ℝ) * (0 - lam0))) = 0 := by
    rw [min_eq_left h2, max_eq_right (by norm_num)]
  rw [hsp, hsn]
  simp

private theorem absShiftArgmin1D_isMin (x0 lam0 s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    absShiftObj1D x0 lam0 (absShiftArgmin1D x0 lam0) ≤ absShiftObj1D x0 lam0 s := by
  set sp := max (0 : ℝ) (min (1 : ℝ) (x0 - (1 / 5 : ℝ) * (x0 + lam0)))
  set sn := max (-1 : ℝ) (min (0 : ℝ) (x0 - (1 / 5 : ℝ) * (x0 - lam0)))
  have hsp : ∀ y ∈ Set.Icc (0 : ℝ) 1, absShiftObj1D x0 lam0 sp ≤ absShiftObj1D x0 lam0 y := by
    intro y hy
    have hq := quad_min_Icc_AS (c := (5 / 2 : ℝ)) (lin := x0 + lam0) (x0 := x0)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) y hy
    have hsp_eq : sp =
        max (0 : ℝ) (min (1 : ℝ) (x0 - (x0 + lam0) / (2 * (5 / 2 : ℝ)))) := by
      dsimp only [sp]; congr 2; ring
    have hsp_mem : sp ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [← hsp_eq] at hq
    have hs_eq : absShiftObj1D x0 lam0 sp =
        (x0 + lam0) * sp + (5 / 2 : ℝ) * (sp - x0) ^ 2 - 10 * lam0 := by
      dsimp only [absShiftObj1D]; rw [abs_of_nonneg hsp_mem.1]; ring
    have hy_eq : absShiftObj1D x0 lam0 y =
        (x0 + lam0) * y + (5 / 2 : ℝ) * (y - x0) ^ 2 - 10 * lam0 := by
      dsimp only [absShiftObj1D]; rw [abs_of_nonneg hy.1]; ring
    rw [hs_eq, hy_eq]; linarith
  have hsn : ∀ y ∈ Set.Icc (-1 : ℝ) 0, absShiftObj1D x0 lam0 sn ≤ absShiftObj1D x0 lam0 y := by
    intro y hy
    have hq := quad_min_Icc_AS (c := (5 / 2 : ℝ)) (lin := x0 - lam0) (x0 := x0)
      (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num) y hy
    have hsn_eq : sn =
        max (-1 : ℝ) (min (0 : ℝ) (x0 - (x0 - lam0) / (2 * (5 / 2 : ℝ)))) := by
      dsimp only [sn]; congr 2; ring
    have hsn_mem : sn ∈ Set.Icc (-1 : ℝ) 0 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [← hsn_eq] at hq
    have hs_eq : absShiftObj1D x0 lam0 sn =
        (x0 - lam0) * sn + (5 / 2 : ℝ) * (sn - x0) ^ 2 - 10 * lam0 := by
      dsimp only [absShiftObj1D]; rw [abs_of_nonpos hsn_mem.2]; ring
    have hy_eq : absShiftObj1D x0 lam0 y =
        (x0 - lam0) * y + (5 / 2 : ℝ) * (y - x0) ^ 2 - 10 * lam0 := by
      dsimp only [absShiftObj1D]; rw [abs_of_nonpos hy.2]; ring
    rw [hs_eq, hy_eq]; linarith
  dsimp only [absShiftArgmin1D]
  split_ifs with hle
  · rcases le_total 0 s with hs0 | hs0
    · exact hsp s ⟨hs0, hs.2⟩
    · exact hle.trans (hsn s ⟨hs.1, hs0⟩)
  · rcases le_total 0 s with hs0 | hs0
    · exact (le_of_not_ge hle).trans (hsp s ⟨hs0, hs.2⟩)
    · exact hsn s ⟨hs.1, hs0⟩

private noncomputable def absShiftPLADAStep (k : ℕ) (w : AlgoState 1 1) : AlgoState 1 1 :=
  let x1 := vec1AS (absShiftArgmin1D (w.x 0) (w.lam 0))
  let u1 := Optimization.metricProj (nonnegOrthant 1) (w.u - (1 / 4 : ℝ) • w.lam)
  let sig := pladaSigma 1 1 (pladaDelta (1 / 50 : ℝ) k) w.lam w.mu
  let mu1 := w.mu + sig • (w.lam - w.mu)
  let lam1 := mu1 + (1 : ℝ) • (absShiftProb.g x1 + u1)
  ⟨x1, u1, optZ 2 lam1 mu1, lam1, mu1⟩

/-- Explicit deterministic PLADA trajectory starting from `absShiftW0` for `absShiftProb`. -/
noncomputable def absShiftSeq : ℕ → AlgoState 1 1
  | 0 => absShiftW0
  | k + 1 => absShiftPLADAStep k (absShiftSeq k)

private theorem absShift_limitingSubgradVec_zero_zero :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈
      limitingSubgradVec (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| - 10) 0 := by
  rw [mem_limitingSubgradVec_iff]
  refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ ?_
  have hmin : IsLocalMin (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((|z 0| - 10 : ℝ) : EReal)) 0 :=
    Filter.Eventually.of_forall fun z ↦ by
      rw [EReal.coe_le_coe_iff, PiLp.zero_apply, abs_zero]
      linarith [abs_nonneg (z 0)]
  have h0 := VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
    (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ ((|z 0| - 10 : ℝ) : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hmin
  simpa using h0

private theorem absShift_limitingSubgradVec_nonempty (x : EuclideanSpace ℝ (Fin 1)) :
    (limitingSubgradVec (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| - 10) x).Nonempty := by
  by_cases hx : x 0 = 0
  · have hx0 : x = 0 := by ext i; fin_cases i; exact hx
    exact ⟨0, hx0 ▸ absShift_limitingSubgradVec_zero_zero⟩
  · rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · refine ⟨vec1AS (-1), ?_⟩
      rw [mem_limitingSubgradVec_iff]
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ ?_
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const
      have hev : (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| - 10) =ᶠ[𝓝 x] (fun z ↦ -z 0 - 10) := by
        filter_upwards [hopen.mem_nhds hxneg] with z hz
        rw [abs_of_neg hz]
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| - 10)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1AS (-1))) x := by
        have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z 0 - 10)
            (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg.sub_const 10
        refine (hp.congr_of_eventuallyEq hev).congr_fderiv ?_
        ext z
        simp only [neg_apply, InnerProductSpace.toDual_apply_apply]
        change -(z 0) = ⟪vec1AS (-1), z⟫_ℝ
        rw [inner_fin1AS, vec1AS_apply]; ring
      have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∈
          VariationalAnalysis.frechetSubdiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)) x :=
        VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
          (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      have hmem := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (f := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal))
        (ξ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1AS (-1))) hfd).mpr
        (by simpa only [sub_self] using h0)
      simpa only [zero_add] using hmem
    · refine ⟨vec1AS 1, ?_⟩
      rw [mem_limitingSubgradVec_iff]
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ ?_
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      have hev : (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| - 10) =ᶠ[𝓝 x] (fun z ↦ z 0 - 10) := by
        filter_upwards [hopen.mem_nhds hxpos] with z hz
        rw [abs_of_pos hz]
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| - 10)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1AS 1)) x := by
        have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 - 10)
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const 10
        refine (hp.congr_of_eventuallyEq hev).congr_fderiv ?_
        ext z
        simp only [InnerProductSpace.toDual_apply_apply]
        change z 0 = ⟪vec1AS 1, z⟫_ℝ
        rw [inner_fin1AS, vec1AS_apply, one_mul]
      have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∈
          VariationalAnalysis.frechetSubdiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)) x :=
        VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
          (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      have hmem := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (f := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal))
        (ξ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1AS 1)) hfd).mpr
        (by simpa only [sub_self] using h0)
      simpa only [zero_add] using hmem

private theorem absShift_limitingSubgradVec_abs_le_one (x d : EuclideanSpace ℝ (Fin 1))
    (hd : d ∈ limitingSubgradVec (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0| - 10) x) :
    |d 0| ≤ 1 := by
  rw [mem_limitingSubgradVec_iff, VariationalAnalysis.mem_limitingSubdiff_iff] at hd
  rcases hd with ⟨_, _, u, η, hmem, _, _, hlim⟩
  have heval : ∀ n : ℕ, |η n (vec1AS 1)| ≤ 1 := fun n ↦ by
    have hfn := hmem n
    rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hfn
    have heps : ∀ ε > (0 : ℝ), |η n (vec1AS 1)| ≤ 1 + ε := fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hfn ε hε)
      set t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ
      have hp := hball (y := u n + vec1AS t) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1AS_norm,
          abs_of_pos ht_pos]; exact half_lt_self hδ)
      have hn := hball (y := u n + vec1AS (-t)) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1AS_norm, abs_neg, abs_of_pos ht_pos]
        exact half_lt_self hδ)
      simp only [add_sub_cancel_left, PiLp.add_apply, vec1AS_apply] at hp hn
      have he1 : η n (vec1AS t) = t * η n (vec1AS 1) := by
        rw [show vec1AS t = t • vec1AS 1 by simp [vec1AS_smul], map_smul, smul_eq_mul]
      have he2 : η n (vec1AS (-t)) = -t * η n (vec1AS 1) := by
        rw [vec1AS_neg, map_neg, he1, neg_mul]
      rw [vec1AS_norm, abs_of_pos ht_pos, he1] at hp
      rw [vec1AS_norm, abs_neg, abs_of_pos ht_pos, he2] at hn
      have htri1 : |(u n 0 + t)| - |u n 0| ≤ t := by
        have ha := abs_add_le (u n 0) t
        rw [abs_of_pos ht_pos] at ha
        linarith
      have htri2 : |u n 0 + -t| - |u n 0| ≤ t := by
        have ha := abs_add_le (u n 0) (-t)
        rw [abs_neg, abs_of_pos ht_pos] at ha
        linarith
      have h1 : t * η n (vec1AS 1) ≤ (1 + ε) * t := by linarith
      have h2 : -(t * η n (vec1AS 1)) ≤ (1 + ε) * t := by linarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    by_contra hgt
    push Not at hgt
    linarith [heps ((|η n (vec1AS 1)| - 1) / 2) (by linarith)]
  have htend : Tendsto (fun n ↦ |η n (vec1AS 1)|) atTop
      (𝓝 |(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) d) (vec1AS 1)|) :=
    ((ContinuousLinearMap.apply ℝ ℝ (vec1AS 1)).continuous.tendsto _ |>.comp hlim).abs
  have hd_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) d) (vec1AS 1) = d 0 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_fin1AS, vec1AS_apply, mul_one]
  rw [hd_eq] at htend
  exact le_of_tendsto htend (Eventually.of_forall heval)

private theorem absShiftProb_standing :
    IsProperClosedConvex absShiftProb.r ∧
      HasKKTAssumption absShiftProb ∧
      HasLipschitzGradF absShiftProb 1 ∧
      HasBoundedDom absShiftProb 2 ∧
      HasBoundedSubgradG absShiftProb 1 := by
  refine ⟨unitBoxAS_isProperClosedConvex, ?_, ?_,
    hasBoundedDom_unitBoxAS absShiftProb rfl, ?_⟩
  · rw [hasKKTAssumption_iff]
    refine ⟨0, 0, ?_, ?_⟩
    · rw [mem_effDom_iff, absShiftProb]; change Optimization.erealIndicator unitBoxAS 0 ≠ ⊤
      rw [Optimization.erealIndicator_of_mem (by simp [unitBoxAS])]; exact EReal.coe_ne_top 0
    · rw [isKKTPoint_iff]
      refine ⟨by rw [mem_nonnegOrthant_iff]; intro _; exact le_rfl, ?_,
        fun j ↦ by simp [absShiftProb], fun j ↦ by simp⟩
      refine ⟨0, ?_, 0, ?_, ?_⟩
      · rw [show absShiftProb.r = Optimization.erealIndicator unitBoxAS from rfl,
          convexSubdiff_unitBoxAS_zero, Set.mem_singleton_iff]
      · rw [mem_subgradMulSet_iff]
        exact ⟨fun _ ↦ 0, fun j ↦ by fin_cases j; exact absShift_limitingSubgradVec_zero_zero,
          by simp⟩
      · have hgrad0 : ∇ absShiftProb.f 0 = 0 := by
          have hg := hasGradientAt_quadAS (1 : ℝ) 0
          have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0) ^ 2) =
              absShiftProb.f := by
            ext z; simp only [absShiftProb]
          have h0 : vec1AS ((1 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
            ext i; simp [vec1AS]
          rw [heq, h0] at hg
          exact hg.gradient
        rw [hgrad0, add_zero, add_zero]
  · have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt absShiftProb.f (vec1AS (x 0)) x :=
      fun x ↦ by
        have hg := hasGradientAt_quadAS (1 : ℝ) x
        simpa [absShiftProb, one_mul] using hg
    rw [hasLipschitzGradF_iff]
    refine ⟨by norm_num, fun x _ ↦ (hgrad x).differentiableAt, fun x _ x' _ ↦ ?_⟩
    rw [(hgrad x).gradient, (hgrad x').gradient, one_mul, norm_fin1AS, norm_fin1AS,
      PiLp.sub_apply, PiLp.sub_apply, vec1AS_apply, vec1AS_apply]
  · rw [hasBoundedSubgradG_iff]
    refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
    · refine Continuous.continuousOn ?_
      change Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ vec1AS (|x 0| - 10))
      rw [continuous_iff_continuousAt]
      intro x
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.comp
        (continuousAt_pi.mpr fun _ ↦
          (EuclideanSpace.proj (𝕜 :=
            ℝ) (0 : Fin 1)).continuous.continuousAt.abs.sub continuousAt_const)
    · intro x _ j; fin_cases j
      exact absShift_limitingSubgradVec_nonempty x
    · intro x _ d hd
      have h0 : |d 0 0| ≤ 1 := absShift_limitingSubgradVec_abs_le_one x (d 0) (hd 0)
      simpa [norm_sq_fin1AS] using h0
    · intro x _ x' _
      rw [one_mul, norm_fin1AS, norm_fin1AS, PiLp.sub_apply, PiLp.sub_apply]
      change |(|x 0| - 10) - (|x' 0| - 10)| ≤ |x 0 - x' 0|
      rw [show (|x 0| - 10) - (|x' 0| - 10) = |x 0| - |x' 0| by ring]
      exact abs_abs_sub_abs_le_abs_sub (x 0) (x' 0)

private theorem absShiftSeq_isPLADA :
    (absShiftSeq 0).x ∈ effDom absShiftProb.r ∧
      (absShiftSeq 0).u ∈ nonnegOrthant 1 ∧
      (absShiftSeq 0).lam = optLambda absShiftProb (rhoParam absShiftPLADAParams.alpha
        absShiftPLADAParams.beta) (absShiftSeq 0).x (absShiftSeq 0).u (absShiftSeq 0).mu ∧
      (absShiftSeq 0).z = optZ absShiftPLADAParams.alpha (absShiftSeq 0).lam (absShiftSeq 0).mu ∧
      IsPLADATrajectory absShiftProb absShiftPLADAParams absShiftSeq ∧
      IsPLADATrajectoryLit absShiftProb absShiftPLADAParams absShiftSeq := by
  have hrho : rhoParam absShiftPLADAParams.alpha absShiftPLADAParams.beta = 1 := by
    rw [rhoParam_def, absShiftPLADAParams]; norm_num
  have htraj : IsPLADATrajectory absShiftProb absShiftPLADAParams absShiftSeq := by
    rw [isPLADATrajectory_iff]
    intro k
    dsimp only
    change IsMinOn (pladaXSubprobObj absShiftProb (1 / 5) (absShiftSeq k).x (absShiftSeq k).lam)
        Set.univ (absShiftSeq (k + 1)).x ∧ _
    refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · intro y _
      by_cases hy : y ∈ unitBoxAS
      · have hx_mem : (absShiftSeq (k + 1)).x ∈ unitBoxAS := by
          change absShiftArgmin1D ((absShiftSeq k).x 0) ((absShiftSeq k).lam 0) ∈ Set.Icc (-1 : ℝ) 1
          exact absShiftArgmin1D_mem _ _
        change pladaXSubprobObj absShiftProb (1 / 5) (absShiftSeq k).x (absShiftSeq k).lam
            (absShiftSeq (k + 1)).x ≤
          pladaXSubprobObj absShiftProb (1 / 5) (absShiftSeq k).x (absShiftSeq k).lam y
        rw [pladaXSubprobObj_def, pladaXSubprobObj_def]
        change ((_ : ℝ) : EReal) + Optimization.erealIndicator unitBoxAS (absShiftSeq (k + 1)).x ≤
          ((_ : ℝ) : EReal) + Optimization.erealIndicator unitBoxAS y
        rw [Optimization.erealIndicator_of_mem hx_mem, Optimization.erealIndicator_of_mem hy]
        change ((_ : ℝ) : EReal) + ((0 : ℝ) : EReal) ≤ ((_ : ℝ) : EReal) + ((0 : ℝ) : EReal)
        rw [EReal.coe_zero, add_zero, add_zero, EReal.coe_le_coe_iff]
        have hgrad : ∇ absShiftProb.f (absShiftSeq k).x = vec1AS ((absShiftSeq k).x 0) := by
          have hg := hasGradientAt_quadAS (1 : ℝ) (absShiftSeq k).x
          simpa [absShiftProb, one_mul] using hg.gradient
        have h1 : ∀ z : EuclideanSpace ℝ (Fin 1),
            ⟪∇ absShiftProb.f (absShiftSeq k).x, z⟫_ℝ +
              ⟪(absShiftSeq k).lam, absShiftProb.g z⟫_ℝ +
              (1 / (2 * (1 / 5 : ℝ))) * ‖z - (absShiftSeq k).x‖ ^ 2 =
            absShiftObj1D ((absShiftSeq k).x 0) ((absShiftSeq k).lam 0) (z 0) := fun z ↦ by
          rw [hgrad, inner_fin1AS, inner_fin1AS, norm_sq_fin1AS]
          simp only [absShiftObj1D, absShiftProb, vec1AS_apply, PiLp.sub_apply]
          ring
        rw [h1, h1]
        exact absShiftArgmin1D_isMin _ _ (y 0) hy
      · change pladaXSubprobObj absShiftProb (1 / 5) (absShiftSeq k).x (absShiftSeq k).lam
            (absShiftSeq (k + 1)).x ≤
          pladaXSubprobObj absShiftProb (1 / 5) (absShiftSeq k).x (absShiftSeq k).lam y
        rw [pladaXSubprobObj_def, pladaXSubprobObj_def]
        change _ ≤ ((_ : ℝ) : EReal) + Optimization.erealIndicator unitBoxAS y
        rw [Optimization.erealIndicator_of_notMem hy, EReal.coe_add_top]
        exact le_top
    · rw [hrho, div_one]; rfl
    · rw [hrho]; rfl
  have hlit : IsPLADATrajectoryLit absShiftProb absShiftPLADAParams absShiftSeq :=
    (isPLADATrajectory_iff_lit_of_rho_eq_one
      absShiftProb absShiftPLADAParams hrho _).mp htraj
  refine ⟨?_, ?_, ?_, rfl, htraj, hlit⟩
  · rw [mem_effDom_iff]; change Optimization.erealIndicator unitBoxAS 0 ≠ ⊤
    rw [Optimization.erealIndicator_of_mem (by simp [unitBoxAS])]; exact EReal.coe_ne_top 0
  · rw [mem_nonnegOrthant_iff]; intro _; exact le_rfl
  · rw [optLambda_def, hrho]
    ext i; fin_cases i
    simp only [absShiftSeq, absShiftW0, absShiftProb, vec1AS, PiLp.add_apply, one_smul,
      PiLp.zero_apply, abs_zero, zero_sub, add_zero]
    norm_num

private theorem absShiftSeq_lam_eq (k : ℕ) :
    (absShiftSeq k).lam 0 =
      (absShiftSeq k).u 0 + (absShiftSeq k).mu 0 + (|(absShiftSeq k).x 0| - 10) := by
  have hrho : rhoParam absShiftPLADAParams.alpha absShiftPLADAParams.beta = 1 := by
    rw [rhoParam_def, absShiftPLADAParams]; norm_num
  cases k with
  | zero =>
      have hl := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) absShiftSeq_isPLADA.2.2.1
      rw [optLambda_def, hrho] at hl
      simp only [PiLp.add_apply, one_smul, absShiftProb] at hl
      change (absShiftSeq 0).lam 0 =
        (absShiftSeq 0).mu 0 + (|(absShiftSeq 0).x 0| - 10 + (absShiftSeq 0).u 0) at hl
      linarith
  | succ k =>
      have hstep := (isPLADATrajectory_iff absShiftProb absShiftPLADAParams absShiftSeq).mp
        absShiftSeq_isPLADA.2.2.2.2.1 k
      have hl := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hstep.2.2.2.1
      rw [hrho] at hl
      simp only [PiLp.add_apply, one_smul, absShiftProb] at hl
      change (absShiftSeq (k + 1)).lam 0 =
        (absShiftSeq (k + 1)).mu 0 + (|(absShiftSeq (k + 1)).x 0| - 10 + (absShiftSeq (k +
          1)).u 0) at hl
      linarith

private theorem absShiftSeq_inv (k : ℕ) :
    (absShiftSeq k).x ∈ unitBoxAS ∧
      0 ≤ (absShiftSeq k).u 0 ∧
      -5 ≤ (absShiftSeq k).mu 0 ∧ (absShiftSeq k).mu 0 ≤ 11 ∧
      5 ≤ (absShiftSeq k).u 0 + (absShiftSeq k).mu 0 ∧
      (absShiftSeq k).u 0 + (absShiftSeq k).mu 0 ≤ 11 := by
  induction k with
  | zero =>
      refine ⟨by simp [absShiftSeq, absShiftW0, unitBoxAS], by simp [absShiftSeq, absShiftW0],
        ?_, ?_, ?_, ?_⟩
      · simp [absShiftSeq, absShiftW0, vec1AS]; norm_num
      · simp [absShiftSeq, absShiftW0, vec1AS]; norm_num
      · simp [absShiftSeq, absShiftW0, vec1AS]; norm_num
      · simp [absShiftSeq, absShiftW0, vec1AS]; norm_num
  | succ k ih =>
      rcases ih with ⟨hxk, huk, hmlo, hmhi, humlo, humhi⟩
      set w := absShiftSeq k
      set sig := pladaSigma 1 1 (pladaDelta (1 / 50 : ℝ) k) w.lam w.mu
      have hsig_nn : 0 ≤ sig := by
        dsimp only [sig]
        rw [pladaSigma_def, pladaDelta_def]
        exact le_min zero_le_one (div_nonneg (by positivity) (by positivity))
      have hsig_le : sig ≤ 1 / 50 := by
        dsimp only [sig]
        rw [pladaSigma_def, pladaDelta_def]
        refine (min_le_right _ _).trans ?_
        have hden : (1 : ℝ) ≤ ‖w.lam - w.mu‖ ^ 2 + 1 := by linarith [sq_nonneg ‖w.lam - w.mu‖]
        have hnum : (1 : ℝ) * ((1 / 50 : ℝ) / ((k : ℝ) + 1)) ≤ 1 / 50 := by
          rw [one_mul]
          exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact (div_le_self (by positivity) hden).trans hnum
      have hg_lo : -10 ≤ |w.x 0| - 10 := by linarith [abs_nonneg (w.x 0)]
      have hg_hi : |w.x 0| - 10 ≤ -9 := by linarith [abs_le.mpr hxk]
      have hlam_eq : w.lam 0 = w.u 0 + w.mu 0 + (|w.x 0| - 10) := absShiftSeq_lam_eq k
      have hlam_bd : -5 ≤ w.lam 0 ∧ w.lam 0 ≤ 2 := by rw [hlam_eq]; exact ⟨by linarith, by linarith⟩
      have hx1_mem : (absShiftSeq (k + 1)).x ∈ unitBoxAS :=
        absShiftArgmin1D_mem (w.x 0) (w.lam 0)
      have hu1_eq : (absShiftSeq (k + 1)).u 0 = max 0 (w.u 0 - (1 / 4 : ℝ) * w.lam 0) := by
        change (Optimization.metricProj (nonnegOrthant 1) (w.u - (1 / 4 : ℝ) • w.lam)) 0 = _
        rw [metricProj_nonnegOrthant_eq]; simp
      have hmu1_eq : (absShiftSeq (k + 1)).mu 0 = w.mu 0 + sig * (w.lam 0 - w.mu 0) := by
        change (w.mu + sig • (w.lam - w.mu)) 0 = _; simp
      have hu1_nn : 0 ≤ (absShiftSeq (k + 1)).u 0 := by rw [hu1_eq]; exact le_max_left _ _
      have hmu1_lo : -5 ≤ (absShiftSeq (k + 1)).mu 0 := by
        rw [hmu1_eq]
        nlinarith [hlam_bd.1, hmlo, hsig_nn, show sig ≤ 1 by linarith]
      have hmu1_hi : (absShiftSeq (k + 1)).mu 0 ≤ 11 := by
        rw [hmu1_eq]
        nlinarith [hlam_bd.2, hmhi, hsig_nn, show sig ≤ 1 by linarith]
      have hum1_lo : 5 ≤ (absShiftSeq (k + 1)).u 0 + (absShiftSeq (k + 1)).mu 0 := by
        rw [hu1_eq, hmu1_eq]
        rcases le_total 0 (w.u 0 - (1 / 4 : ℝ) * w.lam 0) with hmax | hmax
        · rw [max_eq_right hmax]
          rcases le_total 0 (w.lam 0) with hlam_nn | hlam_neg
          · have hum_ge9 : 9 ≤ w.u 0 + w.mu 0 := by rw [hlam_eq] at hlam_nn; linarith
            nlinarith
          · have hlam_le_u : w.lam 0 ≤ w.u 0 + w.mu 0 - 9 := by rw [hlam_eq]; linarith
            nlinarith
        · rw [max_eq_left hmax, zero_add]
          have hlam_nn : 0 ≤ w.lam 0 := by nlinarith
          have hum_ge9 : 9 ≤ w.u 0 + w.mu 0 := by rw [hlam_eq] at hlam_nn; linarith
          have hm_ge : (8.5 : ℝ) ≤ w.mu 0 := by nlinarith
          nlinarith
      have hum1_hi : (absShiftSeq (k + 1)).u 0 + (absShiftSeq (k + 1)).mu 0 ≤ 11 := by
        rw [hu1_eq, hmu1_eq]
        rcases le_total 0 (w.u 0 - (1 / 4 : ℝ) * w.lam 0) with hmax | hmax
        · rw [max_eq_right hmax]
          rcases le_total 0 (w.lam 0) with hlam_nn | hlam_neg
          · have hlam_ge_u : w.u 0 + w.mu 0 - 10 ≤ w.lam 0 := by rw [hlam_eq]; linarith
            nlinarith
          · have hum_lt10 : w.u 0 + w.mu 0 ≤ 10 := by rw [hlam_eq] at hlam_neg; linarith
            have hlam_ge_u : w.u 0 + w.mu 0 - 10 ≤ w.lam 0 := by rw [hlam_eq]; linarith
            nlinarith
        · rw [max_eq_left hmax, zero_add]
          nlinarith [hlam_bd.2, hmhi, hsig_nn, show sig ≤ 1 by linarith]
      exact ⟨hx1_mem, hu1_nn, hmu1_lo, hmu1_hi, hum1_lo, hum1_hi⟩

private theorem absShiftSeq_hasBoundedMultipliers :
    HasBoundedMultipliers (fun k ↦ (absShiftSeq k).lam) := by
  rw [hasBoundedMultipliers_iff]
  refine ⟨{v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (-5 : ℝ) 2}, ?_, ?_, fun k ↦ ?_⟩
  · rw [show {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (-5 : ℝ) 2} =
        Optimization.productSet (fun _ : Fin 1 ↦ Set.Icc (-5 : ℝ) 2) by
          ext v; rw [Optimization.mem_productSet_iff]
          exact ⟨fun hv j ↦ by fin_cases j; exact hv, fun hv ↦ hv 0⟩]
    exact Optimization.convex_productSet fun _ ↦ convex_Icc (-5 : ℝ) 2
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 5).of_isClosed_subset
      (by rw [show {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (-5 : ℝ) 2} =
              Optimization.productSet (fun _ : Fin 1 ↦ Set.Icc (-5 : ℝ) 2) by
                ext v; rw [Optimization.mem_productSet_iff]
                exact ⟨fun hv j ↦ by fin_cases j; exact hv, fun hv ↦ hv 0⟩]
          exact Optimization.isClosed_productSet fun _ ↦ isClosed_Icc)
      fun v hv ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1AS]
    exact abs_le.mpr ⟨hv.1, by linarith [hv.2]⟩
  · have hk := absShiftSeq_inv k
    have hl0 := absShiftSeq_lam_eq k
    have hg_lo : -10 ≤ |(absShiftSeq k).x 0| - 10 := by linarith [abs_nonneg ((absShiftSeq k).x 0)]
    have hg_hi : |(absShiftSeq k).x 0| - 10 ≤ -9 := by linarith [abs_le.mpr hk.1]
    change (absShiftSeq k).lam 0 ∈ Set.Icc (-5 : ℝ) 2
    rw [hl0]
    exact ⟨by linarith [hk.2.2.2.2.1], by linarith [hk.2.2.2.2.2]⟩

private theorem absShiftSeq_one_vals :
    (absShiftSeq 1).x = 0 ∧ (absShiftSeq 1).lam 0 < 0 := by
  have hx1 : (absShiftSeq 1).x = 0 := by
    change vec1AS (absShiftArgmin1D 0 (1 / 1000)) = 0
    rw [absShiftArgmin1D_zero_of_nonneg (by norm_num)]
    ext i; rfl
  have hnorm : ‖(absShiftSeq 0).lam - (absShiftSeq 0).mu‖ ^ 2 = 100 := by
    rw [norm_sq_fin1AS, PiLp.sub_apply]
    change ((1 / 1000 : ℝ) - (10 + 1 / 1000)) ^ 2 = 100
    norm_num
  have hsig : pladaSigma 1 1 (pladaDelta (1 / 50 : ℝ) 0)
      (absShiftSeq 0).lam (absShiftSeq 0).mu = 1 / 5050 := by
    rw [pladaSigma_def, pladaDelta_def, hnorm]
    norm_num
  have hlam1_lt : (absShiftSeq 1).lam 0 < 0 := by
    have h1 : (absShiftSeq 1).lam 0 =
        ((10 + 1 / 1000 : ℝ) + (1 / 5050 : ℝ) * ((1 / 1000 : ℝ) - (10 + 1 / 1000))) +
          ((|(absShiftSeq 1).x 0| - 10) + (absShiftSeq 1).u 0) := by
      change ((absShiftSeq 0).mu +
        pladaSigma 1 1 (pladaDelta (1 / 50 : ℝ) 0) (absShiftSeq 0).lam (absShiftSeq 0).mu •
          ((absShiftSeq 0).lam - (absShiftSeq 0).mu) +
        (1 : ℝ) • (absShiftProb.g (absShiftSeq 1).x + (absShiftSeq 1).u)) 0 = _
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, one_mul, hsig]
      rfl
    have hu1 : (absShiftSeq 1).u 0 = 0 := by
      change (Optimization.metricProj (nonnegOrthant 1)
        ((0 : EuclideanSpace ℝ (Fin 1)) - (1 / 4 : ℝ) • vec1AS (1 / 1000))) 0 = 0
      rw [metricProj_nonnegOrthant_eq]
      simp [vec1AS]
    rw [h1, hx1, hu1, PiLp.zero_apply, abs_zero]
    norm_num
  exact ⟨hx1, hlam1_lt⟩

private theorem not_zero_mem_limitingSubdiff_ppl_neg_lam {u z lam mu : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam 0 < 0) :
    (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∉
      VariationalAnalysis.limitingSubdiff
        (fun x ↦ pplLagrangian absShiftProb absShiftPLADAParams.alpha absShiftPLADAParams.beta
          x u z lam mu)
        0 := by
  intro hmem
  set psi : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦
    pplLagrangian absShiftProb absShiftPLADAParams.alpha absShiftPLADAParams.beta x u z lam mu
  set c : ℝ := -(lam 0)
  have hc : 0 < c := neg_pos.mpr hlam
  set K0 : ℝ := lam 0 * (-10 + u 0 - z 0) + ⟪mu, z⟫_ℝ +
    (absShiftPLADAParams.alpha / 2) * ‖z‖ ^ 2 - (absShiftPLADAParams.beta / 2) * ‖lam - mu‖ ^ 2
  have hpsi_val : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ unitBoxAS →
      psi x = (((1 / 2 : ℝ) * (x 0) ^ 2 - c * |x 0| + K0 : ℝ) : EReal) := fun x hx ↦ by
    simp only [psi, pplLagrangian_def, pplSmooth_def, absShiftProb]
    rw [Optimization.erealIndicator_of_mem hx]
    change ((_ : ℝ) : EReal) + ((0 : ℝ) : EReal) = _
    rw [EReal.coe_zero, add_zero, EReal.coe_eq_coe_iff, inner_fin1AS]
    simp only [PiLp.sub_apply, PiLp.add_apply]
    dsimp only [c, K0]
    ring
  rw [VariationalAnalysis.mem_limitingSubdiff_iff] at hmem
  rcases hmem with ⟨_, _, un, η, hfr, hun_lim, _, hη_lim⟩
  set r1 : ℝ := min (1 / 2) (c / 8)
  have hr1 : 0 < r1 := lt_min (by norm_num) (by positivity)
  have hc8 : 0 < c / 8 := by positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hun_lim.eventually (Metric.ball_mem_nhds 0 hr1))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hη_lim.eventually (Metric.ball_mem_nhds 0 hc8))
  set N := max N1 N2
  have hu_ball := hN1 N (le_max_left _ _)
  have hη_ball := hN2 N (le_max_right _ _)
  rw [dist_zero_right, norm_fin1AS] at hu_ball
  have hu_lt_half : |un N 0| < 1 / 2 := lt_of_lt_of_le hu_ball (min_le_left _ _)
  have hu_lt_c : |un N 0| < c / 8 := lt_of_lt_of_le hu_ball (min_le_right _ _)
  have hη_bd : |η N (vec1AS 1)| < c / 8 := by
    rw [dist_zero_right] at hη_ball
    calc |η N (vec1AS 1)| = ‖η N (vec1AS 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖η N‖ * ‖vec1AS 1‖ := (η N).le_opNorm (vec1AS 1)
      _ = ‖η N‖ := by rw [vec1AS_norm, abs_one, mul_one]
      _ < c / 8 := hη_ball
  have hfrN := hfr N
  rw [VariationalAnalysis.mem_frechetSubdiff_iff] at hfrN
  obtain ⟨hbotN, htopN, hfor⟩ := hfrN
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hfor (c / 8) (by positivity))
  have hboxN : un N ∈ unitBoxAS := abs_le.mp (by linarith)
  have htoR : (psi (un N)).toReal = (1 / 2 : ℝ) * (un N 0) ^ 2 - c * |un N 0| + K0 := by
    rw [hpsi_val (un N) hboxN, EReal.toReal_coe]
  by_cases hu0 : un N 0 = 0
  · set t : ℝ := min (1 / 4) (min (δ / 2) (c / 4))
    have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ) (by positivity))
    have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    have hpt_box : un N + vec1AS t ∈ unitBoxAS := by
      simp only [unitBoxAS, Set.mem_ofPred_eq, PiLp.add_apply, vec1AS_apply, hu0, zero_add]
      exact ⟨by linarith, by linarith [min_le_left (1 / 4 : ℝ) (min (δ / 2) (c / 4))]⟩
    have hnt_box : un N + vec1AS (-t) ∈ unitBoxAS := by
      simp only [unitBoxAS, Set.mem_ofPred_eq, PiLp.add_apply, vec1AS_apply, hu0, zero_add]
      exact ⟨by linarith [min_le_left (1 / 4 : ℝ) (min (δ / 2) (c / 4))], by linarith⟩
    have hp := hball (y := un N + vec1AS t) (by
      rw [dist_eq_norm, add_sub_cancel_left, vec1AS_norm, abs_of_pos ht_pos]; exact ht_lt_δ)
    have hn := hball (y := un N + vec1AS (-t)) (by
      rw [dist_eq_norm, add_sub_cancel_left, vec1AS_norm, abs_neg, abs_of_pos ht_pos]
      exact ht_lt_δ)
    rw [hpsi_val _ hpt_box, EReal.coe_le_coe_iff, htoR, add_sub_cancel_left] at hp
    rw [hpsi_val _ hnt_box, EReal.coe_le_coe_iff, htoR, add_sub_cancel_left] at hn
    simp only [PiLp.add_apply, vec1AS_apply, hu0, zero_add, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, abs_of_pos ht_pos, abs_neg]
      at hp hn
    have he1 : η N (vec1AS t) = t * η N (vec1AS 1) := by
      rw [show vec1AS t = t • vec1AS 1 by simp [vec1AS_smul], map_smul, smul_eq_mul]
    have he2 : η N (vec1AS (-t)) = -t * η N (vec1AS 1) := by
      rw [vec1AS_neg, map_neg, he1, neg_mul]
    rw [vec1AS_norm, abs_of_pos ht_pos, he1] at hp
    rw [vec1AS_norm, abs_neg, abs_of_pos ht_pos, he2] at hn
    have ht_c : t ≤ c / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : t * η N (vec1AS 1) ≤ t * ((1 / 2 : ℝ) * t - (7 / 8 : ℝ) * c) := by nlinarith
    have h2 : t * (-η N (vec1AS 1)) ≤ t * ((1 / 2 : ℝ) * t - (7 / 8 : ℝ) * c) := by nlinarith
    nlinarith [ht_pos, abs_le.mp hη_bd.le]
  · rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · set t : ℝ := min (1 / 4) (min (δ / 2) (c / 4))
      have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ) (by positivity))
      have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      have ht_quarter : t ≤ 1 / 4 := min_le_left _ _
      have hun_t_neg : un N 0 - t < 0 := by linarith
      have hnt_box : un N + vec1AS (-t) ∈ unitBoxAS := by
        simp only [unitBoxAS, Set.mem_ofPred_eq, PiLp.add_apply, vec1AS_apply]
        exact ⟨by linarith [abs_le.mp hu_lt_half.le], by linarith⟩
      have hn := hball (y := un N + vec1AS (-t)) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1AS_norm, abs_neg, abs_of_pos ht_pos]
        exact ht_lt_δ)
      rw [hpsi_val _ hnt_box, EReal.coe_le_coe_iff, htoR, add_sub_cancel_left] at hn
      simp only [PiLp.add_apply, vec1AS_apply] at hn
      have he2 : η N (vec1AS (-t)) = -t * η N (vec1AS 1) := by
        rw [vec1AS_neg, map_neg, show vec1AS t = t • vec1AS 1 by simp [vec1AS_smul],
          map_smul, smul_eq_mul, neg_mul]
      rw [abs_of_neg hu_neg, show un N 0 + -t = un N 0 - t by ring, abs_of_neg hun_t_neg,
        vec1AS_norm, abs_neg, abs_of_pos ht_pos, he2] at hn
      have ht_c : t ≤ c / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hlow : un N 0 > -(c / 8) := (abs_lt.mp hu_lt_c).1
      have hbound : t * ((1 / 2 : ℝ) * c) ≤ t * η N (vec1AS 1) := by nlinarith
      have hη_ge : (1 / 2 : ℝ) * c ≤ η N (vec1AS 1) := le_of_mul_le_mul_left hbound ht_pos
      linarith [(abs_lt.mp hη_bd).2]
    · set t : ℝ := min (1 / 4) (min (δ / 2) (c / 4))
      have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ) (by positivity))
      have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      have ht_quarter : t ≤ 1 / 4 := min_le_left _ _
      have hun_t_pos : 0 < un N 0 + t := by linarith
      have hpt_box : un N + vec1AS t ∈ unitBoxAS := by
        simp only [unitBoxAS, Set.mem_ofPred_eq, PiLp.add_apply, vec1AS_apply]
        exact ⟨by linarith, by linarith [abs_le.mp hu_lt_half.le]⟩
      have hp := hball (y := un N + vec1AS t) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1AS_norm, abs_of_pos ht_pos]; exact ht_lt_δ)
      rw [hpsi_val _ hpt_box, EReal.coe_le_coe_iff, htoR, add_sub_cancel_left] at hp
      simp only [PiLp.add_apply, vec1AS_apply] at hp
      have he1 : η N (vec1AS t) = t * η N (vec1AS 1) := by
        rw [show vec1AS t = t • vec1AS 1 by simp [vec1AS_smul], map_smul, smul_eq_mul]
      rw [abs_of_pos hu_pos, abs_of_pos hun_t_pos, vec1AS_norm, abs_of_pos ht_pos, he1] at hp
      have ht_c : t ≤ c / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hhi : un N 0 < c / 8 := (abs_lt.mp hu_lt_c).2
      have hbound : t * ((1 / 2 : ℝ) * c) ≤ t * (-η N (vec1AS 1)) := by nlinarith
      have hη_le : η N (vec1AS 1) ≤ -((1 / 2 : ℝ) * c) := by nlinarith
      linarith [(abs_lt.mp hη_bd).1]

/-- Refutation of the subdifferential inclusion step `arxiv.tex:925`
(`∇f(x_{k+1}) + ∂g(x_{k+1})ᵀ λ_{k+1} + ∂r(x_{k+1}) ⊆ ∂_x ℒ_{αβ}(w_{k+1})`) in the nonsmooth
Section 3 setting under all standing Assumptions 1–6 and valid PLADA initialization/updates. -/
theorem refute_plada_subdiff_calc_step2 :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Dx Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasLipschitzGradF P Lf →
        HasBoundedDom P Dx → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu →
        IsPLADATrajectory P hp wSeq → IsPLADATrajectoryLit P hp wSeq →
        ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)),
          v ∈ convexSubdiff P.r (wSeq (k + 1)).x →
          w ∈ subgradMulSet P.g (wSeq (k + 1)).x (wSeq (k + 1)).lam →
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (∇ P.f (wSeq (k + 1)).x + v + w) ∈
              VariationalAnalysis.limitingSubdiff
                (fun x ↦ pplLagrangian P hp.alpha hp.beta x (wSeq (k + 1)).u
                  (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu)
                (wSeq (k + 1)).x := by
  intro h
  have hst := absShiftProb_standing
  have htr := absShiftSeq_isPLADA
  obtain ⟨hx1, hlam1_lt⟩ := absShiftSeq_one_vals
  have hv0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ convexSubdiff absShiftProb.r (absShiftSeq 1).x := by
    rw [hx1, show absShiftProb.r = Optimization.erealIndicator unitBoxAS from rfl,
      convexSubdiff_unitBoxAS_zero, Set.mem_singleton_iff]
  have hw0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      subgradMulSet absShiftProb.g (absShiftSeq 1).x (absShiftSeq 1).lam := by
    rw [hx1, mem_subgradMulSet_iff]
    refine ⟨fun _ ↦ 0, fun j ↦ by
      fin_cases j; change (0 : EuclideanSpace ℝ (Fin 1)) ∈ limitingSubgradVec _ 0
      simpa only [absShiftProb] using absShift_limitingSubgradVec_zero_zero, by simp⟩
  have hgrad1 : ∇ absShiftProb.f (absShiftSeq 1).x = 0 := by
    rw [hx1]
    have hg := hasGradientAt_quadAS (1 : ℝ) 0
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0) ^ 2) =
        absShiftProb.f := by
      ext z; simp only [absShiftProb]
    have h0 : vec1AS ((1 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
      ext i; simp [vec1AS]
    rw [heq, h0] at hg
    exact hg.gradient
  have hmem := h 1 1 absShiftProb 1 2 1 absShiftPLADAParams absShiftSeq
    hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2 absShiftSeq_hasBoundedMultipliers
    htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1 htr.2.2.2.2.1 htr.2.2.2.2.2 0 0 0 hv0 hw0
  rw [hgrad1, add_zero, add_zero, map_zero, hx1] at hmem
  exact not_zero_mem_limitingSubdiff_ppl_neg_lam hlam1_lt hmem

end AbsShiftCounterexample

end Papers.arxiv_2406_17107
