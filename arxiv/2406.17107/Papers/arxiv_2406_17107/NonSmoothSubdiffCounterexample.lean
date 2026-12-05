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
# Nonsmooth Subdifferential-Calculus Counterexamples for PLADA (`arXiv:2406.17107`)

Constructs two concrete one-dimensional nonsmooth optimization problems satisfying all standing
assumptions (`Assumptions 1–6`, including bounded multipliers `HasBoundedMultipliers`, valid
initialization, and both `IsPLADATrajectory` and `IsPLADATrajectoryLit`), refuting the invalid
limiting-subdifferential calculus steps used in the paper's proofs of Lemma 22
(`lem_upper_bound_primal_gradient_plada`) and Lemma 6 (`lem_rate_primal_stationarity_plada`):

1. `negAbsProb` (`f(x) = -½ x²`, `g(x) = -|x|`, `r = I_{[-1, 1]}`, `λ₀ = -1`): refutes
   `0 ∈ ∇f(x_k) + ∂g(x_{k+1})ᵀ λ_k + (1/η)(x_{k+1} - x_k) + ∂r(x_{k+1})` (`arxiv.tex:921`,
   `1127`), proved by `refute_plada_subdiff_calc_step1`.
2. `absShiftProb` (`f(x) = ½ x²`, `g(x) = |x| - 10`, `r = I_{[-1, 1]}`, `λ₀ = 1/1000`, `λ₁ < 0`):
   refutes `∇f(x_{k+1}) + ∂r(x_{k+1}) + ∂g(x_{k+1})ᵀ λ_{k+1} ⊆ ∂_x ℒ_{αβ}(w_{k+1})`
   (`arxiv.tex:925`), proved by `refute_plada_subdiff_calc_step2`.

Although the Section 3 subgradient norm bound `lem_upper_bound_primal_gradient_plada` itself holds
via variational penalization (`SoundLemmas.lean`), these calculus inclusions fail in the presence
of nonsmooth constraints and negative multipliers.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

/-! ### 1. Common 1D Box Geometry and Limiting-Subdifferential Helpers -/

section Helpers1D

private noncomputable def vec1NS (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ s)

@[simp]
private theorem vec1NS_apply (s : ℝ) (i : Fin 1) : vec1NS s i = s := rfl

private theorem norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

private theorem norm_sq_fin1_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private theorem inner_fin1_eq (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem vec1NS_norm_eq (s : ℝ) : ‖vec1NS s‖ = |s| := by
  rw [norm_fin1_eq_abs, vec1NS_apply]

private theorem vec1NS_smul (t s : ℝ) : t • vec1NS s = vec1NS (t * s) := by
  ext i; simp [vec1NS]

private theorem vec1NS_neg (t : ℝ) : vec1NS (-t) = -vec1NS t := by
  ext i; simp [vec1NS]

private def unitBoxNS : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1}

private theorem unitBoxNS_eq_productSet :
    unitBoxNS = Optimization.productSet (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
  ext x; rw [Optimization.mem_productSet_iff]
  exact ⟨fun hx k ↦ by fin_cases k; exact hx, fun hx ↦ hx 0⟩

private theorem unitBoxNS_isClosed : IsClosed unitBoxNS := by
  rw [unitBoxNS_eq_productSet]
  exact Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

private theorem unitBoxNS_convex : Convex ℝ unitBoxNS := by
  rw [unitBoxNS_eq_productSet]
  exact Optimization.convex_productSet fun _ ↦ convex_Icc (-1 : ℝ) 1

private theorem unitBoxNS_isCompact : IsCompact unitBoxNS := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    unitBoxNS_isClosed fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
  exact abs_le.mpr hx

private theorem unitBoxNS_isProperClosedConvex :
    IsProperClosedConvex (Optimization.erealIndicator unitBoxNS) := by
  rw [isProperClosedConvex_iff]
  refine ⟨TauCeti.isProper_iff.mpr
    ⟨fun x ↦ Optimization.erealIndicator_ne_bot unitBoxNS x,
     ⟨0, by
       rw [Optimization.erealIndicator_of_mem (by simp [unitBoxNS])]
       exact EReal.coe_ne_top 0⟩⟩,
    ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    rcases eq_or_ne a ⊤ with rfl | hatop
    · convert isClosed_univ using 1; ext x; simp
    · by_cases ha : (0 : EReal) ≤ a
      · convert unitBoxNS_isClosed using 1
        ext x; by_cases hx : x ∈ unitBoxNS <;> simp [ha, hatop, hx]
      · convert isClosed_empty using 1
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        by_cases hx : x ∈ unitBoxNS
        · rw [Optimization.erealIndicator_of_mem hx]; exact ha
        · rw [Optimization.erealIndicator_of_notMem hx]
          exact not_le_of_gt (lt_top_iff_ne_top.mpr hatop)
  · intro p hp q hq a b ha hb hab
    have hp_mem : p.1 ∈ unitBoxNS := by
      by_contra h
      change Optimization.erealIndicator unitBoxNS p.1 ≤ (p.2 : EReal) at hp
      rw [Optimization.erealIndicator_of_notMem h] at hp
      exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top p.2)).not_ge hp
    have hq_mem : q.1 ∈ unitBoxNS := by
      by_contra h
      change Optimization.erealIndicator unitBoxNS q.1 ≤ (q.2 : EReal) at hq
      rw [Optimization.erealIndicator_of_notMem h] at hq
      exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top q.2)).not_ge hq
    have hp0 : (0 : EReal) ≤ (p.2 : EReal) := by
      change Optimization.erealIndicator unitBoxNS p.1 ≤ (p.2 : EReal) at hp
      rwa [Optimization.erealIndicator_of_mem hp_mem] at hp
    have hq0 : (0 : EReal) ≤ (q.2 : EReal) := by
      change Optimization.erealIndicator unitBoxNS q.1 ≤ (q.2 : EReal) at hq
      rwa [Optimization.erealIndicator_of_mem hq_mem] at hq
    rw [EReal.coe_nonneg] at hp0 hq0
    have hm : a • p.1 + b • q.1 ∈ unitBoxNS := unitBoxNS_convex hp_mem hq_mem ha hb hab
    change Optimization.erealIndicator unitBoxNS (a • p.1 + b • q.1) ≤
      ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [Optimization.erealIndicator_of_mem hm, EReal.coe_nonneg]
    exact add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0)

private theorem effDom_erealIndicator_unitBoxNS :
    effDom (Optimization.erealIndicator unitBoxNS) = unitBoxNS := by
  ext x
  rw [mem_effDom_iff, ne_eq, Optimization.erealIndicator_eq_top_iff, not_not]

private theorem hasBoundedDom_unitBoxNS (P : FuncConstrainedProb 1 1)
    (hP : P.r = Optimization.erealIndicator unitBoxNS) :
    HasBoundedDom P 2 := by
  rw [hasBoundedDom_iff, hP, effDom_erealIndicator_unitBoxNS]
  refine ⟨⟨0, by simp [unitBoxNS]⟩, unitBoxNS_isCompact, fun x hx x' hx' ↦ ?_⟩
  rw [norm_fin1_eq_abs, PiLp.sub_apply]
  exact abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩

private theorem convexSubdiff_unitBoxNS_zero :
    convexSubdiff (Optimization.erealIndicator unitBoxNS) 0 = {0} := by
  ext v
  rw [mem_convexSubdiff_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, h⟩
    have hpos := h (vec1NS (1 / 2))
    have hneg := h (vec1NS (-(1 / 2)))
    have hp_mem : vec1NS (1 / 2) ∈ unitBoxNS := by simp [unitBoxNS]; norm_num
    have hn_mem : vec1NS (-(1 / 2)) ∈ unitBoxNS := by simp [unitBoxNS]; norm_num
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitBoxNS := by simp [unitBoxNS]
    rw [Optimization.erealIndicator_of_mem h0_mem, Optimization.erealIndicator_of_mem hp_mem,
      zero_add, EReal.coe_nonpos] at hpos
    rw [Optimization.erealIndicator_of_mem h0_mem, Optimization.erealIndicator_of_mem hn_mem,
      zero_add, EReal.coe_nonpos] at hneg
    have hip : ⟪vec1NS (1 / 2) - 0, v⟫_ℝ = (1 / 2 : ℝ) * v 0 := by
      rw [sub_zero, inner_fin1_eq, vec1NS_apply]
    have hin : ⟪vec1NS (-(1 / 2)) - 0, v⟫_ℝ = -(1 / 2 : ℝ) * v 0 := by
      rw [sub_zero, inner_fin1_eq, vec1NS_apply]
    rw [hip] at hpos
    rw [hin] at hneg
    ext i; fin_cases i; change v 0 = 0; linarith
  · rintro rfl
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitBoxNS := by simp [unitBoxNS]
    refine ⟨Optimization.erealIndicator_ne_bot _ _, ?_, fun y ↦ ?_⟩
    · rw [Optimization.erealIndicator_of_mem h0_mem]; exact EReal.coe_ne_top 0
    · rw [Optimization.erealIndicator_of_mem h0_mem, inner_zero_right, EReal.coe_zero, add_zero]
      by_cases hy : y ∈ unitBoxNS
      · rw [Optimization.erealIndicator_of_mem hy]
      · rw [Optimization.erealIndicator_of_notMem hy]; exact le_top

private theorem clampQuad_min_on_Icc {a b c s0 : ℝ} (ha : a ≤ b) (hc : 0 < c)
    (s : ℝ) (hs : s ∈ Set.Icc a b) :
    c * (max a (min b s0) - s0) ^ 2 ≤ c * (s - s0) ^ 2 := by
  set u := max a (min b s0)
  have hprod : 0 ≤ (u - s0) * (s - u) := by
    by_cases h1 : s0 ≤ a
    · have hu_eq : u = a := by
        dsimp only [u]; rw [min_eq_right (h1.trans ha), max_eq_left h1]
      rw [hu_eq]
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hs.1)
    · push Not at h1
      by_cases h2 : b ≤ s0
      · have hu_eq : u = b := by
          dsimp only [u]; rw [min_eq_left h2, max_eq_right ha]
        rw [hu_eq]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2) (sub_nonpos.mpr hs.2)
      · push Not at h2
        have hu_eq : u = s0 := by
          dsimp only [u]; rw [min_eq_right h2.le, max_eq_right h1.le]
        rw [hu_eq, sub_self, zero_mul]
  have hid : (s - s0) ^ 2 - (u - s0) ^ 2 = (s - u) ^ 2 + 2 * ((u - s0) * (s - u)) := by ring
  nlinarith [sq_nonneg (s - u)]

private theorem quad_min_on_Icc {c lin x0 a b : ℝ} (ha : a ≤ b) (hc : 0 < c) :
    let u := max a (min b (x0 - lin / (2 * c)))
    ∀ s ∈ Set.Icc a b,
      lin * u + c * (u - x0) ^ 2 ≤ lin * s + c * (s - x0) ^ 2 := by
  intro u s hs
  set center : ℝ := x0 - lin / (2 * c)
  have hcomp : ∀ t : ℝ, lin * t + c * (t - x0) ^ 2 =
      c * (t - center) ^ 2 + (lin * x0 - lin ^ 2 / (4 * c)) := by
    intro t; dsimp only [center]; field_simp [hc.ne']; ring
  rw [hcomp u, hcomp s]
  have hle := clampQuad_min_on_Icc ha hc (s0 := center) s hs
  dsimp only [u, center] at hle ⊢
  linarith

private theorem hasGradientAt_quad1D (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * (z 0) ^ 2)
      (vec1NS (a * x 0)) x := by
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
  change (a / 2) * (x 0 * z 0 + x 0 * z 0) = ⟪vec1NS (a * x 0), z⟫_ℝ
  rw [inner_fin1_eq, vec1NS_apply]; ring

private theorem frechetSubdiff_negAbs_zero_empty :
    VariationalAnalysis.frechetSubdiff
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((-|z 0| : ℝ) : EReal)) 0 = ∅ := by
  ext ξ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hξ
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hξ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hξ (1 / 2) (by norm_num))
  set t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hp := hball (y :=
    vec1NS t) (by rw [dist_zero_right, vec1NS_norm_eq, abs_of_pos ht_pos]; exact ht_lt)
  have hn := hball (y := vec1NS (-t))
    (by rw [dist_zero_right, vec1NS_norm_eq, abs_neg, abs_of_pos ht_pos]; exact ht_lt)
  simp only [PiLp.zero_apply, abs_zero, neg_zero, sub_zero, vec1NS_apply,
    abs_of_pos ht_pos, abs_neg] at hp hn
  rw [vec1NS_norm_eq, abs_of_pos ht_pos] at hp
  rw [vec1NS_norm_eq, abs_neg, abs_of_pos ht_pos] at hn
  have he1 : ξ (vec1NS t) = t * ξ (vec1NS 1) := by
    rw [show vec1NS t = t • vec1NS 1 by simp [vec1NS_smul], map_smul, smul_eq_mul]
  have he2 : ξ (vec1NS (-t)) = -t * ξ (vec1NS 1) := by
    rw [vec1NS_neg, map_neg, he1, neg_mul]
  rw [he1] at hp
  rw [he2] at hn
  have hp' : ξ (vec1NS 1) ≤ -(1 / 2) := by nlinarith
  have hn' : (1 / 2 : ℝ) ≤ ξ (vec1NS 1) := by nlinarith
  linarith

private theorem frechetSubdiff_negAbs_nonzero_eval {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0)
    {ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))}
    (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((-|z 0| : ℝ) : EReal)) x) :
    |ξ (vec1NS 1)| = 1 := by
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hξ
  have happrox : ∀ ε > (0 : ℝ),
      (x 0 > 0 → |ξ (vec1NS 1) + 1| ≤ ε) ∧ (x 0 < 0 → |ξ (vec1NS 1) - 1| ≤ ε) := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hξ ε hε)
    constructor
    · intro hxpos
      set t : ℝ := min (x 0 / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (half_pos hxpos) (half_pos hδ)
      have ht_lt : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      have hxp : 0 < x 0 + t := by linarith
      have hxn : 0 < x 0 - t := by
        have h1 : t ≤ x 0 / 2 := min_le_left _ _
        linarith
      have hp := hball (y := x + vec1NS t) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1NS_norm_eq, abs_of_pos ht_pos]; exact ht_lt)
      have hn := hball (y := x + vec1NS (-t)) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1NS_norm_eq, abs_neg,
          abs_of_pos ht_pos]; exact ht_lt)
      simp only [add_sub_cancel_left, PiLp.add_apply, vec1NS_apply] at hp hn
      have he1 : ξ (vec1NS t) = t * ξ (vec1NS 1) := by
        rw [show vec1NS t = t • vec1NS 1 by simp [vec1NS_smul], map_smul, smul_eq_mul]
      have he2 : ξ (vec1NS (-t)) = -t * ξ (vec1NS 1) := by
        rw [vec1NS_neg, map_neg, he1, neg_mul]
      rw [abs_of_pos hxpos, abs_of_pos hxp, vec1NS_norm_eq, abs_of_pos ht_pos, he1] at hp
      rw [abs_of_pos hxpos, show x 0 + -t = x 0 - t by ring, abs_of_pos hxn,
        vec1NS_norm_eq, abs_neg, abs_of_pos ht_pos, he2] at hn
      have h1 : t * (ξ (vec1NS 1) + 1) ≤ ε * t := by linarith
      have h2 : t * (-(ξ (vec1NS 1) + 1)) ≤ ε * t := by linarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · intro hxneg
      set t : ℝ := min (-(x 0) / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (half_pos (neg_pos.mpr hxneg)) (half_pos hδ)
      have ht_lt : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      have hxp : x 0 + t < 0 := by
        have h1 : t ≤ -(x 0) / 2 := min_le_left _ _
        linarith
      have hxn : x 0 - t < 0 := by linarith
      have hp := hball (y := x + vec1NS t) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1NS_norm_eq, abs_of_pos ht_pos]; exact ht_lt)
      have hn := hball (y := x + vec1NS (-t)) (by
        rw [dist_eq_norm, add_sub_cancel_left, vec1NS_norm_eq, abs_neg,
          abs_of_pos ht_pos]; exact ht_lt)
      simp only [add_sub_cancel_left, PiLp.add_apply, vec1NS_apply] at hp hn
      have he1 : ξ (vec1NS t) = t * ξ (vec1NS 1) := by
        rw [show vec1NS t = t • vec1NS 1 by simp [vec1NS_smul], map_smul, smul_eq_mul]
      have he2 : ξ (vec1NS (-t)) = -t * ξ (vec1NS 1) := by
        rw [vec1NS_neg, map_neg, he1, neg_mul]
      rw [abs_of_neg hxneg, abs_of_neg hxp, vec1NS_norm_eq, abs_of_pos ht_pos, he1] at hp
      rw [abs_of_neg hxneg, show x 0 + -t = x 0 - t by ring, abs_of_neg hxn,
        vec1NS_norm_eq, abs_neg, abs_of_pos ht_pos, he2] at hn
      have h1 : t * (ξ (vec1NS 1) - 1) ≤ ε * t := by linarith
      have h2 : t * (-(ξ (vec1NS 1) - 1)) ≤ ε * t := by linarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have hzero : |ξ (vec1NS 1) - 1| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      by_contra hlt
      push Not at hlt
      have hbd := (happrox (|ξ (vec1NS 1) - 1| / 2) (half_pos hlt)).2 hxneg
      linarith
    have heq : ξ (vec1NS 1) = 1 := sub_eq_zero.mp (abs_eq_zero.mp hzero)
    rw [heq, abs_one]
  · have hzero : |ξ (vec1NS 1) + 1| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      by_contra hlt
      push Not at hlt
      have hbd := (happrox (|ξ (vec1NS 1) + 1| / 2) (half_pos hlt)).1 hxpos
      linarith
    have heq : ξ (vec1NS 1) = -1 := eq_neg_of_add_eq_zero_left (abs_eq_zero.mp hzero)
    rw [heq, abs_neg, abs_one]

private theorem limitingSubgradVec_negAbs_abs_eq_one (x d : EuclideanSpace ℝ (Fin 1))
    (hd : d ∈ limitingSubgradVec (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|) x) :
    |d 0| = 1 := by
  rw [mem_limitingSubgradVec_iff, VariationalAnalysis.mem_limitingSubdiff_iff] at hd
  rcases hd with ⟨_, _, u, η, hmem, _, _, hlim⟩
  have heval : ∀ n : ℕ, |η n (vec1NS 1)| = 1 := fun n ↦ by
    by_cases hn : u n 0 = 0
    · have hu0 : u n = 0 := by ext i; fin_cases i; exact hn
      have hem := hmem n
      rw [hu0, frechetSubdiff_negAbs_zero_empty] at hem
      exact False.elim hem
    · exact frechetSubdiff_negAbs_nonzero_eval hn (hmem n)
  have htend : Tendsto (fun n ↦ |η n (vec1NS 1)|) atTop
      (𝓝 |(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) d) (vec1NS 1)|) :=
    ((ContinuousLinearMap.apply ℝ ℝ (vec1NS 1)).continuous.tendsto _ |>.comp hlim).abs
  have hd_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) d) (vec1NS 1) = d 0 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_fin1_eq, vec1NS_apply, mul_one]
  rw [hd_eq] at htend
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 |d 0|) := by
    simpa [heval] using htend
  exact (tendsto_const_nhds_iff.mp h1).symm

private theorem negAbs_limitingSubgradVec_nonempty (x : EuclideanSpace ℝ (Fin 1)) :
    (limitingSubgradVec (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|) x).Nonempty := by
  by_cases hx : x 0 = 0
  · have hx0 : x = 0 := by ext i; fin_cases i; exact hx
    rw [hx0]
    refine ⟨vec1NS (-1), ?_⟩
    rw [mem_limitingSubgradVec_iff, VariationalAnalysis.mem_limitingSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      fun n ↦ vec1NS (1 / ((n : ℝ) + 1)),
      fun _ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1NS (-1)),
      fun n ↦ ?_, ?_, ?_, tendsto_const_nhds⟩
    · have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z 0)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1NS (-1)))
          (vec1NS (1 / ((n : ℝ) + 1))) := by
        have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0))
            (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) (vec1NS (1 / ((n : ℝ) + 1))) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg
        refine hp.congr_fderiv ?_
        ext z
        simp only [neg_apply, InnerProductSpace.toDual_apply_apply]
        change -(z 0) = ⟪vec1NS (-1), z⟫_ℝ
        rw [inner_fin1_eq, vec1NS_apply]; ring
      have hev : (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|) =ᶠ[𝓝 (vec1NS (1 / ((n : ℝ) + 1)))]
          (fun z ↦ -z 0) := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
        filter_upwards [hopen.mem_nhds hn_pos] with z hz
        rw [abs_of_pos hz]
      have hfd_abs := hfd.congr_of_eventuallyEq hev
      have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∈
          VariationalAnalysis.frechetSubdiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal))
            (vec1NS (1 / ((n : ℝ) + 1))) :=
        VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
          (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
          (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      have hmem := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (f := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal))
        (ξ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1NS (-1))) hfd_abs).mpr
        (by simpa only [sub_self] using h0)
      simpa only [zero_add] using hmem
    · have h1d : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine h1d.congr fun n ↦ ?_
      rw [sub_zero, vec1NS_norm_eq, abs_of_pos (by positivity)]
    · have h1d0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1d : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1d0.neg
      simp only [EReal.toReal_coe, PiLp.zero_apply, abs_zero, neg_zero]
      refine h1d.congr fun n ↦ ?_
      rw [vec1NS_apply, abs_of_pos (by positivity)]
  · rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · refine ⟨vec1NS 1, ?_⟩
      rw [mem_limitingSubgradVec_iff]
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ ?_
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const
      have hev : (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|) =ᶠ[𝓝 x] (fun z ↦ z 0) := by
        filter_upwards [hopen.mem_nhds hxneg] with z hz
        rw [abs_of_neg hz, neg_neg]
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1NS 1)) x := by
        have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
        refine (hp.congr_of_eventuallyEq hev).congr_fderiv ?_
        ext z
        simp only [InnerProductSpace.toDual_apply_apply]
        change z 0 = ⟪vec1NS 1, z⟫_ℝ
        rw [inner_fin1_eq, vec1NS_apply, one_mul]
      have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∈
          VariationalAnalysis.frechetSubdiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)) x :=
        VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
          (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
          (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      have hmem := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (f := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal))
        (ξ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1NS 1)) hfd).mpr
        (by simpa only [sub_self] using h0)
      simpa only [zero_add] using hmem
    · refine ⟨vec1NS (-1), ?_⟩
      rw [mem_limitingSubgradVec_iff]
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ ?_
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      have hev : (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|) =ᶠ[𝓝 x] (fun z ↦ -z 0) := by
        filter_upwards [hopen.mem_nhds hxpos] with z hz
        rw [abs_of_pos hz]
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1NS (-1))) x := by
        have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0))
            (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg
        refine (hp.congr_of_eventuallyEq hev).congr_fderiv ?_
        ext z
        simp only [neg_apply, InnerProductSpace.toDual_apply_apply]
        change -(z 0) = ⟪vec1NS (-1), z⟫_ℝ
        rw [inner_fin1_eq, vec1NS_apply]; ring
      have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ∈
          VariationalAnalysis.frechetSubdiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)) x :=
        VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
          (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
          (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      have hmem := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (f := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal))
        (ξ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1NS (-1))) hfd).mpr
        (by simpa only [sub_self] using h0)
      simpa only [zero_add] using hmem

end Helpers1D

/-! ### 2. Counterexample 1 (`negAbsProb`): Refuting `arxiv.tex:921, 1127` -/

section NegAbsCounterexample

/-- First nonsmooth counterexample problem (`n = 1`, `m = 1`):
`f(x) = -½ x²`, `g(x) = -|x|`, `r = I_{[-1, 1]}`. -/
noncomputable def negAbsProb : FuncConstrainedProb 1 1 where
  f x := -(1 / 2 : ℝ) * (x 0) ^ 2
  g x := WithLp.toLp 2 (fun _ : Fin 1 ↦ -|x 0|)
  r x := Optimization.erealIndicator unitBoxNS x

/-- PLADA parameters for `negAbsProb`: `α = 2`, `β = 1/2` (`ρ = 1`), `η = 1/5`, `τ = 1/4`,
`σ₀ = 1`, `κ = 1/10`, `Lf = 1`, `Mg = 1`. -/
noncomputable def negAbsPLADAParams : PLADAParams (1 : ℝ) (1 : ℝ) where
  alpha := 2
  beta := 1 / 2
  eta := 1 / 5
  tau := 1 / 4
  sigma0 := 1
  kappa := 1 / 10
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

/-- Initial state `w₀ = (0, 0, 0, -1, -1)` for `negAbsProb`. -/
noncomputable def negAbsW0 : AlgoState 1 1 where
  x := 0
  u := 0
  z := 0
  lam := vec1NS (-1)
  mu := vec1NS (-1)

private noncomputable def negAbsObj1D (x0 lam0 s : ℝ) : ℝ :=
  (-x0) * s + lam0 * (-|s|) + (5 / 2 : ℝ) * (s - x0) ^ 2

private noncomputable def negAbsArgmin1D (x0 lam0 : ℝ) : ℝ :=
  let sp := max (0 : ℝ) (min (1 : ℝ) (x0 + (1 / 5 : ℝ) * (x0 + lam0)))
  let sn := max (-1 : ℝ) (min (0 : ℝ) (x0 + (1 / 5 : ℝ) * (x0 - lam0)))
  if negAbsObj1D x0 lam0 sp ≤ negAbsObj1D x0 lam0 sn then sp else sn

private theorem negAbsArgmin1D_mem (x0 lam0 : ℝ) :
    negAbsArgmin1D x0 lam0 ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [negAbsArgmin1D]
  split_ifs
  · exact ⟨le_trans (by norm_num) (le_max_left _ _), max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (le_trans (min_le_left _ _) (by norm_num))⟩

private theorem negAbsArgmin1D_zero_of_nonpos {lam0 : ℝ} (hlam : lam0 ≤ 0) :
    negAbsArgmin1D 0 lam0 = 0 := by
  dsimp only [negAbsArgmin1D]
  have h1 : 0 + (1 / 5 : ℝ) * (0 + lam0) ≤ 0 := by linarith
  have h2 : 0 ≤ 0 + (1 / 5 : ℝ) * (0 - lam0) := by linarith
  have hsp : max (0 : ℝ) (min (1 : ℝ) (0 + (1 / 5 : ℝ) * (0 + lam0))) = 0 := by
    rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1]
  have hsn : max (-1 : ℝ) (min (0 : ℝ) (0 + (1 / 5 : ℝ) * (0 - lam0))) = 0 := by
    rw [min_eq_left h2, max_eq_right (by norm_num)]
  rw [hsp, hsn]
  simp

private theorem negAbsArgmin1D_isMin (x0 lam0 s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    negAbsObj1D x0 lam0 (negAbsArgmin1D x0 lam0) ≤ negAbsObj1D x0 lam0 s := by
  set sp := max (0 : ℝ) (min (1 : ℝ) (x0 + (1 / 5 : ℝ) * (x0 + lam0)))
  set sn := max (-1 : ℝ) (min (0 : ℝ) (x0 + (1 / 5 : ℝ) * (x0 - lam0)))
  have hsp : ∀ y ∈ Set.Icc (0 : ℝ) 1, negAbsObj1D x0 lam0 sp ≤ negAbsObj1D x0 lam0 y := by
    intro y hy
    have hq := quad_min_on_Icc (c := (5 / 2 : ℝ)) (lin := -(x0 + lam0)) (x0 := x0)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) y hy
    have hsp_eq : sp = max (0 : ℝ) (min (1 : ℝ) (x0 - (-(x0 + lam0)) / (2 * (5 / 2 : ℝ)))) := by
      dsimp only [sp]; congr 2; ring
    have hsp_mem : sp ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [← hsp_eq] at hq
    have hs_eq : negAbsObj1D x0 lam0 sp = -(x0 + lam0) * sp + (5 / 2 : ℝ) * (sp - x0) ^ 2 := by
      dsimp only [negAbsObj1D]; rw [abs_of_nonneg hsp_mem.1]; ring
    have hy_eq : negAbsObj1D x0 lam0 y = -(x0 + lam0) * y + (5 / 2 : ℝ) * (y - x0) ^ 2 := by
      dsimp only [negAbsObj1D]; rw [abs_of_nonneg hy.1]; ring
    rw [hs_eq, hy_eq]; exact hq
  have hsn : ∀ y ∈ Set.Icc (-1 : ℝ) 0, negAbsObj1D x0 lam0 sn ≤ negAbsObj1D x0 lam0 y := by
    intro y hy
    have hq := quad_min_on_Icc (c := (5 / 2 : ℝ)) (lin := -(x0 - lam0)) (x0 := x0)
      (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num) y hy
    have hsn_eq : sn = max (-1 : ℝ) (min (0 : ℝ) (x0 - (-(x0 - lam0)) / (2 * (5 / 2 : ℝ)))) := by
      dsimp only [sn]; congr 2; ring
    have hsn_mem : sn ∈ Set.Icc (-1 : ℝ) 0 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [← hsn_eq] at hq
    have hs_eq : negAbsObj1D x0 lam0 sn = -(x0 - lam0) * sn + (5 / 2 : ℝ) * (sn - x0) ^ 2 := by
      dsimp only [negAbsObj1D]; rw [abs_of_nonpos hsn_mem.2]; ring
    have hy_eq : negAbsObj1D x0 lam0 y = -(x0 - lam0) * y + (5 / 2 : ℝ) * (y - x0) ^ 2 := by
      dsimp only [negAbsObj1D]; rw [abs_of_nonpos hy.2]; ring
    rw [hs_eq, hy_eq]; exact hq
  dsimp only [negAbsArgmin1D]
  split_ifs with hle
  · rcases le_total 0 s with hs0 | hs0
    · exact hsp s ⟨hs0, hs.2⟩
    · exact hle.trans (hsn s ⟨hs.1, hs0⟩)
  · rcases le_total 0 s with hs0 | hs0
    · exact (le_of_not_ge hle).trans (hsp s ⟨hs0, hs.2⟩)
    · exact hsn s ⟨hs.1, hs0⟩

private noncomputable def negAbsPLADAStep (k : ℕ) (w : AlgoState 1 1) : AlgoState 1 1 :=
  let x1 := vec1NS (negAbsArgmin1D (w.x 0) (w.lam 0))
  let u1 := Optimization.metricProj (nonnegOrthant 1) (w.u - (1 / 4 : ℝ) • w.lam)
  let sig := pladaSigma 1 1 (pladaDelta (1 / 10 : ℝ) k) w.lam w.mu
  let mu1 := w.mu + sig • (w.lam - w.mu)
  let lam1 := mu1 + (1 : ℝ) • (negAbsProb.g x1 + u1)
  ⟨x1, u1, optZ 2 lam1 mu1, lam1, mu1⟩

/-- Explicit deterministic PLADA trajectory starting from `negAbsW0` for `negAbsProb`. -/
noncomputable def negAbsSeq : ℕ → AlgoState 1 1
  | 0 => negAbsW0
  | k + 1 => negAbsPLADAStep k (negAbsSeq k)

private theorem negAbsProb_standing :
    IsProperClosedConvex negAbsProb.r ∧
      HasKKTAssumption negAbsProb ∧
      HasLipschitzGradF negAbsProb 1 ∧
      HasBoundedDom negAbsProb 2 ∧
      HasBoundedSubgradG negAbsProb 1 := by
  refine ⟨unitBoxNS_isProperClosedConvex, ?_, ?_,
    hasBoundedDom_unitBoxNS negAbsProb rfl, ?_⟩
  · rw [hasKKTAssumption_iff]
    refine ⟨0, 0, ?_, ?_⟩
    · rw [mem_effDom_iff, negAbsProb]; change Optimization.erealIndicator unitBoxNS 0 ≠ ⊤
      rw [Optimization.erealIndicator_of_mem (by simp [unitBoxNS])]; exact EReal.coe_ne_top 0
    · rw [isKKTPoint_iff]
      refine ⟨by rw [mem_nonnegOrthant_iff]; intro _; exact le_rfl, ?_,
        fun j ↦ by simp [negAbsProb], fun j ↦ by simp⟩
      refine ⟨0, ?_, 0, ?_, ?_⟩
      · rw [show negAbsProb.r = Optimization.erealIndicator unitBoxNS from rfl,
          convexSubdiff_unitBoxNS_zero, Set.mem_singleton_iff]
      · obtain ⟨d0, hd0⟩ := negAbs_limitingSubgradVec_nonempty 0
        rw [mem_subgradMulSet_iff]
        exact ⟨fun _ ↦ d0, fun j ↦ by fin_cases j; exact hd0, by simp⟩
      · have hgrad0 : ∇ negAbsProb.f 0 = 0 := by
          have hg := hasGradientAt_quad1D (-1 : ℝ) 0
          have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (-1 / 2 : ℝ) * (z 0) ^ 2) =
              negAbsProb.f := by
            ext z; simp only [negAbsProb]; ring
          have h0 : vec1NS ((-1 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
            ext i; simp [vec1NS]
          rw [heq, h0] at hg
          exact hg.gradient
        rw [hgrad0, add_zero, add_zero]
  · have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt negAbsProb.f (vec1NS (-x 0)) x :=
      fun x ↦ by
        have hg := hasGradientAt_quad1D (-1 : ℝ) x
        have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (-1 / 2 : ℝ) * (z 0) ^ 2) =
            negAbsProb.f := by
          ext z; simp only [negAbsProb]; ring
        rw [heq, neg_one_mul] at hg
        exact hg
    rw [hasLipschitzGradF_iff]
    refine ⟨by norm_num, fun x _ ↦ (hgrad x).differentiableAt, fun x _ x' _ ↦ ?_⟩
    rw [(hgrad x).gradient, (hgrad x').gradient, one_mul, norm_fin1_eq_abs, norm_fin1_eq_abs,
      PiLp.sub_apply, PiLp.sub_apply, vec1NS_apply, vec1NS_apply]
    rw [show -x 0 - -x' 0 = -(x 0 - x' 0) by ring, abs_neg]
  · rw [hasBoundedSubgradG_iff]
    refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
    · refine Continuous.continuousOn ?_
      change Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ vec1NS (-|x 0|))
      rw [continuous_iff_continuousAt]
      intro x
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.comp
        (continuousAt_pi.mpr fun _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.abs.neg)
    · intro x _ j; fin_cases j
      exact negAbs_limitingSubgradVec_nonempty x
    · intro x _ d hd
      have h0 : |d 0 0| = 1 := limitingSubgradVec_negAbs_abs_eq_one x (d 0) (hd 0)
      simp [norm_sq_fin1_eq, h0]
    · intro x _ x' _
      rw [one_mul, norm_fin1_eq_abs, norm_fin1_eq_abs, PiLp.sub_apply, PiLp.sub_apply]
      change |(-|x 0|) - (-|x' 0|)| ≤ |x 0 - x' 0|
      rw [show -|x 0| - -|x' 0| = |x' 0| - |x 0| by ring, abs_sub_comm]
      exact abs_abs_sub_abs_le_abs_sub (x 0) (x' 0)

private theorem negAbsSeq_isPLADA :
    (negAbsSeq 0).x ∈ effDom negAbsProb.r ∧
      (negAbsSeq 0).u ∈ nonnegOrthant 1 ∧
      (negAbsSeq 0).lam = optLambda negAbsProb (rhoParam negAbsPLADAParams.alpha
        negAbsPLADAParams.beta) (negAbsSeq 0).x (negAbsSeq 0).u (negAbsSeq 0).mu ∧
      (negAbsSeq 0).z = optZ negAbsPLADAParams.alpha (negAbsSeq 0).lam (negAbsSeq 0).mu ∧
      IsPLADATrajectory negAbsProb negAbsPLADAParams negAbsSeq ∧
      IsPLADATrajectoryLit negAbsProb negAbsPLADAParams negAbsSeq := by
  have hrho : rhoParam negAbsPLADAParams.alpha negAbsPLADAParams.beta = 1 := by
    rw [rhoParam_def, negAbsPLADAParams]; norm_num
  have htraj : IsPLADATrajectory negAbsProb negAbsPLADAParams negAbsSeq := by
    rw [isPLADATrajectory_iff]
    intro k
    dsimp only
    change IsMinOn (pladaXSubprobObj negAbsProb (1 / 5) (negAbsSeq k).x (negAbsSeq k).lam)
        Set.univ (negAbsSeq (k + 1)).x ∧ _
    refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · intro y _
      by_cases hy : y ∈ unitBoxNS
      · have hx_mem : (negAbsSeq (k + 1)).x ∈ unitBoxNS := by
          change negAbsArgmin1D ((negAbsSeq k).x 0) ((negAbsSeq k).lam 0) ∈ Set.Icc (-1 : ℝ) 1
          exact negAbsArgmin1D_mem _ _
        change pladaXSubprobObj negAbsProb (1 / 5) (negAbsSeq k).x (negAbsSeq k).lam
            (negAbsSeq (k + 1)).x ≤
          pladaXSubprobObj negAbsProb (1 / 5) (negAbsSeq k).x (negAbsSeq k).lam y
        rw [pladaXSubprobObj_def, pladaXSubprobObj_def]
        change ((_ : ℝ) : EReal) + Optimization.erealIndicator unitBoxNS (negAbsSeq (k + 1)).x ≤
          ((_ : ℝ) : EReal) + Optimization.erealIndicator unitBoxNS y
        rw [Optimization.erealIndicator_of_mem hx_mem, Optimization.erealIndicator_of_mem hy]
        change ((_ : ℝ) : EReal) + ((0 : ℝ) : EReal) ≤ ((_ : ℝ) : EReal) + ((0 : ℝ) : EReal)
        rw [EReal.coe_zero, add_zero, add_zero, EReal.coe_le_coe_iff]
        have hgrad : ∇ negAbsProb.f (negAbsSeq k).x = vec1NS (-(negAbsSeq k).x 0) := by
          have hg := hasGradientAt_quad1D (-1 : ℝ) (negAbsSeq k).x
          have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (-1 / 2 : ℝ) * (z 0) ^ 2) =
              negAbsProb.f := by
            ext z; simp only [negAbsProb]; ring
          rw [heq, neg_one_mul] at hg
          exact hg.gradient
        have h1 : ∀ z : EuclideanSpace ℝ (Fin 1),
            ⟪∇ negAbsProb.f (negAbsSeq k).x, z⟫_ℝ +
              ⟪(negAbsSeq k).lam, negAbsProb.g z⟫_ℝ +
              (1 / (2 * (1 / 5 : ℝ))) * ‖z - (negAbsSeq k).x‖ ^ 2 =
            negAbsObj1D ((negAbsSeq k).x 0) ((negAbsSeq k).lam 0) (z 0) := fun z ↦ by
          rw [hgrad, inner_fin1_eq, inner_fin1_eq, norm_sq_fin1_eq]
          simp only [negAbsObj1D, negAbsProb, vec1NS_apply, PiLp.sub_apply]
          ring
        rw [h1, h1]
        exact negAbsArgmin1D_isMin _ _ (y 0) hy
      · change pladaXSubprobObj negAbsProb (1 / 5) (negAbsSeq k).x (negAbsSeq k).lam
            (negAbsSeq (k + 1)).x ≤
          pladaXSubprobObj negAbsProb (1 / 5) (negAbsSeq k).x (negAbsSeq k).lam y
        rw [pladaXSubprobObj_def, pladaXSubprobObj_def]
        change _ ≤ ((_ : ℝ) : EReal) + Optimization.erealIndicator unitBoxNS y
        rw [Optimization.erealIndicator_of_notMem hy, EReal.coe_add_top]
        exact le_top
    · rw [hrho, div_one]; rfl
    · rw [hrho]; rfl
  have hlit : IsPLADATrajectoryLit negAbsProb negAbsPLADAParams negAbsSeq :=
    (isPLADATrajectory_iff_lit_of_rho_eq_one negAbsProb negAbsPLADAParams hrho negAbsSeq).mp htraj
  refine ⟨?_, ?_, ?_, ?_, htraj, hlit⟩
  · rw [mem_effDom_iff]; change Optimization.erealIndicator unitBoxNS 0 ≠ ⊤
    rw [Optimization.erealIndicator_of_mem (by simp [unitBoxNS])]; exact EReal.coe_ne_top 0
  · rw [mem_nonnegOrthant_iff]; intro _; exact le_rfl
  · rw [optLambda_def, hrho]
    ext i; fin_cases i; simp [negAbsSeq, negAbsW0, negAbsProb, vec1NS]
  · rw [optZ_def]
    ext i; fin_cases i; simp [negAbsSeq, negAbsW0, negAbsPLADAParams, vec1NS]

private theorem negAbsSeq_lam_eq (k : ℕ) :
    (negAbsSeq k).lam 0 = (negAbsSeq k).u 0 + (negAbsSeq k).mu 0 + (-|(negAbsSeq k).x 0|) := by
  have hrho : rhoParam negAbsPLADAParams.alpha negAbsPLADAParams.beta = 1 := by
    rw [rhoParam_def, negAbsPLADAParams]; norm_num
  cases k with
  | zero =>
      have hl := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) negAbsSeq_isPLADA.2.2.1
      rw [optLambda_def, hrho] at hl
      simp only [PiLp.add_apply, one_smul, negAbsProb] at hl
      change (negAbsSeq 0).lam 0 =
        (negAbsSeq 0).mu 0 + (-|(negAbsSeq 0).x 0| + (negAbsSeq 0).u 0) at hl
      linarith
  | succ k =>
      have hstep := (isPLADATrajectory_iff negAbsProb negAbsPLADAParams negAbsSeq).mp
        negAbsSeq_isPLADA.2.2.2.2.1 k
      have hl := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hstep.2.2.2.1
      rw [hrho] at hl
      simp only [PiLp.add_apply, one_smul, negAbsProb] at hl
      change (negAbsSeq (k + 1)).lam 0 =
        (negAbsSeq (k + 1)).mu 0 + (-|(negAbsSeq (k + 1)).x 0| + (negAbsSeq (k + 1)).u 0) at hl
      linarith

private theorem negAbsSeq_inv (k : ℕ) :
    (negAbsSeq k).x ∈ unitBoxNS ∧
      0 ≤ (negAbsSeq k).u 0 ∧
      -1 ≤ (negAbsSeq k).mu 0 ∧ (negAbsSeq k).mu 0 ≤ 5 / 3 ∧
      -1 ≤ (negAbsSeq k).u 0 + (negAbsSeq k).mu 0 ∧
      (negAbsSeq k).u 0 + (negAbsSeq k).mu 0 ≤ 5 / 3 ∧
      ((negAbsSeq k).u 0 + (negAbsSeq k).mu 0 ≤ 0 → (negAbsSeq k).x 0 = 0) := by
  induction k with
  | zero =>
      refine ⟨by simp [negAbsSeq, negAbsW0, unitBoxNS], by simp [negAbsSeq, negAbsW0], ?_, ?_,
        ?_, ?_, fun _ ↦ by simp [negAbsSeq, negAbsW0]⟩
      · simp [negAbsSeq, negAbsW0, vec1NS]
      · simp [negAbsSeq, negAbsW0, vec1NS]; norm_num
      · simp [negAbsSeq, negAbsW0, vec1NS]
      · simp [negAbsSeq, negAbsW0, vec1NS]; norm_num
  | succ k ih =>
      rcases ih with ⟨hxk, huk, hmlo, hmhi, humlo, humhi, hxzero⟩
      set w := negAbsSeq k
      set sig := pladaSigma 1 1 (pladaDelta (1 / 10 : ℝ) k) w.lam w.mu
      have hsig_nn : 0 ≤ sig := by
        dsimp only [sig]
        rw [pladaSigma_def, pladaDelta_def]
        exact le_min zero_le_one (div_nonneg (by positivity) (by positivity))
      have hsig_le : sig ≤ 1 / 10 := by
        dsimp only [sig]
        rw [pladaSigma_def, pladaDelta_def]
        refine (min_le_right _ _).trans ?_
        have hden : (1 : ℝ) ≤ ‖w.lam - w.mu‖ ^ 2 + 1 := by linarith [sq_nonneg ‖w.lam - w.mu‖]
        have hnum : (1 : ℝ) * ((1 / 10 : ℝ) / ((k : ℝ) + 1)) ≤ 1 / 10 := by
          rw [one_mul]
          exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact (div_le_self (by positivity) hden).trans hnum
      have hg_lo : -1 ≤ -|w.x 0| := neg_le_neg (abs_le.mpr hxk)
      have hg_hi : -|w.x 0| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      have hlam_eq : w.lam 0 = w.u 0 + w.mu 0 + (-|w.x 0|) := negAbsSeq_lam_eq k
      have hlam_bd : -1 ≤ w.lam 0 ∧ w.lam 0 ≤ 5 / 3 := by
        by_cases hsum : w.u 0 + w.mu 0 ≤ 0
        · have hx0 := hxzero hsum
          rw [hlam_eq, hx0, abs_zero, neg_zero, add_zero]
          exact ⟨humlo, by linarith⟩
        · push Not at hsum
          rw [hlam_eq]
          exact ⟨by linarith, by linarith⟩
      have hx1_mem : (negAbsSeq (k + 1)).x ∈ unitBoxNS :=
        negAbsArgmin1D_mem (w.x 0) (w.lam 0)
      have hu1_eq : (negAbsSeq (k + 1)).u 0 = max 0 (w.u 0 - (1 / 4 : ℝ) * w.lam 0) := by
        change (Optimization.metricProj (nonnegOrthant 1) (w.u - (1 / 4 : ℝ) • w.lam)) 0 = _
        rw [metricProj_nonnegOrthant_eq]; simp
      have hmu1_eq : (negAbsSeq (k + 1)).mu 0 = w.mu 0 + sig * (w.lam 0 - w.mu 0) := by
        change (w.mu + sig • (w.lam - w.mu)) 0 = _; simp
      have hu1_nn : 0 ≤ (negAbsSeq (k + 1)).u 0 := by rw [hu1_eq]; exact le_max_left _ _
      have hmu1_lo : -1 ≤ (negAbsSeq (k + 1)).mu 0 := by
        rw [hmu1_eq]
        nlinarith [hlam_bd.1, hmlo, hsig_nn, show sig ≤ 1 by linarith]
      have hmu1_hi : (negAbsSeq (k + 1)).mu 0 ≤ 5 / 3 := by
        rw [hmu1_eq]
        nlinarith [hlam_bd.2, hmhi, hsig_nn, show sig ≤ 1 by linarith]
      have hum1_lo : -1 ≤ (negAbsSeq (k + 1)).u 0 + (negAbsSeq (k + 1)).mu 0 := by linarith
      have hum1_hi : (negAbsSeq (k + 1)).u 0 + (negAbsSeq (k + 1)).mu 0 ≤ 5 / 3 := by
        rw [hu1_eq, hmu1_eq]
        rcases le_total 0 (w.u 0 - (1 / 4 : ℝ) * w.lam 0) with hmax | hmax
        · rw [max_eq_right hmax, hlam_eq]
          nlinarith
        · rw [max_eq_left hmax, zero_add]
          nlinarith [hlam_bd.2, hmhi, hsig_nn, show sig ≤ 1 by linarith]
      have hx1_zero : (negAbsSeq (k + 1)).u 0 + (negAbsSeq (k + 1)).mu 0 ≤ 0 →
          (negAbsSeq (k + 1)).x 0 = 0 := by
        intro hsum1
        have hsum0 : w.u 0 + w.mu 0 ≤ 0 := by
          by_contra hpos
          push Not at hpos
          rw [hu1_eq, hmu1_eq] at hsum1
          rcases le_total 0 (w.u 0 - (1 / 4 : ℝ) * w.lam 0) with hmax | hmax
          · rw [max_eq_right hmax] at hsum1
            have hdiff : (w.u 0 - (1 / 4 : ℝ) * w.lam 0) +
                (w.mu 0 + sig * (w.lam 0 - w.mu 0)) =
                (1 - sig) * (w.u 0 + w.mu 0) + sig * w.u 0 +
                  (sig - 1 / 4) * w.lam 0 := by ring
            rw [hdiff] at hsum1
            rcases le_total (w.lam 0) 0 with hlam_le | hlam_gt
            · have hp1 : 0 < (1 - sig) * (w.u 0 + w.mu 0) :=
                mul_pos (by linarith) hpos
              have hp2 : 0 ≤ sig * w.u 0 := mul_nonneg hsig_nn huk
              have hp3 : 0 ≤ (sig - 1 / 4) * w.lam 0 :=
                mul_nonneg_of_nonpos_of_nonpos (by linarith) hlam_le
              linarith
            · have hlam_le_u : w.lam 0 ≤ w.u 0 + w.mu 0 := by rw [hlam_eq]; linarith
              have hp1 : (3 / 4 : ℝ) * (w.u 0 + w.mu 0) ≤
                  (1 - sig) * (w.u 0 + w.mu 0) :=
                mul_le_mul_of_nonneg_right (by linarith) hpos.le
              have hp2 : 0 ≤ sig * w.u 0 := mul_nonneg hsig_nn huk
              have hp3 : (sig - 1 / 4) * (w.u 0 + w.mu 0) ≤ (sig - 1 / 4) * w.lam 0 :=
                mul_le_mul_of_nonpos_left hlam_le_u (by linarith)
              linarith
          · rw [max_eq_left hmax, zero_add] at hsum1
            have hmu_pos : 0 < w.mu 0 := by linarith
            have hlam_nn : 0 ≤ w.lam 0 := by linarith
            have hp1 : 0 < (1 - sig) * w.mu 0 := mul_pos (by linarith) hmu_pos
            have hp2 : 0 ≤ sig * w.lam 0 := mul_nonneg hsig_nn hlam_nn
            linarith
        have hlam0_le : w.lam 0 ≤ 0 := by
          rw [hlam_eq, hxzero hsum0, abs_zero, neg_zero, add_zero]
          exact hsum0
        change negAbsArgmin1D (w.x 0) (w.lam 0) = 0
        rw [hxzero hsum0]
        exact negAbsArgmin1D_zero_of_nonpos hlam0_le
      exact ⟨hx1_mem, hu1_nn, hmu1_lo, hmu1_hi, hum1_lo, hum1_hi, hx1_zero⟩

private theorem negAbsSeq_hasBoundedMultipliers :
    HasBoundedMultipliers (fun k ↦ (negAbsSeq k).lam) := by
  rw [hasBoundedMultipliers_iff]
  refine ⟨{v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (-1 : ℝ) (5 / 3)}, ?_, ?_, fun k ↦ ?_⟩
  · rw [show {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (-1 : ℝ) (5 / 3)} =
        Optimization.productSet (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) (5 / 3)) by
          ext v; rw [Optimization.mem_productSet_iff]
          exact ⟨fun hv j ↦ by fin_cases j; exact hv, fun hv ↦ hv 0⟩]
    exact Optimization.convex_productSet fun _ ↦ convex_Icc (-1 : ℝ) (5 / 3)
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (5 / 3)).of_isClosed_subset
      (by rw [show {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (-1 : ℝ) (5 / 3)} =
              Optimization.productSet (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) (5 / 3)) by
                ext v; rw [Optimization.mem_productSet_iff]
                exact ⟨fun hv j ↦ by fin_cases j; exact hv, fun hv ↦ hv 0⟩]
          exact Optimization.isClosed_productSet fun _ ↦ isClosed_Icc)
      fun v hv ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
    exact abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
  · have hk := negAbsSeq_inv k
    have hl0 := negAbsSeq_lam_eq k
    change (negAbsSeq k).lam 0 ∈ Set.Icc (-1 : ℝ) (5 / 3)
    by_cases hsum : (negAbsSeq k).u 0 + (negAbsSeq k).mu 0 ≤ 0
    · rw [hl0, hk.2.2.2.2.2.2 hsum, abs_zero, neg_zero, add_zero]
      exact ⟨by linarith [hk.2.2.2.2.1], by linarith [hk.2.2.2.2.2.1]⟩
    · push Not at hsum
      have hgle : -1 ≤ -|(negAbsSeq k).x 0| := neg_le_neg (abs_le.mpr hk.1)
      have hghi : -|(negAbsSeq k).x 0| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      rw [hl0]
      exact ⟨by linarith, by linarith [hk.2.2.2.2.2.1]⟩

/-- Refutation of the subdifferential calculus step `arxiv.tex:921, 1127`
(`0 ∈ ∇f(x_k) + ∂g(x_{k+1})ᵀ λ_k + (1/η)(x_{k+1} - x_k) + ∂r(x_{k+1})`) in the nonsmooth
Section 3 setting under all standing Assumptions 1–6 and valid PLADA initialization/updates. -/
theorem refute_plada_subdiff_calc_step1 :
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
        ∀ k : ℕ, ∃ v ∈ convexSubdiff P.r (wSeq (k + 1)).x,
          ∃ w ∈ subgradMulSet P.g (wSeq (k + 1)).x (wSeq k).lam,
            ∇ P.f (wSeq k).x + v + w + (1 / hp.eta) • ((wSeq (k + 1)).x - (wSeq k).x) = 0 := by
  intro h
  have hst := negAbsProb_standing
  have htr := negAbsSeq_isPLADA
  obtain ⟨v, hv, w, hw, hzero⟩ := h 1 1 negAbsProb 1 2 1 negAbsPLADAParams negAbsSeq
    hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2 negAbsSeq_hasBoundedMultipliers
    htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1 htr.2.2.2.2.1 htr.2.2.2.2.2 0
  have hx0 : (negAbsSeq 0).x = 0 := rfl
  have hx1 : (negAbsSeq 1).x = 0 := by
    change vec1NS (negAbsArgmin1D 0 (-1)) = 0
    rw [negAbsArgmin1D_zero_of_nonpos (by norm_num)]
    ext i; rfl
  have hgrad0 : ∇ negAbsProb.f 0 = 0 := by
    have hg := hasGradientAt_quad1D (-1 : ℝ) 0
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (-1 / 2 : ℝ) * (z 0) ^ 2) =
        negAbsProb.f := by
      ext z; simp only [negAbsProb]; ring
    have h0 : vec1NS ((-1 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by
      ext i; simp [vec1NS]
    rw [heq, h0] at hg
    exact hg.gradient
  rw [hx1, show negAbsProb.r = Optimization.erealIndicator unitBoxNS from rfl,
    convexSubdiff_unitBoxNS_zero, Set.mem_singleton_iff] at hv
  rw [hx0, hx1, hv, hgrad0, sub_self, smul_zero, add_zero, add_zero, zero_add] at hzero
  rw [mem_subgradMulSet_iff] at hw
  rcases hw with ⟨d, hd, rfl⟩
  have hd_mem : d 0 ∈ limitingSubgradVec (fun z : EuclideanSpace ℝ (Fin 1) ↦ -|z 0|) 0 := by
    simpa only [hx1, negAbsProb] using hd 0
  have hd0 : |d 0 0| = 1 := limitingSubgradVec_negAbs_abs_eq_one 0 (d 0) hd_mem
  have hlam0 : (negAbsSeq 0).lam 0 = -1 := rfl
  have hw0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hzero
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply,
    smul_eq_mul, hlam0, PiLp.zero_apply, neg_mul, one_mul, neg_eq_zero] at hw0
  rw [hw0, abs_zero] at hd0
  norm_num at hd0

end NegAbsCounterexample

end Papers.arxiv_2406_17107
