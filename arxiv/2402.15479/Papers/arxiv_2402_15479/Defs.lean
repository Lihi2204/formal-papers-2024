module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Preliminaries, Operators $F$ and $W$, and Reduction to Two Dimensions

Formalization of Section 2 (`arXiv:2402.15479v1`, lines 126–290) of U. R. Olimov and
U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*.

## Main declarations

- `IsInvariantSet`, `IsAttractingFixedPt`, `IsRepellingFixedPt`, `IsHyperbolicFixedPt1D`,
  `omegaLimitSet`: discrete-time dynamical systems notions (Definition 1, Section 2).
- `isAttractingFixedPt_of_norm_deriv_lt_one`, `isRepellingFixedPt_of_one_lt_norm_deriv`:
  hyperbolic fixed-point stability and instability on $X \subset \mathbb{R}$.
- `l1Pos`: the positive cone $\{x \in \ell^1(\mathbb{N}, \mathbb{R}) \mid \forall n, 0 < x_n\}$.
- `opF`: the infinite-dimensional non-linear operator $F : l^1_+ \to l^1_+$ (Eq. (2.2)),
  incorporating invariance of $l^1_+$ (Lemma 1).
- `opW`, `opWSym`: the two-dimensional operator $W$ (Eq. (2.3)) and its symmetric case
  $L_1 = L_2 = L$.
- `projOddEven_opF`, `projOddEven_iterate_opF`, `isFixedPt_opF_iff`,
  `tendsto_iterate_opF_of_tendsto_iterate_opW`: exact reduction of trajectories, fixed points,
  and limit points of $F$ to $W$ (Lemma 2, Remark 2, Eq. (2.4)).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function

/-! ### Discrete-Time Dynamical Systems on Topological Spaces -/

section DynamicalSystems

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A ⊆ X` is invariant under `F : X → X` if `F(A) ⊆ A` (Section 2, line 132). -/
def IsInvariantSet (F : X → X) (A : Set X) : Prop :=
  MapsTo F A A

omit [TopologicalSpace X] in
@[simp]
lemma isInvariantSet_iff (F : X → X) (A : Set X) :
    IsInvariantSet F A ↔ ∀ x ∈ A, F x ∈ A :=
  Iff.rfl

omit [TopologicalSpace X] in
lemma IsInvariantSet.iterate {F : X → X} {A : Set X} (hA : IsInvariantSet F A) (n : ℕ) :
    MapsTo (F^[n]) A A :=
  MapsTo.iterate hA n

/-- A fixed point `xStar` of `F : X → X` is attracting (stable) if there is an open
neighborhood `U` of `xStar` such that `F^[n] x → xStar` as `n → ∞` for every `x ∈ U`
(Section 2, Definition 2). -/
def IsAttractingFixedPt (F : X → X) (xStar : X) : Prop :=
  IsFixedPt F xStar ∧
    ∃ U : Set X, IsOpen U ∧ xStar ∈ U ∧ ∀ x ∈ U, Tendsto (fun n ↦ F^[n] x) atTop (nhds xStar)

/-- A fixed point `xStar` of `F : X → X` is repelling if there is an open neighborhood `U`
of `xStar` such that every `x ∈ U` with `x ≠ xStar` leaves `U` after finitely many iterates
`k ≥ 1` (Section 2, Definition 2). -/
def IsRepellingFixedPt (F : X → X) (xStar : X) : Prop :=
  IsFixedPt F xStar ∧
    ∃ U : Set X, IsOpen U ∧ xStar ∈ U ∧ ∀ x ∈ U, x ≠ xStar → ∃ k : ℕ, 1 ≤ k ∧ F^[k] x ∉ U

/-- The `ω`-limit set `ω(x₀)` of a trajectory `{F^[n] x₀}` in a topological space `X`, defined as
`⋂ j, closure {F^[n] x₀ | j ≤ n}` (Section 2, lines 149 and 749). -/
def omegaLimitSet (F : X → X) (x₀ : X) : Set X :=
  ⋂ j : ℕ, closure {y : X | ∃ n : ℕ, j ≤ n ∧ F^[n] x₀ = y}

@[simp]
lemma mem_omegaLimitSet_iff (F : X → X) (x₀ y : X) :
    y ∈ omegaLimitSet F x₀ ↔ ∀ j : ℕ, y ∈ closure {z : X | ∃ n : ℕ, j ≤ n ∧ F^[n] x₀ = z} :=
  mem_iInter

lemma tendsto_subseq_of_mem_omegaLimitSet [FirstCountableTopology X] {F : X → X} {x₀ y : X}
    (hy : y ∈ omegaLimitSet F x₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ F^[φ k] x₀) atTop (nhds y) := by
  obtain ⟨U, hU_basis, hU_anti⟩ := (nhds y).exists_antitone_basis
  have hstep : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ F^[n] x₀ ∈ U k := by
    intro k
    have hyk : y ∈ closure {z : X | ∃ n : ℕ, k ≤ n ∧ F^[n] x₀ = z} :=
      (mem_omegaLimitSet_iff F x₀ y).mp hy k
    obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp (hU_basis.mem_of_mem trivial)
    rw [mem_closure_iff] at hyk
    obtain ⟨z, hzV, n, hkn, rfl⟩ := hyk V hV_open hyV
    exact ⟨n, hkn, hVU hzV⟩
  choose ψ hψ_le hψ_mem using hstep
  let φ : ℕ → ℕ := Nat.rec (ψ 0) (fun k prev ↦ ψ (prev + 1))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change φ k < ψ (φ k + 1)
    exact Nat.lt_of_succ_le (hψ_le (φ k + 1))
  have hφ_ge : ∀ k : ℕ, k ≤ φ k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hφ_mono (Nat.lt_succ_self k)))
  refine ⟨φ, hφ_mono, ?_⟩
  rw [hU_basis.tendsto_right_iff]
  intro k _
  rw [eventually_atTop]
  refine ⟨k, fun m hm ↦ ?_⟩
  cases m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hm
    exact hψ_mem 0
  | succ m =>
    have hk_le : k ≤ φ m + 1 := hm.trans (Nat.succ_le_succ (hφ_ge m))
    exact hU_anti hk_le (hψ_mem (φ m + 1))

lemma omegaLimitSet_eq_singleton_of_tendsto [T2Space X] {F : X → X} {x₀ y : X}
    (ht : Tendsto (fun n ↦ F^[n] x₀) atTop (nhds y)) :
    omegaLimitSet F x₀ = {y} := by
  ext z
  simp only [mem_singleton_iff]
  constructor
  · intro hz
    by_contra hzy
    obtain ⟨U, V, hU, hV, hzU, hyV, hdisj⟩ := t2_separation hzy
    have hev : ∀ᶠ n in atTop, F^[n] x₀ ∈ V := ht.eventually (hV.mem_nhds hyV)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hzcl := (mem_omegaLimitSet_iff F x₀ z).mp hz N
    rw [mem_closure_iff] at hzcl
    obtain ⟨w, hwU, n, hNn, rfl⟩ := hzcl U hU hzU
    exact Set.disjoint_left.mp hdisj hwU (hN n hNn)
  · rintro rfl
    rw [mem_omegaLimitSet_iff]
    intro j
    rw [mem_closure_iff]
    intro U hU hyU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (hU.mem_nhds hyU))
    exact ⟨F^[max j N] x₀, hN _ (le_max_right j N), max j N, le_max_left j N, rfl⟩

end DynamicalSystems

/-! ### One-Dimensional Hyperbolic Fixed Points (Theorem 1) -/

section OneDimHyperbolic

/-- A fixed point `xStar` of `f : ℝ → ℝ` is hyperbolic if `f` is differentiable at `xStar`
and `|deriv f xStar| ≠ 1` (Section 2, Definition 3). -/
def IsHyperbolicFixedPt1D (f : ℝ → ℝ) (xStar : ℝ) : Prop :=
  IsFixedPt f xStar ∧ DifferentiableAt ℝ f xStar ∧ |deriv f xStar| ≠ 1

/-- Theorem 1(1): if `X ⊆ ℝ` is open, `f : ℝ → ℝ` maps `X` into `X` and is
`C^1` on `X`, and `xStar ∈ X` is a fixed point with `|deriv f xStar| < 1`, then `xStar` is an
attracting fixed point on `X`. -/
theorem isAttractingFixedPt_of_norm_deriv_lt_one {X : Set ℝ} (hX : IsOpen X)
    {f : ℝ → ℝ} (hf_maps : MapsTo f X X) (hf_c1 : ContDiffOn ℝ 1 f X)
    {xStar : ℝ} (hxStar : xStar ∈ X) (hfix : IsFixedPt f xStar)
    (hlt : |deriv f xStar| < 1) :
    IsAttractingFixedPt (hf_maps.restrict f X X) ⟨xStar, hxStar⟩ := by
  let q : ℝ := (|deriv f xStar| + 1) / 2
  have hq0 : 0 < q := by
    have : 0 ≤ |deriv f xStar| := abs_nonneg _
    dsimp [q]; linarith
  have hq_gt : |deriv f xStar| < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hcont_deriv : ContinuousOn (deriv f) X := hf_c1.continuousOn_deriv_of_isOpen hX le_rfl
  have hnhds_deriv : ∀ᶠ y in nhds xStar, |deriv f y| < q := by
    have h1 : ContinuousAt (fun y ↦ |deriv f y|) xStar :=
      (hcont_deriv.continuousAt (hX.mem_nhds hxStar)).abs
    exact h1.eventually (gt_mem_nhds hq_gt)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hnhds_deriv.and (hX.mem_nhds hxStar))
  have hstep : ∀ y : ℝ, dist y xStar < δ → dist (f y) xStar ≤ q * dist y xStar := by
    intro y hy
    have hconv : Convex ℝ (Metric.ball xStar δ) := convex_ball xStar δ
    have hdiff_ball : ∀ z ∈ Metric.ball xStar δ, DifferentiableAt ℝ f z := fun z hz ↦
      (hf_c1.differentiableOn one_ne_zero z (hδ_ball hz).2).differentiableAt
        (hX.mem_nhds (hδ_ball hz).2)
    have hbound : ∀ z ∈ Metric.ball xStar δ, ‖deriv f z‖ ≤ q := by
      intro z hz
      rw [Real.norm_eq_abs]
      exact (hδ_ball hz).1.le
    have hmv := hconv.norm_image_sub_le_of_norm_deriv_le hdiff_ball hbound
      (Metric.mem_ball_self hδ_pos) hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hfix] at hmv
    simpa only [Real.dist_eq] using hmv
  let U : Set X := {y : X | dist (y : ℝ) xStar < δ}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  have hxStar_U : (⟨xStar, hxStar⟩ : X) ∈ U := by simp [U, hδ_pos]
  refine ⟨Subtype.ext hfix, U, hU_open, hxStar_U, fun y hy ↦ ?_⟩
  have hiter_ball : ∀ n : ℕ,
      dist (((hf_maps.restrict f X X)^[n] y : X) : ℝ) xStar ≤ q ^ n * dist (y : ℝ) xStar := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hn_lt : dist (((hf_maps.restrict f X X)^[n] y : X) : ℝ) xStar < δ := by
        refine ih.trans_lt ?_
        have hqn : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq_lt.le
        nlinarith [dist_nonneg (x := (y : ℝ)) (y := xStar), show dist (y : ℝ) xStar < δ from hy]
      calc
        dist (f (((hf_maps.restrict f X X)^[n] y : X) : ℝ)) xStar
            ≤ q * dist (((hf_maps.restrict f X X)^[n] y : X) : ℝ) xStar := hstep _ hn_lt
        _ ≤ q * (q ^ n * dist (y : ℝ) xStar) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (n + 1) * dist (y : ℝ) xStar := by ring
  rw [tendsto_subtype_rng, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) hiter_ball ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq_lt).mul_const (dist (y : ℝ) xStar)

/-- Theorem 1(2): if `X ⊆ ℝ` is open, `f : ℝ → ℝ` maps `X` into `X` and is
`C^1` on `X`, and `xStar ∈ X` is a fixed point with `1 < |deriv f xStar|`, then `xStar` is a
repelling fixed point on `X`. -/
theorem isRepellingFixedPt_of_one_lt_norm_deriv {X : Set ℝ} (hX : IsOpen X)
    {f : ℝ → ℝ} (hf_maps : MapsTo f X X) (hf_c1 : ContDiffOn ℝ 1 f X)
    {xStar : ℝ} (hxStar : xStar ∈ X) (hfix : IsFixedPt f xStar)
    (hgt : 1 < |deriv f xStar|) :
    IsRepellingFixedPt (hf_maps.restrict f X X) ⟨xStar, hxStar⟩ := by
  let q : ℝ := (|deriv f xStar| + 1) / 2
  have hq_gt : 1 < q := by dsimp [q]; linarith
  have hq_lt : q < |deriv f xStar| := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hcont_deriv : ContinuousOn (deriv f) X := hf_c1.continuousOn_deriv_of_isOpen hX le_rfl
  have hnhds_deriv : ∀ᶠ y in nhds xStar, q < |deriv f y| := by
    have h1 : ContinuousAt (fun y ↦ |deriv f y|) xStar :=
      (hcont_deriv.continuousAt (hX.mem_nhds hxStar)).abs
    exact h1.eventually (lt_mem_nhds hq_lt)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hnhds_deriv.and (hX.mem_nhds hxStar))
  have hstep : ∀ y : ℝ, dist y xStar < δ → q * dist y xStar ≤ dist (f y) xStar := by
    intro y hy
    rcases lt_trichotomy y xStar with hyx | rfl | hxy
    · have hconv : Convex ℝ (Metric.ball xStar δ) := convex_ball xStar δ
      have hdiff_ball : DifferentiableOn ℝ f (Metric.ball xStar δ) := fun z hz ↦
        ((hf_c1.differentiableOn one_ne_zero z (hδ_ball hz).2).differentiableAt
          (hX.mem_nhds (hδ_ball hz).2)).differentiableWithinAt
      have hcont_ball : ContinuousOn f (Metric.ball xStar δ) := hdiff_ball.continuousOn
      have hseg : Icc y xStar ⊆ Metric.ball xStar δ := by
        rw [← segment_eq_Icc hyx.le]
        exact hconv.segment_subset hy (Metric.mem_ball_self hδ_pos)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hyx
        (hcont_ball.mono hseg) (hdiff_ball.mono (Ioo_subset_Icc_self.trans hseg))
      have hc_ball : c ∈ Metric.ball xStar δ := hseg (Ioo_subset_Icc_self hc_mem)
      have hderiv_c : q ≤ |deriv f c| := (hδ_ball hc_ball).1.le
      have hslope : deriv f c * (xStar - y) = f xStar - f y := by
        rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
      calc
        q * dist y xStar = q * |y - xStar| := by rw [Real.dist_eq]
        _ ≤ |deriv f c| * |y - xStar| := mul_le_mul_of_nonneg_right hderiv_c (abs_nonneg _)
        _ = |deriv f c * (xStar - y)| := by
          rw [← abs_mul, show deriv f c * (y - xStar) = -(deriv f c * (xStar - y)) by ring, abs_neg]
        _ = |f y - xStar| := by rw [hslope, hfix, abs_sub_comm]
        _ = dist (f y) xStar := (Real.dist_eq _ _).symm
    · simp
    · have hconv : Convex ℝ (Metric.ball xStar δ) := convex_ball xStar δ
      have hdiff_ball : DifferentiableOn ℝ f (Metric.ball xStar δ) := fun z hz ↦
        ((hf_c1.differentiableOn one_ne_zero z (hδ_ball hz).2).differentiableAt
          (hX.mem_nhds (hδ_ball hz).2)).differentiableWithinAt
      have hcont_ball : ContinuousOn f (Metric.ball xStar δ) := hdiff_ball.continuousOn
      have hseg : Icc xStar y ⊆ Metric.ball xStar δ := by
        rw [← segment_eq_Icc hxy.le]
        exact hconv.segment_subset (Metric.mem_ball_self hδ_pos) hy
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hxy
        (hcont_ball.mono hseg) (hdiff_ball.mono (Ioo_subset_Icc_self.trans hseg))
      have hc_ball : c ∈ Metric.ball xStar δ := hseg (Ioo_subset_Icc_self hc_mem)
      have hderiv_c : q ≤ |deriv f c| := (hδ_ball hc_ball).1.le
      have hslope : deriv f c * (y - xStar) = f y - xStar := by
        rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne'), hfix]
      calc
        q * dist y xStar = q * |y - xStar| := by rw [Real.dist_eq]
        _ ≤ |deriv f c| * |y - xStar| := mul_le_mul_of_nonneg_right hderiv_c (abs_nonneg _)
        _ = |deriv f c * (y - xStar)| := (abs_mul _ _).symm
        _ = |f y - xStar| := by rw [hslope]
        _ = dist (f y) xStar := (Real.dist_eq _ _).symm
  let U : Set X := {y : X | dist (y : ℝ) xStar < δ}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  have hxStar_U : (⟨xStar, hxStar⟩ : X) ∈ U := by simp [U, hδ_pos]
  refine ⟨Subtype.ext hfix, U, hU_open, hxStar_U, fun y hy hy_ne ↦ ?_⟩
  by_contra! hall
  have hiter_lb : ∀ n : ℕ,
      q ^ n * dist (y : ℝ) xStar ≤ dist (((hf_maps.restrict f X X)^[n] y : X) : ℝ) xStar := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hn_U : ((hf_maps.restrict f X X)^[n] y) ∈ U := by
        rcases eq_or_ne n 0 with rfl | hn0
        · exact hy
        · exact hall n (Nat.pos_of_ne_zero hn0)
      calc
        q ^ (n + 1) * dist (y : ℝ) xStar
            = q * (q ^ n * dist (y : ℝ) xStar) := by ring
        _ ≤ q * dist (((hf_maps.restrict f X X)^[n] y : X) : ℝ) xStar :=
            mul_le_mul_of_nonneg_left ih hq0.le
        _ ≤ dist (f (((hf_maps.restrict f X X)^[n] y : X) : ℝ)) xStar :=
            hstep _ hn_U
  have hdist_pos : 0 < dist (y : ℝ) xStar :=
    dist_pos.mpr (fun h ↦ hy_ne (Subtype.ext h))
  have htend : Tendsto (fun n : ℕ ↦ q ^ n * dist (y : ℝ) xStar) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq_gt).atTop_mul_const hdist_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Filter.Ioi_mem_atTop δ))
  have hN1 : N + 1 ≥ 1 := Nat.le_add_left 1 N
  have hmem := hall (N + 1) hN1
  have hcontr : δ < dist (((hf_maps.restrict f X X)^[N + 1] y : X) : ℝ) xStar :=
    (hN (N + 1) (Nat.le_succ N)).trans_le (hiter_lb (N + 1))
  exact not_lt_of_gt hcontr hmem

end OneDimHyperbolic

/-! ### Positive $\ell^1$ Cone $l^1_+$ and Operators $F$ and $W$ (Section 2, lines 193–290) -/

section Operators

/-- The positive cone $l^1_+ = \{x \in \ell^1(\mathbb{N}, \mathbb{R}) \mid \forall n, 0 < x_n\}$
on the canonical Mathlib Banach space `lp (fun _ : ℕ ↦ ℝ) 1` (Section 2, line 193). -/
abbrev l1Pos : Type :=
  {x : lp (fun _ : ℕ ↦ ℝ) 1 // ∀ n : ℕ, 0 < x n}

/-- Sum of even-indexed coordinates `∑' k, x (2 * k)` (corresponding to odd 1-based indices
`2n - 1` in Eq. (2.2)). -/
noncomputable def oddSum (x : lp (fun _ : ℕ ↦ ℝ) 1) : ℝ :=
  ∑' k : ℕ, x (2 * k)

/-- Sum of odd-indexed coordinates `∑' k, x (2 * k + 1)` (corresponding to even 1-based indices
`2n` in Eq. (2.2)). -/
noncomputable def evenSum (x : lp (fun _ : ℕ ↦ ℝ) 1) : ℝ :=
  ∑' k : ℕ, x (2 * k + 1)

lemma summable_l1 (x : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun n : ℕ ↦ x n) :=
  (lp.memℓp x).summable_of_one

lemma summable_even_l1 (x : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k : ℕ ↦ x (2 * k)) :=
  (summable_l1 x).comp_injective (fun _ _ h ↦ by omega)

lemma summable_odd_l1 (x : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k : ℕ ↦ x (2 * k + 1)) :=
  (summable_l1 x).comp_injective (fun _ _ h ↦ by omega)

lemma oddSum_add_evenSum (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    oddSum x + evenSum x = ∑' n : ℕ, x n := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
      invFun := fun n ↦ if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := by
        rintro (k | k)
        · simp
        · dsimp
          simp
          omega
      right_inv := by
        intro n
        dsimp
        split_ifs with h
        · obtain ⟨k, rfl⟩ := h
          dsimp
          omega
        · rw [Nat.not_even_iff_odd] at h
          obtain ⟨k, rfl⟩ := h
          dsimp
          omega }
  rw [← e.tsum_eq (fun n : ℕ ↦ x n), Summable.tsum_sum (summable_even_l1 x) (summable_odd_l1 x)]
  rfl

lemma norm_eq_tsum_of_mem_l1Pos (x : l1Pos) :
    ‖x.1‖ = ∑' n : ℕ, x.1 n := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  refine tsum_congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (x.2 n)]

lemma oddSum_add_evenSum_eq_norm (x : l1Pos) :
    oddSum x.1 + evenSum x.1 = ‖x.1‖ := by
  rw [oddSum_add_evenSum, norm_eq_tsum_of_mem_l1Pos]

lemma oddSum_pos (x : l1Pos) : 0 < oddSum x.1 :=
  (summable_even_l1 x.1).tsum_pos (fun k ↦ (x.2 (2 * k)).le) 0 (x.2 0)

lemma evenSum_pos (x : l1Pos) : 0 < evenSum x.1 :=
  (summable_odd_l1 x.1).tsum_pos (fun k ↦ (x.2 (2 * k + 1)).le) 0 (x.2 1)

/-- The raw coordinate formula for the infinite-dimensional operator `F` (Eq. (2.2)). -/
noncomputable def opFRaw (θ : ℝ) (lam x : l1Pos) (n : ℕ) : ℝ :=
  if Even n then
    lam.1 n * ((1 + oddSum x.1) / (1 + θ + ‖x.1‖)) ^ 2
  else
    lam.1 n * ((1 + evenSum x.1) / (1 + θ + ‖x.1‖)) ^ 2

lemma opFRaw_pos {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) (n : ℕ) :
    0 < opFRaw θ lam x n := by
  have hM1 : 0 < oddSum x.1 := oddSum_pos x
  have hM2 : 0 < evenSum x.1 := evenSum_pos x
  have hnorm : 0 ≤ ‖x.1‖ := norm_nonneg _
  dsimp [opFRaw]
  split_ifs
  · exact mul_pos (lam.2 n) (sq_pos_of_pos (div_pos (by linarith) (by linarith)))
  · exact mul_pos (lam.2 n) (sq_pos_of_pos (div_pos (by linarith) (by linarith)))

lemma opFRaw_lt_lam {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) (n : ℕ) :
    opFRaw θ lam x n < lam.1 n := by
  have hM1 : 0 < oddSum x.1 := oddSum_pos x
  have hM2 : 0 < evenSum x.1 := evenSum_pos x
  have hsum : oddSum x.1 + evenSum x.1 = ‖x.1‖ := oddSum_add_evenSum_eq_norm x
  dsimp [opFRaw]
  split_ifs
  · have hq0 : 0 < (1 + oddSum x.1) / (1 + θ + ‖x.1‖) :=
      div_pos (by linarith) (by linarith)
    have hq1 : (1 + oddSum x.1) / (1 + θ + ‖x.1‖) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hsq : ((1 + oddSum x.1) / (1 + θ + ‖x.1‖)) ^ 2 < 1 := by nlinarith
    nlinarith [lam.2 n]
  · have hq0 : 0 < (1 + evenSum x.1) / (1 + θ + ‖x.1‖) :=
      div_pos (by linarith) (by linarith)
    have hq1 : (1 + evenSum x.1) / (1 + θ + ‖x.1‖) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hsq : ((1 + evenSum x.1) / (1 + θ + ‖x.1‖)) ^ 2 < 1 := by nlinarith
    nlinarith [lam.2 n]

lemma opFRaw_memℓp {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) :
    Memℓp (opFRaw θ lam x) 1 := by
  refine (lp.memℓp lam.1).mono fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (opFRaw_pos hθ lam x n)]
  exact (opFRaw_lt_lam hθ lam x n).le

/-- Lemma 1 (line 209; operator of Eq. (2.2)): for `θ > 0` and `λ ∈ l¹₊`, the
infinite-dimensional operator `F` maps `l¹₊` into itself. -/
noncomputable def opF {θ : ℝ} (hθ : 0 < θ) (lam : l1Pos) (x : l1Pos) : l1Pos :=
  ⟨⟨opFRaw θ lam x, opFRaw_memℓp hθ lam x⟩, opFRaw_pos hθ lam x⟩

@[simp]
lemma opF_apply_even {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) (k : ℕ) :
    (opF hθ lam x).1 (2 * k) =
      lam.1 (2 * k) * ((1 + oddSum x.1) / (1 + θ + ‖x.1‖)) ^ 2 := by
  change opFRaw θ lam x (2 * k) = _
  simp [opFRaw]

@[simp]
lemma opF_apply_odd {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) (k : ℕ) :
    (opF hθ lam x).1 (2 * k + 1) =
      lam.1 (2 * k + 1) * ((1 + evenSum x.1) / (1 + θ + ‖x.1‖)) ^ 2 := by
  change opFRaw θ lam x (2 * k + 1) = _
  simp [opFRaw]

/-- Positive quadrant `ℝ²₊ = {(x, y) ∈ ℝ² | 0 < x ∧ 0 < y}` (Section 2, line 216). -/
def R2Pos : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}

@[simp]
lemma mem_r2Pos_iff (z : ℝ × ℝ) : z ∈ R2Pos ↔ 0 < z.1 ∧ 0 < z.2 :=
  Iff.rfl

/-- Closed first quadrant `ℝ²≥₀ = {(x, y) ∈ ℝ² | 0 ≤ x ∧ 0 ≤ y}` containing boundary points such as
`ℓ = (0, L)` (Section 3.4.1, line 754). -/
def R2Nonneg : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2}

@[simp]
lemma mem_r2Nonneg_iff (z : ℝ × ℝ) : z ∈ R2Nonneg ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  Iff.rfl

/-- The two-dimensional non-linear operator `W : ℝ² → ℝ²` (Eq. (2.3)). -/
@[expose] noncomputable def opW (θ L₁ L₂ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (L₁ * ((1 + z.1) / (1 + θ + z.1 + z.2)) ^ 2,
   L₂ * ((1 + z.2) / (1 + θ + z.1 + z.2)) ^ 2)

/-- The symmetric two-dimensional operator `W` for `L₁ = L₂ = L` (Section 3, line 292). -/
@[expose] noncomputable def opWSym (θ L : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  opW θ L L z

@[simp]
lemma opW_fst (θ L₁ L₂ : ℝ) (z : ℝ × ℝ) :
    (opW θ L₁ L₂ z).1 = L₁ * ((1 + z.1) / (1 + θ + z.1 + z.2)) ^ 2 :=
  rfl

@[simp]
lemma opW_snd (θ L₁ L₂ : ℝ) (z : ℝ × ℝ) :
    (opW θ L₁ L₂ z).2 = L₂ * ((1 + z.2) / (1 + θ + z.1 + z.2)) ^ 2 :=
  rfl

@[simp]
lemma opWSym_fst (θ L : ℝ) (z : ℝ × ℝ) :
    (opWSym θ L z).1 = L * ((1 + z.1) / (1 + θ + z.1 + z.2)) ^ 2 :=
  rfl

@[simp]
lemma opWSym_snd (θ L : ℝ) (z : ℝ × ℝ) :
    (opWSym θ L z).2 = L * ((1 + z.2) / (1 + θ + z.1 + z.2)) ^ 2 :=
  rfl

lemma mapsTo_opW_R2Pos {θ L₁ L₂ : ℝ} (hθ : 0 < θ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    MapsTo (opW θ L₁ L₂) R2Pos R2Pos := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨mul_pos hL₁ (sq_pos_of_pos (div_pos (by linarith) (by linarith))),
          mul_pos hL₂ (sq_pos_of_pos (div_pos (by linarith) (by linarith)))⟩

lemma mapsTo_opWSym_R2Pos {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    MapsTo (opWSym θ L) R2Pos R2Pos :=
  mapsTo_opW_R2Pos hθ hL hL

lemma mapsTo_opWSym_R2Nonneg {θ L : ℝ} (hL : 0 < L) :
    MapsTo (opWSym θ L) R2Nonneg R2Nonneg := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨mul_nonneg hL.le (sq_nonneg _), mul_nonneg hL.le (sq_nonneg _)⟩

/-! ### Reduction of the Infinite-Dimensional System `F` to `W` (Lemma 2) -/

/-- Lemma 2 (lines 225–249): the coordinate-sum projection
`x ↦ (oddSum x, evenSum x)` semi-conjugates `F` on `l¹₊` to `W` on `ℝ²₊`. -/
theorem projOddEven_opF {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) :
    (oddSum (opF hθ lam x).1, evenSum (opF hθ lam x).1) =
      opW θ (oddSum lam.1) (evenSum lam.1) (oddSum x.1, evenSum x.1) := by
  have hnorm : ‖x.1‖ = oddSum x.1 + evenSum x.1 := (oddSum_add_evenSum_eq_norm x).symm
  ext
  · change ∑' k : ℕ, (opF hθ lam x).1 (2 * k) =
      oddSum lam.1 * ((1 + oddSum x.1) / (1 + θ + oddSum x.1 + evenSum x.1)) ^ 2
    simp only [opF_apply_even, hnorm]
    rw [tsum_mul_right]
    dsimp [oddSum]
    ring
  · change ∑' k : ℕ, (opF hθ lam x).1 (2 * k + 1) =
      evenSum lam.1 * ((1 + evenSum x.1) / (1 + θ + oddSum x.1 + evenSum x.1)) ^ 2
    simp only [opF_apply_odd, hnorm]
    rw [tsum_mul_right]
    dsimp [evenSum]
    ring

/-- Iterated semi-conjugacy (lines 262–267): for all `m : ℕ`,
`(oddSum (F^[m] x), evenSum (F^[m] x)) = W^[m] (oddSum x, evenSum x)`. -/
theorem projOddEven_iterate_opF {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) (m : ℕ) :
    (oddSum ((opF hθ lam)^[m] x).1, evenSum ((opF hθ lam)^[m] x).1) =
      (opW θ (oddSum lam.1) (evenSum lam.1))^[m] (oddSum x.1, evenSum x.1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projOddEven_opF, ih]

/-- Explicit coordinate reconstruction along trajectories (lines 269–275): for `m ≥ 1`,
every coordinate of `F^[m] x` is determined by `W^[m] (oddSum x, evenSum x)`. -/
theorem iterate_opF_apply_even {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) (m k : ℕ) :
    ((opF hθ lam)^[m + 1] x).1 (2 * k) =
      lam.1 (2 * k) *
        (((opW θ (oddSum lam.1) (evenSum lam.1))^[m + 1] (oddSum x.1, evenSum x.1)).1 /
          oddSum lam.1) := by
  have hL1 : oddSum lam.1 ≠ 0 := (oddSum_pos lam).ne'
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', opF_apply_even,
    ← projOddEven_iterate_opF hθ lam x m]
  set xm := (opF hθ lam)^[m] x
  have hnorm : ‖xm.1‖ = oddSum xm.1 + evenSum xm.1 := (oddSum_add_evenSum_eq_norm xm).symm
  rw [opW_fst, hnorm]
  field_simp [hL1]
  ring

theorem iterate_opF_apply_odd {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) (m k : ℕ) :
    ((opF hθ lam)^[m + 1] x).1 (2 * k + 1) =
      lam.1 (2 * k + 1) *
        (((opW θ (oddSum lam.1) (evenSum lam.1))^[m + 1] (oddSum x.1, evenSum x.1)).2 /
          evenSum lam.1) := by
  have hL2 : evenSum lam.1 ≠ 0 := (evenSum_pos lam).ne'
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', opF_apply_odd,
    ← projOddEven_iterate_opF hθ lam x m]
  set xm := (opF hθ lam)^[m] x
  have hnorm : ‖xm.1‖ = oddSum xm.1 + evenSum xm.1 := (oddSum_add_evenSum_eq_norm xm).symm
  rw [opW_snd, hnorm]
  field_simp [hL2]
  ring

/-- Construct the `l¹₊` point `(a/L₁ λ₀, b/L₂ λ₁, a/L₁ λ₂, b/L₂ λ₃, ...)` corresponding to
positive parameters `(a, b) ∈ ℝ²₊`. -/
noncomputable def liftToL1Pos (lam : l1Pos) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : l1Pos :=
  let raw : ℕ → ℝ := fun n ↦
    if Even n then (a / oddSum lam.1) * lam.1 n else (b / evenSum lam.1) * lam.1 n
  have hpos : ∀ n : ℕ, 0 < raw n := by
    intro n
    dsimp [raw]
    split_ifs
    · exact mul_pos (div_pos ha (oddSum_pos lam)) (lam.2 n)
    · exact mul_pos (div_pos hb (evenSum_pos lam)) (lam.2 n)
  have hmem : Memℓp raw 1 := by
    let C : ℝ := max (a / oddSum lam.1) (b / evenSum lam.1)
    have hC : 0 ≤ C := le_max_of_le_left (div_pos ha (oddSum_pos lam)).le
    have h1 : Memℓp (fun n ↦ C * lam.1 n) 1 := by
      have hsmul := (lp.memℓp lam.1).const_smul C
      exact hsmul
    refine h1.mono fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hpos n)]
    dsimp [raw]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (lam.2 n).le
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (lam.2 n).le
  ⟨⟨raw, hmem⟩, hpos⟩

@[simp]
lemma liftToL1Pos_apply_even (lam : l1Pos) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (liftToL1Pos lam ha hb).1 (2 * k) = (a / oddSum lam.1) * lam.1 (2 * k) := by
  change (if Even (2 * k) then _ else _) = _
  simp

@[simp]
lemma liftToL1Pos_apply_odd (lam : l1Pos) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (liftToL1Pos lam ha hb).1 (2 * k + 1) = (b / evenSum lam.1) * lam.1 (2 * k + 1) := by
  change (if Even (2 * k + 1) then _ else _) = _
  simp

lemma oddSum_liftToL1Pos (lam : l1Pos) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oddSum (liftToL1Pos lam ha hb).1 = a := by
  have hL1 : oddSum lam.1 ≠ 0 := (oddSum_pos lam).ne'
  dsimp [oddSum]
  simp only [liftToL1Pos_apply_even]
  rw [tsum_mul_left]
  exact div_mul_cancel₀ a hL1

lemma evenSum_liftToL1Pos (lam : l1Pos) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    evenSum (liftToL1Pos lam ha hb).1 = b := by
  have hL2 : evenSum lam.1 ≠ 0 := (evenSum_pos lam).ne'
  dsimp [evenSum]
  simp only [liftToL1Pos_apply_odd]
  rw [tsum_mul_left]
  exact div_mul_cancel₀ b hL2

/-- Lemma 2 (line 250): `(a, b) ∈ ℝ²₊` is a fixed point of `W` if and only if
`liftToL1Pos lam ha hb` is a fixed point of `F`, and every fixed point of `F` arises uniquely in
this way. -/
theorem isFixedPt_opF_iff {θ : ℝ} (hθ : 0 < θ) (lam x : l1Pos) :
    IsFixedPt (opF hθ lam) x ↔
      ∃ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        IsFixedPt (opW θ (oddSum lam.1) (evenSum lam.1)) (a, b) ∧ x = liftToL1Pos lam ha hb := by
  constructor
  · intro hx
    refine ⟨oddSum x.1, evenSum x.1, oddSum_pos x, evenSum_pos x, ?_, ?_⟩
    · have hproj := projOddEven_opF hθ lam x
      rw [hx] at hproj
      exact hproj.symm
    · apply Subtype.ext
      ext n
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have h0 : (opF hθ lam x).1 (2 * k) = x.1 (2 * k) := congr_arg (fun z ↦ z.1 (2 * k)) hx
        rw [← h0, opF_apply_even, liftToL1Pos_apply_even]
        have hproj := congr_arg Prod.fst (projOddEven_opF hθ lam x)
        rw [hx, opW_fst] at hproj
        have hL1 : oddSum lam.1 ≠ 0 := (oddSum_pos lam).ne'
        have hnorm : ‖x.1‖ = oddSum x.1 + evenSum x.1 := (oddSum_add_evenSum_eq_norm x).symm
        rw [hnorm, ← add_assoc]
        calc
          lam.1 (2 * k) * ((1 + oddSum x.1) / (1 + θ + oddSum x.1 + evenSum x.1)) ^ 2
              = (oddSum lam.1 * ((1 + oddSum x.1) / (1 + θ + oddSum x.1 + evenSum x.1)) ^ 2 /
                  oddSum lam.1) * lam.1 (2 * k) := by field_simp [hL1]
          _ = oddSum x.1 / oddSum lam.1 * lam.1 (2 * k) := by rw [← hproj]
      · have h0 : (opF hθ lam x).1 (2 * k + 1) = x.1 (2 * k + 1) :=
          congr_arg (fun z ↦ z.1 (2 * k + 1)) hx
        rw [← h0, opF_apply_odd, liftToL1Pos_apply_odd]
        have hproj := congr_arg Prod.snd (projOddEven_opF hθ lam x)
        rw [hx, opW_snd] at hproj
        have hL2 : evenSum lam.1 ≠ 0 := (evenSum_pos lam).ne'
        have hnorm : ‖x.1‖ = oddSum x.1 + evenSum x.1 := (oddSum_add_evenSum_eq_norm x).symm
        rw [hnorm, ← add_assoc]
        calc
          lam.1 (2 * k + 1) * ((1 + evenSum x.1) / (1 + θ + oddSum x.1 + evenSum x.1)) ^ 2
              = (evenSum lam.1 * ((1 + evenSum x.1) / (1 + θ + oddSum x.1 + evenSum x.1)) ^ 2 /
                  evenSum lam.1) * lam.1 (2 * k + 1) := by field_simp [hL2]
          _ = evenSum x.1 / evenSum lam.1 * lam.1 (2 * k + 1) := by rw [← hproj]
  · rintro ⟨a, b, ha, hb, hfix, rfl⟩
    apply Subtype.ext
    ext n
    have ha_sum : oddSum (liftToL1Pos lam ha hb).1 = a := oddSum_liftToL1Pos lam ha hb
    have hb_sum : evenSum (liftToL1Pos lam ha hb).1 = b := evenSum_liftToL1Pos lam ha hb
    have hnorm : ‖(liftToL1Pos lam ha hb).1‖ = a + b := by
      rw [← oddSum_add_evenSum_eq_norm, ha_sum, hb_sum]
    have hL1 : oddSum lam.1 ≠ 0 := (oddSum_pos lam).ne'
    have hL2 : evenSum lam.1 ≠ 0 := (evenSum_pos lam).ne'
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [opF_apply_even, liftToL1Pos_apply_even, ha_sum, hnorm, ← add_assoc]
      have h1 : oddSum lam.1 * ((1 + a) / (1 + θ + a + b)) ^ 2 = a := congr_arg Prod.fst hfix
      calc
        lam.1 (2 * k) * ((1 + a) / (1 + θ + a + b)) ^ 2
            = (oddSum lam.1 * ((1 + a) / (1 + θ + a + b)) ^ 2 / oddSum lam.1) * lam.1 (2 * k) := by
              field_simp [hL1]
        _ = a / oddSum lam.1 * lam.1 (2 * k) := by rw [h1]
    · rw [opF_apply_odd, liftToL1Pos_apply_odd, hb_sum, hnorm, ← add_assoc]
      have h2 : evenSum lam.1 * ((1 + b) / (1 + θ + a + b)) ^ 2 = b := congr_arg Prod.snd hfix
      calc
        lam.1 (2 * k + 1) * ((1 + b) / (1 + θ + a + b)) ^ 2
            = (evenSum lam.1 * ((1 + b) / (1 + θ + a + b)) ^ 2 / evenSum lam.1) *
                lam.1 (2 * k + 1) := by
              field_simp [hL2]
        _ = b / evenSum lam.1 * lam.1 (2 * k + 1) := by rw [h2]

/-- Remark 2 (Eq. (2.4), lines 278–286): if the 2D trajectory `W^[m](oddSum x₀, evenSum x₀)`
converges to `(a, b) ∈ ℝ²₊`, then the infinite-dimensional trajectory `F^[m](x₀)` converges in
`l¹₊` (in `ℓ¹` norm) to `liftToL1Pos lam ha hb`. -/
theorem tendsto_iterate_opF_of_tendsto_iterate_opW {θ : ℝ} (hθ : 0 < θ) (lam x₀ : l1Pos)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : Tendsto (fun m ↦ (opW θ (oddSum lam.1) (evenSum lam.1))^[m] (oddSum x₀.1, evenSum x₀.1))
      atTop (nhds (a, b))) :
    Tendsto (fun m ↦ (opF hθ lam)^[m] x₀) atTop (nhds (liftToL1Pos lam ha hb)) := by
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  let W := opW θ (oddSum lam.1) (evenSum lam.1)
  let z₀ := (oddSum x₀.1, evenSum x₀.1)
  let p := liftToL1Pos lam ha hb
  have hL1 : 0 < oddSum lam.1 := oddSum_pos lam
  have hL2 : 0 < evenSum lam.1 := evenSum_pos lam
  have hbound : ∀ m : ℕ,
      ‖((opF hθ lam)^[m + 1] x₀).1 - p.1‖ ≤
        (|(W^[m + 1] z₀).1 - a| / oddSum lam.1 + |(W^[m + 1] z₀).2 - b| / evenSum lam.1) *
          ‖lam.1‖ := by
    intro m
    let c1 : ℝ := |(W^[m + 1] z₀).1 - a| / oddSum lam.1
    let c2 : ℝ := |(W^[m + 1] z₀).2 - b| / evenSum lam.1
    have hc1 : 0 ≤ c1 := div_nonneg (abs_nonneg _) hL1.le
    have hc2 : 0 ≤ c2 := div_nonneg (abs_nonneg _) hL2.le
    have hcoord : ∀ n : ℕ, ‖(((opF hθ lam)^[m + 1] x₀).1 - p.1) n‖ ≤ (c1 + c2) * ‖lam.1 n‖ := by
      intro n
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lam.2 n)]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [iterate_opF_apply_even, liftToL1Pos_apply_even]
        have heq : lam.1 (2 * k) * ((W^[m + 1] z₀).1 / oddSum lam.1) -
            a / oddSum lam.1 * lam.1 (2 * k) =
            ((W^[m + 1] z₀).1 - a) / oddSum lam.1 * lam.1 (2 * k) := by ring
        rw [heq, abs_mul, abs_div, abs_of_pos hL1, abs_of_pos (lam.2 (2 * k))]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc2) (lam.2 (2 * k)).le
      · rw [iterate_opF_apply_odd, liftToL1Pos_apply_odd]
        have heq : lam.1 (2 * k + 1) * ((W^[m + 1] z₀).2 / evenSum lam.1) -
            b / evenSum lam.1 * lam.1 (2 * k + 1) =
            ((W^[m + 1] z₀).2 - b) / evenSum lam.1 * lam.1 (2 * k + 1) := by ring
        rw [heq, abs_mul, abs_div, abs_of_pos hL2, abs_of_pos (lam.2 (2 * k + 1))]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc1) (lam.2 (2 * k + 1)).le
    have hsmul : ‖(c1 + c2) • lam.1‖ = (c1 + c2) * ‖lam.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hc1 hc2)]
    calc
      ‖((opF hθ lam)^[m + 1] x₀).1 - p.1‖ ≤ ‖(c1 + c2) • lam.1‖ := by
        refine lp.norm_le_of_tsum_le (by simp) (norm_nonneg _) ?_
        simp only [ENNReal.toReal_one, Real.rpow_one]
        have hsum1 : Summable (fun n : ℕ ↦ ‖(((opF hθ lam)^[m + 1] x₀).1 - p.1) n‖) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            ((summable_l1 ((opF hθ lam)^[m + 1] x₀).1).add (summable_l1 p.1))
          rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
          exact (abs_sub _ _).trans_eq (by
            rw [abs_of_pos (((opF hθ lam)^[m + 1] x₀).2 n), abs_of_pos (p.2 n)])
        have hsum2 : Summable (fun n : ℕ ↦ (c1 + c2) * ‖lam.1 n‖) := by
          have hs : Summable (fun n : ℕ ↦ ‖lam.1 n‖) := by
            simpa only [Real.norm_eq_abs, abs_of_pos (lam.2 _)] using summable_l1 lam.1
          exact hs.mul_left (c1 + c2)
        have htsum_le : ∑' n : ℕ, ‖(((opF hθ lam)^[m + 1] x₀).1 - p.1) n‖ ≤
            ∑' n : ℕ, (c1 + c2) * ‖lam.1 n‖ :=
          Summable.tsum_le_tsum hcoord hsum1 hsum2
        have hnorm2 : ‖(c1 + c2) • lam.1‖ = ∑' n : ℕ, (c1 + c2) * ‖lam.1 n‖ := by
          rw [lp.norm_eq_tsum_rpow (by simp)]
          simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg (add_nonneg hc1 hc2)]
        rw [hnorm2]
        exact htsum_le
      _ = (c1 + c2) * ‖lam.1‖ := hsmul
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have ht1 : Tendsto (fun m ↦ |(W^[m + 1] z₀).1 - a| / oddSum lam.1) atTop (nhds 0) := by
    have h1 := ((continuous_fst.tendsto (a, b)).comp (ht.comp (tendsto_add_atTop_nat 1)))
    simpa [sub_self] using (tendsto_iff_norm_sub_tendsto_zero.mp h1).div_const (oddSum lam.1)
  have ht2 : Tendsto (fun m ↦ |(W^[m + 1] z₀).2 - b| / evenSum lam.1) atTop (nhds 0) := by
    have h2 := ((continuous_snd.tendsto (a, b)).comp (ht.comp (tendsto_add_atTop_nat 1)))
    simpa [sub_self] using (tendsto_iff_norm_sub_tendsto_zero.mp h2).div_const (evenSum lam.1)
  simpa using (ht1.add ht2).mul_const ‖lam.1‖

end Operators

end Papers.arxiv_2402_15479
