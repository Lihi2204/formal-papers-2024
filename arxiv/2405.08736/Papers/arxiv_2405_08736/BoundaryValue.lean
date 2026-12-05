module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "Polytropic Dynamical Systems with Time Singularity", arXiv:2405.08736 (v1),
https://arxiv.org/abs/2405.08736 (DOI: 10.34198/ejms.14324). Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md (modules under Papers/arxiv_2405_08736/). -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.ODE.DirichletBVP
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Nonlinear and Linear Second-Order Two-Point BVPs and Shooting Method

Formalization of Theorem 2.2 (Burden–Faires Dirichlet BVP), Theorem 3.1 (mixed Dirichlet–Neumann
BVP), and Corollary 3.2 (linear BVP) from Oday Hazaimah,
*Polytropic Dynamical Systems with Time Singularity* (`arXiv:2405.08736v1`).

## Method

For a nonlinear second-order equation `x''(t) = f(t, x(t), x'(t))` on `[a, b]` (`a < b`) with
continuous `f`, `f_x`, `f_{x'}` satisfying `f_x > 0` and `|f_{x'}| ≤ M` (`M > 0`), we establish
both existence and uniqueness for:
- the Dirichlet boundary value problem `x(a) = α`, `x(b) = β` (Theorem 2.2), and
- the mixed Dirichlet–Neumann boundary value problem `x(a) = α`, `x'(b) = β` (Theorem 3.1),

via smooth exponential upper and lower solutions `u_±(t) = ℓ(t) ± K z(t)`, an a priori Grönwall
velocity bound, a truncated globally Lipschitz vector field solved globally via
`ODE.nonautFlow`, and one-dimensional shooting with the Intermediate Value Theorem. For the linear
equation `x''(t) = p(t) x'(t) + q(t) x(t) + r(t)` with continuous `p, q, r` and `q > 0`
(Corollary 3.2), we deduce existence and uniqueness for both the mixed BVP and the Dirichlet BVP,
together with the concrete Section 2 benchmark `x'' + sin x' + e^{-tx} = 0` on `[1, 2]`.

## Main declarations

- `Papers.arxiv_2405_08736.IsSecondOrderDirichletBVPSol`,
  `Papers.arxiv_2405_08736.isSecondOrderDirichletBVPSol_def`,
  `Papers.arxiv_2405_08736.isSecondOrderDirichletBVPSol_iff`: solution predicate for
  `x'' = f(t, x, x')`, `x(a) = α`, `x(b) = β`.
- `Papers.arxiv_2405_08736.IsSecondOrderMixedBVPSol`,
  `Papers.arxiv_2405_08736.isSecondOrderMixedBVPSol_def`,
  `Papers.arxiv_2405_08736.isSecondOrderMixedBVPSol_iff`: solution predicate for
  `x'' = f(t, x, x')`, `x(a) = α`, `x'(b) = β`.
- `Papers.arxiv_2405_08736.existsUnique_secondOrderDirichletBVP`: Theorem 2.2 (on arbitrary
  `[a, b]`, `a < b`, including `[0, 1]`).
- `Papers.arxiv_2405_08736.existsUnique_secondOrderDirichletBVP_unit`: Theorem 2.2 specialized to
  `[0, 1]`.
- `Papers.arxiv_2405_08736.existsUnique_secondOrderMixedBVP`: Theorem 3.1.
- `Papers.arxiv_2405_08736.existsUnique_linearMixedBVP`,
  `Papers.arxiv_2405_08736.existsUnique_linearDirichletBVP`: Corollary 3.2 existence and
  uniqueness for linear mixed and Dirichlet BVPs.
- `Papers.arxiv_2405_08736.existsUnique_section2_example`: concrete Section 2 example
  `x''(t) + sin (x'(t)) + exp (-t * x(t)) = 0` on `[1, 2]` with `x(1) = x(2) = 0`.

## Source correspondence

- `Polytropic_Dynamical_Systems_with_Time_Singularity.tex`:
  - Theorem 2.2 (`\eqref{Burd}`, Burden–Faires):
    `Papers.arxiv_2405_08736.existsUnique_secondOrderDirichletBVP`,
    `Papers.arxiv_2405_08736.existsUnique_secondOrderDirichletBVP_unit`.
  - Section 2 illustration (`x'' + sin x' + e^{-tx} = 0`, `x(1) = x(2) = 0`):
    `Papers.arxiv_2405_08736.existsUnique_section2_example`.
  - Theorem 3.1 (`\eqref{bvp}`): `Papers.arxiv_2405_08736.existsUnique_secondOrderMixedBVP`.
  - Corollary 3.2 (`\eqref{Ramos}`): `Papers.arxiv_2405_08736.existsUnique_linearMixedBVP`,
    `Papers.arxiv_2405_08736.existsUnique_linearDirichletBVP`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2405_08736

/-! ### 1. Boundary Value Problem Solution Predicates -/

/-- A function `x : ℝ → ℝ` is a classical `C²` solution on `[a, b]` of the Dirichlet BVP
`x''(t) = f(t, x(t), x'(t))`, `x(a) = α`, `x(b) = β`, with derivative profile `x'`. -/
def IsSecondOrderDirichletBVPSol (f : ℝ → ℝ → ℝ → ℝ) (a b α β : ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ,
    ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
    x a = α ∧ x b = β ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt x' (f t (x t) (x' t)) (Icc a b) t)

/-- Unfolded definition of `Papers.arxiv_2405_08736.IsSecondOrderDirichletBVPSol`. -/
theorem isSecondOrderDirichletBVPSol_def (f : ℝ → ℝ → ℝ → ℝ) (a b α β : ℝ) (x : ℝ → ℝ) :
    IsSecondOrderDirichletBVPSol f a b α β x =
      (∃ x' : ℝ → ℝ,
        ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
        x a = α ∧ x b = β ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x' (f t (x t) (x' t)) (Icc a b) t)) := rfl

@[simp, grind =]
theorem isSecondOrderDirichletBVPSol_iff (f : ℝ → ℝ → ℝ → ℝ) (a b α β : ℝ) (x : ℝ → ℝ) :
    IsSecondOrderDirichletBVPSol f a b α β x ↔
      ∃ x' : ℝ → ℝ,
        ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
        x a = α ∧ x b = β ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x' (f t (x t) (x' t)) (Icc a b) t) := Iff.rfl

/-- A function `x : ℝ → ℝ` is a classical `C²` solution on `[a, b]` of the mixed
Dirichlet–Neumann BVP `x''(t) = f(t, x(t), x'(t))`, `x(a) = α`, `x'(b) = β`. -/
def IsSecondOrderMixedBVPSol (f : ℝ → ℝ → ℝ → ℝ) (a b α β : ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ,
    ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
    x a = α ∧ x' b = β ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt x' (f t (x t) (x' t)) (Icc a b) t)

/-- Unfolded definition of `Papers.arxiv_2405_08736.IsSecondOrderMixedBVPSol`. -/
theorem isSecondOrderMixedBVPSol_def (f : ℝ → ℝ → ℝ → ℝ) (a b α β : ℝ) (x : ℝ → ℝ) :
    IsSecondOrderMixedBVPSol f a b α β x =
      (∃ x' : ℝ → ℝ,
        ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
        x a = α ∧ x' b = β ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x' (f t (x t) (x' t)) (Icc a b) t)) := rfl

@[simp, grind =]
theorem isSecondOrderMixedBVPSol_iff (f : ℝ → ℝ → ℝ → ℝ) (a b α β : ℝ) (x : ℝ → ℝ) :
    IsSecondOrderMixedBVPSol f a b α β x ↔
      ∃ x' : ℝ → ℝ,
        ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
        x a = α ∧ x' b = β ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt x' (f t (x t) (x' t)) (Icc a b) t) := Iff.rfl

/-! ### 2. Maximum Principle and Barrier Helpers -/

section Helpers

/-- Right-endpoint second-derivative test: if `d` attains a maximum on `[a, b]` (`a < b`) at `b`,
with `d'(b) = 0` and left derivative `d''(b) = d₂`, then `d₂ ≤ 0`. -/
private lemma deriv2_nonpos_at_right_max {a b d₂ : ℝ} {d d' : ℝ → ℝ} (hab : a < b)
    (hmax : IsMaxOn d (Icc a b) b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt d (d' t) (Icc a b) t)
    (hd'_b : d' b = 0) (hd''_b : HasDerivWithinAt d' d₂ (Icc a b) b) :
    d₂ ≤ 0 := by
  by_contra hpos; push Not at hpos
  -- Reflect g(h) = d(b - h), g'(h) = -d'(b - h) on [0, b - a]
  let g : ℝ → ℝ := fun h ↦ d (b - h)
  let g' : ℝ → ℝ := fun h ↦ -d' (b - h)
  have hmap : MapsTo (fun h : ℝ ↦ b - h) (Icc 0 (b - a)) (Icc a b) := fun h hh ↦
    ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hg_d : ∀ h ∈ Icc 0 (b - a), HasDerivWithinAt g (g' h) (Icc 0 (b - a)) h := fun h hh ↦ by
    have h1 : HasDerivWithinAt (fun u : ℝ ↦ b - u) (-1) (Icc 0 (b - a)) h :=
      ((hasDerivAt_id h).const_sub b).hasDerivWithinAt
    exact (HasDerivWithinAt.comp h (hd (b - h) (hmap hh)) h1 hmap).congr_deriv (by dsimp [g']; ring)
  have hg'_0 : HasDerivWithinAt g' d₂ (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun u : ℝ ↦ b - u) (-1) (Icc 0 (b - a)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub b).hasDerivWithinAt
    have hcomp := (HasDerivWithinAt.comp (0 : ℝ) (by simpa using hd''_b) h1 hmap).neg
    have hcongr : HasDerivWithinAt g' d₂ (Icc 0 (b - a)) 0 := hcomp.congr_deriv (by ring)
    exact hcongr.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨le_rfl, sub_pos.mpr hab⟩)
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hg'_0
  have hfilt : 𝓝[Ici (0 : ℝ) \ {(0 : ℝ)}] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
    congr 1; ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hfilt] at hlim
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim d₂ hpos
  set η : ℝ := min (δ / 2) ((b - a) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hη_le_ba : η ≤ b - a := ((min_le_right _ _).trans (half_le_self (sub_pos.mpr hab).le))
  have hg_cont : ContinuousOn g (Icc 0 η) := fun s hs ↦
    (hg_d s ⟨hs.1, hs.2.trans hη_le_ba⟩).continuousWithinAt.mono (Icc_subset_Icc_right hη_le_ba)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hη_pos hg_cont
    (fun s hs ↦ (hg_d s ⟨hs.1.le, hs.2.le.trans hη_le_ba⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le (by
        have := min_le_right (δ / 2) ((b - a) / 2); linarith [sub_pos.mpr hab]))))
  have hc_lt_δ : c < δ := hc.2.trans hη_lt_δ
  have hdist := hball hc.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc_lt_δ)
  have hg'0 : g' 0 = 0 := by simp [g', hd'_b]
  have hsl_eq : slope g' 0 c = c⁻¹ * g' c := by
    simp [slope, hg'0]
  rw [Real.dist_eq, hsl_eq] at hdist
  have hpos_prod : 0 < c⁻¹ * g' c := by linarith [(abs_lt.mp hdist).1]
  have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc.1
  have hg'c_pos : 0 < g' c := by nlinarith
  have hg_le : g η ≤ g 0 := by
    dsimp [g]; rw [sub_zero]; exact hmax ⟨by linarith, by linarith⟩
  have hslope_np : (g η - g 0) / (η - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg_le) (by linarith)
  linarith

/-- Smooth universal barrier `z(t) = (exp (M (b - a)) - exp (M (b - t))) / M² - (t - a) / M`,
satisfying `z(a) = 0`, `z'(b) = 0`, `z(t) ≥ 0`, `z'(t) ≥ 0`, and `z''(t) + M z'(t) = -1`. -/
private noncomputable def barrierFun (M a b t : ℝ) : ℝ :=
  (Real.exp (M * (b - a)) - Real.exp (M * (b - t))) / M ^ 2 - (t - a) / M

private noncomputable def barrierDeriv (M b t : ℝ) : ℝ :=
  (Real.exp (M * (b - t)) - 1) / M

private lemma hasDerivAt_barrierFun {M a b : ℝ} (hM : 0 < M) (t : ℝ) :
    HasDerivAt (barrierFun M a b) (barrierDeriv M b t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ M * (b - s)) (-M) t :=
    (((hasDerivAt_id t).const_sub b).const_mul M).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (M * (b - s))) (Real.exp (M * (b - t)) * (-M)) t :=
    h1.exp
  have h3 : HasDerivAt (fun s : ℝ ↦ (Real.exp (M * (b - a)) - Real.exp (M * (b - s))) / M ^ 2)
      (-(Real.exp (M * (b - t)) * (-M)) / M ^ 2) t :=
    (h2.const_sub (Real.exp (M * (b - a)))).div_const (M ^ 2)
  have h4 : HasDerivAt (fun s : ℝ ↦ (s - a) / M) (1 / M) t :=
    ((hasDerivAt_id t).sub_const a).div_const M
  exact (h3.sub h4).congr_deriv (by dsimp [barrierDeriv]; field_simp [hM.ne'])

private lemma hasDerivAt_barrierDeriv {M b : ℝ} (hM : 0 < M) (t : ℝ) :
    HasDerivAt (barrierDeriv M b) (-Real.exp (M * (b - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ M * (b - s)) (-M) t :=
    (((hasDerivAt_id t).const_sub b).const_mul M).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (M * (b - s))) (Real.exp (M * (b - t)) * (-M)) t :=
    h1.exp
  have h3 : HasDerivAt (barrierDeriv M b) ((Real.exp (M * (b - t)) * (-M)) / M) t :=
    (h2.sub_const 1).div_const M
  exact h3.congr_deriv (by field_simp [hM.ne'])

private lemma barrierDeriv_nonneg {M b t : ℝ} (hM : 0 < M) (ht : t ≤ b) :
    0 ≤ barrierDeriv M b t :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM.le (sub_nonneg.mpr ht)))) hM.le

private lemma barrierFun_nonneg {M a b t : ℝ} (hM : 0 < M) (ht : t ∈ Icc a b) :
    0 ≤ barrierFun M a b t := by
  have hmono : MonotoneOn (barrierFun M a b) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (Continuous.continuousOn (by unfold barrierFun; fun_prop))
      (fun s _ ↦ (hasDerivAt_barrierFun hM s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hasDerivAt_barrierFun hM s).deriv]
        exact barrierDeriv_nonneg hM (interior_subset hs).2)
  have ha : barrierFun M a b a = 0 := by simp [barrierFun]
  rw [← ha]
  exact hmono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

private lemma barrier_eq_neg_one {M b t : ℝ} (hM : 0 < M) :
    -Real.exp (M * (b - t)) + M * barrierDeriv M b t = -1 := by
  dsimp [barrierDeriv]
  rw [mul_div_cancel₀ _ hM.ne']
  ring

/-- Clamp `x` into `[lo, hi]`. -/
private def clamp (lo hi x : ℝ) : ℝ := max lo (min x hi)

private lemma clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clamp lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

private lemma clamp_of_mem {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : clamp lo hi x = x := by
  simp [clamp, min_eq_left hx.2, max_eq_right hx.1]

private lemma abs_clamp_sub_clamp_le (lo hi x y : ℝ) :
    |clamp lo hi x - clamp lo hi y| ≤ |x - y| := by
  have hmin : LipschitzWith 1 (fun z : ℝ ↦ min z hi) := LipschitzWith.id.min_const hi
  have hmax := ((LipschitzWith.const lo).max hmin).dist_le_mul x y
  simpa [clamp, Real.dist_eq] using hmax

private lemma abs_sub_clamp_sub_le (lo hi x y : ℝ) :
    |(x - clamp lo hi x) - (y - clamp lo hi y)| ≤ 2 * |x - y| := by
  have h1 := abs_clamp_sub_clamp_le lo hi x y
  have htri : |(x - clamp lo hi x) - (y - clamp lo hi y)| =
      |(x - y) - (clamp lo hi x - clamp lo hi y)| := by congr 1; ring
  rw [htri]
  linarith [abs_sub (x - y) (clamp lo hi x - clamp lo hi y)]

/-- 1D Lipschitz increment bound from a continuous partial derivative bound on a convex set. -/
private lemma abs_sub_le_of_hasDerivAt_le {g g' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (x₁ x₂ : ℝ)
    (hbound : ∀ x ∈ Icc (min x₁ x₂) (max x₁ x₂), |g' x| ≤ C) :
    |g x₁ - g x₂| ≤ C * |x₁ - x₂| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := Icc (min x₁ x₂) (max x₁ x₂)) (C := C)
    (fun s _ ↦ (hg s).hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hbound s hs)
    (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa [Real.norm_eq_abs] using hmv

/-- Strict monotonicity in `x` from `f_x > 0` everywhere. -/
private lemma strictMono_of_hasDerivAt_pos {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hpos : ∀ x, 0 < g' x) : StrictMono g :=
  strictMono_of_deriv_pos fun x ↦ by rw [(hg x).deriv]; exact hpos x

/-- Maximum-principle uniqueness for both Dirichlet (`x(a) = α`, `x(b) = β`) and mixed
(`x(a) = α`, `x'(b) = β`) BVPs when `f_x > 0`. -/
private lemma bvp_sub_nonpos_of_maximum_principle {a b : ℝ} (hab : a < b)
    {d d' d'' : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt d (d' t) (Icc a b) t)
    (hd' : ∀ t ∈ Icc a b, HasDerivWithinAt d' (d'' t) (Icc a b) t)
    (hda : d a ≤ 0)
    (hdb : d b ≤ 0 ∨ d' b = 0)
    (hstrict : ∀ t ∈ Icc a b, 0 < d t → d' t = 0 → 0 < d'' t) :
    ∀ t ∈ Icc a b, d t ≤ 0 := by
  intro t ht
  by_contra hpos; push Not at hpos
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hd_cont
  have hd_t₀ : 0 < d t₀ := lt_of_lt_of_le hpos (hmax ht)
  have ht₀_ne_a : t₀ ≠ a := fun h ↦ by rw [h] at hd_t₀; linarith
  by_cases ht₀_b : t₀ = b
  · rw [ht₀_b] at hmax hd_t₀
    rcases hdb with hb_le | hb_deriv
    · linarith
    · have hle := deriv2_nonpos_at_right_max hab hmax hd hb_deriv (hd' b ⟨hab.le, le_rfl⟩)
      linarith [hstrict b ⟨hab.le, le_rfl⟩ hd_t₀ hb_deriv]
  · have ht₀_oo : t₀ ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht₀_ne_a), lt_of_le_of_ne ht₀.2 ht₀_b⟩
    have hloc : IsLocalMax d t₀ := hmax.isLocalMax (Icc_mem_nhds ht₀_oo.1 ht₀_oo.2)
    have htest := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax hloc
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_oo) fun s hs ↦
        (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((hd' t₀ ht₀).hasDerivAt (Icc_mem_nhds ht₀_oo.1 ht₀_oo.2))
    linarith [hstrict t₀ ht₀ hd_t₀ htest.1]

/-- A priori velocity bound on `[a, b]` when `|x''(t)| ≤ C₀ + M |x'(t)|` and `|x'(t_*)| ≤ v_*`. -/
private lemma abs_vel_le_gronwall {a b C₀ M vstar tstar : ℝ}
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) (htstar : tstar ∈ Icc a b)
    {v v' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (v' t) (Icc a b) t)
    (hv_star : |v tstar| ≤ vstar)
    (hbound : ∀ t ∈ Icc a b, |v' t| ≤ C₀ + M * |v t|) :
    ∀ t ∈ Icc a b, |v t| ≤ (vstar + C₀ * (b - a)) * Real.exp (M * (b - a)) := by
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := v) (f' := v')
    (K := M) (ε := C₀) (δ := vstar) htstar hv
    (by simpa [Real.norm_eq_abs] using hv_star)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_comm]
      exact hbound s hs) t ht
  rw [Real.norm_eq_abs] at hgr
  have hdist : |t - tstar| ≤ b - a := abs_le.mpr
    ⟨by linarith [ht.1, htstar.2], by linarith [ht.2, htstar.1]⟩
  have hba : 0 ≤ b - a := sub_nonneg.mpr (htstar.1.trans htstar.2)
  have hv_nn : 0 ≤ vstar := (abs_nonneg _).trans hv_star
  refine hgr.trans ?_
  unfold gronwallBound
  split_ifs with hM0
  · subst hM0
    simp only [zero_mul, Real.exp_zero, mul_one]
    nlinarith
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hexp_le : Real.exp (M * |t - tstar|) ≤ Real.exp (M * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hM)
    have hy : 0 ≤ M * |t - tstar| := mul_nonneg hM (abs_nonneg _)
    have hsub_le :
        Real.exp (M * |t - tstar|) - 1 ≤ M * |t - tstar| * Real.exp (M * |t - tstar|) := by
      have h1 := Real.add_one_le_exp (-(M * |t - tstar|))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (M * |t - tstar|)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hterm2 : C₀ / M * (Real.exp (M * |t - tstar|) - 1) ≤
        C₀ * (b - a) * Real.exp (M * (b - a)) := by
      calc C₀ / M * (Real.exp (M * |t - tstar|) - 1)
          ≤ C₀ / M * (M * |t - tstar| * Real.exp (M * |t - tstar|)) :=
            mul_le_mul_of_nonneg_left hsub_le (div_nonneg hC₀ hM)
        _ = C₀ * |t - tstar| * Real.exp (M * |t - tstar|) := by field_simp [hM_pos.ne']
        _ ≤ C₀ * (b - a) * Real.exp (M * (b - a)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdist hC₀) hexp_le
              (Real.exp_pos _).le (mul_nonneg hC₀ hba)
    have hterm1 : vstar * Real.exp (M * |t - tstar|) ≤ vstar * Real.exp (M * (b - a)) :=
      mul_le_mul_of_nonneg_left hexp_le hv_nn
    linarith

/-- Shooting lemma for a bounded globally Lipschitz second-order ODE `x'' = Fmod(t, x, x')`:
when `|Fmod t x p| ≤ Bmod` on `[a, b]` (`a < b`), there exists a classical `C²` trajectory `(x, x')`
with `x(a) = α` and either `x'(b) = β` (`isMixed = true`) or `x(b) = β` (`isMixed = false`). -/
private lemma exists_shooting_sol_of_bounded_lipschitz {a b α β Bmod KG : ℝ}
    (hab : a < b) (hBmod : 0 < Bmod) {Fmod : ℝ → ℝ → ℝ → ℝ}
    (hFmod_bdd : ∀ t ∈ Icc a b, ∀ x p, |Fmod t x p| ≤ Bmod)
    (hG_cont : ContinuousOn (Function.uncurry fun t (z : ℝ × ℝ) ↦ (z.2, Fmod t z.1 z.2))
      (Icc a b ×ˢ univ))
    (hG_lip : ∀ t ∈ Icc a b, ∀ z₁ z₂ : ℝ × ℝ,
      ‖(z₁.2, Fmod t z₁.1 z₁.2) - (z₂.2, Fmod t z₂.1 z₂.2)‖ ≤ KG * ‖z₁ - z₂‖)
    (isMixed : Bool) :
    ∃ x x' : ℝ → ℝ,
      ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
      x a = α ∧ (if isMixed then x' b = β else x b = β) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x' (Fmod t (x t) (x' t)) (Icc a b) t) := by
  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun t z ↦ (z.2, Fmod t z.1 z.2)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  let φ : ℝ → ℝ → ℝ × ℝ := fun s t ↦ ODE.nonautFlow G a b a (α, s) t
  let shoot : ℝ → ℝ := fun s ↦ if isMixed then (φ s b).2 else (φ s b).1
  have hshoot_cont : Continuous shoot := by
    have hφ_cont : Continuous (fun s ↦ φ s b) := by
      rw [Metric.continuous_iff]
      intro s₀ ε hε
      set C := Real.exp (KG * |b - a|)
      have hC : 0 < C := Real.exp_pos _
      refine ⟨ε / C, div_pos hε hC, fun s hs ↦ ?_⟩
      have hpair : dist (α, s) (α, s₀) = dist s s₀ := by simp [Prod.dist_eq]
      have hlip := ODE.dist_nonautFlow_self_le ha_mem hb_mem hG_cont hG_lip (α, s) (α, s₀)
      calc dist (φ s b) (φ s₀ b) ≤ dist s s₀ * C := by rwa [hpair] at hlip
        _ < (ε / C) * C := mul_lt_mul_of_pos_right hs hC
        _ = ε := div_mul_cancel₀ ε hC.ne'
    cases hm : isMixed
    · simp only [shoot, hm, Bool.false_eq_true, ↓reduceIte]; exact continuous_fst.comp hφ_cont
    · simp only [shoot, hm, ↓reduceIte]; exact continuous_snd.comp hφ_cont
  have hvel_bounds : ∀ s t, t ∈ Icc a b →
      s - Bmod * (t - a) ≤ (φ s t).2 ∧ (φ s t).2 ≤ s + Bmod * (t - a) := fun s t ht ↦ by
    have hinit : (φ s a).2 = s := by simp [φ, ODE.nonautFlow_init G ha_mem]
    have hd2 : ∀ u ∈ Icc a b, HasDerivWithinAt (fun r ↦ (φ s r).2)
        (Fmod u (φ s u).1 (φ s u).2) (Icc a b) u := fun u hu ↦
      (ODE.hasDerivWithinAt_nonautFlow ha_mem hG_cont hG_lip (α, s) hu).snd
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r ↦ (φ s r).2)
      (f' := fun u ↦ Fmod u (φ s u).1 (φ s u).2) (C := Bmod) hd2
      (fun u hu ↦ by simpa [Real.norm_eq_abs] using hFmod_bdd u hu _ _)
      (convex_Icc a b) ha_mem ht
    rw [hinit, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmv
    have habs := abs_le.mp hmv
    exact ⟨by linarith, by linarith⟩
  have hpos_bounds : ∀ s,
      α + s * (b - a) - Bmod * (b - a) ^ 2 ≤ (φ s b).1 ∧
      (φ s b).1 ≤ α + s * (b - a) + Bmod * (b - a) ^ 2 := fun s ↦ by
    have hinit : (φ s a).1 = α := by simp [φ, ODE.nonautFlow_init G ha_mem]
    have hd1 : ∀ u ∈ Icc a b, HasDerivWithinAt (fun r ↦ (φ s r).1) (φ s u).2 (Icc a b) u :=
      fun u hu ↦ (ODE.hasDerivWithinAt_nonautFlow ha_mem hG_cont hG_lip (α, s) hu).fst
    have hdiff : ∀ u ∈ Icc a b,
        HasDerivWithinAt (fun r ↦ (φ s r).1 - s * (r - a)) ((φ s u).2 - s) (Icc a b) u :=
      fun u hu ↦ (hd1 u hu).sub
        ((((hasDerivAt_id u).sub_const a).const_mul s).congr_deriv (mul_one s) |>.hasDerivWithinAt)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ (φ s r).1 - s * (r - a)) (f' := fun u ↦ (φ s u).2 - s)
      (C := Bmod * (b - a)) hdiff
      (fun u hu ↦ by
        have hb := hvel_bounds s u hu
        rw [Real.norm_eq_abs, abs_le]
        have hu_le : u - a ≤ b - a := sub_le_sub_right hu.2 a
        exact ⟨by nlinarith, by nlinarith⟩)
      (convex_Icc a b) ha_mem hb_mem
    rw [hinit, sub_self, mul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab.le)] at hmv
    have habs := abs_le.mp hmv
    exact ⟨by nlinarith, by nlinarith⟩
  set S_big : ℝ := max (|β| + Bmod * (b - a) + 1)
    ((|β - α| + Bmod * (b - a) ^ 2) / (b - a) + 1)
  have hS_pos : 0 < S_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmul_S : |β - α| + Bmod * (b - a) ^ 2 ≤ S_big * (b - a) := by
    have h2 : (|β - α| + Bmod * (b - a) ^ 2) / (b - a) + 1 ≤ S_big := le_max_right _ _
    have := mul_le_mul_of_nonneg_right
      (by linarith : (|β - α| + Bmod * (b - a) ^ 2) / (b - a) ≤ S_big) hba.le
    rwa [div_mul_cancel₀ _ hba.ne'] at this
  have hshoot_lo : shoot (-S_big) ≤ β := by
    have h1 : |β| + Bmod * (b - a) + 1 ≤ S_big := le_max_left _ _
    cases hm : isMixed
    · simp only [shoot, hm, Bool.false_eq_true, ↓reduceIte]
      have habs : α - β ≤ |β - α| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [(hpos_bounds (-S_big)).2]
    · simp only [shoot, hm, ↓reduceIte]
      linarith [(hvel_bounds (-S_big) b hb_mem).2, neg_le_abs β]
  have hshoot_hi : β ≤ shoot S_big := by
    have h1 : |β| + Bmod * (b - a) + 1 ≤ S_big := le_max_left _ _
    cases hm : isMixed
    · simp only [shoot, hm, Bool.false_eq_true, ↓reduceIte]
      linarith [(hpos_bounds S_big).1, le_abs_self (β - α)]
    · simp only [shoot, hm, ↓reduceIte]
      linarith [(hvel_bounds S_big b hb_mem).1, le_abs_self β]
  obtain ⟨sstar, -, hsstar⟩ := intermediate_value_Icc (by linarith : -S_big ≤ S_big)
    hshoot_cont.continuousOn ⟨hshoot_lo, hshoot_hi⟩
  refine ⟨fun t ↦ (φ sstar t).1, fun t ↦ (φ sstar t).2,
    continuous_fst.comp_continuousOn (ODE.continuousOn_nonautFlow ha_mem hG_cont hG_lip (α, sstar)),
    continuous_snd.comp_continuousOn (ODE.continuousOn_nonautFlow ha_mem hG_cont hG_lip (α, sstar)),
    by simp [φ, ODE.nonautFlow_init G ha_mem],
    by cases hm : isMixed <;> simpa [shoot, hm] using hsstar,
    fun t ht ↦ (ODE.hasDerivWithinAt_nonautFlow ha_mem hG_cont hG_lip (α, sstar) ht).fst,
    fun t ht ↦ (ODE.hasDerivWithinAt_nonautFlow ha_mem hG_cont hG_lip (α, sstar) ht).snd⟩

/-- Existence of a `C²` solution to the clamped-and-penalized modified second-order BVP
`x'' = f(t, clamp_{u₋, u₊}(x), clamp_{-P₁, P₁}(x')) + clamp_{-1, 1}(x - clamp_{u₋, u₊}(x))`
with `x(a) = α` and either `x(b) = β` or `x'(b) = β`. -/
private lemma exists_clamped_bvp_sol {a b α β M R₀ P₁ : ℝ} (hab : a < b) (hM : 0 < M)
    (hP₁ : 0 < P₁) {f fx fp : ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfx_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun y ↦ f t y p) (fx t x p) x)
    (hfx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fx p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfp_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun q ↦ f t x q) (fp t x p) p)
    (hfp_bound : ∀ t ∈ Icc a b, ∀ x p, |fp t x p| ≤ M)
    {uL uU : ℝ → ℝ} (huL_cont : ContinuousOn uL (Icc a b)) (huU_cont : ContinuousOn uU (Icc a b))
    (hord : ∀ t ∈ Icc a b, uL t ≤ uU t)
    (hu_bound : ∀ t ∈ Icc a b, |uL t| ≤ R₀ ∧ |uU t| ≤ R₀)
    (isMixed : Bool) :
    let Fmod : ℝ → ℝ → ℝ → ℝ := fun t x p ↦
      f t (clamp (uL t) (uU t) x) (clamp (-P₁) P₁ p) +
        clamp (-1) 1 (x - clamp (uL t) (uU t) x)
    ∃ x x' : ℝ → ℝ,
      ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
      x a = α ∧ (if isMixed then x' b = β else x b = β) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x' (Fmod t (x t) (x' t)) (Icc a b) t) := by
  intro Fmod
  have hbox : IsCompact (Icc a b ×ˢ (Icc (-R₀) R₀ ×ˢ Icc (-P₁) P₁)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨Lx', hLx'⟩ := hbox.exists_bound_of_continuousOn
    (hfx_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨Bf', hBf'⟩ := hbox.exists_bound_of_continuousOn
    (hf_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  set Lx : ℝ := max Lx' 0
  set Bmod : ℝ := max Bf' 0 + 1
  have hclamp_mem_R₀ : ∀ t ∈ Icc a b, ∀ x, clamp (uL t) (uU t) x ∈ Icc (-R₀) R₀ := fun t ht x ↦ by
    have hm := clamp_mem (hord t ht) x; have hbu := hu_bound t ht
    exact ⟨by linarith [(abs_le.mp hbu.1).1, hm.1], by linarith [(abs_le.mp hbu.2).2, hm.2]⟩
  have hFmod_bdd : ∀ t ∈ Icc a b, ∀ x p, |Fmod t x p| ≤ Bmod := fun t ht x p ↦ by
    have hmem : (t, clamp (uL t) (uU t) x, clamp (-P₁) P₁ p) ∈
        Icc a b ×ˢ (Icc (-R₀) R₀ ×ˢ Icc (-P₁) P₁) :=
      ⟨ht, hclamp_mem_R₀ t ht x, clamp_mem (by linarith) p⟩
    have hf_le : |f t (clamp (uL t) (uU t) x) (clamp (-P₁) P₁ p)| ≤ max Bf' 0 :=
      (by simpa [Real.norm_eq_abs] using hBf' _ hmem : _ ≤ Bf').trans (le_max_left Bf' 0)
    have hpen_le : |clamp (-1) 1 (x - clamp (uL t) (uU t) x)| ≤ 1 :=
      abs_le.mpr (clamp_mem (by norm_num) _)
    exact (abs_add_le _ _).trans (by dsimp [Bmod]; linarith)
  have hG_cont : ContinuousOn (Function.uncurry fun t (z : ℝ × ℝ) ↦ (z.2, Fmod t z.1 z.2))
      (Icc a b ×ˢ univ) := by
    have huL_sub : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ uL p.1) (Icc a b ×ˢ univ) :=
      huL_cont.comp continuousOn_fst fun p hp ↦ hp.1
    have huU_sub : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ uU p.1) (Icc a b ×ˢ univ) :=
      huU_cont.comp continuousOn_fst fun p hp ↦ hp.1
    have hx_sub : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (Icc a b ×ˢ univ) :=
      (continuous_fst.comp continuous_snd).continuousOn
    have hp_sub : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (Icc a b ×ˢ univ) :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hcl_x := huL_sub.sup (hx_sub.inf huU_sub)
    have hcl_p := (continuousOn_const (c := -P₁)).sup (hp_sub.inf (continuousOn_const (c := P₁)))
    have hpen := (continuousOn_const (c := (-1 : ℝ))).sup
      ((hx_sub.sub hcl_x).inf (continuousOn_const (c := (1 : ℝ))))
    exact hp_sub.prodMk ((hf_cont.comp (continuousOn_fst.prodMk (hcl_x.prodMk hcl_p))
      fun p hp ↦ ⟨hp.1, trivial⟩).add hpen)
  set KG : ℝ := max 1 (Lx + M + 2)
  have hG_lip : ∀ t ∈ Icc a b, ∀ z₁ z₂ : ℝ × ℝ,
      ‖(z₁.2, Fmod t z₁.1 z₁.2) - (z₂.2, Fmod t z₂.1 z₂.2)‖ ≤ KG * ‖z₁ - z₂‖ := by
    intro t ht z₁ z₂
    have hdz1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have hdz2 : |z₁.2 - z₂.2| ≤ ‖z₁ - z₂‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |z₁.2 - z₂.2| ≤ KG * ‖z₁ - z₂‖
      exact (by linarith : |z₁.2 - z₂.2| ≤ 1 * ‖z₁ - z₂‖).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · change |Fmod t z₁.1 z₁.2 - Fmod t z₂.1 z₂.2| ≤ KG * ‖z₁ - z₂‖
      set y₁ := clamp (uL t) (uU t) z₁.1; set y₂ := clamp (uL t) (uU t) z₂.1
      set q₁ := clamp (-P₁) P₁ z₁.2; set q₂ := clamp (-P₁) P₁ z₂.2
      have hfx_diff : |f t y₁ q₁ - f t y₂ q₁| ≤ Lx * |y₁ - y₂| :=
        abs_sub_le_of_hasDerivAt_le (fun y ↦ hfx_deriv t ht y q₁) y₁ y₂ fun y hy ↦ by
          have hy1 := hclamp_mem_R₀ t ht z₁.1; have hy2 := hclamp_mem_R₀ t ht z₂.1
          have hyR : y ∈ Icc (-R₀) R₀ :=
            ⟨(le_min hy1.1 hy2.1).trans hy.1, hy.2.trans (max_le hy1.2 hy2.2)⟩
          have hmem : (t, y, q₁) ∈ Icc a b ×ˢ (Icc (-R₀) R₀ ×ˢ Icc (-P₁) P₁) :=
            ⟨ht, hyR, clamp_mem (by linarith) z₁.2⟩
          exact (by simpa [Real.norm_eq_abs] using hLx' _ hmem : _ ≤ Lx').trans
            (le_max_left Lx' 0)
      have hfp_diff : |f t y₂ q₁ - f t y₂ q₂| ≤ M * |q₁ - q₂| :=
        abs_sub_le_of_hasDerivAt_le (fun q ↦ hfp_deriv t ht y₂ q) q₁ q₂
          (fun q _ ↦ hfp_bound t ht y₂ q)
      have hf_diff : |f t y₁ q₁ - f t y₂ q₂| ≤ Lx * |z₁.1 - z₂.1| + M * |z₁.2 - z₂.2| := by
        have htri : |f t y₁ q₁ - f t y₂ q₂| ≤
            |f t y₁ q₁ - f t y₂ q₁| + |f t y₂ q₁ - f t y₂ q₂| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (f t y₁ q₁ - f t y₂ q₁) (f t y₂ q₁ - f t y₂ q₂)
        have hLx_nn : 0 ≤ Lx := le_max_right _ _
        nlinarith [abs_clamp_sub_clamp_le (uL t) (uU t) z₁.1 z₂.1,
          abs_clamp_sub_clamp_le (-P₁) P₁ z₁.2 z₂.2]
      have hpen_diff := (abs_clamp_sub_clamp_le (-1) 1 (z₁.1 - y₁) (z₂.1 - y₂)).trans
        (abs_sub_clamp_sub_le (uL t) (uU t) z₁.1 z₂.1)
      have hsum : |Fmod t z₁.1 z₁.2 - Fmod t z₂.1 z₂.2| ≤
          |f t y₁ q₁ - f t y₂ q₂| + |clamp (-1) 1 (z₁.1 - y₁) - clamp (-1) 1 (z₂.1 - y₂)| := by
        dsimp [Fmod]
        rw [show (f t y₁ q₁ + clamp (-1) 1 (z₁.1 - y₁)) -
            (f t y₂ q₂ + clamp (-1) 1 (z₂.1 - y₂)) =
            (f t y₁ q₁ - f t y₂ q₂) +
            (clamp (-1) 1 (z₁.1 - y₁) - clamp (-1) 1 (z₂.1 - y₂)) by ring]
        exact abs_add_le _ _
      nlinarith [le_max_right 1 (Lx + M + 2), le_max_right Lx' 0, norm_nonneg (z₁ - z₂)]
  exact exists_shooting_sol_of_bounded_lipschitz (α := α) (β := β) hab
    (by linarith [le_max_right Bf' 0]) hFmod_bdd hG_cont hG_lip isMixed

/-- Unified barrier-to-BVP engine: given smooth upper/lower solutions `u₊, u₋` on `[a, b]`
with `u₋ ≤ u₊`, `u₋(a) ≤ α ≤ u₊(a)`, and matching right-endpoint condition (either Dirichlet
`u₋(b) ≤ β ≤ u₊(b)` or mixed `u₊'(b) = u₋'(b) = β`), produces a classical `C²` solution `x`
of `x'' = f(t, x, x')` satisfying `u₋ ≤ x ≤ u₊` and the chosen boundary conditions. -/
private lemma exists_bvp_sol_of_barriers {a b α β M : ℝ} (hab : a < b) (hM : 0 < M)
    {f fx fp : ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfx_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun y ↦ f t y p) (fx t x p) x)
    (hfx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fx p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfp_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun q ↦ f t x q) (fp t x p) p)
    (hfp_bound : ∀ t ∈ Icc a b, ∀ x p, |fp t x p| ≤ M)
    {uL uL' uL'' uU uU' uU'' : ℝ → ℝ}
    (huL_cont : ContinuousOn uL (Icc a b)) (huL'_cont : ContinuousOn uL' (Icc a b))
    (huU_cont : ContinuousOn uU (Icc a b)) (huU'_cont : ContinuousOn uU' (Icc a b))
    (huL_d : ∀ t ∈ Icc a b, HasDerivWithinAt uL (uL' t) (Icc a b) t)
    (huL'_d : ∀ t ∈ Icc a b, HasDerivWithinAt uL' (uL'' t) (Icc a b) t)
    (huU_d : ∀ t ∈ Icc a b, HasDerivWithinAt uU (uU' t) (Icc a b) t)
    (huU'_d : ∀ t ∈ Icc a b, HasDerivWithinAt uU' (uU'' t) (Icc a b) t)
    (hord : ∀ t ∈ Icc a b, uL t ≤ uU t)
    (hL_ineq : ∀ t ∈ Icc a b, f t (uL t) (uL' t) ≤ uL'' t)
    (hU_ineq : ∀ t ∈ Icc a b, uU'' t ≤ f t (uU t) (uU' t))
    (ha_L : uL a ≤ α) (ha_U : α ≤ uU a)
    (isMixed : Bool)
    (hb_cond : if isMixed then uL' b = β ∧ uU' b = β else uL b ≤ β ∧ β ≤ uU b) :
    ∃ x x' : ℝ → ℝ,
      ContinuousOn x (Icc a b) ∧ ContinuousOn x' (Icc a b) ∧
      x a = α ∧ (if isMixed then x' b = β else x b = β) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x' (f t (x t) (x' t)) (Icc a b) t) := by
  obtain ⟨RL, hRL⟩ := isCompact_Icc.exists_bound_of_continuousOn huL_cont
  obtain ⟨RU, hRU⟩ := isCompact_Icc.exists_bound_of_continuousOn huU_cont
  obtain ⟨PL, hPL⟩ := isCompact_Icc.exists_bound_of_continuousOn huL'_cont
  obtain ⟨PU, hPU⟩ := isCompact_Icc.exists_bound_of_continuousOn huU'_cont
  set R₀ : ℝ := max (max RL RU) 1
  have hu_bound : ∀ t ∈ Icc a b, |uL t| ≤ R₀ ∧ |uU t| ≤ R₀ := fun t ht ↦
    ⟨(by simpa [Real.norm_eq_abs] using hRL t ht : |uL t| ≤ RL).trans
      ((le_max_left RL RU).trans (le_max_left _ _)),
     (by simpa [Real.norm_eq_abs] using hRU t ht : |uU t| ≤ RU).trans
      ((le_max_right RL RU).trans (le_max_left _ _))⟩
  obtain ⟨C₀', hC₀'⟩ :=
    (isCompact_Icc.prod (isCompact_Icc (a := -R₀) (b := R₀))).exists_bound_of_continuousOn
      (hf_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
        fun p hp ↦ ⟨hp.1, trivial⟩)
  set C₀ : ℝ := max C₀' 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hf0_le : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-R₀) R₀, |f t y 0| ≤ C₀ := fun t ht y hy ↦
    (by simpa [Real.norm_eq_abs] using hC₀' (t, y) ⟨ht, hy⟩ : |f t y 0| ≤ C₀').trans
      (le_max_left C₀' 0)
  set vstar : ℝ := max (2 * R₀ / (b - a)) |β|
  set P₀ : ℝ := (vstar + C₀ * (b - a)) * Real.exp (M * (b - a))
  set P₁ : ℝ := max P₀ (max (max PL PU) 0) + 1
  have hP₁ : 0 < P₁ := by
    have : 0 ≤ max P₀ (max (max PL PU) 0) := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hP₀_lt : P₀ < P₁ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hu'_le : ∀ t ∈ Icc a b, |uL' t| ≤ P₁ ∧ |uU' t| ≤ P₁ := fun t ht ↦
    ⟨(by simpa [Real.norm_eq_abs] using hPL t ht : |uL' t| ≤ PL).trans ((le_max_left PL PU).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (lt_add_one _).le))),
     (by simpa [Real.norm_eq_abs] using hPU t ht : |uU' t| ≤ PU).trans ((le_max_right PL PU).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (lt_add_one _).le)))⟩
  let Fmod : ℝ → ℝ → ℝ → ℝ := fun t x p ↦
    f t (clamp (uL t) (uU t) x) (clamp (-P₁) P₁ p) +
      clamp (-1) 1 (x - clamp (uL t) (uU t) x)
  obtain ⟨x, x', hx_cont, hx'_cont, hx_a, hx_b, hx_d, hx'_d⟩ :=
    exists_clamped_bvp_sol (α := α) (β := β) hab hM hP₁ hf_cont hfx_deriv hfx_cont
      hfp_deriv hfp_bound huL_cont huU_cont hord hu_bound isMixed
  have hx_le_uU : ∀ t ∈ Icc a b, x t ≤ uU t := fun t ht ↦ by
    have hsub := bvp_sub_nonpos_of_maximum_principle hab
      (d := fun s ↦ x s - uU s) (d' := fun s ↦ x' s - uU' s)
      (d'' := fun s ↦ Fmod s (x s) (x' s) - uU'' s)
      (hx_cont.sub huU_cont) (fun s hs ↦ (hx_d s hs).sub (huU_d s hs))
      (fun s hs ↦ (hx'_d s hs).sub (huU'_d s hs)) (by linarith)
      (by cases hm : isMixed <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hb_cond hx_b
          · exact Or.inl (by linarith [hb_cond.2, hx_b])
          · exact Or.inr (by linarith [hb_cond.2, hx_b]))
      (fun s hs hpos hd0 ↦ by
        have hgt : uU s < x s := by linarith
        have hxeq : x' s = uU' s := by linarith
        have hcl_x : clamp (uL s) (uU s) (x s) = uU s := by
          simp [clamp, min_eq_right hgt.le, max_eq_right (hord s hs)]
        have hcl_p : clamp (-P₁) P₁ (x' s) = uU' s := by
          rw [hxeq]; exact clamp_of_mem (abs_le.mp (hu'_le s hs).2)
        have hpen_pos : 0 < clamp (-1) 1 (x s - uU s) :=
          lt_of_lt_of_le (lt_min (by linarith) zero_lt_one) (le_max_right _ _)
        dsimp [Fmod]; rw [hcl_x, hcl_p]; linarith [hU_ineq s hs])
    linarith [hsub t ht]
  have huL_le_x : ∀ t ∈ Icc a b, uL t ≤ x t := fun t ht ↦ by
    have hsub := bvp_sub_nonpos_of_maximum_principle hab
      (d := fun s ↦ uL s - x s) (d' := fun s ↦ uL' s - x' s)
      (d'' := fun s ↦ uL'' s - Fmod s (x s) (x' s))
      (huL_cont.sub hx_cont) (fun s hs ↦ (huL_d s hs).sub (hx_d s hs))
      (fun s hs ↦ (huL'_d s hs).sub (hx'_d s hs)) (by linarith)
      (by cases hm : isMixed <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hb_cond hx_b
          · exact Or.inl (by linarith [hb_cond.1, hx_b])
          · exact Or.inr (by linarith [hb_cond.1, hx_b]))
      (fun s hs hpos hd0 ↦ by
        have hlt : x s < uL s := by linarith
        have hxeq : x' s = uL' s := by linarith
        have hcl_x : clamp (uL s) (uU s) (x s) = uL s := by
          simp [clamp, min_eq_left (hlt.le.trans (hord s hs)), max_eq_left hlt.le]
        have hcl_p : clamp (-P₁) P₁ (x' s) = uL' s := by
          rw [hxeq]; exact clamp_of_mem (abs_le.mp (hu'_le s hs).1)
        have hpen_neg : clamp (-1) 1 (x s - uL s) < 0 :=
          max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        dsimp [Fmod]; rw [hcl_x, hcl_p]; linarith [hL_ineq s hs])
    linarith [hsub t ht]
  have hx_mem_R₀ : ∀ t ∈ Icc a b, x t ∈ Icc (-R₀) R₀ := fun t ht ↦ by
    have hbu := hu_bound t ht
    exact ⟨by linarith [(abs_le.mp hbu.1).1, huL_le_x t ht],
           by linarith [(abs_le.mp hbu.2).2, hx_le_uU t ht]⟩
  have hFmod_bound_x : ∀ t ∈ Icc a b, |Fmod t (x t) (x' t)| ≤ C₀ + M * |x' t| := fun t ht ↦ by
    have hcl_x : clamp (uL t) (uU t) (x t) = x t := clamp_of_mem ⟨huL_le_x t ht, hx_le_uU t ht⟩
    have hpen0 : clamp (-1) 1 (x t - x t) = 0 := by
      rw [sub_self]; exact clamp_of_mem ⟨by norm_num, by norm_num⟩
    dsimp [Fmod]; rw [hcl_x, hpen0, add_zero]
    set q := clamp (-P₁) P₁ (x' t)
    have hq_le : |q| ≤ |x' t| := by
      have h0 : clamp (-P₁) P₁ 0 = 0 := clamp_of_mem ⟨by linarith, by linarith⟩
      have hcl := abs_clamp_sub_clamp_le (-P₁) P₁ (x' t) 0
      rwa [h0, sub_zero, sub_zero] at hcl
    have hfp := abs_sub_le_of_hasDerivAt_le (fun r ↦ hfp_deriv t ht (x t) r) q 0
      (fun r _ ↦ hfp_bound t ht (x t) r)
    rw [sub_zero] at hfp
    have htri := abs_add_le (f t (x t) q - f t (x t) 0) (f t (x t) 0)
    rw [sub_add_cancel] at htri
    linarith [hf0_le t ht (x t) (hx_mem_R₀ t ht), mul_le_mul_of_nonneg_left hq_le hM.le]
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have h_exists_tstar : ∃ tstar ∈ Icc a b, |x' tstar| ≤ vstar := by
    cases hm : isMixed
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x x' hab hx_cont
        (fun s hs ↦ (hx_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
      rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab)]
      have hxb := abs_le.mpr (hx_mem_R₀ b hb_mem); have hxa := abs_le.mpr (hx_mem_R₀ a ha_mem)
      exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith))
        (sub_pos.mpr hab).le).trans (le_max_left _ _)
    · simp only [hm, ↓reduceIte] at hx_b
      exact ⟨b, hb_mem, by rw [hx_b]; exact le_max_right _ _⟩
  obtain ⟨tstar, htstar, hvstar⟩ := h_exists_tstar
  have hx'_le_P₁ : ∀ t ∈ Icc a b, |x' t| ≤ P₁ := fun t ht ↦
    (abs_vel_le_gronwall hC₀ hM.le htstar hx'_d hvstar hFmod_bound_x t ht).trans hP₀_lt.le
  refine ⟨x, x', hx_cont, hx'_cont, hx_a, hx_b, hx_d, fun t ht ↦ ?_⟩
  have hEq : Fmod t (x t) (x' t) = f t (x t) (x' t) := by
    have hcl_x : clamp (uL t) (uU t) (x t) = x t := clamp_of_mem ⟨huL_le_x t ht, hx_le_uU t ht⟩
    have hcl_p : clamp (-P₁) P₁ (x' t) = x' t := clamp_of_mem (abs_le.mp (hx'_le_P₁ t ht))
    have hpen0 : clamp (-1) 1 (x t - x t) = 0 := by
      rw [sub_self]; exact clamp_of_mem ⟨by norm_num, by norm_num⟩
    dsimp [Fmod]; rw [hcl_x, hcl_p, hpen0, add_zero]
  rw [← hEq]; exact hx'_d t ht

end Helpers

/-! ### 3. Nonlinear Second-Order Dirichlet and Mixed Boundary Value Problems -/

/-- Existence and uniqueness for nonlinear second-order Dirichlet boundary value problems on
`[a, b]`: if `f, f_x, f_{x'}` are continuous on `[a, b] × ℝ × ℝ` (`a < b`), `f_x > 0` everywhere,
and `|f_{x'}| ≤ M` (`M > 0`), then `x''(t) = f(t, x(t), x'(t))`, `x(a) = α`, `x(b) = β` has a unique
classical `C²` solution on `[a, b]`. -/
theorem existsUnique_secondOrderDirichletBVP {a b α β M : ℝ} (hab : a < b) (hM : 0 < M)
    {f fx fp : ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfx_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun y ↦ f t y p) (fx t x p) x)
    (hfx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fx p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfx_pos : ∀ t ∈ Icc a b, ∀ x p, 0 < fx t x p)
    (hfp_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun q ↦ f t x q) (fp t x p) p)
    (hfp_bound : ∀ t ∈ Icc a b, ∀ x p, |fp t x p| ≤ M) :
    (∃ x : ℝ → ℝ, IsSecondOrderDirichletBVPSol f a b α β x) ∧
      ∀ x₁ x₂ : ℝ → ℝ,
        IsSecondOrderDirichletBVPSol f a b α β x₁ →
        IsSecondOrderDirichletBVPSol f a b α β x₂ →
        EqOn x₁ x₂ (Icc a b) := by
  constructor
  · set slope : ℝ := (β - α) / (b - a)
    let ell : ℝ → ℝ := fun t ↦ α + slope * (t - a)
    have hell_cont : ContinuousOn ell (Icc a b) :=
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hf_ell_cont : ContinuousOn (fun t ↦ f t (ell t) slope) (Icc a b) :=
      hf_cont.comp (continuousOn_id.prodMk (hell_cont.prodMk continuousOn_const))
        fun t ht ↦ ⟨ht, trivial⟩
    obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_ell_cont
    set K : ℝ := max K' 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let uL : ℝ → ℝ := fun t ↦ ell t - K * barrierFun M a b t
    let uL' : ℝ → ℝ := fun t ↦ slope - K * barrierDeriv M b t
    let uL'' : ℝ → ℝ := fun t ↦ K * Real.exp (M * (b - t))
    let uU : ℝ → ℝ := fun t ↦ ell t + K * barrierFun M a b t
    let uU' : ℝ → ℝ := fun t ↦ slope + K * barrierDeriv M b t
    let uU'' : ℝ → ℝ := fun t ↦ -K * Real.exp (M * (b - t))
    have hell_d : ∀ t, HasDerivAt ell slope t := fun t ↦
      ((((hasDerivAt_id t).sub_const a).const_mul slope).const_add α).congr_deriv (mul_one slope)
    have hz_a : barrierFun M a b a = 0 := by simp [barrierFun]
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hell_b : ell b = β := by dsimp [ell, slope]; rw [div_mul_cancel₀ _ hba_ne]; ring
    obtain ⟨x, x', hx_c, hx'_c, hxa, hxb, hxd, hx'd⟩ := exists_bvp_sol_of_barriers (α := α)
      (β := β) hab hM hf_cont hfx_deriv hfx_cont hfp_deriv hfp_bound
      (uL := uL) (uL' := uL') (uL'' := uL'') (uU := uU) (uU' := uU') (uU'' := uU'')
      (Continuous.continuousOn (by unfold uL ell barrierFun; fun_prop))
      (Continuous.continuousOn (by unfold uL' barrierDeriv; fun_prop))
      (Continuous.continuousOn (by unfold uU ell barrierFun; fun_prop))
      (Continuous.continuousOn (by unfold uU' barrierDeriv; fun_prop))
      (fun t _ ↦ ((hell_d t).sub ((hasDerivAt_barrierFun hM t).const_mul K)).hasDerivWithinAt)
      (fun t _ ↦
        (((hasDerivAt_barrierDeriv hM t).const_mul K).const_sub slope).congr_deriv
          (by dsimp [uL'']; ring) |>.hasDerivWithinAt)
      (fun t _ ↦ ((hell_d t).add ((hasDerivAt_barrierFun hM t).const_mul K)).hasDerivWithinAt)
      (fun t _ ↦
        (((hasDerivAt_barrierDeriv hM t).const_mul K).const_add slope).congr_deriv
          (by dsimp [uU'']; ring) |>.hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp [uL, uU]
        have hz := mul_nonneg hK_pos.le (barrierFun_nonneg hM ht)
        linarith)
      (fun t ht ↦ by
        have h1 : f t (uL t) (uL' t) ≤ f t (ell t) (uL' t) :=
          (strictMono_of_hasDerivAt_pos (fun y ↦ hfx_deriv t ht y (uL' t))
            (fun y ↦ hfx_pos t ht y (uL' t))).monotone (by
              dsimp [uL]
              have hz := mul_nonneg hK_pos.le (barrierFun_nonneg hM ht)
              linarith)
        have h2 := abs_sub_le_of_hasDerivAt_le (fun q ↦ hfp_deriv t ht (ell t) q)
          (uL' t) slope (fun q _ ↦ hfp_bound t ht (ell t) q)
        have h3 : f t (ell t) slope ≤ K := by
          have hnorm : |f t (ell t) slope| ≤ K' := by simpa [Real.norm_eq_abs] using hK' t ht
          exact ((le_abs_self _).trans hnorm).trans (le_max_left K' 1)
        have h4 : M * |uL' t - slope| = M * K * barrierDeriv M b t := by
          have hdiff : uL' t - slope = -(K * barrierDeriv M b t) := by dsimp [uL']; ring
          rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hK_pos.le (barrierDeriv_nonneg hM ht.2))]
          ring
        have hbar : K * (-Real.exp (M * (b - t)) + M * barrierDeriv M b t) = -K := by
          rw [barrier_eq_neg_one (b := b) (t := t) hM]; ring
        have h5 := (abs_le.mp h2).2
        have hbar' : K * Real.exp (M * (b - t)) = K + M * K * barrierDeriv M b t := by linarith
        dsimp [uL'']; linarith)
      (fun t ht ↦ by
        have h1 : f t (ell t) (uU' t) ≤ f t (uU t) (uU' t) :=
          (strictMono_of_hasDerivAt_pos (fun y ↦ hfx_deriv t ht y (uU' t))
            (fun y ↦ hfx_pos t ht y (uU' t))).monotone (by
              dsimp [uU]
              have hz := mul_nonneg hK_pos.le (barrierFun_nonneg hM ht)
              linarith)
        have h2 := abs_sub_le_of_hasDerivAt_le (fun q ↦ hfp_deriv t ht (ell t) q)
          (uU' t) slope (fun q _ ↦ hfp_bound t ht (ell t) q)
        have h3 : -K ≤ f t (ell t) slope := by
          have hnorm : |f t (ell t) slope| ≤ K' := by simpa [Real.norm_eq_abs] using hK' t ht
          have hle : |f t (ell t) slope| ≤ K := hnorm.trans (le_max_left K' 1)
          linarith [neg_abs_le (f t (ell t) slope)]
        have h4 : M * |uU' t - slope| = M * K * barrierDeriv M b t := by
          have hdiff : uU' t - slope = K * barrierDeriv M b t := by dsimp [uU']; ring
          rw [hdiff, abs_of_nonneg (mul_nonneg hK_pos.le (barrierDeriv_nonneg hM ht.2))]
          ring
        have hbar : K * (-Real.exp (M * (b - t)) + M * barrierDeriv M b t) = -K := by
          rw [barrier_eq_neg_one (b := b) (t := t) hM]; ring
        have h5 := (abs_le.mp h2).1
        have hbar' : -K * Real.exp (M * (b - t)) = -K - M * K * barrierDeriv M b t := by linarith
        dsimp [uU'']; linarith)
      (by simp [uL, ell, hz_a]) (by simp [uU, ell, hz_a])
      false
      (by
        simp only [Bool.false_eq_true, ↓reduceIte, uL, uU, hell_b]
        have hzb := mul_nonneg hK_pos.le (barrierFun_nonneg hM ⟨hab.le, le_rfl⟩)
        exact ⟨by linarith, by linarith⟩)
    exact ⟨x, x', hx_c, hx'_c, hxa, by simpa using hxb, hxd, hx'd⟩
  · intro x₁ x₂ ⟨x₁', hx₁_c, _, hx₁a, hx₁b, hx₁d, hx₁'d⟩ ⟨x₂', hx₂_c, _, hx₂a, hx₂b, hx₂d, hx₂'d⟩
    have hle : ∀ u₁ u₁' u₂ u₂' : ℝ → ℝ,
        ContinuousOn u₁ (Icc a b) → ContinuousOn u₂ (Icc a b) →
        u₁ a = α → u₁ b = β → u₂ a = α → u₂ b = β →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₁ (u₁' t) (Icc a b) t) →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₁' (f t (u₁ t) (u₁' t)) (Icc a b) t) →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₂ (u₂' t) (Icc a b) t) →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₂' (f t (u₂ t) (u₂' t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, u₁ t ≤ u₂ t := by
      intro u₁ u₁' u₂ u₂' hc1 hc2 ha1 hb1 ha2 hb2 hd1 hd1' hd2 hd2' t ht
      have hsub := bvp_sub_nonpos_of_maximum_principle hab
        (d := fun s ↦ u₁ s - u₂ s) (d' := fun s ↦ u₁' s - u₂' s)
        (d'' := fun s ↦ f s (u₁ s) (u₁' s) - f s (u₂ s) (u₂' s))
        (hc1.sub hc2)
        (fun s hs ↦ (hd1 s hs).sub (hd2 s hs))
        (fun s hs ↦ (hd1' s hs).sub (hd2' s hs))
        (by linarith) (Or.inl (by linarith))
        (fun s hs hpos hd0 ↦ by
          have hgt : u₂ s < u₁ s := by linarith
          have heq : u₁' s = u₂' s := by linarith
          rw [heq]
          exact sub_pos.mpr ((strictMono_of_hasDerivAt_pos (fun y ↦ hfx_deriv s hs y (u₂' s))
            (fun y ↦ hfx_pos s hs y (u₂' s))) hgt))
      linarith [hsub t ht]
    intro t ht
    exact le_antisymm (hle x₁ x₁' x₂ x₂' hx₁_c hx₂_c hx₁a hx₁b hx₂a hx₂b hx₁d hx₁'d hx₂d hx₂'d t ht)
      (hle x₂ x₂' x₁ x₁' hx₂_c hx₁_c hx₂a hx₂b hx₁a hx₁b hx₂d hx₂'d hx₁d hx₁'d t ht)

/-- Existence and uniqueness for nonlinear second-order Dirichlet boundary value problems on
`[0, 1]`: specialization of `Papers.arxiv_2405_08736.existsUnique_secondOrderDirichletBVP` to
`[a, b] = [0, 1]`. -/
theorem existsUnique_secondOrderDirichletBVP_unit {α β M : ℝ} (hM : 0 < M)
    {f fx fp : ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hfx_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x p, HasDerivAt (fun y ↦ f t y p) (fx t x p) x)
    (hfx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fx p.1 p.2.1 p.2.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hfx_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x p, 0 < fx t x p)
    (hfp_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x p, HasDerivAt (fun q ↦ f t x q) (fp t x p) p)
    (hfp_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x p, |fp t x p| ≤ M) :
    (∃ x : ℝ → ℝ, IsSecondOrderDirichletBVPSol f 0 1 α β x) ∧
      ∀ x₁ x₂ : ℝ → ℝ,
        IsSecondOrderDirichletBVPSol f 0 1 α β x₁ →
        IsSecondOrderDirichletBVPSol f 0 1 α β x₂ →
        EqOn x₁ x₂ (Icc 0 1) :=
  existsUnique_secondOrderDirichletBVP zero_lt_one hM hf_cont hfx_deriv hfx_cont hfx_pos
    hfp_deriv hfp_bound

/-- Existence and uniqueness for nonlinear second-order mixed Dirichlet–Neumann boundary value
problems on `[a, b]`: if `f, f_x, f_{x'}` are continuous on `[a, b] × ℝ × ℝ` (`a < b`), `f_x > 0`
everywhere, and `|f_{x'}| ≤ M` (`M > 0`), then `x''(t) = f(t, x(t), x'(t))`, `x(a) = α`, `x'(b) = β`
has a unique classical `C²` solution on `[a, b]`. -/
theorem existsUnique_secondOrderMixedBVP {a b α β M : ℝ} (hab : a < b) (hM : 0 < M)
    {f fx fp : ℝ → ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfx_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun y ↦ f t y p) (fx t x p) x)
    (hfx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fx p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hfx_pos : ∀ t ∈ Icc a b, ∀ x p, 0 < fx t x p)
    (hfp_deriv : ∀ t ∈ Icc a b, ∀ x p, HasDerivAt (fun q ↦ f t x q) (fp t x p) p)
    (hfp_bound : ∀ t ∈ Icc a b, ∀ x p, |fp t x p| ≤ M) :
    (∃ x : ℝ → ℝ, IsSecondOrderMixedBVPSol f a b α β x) ∧
      ∀ x₁ x₂ : ℝ → ℝ,
        IsSecondOrderMixedBVPSol f a b α β x₁ →
        IsSecondOrderMixedBVPSol f a b α β x₂ →
        EqOn x₁ x₂ (Icc a b) := by
  constructor
  · let ell : ℝ → ℝ := fun t ↦ α + β * (t - a)
    have hell_cont : ContinuousOn ell (Icc a b) :=
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hf_ell_cont : ContinuousOn (fun t ↦ f t (ell t) β) (Icc a b) :=
      hf_cont.comp (continuousOn_id.prodMk (hell_cont.prodMk continuousOn_const))
        fun t ht ↦ ⟨ht, trivial⟩
    obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_ell_cont
    set K : ℝ := max K' 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let uL : ℝ → ℝ := fun t ↦ ell t - K * barrierFun M a b t
    let uL' : ℝ → ℝ := fun t ↦ β - K * barrierDeriv M b t
    let uL'' : ℝ → ℝ := fun t ↦ K * Real.exp (M * (b - t))
    let uU : ℝ → ℝ := fun t ↦ ell t + K * barrierFun M a b t
    let uU' : ℝ → ℝ := fun t ↦ β + K * barrierDeriv M b t
    let uU'' : ℝ → ℝ := fun t ↦ -K * Real.exp (M * (b - t))
    have hell_d : ∀ t, HasDerivAt ell β t := fun t ↦
      ((((hasDerivAt_id t).sub_const a).const_mul β).const_add α).congr_deriv (mul_one β)
    have hz_a : barrierFun M a b a = 0 := by simp [barrierFun]
    have hz'_b : barrierDeriv M b b = 0 := by simp [barrierDeriv]
    obtain ⟨x, x', hx_c, hx'_c, hxa, hxb, hxd, hx'd⟩ := exists_bvp_sol_of_barriers (α := α)
      (β := β) hab hM hf_cont hfx_deriv hfx_cont hfp_deriv hfp_bound
      (uL := uL) (uL' := uL') (uL'' := uL'') (uU := uU) (uU' := uU') (uU'' := uU'')
      (Continuous.continuousOn (by unfold uL ell barrierFun; fun_prop))
      (Continuous.continuousOn (by unfold uL' barrierDeriv; fun_prop))
      (Continuous.continuousOn (by unfold uU ell barrierFun; fun_prop))
      (Continuous.continuousOn (by unfold uU' barrierDeriv; fun_prop))
      (fun t _ ↦ ((hell_d t).sub ((hasDerivAt_barrierFun hM t).const_mul K)).hasDerivWithinAt)
      (fun t _ ↦
        (((hasDerivAt_barrierDeriv hM t).const_mul K).const_sub β).congr_deriv
          (by dsimp [uL'']; ring) |>.hasDerivWithinAt)
      (fun t _ ↦ ((hell_d t).add ((hasDerivAt_barrierFun hM t).const_mul K)).hasDerivWithinAt)
      (fun t _ ↦
        (((hasDerivAt_barrierDeriv hM t).const_mul K).const_add β).congr_deriv
          (by dsimp [uU'']; ring) |>.hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp [uL, uU]
        have hz := mul_nonneg hK_pos.le (barrierFun_nonneg hM ht)
        linarith)
      (fun t ht ↦ by
        have h1 : f t (uL t) (uL' t) ≤ f t (ell t) (uL' t) :=
          (strictMono_of_hasDerivAt_pos (fun y ↦ hfx_deriv t ht y (uL' t))
            (fun y ↦ hfx_pos t ht y (uL' t))).monotone (by
              dsimp [uL]
              have hz := mul_nonneg hK_pos.le (barrierFun_nonneg hM ht)
              linarith)
        have h2 := abs_sub_le_of_hasDerivAt_le (fun q ↦ hfp_deriv t ht (ell t) q)
          (uL' t) β (fun q _ ↦ hfp_bound t ht (ell t) q)
        have h3 : f t (ell t) β ≤ K := by
          have hnorm : |f t (ell t) β| ≤ K' := by simpa [Real.norm_eq_abs] using hK' t ht
          exact ((le_abs_self _).trans hnorm).trans (le_max_left K' 1)
        have h4 : M * |uL' t - β| = M * K * barrierDeriv M b t := by
          have hdiff : uL' t - β = -(K * barrierDeriv M b t) := by dsimp [uL']; ring
          rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hK_pos.le (barrierDeriv_nonneg hM ht.2))]
          ring
        have hbar : K * (-Real.exp (M * (b - t)) + M * barrierDeriv M b t) = -K := by
          rw [barrier_eq_neg_one (b := b) (t := t) hM]; ring
        have h5 := (abs_le.mp h2).2
        have hbar' : K * Real.exp (M * (b - t)) = K + M * K * barrierDeriv M b t := by linarith
        dsimp [uL'']; linarith)
      (fun t ht ↦ by
        have h1 : f t (ell t) (uU' t) ≤ f t (uU t) (uU' t) :=
          (strictMono_of_hasDerivAt_pos (fun y ↦ hfx_deriv t ht y (uU' t))
            (fun y ↦ hfx_pos t ht y (uU' t))).monotone (by
              dsimp [uU]
              have hz := mul_nonneg hK_pos.le (barrierFun_nonneg hM ht)
              linarith)
        have h2 := abs_sub_le_of_hasDerivAt_le (fun q ↦ hfp_deriv t ht (ell t) q)
          (uU' t) β (fun q _ ↦ hfp_bound t ht (ell t) q)
        have h3 : -K ≤ f t (ell t) β := by
          have hnorm : |f t (ell t) β| ≤ K' := by simpa [Real.norm_eq_abs] using hK' t ht
          have hle : |f t (ell t) β| ≤ K := hnorm.trans (le_max_left K' 1)
          linarith [neg_abs_le (f t (ell t) β)]
        have h4 : M * |uU' t - β| = M * K * barrierDeriv M b t := by
          have hdiff : uU' t - β = K * barrierDeriv M b t := by dsimp [uU']; ring
          rw [hdiff, abs_of_nonneg (mul_nonneg hK_pos.le (barrierDeriv_nonneg hM ht.2))]
          ring
        have hbar : K * (-Real.exp (M * (b - t)) + M * barrierDeriv M b t) = -K := by
          rw [barrier_eq_neg_one (b := b) (t := t) hM]; ring
        have h5 := (abs_le.mp h2).1
        have hbar' : -K * Real.exp (M * (b - t)) = -K - M * K * barrierDeriv M b t := by linarith
        dsimp [uU'']; linarith)
      (by simp [uL, ell, hz_a]) (by simp [uU, ell, hz_a])
      true
      (by simp [uL', uU', hz'_b])
    exact ⟨x, x', hx_c, hx'_c, hxa, by simpa using hxb, hxd, hx'd⟩
  · intro x₁ x₂ ⟨x₁', hx₁_c, _, hx₁a, hx₁b, hx₁d, hx₁'d⟩ ⟨x₂', hx₂_c, _, hx₂a, hx₂b, hx₂d, hx₂'d⟩
    have hle : ∀ u₁ u₁' u₂ u₂' : ℝ → ℝ,
        ContinuousOn u₁ (Icc a b) → ContinuousOn u₂ (Icc a b) →
        u₁ a = α → u₁' b = β → u₂ a = α → u₂' b = β →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₁ (u₁' t) (Icc a b) t) →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₁' (f t (u₁ t) (u₁' t)) (Icc a b) t) →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₂ (u₂' t) (Icc a b) t) →
        (∀ t ∈ Icc a b, HasDerivWithinAt u₂' (f t (u₂ t) (u₂' t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, u₁ t ≤ u₂ t := by
      intro u₁ u₁' u₂ u₂' hc1 hc2 ha1 hb1 ha2 hb2 hd1 hd1' hd2 hd2' t ht
      have hsub := bvp_sub_nonpos_of_maximum_principle hab
        (d := fun s ↦ u₁ s - u₂ s) (d' := fun s ↦ u₁' s - u₂' s)
        (d'' := fun s ↦ f s (u₁ s) (u₁' s) - f s (u₂ s) (u₂' s))
        (hc1.sub hc2)
        (fun s hs ↦ (hd1 s hs).sub (hd2 s hs))
        (fun s hs ↦ (hd1' s hs).sub (hd2' s hs))
        (by linarith) (Or.inr (by linarith))
        (fun s hs hpos hd0 ↦ by
          have hgt : u₂ s < u₁ s := by linarith
          have heq : u₁' s = u₂' s := by linarith
          rw [heq]
          exact sub_pos.mpr ((strictMono_of_hasDerivAt_pos (fun y ↦ hfx_deriv s hs y (u₂' s))
            (fun y ↦ hfx_pos s hs y (u₂' s))) hgt))
      linarith [hsub t ht]
    intro t ht
    exact le_antisymm (hle x₁ x₁' x₂ x₂' hx₁_c hx₂_c hx₁a hx₁b hx₂a hx₂b hx₁d hx₁'d hx₂d hx₂'d t ht)
      (hle x₂ x₂' x₁ x₁' hx₂_c hx₁_c hx₂a hx₂b hx₁a hx₁b hx₂d hx₂'d hx₁d hx₁'d t ht)

/-! ### 4. Linear Boundary Value Problems and Nonlinear Benchmark -/

/-- Existence and uniqueness for linear second-order mixed boundary value problems:
for continuous `p, q, r` on `[a, b]` (`a < b`) with `q(t) > 0` on `[a, b]`, the linear mixed BVP
`x''(t) = p(t) x'(t) + q(t) x(t) + r(t)`, `x(a) = α`, `x'(b) = β` has a unique classical `C²`
solution on `[a, b]`. -/
theorem existsUnique_linearMixedBVP {a b α β : ℝ} (hab : a < b)
    {p q r : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    let f : ℝ → ℝ → ℝ → ℝ := fun t x v ↦ p t * v + q t * x + r t
    (∃ x : ℝ → ℝ, IsSecondOrderMixedBVPSol f a b α β x) ∧
      (∀ x₁ x₂ : ℝ → ℝ,
        IsSecondOrderMixedBVPSol f a b α β x₁ →
        IsSecondOrderMixedBVPSol f a b α β x₂ →
        EqOn x₁ x₂ (Icc a b)) := by
  intro f
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  set M : ℝ := max M' 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ p z.1) (Icc a b ×ˢ univ) :=
    hp.comp continuousOn_fst fun z hz ↦ hz.1
  have hq_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ q z.1) (Icc a b ×ˢ univ) :=
    hq.comp continuousOn_fst fun z hz ↦ hz.1
  have hr_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ r z.1) (Icc a b ×ˢ univ) :=
    hr.comp continuousOn_fst fun z hz ↦ hz.1
  have hx_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (Icc a b ×ˢ univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hv_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (Icc a b ×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  refine existsUnique_secondOrderMixedBVP hab hM (f := f) (fx := fun t _ _ ↦ q t)
    (fp := fun t _ _ ↦ p t) (((hp_sub.mul hv_sub).add (hq_sub.mul hx_sub)).add hr_sub)
    ?_ hq_sub ?_ ?_ ?_
  · intro t _ x v
    exact ((((hasDerivAt_id x).const_mul (q t)).const_add (p t * v)).add_const (r t)).congr_deriv
      (by ring)
  · intro t ht _ _; exact hq_pos t ht
  · intro t _ x v
    exact ((((hasDerivAt_id v).const_mul (p t)).add_const (q t * x)).add_const (r t)).congr_deriv
      (by ring)
  · intro t ht _ _
    have hnorm : |p t| ≤ M' := by simpa [Real.norm_eq_abs] using hM' t ht
    exact hnorm.trans (le_max_left M' 1)

/-- Existence and uniqueness for linear second-order Dirichlet boundary value problems:
for continuous `p, q, r` on `[a, b]` (`a < b`) with `q(t) > 0` on `[a, b]`, the linear Dirichlet
BVP `x''(t) = p(t) x'(t) + q(t) x(t) + r(t)`, `x(a) = α`, `x(b) = β` has a unique classical `C²`
solution on `[a, b]`. -/
theorem existsUnique_linearDirichletBVP {a b α β : ℝ} (hab : a < b)
    {p q r : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (hq_pos : ∀ t ∈ Icc a b, 0 < q t) :
    let f : ℝ → ℝ → ℝ → ℝ := fun t x v ↦ p t * v + q t * x + r t
    (∃ x : ℝ → ℝ, IsSecondOrderDirichletBVPSol f a b α β x) ∧
      (∀ x₁ x₂ : ℝ → ℝ,
        IsSecondOrderDirichletBVPSol f a b α β x₁ →
        IsSecondOrderDirichletBVPSol f a b α β x₂ →
        EqOn x₁ x₂ (Icc a b)) := by
  intro f
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  set M : ℝ := max M' 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ p z.1) (Icc a b ×ˢ univ) :=
    hp.comp continuousOn_fst fun z hz ↦ hz.1
  have hq_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ q z.1) (Icc a b ×ˢ univ) :=
    hq.comp continuousOn_fst fun z hz ↦ hz.1
  have hr_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ r z.1) (Icc a b ×ˢ univ) :=
    hr.comp continuousOn_fst fun z hz ↦ hz.1
  have hx_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (Icc a b ×ˢ univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hv_sub : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (Icc a b ×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  refine existsUnique_secondOrderDirichletBVP hab hM (f := f) (fx := fun t _ _ ↦ q t)
    (fp := fun t _ _ ↦ p t) (((hp_sub.mul hv_sub).add (hq_sub.mul hx_sub)).add hr_sub)
    ?_ hq_sub ?_ ?_ ?_
  · intro t _ x v
    exact ((((hasDerivAt_id x).const_mul (q t)).const_add (p t * v)).add_const (r t)).congr_deriv
      (by ring)
  · intro t ht _ _; exact hq_pos t ht
  · intro t _ x v
    exact ((((hasDerivAt_id v).const_mul (p t)).add_const (q t * x)).add_const (r t)).congr_deriv
      (by ring)
  · intro t ht _ _
    have hnorm : |p t| ≤ M' := by simpa [Real.norm_eq_abs] using hM' t ht
    exact hnorm.trans (le_max_left M' 1)

/-- Existence and uniqueness for the nonlinear Dirichlet boundary value problem
`x''(t) + sin (x'(t)) + exp (-t * x(t)) = 0` on `[1, 2]` with `x(1) = x(2) = 0`. -/
theorem existsUnique_section2_example :
    let f : ℝ → ℝ → ℝ → ℝ := fun t x v ↦ -Real.sin v - Real.exp (-t * x)
    (∃ x : ℝ → ℝ, IsSecondOrderDirichletBVPSol f 1 2 0 0 x) ∧
      ∀ x₁ x₂ : ℝ → ℝ,
        IsSecondOrderDirichletBVPSol f 1 2 0 0 x₁ →
        IsSecondOrderDirichletBVPSol f 1 2 0 0 x₂ →
        EqOn x₁ x₂ (Icc 1 2) := by
  intro f
  refine existsUnique_secondOrderDirichletBVP (a := 1) (b := 2) (α := 0) (β := 0) (M := 1)
    (by norm_num) zero_lt_one (f := f) (fx := fun t x _ ↦ t * Real.exp (-t * x))
    (fp := fun _ _ v ↦ -Real.cos v) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Continuous.continuousOn ?_
    dsimp [f]; fun_prop
  · intro t _ x v
    have h1 : HasDerivAt (fun y : ℝ ↦ -t * y) (-t) x :=
      ((hasDerivAt_id x).const_mul (-t)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp (-t * x)).comp x h1).const_sub (-Real.sin v)).congr_deriv (by ring)
  · refine Continuous.continuousOn ?_
    fun_prop
  · intro t ht x _
    exact mul_pos (lt_of_lt_of_le zero_lt_one ht.1) (Real.exp_pos _)
  · intro t _ x v
    exact ((Real.hasDerivAt_sin v).neg.sub_const (Real.exp (-t * x))).congr_deriv (by ring)
  · intro _ _ _ v
    rw [abs_neg]
    exact Real.abs_cos_le_one v

end Papers.arxiv_2405_08736
