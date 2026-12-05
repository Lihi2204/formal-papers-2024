module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertMordukhovich
public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2403_09922.ProximalSubproblem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Mordukhovich Pseudoconvexity, Quasiconvexity, and Weak Sublevel Closedness

Formalization of Mordukhovich pseudoconvexity for scalar and multiobjective functions on Hilbert
spaces, fundamental optimality properties (a)–(b), convexity and `C¹`-composition bridges,
quasiconvexity and weak sublevel closedness, and weak Pareto optimality of Pareto-critical points
(Proposition 4) for G. C. Bento, J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, and
P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex Multiobjective Optimization in
Hilbert Spaces*, `arXiv:2403.09922v1` (https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain
Dedication, https://creativecommons.org/publicdomain/zero/1.0/), Section 4.2 (`main.tex`
lines 547–576, 626–627). Companion non-strict subgradient monotonicity, infinite-dimensional
proximal solvability, and non-convex witnesses reside in
`Papers.«arxiv-2403.09922».PseudoconvexGeometry`.

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Scalar Mordukhovich pseudoconvexity & calculus**: `IsMordukhovichPseudoconvex`,
  `isMordukhovichPseudoconvex_def`, `isMordukhovichPseudoconvex_iff`,
  `IsMordukhovichPseudoconvex.le_of_inner_nonneg`,
  `IsMordukhovichPseudoconvex.inner_lt_zero_of_lt`,
  `IsMordukhovichPseudoconvex.inner_sub_pos_of_lt`, `isMordukhovichPseudoconvex_const`,
  `IsMordukhovichPseudoconvex.isMinOn_univ_of_zero_mem`,
  `IsMordukhovichPseudoconvex.isMinOn_univ_of_isLocalMin`,
  `IsMordukhovichPseudoconvex.isMinOn_univ_iff_zero_mem`,
  `isMordukhovichPseudoconvex_sub_const_iff`, `isMordukhovichPseudoconvex_add_const_iff`,
  `hilbertMordukhovichSubdiffReal_const_mul`, `isMordukhovichPseudoconvex_const_mul_iff`,
  `isMordukhovichPseudoconvex_exp_comp_iff`, `isMordukhovichPseudoconvex_iff_of_hasFDerivAt`,
  `add_inner_le_of_mem_hilbertMordukhovichSubdiffReal_of_convexOn`,
  `isMordukhovichPseudoconvex_of_convexOn`.
- **Locally Lipschitz composition, quasiconvexity, and weak sublevel closedness**:
  `IsLocallyLipschitzEverywhere`, `isLocallyLipschitzEverywhere_def`,
  `isLocallyLipschitzEverywhere_iff`, `IsLocallyLipschitzEverywhere.continuous`,
  `IsLocallyLipschitzEverywhere.lowerSemicontinuous`,
  `isLocallyLipschitzEverywhere_of_lipschitzWith`,
  `hilbertMordukhovichSubdiffReal_comp_of_hasDerivAt`,
  `isMordukhovichPseudoconvex_comp_iff_of_hasDerivAt`,
  `IsMordukhovichPseudoconvex.convex_sublevel`,
  `IsMordukhovichPseudoconvex.quasiconvexOn_univ`,
  `IsMordukhovichPseudoconvex.isClosed_toWeakSpace_sublevel`,
  `IsMordukhovichPseudoconvex.le_of_clusterPt_toWeakSpace`,
  `IsMordukhovichPseudoconvex.le_of_tendsto_toWeakSpace`,
  `IsMordukhovichPseudoconvex.le_of_tendsto_subseq_toWeakSpace`.
- **Vectorial Mordukhovich pseudoconvexity & Proposition 4**:
  `IsMordukhovichPseudoconvexVec`, `isMordukhovichPseudoconvexVec_def`,
  `isMordukhovichPseudoconvexVec_iff`, `isMordukhovichPseudoconvexVec_expObj_iff`,
  `IsMordukhovichPseudoconvexVec.inner_lt_zero_of_stronglyDominates`,
  `IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_exists_coord_subdiff_nonneg`,
  `IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_forall_exists_subdiff_nonneg`,
  `isMordukhovichPseudoconvexVec_of_convexOn`, `IsMordukhovichPseudoconvexVec.convex_improveSet`.

## Source correspondence

- `main.tex` lines 551–559 (Mordukhovich pseudoconvexity and properties (a)–(b)):
  `IsMordukhovichPseudoconvex`, `IsMordukhovichPseudoconvex.isMinOn_univ_of_isLocalMin`,
  `IsMordukhovichPseudoconvex.isMinOn_univ_of_zero_mem`,
  `isMordukhovichPseudoconvex_exp_comp_iff`, `isMordukhovichPseudoconvex_of_convexOn`.
- `main.tex` lines 561–576 (vector pseudoconvexity and Proposition 4):
  `IsMordukhovichPseudoconvexVec`, `isMordukhovichPseudoconvexVec_expObj_iff`,
  `IsMordukhovichPseudoconvexVec.inner_lt_zero_of_stronglyDominates`,
  `IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_exists_coord_subdiff_nonneg`,
  `IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_forall_exists_subdiff_nonneg`.
- `main.tex` lines 626–627 (Section 4.2 Step 2 sublevel weak closedness):
  `IsMordukhovichPseudoconvex.convex_sublevel`,
  `IsMordukhovichPseudoconvex.isClosed_toWeakSpace_sublevel`,
  `IsMordukhovichPseudoconvex.le_of_clusterPt_toWeakSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Bornology Filter Function Metric Set Topology Multiobjective VariationalAnalysis
open scoped InnerProductSpace NNReal Pointwise

private lemma tendsto_toWeakSpace_smul_seq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} {a₀ : ℝ} {v : ℕ → E} {w : E} (ha : Tendsto a atTop (𝓝 a₀))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E w))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (a n • v n)) atTop (𝓝 (toWeakSpace ℝ E (a₀ • w))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ by
    simpa only [map_smul, smul_eq_mul] using
      ha.mul (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak L)

/-! ### 1. Scalar Mordukhovich Pseudoconvexity, Optimality, and Scaling/Composition Invariance -/

section ScalarPseudoconvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-valued function `f : H → ℝ` on a real inner product space is Mordukhovich pseudoconvex if
for all `x y : H`, the existence of `ω ∈ hilbertMordukhovichSubdiffReal f x` with
`0 ≤ ⟪ω, y - x⟫_ℝ` implies `f x ≤ f y`. -/
def IsMordukhovichPseudoconvex (f : H → ℝ) : Prop :=
  ∀ x y : H, (∃ ω ∈ hilbertMordukhovichSubdiffReal f x, 0 ≤ ⟪ω, y - x⟫_ℝ) → f x ≤ f y
theorem isMordukhovichPseudoconvex_def (f : H → ℝ) :
    IsMordukhovichPseudoconvex f =
      (∀ x y : H, (∃ ω ∈ hilbertMordukhovichSubdiffReal f x, 0 ≤ ⟪ω, y - x⟫_ℝ) → f x ≤ f y) :=
  rfl
@[simp, grind =] theorem isMordukhovichPseudoconvex_iff {f : H → ℝ} :
    IsMordukhovichPseudoconvex f ↔
      ∀ x y : H, (∃ ω ∈ hilbertMordukhovichSubdiffReal f x, 0 ≤ ⟪ω, y - x⟫_ℝ) → f x ≤ f y :=
  Iff.rfl

/-- Direct elimination rule for `IsMordukhovichPseudoconvex` from `0 ≤ ⟪ω, y - x⟫_ℝ`. -/
theorem IsMordukhovichPseudoconvex.le_of_inner_nonneg {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) {x y ω : H}
    (hω : ω ∈ hilbertMordukhovichSubdiffReal f x) (hinner : 0 ≤ ⟪ω, y - x⟫_ℝ) : f x ≤ f y :=
  hf x y ⟨ω, hω, hinner⟩

/-- Contrapositive strict subgradient inequality: if `f` is Mordukhovich pseudoconvex, `f y < f x`,
and `ω ∈ hilbertMordukhovichSubdiffReal f x`, then `⟪ω, y - x⟫_ℝ < 0`. -/
theorem IsMordukhovichPseudoconvex.inner_lt_zero_of_lt {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) {x y ω : H} (hlt : f y < f x)
    (hω : ω ∈ hilbertMordukhovichSubdiffReal f x) : ⟪ω, y - x⟫_ℝ < 0 := by
  by_contra! hge; exact hlt.not_ge (hf.le_of_inner_nonneg hω hge)

/-- Contrapositive strict subgradient positivity: if `f` is Mordukhovich pseudoconvex, `f y < f x`,
and `ω ∈ hilbertMordukhovichSubdiffReal f x`, then `0 < ⟪ω, x - y⟫_ℝ`. -/
theorem IsMordukhovichPseudoconvex.inner_sub_pos_of_lt {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) {x y ω : H} (hlt : f y < f x)
    (hω : ω ∈ hilbertMordukhovichSubdiffReal f x) : 0 < ⟪ω, x - y⟫_ℝ := by
  have h := hf.inner_lt_zero_of_lt hlt hω
  rwa [← neg_sub x y, inner_neg_right, neg_lt_zero] at h

/-- Every constant function on `H` is Mordukhovich pseudoconvex. -/
theorem isMordukhovichPseudoconvex_const (c : ℝ) :
    IsMordukhovichPseudoconvex (fun _ : H ↦ c) := fun _ _ _ ↦ le_rfl

/-- **Fundamental Property (b)**: if `f` is Mordukhovich pseudoconvex and
`0 ∈ hilbertMordukhovichSubdiffReal f x`, then `x` is a global minimizer of `f` on `Set.univ`. -/
theorem IsMordukhovichPseudoconvex.isMinOn_univ_of_zero_mem {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) {x : H}
    (h0 : (0 : H) ∈ hilbertMordukhovichSubdiffReal f x) : IsMinOn f Set.univ x :=
  fun y _ ↦ hf.le_of_inner_nonneg h0 (by simp only [inner_zero_left, le_refl])

/-- **Fundamental Property (a)**: every local minimizer of a Mordukhovich-pseudoconvex function `f`
is a global minimizer on `Set.univ`. -/
theorem IsMordukhovichPseudoconvex.isMinOn_univ_of_isLocalMin {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) {x : H} (hmin : IsLocalMin f x) : IsMinOn f Set.univ x :=
  hf.isMinOn_univ_of_zero_mem (zero_mem_hilbertMordukhovichSubdiffReal_of_isLocalMin hmin)

/-- Global Fermat characterization for Mordukhovich-pseudoconvex functions: `x` minimizes `f`
globally on `Set.univ` if and only if `0 ∈ hilbertMordukhovichSubdiffReal f x`. -/
theorem IsMordukhovichPseudoconvex.isMinOn_univ_iff_zero_mem {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) {x : H} :
    IsMinOn f Set.univ x ↔ (0 : H) ∈ hilbertMordukhovichSubdiffReal f x :=
  ⟨fun hmin ↦ zero_mem_hilbertMordukhovichSubdiffReal_of_isLocalMin (hmin.isLocalMin univ_mem),
    hf.isMinOn_univ_of_zero_mem⟩

/-- Constant subtraction preserves `IsMordukhovichPseudoconvex`. -/
theorem isMordukhovichPseudoconvex_sub_const_iff {f : H → ℝ} {c : ℝ} :
    IsMordukhovichPseudoconvex (fun x ↦ f x - c) ↔ IsMordukhovichPseudoconvex f := by
  simp only [isMordukhovichPseudoconvex_iff, hilbertMordukhovichSubdiffReal_sub_const,
    sub_le_sub_iff_right]

/-- Constant addition preserves `IsMordukhovichPseudoconvex`. -/
theorem isMordukhovichPseudoconvex_add_const_iff {f : H → ℝ} {c : ℝ} :
    IsMordukhovichPseudoconvex (fun x ↦ f x + c) ↔ IsMordukhovichPseudoconvex f := by
  simpa only [sub_neg_eq_add] using isMordukhovichPseudoconvex_sub_const_iff (f := f) (c := -c)

private lemma hilbertFrechetSubdiffReal_const_mul {f : H → ℝ} {c : ℝ} (hc : 0 < c) (x : H) :
    hilbertFrechetSubdiffReal (fun z ↦ c * f z) x = c • hilbertFrechetSubdiffReal f x := by
  ext w; constructor
  · intro hw
    refine ⟨c⁻¹ • w, mem_hilbertFrechetSubdiffReal_iff_eventually.2 fun ε hε ↦ ?_,
      smul_inv_smul₀ hc.ne' w⟩
    filter_upwards [(mem_hilbertFrechetSubdiffReal_iff_eventually.1 hw) (c * ε) (by positivity)]
      with y hy
    have hdiv := (div_le_div_iff_of_pos_right hc).2 hy
    have heq : (c * f x + ⟪w, y - x⟫_ℝ - c * ε * ‖y - x‖) / c =
        f x + ⟪c⁻¹ • w, y - x⟫_ℝ - ε * ‖y - x‖ := by
      rw [real_inner_smul_left]; field_simp [hc.ne']
    rwa [heq, mul_div_cancel_left₀ _ hc.ne'] at hdiv
  · rintro ⟨v, hv, rfl⟩
    refine mem_hilbertFrechetSubdiffReal_iff_eventually.2 fun ε hε ↦ ?_
    filter_upwards [(mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv) (ε / c) (div_pos hε hc)]
      with y hy
    have hmul := mul_le_mul_of_nonneg_left hy hc.le
    have heq : c * (f x + ⟪v, y - x⟫_ℝ - ε / c * ‖y - x‖) =
        c * f x + ⟪c • v, y - x⟫_ℝ - ε * ‖y - x‖ := by
      rw [real_inner_smul_left]; field_simp [hc.ne']
    rwa [heq] at hmul

/-- Positive scalar multiplication rule for `hilbertMordukhovichSubdiffReal`. -/
theorem hilbertMordukhovichSubdiffReal_const_mul {f : H → ℝ} {c : ℝ} (hc : 0 < c) (x : H) :
    hilbertMordukhovichSubdiffReal (fun z ↦ c * f z) x =
      c • hilbertMordukhovichSubdiffReal f x := by
  ext w; constructor
  · intro hw
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨u, v, hv, hu, hcfu, hweak⟩
    have hv' : ∀ n, c⁻¹ • v n ∈ hilbertFrechetSubdiffReal f (u n) := fun n ↦ by
      rcases (hilbertFrechetSubdiffReal_const_mul hc (u n) ▸ hv n) with ⟨v₀, hv₀, hv_eq⟩
      dsimp only at hv_eq; rwa [← hv_eq, inv_smul_smul₀ hc.ne']
    have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) := by
      simpa only [inv_mul_cancel_left₀ hc.ne'] using hcfu.const_mul c⁻¹
    exact ⟨c⁻¹ • w, mem_hilbertMordukhovichSubdiffReal_iff.2
      ⟨u, fun n ↦ c⁻¹ • v n, hv', hu, hfu, tendsto_toWeakSpace_smul_seq tendsto_const_nhds hweak⟩,
      smul_inv_smul₀ hc.ne' w⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw₀ with ⟨u, v₀, hv₀, hu, hfu, hweak⟩
    refine mem_hilbertMordukhovichSubdiffReal_iff.2 ⟨u, fun n ↦ c • v₀ n, fun n ↦ ?_, hu,
      hfu.const_mul c, tendsto_toWeakSpace_smul_seq tendsto_const_nhds hweak⟩
    rw [hilbertFrechetSubdiffReal_const_mul hc]; exact smul_mem_smul_set (hv₀ n)

/-- **Positive-scaling invariance**: for `0 < c`, `fun x ↦ c * f x` is Mordukhovich pseudoconvex if
and only if `f` is Mordukhovich pseudoconvex. -/
theorem isMordukhovichPseudoconvex_const_mul_iff {f : H → ℝ} {c : ℝ} (hc : 0 < c) :
    IsMordukhovichPseudoconvex (fun x ↦ c * f x) ↔ IsMordukhovichPseudoconvex f := by
  refine ⟨fun hcf x y ⟨ω, hω, hinner⟩ ↦ ?_, fun hf x y ⟨ω, hω, hinner⟩ ↦ ?_⟩
  · refine le_of_mul_le_mul_left (hcf x y ⟨c • ω, ?_, ?_⟩) hc
    · rw [hilbertMordukhovichSubdiffReal_const_mul hc]; exact smul_mem_smul_set hω
    · rw [real_inner_smul_left]; exact mul_nonneg hc.le hinner
  · rw [hilbertMordukhovichSubdiffReal_const_mul hc] at hω
    rcases hω with ⟨ω₀, hω₀, rfl⟩
    rw [real_inner_smul_left] at hinner
    exact mul_le_mul_of_nonneg_left
      (hf x y ⟨ω₀, hω₀, nonneg_of_mul_nonneg_right hinner hc⟩) hc.le

/-- **Exponential composition invariance**: `fun x ↦ Real.exp (f x)` is Mordukhovich pseudoconvex if
and only if `f` is Mordukhovich pseudoconvex. -/
theorem isMordukhovichPseudoconvex_exp_comp_iff {f : H → ℝ} :
    IsMordukhovichPseudoconvex (fun x ↦ Real.exp (f x)) ↔ IsMordukhovichPseudoconvex f := by
  refine ⟨fun hexp x y ⟨ω, hω, hinner⟩ ↦ ?_, fun hf x y ⟨ω, hω, hinner⟩ ↦ ?_⟩
  · rw [← Real.exp_le_exp]
    refine hexp x y ⟨Real.exp (f x) • ω, ?_, ?_⟩
    · rw [hilbertMordukhovichSubdiffReal_exp_comp]; exact smul_mem_smul_set hω
    · rw [real_inner_smul_left]; exact mul_nonneg (Real.exp_pos (f x)).le hinner
  · rw [hilbertMordukhovichSubdiffReal_exp_comp] at hω
    rcases hω with ⟨ω₀, hω₀, rfl⟩
    rw [real_inner_smul_left] at hinner
    exact Real.exp_le_exp.2
      (hf x y ⟨ω₀, hω₀, nonneg_of_mul_nonneg_right hinner (Real.exp_pos (f x))⟩)

/-- Classical gradient characterization of `IsMordukhovichPseudoconvex` for `C¹` functions with
continuous Fréchet gradient `gradf`. -/
theorem isMordukhovichPseudoconvex_iff_of_hasFDerivAt {f : H → ℝ} {gradf : H → H}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradf x)) x) (hcont : Continuous gradf) :
    IsMordukhovichPseudoconvex f ↔ ∀ x y : H, 0 ≤ ⟪gradf x, y - x⟫_ℝ → f x ≤ f y := by
  have hsub : ∀ x, hilbertMordukhovichSubdiffReal f x = {gradf x} := fun x ↦
    hilbertMordukhovichSubdiffReal_eq_singleton_of_hasFDerivAt_nhds
      (Eventually.of_forall hf) hcont.continuousAt rfl
  simp only [isMordukhovichPseudoconvex_iff, hsub, mem_singleton_iff, exists_eq_left]

end ScalarPseudoconvexity

/-! ### 2. Convexity Bridge on Complete Real Hilbert Spaces -/

section ConvexityBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Global convex subgradient inequality for `hilbertMordukhovichSubdiffReal`: if `f : H → ℝ` is
convex on `Set.univ` and continuous, then every `ω ∈ hilbertMordukhovichSubdiffReal f x` satisfies
`f x + ⟪ω, y - x⟫_ℝ ≤ f y` for all `y : H`. -/
theorem add_inner_le_of_mem_hilbertMordukhovichSubdiffReal_of_convexOn {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) {x ω : H}
    (hω : ω ∈ hilbertMordukhovichSubdiffReal f x) (y : H) : f x + ⟪ω, y - x⟫_ℝ ≤ f y := by
  have hdual : InnerProductSpace.toDual ℝ H ω ∈
      TauCeti.subdifferential (evalPairing H) (fun z ↦ (f z : EReal)) x := by
    rw [← mordukhovichSubdiffReal_eq_subdifferential_of_convexOn hconv hcont.continuousAt]
    exact (mem_hilbertMordukhovichSubdiffReal_iff_toDual_of_continuousAt
      (Eventually.of_forall fun _ ↦ hcont.continuousAt)).1 hω
  have hineq := ((TauCeti.mem_subdifferential_iff (evalPairing H)).1 hdual).2.2 y
  rw [evalPairing_apply, InnerProductSpace.toDual_apply_apply, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hineq
  exact hineq

/-- **Convexity bridge**: every continuous convex function `f : H → ℝ` on a complete real Hilbert
space is Mordukhovich pseudoconvex. -/
theorem isMordukhovichPseudoconvex_of_convexOn {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) : IsMordukhovichPseudoconvex f :=
  fun x y ⟨ω, hω, hinner⟩ ↦ by
    linarith [add_inner_le_of_mem_hilbertMordukhovichSubdiffReal_of_convexOn hconv hcont hω y]

end ConvexityBridge

/-! ### 3. Locally Lipschitz Functions, Quasiconvexity, and Weak Sublevel Closedness -/

section LocallyLipschitzDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- `f : X → ℝ` is locally Lipschitz everywhere if every point `x : X` admits a neighborhood
`s ∈ 𝓝 x` and a constant `K : ℝ≥0` such that `LipschitzOnWith K f s`. -/
def IsLocallyLipschitzEverywhere (f : X → ℝ) : Prop :=
  ∀ x : X, ∃ (K : ℝ≥0) (s : Set X), s ∈ 𝓝 x ∧ LipschitzOnWith K f s
theorem isLocallyLipschitzEverywhere_def (f : X → ℝ) :
    IsLocallyLipschitzEverywhere f =
      (∀ x : X, ∃ (K : ℝ≥0) (s : Set X), s ∈ 𝓝 x ∧ LipschitzOnWith K f s) := rfl
@[simp, grind =] theorem isLocallyLipschitzEverywhere_iff {f : X → ℝ} :
    IsLocallyLipschitzEverywhere f ↔
      ∀ x : X, ∃ (K : ℝ≥0) (s : Set X), s ∈ 𝓝 x ∧ LipschitzOnWith K f s := Iff.rfl

/-- Every function satisfying `IsLocallyLipschitzEverywhere` is continuous. -/
theorem IsLocallyLipschitzEverywhere.continuous {f : X → ℝ}
    (hf : IsLocallyLipschitzEverywhere f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦
    let ⟨_, _, hs, hLip⟩ := hf x
    hLip.continuousOn.continuousAt hs

/-- Every function satisfying `IsLocallyLipschitzEverywhere` is lower semicontinuous. -/
theorem IsLocallyLipschitzEverywhere.lowerSemicontinuous {f : X → ℝ}
    (hf : IsLocallyLipschitzEverywhere f) : LowerSemicontinuous f :=
  hf.continuous.lowerSemicontinuous

/-- Every globally `K`-Lipschitz function satisfies `IsLocallyLipschitzEverywhere`. -/
theorem isLocallyLipschitzEverywhere_of_lipschitzWith {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) : IsLocallyLipschitzEverywhere f :=
  fun _ ↦ ⟨K, Set.univ, univ_mem, hf.lipschitzOnWith⟩

end LocallyLipschitzDefs

section StrictlyIncreasingC1Comp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hilbertFrechetSubdiffReal_comp_of_hasDerivAt {f : H → ℝ} {φ φ' : ℝ → ℝ}
    (hf_lip : IsLocallyLipschitzEverywhere f) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ'_pos : ∀ t, 0 < φ' t) (x : H) :
    hilbertFrechetSubdiffReal (fun z ↦ φ (f z)) x =
      φ' (f x) • hilbertFrechetSubdiffReal f x := by
  obtain ⟨K, s, hs, hLip⟩ := hf_lip x
  set c : ℝ := φ' (f x)
  have hc : 0 < c := hφ'_pos (f x)
  have hlip_bound : ∀ {y : H}, y ∈ s → |f y - f x| ≤ (K : ℝ) * ‖y - x‖ := fun {y} hy ↦ by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
      hLip.dist_le_mul y hy x (mem_of_mem_nhds hs)
  have hrem : ∀ δ > (0 : ℝ), ∀ᶠ y in 𝓝 x, |φ (f y) - φ (f x) - c * (f y - f x)| ≤ δ * ‖y - x‖ := by
    intro δ hδ
    let η : ℝ := δ / ((K : ℝ) + 1)
    have hη : 0 < η := div_pos hδ (by positivity)
    have hev_φ := hf_lip.continuous.continuousAt.eventually ((hφ (f x)).isLittleO.bound hη)
    filter_upwards [hs, hev_φ] with y hys hyφ
    simp only [Real.norm_eq_abs, smul_eq_mul] at hyφ
    have hyφ' : |φ (f y) - φ (f x) - c * (f y - f x)| ≤ η * |f y - f x| := by
      convert hyφ using 2; dsimp [c]; ring
    calc |φ (f y) - φ (f x) - c * (f y - f x)|
        ≤ η * |f y - f x| := hyφ'
      _ ≤ η * (((K : ℝ) + 1) * ‖y - x‖) := mul_le_mul_of_nonneg_left
          ((hlip_bound hys).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hη.le
      _ = δ * ‖y - x‖ := by dsimp [η]; field_simp
  ext w; constructor
  · intro hw
    refine ⟨c⁻¹ • w, mem_hilbertFrechetSubdiffReal_iff_eventually.2 fun ε hε ↦ ?_,
      smul_inv_smul₀ hc.ne' w⟩
    filter_upwards [(mem_hilbertFrechetSubdiffReal_iff_eventually.1 hw) (c * ε / 2) (by positivity),
      hrem (c * ε / 2) (by positivity)] with y hyw hyr
    have h1 : c * (f y - f x) ≥ ⟪w, y - x⟫_ℝ - c * ε * ‖y - x‖ := by linarith [(abs_le.1 hyr).2]
    have hdiv := (div_le_div_iff_of_pos_right hc).2 h1
    have heq : (⟪w, y - x⟫_ℝ - c * ε * ‖y - x‖) / c = ⟪c⁻¹ • w, y - x⟫_ℝ - ε * ‖y - x‖ := by
      rw [real_inner_smul_left]; field_simp [hc.ne']
    rw [heq, mul_div_cancel_left₀ _ hc.ne'] at hdiv; linarith
  · rintro ⟨v, hv, rfl⟩
    refine mem_hilbertFrechetSubdiffReal_iff_eventually.2 fun ε hε ↦ ?_
    filter_upwards [(mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv) ((ε / 2) / c)
      (div_pos (half_pos hε) hc), hrem (ε / 2) (half_pos hε)] with y hyv hyr
    have hmul := mul_le_mul_of_nonneg_left
      (show ⟪v, y - x⟫_ℝ - (ε / 2) / c * ‖y - x‖ ≤ f y - f x by linarith) hc.le
    have heq : c * (⟪v, y - x⟫_ℝ - (ε / 2) / c * ‖y - x‖) =
        ⟪c • v, y - x⟫_ℝ - (ε / 2) * ‖y - x‖ := by
      rw [real_inner_smul_left]; field_simp [hc.ne']
    rw [heq] at hmul; linarith [(abs_le.1 hyr).1]

/-- Strictly increasing `C¹` outer composition rule for `hilbertMordukhovichSubdiffReal` on locally
Lipschitz functions. -/
theorem hilbertMordukhovichSubdiffReal_comp_of_hasDerivAt {f : H → ℝ} {φ φ' : ℝ → ℝ}
    (hf_lip : IsLocallyLipschitzEverywhere f) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ'_cont : Continuous φ') (hφ'_pos : ∀ t, 0 < φ' t) (x : H) :
    hilbertMordukhovichSubdiffReal (fun z ↦ φ (f z)) x =
      φ' (f x) • hilbertMordukhovichSubdiffReal f x := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt
  set c : ℝ := φ' (f x)
  have hc : 0 < c := hφ'_pos (f x)
  ext w; constructor
  · intro hw
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with ⟨u, v, hv, hu, _, hweak⟩
    have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
      hf_lip.continuous.continuousAt.tendsto.comp hu
    have hv' : ∀ n, (φ' (f (u n)))⁻¹ • v n ∈ hilbertFrechetSubdiffReal f (u n) := fun n ↦ by
      have hmem := hv n
      rw [hilbertFrechetSubdiffReal_comp_of_hasDerivAt hf_lip hφ hφ'_pos] at hmem
      rcases hmem with ⟨v₀, hv₀, hv_eq⟩
      dsimp only at hv_eq; rwa [← hv_eq, inv_smul_smul₀ (hφ'_pos _).ne']
    exact ⟨c⁻¹ • w, mem_hilbertMordukhovichSubdiffReal_iff.2 ⟨u, _, hv', hu, hfu,
      tendsto_toWeakSpace_smul_seq ((hφ'_cont.tendsto (f x)).comp hfu |>.inv₀ hc.ne') hweak⟩,
      smul_inv_smul₀ hc.ne' w⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw₀ with ⟨u, v₀, hv₀, hu, hfu, hweak⟩
    refine mem_hilbertMordukhovichSubdiffReal_iff.2
      ⟨u, fun n ↦ φ' (f (u n)) • v₀ n, fun n ↦ ?_, hu, (hφ_cont.tendsto (f x)).comp hfu,
        tendsto_toWeakSpace_smul_seq ((hφ'_cont.tendsto (f x)).comp hfu) hweak⟩
    rw [hilbertFrechetSubdiffReal_comp_of_hasDerivAt hf_lip hφ hφ'_pos]
    exact smul_mem_smul_set (hv₀ n)

/-- **Strictly increasing `C¹` composition invariance**: for any locally Lipschitz `f : H → ℝ` and
`φ : ℝ → ℝ` with continuous strictly positive derivative `φ'`, `fun x ↦ φ (f x)` is Mordukhovich
pseudoconvex if and only if `f` is Mordukhovich pseudoconvex. -/
theorem isMordukhovichPseudoconvex_comp_iff_of_hasDerivAt {f : H → ℝ} {φ φ' : ℝ → ℝ}
    (hf_lip : IsLocallyLipschitzEverywhere f) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ'_cont : Continuous φ') (hφ'_pos : ∀ t, 0 < φ' t) :
    IsMordukhovichPseudoconvex (fun x ↦ φ (f x)) ↔ IsMordukhovichPseudoconvex f := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by rw [(hφ t).deriv]; exact hφ'_pos t
  refine ⟨fun hcomp x y ⟨ω, hω, hinner⟩ ↦ ?_, fun hf x y ⟨ω, hω, hinner⟩ ↦ ?_⟩
  · rw [← hmono.le_iff_le]
    refine hcomp x y ⟨φ' (f x) • ω, ?_, ?_⟩
    · rw [hilbertMordukhovichSubdiffReal_comp_of_hasDerivAt hf_lip hφ hφ'_cont hφ'_pos]
      exact smul_mem_smul_set hω
    · rw [real_inner_smul_left]; exact mul_nonneg (hφ'_pos (f x)).le hinner
  · rw [hilbertMordukhovichSubdiffReal_comp_of_hasDerivAt hf_lip hφ hφ'_cont hφ'_pos] at hω
    rcases hω with ⟨ω₀, hω₀, rfl⟩
    rw [real_inner_smul_left] at hinner
    exact hmono.monotone
      (hf x y ⟨ω₀, hω₀, nonneg_of_mul_nonneg_right hinner (hφ'_pos (f x))⟩)

end StrictlyIncreasingC1Comp

section QuasiconvexAndWeakClosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mem_of_isClosed_of_clusterPt' {α : Type*} [TopologicalSpace α] {S : Set α}
    {a : α} {u : ℕ → α} (hS : IsClosed S) (hev : ∀ᶠ k in atTop, u k ∈ S)
    (hcl : ClusterPt a (map u atTop)) : a ∈ S := by
  by_contra ha
  have h1 : Sᶜ ∈ 𝓝 a := hS.isOpen_compl.mem_nhds ha
  have h2 : S ∈ map u atTop := hev
  have hbot : (∅ : Set α) ∈ 𝓝 a ⊓ map u atTop :=
    compl_inter_self S ▸ Filter.inter_mem_inf h1 h2
  exact hcl.neBot.ne (empty_mem_iff_bot.mp hbot)

/-- **Quasiconvexity of Mordukhovich-pseudoconvex functions**: in a complete real Hilbert space `H`,
if `f : H → ℝ` is Mordukhovich pseudoconvex and locally Lipschitz everywhere, then every sublevel
set `{x : H | f x ≤ c}` is convex. -/
theorem IsMordukhovichPseudoconvex.convex_sublevel {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f) (c : ℝ) :
    Convex ℝ {x : H | f x ≤ c} := by
  intro a ha b hb s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    subst ht1; simpa only [zero_smul, one_smul, zero_add] using hb
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hs1 : s = 1 := by linarith
    subst hs1; simpa only [zero_smul, one_smul, add_zero] using ha
  rw [mem_ofPred_eq] at ha hb ⊢
  set z : H := s • a + t • b
  by_contra! hz
  obtain ⟨K, U, hU, hLipU⟩ := hLip z
  obtain ⟨ω, hω⟩ := nonempty_hilbertMordukhovichSubdiffReal_of_lipschitzOnWith hU hLipU
  have ha_lt : ⟪ω, a - z⟫_ℝ < 0 := hf.inner_lt_zero_of_lt (ha.trans_lt hz) hω
  have hb_lt : ⟪ω, b - z⟫_ℝ < 0 := hf.inner_lt_zero_of_lt (hb.trans_lt hz) hω
  have hcomb : s • (a - z) + t • (b - z) = 0 := by
    calc s • (a - z) + t • (b - z)
        = (s • a + t • b) - (s + t) • z := by rw [smul_sub, smul_sub, add_smul]; abel
      _ = 0 := by rw [hst, one_smul, sub_self]
  have hzero : s * ⟪ω, a - z⟫_ℝ + t * ⟪ω, b - z⟫_ℝ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  nlinarith

/-- Every locally Lipschitz Mordukhovich-pseudoconvex function on a complete real Hilbert space is
quasiconvex on `Set.univ`. -/
theorem IsMordukhovichPseudoconvex.quasiconvexOn_univ {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f) :
    QuasiconvexOn ℝ Set.univ f :=
  fun c ↦ by simpa only [mem_univ, true_and] using hf.convex_sublevel hLip c

/-- **Weak closedness of sublevel sets**: for any locally Lipschitz Mordukhovich-pseudoconvex
function `f : H → ℝ` on a complete real Hilbert space `H`, `toWeakSpace ℝ H '' {z : H | f z ≤ c}`
is closed in `WeakSpace ℝ H`. -/
theorem IsMordukhovichPseudoconvex.isClosed_toWeakSpace_sublevel {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f) (c : ℝ) :
    IsClosed (toWeakSpace ℝ H '' {z : H | f z ≤ c}) := by
  have hclosed : IsClosed {z : H | f z ≤ c} := isClosed_le hLip.continuous continuous_const
  rw [← hclosed.closure_eq, (hf.convex_sublevel hLip c).toWeakSpace_closure ℝ]
  exact isClosed_closure

/-- **Weak-cluster sublevel bound**: if `f : H → ℝ` is Mordukhovich pseudoconvex and locally
Lipschitz everywhere on a complete real Hilbert space `H`, `f (x k) ≤ c` eventually, and `xStar` is
a weak cluster point of `x`, then `f xStar ≤ c`. -/
theorem IsMordukhovichPseudoconvex.le_of_clusterPt_toWeakSpace {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f)
    {x : ℕ → H} {xStar : H} {c : ℝ} (hev : ∀ᶠ k in atTop, f (x k) ≤ c)
    (hcl : ClusterPt (toWeakSpace ℝ H xStar) (Filter.map (toWeakSpace ℝ H ∘ x) atTop)) :
    f xStar ≤ c := by
  rcases mem_of_isClosed_of_clusterPt' (hf.isClosed_toWeakSpace_sublevel hLip c)
      (hev.mono fun _ hk ↦ mem_image_of_mem _ hk) hcl with ⟨z, hz, hzx⟩
  rwa [← (toWeakSpace ℝ H).injective hzx]

/-- Weak-convergence sublevel bound for locally Lipschitz Mordukhovich-pseudoconvex functions. -/
theorem IsMordukhovichPseudoconvex.le_of_tendsto_toWeakSpace {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f)
    {x : ℕ → H} {xStar : H} {c : ℝ} (hev : ∀ᶠ k in atTop, f (x k) ≤ c)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) :
    f xStar ≤ c :=
  hf.le_of_clusterPt_toWeakSpace hLip hev (ClusterPt.of_le_nhds hlim)

/-- Weakly convergent subsequence sublevel bound for locally Lipschitz Mordukhovich-pseudoconvex
functions. -/
theorem IsMordukhovichPseudoconvex.le_of_tendsto_subseq_toWeakSpace {f : H → ℝ}
    (hf : IsMordukhovichPseudoconvex f) (hLip : IsLocallyLipschitzEverywhere f)
    {x : ℕ → H} {φ : ℕ → ℕ} {xStar : H} {c : ℝ} (hφ : StrictMono φ)
    (hev : ∀ᶠ k in atTop, f (x k) ≤ c)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H xStar))) :
    f xStar ≤ c :=
  hf.le_of_tendsto_toWeakSpace hLip (hφ.tendsto_atTop.eventually hev) hlim

end QuasiconvexAndWeakClosed

/-! ### 4. Vectorial Multiobjective Mordukhovich Pseudoconvexity and Proposition 4 -/

section VectorPseudoconvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A vector-valued objective `F : H → ι → ℝ` is Mordukhovich pseudoconvex if every coordinate
function `x ↦ F x i` is Mordukhovich pseudoconvex. -/
def IsMordukhovichPseudoconvexVec {ι : Type*} (F : H → ι → ℝ) : Prop :=
  ∀ i : ι, IsMordukhovichPseudoconvex (fun x ↦ F x i)
theorem isMordukhovichPseudoconvexVec_def {ι : Type*} (F : H → ι → ℝ) :
    IsMordukhovichPseudoconvexVec F =
      (∀ i : ι, IsMordukhovichPseudoconvex (fun x ↦ F x i)) := rfl
@[simp, grind =] theorem isMordukhovichPseudoconvexVec_iff {ι : Type*} {F : H → ι → ℝ} :
    IsMordukhovichPseudoconvexVec F ↔
      ∀ i : ι, IsMordukhovichPseudoconvex (fun x ↦ F x i) := Iff.rfl

/-- Coordinatewise exponential rescaling `expObj F` preserves `IsMordukhovichPseudoconvexVec`. -/
@[grind =]
theorem isMordukhovichPseudoconvexVec_expObj_iff {ι : Type*} {F : H → ι → ℝ} :
    IsMordukhovichPseudoconvexVec (expObj F) ↔ IsMordukhovichPseudoconvexVec F := by
  simp only [isMordukhovichPseudoconvexVec_iff, expObj_apply,
    isMordukhovichPseudoconvex_exp_comp_iff]

/-- If `F y` strongly dominates `F x` (`∀ i, F y i < F x i`) and `F` is Mordukhovich pseudoconvex,
then `⟪ω, y - x⟫_ℝ < 0` for every coordinate `i` and subgradient
`ω ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) x`. -/
theorem IsMordukhovichPseudoconvexVec.inner_lt_zero_of_stronglyDominates {ι : Type*}
    {F : H → ι → ℝ} (hF : IsMordukhovichPseudoconvexVec F) {x y : H}
    (hdom : StronglyDominates (F y) (F x)) (i : ι) {ω : H}
    (hω : ω ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) x) : ⟪ω, y - x⟫_ℝ < 0 :=
  (hF i).inner_lt_zero_of_lt (hdom i) hω

/-- **Weak Pareto optimality of Pareto-critical points under Mordukhovich pseudoconvexity**
(Proposition 4, `main.tex` line 563, single-coordinate form): if `F : H → ι → ℝ` is Mordukhovich
pseudoconvex, `x ∈ Ω`, and there exist `i : ι` and
`ω ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) x` with `∀ y ∈ Ω, 0 ≤ ⟪ω, y - x⟫_ℝ`, then `x`
is weakly Pareto efficient for `F` on `Ω`. -/
theorem IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_exists_coord_subdiff_nonneg
    {ι : Type*} {Ω : Set H} {F : H → ι → ℝ} (hF : IsMordukhovichPseudoconvexVec F) {x : H}
    (hx : x ∈ Ω)
    (hstat : ∃ i : ι, ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) x,
      ∀ y ∈ Ω, 0 ≤ ⟪ω, y - x⟫_ℝ) :
    IsWeaklyEfficient Ω F x := by
  refine isWeaklyEfficient_iff.mpr ⟨hx, fun y hy hdom ↦ ?_⟩
  rcases hstat with ⟨i, ω, hω, hge⟩
  exact (hF.inner_lt_zero_of_stronglyDominates hdom i hω).not_ge (hge y hy)

/-- **Weak Pareto optimality of Pareto-critical points under Mordukhovich pseudoconvexity**
(Proposition 4, `main.tex` line 563, pointwise direction form): if `F : H → ι → ℝ` is Mordukhovich
pseudoconvex, `x ∈ Ω`, and for every `y ∈ Ω` some coordinate `i` admits
`ω ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) x` with `0 ≤ ⟪ω, y - x⟫_ℝ`, then `x` is weakly
Pareto efficient for `F` on `Ω`. -/
theorem IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_forall_exists_subdiff_nonneg
    {ι : Type*} {Ω : Set H} {F : H → ι → ℝ} (hF : IsMordukhovichPseudoconvexVec F) {x : H}
    (hx : x ∈ Ω)
    (hstat : ∀ y ∈ Ω, ∃ i : ι,
      ∃ ω ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) x, 0 ≤ ⟪ω, y - x⟫_ℝ) :
    IsWeaklyEfficient Ω F x := by
  refine isWeaklyEfficient_iff.mpr ⟨hx, fun y hy hdom ↦ ?_⟩
  rcases hstat y hy with ⟨i, ω, hω, hge⟩
  exact (hF.inner_lt_zero_of_stronglyDominates hdom i hω).not_ge hge

end VectorPseudoconvexity

section CompleteVectorPseudoconvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every coordinatewise continuous and convex vector objective on a complete real Hilbert space is
Mordukhovich pseudoconvex. -/
theorem isMordukhovichPseudoconvexVec_of_convexOn {ι : Type*} {F : H → ι → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ F x i))
    (hcont : ∀ i, Continuous (fun x ↦ F x i)) : IsMordukhovichPseudoconvexVec F :=
  fun i ↦ isMordukhovichPseudoconvex_of_convexOn (hconv i) (hcont i)

/-- Convexity of the improvement set `improveSet Ω F xk` when `Ω` is convex and `F` is locally
Lipschitz and Mordukhovich pseudoconvex. -/
theorem IsMordukhovichPseudoconvexVec.convex_improveSet {ι : Type*} {Ω : Set H} {F : H → ι → ℝ}
    (hΩ : Convex ℝ Ω) (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i)) (xk : H) :
    Convex ℝ (improveSet Ω F xk) := by
  have heq : improveSet Ω F xk = Ω ∩ ⋂ i, {x : H | F x i ≤ F xk i} := by
    ext x; simp only [mem_improveSet_iff, Pi.le_def, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact hΩ.inter (convex_iInter fun i ↦ (hF i).convex_sublevel (hLip i) (F xk i))

end CompleteVectorPseudoconvexity

end Papers.arxiv_2403_09922
