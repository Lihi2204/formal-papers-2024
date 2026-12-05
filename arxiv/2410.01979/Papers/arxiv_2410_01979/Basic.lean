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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Saddle-Point Formulations and Local Estimators for Auto-Conditioned PDHG and ADMM

Shared real-Hilbert-space formulations and local estimators for the four auto-conditioned
primal-dual splitting algorithms (AC-PDHG, AC-ADMM, AC-APDHG, and AC-AADMM) of Lan and Li
(`arXiv:2410.01979v1`):

1. **Saddle-point formulations and gap functions**: bilinear primal-dual gap `primalDualGap`,
   `IsBilinearSaddlePoint`, linearly constrained saddle points `IsLinearConstrainedSaddlePoint`,
   two-block ADMM gap `admmGap` and `IsAdmmBilinearSaddlePoint`, unbounded linear-functional
   vanishing, and constraint-violation square-root bounds.
2. **Local estimators and smooth convex functions**: local adjoint operator-norm estimator
   `localOpNormEst`, domain-restricted smooth convexity `IsSmoothConvexOn` (with convexity,
   gradient Lipschitzness, and bridge from `TauCeti.HasLipschitzGrad`), and local smoothness
   estimator `localSmoothEst`.

## Source correspondence

- Bilinear, linearly constrained, and two-block ADMM saddle formulations:
  `\label{eq:bilinear_saddle_point}`, `\label{def_Q_mu_admm}`.
- Local operator-norm and smoothness estimators:
  `\label{def_L_A_t}`, `\label{eq_L_f_t}`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. Saddle-Point Formulations, Gap Functions, and Constraint-Violation Algebra -/

section SaddleFormulations

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Primal-dual gap function `Q(zBar, z)` for the bilinear saddle-point problem
`\min_{x \in X} \max_{y \in Y} f(x) + \langle A x, y \rangle - g(y)`. -/
def primalDualGap (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (zBar z : E × F) : ℝ :=
  f zBar.1 + ⟪A zBar.1, z.2⟫_ℝ - g z.2 - (f z.1 + ⟪A z.1, zBar.2⟫_ℝ - g zBar.2)

/-- Defining formula for `primalDualGap`. -/
theorem primalDualGap_def (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (zBar z : E × F) :
    primalDualGap f g A zBar z =
      f zBar.1 + ⟪A zBar.1, z.2⟫_ℝ - g z.2 - (f z.1 + ⟪A z.1, zBar.2⟫_ℝ - g zBar.2) := rfl

/-- Evaluation of `primalDualGap` on explicit primal-dual pairs. -/
@[simp, grind =]
theorem primalDualGap_mk (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (xBar : E) (yBar : F) (x : E) (y : F) :
    primalDualGap f g A (xBar, yBar) (x, y) =
      f xBar + ⟪A xBar, y⟫_ℝ - g y - (f x + ⟪A x, yBar⟫_ℝ - g yBar) := rfl

/-- The primal-dual gap vanishes on the diagonal. -/
@[simp, grind =]
theorem primalDualGap_self (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (z : E × F) :
    primalDualGap f g A z z = 0 := sub_self _

/-- Antisymmetry of `primalDualGap` under swapping its two arguments. -/
theorem primalDualGap_swap (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F) (zBar z : E × F) :
    primalDualGap f g A z zBar = -primalDualGap f g A zBar z := by
  rw [primalDualGap_def, primalDualGap_def]; ring

/-- Saddle-point predicate on `X × Y` for `f(x) + \langle A x, y \rangle - g(y)`. -/
def IsBilinearSaddlePoint (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ)
    (A : E →L[ℝ] F) (zStar : E × F) : Prop :=
  zStar.1 ∈ X ∧ zStar.2 ∈ Y ∧
    (∀ y ∈ Y, f zStar.1 + ⟪A zStar.1, y⟫_ℝ - g y ≤
      f zStar.1 + ⟪A zStar.1, zStar.2⟫_ℝ - g zStar.2) ∧
    (∀ x ∈ X, f zStar.1 + ⟪A zStar.1, zStar.2⟫_ℝ - g zStar.2 ≤
      f x + ⟪A x, zStar.2⟫_ℝ - g zStar.2)

/-- Defining formula for `IsBilinearSaddlePoint`. -/
theorem isBilinearSaddlePoint_def (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ)
    (A : E →L[ℝ] F) (zStar : E × F) :
    IsBilinearSaddlePoint X Y f g A zStar =
      (zStar.1 ∈ X ∧ zStar.2 ∈ Y ∧
        (∀ y ∈ Y, f zStar.1 + ⟪A zStar.1, y⟫_ℝ - g y ≤
          f zStar.1 + ⟪A zStar.1, zStar.2⟫_ℝ - g zStar.2) ∧
        (∀ x ∈ X, f zStar.1 + ⟪A zStar.1, zStar.2⟫_ℝ - g zStar.2 ≤
          f x + ⟪A x, zStar.2⟫_ℝ - g zStar.2)) := rfl

/-- Unfolding characterization of `IsBilinearSaddlePoint`. -/
@[simp, grind =]
theorem isBilinearSaddlePoint_iff {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ}
    {A : E →L[ℝ] F} {zStar : E × F} :
    IsBilinearSaddlePoint X Y f g A zStar ↔
      zStar.1 ∈ X ∧ zStar.2 ∈ Y ∧
        (∀ y ∈ Y, f zStar.1 + ⟪A zStar.1, y⟫_ℝ - g y ≤
          f zStar.1 + ⟪A zStar.1, zStar.2⟫_ℝ - g zStar.2) ∧
        (∀ x ∈ X, f zStar.1 + ⟪A zStar.1, zStar.2⟫_ℝ - g zStar.2 ≤
          f x + ⟪A x, zStar.2⟫_ℝ - g zStar.2) := Iff.rfl

/-- Equivalence between `IsBilinearSaddlePoint` (for `zStar ∈ X × Y`) and nonpositivity of
`primalDualGap f g A zStar z` over `X × Y`. -/
theorem isBilinearSaddlePoint_iff_forall_primalDualGap_nonpos
    {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F} {zStar : E × F}
    (hx : zStar.1 ∈ X) (hy : zStar.2 ∈ Y) :
    IsBilinearSaddlePoint X Y f g A zStar ↔
      ∀ z : E × F, z.1 ∈ X → z.2 ∈ Y → primalDualGap f g A zStar z ≤ 0 := by
  rw [isBilinearSaddlePoint_iff]
  refine ⟨fun ⟨_, _, hY, hX⟩ z hzx hzy ↦ ?_, fun h ↦ ⟨hx, hy, fun y hy' ↦ ?_, fun x hx' ↦ ?_⟩⟩
  · rw [primalDualGap_def]; linarith [hY z.2 hzy, hX z.1 hzx]
  · have h1 := h (zStar.1, y) hx hy'
    rw [primalDualGap_def] at h1; linarith
  · have h2 := h (x, zStar.2) hx' hy
    rw [primalDualGap_def] at h2; linarith

/-- At any saddle point `zStar`, `0 ≤ primalDualGap f g A z zStar` for every `z ∈ X ×ˢ Y`. -/
theorem primalDualGap_nonneg_of_isBilinearSaddlePoint
    {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F} {zStar z : E × F}
    (hzStar : IsBilinearSaddlePoint X Y f g A zStar) (hz : z ∈ X ×ˢ Y) :
    0 ≤ primalDualGap f g A z zStar := by
  have hle := (isBilinearSaddlePoint_iff_forall_primalDualGap_nonpos hzStar.1 hzStar.2.1).1
    hzStar z hz.1 hz.2
  rw [primalDualGap_swap]; linarith

/-- If an affine functional `y ↦ a + ⟪v, y⟫_ℝ` is bounded above on the whole real inner product
space `F`, then `v = 0` and `a ≤ c`. -/
theorem eq_zero_and_le_of_forall_add_inner_le {a c : ℝ} {v : F}
    (h : ∀ y : F, a + ⟪v, y⟫_ℝ ≤ c) : v = 0 ∧ a ≤ c := by
  have hac : a ≤ c := by simpa using h 0
  refine ⟨?_, hac⟩
  by_contra hv
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have htest := h (((c - a + 1) / ‖v‖ ^ 2) • v)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv_pos.ne'] at htest
  linarith

/-- If `y ↦ ⟪v, y⟫_ℝ` is bounded above on `F`, then `v = 0`. -/
theorem eq_zero_of_forall_inner_le {c : ℝ} {v : F} (h : ∀ y : F, ⟪v, y⟫_ℝ ≤ c) : v = 0 :=
  (eq_zero_and_le_of_forall_add_inner_le (a := 0) (by simpa using h)).1

/-- Saddle-point predicate for the linearly constrained problem `\min_{x \in X} \{f(x) : A x = b\}`
via the Lagrangian `f(x) + \langle A x - b, y \rangle`. -/
def IsLinearConstrainedSaddlePoint (X : Set E) (f : E → ℝ) (A : E →L[ℝ] F) (b : F)
    (xStar : E) (yStar : F) : Prop :=
  IsBilinearSaddlePoint X Set.univ f (fun y ↦ ⟪b, y⟫_ℝ) A (xStar, yStar)

/-- Defining formula for `IsLinearConstrainedSaddlePoint`. -/
theorem isLinearConstrainedSaddlePoint_def (X : Set E) (f : E → ℝ) (A : E →L[ℝ] F) (b : F)
    (xStar : E) (yStar : F) :
    IsLinearConstrainedSaddlePoint X f A b xStar yStar =
      IsBilinearSaddlePoint X Set.univ f (fun y ↦ ⟪b, y⟫_ℝ) A (xStar, yStar) := rfl

/-- Unfolding `IsLinearConstrainedSaddlePoint` to `IsBilinearSaddlePoint`. -/
@[simp, grind =]
theorem isLinearConstrainedSaddlePoint_iff_isBilinearSaddlePoint
    {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F} :
    IsLinearConstrainedSaddlePoint X f A b xStar yStar ↔
      IsBilinearSaddlePoint X Set.univ f (fun y ↦ ⟪b, y⟫_ℝ) A (xStar, yStar) := Iff.rfl

/-- Simplification of `primalDualGap` for the linearly constrained dual objective
`g y = ⟪b, y⟫_ℝ`. -/
@[simp, grind =]
theorem primalDualGap_linearConstrained (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (zBar z : E × F) :
    primalDualGap f (fun y ↦ ⟪b, y⟫_ℝ) A zBar z =
      f zBar.1 + ⟪A zBar.1 - b, z.2⟫_ℝ - (f z.1 + ⟪A z.1 - b, zBar.2⟫_ℝ) := by
  rw [primalDualGap_def, inner_sub_left, inner_sub_left]; ring

namespace IsLinearConstrainedSaddlePoint

/-- Primal feasibility in `X` of a linearly constrained saddle point. -/
theorem mem {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    (h : IsLinearConstrainedSaddlePoint X f A b xStar yStar) : xStar ∈ X := h.1

/-- Linear equality feasibility `A xStar = b` of a linearly constrained saddle point. -/
theorem eq_rhs {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    (h : IsLinearConstrainedSaddlePoint X f A b xStar yStar) : A xStar = b := by
  have hbdd : ∀ y : F, ⟪A xStar - b, y⟫_ℝ ≤ ⟪A xStar - b, yStar⟫_ℝ := fun y ↦ by
    have hy := h.2.2.1 y (mem_univ y)
    simp only [inner_sub_left] at hy ⊢; linarith
  exact sub_eq_zero.1 (eq_zero_of_forall_inner_le hbdd)

/-- Lagrangian lower bound `f xStar ≤ f x + ⟪A x - b, yStar⟫_ℝ` for all `x ∈ X`. -/
theorem lagrangian_le {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    (h : IsLinearConstrainedSaddlePoint X f A b xStar yStar) {x : E} (hx : x ∈ X) :
    f xStar ≤ f x + ⟪A x - b, yStar⟫_ℝ := by
  have hx' := h.2.2.2 x hx
  simp only [h.eq_rhs, inner_sub_left] at hx' ⊢; linarith

/-- Primal optimality `f xStar ≤ f x` among feasible points `x ∈ X` with `A x = b`. -/
theorem le_of_feasible {X : Set E} {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {xStar : E} {yStar : F}
    (h : IsLinearConstrainedSaddlePoint X f A b xStar yStar) {x : E} (hx : x ∈ X)
    (hAx : A x = b) : f xStar ≤ f x := by
  simpa [hAx] using h.lagrangian_le hx

end IsLinearConstrainedSaddlePoint

/-- Two-block Lagrangian gap function `Q(zBar, z)` for the ADMM problem
`\min_{x \in X, w \in W} \{F(x) + G(w) : B w - K x = b\}`. -/
def admmGap (fF : E → ℝ) (gG : G → ℝ) (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    (zBar z : E × G × F) : ℝ :=
  fF zBar.1 + gG zBar.2.1 + ⟪K zBar.1 - B zBar.2.1 + b, z.2.2⟫_ℝ -
    (fF z.1 + gG z.2.1 + ⟪K z.1 - B z.2.1 + b, zBar.2.2⟫_ℝ)

/-- Defining formula for `admmGap`. -/
theorem admmGap_def (fF : E → ℝ) (gG : G → ℝ) (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    (zBar z : E × G × F) :
    admmGap fF gG K B b zBar z =
      fF zBar.1 + gG zBar.2.1 + ⟪K zBar.1 - B zBar.2.1 + b, z.2.2⟫_ℝ -
        (fF z.1 + gG z.2.1 + ⟪K z.1 - B z.2.1 + b, zBar.2.2⟫_ℝ) := rfl

/-- Evaluation of `admmGap` on explicit triples `(xBar, wBar, yBar)` and `(x, w, y)`. -/
@[simp, grind =]
theorem admmGap_mk (fF : E → ℝ) (gG : G → ℝ) (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    (xBar : E) (wBar : G) (yBar : F) (x : E) (w : G) (y : F) :
    admmGap fF gG K B b (xBar, wBar, yBar) (x, w, y) =
      fF xBar + gG wBar + ⟪K xBar - B wBar + b, y⟫_ℝ -
        (fF x + gG w + ⟪K x - B w + b, yBar⟫_ℝ) := rfl

/-- The two-block ADMM gap vanishes on the diagonal. -/
@[simp, grind =]
theorem admmGap_self (fF : E → ℝ) (gG : G → ℝ) (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    (z : E × G × F) : admmGap fF gG K B b z z = 0 := sub_self _

/-- Antisymmetry of `admmGap` under swapping its two arguments. -/
theorem admmGap_swap (fF : E → ℝ) (gG : G → ℝ) (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F)
    (zBar z : E × G × F) : admmGap fF gG K B b z zBar = -admmGap fF gG K B b zBar z := by
  rw [admmGap_def, admmGap_def]; ring

/-- Saddle-point predicate on `X × W × F` for the two-block ADMM Lagrangian
`F(x) + G(w) + \langle K x - B w + b, y \rangle`. -/
def IsAdmmBilinearSaddlePoint (X : Set E) (W : Set G) (fF : E → ℝ) (gG : G → ℝ)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F) (xStar : E) (wStar : G) (yStar : F) : Prop :=
  xStar ∈ X ∧ wStar ∈ W ∧
    (∀ y : F, fF xStar + gG wStar + ⟪K xStar - B wStar + b, y⟫_ℝ ≤
      fF xStar + gG wStar + ⟪K xStar - B wStar + b, yStar⟫_ℝ) ∧
    (∀ x ∈ X, ∀ w ∈ W, fF xStar + gG wStar + ⟪K xStar - B wStar + b, yStar⟫_ℝ ≤
      fF x + gG w + ⟪K x - B w + b, yStar⟫_ℝ)

/-- Defining formula for `IsAdmmBilinearSaddlePoint`. -/
theorem isAdmmBilinearSaddlePoint_def (X : Set E) (W : Set G) (fF : E → ℝ) (gG : G → ℝ)
    (K : E →L[ℝ] F) (B : G →L[ℝ] F) (b : F) (xStar : E) (wStar : G) (yStar : F) :
    IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar =
      (xStar ∈ X ∧ wStar ∈ W ∧
        (∀ y : F, fF xStar + gG wStar + ⟪K xStar - B wStar + b, y⟫_ℝ ≤
          fF xStar + gG wStar + ⟪K xStar - B wStar + b, yStar⟫_ℝ) ∧
        (∀ x ∈ X, ∀ w ∈ W, fF xStar + gG wStar + ⟪K xStar - B wStar + b, yStar⟫_ℝ ≤
          fF x + gG w + ⟪K x - B w + b, yStar⟫_ℝ)) := rfl

/-- Unfolding characterization of `IsAdmmBilinearSaddlePoint`. -/
@[simp, grind =]
theorem isAdmmBilinearSaddlePoint_iff {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ}
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {xStar : E} {wStar : G} {yStar : F} :
    IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar ↔
      xStar ∈ X ∧ wStar ∈ W ∧
        (∀ y : F, fF xStar + gG wStar + ⟪K xStar - B wStar + b, y⟫_ℝ ≤
          fF xStar + gG wStar + ⟪K xStar - B wStar + b, yStar⟫_ℝ) ∧
        (∀ x ∈ X, ∀ w ∈ W, fF xStar + gG wStar + ⟪K xStar - B wStar + b, yStar⟫_ℝ ≤
          fF x + gG w + ⟪K x - B w + b, yStar⟫_ℝ) := Iff.rfl

/-- Equivalence between `IsAdmmBilinearSaddlePoint` (for `xStar ∈ X`, `wStar ∈ W`) and
nonpositivity of `admmGap` over `X × W × F`. -/
theorem isAdmmBilinearSaddlePoint_iff_forall_admmGap_nonpos
    {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ} {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {xStar : E} {wStar : G} {yStar : F} (hx : xStar ∈ X) (hw : wStar ∈ W) :
    IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar ↔
      ∀ z : E × G × F, z.1 ∈ X → z.2.1 ∈ W →
        admmGap fF gG K B b (xStar, wStar, yStar) z ≤ 0 := by
  rw [isAdmmBilinearSaddlePoint_iff]
  refine ⟨fun ⟨_, _, hY, hXW⟩ z hzx hzw ↦ ?_,
    fun h ↦ ⟨hx, hw, fun y ↦ ?_, fun x hx' w hw' ↦ ?_⟩⟩
  · rw [admmGap_def]; dsimp only; linarith [hY z.2.2, hXW z.1 hzx z.2.1 hzw]
  · have h1 := h (xStar, wStar, y) hx hw
    rw [admmGap_mk] at h1; linarith
  · have h2 := h (x, w, yStar) hx' hw'
    rw [admmGap_mk] at h2; linarith

namespace IsAdmmBilinearSaddlePoint

/-- First-block membership `xStar ∈ X`. -/
theorem fst_mem {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ} {K : E →L[ℝ] F}
    {B : G →L[ℝ] F} {b : F} {xStar : E} {wStar : G} {yStar : F}
    (h : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar) : xStar ∈ X := h.1

/-- Second-block membership `wStar ∈ W`. -/
theorem snd_mem {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ} {K : E →L[ℝ] F}
    {B : G →L[ℝ] F} {b : F} {xStar : E} {wStar : G} {yStar : F}
    (h : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar) : wStar ∈ W := h.2.1

/-- Linear constraint satisfaction `K xStar - B wStar + b = 0` and `B wStar - K xStar = b`. -/
theorem constraint_eq {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ} {K : E →L[ℝ] F}
    {B : G →L[ℝ] F} {b : F} {xStar : E} {wStar : G} {yStar : F}
    (h : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar) :
    K xStar - B wStar + b = 0 ∧ B wStar - K xStar = b := by
  have h0 : K xStar - B wStar + b = 0 := by
    have hbdd : ∀ y : F, ⟪K xStar - B wStar + b, y⟫_ℝ ≤ ⟪K xStar - B wStar + b, yStar⟫_ℝ :=
      fun y ↦ by linarith [h.2.2.1 y]
    exact eq_zero_of_forall_inner_le hbdd
  refine ⟨h0, ?_⟩
  calc B wStar - K xStar = b - (K xStar - B wStar + b) := by abel
    _ = b := by rw [h0, sub_zero]

/-- Lagrangian lower bound `fF xStar + gG wStar ≤ fF x + gG w + ⟪K x - B w + b, yStar⟫_ℝ`. -/
theorem lagrangian_le {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ} {K : E →L[ℝ] F}
    {B : G →L[ℝ] F} {b : F} {xStar : E} {wStar : G} {yStar : F}
    (h : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    {x : E} {w : G} (hx : x ∈ X) (hw : w ∈ W) :
    fF xStar + gG wStar ≤ fF x + gG w + ⟪K x - B w + b, yStar⟫_ℝ := by
  have hle := h.2.2.2 x hx w hw
  rw [h.constraint_eq.1, inner_zero_left, add_zero] at hle
  exact hle

/-- Two-block primal optimality among feasible pairs `(x, w) ∈ X × W` with `B w - K x = b`. -/
theorem le_of_feasible {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ} {K : E →L[ℝ] F}
    {B : G →L[ℝ] F} {b : F} {xStar : E} {wStar : G} {yStar : F}
    (h : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    {x : E} {w : G} (hx : x ∈ X) (hw : w ∈ W) (hfeas : B w - K x = b) :
    fF xStar + gG wStar ≤ fF x + gG w := by
  have hres : K x - B w + b = 0 := by rw [← hfeas]; abel
  simpa [hres] using h.lagrangian_le hx hw

/-- Nonnegativity `0 ≤ admmGap fF gG K B b z (xStar, wStar, yStar)` for `z.1 ∈ X`, `z.2.1 ∈ W`. -/
theorem admmGap_nonneg {X : Set E} {W : Set G} {fF : E → ℝ} {gG : G → ℝ} {K : E →L[ℝ] F}
    {B : G →L[ℝ] F} {b : F} {xStar : E} {wStar : G} {yStar : F}
    (h : IsAdmmBilinearSaddlePoint X W fF gG K B b xStar wStar yStar)
    {z : E × G × F} (hx : z.1 ∈ X) (hw : z.2.1 ∈ W) :
    0 ≤ admmGap fF gG K B b z (xStar, wStar, yStar) := by
  have hle := (isAdmmBilinearSaddlePoint_iff_forall_admmGap_nonpos h.1 h.2.1).1 h z hx hw
  rw [admmGap_swap]; linarith

end IsAdmmBilinearSaddlePoint

/-- Completion-of-the-square identity rewriting
`⟪r, y⟫_ℝ - (μ_d / 2) * ‖y‖ ^ 2 + (μ_d / 2) * ‖yTilde - y‖ ^ 2` as
`⟪r - μ_d • yTilde, y⟫_ℝ + (μ_d / 2) * ‖yTilde‖ ^ 2`. -/
private lemma inner_sub_half_norm_sq_add_half_norm_sub_sq (μ_d : ℝ) (r yTilde y : F) :
    ⟪r, y⟫_ℝ - (μ_d / 2) * ‖y‖ ^ 2 + (μ_d / 2) * ‖yTilde - y‖ ^ 2 =
      ⟪r - μ_d • yTilde, y⟫_ℝ + (μ_d / 2) * ‖yTilde‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_smul_left]; ring

/-- Quadratic Young bound `(μ_d / 4) * ‖yTilde‖ ^ 2 - μ_d * ‖yStar‖ ^ 2 ≤
-(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2` for `0 ≤ μ_d`. -/
theorem quarter_mul_norm_sq_sub_le {μ_d : ℝ} (hμ : 0 ≤ μ_d) (yTilde yStar : F) :
    (μ_d / 4) * ‖yTilde‖ ^ 2 - μ_d * ‖yStar‖ ^ 2 ≤
      -(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2 := by
  have hdiff : -(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2 -
      ((μ_d / 4) * ‖yTilde‖ ^ 2 - μ_d * ‖yStar‖ ^ 2) =
      (μ_d / 4) * ‖yTilde - (2 : ℝ) • yStar‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow,
      real_inner_smul_right]
    ring
  have hnn : 0 ≤ (μ_d / 4) * ‖yTilde - (2 : ℝ) • yStar‖ ^ 2 := by positivity
  linarith

/-- Unconditional square-root bound `μ_d * ‖yTilde‖ ≤ μ_d * √(4 * ‖yStar‖ ^ 2 + 4 * R / μ_d)`
from `-(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2 ≤ R` when `0 < μ_d`. -/
theorem mul_norm_le_mul_sqrt_of_dual_reg_le {μ_d R : ℝ} (hμ : 0 < μ_d) {yTilde yStar : F}
    (h : -(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2 ≤ R) :
    μ_d * ‖yTilde‖ ≤ μ_d * Real.sqrt (4 * ‖yStar‖ ^ 2 + 4 * R / μ_d) := by
  have hq := (quarter_mul_norm_sq_sub_le hμ.le yTilde yStar).trans h
  have hsq : ‖yTilde‖ ^ 2 ≤ 4 * ‖yStar‖ ^ 2 + 4 * R / μ_d := by
    have h1 : (μ_d / 4) * ‖yTilde‖ ^ 2 ≤ μ_d * ‖yStar‖ ^ 2 + R := by linarith
    have h2 : ‖yTilde‖ ^ 2 ≤ (μ_d * ‖yStar‖ ^ 2 + R) / (μ_d / 4) :=
      (le_div_iff₀' (by positivity)).2 h1
    refine h2.trans_eq ?_
    field_simp [hμ.ne']
  have hnorm : ‖yTilde‖ ≤ Real.sqrt (4 * ‖yStar‖ ^ 2 + 4 * R / μ_d) := by
    rw [← Real.sqrt_sq (norm_nonneg yTilde)]
    exact Real.sqrt_le_sqrt hsq
  exact mul_le_mul_of_nonneg_left hnorm hμ.le

/-- Subadditive square-root constraint-violation bound
`μ_d * ‖yTilde‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * √(max (μ_d * R) 0)` from
`-(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2 ≤ R` when `0 < μ_d`. -/
theorem mul_norm_le_two_mul_add_two_sqrt_of_dual_reg_le {μ_d R : ℝ} (hμ : 0 < μ_d)
    {yTilde yStar : F}
    (h : -(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2 ≤ R) :
    μ_d * ‖yTilde‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0) := by
  refine (mul_norm_le_mul_sqrt_of_dual_reg_le hμ h).trans ?_
  by_cases hR : 0 ≤ R
  · have ha : 0 ≤ 4 * ‖yStar‖ ^ 2 := by positivity
    have hb : 0 ≤ 4 * R / μ_d := by positivity
    have hμR : 0 ≤ μ_d * R := mul_nonneg hμ.le hR
    have hsub : Real.sqrt (4 * ‖yStar‖ ^ 2 + 4 * R / μ_d) ≤
        Real.sqrt (4 * ‖yStar‖ ^ 2) + Real.sqrt (4 * R / μ_d) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (4 * ‖yStar‖ ^ 2) +
        Real.sqrt (4 * R / μ_d))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      have hprod : 0 ≤ 2 * Real.sqrt (4 * ‖yStar‖ ^ 2) * Real.sqrt (4 * R / μ_d) := by positivity
      linarith
    have h1 : Real.sqrt (4 * ‖yStar‖ ^ 2) = 2 * ‖yStar‖ := by
      rw [show (4 : ℝ) * ‖yStar‖ ^ 2 = (2 * ‖yStar‖) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have h2 : μ_d * Real.sqrt (4 * R / μ_d) = 2 * Real.sqrt (max (μ_d * R) 0) := by
      rw [max_eq_left hμR]
      have heq : μ_d ^ 2 * (4 * R / μ_d) = (2 : ℝ) ^ 2 * (μ_d * R) := by
        field_simp [hμ.ne']; ring
      calc μ_d * Real.sqrt (4 * R / μ_d)
          = Real.sqrt (μ_d ^ 2) * Real.sqrt (4 * R / μ_d) := by rw [Real.sqrt_sq hμ.le]
        _ = Real.sqrt (μ_d ^ 2 * (4 * R / μ_d)) := (Real.sqrt_mul (sq_nonneg μ_d) _).symm
        _ = Real.sqrt ((2 : ℝ) ^ 2 * (μ_d * R)) := by rw [heq]
        _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (μ_d * R) := Real.sqrt_mul (by positivity) _
        _ = 2 * Real.sqrt (μ_d * R) := by rw [Real.sqrt_sq zero_le_two]
    calc μ_d * Real.sqrt (4 * ‖yStar‖ ^ 2 + 4 * R / μ_d)
        ≤ μ_d * (Real.sqrt (4 * ‖yStar‖ ^ 2) + Real.sqrt (4 * R / μ_d)) :=
          mul_le_mul_of_nonneg_left hsub hμ.le
      _ = 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0) := by rw [mul_add, h1, h2]; ring
  · push Not at hR
    have hle : 4 * ‖yStar‖ ^ 2 + 4 * R / μ_d ≤ (2 * ‖yStar‖) ^ 2 := by
      have hneg : 4 * R / μ_d < 0 := div_neg_of_neg_of_pos (by linarith) hμ
      nlinarith
    have hμR_le : μ_d * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ.le hR.le
    calc μ_d * Real.sqrt (4 * ‖yStar‖ ^ 2 + 4 * R / μ_d)
        ≤ μ_d * Real.sqrt ((2 * ‖yStar‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hμ.le
      _ = 2 * μ_d * ‖yStar‖ := by rw [Real.sqrt_sq (by positivity)]; ring
      _ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0) := by
          rw [max_eq_right hμR_le, Real.sqrt_zero, mul_zero, add_zero]

/-- Master deduction from a regularized Lagrangian upper bound valid for all `y : F` and a
saddle-point lower bound at `yStar`: yields `res = μ_d • yTilde`, optimality-gap bound
`gapVal ≤ R`, exact norm identity `‖res‖ = μ_d * ‖yTilde‖`, and constraint-violation bound
`‖res‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * √(max (μ_d * R) 0)`. -/
theorem gap_and_violation_of_forall_reg_lagrangian_le {μ_d gapVal R : ℝ} {res yHat yTilde yStar : F}
    (hμ : 0 < μ_d)
    (hreg : ∀ y : F, gapVal + ⟪res, y⟫_ℝ - (μ_d / 2) * ‖y‖ ^ 2 +
      (μ_d / 2) * ‖yHat‖ ^ 2 + (μ_d / 2) * ‖yTilde - y‖ ^ 2 ≤ R)
    (hsaddle : 0 ≤ gapVal + ⟪res, yStar⟫_ℝ) :
    res = μ_d • yTilde ∧
      gapVal + (μ_d / 2) * ‖yHat‖ ^ 2 + (μ_d / 2) * ‖yTilde‖ ^ 2 ≤ R ∧
      gapVal ≤ R ∧
      ‖res‖ = μ_d * ‖yTilde‖ ∧
      ‖res‖ ≤ 2 * μ_d * ‖yStar‖ + 2 * Real.sqrt (max (μ_d * R) 0) := by
  have hlin : ∀ y : F, (gapVal + (μ_d / 2) * ‖yHat‖ ^ 2 + (μ_d / 2) * ‖yTilde‖ ^ 2) +
      ⟪res - μ_d • yTilde, y⟫_ℝ ≤ R := fun y ↦ by
    have hy := hreg y
    have hid := inner_sub_half_norm_sq_add_half_norm_sub_sq μ_d res yTilde y
    linarith
  obtain ⟨hzero, hgap_reg⟩ := eq_zero_and_le_of_forall_add_inner_le hlin
  have hres : res = μ_d • yTilde := sub_eq_zero.1 hzero
  have hgap : gapVal ≤ R := by
    have hnn : 0 ≤ (μ_d / 2) * ‖yHat‖ ^ 2 + (μ_d / 2) * ‖yTilde‖ ^ 2 := by positivity
    linarith
  have hnorm : ‖res‖ = μ_d * ‖yTilde‖ := by
    rw [hres, norm_smul, Real.norm_of_nonneg hμ.le]
  have hdual : -(μ_d / 2) * ‖yStar‖ ^ 2 + (μ_d / 2) * ‖yTilde - yStar‖ ^ 2 ≤ R := by
    have hyStar := hreg yStar
    have hyHat_nn : 0 ≤ (μ_d / 2) * ‖yHat‖ ^ 2 := by positivity
    linarith [hsaddle]
  exact ⟨hres, hgap_reg, hgap, hnorm,
    hnorm ▸ mul_norm_le_two_mul_add_two_sqrt_of_dual_reg_le hμ hdual⟩

end SaddleFormulations

/-! ### 2. Local Operator-Norm & Smoothness Estimators and Smooth Convex Functions -/

section LocalEstimators

section OpNormEst

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Local adjoint operator-norm estimator `L_{A,t} = ‖A^\top (yCurr - yPrev)‖ / ‖yCurr - yPrev‖`
(evaluating to `0` when `yCurr = yPrev`). -/
noncomputable def localOpNormEst (A : E →L[ℝ] F) (yPrev yCurr : F) : ℝ :=
  ‖(ContinuousLinearMap.adjoint A) (yCurr - yPrev)‖ / ‖yCurr - yPrev‖

/-- Defining formula for `localOpNormEst`. -/
theorem localOpNormEst_def (A : E →L[ℝ] F) (yPrev yCurr : F) :
    localOpNormEst A yPrev yCurr =
      ‖(ContinuousLinearMap.adjoint A) (yCurr - yPrev)‖ / ‖yCurr - yPrev‖ := rfl

/-- Nonnegativity of `localOpNormEst`. -/
theorem localOpNormEst_nonneg (A : E →L[ℝ] F) (yPrev yCurr : F) :
    0 ≤ localOpNormEst A yPrev yCurr :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At coinciding dual iterates, `localOpNormEst` vanishes. -/
@[simp, grind =]
theorem localOpNormEst_self (A : E →L[ℝ] F) (y : F) : localOpNormEst A y y = 0 := by
  simp [localOpNormEst]

/-- Symmetry of `localOpNormEst` in `(yPrev, yCurr)`. -/
theorem localOpNormEst_symm (A : E →L[ℝ] F) (yPrev yCurr : F) :
    localOpNormEst A yPrev yCurr = localOpNormEst A yCurr yPrev := by
  rw [localOpNormEst_def, localOpNormEst_def, norm_sub_rev yCurr yPrev,
    ← neg_sub yPrev yCurr, map_neg, norm_neg]

/-- Exact factorization `‖A^\top (yCurr - yPrev)‖ = localOpNormEst A yPrev yCurr * ‖yCurr - yPrev‖`
holding unconditionally (including when `yCurr = yPrev`). -/
theorem norm_adjoint_sub_eq_localOpNormEst_mul (A : E →L[ℝ] F) (yPrev yCurr : F) :
    ‖(ContinuousLinearMap.adjoint A) (yCurr - yPrev)‖ =
      localOpNormEst A yPrev yCurr * ‖yCurr - yPrev‖ := by
  rw [localOpNormEst_def]
  by_cases h : yCurr - yPrev = 0
  · simp [h]
  · exact (div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)).symm

/-- Every local operator-norm estimate `localOpNormEst A yPrev yCurr` is bounded above by `‖A‖`. -/
theorem localOpNormEst_le_opNorm (A : E →L[ℝ] F) (yPrev yCurr : F) :
    localOpNormEst A yPrev yCurr ≤ ‖A‖ := by
  rw [localOpNormEst_def]
  by_cases h : ‖yCurr - yPrev‖ = 0
  · rw [h, div_zero]; exact norm_nonneg A
  · have hpos : 0 < ‖yCurr - yPrev‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    rw [div_le_iff₀ hpos]
    calc ‖(ContinuousLinearMap.adjoint A) (yCurr - yPrev)‖
        ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖yCurr - yPrev‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖A‖ * ‖yCurr - yPrev‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Initial dual-step Lipschitz bound `‖y₁ - y₀‖ ≤ (localOpNormEst A y₀ y₁ / μ_d) * ‖x₁ - x₀‖`
whenever `0 < μ_d` and `μ_d * ‖y₁ - y₀‖ ^ 2 ≤ ⟪A^\top (y₁ - y₀), x₁ - x₀⟫_ℝ`. -/
theorem norm_dual_step_le_of_mul_norm_sq_le_inner {A : E →L[ℝ] F} {μ_d : ℝ} (hμ : 0 < μ_d)
    {x₀ x₁ : E} {y₀ y₁ : F}
    (h : μ_d * ‖y₁ - y₀‖ ^ 2 ≤ ⟪(ContinuousLinearMap.adjoint A) (y₁ - y₀), x₁ - x₀⟫_ℝ) :
    ‖y₁ - y₀‖ ≤ (localOpNormEst A y₀ y₁ / μ_d) * ‖x₁ - x₀‖ := by
  by_cases hy : ‖y₁ - y₀‖ = 0
  · rw [hy]
    exact mul_nonneg (div_nonneg (localOpNormEst_nonneg A y₀ y₁) hμ.le) (norm_nonneg _)
  · have hy_pos : 0 < ‖y₁ - y₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have hcs : μ_d * ‖y₁ - y₀‖ ^ 2 ≤ localOpNormEst A y₀ y₁ * ‖y₁ - y₀‖ * ‖x₁ - x₀‖ := by
      calc μ_d * ‖y₁ - y₀‖ ^ 2
          ≤ ⟪(ContinuousLinearMap.adjoint A) (y₁ - y₀), x₁ - x₀⟫_ℝ := h
        _ ≤ ‖(ContinuousLinearMap.adjoint A) (y₁ - y₀)‖ * ‖x₁ - x₀‖ :=
          real_inner_le_norm _ _
        _ = localOpNormEst A y₀ y₁ * ‖y₁ - y₀‖ * ‖x₁ - x₀‖ := by
          rw [norm_adjoint_sub_eq_localOpNormEst_mul]
    have hcancel : μ_d * ‖y₁ - y₀‖ ≤ localOpNormEst A y₀ y₁ * ‖x₁ - x₀‖ :=
      le_of_mul_le_mul_right (by linarith) hy_pos
    rw [div_mul_eq_mul_div, le_div_iff₀' hμ]
    exact hcancel

end OpNormEst

section SmoothConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain-restricted `Lf`-smooth convexity on `X ⊆ E` with gradient oracle `gradf`: `X` is
convex, `0 < Lf`, and the Bregman divergence `f y - f x - ⟪gradf x, y - x⟫_ℝ` is sandwiched
between `‖gradf x - gradf y‖ ^ 2 / (2 * Lf)` and `(Lf / 2) * ‖x - y‖ ^ 2` on `X`. -/
def IsSmoothConvexOn (X : Set E) (Lf : ℝ) (f : E → ℝ) (gradf : E → E) : Prop :=
  Convex ℝ X ∧ 0 < Lf ∧
    ∀ x ∈ X, ∀ y ∈ X,
      ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) ≤ f y - f x - ⟪gradf x, y - x⟫_ℝ ∧
        f y - f x - ⟪gradf x, y - x⟫_ℝ ≤ (Lf / 2) * ‖x - y‖ ^ 2

/-- Defining formula for `IsSmoothConvexOn`. -/
theorem isSmoothConvexOn_def (X : Set E) (Lf : ℝ) (f : E → ℝ) (gradf : E → E) :
    IsSmoothConvexOn X Lf f gradf =
      (Convex ℝ X ∧ 0 < Lf ∧
        ∀ x ∈ X, ∀ y ∈ X,
          ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) ≤ f y - f x - ⟪gradf x, y - x⟫_ℝ ∧
            f y - f x - ⟪gradf x, y - x⟫_ℝ ≤ (Lf / 2) * ‖x - y‖ ^ 2) := rfl

/-- Unfolding characterization of `IsSmoothConvexOn`. -/
@[simp, grind =]
theorem isSmoothConvexOn_iff {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E} :
    IsSmoothConvexOn X Lf f gradf ↔
      Convex ℝ X ∧ 0 < Lf ∧
        ∀ x ∈ X, ∀ y ∈ X,
          ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) ≤ f y - f x - ⟪gradf x, y - x⟫_ℝ ∧
            f y - f x - ⟪gradf x, y - x⟫_ℝ ≤ (Lf / 2) * ‖x - y‖ ^ 2 := Iff.rfl

namespace IsSmoothConvexOn

/-- Convexity of the domain `X`. -/
theorem convex {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) : Convex ℝ X := h.1

/-- Strict positivity `0 < Lf`. -/
theorem pos {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) : 0 < Lf := h.2.1

/-- Bregman cocoercivity lower bound on `X`. -/
theorem cocoercive_bregman {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) ≤ f y - f x - ⟪gradf x, y - x⟫_ℝ :=
  (h.2.2 x hx y hy).1

/-- Quadratic Bregman upper bound on `X`. -/
theorem bregman_le {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y - f x - ⟪gradf x, y - x⟫_ℝ ≤ (Lf / 2) * ‖x - y‖ ^ 2 :=
  (h.2.2 x hx y hy).2

/-- Nonnegativity of the Bregman divergence `0 ≤ f y - f x - ⟪gradf x, y - x⟫_ℝ` on `X`. -/
theorem bregman_nonneg {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    0 ≤ f y - f x - ⟪gradf x, y - x⟫_ℝ :=
  (div_nonneg (sq_nonneg _) (by linarith [h.pos])).trans (h.cocoercive_bregman hx hy)

/-- First-order supporting-hyperplane inequality `f x + ⟪gradf x, y - x⟫_ℝ ≤ f y` on `X`. -/
theorem add_inner_le {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f x + ⟪gradf x, y - x⟫_ℝ ≤ f y := by
  linarith [h.bregman_nonneg hx hy]

/-- `IsSmoothConvexOn X Lf f gradf` implies `ConvexOn ℝ X f`. -/
theorem convexOn {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) : ConvexOn ℝ X f := by
  refine ⟨h.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have hz : z ∈ X := h.convex hx hy ha hb hab
  have hzx := h.add_inner_le hz hx
  have hzy := h.add_inner_le hz hy
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    dsimp only [z]
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hinner : a * ⟪gradf z, x - z⟫_ℝ + b * ⟪gradf z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  simp only [smul_eq_mul]
  have hax : a * (f z + ⟪gradf z, x - z⟫_ℝ) ≤ a * f x := mul_le_mul_of_nonneg_left hzx ha
  have hby : b * (f z + ⟪gradf z, y - z⟫_ℝ) ≤ b * f y := mul_le_mul_of_nonneg_left hzy hb
  have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  linarith

/-- `IsSmoothConvexOn X Lf f gradf` implies `Lf`-Lipschitz continuity of `gradf` on `X`. -/
theorem lipschitz_grad {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (h : IsSmoothConvexOn X Lf f gradf) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ‖gradf x - gradf y‖ ≤ Lf * ‖x - y‖ := by
  by_cases hxy : ‖gradf x - gradf y‖ = 0
  · rw [hxy]; have := h.pos; positivity
  · have hg_pos : 0 < ‖gradf x - gradf y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have h1 := h.cocoercive_bregman hx hy
    have h2 := h.cocoercive_bregman hy hx
    rw [norm_sub_rev (gradf y) (gradf x)] at h2
    have hsum : ‖gradf x - gradf y‖ ^ 2 / Lf ≤ ⟪gradf x - gradf y, x - y⟫_ℝ := by
      have hinner : -(⟪gradf x, y - x⟫_ℝ + ⟪gradf y, x - y⟫_ℝ) =
          ⟪gradf x - gradf y, x - y⟫_ℝ := by
        rw [← neg_sub x y, inner_neg_right, inner_sub_left]; ring
      have hdiv : ‖gradf x - gradf y‖ ^ 2 / Lf =
          ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) + ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) := by ring
      linarith
    have hcs : ‖gradf x - gradf y‖ ^ 2 ≤ Lf * (‖gradf x - gradf y‖ * ‖x - y‖) := by
      have hmul := (div_le_iff₀ h.pos).1 (hsum.trans (real_inner_le_norm _ _))
      linarith
    exact le_of_mul_le_mul_left (by nlinarith) hg_pos

end IsSmoothConvexOn

/-- Any globally convex function on `E` satisfying `TauCeti.HasLipschitzGrad Lf f gradf` (`0 < Lf`)
restricts to `IsSmoothConvexOn X Lf f gradf` on any convex set `X ⊆ E`. -/
theorem isSmoothConvexOn_of_hasLipschitzGrad {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hX : Convex ℝ X) (hLf : 0 < Lf) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : TauCeti.HasLipschitzGrad Lf f gradf) :
    IsSmoothConvexOn X Lf f gradf := by
  refine ⟨hX, hLf, fun x _ y _ ↦ ⟨?_, ?_⟩⟩
  · let w := y - Lf⁻¹ • (gradf y - gradf x)
    have hlow : f x + ⟪gradf x, w - x⟫_ℝ ≤ f w :=
      hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt x) w
    have hupp : f w ≤ f y + ⟪gradf y, w - y⟫_ℝ + Lf / 2 * ‖w - y‖ ^ 2 :=
      hf_lip.apply_le_add_inner_add_div_norm_sq y w
    have hwy : w - y = -(Lf⁻¹ • (gradf y - gradf x)) := by dsimp only [w]; abel
    have hwx : w - x = (y - x) + (w - y) := by abel
    have hsplit : ⟪gradf y, w - y⟫_ℝ - ⟪gradf x, w - x⟫_ℝ =
        -⟪gradf x, y - x⟫_ℝ - Lf⁻¹ * ‖gradf x - gradf y‖ ^ 2 := by
      rw [hwx, inner_add_right, hwy, inner_neg_right, inner_neg_right, real_inner_smul_right,
        real_inner_smul_right]
      have hsub : ⟪gradf y, gradf y - gradf x⟫_ℝ - ⟪gradf x, gradf y - gradf x⟫_ℝ =
          ‖gradf x - gradf y‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev]
      rw [← hsub]; ring
    have hnorm : Lf / 2 * ‖w - y‖ ^ 2 = ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) := by
      rw [hwy, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLf.le), mul_pow,
        norm_sub_rev (gradf y) (gradf x)]
      field_simp [hLf.ne']
    have hdiv : Lf⁻¹ * ‖gradf x - gradf y‖ ^ 2 - ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) =
        ‖gradf x - gradf y‖ ^ 2 / (2 * Lf) := by
      field_simp [hLf.ne']; ring
    linarith
  · have hupp := hf_lip.apply_le_add_inner_add_div_norm_sq x y
    rw [norm_sub_rev y x] at hupp
    change f y - f x - ⟪gradf x, y - x⟫_ℝ ≤ Lf / 2 * ‖x - y‖ ^ 2
    linarith

/-- Local smoothness estimator `L_{f,t}` along a sequence `xTilde : ℕ → E`: `0` at `t = 0`,
gradient difference quotient at `t = 1`, and squared-gradient-to-Bregman ratio for `t ≥ 2`. -/
noncomputable def localSmoothEst (f : E → ℝ) (gradf : E → E) (xTilde : ℕ → E) : ℕ → ℝ
  | 0 => 0
  | 1 => ‖gradf (xTilde 1) - gradf (xTilde 0)‖ / ‖xTilde 1 - xTilde 0‖
  | t + 2 =>
    ‖gradf (xTilde (t + 2)) - gradf (xTilde (t + 1))‖ ^ 2 /
      (2 * (f (xTilde (t + 1)) - f (xTilde (t + 2)) -
        ⟪gradf (xTilde (t + 2)), xTilde (t + 1) - xTilde (t + 2)⟫_ℝ))

/-- Defining formula for `localSmoothEst`. -/
theorem localSmoothEst_def (f : E → ℝ) (gradf : E → E) (xTilde : ℕ → E) (t : ℕ) :
    localSmoothEst f gradf xTilde t =
      match t with
      | 0 => 0
      | 1 => ‖gradf (xTilde 1) - gradf (xTilde 0)‖ / ‖xTilde 1 - xTilde 0‖
      | n + 2 =>
        ‖gradf (xTilde (n + 2)) - gradf (xTilde (n + 1))‖ ^ 2 /
          (2 * (f (xTilde (n + 1)) - f (xTilde (n + 2)) -
            ⟪gradf (xTilde (n + 2)), xTilde (n + 1) - xTilde (n + 2)⟫_ℝ)) := rfl

/-- Value of `localSmoothEst` at `t = 0`. -/
@[simp, grind =]
theorem localSmoothEst_zero (f : E → ℝ) (gradf : E → E) (xTilde : ℕ → E) :
    localSmoothEst f gradf xTilde 0 = 0 := rfl

/-- Value of `localSmoothEst` at `t = 1`. -/
@[simp, grind =]
theorem localSmoothEst_one (f : E → ℝ) (gradf : E → E) (xTilde : ℕ → E) :
    localSmoothEst f gradf xTilde 1 =
      ‖gradf (xTilde 1) - gradf (xTilde 0)‖ / ‖xTilde 1 - xTilde 0‖ := rfl

/-- Value of `localSmoothEst` at `t + 2`. -/
@[simp, grind =]
theorem localSmoothEst_add_two (f : E → ℝ) (gradf : E → E) (xTilde : ℕ → E) (t : ℕ) :
    localSmoothEst f gradf xTilde (t + 2) =
      ‖gradf (xTilde (t + 2)) - gradf (xTilde (t + 1))‖ ^ 2 /
        (2 * (f (xTilde (t + 1)) - f (xTilde (t + 2)) -
          ⟪gradf (xTilde (t + 2)), xTilde (t + 1) - xTilde (t + 2)⟫_ℝ)) := rfl

/-- Formula for `localSmoothEst` for general `t ≥ 2`. -/
theorem localSmoothEst_of_two_le (f : E → ℝ) (gradf : E → E) (xTilde : ℕ → E) {t : ℕ}
    (ht : 2 ≤ t) :
    localSmoothEst f gradf xTilde t =
      ‖gradf (xTilde t) - gradf (xTilde (t - 1))‖ ^ 2 /
        (2 * (f (xTilde (t - 1)) - f (xTilde t) -
          ⟪gradf (xTilde t), xTilde (t - 1) - xTilde t⟫_ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp

/-- Nonnegativity of `localSmoothEst` under `IsSmoothConvexOn`. -/
theorem localSmoothEst_nonneg {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) {xTilde : ℕ → E} {t : ℕ}
    (hxPrev : xTilde (t - 1) ∈ X) (hxCurr : xTilde t ∈ X) :
    0 ≤ localSmoothEst f gradf xTilde t := by
  match t with
  | 0 => exact le_rfl
  | 1 => exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  | n + 2 =>
    rw [localSmoothEst_add_two]
    exact div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hSmooth.bregman_nonneg hxCurr hxPrev))

/-- Upper bound `localSmoothEst f gradf xTilde t ≤ Lf` under `IsSmoothConvexOn`. -/
theorem localSmoothEst_le {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) {xTilde : ℕ → E} {t : ℕ}
    (hxPrev : xTilde (t - 1) ∈ X) (hxCurr : xTilde t ∈ X) :
    localSmoothEst f gradf xTilde t ≤ Lf := by
  match t with
  | 0 => exact hSmooth.pos.le
  | 1 =>
    rw [localSmoothEst_one]
    by_cases h0 : ‖xTilde 1 - xTilde 0‖ = 0
    · rw [h0, div_zero]; exact hSmooth.pos.le
    · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
      exact hSmooth.lipschitz_grad hxCurr hxPrev
  | n + 2 =>
    rw [localSmoothEst_add_two]
    set B := f (xTilde (n + 1)) - f (xTilde (n + 2)) -
      ⟪gradf (xTilde (n + 2)), xTilde (n + 1) - xTilde (n + 2)⟫_ℝ
    have hB_nn : 0 ≤ B := hSmooth.bregman_nonneg hxCurr hxPrev
    by_cases hB0 : B = 0
    · rw [hB0, mul_zero, div_zero]; exact hSmooth.pos.le
    · have hB_pos : 0 < 2 * B := mul_pos zero_lt_two (lt_of_le_of_ne hB_nn (Ne.symm hB0))
      rw [div_le_iff₀ hB_pos]
      have hcoco := hSmooth.cocoercive_bregman hxCurr hxPrev
      have hmul := (div_le_iff₀ (mul_pos zero_lt_two hSmooth.pos)).1 hcoco
      change ‖gradf (xTilde (n + 2)) - gradf (xTilde (n + 1))‖ ^ 2 ≤ B * (2 * Lf) at hmul
      linarith

/-- Exact factorization at `t = 1`:
`‖gradf (xTilde 1) - gradf (xTilde 0)‖ = localSmoothEst f gradf xTilde 1 * ‖xTilde 1 - xTilde 0‖`.
-/
theorem norm_grad_sub_one_eq_localSmoothEst_mul {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) {xTilde : ℕ → E}
    (hx0 : xTilde 0 ∈ X) (hx1 : xTilde 1 ∈ X) :
    ‖gradf (xTilde 1) - gradf (xTilde 0)‖ =
      localSmoothEst f gradf xTilde 1 * ‖xTilde 1 - xTilde 0‖ := by
  rw [localSmoothEst_one]
  by_cases h0 : ‖xTilde 1 - xTilde 0‖ = 0
  · have hlip := hSmooth.lipschitz_grad hx1 hx0
    rw [h0, mul_zero] at hlip
    rw [le_antisymm hlip (norm_nonneg _), h0, mul_zero]
  · exact (div_mul_cancel₀ _ h0).symm

/-- Unconditional Bregman-to-`localSmoothEst` identity for `t ≥ 2` (holding even when the
denominator vanishes, because `gradf (xTilde t) = gradf (xTilde (t - 1))` forces the Bregman
divergence to vanish). -/
theorem bregman_eq_norm_grad_sub_sq_div_two_mul_localSmoothEst
    {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) {xTilde : ℕ → E} {t : ℕ} (ht : 2 ≤ t)
    (hxPrev : xTilde (t - 1) ∈ X) (hxCurr : xTilde t ∈ X) :
    f (xTilde (t - 1)) - f (xTilde t) -
        ⟪gradf (xTilde t), xTilde (t - 1) - xTilde t⟫_ℝ =
      ‖gradf (xTilde t) - gradf (xTilde (t - 1))‖ ^ 2 /
        (2 * localSmoothEst f gradf xTilde t) := by
  rw [localSmoothEst_of_two_le f gradf xTilde ht]
  set N := ‖gradf (xTilde t) - gradf (xTilde (t - 1))‖ ^ 2
  set B := f (xTilde (t - 1)) - f (xTilde t) - ⟪gradf (xTilde t), xTilde (t - 1) - xTilde t⟫_ℝ
  by_cases hN : N = 0
  · have hg_eq : gradf (xTilde t) = gradf (xTilde (t - 1)) :=
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hN))
    have hB1 : 0 ≤ B := hSmooth.bregman_nonneg hxCurr hxPrev
    have hB2 : 0 ≤ f (xTilde t) - f (xTilde (t - 1)) -
        ⟪gradf (xTilde (t - 1)), xTilde t - xTilde (t - 1)⟫_ℝ :=
      hSmooth.bregman_nonneg hxPrev hxCurr
    rw [← hg_eq, ← neg_sub (xTilde (t - 1)) (xTilde t), inner_neg_right] at hB2
    have hB0 : B = 0 := by dsimp only [B] at hB1 ⊢; linarith
    simp [hN, hB0]
  · have hB_ne : B ≠ 0 := by
      intro hB0
      have hcoco := hSmooth.cocoercive_bregman hxCurr hxPrev
      change N / (2 * Lf) ≤ B at hcoco
      rw [hB0] at hcoco
      have hN_le : N ≤ 0 := by
        have hpos : 0 < 2 * Lf := mul_pos zero_lt_two hSmooth.pos
        simpa using (div_le_iff₀ hpos).1 hcoco
      exact hN (le_antisymm hN_le (sq_nonneg _))
    field_simp [hN, hB_ne]

/-- For `t ≥ 1` under `IsSmoothConvexOn`, `localSmoothEst f gradf xTilde t = 0` implies
`gradf (xTilde t) = gradf (xTilde (t - 1))`. -/
theorem grad_eq_of_localSmoothEst_eq_zero {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) {xTilde : ℕ → E} {t : ℕ} (ht : 1 ≤ t)
    (hxPrev : xTilde (t - 1) ∈ X) (hxCurr : xTilde t ∈ X)
    (h0 : localSmoothEst f gradf xTilde t = 0) :
    gradf (xTilde t) = gradf (xTilde (t - 1)) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hnorm := norm_grad_sub_one_eq_localSmoothEst_mul hSmooth hxPrev hxCurr
    rw [h0, zero_mul] at hnorm
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  · have hB := bregman_eq_norm_grad_sub_sq_div_two_mul_localSmoothEst hSmooth ht2 hxPrev hxCurr
    rw [h0, mul_zero, div_zero] at hB
    have hcoco := hSmooth.cocoercive_bregman hxCurr hxPrev
    rw [hB] at hcoco
    have hsq : ‖gradf (xTilde t) - gradf (xTilde (t - 1))‖ ^ 2 ≤ 0 := by
      have hpos : 0 < 2 * Lf := mul_pos zero_lt_two hSmooth.pos
      nlinarith [(div_le_iff₀ hpos).1 hcoco]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- Young's inequality tailored to smooth primal-dual `Δ_t` estimation (`t ≥ 1`), automatically
handling `localSmoothEst f gradf xTilde t = 0`. -/
theorem mul_norm_grad_sub_sub_div_localSmoothEst_le
    {X : Set E} {Lf : ℝ} {f : E → ℝ} {gradf : E → E}
    (hSmooth : IsSmoothConvexOn X Lf f gradf) {xTilde : ℕ → E} {t : ℕ} (ht : 1 ≤ t)
    (hxPrev : xTilde (t - 1) ∈ X) (hxCurr : xTilde t ∈ X)
    {η τTilde : ℝ} (hη : 0 ≤ η) (hτ : 0 < τTilde) (u : E) :
    η * ‖gradf (xTilde t) - gradf (xTilde (t - 1))‖ * ‖u‖ -
        (η * τTilde / (2 * localSmoothEst f gradf xTilde t)) *
          ‖gradf (xTilde t) - gradf (xTilde (t - 1))‖ ^ 2 ≤
      (η * localSmoothEst f gradf xTilde t / (2 * τTilde)) * ‖u‖ ^ 2 := by
  set L := localSmoothEst f gradf xTilde t
  set g := ‖gradf (xTilde t) - gradf (xTilde (t - 1))‖
  have hL_nn : 0 ≤ L := localSmoothEst_nonneg hSmooth hxPrev hxCurr
  rcases hL_nn.eq_or_lt with hL0 | hL_pos
  · have hg0 : g = 0 := by
      dsimp only [g]
      rw [grad_eq_of_localSmoothEst_eq_zero hSmooth ht hxPrev hxCurr hL0.symm, sub_self, norm_zero]
    simp [← hL0, hg0]
  · have hsq : 0 ≤ η / (2 * L * τTilde) * (τTilde * g - L * ‖u‖) ^ 2 := by positivity
    have hid : (η * L / (2 * τTilde)) * ‖u‖ ^ 2 -
        (η * g * ‖u‖ - (η * τTilde / (2 * L)) * g ^ 2) =
        η / (2 * L * τTilde) * (τTilde * g - L * ‖u‖) ^ 2 := by
      field_simp [hL_pos.ne', hτ.ne']; ring
    linarith

end SmoothConvex

end LocalEstimators


end Papers.arxiv_2410_01979
