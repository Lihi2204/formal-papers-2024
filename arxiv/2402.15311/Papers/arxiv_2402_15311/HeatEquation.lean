module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.TorusLift
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Pseudo-Periodic Heat Equation, Regularity, Comparison Principle, and Twisted Basins

Formalizes the pseudo-periodic Cauchy problem for the Euclidean heat equation
$$\partial_t u(t, x) = \frac{\kappa_2}{2d} \Delta u(t, x), \qquad u(0, x) = u_0(x),$$
local and global $C^{2,\alpha}$ regularity of pseudo-periodic lifts, uniform-in-time spatial
$C^1$, $C^2$, and $C^{2,\alpha}$ bounds, the periodic parabolic comparison principle and classical
uniqueness on $[0, T]$, stationary continuous twisted states and harmonic equilibrium
classification, and the $L^\infty$ domains of attraction of continuous twisted states.

## Main declarations

- `IsC2HolderLoc`, `isC2HolderLoc_iff`: local $C^{2,\alpha}$ regularity on $\mathbb{R}^d$ with
  explicit $0 \le \alpha$ guard, `[Nontrivial]` witnesses, equivalences for pseudo-periodic lifts
  on `torusBoxEnlarged d` and $\mathbb{R}^d$, and bridge to `TauCeti.CkHolderSpace`.
- `windingOf`, `heatSol`: canonical winding-number extraction and explicit Cauchy-potential
  solution of the pseudo-periodic heat equation, with continuity, pseudo-periodic invariance,
  shift invariance, mean conservation on $\Lambda_d$, classical PDE satisfaction, and
  uniform-in-time $C^1$, $C^2$, and $C^{2,\alpha}$ bounds.
- `heat_comparison_principle_on_Icc`, `eq_heatSol_on_Icc`: periodic parabolic comparison principle
  and uniqueness of pseudo-periodic classical solutions on $[0, T]$.
- `heatSol_linearTilt_add_const`, `heatSol_twistedStateLift`,
  `eq_linearTilt_add_const_of_laplacian_eq_zero`: stationary continuous twisted states and
  classification of pseudo-periodic harmonic equilibria.
- `InTwistedBasinLift`, `InTwistedBasinCircle`, `InTwistedBasinLift.inTwistedBasinCircle`:
  $L^\infty$ domains of attraction of continuous twisted states on $\mathbb{R}^d$ and
  $\mathbb{T}^d$, with non-equilibrium positive and negative witnesses.

## Source correspondence (`main_black.tex`)

- Lines 352--367: `heatSol`, `hasDerivAt_heatSol`,
  `hasDerivWithinAt_heatSol`, `heatSol_twistedStateLift`,
  `eq_linearTilt_add_const_of_laplacian_eq_zero`.
- Lines 415--431: `windingOf`, `heatSol_add_const`,
  `setIntegral_torusBox_heatSol`.
- Lines 469--503: `InTwistedBasinLift`,
  `InTwistedBasinCircle`, `InTwistedBasinLift.inTwistedBasinCircle`.
- Lines 838--854, 903--924:
  `IsC2HolderLoc`, `exists_holderWith_iteratedFDeriv_two_heatSol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal NNReal

namespace Papers.arxiv_2402_15311
/-! ### Local and pseudo-periodic $C^{2,\alpha}$ regularity (`IsC2HolderLoc`) -/
section C2HolderRegularity
variable {d : ℕ}

/-- Local $C^{2,\alpha}$ regularity on $\mathbb{R}^d$: $0 \le \alpha$, $v \in C^2(\mathbb{R}^d)$,
and the second iterated Fréchet derivative of $v$ is $\alpha$-Hölder on every compact set. -/
def IsC2HolderLoc (α : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ α ∧ ContDiff ℝ 2 v ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (iteratedFDeriv ℝ 2 v) K

theorem isC2HolderLoc_def (α : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsC2HolderLoc α v ↔ 0 ≤ α ∧ ContDiff ℝ 2 v ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (iteratedFDeriv ℝ 2 v) K := Iff.rfl

@[simp, grind =] theorem isC2HolderLoc_iff {α : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsC2HolderLoc α v ↔ 0 ≤ α ∧ ContDiff ℝ 2 v ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (iteratedFDeriv ℝ 2 v) K := Iff.rfl

namespace IsC2HolderLoc
variable {α : ℝ} {v w : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Nonnegativity of the Hölder exponent $\alpha$ from `IsC2HolderLoc α v`. -/
theorem nonneg (hv : IsC2HolderLoc α v) : 0 ≤ α := hv.1

/-- Global $C^2$ smoothness from `IsC2HolderLoc α v`. -/
theorem contDiff (hv : IsC2HolderLoc α v) : ContDiff ℝ 2 v := hv.2.1

/-- Compact-set $\alpha$-Hölder bound on `iteratedFDeriv ℝ 2 v` from `IsC2HolderLoc α v`. -/
theorem holderOnWith (hv : IsC2HolderLoc α v) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) : ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (iteratedFDeriv ℝ 2 v) K :=
  hv.2.2 K hK

private lemma iteratedFDeriv_two_add (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    iteratedFDeriv ℝ 2 (v + w) = iteratedFDeriv ℝ 2 v + iteratedFDeriv ℝ 2 w := by
  funext x
  have h1 := hv.differentiable (by norm_num)
  have h2 := hw.differentiable (by norm_num)
  have hf1 := (hv.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hf2 := (hw.fderiv_right (by norm_num)).differentiable one_ne_zero x
  apply (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
  rw [Pi.add_apply, map_add, TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
  have hfd : fderiv ℝ (v + w) = fderiv ℝ v + fderiv ℝ w := funext fun y ↦ fderiv_add (h1 y) (h2 y)
  rw [hfd]; exact fderiv_add hf1 hf2

private lemma iteratedFDeriv_two_const_smul (hv : ContDiff ℝ 2 v) (c : ℝ) :
    iteratedFDeriv ℝ 2 (c • v) = c • iteratedFDeriv ℝ 2 v := by
  funext x
  apply (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
  rw [Pi.smul_apply, map_smul, TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
  have hfd : fderiv ℝ (c • v) = c • fderiv ℝ v :=
    funext fun y ↦ fderiv_const_smul (hv.differentiable (by norm_num) y) c
  rw [hfd]; exact fderiv_const_smul ((hv.fderiv_right (by norm_num)).differentiable one_ne_zero x) c

private lemma iteratedFDeriv_two_sub (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    iteratedFDeriv ℝ 2 (v - w) = iteratedFDeriv ℝ 2 v - iteratedFDeriv ℝ 2 w := by
  funext x
  have h1 := hv.differentiable (by norm_num)
  have h2 := hw.differentiable (by norm_num)
  have hf1 := (hv.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hf2 := (hw.fderiv_right (by norm_num)).differentiable one_ne_zero x
  apply (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
  rw [Pi.sub_apply, map_sub, TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
  have hfd : fderiv ℝ (v - w) = fderiv ℝ v - fderiv ℝ w := funext fun y ↦ fderiv_sub (h1 y) (h2 y)
  rw [hfd]; exact fderiv_sub hf1 hf2

/-- Sum closure for `IsC2HolderLoc`. -/
theorem add (hv : IsC2HolderLoc α v) (hw : IsC2HolderLoc α w) : IsC2HolderLoc α (v + w) := by
  refine ⟨hv.nonneg, hv.contDiff.add hw.contDiff, fun K hK ↦ ?_⟩
  rcases hv.holderOnWith hK with ⟨Cv, hCv⟩; rcases hw.holderOnWith hK with ⟨Cw, hCw⟩
  refine ⟨Cv + Cw, ?_⟩; rw [iteratedFDeriv_two_add hv.contDiff hw.contDiff]; exact hCv.add hCw

/-- Scalar multiplication closure for `IsC2HolderLoc`. -/
theorem const_smul (hv : IsC2HolderLoc α v) (c : ℝ) : IsC2HolderLoc α (c • v) := by
  refine ⟨hv.nonneg, hv.contDiff.const_smul c, fun K hK ↦ ?_⟩
  rcases hv.holderOnWith hK with ⟨Cv, hCv⟩
  refine ⟨‖c‖₊ * Cv, ?_⟩; rw [iteratedFDeriv_two_const_smul hv.contDiff c]
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hCv.dist_le hx hy) (norm_nonneg c)

/-- Negation closure for `IsC2HolderLoc`. -/
theorem neg (hv : IsC2HolderLoc α v) : IsC2HolderLoc α (-v) := by
  simpa using hv.const_smul (-1 : ℝ)

/-- Difference closure for `IsC2HolderLoc`. -/
theorem sub (hv : IsC2HolderLoc α v) (hw : IsC2HolderLoc α w) : IsC2HolderLoc α (v - w) := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg
end IsC2HolderLoc

private lemma iteratedFDeriv_two_linearTilt (k : Fin d → ℤ) :
    iteratedFDeriv ℝ 2 (linearTilt k) = 0 := by
  funext x
  apply (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
  rw [TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, fderiv_fderiv_linearTilt,
    Pi.zero_apply, map_zero]

/-- Constant functions belong to `IsC2HolderLoc α` for every $\alpha \ge 0$. -/
theorem isC2HolderLoc_const {α : ℝ} (hα : 0 ≤ α) (c : ℝ) :
    IsC2HolderLoc α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨hα, contDiff_const, fun K _ ↦ ⟨0, ?_⟩⟩
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  simp [iteratedFDeriv_const_of_ne (n := 2) (by norm_num)]

/-- Linear tilts belong to `IsC2HolderLoc α` for every $\alpha \ge 0$. -/
theorem isC2HolderLoc_linearTilt {α : ℝ} (hα : 0 ≤ α) (k : Fin d → ℤ) :
    IsC2HolderLoc α (linearTilt k) := by
  refine ⟨hα, contDiff_linearTilt k 2, fun K _ ↦ ⟨0, ?_⟩⟩
  rw [iteratedFDeriv_two_linearTilt]
  exact HolderOnWith.of_dist_le fun x _ y _ ↦ by simp

/-- Lifts of continuous twisted states belong to `IsC2HolderLoc α` for every $\alpha \ge 0$. -/
theorem isC2HolderLoc_twistedStateLift {α : ℝ} (hα : 0 ≤ α) (k : ℤ) (ℓ : Fin d) :
    IsC2HolderLoc α (twistedStateLift k ℓ) := by
  rw [twistedStateLift_eq_linearTilt]; exact isC2HolderLoc_linearTilt hα (Pi.single ℓ k)

/-- Every $C^3$ function on $\mathbb{R}^d$ belongs to `IsC2HolderLoc α` for $0 \le \alpha \le 1$. -/
theorem IsC2HolderLoc.of_contDiff {α : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 3 v) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : IsC2HolderLoc α v := by
  refine ⟨hα₀, hv.of_le (by norm_num), fun K hK ↦ ?_⟩
  rcases hK.isBounded.subset_ball 0 with ⟨R, hKR⟩
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hcb_comp := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R'
  have hcb_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R').Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR'_pos.le⟩
  have hc2 : Continuous (fun x ↦ ‖iteratedFDeriv ℝ 2 v x‖) :=
    (hv.continuous_iteratedFDeriv (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).norm
  have hc3 : Continuous (fun x ↦ ‖iteratedFDeriv ℝ 3 v x‖) :=
    (hv.continuous_iteratedFDeriv (le_rfl : (3 : WithTop ℕ∞) ≤ 3)).norm
  rcases hcb_comp.exists_isMaxOn hcb_ne hc2.continuousOn with ⟨x₂, _, hx₂⟩
  rcases hcb_comp.exists_isMaxOn hcb_ne hc3.continuousOn with ⟨x₃, _, hx₃⟩
  let M : ℝ≥0 := ‖iteratedFDeriv ℝ 2 v x₂‖₊
  let L : ℝ≥0 := ‖iteratedFDeriv ℝ 3 v x₃‖₊
  have hα_nn : α.toNNReal ≤ 1 := by rw [Real.toNNReal_le_one]; exact hα₁
  have hball := hv.contDiffOn.holderOnWith_iteratedFDeriv_of_lt Metric.isOpen_ball
    (convex_ball 0 R') (by norm_num : 2 < 3) hα_nn (M := M) (L := L)
    (fun x hx ↦ hx₂ (Metric.ball_subset_closedBall hx))
    (fun x hx ↦ hx₃ (Metric.ball_subset_closedBall hx))
  exact ⟨L + 2 * M, hball.mono (hKR.trans (Metric.ball_subset_ball (le_max_left R 1)))⟩

/-- Coordinate sine $x \mapsto \sin(x_\ell)$ belongs to `IsC2HolderLoc α` for
$0 \le \alpha \le 1$. -/
theorem isC2HolderLoc_sin_coord {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (ℓ : Fin d) :
    IsC2HolderLoc α (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (x ℓ)) :=
  IsC2HolderLoc.of_contDiff
    (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff) hα₀ hα₁

/-! #### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 1)` -/

/-- Non-vacuity witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 1)`: $x \mapsto \sin(x_0)$
satisfies `IsC2HolderLoc (1 / 2)`. -/
theorem exists_isC2HolderLoc_fin_one :
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, IsC2HolderLoc (1 / 2) v :=
  ⟨fun x ↦ Real.sin (x 0), isC2HolderLoc_sin_coord (by norm_num) (by norm_num) 0⟩

/-- Negative witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 1)`: $x \mapsto |x_0|$ is not in
`IsC2HolderLoc α` for any $\alpha \in \mathbb{R}$. -/
theorem not_isC2HolderLoc_abs_coord_fin_one (α : ℝ) :
    ¬ IsC2HolderLoc α (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) := by
  intro hv
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    have heq : (fun t : ℝ ↦ |t|) =
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) ∘
          fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by ext t; simp
    rw [heq]
    exact (hv.contDiff.differentiable (by norm_num) _).comp 0 (differentiableAt_id.smul_const _)
  have hd := hdiff.hasDerivAt
  have hleft : Tendsto (fun t : ℝ ↦ t⁻¹ * (|0 + t| - |0|)) (𝓝[<] 0) (𝓝 (-1)) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ by
      simp [abs_of_neg ht, inv_mul_cancel₀ ht.ne]
  have hright : Tendsto (fun t : ℝ ↦ t⁻¹ * (|0 + t| - |0|)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      simp [abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  have hl_eq : deriv (fun t : ℝ ↦ |t|) 0 = -1 :=
    tendsto_nhds_unique (by simpa [smul_eq_mul] using hd.tendsto_slope_zero_left) hleft
  have hr_eq : deriv (fun t : ℝ ↦ |t|) 0 = 1 :=
    tendsto_nhds_unique (by simpa [smul_eq_mul] using hd.tendsto_slope_zero_right) hright
  linarith

/-- Non-tautology witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 1)` for `IsC2HolderLoc`. -/
theorem exists_not_isC2HolderLoc_fin_one (α : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, ¬ IsC2HolderLoc α v :=
  ⟨fun x ↦ |x 0|, not_isC2HolderLoc_abs_coord_fin_one α⟩

/-! #### Global and enlarged-box equivalences for pseudo-periodic $C^{2,\alpha}$ functions -/

/-- Equivalence between global `HolderWith` bounds on the curried second Fréchet derivative and on
`iteratedFDeriv ℝ 2`. -/
theorem holderWith_fderiv_fderiv_iff_iteratedFDeriv_two {C r : ℝ≥0}
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    HolderWith C r (fderiv ℝ (fderiv ℝ v)) ↔ HolderWith C r (iteratedFDeriv ℝ 2 v) := by
  rw [← holderOnWith_univ, ← holderOnWith_univ,
    TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]

namespace IsPseudoPeriodicWith

variable {v : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}

/-- The second iterated Fréchet derivative of a pseudo-periodic function is invariant under
lattice shifts `periodShift m`. -/
theorem iteratedFDeriv_two_periodic (hv_per : IsPseudoPeriodicWith v k)
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    iteratedFDeriv ℝ 2 v (x + periodShift m) = iteratedFDeriv ℝ 2 v x := by
  apply (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
  rw [TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, hv_per.second_fderiv_periodic]

/-- The second iterated Fréchet derivative of a pseudo-periodic function agrees with its evaluation
at `torusMod x`. -/
theorem iteratedFDeriv_two_torusMod (hv_per : IsPseudoPeriodicWith v k)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 v (torusMod x) = iteratedFDeriv ℝ 2 v x := by
  rcases torusMod_sub_eq_period x with ⟨m, hm⟩
  have hx : x = torusMod x + periodShift m := by rw [← hm, add_sub_cancel]
  conv_rhs => rw [hx, hv_per.iteratedFDeriv_two_periodic]

/-- The first Fréchet derivative of a pseudo-periodic function agrees with its evaluation at
`torusMod x`. -/
theorem fderiv_torusMod (hv_per : IsPseudoPeriodicWith v k) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ v (torusMod x) = fderiv ℝ v x := by
  rcases torusMod_sub_eq_period x with ⟨m, hm⟩
  have hx : x = torusMod x + periodShift m := by rw [← hm, add_sub_cancel]
  conv_rhs => rw [hx, hv_per.fderiv_periodic]

/-- Every $C^1$ pseudo-periodic function has globally bounded Fréchet derivative on
$\mathbb{R}^d$. -/
theorem exists_norm_fderiv_le (hv_per : IsPseudoPeriodicWith v k) (hv : ContDiff ℝ 1 v) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ v x‖ ≤ M₁ := by
  have hcont : Continuous (fun x ↦ ‖fderiv ℝ v x‖) := (hv.continuous_fderiv one_ne_zero).norm
  rcases (isCompact_torusBox d).exists_isMaxOn (torusBox_nonempty d) hcont.continuousOn with
    ⟨x₀, _, hx₀⟩
  refine ⟨‖fderiv ℝ v x₀‖, norm_nonneg _, fun x ↦ ?_⟩
  rw [← hv_per.fderiv_torusMod x]; exact hx₀ (torusMod_mem_torusBox x)

/-- Every $C^2$ pseudo-periodic function has globally bounded second iterated Fréchet derivative on
$\mathbb{R}^d$. -/
theorem exists_norm_iteratedFDeriv_two_le (hv_per : IsPseudoPeriodicWith v k)
    (hv : ContDiff ℝ 2 v) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 2 v x‖ ≤ M₂ := by
  have hcont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ 2 v x‖) :=
    (hv.continuous_iteratedFDeriv (by norm_num)).norm
  rcases (isCompact_torusBox d).exists_isMaxOn (torusBox_nonempty d) hcont.continuousOn with
    ⟨x₀, _, hx₀⟩
  refine ⟨‖iteratedFDeriv ℝ 2 v x₀‖, norm_nonneg _, fun x ↦ ?_⟩
  rw [← hv_per.iteratedFDeriv_two_torusMod x]; exact hx₀ (torusMod_mem_torusBox x)

private lemma holderWith_of_holderOnWith_torusBoxEnlarged (hv_per : IsPseudoPeriodicWith v k)
    (hv_cd : ContDiff ℝ 2 v) {r C₀ : ℝ≥0}
    (hHon : HolderOnWith C₀ r (iteratedFDeriv ℝ 2 v) (torusBoxEnlarged d)) :
    ∃ C : ℝ≥0, HolderWith C r (iteratedFDeriv ℝ 2 v) := by
  rcases hv_per.exists_norm_iteratedFDeriv_two_le hv_cd with ⟨M₂, hM₂_nn, hM₂⟩
  let B : ℝ≥0 := ⟨M₂, hM₂_nn⟩
  have hB_coe : (B : ℝ) = M₂ := rfl
  have hnear : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), dist x y < (1 : ℝ≥0) →
        dist (iteratedFDeriv ℝ 2 v x) (iteratedFDeriv ℝ 2 v y) ≤ C₀ * dist x y ^ (r : ℝ) := by
    intro x _ y _ hxy
    rcases torusMod_sub_eq_period x with ⟨m, hm⟩
    have hx' : x + periodShift (-m) = torusMod x := by
      rw [periodShift_neg, ← sub_eq_add_neg, ← hm, sub_sub_cancel]
    let y' := y + periodShift (-m)
    have hy'_mem : y' ∈ torusBoxEnlarged d := by
      rw [mem_torusBoxEnlarged_iff]; intro i
      have hbox := (mem_torusBox_iff.mp (torusMod_mem_torusBox x)) i
      have hdiff_eq : y' - torusMod x = y - x := by rw [← hx']; simp [y']
      have hcoord : |y' i - torusMod x i| < 1 := by
        have hc := PiLp.norm_apply_le (y' - torusMod x) i
        rw [PiLp.sub_apply, Real.norm_eq_abs, hdiff_eq, ← dist_eq_norm, dist_comm] at hc
        exact hc.trans_lt hxy
      rw [abs_lt] at hcoord
      exact ⟨by linarith [hbox.1, hcoord.1], by linarith [hbox.2, hcoord.2]⟩
    have hdist_eq : dist (torusMod x) y' = dist x y := by
      rw [← hx', dist_eq_norm, dist_eq_norm]; congr 1; simp [y']
    have h1 := hv_per.iteratedFDeriv_two_periodic x (-m); rw [hx'] at h1
    have h2 := hv_per.iteratedFDeriv_two_periodic y (-m)
    rw [← h1, ← h2, ← hdist_eq]
    exact hHon.dist_le (torusBox_subset_enlarged d (torusMod_mem_torusBox x)) hy'_mem
  have hdiam : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        dist (iteratedFDeriv ℝ 2 v x) (iteratedFDeriv ℝ 2 v y) ≤ (2 * B : ℝ≥0) := by
    intro x _ y _; rw [dist_eq_norm]; refine (norm_sub_le _ _).trans ?_
    rw [NNReal.coe_mul, NNReal.coe_two, hB_coe]; linarith [hM₂ x, hM₂ y]
  refine ⟨C₀ + (2 * B) * (1 : ℝ≥0) ^ (-(r : ℝ)), ?_⟩
  rw [← holderOnWith_univ]; exact HolderOnWith.of_dist_lt_of_dist_le one_pos hnear hdiam

/-- For a pseudo-periodic function $v$ and $\alpha \ge 0$, `IsC2HolderLoc α v` is equivalent to
$v \in C^2(\mathbb{R}^d)$ together with an $\alpha$-Hölder bound on `iteratedFDeriv ℝ 2 v` over the
enlarged fundamental box $\Lambda'_d = [-1, 2\pi+1]^d$. -/
theorem isC2HolderLoc_iff_torusBoxEnlarged (hv_per : IsPseudoPeriodicWith v k) {α : ℝ}
    (hα : 0 ≤ α) :
    IsC2HolderLoc α v ↔
      ContDiff ℝ 2 v ∧
        ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (iteratedFDeriv ℝ 2 v) (torusBoxEnlarged d) := by
  refine ⟨fun hv ↦ ⟨hv.contDiff, hv.holderOnWith (isCompact_torusBoxEnlarged d)⟩, ?_⟩
  rintro ⟨hv_cd, C₀, hHon⟩
  rcases hv_per.holderWith_of_holderOnWith_torusBoxEnlarged hv_cd hHon with ⟨C, hC⟩
  exact ⟨hα, hv_cd, fun K _ ↦ ⟨C, hC.holderOnWith K⟩⟩

/-- For a pseudo-periodic function $v$ and $\alpha \ge 0$, `IsC2HolderLoc α v` is equivalent to
$v \in C^2(\mathbb{R}^d)$ together with a global `HolderWith` bound on `iteratedFDeriv ℝ 2 v` over
$\mathbb{R}^d$. -/
theorem isC2HolderLoc_iff_holderWith (hv_per : IsPseudoPeriodicWith v k) {α : ℝ} (hα : 0 ≤ α) :
    IsC2HolderLoc α v ↔
      ContDiff ℝ 2 v ∧ ∃ C : ℝ≥0, HolderWith C α.toNNReal (iteratedFDeriv ℝ 2 v) := by
  refine ⟨fun hv ↦ ?_, fun ⟨hv_cd, C, hC⟩ ↦ ⟨hα, hv_cd, fun K _ ↦ ⟨C, hC.holderOnWith K⟩⟩⟩
  rcases (hv_per.isC2HolderLoc_iff_torusBoxEnlarged hα).mp hv with ⟨hv_cd, C₀, hHon⟩
  exact ⟨hv_cd, hv_per.holderWith_of_holderOnWith_torusBoxEnlarged hv_cd hHon⟩

/-- For a pseudo-periodic function $v$ and $\alpha \ge 0$, `IsC2HolderLoc α v` is equivalent to
$v \in C^2(\mathbb{R}^d)$ together with a global `HolderWith` bound on the curried second Fréchet
derivative `fderiv ℝ (fderiv ℝ v)`. -/
theorem isC2HolderLoc_iff_holderWith_fderiv_fderiv (hv_per : IsPseudoPeriodicWith v k) {α : ℝ}
    (hα : 0 ≤ α) :
    IsC2HolderLoc α v ↔
      ContDiff ℝ 2 v ∧ ∃ C : ℝ≥0, HolderWith C α.toNNReal (fderiv ℝ (fderiv ℝ v)) := by
  rw [hv_per.isC2HolderLoc_iff_holderWith hα]
  exact and_congr_right'
    (exists_congr fun C ↦ (holderWith_fderiv_fderiv_iff_iteratedFDeriv_two v).symm)

private lemma iteratedFDeriv_two_sub_linearTilt (hv_cd : ContDiff ℝ 2 v) (k : Fin d → ℤ) :
    iteratedFDeriv ℝ 2 (v - linearTilt k) = iteratedFDeriv ℝ 2 v := by
  rw [IsC2HolderLoc.iteratedFDeriv_two_sub hv_cd (contDiff_linearTilt k 2),
    iteratedFDeriv_two_linearTilt, sub_zero]

/-- All iterated derivatives up to order $2$ of the periodic untilted part `v - linearTilt k` are
globally bounded when $v \in C^2(\mathbb{R}^d)$ is pseudo-periodic with winding vector $k$. -/
theorem exists_norm_iteratedFDeriv_sub_linearTilt_le (hv_per : IsPseudoPeriodicWith v k)
    (hv_cd : ContDiff ℝ 2 v) :
    ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (v - linearTilt k) x‖ ≤ C := by
  let g := v - linearTilt k
  have hg_per : IsPeriodicTorus g := hv_per.sub_linearTilt_isPeriodicTorus
  have hg_cd : ContDiff ℝ 2 g := hv_cd.sub (contDiff_linearTilt k 2)
  intro i hi
  interval_cases i
  · rcases hg_per.bdd_of_continuous hg_cd.continuous with ⟨M₀, hM₀⟩
    exact ⟨M₀, fun x ↦ by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hM₀ x⟩
  · rcases IsPseudoPeriodicWith.exists_norm_fderiv_le hg_per (hg_cd.of_le one_le_two) with
      ⟨M₁, _, hM₁⟩
    exact ⟨M₁, fun x ↦ by rw [norm_iteratedFDeriv_one]; exact hM₁ x⟩
  · rcases IsPseudoPeriodicWith.exists_norm_iteratedFDeriv_two_le hg_per hg_cd with ⟨M₂, _, hM₂⟩
    exact ⟨M₂, hM₂⟩

/-- Canonical lift of the periodic untilted component `v - linearTilt k` of a pseudo-periodic
`IsC2HolderLoc α` function into `TauCeti.CkHolderSpace 2 α.toNNReal`. -/
noncomputable def subLinearTiltCkHolder (hv_per : IsPseudoPeriodicWith v k) {α : ℝ}
    (hv : IsC2HolderLoc α v) :
    TauCeti.CkHolderSpace 2 α.toNNReal (EuclideanSpace ℝ (Fin d)) ℝ :=
  TauCeti.CkHolderSpace.ofContDiff (v - linearTilt k)
    (hv.contDiff.sub (contDiff_linearTilt k 2))
    (IsPseudoPeriodicWith.exists_norm_iteratedFDeriv_sub_linearTilt_le hv_per hv.contDiff)
    (by
      rw [iteratedFDeriv_two_sub_linearTilt hv.contDiff k]
      exact ((hv_per.isC2HolderLoc_iff_holderWith hv.nonneg).mp hv).2)

theorem subLinearTiltCkHolder_def (hv_per : IsPseudoPeriodicWith v k) {α : ℝ}
    (hv : IsC2HolderLoc α v) :
    hv_per.subLinearTiltCkHolder hv =
      TauCeti.CkHolderSpace.ofContDiff (v - linearTilt k)
        (hv.contDiff.sub (contDiff_linearTilt k 2))
        (IsPseudoPeriodicWith.exists_norm_iteratedFDeriv_sub_linearTilt_le hv_per hv.contDiff)
        (by
          rw [iteratedFDeriv_two_sub_linearTilt hv.contDiff k]
          exact ((hv_per.isC2HolderLoc_iff_holderWith hv.nonneg).mp hv).2) := rfl

@[simp, grind =]
theorem coe_subLinearTiltCkHolder (hv_per : IsPseudoPeriodicWith v k) {α : ℝ}
    (hv : IsC2HolderLoc α v) :
    ⇑(hv_per.subLinearTiltCkHolder hv) = v - linearTilt k :=
  TauCeti.CkHolderSpace.coe_ofContDiff _ _ _ _

/-- Bridge to `TauCeti.CkHolderSpace 2 α.toNNReal`: for a pseudo-periodic function $v$ with
winding vector $k$ and $\alpha \ge 0$, `IsC2HolderLoc α v` holds if and only if the periodic
untilted part `v - linearTilt k` belongs to `TauCeti.CkHolderSpace 2 α.toNNReal`. -/
theorem isC2HolderLoc_iff_exists_ckHolderSpace (hv_per : IsPseudoPeriodicWith v k) {α : ℝ}
    (hα : 0 ≤ α) :
    IsC2HolderLoc α v ↔
      ∃ F : TauCeti.CkHolderSpace 2 α.toNNReal (EuclideanSpace ℝ (Fin d)) ℝ,
        ⇑F = v - linearTilt k := by
  refine ⟨fun hv ↦ ⟨hv_per.subLinearTiltCkHolder hv, hv_per.coe_subLinearTiltCkHolder hv⟩, ?_⟩
  rintro ⟨F, hF⟩
  have hv_eq : v = ⇑F + linearTilt k := by
    ext x; have hx := congr_fun hF x; simp only [Pi.sub_apply] at hx; simp [hx]
  have hv_cd : ContDiff ℝ 2 v := by
    rw [hv_eq]; exact F.contDiff.add (contDiff_linearTilt k 2)
  rw [hv_per.isC2HolderLoc_iff_holderWith hα]; refine ⟨hv_cd, ?_⟩
  rw [← iteratedFDeriv_two_sub_linearTilt hv_cd k, ← hF]; exact F.memHolder_iteratedFDeriv

end IsPseudoPeriodicWith

end C2HolderRegularity

/-! ### Pseudo-periodic heat equation solution (`windingOf`, `heatSol`) -/

section HeatSolution

variable {d : ℕ}

/-- Canonical winding-number extraction for $u_0 : \mathbb{R}^d \to \mathbb{R}$, rounding
$(u_0(2\pi \vec e_\ell) - u_0(0)) / (2\pi)$ to the nearest integer. -/
noncomputable def windingOf (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Fin d → ℤ :=
  fun ℓ ↦ round ((u₀ (basisPeriod ℓ) - u₀ 0) / (2 * Real.pi))
theorem windingOf_def (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    windingOf u₀ = fun ℓ ↦ round ((u₀ (basisPeriod ℓ) - u₀ 0) / (2 * Real.pi)) := rfl
@[simp, grind =] theorem windingOf_apply (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ : Fin d) :
    windingOf u₀ ℓ = round ((u₀ (basisPeriod ℓ) - u₀ 0) / (2 * Real.pi)) := rfl

/-- For any function $u_0$ satisfying `IsPseudoPeriodicWith u₀ k`, `windingOf u₀` recovers `k`. -/
theorem IsPseudoPeriodicWith.windingOf_eq {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀ : IsPseudoPeriodicWith u₀ k) : windingOf u₀ = k := by
  ext ℓ; rw [windingOf_apply, basisPeriod_def, hu₀.winding_eq_at_zero ℓ, round_intCast]

/-- Shifting a function by an additive constant leaves `windingOf` unchanged. -/
@[simp] theorem windingOf_add_const (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    windingOf (fun x ↦ u₀ x + c) = windingOf u₀ := by ext ℓ; simp [windingOf_apply]

/-- Solution of the pseudo-periodic heat equation
$\partial_t u = \frac{\kappa_2}{2d}\Delta u$ on $\mathbb{R}^d$ with initial datum $u_0$, defined
by subtracting `linearTilt (windingOf u₀)`, evolving by `TauCeti.heatCauchyPotential` at rescaled
time $\frac{\kappa_2}{2d} t$, and adding back `linearTilt (windingOf u₀)`. -/
noncomputable def heatSol (κ₂ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.heatCauchyPotential (u₀ - linearTilt (windingOf u₀)) ((κ₂ / (2 * (d : ℝ))) * t) x +
    linearTilt (windingOf u₀) x
theorem heatSol_def (κ₂ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    heatSol κ₂ u₀ t x =
      TauCeti.heatCauchyPotential (u₀ - linearTilt (windingOf u₀)) ((κ₂ / (2 * (d : ℝ))) * t) x +
        linearTilt (windingOf u₀) x := rfl

/-- When `IsPseudoPeriodicWith u₀ k`, `heatSol` decomposes using `linearTilt k`. -/
theorem IsPseudoPeriodicWith.heatSol_eq {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀ : IsPseudoPeriodicWith u₀ k) (κ₂ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    heatSol κ₂ u₀ t x =
      TauCeti.heatCauchyPotential (u₀ - linearTilt k) ((κ₂ / (2 * (d : ℝ))) * t) x +
        linearTilt k x := by rw [heatSol_def, hu₀.windingOf_eq]

/-- At $t = 0$, `heatSol κ₂ u₀ 0 x = u₀ x`. -/
@[simp, grind =] theorem heatSol_zero_apply (κ₂ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : heatSol κ₂ u₀ 0 x = u₀ x := by
  rw [heatSol_def, mul_zero]
  have hz := congr_fun (TauCeti.heatCauchyPotential_zero (u₀ - linearTilt (windingOf u₀))) x
  simp only [Pi.sub_apply] at hz; linarith

/-- Function-level initial condition `heatSol κ₂ u₀ 0 = u₀`. -/
@[simp] theorem heatSol_zero (κ₂ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    heatSol κ₂ u₀ 0 = u₀ := funext (heatSol_zero_apply κ₂ u₀)

/-- For $\kappa_2 \ge 0$ and $t \le 0$, `heatSol κ₂ u₀ t x = u₀ x`. -/
theorem heatSol_of_nonpos {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {t : ℝ} (ht : t ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    heatSol κ₂ u₀ t x = u₀ x := by
  have hts : (κ₂ / (2 * (d : ℝ))) * t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg hκ₂ (by positivity)) ht
  rw [heatSol_def,
    TauCeti.heatCauchyPotential_of_nonpos (u₀ - linearTilt (windingOf u₀)) hts x]
  simp

private lemma bdd_sub_linearTilt_of_continuous {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cont : Continuous u₀) :
    ∃ M₀ : ℝ, ∀ y : EuclideanSpace ℝ (Fin d), ‖(u₀ - linearTilt k) y‖ ≤ M₀ := by
  rcases hu₀_per.sub_linearTilt_isPeriodicTorus.bdd_of_continuous
    (hu₀_cont.sub (continuous_linearTilt k)) with ⟨M₀, hM₀⟩
  exact ⟨M₀, fun y ↦ by rw [Real.norm_eq_abs]; exact hM₀ y⟩

private lemma periodic_deriv_bounds {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) :
    (∃ M₁ : ℝ, ∀ y, ‖fderiv ℝ (u₀ - linearTilt k) y‖ ≤ M₁) ∧
      (∃ M₂ : ℝ, ∀ y, ‖fderiv ℝ (fderiv ℝ (u₀ - linearTilt k)) y‖ ≤ M₂) := by
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 2 g := hu₀_cd.sub (contDiff_linearTilt k 2)
  rcases IsPseudoPeriodicWith.exists_norm_fderiv_le hu₀_per.sub_linearTilt_isPeriodicTorus
    (hg_cd.of_le one_le_two) with ⟨M₁, _, hM₁⟩
  rcases IsPseudoPeriodicWith.exists_norm_iteratedFDeriv_two_le
    hu₀_per.sub_linearTilt_isPeriodicTorus hg_cd with ⟨M₂, _, hM₂⟩
  exact ⟨⟨M₁, hM₁⟩, ⟨M₂, fun y ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hM₂ y⟩⟩

/-- Joint continuity in $(t, x)$ of `heatSol κ₂ u₀` for continuous pseudo-periodic initial data. -/
theorem continuous_uncurry_heatSol {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cont : Continuous u₀) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatSol κ₂ u₀ p.1 p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatSol κ₂ u₀ p.1 p.2) =
      fun p ↦ TauCeti.heatCauchyPotential (u₀ - linearTilt k)
        ((κ₂ / (2 * (d : ℝ))) * p.1) p.2 + linearTilt k p.2 :=
    funext fun p ↦ hu₀_per.heatSol_eq κ₂ p.1 p.2
  rw [heq]
  rcases bdd_sub_linearTilt_of_continuous hu₀_per hu₀_cont with ⟨M₀, hM₀⟩
  have hcauchy := TauCeti.continuous_heatCauchyPotential
    (hu₀_cont.sub (continuous_linearTilt k)) hM₀
  exact (hcauchy.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)).add
    ((continuous_linearTilt k).comp continuous_snd)

/-- Spatial continuity of `heatSol κ₂ u₀ t` at any time $t \in \mathbb{R}$. -/
theorem continuous_heatSol {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cont : Continuous u₀) (t : ℝ) :
    Continuous (heatSol κ₂ u₀ t) :=
  (continuous_uncurry_heatSol hu₀_per hu₀_cont).comp (continuous_const.prodMk continuous_id)

/-- Temporal continuity of `s ↦ heatSol κ₂ u₀ s x` at any point $x \in \mathbb{R}^d$. -/
theorem continuous_heatSol_time {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cont : Continuous u₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : ℝ ↦ heatSol κ₂ u₀ s x) :=
  (continuous_uncurry_heatSol hu₀_per hu₀_cont).comp (continuous_id.prodMk continuous_const)

/-- `heatSol` preserves `IsPseudoPeriodicWith · k` for every $t \in \mathbb{R}$. -/
theorem isPseudoPeriodicWith_heatSol {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (t : ℝ) :
    IsPseudoPeriodicWith (heatSol κ₂ u₀ t) k := by
  have hg_per : IsPeriodicTorus (u₀ - linearTilt k) := hu₀_per.sub_linearTilt_isPeriodicTorus
  have hc_per : IsPeriodicTorus
      (TauCeti.heatCauchyPotential (u₀ - linearTilt k) ((κ₂ / (2 * (d : ℝ))) * t)) := by
    rw [isPeriodicTorus_iff]; intro x ℓ
    rw [TauCeti.heatCauchyPotential_def, TauCeti.heatCauchyPotential_def]
    congr 1; ext y
    have hshift : x + (2 * Real.pi) • EuclideanSpace.single ℓ 1 -
        √(κ₂ / (2 * (d : ℝ)) * t) • y =
        (x - √(κ₂ / (2 * (d : ℝ)) * t) • y) + (2 * Real.pi) • EuclideanSpace.single ℓ 1 := by
      abel
    rw [hshift, isPeriodicTorus_iff.mp hg_per]
  have hfun : heatSol κ₂ u₀ t =
      TauCeti.heatCauchyPotential (u₀ - linearTilt k) ((κ₂ / (2 * (d : ℝ))) * t) + linearTilt k :=
    funext fun x ↦ hu₀_per.heatSol_eq κ₂ t x
  rw [hfun]; exact hc_per.add_linearTilt_isPseudoPeriodicWith k

/-- Shift invariance of `heatSol` under adding a constant $c \in \mathbb{R}$ (`rmk:extension`). -/
theorem heatSol_add_const {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cont : Continuous u₀) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    heatSol κ₂ (fun y ↦ u₀ y + c) t x = heatSol κ₂ u₀ t x + c := by
  have hw := (hu₀_per.add_const c).windingOf_eq
  rw [heatSol_def, hw, hu₀_per.heatSol_eq]
  rcases bdd_sub_linearTilt_of_continuous hu₀_per hu₀_cont with ⟨M₀, hM₀⟩
  have hdecomp : ((fun y ↦ u₀ y + c) - linearTilt k) =
      (u₀ - linearTilt k) + fun _ ↦ c := by ext y; simp [sub_add_eq_add_sub]
  have hconst_potential :
      TauCeti.heatCauchyPotential (fun _ : EuclideanSpace ℝ (Fin d) ↦ c)
        ((κ₂ / (2 * (d : ℝ))) * t) x = c := by
    rw [TauCeti.heatCauchyPotential_def]
    simp only [smul_eq_mul, MeasureTheory.integral_mul_const,
      TauCeti.integral_heatKernel one_pos, one_mul]
  rw [hdecomp, TauCeti.heatCauchyPotential_add (hu₀_cont.sub (continuous_linearTilt k)) hM₀
    continuous_const (fun _ ↦ le_rfl) _ x, hconst_potential]
  ring

/-! #### Periodic box integral translation invariance and mean conservation -/

private lemma integral_Icc_pi_periodic_shift :
    ∀ {n : ℕ} {G : (Fin n → ℝ) → ℝ}, Continuous G →
      (∀ (z : Fin n → ℝ) (i : Fin n), G (Function.update z i (z i + 2 * Real.pi)) = G z) →
      ∀ (a : Fin n → ℝ),
      (∫ z in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), G (z + a)) =
        ∫ z in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), G z := by
  intro n
  induction n with
  | zero =>
    intro G _ _ a
    have hadd : (fun z : Fin 0 → ℝ ↦ G (z + a)) = fun z ↦ G z := by
      ext z; congr 1; exact Subsingleton.elim _ _
    simp_rw [hadd]
  | succ n ih =>
    intro G hG_cont hG_per a
    set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hem : MeasurePreserving e :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
    have he_box : e ⁻¹' Set.Icc (0 : Fin (n + 1) → ℝ) (fun _ ↦ 2 * Real.pi) =
        Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi) :=
      ((Fin.insertNthOrderIso (fun _ : Fin (n + 1) ↦ ℝ) 0).preimage_Icc _ _).trans
        (Set.Icc_prod_eq _ _)
    have he_eq : ∀ p : ℝ × (Fin n → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
      ext j; refine Fin.cases ?_ (fun m ↦ ?_) j <;> simp [e]
    have he_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ e p) := by
      simp_rw [he_eq]
      rw [continuous_pi_iff]; intro j
      refine Fin.cases continuous_fst ?_ j
      intro k; exact (continuous_apply k).comp continuous_snd
    have hpull : ∀ H : (Fin (n + 1) → ℝ) → ℝ, Continuous H →
        (∫ z in Set.Icc (0 : Fin (n + 1) → ℝ) (fun _ ↦ 2 * Real.pi), H z) =
          ∫ s in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫ w in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), H (e (s, w)) := by
      intro H hH
      have hInt : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ H (e p))
          (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi)) :=
        (hH.comp he_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [← hem.map_eq, setIntegral_map_equiv, he_box, Measure.volume_eq_prod]
      exact setIntegral_prod (fun p : ℝ × (Fin n → ℝ) ↦ H (e p)) hInt
    rw [hpull (fun z ↦ G (z + a)) (hG_cont.comp (continuous_id.add continuous_const)),
      hpull G hG_cont]
    let a₀ : ℝ := a 0
    let a' : Fin n → ℝ := fun k ↦ a k.succ
    have hcons_add : ∀ (s : ℝ) (w : Fin n → ℝ),
        e (s, w) + a = e (s + a₀, w + a') := fun s w ↦ by
      rw [he_eq, he_eq]; ext j; refine Fin.cases ?_ ?_ j <;> simp [a₀, a']
    have hinner : ∀ s : ℝ,
        (∫ w in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), G (e (s, w) + a)) =
          ∫ w in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), G (e (s + a₀, w)) := by
      intro s; simp_rw [hcons_add s]
      refine ih (hG_cont.comp (he_cont.comp (continuous_const.prodMk continuous_id)))
        (fun w k ↦ ?_) a'
      change G (e (s + a₀, Function.update w k (w k + 2 * Real.pi))) = G (e (s + a₀, w))
      rw [he_eq, he_eq]
      have hupd : Fin.cons (s + a₀) (Function.update w k (w k + 2 * Real.pi)) =
          Function.update (Fin.cons (s + a₀) w : Fin (n + 1) → ℝ) k.succ
            ((Fin.cons (s + a₀) w : Fin (n + 1) → ℝ) k.succ + 2 * Real.pi) := by
        funext j; cases j using Fin.cases with
        | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        | succ m =>
          by_cases hmk : m = k
          · subst hmk; simp [Function.update_self]
          · simp [Function.update_of_ne (Fin.succ_injective _ |>.ne hmk), Function.update_of_ne hmk]
      rw [hupd, hG_per]
    simp_rw [hinner]
    let F : ℝ → ℝ := fun s ↦
      ∫ w in Set.Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * Real.pi), G (e (s, w))
    have hF_per : Function.Periodic F (2 * Real.pi) := by
      intro s; dsimp only [F]; congr 1; ext w
      rw [he_eq, he_eq]
      have hupd : Fin.cons (s + 2 * Real.pi) w =
          Function.update (Fin.cons s w : Fin (n + 1) → ℝ) 0
            ((Fin.cons s w : Fin (n + 1) → ℝ) 0 + 2 * Real.pi) := by
        funext j; cases j using Fin.cases with
        | zero => simp
        | succ m => simp [Fin.succ_ne_zero]
      rw [hupd, hG_per]
    change (∫ s in Set.Icc 0 (2 * Real.pi), F (s + a₀)) = ∫ s in Set.Icc 0 (2 * Real.pi), F s
    rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_comp_add_right F a₀, zero_add]
    simpa [add_comm] using hF_per.intervalIntegral_add_eq a₀ 0

/-- Translation invariance of the integral over `torusBox d` for continuous $2\pi$-periodic
functions on $\mathbb{R}^d$. -/
theorem IsPeriodicTorus.setIntegral_torusBox_add_right {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_per : IsPeriodicTorus g) (hg_cont : Continuous g) (a : EuclideanSpace ℝ (Fin d)) :
    (∫ x in torusBox d, g (x + a)) = ∫ x in torusBox d, g x := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hem : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin d)
  have he_pre : e ⁻¹' torusBox d = Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi) := by
    ext z; simp only [Set.mem_preimage, mem_torusBox_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  have hpull : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ,
      (∫ x in torusBox d, h x) =
        ∫ z in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi), h (WithLp.toLp 2 z) := fun h ↦ by
    rw [← hem.map_eq, setIntegral_map_equiv, he_pre]; rfl
  rw [hpull (fun x ↦ g (x + a)), hpull g]
  have hadd : ∀ z : Fin d → ℝ, WithLp.toLp 2 z + a = WithLp.toLp 2 (z + WithLp.ofLp a) :=
    fun _ ↦ rfl
  simp_rw [hadd]
  refine integral_Icc_pi_periodic_shift (hg_cont.comp (PiLp.continuous_toLp 2 _)) (fun z i ↦ ?_)
    (WithLp.ofLp a)
  have hupd : (WithLp.toLp 2 (Function.update z i (z i + 2 * Real.pi)) :
      EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 z + (2 * Real.pi) • EuclideanSpace.single i 1 := by
    classical
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  change g (WithLp.toLp 2 (Function.update z i (z i + 2 * Real.pi))) = g (WithLp.toLp 2 z)
  rw [hupd, isPeriodicTorus_iff.mp hg_per]

/-- Conservation of the spatial integral over $\Lambda_d = [0, 2\pi]^d$ under `heatSol` for
continuous pseudo-periodic initial data (`rmk:extension`). -/
theorem setIntegral_torusBox_heatSol {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cont : Continuous u₀) (t : ℝ) :
    (∫ x in torusBox d, heatSol κ₂ u₀ t x) = ∫ x in torusBox d, u₀ x := by
  let g := u₀ - linearTilt k
  have hg_per : IsPeriodicTorus g := hu₀_per.sub_linearTilt_isPeriodicTorus
  have hg_cont : Continuous g := hu₀_cont.sub (continuous_linearTilt k)
  rcases bdd_sub_linearTilt_of_continuous hu₀_per hu₀_cont with ⟨M₀, hM₀⟩
  let τ := (κ₂ / (2 * (d : ℝ))) * t
  have hbox_lt_top : (volume.restrict (torusBox d)) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact (isCompact_torusBox d).measure_lt_top
  have hInt_pot : IntegrableOn (TauCeti.heatCauchyPotential g τ) (torusBox d) :=
    ((TauCeti.continuous_heatCauchyPotential hg_cont hM₀).comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_torusBox d)
  have hInt_tilt : IntegrableOn (linearTilt k) (torusBox d) :=
    (continuous_linearTilt k).continuousOn.integrableOn_compact (isCompact_torusBox d)
  have hInt_g : IntegrableOn g (torusBox d) :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_torusBox d)
  have hpot_eq : (∫ x in torusBox d, TauCeti.heatCauchyPotential g τ x) =
      ∫ x in torusBox d, g x := by
    simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul]
    have hF_int : Integrable
        (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin d)) ↦
          TauCeti.heatKernel 1 y * g (x - √τ • y))
        ((volume.restrict (torusBox d)).prod volume) := by
      have : IsFiniteMeasure (volume.restrict (torusBox d)) := ⟨hbox_lt_top⟩
      have hK : Integrable (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
        TauCeti.integrable_heatKernel one_pos
      have hbound : Integrable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            M₀ * TauCeti.heatKernel 1 p.2)
          ((volume.restrict (torusBox d)).prod volume) := by
        simpa using (integrable_const M₀ : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ M₀)
          (volume.restrict (torusBox d))).mul_prod hK
      have hmeas : Continuous
          (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin d)) ↦
            TauCeti.heatKernel 1 y * g (x - √τ • y)) :=
        ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.comp continuous_snd).mul
          (hg_cont.comp (continuous_fst.sub (continuous_snd.const_smul √τ)))
      refine hbound.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      change |TauCeti.heatKernel 1 p.2 * g (p.1 - √τ • p.2)| ≤ M₀ * TauCeti.heatKernel 1 p.2
      rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos p.2), mul_comm]
      exact mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact hM₀ _)
        (TauCeti.heatKernel_pos one_pos p.2).le
    rw [MeasureTheory.integral_integral_swap hF_int]
    have hswap_y : ∀ y : EuclideanSpace ℝ (Fin d),
        (∫ x in torusBox d, TauCeti.heatKernel 1 y * g (x - √τ • y)) =
          TauCeti.heatKernel 1 y * ∫ x in torusBox d, g x := fun y ↦ by
      rw [MeasureTheory.integral_const_mul]; congr 1
      simpa [sub_eq_add_neg] using hg_per.setIntegral_torusBox_add_right hg_cont (-√τ • y)
    simp_rw [hswap_y, MeasureTheory.integral_mul_const,
      TauCeti.integral_heatKernel one_pos, one_mul]
  have hlhs : (∫ x in torusBox d, heatSol κ₂ u₀ t x) =
      (∫ x in torusBox d, TauCeti.heatCauchyPotential g τ x) +
        ∫ x in torusBox d, linearTilt k x := by
    have hcongr : ∀ x, heatSol κ₂ u₀ t x = TauCeti.heatCauchyPotential g τ x + linearTilt k x :=
      fun x ↦ hu₀_per.heatSol_eq κ₂ t x
    simp_rw [hcongr]; exact MeasureTheory.integral_add hInt_pot hInt_tilt
  have hrhs : (∫ x in torusBox d, u₀ x) =
      (∫ x in torusBox d, g x) + ∫ x in torusBox d, linearTilt k x := by
    have hu₀_eq : ∀ x, u₀ x = g x + linearTilt k x := fun x ↦ by simp [g]
    simp_rw [hu₀_eq]; exact MeasureTheory.integral_add hInt_g hInt_tilt
  rw [hlhs, hpot_eq, hrhs]

/-- Zero-mean preservation on $\Lambda_d = [0, 2\pi]^d$ for `heatSol` (`rmk:extension`). -/
theorem setIntegral_torusBox_heatSol_eq_zero {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cont : Continuous u₀)
    (hmean : ∫ x in torusBox d, u₀ x = 0) (t : ℝ) :
    (∫ x in torusBox d, heatSol κ₂ u₀ t x) = 0 := by
  rw [setIntegral_torusBox_heatSol hu₀_per hu₀_cont t, hmean]

/-! #### Spatial regularity, classical PDE satisfaction, and uniform-in-time bounds -/

private lemma fderiv_heatSol_eq {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 1 u₀) (t : ℝ) :
    fderiv ℝ (heatSol κ₂ u₀ t) =
      fun x ↦ TauCeti.heatCauchyPotential (fderiv ℝ (u₀ - linearTilt k))
        ((κ₂ / (2 * (d : ℝ))) * t) x + fderiv ℝ (linearTilt k) x := by
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 1 g := hu₀_cd.sub (contDiff_linearTilt k 1)
  rcases IsPseudoPeriodicWith.exists_norm_fderiv_le hu₀_per.sub_linearTilt_isPeriodicTorus hg_cd
    with ⟨M₁, _, hM₁⟩
  ext x v
  have hfun : heatSol κ₂ u₀ t =
      TauCeti.heatCauchyPotential g ((κ₂ / (2 * (d : ℝ))) * t) + linearTilt k :=
    funext fun y ↦ hu₀_per.heatSol_eq κ₂ t y
  have hpot_diff : DifferentiableAt ℝ
      (TauCeti.heatCauchyPotential g ((κ₂ / (2 * (d : ℝ))) * t)) x :=
    (TauCeti.hasFDerivAt_heatCauchyPotential
      (fun y ↦ (hg_cd.differentiable one_ne_zero y).hasFDerivAt)
      (hg_cd.continuous_fderiv one_ne_zero) hM₁ _ x).differentiableAt
  have htilt_diff : DifferentiableAt ℝ (linearTilt k) x :=
    (contDiff_linearTilt k 1).differentiable one_ne_zero x
  rw [hfun, fderiv_add hpot_diff htilt_diff, add_apply,
    TauCeti.fderiv_heatCauchyPotential hg_cd hM₁]
  rfl

private lemma fderiv_fderiv_heatSol_eq {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (heatSol κ₂ u₀ t)) =
      TauCeti.heatCauchyPotential (fderiv ℝ (fderiv ℝ (u₀ - linearTilt k)))
        ((κ₂ / (2 * (d : ℝ))) * t) := by
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 2 g := hu₀_cd.sub (contDiff_linearTilt k 2)
  have hg'_cd : ContDiff ℝ 1 (fderiv ℝ g) := hg_cd.fderiv_right (by norm_num)
  rcases (periodic_deriv_bounds hu₀_per hu₀_cd).2 with ⟨M₂, hM₂'⟩
  have hconst_tilt : (fun x ↦ fderiv ℝ (linearTilt k) x) =
      fun _ ↦ ∑ ℓ : Fin d, (k ℓ : ℝ) • EuclideanSpace.proj ℓ := funext (fderiv_linearTilt k)
  rw [fderiv_heatSol_eq hu₀_per (hu₀_cd.of_le one_le_two) t]
  funext x
  have hfun : (fun y ↦ TauCeti.heatCauchyPotential (fderiv ℝ g) ((κ₂ / (2 * (d : ℝ))) * t) y +
      fderiv ℝ (linearTilt k) y) =
      fun y ↦ TauCeti.heatCauchyPotential (fderiv ℝ g) ((κ₂ / (2 * (d : ℝ))) * t) y +
        ∑ ℓ : Fin d, (k ℓ : ℝ) • EuclideanSpace.proj ℓ := by
    ext y v; rw [congr_fun hconst_tilt y]
  rw [hfun, fderiv_add_const, TauCeti.fderiv_heatCauchyPotential hg'_cd hM₂']

private lemma iteratedFDeriv_two_heatSol_eq {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) (t : ℝ) :
    iteratedFDeriv ℝ 2 (heatSol κ₂ u₀ t) =
      fun x ↦ (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
        (TauCeti.heatCauchyPotential (fderiv ℝ (fderiv ℝ (u₀ - linearTilt k)))
          ((κ₂ / (2 * (d : ℝ))) * t) x) := by
  funext x
  apply (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
  rw [TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    LinearIsometryEquiv.apply_symm_apply, fderiv_fderiv_heatSol_eq hu₀_per hu₀_cd t]

/-- Spatial $C^2$ regularity of `heatSol κ₂ u₀ t` for every $t \in \mathbb{R}$ when
$u_0 \in C^2(\mathbb{R}^d)$ is pseudo-periodic. -/
theorem contDiff_heatSol {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) (t : ℝ) :
    ContDiff ℝ 2 (heatSol κ₂ u₀ t) := by
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 2 g := hu₀_cd.sub (contDiff_linearTilt k 2)
  have hg1 : ContDiff ℝ 1 g := hg_cd.of_le one_le_two
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg_cd.fderiv_right (by norm_num)
  rcases periodic_deriv_bounds hu₀_per hu₀_cd with ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂'⟩⟩
  let τ := (κ₂ / (2 * (d : ℝ))) * t
  have hpot_diff1 : Differentiable ℝ (TauCeti.heatCauchyPotential g τ) := fun x ↦
    (TauCeti.hasFDerivAt_heatCauchyPotential
      (fun y ↦ (hg1.differentiable one_ne_zero y).hasFDerivAt)
      (hg1.continuous_fderiv one_ne_zero) hM₁ τ x).differentiableAt
  have hpot_diff2 : Differentiable ℝ (TauCeti.heatCauchyPotential (fderiv ℝ g) τ) := fun x ↦
    (TauCeti.hasFDerivAt_heatCauchyPotential
      (fun y ↦ (hg'.differentiable one_ne_zero y).hasFDerivAt)
      (hg'.continuous_fderiv one_ne_zero) hM₂' τ x).differentiableAt
  have hpot_cont2 : Continuous (TauCeti.heatCauchyPotential (fderiv ℝ (fderiv ℝ g)) τ) :=
    (TauCeti.continuous_heatCauchyPotential (hg'.continuous_fderiv one_ne_zero) hM₂').comp
      (continuous_const.prodMk continuous_id)
  have hpot_cd1 : ContDiff ℝ 1 (fderiv ℝ (TauCeti.heatCauchyPotential g τ)) := by
    rw [TauCeti.fderiv_heatCauchyPotential hg1 hM₁ τ]
    refine contDiff_one_iff_fderiv.mpr ⟨hpot_diff2, ?_⟩
    rw [TauCeti.fderiv_heatCauchyPotential hg' hM₂' τ]; exact hpot_cont2
  have hpot_cd2 : ContDiff ℝ 2 (TauCeti.heatCauchyPotential g τ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
    exact contDiff_succ_iff_fderiv.mpr ⟨hpot_diff1, by simp, hpot_cd1⟩
  have hfun : heatSol κ₂ u₀ t = TauCeti.heatCauchyPotential g τ + linearTilt k :=
    funext fun x ↦ hu₀_per.heatSol_eq κ₂ t x
  rw [hfun]; exact hpot_cd2.add (contDiff_linearTilt k 2)

private lemma laplacian_linearTilt_eq_zero' (k : Fin d → ℤ) :
    Δ (linearTilt k) = 0 := by
  funext x; rw [TauCeti.laplacian_eq_traceL, fderiv_fderiv_linearTilt, map_zero, Pi.zero_apply]

private lemma laplacian_sub_linearTilt {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 2 u₀)
    (k : Fin d → ℤ) : Δ (u₀ - linearTilt k) = Δ u₀ := by
  funext x
  rw [hu₀.contDiffAt.laplacian_sub (contDiff_linearTilt k 2).contDiffAt,
    laplacian_linearTilt_eq_zero', Pi.zero_apply, sub_zero]

private lemma laplacian_heatSol_eq {κ₂ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (heatSol κ₂ u₀ t) x =
      TauCeti.heatCauchyPotential (Δ (u₀ - linearTilt k)) ((κ₂ / (2 * (d : ℝ))) * t) x := by
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 2 g := hu₀_cd.sub (contDiff_linearTilt k 2)
  rcases periodic_deriv_bounds hu₀_per hu₀_cd with ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂'⟩⟩
  let τ := (κ₂ / (2 * (d : ℝ))) * t
  have hpot_cd : ContDiff ℝ 2 (TauCeti.heatCauchyPotential g τ) := by
    have hfun : TauCeti.heatCauchyPotential g τ = heatSol κ₂ u₀ t - linearTilt k :=
      funext fun y ↦ by rw [Pi.sub_apply, hu₀_per.heatSol_eq]; ring
    rw [hfun]; exact (contDiff_heatSol hu₀_per hu₀_cd t).sub (contDiff_linearTilt k 2)
  have hfun : heatSol κ₂ u₀ t = TauCeti.heatCauchyPotential g τ + linearTilt k :=
    funext fun y ↦ hu₀_per.heatSol_eq κ₂ t y
  rw [hfun, hpot_cd.contDiffAt.laplacian_add (contDiff_linearTilt k 2).contDiffAt,
    laplacian_linearTilt_eq_zero', Pi.zero_apply, add_zero,
    TauCeti.laplacian_heatCauchyPotential hg_cd hM₁ hM₂' τ]

/-- Classical PDE satisfaction for `heatSol` at positive times $t > 0$ (`eq:heat`):
$\frac{d}{dt} u(t, x) = \frac{\kappa_2}{2d} \Delta u(t, x)$. -/
theorem hasDerivAt_heatSol {κ₂ : ℝ} (hd : 1 ≤ d) (hκ₂ : 0 < κ₂)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ heatSol κ₂ u₀ s x)
      ((κ₂ / (2 * (d : ℝ))) * Δ (heatSol κ₂ u₀ t) x) t := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hc_pos : 0 < κ₂ / (2 * (d : ℝ)) := div_pos hκ₂ (by positivity)
  have hτ_pos : 0 < (κ₂ / (2 * (d : ℝ))) * t := mul_pos hc_pos ht
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 2 g := hu₀_cd.sub (contDiff_linearTilt k 2)
  rcases bdd_sub_linearTilt_of_continuous hu₀_per hu₀_cd.continuous with ⟨M₀, hM₀⟩
  rcases periodic_deriv_bounds hu₀_per hu₀_cd with ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂'⟩⟩
  have hpde := TauCeti.hasDerivAt_heatCauchyPotential hg_cd hM₀ hM₁ hM₂' hτ_pos x
  have hlin : HasDerivAt (fun s : ℝ ↦ (κ₂ / (2 * (d : ℝ))) * s) (κ₂ / (2 * (d : ℝ))) t := by
    simpa using (hasDerivAt_id t).const_mul (κ₂ / (2 * (d : ℝ)))
  have hcomp := (hpde.comp t hlin).add_const (linearTilt k x)
  rw [mul_comm (TauCeti.heatCauchyPotential _ _ _),
    ← laplacian_heatSol_eq hu₀_per hu₀_cd t x] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by
      change heatSol κ₂ u₀ s x =
        TauCeti.heatCauchyPotential g ((κ₂ / (2 * (d : ℝ))) * s) x + linearTilt k x
      exact hu₀_per.heatSol_eq κ₂ s x)

/-- Classical PDE satisfaction for `heatSol` within $[0, \infty)$ for all $t \ge 0$, including the
right-hand time derivative at $t = 0$. -/
theorem hasDerivWithinAt_heatSol {κ₂ : ℝ} (hd : 1 ≤ d) (hκ₂ : 0 < κ₂)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun s ↦ heatSol κ₂ u₀ s x)
      ((κ₂ / (2 * (d : ℝ))) * Δ (heatSol κ₂ u₀ t) x) (Set.Ici 0) t := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hc_pos : 0 < κ₂ / (2 * (d : ℝ)) := div_pos hκ₂ (by positivity)
  have hτ_nn : 0 ≤ (κ₂ / (2 * (d : ℝ))) * t := mul_nonneg hc_pos.le ht
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 2 g := hu₀_cd.sub (contDiff_linearTilt k 2)
  rcases bdd_sub_linearTilt_of_continuous hu₀_per hu₀_cd.continuous with ⟨M₀, hM₀⟩
  rcases periodic_deriv_bounds hu₀_per hu₀_cd with ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂'⟩⟩
  have hpde := TauCeti.hasDerivWithinAt_heatCauchyPotential hg_cd hM₀ hM₁ hM₂' hτ_nn x
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ (κ₂ / (2 * (d : ℝ))) * s)
      (κ₂ / (2 * (d : ℝ))) (Set.Ici 0) t := by
    simpa using ((hasDerivAt_id t).const_mul (κ₂ / (2 * (d : ℝ)))).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ ↦ (κ₂ / (2 * (d : ℝ))) * s) (Set.Ici 0) (Set.Ici 0) :=
    fun s hs ↦ mul_nonneg hc_pos.le hs
  have hcomp := (hpde.comp t hlin hmaps).add_const (linearTilt k x)
  rw [mul_comm (TauCeti.heatCauchyPotential _ _ _),
    ← laplacian_heatSol_eq hu₀_per hu₀_cd t x] at hcomp
  refine hcomp.congr (fun s _ ↦ ?_) ?_
  · change heatSol κ₂ u₀ s x =
      TauCeti.heatCauchyPotential g ((κ₂ / (2 * (d : ℝ))) * s) x + linearTilt k x
    exact hu₀_per.heatSol_eq κ₂ s x
  · change heatSol κ₂ u₀ t x =
      TauCeti.heatCauchyPotential g ((κ₂ / (2 * (d : ℝ))) * t) x + linearTilt k x
    exact hu₀_per.heatSol_eq κ₂ t x

/-- Classical PDE satisfaction for `heatSol` within `[0, T]` at every $t \in [0, T]$. -/
theorem hasDerivWithinAt_heatSol_Icc {κ₂ T : ℝ} (hd : 1 ≤ d) (hκ₂ : 0 < κ₂)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun s ↦ heatSol κ₂ u₀ s x)
      ((κ₂ / (2 * (d : ℝ))) * Δ (heatSol κ₂ u₀ t) x) (Set.Icc 0 T) t :=
  (hasDerivWithinAt_heatSol hd hκ₂ hu₀_per hu₀_cd ht.1 x).mono Set.Icc_subset_Ici_self

/-- Uniform-in-time global bound on the spatial Fréchet derivative `fderiv ℝ (heatSol κ₂ u₀ t)`
for $C^1$ pseudo-periodic initial data. -/
theorem exists_norm_fderiv_heatSol_le (κ₂ : ℝ) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 1 u₀) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (heatSol κ₂ u₀ t) x‖ ≤ M₁ := by
  let g := u₀ - linearTilt k
  have hg_cd : ContDiff ℝ 1 g := hu₀_cd.sub (contDiff_linearTilt k 1)
  rcases IsPseudoPeriodicWith.exists_norm_fderiv_le hu₀_per.sub_linearTilt_isPeriodicTorus hg_cd
    with ⟨Mg, hMg_nn, hMg⟩
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ ℓ : Fin d, (k ℓ : ℝ) • EuclideanSpace.proj ℓ
  refine ⟨Mg + ‖L‖, add_nonneg hMg_nn (norm_nonneg L), fun t x ↦ ?_⟩
  rw [congr_fun (fderiv_heatSol_eq hu₀_per hu₀_cd t) x, fderiv_linearTilt]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact TauCeti.norm_heatCauchyPotential_le hMg _ x

/-- Uniform-in-time spatial Lipschitz continuity of `heatSol κ₂ u₀ t` with a single constant
$L \in \mathbb{R}_{\ge 0}$ independent of $t \in \mathbb{R}$. -/
theorem exists_lipschitzWith_heatSol (κ₂ : ℝ) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 1 u₀) :
    ∃ L : ℝ≥0, ∀ t : ℝ, LipschitzWith L (heatSol κ₂ u₀ t) := by
  rcases exists_norm_fderiv_heatSol_le κ₂ hu₀_per hu₀_cd with ⟨M₁, hM₁_nn, hM₁⟩
  let L : ℝ≥0 := ⟨M₁, hM₁_nn⟩; refine ⟨L, fun t ↦ ?_⟩
  have hg_cd : ContDiff ℝ 1 (u₀ - linearTilt k) := hu₀_cd.sub (contDiff_linearTilt k 1)
  rcases IsPseudoPeriodicWith.exists_norm_fderiv_le hu₀_per.sub_linearTilt_isPeriodicTorus hg_cd
    with ⟨Mg, _, hMg⟩
  have hdiff : Differentiable ℝ (heatSol κ₂ u₀ t) := by
    have hfun : heatSol κ₂ u₀ t =
        TauCeti.heatCauchyPotential (u₀ - linearTilt k) ((κ₂ / (2 * (d : ℝ))) * t) + linearTilt k :=
      funext fun y ↦ hu₀_per.heatSol_eq κ₂ t y
    rw [hfun]
    have hpot_diff : Differentiable ℝ
        (TauCeti.heatCauchyPotential (u₀ - linearTilt k) ((κ₂ / (2 * (d : ℝ))) * t)) := fun x ↦
      (TauCeti.hasFDerivAt_heatCauchyPotential
        (fun y ↦ (hg_cd.differentiable one_ne_zero y).hasFDerivAt)
        (hg_cd.continuous_fderiv one_ne_zero) hMg _ x).differentiableAt
    exact hpot_diff.add ((contDiff_linearTilt k 1).differentiable one_ne_zero)
  exact lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ by exact_mod_cast hM₁ t x

/-- Uniform-in-time global bound on `iteratedFDeriv ℝ 2 (heatSol κ₂ u₀ t)` for $C^2$
pseudo-periodic initial data. -/
theorem exists_norm_iteratedFDeriv_two_heatSol_le (κ₂ : ℝ) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ 2 (heatSol κ₂ u₀ t) x‖ ≤ M₂ := by
  rcases (periodic_deriv_bounds hu₀_per hu₀_cd).2 with ⟨M₂, hM₂'⟩
  refine ⟨M₂, (norm_nonneg _).trans (hM₂' 0), fun t x ↦ ?_⟩
  rw [iteratedFDeriv_two_heatSol_eq hu₀_per hu₀_cd t, LinearIsometryEquiv.norm_map]
  exact TauCeti.norm_heatCauchyPotential_le hM₂' _ x

/-- Uniform-in-time global $\alpha$-Hölder bound on `iteratedFDeriv ℝ 2 (heatSol κ₂ u₀ t)` with a
single constant $H \in \mathbb{R}_{\ge 0}$ independent of $t \in \mathbb{R}$ when
`IsC2HolderLoc α u₀`. -/
theorem exists_holderWith_iteratedFDeriv_two_heatSol (κ₂ : ℝ) {α : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_reg : IsC2HolderLoc α u₀) :
    ∃ H : ℝ≥0, ∀ t : ℝ, HolderWith H α.toNNReal (iteratedFDeriv ℝ 2 (heatSol κ₂ u₀ t)) := by
  let g := u₀ - linearTilt k
  have hg_per : IsPeriodicTorus g := hu₀_per.sub_linearTilt_isPeriodicTorus
  have hg_reg : IsC2HolderLoc α g := hu₀_reg.sub (isC2HolderLoc_linearTilt hu₀_reg.nonneg k)
  rcases (IsPseudoPeriodicWith.isC2HolderLoc_iff_holderWith_fderiv_fderiv hg_per
    hu₀_reg.nonneg).mp hg_reg with ⟨hg_cd, H, hH⟩
  have hg''_cont : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg_cd.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  refine ⟨H, fun t ↦ ?_⟩
  rw [← holderWith_fderiv_fderiv_iff_iteratedFDeriv_two,
    fderiv_fderiv_heatSol_eq hu₀_per hu₀_reg.contDiff t]
  exact hH.heatCauchyPotential hg''_cont ((κ₂ / (2 * (d : ℝ))) * t)

/-- Preservation of `IsC2HolderLoc α` at every time $t \in \mathbb{R}$ under `heatSol`. -/
theorem isC2HolderLoc_heatSol (κ₂ : ℝ) {α : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_reg : IsC2HolderLoc α u₀)
    (t : ℝ) : IsC2HolderLoc α (heatSol κ₂ u₀ t) := by
  rw [(isPseudoPeriodicWith_heatSol hu₀_per t).isC2HolderLoc_iff_holderWith hu₀_reg.nonneg]
  rcases exists_holderWith_iteratedFDeriv_two_heatSol κ₂ hu₀_per hu₀_reg with ⟨H, hH⟩
  exact ⟨contDiff_heatSol hu₀_per hu₀_reg.contDiff t, H, hH t⟩

end HeatSolution

/-! ### Periodic parabolic comparison principle, uniqueness, and twisted equilibria -/

section ComparisonAndEquilibria

variable {d : ℕ}

/-- **Periodic parabolic comparison principle** on $[0, T]$ ($T \ge 0$): if $v, w$ are continuous on
$[0, T] \times \mathbb{R}^d$ with spatially $2\pi$-periodic difference $v(t, \cdot) - w(t, \cdot)$,
spatially $C^2$ and time-differentiable within $[0, T]$ on $(0, T]$, satisfying
$\partial_t w - \frac{\kappa_2}{2d}\Delta w \le \partial_t v - \frac{\kappa_2}{2d}\Delta v$
on $(0, T]$ and $w(0, x) \le v(0, x)$ everywhere, then $w(t, x) \le v(t, x)$ for all
$t \in [0, T]$ and $x \in \mathbb{R}^d$. -/
theorem heat_comparison_principle_on_Icc {κ₂ T : ℝ} (hd : 1 ≤ d) (hκ₂ : 0 ≤ κ₂) (hT : 0 ≤ T)
    {v w vt wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (hdiff_per : ∀ t ∈ Set.Icc 0 T, IsPeriodicTorus (v t - w t))
    (hv_cd : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (v t))
    (hw_cd : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (w t))
    (hv_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s ↦ v s x) (vt t x) (Set.Icc 0 T) t)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s ↦ w s x) (wt t x) (Set.Icc 0 T) t)
    (hpde : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      wt t x - (κ₂ / (2 * (d : ℝ))) * Δ (w t) x ≤
        vt t x - (κ₂ / (2 * (d : ℝ))) * Δ (v t) x)
    (h0 : ∀ x, w 0 x ≤ v 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, w t x ≤ v t x := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hc_nn : 0 ≤ κ₂ / (2 * (d : ℝ)) := div_nonneg hκ₂ (by positivity)
  intro t ht x
  rcases hT.eq_or_lt with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1; rw [ht0]; exact h0 x
  suffices hη : ∀ η : ℝ, 0 < η → v t x - w t x + η * t ≥ 0 by
    by_contra hlt; push Not at hlt
    have hgap : 0 < w t x - v t x := sub_pos.mpr hlt
    let η : ℝ := (w t x - v t x) / (2 * T)
    have hη_pos : 0 < η := div_pos hgap (mul_pos zero_lt_two hT_pos)
    have h1 := hη η hη_pos
    have h2 : η * t ≤ (w t x - v t x) / 2 := by
      calc η * t ≤ η * T := mul_le_mul_of_nonneg_left ht.2 hη_pos.le
        _ = (w t x - v t x) / 2 := by dsimp only [η]; field_simp [hT_pos.ne']
    linarith
  intro η hη
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ v p.1 p.2 - w p.1 p.2 + η * p.1
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T ×ˢ torusBox d) :=
    ((hv_cont.sub hw_cont).mono (Set.prod_mono le_rfl (Set.subset_univ _))).add
      ((continuous_const.mul continuous_fst).continuousOn)
  have hK_ne : (Set.Icc 0 T ×ˢ torusBox d).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT⟩, fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  rcases (isCompact_Icc.prod (isCompact_torusBox d)).exists_isMinOn hK_ne hφ_cont with
    ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmin⟩
  have ht₀_icc : t₀ ∈ Set.Icc 0 T := ht₀
  have hmin_all : ∀ s ∈ Set.Icc 0 T, ∀ y, φ (t₀, x₀) ≤ φ (s, y) := fun s hs y ↦ by
    have hper : v s (torusMod y) - w s (torusMod y) = v s y - w s y :=
      (hdiff_per s hs).apply_torusMod y
    have hφ_mod : φ (s, torusMod y) = φ (s, y) := by dsimp only [φ]; rw [hper]
    rw [← hφ_mod]; exact hmin ⟨hs, torusMod_mem_torusBox y⟩
  have hφ_nonneg : 0 ≤ φ (t₀, x₀) := by
    rcases ht₀_icc.1.eq_or_lt with ht₀_0 | ht₀_pos
    · dsimp only [φ]; rw [← ht₀_0, mul_zero, add_zero, sub_nonneg]; exact h0 x₀
    · exfalso
      have ht₀_Ioc : t₀ ∈ Set.Ioc 0 T := ⟨ht₀_pos, ht₀_icc.2⟩
      have hmin_x : IsLocalMin (fun y ↦ v t₀ y - w t₀ y) x₀ :=
        Filter.Eventually.of_forall fun y ↦ by
          have := hmin_all t₀ ht₀_icc y; dsimp only [φ] at this; linarith
      have hcd_diff : ContDiffAt ℝ 2 (fun y ↦ v t₀ y - w t₀ y) x₀ :=
        (hv_cd t₀ ht₀_Ioc).contDiffAt.sub (hw_cd t₀ ht₀_Ioc).contDiffAt
      have hlap_nonneg : 0 ≤ Δ (v t₀) x₀ - Δ (w t₀) x₀ := by
        have h1 := TauCeti.laplacian_nonneg_of_isLocalMin hcd_diff hmin_x
        have hsub : (fun y ↦ v t₀ y - w t₀ y) = v t₀ - w t₀ := rfl
        rw [hsub, (hv_cd t₀ ht₀_Ioc).contDiffAt.laplacian_sub (hw_cd t₀ ht₀_Ioc).contDiffAt] at h1
        exact h1
      have hmin_t : IsLocalMinOn (fun s ↦ φ (s, x₀)) (Set.Iic t₀) t₀ :=
        Filter.mem_of_superset (Icc_mem_nhdsLE ht₀_pos) fun s hs ↦
          hmin_all s ⟨hs.1, hs.2.trans ht₀_icc.2⟩ x₀
      have hderiv_φ : HasDerivWithinAt (fun s ↦ φ (s, x₀)) (vt t₀ x₀ - wt t₀ x₀ + η)
          (Set.Iic t₀) t₀ := by
        have hsub_icc : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₀_icc.2
        have hv' := (hv_deriv t₀ ht₀_Ioc x₀).mono hsub_icc
        have hw' := (hw_deriv t₀ ht₀_Ioc x₀).mono hsub_icc
        have hlin : HasDerivWithinAt (fun s : ℝ ↦ η * s) η (Set.Icc 0 t₀) t₀ := by
          simpa using ((hasDerivAt_id t₀).const_mul η).hasDerivWithinAt
        exact ((hv'.sub hw').add hlin).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ht₀_pos)
      have hdt_nonpos : vt t₀ x₀ - wt t₀ x₀ + η ≤ 0 :=
        hmin_t.hasDerivWithinAt_Iic_nonpos hderiv_φ
      have hpde₀ := hpde t₀ ht₀_Ioc x₀
      have hmul : 0 ≤ (κ₂ / (2 * (d : ℝ))) * (Δ (v t₀) x₀ - Δ (w t₀) x₀) :=
        mul_nonneg hc_nn hlap_nonneg
      linarith
  exact hφ_nonneg.trans (hmin_all t ht x)

/-- **Uniqueness of pseudo-periodic classical solutions** on $[0, T]$ ($T \ge 0$, $d \ge 1$,
$\kappa_2 > 0$): any continuous solution $u$ of $\partial_t u = \frac{\kappa_2}{2d} \Delta u$ on
$[0, T] \times \mathbb{R}^d$ that stays pseudo-periodic with winding vector $k$ and satisfies
$u(0, x) = u_0(x)$ coincides with `heatSol κ₂ u₀` on $[0, T] \times \mathbb{R}^d$. -/
theorem eq_heatSol_on_Icc {κ₂ T : ℝ} (hd : 1 ≤ d) (hκ₂ : 0 < κ₂) (hT : 0 ≤ T)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_cd : ContDiff ℝ 2 u₀)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u t) k)
    (hu_cd : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (u t))
    (hu_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s ↦ u s x) ((κ₂ / (2 * (d : ℝ))) * Δ (u t) x) (Set.Icc 0 T) t)
    (hu₀_eq : ∀ x, u 0 x = u₀ x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = heatSol κ₂ u₀ t x := by
  have hs_cont : ContinuousOn (Function.uncurry (heatSol κ₂ u₀)) (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuous_uncurry_heatSol hu₀_per hu₀_cd.continuous).continuousOn
  have hs_per : ∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (heatSol κ₂ u₀ t) k :=
    fun t _ ↦ isPseudoPeriodicWith_heatSol hu₀_per t
  have hs_cd : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (heatSol κ₂ u₀ t) :=
    fun t _ ↦ contDiff_heatSol hu₀_per hu₀_cd t
  have hs_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s ↦ heatSol κ₂ u₀ s x)
        ((κ₂ / (2 * (d : ℝ))) * Δ (heatSol κ₂ u₀ t) x) (Set.Icc 0 T) t :=
    fun t ht x ↦ hasDerivWithinAt_heatSol_Icc hd hκ₂ hu₀_per hu₀_cd ⟨ht.1.le, ht.2⟩ x
  have hle₁ := heat_comparison_principle_on_Icc hd hκ₂.le hT hs_cont hu_cont
    (fun t ht ↦ (hs_per t ht).sub_isPeriodicTorus (hu_per t ht))
    hs_cd hu_cd hs_deriv hu_deriv (fun t _ x ↦ by ring_nf; exact le_rfl)
    (fun x ↦ by rw [hu₀_eq x, heatSol_zero_apply])
  have hle₂ := heat_comparison_principle_on_Icc hd hκ₂.le hT hu_cont hs_cont
    (fun t ht ↦ (hu_per t ht).sub_isPeriodicTorus (hs_per t ht))
    hu_cd hs_cd hu_deriv hs_deriv (fun t _ x ↦ by ring_nf; exact le_rfl)
    (fun x ↦ by rw [hu₀_eq x, heatSol_zero_apply])
  intro t ht x; exact le_antisymm (hle₁ t ht x) (hle₂ t ht x)

/-- Stationary affine twisted solution:
`heatSol κ₂ (fun x ↦ linearTilt k x + c) t x = linearTilt k x + c`. -/
theorem heatSol_linearTilt_add_const (κ₂ : ℝ) (k : Fin d → ℤ) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    heatSol κ₂ (fun y ↦ linearTilt k y + c) t x = linearTilt k x + c := by
  have hper : IsPseudoPeriodicWith (fun y ↦ linearTilt k y + c) k :=
    (isPseudoPeriodicWith_linearTilt k).add_const c
  rw [hper.heatSol_eq]
  have hsub : (fun y ↦ linearTilt k y + c) - linearTilt k = fun _ ↦ c := by ext y; simp
  rw [hsub, TauCeti.heatCauchyPotential_def]
  simp only [smul_eq_mul, MeasureTheory.integral_mul_const,
    TauCeti.integral_heatKernel one_pos, one_mul]
  ring

/-- Every lifted continuous twisted state `twistedStateLift k ℓ` is a stationary solution of
`heatSol` (`cont-twist`). -/
theorem heatSol_twistedStateLift (κ₂ : ℝ) (k : ℤ) (ℓ : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    heatSol κ₂ (twistedStateLift k ℓ) t x = twistedStateLift k ℓ x := by
  have h := heatSol_linearTilt_add_const κ₂ (Pi.single ℓ k) 0 t x
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ linearTilt (Pi.single ℓ k) y + 0) =
      twistedStateLift k ℓ := by ext y; rw [add_zero, twistedStateLift_eq_linearTilt]
  rw [heq] at h
  rw [h, add_zero, ← congr_fun (twistedStateLift_eq_linearTilt k ℓ) x]

/-- Classification of pseudo-periodic harmonic equilibria (`cont-twist`): any $C^2$ pseudo-periodic
function $u$ with winding vector $w$ satisfying $\Delta u = 0$ everywhere on $\mathbb{R}^d$ equals
`linearTilt w + c` for some constant $c \in \mathbb{R}$. -/
theorem eq_linearTilt_add_const_of_laplacian_eq_zero {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : Fin d → ℤ} (hu_per : IsPseudoPeriodicWith u w) (hu_cd : ContDiff ℝ 2 u)
    (hlap : ∀ x, Δ u x = 0) :
    ∃ c : ℝ, ∀ x, u x = linearTilt w x + c := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := u - linearTilt w
  have hg_per : IsPeriodicTorus g := hu_per.sub_linearTilt_isPeriodicTorus
  have hg_cd : ContDiff ℝ 2 g := hu_cd.sub (contDiff_linearTilt w 2)
  rcases hg_per.exists_isMaxOn_torusBox hg_cd.continuous with ⟨x₀, _, hx₀⟩
  have hlap_g : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ Δ g x := fun x _ ↦ by
    have heq := congr_fun (laplacian_sub_linearTilt hu_cd w) x; rw [heq, hlap x]
  have hconst := TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn isOpen_univ (Set.mem_univ x₀)
    convex_univ.isPreconnected (fun x _ ↦ hg_cd.contDiffAt) hlap_g hx₀
  refine ⟨g x₀, fun x ↦ ?_⟩
  have hx : g x = g x₀ := hconst (Set.mem_univ x)
  have hxg : u x - linearTilt w x = g x₀ := hx
  linarith
end ComparisonAndEquilibria

/-! ### Domains of attraction of continuous twisted states -/
section TwistedBasin
variable {d : ℕ}

/-- Domain of attraction $\mathcal{A}_{k, \ell}$ in the lifted sense on $\mathbb{R}^d$:
$u_0$ is pseudo-periodic, belongs to `IsC2HolderLoc α` for some $\alpha \in (0, 1)$, and
`heatSol κ₂ u₀ t` converges uniformly on $\mathbb{R}^d$ to `twistedStateLift k ℓ` as
$t \to \infty$. -/
def InTwistedBasinLift (κ₂ : ℝ) (k : ℤ) (ℓ : Fin d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsPseudoPeriodic u₀ ∧ (∃ α ∈ Set.Ioo (0 : ℝ) 1, IsC2HolderLoc α u₀) ∧
    TendstoUniformly (heatSol κ₂ u₀) (twistedStateLift k ℓ) Filter.atTop

theorem inTwistedBasinLift_def (κ₂ : ℝ) (k : ℤ) (ℓ : Fin d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    InTwistedBasinLift κ₂ k ℓ u₀ ↔
      IsPseudoPeriodic u₀ ∧ (∃ α ∈ Set.Ioo (0 : ℝ) 1, IsC2HolderLoc α u₀) ∧
        TendstoUniformly (heatSol κ₂ u₀) (twistedStateLift k ℓ) Filter.atTop := Iff.rfl

@[simp, grind =] theorem inTwistedBasinLift_iff {κ₂ : ℝ} {k : ℤ} {ℓ : Fin d}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    InTwistedBasinLift κ₂ k ℓ u₀ ↔
      IsPseudoPeriodic u₀ ∧ (∃ α ∈ Set.Ioo (0 : ℝ) 1, IsC2HolderLoc α u₀) ∧
        TendstoUniformly (heatSol κ₂ u₀) (twistedStateLift k ℓ) Filter.atTop := Iff.rfl

/-- Domain of attraction $\mathcal{A}_{k, \ell}$ in the circle sense (`cor`): $u_0$ is
pseudo-periodic, belongs to `IsC2HolderLoc α` for some $\alpha \in (0, 1)$, and the torus
projection `fun t x ↦ (heatSol κ₂ u₀ t x : AddCircle (2 * Real.pi))` converges uniformly on
$\mathbb{R}^d$ to `fun x ↦ twistedState k ℓ (torusQuot d x)` as $t \to \infty$. -/
def InTwistedBasinCircle (κ₂ : ℝ) (k : ℤ) (ℓ : Fin d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsPseudoPeriodic u₀ ∧ (∃ α ∈ Set.Ioo (0 : ℝ) 1, IsC2HolderLoc α u₀) ∧
    TendstoUniformly (fun t x ↦ (heatSol κ₂ u₀ t x : AddCircle (2 * Real.pi)))
      (fun x ↦ twistedState k ℓ (torusQuot d x)) Filter.atTop

theorem inTwistedBasinCircle_def (κ₂ : ℝ) (k : ℤ) (ℓ : Fin d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    InTwistedBasinCircle κ₂ k ℓ u₀ ↔
      IsPseudoPeriodic u₀ ∧ (∃ α ∈ Set.Ioo (0 : ℝ) 1, IsC2HolderLoc α u₀) ∧
        TendstoUniformly (fun t x ↦ (heatSol κ₂ u₀ t x : AddCircle (2 * Real.pi)))
          (fun x ↦ twistedState k ℓ (torusQuot d x)) Filter.atTop := Iff.rfl

@[simp, grind =] theorem inTwistedBasinCircle_iff {κ₂ : ℝ} {k : ℤ} {ℓ : Fin d}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    InTwistedBasinCircle κ₂ k ℓ u₀ ↔
      IsPseudoPeriodic u₀ ∧ (∃ α ∈ Set.Ioo (0 : ℝ) 1, IsC2HolderLoc α u₀) ∧
        TendstoUniformly (fun t x ↦ (heatSol κ₂ u₀ t x : AddCircle (2 * Real.pi)))
          (fun x ↦ twistedState k ℓ (torusQuot d x)) Filter.atTop := Iff.rfl

private lemma uniformContinuous_addCircle_coe :
    UniformContinuous (fun a : ℝ ↦ (a : AddCircle (2 * Real.pi))) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun {a b} hab ↦ ?_⟩
  have hle : dist (a : AddCircle (2 * Real.pi)) (b : AddCircle (2 * Real.pi)) ≤ dist a b := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq, Real.dist_eq]
    have h0 := Real.two_pi_pos
    have h1 : |a - b - ↑(round ((2 * Real.pi)⁻¹ * (a - b))) * (2 * Real.pi)| =
        (2 * Real.pi) * |(2 * Real.pi)⁻¹ * (a - b) - ↑(round ((2 * Real.pi)⁻¹ * (a - b)))| := by
      have harg : a - b - ↑(round ((2 * Real.pi)⁻¹ * (a - b))) * (2 * Real.pi) =
          (2 * Real.pi) * ((2 * Real.pi)⁻¹ * (a - b) - ↑(round ((2 * Real.pi)⁻¹ * (a - b)))) := by
        field_simp [h0.ne']
      rw [harg, abs_mul, abs_of_pos h0]
    have h2 : (2 * Real.pi) * |(2 * Real.pi)⁻¹ * (a - b) - ↑(round ((2 * Real.pi)⁻¹ * (a - b)))| ≤
        (2 * Real.pi) * |(2 * Real.pi)⁻¹ * (a - b) - (0 : ℤ)| :=
      mul_le_mul_of_nonneg_left (round_le ((2 * Real.pi)⁻¹ * (a - b)) 0) h0.le
    have h3 : (2 * Real.pi) * |(2 * Real.pi)⁻¹ * (a - b) - (0 : ℤ)| = |a - b| := by
      rw [Int.cast_zero, sub_zero, abs_mul, abs_inv, abs_of_pos h0,
        ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
    exact h1.trans_le (h2.trans_eq h3)
  exact hle.trans_lt hab

/-- Any initial datum in the lifted domain of attraction `InTwistedBasinLift κ₂ k ℓ` also belongs
to the circle domain of attraction `InTwistedBasinCircle κ₂ k ℓ`. -/
theorem InTwistedBasinLift.inTwistedBasinCircle {κ₂ : ℝ} {k : ℤ} {ℓ : Fin d}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : InTwistedBasinLift κ₂ k ℓ u₀) :
    InTwistedBasinCircle κ₂ k ℓ u₀ := by
  refine ⟨hu₀.1, hu₀.2.1, ?_⟩
  have hcomp := uniformContinuous_addCircle_coe.comp_tendstoUniformly hu₀.2.2
  have hlim : ((fun a : ℝ ↦ (a : AddCircle (2 * Real.pi))) ∘ twistedStateLift k ℓ) =
      fun x ↦ twistedState k ℓ (torusQuot d x) :=
    funext fun x ↦ (twistedState_torusQuot k ℓ x).symm
  simpa [Function.comp_def, hlim] using hcomp

/-- Explicit non-equilibrium positive witness in `InTwistedBasinLift` and `InTwistedBasinCircle`:
for $1 \le d$ and $\kappa_2 > 0$, $u_0(x) = k x_\ell + \sin(x_\ell)$ has $\Delta u_0 \ne 0$,
evolves explicitly as $u(t, x) = k x_\ell + e^{-(\kappa_2/(2d)) t} \sin(x_\ell)$, and lies in both
`InTwistedBasinLift κ₂ k ℓ` and `InTwistedBasinCircle κ₂ k ℓ`. -/
theorem exists_nonEquilibrium_inTwistedBasin {κ₂ : ℝ} (hd : 1 ≤ d) (hκ₂ : 0 < κ₂) (k : ℤ)
    (ℓ : Fin d) :
    ∃ u₀ : EuclideanSpace ℝ (Fin d) → ℝ,
      InTwistedBasinLift κ₂ k ℓ u₀ ∧ InTwistedBasinCircle κ₂ k ℓ u₀ ∧
        ∃ x : EuclideanSpace ℝ (Fin d), Δ u₀ x ≠ 0 := by
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ twistedStateLift k ℓ x + Real.sin (x ℓ)
  let c : ℝ := κ₂ / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hc_pos : 0 < c := div_pos hκ₂ (by positivity)
  have hsin_per : IsPeriodicTorus (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (x ℓ)) := by
    rw [isPeriodicTorus_iff]
    intro x j
    classical
    by_cases hjℓ : j = ℓ
    · subst hjℓ; simp [Real.sin_add_two_pi]
    · simp [hjℓ]
  have hu₀_per : IsPseudoPeriodicWith u₀ (Pi.single ℓ k) := fun x j ↦ by
    dsimp only [u₀]
    rw [isPseudoPeriodicWith_twistedStateLift k ℓ x j, isPeriodicTorus_iff.mp hsin_per x j]; ring
  have hu₀_reg : IsC2HolderLoc (1 / 2) u₀ :=
    (isC2HolderLoc_twistedStateLift (by norm_num) k ℓ).add
      (isC2HolderLoc_sin_coord (by norm_num) (by norm_num) ℓ)
  let sol : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ twistedStateLift k ℓ x + Real.exp (-c * t) * Real.sin (x ℓ)
  have hsin_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (x ℓ)) :=
    Real.contDiff_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff)
  have hsin_lap : ∀ x : EuclideanSpace ℝ (Fin d),
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (y ℓ)) x = -Real.sin (x ℓ) := by
    intro x; let b := EuclideanSpace.basisFun (Fin d) ℝ
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hsin_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x)]
    have hf1 : ∀ y : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sin (z ℓ)) y =
          Real.cos (y ℓ) • EuclideanSpace.proj (𝕜 := ℝ) ℓ := fun y ↦ by
      have hd := (Real.hasDerivAt_sin (y ℓ)).comp_hasFDerivAt y
        ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).hasFDerivAt (x := y))
      change fderiv ℝ (Real.sin ∘ EuclideanSpace.proj (𝕜 := ℝ) ℓ) y = _; rw [hd.fderiv]
    have hterm : ∀ i : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sin (z ℓ)) y (b i)) x
          (b i) = if i = ℓ then -Real.sin (x ℓ) else 0 := fun i ↦ by
      have heq_f : (fun z : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sin (w ℓ)) z (b i)) =
          fun z ↦ (b i ℓ) * Real.cos (z ℓ) := by
        ext z; rw [hf1 z, smul_apply, smul_eq_mul, mul_comm]; rfl
      rw [heq_f]
      have hd_cos := ((Real.hasDerivAt_cos (x ℓ)).comp_hasFDerivAt x
        ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).hasFDerivAt (x := x))).const_mul (b i ℓ)
      change (fderiv ℝ (fun z ↦ b i ℓ * (Real.cos ∘ EuclideanSpace.proj (𝕜 := ℝ) ℓ) z) x)
        (b i) = _
      rw [hd_cos.fderiv]; classical
      have hb_val : (b i : EuclideanSpace ℝ (Fin d)) ℓ = if i = ℓ then 1 else 0 := by
        simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
      change b i ℓ * ((-Real.sin (x ℓ) • EuclideanSpace.proj (𝕜 := ℝ) ℓ) (b i)) = _
      simp only [smul_apply, smul_eq_mul, PiLp.proj_apply]
      rw [hb_val]; split_ifs <;> ring
    simp [hterm]
  have hsol_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
      heatSol κ₂ u₀ t x = sol t x := fun t ht x ↦ by
    refine (eq_heatSol_on_Icc hd hκ₂ ht hu₀_per hu₀_reg.contDiff (u := sol) ?_ ?_ ?_ ?_
      (fun y ↦ by simp [sol, u₀]) t (Set.right_mem_Icc.mpr ht) x).symm
    · exact (((continuous_twistedStateLift k ℓ).comp continuous_snd).add
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          (Real.continuous_sin.comp
            ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)))).continuousOn
    · intro s _ y j; dsimp only [sol]
      rw [isPseudoPeriodicWith_twistedStateLift k ℓ y j, isPeriodicTorus_iff.mp hsin_per y j]; ring
    · intro s _; exact (contDiff_twistedStateLift k ℓ 2).add (contDiff_const.mul hsin_cd)
    · intro s _ y
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r)) (-c * Real.exp (-c * s)) s := by
        have := ((hasDerivAt_id s).const_mul (-c)).exp; simpa [mul_comm] using this
      have hdt : HasDerivAt (fun r : ℝ ↦ sol r y)
          ((-c * Real.exp (-c * s)) * Real.sin (y ℓ)) s := by
        simpa [sol] using ((hexp.mul_const (Real.sin (y ℓ))).const_add (twistedStateLift k ℓ y))
      have hlap_sol : Δ (sol s) y = -(Real.exp (-c * s) * Real.sin (y ℓ)) := by
        have hfun_sol : sol s = twistedStateLift k ℓ +
            (Real.exp (-c * s)) • (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sin (z ℓ)) := rfl
        have htw_lap : Δ (twistedStateLift k ℓ) y = 0 := by
          rw [TauCeti.laplacian_eq_traceL, twistedStateLift_eq_linearTilt,
            fderiv_fderiv_linearTilt, map_zero]
        have hsmul_cd : ContDiffAt ℝ 2
            ((Real.exp (-c * s)) • (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sin (z ℓ))) y :=
          (hsin_cd.const_smul (Real.exp (-c * s))).contDiffAt
        rw [hfun_sol, (contDiff_twistedStateLift k ℓ 2).contDiffAt.laplacian_add hsmul_cd,
          htw_lap, zero_add, laplacian_smul (Real.exp (-c * s)) hsin_cd.contDiffAt, hsin_lap y,
          smul_eq_mul]
        ring
      rw [hlap_sol]; convert hdt.hasDerivWithinAt using 1; dsimp only [c]; ring
  have htend : TendstoUniformly (heatSol κ₂ u₀) (twistedStateLift k ℓ) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))
    filter_upwards [hexp_tend.eventually (Iio_mem_nhds hε), eventually_ge_atTop (0 : ℝ)] with
      t htε ht0 x
    rw [hsol_eq t ht0 x, Real.dist_eq]
    have hdiff : twistedStateLift k ℓ x - sol t x = -(Real.exp (-c * t) * Real.sin (x ℓ)) := by
      dsimp only [sol]; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-c * t) * |Real.sin (x ℓ)| ≤ Real.exp (-c * t) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ < ε := by simpa using htε
  have hlift : InTwistedBasinLift κ₂ k ℓ u₀ :=
    ⟨hu₀_per.isPseudoPeriodic, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hu₀_reg⟩, htend⟩
  refine ⟨u₀, hlift, hlift.inTwistedBasinCircle,
    (Real.pi / 2) • EuclideanSpace.single ℓ (1 : ℝ), ?_⟩
  have hlap_u₀ : Δ u₀ ((Real.pi / 2) • EuclideanSpace.single ℓ (1 : ℝ)) = -1 := by
    have hfun_u₀ : u₀ = twistedStateLift k ℓ + fun y ↦ Real.sin (y ℓ) := rfl
    rw [hfun_u₀, (contDiff_twistedStateLift k ℓ 2).contDiffAt.laplacian_add hsin_cd.contDiffAt,
      hsin_lap]
    have htw0 : Δ (twistedStateLift k ℓ) ((Real.pi / 2) • EuclideanSpace.single ℓ (1 : ℝ)) = 0 := by
      rw [TauCeti.laplacian_eq_traceL, twistedStateLift_eq_linearTilt, fderiv_fderiv_linearTilt,
        map_zero]
    rw [htw0, zero_add]; simp
  rw [hlap_u₀]; norm_num

/-- Negative witness for both `InTwistedBasinLift` and `InTwistedBasinCircle`: shifting a twisted
state by $\pi$ yields a stationary solution whose distance to `twistedStateLift k ℓ` (resp.
`twistedState k ℓ`) is $\pi > 0$, hence outside both domains of attraction. -/
theorem not_inTwistedBasin_twistedStateLift_add_pi (κ₂ : ℝ) (k : ℤ) (ℓ : Fin d) :
    ¬ InTwistedBasinLift κ₂ k ℓ (fun x ↦ twistedStateLift k ℓ x + Real.pi) ∧
      ¬ InTwistedBasinCircle κ₂ k ℓ (fun x ↦ twistedStateLift k ℓ x + Real.pi) := by
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ twistedStateLift k ℓ x + Real.pi
  have hstat : ∀ t x, heatSol κ₂ u₀ t x = twistedStateLift k ℓ x + Real.pi := fun t x ↦ by
    have h := heatSol_linearTilt_add_const κ₂ (Pi.single ℓ k) Real.pi t x
    have hlt : (fun y : EuclideanSpace ℝ (Fin d) ↦ linearTilt (Pi.single ℓ k) y + Real.pi) =
        u₀ := by ext y; simp [u₀, ← congr_fun (twistedStateLift_eq_linearTilt k ℓ) y]
    rw [hlt] at h; rw [h, ← congr_fun (twistedStateLift_eq_linearTilt k ℓ) x]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, htend⟩; rw [Metric.tendstoUniformly_iff] at htend
    rcases (htend Real.pi Real.pi_pos).exists with ⟨t, ht⟩
    have ht0 := ht 0; rw [hstat t 0, Real.dist_eq] at ht0
    have hpi : |twistedStateLift k ℓ 0 - (twistedStateLift k ℓ 0 + Real.pi)| = Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    linarith
  · rintro ⟨_, _, htend⟩; rw [Metric.tendstoUniformly_iff] at htend
    rcases (htend Real.pi Real.pi_pos).exists with ⟨t, ht⟩
    have ht0 := ht 0; rw [hstat t 0] at ht0
    have hdist : dist (twistedState k ℓ (torusQuot d 0))
        ((twistedStateLift k ℓ 0 + Real.pi : ℝ) : AddCircle (2 * Real.pi)) = Real.pi := by
      rw [twistedState_torusQuot, dist_eq_norm, ← AddCircle.coe_sub]
      have hsub : twistedStateLift k ℓ 0 - (twistedStateLift k ℓ 0 + Real.pi) = -Real.pi := by ring
      rw [hsub, AddCircle.coe_neg, norm_neg]
      have heq_norm : ‖((Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ = |Real.pi| :=
        (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr <| by
          rw [abs_of_pos Real.pi_pos, abs_of_pos Real.two_pi_pos]; linarith
      rw [heq_norm, abs_of_pos Real.pi_pos]
    linarith
end TwistedBasin
end Papers.arxiv_2402_15311
