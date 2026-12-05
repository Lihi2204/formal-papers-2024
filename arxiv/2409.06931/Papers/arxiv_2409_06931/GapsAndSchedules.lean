module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Braun, Jannis Halbey, Sebastian
   Pokutta, Zev Woodstock, "Flexible block-iterative analysis for the Frank-Wolfe algorithm",
   arXiv:2409.06931 (v3), https://arxiv.org/abs/2409.06931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2409_06931.Geometry

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Strong

/-!
# Linear Minimization Oracles, Smoothness, Partial Frank–Wolfe Gaps, and Activation Schedules

Coordinate and Cartesian block linear minimization oracles, Fréchet gradients, quadratic
`L`-smoothness, first-order convexity and co-coercive Bregman smoothness bounds, partial and full
Frank–Wolfe duality gaps, variational stationarity equivalences, bounded-window block-iterative
activation schedules, and the coordinate-slice primal progress bound. All results in this module
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_06931.IsCoordLMO`, `Papers.arxiv_2409_06931.IsBlockLMO`,
  `Papers.arxiv_2409_06931.isBlockLMO_blockLMO`: coordinate and block LMOs and factorization.
* `Papers.arxiv_2409_06931.HasGradOn`, `Papers.arxiv_2409_06931.HasGrad`,
  `Papers.arxiv_2409_06931.IsSmoothOn`,
  `Papers.arxiv_2409_06931.norm_grad_sub_sq_div_two_le_bregman`: Fréchet gradients, quadratic
  `L`-smoothness, and the convex smooth Bregman lower bound `‖g x - g y‖² / (2 L)`.
* `Papers.arxiv_2409_06931.partialFWGap`, `Papers.arxiv_2409_06931.fwGap`,
  `Papers.arxiv_2409_06931.IsStationaryOn`, `Papers.arxiv_2409_06931.IsBlockIterative`,
  `Papers.arxiv_2409_06931.blockSlice`: partial and full Frank–Wolfe gaps, stationarity,
  schedules, and coordinate-slice primal progress.

## Source correspondence

Section 1, Section 1.1, and Section 2.1
of Gábor Braun, Jannis Halbey, Sebastian Pokutta, and Zev Woodstock, *Flexible block-iterative
analysis for the Frank-Wolfe algorithm*, `arXiv:2409.06931v3`
(`block-arxiv3.tex`):

* Cartesian LMO eq. `(2)` (`lines 250–268, 558–562`): `IsCoordLMO`, `exists_isCoordLMO`,
  `IsBlockLMO`, `isBlockLMO_blockLMO`, `isCoordLMO_prodSet_blockLMO_univ`,
  `blockLMO_mem_partialProdSet`, `inner_blockLMO_le`.
* Assumption 1.1 (`\label{a:1}`, `\eqref{e:blockA}`, `\eqref{e:ecyclic}`, `\eqref{e:lazy}`,
  `lines 302–307, 393–449, 1995–2015, 2080–2090`): `IsBlockIterative`,
  `isBlockIterative_iff_biUnion`, `fullBlocks`, `singletonBlocks`, `cyclicBlocks`, `qLazyBlocks`.
* Smoothness `\eqref{e:2}`, convexity `\eqref{e:1}`, and Fact 2.1 (`\label{f:smooth3}`,
  `\eqref{eq:smooth3}`, `lines 537–557, 1225–1236`): `HasGradOn`, `HasGrad`, `IsSmoothOn`,
  `isSmoothOn_of_lipschitzGradOn`, `isSmoothOn_of_hasLipschitzGrad`,
  `inner_grad_le_sub_of_convexOn`, `convexOn_iff_inner_grad_le_sub`,
  `norm_grad_sub_sq_div_two_le_bregman`.
* Frank–Wolfe gaps `\eqref{e:Jgap}`, `\eqref{e:fwgap}`, stationarity `\eqref{e:opt}`, and Lemma
  1.1 (`\label{lem:pcb}`, `\eqref{e:26}`, `lines 563–621`): `partialFWGap`, `fwGap`,
  `IsStationaryOn`, `blockSlice`, `exists_isMinOn_blockSlice`,
  `sub_sInf_blockSlice_le_partialFWGap`.
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_06931

/-! ### Coordinate linear minimization oracles -/
section CoordLMO
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Linear minimization oracle predicate on `C ⊆ E`: `lmo c ∈ C` minimizes `⟪c, ·⟫` over `C`. -/
def IsCoordLMO (C : Set E) (lmo : E → E) : Prop :=
  ∀ c : E, lmo c ∈ C ∧ ∀ v ∈ C, ⟪c, lmo c⟫ ≤ ⟪c, v⟫
/-- Defining formula for `IsCoordLMO`. -/
theorem isCoordLMO_def (C : Set E) (lmo : E → E) :
    IsCoordLMO C lmo = ∀ c : E, lmo c ∈ C ∧ ∀ v ∈ C, ⟪c, lmo c⟫ ≤ ⟪c, v⟫ := Eq.refl _
/-- Unfolding equivalence for `IsCoordLMO`. -/
@[simp, grind =] theorem isCoordLMO_iff {C : Set E} {lmo : E → E} :
    IsCoordLMO C lmo ↔ ∀ c : E, lmo c ∈ C ∧ ∀ v ∈ C, ⟪c, lmo c⟫ ≤ ⟪c, v⟫ := Iff.rfl
/-- Feasibility of `lmo c ∈ C` for a coordinate linear minimization oracle. -/
theorem IsCoordLMO.mem {C : Set E} {lmo : E → E} (h : IsCoordLMO C lmo) (c : E) : lmo c ∈ C :=
  (h c).1
/-- Optimality `⟪c, lmo c⟫ ≤ ⟪c, v⟫` for any `v ∈ C`. -/
theorem IsCoordLMO.inner_le {C : Set E} {lmo : E → E} (h : IsCoordLMO C lmo) (c : E) {v : E}
    (hv : v ∈ C) : ⟪c, lmo c⟫ ≤ ⟪c, v⟫ := (h c).2 v hv
/-- Existence of a linear minimization oracle on any nonempty compact subset `C ⊆ E`. -/
theorem exists_isCoordLMO {C : Set E} (hne : C.Nonempty) (hcomp : IsCompact C) :
    ∃ lmo : E → E, IsCoordLMO C lmo := by
  have hall : ∀ c : E, ∃ u ∈ C, ∀ v ∈ C, ⟪c, u⟫ ≤ ⟪c, v⟫ := fun c ↦ by
    obtain ⟨u, huC, hmin⟩ := hcomp.exists_isMinOn hne (innerSL ℝ c).continuous.continuousOn
    exact ⟨u, huC, fun v hv ↦ isMinOn_iff.1 hmin v hv⟩
  choose lmo hlmo_mem hlmo_le using hall; exact ⟨lmo, fun c ↦ ⟨hlmo_mem c, hlmo_le c⟩⟩
end CoordLMO

/-! ### Smoothness, convexity, block LMOs, partial Frank–Wolfe gaps, and stationarity -/
section SmoothnessAndGaps
variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
/-- Fréchet differentiability of `f` within `S ⊆ PiLp 2 H` represented by Riesz gradient `g`. -/
def HasGradOn (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (S : Set (PiLp 2 H)) : Prop :=
  ∀ x ∈ S, HasFDerivWithinAt f (innerSL ℝ (g x)) S x
/-- Defining formula for `HasGradOn`. -/
theorem hasGradOn_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (S : Set (PiLp 2 H)) :
    HasGradOn f g S = ∀ x ∈ S, HasFDerivWithinAt f (innerSL ℝ (g x)) S x := Eq.refl _
/-- Unfolding equivalence for `HasGradOn`. -/
@[simp, grind =] theorem hasGradOn_iff {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S : Set (PiLp 2 H)} :
    HasGradOn f g S ↔ ∀ x ∈ S, HasFDerivWithinAt f (innerSL ℝ (g x)) S x := Iff.rfl
/-- Pointwise `HasFDerivWithinAt` extraction from `HasGradOn`. -/
theorem HasGradOn.hasFDerivWithinAt {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S : Set (PiLp 2 H)} (h : HasGradOn f g S) {x : PiLp 2 H} (hx : x ∈ S) :
    HasFDerivWithinAt f (innerSL ℝ (g x)) S x := h x hx
/-- Every function satisfying `HasGradOn f g S` is continuous on `S`. -/
theorem HasGradOn.continuousOn {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {S : Set (PiLp 2 H)}
    (h : HasGradOn f g S) : ContinuousOn f S := fun x hx ↦ (h x hx).continuousWithinAt
/-- Subset monotonicity of `HasGradOn`. -/
theorem HasGradOn.mono {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {S S' : Set (PiLp 2 H)}
    (h : HasGradOn f g S) (hsub : S' ⊆ S) : HasGradOn f g S' :=
  fun x hx ↦ (h x (hsub hx)).mono hsub
/-- Global Fréchet differentiability of `f : PiLp 2 H → ℝ` with gradient `g`. -/
def HasGrad (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ x : PiLp 2 H, HasFDerivAt f (innerSL ℝ (g x)) x
/-- Defining formula for `HasGrad`. -/
theorem hasGrad_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) :
    HasGrad f g = ∀ x : PiLp 2 H, HasFDerivAt f (innerSL ℝ (g x)) x := Eq.refl _
/-- Unfolding equivalence for `HasGrad`. -/
@[simp, grind =] theorem hasGrad_iff {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} :
    HasGrad f g ↔ ∀ x : PiLp 2 H, HasFDerivAt f (innerSL ℝ (g x)) x := Iff.rfl
/-- Pointwise `HasFDerivAt` extraction from `HasGrad`. -/
theorem HasGrad.hasFDerivAt {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (h : HasGrad f g)
    (x : PiLp 2 H) : HasFDerivAt f (innerSL ℝ (g x)) x := h x
/-- Global differentiability `HasGrad f g` restricts to `HasGradOn f g S` on any subset `S`. -/
theorem HasGrad.hasGradOn {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (h : HasGrad f g)
    (S : Set (PiLp 2 H)) : HasGradOn f g S := fun x _ ↦ (h x).hasFDerivWithinAt
/-- Every function satisfying `HasGrad f g` is continuous. -/
theorem HasGrad.continuous {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (h : HasGrad f g) :
    Continuous f := continuous_iff_continuousAt.2 fun x ↦ (h x).continuousAt
/-- Quadratic `L`-smoothness `f y - f x ≤ ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2` on `S`. -/
def IsSmoothOn (L : ℝ) (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (S : Set (PiLp 2 H)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f y - f x ≤ ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2
/-- Defining formula for `IsSmoothOn`. -/
theorem isSmoothOn_def (L : ℝ) (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (S : Set (PiLp 2 H)) :
    IsSmoothOn L f g S = ∀ x ∈ S, ∀ y ∈ S, f y - f x ≤ ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  Eq.refl _
/-- Unfolding equivalence for `IsSmoothOn`. -/
@[simp, grind =] theorem isSmoothOn_iff {L : ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S : Set (PiLp 2 H)} :
    IsSmoothOn L f g S ↔ ∀ x ∈ S, ∀ y ∈ S, f y - f x ≤ ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  Iff.rfl
/-- Descent lower bound `⟪g x, x - y⟫ - L / 2 * ‖x - y‖ ^ 2 ≤ f x - f y` from `IsSmoothOn`. -/
theorem IsSmoothOn.le_sub {L : ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S : Set (PiLp 2 H)} (h : IsSmoothOn L f g S) {x y : PiLp 2 H} (hx : x ∈ S) (hy : y ∈ S) :
    ⟪g x, x - y⟫ - L / 2 * ‖x - y‖ ^ 2 ≤ f x - f y := by
  have hsm := h x hx y hy
  rw [show ⟪g x, y - x⟫ = -⟪g x, x - y⟫ by rw [← inner_neg_right, neg_sub], norm_sub_rev] at hsm
  linarith
/-- Monotonicity of `IsSmoothOn` in `L ≤ L'` and `S' ⊆ S`. -/
theorem IsSmoothOn.mono {L L' : ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S S' : Set (PiLp 2 H)} (h : IsSmoothOn L f g S) (hsub : S' ⊆ S) (hLL' : L ≤ L') :
    IsSmoothOn L' f g S' :=
  fun x hx y hy ↦ (h x (hsub hx) y (hsub hy)).trans <| by nlinarith [sq_nonneg ‖y - x‖]
/-- **Lipschitz gradient on a convex set implies `IsSmoothOn`.** -/
theorem isSmoothOn_of_lipschitzGradOn {L : ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S : Set (PiLp 2 H)} (hS : Convex ℝ S) (hf : HasGradOn f g S)
    (hg : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L * ‖x - y‖) : IsSmoothOn L f g S := by
  intro x hx y hy
  let γ : ℝ → PiLp 2 H := AffineMap.lineMap (k := ℝ) x y
  have hmaps : MapsTo γ (Icc 0 1) S := fun t ht ↦ by
    change AffineMap.lineMap (k := ℝ) x y t ∈ S; rw [AffineMap.lineMap_apply_module]
    exact hS hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  let φ : ℝ → ℝ := f ∘ γ
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hφ_Icc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ ⟪g (γ t), y - x⟫ (Icc 0 1) t :=
    fun t ht ↦ HasFDerivWithinAt.comp_hasDerivWithinAt t (hf (γ t) (hmaps ht))
      AffineMap.hasDerivAt_lineMap.hasDerivWithinAt hmaps
  have hφ_Ici : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt φ ⟪g (γ t), y - x⟫ (Ici t) t :=
    fun t ht ↦ (hφ_Icc t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs1 hs2
      exact ⟨ht.1.trans hs1, hs2.le⟩
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪g x, y - x⟫; rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪g (γ t), y - x⟫ ≤ ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm (g (γ t) - g x) (y - x); rw [inner_sub_left] at hcs
    have hlip := hg (γ t) (hmaps ⟨ht.1, ht.2.le⟩) x hx
    rw [show γ t - x = t • (y - x) by simp [γ, AffineMap.lineMap_apply_module'],
      norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_Icc t ht).continuousWithinAt) hφ_Ici (by simp [φ, γ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ, γ]
  have hB1 : B 1 = f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rw [hφ1, hB1] at hle; linarith
/-- Global `TauCeti.HasLipschitzGrad L f g` implies `IsSmoothOn L f g S` on every subset `S`. -/
theorem isSmoothOn_of_hasLipschitzGrad {L : ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : TauCeti.HasLipschitzGrad L f g) (S : Set (PiLp 2 H)) : IsSmoothOn L f g S :=
  fun x _ y _ ↦ by linarith [h.apply_le_add_inner_add_div_norm_sq x y]
/-- First-order supporting-hyperplane inequality `⟪g x, y - x⟫ ≤ f y - f x` for convex `f`. -/
theorem inner_grad_le_sub_of_convexOn {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S : Set (PiLp 2 H)} (hf : ConvexOn ℝ S f) (hg : HasGradOn f g S) {x y : PiLp 2 H}
    (hx : x ∈ S) (hy : y ∈ S) : ⟪g x, y - x⟫ ≤ f y - f x := by
  have hle := (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hx hy (hg x hx)
  simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at hle; linarith
/-- Exact first-order characterization of convexity for functions satisfying `HasGradOn f g S`. -/
theorem convexOn_iff_inner_grad_le_sub {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {S : Set (PiLp 2 H)} (hS : Convex ℝ S) (hg : HasGradOn f g S) :
    ConvexOn ℝ S f ↔ ∀ x ∈ S, ∀ y ∈ S, ⟪g x, y - x⟫ ≤ f y - f x := by
  refine ⟨fun hf _ hx _ hy ↦ inner_grad_le_sub_of_convexOn hf hg hx hy,
    fun hsupp ↦ ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  set z := a • x + b • y; have hz : z ∈ S := hS hx hy ha hb hab
  have hxz := mul_le_mul_of_nonneg_left (hsupp z hz x hx) ha
  have hyz := mul_le_mul_of_nonneg_left (hsupp z hz y hy) hb
  have hcomb : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - z) + b • (y - z) = z - (a + b) • z by simp [z]; module,
      hab, one_smul, sub_self, inner_zero_right]
  have habz : (a + b) * f z = f z := by rw [hab, one_mul]
  simp only [smul_eq_mul]; linarith
/-- **Co-coercive Bregman lower bound for convex `L`-smooth functions.** -/
theorem norm_grad_sub_sq_div_two_le_bregman {L : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (x y : PiLp 2 H) :
    ‖g x - g y‖ ^ 2 / (2 * L) ≤ f x - f y - ⟪g y, x - y⟫ := by
  let d : PiLp 2 H := g x - g y; let z : PiLp 2 H := x - (1 / L) • d
  have hconv := inner_grad_le_sub_of_convexOn hf (hg.hasGradOn univ) (mem_univ y) (mem_univ z)
  have hquad := hsm x (mem_univ x) z (mem_univ z)
  have hzx : z - x = -((1 / L) • d) := by simp [z]
  have hinn_y : ⟪g y, z - y⟫ = ⟪g y, x - y⟫ + ⟪g y, z - x⟫ := by
    rw [show z - y = (x - y) + (z - x) by abel, inner_add_right]
  have hinn_diff : ⟪g y, z - x⟫ - ⟪g x, z - x⟫ = (1 / L) * ‖d‖ ^ 2 := by
    rw [← inner_sub_left, show g y - g x = -d by simp [d], hzx,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_zx : ‖z - x‖ ^ 2 = (1 / L) ^ 2 * ‖d‖ ^ 2 := by
    rw [hzx, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow]
  rw [hnorm_zx] at hquad
  have halg : (1 / L) * ‖d‖ ^ 2 - L / 2 * ((1 / L) ^ 2 * ‖d‖ ^ 2) = ‖d‖ ^ 2 / (2 * L) := by
    have hL0 : L ≠ 0 := hL.ne'; field_simp; ring
  change ‖d‖ ^ 2 / (2 * L) ≤ f x - f y - ⟪g y, x - y⟫; linarith
/-- Block linear minimization oracle predicate on `partialProdSet C J`. -/
def IsBlockLMO (C : ∀ i, Set (H i)) (J : Finset I) (lmoJ : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ c : PiLp 2 H, lmoJ c ∈ partialProdSet C J ∧
    ∀ v ∈ partialProdSet C J, ⟪blockProj J c, lmoJ c⟫ ≤ ⟪blockProj J c, v⟫
/-- Defining formula for `IsBlockLMO`. -/
theorem isBlockLMO_def (C : ∀ i, Set (H i)) (J : Finset I) (lmoJ : PiLp 2 H → PiLp 2 H) :
    IsBlockLMO C J lmoJ = ∀ c : PiLp 2 H, lmoJ c ∈ partialProdSet C J ∧
      ∀ v ∈ partialProdSet C J, ⟪blockProj J c, lmoJ c⟫ ≤ ⟪blockProj J c, v⟫ := Eq.refl _
/-- Unfolding equivalence for `IsBlockLMO`. -/
@[simp, grind =] theorem isBlockLMO_iff {C : ∀ i, Set (H i)} {J : Finset I}
    {lmoJ : PiLp 2 H → PiLp 2 H} :
    IsBlockLMO C J lmoJ ↔ ∀ c : PiLp 2 H, lmoJ c ∈ partialProdSet C J ∧
      ∀ v ∈ partialProdSet C J, ⟪blockProj J c, lmoJ c⟫ ≤ ⟪blockProj J c, v⟫ := Iff.rfl
/-- Feasibility `lmoJ c ∈ partialProdSet C J` for a block linear minimization oracle. -/
theorem IsBlockLMO.mem_partialProdSet {C : ∀ i, Set (H i)} {J : Finset I}
    {lmoJ : PiLp 2 H → PiLp 2 H} (h : IsBlockLMO C J lmoJ) (c : PiLp 2 H) :
    lmoJ c ∈ partialProdSet C J := (h c).1
/-- Optimality `⟪blockProj J c, lmoJ c⟫ ≤ ⟪blockProj J c, v⟫` for `v ∈ partialProdSet C J`. -/
theorem IsBlockLMO.inner_le {C : ∀ i, Set (H i)} {J : Finset I} {lmoJ : PiLp 2 H → PiLp 2 H}
    (h : IsBlockLMO C J lmoJ) (c : PiLp 2 H) {v : PiLp 2 H} (hv : v ∈ partialProdSet C J) :
    ⟪blockProj J c, lmoJ c⟫ ≤ ⟪blockProj J c, v⟫ := (h c).2 v hv
/-- **Cartesian block LMO factorization.** Componentwise LMOs assemble into a block LMO on `J`. -/
theorem isBlockLMO_blockLMO {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i} {J : Finset I}
    (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) : IsBlockLMO C J (blockLMO lmo J) := by
  intro c; refine ⟨mem_partialProdSet_iff.2 ⟨fun i hi ↦ ?_,
    fun i hi ↦ blockLMO_apply_of_notMem lmo hi c⟩, fun v hv ↦ ?_⟩
  · rw [blockLMO_apply_of_mem lmo hi]; exact (hlmo i hi (c i)).1
  · rw [inner_blockProj_left, inner_blockProj_left]; exact Finset.sum_le_sum fun i hi ↦ by
      rw [blockLMO_apply_of_mem lmo hi]
      exact (hlmo i hi (c i)).2 _ ((mem_partialProdSet_iff.1 hv).1 i hi)
omit [Fintype I] in
/-- Assembling coordinatewise LMOs via `blockLMO lmo J c` lands in `partialProdSet C J`. -/
theorem blockLMO_mem_partialProdSet {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i} {J : Finset I}
    (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) (c : PiLp 2 H) :
    blockLMO lmo J c ∈ partialProdSet C J := mem_partialProdSet_iff.2
  ⟨fun i hi ↦ by rw [blockLMO_apply_of_mem lmo hi]; exact (hlmo i hi).mem (c i),
    fun i hi ↦ blockLMO_apply_of_notMem lmo hi c⟩
/-- Block LMO optimality bound `⟪blockProj J c, blockLMO lmo J c⟫ ≤ ⟪blockProj J c, v⟫`. -/
theorem inner_blockLMO_le {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i} {J : Finset I}
    (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) (c : PiLp 2 H) {v : PiLp 2 H}
    (hv : v ∈ partialProdSet C J) : ⟪blockProj J c, blockLMO lmo J c⟫ ≤ ⟪blockProj J c, v⟫ :=
  (isBlockLMO_blockLMO hlmo).inner_le c hv
/-- **Full Cartesian LMO factorization** on `prodSet C`. -/
theorem isCoordLMO_prodSet_blockLMO_univ {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) :
    IsCoordLMO (prodSet C) (blockLMO lmo Finset.univ) := by
  have hblk := isBlockLMO_blockLMO (J := Finset.univ) fun i _ ↦ hlmo i
  intro c; obtain ⟨hmem, hmin⟩ := hblk c; rw [partialProdSet_univ] at hmem
  exact ⟨hmem, fun v hv ↦ by simpa using hmin v (by rwa [partialProdSet_univ])⟩
/-- Partial Frank–Wolfe duality gap `G_J(x) = sup_{v ∈ partialProdSet C J} ⟪(g x)^J, x^J - v⟫`. -/
def partialFWGap (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (J : Finset I) (x : PiLp 2 H) :
    ℝ := sSup ((fun v ↦ ⟪blockProj J (g x), blockProj J x - v⟫) '' partialProdSet C J)
/-- Defining formula for `partialFWGap`. -/
theorem partialFWGap_def (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (x : PiLp 2 H) : partialFWGap C g J x =
      sSup ((fun v ↦ ⟪blockProj J (g x), blockProj J x - v⟫) '' partialProdSet C J) := Eq.refl _
/-- Full Frank–Wolfe duality gap `G_I(x) = sup_{v ∈ prodSet C} ⟪g x, x - v⟫`. -/
def fwGap (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : ℝ :=
  sSup ((fun v ↦ ⟪g x, x - v⟫) '' prodSet C)
/-- Defining formula for `fwGap`. -/
theorem fwGap_def (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    fwGap C g x = sSup ((fun v ↦ ⟪g x, x - v⟫) '' prodSet C) := Eq.refl _
/-- Exact bridge between `fwGap` and `TauCeti.frankWolfeGap` on `prodSet C`. -/
theorem fwGap_eq_frankWolfeGap (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    fwGap C g x =
      TauCeti.frankWolfeGap (prodSet C) (fun z ↦ (innerSL ℝ (g z)).toLinearMap) x := by
  rw [fwGap_def, TauCeti.frankWolfeGap_def]; rfl
/-- On the empty block `∅`, `partialFWGap` vanishes unconditionally. -/
@[simp, grind =] theorem partialFWGap_empty (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    (x : PiLp 2 H) : partialFWGap C g ∅ x = 0 := by simp [partialFWGap_def]
/-- On `Finset.univ`, `partialFWGap` equals `fwGap`. -/
@[simp, grind =] theorem partialFWGap_univ (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    (x : PiLp 2 H) : partialFWGap C g Finset.univ x = fwGap C g x := by
  simp [partialFWGap_def, fwGap_def]
private lemma bddAbove_partialFWGap_image {C : ∀ i, Set (H i)} {J : Finset I}
    (hC_bdd : ∀ i ∈ J, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    BddAbove ((fun v ↦ ⟪blockProj J (g x), blockProj J x - v⟫) '' partialProdSet C J) :=
  TauCeti.bddAbove_frankWolfe_image_of_isBounded_clm (isBounded_partialProdSet hC_bdd)
    (innerSL ℝ (blockProj J (g x))) (blockProj J x)
/-- Any `v ∈ partialProdSet C J` lower-bounds `partialFWGap C g J x` on bounded active sets. -/
theorem le_partialFWGap {C : ∀ i, Set (H i)} {J : Finset I}
    (hC_bdd : ∀ i ∈ J, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H)
    {v : PiLp 2 H} (hv : v ∈ partialProdSet C J) :
    ⟪blockProj J (g x), blockProj J x - v⟫ ≤ partialFWGap C g J x :=
  le_csSup (bddAbove_partialFWGap_image hC_bdd g x) (mem_image_of_mem _ hv)
/-- Upper-bound characterization of `partialFWGap` on nonempty bounded active coordinate sets. -/
theorem partialFWGap_le_iff {C : ∀ i, Set (H i)} {J : Finset I}
    (hC_ne : ∀ i ∈ J, (C i).Nonempty) (hC_bdd : ∀ i ∈ J, Bornology.IsBounded (C i))
    (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) {r : ℝ} : partialFWGap C g J x ≤ r ↔
      ∀ v ∈ partialProdSet C J, ⟪blockProj J (g x), blockProj J x - v⟫ ≤ r := by
  rw [partialFWGap_def, csSup_le_iff (bddAbove_partialFWGap_image hC_bdd g x)
    ((partialProdSet_nonempty_iff.2 hC_ne).image _), forall_mem_image]
/-- Any `v ∈ prodSet C` lower-bounds `fwGap C g x` when coordinate sets are bounded. -/
theorem le_fwGap {C : ∀ i, Set (H i)} (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) {v : PiLp 2 H} (hv : v ∈ prodSet C) :
    ⟪g x, x - v⟫ ≤ fwGap C g x := by
  simpa using le_partialFWGap (J := Finset.univ) (fun i _ ↦ hC_bdd i) g x (by simpa using hv)
/-- Upper-bound characterization of `fwGap` on nonempty bounded coordinate sets. -/
theorem fwGap_le_iff {C : ∀ i, Set (H i)} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) {r : ℝ} :
    fwGap C g x ≤ r ↔ ∀ v ∈ prodSet C, ⟪g x, x - v⟫ ≤ r := by
  rw [← partialFWGap_univ, partialFWGap_le_iff (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i)]; simp
/-- Evaluation of `partialFWGap C g J x` directly against `lmoJ (g x)`. -/
theorem partialFWGap_eq_inner_apply_of_isBlockLMO {C : ∀ i, Set (H i)} {J : Finset I}
    {lmoJ : PiLp 2 H → PiLp 2 H} (hlmo : IsBlockLMO C J lmoJ) (g : PiLp 2 H → PiLp 2 H)
    (x : PiLp 2 H) : partialFWGap C g J x = ⟪blockProj J (g x), blockProj J x - lmoJ (g x)⟫ := by
  obtain ⟨hu_mem, hu_min⟩ := hlmo (g x)
  set S := (fun v ↦ ⟪blockProj J (g x), blockProj J x - v⟫) '' partialProdSet C J
  set m := ⟪blockProj J (g x), blockProj J x - lmoJ (g x)⟫
  have hmS : m ∈ S := mem_image_of_mem _ hu_mem
  have hub : ∀ r ∈ S, r ≤ m := by
    rintro _ ⟨v, hv, rfl⟩; simp only [m, inner_sub_right]; linarith [hu_min v hv]
  exact le_antisymm (csSup_le ⟨m, hmS⟩ hub) (le_csSup ⟨m, hub⟩ hmS)
/-- **Exact LMO evaluation of `partialFWGap`:** `G_J(x) = ⟪(g x)^J, x^J - lmoJ ((g x)^J)⟫`. -/
theorem partialFWGap_eq_inner_of_isBlockLMO {C : ∀ i, Set (H i)} {J : Finset I}
    {lmoJ : PiLp 2 H → PiLp 2 H} (hlmo : IsBlockLMO C J lmoJ) (g : PiLp 2 H → PiLp 2 H)
    (x : PiLp 2 H) :
    partialFWGap C g J x = ⟪blockProj J (g x), blockProj J x - lmoJ (blockProj J (g x))⟫ :=
  partialFWGap_eq_inner_apply_of_isBlockLMO (lmoJ := fun c ↦ lmoJ (blockProj J c))
    (fun c ↦ by simpa using hlmo (blockProj J c)) g x
/-- Coordinatewise LMO sum formula `G_J(x) = ∑ i ∈ J, ⟪g x i, x i - lmo i (g x i)⟫`. -/
theorem partialFWGap_eq_sum_inner_coordLMO {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i}
    {J : Finset I} (hlmo : ∀ i ∈ J, IsCoordLMO (C i) (lmo i)) (g : PiLp 2 H → PiLp 2 H)
    (x : PiLp 2 H) : partialFWGap C g J x = ∑ i ∈ J, ⟪g x i, x i - lmo i (g x i)⟫ := by
  rw [partialFWGap_eq_inner_apply_of_isBlockLMO (isBlockLMO_blockLMO hlmo), inner_blockProj_left]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [PiLp.sub_apply, blockProj_apply_of_mem hi, blockLMO_apply_of_mem lmo hi]
/-- Singleton coordinate LMO formula `G_{i}(x) = ⟪g x i, x i - lmo_i (g x i)⟫`. -/
theorem partialFWGap_singleton_eq_inner_coordLMO {C : ∀ i, Set (H i)} {i : I}
    {lmo_i : H i → H i} (hlmo : IsCoordLMO (C i) lmo_i) (g : PiLp 2 H → PiLp 2 H)
    (x : PiLp 2 H) : partialFWGap C g {i} x = ⟪g x i, x i - lmo_i (g x i)⟫ := by
  classical
  let lmo : ∀ j, H j → H j := fun j ↦ if h : j = i then h ▸ lmo_i else id
  have hmem : ∀ j ∈ ({i} : Finset I), IsCoordLMO (C j) (lmo j) := fun j hj ↦ by
    rcases Finset.mem_singleton.1 hj with rfl; simpa [lmo] using hlmo
  rw [partialFWGap_eq_sum_inner_coordLMO hmem, Finset.sum_singleton]; simp [lmo]
/-- **Disjoint block additivity of `partialFWGap`:** `G_{J ∪ J'}(x) = G_J(x) + G_{J'}(x)`. -/
theorem partialFWGap_union_disjoint [DecidableEq I] {C : ∀ i, Set (H i)} {J J' : Finset I}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (h : Disjoint J J') (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    partialFWGap C g (J ∪ J') x = partialFWGap C g J x + partialFWGap C g J' x := by
  have hsplit : ∀ u u' : PiLp 2 H, ⟪blockProj (J ∪ J') (g x), blockProj J u + blockProj J' u'⟫ =
      ⟪blockProj J (g x), blockProj J u⟫ + ⟪blockProj J' (g x), blockProj J' u'⟫ := fun u u' ↦ by
    rw [blockProj_union_disjoint h (g x), inner_add_left, inner_add_right, inner_add_right,
      inner_blockProj_disjoint h, inner_blockProj_disjoint h.symm]; ring
  refine le_antisymm ?_ ?_
  · refine (partialFWGap_le_iff (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i) g x).2 fun v hv ↦ ?_
    have hv_mem := mem_partialProdSet_iff.1 hv
    have hvJ : blockProj J v ∈ partialProdSet C J := mem_partialProdSet_iff.2
      ⟨fun i hi ↦ by
          rw [blockProj_apply_of_mem hi]; exact hv_mem.1 i (Finset.mem_union_left J' hi),
        fun i hi ↦ blockProj_apply_of_notMem hi v⟩
    have hvJ' : blockProj J' v ∈ partialProdSet C J' := mem_partialProdSet_iff.2
      ⟨fun i hi ↦ by
          rw [blockProj_apply_of_mem hi]; exact hv_mem.1 i (Finset.mem_union_right J hi),
        fun i hi ↦ blockProj_apply_of_notMem hi v⟩
    have hv_eq : blockProj (J ∪ J') x - v = blockProj J (x - v) + blockProj J' (x - v) := by
      rw [← blockProj_union_disjoint h (x - v), blockProj_sub,
        blockProj_eq_self_of_mem_partialProdSet hv]
    rw [hv_eq, hsplit (x - v) (x - v), blockProj_sub, blockProj_sub]
    exact add_le_add (le_partialFWGap (fun i _ ↦ hC_bdd i) g x hvJ)
      (le_partialFWGap (fun i _ ↦ hC_bdd i) g x hvJ')
  · rw [← le_sub_iff_add_le]
    refine (partialFWGap_le_iff (J := J) (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i) g x).2
      fun v hv ↦ ?_
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
    refine (partialFWGap_le_iff (J := J') (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i) g x).2
      fun v' hv' ↦ ?_
    have hle := le_partialFWGap (fun i _ ↦ hC_bdd i) g x (add_mem_partialProdSet_union h hv hv')
    have hv_eq :
        blockProj (J ∪ J') x - (v + v') = (blockProj J x - v) + (blockProj J' x - v') := by
      rw [blockProj_union_disjoint h x]; abel
    have h1 : blockProj J x - v = blockProj J (x - v) := by
      rw [blockProj_sub, blockProj_eq_self_of_mem_partialProdSet hv]
    have h2 : blockProj J' x - v' = blockProj J' (x - v') := by
      rw [blockProj_sub, blockProj_eq_self_of_mem_partialProdSet hv']
    rw [hv_eq, h1, h2, hsplit (x - v) (x - v'), ← h1, ← h2] at hle; linarith
/-- Decomposition `G_J(x) = ∑ i ∈ J, G_{i}(x)` for nonempty bounded coordinate sets. -/
theorem partialFWGap_eq_sum_singleton {C : ∀ i, Set (H i)} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (J : Finset I)
    (x : PiLp 2 H) : partialFWGap C g J x = ∑ i ∈ J, partialFWGap C g {i} x := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [← Finset.singleton_union, partialFWGap_union_disjoint hC_ne hC_bdd
      (Finset.disjoint_singleton_left.2 ha), Finset.singleton_union, Finset.sum_insert ha, ih]
/-- Set-difference gap identity `G_J(x) - G_{J \ J'}(x) = G_{J' ∩ J}(x)`. -/
theorem partialFWGap_sub_sdiff [DecidableEq I] {C : ∀ i, Set (H i)} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (J J' : Finset I)
    (x : PiLp 2 H) :
    partialFWGap C g J x - partialFWGap C g (J \ J') x = partialFWGap C g (J' ∩ J) x := by
  have hunion : (J \ J') ∪ (J' ∩ J) = J := by ext i; by_cases hi : i ∈ J' <;> simp [hi]
  have hdisj : Disjoint (J \ J') (J' ∩ J) :=
    Finset.disjoint_left.2 fun _ hi1 hi2 ↦ (Finset.mem_sdiff.1 hi1).2 (Finset.mem_inter.1 hi2).1
  have hadd := partialFWGap_union_disjoint hC_ne hC_bdd hdisj g x; rw [hunion] at hadd; linarith
/-- **Full Frank–Wolfe gap coordinate decomposition:** `G_I(x) = ∑ i, G_{i}(x)`. -/
theorem fwGap_eq_sum_singleton {C : ∀ i, Set (H i)} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    fwGap C g x = ∑ i : I, partialFWGap C g {i} x := by
  rw [← partialFWGap_univ, partialFWGap_eq_sum_singleton hC_ne hC_bdd]
/-- Nonnegativity of `partialFWGap C g J x` for feasible `x ∈ prodSet C`. -/
theorem partialFWGap_nonneg {C : ∀ i, Set (H i)} {J : Finset I}
    (hC_bdd : ∀ i ∈ J, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H)
    {x : PiLp 2 H} (hx : x ∈ prodSet C) : 0 ≤ partialFWGap C g J x := by
  simpa using le_partialFWGap hC_bdd g x (blockProj_mem_partialProdSet J hx)
/-- Monotonicity `G_J(x) ≤ G_{J'}(x)` under `J ⊆ J'` for feasible `x ∈ prodSet C`. -/
theorem partialFWGap_mono {C : ∀ i, Set (H i)} (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (g : PiLp 2 H → PiLp 2 H) {x : PiLp 2 H} (hx : x ∈ prodSet C) {J J' : Finset I}
    (h : J ⊆ J') : partialFWGap C g J x ≤ partialFWGap C g J' x := by
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ ⟨x i, mem_prodSet_iff.1 hx i⟩
  rw [partialFWGap_eq_sum_singleton hC_ne hC_bdd g J x,
    partialFWGap_eq_sum_singleton hC_ne hC_bdd g J' x]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦
    partialFWGap_nonneg (fun j _ ↦ hC_bdd j) g hx
/-- Nonnegativity of `fwGap C g x` for feasible `x ∈ prodSet C`. -/
theorem fwGap_nonneg {C : ∀ i, Set (H i)} (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (g : PiLp 2 H → PiLp 2 H) {x : PiLp 2 H} (hx : x ∈ prodSet C) : 0 ≤ fwGap C g x := by
  rw [← partialFWGap_univ]; exact partialFWGap_nonneg (fun i _ ↦ hC_bdd i) g hx
/-- First-order primal gap bound `f x - f z ≤ fwGap C g x` for convex differentiable `f`. -/
theorem sub_le_fwGap {C : ∀ i, Set (H i)} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hf : ConvexOn ℝ (prodSet C) f)
    (hg : HasGradOn f g (prodSet C)) {x z : PiLp 2 H} (hx : x ∈ prodSet C) (hz : z ∈ prodSet C) :
    f x - f z ≤ fwGap C g x := by
  have hb := TauCeti.bddAbove_frankWolfe_image_of_isBounded_clm (isBounded_prodSet hC_bdd)
    (innerSL ℝ (g x)) x
  rw [fwGap_eq_frankWolfeGap]
  refine TauCeti.sub_le_frankWolfeGap (fun y hy w hw ↦ ?_) hx hb hz
  change f y + ⟪g y, w - y⟫ ≤ f w; linarith [inner_grad_le_sub_of_convexOn hf hg hy hw]
/-- **Continuity of `fwGap C g`** on any set `S` where `g` is continuous, for nonempty bounded
factors `C`. -/
theorem continuousOn_fwGap {C : ∀ i, Set (H i)} (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) {g : PiLp 2 H → PiLp 2 H} {S : Set (PiLp 2 H)}
    (hg : ContinuousOn g S) : ContinuousOn (fwGap C g) S := by
  obtain ⟨z₀, hz₀⟩ := prodSet_nonempty_iff.2 hC_ne
  have hone : ∀ a b : PiLp 2 H, fwGap C g a - fwGap C g b ≤
      ‖g a - g b‖ * (‖a - z₀‖ + fullDiam C) + ‖g b‖ * ‖a - b‖ := fun a b ↦ by
    rw [sub_le_iff_le_add']; refine (fwGap_le_iff hC_ne hC_bdd g a).2 fun v hv ↦ ?_
    have hbv := le_fwGap hC_bdd g b hv
    have hid : ⟪g a, a - v⟫ - ⟪g b, b - v⟫ = ⟪g a - g b, a - v⟫ + ⟪g b, a - b⟫ := by
      calc ⟪g a, a - v⟫ - ⟪g b, b - v⟫
          = (⟪g a, a - v⟫ - ⟪g b, a - v⟫) + (⟪g b, a - v⟫ - ⟪g b, b - v⟫) := by ring
        _ = ⟪g a - g b, a - v⟫ + ⟪g b, a - b⟫ := by
          rw [← inner_sub_left, ← inner_sub_right, show a - v - (b - v) = a - b by abel]
    have hav : ‖a - v‖ ≤ ‖a - z₀‖ + fullDiam C := by
      have htri := norm_add_le (a - z₀) (z₀ - v); rw [sub_add_sub_cancel] at htri
      exact htri.trans (add_le_add_right (norm_sub_le_fullDiam hC_bdd hz₀ hv) _)
    linarith [(real_inner_le_norm (g a - g b) (a - v)).trans
      (mul_le_mul_of_nonneg_left hav (norm_nonneg _)), real_inner_le_norm (g b) (a - b)]
  intro y hy; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hgx : Tendsto g (𝓝[S] y) (𝓝 (g y)) := hg y hy
  have hx : Tendsto id (𝓝[S] y) (𝓝 y) := continuousWithinAt_id
  have h1 : Tendsto (fun x ↦ ‖g x - g y‖) (𝓝[S] y) (𝓝 0) := by
    simpa using (hgx.sub (tendsto_const_nhds (x := g y))).norm
  have h2 : Tendsto (fun x ↦ ‖x - z₀‖ + ‖y - z₀‖ + fullDiam C) (𝓝[S] y)
      (𝓝 (‖y - z₀‖ + ‖y - z₀‖ + fullDiam C)) :=
    (((hx.sub (tendsto_const_nhds (x := z₀))).norm).add tendsto_const_nhds).add tendsto_const_nhds
  have h4 : Tendsto (fun x ↦ ‖x - y‖) (𝓝[S] y) (𝓝 0) := by
    simpa using (hx.sub (tendsto_const_nhds (x := y))).norm
  have h3 : Tendsto (fun x ↦ (‖g x‖ + ‖g y‖) * ‖x - y‖) (𝓝[S] y) (𝓝 0) := by
    simpa using (hgx.norm.add (tendsto_const_nhds (x := ‖g y‖))).mul h4
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by simpa using (h1.mul h2).add h3)
  rw [Real.norm_eq_abs]; refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · nlinarith [hone x y, norm_nonneg (g x - g y), norm_nonneg (y - z₀), norm_nonneg (g x),
      norm_nonneg (x - y)]
  · have hyx := hone y x; rw [norm_sub_rev (g y) (g x), norm_sub_rev y x] at hyx
    nlinarith [norm_nonneg (g x - g y), norm_nonneg (x - z₀), norm_nonneg (g y),
      norm_nonneg (x - y)]
/-- First-order variational stationarity of `x` on `prodSet C`. -/
def IsStationaryOn (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : Prop :=
  x ∈ prodSet C ∧ ∀ v ∈ prodSet C, 0 ≤ ⟪g x, v - x⟫
/-- Defining formula for `IsStationaryOn`. -/
theorem isStationaryOn_def (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    IsStationaryOn C g x = (x ∈ prodSet C ∧ ∀ v ∈ prodSet C, 0 ≤ ⟪g x, v - x⟫) := Eq.refl _
/-- Unfolding equivalence for `IsStationaryOn`. -/
@[simp, grind =] theorem isStationaryOn_iff {C : ∀ i, Set (H i)} {g : PiLp 2 H → PiLp 2 H}
    {x : PiLp 2 H} : IsStationaryOn C g x ↔ x ∈ prodSet C ∧ ∀ v ∈ prodSet C, 0 ≤ ⟪g x, v - x⟫ :=
  Iff.rfl
/-- **Stationarity equivalence with `fwGap C g x ≤ 0`** on bounded coordinate sets. -/
theorem isStationaryOn_iff_fwGap_nonpos {C : ∀ i, Set (H i)}
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    IsStationaryOn C g x ↔ x ∈ prodSet C ∧ fwGap C g x ≤ 0 := by
  refine ⟨fun ⟨hx, hvar⟩ ↦
      ⟨hx, (fwGap_le_iff (fun i ↦ ⟨x i, mem_prodSet_iff.1 hx i⟩) hC_bdd g x).2 fun v hv ↦ ?_⟩,
    fun ⟨hx, hle⟩ ↦ ⟨hx, fun v hv ↦ ?_⟩⟩
  · rw [show x - v = -(v - x) by abel, inner_neg_right]; linarith [hvar v hv]
  · have hgap := (fwGap_le_iff (fun i ↦ ⟨x i, mem_prodSet_iff.1 hx i⟩) hC_bdd g x).1 hle v hv
    rw [show x - v = -(v - x) by abel, inner_neg_right] at hgap; linarith
/-- **Stationarity equivalence with `fwGap C g x = 0`** on bounded coordinate sets. -/
theorem isStationaryOn_iff_fwGap_eq_zero {C : ∀ i, Set (H i)}
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    IsStationaryOn C g x ↔ x ∈ prodSet C ∧ fwGap C g x = 0 := by
  rw [isStationaryOn_iff_fwGap_nonpos hC_bdd]; exact and_congr_right fun hx ↦
    ⟨fun hle ↦ le_antisymm hle (fwGap_nonneg hC_bdd g hx), fun heq ↦ heq.le⟩
/-- **Convex optimality equivalence** between `IsStationaryOn` and `IsMinOn` on `prodSet C`. -/
theorem isStationaryOn_iff_isMinOn {C : ∀ i, Set (H i)} {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (hf : ConvexOn ℝ (prodSet C) f) (hg : HasGradOn f g (prodSet C))
    (x : PiLp 2 H) : IsStationaryOn C g x ↔ x ∈ prodSet C ∧ IsMinOn f (prodSet C) x := by
  refine ⟨fun ⟨hx, hvar⟩ ↦ ⟨hx, isMinOn_iff.2 fun v hv ↦ ?_⟩,
    fun ⟨hx, hmin⟩ ↦ ⟨hx, fun v hv ↦ ?_⟩⟩
  · linarith [hvar v hv, inner_grad_le_sub_of_convexOn hf hg hx hv]
  · have hd : Tendsto (fun t : ℝ ↦ t • (v - x)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have hseg : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (v - x) ∈ prodSet C := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact hf.1.add_smul_sub_mem hx hv ⟨ht.1.le, ht.2.le⟩
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • (v - x)) - f x)) (𝓝[>] 0)
        (𝓝 ((innerSL ℝ (g x)) (v - x))) :=
      (hg x hx).lim hd hseg <| tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact (inv_smul_smul₀ ht.ne' _).symm
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (f (x + t • (v - x)) - f x) := by
      filter_upwards [hseg, self_mem_nhdsWithin] with t htC (ht : 0 < t)
      exact smul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (isMinOn_iff.1 hmin _ htC))
    simpa using ge_of_tendsto hslope hev
/-- Limit points of feasible sequences on compact sets with `fwGap → 0` are stationary. -/
theorem isStationaryOn_of_tendsto {C : ∀ i, Set (H i)} (hC_comp : ∀ i, IsCompact (C i))
    {g : PiLp 2 H → PiLp 2 H} (hg : ContinuousOn g (prodSet C)) {u : ℕ → PiLp 2 H}
    {xBar : PiLp 2 H} (hu_mem : ∀ k, u k ∈ prodSet C) (hu_lim : Tendsto u atTop (𝓝 xBar))
    (hgap_lim : Tendsto (fun k ↦ fwGap C g (u k)) atTop (𝓝 0)) : IsStationaryOn C g xBar := by
  have hxBar : xBar ∈ prodSet C := (isCompact_prodSet hC_comp).isClosed.mem_of_tendsto hu_lim
    (Filter.Eventually.of_forall hu_mem)
  have hcont := continuousOn_fwGap (fun i ↦ ⟨xBar i, mem_prodSet_iff.1 hxBar i⟩)
    (fun i ↦ (hC_comp i).isBounded) hg xBar hxBar
  exact (isStationaryOn_iff_fwGap_eq_zero (fun i ↦ (hC_comp i).isBounded) g xBar).2 ⟨hxBar,
    tendsto_nhds_unique (hcont.tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hu_lim, Filter.Eventually.of_forall hu_mem⟩)) hgap_lim⟩
end SmoothnessAndGaps

/-! ### Block-iterative activation assumption and concrete deterministic schedules -/

section Schedules

/-- Bounded-window block-iterative activation condition over any `K` consecutive steps. -/
def IsBlockIterative {I : Type*} (K : ℕ) (blocks : ℕ → Finset I) : Prop :=
  0 < K ∧ ∀ t : ℕ, ∀ i : I, ∃ k < K, i ∈ blocks (t + k)
/-- Defining formula for `IsBlockIterative`. -/
theorem isBlockIterative_def {I : Type*} (K : ℕ) (blocks : ℕ → Finset I) : IsBlockIterative K
    blocks = (0 < K ∧ ∀ t : ℕ, ∀ i : I, ∃ k < K, i ∈ blocks (t + k)) := Eq.refl _
/-- Unfolding equivalence for `IsBlockIterative`. -/
@[simp, grind =] theorem isBlockIterative_iff {I : Type*} {K : ℕ} {blocks : ℕ → Finset I} :
    IsBlockIterative K blocks ↔ 0 < K ∧ ∀ t : ℕ, ∀ i : I, ∃ k < K, i ∈ blocks (t + k) := Iff.rfl
/-- Positivity of the window length `K` from `IsBlockIterative K blocks`. -/
theorem IsBlockIterative.pos {I : Type*} {K : ℕ} {blocks : ℕ → Finset I}
    (h : IsBlockIterative K blocks) : 0 < K := h.1
/-- Every coordinate `i : I` is activated within `K` steps starting from any iteration `t`. -/
theorem IsBlockIterative.exists_mem {I : Type*} {K : ℕ} {blocks : ℕ → Finset I}
    (h : IsBlockIterative K blocks) (t : ℕ) (i : I) : ∃ k < K, i ∈ blocks (t + k) := h.2 t i
/-- Equivalence between `IsBlockIterative` and `(Finset.range K).biUnion … = Finset.univ`. -/
theorem isBlockIterative_iff_biUnion {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}
    {blocks : ℕ → Finset I} : IsBlockIterative K blocks ↔
      0 < K ∧ ∀ t : ℕ, (Finset.range K).biUnion (fun k ↦ blocks (t + k)) = Finset.univ := by
  simp [IsBlockIterative, Finset.ext_iff]
/-- Full parallel block-activation schedule activating `Finset.univ` at every iteration. -/
def fullBlocks {I : Type*} [Fintype I] : ℕ → Finset I := fun _ ↦ Finset.univ
/-- Defining formula for `fullBlocks`. -/
theorem fullBlocks_def {I : Type*} [Fintype I] :
    fullBlocks (I := I) = fun _ ↦ Finset.univ := Eq.refl _
/-- Evaluation of `fullBlocks` at iteration `t`. -/
@[simp, grind =] theorem fullBlocks_apply {I : Type*} [Fintype I] (t : ℕ) :
    fullBlocks (I := I) t = Finset.univ := Eq.refl _
/-- Full activation is block-iterative with any positive window length `0 < K`. -/
theorem isBlockIterative_fullBlocks {I : Type*} [Fintype I] {K : ℕ} (hK : 0 < K) :
    IsBlockIterative K (fullBlocks (I := I)) := ⟨hK, fun _ _ ↦ ⟨0, hK, Finset.mem_univ _⟩⟩
/-- Full activation is block-iterative with window length `K = 1`. -/
theorem isBlockIterative_one_fullBlocks {I : Type*} [Fintype I] :
    IsBlockIterative 1 (fullBlocks (I := I)) := isBlockIterative_fullBlocks Nat.one_pos
/-- Singleton block-activation schedule `t ↦ {idx t}` updating one coordinate per iteration. -/
def singletonBlocks {I : Type*} (idx : ℕ → I) (t : ℕ) : Finset I := {idx t}
/-- Defining formula for `singletonBlocks`. -/
theorem singletonBlocks_def {I : Type*} (idx : ℕ → I) (t : ℕ) :
    singletonBlocks idx t = {idx t} := Eq.refl _
/-- Membership in `singletonBlocks idx t`. -/
@[simp, grind =] theorem mem_singletonBlocks_iff {I : Type*} {idx : ℕ → I} {t : ℕ} {i : I} :
    i ∈ singletonBlocks idx t ↔ i = idx t := Finset.mem_singleton
/-- Characterization of essentially cyclic singleton schedules. -/
theorem isBlockIterative_singletonBlocks_iff {I : Type*} {K : ℕ} {idx : ℕ → I} :
    IsBlockIterative K (singletonBlocks idx) ↔
      0 < K ∧ ∀ t : ℕ, ∀ i : I, ∃ k < K, idx (t + k) = i := by
  simp only [isBlockIterative_iff, mem_singletonBlocks_iff, eq_comm]
/-- Deterministic cyclic singleton activation `t ↦ {t mod m}` on `Fin m`. -/
def cyclicBlocks (m : ℕ) [NeZero m] (t : ℕ) : Finset (Fin m) :=
  {⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩}
/-- Defining formula for `cyclicBlocks`. -/
theorem cyclicBlocks_def (m : ℕ) [NeZero m] (t : ℕ) :
    cyclicBlocks m t = {⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩} := Eq.refl _
/-- Membership characterization for `cyclicBlocks m t`. -/
@[simp, grind =] theorem mem_cyclicBlocks_iff {m : ℕ} [NeZero m] {t : ℕ} {i : Fin m} :
    i ∈ cyclicBlocks m t ↔ i.val = t % m := by
  rw [cyclicBlocks_def, Finset.mem_singleton, Fin.ext_iff]
/-- **Cyclic activation satisfies `IsBlockIterative m`.** -/
theorem isBlockIterative_cyclicBlocks (m : ℕ) [NeZero m] :
    IsBlockIterative m (cyclicBlocks m) := by
  have hm : 0 < m := NeZero.pos m
  refine ⟨hm, fun t i ↦ ⟨(i.val + m - t % m) % m, Nat.mod_lt _ hm, ?_⟩⟩
  rw [mem_cyclicBlocks_iff]; have htm : t % m < m := Nat.mod_lt t hm
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show t % m + (i.val + m - t % m) = i.val + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
/-- Cyclic activation never reactivates any coordinate within a cycle of length `m`. -/
theorem disjoint_cyclicBlocks_of_lt (m : ℕ) [NeZero m] (t : ℕ) {j k : ℕ} (hjk : j < k)
    (hkm : k < m) : Disjoint (cyclicBlocks m (t + j)) (cyclicBlocks m (t + k)) := by
  have hm : 0 < m := NeZero.pos m
  rw [cyclicBlocks_def, cyclicBlocks_def, Finset.disjoint_singleton]
  intro heq; rw [Fin.ext_iff] at heq; change (t + j) % m = (t + k) % m at heq
  set r := (t + j) % m; have hr : r < m := Nat.mod_lt _ hm; set d := k - j
  rw [show t + k = (t + j) + d by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < m)] at heq
  by_cases hrd : r + d < m
  · rw [Nat.mod_eq_of_lt hrd] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
/-- Two-block `q`-lazy activation schedule on `Fin 2`. -/
def qLazyBlocks (q : ℕ) (t : ℕ) : Finset (Fin 2) := if t % q = 0 then Finset.univ else {0}
/-- Defining formula for `qLazyBlocks`. -/
theorem qLazyBlocks_def (q t : ℕ) :
    qLazyBlocks q t = if t % q = 0 then Finset.univ else {0} := Eq.refl _
/-- When `t % q = 0`, `qLazyBlocks q t` activates both blocks (`Finset.univ`). -/
@[simp, grind =] theorem qLazyBlocks_of_mod_eq_zero {q t : ℕ} (h : t % q = 0) :
    qLazyBlocks q t = Finset.univ := by simp [qLazyBlocks_def, h]
/-- When `t % q ≠ 0`, `qLazyBlocks q t` activates only `{0}`. -/
@[simp, grind =] theorem qLazyBlocks_of_mod_ne_zero {q t : ℕ} (h : t % q ≠ 0) :
    qLazyBlocks q t = {0} := by simp [qLazyBlocks_def, h]
/-- Every block `qLazyBlocks q t` is nonempty. -/
theorem qLazyBlocks_nonempty (q t : ℕ) : (qLazyBlocks q t).Nonempty := by
  refine ⟨0, ?_⟩; rw [qLazyBlocks_def]; split_ifs <;> simp
/-- **`q`-lazy activation satisfies `IsBlockIterative q`** for every positive period `0 < q`. -/
theorem isBlockIterative_qLazyBlocks {q : ℕ} (hq : 0 < q) :
    IsBlockIterative q (qLazyBlocks q) := by
  refine ⟨hq, fun t i ↦ ⟨(q - t % q) % q, Nat.mod_lt _ hq, ?_⟩⟩
  have hmod : (t + (q - t % q) % q) % q = 0 := by
    have hlt : t % q < q := Nat.mod_lt t hq
    by_cases h0 : t % q = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : q - t % q < q), Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : q - t % q < q),
        show t % q + (q - t % q) = q by omega, Nat.mod_self]
  rw [qLazyBlocks_of_mod_eq_zero hmod]; exact Finset.mem_univ i
end Schedules

/-! ### Coordinate-slice primal progress bound via partial Frank–Wolfe gaps -/

section PartialGapSliceBound
variable {I : Type*} [Fintype I] {H : I → Type*}

/-- Feasible coordinate slice `{x ∈ prodSet C | x^{I \ J} = z^{I \ J}}`. -/
def blockSlice [∀ i, Zero (H i)] (C : ∀ i, Set (H i)) (J : Finset I) (z : PiLp 2 H) :
    Set (PiLp 2 H) := by
  classical exact {x ∈ prodSet C | blockProj (Finset.univ \ J) x = blockProj (Finset.univ \ J) z}
/-- Defining formula for `blockSlice` given decidable equality on `I`. -/
theorem blockSlice_def [DecidableEq I] [∀ i, Zero (H i)] (C : ∀ i, Set (H i)) (J : Finset I)
    (z : PiLp 2 H) : blockSlice C J z =
      {x ∈ prodSet C | blockProj (Finset.univ \ J) x = blockProj (Finset.univ \ J) z} := by
  unfold blockSlice; congr!
/-- Membership characterization for `blockSlice` via complement block projection. -/
@[simp, grind =] theorem mem_blockSlice_iff [DecidableEq I] [∀ i, Zero (H i)]
    {C : ∀ i, Set (H i)} {J : Finset I} {z x : PiLp 2 H} : x ∈ blockSlice C J z ↔
      x ∈ prodSet C ∧ blockProj (Finset.univ \ J) x = blockProj (Finset.univ \ J) z := by
  rw [blockSlice_def]; exact Iff.rfl
/-- Coordinatewise membership characterization for `blockSlice` without decidable equality. -/
theorem mem_blockSlice_iff_forall [∀ i, Zero (H i)] {C : ∀ i, Set (H i)} {J : Finset I}
    {z x : PiLp 2 H} : x ∈ blockSlice C J z ↔ x ∈ prodSet C ∧ ∀ i ∉ J, x i = z i := by
  classical
  rw [mem_blockSlice_iff]; refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · simpa [Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩] using congr_arg (fun v : PiLp 2 H ↦ v i) h
  · ext i; by_cases hi : i ∈ J
    · simp [hi]
    · simp [Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩, h i hi]
/-- Compactness of `blockSlice C J z` when active sets are compact and `z ∈ prodSet C`. -/
theorem isCompact_blockSlice [∀ i, NormedAddCommGroup (H i)] {C : ∀ i, Set (H i)} {J : Finset I}
    (hC_comp : ∀ i ∈ J, IsCompact (C i)) {z : PiLp 2 H} (hz : z ∈ prodSet C) :
    IsCompact (blockSlice C J z) := by
  classical
  have heq : blockSlice C J z =
      (fun v ↦ v + blockProj (Finset.univ \ J) z) '' partialProdSet C J := by
    ext x; simp only [mem_blockSlice_iff, mem_image]
    refine ⟨fun ⟨hx, hcompl⟩ ↦ ⟨blockProj J x, blockProj_mem_partialProdSet J hx, ?_⟩, ?_⟩
    · rw [← hcompl, blockProj_add_sdiff_univ]
    · rintro ⟨v, hv, rfl⟩; refine ⟨add_compl_mem_prodSet hv hz, ?_⟩
      have hv0 : blockProj (Finset.univ \ J) v = 0 := by
        ext i; by_cases hi : i ∈ Finset.univ \ J
        · rw [blockProj_apply_of_mem hi,
            (mem_partialProdSet_iff.1 hv).2 i (Finset.mem_sdiff.1 hi).2, PiLp.zero_apply]
        · simp [hi]
      rw [blockProj_add, blockProj_idem, hv0, zero_add]
  rw [heq]; exact (isCompact_partialProdSet hC_comp).image (continuous_id.add continuous_const)
/-- Attainment of the minimum of a continuous objective `f` on `blockSlice C J z`. -/
theorem exists_isMinOn_blockSlice [∀ i, NormedAddCommGroup (H i)] {C : ∀ i, Set (H i)}
    {J : Finset I} (hC_comp : ∀ i ∈ J, IsCompact (C i)) {f : PiLp 2 H → ℝ}
    (hf_cont : ContinuousOn f (prodSet C)) {z : PiLp 2 H} (hz : z ∈ prodSet C) :
    ∃ xMin ∈ blockSlice C J z,
      IsMinOn f (blockSlice C J z) xMin ∧ f xMin = sInf (f '' blockSlice C J z) := by
  classical
  obtain ⟨xMin, hxMin, hmin⟩ := (isCompact_blockSlice hC_comp hz).exists_isMinOn
    ⟨z, mem_blockSlice_iff.2 ⟨hz, rfl⟩⟩ (hf_cont.mono fun _ hx ↦ (mem_blockSlice_iff.1 hx).1)
  have hmem : f xMin ∈ f '' blockSlice C J z := mem_image_of_mem f hxMin
  have hlb : ∀ r ∈ f '' blockSlice C J z, f xMin ≤ r := by
    rintro _ ⟨x, hx, rfl⟩; exact isMinOn_iff.1 hmin x hx
  exact ⟨xMin, hxMin, hmin,
    le_antisymm (le_csInf ⟨f xMin, hmem⟩ hlb) (csInf_le ⟨f xMin, hlb⟩ hmem)⟩
/-- **Partial Frank–Wolfe gap upper-bounds coordinate-slice primal progress.** -/
theorem sub_sInf_blockSlice_le_partialFWGap [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] {C : ∀ i, Set (H i)} (hC_comp : ∀ i, IsCompact (C i))
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (hf_conv : ConvexOn ℝ (prodSet C) f)
    (hg : HasGradOn f g (prodSet C)) (J : Finset I) {z : PiLp 2 H} (hz : z ∈ prodSet C) :
    0 ≤ f z - sInf (f '' blockSlice C J z) ∧
      f z - sInf (f '' blockSlice C J z) ≤ partialFWGap C g J z := by
  classical
  obtain ⟨xMin, hxMin, hmin, heq⟩ :=
    exists_isMinOn_blockSlice (fun i _ ↦ hC_comp i) hg.continuousOn hz
  have hxMin_mem := mem_blockSlice_iff.1 hxMin
  rw [← heq]; refine ⟨sub_nonneg.2 (isMinOn_iff.1 hmin z (mem_blockSlice_iff.2 ⟨hz, rfl⟩)), ?_⟩
  have hdiff : z - xMin = blockProj J z - blockProj J xMin := by
    nth_rw 1 [(blockProj_add_sdiff_univ J z).symm, (blockProj_add_sdiff_univ J xMin).symm]
    rw [hxMin_mem.2]; abel
  have hinn : ⟪g z, z - xMin⟫ = ⟪blockProj J (g z), blockProj J z - blockProj J xMin⟫ := by
    rw [hdiff, ← blockProj_sub, inner_blockProj_self, inner_blockProj_right]
  have hgap := le_partialFWGap (fun i _ ↦ (hC_comp i).isBounded) g z
    (blockProj_mem_partialProdSet J hxMin_mem.1)
  have hconv := inner_grad_le_sub_of_convexOn hf_conv hg hz hxMin_mem.1
  have hsign : ⟪g z, xMin - z⟫ = -⟪g z, z - xMin⟫ := by rw [← inner_neg_right, neg_sub]
  linarith
end PartialGapSliceBound

end Papers.arxiv_2409_06931
end
end
