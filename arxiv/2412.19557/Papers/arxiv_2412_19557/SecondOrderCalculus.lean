module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Viet An, Nguyen Van Tuyen, "On
   second-order optimality conditions for $C^{1,1}$ optimization problems via Lagrangian
   functions", arXiv:2412.19557, https://arxiv.org/abs/2412.19557. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# $C^{1,1}$ Regularity, Limiting Second-Order Subdifferentials, and Second-Order Taylor Formula

Foundational variational-analysis definitions and second-order $C^{1,1}$ calculus on
finite-dimensional real inner product spaces, bridging to
`VariationalAnalysis.innerSecondOrderSubdiff`.

## Main declarations

- `Papers.arxiv_2412_19557.IsC11On`, `Papers.arxiv_2412_19557.IsC11`:
  $C^{1,1}$ differentiability with locally Lipschitz gradient on an open domain and globally.
- `Papers.arxiv_2412_19557.secondOrderSubdiff`:
  limiting (Mordukhovich) second-order subdifferential $\partial^2 f(\bar{x})(v)$ for $C^1$
  functions, together with its scalarization formula
  (`secondOrderSubdiff_eq_innerLimitingSubdiff_inner`) and $C^2$ Hessian collapse
  (`secondOrderSubdiff_eq_singleton_hessian`).
- `Papers.arxiv_2412_19557.secondOrderSubdiff_smul_nonneg`,
  `Papers.arxiv_2412_19557.secondOrderSubdiff_locally_bounded`,
  `Papers.arxiv_2412_19557.secondOrderSubdiff_graph_closed`:
  positive homogeneity, local boundedness, and graph closedness of $\partial^2 f$.
- `Papers.arxiv_2412_19557.secondOrder_taylor_c11`:
  second-order mean-value / Taylor inequality for $C^{1,1}$ functions along segments.
- `Papers.arxiv_2412_19557.unconstrained_secondOrder_necessary`,
  `Papers.arxiv_2412_19557.unconstrained_secondOrder_sufficient`:
  unconstrained second-order necessary and sufficient optimality conditions.

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.19557`, Section 2):
- Equation `(ct2.1)`: `secondOrderSubdiff_eq_innerLimitingSubdiff_inner`.
- Proposition 2.6: `secondOrderSubdiff_smul_nonneg`,
  `secondOrderSubdiff_locally_bounded`, `secondOrderSubdiff_graph_closed`.
- Theorem 2.7: `secondOrder_taylor_c11`.
- Theorems 2.8 and 2.9: `unconstrained_secondOrder_necessary` and
  `unconstrained_secondOrder_sufficient`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2412_19557

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

/-! ### 1. $C^{1,1}$ Functions -/

section C11

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A real-valued function `f : H → ℝ` belongs to $C^{1,1}(D)$ if it is $C^1$ on `D` and its
gradient mapping `gradient f` is locally Lipschitz on `D`. -/
def IsC11On (f : H → ℝ) (D : Set H) : Prop :=
  ContDiffOn ℝ 1 f D ∧ LocallyLipschitzOn D (gradient f)

/-- Definitional unfolding of `IsC11On`. -/
theorem isC11On_def (f : H → ℝ) (D : Set H) :
    IsC11On f D = (ContDiffOn ℝ 1 f D ∧ LocallyLipschitzOn D (gradient f)) := rfl

/-- Membership characterization for `IsC11On`. -/
@[simp, grind =]
theorem isC11On_iff {f : H → ℝ} {D : Set H} :
    IsC11On f D ↔ ContDiffOn ℝ 1 f D ∧ LocallyLipschitzOn D (gradient f) := Iff.rfl

/-- A real-valued function `f : H → ℝ` belongs to $C^{1,1}(H)$ globally if it is $C^1$ on `H` and
its gradient mapping `gradient f` is locally Lipschitz everywhere. -/
def IsC11 (f : H → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ LocallyLipschitz (gradient f)

/-- Definitional unfolding of `IsC11`. -/
theorem isC11_def (f : H → ℝ) :
    IsC11 f = (ContDiff ℝ 1 f ∧ LocallyLipschitz (gradient f)) := rfl

/-- Membership characterization for `IsC11`. -/
@[simp, grind =]
theorem isC11_iff {f : H → ℝ} :
    IsC11 f ↔ ContDiff ℝ 1 f ∧ LocallyLipschitz (gradient f) := Iff.rfl

/-- Global $C^{1,1}$ regularity implies $C^{1,1}(D)$ on any set `D`. -/
theorem IsC11.isC11On {f : H → ℝ} (hf : IsC11 f) (D : Set H) : IsC11On f D :=
  ⟨hf.1.contDiffOn, hf.2.locallyLipschitzOn⟩

/-- Global $C^{1,1}$ regularity is equivalent to $C^{1,1}(\mathrm{univ})$. -/
theorem isC11_iff_isC11On_univ {f : H → ℝ} : IsC11 f ↔ IsC11On f Set.univ := by
  simp [isC11_iff, isC11On_iff, contDiffOn_univ, locallyLipschitzOn_univ]

/-- On an open set `D`, pointwise Fréchet differentiability together with local Lipschitz
continuity of `gradient f` implies `IsC11On f D`. -/
theorem isC11On_of_differentiableAt_locallyLipschitzOn {f : H → ℝ} {D : Set H} (hD : IsOpen D)
    (hdiff : ∀ x ∈ D, DifferentiableAt ℝ f x) (hLip : LocallyLipschitzOn D (gradient f)) :
    IsC11On f D := by
  refine ⟨?_, hLip⟩
  rw [hD.contDiffOn_iff]
  intro x hx
  refine contDiffAt_one_iff.mpr ⟨fun y ↦ innerSL ℝ (gradient f y), D, hD.mem_nhds hx,
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).continuous.comp_continuousOn hLip.continuousOn,
    fun y hy ↦ ?_⟩
  have hg := (hdiff y hy).hasGradientAt
  rwa [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg

/-- Local $C^1$ regularity at any point `x ∈ D` for `f ∈ C^{1,1}(D)` on open `D`. -/
theorem IsC11On.contDiffAt {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {x : H}
    (hx : x ∈ D) : ContDiffAt ℝ 1 f x :=
  hf.1.contDiffAt (hD.mem_nhds hx)

/-- Pointwise differentiability at `x ∈ D` for `f ∈ C^{1,1}(D)` on open `D`. -/
theorem IsC11On.differentiableAt {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {x : H}
    (hx : x ∈ D) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt hD hx).differentiableAt one_ne_zero

/-- Local Lipschitz continuity of `gradient f` at `x ∈ D` for `f ∈ C^{1,1}(D)` on open `D`. -/
theorem IsC11On.locallyLipschitzAt_gradient {f : H → ℝ} {D : Set H} (hD : IsOpen D)
    (hf : IsC11On f D) {x : H} (hx : x ∈ D) :
    VariationalAnalysis.LocallyLipschitzAt (gradient f) x := by
  simpa only [VariationalAnalysis.locallyLipschitzAt_iff, nhdsWithin_eq_nhds.mpr (hD.mem_nhds hx)]
    using hf.2 hx

/-- Every $C^2$ function on `H` belongs to $C^{1,1}(H)$. -/
theorem isC11_of_contDiff_two {f : H → ℝ} (hf : ContDiff ℝ 2 f) : IsC11 f := by
  refine ⟨hf.of_le one_le_two, ?_⟩
  have hgrad : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))
  exact hgrad.locallyLipschitz

/-- Addition preserves `IsC11`. -/
theorem IsC11.add {f g : H → ℝ} (hf : IsC11 f) (hg : IsC11 g) : IsC11 (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have heq : gradient (fun x ↦ f x + g x) = fun x ↦ gradient f x + gradient g x := by
    ext x
    have hgrad : HasGradientAt (fun y ↦ f y + g y) (gradient f x + gradient g x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact (hasGradientAt_iff_hasFDerivAt.mp
        (hf.1.differentiable one_ne_zero x).hasGradientAt).add
        (hasGradientAt_iff_hasFDerivAt.mp
          (hg.1.differentiable one_ne_zero x).hasGradientAt)
    exact hgrad.gradient
  rw [heq]
  intro x
  obtain ⟨Kf, Uf, hUf, hLf⟩ := hf.2 x
  obtain ⟨Kg, Ug, hUg, hLg⟩ := hg.2 x
  exact ⟨Kf + Kg, Uf ∩ Ug, Filter.inter_mem hUf hUg,
    (hLf.mono inter_subset_left).add (hLg.mono inter_subset_right)⟩

/-- Scalar multiplication preserves `IsC11`. -/
theorem IsC11.const_smul {f : H → ℝ} (c : ℝ) (hf : IsC11 f) : IsC11 (fun x ↦ c * f x) := by
  refine ⟨contDiff_const.mul hf.1, ?_⟩
  have heq : gradient (fun x ↦ c * f x) = fun x ↦ c • gradient f x := by
    ext x
    have hgrad : HasGradientAt (fun y ↦ c * f y) (c • gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hasGradientAt_iff_hasFDerivAt.mp
        (hf.1.differentiable one_ne_zero x).hasGradientAt).const_mul c
    exact hgrad.gradient
  rw [heq]
  intro x
  obtain ⟨Kf, Uf, hUf, hLf⟩ := hf.2 x
  refine ⟨‖c‖₊ * Kf, Uf, hUf, fun y hy z hz ↦ ?_⟩
  have hc_norm : ENNReal.ofReal ‖c‖ = (‖c‖₊ : ENNReal) := by
    simp only [ENNReal.ofReal]
    congr 1
    ext
    simp [Real.norm_eq_abs]
  rw [edist_dist, edist_dist, dist_smul₀, ENNReal.ofReal_mul (norm_nonneg c), hc_norm]
  calc (‖c‖₊ : ENNReal) * ENNReal.ofReal (dist (gradient f y) (gradient f z))
      ≤ (‖c‖₊ : ENNReal) * ((Kf : ENNReal) * ENNReal.ofReal (dist y z)) := by
        have h1 := hLf hy hz
        rw [edist_dist, edist_dist] at h1
        gcongr
    _ = ((‖c‖₊ * Kf : ℝ≥0) : ENNReal) * ENNReal.ofReal (dist y z) := by
        rw [ENNReal.coe_mul, mul_assoc]

/-- Finite sums preserve `IsC11`. -/
theorem IsC11.sum {ι : Type*} (s : Finset ι) {f : ι → H → ℝ} (hf : ∀ i ∈ s, IsC11 (f i)) :
    IsC11 (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isC11_of_contDiff_two
      (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ 2 fun _ : H ↦ (0 : ℝ))
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

end C11

/-! ### 2. Limiting Second-Order Subdifferential and Proposition 2.6 -/

section SecondOrderSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The limiting (Mordukhovich) second-order subdifferential $\partial^2 f(x)(v)$ of a real-valued
function `f : H → ℝ` at `x` in direction `v`, defined as the limiting coderivative of $\partial f$
at `(x, ∇f(x))` evaluated at `v`. -/
noncomputable def secondOrderSubdiff (f : H → ℝ) (x v : H) : Set H :=
  VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (f z : EReal)) x (gradient f x) v

/-- Definitional unfolding of `secondOrderSubdiff`. -/
theorem secondOrderSubdiff_def (f : H → ℝ) (x v : H) :
    secondOrderSubdiff f x v =
      VariationalAnalysis.innerSecondOrderSubdiff (fun z ↦ (f z : EReal)) x (gradient f x) v :=
  rfl

/-- Membership characterization for `secondOrderSubdiff`. -/
@[simp, grind =]
theorem mem_secondOrderSubdiff_iff {f : H → ℝ} {x v z : H} :
    z ∈ secondOrderSubdiff f x v ↔
      z ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (f y : EReal)) x (gradient f x) v :=
  Iff.rfl

/-- **Equation `(ct2.1)` (Mordukhovich scalarization formula)**: for $f \in C^{1,1}(D)$ on an open
set $D \subseteq H$ in finite dimensions and $\bar{x} \in D$,
$\partial^2 f(\bar{x})(v) = \partial \langle v, \nabla f \rangle(\bar{x})$. -/
theorem secondOrderSubdiff_eq_innerLimitingSubdiff_inner [FiniteDimensional ℝ H]
    {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {x : H} (hx : x ∈ D) (v : H) :
    secondOrderSubdiff f x v =
      VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (⟪v, gradient f y⟫_ℝ : EReal)) x :=
  VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_innerLimitingSubdiff_inner
    (hf.contDiffAt hD hx) (hf.locallyLipschitzAt_gradient hD hx) v

/-- **$C^2$ Hessian collapse**: if `f : H → ℝ` is $C^2$ at `x`, then
$\partial^2 f(x)(v) = \{D(\nabla f)(x)(v)\}$. -/
theorem secondOrderSubdiff_eq_singleton_hessian
    {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 2 f x) (v : H) :
    secondOrderSubdiff f x v = {fderiv ℝ (gradient f) x v} :=
  VariationalAnalysis.innerSecondOrderSubdiff_coe_eq_singleton_hessian_of_contDiffAt hf v

/-- **Nonemptiness of $\partial^2 f(x)(v)$** for $f \in C^{1,1}(D)$ on an open set $D$ in finite
dimensions: follows from the Clarke subdifferential convex-hull representation of
$\partial \langle v, \nabla f \rangle(x)$ and nonemptiness of the Clarke generalized gradient. -/
theorem secondOrderSubdiff_nonempty_of_isC11On [FiniteDimensional ℝ H]
    {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {x : H} (hx : x ∈ D) (v : H) :
    (secondOrderSubdiff f x v).Nonempty := by
  rw [secondOrderSubdiff_eq_innerLimitingSubdiff_inner hD hf hx v]
  have hLip : VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ⟪v, gradient f y⟫_ℝ) x := by
    rw [← VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt]
    exact ((innerSL ℝ v).lipschitzWith.locallyLipschitzAt (gradient f x)).comp
      (hf.locallyLipschitzAt_gradient hD hx)
  have hne :
      (VariationalAnalysis.clarkeGradSubdiff (fun y ↦ ⟪v, gradient f y⟫_ℝ) x).Nonempty := by
    obtain ⟨ξ, hξ⟩ := hLip.nonempty_clarkeSubdiff
    exact ⟨(InnerProductSpace.toDual ℝ H).symm ξ, by
      rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, ← toDual_eq_innerSL,
        LinearIsometryEquiv.apply_symm_apply]
      exact hξ⟩
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hLip] at hne
  exact convexHull_nonempty_iff.mp hne

/-- At direction `0`, $\partial^2 f(x)(0) = \{0\}$ for $f \in C^{1,1}(D)$ (`x ∈ D`). -/
theorem secondOrderSubdiff_zero_dir [FiniteDimensional ℝ H]
    {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {x : H} (hx : x ∈ D) :
    secondOrderSubdiff f x 0 = {0} := by
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨K, U, hU, hLip⟩ := hf.locallyLipschitzAt_gradient hD hx
    have hnorm := VariationalAnalysis.norm_le_of_mem_innerSecondOrderSubdiff
      (hf.contDiffAt hD hx) hU hLip hz
    simp only [norm_zero, mul_zero] at hnorm
    exact norm_le_zero_iff.mp hnorm
  · rintro rfl
    obtain ⟨z₀, hz₀⟩ := secondOrderSubdiff_nonempty_of_isC11On hD hf hx 0
    simpa using VariationalAnalysis.smul_mem_innerSecondOrderSubdiff (le_refl (0 : ℝ)) hz₀

/-- **Proposition 2.6 (i) (Positive homogeneity)**: for $f \in C^{1,1}(D)$ on an open set $D$ in
finite dimensions, $\bar{x} \in D$, and any $\lambda \ge 0$,
$\partial^2 f(\bar{x})(\lambda v) = \lambda \, \partial^2 f(\bar{x})(v)$ for all $v \in H$. -/
theorem secondOrderSubdiff_smul_nonneg [FiniteDimensional ℝ H]
    {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {x : H} (hx : x ∈ D)
    {c : ℝ} (hc : 0 ≤ c) (v : H) :
    secondOrderSubdiff f x (c • v) = (fun z ↦ c • z) '' secondOrderSubdiff f x v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, secondOrderSubdiff_zero_dir hD hf hx]
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro rfl
      obtain ⟨z₀, hz₀⟩ := secondOrderSubdiff_nonempty_of_isC11On hD hf hx v
      exact ⟨z₀, hz₀, zero_smul ℝ z₀⟩
    · rintro ⟨w, _, rfl⟩
      exact zero_smul ℝ w
  · ext z
    simp only [Set.mem_image]
    constructor
    · intro hz
      refine ⟨c⁻¹ • z, ?_, smul_inv_smul₀ hc_pos.ne' z⟩
      have h1 := VariationalAnalysis.smul_mem_innerSecondOrderSubdiff
        (inv_nonneg.mpr hc_pos.le) hz
      rwa [inv_smul_smul₀ hc_pos.ne'] at h1
    · rintro ⟨w, hw, rfl⟩
      exact VariationalAnalysis.smul_mem_innerSecondOrderSubdiff hc_pos.le hw

/-- **Proposition 2.6 (ii) (Local boundedness)**: for $f \in C^{1,1}(D)$ on open $D$,
$\bar{x} \in D$, and any $v \in H$, the mapping $x \mapsto \partial^2 f(x)(v)$ is locally bounded
around $\bar{x}$ (uniformly in $v$ on bounded direction sets). -/
theorem secondOrderSubdiff_locally_bounded
    {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {xBar : H} (hxBar : xBar ∈ D) :
    ∃ U ∈ 𝓝 xBar, ∃ K : ℝ≥0, ∀ x ∈ U, ∀ v : H, ∀ z ∈ secondOrderSubdiff f x v,
      ‖z‖ ≤ (K : ℝ) * ‖v‖ := by
  obtain ⟨K, V, hV, hLip⟩ := hf.locallyLipschitzAt_gradient hD hxBar
  have hU_mem : D ∩ interior V ∈ 𝓝 xBar :=
    Filter.inter_mem (hD.mem_nhds hxBar) (interior_mem_nhds.mpr hV)
  refine ⟨D ∩ interior V, hU_mem, K, fun x ⟨hxD, hxV⟩ v z hz ↦ ?_⟩
  have hVx : V ∈ 𝓝 x := Filter.mem_of_superset (isOpen_interior.mem_nhds hxV) interior_subset
  exact VariationalAnalysis.norm_le_of_mem_innerSecondOrderSubdiff
    (hf.contDiffAt hD hxD) hVx hLip hz

/-- **Proposition 2.6 (ii) (Graph closedness)**: if $f \in C^{1,1}(D)$ on open $D$, $\bar{x} \in D$,
$x_k \to \bar{x}$, $v_k \to v$, $z_k \to z^*$, and $z_k \in \partial^2 f(x_k)(v_k)$ for all $k$,
then $z^* \in \partial^2 f(\bar{x})(v)$. -/
theorem secondOrderSubdiff_graph_closed
    {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D) {xBar : H} (hxBar : xBar ∈ D)
    {xSeq vSeq zSeq : ℕ → H} {v zStar : H}
    (hx : Tendsto xSeq atTop (𝓝 xBar)) (hv : Tendsto vSeq atTop (𝓝 v))
    (hz : Tendsto zSeq atTop (𝓝 zStar))
    (hmem : ∀ k, zSeq k ∈ secondOrderSubdiff f (xSeq k) (vSeq k)) :
    zStar ∈ secondOrderSubdiff f xBar v := by
  have hgrad_cont : ContinuousAt (gradient f) xBar :=
    (hf.locallyLipschitzAt_gradient hD hxBar).continuousAt
  exact VariationalAnalysis.mem_innerSecondOrderSubdiff_of_tendsto
    hmem hx (hgrad_cont.tendsto.comp hx) hv hz

end SecondOrderSubdiff

/-! ### 3. Second-Order Taylor Formula for $C^{1,1}$ Functions (Theorem 2.7) -/

section TaylorC11

private lemma hasFDerivAt_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a x : H) :
    HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2) (innerSL ℝ (x - a)) x := by
  have h1 := ((hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const a)).const_mul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply]
  ring

private lemma innerLimitingSubdiff_sub_affine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → ℝ) (s' : H) (α : ℝ) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff
        (fun y ↦ ((g y - (⟪s', y⟫_ℝ + α) : ℝ) : EReal)) x =
      (fun u ↦ u - s') '' VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (g y : EReal)) x := by
  have hstep : ∀ (g₀ : H → ℝ) (s₀' : H) (α₀ : ℝ),
      VariationalAnalysis.innerLimitingSubdiff
          (fun y ↦ ((g₀ y - (⟪s₀', y⟫_ℝ + α₀) : ℝ) : EReal)) x ⊆
        (fun u ↦ u - s₀') ''
          VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (g₀ y : EReal)) x := by
    intro g₀ s₀' α₀ w hw
    refine ⟨w + s₀', ?_, add_sub_cancel_right w s₀'⟩
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_iff] at hw ⊢
    rcases hw with ⟨_, _, u, η, hmem, hu, hfu, hη⟩
    have haff_lim : Tendsto (fun n ↦ ⟪s₀', u n⟫_ℝ + α₀) atTop (𝓝 (⟪s₀', x⟫_ℝ + α₀)) :=
      ((tendsto_const_nhds.inner hu).add tendsto_const_nhds)
    have hg_lim : Tendsto (fun n ↦ g₀ (u n)) atTop (𝓝 (g₀ x)) := by
      have hsum := hfu.add haff_lim
      simp only [EReal.toReal_coe] at hsum
      simpa using hsum
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun n ↦ η n + innerSL ℝ s₀',
      fun n ↦ ?_, hu, ?_, ?_⟩
    · have hn := hmem n
      rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hn ⊢
      intro ε hε
      filter_upwards [hn ε hε] with y hy
      simp only [add_apply, innerSL_apply_apply, inner_sub_right] at hy ⊢
      linarith
    · simpa [EReal.toReal_coe] using hg_lim
    · simpa using hη.add tendsto_const_nhds
  ext w
  constructor
  · exact fun hw ↦ hstep g s' α hw
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun y ↦ (((g y - (⟪s', y⟫_ℝ + α)) - (⟪-s', y⟫_ℝ + -α) : ℝ) : EReal)) x := by
      convert hu using 2
      ext y
      congr 1
      simp only [inner_neg_left]
      ring
    rcases hstep (fun y ↦ g y - (⟪s', y⟫_ℝ + α)) (-s') (-α) hu' with ⟨v, hv, hvu⟩
    dsimp only at hvu
    have hv_eq : v = u - s' := by
      rw [← hvu, sub_neg_eq_add, add_sub_cancel_right]
    change u - s' ∈ _
    rwa [← hv_eq]

private lemma exists_inner_bounds_of_zero_mem_convexHull {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {d : H}
    (h0 : (0 : H) ∈ convexHull ℝ S) :
    (∃ y ∈ S, 0 ≤ ⟪y, d⟫_ℝ) ∧ (∃ y' ∈ S, ⟪y', d⟫_ℝ ≤ 0) := by
  constructor
  · by_contra hall
    push Not at hall
    have hconv : Convex ℝ {y : H | ⟪y, d⟫_ℝ < 0} := by
      intro x hx y hy a b ha hb hab
      rw [Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa using hy
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp only [add_zero] at hab
          subst hab
          simpa using hx
        · linarith [mul_neg_of_pos_of_neg ha_pos hx, mul_neg_of_pos_of_neg hb_pos hy]
    have hsub : convexHull ℝ S ⊆ {y : H | ⟪y, d⟫_ℝ < 0} :=
      convexHull_min (fun y hy ↦ hall y hy) hconv
    have hlt := hsub h0
    simp at hlt
  · by_contra hall
    push Not at hall
    have hconv : Convex ℝ {y : H | 0 < ⟪y, d⟫_ℝ} := by
      intro x hx y hy a b ha hb hab
      rw [Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa using hy
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp only [add_zero] at hab
          subst hab
          simpa using hx
        · linarith [mul_pos ha_pos hx, mul_pos hb_pos hy]
    have hsub : convexHull ℝ S ⊆ {y : H | 0 < ⟪y, d⟫_ℝ} :=
      convexHull_min (fun y hy ↦ hall y hy) hconv
    have hlt := hsub h0
    simp at hlt

/-- **Theorem 2.7 (Second-order Taylor / mean-value inequality for $C^{1,1}$ functions)**:
let $f \in C^{1,1}(D)$ on an open set $D \subseteq H$ in finite dimensions and $[a, b] \subseteq D$.
Then there exist $\xi \in [a, b]$ with $z \in \partial^2 f(\xi)(b - a)$ and $\xi' \in [a, b]$ with
$z' \in \partial^2 f(\xi')(b - a)$ such that
$$\frac{1}{2} \langle z', b - a \rangle \le f(b) - f(a) - \langle \nabla f(a), b - a \rangle
  \le \frac{1}{2} \langle z, b - a \rangle.$$ -/
theorem secondOrder_taylor_c11 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {f : H → ℝ} {D : Set H} (hD : IsOpen D) (hf : IsC11On f D)
    {a b : H} (hab : segment ℝ a b ⊆ D) :
    (∃ ξ ∈ segment ℝ a b, ∃ z ∈ secondOrderSubdiff f ξ (b - a),
      f b - f a - ⟪gradient f a, b - a⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪z, b - a⟫_ℝ) ∧
    (∃ ξ' ∈ segment ℝ a b, ∃ z' ∈ secondOrderSubdiff f ξ' (b - a),
      (1 / 2 : ℝ) * ⟪z', b - a⟫_ℝ ≤ f b - f a - ⟪gradient f a, b - a⟫_ℝ) := by
  by_cases heq : a = b
  · subst heq
    have haD : a ∈ D := hab (left_mem_segment ℝ a a)
    have h0 : (0 : H) ∈ secondOrderSubdiff f a (a - a) := by
      rw [sub_self, secondOrderSubdiff_zero_dir hD hf haD]
      exact Set.mem_singleton 0
    exact ⟨⟨a, left_mem_segment ℝ a a, 0, h0, by simp⟩,
      ⟨a, left_mem_segment ℝ a a, 0, h0, by simp⟩⟩
  · set d : H := b - a
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have hd_sq_ne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_norm_pos.ne'
    set rem : ℝ := f b - f a - ⟪gradient f a, d⟫_ℝ
    set c : ℝ := 2 * rem / ‖d‖ ^ 2
    let φ : H → ℝ := fun x ↦ f x - ⟪gradient f a, x - a⟫_ℝ - c * ((1 / 2 : ℝ) * ‖x - a‖ ^ 2)
    have hφ_hasGrad : ∀ x ∈ D,
        HasGradientAt φ (gradient f x - gradient f a - c • (x - a)) x := by
      intro x hx
      have hd1 : HasGradientAt f (gradient f x) x :=
        (hf.differentiableAt hD hx).hasGradientAt
      have hd2 : HasGradientAt (fun y : H ↦ ⟪gradient f a, y - a⟫_ℝ) (gradient f a) x := by
        rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
        exact (innerSL ℝ (gradient f a)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
      have hd3 : HasGradientAt (fun y : H ↦ c * ((1 / 2 : ℝ) * ‖y - a‖ ^ 2))
          (c • (x - a)) x := by
        rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
        have h3 := (hasFDerivAt_half_norm_sub_sq a x).const_mul c
        refine h3.congr_fderiv ?_
        ext v
        simp
      rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_sub]
      exact ((hasGradientAt_iff_hasFDerivAt.mp hd1).sub
        (hasGradientAt_iff_hasFDerivAt.mp hd2)).sub
        (hasGradientAt_iff_hasFDerivAt.mp hd3)
    have hφ_grad : ∀ x ∈ D, gradient φ x = gradient f x - gradient f a - c • (x - a) :=
      fun x hx ↦ (hφ_hasGrad x hx).gradient
    have hφ_a : φ a = f a := by simp [φ]
    have hφ_b : φ b = f a := by
      dsimp only [φ]
      have hba : b - a = d := rfl
      rw [hba]
      have hc_mul : c * ((1 / 2 : ℝ) * ‖d‖ ^ 2) = rem := by
        dsimp only [c]
        field_simp [hd_sq_ne]
      rw [hc_mul]
      dsimp only [rem]
      ring
    let g : ℝ → ℝ := fun t ↦ φ (a + t • d)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (⟪gradient φ (a + t • d), d⟫_ℝ) t := by
      intro t ht
      have hmem : a + t • d ∈ segment ℝ a b := by
        rw [segment_eq_image']
        exact ⟨t, ht, rfl⟩
      have hmemD : a + t • d ∈ D := hab hmem
      have hφ_at : HasFDerivAt φ (innerSL ℝ (gradient φ (a + t • d))) (a + t • d) := by
        rw [← toDual_eq_innerSL, ← hasGradientAt_iff_hasFDerivAt, hφ_grad (a + t • d) hmemD]
        exact hφ_hasGrad (a + t • d) hmemD
      have hline : HasDerivAt (fun s : ℝ ↦ a + s • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add a
      have hcomp := HasFDerivAt.comp_hasDerivAt t hφ_at hline
      simpa [g, Function.comp_def, innerSL_apply_apply] using hcomp
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := fun t ht ↦
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have hg01 : g 0 = g 1 := by
      have h0 : a + (0 : ℝ) • d = a := by simp
      have h1 : a + (1 : ℝ) • d = b := by simp [d]
      simp only [g, h0, h1, hφ_a, hφ_b]
    obtain ⟨t₀, ht₀, hg_zero⟩ := exists_hasDerivAt_eq_zero zero_lt_one hg_cont hg01
      fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht)
    set b₀ : H := a + t₀ • d
    have hb₀_ne : a ≠ b₀ := by
      intro h
      have hsmul : t₀ • d = 0 := by
        have h' : b₀ - a = 0 := by rw [← h, sub_self]
        simpa [b₀] using h'
      rcases smul_eq_zero.mp hsmul with ht0 | hd0
      · linarith [ht₀.1]
      · exact hd_ne hd0
    have hseg_sub : segment ℝ a b₀ ⊆ segment ℝ a b := by
      intro x hx
      rw [segment_eq_image'] at hx ⊢
      rcases hx with ⟨s, hs, rfl⟩
      refine ⟨s * t₀, ⟨mul_nonneg hs.1 ht₀.1.le, ?_⟩, ?_⟩
      · calc s * t₀ ≤ 1 * 1 := mul_le_mul hs.2 ht₀.2.le ht₀.1.le zero_le_one
          _ = 1 := one_mul 1
      · dsimp only [b₀]
        rw [add_sub_cancel_left, smul_smul]
    let ψ : H → ℝ := fun x ↦
      ⟪gradient f x, d⟫_ℝ - (⟪c • d, x⟫_ℝ + (⟪gradient f a, d⟫_ℝ - ⟪c • a, d⟫_ℝ))
    have hψ_eq : ∀ x ∈ D, ψ x = ⟪gradient φ x, d⟫_ℝ := by
      intro x hx
      rw [hφ_grad x hx]
      have h1 : ⟪c • d, x⟫_ℝ = c * ⟪x, d⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      have h2 : ⟪c • a, d⟫_ℝ = c * ⟪a, d⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real]
      change ⟪gradient f x, d⟫_ℝ - (⟪c • d, x⟫_ℝ + (⟪gradient f a, d⟫_ℝ - ⟪c • a, d⟫_ℝ)) =
        ⟪gradient f x - gradient f a - c • (x - a), d⟫_ℝ
      rw [h1, h2, inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        inner_sub_left x a d]
      ring
    have hψ_a : ψ a = 0 := by
      rw [hψ_eq a (hab (left_mem_segment ℝ a b)), hφ_grad a (hab (left_mem_segment ℝ a b))]
      simp
    have hψ_b₀ : ψ b₀ = 0 := by
      rw [hψ_eq b₀ (hab (hseg_sub (right_mem_segment ℝ a b₀)))]
      exact hg_zero
    have hψ_lip : ∀ x ∈ segment ℝ a b₀, VariationalAnalysis.IsLocallyLipschitzAt ψ x := by
      intro x hx
      have hxD : x ∈ D := hab (hseg_sub hx)
      rw [← VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt]
      obtain ⟨K, U, hU, hLip⟩ := hf.locallyLipschitzAt_gradient hD hxD
      refine ⟨K * ‖d‖₊ + ‖c • d‖₊, U, hU, fun y hy z hz ↦ ?_⟩
      have hsub_eq : ψ y - ψ z = ⟪gradient f y - gradient f z, d⟫_ℝ - ⟪c • d, y - z⟫_ℝ := by
        change (⟪gradient f y, d⟫_ℝ - (⟪c • d, y⟫_ℝ + (⟪gradient f a, d⟫_ℝ - ⟪c • a, d⟫_ℝ))) -
          (⟪gradient f z, d⟫_ℝ - (⟪c • d, z⟫_ℝ + (⟪gradient f a, d⟫_ℝ - ⟪c • a, d⟫_ℝ))) = _
        rw [inner_sub_left, inner_sub_right (c • d) y z]
        ring
      rw [edist_dist, edist_dist, Real.dist_eq, hsub_eq]
      have hterm1 : |⟪gradient f y - gradient f z, d⟫_ℝ| ≤
          (K : ℝ) * ‖d‖ * dist y z := by
        calc |⟪gradient f y - gradient f z, d⟫_ℝ|
            ≤ ‖gradient f y - gradient f z‖ * ‖d‖ := abs_real_inner_le_norm _ _
          _ ≤ ((K : ℝ) * dist y z) * ‖d‖ := by
              have h1 := hLip.dist_le_mul y hy z hz
              rw [dist_eq_norm] at h1
              exact mul_le_mul_of_nonneg_right h1 (norm_nonneg d)
          _ = (K : ℝ) * ‖d‖ * dist y z := by ring
      have hterm2 : |⟪c • d, y - z⟫_ℝ| ≤ ‖c • d‖ * dist y z := by
        rw [dist_eq_norm]
        exact abs_real_inner_le_norm _ _
      have htri : |⟪gradient f y - gradient f z, d⟫_ℝ - ⟪c • d, y - z⟫_ℝ| ≤
          ((K * ‖d‖₊ + ‖c • d‖₊ : ℝ≥0) : ℝ) * dist y z := by
        have h1 := abs_sub ⟪gradient f y - gradient f z, d⟫_ℝ ⟪c • d, y - z⟫_ℝ
        push_cast
        linarith
      exact (ENNReal.ofReal_le_ofReal htri).trans_eq (by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal])
    obtain ⟨ξ, hξ_open, η, hη_clarke, hlebourg⟩ :=
      VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq hb₀_ne hψ_lip
    have hξ_seg : ξ ∈ segment ℝ a b := hseg_sub (openSegment_subset_segment ℝ a b₀ hξ_open)
    have hξD : ξ ∈ D := hab hξ_seg
    have hη_d : η d = 0 := by
      have hb₀_sub : b₀ - a = t₀ • d := add_sub_cancel_left a (t₀ • d)
      rw [hψ_b₀, hψ_a, sub_self, hb₀_sub, map_smul, smul_eq_mul] at hlebourg
      exact (mul_eq_zero.mp hlebourg.symm).resolve_left ht₀.1.ne'
    let w : H := (InnerProductSpace.toDual ℝ H).symm η
    have hw_inner : ⟪w, d⟫_ℝ = 0 := by
      dsimp only [w]
      rw [InnerProductSpace.toDual_symm_apply]
      exact hη_d
    have hw_clarke : w ∈ VariationalAnalysis.clarkeGradSubdiff ψ ξ := by
      rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, ← toDual_eq_innerSL]
      dsimp only [w]
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hη_clarke
    have hψ_lip_ξ := hψ_lip ξ (openSegment_subset_segment ℝ a b₀ hξ_open)
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hψ_lip_ξ]
      at hw_clarke
    dsimp only [ψ] at hw_clarke
    rw [innerLimitingSubdiff_sub_affine] at hw_clarke
    have hsubdiff_eq :
        VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (⟪gradient f y, d⟫_ℝ : EReal)) ξ =
          secondOrderSubdiff f ξ d := by
      have hcomm : (fun y ↦ (⟪gradient f y, d⟫_ℝ : EReal)) =
          fun y ↦ (⟪d, gradient f y⟫_ℝ : EReal) :=
        funext fun y ↦ congrArg Real.toEReal (real_inner_comm _ _)
      rw [hcomm, ← secondOrderSubdiff_eq_innerLimitingSubdiff_inner hD hf hξD d]
    rw [hsubdiff_eq] at hw_clarke
    have h0_mem :
        (0 : H) ∈ convexHull ℝ ((fun u ↦ u - (w + c • d)) '' secondOrderSubdiff f ξ d) := by
      have himg : ((fun u ↦ u - (w + c • d)) '' secondOrderSubdiff f ξ d) =
          (fun y ↦ y - w) '' ((fun u ↦ u - c • d) '' secondOrderSubdiff f ξ d) := by
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u - c • d, ⟨u, hu, rfl⟩, by abel⟩
        · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, by abel⟩
      rw [himg]
      have haff_map : (fun y : H ↦ y - w) = ⇑(AffineMap.id ℝ H - AffineMap.const ℝ H w) := rfl
      rw [haff_map, ← AffineMap.image_convexHull]
      exact ⟨w, hw_clarke, by simp⟩
    obtain ⟨⟨y₁, hy₁, hy₁_ge⟩, ⟨y₂, hy₂, hy₂_le⟩⟩ :=
      exists_inner_bounds_of_zero_mem_convexHull (d := d) h0_mem
    rcases hy₁ with ⟨z₁, hz₁, rfl⟩
    rcases hy₂ with ⟨z₂, hz₂, rfl⟩
    have hc_norm : c * ‖d‖ ^ 2 = 2 * rem := by
      dsimp only [c]
      field_simp [hd_sq_ne]
    have hcalc₁ : 2 * rem ≤ ⟪z₁, d⟫_ℝ := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, hw_inner] at hy₁_ge
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, zero_add] at hy₁_ge
      linarith
    have hcalc₂ : ⟪z₂, d⟫_ℝ ≤ 2 * rem := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, hw_inner] at hy₂_le
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, zero_add] at hy₂_le
      linarith
    exact ⟨⟨ξ, hξ_seg, z₁, hz₁, by dsimp only [rem, d] at hcalc₁; linarith⟩,
      ⟨ξ, hξ_seg, z₂, hz₂, by dsimp only [rem, d] at hcalc₂; linarith⟩⟩

end TaylorC11

/-! ### 4. Unconstrained Second-Order Optimality Conditions (Theorems 2.8 & 2.9) -/

section Unconstrained

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Theorem 2.8 (Chieu–Lee–Yen 2017, Theorem 3.7)**: if $f \in C^{1,1}(H)$ attains a local
minimum at $\bar{x} \in H$, then $\nabla f(\bar{x}) = 0$ and for every direction $v \in H$,
there exists $z \in \partial^2 f(\bar{x})(v)$ with $\langle z, v \rangle \ge 0$. -/
theorem unconstrained_secondOrder_necessary {f : H → ℝ} (hf : IsC11 f) {xBar : H}
    (hmin : IsLocalMin f xBar) :
    gradient f xBar = 0 ∧
      ∀ v : H, ∃ z ∈ secondOrderSubdiff f xBar v, 0 ≤ ⟪z, v⟫_ℝ := by
  have hgrad0 : gradient f xBar = 0 := by
    have hf0 : fderiv ℝ f xBar = 0 := hmin.fderiv_eq_zero
    rw [gradient, hf0, map_zero]
  refine ⟨hgrad0, fun v ↦ ?_⟩
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_tendsto : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_tendsto : Tendsto (fun k ↦ xBar + t k • v) atTop (𝓝 xBar) := by
    have hsmul : Tendsto (fun k ↦ t k • v) atTop (𝓝 ((0 : ℝ) • v)) :=
      ht_tendsto.smul tendsto_const_nhds
    rw [zero_smul] at hsmul
    simpa using tendsto_const_nhds.add hsmul
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_tendsto.eventually hmin)
  have hex : ∀ k : ℕ, ∃ ξk ∈ segment ℝ xBar (xBar + t (k + N) • v),
      ∃ w ∈ secondOrderSubdiff f ξk v, 0 ≤ ⟪w, v⟫_ℝ := by
    intro k
    obtain ⟨ξk, hξk, z, hz, hineq⟩ := (secondOrder_taylor_c11 isOpen_univ (hf.isC11On Set.univ)
      (Set.subset_univ (segment ℝ xBar (xBar + t (k + N) • v)))).1
    have hdiff : xBar + t (k + N) • v - xBar = t (k + N) • v := add_sub_cancel_left xBar _
    rw [hgrad0, inner_zero_left, sub_zero] at hineq
    rw [hdiff] at hineq hz
    have hfk : 0 ≤ f (xBar + t (k + N) • v) - f xBar :=
      sub_nonneg.mpr (hN (k + N) (Nat.le_add_left N k))
    have hz_smul : z ∈ (fun w ↦ t (k + N) • w) '' secondOrderSubdiff f ξk v := by
      rwa [← secondOrderSubdiff_smul_nonneg isOpen_univ (hf.isC11On Set.univ)
        (Set.mem_univ ξk) (ht_pos (k + N)).le v]
    rcases hz_smul with ⟨w, hw, rfl⟩
    refine ⟨ξk, hξk, w, hw, ?_⟩
    rw [inner_smul_left, inner_smul_right] at hineq
    simp only [RCLike.conj_to_real] at hineq
    have hsq : 0 < t (k + N) * t (k + N) := mul_pos (ht_pos (k + N)) (ht_pos (k + N))
    have hmul : 0 ≤ (1 / 2 : ℝ) * (t (k + N) * (t (k + N) * ⟪w, v⟫_ℝ)) := hfk.trans hineq
    nlinarith
  choose ξSeq hξ_seg wSeq hw_mem hw_ge using hex
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_rhs : Tendsto (fun k ↦ t (k + N) * ‖v‖) atTop (𝓝 0) := by
      simpa using (ht_tendsto.comp (tendsto_add_atTop_nat N)).mul tendsto_const_nhds
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_rhs
    have hk_seg := hξ_seg k
    rw [segment_eq_image'] at hk_seg
    rcases hk_seg with ⟨s, hs, hs_eq⟩
    have hsub : ξSeq k - xBar = (s * t (k + N)) • v := by
      rw [← hs_eq, add_sub_cancel_left, add_sub_cancel_left, smul_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 (ht_pos (k + N)).le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (ht_pos (k + N)).le hs.2) (norm_nonneg v)
  obtain ⟨U, hU, K, hK⟩ := secondOrderSubdiff_locally_bounded isOpen_univ (hf.isC11On Set.univ)
    (Set.mem_univ xBar)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hξ_tendsto.eventually hU)
  obtain ⟨zStar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : H) ((K : ℝ) * ‖v‖)).tendsto_subseq fun k ↦
      mem_closedBall_zero_iff.mpr
        (hK (ξSeq (k + M)) (hM (k + M) (Nat.le_add_left M k)) v
          (wSeq (k + M)) (hw_mem (k + M)))
  refine ⟨zStar, secondOrderSubdiff_graph_closed isOpen_univ (hf.isC11On Set.univ)
    (Set.mem_univ xBar)
    ((hξ_tendsto.comp (tendsto_add_atTop_nat M)).comp hφ_mono.tendsto_atTop)
    tendsto_const_nhds hφ_lim fun k ↦ hw_mem (φ k + M), ?_⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hφ_lim.inner tendsto_const_nhds)
    (Eventually.of_forall fun k ↦ hw_ge (φ k + M))

/-- **Theorem 2.9 (Chieu–Lee–Yen 2017, Corollary 4.8)**: let $f \in C^{1,1}(H)$ and $\bar{x} \in H$.
If $\nabla f(\bar{x}) = 0$ and $\langle z, v \rangle > 0$ for every $v \in H \setminus \{0\}$ and
every $z \in \partial^2 f(\bar{x})(v)$, then $\bar{x}$ is a strict local minimizer of $f$ on $H$. -/
theorem unconstrained_secondOrder_sufficient {f : H → ℝ} (hf : IsC11 f) {xBar : H}
    (hgrad0 : gradient f xBar = 0)
    (hpos : ∀ v : H, v ≠ 0 → ∀ z ∈ secondOrderSubdiff f xBar v, 0 < ⟪z, v⟫_ℝ) :
    ∀ᶠ x in 𝓝 xBar, x ≠ xBar → f xBar < f x := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex : ∀ k : ℕ, ∃ x ∈ Metric.ball xBar (1 / ((k : ℝ) + 1)),
      x ≠ xBar ∧ f x ≤ f xBar := fun k ↦ by
    have hfreq := hnot.and_eventually
      (Metric.ball_mem_nhds xBar (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    obtain ⟨x, hx_not, hx_ball⟩ := hfreq.exists
    push Not at hx_not
    exact ⟨x, hx_ball, hx_not.1, hx_not.2⟩
  choose xSeq hx_ball hx_ne hx_le using hex
  let t : ℕ → ℝ := fun k ↦ ‖xSeq k - xBar‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne k))
  let vSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (xSeq k - xBar)
  have hv_norm : ∀ k, ‖vSeq k‖ = 1 := fun k ↦ by
    dsimp only [vSeq, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx_ne k)))]
  obtain ⟨v, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : H) 1).tendsto_subseq fun k ↦
      mem_closedBall_zero_iff.mpr (hv_norm k).le
  have hv_ne : v ≠ 0 := by
    have hnorm1 : ‖v‖ = 1 := by
      have hlim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 ‖v‖) := by
        simpa [hv_norm] using hφ_lim.norm
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    exact norm_ne_zero_iff.mp (by rw [hnorm1]; exact one_ne_zero)
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖xSeq k - xBar‖ ≤ 1 / ((k : ℝ) + 1)
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp (hx_ball k)).le
  have hclaim : ∀ k : ℕ, ∃ ξk ∈ segment ℝ xBar (xSeq (φ k)),
      ∃ z' ∈ secondOrderSubdiff f ξk (vSeq (φ k)), ⟪z', vSeq (φ k)⟫_ℝ ≤ 0 := by
    intro k
    obtain ⟨ξk, hξk, z, hz, hineq⟩ := (secondOrder_taylor_c11 isOpen_univ (hf.isC11On Set.univ)
      (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2
    rw [hgrad0, inner_zero_left, sub_zero] at hineq
    have hx_eq : xSeq (φ k) - xBar = t (φ k) • vSeq (φ k) := by
      dsimp only [vSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul]
    rw [hx_eq] at hz hineq
    have hz_smul : z ∈ (fun w ↦ t (φ k) • w) '' secondOrderSubdiff f ξk (vSeq (φ k)) := by
      rwa [← secondOrderSubdiff_smul_nonneg isOpen_univ (hf.isC11On Set.univ)
        (Set.mem_univ ξk) (ht_pos (φ k)).le (vSeq (φ k))]
    rcases hz_smul with ⟨z', hz', rfl⟩
    refine ⟨ξk, hξk, z', hz', ?_⟩
    rw [inner_smul_left, inner_smul_right] at hineq
    simp only [RCLike.conj_to_real] at hineq
    have hsq : 0 < t (φ k) * t (φ k) := mul_pos (ht_pos (φ k)) (ht_pos (φ k))
    have hle0 : f (xSeq (φ k)) - f xBar ≤ 0 := sub_nonpos.mpr (hx_le (φ k))
    nlinarith
  choose ξSeq hξ_seg z'Seq hz'_mem hz'_le using hclaim
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (ht_tendsto.comp hφ_mono.tendsto_atTop)
    have hk_seg := hξ_seg k
    rw [segment_eq_image'] at hk_seg
    rcases hk_seg with ⟨s, hs, hs_eq⟩
    have hsub : ξSeq k - xBar = s • (xSeq (φ k) - xBar) := by
      rw [← hs_eq, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  obtain ⟨U, hU, K, hK⟩ := secondOrderSubdiff_locally_bounded isOpen_univ (hf.isC11On Set.univ)
    (Set.mem_univ xBar)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hξ_tendsto.eventually hU)
  obtain ⟨zStar, _, ψsub, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : H) (K : ℝ)).tendsto_subseq fun k ↦
      mem_closedBall_zero_iff.mpr <| by
        have hb := hK (ξSeq (k + M)) (hM (k + M) (Nat.le_add_left M k)) (vSeq (φ (k + M)))
          (z'Seq (k + M)) (hz'_mem (k + M))
        rwa [hv_norm, mul_one] at hb
  have hzStar_mem : zStar ∈ secondOrderSubdiff f xBar v :=
    secondOrderSubdiff_graph_closed isOpen_univ (hf.isC11On Set.univ) (Set.mem_univ xBar)
      ((hξ_tendsto.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop)
      ((hφ_lim.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop)
      hψ_lim fun k ↦ hz'_mem (ψsub k + M)
  have hzStar_le : ⟪zStar, v⟫_ℝ ≤ 0 :=
    le_of_tendsto'
      (hψ_lim.inner ((hφ_lim.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop))
      fun k ↦ hz'_le (ψsub k + M)
  linarith [hpos v hv_ne zStar hzStar_mem]

end Unconstrained

end Papers.arxiv_2412_19557
