module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# Core Carriers, Convex Peano Curves, Souls, Nets, and Section 1.4

Foundational planar geometry, set-sequence operations, convex Peano curve predicates, Section 1.4
preliminaries, and $\varrho$-convex soul, net, and station families for Paszkiewicz's convex Peano
curve construction under standard Lean axioms.

## Main declarations

* `Plane`, `pt`, `swapXYLIE`, `swapXY`, `reflectXLIE`, `reflectX`: Euclidean plane $\mathbb{R}^2$,
  point constructor, and isometric symmetries $I_{xy}$, $I_x$.
* `projX`, `projY`, `diamX`, `diamY`, `seqDiam`, `seqDiamX`, `seqDiamY`: coordinate projections,
  directional diameters $d_x, d_y$, and sequence maximum diameters.
* `compactConvexBodies`, `AreSeparated`, `seqUnion`, `seqFullUnion`, `IsSetPopulation`: compact
  convex bodies $\mathcal{T}$, separated sets, contiguous unions, and set populations.
* `IsConvexPeanoCurve`, `IsNonResting`, `isConvexPeanoCurve_iff_closed_subintervals`,
  `hausdorff_compact_iff_cantorSet_image`, `exists_compact_refining_closed_cover`: convex Peano
  curves, non-resting maps, Cantor-set characterization, and refining closed covers.
* `IsSoul`, `allSouls`, `discsOfRadius`, `IsRhoConvexAt`, `rhoConvexFamily`, `soulFamilyRho`,
  `soulFamilyRhoSigma`, `IsNet`, `IsRelNet`, `IsStation`: souls $\tau_0$, $\mathcal{F}_\varrho$,
  $\tau_\varrho$, $\tau_{\varrho\sigma}$, nets, relative nets, and stations.

## Source correspondence

* `IsConvexPeanoCurve`, `compactConvexBodies`, `IsSetPopulation`:  and Section 1.3.
* `hausdorff_compact_iff_cantorSet_image`, `exists_compact_refining_closed_cover`: ,
  .
* `IsNonResting`, `IsSoul`, `allSouls`, `AreSeparated`: line 541, , line 684.
* `discsOfRadius`, `IsRhoConvexAt`, `rhoConvexFamily`, `diamX`, `diamY`, `soulFamilyRho`,
  `soulFamilyRhoSigma`, `IsNet`, `IsStation`, `IsRelNet`: , ,
  , lines 1814–1818.
* `interior_inter_open_nonempty`, `diff_eq_inter_diff_inter`: ,
  .

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2407_03016

/-! ### 1. Euclidean plane carrier, symmetries, projections, and diameters -/

/-- The Euclidean plane $\mathbb{R}^2$ equipped with the standard $\ell^2$ inner product. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point $(x, y)$ in the Euclidean plane `Plane`. -/
noncomputable def pt (x y : ℝ) : Plane := !₂[x, y]

theorem pt_def (x y : ℝ) : pt x y = !₂[x, y] := by rfl
@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := by rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := by rfl
@[simp] theorem pt_eta (p : Plane) : pt (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
@[simp] theorem pt_zero_zero : pt 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem pt_inj {x₁ y₁ x₂ y₂ : ℝ} : pt x₁ y₁ = pt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
    fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩
@[simp] theorem norm_sq_pt (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pt_zero, pt_one]
@[simp] theorem dist_sq_pt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
@[simp] theorem inner_pt (x₁ y₁ x₂ y₂ : ℝ) :
    @inner ℝ Plane _ (pt x₁ y₁) (pt x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one]; simp [mul_comm]
theorem continuous_coord_zero : Continuous (fun p : Plane ↦ p 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
theorem continuous_coord_one : Continuous (fun p : Plane ↦ p 1) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
theorem continuous_pt : Continuous (fun xy : ℝ × ℝ ↦ pt xy.1 xy.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
theorem abs_coord_zero_le_norm (p : Plane) : |p 0| ≤ ‖p‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg (p 1)]
theorem abs_coord_one_le_norm (p : Plane) : |p 1| ≤ ‖p‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg (p 0)]

private theorem lie_isCompact_image (e : Plane ≃ₗᵢ[ℝ] Plane) {s : Set Plane} :
    IsCompact (e '' s) ↔ IsCompact s := e.toHomeomorph.isCompact_image
private theorem lie_isBounded_image (e : Plane ≃ₗᵢ[ℝ] Plane) {s : Set Plane} :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  simp only [Metric.isBounded_iff, Set.forall_mem_image, e.dist_map]
private theorem lie_convex_image (e : Plane ≃ₗᵢ[ℝ] Plane) {s : Set Plane} :
    Convex ℝ (e '' s) ↔ Convex ℝ s :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.linear_image e.symm.toLinearMap,
    fun h ↦ h.linear_image e.toLinearMap⟩
private theorem lie_image_interior (e : Plane ≃ₗᵢ[ℝ] Plane) (s : Set Plane) :
    e '' interior s = interior (e '' s) := e.toHomeomorph.image_interior s
private theorem lie_image_frontier (e : Plane ≃ₗᵢ[ℝ] Plane) (s : Set Plane) :
    e '' frontier s = frontier (e '' s) := e.toHomeomorph.image_frontier s
private theorem lie_image_closedBall (e : Plane ≃ₗᵢ[ℝ] Plane) (x : Plane) (r : ℝ) :
    e '' Metric.closedBall x r = Metric.closedBall (e x) r := by
  ext y; simp only [Set.mem_image, Metric.mem_closedBall]
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ (e.dist_map z x).trans_le hz,
    fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  rw [← e.dist_map, e.apply_symm_apply]; exact hy

/-- Linear isometric equivalence transposing the two coordinates $(x, y) \mapsto (y, x)$. -/
noncomputable def swapXYLIE : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := pt (p 1) (p 0)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  invFun p := pt (p 1) (p 0)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖pt (p 1) (p 0)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_pt, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_comm]

/-- Coordinate transposition $I_{xy}(x, y) = (y, x)$ on `Plane`. -/
noncomputable def swapXY : Plane → Plane := swapXYLIE

theorem swapXY_def : swapXY = swapXYLIE := by rfl
@[simp] theorem coe_swapXYLIE : (swapXYLIE : Plane → Plane) = swapXY := by rfl
@[simp] theorem swapXY_coord_zero (p : Plane) : swapXY p 0 = p 1 := by rfl
@[simp] theorem swapXY_coord_one (p : Plane) : swapXY p 1 = p 0 := by rfl
@[simp] theorem swapXY_pt (x y : ℝ) : swapXY (pt x y) = pt y x := by ext i; fin_cases i <;> rfl
@[simp] theorem swapXY_swapXY (p : Plane) : swapXY (swapXY p) = p := swapXYLIE.left_inv p
theorem swapXY_involutive : Function.Involutive swapXY := swapXY_swapXY
theorem swapXY_injective : Function.Injective swapXY := swapXY_involutive.injective
theorem continuous_swapXY : Continuous swapXY := swapXYLIE.continuous
theorem isometry_swapXY : Isometry swapXY := swapXYLIE.isometry
@[simp] theorem image_swapXY_image_swapXY (s : Set Plane) : swapXY '' (swapXY '' s) = s := by
  rw [Set.image_image]; simp
@[simp] theorem isCompact_image_swapXY {s : Set Plane} : IsCompact (swapXY '' s) ↔ IsCompact s :=
  swapXYLIE.toHomeomorph.isCompact_image
@[simp] theorem isClosed_image_swapXY {s : Set Plane} : IsClosed (swapXY '' s) ↔ IsClosed s :=
  swapXYLIE.toHomeomorph.isClosed_image
@[simp] theorem isBounded_image_swapXY {s : Set Plane} :
    Bornology.IsBounded (swapXY '' s) ↔ Bornology.IsBounded s := by
  rw [← coe_swapXYLIE]; exact lie_isBounded_image swapXYLIE
@[simp] theorem convex_image_swapXY {s : Set Plane} : Convex ℝ (swapXY '' s) ↔ Convex ℝ s := by
  rw [← coe_swapXYLIE]; exact lie_convex_image swapXYLIE
theorem image_swapXY_interior (s : Set Plane) : swapXY '' interior s = interior (swapXY '' s) :=
  swapXYLIE.toHomeomorph.image_interior s
theorem image_swapXY_frontier (s : Set Plane) : swapXY '' frontier s = frontier (swapXY '' s) :=
  swapXYLIE.toHomeomorph.image_frontier s
theorem image_swapXY_closedBall (x : Plane) (r : ℝ) :
    swapXY '' Metric.closedBall x r = Metric.closedBall (swapXY x) r := by
  rw [← coe_swapXYLIE]; exact lie_image_closedBall swapXYLIE x r
@[simp] theorem diam_image_swapXY (s : Set Plane) : Metric.diam (swapXY '' s) = Metric.diam s :=
  isometry_swapXY.diam_image s

/-- Linear isometric equivalence reflecting the first coordinate $(x, y) \mapsto (-x, y)$. -/
noncomputable def reflectXLIE : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := pt (-p 0) (p 1)
  map_add' p q := by
    ext i; fin_cases i
    · simp [add_comm]
    · simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  invFun p := pt (-p 0) (p 1)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖pt (-p 0) (p 1)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_pt, neg_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Horizontal reflection $I_x(x, y) = (-x, y)$ on `Plane`. -/
noncomputable def reflectX : Plane → Plane := reflectXLIE

theorem reflectX_def : reflectX = reflectXLIE := by rfl
@[simp] theorem coe_reflectXLIE : (reflectXLIE : Plane → Plane) = reflectX := by rfl
@[simp] theorem reflectX_coord_zero (p : Plane) : reflectX p 0 = -p 0 := by rfl
@[simp] theorem reflectX_coord_one (p : Plane) : reflectX p 1 = p 1 := by rfl
@[simp] theorem reflectX_pt (x y : ℝ) : reflectX (pt x y) = pt (-x) y := by
  ext i; fin_cases i <;> rfl
@[simp] theorem reflectX_reflectX (p : Plane) : reflectX (reflectX p) = p :=
  reflectXLIE.left_inv p
theorem reflectX_involutive : Function.Involutive reflectX := reflectX_reflectX
theorem reflectX_injective : Function.Injective reflectX := reflectX_involutive.injective
theorem continuous_reflectX : Continuous reflectX := reflectXLIE.continuous
theorem isometry_reflectX : Isometry reflectX := reflectXLIE.isometry
@[simp] theorem image_reflectX_image_reflectX (s : Set Plane) :
    reflectX '' (reflectX '' s) = s := by rw [Set.image_image]; simp
@[simp] theorem isCompact_image_reflectX {s : Set Plane} :
    IsCompact (reflectX '' s) ↔ IsCompact s := reflectXLIE.toHomeomorph.isCompact_image
@[simp] theorem isClosed_image_reflectX {s : Set Plane} : IsClosed (reflectX '' s) ↔ IsClosed s :=
  reflectXLIE.toHomeomorph.isClosed_image
@[simp] theorem isBounded_image_reflectX {s : Set Plane} :
    Bornology.IsBounded (reflectX '' s) ↔ Bornology.IsBounded s := by
  rw [← coe_reflectXLIE]; exact lie_isBounded_image reflectXLIE
@[simp] theorem convex_image_reflectX {s : Set Plane} : Convex ℝ (reflectX '' s) ↔ Convex ℝ s := by
  rw [← coe_reflectXLIE]; exact lie_convex_image reflectXLIE
theorem image_reflectX_interior (s : Set Plane) :
    reflectX '' interior s = interior (reflectX '' s) := reflectXLIE.toHomeomorph.image_interior s
theorem image_reflectX_frontier (s : Set Plane) :
    reflectX '' frontier s = frontier (reflectX '' s) := reflectXLIE.toHomeomorph.image_frontier s
theorem image_reflectX_closedBall (x : Plane) (r : ℝ) :
    reflectX '' Metric.closedBall x r = Metric.closedBall (reflectX x) r := by
  rw [← coe_reflectXLIE]; exact lie_image_closedBall reflectXLIE x r
@[simp] theorem diam_image_reflectX (s : Set Plane) : Metric.diam (reflectX '' s) = Metric.diam s :=
  isometry_reflectX.diam_image s

/-- Projection $P_x t = \{ x \in \mathbb{R} : \exists y, (x, y) \in t \}$ onto the first axis. -/
def projX (t : Set Plane) : Set ℝ := (fun p : Plane ↦ p 0) '' t
/-- Projection onto the second coordinate. -/
def projY (t : Set Plane) : Set ℝ := (fun p : Plane ↦ p 1) '' t

theorem projX_def (t : Set Plane) : projX t = (fun p : Plane ↦ p 0) '' t := by rfl
theorem projY_def (t : Set Plane) : projY t = (fun p : Plane ↦ p 1) '' t := by rfl
@[simp, grind =] theorem mem_projX_iff {t : Set Plane} {x : ℝ} :
    x ∈ projX t ↔ ∃ p ∈ t, p 0 = x := by rfl
@[simp, grind =] theorem mem_projY_iff {t : Set Plane} {y : ℝ} :
    y ∈ projY t ↔ ∃ p ∈ t, p 1 = y := by rfl
@[simp] theorem projX_image_swapXY (t : Set Plane) : projX (swapXY '' t) = projY t := by
  ext x; simp [projX_def, projY_def]
@[simp] theorem projX_image_reflectX (t : Set Plane) :
    projX (reflectX '' t) = Neg.neg '' projX t := by ext x; simp [projX_def, neg_eq_iff_eq_neg]

private theorem isBounded_projX {t : Set Plane} (ht : Bornology.IsBounded t) :
    Bornology.IsBounded (projX t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_coord_zero_le_norm (p - q)).isBounded_image ht
private theorem isBounded_projY {t : Set Plane} (ht : Bornology.IsBounded t) :
    Bornology.IsBounded (projY t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_coord_one_le_norm (p - q)).isBounded_image ht

/-- Horizontal diameter $d_x(t) = \mathrm{diam}(P_x t)$ of a planar subset. -/
noncomputable def diamX (t : Set Plane) : ℝ := Metric.diam (projX t)
/-- Vertical diameter $d_y(t) = d_x(I_{xy} t)$ of a planar subset. -/
noncomputable def diamY (t : Set Plane) : ℝ := diamX (swapXY '' t)

theorem diamX_def (t : Set Plane) : diamX t = Metric.diam (projX t) := by rfl
theorem diamY_def (t : Set Plane) : diamY t = diamX (swapXY '' t) := by rfl
theorem diamY_eq_diam_projY (t : Set Plane) : diamY t = Metric.diam (projY t) := by
  rw [diamY_def, diamX_def, projX_image_swapXY]
@[simp] theorem diamX_image_swapXY (t : Set Plane) : diamX (swapXY '' t) = diamY t := by rfl
@[simp] theorem diamY_image_swapXY (t : Set Plane) : diamY (swapXY '' t) = diamX t := by
  rw [diamY_def, image_swapXY_image_swapXY]
@[simp] theorem diamX_image_reflectX (t : Set Plane) : diamX (reflectX '' t) = diamX t := by
  rw [diamX_def, projX_image_reflectX, Isometry.diam_image isometry_neg, diamX_def]
theorem diamX_nonneg (t : Set Plane) : 0 ≤ diamX t := Metric.diam_nonneg
theorem diamY_nonneg (t : Set Plane) : 0 ≤ diamY t := Metric.diam_nonneg
theorem diamX_mono {t₁ t₂ : Set Plane} (h : t₁ ⊆ t₂) (hb : Bornology.IsBounded t₂) :
    diamX t₁ ≤ diamX t₂ := Metric.diam_mono (Set.image_mono h) (isBounded_projX hb)
theorem diamY_mono {t₁ t₂ : Set Plane} (h : t₁ ⊆ t₂) (hb : Bornology.IsBounded t₂) :
    diamY t₁ ≤ diamY t₂ := diamX_mono (Set.image_mono h) (isBounded_image_swapXY.mpr hb)
theorem abs_sub_coord_zero_le_diamX {t : Set Plane} (ht : Bornology.IsBounded t)
    {p q : Plane} (hp : p ∈ t) (hq : q ∈ t) : |p 0 - q 0| ≤ diamX t := by
  rw [← Real.dist_eq, diamX_def]
  exact Metric.dist_le_diam_of_mem (isBounded_projX ht) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
theorem abs_sub_coord_one_le_diamY {t : Set Plane} (ht : Bornology.IsBounded t)
    {p q : Plane} (hp : p ∈ t) (hq : q ∈ t) : |p 1 - q 1| ≤ diamY t := by
  rw [diamY_eq_diam_projY, ← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem (isBounded_projY ht) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
theorem diamX_le_diam {t : Set Plane} (ht : Bornology.IsBounded t) : diamX t ≤ Metric.diam t := by
  rw [diamX_def]; refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact (Real.dist_eq (p 0) (q 0)).trans_le ((abs_coord_zero_le_norm (p - q)).trans
    (dist_eq_norm p q ▸ Metric.dist_le_diam_of_mem ht hp hq))
theorem diamY_le_diam {t : Set Plane} (ht : Bornology.IsBounded t) : diamY t ≤ Metric.diam t := by
  rw [diamY_def, ← diam_image_swapXY t]; exact diamX_le_diam (isBounded_image_swapXY.mpr ht)
theorem diam_le_add_diamX_diamY {t : Set Plane} (ht : Bornology.IsBounded t) :
    Metric.diam t ≤ diamX t + diamY t := by
  refine Metric.diam_le_of_forall_dist_le (add_nonneg (diamX_nonneg t) (diamY_nonneg t)) ?_
  intro p hp q hq
  have hx := abs_sub_coord_zero_le_diamX ht hp hq
  have hy := abs_sub_coord_one_le_diamY ht hp hq
  have hdist : dist p q ≤ |p 0 - q 0| + |p 1 - q 1| :=
    (sq_le_sq₀ dist_nonneg (by positivity)).mp <| by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1),
        sq_abs (p 0 - q 0), sq_abs (p 1 - q 1)]
  linarith

/-- Maximum Euclidean diameter $\max_{1 \le k \le m} d(t(k))$ of a finite sequence of sets. -/
noncomputable def seqDiam {m : ℕ} (t : Fin m → Set Plane) : ℝ :=
  sSup (Set.range fun k ↦ Metric.diam (t k))
/-- Maximum horizontal diameter $d_x(\mathbf{t}) = \max_{1 \le k \le m} d_x(t(k))$. -/
noncomputable def seqDiamX {m : ℕ} (t : Fin m → Set Plane) : ℝ :=
  sSup (Set.range fun k ↦ diamX (t k))
/-- Maximum vertical diameter $d_y(\mathbf{t}) = \max_{1 \le k \le m} d_y(t(k))$. -/
noncomputable def seqDiamY {m : ℕ} (t : Fin m → Set Plane) : ℝ :=
  sSup (Set.range fun k ↦ diamY (t k))

theorem seqDiam_def {m : ℕ} (t : Fin m → Set Plane) :
    seqDiam t = sSup (Set.range fun k ↦ Metric.diam (t k)) := by rfl
theorem seqDiamX_def {m : ℕ} (t : Fin m → Set Plane) :
    seqDiamX t = sSup (Set.range fun k ↦ diamX (t k)) := by rfl
theorem seqDiamY_def {m : ℕ} (t : Fin m → Set Plane) :
    seqDiamY t = sSup (Set.range fun k ↦ diamY (t k)) := by rfl
theorem diam_le_seqDiam {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    Metric.diam (t k) ≤ seqDiam t := le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self k)
theorem diamX_le_seqDiamX {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    diamX (t k) ≤ seqDiamX t := le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self k)
theorem diamY_le_seqDiamY {m : ℕ} (t : Fin m → Set Plane) (k : Fin m) :
    diamY (t k) ≤ seqDiamY t := le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self k)

private theorem range_sSup_nonneg {m : ℕ} {f : Fin m → ℝ} (hf : ∀ k, 0 ≤ f k) :
    0 ≤ sSup (Set.range f) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (hf ⟨0, hm⟩).trans
      (le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self (⟨0, hm⟩ : Fin m)))
private theorem range_sSup_le_iff {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ} {C : ℝ} :
    sSup (Set.range f) ≤ C ↔ ∀ k, f k ≤ C := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [csSup_le_iff (Set.finite_range f).bddAbove (Set.range_nonempty f), Set.forall_mem_range]

theorem seqDiam_nonneg {m : ℕ} (t : Fin m → Set Plane) : 0 ≤ seqDiam t :=
  seqDiam_def t ▸ range_sSup_nonneg fun _ ↦ Metric.diam_nonneg
theorem seqDiamX_nonneg {m : ℕ} (t : Fin m → Set Plane) : 0 ≤ seqDiamX t :=
  seqDiamX_def t ▸ range_sSup_nonneg fun k ↦ diamX_nonneg (t k)
theorem seqDiamY_nonneg {m : ℕ} (t : Fin m → Set Plane) : 0 ≤ seqDiamY t :=
  seqDiamY_def t ▸ range_sSup_nonneg fun k ↦ diamY_nonneg (t k)
theorem seqDiam_le_iff {m : ℕ} (hm : 0 < m) {t : Fin m → Set Plane} {C : ℝ} :
    seqDiam t ≤ C ↔ ∀ k, Metric.diam (t k) ≤ C := seqDiam_def t ▸ range_sSup_le_iff hm
theorem seqDiamX_le_iff {m : ℕ} (hm : 0 < m) {t : Fin m → Set Plane} {C : ℝ} :
    seqDiamX t ≤ C ↔ ∀ k, diamX (t k) ≤ C := seqDiamX_def t ▸ range_sSup_le_iff hm
theorem seqDiamY_le_iff {m : ℕ} (hm : 0 < m) {t : Fin m → Set Plane} {C : ℝ} :
    seqDiamY t ≤ C ↔ ∀ k, diamY (t k) ≤ C := seqDiamY_def t ▸ range_sSup_le_iff hm
@[simp] theorem seqDiamY_swapXY {m : ℕ} (t : Fin m → Set Plane) :
    seqDiamY (fun k ↦ swapXY '' t k) = seqDiamX t := by simp [seqDiamY_def, seqDiamX_def]
theorem seqDiam_le_add_seqDiamX_seqDiamY {m : ℕ} (hm : 0 < m) {t : Fin m → Set Plane}
    (hb : ∀ k, Bornology.IsBounded (t k)) : seqDiam t ≤ seqDiamX t + seqDiamY t :=
  (seqDiam_le_iff hm).mpr fun k ↦ (diam_le_add_diamX_diamY (hb k)).trans
    (add_le_add (diamX_le_seqDiamX t k) (diamY_le_seqDiamY t k))

/-! ### 2. Compact convex bodies ($\mathcal{T}$) and elementary set-theoretic remarks -/

/-- The family $\mathcal{T}$ of compact convex planar subsets with nonempty interior. -/
def compactConvexBodies : Set (Set Plane) :=
  { t | IsCompact t ∧ Convex ℝ t ∧ (interior t).Nonempty }

theorem compactConvexBodies_def :
    compactConvexBodies = { t | IsCompact t ∧ Convex ℝ t ∧ (interior t).Nonempty } := by rfl
@[simp, grind =] theorem mem_compactConvexBodies_iff {t : Set Plane} :
    t ∈ compactConvexBodies ↔ IsCompact t ∧ Convex ℝ t ∧ (interior t).Nonempty := by rfl
theorem isCompact_of_mem_compactConvexBodies {t : Set Plane} (ht : t ∈ compactConvexBodies) :
    IsCompact t := ht.1
theorem isClosed_of_mem_compactConvexBodies {t : Set Plane} (ht : t ∈ compactConvexBodies) :
    IsClosed t := ht.1.isClosed
theorem isBounded_of_mem_compactConvexBodies {t : Set Plane} (ht : t ∈ compactConvexBodies) :
    Bornology.IsBounded t := ht.1.isBounded
theorem convex_of_mem_compactConvexBodies {t : Set Plane} (ht : t ∈ compactConvexBodies) :
    Convex ℝ t := ht.2.1
theorem interior_nonempty_of_mem_compactConvexBodies {t : Set Plane}
    (ht : t ∈ compactConvexBodies) : (interior t).Nonempty := ht.2.2
theorem nonempty_of_mem_compactConvexBodies {t : Set Plane} (ht : t ∈ compactConvexBodies) :
    t.Nonempty := ht.2.2.mono interior_subset

theorem diam_pos_of_mem_compactConvexBodies {t : Set Plane} (ht : t ∈ compactConvexBodies) :
    0 < Metric.diam t := by
  rcases ht.2.2 with ⟨x, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hy : x + pt (ε / 2) 0 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have : ‖pt (ε / 2) 0‖ = ε / 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [norm_sq_pt]; ring)
    linarith
  refine Metric.diam_pos ⟨x, interior_subset hx, x + pt (ε / 2) 0, hball hy, fun h ↦ ?_⟩
    ht.1.isBounded
  have h0 := congrArg (· 0) h.symm; simp only [PiLp.add_apply, pt_zero] at h0; linarith

theorem closedBall_mem_compactConvexBodies (c : Plane) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall c r ∈ compactConvexBodies := by
  refine ⟨isCompact_closedBall c r, fun x hx y hy a b ha hb hab ↦ ?_,
    ⟨c, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hr)⟩⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hsub : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]
  calc ‖a • (x - c) + b • (y - c)‖ ≤ ‖a • (x - c)‖ + ‖b • (y - c)‖ := norm_add_le _ _
    _ = a * ‖x - c‖ + b * ‖y - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = r := by linear_combination r * hab

private theorem lie_mem_compactConvexBodies_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {t : Set Plane} :
    e '' t ∈ compactConvexBodies ↔ t ∈ compactConvexBodies := by
  rw [mem_compactConvexBodies_iff, mem_compactConvexBodies_iff, lie_isCompact_image e,
    lie_convex_image e, ← lie_image_interior e, Set.image_nonempty]
theorem image_swapXY_mem_compactConvexBodies_iff {t : Set Plane} :
    swapXY '' t ∈ compactConvexBodies ↔ t ∈ compactConvexBodies := by
  rw [← coe_swapXYLIE]; exact lie_mem_compactConvexBodies_iff swapXYLIE
theorem image_reflectX_mem_compactConvexBodies_iff {t : Set Plane} :
    reflectX '' t ∈ compactConvexBodies ↔ t ∈ compactConvexBodies := by
  rw [← coe_reflectXLIE]; exact lie_mem_compactConvexBodies_iff reflectXLIE

theorem vadd_smul_mem_compactConvexBodies {t : Set Plane} (ht : t ∈ compactConvexBodies)
    (c : Plane) {r : ℝ} (hr : r ≠ 0) : c +ᵥ r • t ∈ compactConvexBodies := by
  let φ : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.vaddConst c)
  have h_eq : c +ᵥ r • t = φ '' t := by
    ext p; simp [φ, Homeomorph.trans_apply, vadd_eq_add, Set.mem_vadd_set, Set.mem_smul_set,
      add_comm]
  rw [h_eq]; refine ⟨ht.1.image φ.continuous, h_eq ▸ (ht.2.1.smul r).vadd c, ?_⟩
  rw [← φ.image_interior]; exact ht.2.2.image φ

/-- The closure of the interior of any $t \in \mathcal{T}$ coincides with $t$. -/
theorem closure_interior_eq_of_mem_compactConvexBodies {t : Set Plane}
    (ht : t ∈ compactConvexBodies) : closure (interior t) = t :=
  (ht.2.1.closure_interior_eq_closure_of_nonempty_interior ht.2.2).trans ht.1.isClosed.closure_eq

/-- If $t \in \mathcal{T}$ meets an open set $U$, then $\mathrm{int}(t)$ also meets $U$. -/
theorem interior_inter_open_nonempty {t U : Set Plane} (ht : t ∈ compactConvexBodies)
    (hU : IsOpen U) (hne : (t ∩ U).Nonempty) : (interior t ∩ U).Nonempty := by
  rcases hne with ⟨x, hxt, hxU⟩
  rw [← closure_interior_eq_of_mem_compactConvexBodies ht] at hxt
  obtain ⟨y, hyU, hy_int⟩ := mem_closure_iff.mp hxt U hU hxU
  exact ⟨y, hy_int, hyU⟩

/-- If $A \setminus B \subseteq C \subseteq D$, then $A \setminus B = (A \cap C) \setminus
(B \cap D)$. -/
theorem diff_eq_inter_diff_inter {α : Type*} {A B C D : Set α}
    (h₁ : A \ B ⊆ C) (h₂ : C ⊆ D) : A \ B = (A ∩ C) \ (B ∩ D) := by
  ext x; have h1 := @h₁ x; have h2 := @h₂ x
  simp only [Set.mem_sdiff, Set.mem_inter_iff] at h1 h2 ⊢; tauto

/-- If $A, B \in \mathcal{T}$ have convex union, then $A \cap B \ne \emptyset$. -/
theorem inter_nonempty_of_convex_union {A B : Set Plane}
    (hA : A ∈ compactConvexBodies) (hB : B ∈ compactConvexBodies) (hAB : Convex ℝ (A ∪ B)) :
    (A ∩ B).Nonempty := by
  by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hdisj : ∀ ⦃x : Plane⦄, x ∈ A → x ∈ B → False := fun x hxA hxB ↦ by
    have hxAB : x ∈ (∅ : Set Plane) := h_empty ▸ ⟨hxA, hxB⟩; exact hxAB
  have hsub : A ∪ B ⊆ Bᶜ ∪ Aᶜ := fun x hx ↦
    hx.elim (fun hxA ↦ Or.inl (hdisj hxA)) (fun hxB ↦ Or.inr fun hxA ↦ hdisj hxA hxB)
  obtain ⟨z, hz_union, hz_notB, hz_notA⟩ := hAB.isPreconnected Bᶜ Aᶜ
    hB.1.isClosed.isOpen_compl hA.1.isClosed.isOpen_compl hsub
    ((nonempty_of_mem_compactConvexBodies hA).mono fun x hxA ↦ ⟨Or.inl hxA, hdisj hxA⟩)
    ((nonempty_of_mem_compactConvexBodies hB).mono fun x hxB ↦
      ⟨Or.inr hxB, fun hxA ↦ hdisj hxA hxB⟩)
  exact hz_union.elim hz_notA hz_notB

/-! ### 3. Separated sets (`AreSeparated`), sequence unions, and set populations -/

/-- Two planar sets $r, s \subseteq \mathbb{R}^2$ are separated if either is empty or the infimum
of $\|x - y\|$ over $(x, y) \in s \times r$ is strictly positive. -/
def AreSeparated (r s : Set Plane) : Prop :=
  r = ∅ ∨ s = ∅ ∨ 0 < sInf ((fun xy : Plane × Plane ↦ ‖xy.1 - xy.2‖) '' (s ×ˢ r))

theorem areSeparated_def (r s : Set Plane) : AreSeparated r s =
    (r = ∅ ∨ s = ∅ ∨ 0 < sInf ((fun xy : Plane × Plane ↦ ‖xy.1 - xy.2‖) '' (s ×ˢ r))) := by rfl
@[simp, grind =] theorem areSeparated_iff {r s : Set Plane} : AreSeparated r s ↔
    r = ∅ ∨ s = ∅ ∨ 0 < sInf ((fun xy : Plane × Plane ↦ ‖xy.1 - xy.2‖) '' (s ×ˢ r)) := by rfl
theorem areSeparated_empty_left (s : Set Plane) : AreSeparated ∅ s := Or.inl rfl
theorem areSeparated_empty_right (r : Set Plane) : AreSeparated r ∅ := Or.inr (Or.inl rfl)

theorem areSeparated_iff_exists_pos_le {r s : Set Plane} :
    AreSeparated r s ↔ ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ r, δ ≤ ‖x - y‖ := by
  rw [areSeparated_iff]; constructor
  · rintro (rfl | rfl | hpos)
    · exact ⟨1, zero_lt_one, by simp⟩
    · exact ⟨1, zero_lt_one, by simp⟩
    · refine ⟨_, hpos, fun x hx y hy ↦ csInf_le ⟨0, ?_⟩ ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
      rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _
  · rintro ⟨δ, hδ, hle⟩
    rcases r.eq_empty_or_nonempty with rfl | hr
    · exact Or.inl rfl
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr (lt_of_lt_of_le hδ (le_csInf ((hs.prod hr).image _) ?_)))
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact hle x hx y hy

theorem AreSeparated.symm {r s : Set Plane} (h : AreSeparated r s) : AreSeparated s r := by
  obtain ⟨δ, hδ, hle⟩ := areSeparated_iff_exists_pos_le.mp h
  exact areSeparated_iff_exists_pos_le.mpr ⟨δ, hδ, fun x hx y hy ↦ norm_sub_rev x y ▸ hle y hy x hx⟩
theorem areSeparated_comm {r s : Set Plane} : AreSeparated r s ↔ AreSeparated s r :=
  ⟨AreSeparated.symm, AreSeparated.symm⟩
theorem AreSeparated.mono {r₁ s₁ r₂ s₂ : Set Plane} (h : AreSeparated r₂ s₂)
    (hr : r₁ ⊆ r₂) (hs : s₁ ⊆ s₂) : AreSeparated r₁ s₁ := by
  obtain ⟨δ, hδ, hle⟩ := areSeparated_iff_exists_pos_le.mp h
  exact areSeparated_iff_exists_pos_le.mpr ⟨δ, hδ, fun x hx y hy ↦ hle x (hs hx) y (hr hy)⟩
theorem AreSeparated.disjoint {r s : Set Plane} (h : AreSeparated r s) : Disjoint r s := by
  obtain ⟨δ, hδ, hle⟩ := areSeparated_iff_exists_pos_le.mp h
  refine Set.disjoint_left.mpr fun x hxr hxs ↦ ?_
  have h0 := hle x hxs x hxr; simp only [sub_self, norm_zero] at h0; linarith

private theorem lie_areSeparated_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {r s : Set Plane} :
    AreSeparated (e '' r) (e '' s) ↔ AreSeparated r s := by
  have h_imp : ∀ (f : Plane ≃ₗᵢ[ℝ] Plane) {a b : Set Plane},
      AreSeparated a b → AreSeparated (f '' a) (f '' b) := fun f a b h ↦ by
    obtain ⟨δ, hδ, hle⟩ := areSeparated_iff_exists_pos_le.mp h
    refine areSeparated_iff_exists_pos_le.mpr ⟨δ, hδ, ?_⟩
    rintro _ ⟨x, hxb, rfl⟩ _ ⟨y, hya, rfl⟩
    rw [← dist_eq_norm, f.dist_map, dist_eq_norm]; exact hle x hxb y hya
  exact ⟨fun h ↦ by simpa [Set.image_image] using h_imp e.symm h, h_imp e⟩
theorem areSeparated_image_swapXY_iff {r s : Set Plane} :
    AreSeparated (swapXY '' r) (swapXY '' s) ↔ AreSeparated r s := by
  rw [← coe_swapXYLIE]; exact lie_areSeparated_iff swapXYLIE
theorem areSeparated_image_reflectX_iff {r s : Set Plane} :
    AreSeparated (reflectX '' r) (reflectX '' s) ↔ AreSeparated r s := by
  rw [← coe_reflectXLIE]; exact lie_areSeparated_iff reflectXLIE

theorem areSeparated_iff_disjoint_closure {r s : Set Plane}
    (hr : Bornology.IsBounded r) (hs : Bornology.IsBounded s) :
    AreSeparated r s ↔ Disjoint (closure r) (closure s) := by
  refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨δ, hδ, hle⟩ := areSeparated_iff_exists_pos_le.mp h
    refine Set.disjoint_left.mpr fun z hzr hzs ↦ ?_
    obtain ⟨y, hyr, hyz⟩ := Metric.mem_closure_iff.mp hzr (δ / 2) (half_pos hδ)
    obtain ⟨x, hxs, hxz⟩ := Metric.mem_closure_iff.mp hzs (δ / 2) (half_pos hδ)
    have hxy : δ ≤ dist x y := dist_eq_norm x y ▸ hle x hxs y hyr
    linarith [dist_triangle_left x y z]
  · rcases r.eq_empty_or_nonempty with rfl | hr_ne
    · exact areSeparated_empty_left s
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact areSeparated_empty_right r
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := (hs.isCompact_closure.prod hr.isCompact_closure
      ).exists_isMinOn ((hs_ne.mono subset_closure).prod (hr_ne.mono subset_closure))
      (continuous_fst.sub continuous_snd).norm.continuousOn
    rw [isMinOn_iff] at hmin
    have hpos : 0 < ‖x₀ - y₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hzero ↦
      Set.disjoint_left.mp hd hy₀ ((sub_eq_zero.mp (norm_eq_zero.mp hzero)) ▸ hx₀))
    exact areSeparated_iff_exists_pos_le.mpr
      ⟨‖x₀ - y₀‖, hpos, fun x hx y hy ↦ hmin (x, y) ⟨subset_closure hx, subset_closure hy⟩⟩

theorem areSeparated_of_coord_zero_sep {r s : Set Plane} {a b : ℝ} (hab : a < b)
    (hr : ∀ p ∈ r, p 0 ≤ a) (hs : ∀ p ∈ s, b ≤ p 0) : AreSeparated r s :=
  areSeparated_iff_exists_pos_le.mpr ⟨b - a, sub_pos.mpr hab, fun x hx y hy ↦
    ((by linarith [hr y hy, hs x hx] : b - a ≤ x 0 - y 0).trans (le_abs_self _)).trans
      (abs_coord_zero_le_norm (x - y))⟩

/-- Union $t([k, j]) = \bigcup_{k \le i \le j} t(i)$ of a contiguous segment of a set sequence. -/
def seqUnion {N : ℕ} (t : Fin N → Set Plane) (k j : Fin N) : Set Plane := ⋃ i ∈ Finset.Icc k j, t i
/-- Full union $\bigcup_{1 \le i \le N} t(i)$ of a finite set sequence. -/
def seqFullUnion {N : ℕ} (t : Fin N → Set Plane) : Set Plane := ⋃ i : Fin N, t i
/-- Set population predicate: $t([k, j]) \in \mathcal{T}$ whenever $k \le j$. -/
def IsSetPopulation {N : ℕ} (t : Fin N → Set Plane) : Prop :=
  ∀ k j : Fin N, k ≤ j → seqUnion t k j ∈ compactConvexBodies

theorem seqUnion_def {N : ℕ} (t : Fin N → Set Plane) (k j : Fin N) :
    seqUnion t k j = ⋃ i ∈ Finset.Icc k j, t i := by rfl
theorem seqFullUnion_def {N : ℕ} (t : Fin N → Set Plane) :
    seqFullUnion t = ⋃ i : Fin N, t i := by rfl
theorem isSetPopulation_def {N : ℕ} (t : Fin N → Set Plane) :
    IsSetPopulation t = (∀ k j : Fin N, k ≤ j → seqUnion t k j ∈ compactConvexBodies) := by rfl
@[simp, grind =] theorem isSetPopulation_iff {N : ℕ} {t : Fin N → Set Plane} :
    IsSetPopulation t ↔ ∀ k j : Fin N, k ≤ j → seqUnion t k j ∈ compactConvexBodies := by rfl
@[simp, grind =] theorem mem_seqUnion_iff {N : ℕ} {t : Fin N → Set Plane} {k j : Fin N}
    {x : Plane} : x ∈ seqUnion t k j ↔ ∃ i : Fin N, k ≤ i ∧ i ≤ j ∧ x ∈ t i := by
  simp [seqUnion_def, Finset.mem_Icc, and_assoc]
@[simp, grind =] theorem mem_seqFullUnion_iff {N : ℕ} {t : Fin N → Set Plane} {x : Plane} :
    x ∈ seqFullUnion t ↔ ∃ i : Fin N, x ∈ t i := Set.mem_iUnion
@[simp] theorem seqUnion_self {N : ℕ} (t : Fin N → Set Plane) (k : Fin N) :
    seqUnion t k k = t k := by simp [seqUnion_def]
@[simp] theorem seqUnion_of_gt {N : ℕ} (t : Fin N → Set Plane) {k j : Fin N} (h : j < k) :
    seqUnion t k j = ∅ := by simp [seqUnion_def, Finset.Icc_eq_empty (not_le.mpr h)]
theorem seqUnion_eq_full {N : ℕ} (hN : 0 < N) (t : Fin N → Set Plane) :
    seqUnion t ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = seqFullUnion t := by
  ext x; simp only [mem_seqUnion_iff, mem_seqFullUnion_iff]
  exact ⟨fun ⟨i, _, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦
    ⟨i, Fin.le_def.mpr (Nat.zero_le i.val), Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt), hx⟩⟩
theorem mem_IsSetPopulation_single {N : ℕ} {t : Fin N → Set Plane}
    (ht : IsSetPopulation t) (k : Fin N) : t k ∈ compactConvexBodies := by simpa using ht k k le_rfl

/-! ### 4. Convex Peano curves, non-resting curves, and Section 1.4 -/

/-- Continuous surjection $f : [0, 1] \to T$ mapping subintervals of $[0, 1]$ onto convex sets. -/
def IsConvexPeanoCurve (T : Set Plane) (f : Set.Icc (0 : ℝ) 1 → Plane) : Prop :=
  Continuous f ∧ Set.range f = T ∧
    ∀ J : Set (Set.Icc (0 : ℝ) 1), Set.OrdConnected J → Convex ℝ (f '' J)

theorem isConvexPeanoCurve_def (T : Set Plane) (f : Set.Icc (0 : ℝ) 1 → Plane) :
    IsConvexPeanoCurve T f = (Continuous f ∧ Set.range f = T ∧
      ∀ J : Set (Set.Icc (0 : ℝ) 1), Set.OrdConnected J → Convex ℝ (f '' J)) := by rfl
@[simp, grind =] theorem isConvexPeanoCurve_iff {T : Set Plane} {f : Set.Icc (0 : ℝ) 1 → Plane} :
    IsConvexPeanoCurve T f ↔ Continuous f ∧ Set.range f = T ∧
      ∀ J : Set (Set.Icc (0 : ℝ) 1), Set.OrdConnected J → Convex ℝ (f '' J) := by rfl

/-- Characterization of convex Peano curves via non-degenerate closed subintervals $[a, b]$. -/
theorem isConvexPeanoCurve_iff_closed_subintervals {T : Set Plane}
    {f : Set.Icc (0 : ℝ) 1 → Plane} :
    IsConvexPeanoCurve T f ↔ Continuous f ∧ Set.range f = T ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Convex ℝ (f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Icc a b }) := by
  rw [isConvexPeanoCurve_iff]
  refine ⟨fun ⟨hc, hr, hJ⟩ ↦ ⟨hc, hr, fun a b _ _ _ ↦ hJ _ ?_⟩,
    fun ⟨hc, hr, hclosed⟩ ↦ ⟨hc, hr, fun J hJ ↦ ?_⟩⟩
  · exact ⟨fun u₁ hu₁ u₂ hu₂ w hw ↦
      ⟨hu₁.1.trans (Subtype.coe_le_coe.mpr hw.1), (Subtype.coe_le_coe.mpr hw.2).trans hu₂.2⟩⟩
  · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ α β hα hβ hαβ
    rcases eq_or_ne u₁ u₂ with rfl | hne
    · refine ⟨u₁, hu₁, ?_⟩; rw [← add_smul, hαβ, one_smul]
    · let uMin : Set.Icc (0 : ℝ) 1 := min u₁ u₂
      let uMax : Set.Icc (0 : ℝ) 1 := max u₁ u₂
      have huMin : uMin ∈ J := by
        dsimp only [uMin]; rcases min_choice u₁ u₂ with h | h <;> rw [h] <;> assumption
      have huMax : uMax ∈ J := by
        dsimp only [uMax]; rcases max_choice u₁ u₂ with h | h <;> rw [h] <;> assumption
      have hlt : uMin.1 < uMax.1 := Subtype.coe_lt_coe.mpr (min_lt_max.mpr hne)
      let I : Set (Set.Icc (0 : ℝ) 1) := { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Icc uMin.1 uMax.1 }
      have hu₁I : u₁ ∈ I := ⟨Subtype.coe_le_coe.mpr (min_le_left u₁ u₂),
        Subtype.coe_le_coe.mpr (le_max_left u₁ u₂)⟩
      have hu₂I : u₂ ∈ I := ⟨Subtype.coe_le_coe.mpr (min_le_right u₁ u₂),
        Subtype.coe_le_coe.mpr (le_max_right u₁ u₂)⟩
      exact Set.image_mono (fun w hw ↦ hJ.out huMin huMax hw)
        (hclosed uMin.1 uMax.1 uMin.2.1 hlt uMax.2.2 ⟨u₁, hu₁I, rfl⟩ ⟨u₂, hu₂I, rfl⟩ hα hβ hαβ)

/-- Non-resting map $f : [0, 1] \to \mathbb{R}^2$: every $f((a, b))$ has nonempty interior. -/
def IsNonResting (f : Set.Icc (0 : ℝ) 1 → Plane) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    (interior (f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Ioo a b })).Nonempty

theorem isNonResting_def (f : Set.Icc (0 : ℝ) 1 → Plane) : IsNonResting f =
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (interior (f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Ioo a b })).Nonempty) := by rfl
@[simp, grind =] theorem isNonResting_iff {f : Set.Icc (0 : ℝ) 1 → Plane} : IsNonResting f ↔
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (interior (f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Ioo a b })).Nonempty := by rfl

/-- A nonempty planar set is compact if and only if it is a continuous image of the Cantor set. -/
theorem hausdorff_compact_iff_cantorSet_image {T : Set Plane} (hT : T.Nonempty) :
    IsCompact T ↔ ∃ f : cantorSet → Plane, Continuous f ∧ Set.range f = T := by
  constructor
  · intro hK
    have : Nonempty T := hT.to_subtype
    have : CompactSpace T := isCompact_iff_compactSpace.mp hK
    obtain ⟨g, hg_cont, hg_surj⟩ := exists_nat_bool_continuous_surjective_of_compact T
    refine ⟨Subtype.val ∘ g ∘ cantorSetHomeomorphNatToBool,
      continuous_subtype_val.comp (hg_cont.comp cantorSetHomeomorphNatToBool.continuous), ?_⟩
    rw [Set.range_comp, (hg_surj.comp cantorSetHomeomorphNatToBool.surjective).range_eq,
      Set.image_univ, Subtype.range_coe]
  · rintro ⟨f, hf_cont, rfl⟩
    have : CompactSpace cantorSet := cantorSetHomeomorphNatToBool.symm.compactSpace
    exact isCompact_range hf_cont

private def mortonCoords : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | j + 1, k => (2 * (mortonCoords j (k / 4)).1 + (k % 4) / 2,
      2 * (mortonCoords j (k / 4)).2 + (k % 4) % 2)

private noncomputable def dyadicInterval (R : ℝ) (j a : ℕ) : Set ℝ :=
  Set.Icc (-R + (a : ℝ) * (2 * R / (2 : ℝ) ^ j)) (-R + ((a + 1 : ℕ) : ℝ) * (2 * R / (2 : ℝ) ^ j))

private theorem dyadicInterval_split {R : ℝ} (hR : 0 < R) (j a : ℕ) (x : ℝ) :
    x ∈ dyadicInterval R j a ↔ ∃ r < 2, x ∈ dyadicInterval R (j + 1) (2 * a + r) := by
  have h_eq : dyadicInterval R j a =
      dyadicInterval R (j + 1) (2 * a) ∪ dyadicInterval R (j + 1) (2 * a + 1) := by
    dsimp only [dyadicInterval]; set δ : ℝ := 2 * R / (2 : ℝ) ^ j
    have hδ : 0 < δ := by positivity
    have hδ_succ : 2 * R / (2 : ℝ) ^ (j + 1) = δ / 2 := by simp only [δ, pow_succ]; ring
    rw [hδ_succ]
    have h_l : -R + ((2 * a : ℕ) : ℝ) * (δ / 2) = -R + (a : ℝ) * δ := by push_cast; ring
    have h_r : -R + ((2 * a + 1 + 1 : ℕ) : ℝ) * (δ / 2) = -R + ((a + 1 : ℕ) : ℝ) * δ := by
      push_cast; ring
    rw [h_l, h_r, Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)]
  rw [h_eq]; refine ⟨?_, fun ⟨r, hr, hx⟩ ↦ ?_⟩
  · rintro (h0 | h1)
    · exact ⟨0, by decide, by simpa using h0⟩
    · exact ⟨1, by decide, h1⟩
  · exact (by omega : r = 0 ∨ r = 1).elim (fun hr0 ↦ Or.inl (by simpa [hr0] using hx))
      (fun hr1 ↦ Or.inr (by simpa [hr1] using hx))

/-- Every compact planar set $T$ admits an indexed hierarchy of closed covers with exact block
refinement and maximum cell diameter tending to $0$. -/
theorem exists_compact_refining_closed_cover {T : Set Plane} (hT : IsCompact T) :
    ∃ (N n : ℕ → ℕ) (t : ∀ j : ℕ, Fin (N j) → Set Plane),
      (∀ j, 0 < N j) ∧ (∀ j, 0 < n j) ∧ (∀ j, N (j + 1) = N j * n j) ∧
      (∀ j K, IsClosed (t j K)) ∧ seqFullUnion (t 0) = T ∧
      (∀ (j : ℕ) (K : Fin (N j)),
        t j K = ⋃ (k : Fin (N (j + 1)))
          (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k) ∧
      Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0) := by
  obtain ⟨r₀, hr₀⟩ := hT.isBounded.subset_closedBall (0 : Plane)
  let R : ℝ := max 1 r₀
  have hR : 0 < R := lt_max_of_lt_left zero_lt_one
  let N : ℕ → ℕ := fun j ↦ 4 ^ j
  let n : ℕ → ℕ := fun _ ↦ 4
  let cell : ∀ j : ℕ, Fin (N j) → Set Plane := fun j K ↦
    T ∩ { p | p 0 ∈ dyadicInterval R j (mortonCoords j K.val).1 ∧
      p 1 ∈ dyadicInterval R j (mortonCoords j K.val).2 }
  refine ⟨N, n, cell, fun j ↦ by positivity, fun _ ↦ by decide, fun j ↦ pow_succ 4 j,
    fun _ _ ↦ hT.isClosed.inter ((isClosed_Icc.preimage continuous_coord_zero).inter
      (isClosed_Icc.preimage continuous_coord_one)), ?_, ?_, ?_⟩
  · ext p; simp only [seqFullUnion_def, Set.mem_iUnion, cell, N, mortonCoords, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    have h0 : dyadicInterval R 0 0 = Set.Icc (-R) R := by simp [dyadicInterval]; ring_nf
    simp only [h0]; refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ⟨⟨0, Nat.zero_lt_one⟩, hp, ?_⟩⟩
    have hnorm : ‖p‖ ≤ R := (mem_closedBall_zero_iff.mp (hr₀ hp)).trans (le_max_right 1 r₀)
    exact ⟨abs_le.mp ((abs_coord_zero_le_norm p).trans hnorm),
      abs_le.mp ((abs_coord_one_le_norm p).trans hnorm)⟩
  · intro j K; ext p
    simp only [cell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hpT, hp0, hp1⟩ ↦ ?_, fun ⟨k, ⟨hk_lo, hk_hi⟩, hpT, hp0, hp1⟩ ↦ ?_⟩
    · obtain ⟨rx, hrx, h0⟩ := (dyadicInterval_split hR j _ _).mp hp0
      obtain ⟨ry, hry, h1⟩ := (dyadicInterval_split hR j _ _).mp hp1
      have hk_lt : K.val * 4 + (2 * rx + ry) < N (j + 1) := by
        have hK := K.isLt; dsimp only [N] at hK ⊢; rw [pow_succ]; omega
      have hdiv : (K.val * 4 + (2 * rx + ry)) / 4 = K.val := by omega
      have hmx : ((K.val * 4 + (2 * rx + ry)) % 4) / 2 = rx := by omega
      have hmy : ((K.val * 4 + (2 * rx + ry)) % 4) % 2 = ry := by omega
      exact ⟨⟨K.val * 4 + (2 * rx + ry), hk_lt⟩, ⟨by dsimp [n]; omega, by dsimp [n]; omega⟩, hpT,
        by simpa only [mortonCoords, hdiv, hmx] using h0,
        by simpa only [mortonCoords, hdiv, hmy] using h1⟩
    · dsimp only [n] at hk_lo hk_hi
      have hdiv : k.val / 4 = K.val := by omega
      simp only [mortonCoords, hdiv] at hp0 hp1
      exact ⟨hpT, (dyadicInterval_split hR j _ _).mpr ⟨(k.val % 4) / 2, by omega, hp0⟩,
        (dyadicInterval_split hR j _ _).mpr ⟨(k.val % 4) % 2, by omega, hp1⟩⟩
  · have h_bound : ∀ j : ℕ, seqDiam (cell j) ≤ 4 * R * (1 / 2 : ℝ) ^ j := fun j ↦ by
      rw [seqDiam_le_iff (by dsimp [N]; positivity)]
      refine fun K ↦ Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_
      set δ : ℝ := 2 * R / (2 : ℝ) ^ j
      have hδ : 0 ≤ δ := by positivity
      have habs : ∀ {a : ℕ} {x y : ℝ}, x ∈ dyadicInterval R j a → y ∈ dyadicInterval R j a →
          |x - y| ≤ δ := fun hx hy ↦ by
        dsimp only [dyadicInterval] at hx hy
        have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
        push_cast at hx2 hy2; rw [abs_le]; constructor <;> linarith
      have hx_sq : (p 0 - q 0) ^ 2 ≤ δ ^ 2 := sq_abs (p 0 - q 0) ▸
        sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hδ]; exact habs hp.2.1 hq.2.1)
      have hy_sq : (p 1 - q 1) ^ 2 ≤ δ ^ 2 := sq_abs (p 1 - q 1) ▸
        sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hδ]; exact habs hp.2.2 hq.2.2)
      have hdist : dist p q ≤ 2 * δ := (sq_le_sq₀ dist_nonneg (by positivity)).mp <| by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
        have h4 : (2 * δ) ^ 2 = 4 * δ ^ 2 := by ring
        linarith [sq_nonneg δ]
      have h_eq : 2 * δ = 4 * R * (1 / 2 : ℝ) ^ j := by simp only [δ, one_div, inv_pow]; ring
      exact h_eq ▸ hdist
    have hp0 : Filter.Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h_zero : Filter.Tendsto (fun j : ℕ ↦ 4 * R * (1 / 2 : ℝ) ^ j) Filter.atTop (nhds 0) := by
      simpa using hp0.const_mul (4 * R)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
      (fun j ↦ seqDiam_nonneg (cell j)) h_bound

/-! ### 5. Souls, $\varrho$-convexity, nets, relative nets, and stations -/

/-- A pair $(t, t_1)$ is a soul if $t_1 \subseteq t$ and $t, t \setminus t_1 \in \mathcal{T}$. -/
def IsSoul (p : Set Plane × Set Plane) : Prop :=
  p.2 ⊆ p.1 ∧ p.1 ∈ compactConvexBodies ∧ p.1 \ p.2 ∈ compactConvexBodies
/-- The space $\tau_0$ of all souls in $\mathbb{R}^2$. -/
def allSouls : Set (Set Plane × Set Plane) := { p | IsSoul p }

theorem isSoul_def (p : Set Plane × Set Plane) :
    IsSoul p = (p.2 ⊆ p.1 ∧ p.1 ∈ compactConvexBodies ∧ p.1 \ p.2 ∈ compactConvexBodies) := by rfl
@[simp, grind =] theorem isSoul_iff {p : Set Plane × Set Plane} :
    IsSoul p ↔ p.2 ⊆ p.1 ∧ p.1 ∈ compactConvexBodies ∧ p.1 \ p.2 ∈ compactConvexBodies := by rfl
theorem allSouls_def : allSouls = { p | IsSoul p } := by rfl
@[simp, grind =] theorem mem_allSouls_iff {p : Set Plane × Set Plane} :
    p ∈ allSouls ↔ IsSoul p := by rfl

private theorem lie_isSoul_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {t t₁ : Set Plane} :
    IsSoul (e '' t, e '' t₁) ↔ IsSoul (t, t₁) := by
  rw [isSoul_iff, isSoul_iff]; dsimp only
  rw [Set.image_subset_image_iff e.injective, ← Set.image_sdiff e.injective,
    lie_mem_compactConvexBodies_iff, lie_mem_compactConvexBodies_iff]
theorem isSoul_image_swapXY_iff {t t₁ : Set Plane} :
    IsSoul (swapXY '' t, swapXY '' t₁) ↔ IsSoul (t, t₁) := by
  rw [← coe_swapXYLIE]; exact lie_isSoul_iff swapXYLIE
theorem isSoul_image_reflectX_iff {t t₁ : Set Plane} :
    IsSoul (reflectX '' t, reflectX '' t₁) ↔ IsSoul (t, t₁) := by
  rw [← coe_reflectXLIE]; exact lie_isSoul_iff reflectXLIE

/-- Closed planar discs $\mathcal{B}_\varepsilon$ of radius $\varepsilon$. -/
def discsOfRadius (ε : ℝ) : Set (Set Plane) := { B | ∃ x : Plane, B = Metric.closedBall x ε }

theorem discsOfRadius_def (ε : ℝ) :
    discsOfRadius ε = { B | ∃ x : Plane, B = Metric.closedBall x ε } := by rfl
@[simp, grind =] theorem mem_discsOfRadius_iff {ε : ℝ} {B : Set Plane} :
    B ∈ discsOfRadius ε ↔ ∃ x : Plane, B = Metric.closedBall x ε := by rfl

theorem frontier_closedBall_eq_sphere (c : Plane) {r : ℝ} (hr : 0 < r) :
    frontier (Metric.closedBall c r) = Metric.sphere c r := by
  have hint : interior (Metric.closedBall c r) = Metric.ball c r := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_)
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    rw [Metric.mem_ball]; refine lt_of_le_of_ne (interior_subset hy) fun heq ↦ ?_
    have hnorm_yc : ‖y - c‖ = r := dist_eq_norm y c ▸ heq
    let τ : ℝ := δ / (2 * r)
    have hτ : 0 < τ := by positivity
    have hz_ball : y + τ • (y - c) ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ.le, hnorm_yc]
      dsimp only [τ]; have : δ / (2 * r) * r = δ / 2 := by field_simp
      linarith
    have hz_cb : dist (y + τ • (y - c)) c ≤ r := hball hz_ball
    have hsub : y + τ • (y - c) - c = (1 + τ) • (y - c) := by rw [add_smul, one_smul]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_yc] at hz_cb
    nlinarith
  rw [frontier, Metric.isClosed_closedBall.closure_eq, hint, Metric.closedBall_sdiff_ball]

/-- Local $\varrho$-convexity of $t$ at $x \in \partial t$: $\overline{B}(x, \varepsilon) \cap t
\subseteq B$ for some $B \in \mathcal{B}_\varrho$ with $x \in \partial B$ and $\varepsilon > 0$. -/
def IsRhoConvexAt (ρ : ℝ) (t : Set Plane) (x : Plane) : Prop :=
  x ∈ frontier t ∧
    ∃ B ∈ discsOfRadius ρ, ∃ ε > 0, x ∈ frontier B ∧ Metric.closedBall x ε ∩ t ⊆ B

theorem isRhoConvexAt_def (ρ : ℝ) (t : Set Plane) (x : Plane) : IsRhoConvexAt ρ t x =
    (x ∈ frontier t ∧ ∃ B ∈ discsOfRadius ρ, ∃ ε > 0, x ∈ frontier B ∧
      Metric.closedBall x ε ∩ t ⊆ B) := by rfl
@[simp, grind =] theorem isRhoConvexAt_iff {ρ : ℝ} {t : Set Plane} {x : Plane} :
    IsRhoConvexAt ρ t x ↔ x ∈ frontier t ∧ ∃ B ∈ discsOfRadius ρ, ∃ ε > 0, x ∈ frontier B ∧
      Metric.closedBall x ε ∩ t ⊆ B := by rfl

theorem IsRhoConvexAt.mono {ρ₁ ρ₂ : ℝ} {t : Set Plane} {x : Plane}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hx : IsRhoConvexAt ρ₁ t x) : IsRhoConvexAt ρ₂ t x := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ
  rcases isRhoConvexAt_iff.mp hx with ⟨hx_fr, _, ⟨c, rfl⟩, ε, hε, hx_frB, hsub⟩
  rw [frontier_closedBall_eq_sphere c hρ₁, Metric.mem_sphere, dist_eq_norm] at hx_frB
  have hcx : ‖c - x‖ = ρ₁ := norm_sub_rev c x ▸ hx_frB
  let c' : Plane := x + (ρ₂ / ρ₁) • (c - x)
  refine isRhoConvexAt_iff.mpr ⟨hx_fr, Metric.closedBall c' ρ₂, ⟨c', rfl⟩, ε, hε, ?_,
    hsub.trans fun y hy ↦ ?_⟩
  · rw [frontier_closedBall_eq_sphere c' hρ₂, Metric.mem_sphere, dist_eq_norm]
    have hsub_xc : x - c' = -((ρ₂ / ρ₁) • (c - x)) := by dsimp only [c']; abel
    rw [hsub_xc, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hcx,
      div_mul_cancel₀ ρ₂ hρ₁.ne']
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have h_ratio : 0 ≤ ρ₂ / ρ₁ - 1 := sub_nonneg.mpr ((one_le_div hρ₁).mpr hρ)
    have hdecomp : y - c' = (y - c) - (ρ₂ / ρ₁ - 1) • (c - x) := by
      dsimp only [c']; rw [sub_smul, one_smul]; abel
    rw [hdecomp]
    calc ‖(y - c) - (ρ₂ / ρ₁ - 1) • (c - x)‖ ≤ ‖y - c‖ + ‖(ρ₂ / ρ₁ - 1) • (c - x)‖ :=
        norm_sub_le _ _
      _ = ‖y - c‖ + (ρ₂ / ρ₁ - 1) * ρ₁ := by rw [norm_smul, Real.norm_of_nonneg h_ratio, hcx]
      _ ≤ ρ₁ + (ρ₂ / ρ₁ - 1) * ρ₁ := by linarith
      _ = ρ₂ := by rw [sub_mul, one_mul, div_mul_cancel₀ ρ₂ hρ₁.ne']; ring

private theorem lie_isRhoConvexAt_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {ρ : ℝ} {t : Set Plane}
    {x : Plane} : IsRhoConvexAt ρ (e '' t) (e x) ↔ IsRhoConvexAt ρ t x := by
  have h_imp : ∀ (f : Plane ≃ₗᵢ[ℝ] Plane) {s : Set Plane} {z : Plane},
      IsRhoConvexAt ρ s z → IsRhoConvexAt ρ (f '' s) (f z) := fun f s z hz ↦ by
    rcases isRhoConvexAt_iff.mp hz with ⟨hz_fr, _, ⟨c, rfl⟩, ε, hε, hz_frB, hsub⟩
    refine isRhoConvexAt_iff.mpr ⟨lie_image_frontier f s ▸ ⟨z, hz_fr, rfl⟩,
      Metric.closedBall (f c) ρ, ⟨f c, rfl⟩, ε, hε, ?_, ?_⟩
    · rw [← lie_image_closedBall f, ← lie_image_frontier f]; exact ⟨z, hz_frB, rfl⟩
    · rintro _ ⟨hy_ball, w, hws, rfl⟩; rw [← lie_image_closedBall f]
      exact ⟨w, hsub ⟨by simpa [Metric.mem_closedBall, f.dist_map] using hy_ball, hws⟩, rfl⟩
  exact ⟨fun h ↦ by simpa [Set.image_image] using h_imp e.symm h, h_imp e⟩
theorem isRhoConvexAt_image_swapXY_iff {ρ : ℝ} {t : Set Plane} {x : Plane} :
    IsRhoConvexAt ρ (swapXY '' t) (swapXY x) ↔ IsRhoConvexAt ρ t x := by
  rw [← coe_swapXYLIE]; exact lie_isRhoConvexAt_iff swapXYLIE
theorem isRhoConvexAt_image_reflectX_iff {ρ : ℝ} {t : Set Plane} {x : Plane} :
    IsRhoConvexAt ρ (reflectX '' t) (reflectX x) ↔ IsRhoConvexAt ρ t x := by
  rw [← coe_reflectXLIE]; exact lie_isRhoConvexAt_iff reflectXLIE

/-- Family $\mathcal{F}_\varrho$ of sets $t \in \mathcal{T}$ inside $T$ that are $\varrho$-convex
at every point of $(\partial t) \cap \mathrm{int}(T)$. -/
def rhoConvexFamily (T : Set Plane) (ρ : ℝ) : Set (Set Plane) :=
  { t ∈ compactConvexBodies | t ⊆ T ∧ ∀ x ∈ frontier t ∩ interior T, IsRhoConvexAt ρ t x }

theorem rhoConvexFamily_def (T : Set Plane) (ρ : ℝ) : rhoConvexFamily T ρ =
    { t ∈ compactConvexBodies | t ⊆ T ∧ ∀ x ∈ frontier t ∩ interior T, IsRhoConvexAt ρ t x } :=
  by rfl
@[simp, grind =] theorem mem_rhoConvexFamily_iff {T : Set Plane} {ρ : ℝ} {t : Set Plane} :
    t ∈ rhoConvexFamily T ρ ↔
      t ∈ compactConvexBodies ∧ t ⊆ T ∧ ∀ x ∈ frontier t ∩ interior T, IsRhoConvexAt ρ t x :=
  by rfl
theorem self_mem_rhoConvexFamily {T : Set Plane} (hT : T ∈ compactConvexBodies) (ρ : ℝ) :
    T ∈ rhoConvexFamily T ρ :=
  mem_rhoConvexFamily_iff.mpr ⟨hT, Set.Subset.rfl, fun _ hx ↦ False.elim (hx.1.2 hx.2)⟩
theorem rhoConvexFamily_mono {T : Set Plane} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    rhoConvexFamily T ρ₁ ⊆ rhoConvexFamily T ρ₂ := fun t ht ↦ by
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨ht_body, ht_sub, ht_rho⟩
  exact mem_rhoConvexFamily_iff.mpr ⟨ht_body, ht_sub, fun x hx ↦ (ht_rho x hx).mono hρ₁ hρ⟩

private theorem lie_mem_rhoConvexFamily_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {T t : Set Plane} {ρ : ℝ} :
    e '' t ∈ rhoConvexFamily (e '' T) ρ ↔ t ∈ rhoConvexFamily T ρ := by
  have h_imp : ∀ (f : Plane ≃ₗᵢ[ℝ] Plane) {S s : Set Plane},
      s ∈ rhoConvexFamily S ρ → f '' s ∈ rhoConvexFamily (f '' S) ρ := fun f S s hs ↦ by
    rcases mem_rhoConvexFamily_iff.mp hs with ⟨hs_body, hs_sub, hs_rho⟩
    refine mem_rhoConvexFamily_iff.mpr
      ⟨(lie_mem_compactConvexBodies_iff f).mpr hs_body, Set.image_mono hs_sub, ?_⟩
    rintro y ⟨hy_fr, hy_int⟩
    rw [← lie_image_frontier f] at hy_fr; rw [← lie_image_interior f] at hy_int
    obtain ⟨x, hx_fr, rfl⟩ := hy_fr; obtain ⟨x', hx_int, hx_eq⟩ := hy_int
    exact (lie_isRhoConvexAt_iff f).mpr (hs_rho x ⟨hx_fr, f.injective hx_eq ▸ hx_int⟩)
  exact ⟨fun h ↦ by simpa [Set.image_image] using h_imp e.symm h, h_imp e⟩
theorem image_swapXY_mem_rhoConvexFamily_iff {T t : Set Plane} {ρ : ℝ} :
    swapXY '' t ∈ rhoConvexFamily (swapXY '' T) ρ ↔ t ∈ rhoConvexFamily T ρ := by
  rw [← coe_swapXYLIE]; exact lie_mem_rhoConvexFamily_iff swapXYLIE
theorem image_reflectX_mem_rhoConvexFamily_iff {T t : Set Plane} {ρ : ℝ} :
    reflectX '' t ∈ rhoConvexFamily (reflectX '' T) ρ ↔ t ∈ rhoConvexFamily T ρ := by
  rw [← coe_reflectXLIE]; exact lie_mem_rhoConvexFamily_iff reflectXLIE

/-- Family $\tau_\varrho = \{ (t, t_1) \in \tau_0 : t, t \setminus t_1 \in \mathcal{F}_\varrho \}$
of $\varrho$-convex souls inside $T$. -/
def soulFamilyRho (T : Set Plane) (ρ : ℝ) : Set (Set Plane × Set Plane) :=
  { p | IsSoul p ∧ p.1 ∈ rhoConvexFamily T ρ ∧ p.1 \ p.2 ∈ rhoConvexFamily T ρ }
/-- Family $\tau_{\varrho\sigma} = \{ (t, t_1) \in \tau_\varrho : d(t_1) \le \sigma \}$. -/
def soulFamilyRhoSigma (T : Set Plane) (ρ σ : ℝ) : Set (Set Plane × Set Plane) :=
  { p ∈ soulFamilyRho T ρ | Metric.diam p.2 ≤ σ }

theorem soulFamilyRho_def (T : Set Plane) (ρ : ℝ) : soulFamilyRho T ρ =
    { p | IsSoul p ∧ p.1 ∈ rhoConvexFamily T ρ ∧ p.1 \ p.2 ∈ rhoConvexFamily T ρ } := by rfl
@[simp, grind =] theorem mem_soulFamilyRho_iff {T : Set Plane} {ρ : ℝ}
    {p : Set Plane × Set Plane} : p ∈ soulFamilyRho T ρ ↔
      IsSoul p ∧ p.1 ∈ rhoConvexFamily T ρ ∧ p.1 \ p.2 ∈ rhoConvexFamily T ρ := by rfl
theorem soulFamilyRhoSigma_def (T : Set Plane) (ρ σ : ℝ) :
    soulFamilyRhoSigma T ρ σ = { p ∈ soulFamilyRho T ρ | Metric.diam p.2 ≤ σ } := by rfl
@[simp, grind =] theorem mem_soulFamilyRhoSigma_iff {T : Set Plane} {ρ σ : ℝ}
    {p : Set Plane × Set Plane} :
    p ∈ soulFamilyRhoSigma T ρ σ ↔ p ∈ soulFamilyRho T ρ ∧ Metric.diam p.2 ≤ σ := by rfl
theorem soulFamilyRho_mono {T : Set Plane} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    soulFamilyRho T ρ₁ ⊆ soulFamilyRho T ρ₂ := fun p hp ↦ by
  rcases mem_soulFamilyRho_iff.mp hp with ⟨hs, hp1, hp2⟩
  exact mem_soulFamilyRho_iff.mpr ⟨hs, rhoConvexFamily_mono hρ₁ hρ hp1,
    rhoConvexFamily_mono hρ₁ hρ hp2⟩
theorem soulFamilyRhoSigma_mono {T : Set Plane} {ρ₁ ρ₂ σ₁ σ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hσ : σ₁ ≤ σ₂) :
    soulFamilyRhoSigma T ρ₁ σ₁ ⊆ soulFamilyRhoSigma T ρ₂ σ₂ := fun p hp ↦ by
  rcases mem_soulFamilyRhoSigma_iff.mp hp with ⟨hs, hd⟩
  exact mem_soulFamilyRhoSigma_iff.mpr ⟨soulFamilyRho_mono hρ₁ hρ hs, hd.trans hσ⟩

private theorem lie_mem_soulFamilyRho_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {T t t₁ : Set Plane}
    {ρ : ℝ} : (e '' t, e '' t₁) ∈ soulFamilyRho (e '' T) ρ ↔ (t, t₁) ∈ soulFamilyRho T ρ := by
  rw [mem_soulFamilyRho_iff, mem_soulFamilyRho_iff]; dsimp only
  rw [lie_isSoul_iff e, ← Set.image_sdiff e.injective, lie_mem_rhoConvexFamily_iff e,
    lie_mem_rhoConvexFamily_iff e]
private theorem lie_mem_soulFamilyRhoSigma_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {T t t₁ : Set Plane}
    {ρ σ : ℝ} :
    (e '' t, e '' t₁) ∈ soulFamilyRhoSigma (e '' T) ρ σ ↔ (t, t₁) ∈ soulFamilyRhoSigma T ρ σ := by
  rw [mem_soulFamilyRhoSigma_iff, mem_soulFamilyRhoSigma_iff]; dsimp only
  rw [lie_mem_soulFamilyRho_iff e, e.isometry.diam_image]
theorem image_swapXY_mem_soulFamilyRho_iff {T t t₁ : Set Plane} {ρ : ℝ} :
    (swapXY '' t, swapXY '' t₁) ∈ soulFamilyRho (swapXY '' T) ρ ↔ (t, t₁) ∈ soulFamilyRho T ρ := by
  rw [← coe_swapXYLIE]; exact lie_mem_soulFamilyRho_iff swapXYLIE
theorem image_swapXY_mem_soulFamilyRhoSigma_iff {T t t₁ : Set Plane} {ρ σ : ℝ} :
    (swapXY '' t, swapXY '' t₁) ∈ soulFamilyRhoSigma (swapXY '' T) ρ σ ↔
      (t, t₁) ∈ soulFamilyRhoSigma T ρ σ := by
  rw [← coe_swapXYLIE]; exact lie_mem_soulFamilyRhoSigma_iff swapXYLIE
theorem image_reflectX_mem_soulFamilyRho_iff {T t t₁ : Set Plane} {ρ : ℝ} :
    (reflectX '' t, reflectX '' t₁) ∈ soulFamilyRho (reflectX '' T) ρ ↔
      (t, t₁) ∈ soulFamilyRho T ρ := by
  rw [← coe_reflectXLIE]; exact lie_mem_soulFamilyRho_iff reflectXLIE
theorem image_reflectX_mem_soulFamilyRhoSigma_iff {T t t₁ : Set Plane} {ρ σ : ℝ} :
    (reflectX '' t, reflectX '' t₁) ∈ soulFamilyRhoSigma (reflectX '' T) ρ σ ↔
      (t, t₁) ∈ soulFamilyRhoSigma T ρ σ := by
  rw [← coe_reflectXLIE]; exact lie_mem_soulFamilyRhoSigma_iff reflectXLIE

/-- Net $s \in \mathcal{N}_n^t$: $n > 0$, $s$ monotone, $s(n - 1) = t$, and each step
$(s(l), s(l) \setminus s(l - 1)) \in \tau_{\beta'\gamma'}$ for $l \ge 1$. -/
def IsNet (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (t : Set Plane) (s : Fin n → Set Plane) : Prop :=
  ∃ hn : 0 < n, (∀ i j : Fin n, i ≤ j → s i ⊆ s j) ∧ s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = t ∧
    ∀ (l : Fin n) (hl : 0 < l.val),
      (s l, s l \ s ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩) ∈
        soulFamilyRhoSigma T β' γ'

theorem isNet_def (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (t : Set Plane) (s : Fin n → Set Plane) :
    IsNet T β' γ' n t s = (∃ hn : 0 < n, (∀ i j : Fin n, i ≤ j → s i ⊆ s j) ∧
      s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = t ∧ ∀ (l : Fin n) (hl : 0 < l.val),
        (s l, s l \ s ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩) ∈
          soulFamilyRhoSigma T β' γ') := by rfl
@[simp, grind =] theorem isNet_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t : Set Plane}
    {s : Fin n → Set Plane} :
    IsNet T β' γ' n t s ↔ ∃ hn : 0 < n, (∀ i j : Fin n, i ≤ j → s i ⊆ s j) ∧
      s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = t ∧ ∀ (l : Fin n) (hl : 0 < l.val),
        (s l, s l \ s ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩) ∈
          soulFamilyRhoSigma T β' γ' := by rfl

theorem mem_rhoConvexFamily_of_isNet {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t : Set Plane}
    {s : Fin n → Set Plane} (ht : t ∈ rhoConvexFamily T β') (hs : IsNet T β' γ' n t s)
    (l : Fin n) : s l ∈ rhoConvexFamily T β' := by
  obtain ⟨hn, hmono, hlast, hstep⟩ := isNet_iff.mp hs
  by_cases hl_end : l.val = n - 1
  · have hl_eq : l = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hl_end
    rw [hl_eq, hlast]; exact ht
  · let l' : Fin n := ⟨l.val + 1, by omega⟩
    have hl'_pos : 0 < l'.val := Nat.succ_pos l.val
    have hprev : (⟨l'.val - 1, lt_trans (Nat.sub_lt hl'_pos zero_lt_one) l'.isLt⟩ : Fin n) = l :=
      Fin.ext (Nat.add_sub_cancel l.val 1)
    have h_diff := (mem_soulFamilyRho_iff.mp (mem_soulFamilyRhoSigma_iff.mp
      (hstep l' hl'_pos)).1).2.2
    rw [hprev] at h_diff
    have hsub : s l ⊆ s l' := hmono l l' (Fin.le_def.mpr (Nat.le_succ l.val))
    have h_sdiff : s l' \ (s l' \ s l) = s l := by
      ext x; have := @hsub x; simp only [Set.mem_sdiff]; tauto
    rwa [h_sdiff] at h_diff

/-- Relative net $s \in \mathcal{N}_n^{(t, t_1)}$: a net in $\mathcal{N}_n^t$ with $s(0) = t
\setminus t_1$. -/
def IsRelNet (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (p : Set Plane × Set Plane)
    (s : Fin n → Set Plane) : Prop :=
  ∃ hn : 0 < n, IsNet T β' γ' n p.1 s ∧ s ⟨0, hn⟩ = p.1 \ p.2

theorem isRelNet_def (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (p : Set Plane × Set Plane)
    (s : Fin n → Set Plane) :
    IsRelNet T β' γ' n p s = (∃ hn : 0 < n, IsNet T β' γ' n p.1 s ∧ s ⟨0, hn⟩ = p.1 \ p.2) := by
  rfl
@[simp, grind =] theorem isRelNet_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ}
    {p : Set Plane × Set Plane} {s : Fin n → Set Plane} :
    IsRelNet T β' γ' n p s ↔ ∃ hn : 0 < n, IsNet T β' γ' n p.1 s ∧ s ⟨0, hn⟩ = p.1 \ p.2 := by rfl

/-- Station $s \in \mathcal{S}_n^{t_1}$: $\emptyset = s(0) \subseteq \dots \subseteq s(n - 1) =
t_1$ such that $l \mapsto (t \setminus t_1) \cup s(l) \in \mathcal{N}_n^t$ for all
$(t, t_1) \in \tau_{\beta' / 2}$. -/
def IsStation (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (t₁ : Set Plane)
    (s : Fin n → Set Plane) : Prop :=
  ∃ hn : 0 < n, s ⟨0, hn⟩ = ∅ ∧ s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = t₁ ∧
    (∀ i j : Fin n, i ≤ j → s i ⊆ s j) ∧
    ∀ t : Set Plane, (t, t₁) ∈ soulFamilyRho T (β' / 2) → IsNet T β' γ' n t (fun l ↦ (t \ t₁) ∪ s l)

theorem isStation_def (T : Set Plane) (β' γ' : ℝ) (n : ℕ) (t₁ : Set Plane)
    (s : Fin n → Set Plane) : IsStation T β' γ' n t₁ s =
      (∃ hn : 0 < n, s ⟨0, hn⟩ = ∅ ∧ s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = t₁ ∧
        (∀ i j : Fin n, i ≤ j → s i ⊆ s j) ∧ ∀ t : Set Plane,
          (t, t₁) ∈ soulFamilyRho T (β' / 2) → IsNet T β' γ' n t (fun l ↦ (t \ t₁) ∪ s l)) := by rfl
@[simp, grind =] theorem isStation_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t₁ : Set Plane}
    {s : Fin n → Set Plane} : IsStation T β' γ' n t₁ s ↔
      ∃ hn : 0 < n, s ⟨0, hn⟩ = ∅ ∧ s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = t₁ ∧
        (∀ i j : Fin n, i ≤ j → s i ⊆ s j) ∧ ∀ t : Set Plane,
          (t, t₁) ∈ soulFamilyRho T (β' / 2) → IsNet T β' γ' n t (fun l ↦ (t \ t₁) ∪ s l) := by rfl

private theorem lie_isNet_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {T : Set Plane} {β' γ' : ℝ} {n : ℕ}
    {t : Set Plane} {s : Fin n → Set Plane} :
    IsNet (e '' T) β' γ' n (e '' t) (fun l ↦ e '' s l) ↔ IsNet T β' γ' n t s := by
  rw [isNet_iff, isNet_iff]
  refine exists_congr fun hn ↦ and_congr ?_ (and_congr ?_ (forall₂_congr fun l hl ↦ ?_))
  · exact forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ Set.image_subset_image_iff e.injective
  · exact Set.image_eq_image e.injective
  · rw [← Set.image_sdiff e.injective, lie_mem_soulFamilyRhoSigma_iff e]

private theorem lie_isStation_iff (e : Plane ≃ₗᵢ[ℝ] Plane) {T : Set Plane} {β' γ' : ℝ} {n : ℕ}
    {t₁ : Set Plane} {s : Fin n → Set Plane} :
    IsStation (e '' T) β' γ' n (e '' t₁) (fun l ↦ e '' s l) ↔ IsStation T β' γ' n t₁ s := by
  have h_imp : ∀ (f : Plane ≃ₗᵢ[ℝ] Plane) {S r₁ : Set Plane} {u : Fin n → Set Plane},
      IsStation S β' γ' n r₁ u → IsStation (f '' S) β' γ' n (f '' r₁) (fun l ↦ f '' u l) := by
    intro f S r₁ u hu
    obtain ⟨hn, hu0, hun, hmono, hnet⟩ := isStation_iff.mp hu
    refine isStation_iff.mpr ⟨hn, by simp [hu0], by simp [hun],
      fun i j hij ↦ Set.image_mono (hmono i j hij), fun t' ht' ↦ ?_⟩
    have ht'_src : (f.symm '' t', r₁) ∈ soulFamilyRho S (β' / 2) := by
      simpa [Set.image_image] using (lie_mem_soulFamilyRho_iff f.symm).mpr ht'
    have h_u := (lie_isNet_iff f).mpr (hnet (f.symm '' t') ht'_src)
    have ht'_eq : f '' (f.symm '' t') = t' := by simp [Set.image_image]
    have hfun : (fun l ↦ f '' ((f.symm '' t' \ r₁) ∪ u l)) =
        fun l ↦ (t' \ f '' r₁) ∪ f '' u l := by
      ext l x; rw [Set.image_union, Set.image_sdiff f.injective, ht'_eq]
    rwa [ht'_eq, hfun] at h_u
  exact ⟨fun h ↦ by simpa [Set.image_image] using h_imp e.symm h, h_imp e⟩

theorem isNet_image_swapXY_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t : Set Plane}
    {s : Fin n → Set Plane} :
    IsNet (swapXY '' T) β' γ' n (swapXY '' t) (fun l ↦ swapXY '' s l) ↔ IsNet T β' γ' n t s := by
  rw [← coe_swapXYLIE]; exact lie_isNet_iff swapXYLIE
theorem isNet_image_reflectX_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t : Set Plane}
    {s : Fin n → Set Plane} :
    IsNet (reflectX '' T) β' γ' n (reflectX '' t) (fun l ↦ reflectX '' s l) ↔
      IsNet T β' γ' n t s := by rw [← coe_reflectXLIE]; exact lie_isNet_iff reflectXLIE
theorem isStation_image_swapXY_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t₁ : Set Plane}
    {s : Fin n → Set Plane} :
    IsStation (swapXY '' T) β' γ' n (swapXY '' t₁) (fun l ↦ swapXY '' s l) ↔
      IsStation T β' γ' n t₁ s := by rw [← coe_swapXYLIE]; exact lie_isStation_iff swapXYLIE
theorem isStation_image_reflectX_iff {T : Set Plane} {β' γ' : ℝ} {n : ℕ} {t₁ : Set Plane}
    {s : Fin n → Set Plane} :
    IsStation (reflectX '' T) β' γ' n (reflectX '' t₁) (fun l ↦ reflectX '' s l) ↔
      IsStation T β' γ' n t₁ s := by rw [← coe_reflectXLIE]; exact lie_isStation_iff reflectXLIE

end Papers.arxiv_2407_03016
