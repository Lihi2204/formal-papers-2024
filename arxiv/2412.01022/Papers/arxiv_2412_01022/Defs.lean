module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana M. Osipchuk, "On weakly $1$-convex
   and weakly $1$-semiconvex sets", arXiv:2412.01022, https://arxiv.org/abs/2412.01022. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.MetricSpace.Basic

/-!
# Definitions for Weakly $m$-Convex and Weakly $m$-Semiconvex Sets

Core geometric definitions and dimension-$1$ characterizations for weakly $m$-convex sets,
weakly $m$-semiconvex sets, outside approximations of closed sets, and $m$-nonconvexity /
$m$-nonsemiconvexity point sets in real Euclidean space $\mathbb{R}^n$, modeled on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `Papers.arxiv_2412_01022.unitSphere`: the unit sphere $S^{n-1} \subset \mathbb{R}^n$.
- `Papers.arxiv_2412_01022.ray`: the closed ray $\eta_\alpha(y) = \{t\alpha + y : t \ge 0\}$.
- `Papers.arxiv_2412_01022.line`: the straight line
  $\gamma_\alpha(y) = \{t\alpha + y : t \in \mathbb{R}\}$.
- `Papers.arxiv_2412_01022.IsPlane`: $m$-dimensional affine subspaces of $\mathbb{R}^n$.
- `Papers.arxiv_2412_01022.IsHalfPlane`: $m$-dimensional closed half-planes of $\mathbb{R}^n$.
- `Papers.arxiv_2412_01022.IsWeaklyMConvexOpen` / `IsWeaklyMSemiconvexOpen`: weakly $m$-convex
  and weakly $m$-semiconvex open subsets of $\mathbb{R}^n$.
- `Papers.arxiv_2412_01022.IsApproximatedFromOutside`: outside approximation of a set by a
  decreasing sequence of open sets.
- `Papers.arxiv_2412_01022.IsWeaklyMConvexClosed` / `IsWeaklyMSemiconvexClosed`: weakly
  $m$-convex and weakly $m$-semiconvex closed subsets of $\mathbb{R}^n$.
- `Papers.arxiv_2412_01022.mNonconvexityPoints` / `mNonsemiconvexityPoints` and their $m = 1$
  specializations `nonconvexityPoints` ($E^\triangle$) and
  `nonsemiconvexityPoints` ($E^\diamondsuit$).

## Source correspondence

- Section 1 (`Osipchuk_arxiv_2024.tex`, `arXiv:2412.01022`,
  lines 73–102): $m$-dimensional planes and half-planes, Definition 1, outside
  approximation (lines 81–86), Definition 2, Definition 3.
- Section 2 (`Osipchuk_arxiv_2024.tex`, lines 208–215): $U(y, \varepsilon)$, $S^{n-1}$,
  $\eta_\alpha(y)$, and $\gamma_\alpha(y)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01022

/-- Euclidean $n$-space $\mathbb{R}^n$. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere $S^{n-1} = \{z \in \mathbb{R}^n : \|z\| = 1\}$. -/
noncomputable def unitSphere (n : ℕ) : Set (Euc n) := Metric.sphere (0 : Euc n) 1

/-- The closed ray $\eta_\alpha(y) = \{t \cdot \alpha + y : t \in [0, +\infty)\}$ emanating
from $y$ in direction $\alpha$. -/
def ray {n : ℕ} (y α : Euc n) : Set (Euc n) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • α + y}

/-- The straight line $\gamma_\alpha(y) = \{t \cdot \alpha + y : t \in \mathbb{R}\}$ passing
through $y$ in direction $\alpha$. -/
def line {n : ℕ} (y α : Euc n) : Set (Euc n) :=
  {x | ∃ t : ℝ, x = t • α + y}

/-- An $m$-dimensional plane in $\mathbb{R}^n$: a nonempty affine subspace whose direction
subspace has dimension $m$. -/
def IsPlane {n : ℕ} (m : ℕ) (L : AffineSubspace ℝ (Euc n)) : Prop :=
  (L : Set (Euc n)).Nonempty ∧ Module.finrank ℝ L.direction = m

/-- An $m$-dimensional closed half-plane in $\mathbb{R}^n$: one of the two closed regions into
which an $m$-dimensional plane $L$ is divided by an $(m - 1)$-dimensional hyperplane of $L$,
defined as $\{x \in L : 0 \le \varphi(x - p)\}$ for a nonzero linear functional $\varphi$ on
$L.\mathrm{direction}$ and base point $p \in L$. -/
def IsHalfPlane {n : ℕ} (m : ℕ) (H : Set (Euc n)) : Prop :=
  ∃ (L : AffineSubspace ℝ (Euc n)) (p : Euc n) (hp : p ∈ L) (φ : L.direction →ₗ[ℝ] ℝ),
    IsPlane m L ∧ φ ≠ 0 ∧
    ∀ x : Euc n, x ∈ H ↔ ∃ hx : x ∈ L, 0 ≤ φ ⟨x -ᵥ p, L.vsub_mem_direction hx hp⟩

/-- Definition 1: an open subset $E \subset \mathbb{R}^n$ is **weakly
$m$-convex** ($\mathbf{WC}^n_m$) if through every boundary point $x \in \partial E$ there passes
an $m$-dimensional plane $L$ disjoint from $E$. -/
def IsWeaklyMConvexOpen {n : ℕ} (m : ℕ) (E : Set (Euc n)) : Prop :=
  IsOpen E ∧ ∀ x ∈ frontier E, ∃ L : AffineSubspace ℝ (Euc n),
    IsPlane m L ∧ x ∈ L ∧ Disjoint (L : Set (Euc n)) E

/-- Definition 1: an open subset $E \subset \mathbb{R}^n$ is **weakly
$m$-semiconvex** ($\mathbf{WS}^n_m$) if through every boundary point $x \in \partial E$ there
passes an $m$-dimensional half-plane $H$ disjoint from $E$. -/
def IsWeaklyMSemiconvexOpen {n : ℕ} (m : ℕ) (E : Set (Euc n)) : Prop :=
  IsOpen E ∧ ∀ x ∈ frontier E, ∃ H : Set (Euc n),
    IsHalfPlane m H ∧ x ∈ H ∧ Disjoint H E

/-- A set $A \subset \mathbb{R}^n$ is **approximated from the outside** by a sequence of open
sets $(G_k)_{k \in \mathbb{N}}$ if $\overline{G_{k+1}} \subseteq G_k$ for all $k$ and
$A = \bigcap_{k \in \mathbb{N}} G_k$. -/
def IsApproximatedFromOutside {n : ℕ} (A : Set (Euc n)) (G : ℕ → Set (Euc n)) : Prop :=
  (∀ k : ℕ, IsOpen (G k)) ∧ (∀ k : ℕ, closure (G (k + 1)) ⊆ G k) ∧ A = ⋂ k : ℕ, G k

/-- Definition 2: a closed subset $E \subset \mathbb{R}^n$ is **weakly
$m$-convex** if it can be approximated from the outside by a sequence of open weakly
$m$-convex sets. -/
def IsWeaklyMConvexClosed {n : ℕ} (m : ℕ) (E : Set (Euc n)) : Prop :=
  IsClosed E ∧ ∃ G : ℕ → Set (Euc n),
    IsApproximatedFromOutside E G ∧ ∀ k : ℕ, IsWeaklyMConvexOpen m (G k)

/-- Definition 2: a closed subset $E \subset \mathbb{R}^n$ is **weakly
$m$-semiconvex** if it can be approximated from the outside by a sequence of open weakly
$m$-semiconvex sets. -/
def IsWeaklyMSemiconvexClosed {n : ℕ} (m : ℕ) (E : Set (Euc n)) : Prop :=
  IsClosed E ∧ ∃ G : ℕ → Set (Euc n),
    IsApproximatedFromOutside E G ∧ ∀ k : ℕ, IsWeaklyMSemiconvexOpen m (G k)

/-- Definition 3: the **$m$-nonconvexity-point set** $E_m^\triangle$ of
$E \subset \mathbb{R}^n$, consisting of all $x \in \mathbb{R}^n \setminus E$ such that every
$m$-dimensional plane passing through $x$ intersects $E$. -/
def mNonconvexityPoints {n : ℕ} (m : ℕ) (E : Set (Euc n)) : Set (Euc n) :=
  {x ∈ Eᶜ | ∀ L : AffineSubspace ℝ (Euc n),
    IsPlane m L → x ∈ L → ((L : Set (Euc n)) ∩ E).Nonempty}

/-- Definition 3: the **$m$-nonsemiconvexity-point set** $E_m^\diamondsuit$ of
$E \subset \mathbb{R}^n$, consisting of all $x \in \mathbb{R}^n \setminus E$ such that every
$m$-dimensional half-plane passing through $x$ intersects $E$. -/
def mNonsemiconvexityPoints {n : ℕ} (m : ℕ) (E : Set (Euc n)) : Set (Euc n) :=
  {x ∈ Eᶜ | ∀ H : Set (Euc n), IsHalfPlane m H → x ∈ H → (H ∩ E).Nonempty}

/-- The $1$-nonconvexity-point set $E^\triangle := E_1^\triangle$. -/
def nonconvexityPoints {n : ℕ} (E : Set (Euc n)) : Set (Euc n) :=
  mNonconvexityPoints 1 E

/-- The $1$-nonsemiconvexity-point set $E^\diamondsuit := E_1^\diamondsuit$. -/
def nonsemiconvexityPoints {n : ℕ} (E : Set (Euc n)) : Set (Euc n) :=
  mNonsemiconvexityPoints 1 E

/-! ### Basic Unfolding & Membership API -/

theorem unitSphere_def (n : ℕ) : unitSphere n = Metric.sphere (0 : Euc n) 1 := by rfl

@[simp]
theorem mem_unitSphere_iff {n : ℕ} {α : Euc n} : α ∈ unitSphere n ↔ ‖α‖ = 1 := by
  simp [unitSphere]

theorem neg_mem_unitSphere {n : ℕ} {α : Euc n} (hα : α ∈ unitSphere n) :
    -α ∈ unitSphere n := by
  simpa [unitSphere] using hα

theorem ray_def {n : ℕ} (y α : Euc n) :
    ray y α = {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • α + y} := by rfl

@[simp]
theorem mem_ray_iff {n : ℕ} {y α x : Euc n} :
    x ∈ ray y α ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • α + y := by rfl

theorem self_mem_ray {n : ℕ} (y α : Euc n) : y ∈ ray y α :=
  ⟨0, le_refl 0, by simp⟩

theorem add_smul_mem_ray {n : ℕ} (y α : Euc n) {t : ℝ} (ht : 0 ≤ t) :
    t • α + y ∈ ray y α :=
  ⟨t, ht, rfl⟩

theorem line_def {n : ℕ} (y α : Euc n) :
    line y α = {x | ∃ t : ℝ, x = t • α + y} := by rfl

@[simp]
theorem mem_line_iff {n : ℕ} {y α x : Euc n} :
    x ∈ line y α ↔ ∃ t : ℝ, x = t • α + y := by rfl

theorem self_mem_line {n : ℕ} (y α : Euc n) : y ∈ line y α :=
  ⟨0, by simp⟩

theorem add_smul_mem_line {n : ℕ} (y α : Euc n) (t : ℝ) :
    t • α + y ∈ line y α :=
  ⟨t, rfl⟩

theorem line_neg_dir {n : ℕ} (y α : Euc n) : line y (-α) = line y α := by
  ext x
  simp only [mem_line_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by simpa [neg_smul] using ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨-t, by simpa [neg_smul] using ht⟩⟩

theorem ray_subset_line {n : ℕ} (y α : Euc n) : ray y α ⊆ line y α := by
  rintro x ⟨t, _, rfl⟩
  exact ⟨t, rfl⟩

theorem ray_sub_subset_ray {n : ℕ} {y α z : Euc n} (hz : z ∈ ray y α) :
    ray z α ⊆ ray y α := by
  rcases hz with ⟨t₀, ht₀, rfl⟩
  rintro x ⟨t, ht, rfl⟩
  refine ⟨t + t₀, add_nonneg ht ht₀, ?_⟩
  rw [add_smul, add_assoc]

theorem nonconvexityPoints_def {n : ℕ} (E : Set (Euc n)) :
    nonconvexityPoints E = mNonconvexityPoints 1 E := by rfl

theorem nonsemiconvexityPoints_def {n : ℕ} (E : Set (Euc n)) :
    nonsemiconvexityPoints E = mNonsemiconvexityPoints 1 E := by rfl

theorem nonconvexityPoints_subset_compl {n : ℕ} (E : Set (Euc n)) :
    nonconvexityPoints E ⊆ Eᶜ := fun _ hx ↦ hx.1

theorem nonsemiconvexityPoints_subset_compl {n : ℕ} (E : Set (Euc n)) :
    nonsemiconvexityPoints E ⊆ Eᶜ := fun _ hx ↦ hx.1

/-! ### Outside Approximation Closedness (Section 1, lines 85–86) -/

/-- Any subset of $\mathbb{R}^n$ approximated from the outside by a sequence of open sets is
closed. -/
theorem isClosed_of_isApproximatedFromOutside {n : ℕ} {A : Set (Euc n)} {G : ℕ → Set (Euc n)}
    (hG : IsApproximatedFromOutside A G) : IsClosed A := by
  rcases hG with ⟨_, h_clos, rfl⟩
  have h_eq : (⋂ k : ℕ, G k) = ⋂ k : ℕ, closure (G (k + 1)) := by
    ext x
    simp only [Set.mem_iInter]
    refine ⟨fun hx k ↦ subset_closure (hx (k + 1)), fun hx k ↦ ?_⟩
    exact h_clos k (hx k)
  rw [h_eq]
  exact isClosed_iInter fun k ↦ isClosed_closure

/-! ### Dimension-1 Plane / Half-Plane Equivalences -/

/-- For any unit vector $\alpha \in S^{n-1}$ and point $y \in \mathbb{R}^n$, the straight line
$\gamma_\alpha(y)$ is a $1$-dimensional affine subspace passing through $y$. -/
theorem isPlane_one_line {n : ℕ} (y : Euc n) {α : Euc n} (hα : α ∈ unitSphere n) :
    ∃ L : AffineSubspace ℝ (Euc n), IsPlane 1 L ∧ y ∈ L ∧ (L : Set (Euc n)) = line y α := by
  have hα_ne : α ≠ 0 := by
    intro h0
    simp [h0] at hα
  let d : Submodule ℝ (Euc n) := Submodule.span ℝ ({α} : Set (Euc n))
  let L : AffineSubspace ℝ (Euc n) := AffineSubspace.mk' y d
  refine ⟨L, ⟨⟨y, AffineSubspace.self_mem_mk' y d⟩, ?_⟩, AffineSubspace.self_mem_mk' y d, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton hα_ne
  · ext x
    simp only [SetLike.mem_coe, L, AffineSubspace.mem_mk', vsub_eq_sub, d,
      Submodule.mem_span_singleton, mem_line_iff]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, sub_eq_iff_eq_add.mp ht.symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp⟩

/-- Every $1$-dimensional affine subspace $L$ passing through $y$ equals $\gamma_\alpha(y)$ for
some unit vector $\alpha \in S^{n-1}$. -/
theorem exists_line_of_isPlane_one {n : ℕ} {L : AffineSubspace ℝ (Euc n)}
    (hL : IsPlane 1 L) {y : Euc n} (hy : y ∈ L) :
    ∃ α ∈ unitSphere n, (L : Set (Euc n)) = line y α := by
  have hfin : Module.finrank ℝ L.direction = 1 := hL.2
  have hnt : Nontrivial L.direction := Module.nontrivial_of_finrank_eq_succ hfin
  obtain ⟨⟨v, hv⟩, hv_ne⟩ := exists_ne (0 : L.direction)
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let α : Euc n := ‖v‖⁻¹ • v
  have hα_sphere : α ∈ unitSphere n := by
    rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hα_dir : α ∈ L.direction := L.direction.smul_mem ‖v‖⁻¹ hv
  have hα_ne : α ≠ 0 := by
    intro h0
    simp [h0] at hα_sphere
  have hspan : Submodule.span ℝ ({α} : Set (Euc n)) = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hα_dir
    · rw [finrank_span_singleton hα_ne, hfin]
  refine ⟨α, hα_sphere, ?_⟩
  ext x
  simp only [SetLike.mem_coe, mem_line_iff]
  constructor
  · intro hx
    have hsub : x -ᵥ y ∈ L.direction := L.vsub_mem_direction hx hy
    rw [← hspan, Submodule.mem_span_singleton] at hsub
    rcases hsub with ⟨t, ht⟩
    rw [vsub_eq_sub] at ht
    exact ⟨t, sub_eq_iff_eq_add.mp ht.symm⟩
  · rintro ⟨t, rfl⟩
    have hmem : t • α ∈ L.direction := L.direction.smul_mem t hα_dir
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hmem hy

/-- For any unit vector $\alpha \in S^{n-1}$ and point $y \in \mathbb{R}^n$, the closed ray
$\eta_\alpha(y)$ is a $1$-dimensional closed half-plane containing $y$. -/
theorem isHalfPlane_one_ray {n : ℕ} (y : Euc n) {α : Euc n} (hα : α ∈ unitSphere n) :
    IsHalfPlane 1 (ray y α) := by
  have hα_norm : ‖α‖ = 1 := mem_unitSphere_iff.mp hα
  have hα_ne : α ≠ 0 := by
    intro h0
    simp [h0] at hα_norm
  let d : Submodule ℝ (Euc n) := Submodule.span ℝ ({α} : Set (Euc n))
  let L : AffineSubspace ℝ (Euc n) := AffineSubspace.mk' y d
  have hL : IsPlane 1 L := by
    refine ⟨⟨y, AffineSubspace.self_mem_mk' y d⟩, ?_⟩
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton hα_ne
  have hy : y ∈ L := AffineSubspace.self_mem_mk' y d
  have hα_dir : α ∈ L.direction := by
    rw [AffineSubspace.direction_mk']
    exact Submodule.mem_span_singleton_self α
  let φ : L.direction →ₗ[ℝ] ℝ := (innerSL ℝ α).toLinearMap.comp L.direction.subtype
  have hφ_α : φ ⟨α, hα_dir⟩ = 1 := by
    simp [φ, hα_norm]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 ⟨α, hα_dir⟩
    simp [hφ_α] at this
  refine ⟨L, y, hy, φ, hL, hφ_ne, fun x ↦ ?_⟩
  simp only [mem_ray_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hxL : t • α + y ∈ L := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right]
      exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
    refine ⟨hxL, ?_⟩
    have hinner : φ ⟨(t • α + y) -ᵥ y, L.vsub_mem_direction hxL hy⟩ = t := by
      simp [φ, inner_smul_right, hα_norm]
    rw [hinner]
    exact ht
  · rintro ⟨hxL, hnonneg⟩
    have hsub : x -ᵥ y ∈ d := by
      simpa [L, AffineSubspace.direction_mk'] using L.vsub_mem_direction hxL hy
    rcases Submodule.mem_span_singleton.mp hsub with ⟨t, ht⟩
    have hx_eq : x = t • α + y := by
      rw [vsub_eq_sub] at ht
      exact sub_eq_iff_eq_add.mp ht.symm
    refine ⟨t, ?_, hx_eq⟩
    have hinner : φ ⟨x -ᵥ y, L.vsub_mem_direction hxL hy⟩ = t := by
      simp [φ, hx_eq, inner_smul_right, hα_norm]
    rwa [hinner] at hnonneg

/-- Every $1$-dimensional closed half-plane $H$ is a closed ray $\eta_\alpha(p)$ for some
base point $p \in H$ and unit vector $\alpha \in S^{n-1}$. -/
theorem exists_ray_of_isHalfPlane_one {n : ℕ} {H : Set (Euc n)} (hH : IsHalfPlane 1 H) :
    ∃ (p : Euc n) (α : Euc n), α ∈ unitSphere n ∧ H = ray p α := by
  rcases hH with ⟨L, p, hp, φ, hL, hφ_ne, hmem⟩
  obtain ⟨β, hβ_sphere, hL_eq⟩ := exists_line_of_isPlane_one hL hp
  have hβ_dir : β ∈ L.direction := by
    have : β + p ∈ (L : Set (Euc n)) := by
      rw [hL_eq]
      exact ⟨1, by simp⟩
    simpa [vsub_eq_sub] using L.vsub_mem_direction this hp
  have hβ_ne : β ≠ 0 := by
    intro h0
    simp [h0] at hβ_sphere
  have hspan : Submodule.span ℝ ({β} : Set (Euc n)) = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hβ_dir
    · rw [finrank_span_singleton hβ_ne, hL.2]
  have hφ_β_ne : φ ⟨β, hβ_dir⟩ ≠ 0 := by
    intro hzero
    apply hφ_ne
    ext ⟨v, hv⟩
    rw [← hspan, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨t, rfl⟩
    have hvec : (⟨t • β, L.direction.smul_mem t hβ_dir⟩ : L.direction) = t • ⟨β, hβ_dir⟩ := rfl
    rw [hvec, map_smul, smul_eq_mul, hzero, mul_zero, LinearMap.zero_apply]
  by_cases hpos : 0 < φ ⟨β, hβ_dir⟩
  · refine ⟨p, β, hβ_sphere, ?_⟩
    ext x
    rw [hmem, mem_ray_iff]
    constructor
    · rintro ⟨hxL, hnonneg⟩
      have hx_line : x ∈ line p β := by
        rw [← hL_eq]
        exact hxL
      rcases hx_line with ⟨t, rfl⟩
      refine ⟨t, ?_, rfl⟩
      have hvec : (⟨(t • β + p) -ᵥ p, L.vsub_mem_direction hxL hp⟩ : L.direction) =
          t • ⟨β, hβ_dir⟩ := by
        apply Subtype.ext
        simp [vsub_eq_sub]
      rw [hvec, map_smul, smul_eq_mul] at hnonneg
      exact nonneg_of_mul_nonneg_left hnonneg hpos
    · rintro ⟨t, ht, rfl⟩
      have hxL : t • β + p ∈ L := by
        have : t • β + p ∈ (L : Set (Euc n)) := by
          rw [hL_eq]
          exact ⟨t, rfl⟩
        exact this
      refine ⟨hxL, ?_⟩
      have hvec : (⟨(t • β + p) -ᵥ p, L.vsub_mem_direction hxL hp⟩ : L.direction) =
          t • ⟨β, hβ_dir⟩ := by
        apply Subtype.ext
        simp [vsub_eq_sub]
      rw [hvec, map_smul, smul_eq_mul]
      exact mul_nonneg ht hpos.le
  · have hneg : φ ⟨β, hβ_dir⟩ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hφ_β_ne
    have h_negβ_dir : -β ∈ L.direction := L.direction.neg_mem hβ_dir
    have hpos' : 0 < φ ⟨-β, h_negβ_dir⟩ := by
      have hvec : (⟨-β, h_negβ_dir⟩ : L.direction) = -⟨β, hβ_dir⟩ := rfl
      rw [hvec, map_neg]
      linarith
    refine ⟨p, -β, neg_mem_unitSphere hβ_sphere, ?_⟩
    ext x
    rw [hmem, mem_ray_iff]
    constructor
    · rintro ⟨hxL, hnonneg⟩
      have hx_line : x ∈ line p (-β) := by
        rw [line_neg_dir, ← hL_eq]
        exact hxL
      rcases hx_line with ⟨t, rfl⟩
      refine ⟨t, ?_, rfl⟩
      have hvec : (⟨(t • (-β) + p) -ᵥ p, L.vsub_mem_direction hxL hp⟩ : L.direction) =
          t • ⟨-β, h_negβ_dir⟩ := by
        apply Subtype.ext
        simp [vsub_eq_sub]
      rw [hvec, map_smul, smul_eq_mul] at hnonneg
      exact nonneg_of_mul_nonneg_left hnonneg hpos'
    · rintro ⟨t, ht, rfl⟩
      have hxL : t • (-β) + p ∈ L := by
        have : t • (-β) + p ∈ (L : Set (Euc n)) := by
          rw [hL_eq, ← line_neg_dir]
          exact ⟨t, rfl⟩
        exact this
      refine ⟨hxL, ?_⟩
      have hvec : (⟨(t • (-β) + p) -ᵥ p, L.vsub_mem_direction hxL hp⟩ : L.direction) =
          t • ⟨-β, h_negβ_dir⟩ := by
        apply Subtype.ext
        simp [vsub_eq_sub]
      rw [hvec, map_smul, smul_eq_mul]
      exact mul_nonneg ht hpos'.le

/-- Characterization of $E^\triangle$: $x \in E^\triangle$ iff $x \notin E$ and every straight
line $\gamma_\alpha(x)$ ($\alpha \in S^{n-1}$) intersects $E$. -/
theorem mem_nonconvexityPoints_iff {n : ℕ} {E : Set (Euc n)} {x : Euc n} :
    x ∈ nonconvexityPoints E ↔ x ∉ E ∧ ∀ α ∈ unitSphere n, (line x α ∩ E).Nonempty := by
  simp only [nonconvexityPoints, mNonconvexityPoints, Set.mem_ofPred_eq, Set.mem_compl_iff]
  refine and_congr_right fun _ ↦ ⟨fun h α hα ↦ ?_, fun h L hL hxL ↦ ?_⟩
  · obtain ⟨L, hL, hxL, hL_eq⟩ := isPlane_one_line x hα
    rw [← hL_eq]
    exact h L hL hxL
  · obtain ⟨α, hα, hL_eq⟩ := exists_line_of_isPlane_one hL hxL
    rw [hL_eq]
    exact h α hα

/-- Characterization of $E^\diamondsuit$: $x \in E^\diamondsuit$ iff $x \notin E$ and every ray
$\eta_\alpha(x)$ ($\alpha \in S^{n-1}$) emanating from $x$ intersects $E$. -/
theorem mem_nonsemiconvexityPoints_iff {n : ℕ} {E : Set (Euc n)} {x : Euc n} :
    x ∈ nonsemiconvexityPoints E ↔ x ∉ E ∧ ∀ α ∈ unitSphere n, (ray x α ∩ E).Nonempty := by
  simp only [nonsemiconvexityPoints, mNonsemiconvexityPoints, Set.mem_ofPred_eq, Set.mem_compl_iff]
  refine and_congr_right fun _ ↦ ⟨fun h α hα ↦ ?_, fun h H hH hxH ↦ ?_⟩
  · exact h (ray x α) (isHalfPlane_one_ray x hα) (self_mem_ray x α)
  · obtain ⟨p, α, hα, rfl⟩ := exists_ray_of_isHalfPlane_one hH
    exact (h α hα).mono (Set.inter_subset_inter_left E (ray_sub_subset_ray hxH))

/-- Characterization of open weakly $1$-convex sets ($\mathbf{WC}^n_1$): an open set $E$ is
weakly $1$-convex iff through every $x \in \partial E$ there passes a straight line
$\gamma_\alpha(x)$ ($\alpha \in S^{n-1}$) disjoint from $E$. -/
theorem isWeaklyMConvexOpen_one_iff {n : ℕ} {E : Set (Euc n)} :
    IsWeaklyMConvexOpen 1 E ↔
      IsOpen E ∧ ∀ x ∈ frontier E, ∃ α ∈ unitSphere n, Disjoint (line x α) E := by
  simp only [IsWeaklyMConvexOpen]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨L, hL, hxL, hdisj⟩
    obtain ⟨α, hα, hL_eq⟩ := exists_line_of_isPlane_one hL hxL
    exact ⟨α, hα, by rwa [← hL_eq]⟩
  · rintro ⟨α, hα, hdisj⟩
    obtain ⟨L, hL, hxL, hL_eq⟩ := isPlane_one_line x hα
    exact ⟨L, hL, hxL, by rwa [hL_eq]⟩

/-- Characterization of open weakly $1$-semiconvex sets ($\mathbf{WS}^n_1$): an open set $E$ is
weakly $1$-semiconvex iff from every $x \in \partial E$ there emanates a closed ray
$\eta_\alpha(x)$ ($\alpha \in S^{n-1}$) disjoint from $E$. -/
theorem isWeaklyMSemiconvexOpen_one_iff {n : ℕ} {E : Set (Euc n)} :
    IsWeaklyMSemiconvexOpen 1 E ↔
      IsOpen E ∧ ∀ x ∈ frontier E, ∃ α ∈ unitSphere n, Disjoint (ray x α) E := by
  simp only [IsWeaklyMSemiconvexOpen]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hH, hxH, hdisj⟩
    obtain ⟨p, α, hα, rfl⟩ := exists_ray_of_isHalfPlane_one hH
    exact ⟨α, hα, hdisj.mono_left (ray_sub_subset_ray hxH)⟩
  · rintro ⟨α, hα, hdisj⟩
    exact ⟨ray x α, isHalfPlane_one_ray x hα, self_mem_ray x α, hdisj⟩

/-- Every $1$-nonsemiconvexity point is a $1$-nonconvexity point:
$E^\diamondsuit \subseteq E^\triangle$. -/
theorem nonsemiconvexityPoints_subset_nonconvexityPoints {n : ℕ} (E : Set (Euc n)) :
    nonsemiconvexityPoints E ⊆ nonconvexityPoints E := by
  intro x hx
  rw [mem_nonsemiconvexityPoints_iff] at hx
  rw [mem_nonconvexityPoints_iff]
  exact ⟨hx.1, fun α hα ↦ (hx.2 α hα).mono (Set.inter_subset_inter_left E (ray_subset_line x α))⟩

/-- Every open weakly $1$-convex set is weakly $1$-semiconvex
($\mathbf{WC}^n_1 \subseteq \mathbf{WS}^n_1$). -/
theorem isWeaklyMConvexOpen_one_imp_semiconvex {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMConvexOpen 1 E) : IsWeaklyMSemiconvexOpen 1 E := by
  rw [isWeaklyMConvexOpen_one_iff] at hE
  rw [isWeaklyMSemiconvexOpen_one_iff]
  exact ⟨hE.1, fun x hx ↦ let ⟨α, hα, hdisj⟩ := hE.2 x hx
    ⟨α, hα, hdisj.mono_left (ray_subset_line x α)⟩⟩

/-- Every closed weakly $1$-convex set is weakly $1$-semiconvex. -/
theorem isWeaklyMConvexClosed_one_imp_semiconvex {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMConvexClosed 1 E) : IsWeaklyMSemiconvexClosed 1 E := by
  rcases hE with ⟨hclosed, G, happrox, hG⟩
  exact ⟨hclosed, G, happrox, fun k ↦ isWeaklyMConvexOpen_one_imp_semiconvex (hG k)⟩

/-- Unfolding characterization of outside approximation. -/
theorem isApproximatedFromOutside_iff {n : ℕ} {A : Set (Euc n)} {G : ℕ → Set (Euc n)} :
    IsApproximatedFromOutside A G ↔
      (∀ k : ℕ, IsOpen (G k)) ∧ (∀ k : ℕ, closure (G (k + 1)) ⊆ G k) ∧ A = ⋂ k : ℕ, G k := by
  rfl

/-- Unfolding characterization of closed weakly $m$-convex sets. -/
theorem isWeaklyMConvexClosed_iff {n : ℕ} {m : ℕ} {E : Set (Euc n)} :
    IsWeaklyMConvexClosed m E ↔
      IsClosed E ∧ ∃ G : ℕ → Set (Euc n),
        IsApproximatedFromOutside E G ∧ ∀ k : ℕ, IsWeaklyMConvexOpen m (G k) := by
  rfl

/-- Unfolding characterization of closed weakly $m$-semiconvex sets. -/
theorem isWeaklyMSemiconvexClosed_iff {n : ℕ} {m : ℕ} {E : Set (Euc n)} :
    IsWeaklyMSemiconvexClosed m E ↔
      IsClosed E ∧ ∃ G : ℕ → Set (Euc n),
        IsApproximatedFromOutside E G ∧ ∀ k : ℕ, IsWeaklyMSemiconvexOpen m (G k) := by
  rfl

end Papers.arxiv_2412_01022
