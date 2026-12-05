module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.StrictConvexity

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Orthonormal Frames, $\varrho$-Bows, and the Bow-Inclusion Property

Orthonormal coordinate frames and rigid affine homeomorphisms on `Plane`, closed circular arcs on
$\partial B$, planar $\varrho$-bows with diameter $\|x - y\|$, their standard coordinate-frame
graph model, and the bow-inclusion lemma for $\varrho$-convex sub-bodies inside a compact convex
body $T \in \mathcal{T}$ with $d(T) \le 1$ and $\varrho \ge 1$, formalized under standard Lean
axioms.

## Main declarations

* `orthoLIE`, `affHomeo`: linear isometries attached to orthonormal frames in `Plane` and rigid
  affine motions $p \mapsto m + e(p)$, together with invariance of $\mathcal{B}_\varrho$,
  $\mathcal{T}$, and $\mathcal{F}_\varrho$.
* `IsCircularArc`, `IsBow`, `bowArc`: closed circular arcs on $\partial B$, $\varrho$-bows with
  diameter $\|x - y\|$, and their standard coordinate-frame graph model.
* `isBow_iff_exists_linearIsometryEquiv_bowArc`, `isBow_of_minor_arc`: isometric coordinate-frame
  equivalence and minor-arc criterion for $\varrho$-bows.
* `bow_subset_of_mem_rhoConvexFamily`: every $\varrho$-bow inside $T$ whose endpoints lie in
  $t \in \mathcal{F}_\varrho$ with one endpoint in $\mathrm{int}(T)$ is contained in $t$.

## Source correspondence

* `IsCircularArc`, `IsBow`, `bowArc`, `isBow_iff_exists_linearIsometryEquiv_bowArc`:
  `main.tex` lines 2019–2032 (`arXiv:2407.03016v1`).
* `bow_subset_of_mem_rhoConvexFamily`:  in
  `main.tex` lines 2021–2052 (`arXiv:2407.03016v1`).

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2407_03016

/-! ### 1. Orthonormal frames and affine isometries on `Plane` -/

/-- Linear isometric equivalence on `Plane` mapping $(p_0, p_1) \mapsto p_0 u + p_1 v$ for an
orthonormal basis $(u, v)$ of $\mathbb{R}^2$. -/
noncomputable def orthoLIE (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := p 0 • u + p 1 • v
  map_add' p q := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' r p := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
  invFun q := pt ⟪q, u⟫ ⟪q, v⟫
  left_inv p := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, pt_zero]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, real_inner_comm, huv]; ring
    · simp only [Fin.mk_one, pt_one]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, huv]; ring
  right_inv q := by
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    have huv_c : u 0 * v 0 + u 1 * v 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at huv; simpa [mul_comm] using huv
    have hdet_sq : (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by
      have hid : (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) - (u 0 * v 0 + u 1 * v 1) ^ 2 =
          (u 0 * v 1 - u 1 * v 0) ^ 2 := by ring
      rw [hu_sq, hv_sq, huv_c] at hid; linarith
    have h_cols : u 0 ^ 2 + v 0 ^ 2 = 1 ∧ u 1 ^ 2 + v 1 ^ 2 = 1 ∧
        u 0 * u 1 + v 0 * v 1 = 0 := by
      rcases sq_eq_one_iff.mp hdet_sq with hd | hd
      · have hv0 : v 0 = -u 1 := by linear_combination -v 0 * hu_sq + u 0 * huv_c - u 1 * hd
        have hv1 : v 1 = u 0 := by linear_combination -v 1 * hu_sq + u 1 * huv_c + u 0 * hd
        rw [hv0, hv1]; exact ⟨by linarith, by linarith, by ring⟩
      · have hv0 : v 0 = u 1 := by linear_combination -v 0 * hu_sq + u 0 * huv_c - u 1 * hd
        have hv1 : v 1 = -u 0 := by linear_combination -v 1 * hu_sq + u 1 * huv_c + u 0 * hd
        rw [hv0, hv1]; exact ⟨by linarith, by linarith, by ring⟩
    rcases h_cols with ⟨h_col0, h_col1, h_col01⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      linear_combination q 0 * h_col0 + q 1 * h_col01
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      linear_combination q 0 * h_col01 + q 1 * h_col1
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖p 0 • u + p 1 • v‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv,
      mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, huv, sq_abs, sq_abs,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring

/-- Evaluation of `orthoLIE` on a coordinate pair $p \in \mathbb{R}^2$. -/
@[simp] theorem orthoLIE_apply (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (p : Plane) : orthoLIE u v hu hv huv p = p 0 • u + p 1 • v := by rfl

/-- Evaluation of `(orthoLIE u v hu hv huv).symm` via inner products with $u$ and $v$. -/
@[simp] theorem orthoLIE_symm_apply (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (q : Plane) :
    (orthoLIE u v hu hv huv).symm q = pt ⟪q, u⟫ ⟪q, v⟫ := by rfl

/-- Orthonormal expansion $q = \langle q, u \rangle u + \langle q, v \rangle v$ in `Plane`. -/
theorem orthoLIE_decomp (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (q : Plane) : q = ⟪q, u⟫ • u + ⟪q, v⟫ • v := by
  have hr := (orthoLIE u v hu hv huv).right_inv q
  dsimp only [orthoLIE, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_mk] at hr
  simp only [pt_zero, pt_one] at hr; exact hr.symm

/-- Rigid affine motion $p \mapsto m + e(p)$ on `Plane` induced by a linear isometry $e$. -/
noncomputable def affHomeo (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) : Plane ≃ₜ Plane :=
  e.toHomeomorph.trans (Homeomorph.addLeft m)

theorem affHomeo_def (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    affHomeo m e = e.toHomeomorph.trans (Homeomorph.addLeft m) := by rfl

@[simp] theorem affHomeo_apply (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (p : Plane) :
    affHomeo m e p = m + e p := by rfl

@[simp] theorem affHomeo_symm_apply (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (q : Plane) :
    (affHomeo m e).symm q = e.symm (q - m) := by
  change e.symm (-m + q) = e.symm (q - m); congr 1; abel

/-- The inverse of `affHomeo m e` is `affHomeo (-e.symm m) e.symm`. -/
theorem affHomeo_symm_eq (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    (affHomeo m e).symm = affHomeo (-e.symm m) e.symm :=
  Homeomorph.ext fun q ↦ by rw [affHomeo_symm_apply, affHomeo_apply, map_sub, sub_eq_neg_add]

/-- Every rigid affine motion `affHomeo m e` is an isometry of `Plane`. -/
theorem isometry_affHomeo (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    Isometry (affHomeo m e) := (isometry_add_left m).comp e.isometry

/-- Image of a closed ball under a rigid affine motion `affHomeo m e`. -/
theorem affHomeo_image_closedBall (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (c : Plane)
    (r : ℝ) : affHomeo m e '' Metric.closedBall c r = Metric.closedBall (affHomeo m e c) r := by
  ext q; simp only [Set.mem_image, Metric.mem_closedBall]
  refine ⟨fun ⟨p, hp, hpe⟩ ↦ hpe ▸ ((isometry_affHomeo m e).dist_eq p c).trans_le hp,
    fun hq ↦ ⟨(affHomeo m e).symm q, ?_, (affHomeo m e).apply_symm_apply q⟩⟩
  rw [← (isometry_affHomeo m e).dist_eq, (affHomeo m e).apply_symm_apply]; exact hq

private theorem affHomeo_iff_of_imp {P : Set Plane → Prop}
    (h_imp : ∀ m e {s}, P s → P (affHomeo m e '' s)) (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane)
    {s : Set Plane} : P (affHomeo m e '' s) ↔ P s :=
  ⟨fun h ↦ by
      have h' := h_imp (-e.symm m) e.symm h
      rw [← affHomeo_symm_eq] at h'; simpa [Set.image_image] using h',
    h_imp m e⟩

/-- Invariance of `discsOfRadius` under rigid affine motions. -/
theorem affHomeo_mem_discsOfRadius_iff (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) {ρ : ℝ}
    {B : Set Plane} : affHomeo m e '' B ∈ discsOfRadius ρ ↔ B ∈ discsOfRadius ρ :=
  affHomeo_iff_of_imp (fun m' e' _ hB ↦ by
    rcases mem_discsOfRadius_iff.mp hB with ⟨c, rfl⟩
    exact mem_discsOfRadius_iff.mpr ⟨affHomeo m' e' c, affHomeo_image_closedBall m' e' c ρ⟩) m e

/-- Invariance of `compactConvexBodies` under rigid affine motions. -/
theorem affHomeo_mem_compactConvexBodies_iff (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane)
    {t : Set Plane} : affHomeo m e '' t ∈ compactConvexBodies ↔ t ∈ compactConvexBodies :=
  affHomeo_iff_of_imp (fun m' e' s hs ↦ by
    rw [mem_compactConvexBodies_iff] at hs ⊢
    refine ⟨hs.1.image (affHomeo m' e').continuous, ?_,
      (affHomeo m' e').image_interior s ▸ hs.2.2.image _⟩
    have heq : affHomeo m' e' '' s = m' +ᵥ (e'.toLinearMap '' s) := by
      ext q; simp [vadd_eq_add, Set.mem_vadd_set]
    exact heq ▸ (hs.2.1.linear_image e'.toLinearMap).vadd m') m e

/-- Invariance of `IsRhoConvexAt` under rigid affine motions. -/
theorem affHomeo_isRhoConvexAt_iff (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) {ρ : ℝ}
    {t : Set Plane} {x : Plane} :
    IsRhoConvexAt ρ (affHomeo m e '' t) (affHomeo m e x) ↔ IsRhoConvexAt ρ t x := by
  have h_imp : ∀ m' e' {s : Set Plane} {z : Plane},
      IsRhoConvexAt ρ s z → IsRhoConvexAt ρ (affHomeo m' e' '' s) (affHomeo m' e' z) := by
    intro m' e' s z hz
    rcases isRhoConvexAt_iff.mp hz with ⟨hz_fr, B, hB_mem, ε, hε, hz_frB, hsub⟩
    refine isRhoConvexAt_iff.mpr ⟨(affHomeo m' e').image_frontier s ▸ ⟨z, hz_fr, rfl⟩,
      affHomeo m' e' '' B, (affHomeo_mem_discsOfRadius_iff m' e').mpr hB_mem, ε, hε,
      (affHomeo m' e').image_frontier B ▸ ⟨z, hz_frB, rfl⟩, ?_⟩
    rintro _ ⟨hy_cb, w, hws, rfl⟩
    rw [Metric.mem_closedBall, (isometry_affHomeo m' e').dist_eq] at hy_cb
    exact ⟨w, hsub ⟨Metric.mem_closedBall.mpr hy_cb, hws⟩, rfl⟩
  refine ⟨fun h ↦ ?_, h_imp m e⟩
  have h' := h_imp (-e.symm m) e.symm h
  rw [← affHomeo_symm_eq] at h'; simpa [Set.image_image] using h'

/-- Invariance of `rhoConvexFamily` under rigid affine motions. -/
theorem affHomeo_mem_rhoConvexFamily_iff (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane)
    {T t : Set Plane} {ρ : ℝ} :
    affHomeo m e '' t ∈ rhoConvexFamily (affHomeo m e '' T) ρ ↔ t ∈ rhoConvexFamily T ρ := by
  have h_imp : ∀ m' e' {S s : Set Plane}, s ∈ rhoConvexFamily S ρ →
      affHomeo m' e' '' s ∈ rhoConvexFamily (affHomeo m' e' '' S) ρ := by
    intro m' e' S s hs
    rcases mem_rhoConvexFamily_iff.mp hs with ⟨hs_body, hs_sub, hs_rho⟩
    refine mem_rhoConvexFamily_iff.mpr ⟨(affHomeo_mem_compactConvexBodies_iff m' e').mpr hs_body,
      Set.image_mono hs_sub, ?_⟩
    rintro y ⟨hy_fr, hy_int⟩
    rw [← (affHomeo m' e').image_frontier] at hy_fr
    rw [← (affHomeo m' e').image_interior] at hy_int
    obtain ⟨x, hx_fr, rfl⟩ := hy_fr; obtain ⟨x', hx_int, hx_eq⟩ := hy_int
    exact (affHomeo_isRhoConvexAt_iff m' e').mpr
      (hs_rho x ⟨hx_fr, (affHomeo m' e').injective hx_eq ▸ hx_int⟩)
  refine ⟨fun h ↦ ?_, h_imp m e⟩
  have h' := h_imp (-e.symm m) e.symm h
  rw [← affHomeo_symm_eq] at h'; simpa [Set.image_image] using h'

/-! ### 2. Circular arcs, $\varrho$-bows, and coordinate-frame characterization -/

/-- A closed circular arc $l \subseteq \partial B$ with distinct endpoints $x, y \in \partial B$,
cut out by a closed half-plane bounded by the line through $x$ and $y$. -/
def IsCircularArc (B : Set Plane) (x y : Plane) (l : Set Plane) : Prop :=
  x ≠ y ∧ x ∈ frontier B ∧ y ∈ frontier B ∧
    ∃ n : Plane, n ≠ 0 ∧ ⟪y - x, n⟫ = 0 ∧ l = { p ∈ frontier B | 0 ≤ ⟪p - x, n⟫ }

theorem isCircularArc_def (B : Set Plane) (x y : Plane) (l : Set Plane) :
    IsCircularArc B x y l = (x ≠ y ∧ x ∈ frontier B ∧ y ∈ frontier B ∧
      ∃ n : Plane, n ≠ 0 ∧ ⟪y - x, n⟫ = 0 ∧ l = { p ∈ frontier B | 0 ≤ ⟪p - x, n⟫ }) := by rfl

@[simp, grind =] theorem isCircularArc_iff {B : Set Plane} {x y : Plane} {l : Set Plane} :
    IsCircularArc B x y l ↔ x ≠ y ∧ x ∈ frontier B ∧ y ∈ frontier B ∧
      ∃ n : Plane, n ≠ 0 ∧ ⟪y - x, n⟫ = 0 ∧ l = { p ∈ frontier B | 0 ≤ ⟪p - x, n⟫ } := by rfl

theorem IsCircularArc.ne {B : Set Plane} {x y : Plane} {l : Set Plane}
    (h : IsCircularArc B x y l) : x ≠ y := h.1

theorem IsCircularArc.left_mem_frontier {B : Set Plane} {x y : Plane} {l : Set Plane}
    (h : IsCircularArc B x y l) : x ∈ frontier B := h.2.1

theorem IsCircularArc.right_mem_frontier {B : Set Plane} {x y : Plane} {l : Set Plane}
    (h : IsCircularArc B x y l) : y ∈ frontier B := h.2.2.1

theorem IsCircularArc.subset_frontier {B : Set Plane} {x y : Plane} {l : Set Plane}
    (h : IsCircularArc B x y l) : l ⊆ frontier B := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩; exact fun _ hp ↦ hp.1

theorem IsCircularArc.left_mem {B : Set Plane} {x y : Plane} {l : Set Plane}
    (h : IsCircularArc B x y l) : x ∈ l := by
  rcases h with ⟨_, hx, _, _, _, _, rfl⟩; exact ⟨hx, by simp⟩

theorem IsCircularArc.right_mem {B : Set Plane} {x y : Plane} {l : Set Plane}
    (h : IsCircularArc B x y l) : y ∈ l := by
  rcases h with ⟨_, _, hy, _, _, hyn, rfl⟩; exact ⟨hy, by simp [hyn]⟩

theorem IsCircularArc.symm {B : Set Plane} {x y : Plane} {l : Set Plane}
    (h : IsCircularArc B x y l) : IsCircularArc B y x l := by
  rcases h with ⟨hxy, hx, hy, n, hn, hyn, rfl⟩
  refine ⟨hxy.symm, hy, hx, n, hn, by rw [show x - y = -(y - x) by abel, inner_neg_left, hyn,
    neg_zero], ?_⟩
  ext p
  have hin : ⟪p - y, n⟫ = ⟪p - x, n⟫ := by
    rw [show p - y = (p - x) - (y - x) by abel, inner_sub_left, hyn, sub_zero]
  simp only [Set.mem_ofPred_eq, hin]

/-- A $\varrho$-bow $l$ with endpoints $x, y$: an arc of some circle $\partial B$ with
$B \in \mathcal{B}_\varrho$ and $d(l) = \|x - y\|$. -/
def IsBow (ρ : ℝ) (x y : Plane) (l : Set Plane) : Prop :=
  x ≠ y ∧ ∃ B ∈ discsOfRadius ρ, IsCircularArc B x y l ∧ Metric.diam l = ‖x - y‖

theorem isBow_def (ρ : ℝ) (x y : Plane) (l : Set Plane) :
    IsBow ρ x y l = (x ≠ y ∧ ∃ B ∈ discsOfRadius ρ,
      IsCircularArc B x y l ∧ Metric.diam l = ‖x - y‖) := by rfl

@[simp, grind =] theorem isBow_iff {ρ : ℝ} {x y : Plane} {l : Set Plane} :
    IsBow ρ x y l ↔ x ≠ y ∧ ∃ B ∈ discsOfRadius ρ,
      IsCircularArc B x y l ∧ Metric.diam l = ‖x - y‖ := by rfl

theorem IsBow.ne {ρ : ℝ} {x y : Plane} {l : Set Plane} (h : IsBow ρ x y l) : x ≠ y := h.1

theorem IsBow.symm {ρ : ℝ} {x y : Plane} {l : Set Plane} (h : IsBow ρ x y l) :
    IsBow ρ y x l := by
  rcases h with ⟨hxy, B, hB, harc, hdiam⟩
  exact ⟨hxy.symm, B, hB, harc.symm, by rwa [norm_sub_rev]⟩

theorem IsBow.left_mem {ρ : ℝ} {x y : Plane} {l : Set Plane} (h : IsBow ρ x y l) : x ∈ l := by
  rcases h with ⟨_, _, _, harc, _⟩; exact harc.left_mem

theorem IsBow.right_mem {ρ : ℝ} {x y : Plane} {l : Set Plane} (h : IsBow ρ x y l) : y ∈ l := by
  rcases h with ⟨_, _, _, harc, _⟩; exact harc.right_mem

theorem IsBow.diam_eq {ρ : ℝ} {x y : Plane} {l : Set Plane} (h : IsBow ρ x y l) :
    Metric.diam l = ‖x - y‖ := by rcases h with ⟨_, _, _, _, hdiam⟩; exact hdiam

theorem IsBow.norm_le_two_mul {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane} {l : Set Plane}
    (h : IsBow ρ x y l) : ‖x - y‖ ≤ 2 * ρ := by
  rcases h with ⟨_, B, hB, harc, _⟩
  rcases mem_discsOfRadius_iff.mp hB with ⟨c, rfl⟩
  have hx := harc.left_mem_frontier; have hy := harc.right_mem_frontier
  rw [frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere] at hx hy
  rw [← dist_eq_norm]
  calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = dist x c + dist y c := by rw [dist_comm c y]
    _ = 2 * ρ := by linarith

private theorem affHomeo_isCircularArc_iff (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane)
    {B : Set Plane} {x y : Plane} {l : Set Plane} :
    IsCircularArc (affHomeo m e '' B) (affHomeo m e x) (affHomeo m e y) (affHomeo m e '' l) ↔
      IsCircularArc B x y l := by
  have h_imp : ∀ m' e' {B' x' y' l'},
      IsCircularArc B' x' y' l' →
        IsCircularArc (affHomeo m' e' '' B') (affHomeo m' e' x') (affHomeo m' e' y')
          (affHomeo m' e' '' l') := by
    intro m' e' B' x' y' l' h
    rcases isCircularArc_iff.mp h with ⟨hxy, hx, hy, n, hn, hyn, rfl⟩
    have hdiff : ∀ p q : Plane, affHomeo m' e' q - affHomeo m' e' p = e' (q - p) := fun p q ↦ by
      simp only [affHomeo_apply, map_sub]; abel
    refine isCircularArc_iff.mpr ⟨fun heq ↦ hxy ((affHomeo m' e').injective heq),
      (affHomeo m' e').image_frontier B' ▸ ⟨x', hx, rfl⟩,
      (affHomeo m' e').image_frontier B' ▸ ⟨y', hy, rfl⟩,
      e' n, fun hfn ↦ hn (e'.map_eq_zero_iff.mp hfn), by rw [hdiff, e'.inner_map_map]; exact hyn,
      ?_⟩
    ext q; simp only [Set.mem_image, Set.mem_ofPred_eq, ← (affHomeo m' e').image_frontier]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨hpB, hpn⟩, rfl⟩
      exact ⟨⟨p, hpB, rfl⟩, by rwa [hdiff, e'.inner_map_map]⟩
    · rintro ⟨⟨p, hpB, rfl⟩, hpn⟩
      exact ⟨p, ⟨hpB, by rwa [hdiff, e'.inner_map_map] at hpn⟩, rfl⟩
  refine ⟨fun h ↦ ?_, h_imp m e⟩
  have h' := h_imp (-e.symm m) e.symm h
  rw [← affHomeo_symm_eq] at h'; simpa [Set.image_image] using h'

/-- Invariance of `IsBow` under rigid affine motions. -/
theorem affHomeo_isBow_iff (m : Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) {ρ : ℝ}
    {x y : Plane} {l : Set Plane} :
    IsBow ρ (affHomeo m e x) (affHomeo m e y) (affHomeo m e '' l) ↔ IsBow ρ x y l := by
  have h_imp : ∀ m' e' {x' y' l'},
      IsBow ρ x' y' l' →
        IsBow ρ (affHomeo m' e' x') (affHomeo m' e' y') (affHomeo m' e' '' l') := by
    intro m' e' x' y' l' h
    rcases isBow_iff.mp h with ⟨hxy, B, hB, harc, hdiam⟩
    refine isBow_iff.mpr ⟨fun heq ↦ hxy ((affHomeo m' e').injective heq), affHomeo m' e' '' B,
      (affHomeo_mem_discsOfRadius_iff m' e').mpr hB,
      (affHomeo_isCircularArc_iff m' e').mpr harc, ?_⟩
    rw [(isometry_affHomeo m' e').diam_image, ← dist_eq_norm, (isometry_affHomeo m' e').dist_eq,
      dist_eq_norm]; exact hdiam
  refine ⟨fun h ↦ ?_, h_imp m e⟩
  have h' := h_imp (-e.symm m) e.symm h
  rw [← affHomeo_symm_eq] at h'; simpa [Set.image_image] using h'

/-- Standard coordinate-frame graph of a $\varrho$-bow with half-chord $\alpha \in (0, \varrho]$:
$\{ (s, \sqrt{\varrho^2 - s^2} - \sqrt{\varrho^2 - \alpha^2}) : |s| \le \alpha \}$. -/
noncomputable def bowArc (ρ α : ℝ) : Set Plane :=
  { p : Plane | |p 0| ≤ α ∧ p 1 = Real.sqrt (ρ ^ 2 - p 0 ^ 2) - Real.sqrt (ρ ^ 2 - α ^ 2) }

theorem bowArc_def (ρ α : ℝ) : bowArc ρ α =
    { p : Plane | |p 0| ≤ α ∧ p 1 = Real.sqrt (ρ ^ 2 - p 0 ^ 2) - Real.sqrt (ρ ^ 2 - α ^ 2) } :=
  by rfl

@[simp, grind =] theorem mem_bowArc_iff {ρ α : ℝ} {p : Plane} :
    p ∈ bowArc ρ α ↔
      |p 0| ≤ α ∧ p 1 = Real.sqrt (ρ ^ 2 - p 0 ^ 2) - Real.sqrt (ρ ^ 2 - α ^ 2) := by rfl

/-- Coordinate $\ell^1$ upper bound $\|p\| \le |p_0| + |p_1|$ on `Plane`. -/
theorem norm_le_abs_coord_add (p : Plane) : ‖p‖ ≤ |p 0| + |p 1| := by
  refine (sq_le_sq₀ (norm_nonneg p) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]

private theorem bowArc_sq_ineq {ρ α s₁ s₂ : ℝ} (hα : 0 < α) (hαρ : α ≤ ρ)
    (hs₁ : |s₁| ≤ α) (hs₂ : |s₂| ≤ α) :
    ρ ^ 2 - 2 * α ^ 2 ≤ s₁ * s₂ + Real.sqrt (ρ ^ 2 - s₁ ^ 2) * Real.sqrt (ρ ^ 2 - s₂ ^ 2) := by
  have hs₁_sq : s₁ ^ 2 ≤ α ^ 2 := sq_abs s₁ ▸ (sq_le_sq₀ (abs_nonneg _) hα.le).mpr hs₁
  have hs₂_sq : s₂ ^ 2 ≤ α ^ 2 := sq_abs s₂ ▸ (sq_le_sq₀ (abs_nonneg _) hα.le).mpr hs₂
  have hαρ_sq : α ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ hα.le (hα.le.trans hαρ)).mpr hαρ
  have hs₁s₂_abs : |s₁ * s₂| ≤ α ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg s₁, abs_nonneg s₂]
  have hs₁s₂_lo : -α ^ 2 ≤ s₁ * s₂ := (abs_le.mp hs₁s₂_abs).1
  have hs₁s₂_hi : s₁ * s₂ ≤ α ^ 2 := (abs_le.mp hs₁s₂_abs).2
  set rhs : ℝ := Real.sqrt (ρ ^ 2 - s₁ ^ 2) * Real.sqrt (ρ ^ 2 - s₂ ^ 2)
  by_cases hneg : ρ ^ 2 - 2 * α ^ 2 - s₁ * s₂ ≤ 0
  · linarith [mul_nonneg (Real.sqrt_nonneg (ρ ^ 2 - s₁ ^ 2)) (Real.sqrt_nonneg (ρ ^ 2 - s₂ ^ 2))]
  · push Not at hneg
    suffices hsq : (ρ ^ 2 - 2 * α ^ 2 - s₁ * s₂) ^ 2 ≤ rhs ^ 2 by
      linarith [(sq_le_sq₀ hneg.le (by positivity)).mp hsq]
    have hrhs_sq : rhs ^ 2 = (ρ ^ 2 - s₁ ^ 2) * (ρ ^ 2 - s₂ ^ 2) := by
      dsimp only [rhs]; rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    rw [hrhs_sq, ← sub_nonneg]
    have hid1 : (ρ ^ 2 - s₁ ^ 2) * (ρ ^ 2 - s₂ ^ 2) - (ρ ^ 2 - 2 * α ^ 2 - s₁ * s₂) ^ 2 =
        (ρ ^ 2 - 2 * α ^ 2 - s₁ * s₂) * (4 * α ^ 2 - (s₁ - s₂) ^ 2) +
          (4 * α ^ 4 - (2 * α ^ 2 + s₁ * s₂) * (s₁ - s₂) ^ 2) := by ring
    have hid2 : α ^ 2 * (4 * α ^ 4 - (2 * α ^ 2 + s₁ * s₂) * (s₁ - s₂) ^ 2) =
        (2 * α ^ 2 + s₁ * s₂) * (α ^ 2 - s₁ ^ 2) * (α ^ 2 - s₂ ^ 2) +
          (α ^ 2 + s₁ * s₂) ^ 2 * (2 * α ^ 2 - s₁ * s₂) := by ring
    have hsq_sub : (s₁ - s₂) ^ 2 ≤ 4 * α ^ 2 := by
      have h1 : (s₁ - s₂) ^ 2 ≤ (2 * α) ^ 2 := sq_abs (s₁ - s₂) ▸
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ((abs_sub s₁ s₂).trans (by linarith))
      linarith
    have hta : 0 ≤ (2 * α ^ 2 + s₁ * s₂) * (α ^ 2 - s₁ ^ 2) * (α ^ 2 - s₂ ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have htb : 0 ≤ (α ^ 2 + s₁ * s₂) ^ 2 * (2 * α ^ 2 - s₁ * s₂) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have ht2 : 0 ≤ 4 * α ^ 4 - (2 * α ^ 2 + s₁ * s₂) * (s₁ - s₂) ^ 2 :=
      nonneg_of_mul_nonneg_right (by rw [hid2]; linarith) (sq_pos_of_pos hα)
    rw [hid1]; nlinarith

/-- For $0 < \alpha \le \varrho$, the canonical graph `bowArc ρ α` is a $\varrho$-bow with
endpoints $(-\alpha, 0)$ and $(\alpha, 0)$. -/
theorem isBow_bowArc {ρ α : ℝ} (hα : 0 < α) (hαρ : α ≤ ρ) :
    IsBow ρ (pt (-α) 0) (pt α 0) (bowArc ρ α) := by
  have hρ : 0 < ρ := hα.trans_le hαρ
  have hαρ_sq : α ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ hα.le hρ.le).mpr hαρ
  have hne : pt (-α) 0 ≠ pt α 0 := fun h ↦ by
    have h0 := congrArg (· 0) h; simp only [pt_zero] at h0; linarith
  have hnorm_xy : ‖pt (-α) 0 - pt α 0‖ = 2 * α := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <|
    by rw [← dist_eq_norm, dist_sq_pt]; ring
  obtain ⟨h, hh_def⟩ : ∃ h, h = Real.sqrt (ρ ^ 2 - α ^ 2) := ⟨_, rfl⟩
  have hh_nn : 0 ≤ h := hh_def ▸ Real.sqrt_nonneg _
  have hh_sq : h ^ 2 = ρ ^ 2 - α ^ 2 := hh_def ▸ Real.sq_sqrt (by linarith)
  obtain ⟨c, hc_def⟩ : ∃ c, c = pt 0 (-h) := ⟨_, rfl⟩
  refine isBow_iff.mpr ⟨hne, Metric.closedBall c ρ, mem_discsOfRadius_iff.mpr ⟨c, rfl⟩,
    isCircularArc_iff.mpr ⟨hne, ?_, ?_, pt 0 1, ?_, ?_, ?_⟩, ?_⟩
  · rw [frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere]
    exact (sq_eq_sq₀ dist_nonneg hρ.le).mp (by rw [hc_def, dist_sq_pt]; linear_combination hh_sq)
  · rw [frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere]
    exact (sq_eq_sq₀ dist_nonneg hρ.le).mp (by rw [hc_def, dist_sq_pt]; linear_combination hh_sq)
  · intro h0; have h1 := congrArg (· 1) h0; simp [pt_one] at h1
  · rw [show pt α 0 - pt (-α) 0 = pt (2 * α) 0 by ext i; fin_cases i <;> simp; ring, inner_pt]; ring
  · ext p
    simp only [mem_bowArc_iff, Set.mem_ofPred_eq, frontier_closedBall_eq_sphere c hρ,
      Metric.mem_sphere]
    rw [show p - pt (-α) 0 = pt (p 0 + α) (p 1) by ext i; fin_cases i <;> simp, inner_pt]
    simp only [mul_zero, zero_add, mul_one]
    have hdist_sq : dist p c ^ 2 = p 0 ^ 2 + (p 1 + h) ^ 2 := by
      rw [hc_def, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, pt_zero, pt_one, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs]; ring
    refine ⟨?_, ?_⟩
    · rintro ⟨hp0, hp1⟩
      have hsq : p 0 ^ 2 ≤ α ^ 2 := sq_abs (p 0) ▸ (sq_le_sq₀ (abs_nonneg _) hα.le).mpr hp0
      have hsqrt_sq : Real.sqrt (ρ ^ 2 - p 0 ^ 2) ^ 2 = ρ ^ 2 - p 0 ^ 2 :=
        Real.sq_sqrt (by linarith)
      have hle_sqrt : h ≤ Real.sqrt (ρ ^ 2 - p 0 ^ 2) := hh_def ▸ Real.sqrt_le_sqrt (by linarith)
      rw [← hh_def] at hp1
      exact ⟨(sq_eq_sq₀ dist_nonneg hρ.le).mp (by rw [hdist_sq, hp1]; linear_combination hsqrt_sq),
        by linarith⟩
    · rintro ⟨hdist, hy_nn⟩
      have hsq : p 0 ^ 2 + (p 1 + h) ^ 2 = ρ ^ 2 := by rw [← hdist_sq, hdist]
      have hp0_sq : p 0 ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg (p 1 + h)]
      have hp0 : |p 0| ≤ α := (sq_le_sq₀ (abs_nonneg _) hα.le).mp (by rw [sq_abs]; exact hp0_sq)
      have hph_eq : p 1 + h = Real.sqrt (ρ ^ 2 - p 0 ^ 2) :=
        (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp
          (by rw [Real.sq_sqrt (by linarith)]; linarith)
      exact ⟨hp0, by rw [← hh_def]; linarith⟩
  · rw [hnorm_xy]
    have hx_mem : pt (-α) 0 ∈ bowArc ρ α := by
      rw [mem_bowArc_iff, pt_zero, pt_one, abs_neg, abs_of_pos hα, neg_sq]; exact ⟨le_rfl, by ring⟩
    have hy_mem : pt α 0 ∈ bowArc ρ α := by
      rw [mem_bowArc_iff, pt_zero, pt_one, abs_of_pos hα]; exact ⟨le_rfl, by ring⟩
    have h_bdd : Bornology.IsBounded (bowArc ρ α) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨α + 2 * ρ, fun p hp ↦ ?_⟩
      rcases mem_bowArc_iff.mp hp with ⟨hp0, hp1⟩
      have hsq : p 0 ^ 2 ≤ α ^ 2 := sq_abs (p 0) ▸ (sq_le_sq₀ (abs_nonneg _) hα.le).mpr hp0
      have hs1 : Real.sqrt (ρ ^ 2 - p 0 ^ 2) ≤ ρ := (sq_le_sq₀ (Real.sqrt_nonneg _) hρ.le).mp
        (by rw [Real.sq_sqrt (by linarith)]; linarith [sq_nonneg (p 0)])
      have hs2 : Real.sqrt (ρ ^ 2 - α ^ 2) ≤ ρ := (sq_le_sq₀ (Real.sqrt_nonneg _) hρ.le).mp
        (by rw [Real.sq_sqrt (by linarith)]; linarith [sq_nonneg α])
      have hp1_abs : |p 1| ≤ 2 * ρ := by
        rw [hp1, abs_le]; constructor <;> linarith [Real.sqrt_nonneg (ρ ^ 2 - p 0 ^ 2),
          Real.sqrt_nonneg (ρ ^ 2 - α ^ 2)]
      exact (norm_le_abs_coord_add p).trans (add_le_add hp0 hp1_abs)
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_) ?_
    · rcases mem_bowArc_iff.mp hp with ⟨hp0, hp1⟩; rcases mem_bowArc_iff.mp hq with ⟨hq0, hq1⟩
      have hsqp : p 0 ^ 2 ≤ α ^ 2 := sq_abs (p 0) ▸ (sq_le_sq₀ (abs_nonneg _) hα.le).mpr hp0
      have hsqq : q 0 ^ 2 ≤ α ^ 2 := sq_abs (q 0) ▸ (sq_le_sq₀ (abs_nonneg _) hα.le).mpr hq0
      have hineq := bowArc_sq_ineq hα hαρ hp0 hq0
      refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [← pt_eta p, ← pt_eta q, dist_sq_pt, hp1, hq1]
      have hid : (p 0 - q 0) ^ 2 +
          ((Real.sqrt (ρ ^ 2 - p 0 ^ 2) - Real.sqrt (ρ ^ 2 - α ^ 2)) -
            (Real.sqrt (ρ ^ 2 - q 0 ^ 2) - Real.sqrt (ρ ^ 2 - α ^ 2))) ^ 2 =
          p 0 ^ 2 + Real.sqrt (ρ ^ 2 - p 0 ^ 2) ^ 2 + (q 0 ^ 2 + Real.sqrt (ρ ^ 2 - q 0 ^ 2) ^ 2) -
            2 * (p 0 * q 0 + Real.sqrt (ρ ^ 2 - p 0 ^ 2) * Real.sqrt (ρ ^ 2 - q 0 ^ 2)) := by ring
      rw [hid, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; linarith
    · rw [← hnorm_xy, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem h_bdd hx_mem hy_mem

private theorem exists_frame_eq_bowArc {ρ : ℝ} (hρ : 0 < ρ) {c x y n : Plane}
    (hxy : x ≠ y) (hx : ‖x - c‖ = ρ) (hy : ‖y - c‖ = ρ)
    (hn : n ≠ 0) (hyn : ⟪y - x, n⟫ = 0) (hcm : ⟪c - (2 : ℝ)⁻¹ • (x + y), n⟫ ≤ 0) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane,
      let m := (2 : ℝ)⁻¹ • (x + y)
      let α := ‖x - y‖ / 2
      affHomeo m e (pt (-α) 0) = x ∧
      affHomeo m e (pt α 0) = y ∧
      affHomeo m e '' bowArc ρ α =
        { p ∈ frontier (Metric.closedBall c ρ) | 0 ≤ ⟪p - x, n⟫ } := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hle : ‖x - y‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm]
    calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ = ‖x - c‖ + ‖y - c‖ := by rw [dist_comm c y, dist_eq_norm, dist_eq_norm]
      _ = 2 * ρ := by linarith
  obtain ⟨m, hm_def⟩ : ∃ m, m = (2 : ℝ)⁻¹ • (x + y) := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ α, α = ‖x - y‖ / 2 := ⟨_, rfl⟩
  have hα_pos : 0 < α := hα_def ▸ half_pos hpos
  have hαρ_sq : α ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ hα_pos.le hρ.le).mpr (by linarith)
  have hyx_norm : ‖y - x‖ = 2 * α := by rw [norm_sub_rev, hα_def]; ring
  obtain ⟨u, hu_def⟩ : ∃ u, u = (2 * α)⁻¹ • (y - x) := ⟨_, rfl⟩
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, Real.norm_of_nonneg (by positivity), hyx_norm,
      inv_mul_cancel₀ (by positivity)]
  obtain ⟨v, hv_def⟩ : ∃ v, v = ‖n‖⁻¹ • n := ⟨_, rfl⟩
  have hv_norm : ‖v‖ = 1 := by
    rw [hv_def, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have huv : ⟪u, v⟫ = 0 := by
    rw [hu_def, hv_def, real_inner_smul_left, real_inner_smul_right, hyn, mul_zero, mul_zero]
  let e : Plane ≃ₗᵢ[ℝ] Plane := orthoLIE u v hu_norm hv_norm huv
  have h2α : α * (2 * α)⁻¹ = 2⁻¹ := by field_simp
  have hx_m : x - m = (-α) • u := by
    rw [hm_def, hu_def, smul_smul, neg_mul, h2α]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hy_m : y - m = α • u := by
    rw [hm_def, hu_def, smul_smul, h2α]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcm_u : ⟪c - m, u⟫ = 0 := by
    have hsq_diff : ‖x - c‖ ^ 2 - ‖y - c‖ ^ 2 = 4 * α * ⟪c - m, u⟫ := by
      have hxc : x - c = -(c - m) - α • u := by
        rw [show x - c = (x - m) - (c - m) by abel, hx_m, neg_smul]; abel
      have hyc : y - c = -(c - m) + α • u := by
        rw [show y - c = (y - m) - (c - m) by abel, hy_m]; abel
      rw [hxc, hyc, norm_sub_sq_real, norm_add_sq_real, norm_neg, norm_smul,
        Real.norm_of_nonneg hα_pos.le, hu_norm, inner_neg_left, real_inner_smul_right]; ring
    rw [hx, hy] at hsq_diff
    exact (mul_eq_zero.mp (by linarith : 4 * α * ⟪c - m, u⟫ = 0)).resolve_left (by positivity)
  obtain ⟨β, hβ_def⟩ : ∃ β, β = ⟪c - m, v⟫ := ⟨_, rfl⟩
  have hcm_eq : c - m = β • v := by
    rw [orthoLIE_decomp u v hu_norm hv_norm huv (c - m), hcm_u, zero_smul, zero_add, hβ_def]
  obtain ⟨h, hh_def⟩ : ∃ h, h = Real.sqrt (ρ ^ 2 - α ^ 2) := ⟨_, rfl⟩
  have hh_nn : 0 ≤ h := hh_def ▸ Real.sqrt_nonneg _
  have hh_sq : h ^ 2 = ρ ^ 2 - α ^ 2 := hh_def ▸ Real.sq_sqrt (by linarith)
  have hβ_le : β ≤ 0 := by
    rw [hβ_def, hv_def, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hm_def ▸ hcm)
  have hβ_eq : β = -h := by
    have hxc_sq : ‖x - c‖ ^ 2 = α ^ 2 + β ^ 2 := by
      rw [show x - c = (x - m) - (c - m) by abel, hx_m, hcm_eq, norm_sub_sq_real, norm_smul,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos, Real.norm_eq_abs, hu_norm,
        hv_norm, real_inner_smul_left, real_inner_smul_right, huv]
      ring_nf; rw [sq_abs]
    rw [hx] at hxc_sq
    have hneg_eq : -β = h := (sq_eq_sq₀ (by linarith) hh_nn).mp (by linarith)
    linarith
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← hm_def, ← hα_def]
    simp only [affHomeo_apply, e, orthoLIE_apply, pt_zero, pt_one, zero_smul, add_zero, ← hx_m]
    abel
  · rw [← hm_def, ← hα_def]
    simp only [affHomeo_apply, e, orthoLIE_apply, pt_zero, pt_one, zero_smul, add_zero, ← hy_m]
    abel
  · rw [← hm_def, ← hα_def]; ext p
    have hinner_n : ⟪p - x, n⟫ = ‖n‖ * ⟪p - m, v⟫ := by
      have hpm : p - x = (p - m) + α • u := by
        rw [show p - x = (p - m) - (x - m) by abel, hx_m, neg_smul, sub_neg_eq_add]
      have hn_eq : n = ‖n‖ • v := by
        rw [hv_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]
      rw [hpm, inner_add_left, real_inner_smul_left]
      conv_lhs => rw [hn_eq]
      rw [real_inner_smul_right, real_inner_smul_right, huv, mul_zero, mul_zero, add_zero]
    simp only [Set.mem_image, mem_bowArc_iff, Set.mem_ofPred_eq,
      frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere, hinner_n,
      mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr hn)]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
      have hsq : q 0 ^ 2 ≤ α ^ 2 := sq_abs (q 0) ▸ (sq_le_sq₀ (abs_nonneg _) hα_pos.le).mpr hq0
      rw [← hh_def] at hq1
      have hdiff_c : affHomeo m e q - c = q 0 • u + (q 1 + h) • v := by
        rw [show affHomeo m e q - c = e q - (c - m) by simp only [affHomeo_apply]; abel,
          hcm_eq, hβ_eq]
        simp only [e, orthoLIE_apply, neg_smul, sub_neg_eq_add, add_smul]; abel
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) hρ.le).mp ?_
        rw [hdiff_c, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu_norm, hv_norm, real_inner_smul_left, real_inner_smul_right, huv, hq1]
        have hsqrt_sq : Real.sqrt (ρ ^ 2 - q 0 ^ 2) ^ 2 = ρ ^ 2 - q 0 ^ 2 :=
          Real.sq_sqrt (by linarith)
        simp only [mul_one, mul_zero, add_zero, sub_add_cancel, sq_abs]; linarith
      · rw [show affHomeo m e q - m = q 0 • u + q 1 • v by simp [e], inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, huv]
        simp only [mul_zero, zero_add, one_pow, mul_one]
        linarith [hh_def ▸ Real.sqrt_le_sqrt (by linarith : ρ ^ 2 - α ^ 2 ≤ ρ ^ 2 - q 0 ^ 2)]
    · rintro ⟨hp_dist, hp_in⟩
      refine ⟨e.symm (p - m), ?_, by simp only [affHomeo_apply, e.apply_symm_apply]; abel⟩
      obtain ⟨s, hs_def⟩ : ∃ s, s = ⟪p - m, u⟫ := ⟨_, rfl⟩
      obtain ⟨t_c, ht_def⟩ : ∃ t_c, t_c = ⟪p - m, v⟫ := ⟨_, rfl⟩
      have hpc_sq : ‖p - c‖ ^ 2 = s ^ 2 + (t_c + h) ^ 2 := by
        have h1 : p - c = s • u + (t_c + h) • v := by
          rw [show p - c = (p - m) - (c - m) by abel,
            orthoLIE_decomp u v hu_norm hv_norm huv (p - m), ← hs_def, ← ht_def, hcm_eq, hβ_eq,
            neg_smul, sub_neg_eq_add, add_smul]; abel
        rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu_norm, hv_norm, real_inner_smul_left, real_inner_smul_right, huv]
        ring_nf; rw [sq_abs, sq_abs]; ring
      rw [dist_eq_norm] at hp_dist
      have hsq : s ^ 2 + (t_c + h) ^ 2 = ρ ^ 2 := by rw [← hpc_sq, hp_dist]
      have htc_nn : 0 ≤ t_c := ht_def ▸ hp_in
      have hs_sq : s ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg t_c]
      simp only [e, orthoLIE_symm_apply, pt_zero, pt_one, ← hs_def, ← ht_def]
      refine ⟨(sq_le_sq₀ (abs_nonneg _) hα_pos.le).mp (by rw [sq_abs]; exact hs_sq), ?_⟩
      have hth_eq : t_c + h = Real.sqrt (ρ ^ 2 - s ^ 2) :=
        (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp
          (by rw [Real.sq_sqrt (by linarith)]; linarith)
      rw [← hh_def]; linarith

/-- Coordinate-frame characterization of a $\varrho$-bow ($\varrho > 0$): $l$ is a $\varrho$-bow
with endpoints $x, y$ if and only if $0 < \|x - y\| \le 2\varrho$ and there exists a linear
isometry $e : \mathbb{R}^2 \simeqₗᵢ \mathbb{R}^2$ sending $(-\alpha, 0) \mapsto x - m$,
$(\alpha, 0) \mapsto y - m$, and `bowArc ρ α` onto $l - m$, where $m = \frac{1}{2}(x + y)$ and
$\alpha = \|x - y\| / 2$. -/
theorem isBow_iff_exists_linearIsometryEquiv_bowArc {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane}
    {l : Set Plane} :
    IsBow ρ x y l ↔
      0 < ‖x - y‖ ∧ ‖x - y‖ ≤ 2 * ρ ∧
        ∃ e : Plane ≃ₗᵢ[ℝ] Plane,
          let m := (2 : ℝ)⁻¹ • (x + y)
          let α := ‖x - y‖ / 2
          affHomeo m e (pt (-α) 0) = x ∧
          affHomeo m e (pt α 0) = y ∧
          affHomeo m e '' bowArc ρ α = l := by
  refine ⟨fun hbow ↦ ?_, fun ⟨hpos, hle, e, hx_eq, hy_eq, hl_eq⟩ ↦ ?_⟩
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbow.ne)
    have hle : ‖x - y‖ ≤ 2 * ρ := hbow.norm_le_two_mul hρ
    rcases isBow_iff.mp hbow with ⟨hxy, B, hB_mem, harc, hdiam⟩
    rcases mem_discsOfRadius_iff.mp hB_mem with ⟨c, rfl⟩
    rcases isCircularArc_iff.mp harc with ⟨_, hx_fr, hy_fr, n, hn_ne, hyn, rfl⟩
    rw [frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere, dist_eq_norm] at hx_fr hy_fr
    have hcm_le : ⟪c - (2 : ℝ)⁻¹ • (x + y), n⟫ ≤ 0 := by
      by_contra hgt; push Not at hgt
      set m : Plane := (2 : ℝ)⁻¹ • (x + y)
      have hcm_ne : c - m ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hgt; linarith
      have hpara : ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 = 2 * ‖c - m‖ ^ 2 + 2⁻¹ * ‖x - y‖ ^ 2 := by
        have h1 : x - c = -(c - m) + (2 : ℝ)⁻¹ • (x - y) := by
          dsimp only [m]; ext i
          simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have h2 : y - c = -(c - m) - (2 : ℝ)⁻¹ • (x - y) := by
          dsimp only [m]; ext i
          simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [h1, h2, norm_add_sq_real, norm_sub_sq_real, norm_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        ring
      have hlt_2ρ : ‖x - y‖ < 2 * ρ := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [hx_fr, hy_fr] at hpara
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hcm_ne)]
      set u : Plane := ‖y - x‖⁻¹ • (y - x)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))]
      have hun : ⟪u, n⟫ = 0 := by rw [real_inner_smul_left, hyn, mul_zero]
      have hq_mem : ∀ s : ℝ, |s| = 1 →
          c + (s * ρ) • u ∈ { p ∈ frontier (Metric.closedBall c ρ) | 0 ≤ ⟪p - x, n⟫ } := by
        intro s hs; refine ⟨?_, ?_⟩
        · rw [frontier_closedBall_eq_sphere c hρ, Metric.mem_sphere, dist_eq_norm,
            add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
            abs_of_pos hρ, hu_norm, mul_one]
        · have hsp : c + (s * ρ) • u - x = (c - m) + (2 : ℝ)⁻¹ • (y - x) + (s * ρ) • u := by
            dsimp only [m]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]; ring
          rw [hsp, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hyn, hun]; linarith
      have h_bdd : Bornology.IsBounded
          { p ∈ frontier (Metric.closedBall c ρ) | 0 ≤ ⟪p - x, n⟫ } :=
        Metric.isBounded_closedBall.subset fun _ hp ↦
          (Metric.isClosed_closedBall (x := c) (ε := ρ)).closure_eq ▸ frontier_subset_closure hp.1
      have hq_dist : dist (c + (1 * ρ) • u) (c + (-1 * ρ) • u) = 2 * ρ := by
        rw [dist_eq_norm, show c + (1 * ρ) • u - (c + (-1 * ρ) • u) = (2 * ρ) • u by
          ext i; simp; ring, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
      have hle_diam := hq_dist ▸ Metric.dist_le_diam_of_mem h_bdd
        (hq_mem 1 (by norm_num)) (hq_mem (-1) (by norm_num))
      rw [hdiam] at hle_diam; linarith
    exact ⟨hpos, hle, exists_frame_eq_bowArc hρ hxy hx_fr hy_fr hn_ne hyn hcm_le⟩
  · have hbow0 := isBow_bowArc (half_pos hpos) (by linarith : ‖x - y‖ / 2 ≤ ρ)
    rw [← hl_eq]
    have h1 := (affHomeo_isBow_iff ((2 : ℝ)⁻¹ • (x + y)) e).mpr hbow0
    rwa [hx_eq, hy_eq] at h1

/-- Minor circular arc criterion: any arc of $\partial \overline{B}(c, \varrho)$ ($\varrho > 0$)
with distinct endpoints $x, y$ whose normal $n$ separates the arc from the center $c$ relative to
$\frac{1}{2}(x + y)$ is a $\varrho$-bow. -/
theorem isBow_of_minor_arc {ρ : ℝ} (hρ : 0 < ρ) {c x y n : Plane}
    (hxy : x ≠ y) (hx : dist x c = ρ) (hy : dist y c = ρ)
    (hn : n ≠ 0) (hyn : ⟪y - x, n⟫ = 0) (hcm : ⟪c - (2 : ℝ)⁻¹ • (x + y), n⟫ ≤ 0) :
    IsBow ρ x y { p ∈ frontier (Metric.closedBall c ρ) | 0 ≤ ⟪p - x, n⟫ } := by
  have hle : ‖x - y‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm]
    calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ = dist x c + dist y c := by rw [dist_comm c y]
      _ = 2 * ρ := by linarith
  exact (isBow_iff_exists_linearIsometryEquiv_bowArc hρ).mpr
    ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hxy), hle,
      exists_frame_eq_bowArc hρ hxy (dist_eq_norm x c ▸ hx) (dist_eq_norm y c ▸ hy) hn hyn hcm⟩

/-! ### 3. Bow inclusion for $\varrho$-convex sub-bodies -/

private theorem combo_mem_interior {s : Set Plane} (hs : Convex ℝ s) {y w : Plane}
    (hy : y ∈ s) (hw : w ∈ interior s) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (1 - τ) • y + τ • w ∈ interior s := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨τ * r, by positivity, fun q hq ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hq
  obtain ⟨w', hw'_def⟩ : ∃ w', w' = w + τ⁻¹ • (q - ((1 - τ) • y + τ • w)) := ⟨_, rfl⟩
  have hw' : w' ∈ s := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, hw'_def, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_iff₀ hτ₀).mpr hq
  have hcomb : (1 - τ) • y + τ • w' = q := by
    rw [hw'_def, smul_add, smul_smul, mul_inv_cancel₀ hτ₀.ne', one_smul]; abel
  exact hcomb ▸ hs hy hw' (sub_nonneg.mpr hτ₁) hτ₀.le (sub_add_cancel 1 τ)

private theorem combo_mem_interior_left {s : Set Plane} (hs : Convex ℝ s) {w y : Plane}
    (hw : w ∈ interior s) (hy : y ∈ s) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    (1 - τ) • w + τ • y ∈ interior s := by
  rw [show (1 - τ) • w + τ • y = (1 - (1 - τ)) • y + (1 - τ) • w by rw [sub_sub_cancel, add_comm]]
  exact combo_mem_interior hs hy hw (sub_pos.mpr hτ₁) (sub_le_self 1 hτ₀)

private noncomputable def bowParam (ρ lam τ : ℝ) : Plane :=
  pt (lam * τ) (Real.sqrt (ρ ^ 2 - (lam * τ) ^ 2) - Real.sqrt (ρ ^ 2 - lam ^ 2))

private theorem continuous_bowParam (ρ : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ bowParam ρ q.1 q.2) :=
  continuous_pt.comp ((continuous_fst.mul continuous_snd).prodMk
    ((Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_fst.mul continuous_snd).pow 2))).sub
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2)))))

private theorem bowParam_mem_bowArc {ρ lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : τ ∈ Set.Icc (-1) 1) :
    bowParam ρ lam τ ∈ bowArc ρ lam := by
  rw [mem_bowArc_iff, bowParam, pt_zero, pt_one]
  exact ⟨by rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_of_le_one_right hlam (abs_le.mpr hτ),
    rfl⟩

private theorem bowArc_subset_iff_bowParam {ρ lam : ℝ} (hlam : 0 ≤ lam) {s : Set Plane} :
    bowArc ρ lam ⊆ s ↔ ∀ τ ∈ Set.Icc (-1) 1, bowParam ρ lam τ ∈ s := by
  refine ⟨fun h τ hτ ↦ h (bowParam_mem_bowArc hlam hτ), fun h p hp ↦ ?_⟩
  rcases mem_bowArc_iff.mp hp with ⟨hp0, hp1⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hp00 : p 0 = 0 := abs_nonpos_iff.mp hp0
    have hp10 : p 1 = 0 := by rw [hp1, hp00]; ring
    rw [show p = bowParam ρ 0 0 by ext i; fin_cases i <;> simp [bowParam, hp00, hp10]]
    exact h 0 ⟨by norm_num, by norm_num⟩
  · have hτ : p 0 / lam ∈ Set.Icc (-1) 1 := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hlam_pos, div_le_one hlam_pos]; exact hp0
    rw [show p = bowParam ρ lam (p 0 / lam) by
      ext i; fin_cases i <;> simp [bowParam, mul_div_cancel₀ _ hlam_pos.ne', hp1]]
    exact h _ hτ

private theorem bowArc_small_subset_ball {ρ α r : ℝ} (hρ : 1 ≤ ρ) (hα_pos : 0 < α)
    (hα_le : α ≤ 1 / 2) (hr : 0 < r) :
    ∃ lam > 0, lam ≤ α ∧ bowArc ρ lam ⊆ Metric.ball (0 : Plane) r := by
  let lam := min (α / 2) (r / 4)
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_le_α : lam ≤ α := (min_le_left _ _).trans (by linarith)
  refine ⟨lam, hlam_pos, hlam_le_α, fun p hp ↦ ?_⟩
  rcases mem_bowArc_iff.mp hp with ⟨hp0, hp1⟩
  have hp0_sq : p 0 ^ 2 ≤ lam ^ 2 :=
    sq_abs (p 0) ▸ (sq_le_sq₀ (abs_nonneg _) hlam_pos.le).mpr hp0
  have hlam_sq : lam ^ 2 ≤ α ^ 2 := (sq_le_sq₀ hlam_pos.le hα_pos.le).mpr hlam_le_α
  have hsq1 : Real.sqrt (ρ ^ 2 - p 0 ^ 2) ^ 2 = ρ ^ 2 - p 0 ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsq2 : Real.sqrt (ρ ^ 2 - lam ^ 2) ^ 2 = ρ ^ 2 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  have hhalf_le : 1 / 2 ≤ Real.sqrt (ρ ^ 2 - lam ^ 2) :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [hsq2]; nlinarith)
  have hp1_nn : 0 ≤ p 1 := by rw [hp1, sub_nonneg]; exact Real.sqrt_le_sqrt (by linarith)
  have hp1_prod : p 1 * (Real.sqrt (ρ ^ 2 - p 0 ^ 2) + Real.sqrt (ρ ^ 2 - lam ^ 2)) =
      lam ^ 2 - p 0 ^ 2 := by rw [hp1]; linear_combination hsq1 - hsq2
  have hp1_le : p 1 ≤ lam := by
    have h1 : p 1 * (1 / 2) ≤ lam ^ 2 := by
      have := mul_le_mul_of_nonneg_left
        (by linarith [Real.sqrt_nonneg (ρ ^ 2 - p 0 ^ 2)] :
          1 / 2 ≤ Real.sqrt (ρ ^ 2 - p 0 ^ 2) + Real.sqrt (ρ ^ 2 - lam ^ 2)) hp1_nn
      linarith [sq_nonneg (p 0)]
    nlinarith
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖p‖ ≤ |p 0| + |p 1| := norm_le_abs_coord_add p
    _ = |p 0| + p 1 := by rw [abs_of_nonneg hp1_nn]
    _ < r := by linarith [min_le_right (α / 2) (r / 4)]

private theorem exists_larger_bowArc_subset_of_subset_interior {ρ lam₀ α : ℝ} {s : Set Plane}
    (hlam₀_pos : 0 < lam₀) (hlam₀_lt_α : lam₀ < α) (hsub : bowArc ρ lam₀ ⊆ interior s) :
    ∃ lam > lam₀, lam ≤ α ∧ bowArc ρ lam ⊆ s := by
  have hex : ∀ p : Set.Icc (-1 : ℝ) 1, ∃ δ > 0,
      Metric.ball lam₀ δ ×ˢ Metric.ball (p : ℝ) δ ⊆
        (fun q : ℝ × ℝ ↦ bowParam ρ q.1 q.2) ⁻¹' interior s := fun p ↦ by
    have hnhds : (fun q : ℝ × ℝ ↦ bowParam ρ q.1 q.2) ⁻¹' interior s ∈ nhds (lam₀, (p : ℝ)) :=
      ((continuous_bowParam ρ).continuousAt).preimage_mem_nhds
        (isOpen_interior.mem_nhds (hsub (bowParam_mem_bowArc hlam₀_pos.le p.2)))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ hUV ⟨hb₁ (Metric.ball_subset_ball
      (min_le_left _ _) hq.1), hb₂ (Metric.ball_subset_ball (min_le_right _ _) hq.2)⟩⟩
  choose δ hδ_pos hδ_sub using hex
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : Set.Icc (-1 : ℝ) 1 ↦ Metric.ball (p : ℝ) (δ p)) (fun _ ↦ Metric.isOpen_ball)
    (fun τ hτ ↦ Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hδ_pos ⟨τ, hτ⟩)⟩)
  let δ₀ : ℝ := if hFne : F.Nonempty then F.inf' hFne δ else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; split_ifs with hFne
    · exact (Finset.lt_inf'_iff hFne).mpr fun p _ ↦ hδ_pos p
    · norm_num
  let lam := min ((lam₀ + α) / 2) (lam₀ + δ₀ / 2)
  have hlt : lam₀ < lam := lt_min (by linarith) (by linarith)
  refine ⟨lam, hlt, (min_le_left _ _).trans (by linarith),
    (bowArc_subset_iff_bowParam (by linarith)).mpr fun τ hτ ↦ ?_⟩
  obtain ⟨p, hpF, hτ_ball⟩ := Set.mem_iUnion₂.mp (hF hτ)
  have hδ_le : δ₀ ≤ δ p := by
    dsimp only [δ₀]; split_ifs with hFne
    · exact Finset.inf'_le _ hpF
    · exact (hFne ⟨p, hpF⟩).elim
  have hlam_ball : lam ∈ Metric.ball lam₀ (δ p) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
    linarith [min_le_right ((lam₀ + α) / 2) (lam₀ + δ₀ / 2)]
  have hmem : (lam, τ) ∈ Metric.ball lam₀ (δ p) ×ˢ Metric.ball (p : ℝ) (δ p) :=
    ⟨hlam_ball, hτ_ball⟩
  exact interior_subset (hδ_sub p hmem)

private theorem bowArc_coord_subset {T' t' : Set Plane} (hT' : T' ∈ compactConvexBodies)
    {ρ α : ℝ} (hρ : 1 ≤ ρ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (ht' : t' ∈ rhoConvexFamily T' ρ) (hx' : pt (-α) 0 ∈ t') (hy' : pt α 0 ∈ t')
    (hxT' : pt (-α) 0 ∈ interior T') (hlT' : bowArc ρ α ⊆ T') :
    bowArc ρ α ⊆ t' := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases mem_rhoConvexFamily_iff.mp ht' with ⟨ht'_body, ht'_sub, ht'_rho⟩
  by_contra hnot_sub
  obtain ⟨S, hS_def⟩ : ∃ S, S = { lam ∈ Set.Icc 0 α | bowArc ρ lam ⊆ t' } := ⟨_, rfl⟩
  have hS_eq : S = Set.Icc 0 α ∩
      ⋂ τ ∈ Set.Icc (-1 : ℝ) 1, (fun lam ↦ bowParam ρ lam τ) ⁻¹' t' := by
    ext lam; rw [hS_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter₂]
    exact and_congr_right fun hlam ↦ by
      simpa only [Set.mem_preimage] using bowArc_subset_iff_bowParam hlam.1
  have hS_cp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hS_eq ▸ isClosed_Icc.inter (isClosed_biInter fun _ _ ↦
      (isClosed_of_mem_compactConvexBodies ht'_body).preimage
        ((continuous_bowParam ρ).comp (continuous_id.prodMk continuous_const))))
    (hS_eq ▸ Set.inter_subset_left)
  have hseg_int : ∀ s ∈ Set.Ioo (-α) α, pt s 0 ∈ interior t' := fun s hs ↦ by
    have hcomb : pt s 0 = ((α - s) / (2 * α)) • pt (-α) 0 + ((α + s) / (2 * α)) • pt α 0 := by
      ext i; fin_cases i <;> simp; field_simp; ring
    refine segment_sdiff_endpoints_subset_interior hT' hρ_pos ht' hx' hy' hxT'
      ⟨⟨(α - s) / (2 * α), (α + s) / (2 * α), div_nonneg (by linarith [hs.2]) (by positivity),
        div_nonneg (by linarith [hs.1]) (by positivity), by field_simp; ring, hcomb.symm⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have h0 := congrArg (· 0) h; simp at h0; linarith [hs.1],
      fun h ↦ by have h0 := congrArg (· 0) h; simp at h0; linarith [hs.2]⟩
  have h0_int : (0 : Plane) ∈ interior t' := pt_zero_zero ▸ hseg_int 0 ⟨by linarith, hα_pos⟩
  have h0S : 0 ∈ S := hS_def ▸ ⟨⟨le_rfl, hα_pos.le⟩, (bowArc_subset_iff_bowParam le_rfl).mpr
    fun _ _ ↦ by
      rw [show bowParam ρ 0 _ = 0 by ext i; fin_cases i <;> simp [bowParam]]
      exact interior_subset h0_int⟩
  obtain ⟨lam₀, hlam₀S, hlam₀_max⟩ := hS_cp.exists_isMaxOn ⟨0, h0S⟩ continuous_id.continuousOn
  have hlam₀_lt_α : lam₀ < α :=
    lt_of_le_of_ne (hS_def ▸ hlam₀S).1.2 fun h ↦ hnot_sub (h ▸ (hS_def ▸ hlam₀S).2)
  have hα_sq : α ^ 2 ≤ 1 / 4 := by nlinarith
  have hρ_sq : 1 ≤ ρ ^ 2 := by nlinarith
  have hlam₀_pos : 0 < lam₀ := by
    obtain ⟨r, hr, hball0⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    obtain ⟨lam, hlam_pos, hlam_le_α, hlam_sub⟩ := bowArc_small_subset_ball hρ hα_pos hα_le hr
    exact hlam_pos.trans_le
      (show lam ≤ lam₀ from hlam₀_max (hS_def ▸ ⟨⟨hlam_pos.le, hlam_le_α⟩, hlam_sub.trans hball0⟩))
  have hlam₀_sq_lt : lam₀ ^ 2 < α ^ 2 := (sq_lt_sq₀ hlam₀_pos.le hα_pos.le).mpr hlam₀_lt_α
  obtain ⟨K, hK_def⟩ : ∃ K, K = bowArc ρ lam₀ ∩ frontier t' := ⟨_, rfl⟩
  have hbow_cp : IsCompact (bowArc ρ lam₀) := by
    have heq : bowArc ρ lam₀ = (fun τ ↦ bowParam ρ lam₀ τ) '' Set.Icc (-1) 1 := by
      ext p; simp only [Set.mem_image]
      refine ⟨fun hp ↦ ⟨p 0 / lam₀, by
          rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hlam₀_pos, div_le_one hlam₀_pos]
          exact (mem_bowArc_iff.mp hp).1,
        by ext i; fin_cases i <;> simp [bowParam, mul_div_cancel₀ _ hlam₀_pos.ne',
          (mem_bowArc_iff.mp hp).2]⟩,
        fun ⟨τ, hτ, hpe⟩ ↦ hpe ▸ bowParam_mem_bowArc hlam₀_pos.le hτ⟩
    exact heq ▸ isCompact_Icc.image
      ((continuous_bowParam ρ).comp (continuous_const.prodMk continuous_id))
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, hK_def] at hemp
    have hsub_int : bowArc ρ lam₀ ⊆ interior t' := fun p hp ↦ by
      by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hemp p)
        ⟨hp, subset_closure ((hS_def ▸ hlam₀S).2 hp), hnot⟩
    obtain ⟨lam, hlt, hle_α, hsub_lam⟩ :=
      exists_larger_bowArc_subset_of_subset_interior hlam₀_pos hlam₀_lt_α hsub_int
    have hle_max : lam ≤ lam₀ := hlam₀_max (hS_def ▸ ⟨⟨by linarith, hle_α⟩, hsub_lam⟩)
    linarith
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := (hK_def ▸ hbow_cp.inter_right isClosed_frontier).exists_isMinOn
    hK_ne continuous_coord_zero.continuousOn
  have hx₀_fr : x₀ ∈ frontier t' := (hK_def ▸ hx₀K).2
  rcases mem_bowArc_iff.mp (hK_def ▸ hx₀K).1 with ⟨hx₀_0_le, hx₀_1_eq⟩
  have hx₀_abs_lt : |x₀ 0| < lam₀ := lt_of_le_of_ne hx₀_0_le fun heq ↦ by
    have hx₀_1_zero : x₀ 1 = 0 := by
      rw [hx₀_1_eq, show x₀ 0 ^ 2 = lam₀ ^ 2 by rw [← sq_abs, heq], sub_self]
    rcases (abs_eq hlam₀_pos.le).mp heq with hpos_x | hneg_x
    · exact hx₀_fr.2 ((show x₀ = pt lam₀ 0 by ext i; fin_cases i <;> simp [hpos_x, hx₀_1_zero]) ▸
        hseg_int lam₀ ⟨by linarith, hlam₀_lt_α⟩)
    · exact hx₀_fr.2 ((show x₀ = pt (-lam₀) 0 by ext i; fin_cases i <;> simp [hneg_x, hx₀_1_zero]) ▸
        hseg_int (-lam₀) ⟨by linarith, by linarith⟩)
  have hx₀_0_sq_lt : x₀ 0 ^ 2 < lam₀ ^ 2 :=
    sq_abs (x₀ 0) ▸ (sq_lt_sq₀ (abs_nonneg _) hlam₀_pos.le).mpr hx₀_abs_lt
  have hx₀_1_pos : 0 < x₀ 1 := by
    rw [hx₀_1_eq, sub_pos]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hx₀_intT' : x₀ ∈ interior T' := by
    have hs_intT' : pt (x₀ 0) 0 ∈ interior T' := by
      rw [show pt (x₀ 0) 0 = (1 - (α + x₀ 0) / (2 * α)) • pt (-α) 0 +
          ((α + x₀ 0) / (2 * α)) • pt α 0 by ext i; fin_cases i <;> simp; field_simp; ring]
      exact combo_mem_interior_left (convex_of_mem_compactConvexBodies hT') hxT' (ht'_sub hy')
        (div_nonneg (by linarith [abs_le.mp hx₀_abs_lt.le]) (by positivity))
        (by rw [div_lt_one (by positivity)]; linarith [abs_lt.mp hx₀_abs_lt])
    obtain ⟨pα, hpα_def⟩ : ∃ pα,
        pα = pt (x₀ 0) (Real.sqrt (ρ ^ 2 - x₀ 0 ^ 2) - Real.sqrt (ρ ^ 2 - α ^ 2)) := ⟨_, rfl⟩
    have hpα_T' : pα ∈ T' := hlT' (mem_bowArc_iff.mpr ⟨by simp [hpα_def]; linarith,
      by simp [hpα_def]⟩)
    have hpα_1_gt : x₀ 1 < pα 1 := by
      rw [hpα_def, pt_one, hx₀_1_eq]
      linarith [Real.sqrt_lt_sqrt (by linarith : 0 ≤ ρ ^ 2 - α ^ 2) (by linarith :
        ρ ^ 2 - α ^ 2 < ρ ^ 2 - lam₀ ^ 2)]
    have hpα_1_pos : 0 < pα 1 := hx₀_1_pos.trans hpα_1_gt
    rw [show x₀ = (1 - x₀ 1 / pα 1) • pt (x₀ 0) 0 + (x₀ 1 / pα 1) • pα by
      ext i; fin_cases i
      · simp [hpα_def]; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, pt_one, smul_eq_mul, mul_zero,
          zero_add]
        exact (div_mul_cancel₀ _ hpα_1_pos.ne').symm]
    exact combo_mem_interior_left (convex_of_mem_compactConvexBodies hT') hs_intT' hpα_T'
      (div_nonneg hx₀_1_pos.le hpα_1_pos.le) ((div_lt_one hpα_1_pos).mpr hpα_1_gt)
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀, c₀ = pt 0 (-Real.sqrt (ρ ^ 2 - lam₀ ^ 2)) := ⟨_, rfl⟩
  have hx₀_frB₀ : x₀ ∈ frontier (Metric.closedBall c₀ ρ) := by
    rw [frontier_closedBall_eq_sphere c₀ hρ_pos, Metric.mem_sphere, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) hρ_pos.le).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hc₀_def]
    simp only [PiLp.sub_apply, pt_zero, pt_one, sub_zero, sub_neg_eq_add, hx₀_1_eq, sub_add_cancel]
    linarith [Real.sq_sqrt (by linarith : 0 ≤ ρ ^ 2 - x₀ 0 ^ 2)]
  refine (not_isRhoConvexAt_of_closedBall_inter_subset_of_not_subset hρ_pos
      (mem_discsOfRadius_iff.mpr ⟨c₀, rfl⟩) ⟨hx₀_frB₀, hx₀_fr⟩
      ⟨min ((lam₀ - |x₀ 0|) / 2) (x₀ 1 / 2), lt_min (by linarith) (by positivity), ?_⟩ ?_)
    (ht'_rho x₀ ⟨hx₀_fr, hx₀_intT'⟩)
  · rintro w ⟨hw_cb, hw_B₀⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb hw_B₀
    have hw0_abs : |w 0| ≤ lam₀ := by
      have h1 := abs_sub_abs_le_abs_sub (w 0) (x₀ 0)
      have h2 : |w 0 - x₀ 0| ≤ min ((lam₀ - |x₀ 0|) / 2) (x₀ 1 / 2) := by
        simpa [PiLp.sub_apply] using (abs_coord_zero_le_norm (w - x₀)).trans hw_cb
      linarith [min_le_left ((lam₀ - |x₀ 0|) / 2) (x₀ 1 / 2)]
    have hw1_pos : 0 < w 1 := by
      have h2 : |w 1 - x₀ 1| ≤ min ((lam₀ - |x₀ 0|) / 2) (x₀ 1 / 2) := by
        simpa [PiLp.sub_apply] using (abs_coord_one_le_norm (w - x₀)).trans hw_cb
      linarith [(abs_le.mp h2).1, min_le_right ((lam₀ - |x₀ 0|) / 2) (x₀ 1 / 2)]
    have hw_sq : w 0 ^ 2 + (w 1 + Real.sqrt (ρ ^ 2 - lam₀ ^ 2)) ^ 2 ≤ ρ ^ 2 := by
      have h1 : ‖w - c₀‖ ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hρ_pos.le).mpr hw_B₀
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hc₀_def] at h1
      simpa [PiLp.sub_apply, pt_zero, pt_one] using h1
    have hw0_sq : w 0 ^ 2 ≤ lam₀ ^ 2 :=
      sq_abs (w 0) ▸ (sq_le_sq₀ (abs_nonneg _) hlam₀_pos.le).mpr hw0_abs
    obtain ⟨y_top, hy_top_def⟩ : ∃ y_top,
        y_top = Real.sqrt (ρ ^ 2 - w 0 ^ 2) - Real.sqrt (ρ ^ 2 - lam₀ ^ 2) := ⟨_, rfl⟩
    have hw1_le : w 1 ≤ y_top := by
      have hsq_le : (w 1 + Real.sqrt (ρ ^ 2 - lam₀ ^ 2)) ^ 2 ≤ Real.sqrt (ρ ^ 2 - w 0 ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      have h2 := (sq_le_sq₀ (by linarith [Real.sqrt_nonneg (ρ ^ 2 - lam₀ ^ 2)])
        (Real.sqrt_nonneg _)).mp hsq_le
      rw [hy_top_def]; linarith
    have hy_top_pos : 0 < y_top := hw1_pos.trans_le hw1_le
    have hp_bot : pt (w 0) 0 ∈ t' := by
      rw [show pt (w 0) 0 = ((α - w 0) / (2 * α)) • pt (-α) 0 + ((α + w 0) / (2 * α)) • pt α 0 by
        ext i; fin_cases i <;> simp; field_simp; ring]
      exact convex_of_mem_compactConvexBodies ht'_body hx' hy'
        (div_nonneg (by linarith [abs_le.mp hw0_abs]) (by positivity))
        (div_nonneg (by linarith [abs_le.mp hw0_abs]) (by positivity)) (by field_simp; ring)
    have hp_top : pt (w 0) y_top ∈ t' :=
      (hS_def ▸ hlam₀S).2 (mem_bowArc_iff.mpr ⟨by simp [hw0_abs], by simp [hy_top_def]⟩)
    rw [show w = (1 - w 1 / y_top) • pt (w 0) 0 + (w 1 / y_top) • pt (w 0) y_top by
      ext i; fin_cases i
      · simp; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, pt_one, smul_eq_mul, mul_zero,
          zero_add]
        exact (div_mul_cancel₀ _ hy_top_pos.ne').symm]
    exact convex_of_mem_compactConvexBodies ht'_body hp_bot hp_top
      (sub_nonneg.mpr ((div_le_one hy_top_pos).mpr hw1_le))
      (div_nonneg hw1_pos.le hy_top_pos.le) (sub_add_cancel 1 _)
  · intro ε hε hsub_ε
    let g_arc : ℝ → Plane := fun s ↦ pt s (Real.sqrt (ρ ^ 2 - s ^ 2) - Real.sqrt (ρ ^ 2 - lam₀ ^ 2))
    have hg_cont : Continuous g_arc := continuous_pt.comp (continuous_id.prodMk
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).sub continuous_const))
    have hg_x₀ : g_arc (x₀ 0) = x₀ := by ext i; fin_cases i <;> simp [g_arc, hx₀_1_eq]
    obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2)
      (half_pos hε)
    rw [hg_x₀] at hδ_s
    obtain ⟨s₁, hs₁_def⟩ : ∃ s₁, s₁ = max ((-lam₀ + x₀ 0) / 2) (x₀ 0 - δ_s / 2) := ⟨_, rfl⟩
    have hs₁_gt : -lam₀ < s₁ := hs₁_def ▸ lt_max_of_lt_left (by linarith [(abs_lt.mp hx₀_abs_lt).1])
    have hs₁_lt : s₁ < x₀ 0 :=
      hs₁_def ▸ max_lt (by linarith [(abs_lt.mp hx₀_abs_lt).1]) (by linarith)
    have hs₁_abs : |s₁| ≤ lam₀ :=
      abs_le.mpr ⟨hs₁_gt.le, hs₁_lt.le.trans (abs_lt.mp hx₀_abs_lt).2.le⟩
    have hs₁_dist : dist s₁ (x₀ 0) < δ_s := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
      linarith [hs₁_def ▸ le_max_right ((-lam₀ + x₀ 0) / 2) (x₀ 0 - δ_s / 2)]
    obtain ⟨p₁, hp₁_def⟩ : ∃ p₁, p₁ = g_arc s₁ := ⟨_, rfl⟩
    have hp₁_bow : p₁ ∈ bowArc ρ lam₀ :=
      mem_bowArc_iff.mpr ⟨by simp [hp₁_def, g_arc, hs₁_abs], by simp [hp₁_def, g_arc]⟩
    have hp₁_int : p₁ ∈ interior t' := by
      by_contra hnot
      have hle : x₀ 0 ≤ p₁ 0 := hx₀_min (hK_def.symm ▸ ⟨hp₁_bow,
        subset_closure ((hS_def ▸ hlam₀S).2 hp₁_bow), hnot⟩)
      have hp₁0 : p₁ 0 = s₁ := by simp [hp₁_def, g_arc]
      linarith
    obtain ⟨δ_p, hδ_p_pos, hball_p₁⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₁_int)
    obtain ⟨η, hη_def⟩ : ∃ η, η = min (δ_p / 2) (ε / 4) := ⟨_, rfl⟩
    have hη_pos : 0 < η := hη_def ▸ lt_min (by positivity) (by positivity)
    obtain ⟨q, hq_def⟩ : ∃ q, q = p₁ + pt 0 η := ⟨_, rfl⟩
    have hdist_qp₁ : dist q p₁ = η := by
      rw [dist_eq_norm, hq_def, add_sub_cancel_left]
      exact (sq_eq_sq₀ (norm_nonneg _) hη_pos.le).mp (by rw [norm_sq_pt]; ring)
    have hq_B₀ := Metric.mem_closedBall.mp <| hsub_ε
      ⟨Metric.mem_closedBall.mpr <| (dist_triangle q p₁ x₀).trans <| by
          have hd2 : dist p₁ x₀ < ε / 2 := hp₁_def ▸ hδ_s hs₁_dist
          linarith [hdist_qp₁, hη_def ▸ min_le_right (δ_p / 2) (ε / 4)],
        hball_p₁ <| by
          rw [Metric.mem_ball, hdist_qp₁]
          exact (hη_def ▸ min_le_left _ _).trans_lt (by linarith)⟩
    rw [dist_eq_norm] at hq_B₀
    have hsq : ‖q - c₀‖ ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hρ_pos.le).mpr hq_B₀
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hc₀_def, hq_def, hp₁_def] at hsq
    simp only [g_arc, PiLp.add_apply, PiLp.sub_apply, pt_zero, pt_one, add_zero, sub_zero,
      sub_neg_eq_add] at hsq
    have hs₁_sq : s₁ ^ 2 ≤ lam₀ ^ 2 :=
      sq_abs s₁ ▸ (sq_le_sq₀ (abs_nonneg _) hlam₀_pos.le).mpr hs₁_abs
    have hsqrt_s₁_pos : 0 < Real.sqrt (ρ ^ 2 - s₁ ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hsq_s₁ : Real.sqrt (ρ ^ 2 - s₁ ^ 2) ^ 2 = ρ ^ 2 - s₁ ^ 2 := Real.sq_sqrt (by linarith)
    have h1 : s₁ ^ 2 + (Real.sqrt (ρ ^ 2 - s₁ ^ 2) - Real.sqrt (ρ ^ 2 - lam₀ ^ 2) + η +
        Real.sqrt (ρ ^ 2 - lam₀ ^ 2)) ^ 2 =
        ρ ^ 2 + 2 * η * Real.sqrt (ρ ^ 2 - s₁ ^ 2) + η ^ 2 := by linear_combination hsq_s₁
    linarith [mul_pos (by positivity : 0 < 2 * η) hsqrt_s₁_pos, sq_nonneg η]

/-- Every $\varrho$-bow inside $T$ whose endpoints lie in $t \in \mathcal{F}_\varrho$ with one
endpoint in $\mathrm{int}(T)$ is contained in $t$. -/
theorem bow_subset_of_mem_rhoConvexFamily {T : Set Plane} (hT : T ∈ compactConvexBodies)
    (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {t : Set Plane}
    (ht : t ∈ rhoConvexFamily T ρ) {x y : Plane} {l : Set Plane}
    (hbow : IsBow ρ x y l) (hx : x ∈ t) (hy : y ∈ t) (hxT : x ∈ interior T) (hlT : l ⊆ T) :
    l ⊆ t := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨_, ht_sub, _⟩
  have hxy_le : ‖x - y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem (isBounded_of_mem_compactConvexBodies hT)
      (ht_sub hx) (ht_sub hy)).trans hdiam
  obtain ⟨hxy_pos, _, e, hx_eq, hy_eq, hl_eq⟩ :=
    (isBow_iff_exists_linearIsometryEquiv_bowArc hρ_pos).mp hbow
  obtain ⟨α, hα_def⟩ : ∃ α, α = ‖x - y‖ / 2 := ⟨_, rfl⟩
  rw [← hα_def] at hx_eq hy_eq hl_eq
  let φ := affHomeo ((2 : ℝ)⁻¹ • (x + y)) e
  have hφT : φ '' (φ ⁻¹' T) = T := φ.image_preimage T
  have hφt : φ '' (φ ⁻¹' t) = t := φ.image_preimage t
  have hT' : φ ⁻¹' T ∈ compactConvexBodies :=
    (affHomeo_mem_compactConvexBodies_iff _ e).mp (hφT.symm ▸ hT)
  have ht' : φ ⁻¹' t ∈ rhoConvexFamily (φ ⁻¹' T) ρ :=
    (affHomeo_mem_rhoConvexFamily_iff _ e).mp (hφt.symm ▸ hφT.symm ▸ ht)
  have hxT' : pt (-α) 0 ∈ interior (φ ⁻¹' T) := by
    have : φ (pt (-α) 0) ∈ φ '' interior (φ ⁻¹' T) := by
      rw [φ.image_interior, hφT, hx_eq]; exact hxT
    rcases this with ⟨p, hp, hpe⟩; exact φ.injective hpe ▸ hp
  have hx'_mem : pt (-α) 0 ∈ φ ⁻¹' t := by change φ (pt (-α) 0) ∈ t; rwa [hx_eq]
  have hy'_mem : pt α 0 ∈ φ ⁻¹' t := by change φ (pt α 0) ∈ t; rwa [hy_eq]
  rw [← hl_eq, ← hφt]
  exact Set.image_mono (bowArc_coord_subset hT' hρ (hα_def ▸ half_pos hxy_pos) (by linarith) ht'
    hx'_mem hy'_mem hxT' (fun p hp ↦ hlT (hl_eq ▸ ⟨p, hp, rfl⟩)))

end Papers.arxiv_2407_03016
