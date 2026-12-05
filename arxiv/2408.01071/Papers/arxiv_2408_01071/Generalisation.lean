module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina Kamber Hamzić, László Németh, Zenan Å
   abanac, "Generalisation of an IMO Geometry Problem", arXiv:2408.01071,
   https://arxiv.org/abs/2408.01071, DOI: https://doi.org/10.1017/mag.2025.10076. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RadicalAxis
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Papers.arxiv_2408_01071.CoordinateTheorem
public import Papers.arxiv_2408_01071.Parametrization

/-!
# Coordinate-Free Generalisation of the 1995 IMO Geometry Problem

Coordinate-free Euclidean generalisation and Section 2 special cases for Dina Kamber Hamzić,
László Németh, and Zenan Šabanac, *Generalisation of an IMO Geometry Problem* (*Math. Gaz.*
**109** (2025), 273–280; `arXiv:2408.01071`):

* **Section 1 — Symmetric affine frame reductions**: reduction of any two-dimensional Euclidean
  configuration with circles `k₁, k₂` centered on `ℓ`, diameter endpoints `A, C ∈ k₁ ∩ ℓ` and
  `B, D ∈ k₂ ∩ ℓ` ordered strictly as `A, B, C, D` or `A, C, B, D`, to the canonical coordinate
  frame centered at `(±a, 0)` (`symmetric_frame_reduction`).
* **Section 2 — Coordinate-free generalisation and special cases**:
  - `imo1995_generalisation`: existence of a fixed parallel target line `p' ∥ p` containing the
    unique intersection `Q = AM ∩ DN` for every `P ∈ p \ ℓ`, tangency criteria at `B` and `C`,
    strict variation of `Q` when `B, C ∉ p`, and fixed-line equivalence `p = k₁.radicalAxis k₂ ↔
    p' = p`.
  - `imo1995_generalisation_on_center_line`: case `P ∈ p ∩ ℓ \ {B, C}`, giving `M = A`, `N = D`,
    and parallel disjoint tangent lines at `A` and `D`.
  - `imo1995_generalisation_at_inner_endpoint_B`, `imo1995_generalisation_at_inner_endpoint_C`:
    constant intersection locus `A` (resp. `D`) when `B ∈ p` (resp. `C ∈ p`) with tangent line
    `p'`.
  - `imo1995_external_tangency_parallel`: external tangency `B = C` with `Sbtw ℝ A C D`,
    collinearity `{P, C, B, M, N}`, Thales right angles `∠ A M C = π / 2` and `∠ D N B = π / 2`,
    and parallel lines `AM ∥ DN`.

## Main declarations

* `Imo1995Generalisation.symmetric_frame_reduction`.
* `Imo1995Generalisation.imo1995_generalisation`.
* `Imo1995Generalisation.imo1995_generalisation_on_center_line`,
  `Imo1995Generalisation.imo1995_generalisation_at_inner_endpoint_B`,
  `Imo1995Generalisation.imo1995_generalisation_at_inner_endpoint_C`,
  `Imo1995Generalisation.imo1995_external_tangency_parallel`.

## Source correspondence

* `IMO_geometry_problem_generalization.tex`:
  - Section 1, *Generalisation of the 36th IMO Geometry Problem*: `imo1995_generalisation`.
  - Section 2, symmetric coordinate frame reduction: `symmetric_frame_reduction`.
  - Section 2, special cases (`q = 0`, `B ∈ p` or `C ∈ p`, external tangency `r₁ + r₂ = 2a`):
    `imo1995_generalisation_on_center_line`, `imo1995_generalisation_at_inner_endpoint_B`,
    `imo1995_generalisation_at_inner_endpoint_C`, `imo1995_external_tangency_parallel`.

## Formalization Notes

None.
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace Imo1995Generalisation

open EuclideanGeometry

/-! ### Section 1: Affine Frame Reductions and Transport Helpers -/

section Helpers

private theorem affineSubspace_nonempty_of_finrank_eq_one {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [AddTorsor V P] {L : AffineSubspace ℝ P} (hL : Module.finrank ℝ L.direction = 1) :
    (L : Set P).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h
  rw [h, AffineSubspace.direction_bot, finrank_bot] at hL
  norm_num at hL

private theorem finrank_affineSpan_pair_eq_one' {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {x y : P} (hxy : x ≠ y) :
    Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_rev, finrank_span_singleton (vsub_ne_zero.mpr hxy.symm)]

private theorem map_span_pair_aie {V₁ P₁ V₂ P₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P₁ ≃ᵃⁱ[ℝ] P₂)
    (a b : P₁) :
    (line[ℝ, a, b]).map e.toAffineMap = line[ℝ, e a, e b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

private theorem mem_map_aie_iff {V₁ P₁ V₂ P₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P₁ ≃ᵃⁱ[ℝ] P₂)
    (x : P₁) (L : AffineSubspace ℝ P₁) :
    e x ∈ L.map e.toAffineMap ↔ x ∈ L :=
  AffineSubspace.mem_map_iff_mem_of_injective e.toAffineEquiv.injective

private theorem mem_map_span_pair {V₁ P₁ V₂ P₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P₁ ≃ᵃⁱ[ℝ] P₂)
    {x y q : P₁} {x' y' : P₂} (hx : e x = x') (hy : e y = y') (hq : q ∈ line[ℝ, x, y]) :
    e q ∈ line[ℝ, x', y'] := by
  rw [← hx, ← hy, ← map_span_pair_aie]
  exact AffineSubspace.mem_map.mpr ⟨q, hq, rfl⟩

private theorem affineSpan_pair_eq_line {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {L : AffineSubspace ℝ P} (hL : Module.finrank ℝ L.direction = 1) {x y : P} (hx : x ∈ L)
    (hy : y ∈ L) (hxy : x ≠ y) :
    line[ℝ, x, y] = L := by
  have : FiniteDimensional ℝ L.direction := Module.finite_of_finrank_eq_succ hL
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.2 (Set.pair_subset hx hy)
  have hdir : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
      ((finrank_affineSpan_pair_eq_one' hxy).trans hL.symm)
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨x, left_mem_affineSpan_pair ℝ x y⟩ hle

private theorem isDiameter_of_mem_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {s : Sphere P}
    {ℓ : AffineSubspace ℝ P} (hℓ : Module.finrank ℝ ℓ.direction = 1) (hc : s.center ∈ ℓ)
    {p q : P} (hp : p ∈ s) (hq : q ∈ s) (hpℓ : p ∈ ℓ) (hqℓ : q ∈ ℓ) (hpq : p ≠ q) :
    s.IsDiameter p q := by
  rw [← Sphere.center_mem_affineSpan_pair_iff_isDiameter hp hq,
    affineSpan_pair_eq_line hℓ hpℓ hqℓ hpq]
  exact hc

private theorem affine_lt_of_sbtw {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (f : P →ᵃ[ℝ] ℝ) {x y z : P} (h : Sbtw ℝ x y z) (hxz : f x < f z) :
    f x < f y ∧ f y < f z := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem affine_lt_right_of_sbtw_lt_left {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (f : P →ᵃ[ℝ] ℝ) {x y z : P} (h : Sbtw ℝ x y z) (hxy : f x < f y) :
    f y < f z := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul] at hxy ⊢
  nlinarith

private theorem affine_lt_left_of_sbtw_lt_right {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (f : P →ᵃ[ℝ] ℝ) {x y z : P} (h : Sbtw ℝ x y z) (hyz : f y < f z) :
    f x < f y := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul] at hyz ⊢
  nlinarith

private theorem coord0_lt_of_sbtw {x y z : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ x y z)
    (hxz : x 0 < z 0) :
    x 0 < y 0 ∧ y 0 < z 0 := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem coord0_lt_right_of_sbtw {x y z : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ x y z)
    (hxy : x 0 < y 0) :
    y 0 < z 0 := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxy ⊢
  nlinarith

private theorem coord0_lt_left_of_sbtw {x y z : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ x y z)
    (hyz : y 0 < z 0) :
    x 0 < y 0 := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hyz ⊢
  nlinarith

private theorem coord_zero_chain_abcd {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hABC : Sbtw ℝ A B C) (hBCD : Sbtw ℝ B C D) (hAC : A 0 < C 0) :
    A 0 < B 0 ∧ B 0 < C 0 ∧ C 0 < D 0 := by
  have h1 := coord0_lt_of_sbtw hABC hAC
  exact ⟨h1.1, h1.2, coord0_lt_right_of_sbtw hBCD h1.2⟩

private theorem coord_zero_chain_acbd {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hACB : Sbtw ℝ A C B) (hCBD : Sbtw ℝ C B D) (hAC : A 0 < C 0) :
    A 0 < C 0 ∧ C 0 < B 0 ∧ B 0 < D 0 := by
  have hCB := coord0_lt_right_of_sbtw hACB hAC
  exact ⟨hAC, hCB, coord0_lt_right_of_sbtw hCBD hCB⟩

private theorem center_ne_of_isDiameter_of_order {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {k₁ k₂ : Sphere P} {A B C D : P}
    (hd₁ : k₁.IsDiameter A C) (hd₂ : k₂.IsDiameter B D)
    (horder : (Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D)) :
    k₁.center ≠ k₂.center ∧ 0 < k₁.radius ∧ 0 < k₂.radius := by
  have hAC : A ≠ C := by
    rcases horder with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.left_ne_right; exact h1.left_ne]
  have hBD : B ≠ D := by
    rcases horder with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2.left_ne_right; exact h2.ne_right]
  have hr₁ : 0 < k₁.radius := hd₁.left_ne_right_iff_radius_pos.mp hAC
  have hr₂ : 0 < k₂.radius := hd₂.left_ne_right_iff_radius_pos.mp hBD
  let f : P →ᵃ[ℝ] ℝ :=
    { toFun := fun q ↦ ⟪C -ᵥ A, q -ᵥ A⟫
      linear :=
        { toFun := fun v ↦ ⟪C -ᵥ A, v⟫
          map_add' := fun x y ↦ inner_add_right _ _ _
          map_smul' := fun c x ↦ real_inner_smul_right _ _ _ }
      map_vadd' := fun p v ↦ by simp [vadd_vsub_assoc, inner_add_right] }
  have hfa : f A = 0 := by simp [f]
  have hfc : 0 < f C := by
    change 0 < ⟪C -ᵥ A, C -ᵥ A⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hAC.symm))
  have hfac : f A < f C := hfa ▸ hfc
  have hmid : f k₁.center < f k₂.center := by
    rw [← hd₁.midpoint_eq_center, ← hd₂.midpoint_eq_center, f.map_midpoint, f.map_midpoint,
      midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, smul_eq_mul]
    rcases horder with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hab, hbc⟩ := affine_lt_of_sbtw f h1 hfac
      have hcd := affine_lt_right_of_sbtw_lt_left f h2 hbc
      linarith
    · have hcb := affine_lt_right_of_sbtw_lt_left f h1 hfac
      have hbd := affine_lt_right_of_sbtw_lt_left f h2 hcb
      linarith
  exact ⟨fun h ↦ hmid.ne (congrArg f h), hr₁, hr₂⟩

private theorem parallel_map_affineEquiv_iff {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁]
    [Module ℝ V₁] [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[ℝ] P₂) (L₁ L₂ : AffineSubspace ℝ P₁) :
    L₁.map e.toAffineMap ∥ L₂.map e.toAffineMap ↔ L₁ ∥ L₂ := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
    AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
    AffineSubspace.map_direction, AffineSubspace.map_direction]
  have hinj : Function.Injective e.toAffineMap.linear := e.linear.injective
  have hdir : Submodule.map e.toAffineMap.linear L₁.direction =
      Submodule.map e.toAffineMap.linear L₂.direction ↔ L₁.direction = L₂.direction :=
    (Submodule.map_injective_of_injective hinj).eq_iff
  have hbot₁ : L₁.map e.toAffineMap = ⊥ ↔ L₁ = ⊥ := AffineSubspace.map_eq_bot_iff _
  have hbot₂ : L₂.map e.toAffineMap = ⊥ ↔ L₂ = ⊥ := AffineSubspace.map_eq_bot_iff _
  rw [hdir, hbot₁, hbot₂]

private theorem isTangentAt_map_affineIsometryEquiv_iff {V₁ P₁ V₂ P₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (e : P₁ ≃ᵃⁱ[ℝ] P₂) (s : Sphere P₁) (q : P₁) (L : AffineSubspace ℝ P₁) :
    (⟨e s.center, s.radius⟩ : Sphere P₂).IsTangentAt (e q) (L.map e.toAffineMap) ↔
      s.IsTangentAt q L := by
  have heq_mem : e q ∈ (⟨e s.center, s.radius⟩ : Sphere P₂) ↔ q ∈ s := by
    rw [mem_sphere, mem_sphere, e.dist_map]
  have heq_sp : e q ∈ L.map e.toAffineMap ↔ q ∈ L := mem_map_aie_iff e q L
  constructor
  · rintro ⟨hq1, hq2, hq3⟩
    refine ⟨heq_mem.mp hq1, heq_sp.mp hq2, fun x hx ↦ ?_⟩
    have hx' := Sphere.mem_orthRadius_iff_inner_left.mp
      (hq3 (AffineSubspace.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [Sphere.mem_orthRadius_iff_inner_left]
    change ⟪e x -ᵥ e q, e q -ᵥ e s.center⟫ = 0 at hx'
    rw [← e.map_vsub x q, ← e.map_vsub q s.center,
      e.linearIsometryEquiv.inner_map_map] at hx'
    exact hx'
  · rintro ⟨hq1, hq2, hq3⟩
    refine ⟨heq_mem.mpr hq1, heq_sp.mpr hq2, fun y hy ↦ ?_⟩
    rcases AffineSubspace.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [Sphere.mem_orthRadius_iff_inner_left]
    have hx' := Sphere.mem_orthRadius_iff_inner_left.mp (hq3 hx)
    change ⟪e x -ᵥ e q, e q -ᵥ e s.center⟫ = 0
    rw [← e.map_vsub x q, ← e.map_vsub q s.center, e.linearIsometryEquiv.inner_map_map]
    exact hx'

private theorem collinear_image_affineIsometryEquiv_iff {V₁ P₁ V₂ P₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (e : P₁ ≃ᵃⁱ[ℝ] P₂) (s : Set P₁) :
    Collinear ℝ (e '' s) ↔ Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd, collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, h⟩
    refine ⟨e.symm p₀, e.symm.linearIsometryEquiv v, fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := h (e p) ⟨p, hp, rfl⟩
    refine ⟨r, ?_⟩
    have hinv := congrArg e.symm hr
    rw [e.symm_apply_apply, e.symm.map_vadd, map_smul] at hinv
    exact hinv
  · rintro ⟨p₀, v, h⟩
    refine ⟨e p₀, e.linearIsometryEquiv v, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := h p hp
    refine ⟨r, ?_⟩
    have himg := congrArg e hr
    rw [e.map_vadd, map_smul] at himg
    exact himg

private theorem finrank_direction_map_affineIsometryEquiv {V₁ P₁ V₂ P₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (e : P₁ ≃ᵃⁱ[ℝ] P₂) (L : AffineSubspace ℝ P₁) :
    Module.finrank ℝ (L.map e.toAffineMap).direction = Module.finrank ℝ L.direction := by
  rw [AffineSubspace.map_direction]
  exact ((e.toAffineEquiv.linear.submoduleMap L.direction).finrank_eq).symm

private theorem map_secondInter_eq {V₁ P₁ V₂ P₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (e : P₁ ≃ᵃⁱ[ℝ] P₂)
    {s₁ : Sphere P₁} {s₂ : Sphere P₂} (hs : (⟨e s₁.center, s₁.radius⟩ : Sphere P₂) = s₂)
    {a b : P₁} {a' b' : P₂} (ha : e a = a') (hb : e b = b') :
    e (s₁.secondInter a (b -ᵥ a)) = s₂.secondInter a' (b' -ᵥ a') := by
  have hmap := (Sphere.secondInter_map s₁ a (b -ᵥ a) e.toAffineIsometry).symm
  have hvec : e.toAffineIsometry.linearIsometry (b -ᵥ a) = b' -ᵥ a' := by
    change e.linearIsometryEquiv (b -ᵥ a) = b' -ᵥ a'
    rw [e.map_vsub, ha, hb]
  have hs' : (⟨e.toAffineIsometry s₁.center, s₁.radius⟩ : Sphere P₂) = s₂ := hs
  change e.toAffineIsometry (s₁.secondInter a (b -ᵥ a)) = s₂.secondInter a' (b' -ᵥ a')
  rw [hmap, hs', hvec]
  change s₂.secondInter (e a) (b' -ᵥ a') = _
  rw [ha]

private theorem center_line_mem_iff_coord1_eq_zero {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {k₁ k₂ : Sphere P} {ℓ : AffineSubspace ℝ P} (hℓ_dim : Module.finrank ℝ ℓ.direction = 1)
    (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ) (hcc : k₁.center ≠ k₂.center)
    {a : ℝ} (ha_pos : 0 < a) (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (he₁ : e k₁.center = WithLp.toLp 2 ![-a, 0])
    (he₂ : e k₂.center = WithLp.toLp 2 ![a, 0]) (z : P) :
    z ∈ ℓ ↔ (e z) 1 = 0 := by
  have hℓ_eq : line[ℝ, k₁.center, k₂.center] = ℓ := affineSpan_pair_eq_line hℓ_dim hc₁ hc₂ hcc
  rw [← hℓ_eq]
  constructor
  · intro hz
    have hez : e z ∈ line[ℝ, WithLp.toLp 2 ![-a, 0], WithLp.toLp 2 ![a, 0]] :=
      mem_map_span_pair e he₁ he₂ hz
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hez with ⟨t, ht⟩
    rw [← ht]
    simp [AffineMap.lineMap_apply_module]
  · intro hz1
    let t : ℝ := ((e z) 0 + a) / (2 * a)
    have hline : AffineMap.lineMap (WithLp.toLp 2 ![-a, 0]) (WithLp.toLp 2 ![a, 0]) t = e z := by
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, t]
        field_simp [ha_pos.ne']
        ring
      · simp [AffineMap.lineMap_apply_module, hz1]
    have hez : e z ∈ line[ℝ, e k₁.center, e k₂.center] := by
      rw [he₁, he₂, ← hline]
      exact AffineMap.lineMap_mem_affineSpan_pair t _ _
    rw [← map_span_pair_aie e, mem_map_aie_iff e] at hez
    exact hez

private theorem verticalLine_map_of_perp {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {k₁ k₂ : Sphere P} {ℓ : AffineSubspace ℝ P} (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ)
    {a : ℝ} (ha_pos : 0 < a) (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (he₁ : e k₁.center = WithLp.toLp 2 ![-a, 0]) (he₂ : e k₂.center = WithLp.toLp 2 ![a, 0])
    {p : AffineSubspace ℝ P} (hp_dim : Module.finrank ℝ p.direction = 1)
    (hp_perp : p.direction ⟂ ℓ.direction) :
    ∃ xₚ : ℝ, p.map e.toAffineMap = verticalLine xₚ := by
  obtain ⟨q₀, hq₀⟩ := affineSubspace_nonempty_of_finrank_eq_one hp_dim
  refine ⟨(e q₀) 0, ?_⟩
  have hmem_e : e q₀ ∈ p.map e.toAffineMap := AffineSubspace.mem_map.mpr ⟨q₀, hq₀, rfl⟩
  have hmem_v : e q₀ ∈ verticalLine ((e q₀) 0) := mem_verticalLine_iff.mpr rfl
  have hdir_le : (p.map e.toAffineMap).direction ≤ (verticalLine ((e q₀) 0)).direction := by
    intro v hv
    rw [AffineSubspace.map_direction, Submodule.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    have hcd_mem : k₂.center -ᵥ k₁.center ∈ ℓ.direction :=
      AffineSubspace.vsub_mem_direction hc₂ hc₁
    have horth : ⟪u, k₂.center -ᵥ k₁.center⟫ = 0 :=
      Submodule.isOrtho_iff_inner_eq.mp hp_perp u hu _ hcd_mem
    have horth_e : ⟪e.linearIsometryEquiv u, e k₂.center -ᵥ e k₁.center⟫ = 0 := by
      rw [← e.map_vsub, e.linearIsometryEquiv.inner_map_map, horth]
    rw [he₁, he₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at horth_e
    simp only [star_trivial, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero] at horth_e
    have hv0 : (e.linearIsometryEquiv u) 0 = 0 := by
      have h2a : (2 * a) * (e.linearIsometryEquiv u) 0 = 0 := by linarith
      rcases mul_eq_zero.mp h2a with h0 | hu0
      · exfalso; linarith
      · exact hu0
    rw [direction_verticalLine, Submodule.mem_span_singleton]
    refine ⟨(e.linearIsometryEquiv u) 1, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, by simp⟩)⟩
    change (e.linearIsometryEquiv u) 1 * (0 : ℝ) = (e.toAffineMap.linear u) 0
    have hlin : (e.toAffineMap.linear u) 0 = (e.linearIsometryEquiv u) 0 := rfl
    rw [mul_zero, hlin, hv0]
  have hdir_eq : (p.map e.toAffineMap).direction = (verticalLine ((e q₀) 0)).direction := by
    have : FiniteDimensional ℝ (verticalLine ((e q₀) 0)).direction :=
      Module.finite_of_finrank_eq_succ (finrank_direction_verticalLine ((e q₀) 0))
    exact Submodule.eq_of_le_of_finrank_eq hdir_le
      ((finrank_direction_map_affineIsometryEquiv e p).trans
        (hp_dim.trans (finrank_direction_verticalLine ((e q₀) 0)).symm))
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨e q₀, hmem_e, hmem_v⟩

private theorem coord0_sq_of_mem_sphere {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {s : Sphere P} {z : P} {c : ℝ}
    (hs : e s.center = WithLp.toLp 2 ![c, 0]) (hz : z ∈ s) (hzy : (e z) 1 = 0)
    (hr : 0 ≤ s.radius) :
    ((e z) 0 - c) ^ 2 = s.radius ^ 2 := by
  have hd : dist (e z) (WithLp.toLp 2 ![c, 0]) = s.radius := by
    rw [← hs, e.dist_map]
    exact mem_sphere.mp hz
  rw [← sq_eq_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq] at hd
  simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs, hzy] using hd

private theorem diameter_endpoints_coord0_of_lt {x₁ x₂ c r : ℝ} (hr : 0 ≤ r)
    (h₁ : (x₁ - c) ^ 2 = r ^ 2) (h₂ : (x₂ - c) ^ 2 = r ^ 2) (hlt : x₁ < x₂) :
    x₁ = c - r ∧ x₂ = c + r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with ha | ha <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with hb | hb <;>
  exact ⟨by linarith, by linarith⟩

private theorem coord0_midpoint_sum {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {s : Sphere P}
    {p q : P} {c : ℝ} (hd : s.IsDiameter p q) (hc : e s.center = WithLp.toLp 2 ![c, 0]) :
    (e p) 0 + (e q) 0 = 2 * c := by
  have hm := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    ((e.toAffineEquiv.map_midpoint p q).symm.trans (congrArg e hd.midpoint_eq_center |>.trans hc))
  simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
    Matrix.cons_val_zero] at hm
  change 2⁻¹ * ((e p) 0 + (e q) 0) = c at hm
  linarith

/-- Symmetric affine frame reduction: maps any two-dimensional Euclidean configuration `(k₁, k₂, ℓ,
A, B, C, D)` with diameter endpoints ordered `A, B, C, D` or `A, C, B, D` along `ℓ` by an affine
isometry equivalence `e` into the symmetric coordinate frame `leftCircle a r₁` and
`rightCircle a r₂` centered at `(±a, 0)` on the `x`-axis. -/
theorem symmetric_frame_reduction {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ : AffineSubspace ℝ P} (hℓ_dim : Module.finrank ℝ ℓ.direction = 1)
    (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ) {A B C D : P} (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁)
    (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂) (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (horder : (Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D)) :
    let r₁ := k₁.radius
    let r₂ := k₂.radius
    let a := dist k₁.center k₂.center / 2
    0 < a ∧ 0 < r₁ ∧ 0 < r₂ ∧
      r₁ + r₂ - 2 * a ≠ 0 ∧ 0 < r₁ + r₂ + 2 * a ∧
      ∃ e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        (⟨e k₁.center, k₁.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = leftCircle a r₁ ∧
        (⟨e k₂.center, k₂.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = rightCircle a r₂ ∧
        e A = ptA a r₁ ∧ e C = ptC a r₁ ∧ e B = ptB a r₂ ∧ e D = ptD a r₂ ∧
        (∀ z, z ∈ ℓ ↔ (e z) 1 = 0) ∧
        (∀ p : AffineSubspace ℝ P,
          Module.finrank ℝ p.direction = 1 → p.direction ⟂ ℓ.direction →
          ∃ xₚ : ℝ, p.map e.toAffineMap = verticalLine xₚ) := by
  have hAC : A ≠ C := by
    rcases horder with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.left_ne_right; exact h1.left_ne]
  have hBD : B ≠ D := by
    rcases horder with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2.left_ne_right; exact h2.ne_right]
  have hd₁ : k₁.IsDiameter A C := isDiameter_of_mem_line hℓ_dim hc₁ hA₁ hC₁ hAℓ hCℓ hAC
  have hd₂ : k₂.IsDiameter B D := isDiameter_of_mem_line hℓ_dim hc₂ hB₂ hD₂ hBℓ hDℓ hBD
  obtain ⟨hcc, hr₁_pos, hr₂_pos⟩ := center_ne_of_isDiameter_of_order hd₁ hd₂ horder
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  have ha_pos : 0 < a := div_pos (dist_pos.mpr hcc) two_pos
  obtain ⟨e, he₁, he₂⟩ := exists_affineIsometryEquiv_centers_symm_xAxis V hcc
  change e k₁.center = WithLp.toLp 2 ![-a, 0] at he₁
  change e k₂.center = WithLp.toLp 2 ![a, 0] at he₂
  have hmem_ℓ : ∀ z : P, z ∈ ℓ ↔ (e z) 1 = 0 :=
    center_line_mem_iff_coord1_eq_zero hℓ_dim hc₁ hc₂ hcc ha_pos e he₁ he₂
  have hA_y : (e A) 1 = 0 := (hmem_ℓ A).mp hAℓ
  have hC_y : (e C) 1 = 0 := (hmem_ℓ C).mp hCℓ
  have hB_y : (e B) 1 = 0 := (hmem_ℓ B).mp hBℓ
  have hD_y : (e D) 1 = 0 := (hmem_ℓ D).mp hDℓ
  have hA_x_sq : ((e A) 0 - (-a)) ^ 2 = r₁ ^ 2 :=
    coord0_sq_of_mem_sphere e he₁ hA₁ hA_y hr₁_pos.le
  have hC_x_sq : ((e C) 0 - (-a)) ^ 2 = r₁ ^ 2 :=
    coord0_sq_of_mem_sphere e he₁ hC₁ hC_y hr₁_pos.le
  have hB_x_sq : ((e B) 0 - a) ^ 2 = r₂ ^ 2 := coord0_sq_of_mem_sphere e he₂ hB₂ hB_y hr₂_pos.le
  have hD_x_sq : ((e D) 0 - a) ^ 2 = r₂ ^ 2 := coord0_sq_of_mem_sphere e he₂ hD₂ hD_y hr₂_pos.le
  have hinj : Function.Injective e.toAffineMap := e.injective
  have he_ord : (Sbtw ℝ (e A) (e B) (e C) ∧ Sbtw ℝ (e B) (e C) (e D)) ∨
      (Sbtw ℝ (e A) (e C) (e B) ∧ Sbtw ℝ (e C) (e B) (e D)) := by
    change (Sbtw ℝ (e.toAffineMap A) (e.toAffineMap B) (e.toAffineMap C) ∧
        Sbtw ℝ (e.toAffineMap B) (e.toAffineMap C) (e.toAffineMap D)) ∨
      (Sbtw ℝ (e.toAffineMap A) (e.toAffineMap C) (e.toAffineMap B) ∧
        Sbtw ℝ (e.toAffineMap C) (e.toAffineMap B) (e.toAffineMap D))
    simpa only [hinj.sbtw_map_iff] using horder
  have hAC_lt : (e A) 0 < (e C) 0 := by
    have hne : (e A) 0 ≠ (e C) 0 := fun h ↦ hAC (e.injective
      (PiLp.ext (Fin.forall_fin_two.mpr ⟨h, hA_y.trans hC_y.symm⟩)))
    by_contra hcon
    push Not at hcon
    have hCA_lt : (e C) 0 < (e A) 0 := lt_of_le_of_ne hcon hne.symm
    have hm1 : (e A) 0 + (e C) 0 = 2 * (-a) := coord0_midpoint_sum e hd₁ he₁
    have hm2 : (e B) 0 + (e D) 0 = 2 * a := coord0_midpoint_sum e hd₂ he₂
    rcases he_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := coord0_lt_of_sbtw h1.symm hCA_lt
      have hDC := coord0_lt_left_of_sbtw h2.symm h1'.1
      linarith
    · have hBC := coord0_lt_left_of_sbtw h1.symm hCA_lt
      have hDB := coord0_lt_left_of_sbtw h2.symm hBC
      linarith
  have hBD_lt : (e B) 0 < (e D) 0 := by
    rcases he_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hch := coord_zero_chain_abcd h1 h2 hAC_lt
      exact hch.2.1.trans hch.2.2
    · exact (coord_zero_chain_acbd h1 h2 hAC_lt).2.2
  obtain ⟨hA_x, hC_x⟩ := diameter_endpoints_coord0_of_lt hr₁_pos.le hA_x_sq hC_x_sq hAC_lt
  obtain ⟨hB_x, hD_x⟩ := diameter_endpoints_coord0_of_lt hr₂_pos.le hB_x_sq hD_x_sq hBD_lt
  have heA : e A = ptA a r₁ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptA_def, hA_x], by simp [ptA_def, hA_y]⟩)
  have heC : e C = ptC a r₁ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptC_def, hC_x], by simp [ptC_def, hC_y]⟩)
  have heB : e B = ptB a r₂ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptB_def, hB_x], by simp [ptB_def, hB_y]⟩)
  have heD : e D = ptD a r₂ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptD_def, hD_x], by simp [ptD_def, hD_y]⟩)
  have hdiff_ne : r₁ + r₂ - 2 * a ≠ 0 := by
    rcases he_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hch := coord_zero_chain_abcd h1 h2 hAC_lt
      rw [heA, heB, heC, heD, ptA_def, ptB_def, ptC_def, ptD_def] at hch
      simp only [Matrix.cons_val_zero] at hch
      have hord := order_ABCD_iff.mp hch
      linarith
    · have hch := coord_zero_chain_acbd h1 h2 hAC_lt
      rw [heA, heB, heC, heD, ptA_def, ptB_def, ptC_def, ptD_def] at hch
      simp only [Matrix.cons_val_zero] at hch
      have hord := order_ACBD_iff.mp hch
      linarith
  have hk₁ : (⟨e k₁.center, k₁.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = leftCircle a r₁ := by
    rw [leftCircle_def, he₁]
  have hk₂ : (⟨e k₂.center, k₂.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = rightCircle a r₂ := by
    rw [rightCircle_def, he₂]
  refine ⟨ha_pos, hr₁_pos, hr₂_pos, hdiff_ne, by linarith, e, hk₁, hk₂, heA, heC, heB, heD,
    hmem_ℓ, fun p hp_dim hp_perp ↦ verticalLine_map_of_perp hc₁ hc₂ ha_pos e he₁ he₂ hp_dim hp_perp⟩

private theorem isExtTangent_frame_reduction {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ : AffineSubspace ℝ P} (hℓ_dim : Module.finrank ℝ ℓ.direction = 1)
    (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ) {A B C D : P} (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁)
    (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂) (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (hBC : B = C) (hACD : Sbtw ℝ A C D) :
    let r₁ := k₁.radius
    let r₂ := k₂.radius
    let a := dist k₁.center k₂.center / 2
    0 < a ∧ 0 < r₁ ∧ 0 < r₂ ∧ r₁ + r₂ = 2 * a ∧
      ∃ e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        (⟨e k₁.center, k₁.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = leftCircle a r₁ ∧
        (⟨e k₂.center, k₂.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = rightCircle a r₂ ∧
        e A = ptA a r₁ ∧ e C = ptC a r₁ ∧ e B = ptB a r₂ ∧ e D = ptD a r₂ ∧
        (∀ z, z ∈ ℓ ↔ (e z) 1 = 0) := by
  have hAC : A ≠ C := hACD.left_ne
  have hCD : C ≠ D := hACD.ne_right
  have hBD : B ≠ D := hBC ▸ hCD
  have hd₁ : k₁.IsDiameter A C := isDiameter_of_mem_line hℓ_dim hc₁ hA₁ hC₁ hAℓ hCℓ hAC
  have hd₂ : k₂.IsDiameter B D := isDiameter_of_mem_line hℓ_dim hc₂ hB₂ hD₂ hBℓ hDℓ hBD
  have hr₁_pos : 0 < k₁.radius := hd₁.left_ne_right_iff_radius_pos.mp hAC
  have hr₂_pos : 0 < k₂.radius := hd₂.left_ne_right_iff_radius_pos.mp hBD
  let f : P →ᵃ[ℝ] ℝ :=
    { toFun := fun q ↦ ⟪C -ᵥ A, q -ᵥ A⟫
      linear :=
        { toFun := fun v ↦ ⟪C -ᵥ A, v⟫
          map_add' := fun x y ↦ inner_add_right _ _ _
          map_smul' := fun c x ↦ real_inner_smul_right _ _ _ }
      map_vadd' := fun p v ↦ by simp [vadd_vsub_assoc, inner_add_right] }
  have hfac : f A < f C := by
    have hfa : f A = 0 := by simp [f]
    have hfc : 0 < f C := by
      change 0 < ⟪C -ᵥ A, C -ᵥ A⟫
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hAC.symm))
    exact hfa ▸ hfc
  have hfcd : f C < f D := affine_lt_right_of_sbtw_lt_left f hACD hfac
  have hmid : f k₁.center < f k₂.center := by
    rw [← hd₁.midpoint_eq_center, ← hd₂.midpoint_eq_center, f.map_midpoint, f.map_midpoint,
      midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, smul_eq_mul, hBC]
    linarith
  have hcc : k₁.center ≠ k₂.center := fun h ↦ hmid.ne (congrArg f h)
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  have ha_pos : 0 < a := div_pos (dist_pos.mpr hcc) two_pos
  obtain ⟨e, he₁, he₂⟩ := exists_affineIsometryEquiv_centers_symm_xAxis V hcc
  change e k₁.center = WithLp.toLp 2 ![-a, 0] at he₁
  change e k₂.center = WithLp.toLp 2 ![a, 0] at he₂
  have hmem_ℓ : ∀ z : P, z ∈ ℓ ↔ (e z) 1 = 0 :=
    center_line_mem_iff_coord1_eq_zero hℓ_dim hc₁ hc₂ hcc ha_pos e he₁ he₂
  have hA_y : (e A) 1 = 0 := (hmem_ℓ A).mp hAℓ
  have hC_y : (e C) 1 = 0 := (hmem_ℓ C).mp hCℓ
  have hB_y : (e B) 1 = 0 := (hmem_ℓ B).mp hBℓ
  have hD_y : (e D) 1 = 0 := (hmem_ℓ D).mp hDℓ
  have hA_x_sq : ((e A) 0 - (-a)) ^ 2 = r₁ ^ 2 :=
    coord0_sq_of_mem_sphere e he₁ hA₁ hA_y hr₁_pos.le
  have hC_x_sq : ((e C) 0 - (-a)) ^ 2 = r₁ ^ 2 :=
    coord0_sq_of_mem_sphere e he₁ hC₁ hC_y hr₁_pos.le
  have hB_x_sq : ((e B) 0 - a) ^ 2 = r₂ ^ 2 := coord0_sq_of_mem_sphere e he₂ hB₂ hB_y hr₂_pos.le
  have hD_x_sq : ((e D) 0 - a) ^ 2 = r₂ ^ 2 := coord0_sq_of_mem_sphere e he₂ hD₂ hD_y hr₂_pos.le
  have hinj : Function.Injective e.toAffineMap := e.injective
  have he_ACD : Sbtw ℝ (e A) (e C) (e D) := by
    change Sbtw ℝ (e.toAffineMap A) (e.toAffineMap C) (e.toAffineMap D)
    rwa [hinj.sbtw_map_iff]
  have hBC0 : (e B) 0 = (e C) 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (congrArg e hBC)
  have hAC_lt : (e A) 0 < (e C) 0 := by
    have hne : (e A) 0 ≠ (e C) 0 := fun h ↦ hAC (e.injective
      (PiLp.ext (Fin.forall_fin_two.mpr ⟨h, hA_y.trans hC_y.symm⟩)))
    by_contra hcon
    push Not at hcon
    have hCA_lt : (e C) 0 < (e A) 0 := lt_of_le_of_ne hcon hne.symm
    have hDC_lt := coord0_lt_left_of_sbtw he_ACD.symm hCA_lt
    have hm1 : (e A) 0 + (e C) 0 = 2 * (-a) := coord0_midpoint_sum e hd₁ he₁
    have hm2 : (e B) 0 + (e D) 0 = 2 * a := coord0_midpoint_sum e hd₂ he₂
    linarith
  have hCD_lt : (e C) 0 < (e D) 0 := coord0_lt_right_of_sbtw he_ACD hAC_lt
  have hBD_lt : (e B) 0 < (e D) 0 := by rwa [hBC]
  obtain ⟨hA_x, hC_x⟩ := diameter_endpoints_coord0_of_lt hr₁_pos.le hA_x_sq hC_x_sq hAC_lt
  obtain ⟨hB_x, hD_x⟩ := diameter_endpoints_coord0_of_lt hr₂_pos.le hB_x_sq hD_x_sq hBD_lt
  have htan : r₁ + r₂ = 2 * a := by linarith
  have heA : e A = ptA a r₁ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptA_def, hA_x], by simp [ptA_def, hA_y]⟩)
  have heC : e C = ptC a r₁ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptC_def, hC_x], by simp [ptC_def, hC_y]⟩)
  have heB : e B = ptB a r₂ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptB_def, hB_x], by simp [ptB_def, hB_y]⟩)
  have heD : e D = ptD a r₂ :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [ptD_def, hD_x], by simp [ptD_def, hD_y]⟩)
  have hk₁ : (⟨e k₁.center, k₁.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = leftCircle a r₁ := by
    rw [leftCircle_def, he₁]
  have hk₂ : (⟨e k₂.center, k₂.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = rightCircle a r₂ := by
    rw [rightCircle_def, he₂]
  exact ⟨ha_pos, hr₁_pos, hr₂_pos, htan, e, hk₁, hk₂, heA, heC, heB, heD, hmem_ℓ⟩

private theorem generalisation_frame_with_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ p : AffineSubspace ℝ P} {A B C D : P}
    (hℓ_dim : Module.finrank ℝ ℓ.direction = 1) (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ)
    (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁) (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂)
    (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (horder : (Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D))
    (hp_dim : Module.finrank ℝ p.direction = 1) (hp_perp : p.direction ⟂ ℓ.direction) :
    let r₁ := k₁.radius
    let r₂ := k₂.radius
    let a := dist k₁.center k₂.center / 2
    0 < a ∧ 0 < r₁ ∧ 0 < r₂ ∧ r₁ + r₂ - 2 * a ≠ 0 ∧ 0 < r₁ + r₂ + 2 * a ∧
      ∃ (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (xₚ : ℝ),
        (⟨e k₁.center, k₁.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = leftCircle a r₁ ∧
        (⟨e k₂.center, k₂.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) = rightCircle a r₂ ∧
        e A = ptA a r₁ ∧ e C = ptC a r₁ ∧ e B = ptB a r₂ ∧ e D = ptD a r₂ ∧
        (∀ z, z ∈ ℓ ↔ (e z) 1 = 0) ∧
        p.map e.toAffineMap = verticalLine xₚ := by
  obtain ⟨ha_pos, hr₁_pos, hr₂_pos, hd, hsum, e, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff, hp_map⟩ :=
    symmetric_frame_reduction hℓ_dim hc₁ hc₂ hA₁ hC₁ hB₂ hD₂ hAℓ hCℓ hBℓ hDℓ horder
  obtain ⟨xₚ, hp_eq⟩ := hp_map p hp_dim hp_perp
  exact ⟨ha_pos, hr₁_pos, hr₂_pos, hd, hsum, e, xₚ, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff, hp_eq⟩

private theorem pullback_verticalLine_props {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {p : AffineSubspace ℝ P} {xₚ : ℝ}
    (hp_eq : p.map e.toAffineMap = verticalLine xₚ) (x' : ℝ) :
    let p' : AffineSubspace ℝ P := (verticalLine x').map e.symm.toAffineMap
    p'.map e.toAffineMap = verticalLine x' ∧ p' ∥ p ∧ Module.finrank ℝ p'.direction = 1 := by
  let p' : AffineSubspace ℝ P := (verticalLine x').map e.symm.toAffineMap
  have hp'_map : p'.map e.toAffineMap = verticalLine x' := by
    rw [AffineSubspace.map_map]
    convert AffineSubspace.map_id _
    exact AffineMap.ext fun z ↦ e.apply_symm_apply z
  have hp'_par : p' ∥ p := by
    rw [← parallel_map_affineEquiv_iff e.toAffineEquiv p' p, hp'_map, hp_eq]
    exact verticalLine_parallel _ _
  have hp'_dim : Module.finrank ℝ p'.direction = 1 := by
    rw [← finrank_direction_map_affineIsometryEquiv e p', hp'_map]
    exact finrank_direction_verticalLine _
  exact ⟨hp'_map, hp'_par, hp'_dim⟩

private theorem coords_of_mem_verticalLine {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {p : AffineSubspace ℝ P} {xₚ : ℝ}
    (hp_eq : p.map e.toAffineMap = verticalLine xₚ) {Ppt : P} (hPp : Ppt ∈ p) :
    e Ppt = WithLp.toLp 2 ![xₚ, (e Ppt) 1] := by
  have hx : (e Ppt) 0 = xₚ := by
    have hmem : e Ppt ∈ p.map e.toAffineMap := AffineSubspace.mem_map.mpr ⟨Ppt, hPp, rfl⟩
    rw [hp_eq, mem_verticalLine_iff] at hmem
    exact hmem
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [hx], by simp⟩)

end Helpers

/-! ### Section 2: Main Coordinate-Free Generalisation Theorem and Special Cases -/

/-- **Generalisation of the 36th IMO Geometry Problem** (Hamzić–Németh–Šabanac):
given circles `k₁, k₂` with line of centers `ℓ`, diameter endpoints `A, C ∈ k₁ ∩ ℓ` and
`B, D ∈ k₂ ∩ ℓ` ordered strictly as `A, B, C, D` or `A, C, B, D` along `ℓ`, and a line `p ⟂ ℓ`,
there exists a fixed line `p' ∥ p` such that for every `P ∈ p \ ℓ`:
1. the second intersections `M` of `CP` with `k₁` and `N` of `BP` with `k₂` satisfy
   `M ∈ k₁ ∩ line[ℝ, C, P]`, `M ≠ A`, `(M = C ↔ C ∈ p)`, `N ∈ k₂ ∩ line[ℝ, B, P]`, `N ≠ D`,
   and `(N = B ↔ B ∈ p)`;
2. `line[ℝ, A, M]` and `line[ℝ, D, N]` are not parallel and intersect at a unique point lying on
   `p'`;
3. when `B ∉ p` and `C ∉ p`, distinct choices `P₁ ≠ P₂` on `p \ ℓ` yield distinct intersection
   points;
4. `p' = p` if and only if `p` is the radical axis of `k₁` and `k₂`. -/
theorem imo1995_generalisation {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ p : AffineSubspace ℝ P} {A B C D : P}
    (hℓ_dim : Module.finrank ℝ ℓ.direction = 1) (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ)
    (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁) (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂)
    (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (horder : (Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D))
    (hp_dim : Module.finrank ℝ p.direction = 1) (hp_perp : p.direction ⟂ ℓ.direction) :
    ∃ p' : AffineSubspace ℝ P,
      p' ∥ p ∧ Module.finrank ℝ p'.direction = 1 ∧
        (∀ Ppt ∈ p, Ppt ∉ ℓ →
          let M := k₁.secondInter C (Ppt -ᵥ C)
          let N := k₂.secondInter B (Ppt -ᵥ B)
          M ∈ k₁ ∧ M ∈ line[ℝ, C, Ppt] ∧ M ≠ A ∧ (M = C ↔ C ∈ p) ∧
          N ∈ k₂ ∧ N ∈ line[ℝ, B, Ppt] ∧ N ≠ D ∧ (N = B ↔ B ∈ p) ∧
          ¬ line[ℝ, A, M] ∥ line[ℝ, D, N] ∧
          (∃! Q, Q ∈ line[ℝ, A, M] ∧ Q ∈ line[ℝ, D, N]) ∧
          (∀ Q, Q ∈ line[ℝ, A, M] → Q ∈ line[ℝ, D, N] → Q ∈ p')) ∧
        (B ∉ p → C ∉ p → ∀ P₁ ∈ p, P₁ ∉ ℓ → ∀ P₂ ∈ p, P₂ ∉ ℓ → P₁ ≠ P₂ →
          ∀ Q₁ Q₂,
            Q₁ ∈ line[ℝ, A, k₁.secondInter C (P₁ -ᵥ C)] →
            Q₁ ∈ line[ℝ, D, k₂.secondInter B (P₁ -ᵥ B)] →
            Q₂ ∈ line[ℝ, A, k₁.secondInter C (P₂ -ᵥ C)] →
            Q₂ ∈ line[ℝ, D, k₂.secondInter B (P₂ -ᵥ B)] →
            Q₁ ≠ Q₂) ∧
        (p = k₁.radicalAxis k₂ ↔ p' = p) := by
  obtain ⟨ha_pos, hr₁_pos, hr₂_pos, hd, hsum, e, xₚ, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff, hp_eq⟩ :=
    generalisation_frame_with_line hℓ_dim hc₁ hc₂ hA₁ hC₁ hB₂ hD₂ hAℓ hCℓ hBℓ hDℓ horder hp_dim
      hp_perp
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  let p' : AffineSubspace ℝ P := (verticalLine (targetX xₚ a r₁ r₂)).map e.symm.toAffineMap
  obtain ⟨hp'_map, hp'_par, hp'_dim⟩ := pullback_verticalLine_props e hp_eq (targetX xₚ a r₁ r₂)
  have hmain : ∀ Ppt ∈ p, Ppt ∉ ℓ →
      let M := k₁.secondInter C (Ppt -ᵥ C)
      let N := k₂.secondInter B (Ppt -ᵥ B)
      M ∈ k₁ ∧ M ∈ line[ℝ, C, Ppt] ∧ M ≠ A ∧ (M = C ↔ C ∈ p) ∧
      N ∈ k₂ ∧ N ∈ line[ℝ, B, Ppt] ∧ N ≠ D ∧ (N = B ↔ B ∈ p) ∧
      ¬ line[ℝ, A, M] ∥ line[ℝ, D, N] ∧
      (∃! Q, Q ∈ line[ℝ, A, M] ∧ Q ∈ line[ℝ, D, N]) ∧
      (∀ Q, Q ∈ line[ℝ, A, M] → Q ∈ line[ℝ, D, N] → Q ∈ p') := by
    intro Ppt hPp hPℓ
    set q : ℝ := (e Ppt) 1
    have hq : q ≠ 0 := mt (hℓ_iff Ppt).mpr hPℓ
    have heP : e Ppt = WithLp.toLp 2 ![xₚ, q] := coords_of_mem_verticalLine e hp_eq hPp
    have hM_coord := secondInter_ptC_mem_and_ne (a := a) (r₁ := r₁) (p := xₚ) (q := q) hr₁_pos hq
    have hN_coord := secondInter_ptB_mem_and_ne (a := a) (r₂ := r₂) (p := xₚ) (q := q) hr₂_pos hq
    have hc_coord := coord_generalisation_unique_inter (a := a) (r₁ := r₁) (r₂ := r₂) (p := xₚ)
      (q := q) hr₁_pos hr₂_pos hq hd
    have hM_e := map_secondInter_eq e hk₁ heC heP
    have hN_e := map_secondInter_eq e hk₂ heB heP
    have hMA : k₁.secondInter C (Ppt -ᵥ C) ≠ A := fun h ↦
      hM_coord.2.2.1 (by rw [← hM_e, h, heA])
    have hMC : k₁.secondInter C (Ppt -ᵥ C) = C ↔ C ∈ p := by
      rw [← e.injective.eq_iff, hM_e, heC, hM_coord.2.2.2]
      have hCp : C ∈ p ↔ ptC a r₁ ∈ verticalLine xₚ := by
        rw [← mem_map_aie_iff e C p, hp_eq, heC]
      rw [hCp, mem_verticalLine_iff]
      simp only [ptC_def, Matrix.cons_val_zero]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hND : k₂.secondInter B (Ppt -ᵥ B) ≠ D := fun h ↦
      hN_coord.2.2.1 (by rw [← hN_e, h, heD])
    have hNB : k₂.secondInter B (Ppt -ᵥ B) = B ↔ B ∈ p := by
      rw [← e.injective.eq_iff, hN_e, heB, hN_coord.2.2.2]
      have hBp : B ∈ p ↔ ptB a r₂ ∈ verticalLine xₚ := by
        rw [← mem_map_aie_iff e B p, hp_eq, heB]
      rw [hBp, mem_verticalLine_iff]
      simp only [ptB_def, Matrix.cons_val_zero]
      exact eq_comm
    have hnotpar : ¬ line[ℝ, A, k₁.secondInter C (Ppt -ᵥ C)] ∥
        line[ℝ, D, k₂.secondInter B (Ppt -ᵥ B)] := by
      rw [← parallel_map_affineEquiv_iff e.toAffineEquiv, map_span_pair_aie, map_span_pair_aie]
      change ¬ line[ℝ, e A, e (k₁.secondInter C (Ppt -ᵥ C))] ∥
        line[ℝ, e D, e (k₂.secondInter B (Ppt -ᵥ B))]
      rw [heA, heD, hM_e, hN_e]
      exact hc_coord.1
    have huniq : ∃! Q, Q ∈ line[ℝ, A, k₁.secondInter C (Ppt -ᵥ C)] ∧
        Q ∈ line[ℝ, D, k₂.secondInter B (Ppt -ᵥ B)] := by
      rcases hc_coord.2.1 with ⟨Q₀, ⟨hQ₀₁, hQ₀₂⟩, hQ₀u⟩
      refine ⟨e.symm Q₀, ⟨?_, ?_⟩, ?_⟩
      · rw [← mem_map_aie_iff e (e.symm Q₀), map_span_pair_aie]
        change e (e.symm Q₀) ∈ line[ℝ, e A, e (k₁.secondInter C (Ppt -ᵥ C))]
        rw [e.apply_symm_apply, heA, hM_e]
        exact hQ₀₁
      · rw [← mem_map_aie_iff e (e.symm Q₀), map_span_pair_aie]
        change e (e.symm Q₀) ∈ line[ℝ, e D, e (k₂.secondInter B (Ppt -ᵥ B))]
        rw [e.apply_symm_apply, heD, hN_e]
        exact hQ₀₂
      · rintro Q ⟨hQ₁, hQ₂⟩
        exact e.eq_symm_apply.mpr (hQ₀u (e Q)
          ⟨mem_map_span_pair e heA hM_e hQ₁, mem_map_span_pair e heD hN_e hQ₂⟩)
    have hmem_p' : ∀ Q, Q ∈ line[ℝ, A, k₁.secondInter C (Ppt -ᵥ C)] →
        Q ∈ line[ℝ, D, k₂.secondInter B (Ppt -ᵥ B)] → Q ∈ p' := by
      intro Q hQ₁ hQ₂
      have heQ_eq := coord_generalisation_inter_eq hr₁_pos hr₂_pos hq hd
        (mem_map_span_pair e heA hM_e hQ₁) (mem_map_span_pair e heD hN_e hQ₂)
      rw [← mem_map_aie_iff e Q p', hp'_map, heQ_eq]
      exact hc_coord.2.2.2.2
    exact ⟨(Sphere.secondInter_mem _).mpr hC₁,
      Sphere.secondInter_vsub_mem_affineSpan _ _ _, hMA, hMC,
      (Sphere.secondInter_mem _).mpr hB₂, Sphere.secondInter_vsub_mem_affineSpan _ _ _, hND, hNB,
      hnotpar, huniq, hmem_p'⟩
  have hstrict : B ∉ p → C ∉ p → ∀ P₁ ∈ p, P₁ ∉ ℓ → ∀ P₂ ∈ p, P₂ ∉ ℓ → P₁ ≠ P₂ →
      ∀ Q₁ Q₂,
        Q₁ ∈ line[ℝ, A, k₁.secondInter C (P₁ -ᵥ C)] →
        Q₁ ∈ line[ℝ, D, k₂.secondInter B (P₁ -ᵥ B)] →
        Q₂ ∈ line[ℝ, A, k₁.secondInter C (P₂ -ᵥ C)] →
        Q₂ ∈ line[ℝ, D, k₂.secondInter B (P₂ -ᵥ B)] →
        Q₁ ≠ Q₂ := by
    intro hBp hCp P₁ hP₁p hP₁ℓ P₂ hP₂p hP₂ℓ hP₁₂ Q₁ Q₂ hQ₁₁ hQ₁₂ hQ₂₁ hQ₂₂ hQ₁₂_eq
    set q₁ : ℝ := (e P₁) 1
    set q₂ : ℝ := (e P₂) 1
    have hq₁ : q₁ ≠ 0 := mt (hℓ_iff P₁).mpr hP₁ℓ
    have hq₂ : q₂ ≠ 0 := mt (hℓ_iff P₂).mpr hP₂ℓ
    have heP₁ : e P₁ = WithLp.toLp 2 ![xₚ, q₁] := coords_of_mem_verticalLine e hp_eq hP₁p
    have heP₂ : e P₂ = WithLp.toLp 2 ![xₚ, q₂] := coords_of_mem_verticalLine e hp_eq hP₂p
    have hq₁₂ : q₁ ≠ q₂ := fun hq ↦
      hP₁₂ (e.injective (heP₁.trans (by rw [hq]; exact heP₂.symm)))
    have hxB : xₚ ≠ a - r₂ := by
      intro h
      apply hBp
      rw [← mem_map_aie_iff e B p, hp_eq, mem_verticalLine_iff, heB]
      simp [ptB_def, h]
    have hxC : xₚ ≠ r₁ - a := by
      intro h
      apply hCp
      rw [← mem_map_aie_iff e C p, hp_eq, mem_verticalLine_iff, heC]
      simp only [ptC_def, Matrix.cons_val_zero]
      linarith
    have heQ₁ : e Q₁ = WithLp.toLp 2 ![targetX xₚ a r₁ r₂, targetY xₚ q₁ a r₁ r₂] :=
      coord_generalisation_inter_eq hr₁_pos hr₂_pos hq₁ hd
        (mem_map_span_pair e heA (map_secondInter_eq e hk₁ heC heP₁) hQ₁₁)
        (mem_map_span_pair e heD (map_secondInter_eq e hk₂ heB heP₁) hQ₁₂)
    have heQ₂ : e Q₂ = WithLp.toLp 2 ![targetX xₚ a r₁ r₂, targetY xₚ q₂ a r₁ r₂] :=
      coord_generalisation_inter_eq hr₁_pos hr₂_pos hq₂ hd
        (mem_map_span_pair e heA (map_secondInter_eq e hk₁ heC heP₂) hQ₂₁)
        (mem_map_span_pair e heD (map_secondInter_eq e hk₂ heB heP₂) hQ₂₂)
    have hy_eq : targetY xₚ q₁ a r₁ r₂ = targetY xₚ q₂ a r₁ r₂ := by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (heQ₁.symm.trans (congrArg e hQ₁₂_eq |>.trans heQ₂))
      simpa using h1
    exact coord_generalisation_targetY_injOn (by linarith) hd hxB hxC hq₁ hq₂ hq₁₂ hy_eq
  have hrad : p = k₁.radicalAxis k₂ ↔ p' = p := by
    have hrad_e : (k₁.radicalAxis k₂).map e.toAffineMap =
        (leftCircle a r₁).radicalAxis (rightCircle a r₂) := by
      simpa only [← hk₁, ← hk₂] using Sphere.radicalAxis_map_sphere e k₁ k₂
    have map_inj (L₁ L₂ : AffineSubspace ℝ P) (hL : L₁.map e.toAffineMap = L₂.map e.toAffineMap) :
        L₁ = L₂ := by
      ext q
      rw [← mem_map_aie_iff e q L₁, ← mem_map_aie_iff e q L₂, hL]
    have hmap_iff :
        p.map e.toAffineMap = (k₁.radicalAxis k₂).map e.toAffineMap ↔
          p'.map e.toAffineMap = p.map e.toAffineMap := by
      rw [hp_eq, hp'_map, hrad_e, eq_comm,
        coord_generalisation_radicalAxis_fixed ha_pos.ne' hd, eq_comm]
    exact ⟨fun h ↦ map_inj p' p (hmap_iff.mp (congrArg (·.map e.toAffineMap) h)),
      fun h ↦ map_inj p (k₁.radicalAxis k₂) (hmap_iff.mpr (congrArg (·.map e.toAffineMap) h))⟩
  exact ⟨p', hp'_par, hp'_dim, hmain, hstrict, hrad⟩

/-- **Special case `P ∈ p ∩ ℓ`**: when `P` lies on the line of centers `ℓ` away from `B` and `C`,
we get `M = A`, `N = D`, and the limiting tangent lines at `A` and `D` are parallel to `p` and
disjoint. -/
theorem imo1995_generalisation_on_center_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ p : AffineSubspace ℝ P} {A B C D Ppt : P}
    (hℓ_dim : Module.finrank ℝ ℓ.direction = 1) (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ)
    (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁) (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂)
    (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (horder : (Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D))
    (hp_dim : Module.finrank ℝ p.direction = 1) (hp_perp : p.direction ⟂ ℓ.direction)
    (hPp : Ppt ∈ p) (hPℓ : Ppt ∈ ℓ) (hPB : Ppt ≠ B) (hPC : Ppt ≠ C) :
    let M := k₁.secondInter C (Ppt -ᵥ C)
    let N := k₂.secondInter B (Ppt -ᵥ B)
    M = A ∧ N = D ∧
      k₁.IsTangentAt A (k₁.orthRadius A) ∧
      k₂.IsTangentAt D (k₂.orthRadius D) ∧
      k₁.orthRadius A ∥ p ∧ k₂.orthRadius D ∥ p ∧
      Disjoint (k₁.orthRadius A : Set P) (k₂.orthRadius D : Set P) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  obtain ⟨-, hr₁_pos, hr₂_pos, -, hsum, e, xₚ, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff, hp_eq⟩ :=
    generalisation_frame_with_line hℓ_dim hc₁ hc₂ hA₁ hC₁ hB₂ hD₂ hAℓ hCℓ hBℓ hDℓ horder hp_dim
      hp_perp
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  have heP : e Ppt = WithLp.toLp 2 ![xₚ, 0] := by
    have hP0 := coords_of_mem_verticalLine e hp_eq hPp
    rwa [(hℓ_iff Ppt).mp hPℓ] at hP0
  have hxC : xₚ ≠ r₁ - a := by
    intro h
    apply hPC (e.injective _)
    rw [heP, heC, ptC_def]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, by simp⟩)
    simp only [Matrix.cons_val_zero]
    linarith
  have hxB : xₚ ≠ a - r₂ := by
    intro h
    apply hPB (e.injective _)
    rw [heP, heB, ptB_def]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, by simp⟩)
    simp only [Matrix.cons_val_zero]
    exact h
  have hspec := coord_special_xAxis_parallel_tangents (a := a) (r₁ := r₁) (r₂ := r₂) (p := xₚ)
    hr₁_pos.le hr₂_pos.le hsum.ne' hxB hxC
  have hM : k₁.secondInter C (Ppt -ᵥ C) = A :=
    e.injective ((map_secondInter_eq e hk₁ heC heP).trans hspec.1 |>.trans heA.symm)
  have hN : k₂.secondInter B (Ppt -ᵥ B) = D :=
    e.injective ((map_secondInter_eq e hk₂ heB heP).trans hspec.2.1 |>.trans heD.symm)
  have hr₁_l_ne : (leftCircle a r₁).radius ≠ 0 := (leftCircle_radius a r₁).symm ▸ hr₁_pos.ne'
  have hr₂_r_ne : (rightCircle a r₂).radius ≠ 0 := (rightCircle_radius a r₂).symm ▸ hr₂_pos.ne'
  have hTA : (k₁.orthRadius A).map e.toAffineMap = verticalLine (-a - r₁) := by
    have htan_e : (leftCircle a r₁).IsTangentAt (e A) ((k₁.orthRadius A).map e.toAffineMap) := by
      rw [← hk₁, isTangentAt_map_affineIsometryEquiv_iff]
      exact Sphere.isTangentAt_orthRadius_iff_mem.mpr hA₁
    have hdim_e : Module.finrank ℝ ((k₁.orthRadius A).map e.toAffineMap).direction + 1 =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      have hA_ne : A ≠ k₁.center := Sphere.ne_center_of_mem_of_mem_of_ne hA₁ hC₁
        (by rcases horder with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.left_ne_right; exact h1.left_ne])
      rw [finrank_direction_map_affineIsometryEquiv, finrank_euclideanSpace_fin,
        Sphere.finrank_orthRadius hA_ne]
      have hdV : Module.finrank ℝ V = 2 := Fact.out
      omega
    have h1 := htan_e.eq_orthRadius_of_finrank_add_one_eq hr₁_l_ne hdim_e
    have h2 := (heA ▸ hspec.2.2.1).eq_orthRadius_of_finrank_add_one_eq hr₁_l_ne (by
      rw [finrank_direction_verticalLine, finrank_euclideanSpace_fin])
    exact h1.trans h2.symm
  have hTD : (k₂.orthRadius D).map e.toAffineMap = verticalLine (a + r₂) := by
    have htan_e : (rightCircle a r₂).IsTangentAt (e D) ((k₂.orthRadius D).map e.toAffineMap) := by
      rw [← hk₂, isTangentAt_map_affineIsometryEquiv_iff]
      exact Sphere.isTangentAt_orthRadius_iff_mem.mpr hD₂
    have hdim_e : Module.finrank ℝ ((k₂.orthRadius D).map e.toAffineMap).direction + 1 =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      have hD_ne : D ≠ k₂.center := Sphere.ne_center_of_mem_of_mem_of_ne hD₂ hB₂
        (by rcases horder with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
          [exact h2.left_ne_right.symm; exact h2.ne_right.symm])
      rw [finrank_direction_map_affineIsometryEquiv, finrank_euclideanSpace_fin,
        Sphere.finrank_orthRadius hD_ne]
      have hdV : Module.finrank ℝ V = 2 := Fact.out
      omega
    have h1 := htan_e.eq_orthRadius_of_finrank_add_one_eq hr₂_r_ne hdim_e
    have h2 := (heD ▸ hspec.2.2.2.1).eq_orthRadius_of_finrank_add_one_eq hr₂_r_ne (by
      rw [finrank_direction_verticalLine, finrank_euclideanSpace_fin])
    exact h1.trans h2.symm
  have hparA : k₁.orthRadius A ∥ p := by
    rw [← parallel_map_affineEquiv_iff e.toAffineEquiv, hTA, hp_eq]
    exact verticalLine_parallel _ _
  have hparD : k₂.orthRadius D ∥ p := by
    rw [← parallel_map_affineEquiv_iff e.toAffineEquiv, hTD, hp_eq]
    exact verticalLine_parallel _ _
  have hdisj : Disjoint (k₁.orthRadius A : Set P) (k₂.orthRadius D : Set P) := by
    rw [Set.disjoint_iff]
    intro z ⟨hz₁, hz₂⟩
    have hz₁' : e z ∈ verticalLine (-a - r₁) := by
      rw [← hTA]; exact AffineSubspace.mem_map.mpr ⟨z, hz₁, rfl⟩
    have hz₂' : e z ∈ verticalLine (a + r₂) := by
      rw [← hTD]; exact AffineSubspace.mem_map.mpr ⟨z, hz₂, rfl⟩
    exact (Set.disjoint_iff.mp hspec.2.2.2.2.2) ⟨hz₁', hz₂'⟩
  exact ⟨hM, hN, Sphere.isTangentAt_orthRadius_iff_mem.mpr hA₁,
    Sphere.isTangentAt_orthRadius_iff_mem.mpr hD₂, hparA, hparD, hdisj⟩

/-- **Special case `B ∈ p`**: when line `p` passes through `B`, every `P ∈ p \ ℓ` satisfies
`N = B` and lines `AM` and `DN` intersect constantly at `A`, while the target parallel line `p'` is
tangent to `k₁` at `A`. -/
theorem imo1995_generalisation_at_inner_endpoint_B {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ p : AffineSubspace ℝ P} {A B C D : P}
    (hℓ_dim : Module.finrank ℝ ℓ.direction = 1) (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ)
    (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁) (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂)
    (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (horder : (Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D))
    (hp_dim : Module.finrank ℝ p.direction = 1) (hp_perp : p.direction ⟂ ℓ.direction)
    (hBp : B ∈ p) :
    ∃ p' : AffineSubspace ℝ P,
      p' ∥ p ∧ Module.finrank ℝ p'.direction = 1 ∧ k₁.IsTangentAt A p' ∧
        (∀ Ppt ∈ p, Ppt ∉ ℓ →
          let M := k₁.secondInter C (Ppt -ᵥ C)
          let N := k₂.secondInter B (Ppt -ᵥ B)
          N = B ∧ A ∈ line[ℝ, A, M] ∧ A ∈ line[ℝ, D, N] ∧
            ∀ Q, Q ∈ line[ℝ, A, M] → Q ∈ line[ℝ, D, N] → Q = A) := by
  obtain ⟨-, hr₁_pos, hr₂_pos, hd, _, e, xₚ, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff, hp_eq⟩ :=
    generalisation_frame_with_line hℓ_dim hc₁ hc₂ hA₁ hC₁ hB₂ hD₂ hAℓ hCℓ hBℓ hDℓ horder hp_dim
      hp_perp
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  have hx_eq : xₚ = a - r₂ := by
    have hm : e B ∈ p.map e.toAffineMap := AffineSubspace.mem_map.mpr ⟨B, hBp, rfl⟩
    rw [hp_eq, mem_verticalLine_iff, heB] at hm
    simpa [ptB_def] using hm.symm
  let p' : AffineSubspace ℝ P := (verticalLine (targetX (a - r₂) a r₁ r₂)).map e.symm.toAffineMap
  obtain ⟨hp'_map, hp'_par, hp'_dim⟩ :=
    pullback_verticalLine_props e hp_eq (targetX (a - r₂) a r₁ r₂)
  have htan : k₁.IsTangentAt A p' := by
    rw [← isTangentAt_map_affineIsometryEquiv_iff e k₁ A p', hk₁, heA, hp'_map,
      targetX_ptB_eq a r₁ r₂ hd]
    exact isTangentAt_verticalLine_ptA a r₁ hr₁_pos.le
  refine ⟨p', hp'_par, hp'_dim, htan, fun Ppt hPp hPℓ ↦ ?_⟩
  have hq : (e Ppt) 1 ≠ 0 := mt (hℓ_iff Ppt).mpr hPℓ
  have heP : e Ppt = WithLp.toLp 2 ![a - r₂, (e Ppt) 1] := by
    rw [← hx_eq]
    exact coords_of_mem_verticalLine e hp_eq hPp
  have heM := map_secondInter_eq e hk₁ heC heP
  have heN := map_secondInter_eq e hk₂ heB heP
  have hspec := coord_special_ptB_constant (a := a) (r₁ := r₁) (r₂ := r₂) (q := (e Ppt) 1)
    hr₁_pos hr₂_pos hq hd
  have hNB : k₂.secondInter B (Ppt -ᵥ B) = B :=
    e.injective (heN.trans (secondInter_ptB_at_ptB a r₂ ((e Ppt) 1)) |>.trans heB.symm)
  have hA_DN : A ∈ line[ℝ, D, k₂.secondInter B (Ppt -ᵥ B)] := by
    rw [← mem_map_aie_iff e A, map_span_pair_aie]
    change e A ∈ line[ℝ, e D, e (k₂.secondInter B (Ppt -ᵥ B))]
    rw [heD, heN, heA]
    exact hspec.2.2.1
  refine ⟨hNB, left_mem_affineSpan_pair ℝ _ _, hA_DN, fun Q hQ₁ hQ₂ ↦ e.injective ?_⟩
  rw [heA]
  exact hspec.1 (e Q) ⟨mem_map_span_pair e heA heM hQ₁, mem_map_span_pair e heD heN hQ₂⟩

/-- **Special case `C ∈ p`**: when line `p` passes through `C`, every `P ∈ p \ ℓ` satisfies
`M = C` and lines `AM` and `DN` intersect constantly at `D`, while the target parallel line `p'` is
tangent to `k₂` at `D`. -/
theorem imo1995_generalisation_at_inner_endpoint_C {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ p : AffineSubspace ℝ P} {A B C D : P}
    (hℓ_dim : Module.finrank ℝ ℓ.direction = 1) (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ)
    (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁) (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂)
    (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (horder : (Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D))
    (hp_dim : Module.finrank ℝ p.direction = 1) (hp_perp : p.direction ⟂ ℓ.direction)
    (hCp : C ∈ p) :
    ∃ p' : AffineSubspace ℝ P,
      p' ∥ p ∧ Module.finrank ℝ p'.direction = 1 ∧ k₂.IsTangentAt D p' ∧
        (∀ Ppt ∈ p, Ppt ∉ ℓ →
          let M := k₁.secondInter C (Ppt -ᵥ C)
          let N := k₂.secondInter B (Ppt -ᵥ B)
          M = C ∧ D ∈ line[ℝ, A, M] ∧ D ∈ line[ℝ, D, N] ∧
            ∀ Q, Q ∈ line[ℝ, A, M] → Q ∈ line[ℝ, D, N] → Q = D) := by
  obtain ⟨-, hr₁_pos, hr₂_pos, hd, _, e, xₚ, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff, hp_eq⟩ :=
    generalisation_frame_with_line hℓ_dim hc₁ hc₂ hA₁ hC₁ hB₂ hD₂ hAℓ hCℓ hBℓ hDℓ horder hp_dim
      hp_perp
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  have hx_eq : xₚ = r₁ - a := by
    have hm : e C ∈ p.map e.toAffineMap := AffineSubspace.mem_map.mpr ⟨C, hCp, rfl⟩
    rw [hp_eq, mem_verticalLine_iff, heC] at hm
    simp only [ptC_def, Matrix.cons_val_zero] at hm
    linarith
  let p' : AffineSubspace ℝ P := (verticalLine (targetX (r₁ - a) a r₁ r₂)).map e.symm.toAffineMap
  obtain ⟨hp'_map, hp'_par, hp'_dim⟩ :=
    pullback_verticalLine_props e hp_eq (targetX (r₁ - a) a r₁ r₂)
  have htan : k₂.IsTangentAt D p' := by
    rw [← isTangentAt_map_affineIsometryEquiv_iff e k₂ D p', hk₂, heD, hp'_map,
      targetX_ptC_eq a r₁ r₂ hd]
    exact isTangentAt_verticalLine_ptD a r₂ hr₂_pos.le
  refine ⟨p', hp'_par, hp'_dim, htan, fun Ppt hPp hPℓ ↦ ?_⟩
  have hq : (e Ppt) 1 ≠ 0 := mt (hℓ_iff Ppt).mpr hPℓ
  have heP : e Ppt = WithLp.toLp 2 ![r₁ - a, (e Ppt) 1] := by
    rw [← hx_eq]
    exact coords_of_mem_verticalLine e hp_eq hPp
  have heM := map_secondInter_eq e hk₁ heC heP
  have heN := map_secondInter_eq e hk₂ heB heP
  have hspec := coord_special_ptC_constant (a := a) (r₁ := r₁) (r₂ := r₂) (q := (e Ppt) 1)
    hr₁_pos hr₂_pos hq hd
  have hMC : k₁.secondInter C (Ppt -ᵥ C) = C := by
    rw [← e.injective.eq_iff, heM, secondInter_ptC_eq_paramCircleLeft a r₁ (r₁ - a) hq,
      tangentHalfU_def, sub_self, zero_div, paramCircleLeft_zero, heC]
  have hD_AM : D ∈ line[ℝ, A, k₁.secondInter C (Ppt -ᵥ C)] := by
    rw [← mem_map_aie_iff e D, map_span_pair_aie]
    change e D ∈ line[ℝ, e A, e (k₁.secondInter C (Ppt -ᵥ C))]
    rw [heA, heM, heD]
    exact hspec.2.1
  refine ⟨hMC, hD_AM, left_mem_affineSpan_pair ℝ _ _, fun Q hQ₁ hQ₂ ↦ e.injective ?_⟩
  rw [heD]
  exact hspec.1 (e Q) ⟨mem_map_span_pair e heA heM hQ₁, mem_map_span_pair e heD heN hQ₂⟩

/-- **Special case `r₁ + r₂ = 2a` (external tangency)**: when `k₁` and `k₂` touch externally at
`B = C` (`Sbtw ℝ A C D`), for every `P ∈ p \ ℓ` the points `P, C, B, M, N` are collinear, Thales'
theorem gives `∠ A M C = π / 2` and `∠ D N B = π / 2`, and the lines `AM` and `DN` are parallel.
-/
theorem imo1995_external_tangency_parallel {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {k₁ k₂ : Sphere P} {ℓ p : AffineSubspace ℝ P} {A B C D Ppt : P}
    (hℓ_dim : Module.finrank ℝ ℓ.direction = 1) (hc₁ : k₁.center ∈ ℓ) (hc₂ : k₂.center ∈ ℓ)
    (hA₁ : A ∈ k₁) (hC₁ : C ∈ k₁) (hB₂ : B ∈ k₂) (hD₂ : D ∈ k₂)
    (hAℓ : A ∈ ℓ) (hCℓ : C ∈ ℓ) (hBℓ : B ∈ ℓ) (hDℓ : D ∈ ℓ)
    (hBC : B = C) (hACD : Sbtw ℝ A C D)
    (hp_dim : Module.finrank ℝ p.direction = 1) (hp_perp : p.direction ⟂ ℓ.direction)
    (hPp : Ppt ∈ p) (hPℓ : Ppt ∉ ℓ) :
    let M := k₁.secondInter C (Ppt -ᵥ C)
    let N := k₂.secondInter B (Ppt -ᵥ B)
    k₁.IsExtTangentAt k₂ C ∧
      Collinear ℝ ({Ppt, C, B, M, N} : Set P) ∧
      ∠ A M C = π / 2 ∧
      ∠ D N B = π / 2 ∧
      line[ℝ, A, M] ∥ line[ℝ, D, N] := by
  obtain ⟨ha_pos, hr₁_pos, hr₂_pos, htan, e, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff⟩ :=
    isExtTangent_frame_reduction hℓ_dim hc₁ hc₂ hA₁ hC₁ hB₂ hD₂ hAℓ hCℓ hBℓ hDℓ hBC hACD
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  have he₁ : e k₁.center = WithLp.toLp 2 ![-a, 0] := by
    simpa [leftCircle_center] using congrArg Sphere.center hk₁
  have he₂ : e k₂.center = WithLp.toLp 2 ![a, 0] := by
    simpa [rightCircle_center] using congrArg Sphere.center hk₂
  obtain ⟨xₚ, hp_eq⟩ := verticalLine_map_of_perp hc₁ hc₂ ha_pos e he₁ he₂ hp_dim hp_perp
  have hq : (e Ppt) 1 ≠ 0 := mt (hℓ_iff Ppt).mpr hPℓ
  have heP : e Ppt = WithLp.toLp 2 ![xₚ, (e Ppt) 1] := coords_of_mem_verticalLine e hp_eq hPp
  have heM := map_secondInter_eq e hk₁ heC heP
  have heN := map_secondInter_eq e hk₂ heB heP
  have hext : k₁.IsExtTangentAt k₂ C := by
    refine ⟨hC₁, hBC ▸ hB₂, ?_⟩
    rw [← dist_add_dist_eq_iff, mem_sphere'.mp hC₁, mem_sphere.mp (hBC ▸ hB₂)]
    change r₁ + r₂ = 2 * a at htan
    rw [htan]
    change 2 * (dist k₁.center k₂.center / 2) = dist k₁.center k₂.center
    ring
  have hspec := coord_extTangent_parallel (a := a) (r₁ := r₁) (r₂ := r₂) (p := xₚ)
    (q := (e Ppt) 1) hr₁_pos hr₂_pos htan hq
  have hcol : Collinear ℝ
      ({Ppt, C, B, k₁.secondInter C (Ppt -ᵥ C), k₂.secondInter B (Ppt -ᵥ B)} : Set P) := by
    rw [← collinear_image_affineIsometryEquiv_iff e, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, heP, heC, heB, heM, heN]
    exact hspec.1
  have hang₁ : ∠ A (k₁.secondInter C (Ppt -ᵥ C)) C = π / 2 := by
    rw [← e.toAffineIsometry.angle_map A _ C]
    change ∠ (e A) (e (k₁.secondInter C (Ppt -ᵥ C))) (e C) = π / 2
    rw [heA, heM, heC]
    exact hspec.2.1
  have hang₂ : ∠ D (k₂.secondInter B (Ppt -ᵥ B)) B = π / 2 := by
    rw [← e.toAffineIsometry.angle_map D _ B]
    change ∠ (e D) (e (k₂.secondInter B (Ppt -ᵥ B))) (e B) = π / 2
    rw [heD, heN, heB]
    exact hspec.2.2.1
  have hpar : line[ℝ, A, k₁.secondInter C (Ppt -ᵥ C)] ∥
      line[ℝ, D, k₂.secondInter B (Ppt -ᵥ B)] := by
    rw [← parallel_map_affineEquiv_iff e.toAffineEquiv, map_span_pair_aie, map_span_pair_aie]
    change line[ℝ, e A, e (k₁.secondInter C (Ppt -ᵥ C))] ∥
      line[ℝ, e D, e (k₂.secondInter B (Ppt -ᵥ B))]
    rw [heA, heD, heM, heN]
    exact hspec.2.2.2
  exact ⟨hext, hcol, hang₁, hang₂, hpar⟩

end Imo1995Generalisation
