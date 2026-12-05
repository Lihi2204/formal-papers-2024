module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Prince, "The Birational Geometry of
   Ceva's Theorem", arXiv:2406.08378, https://arxiv.org/abs/2406.08378. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Blowup.OriginBlowup.Charts
public import PaperLib.AlgebraicGeometry.Blowup.OriginBlowup.ExceptionalFiber
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Point Blowups, the del Pezzo Surface of Degree Six, and Rank-1 Matrix Completion

This module formalizes Sections 3–7 of Thomas Prince's *"The Birational Geometry of Ceva's
Theorem"* (`arXiv:2406.08378v1`) over an arbitrary field `K`:

1. **Projective plane triangle and coordinate lines**: `triangleVertexA`, `triangleVertexB`,
   `triangleVertexC`, `coordLine`, `sidePointD`, `sidePointE`, `sidePointF`.
2. **Point blowups**: `affineOriginBlowup K`, `affineOriginBlowupComplEquiv`,
   `affineOriginBlowupExceptionalEquiv`, `affineOriginBlowupChartZeroEquiv`,
   `projPlaneOriginBlowup K`, `projPlaneOriginBlowupAffineChartEquiv`, and
   `AlgebraicGeometry.originBlowup K 1`.
3. **Del Pezzo surface of degree six**: `delPezzoSixIncidence K`,
   `mem_delPezzoSixIncidence_iff_mem_lines`, `cevaCubicHypersurface K`,
   `delPezzoSixIsoCevaHypersurface K`, `cevaChartMapZero`, `cevaChartMapOne`, `cevaChartMapTwo`.
4. **Birational projection and rank-1 matrix completion**: `tripleProj K`,
   `mem_range_tripleProj_iff_canCompleteCevaMatrix21`,
   `mem_range_tripleProj_iff_mem_cevaCubicHypersurface`, and
   `exceptionalFiber_not_canCompleteCevaMatrix21`.

## Source correspondence

* Section 3: `triangleVertexA`, `triangleVertexB`, `triangleVertexC`, `coordLine`,
  `mem_coordLine_iff`, `coordLine_zero_eq_joinLine`, `coordLine_one_eq_joinLine`,
  `coordLine_two_eq_joinLine`, `sidePointD`, `sidePointE`, `sidePointF`.
* Section 4 (`\label{dfn:blowup}`, `\eqref{eq:blowup}`): `affineOriginBlowup`,
  `mem_affineOriginBlowup_iff`, `affineOriginBlowupComplEquiv`,
  `affineOriginBlowupExceptionalEquiv`, `affineOriginBlowupChartZeroEquiv`,
  `projPlaneOriginBlowup`, `mem_projPlaneOriginBlowup_iff`,
  `projPlaneOriginBlowupAffineChartEquiv`, `schemeOriginBlowupIncidenceClosedImmersion`,
  `schemeOriginBlowupChartZeroIso`, `schemeOriginBlowupChartZero_incidence_fst`,
  `schemeOriginBlowupChartZero_incidence_snd`.
* Sections 5–6 (`\eqref{eq:dP6eqns}`, `\label{sec:ceva-again}`, `\label{pro:ceva2}`):
  `delPezzoSixIncidence`, `mem_delPezzoSixIncidence_iff`,
  `mem_delPezzoSixIncidence_iff_mem_lines`, `cevaCubicHypersurface`,
  `mem_cevaCubicHypersurface_iff`, `delPezzoSixProj`, `image_delPezzoSixProj_eq`,
  `cevaChartOpenZero`, `cevaChartOpenOne`, `cevaChartOpenTwo`,
  `cevaCubicHypersurface_subset_union_charts`, `cevaChartMapZero`, `cevaChartMapOne`,
  `cevaChartMapTwo`, `cevaChartMapZero_eq_cevaChartMapOne_of_mem`,
  `cevaChartMapOne_eq_cevaChartMapTwo_of_mem`, `cevaChartMapTwo_eq_cevaChartMapZero_of_mem`,
  `delPezzoSixIsoCevaHypersurface`.
* Section 7 (`\label{sec:birational-ceva}`, `\label{qu:ceva-recast}`,
  `\eqref{eq:matrix-completion}`): `tripleProjDomain`, `tripleProj`, `cevaPartialMatrix21`,
  `CanCompleteCevaMatrix21`, `mem_range_tripleProj_iff_canCompleteCevaMatrix21`,
  `cevaExceptionalLineA`, `cevaExceptionalLineB`, `cevaExceptionalLineC`,
  `mem_range_tripleProj_iff_mem_cevaCubicHypersurface`,
  `exceptionalFiber_not_canCompleteCevaMatrix21`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2406_08378

/-! ### Coordinate and Projective Helpers -/

/-- Extensionality for functions out of `Fin 2`. -/
theorem fin2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext fun i ↦ match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
/-- Extensionality for functions out of `Fin 3`. -/
theorem fin3_ext {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  funext fun i ↦ match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
/-- A 2-tuple `![1, a]` over a field is nonzero. -/
theorem vec2_one_fst_ne_zero {K : Type*} [Field K] (a : K) : ![(1 : K), a] ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by simpa using congr_fun h 0)
/-- A 2-tuple `![a, 1]` over a field is nonzero. -/
theorem vec2_one_snd_ne_zero {K : Type*} [Field K] (a : K) : ![a, (1 : K)] ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by simpa using congr_fun h 1)
/-- A 3-tuple `![1, a, b]` over a field is nonzero. -/
theorem vec3_one_fst_ne_zero {K : Type*} [Field K] (a b : K) : ![(1 : K), a, b] ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by simpa using congr_fun h 0)
/-- A 3-tuple `![a, 1, b]` over a field is nonzero. -/
theorem vec3_one_snd_ne_zero {K : Type*} [Field K] (a b : K) : ![a, (1 : K), b] ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by simpa using congr_fun h 1)
/-- A 3-tuple `![a, b, 1]` over a field is nonzero. -/
theorem vec3_one_thd_ne_zero {K : Type*} [Field K] (a b : K) : ![a, b, (1 : K)] ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by simpa using congr_fun h 2)
/-- A 2-tuple `![a₀, a₁]` is nonzero iff `(a₀, a₁) ≠ (0, 0)`. -/
theorem vec2_pair_ne_zero_iff {K : Type*} [Field K] (a₀ a₁ : K) :
    ![a₀, a₁] ≠ 0 ↔ (a₀, a₁) ≠ (0, 0) :=
  ⟨fun h hp ↦ h (fin2_ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)),
   fun hp h ↦ hp (Prod.ext (congr_fun h 0) (congr_fun h 1))⟩
private lemma vec2_ne_zero_iff {K : Type*} [Field K] (a₀ a₁ : K) :
    ![a₀, a₁] ≠ 0 ↔ a₀ ≠ 0 ∨ a₁ ≠ 0 := by
  by_cases h0 : a₀ = 0 <;> by_cases h1 : a₁ = 0 <;> simp [h0, h1]
private lemma vec3_eq_vec {K : Type*} (x : Fin 3 → K) : ![x 0, x 1, x 2] = x :=
  fin3_ext rfl rfl rfl
private lemma vec2_eq_vec {K : Type*} (y : Fin 2 → K) : ![y 0, y 1] = y := fin2_ext rfl rfl
private lemma mk_vec2_eq_mk_vec2_iff {K : Type*} [Field K] {a₀ a₁ b₀ b₁ : K}
    (ha : ![a₀, a₁] ≠ 0) (hb : ![b₀, b₁] ≠ 0) :
    Projectivization.mk K ![a₀, a₁] ha = Projectivization.mk K ![b₀, b₁] hb ↔
      a₀ * b₁ = a₁ * b₀ := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    have h0 : (c : K) * b₀ = a₀ := congr_fun hc 0
    have h1 : (c : K) * b₁ = a₁ := congr_fun hc 1
    rw [← h0, ← h1]; ring
  · intro h
    rcases (vec2_ne_zero_iff a₀ a₁).mp ha with ha0 | ha1
    · have hb0 : b₀ ≠ 0 := fun hb0 ↦ by
        rcases mul_eq_zero.mp (by rw [h, hb0]; simp : a₀ * b₁ = 0) with h' | hb1
        · exact ha0 h'
        · exact hb (fin2_ext hb0 hb1)
      refine ⟨Units.mk0 (a₀ / b₀) (div_ne_zero ha0 hb0), fin2_ext
        (by change (a₀ / b₀) * b₀ = a₀; exact div_mul_cancel₀ _ hb0) ?_⟩
      change (a₀ / b₀) * b₁ = a₁
      rw [div_mul_eq_mul_div, h, mul_comm a₁ b₀, mul_div_cancel_left₀ _ hb0]
    · have hb1 : b₁ ≠ 0 := fun hb1 ↦ by
        rcases mul_eq_zero.mp (by rw [← h, hb1]; simp : a₁ * b₀ = 0) with h' | hb0
        · exact ha1 h'
        · exact hb (fin2_ext hb0 hb1)
      refine ⟨Units.mk0 (a₁ / b₁) (div_ne_zero ha1 hb1), fin2_ext ?_
        (by change (a₁ / b₁) * b₁ = a₁; exact div_mul_cancel₀ _ hb1)⟩
      change (a₁ / b₁) * b₀ = a₀
      rw [div_mul_eq_mul_div, ← h, mul_comm a₀ b₁, mul_div_cancel_left₀ _ hb1]
private lemma mk_vec3_eq_mk_vec3_of_scale {K : Type*} [Field K] {x₀ x₁ x₂ y₀ y₁ y₂ c : K}
    (hx : ![x₀, x₁, x₂] ≠ 0) (hy : ![y₀, y₁, y₂] ≠ 0) (hc : c ≠ 0)
    (h0 : c * x₀ = y₀) (h1 : c * x₁ = y₁) (h2 : c * x₂ = y₂) :
    Projectivization.mk K ![x₀, x₁, x₂] hx = Projectivization.mk K ![y₀, y₁, y₂] hy :=
  (Projectivization.mk_eq_mk_iff' K _ _ hx hy).mpr ⟨Units.mk0 c⁻¹ (inv_ne_zero hc), fin3_ext
    (by change c⁻¹ * y₀ = x₀; rw [← h0, inv_mul_cancel_left₀ hc])
    (by change c⁻¹ * y₁ = x₁; rw [← h1, inv_mul_cancel_left₀ hc])
    (by change c⁻¹ * y₂ = x₂; rw [← h2, inv_mul_cancel_left₀ hc])⟩

/-! ### Section 1: Projective Plane Triangle and Coordinate Lines -/

section ProjectivePlaneTriangle

variable (K : Type*) [Field K]

/-- The first reference vertex `[1 : 0 : 0]` of the coordinate triangle in `ℙ²_K`. -/
def triangleVertexA : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 0, 0] (vec3_one_fst_ne_zero 0 0)
/-- The second reference vertex `[0 : 1 : 0]` of the coordinate triangle in `ℙ²_K`. -/
def triangleVertexB : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, 0] (vec3_one_snd_ne_zero 0 0)
/-- The third reference vertex `[0 : 0 : 1]` of the coordinate triangle in `ℙ²_K`. -/
def triangleVertexC : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 0, 1] (vec3_one_thd_ne_zero 0 0)
/-- The `i`-th coordinate line `xᵢ = 0` in `ℙ²_K`, defined as the projective zero locus of `X i`. -/
noncomputable def coordLine (i : Fin 3) : Set (ℙ K (Fin 3 → K)) :=
  Projectivization.zeroLocus (fun _ : Unit ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) K))

variable {K}

/-- A projective point `[x]` lies on the `i`-th coordinate line iff `x i = 0`. -/
@[simp] theorem mem_coordLine_iff (i : Fin 3) (x : Fin 3 → K) (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ coordLine K i ↔ x i = 0 := by
  rw [coordLine, Projectivization.mk_mem_zeroLocus_iff
    (d := fun _ : Unit ↦ 1) (fun _ ↦ MvPolynomial.isHomogeneous_X K i)]
  simp
private lemma mem_joinLine_vecs_iff {u v x : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈
        Projectivization.joinLine (Projectivization.mk K u hu) (Projectivization.mk K v hv) ↔
      ∃ a b : K, a • u + b • v = x := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hx, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ha, _, hb, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a • u, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
      b • v, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, rfl⟩
/-- The coordinate line `x₀ = 0` joins `[0 : 1 : 0]` and `[0 : 0 : 1]`. -/
theorem coordLine_zero_eq_joinLine : coordLine K 0 =
      (Projectivization.joinLine (triangleVertexB K) (triangleVertexC K) :
        Set (ℙ K (Fin 3 → K))) := by
  ext P; induction P using Projectivization.ind with | h x hx =>
  rw [mem_coordLine_iff, SetLike.mem_coe, triangleVertexB, triangleVertexC, mem_joinLine_vecs_iff]
  exact ⟨fun hx0 ↦ ⟨x 1, x 2, fin3_ext (by simp [hx0]) (by simp) (by simp)⟩,
    fun ⟨_, _, h⟩ ↦ by simpa using (congr_fun h 0).symm⟩
/-- The coordinate line `x₁ = 0` joins `[1 : 0 : 0]` and `[0 : 0 : 1]`. -/
theorem coordLine_one_eq_joinLine : coordLine K 1 =
      (Projectivization.joinLine (triangleVertexA K) (triangleVertexC K) :
        Set (ℙ K (Fin 3 → K))) := by
  ext P; induction P using Projectivization.ind with | h x hx =>
  rw [mem_coordLine_iff, SetLike.mem_coe, triangleVertexA, triangleVertexC, mem_joinLine_vecs_iff]
  exact ⟨fun hx1 ↦ ⟨x 0, x 2, fin3_ext (by simp) (by simp [hx1]) (by simp)⟩,
    fun ⟨_, _, h⟩ ↦ by simpa using (congr_fun h 1).symm⟩
/-- The coordinate line `x₂ = 0` joins `[1 : 0 : 0]` and `[0 : 1 : 0]`. -/
theorem coordLine_two_eq_joinLine : coordLine K 2 =
      (Projectivization.joinLine (triangleVertexA K) (triangleVertexB K) :
        Set (ℙ K (Fin 3 → K))) := by
  ext P; induction P using Projectivization.ind with | h x hx =>
  rw [mem_coordLine_iff, SetLike.mem_coe, triangleVertexA, triangleVertexB, mem_joinLine_vecs_iff]
  exact ⟨fun hx2 ↦ ⟨x 0, x 1, fin3_ext (by simp) (by simp) (by simp [hx2])⟩,
    fun ⟨_, _, h⟩ ↦ by simpa using (congr_fun h 2).symm⟩
/-- The point `[0 : d₀ : d₁]` on `x₀ = 0` corresponding to `[d₀ : d₁] ∈ ℙ¹_K`. -/
def sidePointD (d₀ d₁ : K) (hd : ![d₀, d₁] ≠ 0) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, d₀, d₁] (fun h ↦ hd (fin2_ext (congr_fun h 1) (congr_fun h 2)))
/-- The point `[e₁ : 0 : e₀]` on `x₁ = 0` corresponding to `[e₀ : e₁] ∈ ℙ¹_K`. -/
def sidePointE (e₀ e₁ : K) (he : ![e₀, e₁] ≠ 0) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![e₁, 0, e₀] (fun h ↦ he (fin2_ext (congr_fun h 2) (congr_fun h 0)))
/-- The point `[f₀ : f₁ : 0]` on `x₂ = 0` corresponding to `[f₀ : f₁] ∈ ℙ¹_K`. -/
def sidePointF (f₀ f₁ : K) (hf : ![f₀, f₁] ≠ 0) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![f₀, f₁, 0] (fun h ↦ hf (fin2_ext (congr_fun h 0) (congr_fun h 1)))
/-- The side point `sidePointD d₀ d₁ hd` lies on `x₀ = 0`. -/
@[simp] theorem sidePointD_mem_coordLine (d₀ d₁ : K) (hd : ![d₀, d₁] ≠ 0) :
    sidePointD d₀ d₁ hd ∈ coordLine K 0 := (mem_coordLine_iff 0 _ _).mpr rfl
/-- The side point `sidePointE e₀ e₁ he` lies on `x₁ = 0`. -/
@[simp] theorem sidePointE_mem_coordLine (e₀ e₁ : K) (he : ![e₀, e₁] ≠ 0) :
    sidePointE e₀ e₁ he ∈ coordLine K 1 := (mem_coordLine_iff 1 _ _).mpr rfl
/-- The side point `sidePointF f₀ f₁ hf` lies on `x₂ = 0`. -/
@[simp] theorem sidePointF_mem_coordLine (f₀ f₁ : K) (hf : ![f₀, f₁] ≠ 0) :
    sidePointF f₀ f₁ hf ∈ coordLine K 2 := (mem_coordLine_iff 2 _ _).mpr rfl

end ProjectivePlaneTriangle

/-! ### Section 2: Point Blowups of the Affine and Projective Planes -/

section PointBlowups

/-- Blowup of `K × K` at `(0, 0)`: `{ ((x, y), [a₀ : a₁]) ∈ (K × K) × ℙ¹_K | x a₁ = a₀ y }`. -/
def affineOriginBlowup (K : Type*) [Field K] : Set ((K × K) × ℙ K (Fin 2 → K)) :=
  { p | ∀ v ∈ p.2.submodule, p.1.1 * v 1 = v 0 * p.1.2 }
/-- Definitional unfolding of `affineOriginBlowup`. -/
theorem affineOriginBlowup_def (K : Type*) [Field K] :
    affineOriginBlowup K = { p | ∀ v ∈ p.2.submodule, p.1.1 * v 1 = v 0 * p.1.2 } := rfl
/-- Membership in `affineOriginBlowup K` in arbitrary homogeneous coordinates on `ℙ¹_K`. -/
theorem mk_mem_affineOriginBlowup_iff {K : Type*} [Field K] (x y : K)
    {v : Fin 2 → K} (hv : v ≠ 0) :
    ((x, y), Projectivization.mk K v hv) ∈ affineOriginBlowup K ↔ x * v 1 = v 0 * y := by
  rw [affineOriginBlowup_def, Set.mem_ofPred, Projectivization.submodule_mk]
  refine ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v), fun h w hw ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp only [Pi.smul_apply, smul_eq_mul]
  calc x * (c * v 1) = c * (x * v 1) := by ring
  _ = (c * v 0) * y := by rw [h]; ring
/-- Membership of `((x, y), [a₀ : a₁])` in `affineOriginBlowup K` holds iff `x * a₁ = a₀ * y`. -/
@[simp] theorem mem_affineOriginBlowup_iff {K : Type*} [Field K] (x y a₀ a₁ : K)
    (ha : ![a₀, a₁] ≠ 0) :
    ((x, y), Projectivization.mk K ![a₀, a₁] ha) ∈ affineOriginBlowup K ↔ x * a₁ = a₀ * y :=
  mk_mem_affineOriginBlowup_iff x y ha
/-- Blowdown equivalence between `affineOriginBlowup K \ E` and `(K × K) \ {(0, 0)}`. -/
def affineOriginBlowupComplEquiv (K : Type*) [Field K] :
    { p : affineOriginBlowup K // p.1.1 ≠ (0, 0) } ≃ { q : K × K // q ≠ (0, 0) } where
  toFun p := ⟨p.1.1.1, p.2⟩
  invFun q :=
    ⟨⟨(q.1, Projectivization.mk K ![q.1.1, q.1.2] ((vec2_pair_ne_zero_iff q.1.1 q.1.2).mpr q.2)),
      (mem_affineOriginBlowup_iff q.1.1 q.1.2 q.1.1 q.1.2
        ((vec2_pair_ne_zero_iff q.1.1 q.1.2).mpr q.2)).mpr rfl⟩, q.2⟩
  left_inv p := by
    rcases p with ⟨⟨⟨⟨x, y⟩, l⟩, hp⟩, hxy⟩
    induction l using Projectivization.ind with | h v hv =>
    have hv' : ![v 0, v 1] ≠ 0 := by rwa [vec2_eq_vec]
    have hp' : x * v 1 = y * v 0 := ((mk_mem_affineOriginBlowup_iff x y hv).mp hp).trans
      (mul_comm _ _)
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext rfl ?_
    exact ((mk_vec2_eq_mk_vec2_iff ((vec2_pair_ne_zero_iff x y).mpr hxy) hv').mpr hp').trans
      (by congr 1; exact vec2_eq_vec v)
  right_inv _ := rfl
/-- Evaluating `affineOriginBlowupComplEquiv` extracts the base point in `(K × K) \ {(0, 0)}`. -/
@[simp] theorem affineOriginBlowupComplEquiv_apply {K : Type*} [Field K]
    (p : { p : affineOriginBlowup K // p.1.1 ≠ (0, 0) }) :
    (affineOriginBlowupComplEquiv K p : K × K) = p.1.1.1 := rfl
/-- The inverse of `affineOriginBlowupComplEquiv` sends `(x, y) ≠ (0, 0)` to `((x, y), [x : y])`. -/
@[simp] theorem affineOriginBlowupComplEquiv_symm_apply {K : Type*} [Field K]
    (q : { q : K × K // q ≠ (0, 0) }) :
    ((affineOriginBlowupComplEquiv K).symm q : (K × K) × ℙ K (Fin 2 → K)) =
      (q.1, Projectivization.mk K ![q.1.1, q.1.2]
        ((vec2_pair_ne_zero_iff q.1.1 q.1.2).mpr q.2)) := rfl
/-- The exceptional locus of `affineOriginBlowup K` over `(0, 0)` is equivalent to `ℙ¹_K`. -/
def affineOriginBlowupExceptionalEquiv (K : Type*) [Field K] :
    { p : affineOriginBlowup K // p.1.1 = (0, 0) } ≃ ℙ K (Fin 2 → K) where
  toFun p := p.1.1.2
  invFun l := ⟨⟨((0, 0), l), fun v _ ↦ by simp⟩, rfl⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext p.2.symm rfl))
  right_inv _ := rfl
/-- Evaluating `affineOriginBlowupExceptionalEquiv` projects onto the `ℙ¹_K` coordinate. -/
@[simp] theorem affineOriginBlowupExceptionalEquiv_apply {K : Type*} [Field K]
    (p : { p : affineOriginBlowup K // p.1.1 = (0, 0) }) :
    affineOriginBlowupExceptionalEquiv K p = p.1.1.2 := rfl
/-- Evaluating the inverse of `affineOriginBlowupExceptionalEquiv` at `l` gives `((0, 0), l)`. -/
@[simp] theorem affineOriginBlowupExceptionalEquiv_symm_apply {K : Type*} [Field K]
    (l : ℙ K (Fin 2 → K)) :
    ((affineOriginBlowupExceptionalEquiv K).symm l : (K × K) × ℙ K (Fin 2 → K)) =
      ((0, 0), l) := rfl
/-- The chart `a₀ ≠ 0` of `affineOriginBlowup K`, identifying it with `K × K`. -/
noncomputable def affineOriginBlowupChartZeroEquiv (K : Type*) [Field K] :
    { p : affineOriginBlowup K // p.1.2 ∈ Projectivization.affineOpen 0 } ≃ K × K where
  toFun p := (p.1.1.1.1, Projectivization.affineChart (0 : Fin 2) p.1.1.2 0)
  invFun q := ⟨⟨((q.1, q.2 * q.1), Projectivization.mk K ![1, q.2] (vec2_one_fst_ne_zero q.2)),
      (mem_affineOriginBlowup_iff q.1 (q.2 * q.1) 1 q.2 (vec2_one_fst_ne_zero q.2)).mpr
        (by ring)⟩,
      (Projectivization.mk_mem_affineOpen_iff 0 ![1, q.2] (vec2_one_fst_ne_zero q.2)).mpr
        (by simp)⟩
  left_inv p := by
    rcases p with ⟨⟨⟨⟨x, y⟩, l⟩, hp⟩, hl⟩
    induction l using Projectivization.ind with | h v hv =>
    have hv0 : v 0 ≠ 0 := (Projectivization.mk_mem_affineOpen_iff 0 v hv).mp hl
    have hxy : x * v 1 = v 0 * y := (mk_mem_affineOriginBlowup_iff x y hv).mp hp
    have hv' : ![v 0, v 1] ≠ 0 := by rwa [vec2_eq_vec]
    have ha1 : Projectivization.affineChart (0 : Fin 2) (Projectivization.mk K v hv) 0 =
        v 1 / v 0 := by rw [Projectivization.affineChart_mk]; rfl
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext (Prod.ext rfl ?_) ?_
    · change Projectivization.affineChart (0 : Fin 2) (Projectivization.mk K v hv) 0 * x = y
      rw [ha1]
      calc (v 1 / v 0) * x = (x * v 1) / v 0 := by ring
      _ = y := by rw [hxy, mul_div_cancel_left₀ y hv0]
    · change Projectivization.mk K ![1, Projectivization.affineChart (0 : Fin 2)
        (Projectivization.mk K v hv) 0] _ = Projectivization.mk K v hv
      refine ((mk_vec2_eq_mk_vec2_iff _ hv').mpr ?_).trans (by congr 1; exact vec2_eq_vec v)
      rw [one_mul, ha1, div_mul_cancel₀ _ hv0]
  right_inv q := by
    refine Prod.ext rfl ?_
    change Projectivization.affineChart (0 : Fin 2)
      (Projectivization.mk K ![1, q.2] (vec2_one_fst_ne_zero q.2)) 0 = q.2
    rw [Projectivization.affineChart_mk]; simp
/-- Evaluating `affineOriginBlowupChartZeroEquiv` on `((x, a₁ * x), [1 : a₁])` returns `(x, a₁)`.
-/
@[simp] theorem affineOriginBlowupChartZeroEquiv_apply_mk {K : Type*} [Field K] (x a₁ : K)
    (ha : ![1, a₁] ≠ 0) (hp : ((x, a₁ * x), Projectivization.mk K ![1, a₁] ha) ∈
      affineOriginBlowup K)
    (hopen : Projectivization.mk K ![1, a₁] ha ∈ Projectivization.affineOpen 0) :
    affineOriginBlowupChartZeroEquiv K ⟨⟨((x, a₁ * x), Projectivization.mk K ![1, a₁] ha), hp⟩,
      hopen⟩ = (x, a₁) := by
  refine Prod.ext rfl ?_
  change Projectivization.affineChart (0 : Fin 2) (Projectivization.mk K ![1, a₁] ha) 0 = a₁
  rw [Projectivization.affineChart_mk]; simp
/-- Inverse of `affineOriginBlowupChartZeroEquiv` sends `(x, a₁)` to `((x, a₁ * x), [1 : a₁])`. -/
@[simp] theorem affineOriginBlowupChartZeroEquiv_symm_apply {K : Type*} [Field K] (x a₁ : K) :
    ((affineOriginBlowupChartZeroEquiv K).symm (x, a₁) : (K × K) × ℙ K (Fin 2 → K)) =
      ((x, a₁ * x), Projectivization.mk K ![1, a₁] (vec2_one_fst_ne_zero a₁)) := rfl
/-- Blowup of `ℙ²_K` at `[0 : 0 : 1]`: `{ ([x₀ : x₁ : x₂], [y₀ : y₁]) | x₀ y₁ = x₁ y₀ }`. -/
def projPlaneOriginBlowup (K : Type*) [Field K] : Set (ℙ K (Fin 3 → K) × ℙ K (Fin 2 → K)) :=
  { p | ∀ x ∈ p.1.submodule, ∀ y ∈ p.2.submodule, x 0 * y 1 = x 1 * y 0 }
/-- Definitional unfolding of `projPlaneOriginBlowup`. -/
theorem projPlaneOriginBlowup_def (K : Type*) [Field K] : projPlaneOriginBlowup K =
      { p | ∀ x ∈ p.1.submodule, ∀ y ∈ p.2.submodule, x 0 * y 1 = x 1 * y 0 } := rfl
/-- Membership in `projPlaneOriginBlowup K` in arbitrary homogeneous coordinates. -/
theorem mk_mem_projPlaneOriginBlowup_iff {K : Type*} [Field K]
    {x : Fin 3 → K} {y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (Projectivization.mk K x hx, Projectivization.mk K y hy) ∈ projPlaneOriginBlowup K ↔
      x 0 * y 1 = x 1 * y 0 := by
  rw [projPlaneOriginBlowup_def, Set.mem_ofPred,
    Projectivization.submodule_mk, Projectivization.submodule_mk]
  refine ⟨fun h ↦ h x (Submodule.mem_span_singleton_self x) y (Submodule.mem_span_singleton_self y),
    fun h u hu v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [Pi.smul_apply, smul_eq_mul]
  calc (a * x 0) * (b * y 1) = (a * b) * (x 0 * y 1) := by ring
  _ = (a * x 1) * (b * y 0) := by rw [h]; ring
/-- Coordinate characterization of `projPlaneOriginBlowup K`: `x₀ * y₁ = x₁ * y₀`. -/
@[simp] theorem mem_projPlaneOriginBlowup_iff {K : Type*} [Field K] (x₀ x₁ x₂ y₀ y₁ : K)
    (hx : ![x₀, x₁, x₂] ≠ 0) (hy : ![y₀, y₁] ≠ 0) :
    (Projectivization.mk K ![x₀, x₁, x₂] hx, Projectivization.mk K ![y₀, y₁] hy) ∈
      projPlaneOriginBlowup K ↔ x₀ * y₁ = x₁ * y₀ := mk_mem_projPlaneOriginBlowup_iff hx hy
/-- Restricting `projPlaneOriginBlowup K` to `x₂ ≠ 0` recovers `affineOriginBlowup K`. -/
noncomputable def projPlaneOriginBlowupAffineChartEquiv (K : Type*) [Field K] :
    { p : projPlaneOriginBlowup K // p.1.1 ∈ Projectivization.affineOpen 2 } ≃
      affineOriginBlowup K where
  toFun p := ⟨((Projectivization.affineChart (2 : Fin 3) p.1.1.1 0,
        Projectivization.affineChart (2 : Fin 3) p.1.1.1 1), p.1.1.2), by
      rcases p with ⟨⟨⟨P, l⟩, hp⟩, _⟩
      induction P using Projectivization.ind with | h u hu =>
      induction l using Projectivization.ind with | h v hv =>
      rw [mk_mem_projPlaneOriginBlowup_iff] at hp; rw [mk_mem_affineOriginBlowup_iff]
      have h0 : Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K u hu) 0 =
          u 0 / u 2 := by rw [Projectivization.affineChart_mk]; rfl
      have h1 : Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K u hu) 1 =
          u 1 / u 2 := by rw [Projectivization.affineChart_mk]; rfl
      rw [h0, h1]
      calc (u 0 / u 2) * v 1 = (u 0 * v 1) / u 2 := by ring
      _ = v 0 * (u 1 / u 2) := by rw [hp]; ring⟩
  invFun q :=
    ⟨⟨(Projectivization.mk K ![q.1.1.1, q.1.1.2, 1] (vec3_one_thd_ne_zero q.1.1.1 q.1.1.2),
        q.1.2), by
        rcases q with ⟨⟨⟨x, y⟩, l⟩, hq⟩
        induction l using Projectivization.ind with | h v hv =>
        rw [mk_mem_affineOriginBlowup_iff] at hq
        exact (mk_mem_projPlaneOriginBlowup_iff _ hv).mpr (by simpa [mul_comm] using hq)⟩,
      (Projectivization.mk_mem_affineOpen_iff 2 ![q.1.1.1, q.1.1.2, 1]
        (vec3_one_thd_ne_zero q.1.1.1 q.1.1.2)).mpr (by simp)⟩
  left_inv p := by
    rcases p with ⟨⟨⟨P, l⟩, hp⟩, hP⟩
    induction P using Projectivization.ind with | h u hu =>
    rw [Projectivization.mk_mem_affineOpen_iff] at hP
    have hu' : ![u 0, u 1, u 2] ≠ 0 := by rwa [vec3_eq_vec]
    have h0 : Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K u hu) 0 =
        u 0 / u 2 := by rw [Projectivization.affineChart_mk]; rfl
    have h1 : Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K u hu) 1 =
        u 1 / u 2 := by rw [Projectivization.affineChart_mk]; rfl
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext ?_ rfl
    change Projectivization.mk K
      ![Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K u hu) 0,
        Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K u hu) 1, 1] _ =
      Projectivization.mk K u hu
    refine (mk_vec3_eq_mk_vec3_of_scale _ hu' hP (by rw [h0, mul_div_cancel₀ _ hP])
      (by rw [h1, mul_div_cancel₀ _ hP]) (mul_one _)).trans (by congr 1; exact vec3_eq_vec u)
  right_inv q := by
    rcases q with ⟨⟨⟨x, y⟩, l⟩, hq⟩
    apply Subtype.ext; refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Projectivization.affineChart (2 : Fin 3)
        (Projectivization.mk K ![x, y, 1] (vec3_one_thd_ne_zero x y)) 0 = x
      rw [Projectivization.affineChart_mk]; simp
    · change Projectivization.affineChart (2 : Fin 3)
        (Projectivization.mk K ![x, y, 1] (vec3_one_thd_ne_zero x y)) 1 = y
      rw [Projectivization.affineChart_mk]; simp [Fin.succAbove]
/-- `projPlaneOriginBlowupAffineChartEquiv` sends `([x : y : 1], l)` to `((x, y), l)`. -/
@[simp] theorem projPlaneOriginBlowupAffineChartEquiv_apply_mk {K : Type*} [Field K] (x y : K)
    (l : ℙ K (Fin 2 → K)) (hx : ![x, y, 1] ≠ 0)
    (hp : (Projectivization.mk K ![x, y, 1] hx, l) ∈ projPlaneOriginBlowup K)
    (hopen : Projectivization.mk K ![x, y, 1] hx ∈ Projectivization.affineOpen 2) :
    (projPlaneOriginBlowupAffineChartEquiv K
      ⟨⟨(Projectivization.mk K ![x, y, 1] hx, l), hp⟩, hopen⟩ :
        (K × K) × ℙ K (Fin 2 → K)) = ((x, y), l) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K ![x, y, 1] hx) 0 = x
    rw [Projectivization.affineChart_mk]; simp
  · change Projectivization.affineChart (2 : Fin 3) (Projectivization.mk K ![x, y, 1] hx) 1 = y
    rw [Projectivization.affineChart_mk]; simp [Fin.succAbove]
/-- Inverse of `projPlaneOriginBlowupAffineChartEquiv` sends `((x, y), l)` to `([x : y : 1], l)`. -/
@[simp] theorem projPlaneOriginBlowupAffineChartEquiv_symm_apply {K : Type*} [Field K]
    (q : affineOriginBlowup K) : ((projPlaneOriginBlowupAffineChartEquiv K).symm q :
        ℙ K (Fin 3 → K) × ℙ K (Fin 2 → K)) =
      (Projectivization.mk K ![q.1.1.1, q.1.1.2, 1] (vec3_one_thd_ne_zero q.1.1.1 q.1.1.2),
        q.1.2) := rfl

section SchemeOriginBlowup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The scheme origin blowup embeds via `originBlowupIncidenceHom K 1`. -/
theorem schemeOriginBlowupIncidenceClosedImmersion (K : Type*) [Field K] :
    IsClosedImmersion (originBlowupIncidenceHom K 1) := inferInstance
/-- Chart `0` of `originBlowup K 1` is isomorphic to `Spec K[x, a₁]`. -/
noncomputable def schemeOriginBlowupChartZeroIso (K : Type*) [Field K] :
    Spec (.of (MvPolynomial (Fin (1 + 1)) K)) ≅
      Spec (.of ((originIdeal K 1).affineBlowup (MvPolynomial.X (R := K) (0 : Fin (1 + 1)))
        (Localization.Away (MvPolynomial.X (R := K) (0 : Fin (1 + 1)))))) :=
  originBlowupChartIso K 1 0
/-- `schemeOriginBlowupChartZeroIso K` coincides with `originBlowupChartIso K 1 0`. -/
theorem schemeOriginBlowupChartZeroIso_eq (K : Type*) [Field K] :
    schemeOriginBlowupChartZeroIso K = originBlowupChartIso K 1 0 := rfl
/-- Action of `originBlowupChartAlgEquiv K 1 0` on generators `X 0` and `X 1`. -/
theorem schemeOriginBlowupChartZero_algEquiv_coords (K : Type*) [Field K] :
    originBlowupChartAlgEquiv K 1 0 (MvPolynomial.X (0 : Fin (1 + 1))) =
        algebraMap (MvPolynomial (Fin (1 + 1)) K) _ (MvPolynomial.X (0 : Fin (1 + 1))) ∧
      originBlowupChartAlgEquiv K 1 0 (MvPolynomial.X (1 : Fin (1 + 1))) =
        ⟨TauCeti.Localization.divBy (MvPolynomial.X (1 : Fin (1 + 1)))
            (MvPolynomial.X (0 : Fin (1 + 1))),
          Ideal.divBy_mem_affineBlowup (X_mem_originIdeal K 1 1)⟩ ∧
      (originBlowupChartAlgEquiv K 1 0).symm
        (algebraMap (MvPolynomial (Fin (1 + 1)) K) _ (MvPolynomial.X (1 : Fin (1 + 1)))) =
        MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1)) :=
  ⟨originBlowupChartAlgEquiv_apply_X_self K 1 0,
   originBlowupChartAlgEquiv_apply_X_of_ne K 1 (by decide),
   originBlowupChartAlgEquiv_symm_algebraMap_X_of_ne K 1 (by decide)⟩
/-- On chart `0`, the first projection is induced by `x ↦ x, y ↦ x * a₁`. -/
theorem schemeOriginBlowupChartZero_incidence_fst (K : Type*) [Field K] :
    originBlowupChartι K 1 0 ≫ originBlowupIncidenceHom K 1 ≫ pullback.fst
          (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (1 + 1)) K))))
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) K)) =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (R := K)
          ![MvPolynomial.X (0 : Fin (1 + 1)),
            MvPolynomial.X (0 : Fin (1 + 1)) * MvPolynomial.X (1 : Fin (1 + 1))]).toRingHom) := by
  have hfst : originBlowupChartι K 1 0 ≫ originBlowupIncidenceHom K 1 ≫ pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (1 + 1)) K))))
        (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) K)) =
      originBlowupChartι K 1 0 ≫ originBlowupToAffineSpace K 1 := by
    convert congrArg (originBlowupChartι K 1 0 ≫ ·) (originBlowupIncidenceHom_fst K 1)
  rw [hfst, originBlowupChartι_toAffineSpace K 1 0]
  congr 2; exact RingHom.ext fun f ↦ congrArg (fun g ↦ MvPolynomial.aeval g f) (fin2_ext rfl rfl)
private lemma proj_awayι_congr {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d : ℕ} {f g : A} (hfg : f = g)
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) (hd : 0 < d) :
    Proj.awayι 𝒜 f hf hd = eqToHom (by subst hfg; rfl) ≫ Proj.awayι 𝒜 g hg hd := by
  subst hfg; simp
private lemma spec_map_comp_ringEquiv {A B C : Type _} [CommRing A] [CommRing B] [CommRing C]
    (e : A ≃+* B) (f : B →+* C) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map e.toCommRingCatIso.hom =
      Spec.map (CommRingCat.ofHom (f.comp (e : A →+* B))) := by
  rw [← Spec.map_comp]; congr 1
private lemma assoc4 {𝒞 : Type*} [Category 𝒞] {X₁ X₂ X₃ X₄ X₅ : 𝒞}
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : X₃ ⟶ X₄) (k : X₄ ⟶ X₅) :
    f ≫ ((g ≫ h) ≫ k) = f ≫ g ≫ h ≫ k := by
  simp only [Category.assoc]
set_option maxHeartbeats 800000 in
-- Scheme/Proj morphism composition elaboration requires extra heartbeats.
/-- On chart `0`, the second projection factors through `D₊(X₀)` via `X₁ / X₀ ↦ a₁`. -/
theorem schemeOriginBlowupChartZero_incidence_snd (K : Type*) [Field K] :
    originBlowupChartι K 1 0 ≫ originBlowupIncidenceHom K 1 ≫ pullback.snd
          (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (1 + 1)) K))))
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) K)) =
      Spec.map (CommRingCat.ofHom
        ((originBlowupChartAlgEquiv K 1 0).symm.toRingHom.comp
          (reesAlgebra.awayEquivAffineBlowup
            (Localization.Away (MvPolynomial.X (R := K) (0 : Fin (1 + 1))))
            (X_mem_originIdeal K 1 0)).toRingEquiv.toRingHom)) ≫
        eqToHom (by rw [originBlowupRadialHom_X K 1 0]) ≫ Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (originBlowupRadialHom K 1)
            (MvPolynomial.X (R := K) (0 : Fin (1 + 1))))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) K)
          (MvPolynomial.X (R := K) (0 : Fin (1 + 1)))
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
            (MvPolynomial.isHomogeneous_X K (0 : Fin (1 + 1)))) one_pos := by
  have hsnd : originBlowupChartι K 1 0 ≫ originBlowupIncidenceHom K 1 ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (1 + 1)) K))))
        (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) K)) =
      originBlowupChartι K 1 0 ≫ originBlowupToProjSpace K 1 := by
    convert congrArg (originBlowupChartι K 1 0 ≫ ·) (originBlowupIncidenceHom_snd K 1)
  have h1 : originBlowupChartι K 1 0 ≫ originBlowupToProjSpace K 1 =
      ((originBlowupChartIso K 1 0).hom ≫ Spec.map (reesAlgebra.awayEquivAffineBlowup
          (Localization.Away (MvPolynomial.X (R := K) (0 : Fin (1 + 1))))
          (X_mem_originIdeal K 1 0)).toRingEquiv.toCommRingCatIso.hom) ≫
        (Proj.awayι (reesAlgebra.grade (originIdeal K 1))
          (reesAlgebra.monomialDegreeOne (X_mem_originIdeal K 1 0))
          (reesAlgebra.monomialDegreeOne_mem_grade (X_mem_originIdeal K 1 0)) one_pos ≫
        Proj.map (originBlowupRadialHom K 1) (irrelevant_le_map_originBlowupRadialHom K 1)) := by
    rw [originBlowupChartι_def, TauCeti.AlgebraicGeometry.affineBlowupι_def,
      originBlowupToProjSpace_def]
    erw [Category.assoc]
  have haway : Proj.awayι (reesAlgebra.grade (originIdeal K 1))
          (reesAlgebra.monomialDegreeOne (X_mem_originIdeal K 1 0))
          (reesAlgebra.monomialDegreeOne_mem_grade (X_mem_originIdeal K 1 0)) one_pos =
        eqToHom (by rw [originBlowupRadialHom_X K 1 0]) ≫
          Proj.awayι (reesAlgebra.grade (originIdeal K 1))
            ((originBlowupRadialHom K 1) (MvPolynomial.X (R := K) (0 : Fin (1 + 1))))
            ((originBlowupRadialHom K 1).map_mem
              ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                (MvPolynomial.isHomogeneous_X K (0 : Fin (1 + 1))))) one_pos :=
    proj_awayι_congr (reesAlgebra.grade (originIdeal K 1)) (originBlowupRadialHom_X K 1 0).symm
      (reesAlgebra.monomialDegreeOne_mem_grade (X_mem_originIdeal K 1 0)) _ one_pos
  have h2 : Proj.awayι (reesAlgebra.grade (originIdeal K 1))
          (reesAlgebra.monomialDegreeOne (X_mem_originIdeal K 1 0))
          (reesAlgebra.monomialDegreeOne_mem_grade (X_mem_originIdeal K 1 0)) one_pos ≫
        Proj.map (originBlowupRadialHom K 1) (irrelevant_le_map_originBlowupRadialHom K 1) =
      (eqToHom (by rw [originBlowupRadialHom_X K 1 0]) ≫ Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (originBlowupRadialHom K 1)
            (MvPolynomial.X (R := K) (0 : Fin (1 + 1)))))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) K)
          (MvPolynomial.X (R := K) (0 : Fin (1 + 1)))
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
            (MvPolynomial.isHomogeneous_X K (0 : Fin (1 + 1)))) one_pos := by
    rw [haway, Category.assoc, Proj.awayι_comp_map (originBlowupRadialHom K 1)
      (irrelevant_le_map_originBlowupRadialHom K 1) one_pos
      (MvPolynomial.X (R := K) (0 : Fin (1 + 1))) ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
        (MvPolynomial.isHomogeneous_X K (0 : Fin (1 + 1)))), ← Category.assoc]
  have hchart :
      (originBlowupChartIso K 1 0).hom ≫ Spec.map (reesAlgebra.awayEquivAffineBlowup
          (Localization.Away (MvPolynomial.X (R := K) (0 : Fin (1 + 1))))
          (X_mem_originIdeal K 1 0)).toRingEquiv.toCommRingCatIso.hom =
        Spec.map (CommRingCat.ofHom
          ((originBlowupChartAlgEquiv K 1 0).symm.toRingHom.comp
            (reesAlgebra.awayEquivAffineBlowup
              (Localization.Away (MvPolynomial.X (R := K) (0 : Fin (1 + 1))))
              (X_mem_originIdeal K 1 0)).toRingEquiv.toRingHom)) := by
    rw [originBlowupChartIso_hom K 1 0]
    exact spec_map_comp_ringEquiv _ _
  calc
    _ = originBlowupChartι K 1 0 ≫ originBlowupToProjSpace K 1 := hsnd
    _ = _ := h1
    _ = _ := congrArg₂ (· ≫ ·) hchart h2
    _ = _ := assoc4 _ _ _ _

end SchemeOriginBlowup

end PointBlowups

/-! ### Section 3: The del Pezzo Surface of Degree Six and Ceva's Cubic Hypersurface -/

section DelPezzoSix

/-- Del Pezzo surface of degree six `S ⊂ ℙ²_K × (ℙ¹_K)³` cut out by `xᵢ`–side equations. -/
def delPezzoSixIncidence (K : Type*) [Field K] :
    Set (ℙ K (Fin 3 → K) × (Fin 3 → ℙ K (Fin 2 → K))) := { p | ∀ x ∈ p.1.submodule,
    (∀ d ∈ (p.2 0).submodule, x 1 * d 1 = x 2 * d 0) ∧
    (∀ e ∈ (p.2 1).submodule, x 2 * e 1 = x 0 * e 0) ∧
    (∀ f ∈ (p.2 2).submodule, x 0 * f 1 = x 1 * f 0) }
/-- Definitional unfolding of `delPezzoSixIncidence`. -/
theorem delPezzoSixIncidence_def (K : Type*) [Field K] : delPezzoSixIncidence K =
      { p | ∀ x ∈ p.1.submodule, (∀ d ∈ (p.2 0).submodule, x 1 * d 1 = x 2 * d 0) ∧
        (∀ e ∈ (p.2 1).submodule, x 2 * e 1 = x 0 * e 0) ∧
        (∀ f ∈ (p.2 2).submodule, x 0 * f 1 = x 1 * f 0) } := rfl
private lemma forall_line_eq_iff {K : Type*} [Field K]
    {x : Fin 3 → K} {y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) (i j : Fin 3) (k l : Fin 2) :
    (∀ u ∈ (Projectivization.mk K x hx).submodule,
      ∀ v ∈ (Projectivization.mk K y hy).submodule, u i * v k = u j * v l) ↔
      x i * y k = x j * y l := by
  rw [Projectivization.submodule_mk, Projectivization.submodule_mk]
  refine ⟨fun h ↦ h x (Submodule.mem_span_singleton_self x) y (Submodule.mem_span_singleton_self y),
    fun hxy u hu v hv ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [Pi.smul_apply, smul_eq_mul]
  calc (a * x i) * (b * y k) = (a * b) * (x i * y k) := by ring
  _ = (a * x j) * (b * y l) := by rw [hxy]; ring
/-- Membership in `delPezzoSixIncidence K` in arbitrary homogeneous coordinates. -/
theorem mk_mem_delPezzoSixIncidence_iff {K : Type*} [Field K]
    {x : Fin 3 → K} {d e f : Fin 2 → K} (hx : x ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    (Projectivization.mk K x hx,
      ![Projectivization.mk K d hd, Projectivization.mk K e he, Projectivization.mk K f hf]) ∈
      delPezzoSixIncidence K ↔
      x 1 * d 1 = x 2 * d 0 ∧ x 2 * e 1 = x 0 * e 0 ∧ x 0 * f 1 = x 1 * f 0 := by
  rw [delPezzoSixIncidence_def, Set.mem_ofPred]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := forall_line_eq_iff hx hd 1 2 1 0
  have h2 := forall_line_eq_iff hx he 2 0 1 0
  have h3 := forall_line_eq_iff hx hf 0 1 1 0
  exact ⟨fun h ↦ ⟨h1.mp fun u hu v hv ↦ (h u hu).1 v hv,
      h2.mp fun u hu v hv ↦ (h u hu).2.1 v hv, h3.mp fun u hu v hv ↦ (h u hu).2.2 v hv⟩,
    fun ⟨hd', he', hf'⟩ u hu ↦ ⟨h1.mpr hd' u hu, h2.mpr he' u hu, h3.mpr hf' u hu⟩⟩
/-- Coordinate characterization of `delPezzoSixIncidence K`. -/
@[simp] theorem mem_delPezzoSixIncidence_iff {K : Type*} [Field K]
    (x₀ x₁ x₂ d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hx : ![x₀, x₁, x₂] ≠ 0) (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    (Projectivization.mk K ![x₀, x₁, x₂] hx, ![Projectivization.mk K ![d₀, d₁] hd,
        Projectivization.mk K ![e₀, e₁] he,
        Projectivization.mk K ![f₀, f₁] hf]) ∈ delPezzoSixIncidence K ↔
      x₁ * d₁ = x₂ * d₀ ∧ x₂ * e₁ = x₀ * e₀ ∧ x₀ * f₁ = x₁ * f₀ := by
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    mk_mem_delPezzoSixIncidence_iff hx hd he hf
private lemma mem_joinLine_vertexA_iff {K : Type*} [Field K] {x : Fin 3 → K} (hx : x ≠ 0)
    (d₀ d₁ : K) (hd : ![d₀, d₁] ≠ 0) : Projectivization.mk K x hx ∈
        Projectivization.joinLine (triangleVertexA K) (sidePointD d₀ d₁ hd) ↔
      x 1 * d₁ = x 2 * d₀ := by
  rw [triangleVertexA, sidePointD, mem_joinLine_vecs_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ by subst h; simp; ring, fun h ↦ ?_⟩
  rcases (vec2_ne_zero_iff d₀ d₁).mp hd with hd0 | hd1
  · exact ⟨x 0, x 1 / d₀, fin3_ext (by simp) (by simp [div_mul_cancel₀ _ hd0])
      (by simp [div_mul_eq_mul_div, h, mul_div_cancel_right₀ _ hd0])⟩
  · exact ⟨x 0, x 2 / d₁, fin3_ext (by simp)
      (by simp [div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ hd1])
      (by simp [div_mul_cancel₀ _ hd1])⟩
private lemma mem_joinLine_vertexB_iff {K : Type*} [Field K] {x : Fin 3 → K} (hx : x ≠ 0)
    (e₀ e₁ : K) (he : ![e₀, e₁] ≠ 0) : Projectivization.mk K x hx ∈
        Projectivization.joinLine (triangleVertexB K) (sidePointE e₀ e₁ he) ↔
      x 2 * e₁ = x 0 * e₀ := by
  rw [triangleVertexB, sidePointE, mem_joinLine_vecs_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ by subst h; simp; ring, fun h ↦ ?_⟩
  rcases (vec2_ne_zero_iff e₀ e₁).mp he with he0 | he1
  · exact ⟨x 1, x 2 / e₀, fin3_ext (by simp [div_mul_eq_mul_div, h, mul_div_cancel_right₀ _ he0])
      (by simp) (by simp [div_mul_cancel₀ _ he0])⟩
  · exact ⟨x 1, x 0 / e₁, fin3_ext (by simp [div_mul_cancel₀ _ he1]) (by simp)
      (by simp [div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ he1])⟩
private lemma mem_joinLine_vertexC_iff {K : Type*} [Field K] {x : Fin 3 → K} (hx : x ≠ 0)
    (f₀ f₁ : K) (hf : ![f₀, f₁] ≠ 0) : Projectivization.mk K x hx ∈
        Projectivization.joinLine (triangleVertexC K) (sidePointF f₀ f₁ hf) ↔
      x 0 * f₁ = x 1 * f₀ := by
  rw [triangleVertexC, sidePointF, mem_joinLine_vecs_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ by subst h; simp; ring, fun h ↦ ?_⟩
  rcases (vec2_ne_zero_iff f₀ f₁).mp hf with hf0 | hf1
  · exact ⟨x 2, x 0 / f₀, fin3_ext (by simp [div_mul_cancel₀ _ hf0])
      (by simp [div_mul_eq_mul_div, h, mul_div_cancel_right₀ _ hf0]) (by simp)⟩
  · exact ⟨x 2, x 1 / f₁, fin3_ext
      (by simp [div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ hf1])
      (by simp [div_mul_cancel₀ _ hf1]) (by simp)⟩
/-- Geometric incidence characterization: `(P, ([d₀:d₁], [e₀:e₁], [f₀:f₁]))` lies in
`delPezzoSixIncidence K` iff `P` lies on the three lines joining `[1:0:0]` to `[0:d₀:d₁]`,
`[0:1:0]` to `[e₁:0:e₀]`, and `[0:0:1]` to `[f₀:f₁:0]`. -/
theorem mem_delPezzoSixIncidence_iff_mem_lines {K : Type*} [Field K]
    (P : ℙ K (Fin 3 → K)) (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    (P, ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
          Projectivization.mk K ![f₀, f₁] hf]) ∈ delPezzoSixIncidence K ↔
      P ∈ Projectivization.joinLine (triangleVertexA K) (sidePointD d₀ d₁ hd) ∧
      P ∈ Projectivization.joinLine (triangleVertexB K) (sidePointE e₀ e₁ he) ∧
      P ∈ Projectivization.joinLine (triangleVertexC K) (sidePointF f₀ f₁ hf) := by
  induction P using Projectivization.ind with | h x hx =>
  rw [mk_mem_delPezzoSixIncidence_iff, mem_joinLine_vertexA_iff hx,
    mem_joinLine_vertexB_iff hx, mem_joinLine_vertexC_iff hx]; rfl
/-- The Ceva cubic hypersurface `H ⊂ (ℙ¹_K)³` defined by `d₀ * e₀ * f₀ = d₁ * e₁ * f₁`. -/
def cevaCubicHypersurface (K : Type*) [Field K] : Set (Fin 3 → ℙ K (Fin 2 → K)) :=
  { l | ∀ d ∈ (l 0).submodule, ∀ e ∈ (l 1).submodule, ∀ f ∈ (l 2).submodule,
    d 0 * e 0 * f 0 = d 1 * e 1 * f 1 }
/-- Definitional unfolding of `cevaCubicHypersurface`. -/
theorem cevaCubicHypersurface_def (K : Type*) [Field K] : cevaCubicHypersurface K =
      { l | ∀ d ∈ (l 0).submodule, ∀ e ∈ (l 1).submodule, ∀ f ∈ (l 2).submodule,
        d 0 * e 0 * f 0 = d 1 * e 1 * f 1 } := rfl
/-- Membership in `cevaCubicHypersurface K` in arbitrary homogeneous coordinates. -/
theorem mk_mem_cevaCubicHypersurface_iff {K : Type*} [Field K]
    {d e f : Fin 2 → K} (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    ![Projectivization.mk K d hd, Projectivization.mk K e he, Projectivization.mk K f hf] ∈
      cevaCubicHypersurface K ↔ d 0 * e 0 * f 0 = d 1 * e 1 * f 1 := by
  rw [cevaCubicHypersurface_def, Set.mem_ofPred]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Projectivization.submodule_mk]
  refine ⟨fun h ↦ h d (Submodule.mem_span_singleton_self d)
      e (Submodule.mem_span_singleton_self e) f (Submodule.mem_span_singleton_self f),
    fun h u hu v hv w hw ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp only [Pi.smul_apply, smul_eq_mul]
  calc (a * d 0) * (b * e 0) * (c * f 0) = (a * b * c) * (d 0 * e 0 * f 0) := by ring
  _ = (a * d 1) * (b * e 1) * (c * f 1) := by rw [h]; ring
/-- Coordinate characterization of `cevaCubicHypersurface K`: `d₀ * e₀ * f₀ = d₁ * e₁ * f₁`. -/
@[simp] theorem mem_cevaCubicHypersurface_iff {K : Type*} [Field K]
    (d₀ d₁ e₀ e₁ f₀ f₁ : K) (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] ∈ cevaCubicHypersurface K ↔
      d₀ * e₀ * f₀ = d₁ * e₁ * f₁ := by
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
    mk_mem_cevaCubicHypersurface_iff hd he hf
/-- The forgetful projection `π : ℙ²_K × (ℙ¹_K)³ → (ℙ¹_K)³`. -/
def delPezzoSixProj {K : Type*} [Field K] :
    ℙ K (Fin 3 → K) × (Fin 3 → ℙ K (Fin 2 → K)) → (Fin 3 → ℙ K (Fin 2 → K)) := Prod.snd
/-- Evaluating `delPezzoSixProj` returns the second component. -/
@[simp] theorem delPezzoSixProj_apply {K : Type*} [Field K]
    (p : ℙ K (Fin 3 → K) × (Fin 3 → ℙ K (Fin 2 → K))) : delPezzoSixProj p = p.2 := rfl
private lemma exists_mk_triple {K : Type*} [Field K] (l : Fin 3 → ℙ K (Fin 2 → K)) :
    ∃ (d₀ d₁ e₀ e₁ f₀ f₁ : K) (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0),
      l = ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
        Projectivization.mk K ![f₀, f₁] hf] := by
  obtain ⟨d, hd, hd0⟩ : ∃ (d : Fin 2 → K) (hd : d ≠ 0), Projectivization.mk K d hd = l 0 :=
    Projectivization.ind (fun d hd ↦ ⟨d, hd, rfl⟩) (l 0)
  obtain ⟨e, he, he0⟩ : ∃ (e : Fin 2 → K) (he : e ≠ 0), Projectivization.mk K e he = l 1 :=
    Projectivization.ind (fun e he ↦ ⟨e, he, rfl⟩) (l 1)
  obtain ⟨f, hf, hf0⟩ : ∃ (f : Fin 2 → K) (hf : f ≠ 0), Projectivization.mk K f hf = l 2 :=
    Projectivization.ind (fun f hf ↦ ⟨f, hf, rfl⟩) (l 2)
  refine ⟨d 0, d 1, e 0, e 1, f 0, f 1, by rwa [vec2_eq_vec], by rwa [vec2_eq_vec],
    by rwa [vec2_eq_vec], fin3_ext ?_ ?_ ?_⟩
  · rw [← hd0]; congr 1; exact (vec2_eq_vec d).symm
  · rw [← he0]; congr 1; exact (vec2_eq_vec e).symm
  · rw [← hf0]; congr 1; exact (vec2_eq_vec f).symm
/-- Every point on `delPezzoSixIncidence K` projects into `cevaCubicHypersurface K`. -/
theorem delPezzoSixProj_mem_cevaCubicHypersurface {K : Type*} [Field K]
    {p : ℙ K (Fin 3 → K) × (Fin 3 → ℙ K (Fin 2 → K))} (hp : p ∈ delPezzoSixIncidence K) :
    delPezzoSixProj p ∈ cevaCubicHypersurface K := by
  rcases p with ⟨P, l⟩
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  induction P using Projectivization.ind with | h x hx =>
  rw [mk_mem_delPezzoSixIncidence_iff] at hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  dsimp only [delPezzoSixProj]; rw [mem_cevaCubicHypersurface_iff]
  obtain ⟨h1, h2, h3⟩ := hp
  by_cases hx0 : x 0 ≠ 0
  · apply mul_left_cancel₀ hx0
    calc x 0 * (d₀ * e₀ * f₀) = d₀ * (x 0 * e₀) * f₀ := by ring
    _ = (x 2 * d₀) * e₁ * f₀ := by rw [← h2]; ring
    _ = d₁ * e₁ * (x 1 * f₀) := by rw [← h1]; ring
    _ = x 0 * (d₁ * e₁ * f₁) := by rw [← h3]; ring
  · have hx0' : x 0 = 0 := not_not.mp hx0
    have h3' : x 1 * f₀ = 0 := by rw [← h3, hx0', zero_mul]
    have h2' : x 2 * e₁ = 0 := by rw [h2, hx0', zero_mul]
    by_cases hx1 : x 1 ≠ 0
    · rw [(mul_eq_zero.mp h3').resolve_left hx1, mul_zero]
      rcases mul_eq_zero.mp h2' with hx2 | he1
      · simp [(mul_eq_zero.mp (by rw [h1, hx2, zero_mul])).resolve_left hx1]
      · simp [he1]
    · have hx1' : x 1 = 0 := not_not.mp hx1
      have hx2 : x 2 ≠ 0 := fun hx2 ↦ hx (fin3_ext hx0' hx1' hx2)
      simp [(mul_eq_zero.mp (by rw [← h1, hx1', zero_mul])).resolve_left hx2,
        (mul_eq_zero.mp h2').resolve_left hx2]
/-- First standard affine chart open `U₀ = { e₁ ≠ 0 ∧ f₀ ≠ 0 }` on `(ℙ¹_K)³`. -/
def cevaChartOpenZero (K : Type*) [Field K] : Set (Fin 3 → ℙ K (Fin 2 → K)) :=
  { l | l 1 ∈ Projectivization.affineOpen 1 ∧ l 2 ∈ Projectivization.affineOpen 0 }
/-- Second standard affine chart open `U₁ = { f₁ ≠ 0 ∧ d₀ ≠ 0 }` on `(ℙ¹_K)³`. -/
def cevaChartOpenOne (K : Type*) [Field K] : Set (Fin 3 → ℙ K (Fin 2 → K)) :=
  { l | l 2 ∈ Projectivization.affineOpen 1 ∧ l 0 ∈ Projectivization.affineOpen 0 }
/-- Third standard affine chart open `U₂ = { d₁ ≠ 0 ∧ e₀ ≠ 0 }` on `(ℙ¹_K)³`. -/
def cevaChartOpenTwo (K : Type*) [Field K] : Set (Fin 3 → ℙ K (Fin 2 → K)) :=
  { l | l 0 ∈ Projectivization.affineOpen 1 ∧ l 1 ∈ Projectivization.affineOpen 0 }
/-- Coordinate characterization of `cevaChartOpenZero K`: `e₁ ≠ 0 ∧ f₀ ≠ 0`. -/
@[simp] theorem mem_cevaChartOpenZero_iff {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] ∈ cevaChartOpenZero K ↔ e₁ ≠ 0 ∧ f₀ ≠ 0 := by
  simp [cevaChartOpenZero, Projectivization.mk_mem_affineOpen_iff]
/-- Coordinate characterization of `cevaChartOpenOne K`: `f₁ ≠ 0 ∧ d₀ ≠ 0`. -/
@[simp] theorem mem_cevaChartOpenOne_iff {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] ∈ cevaChartOpenOne K ↔ f₁ ≠ 0 ∧ d₀ ≠ 0 := by
  simp [cevaChartOpenOne, Projectivization.mk_mem_affineOpen_iff]
/-- Coordinate characterization of `cevaChartOpenTwo K`: `d₁ ≠ 0 ∧ e₀ ≠ 0`. -/
@[simp] theorem mem_cevaChartOpenTwo_iff {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] ∈ cevaChartOpenTwo K ↔ d₁ ≠ 0 ∧ e₀ ≠ 0 := by
  simp [cevaChartOpenTwo, Projectivization.mk_mem_affineOpen_iff]
/-- The three chart opens `U₀`, `U₁`, `U₂` cover `cevaCubicHypersurface K`. -/
theorem cevaCubicHypersurface_subset_union_charts (K : Type*) [Field K] :
    cevaCubicHypersurface K ⊆
      cevaChartOpenZero K ∪ cevaChartOpenOne K ∪ cevaChartOpenTwo K := by
  intro l hl
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff] at hl
  simp only [Set.mem_union, mem_cevaChartOpenZero_iff, mem_cevaChartOpenOne_iff,
    mem_cevaChartOpenTwo_iff]
  by_contra hnot
  simp only [not_or, not_and_or, not_ne_iff] at hnot
  rcases hnot with ⟨⟨h0, h1⟩, hd1 | he0⟩
  · have hd0 : d₀ ≠ 0 := fun hd0 ↦ hd (fin2_ext hd0 hd1)
    have hf1 : f₁ = 0 := h1.resolve_right hd0
    have hf0 : f₀ ≠ 0 := fun hf0 ↦ hf (fin2_ext hf0 hf1)
    have he1 : e₁ = 0 := h0.resolve_right hf0
    exact mul_ne_zero (mul_ne_zero hd0 (fun he0 ↦ he (fin2_ext he0 he1))) hf0
      (show d₀ * e₀ * f₀ = 0 by rw [hl, hd1, he1, hf1]; simp)
  · have he1 : e₁ ≠ 0 := fun he1 ↦ he (fin2_ext he0 he1)
    have hf0 : f₀ = 0 := h0.resolve_left he1
    have hf1 : f₁ ≠ 0 := fun hf1 ↦ hf (fin2_ext hf0 hf1)
    have hd0 : d₀ = 0 := h1.resolve_left hf1
    exact mul_ne_zero (mul_ne_zero (fun hd1 ↦ hd (fin2_ext hd0 hd1)) he1) hf1
      (show d₁ * e₁ * f₁ = 0 by rw [← hl, hd0, he0, hf0]; simp)
/-- Regular chart map on `U₀` sending `([d₀:d₁], [e₀:e₁], [f₀:f₁])` to `[1 : f₁/f₀ : e₀/e₁]`. -/
noncomputable def cevaChartMapZero {K : Type*} [Field K]
    (l : Fin 3 → ℙ K (Fin 2 → K)) : ℙ K (Fin 3 → K) := Projectivization.mk K
    ![1, Projectivization.affineChart (0 : Fin 2) (l 2) 0,
      Projectivization.affineChart (1 : Fin 2) (l 1) 0]
    (vec3_one_fst_ne_zero _ _)
/-- Regular chart map on `U₁` sending `([d₀:d₁], [e₀:e₁], [f₀:f₁])` to `[f₀/f₁ : 1 : d₁/d₀]`. -/
noncomputable def cevaChartMapOne {K : Type*} [Field K]
    (l : Fin 3 → ℙ K (Fin 2 → K)) : ℙ K (Fin 3 → K) := Projectivization.mk K
    ![Projectivization.affineChart (1 : Fin 2) (l 2) 0, 1,
      Projectivization.affineChart (0 : Fin 2) (l 0) 0]
    (vec3_one_snd_ne_zero _ _)
/-- Regular chart map on `U₂` sending `([d₀:d₁], [e₀:e₁], [f₀:f₁])` to `[e₁/e₀ : d₀/d₁ : 1]`. -/
noncomputable def cevaChartMapTwo {K : Type*} [Field K]
    (l : Fin 3 → ℙ K (Fin 2 → K)) : ℙ K (Fin 3 → K) := Projectivization.mk K
    ![Projectivization.affineChart (0 : Fin 2) (l 1) 0,
      Projectivization.affineChart (1 : Fin 2) (l 0) 0, 1]
    (vec3_one_thd_ne_zero _ _)
/-- On `U₀`, `cevaChartMapZero` evaluates to `[e₁ * f₀ : e₁ * f₁ : e₀ * f₀]`. -/
theorem cevaChartMapZero_mk {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) (he1 : e₁ ≠ 0) (hf0 : f₀ ≠ 0) :
    cevaChartMapZero ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] = Projectivization.mk K ![e₁ * f₀, e₁ * f₁, e₀ * f₀]
        (fun h ↦ mul_ne_zero he1 hf0 (by simpa using congr_fun h 0)) := by
  refine mk_vec3_eq_mk_vec3_of_scale _ _ (mul_ne_zero he1 hf0) (mul_one _) ?_ ?_
  · simp only [Matrix.cons_val]; rw [Projectivization.affineChart_mk]
    change (e₁ * f₀) * (f₁ / f₀) = e₁ * f₁; rw [mul_assoc, mul_div_cancel₀ _ hf0]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [Projectivization.affineChart_mk]
    change (e₁ * f₀) * (e₀ / e₁) = e₀ * f₀
    rw [mul_comm e₁ f₀, mul_assoc, mul_div_cancel₀ _ he1, mul_comm]
/-- On `U₁`, `cevaChartMapOne` evaluates to `[f₀ * d₀ : f₁ * d₀ : f₁ * d₁]`. -/
theorem cevaChartMapOne_mk {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) (hf1 : f₁ ≠ 0) (hd0 : d₀ ≠ 0) :
    cevaChartMapOne ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] = Projectivization.mk K ![f₀ * d₀, f₁ * d₀, f₁ * d₁]
        (fun h ↦ mul_ne_zero hf1 hd0 (by simpa using congr_fun h 1)) := by
  refine mk_vec3_eq_mk_vec3_of_scale _ _ (mul_ne_zero hf1 hd0) ?_ (mul_one _) ?_
  · simp only [Matrix.cons_val]; rw [Projectivization.affineChart_mk]
    change (f₁ * d₀) * (f₀ / f₁) = f₀ * d₀
    rw [mul_comm f₁ d₀, mul_assoc, mul_div_cancel₀ _ hf1, mul_comm]
  · simp only [Matrix.cons_val_zero]; rw [Projectivization.affineChart_mk]
    change (f₁ * d₀) * (d₁ / d₀) = f₁ * d₁; rw [mul_assoc, mul_div_cancel₀ _ hd0]
/-- On `U₂`, `cevaChartMapTwo` evaluates to `[d₁ * e₁ : d₀ * e₀ : d₁ * e₀]`. -/
theorem cevaChartMapTwo_mk {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) (hd1 : d₁ ≠ 0) (he0 : e₀ ≠ 0) :
    cevaChartMapTwo ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] = Projectivization.mk K ![d₁ * e₁, d₀ * e₀, d₁ * e₀]
        (fun h ↦ mul_ne_zero hd1 he0 (by simpa using congr_fun h 2)) := by
  refine mk_vec3_eq_mk_vec3_of_scale _ _ (mul_ne_zero hd1 he0) ?_ ?_ (mul_one _)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [Projectivization.affineChart_mk]
    change (d₁ * e₀) * (e₁ / e₀) = d₁ * e₁; rw [mul_assoc, mul_div_cancel₀ _ he0]
  · simp only [Matrix.cons_val_zero]; rw [Projectivization.affineChart_mk]
    change (d₁ * e₀) * (d₀ / d₁) = d₀ * e₀
    rw [mul_comm d₁ e₀, mul_assoc, mul_div_cancel₀ _ hd1, mul_comm]
/-- On `cevaCubicHypersurface K ∩ U₀ ∩ U₁`, `cevaChartMapZero` and `cevaChartMapOne` agree. -/
theorem cevaChartMapZero_eq_cevaChartMapOne_of_mem {K : Type*} [Field K]
    {l : Fin 3 → ℙ K (Fin 2 → K)} (hl : l ∈ cevaCubicHypersurface K)
    (h0 : l ∈ cevaChartOpenZero K) (h1 : l ∈ cevaChartOpenOne K) :
    cevaChartMapZero l = cevaChartMapOne l := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff] at hl
  rw [mem_cevaChartOpenZero_iff] at h0; rw [mem_cevaChartOpenOne_iff] at h1
  rw [cevaChartMapZero_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h0.1 h0.2,
    cevaChartMapOne_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h1.1 h1.2]
  refine mk_vec3_eq_mk_vec3_of_scale _ _ (div_ne_zero h1.2 h0.1) ?_ ?_ ?_
  · calc (d₀ / e₁) * (e₁ * f₀) = f₀ * (e₁ * (d₀ / e₁)) := by ring
    _ = f₀ * d₀ := by rw [mul_div_cancel₀ _ h0.1]
  · calc (d₀ / e₁) * (e₁ * f₁) = f₁ * (e₁ * (d₀ / e₁)) := by ring
    _ = f₁ * d₀ := by rw [mul_div_cancel₀ _ h0.1]
  · calc (d₀ / e₁) * (e₀ * f₀) = (d₀ * e₀ * f₀) / e₁ := by ring
    _ = (e₁ * (f₁ * d₁)) / e₁ := by rw [hl]; ring
    _ = f₁ * d₁ := mul_div_cancel_left₀ _ h0.1
/-- On `cevaCubicHypersurface K ∩ U₁ ∩ U₂`, `cevaChartMapOne` and `cevaChartMapTwo` agree. -/
theorem cevaChartMapOne_eq_cevaChartMapTwo_of_mem {K : Type*} [Field K]
    {l : Fin 3 → ℙ K (Fin 2 → K)} (hl : l ∈ cevaCubicHypersurface K)
    (h1 : l ∈ cevaChartOpenOne K) (h2 : l ∈ cevaChartOpenTwo K) :
    cevaChartMapOne l = cevaChartMapTwo l := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff] at hl
  rw [mem_cevaChartOpenOne_iff] at h1; rw [mem_cevaChartOpenTwo_iff] at h2
  rw [cevaChartMapOne_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h1.1 h1.2,
    cevaChartMapTwo_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h2.1 h2.2]
  refine mk_vec3_eq_mk_vec3_of_scale _ _ (div_ne_zero h2.2 h1.1) ?_ ?_ ?_
  · calc (e₀ / f₁) * (f₀ * d₀) = (d₀ * e₀ * f₀) / f₁ := by ring
    _ = (f₁ * (d₁ * e₁)) / f₁ := by rw [hl]; ring
    _ = d₁ * e₁ := mul_div_cancel_left₀ _ h1.1
  · calc (e₀ / f₁) * (f₁ * d₀) = d₀ * (f₁ * (e₀ / f₁)) := by ring
    _ = d₀ * e₀ := by rw [mul_div_cancel₀ _ h1.1]
  · calc (e₀ / f₁) * (f₁ * d₁) = d₁ * (f₁ * (e₀ / f₁)) := by ring
    _ = d₁ * e₀ := by rw [mul_div_cancel₀ _ h1.1]
/-- On `cevaCubicHypersurface K ∩ U₂ ∩ U₀`, `cevaChartMapTwo` and `cevaChartMapZero` agree. -/
theorem cevaChartMapTwo_eq_cevaChartMapZero_of_mem {K : Type*} [Field K]
    {l : Fin 3 → ℙ K (Fin 2 → K)} (hl : l ∈ cevaCubicHypersurface K)
    (h2 : l ∈ cevaChartOpenTwo K) (h0 : l ∈ cevaChartOpenZero K) :
    cevaChartMapTwo l = cevaChartMapZero l := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff] at hl
  rw [mem_cevaChartOpenTwo_iff] at h2; rw [mem_cevaChartOpenZero_iff] at h0
  rw [cevaChartMapTwo_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h2.1 h2.2,
    cevaChartMapZero_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h0.1 h0.2]
  refine mk_vec3_eq_mk_vec3_of_scale _ _ (div_ne_zero h0.2 h2.1) ?_ ?_ ?_
  · calc (f₀ / d₁) * (d₁ * e₁) = e₁ * (d₁ * (f₀ / d₁)) := by ring
    _ = e₁ * f₀ := by rw [mul_div_cancel₀ _ h2.1]
  · calc (f₀ / d₁) * (d₀ * e₀) = (d₀ * e₀ * f₀) / d₁ := by ring
    _ = (d₁ * (e₁ * f₁)) / d₁ := by rw [hl]; ring
    _ = e₁ * f₁ := mul_div_cancel_left₀ _ h2.1
  · calc (f₀ / d₁) * (d₁ * e₀) = e₀ * (d₁ * (f₀ / d₁)) := by ring
    _ = e₀ * f₀ := by rw [mul_div_cancel₀ _ h2.1]
/-- On `cevaCubicHypersurface K ∩ U₀`, `cevaChartMapZero` lifts into `delPezzoSixIncidence K`. -/
theorem cevaChartMapZero_mem_delPezzoSixIncidence {K : Type*} [Field K]
    {l : Fin 3 → ℙ K (Fin 2 → K)} (hl : l ∈ cevaCubicHypersurface K)
    (h0 : l ∈ cevaChartOpenZero K) : (cevaChartMapZero l, l) ∈ delPezzoSixIncidence K := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff] at hl; rw [mem_cevaChartOpenZero_iff] at h0
  rw [cevaChartMapZero_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h0.1 h0.2, mem_delPezzoSixIncidence_iff]
  refine ⟨?_, by ring, by ring⟩
  calc (e₁ * f₁) * d₁ = d₁ * e₁ * f₁ := by ring
  _ = d₀ * e₀ * f₀ := hl.symm
  _ = (e₀ * f₀) * d₀ := by ring
/-- On `cevaCubicHypersurface K ∩ U₁`, `cevaChartMapOne` lifts into `delPezzoSixIncidence K`. -/
theorem cevaChartMapOne_mem_delPezzoSixIncidence {K : Type*} [Field K]
    {l : Fin 3 → ℙ K (Fin 2 → K)} (hl : l ∈ cevaCubicHypersurface K)
    (h1 : l ∈ cevaChartOpenOne K) : (cevaChartMapOne l, l) ∈ delPezzoSixIncidence K := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff] at hl; rw [mem_cevaChartOpenOne_iff] at h1
  rw [cevaChartMapOne_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h1.1 h1.2, mem_delPezzoSixIncidence_iff]
  refine ⟨by ring, ?_, by ring⟩
  calc (f₁ * d₁) * e₁ = d₁ * e₁ * f₁ := by ring
  _ = d₀ * e₀ * f₀ := hl.symm
  _ = (f₀ * d₀) * e₀ := by ring
/-- On `cevaCubicHypersurface K ∩ U₂`, `cevaChartMapTwo` lifts into `delPezzoSixIncidence K`. -/
theorem cevaChartMapTwo_mem_delPezzoSixIncidence {K : Type*} [Field K]
    {l : Fin 3 → ℙ K (Fin 2 → K)} (hl : l ∈ cevaCubicHypersurface K)
    (h2 : l ∈ cevaChartOpenTwo K) : (cevaChartMapTwo l, l) ∈ delPezzoSixIncidence K := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff] at hl; rw [mem_cevaChartOpenTwo_iff] at h2
  rw [cevaChartMapTwo_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h2.1 h2.2, mem_delPezzoSixIncidence_iff]
  refine ⟨by ring, by ring, ?_⟩
  calc (d₁ * e₁) * f₁ = d₁ * e₁ * f₁ := by ring
  _ = d₀ * e₀ * f₀ := hl.symm
  _ = (d₀ * e₀) * f₀ := by ring
/-- If `(P, l) ∈ delPezzoSixIncidence K` and `l ∈ U₀`, then `P = cevaChartMapZero l`. -/
theorem eq_cevaChartMapZero_of_mem_delPezzoSixIncidence {K : Type*} [Field K]
    {P : ℙ K (Fin 3 → K)} {l : Fin 3 → ℙ K (Fin 2 → K)}
    (hp : (P, l) ∈ delPezzoSixIncidence K) (h0 : l ∈ cevaChartOpenZero K) :
    P = cevaChartMapZero l := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  induction P using Projectivization.ind with | h x hx =>
  rw [mk_mem_delPezzoSixIncidence_iff] at hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  rw [mem_cevaChartOpenZero_iff] at h0
  rw [cevaChartMapZero_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h0.1 h0.2]
  have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (fin3_ext hx0
    ((mul_eq_zero.mp (by rw [← hp.2.2, hx0, zero_mul])).resolve_right h0.2)
    ((mul_eq_zero.mp (by rw [hp.2.1, hx0, zero_mul])).resolve_right h0.1))
  refine ((mk_vec3_eq_mk_vec3_of_scale (fun h ↦ hx0 (congr_fun h 0)) _
    (div_ne_zero (mul_ne_zero h0.1 h0.2) hx0) (div_mul_cancel₀ _ hx0) ?_ ?_).symm.trans
    (by congr 1; exact vec3_eq_vec x)).symm
  · calc ((e₁ * f₀) / x 0) * x 1 = e₁ * (x 1 * f₀) / x 0 := by ring
    _ = (x 0 * (e₁ * f₁)) / x 0 := by rw [← hp.2.2]; ring
    _ = e₁ * f₁ := mul_div_cancel_left₀ _ hx0
  · calc ((e₁ * f₀) / x 0) * x 2 = f₀ * (x 2 * e₁) / x 0 := by ring
    _ = (x 0 * (e₀ * f₀)) / x 0 := by rw [hp.2.1]; ring
    _ = e₀ * f₀ := mul_div_cancel_left₀ _ hx0
/-- If `(P, l) ∈ delPezzoSixIncidence K` and `l ∈ U₁`, then `P = cevaChartMapOne l`. -/
theorem eq_cevaChartMapOne_of_mem_delPezzoSixIncidence {K : Type*} [Field K]
    {P : ℙ K (Fin 3 → K)} {l : Fin 3 → ℙ K (Fin 2 → K)}
    (hp : (P, l) ∈ delPezzoSixIncidence K) (h1 : l ∈ cevaChartOpenOne K) :
    P = cevaChartMapOne l := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  induction P using Projectivization.ind with | h x hx =>
  rw [mk_mem_delPezzoSixIncidence_iff] at hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  rw [mem_cevaChartOpenOne_iff] at h1
  rw [cevaChartMapOne_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h1.1 h1.2]
  have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (fin3_ext
    ((mul_eq_zero.mp (by rw [hp.2.2, hx1, zero_mul])).resolve_right h1.1) hx1
    ((mul_eq_zero.mp (by rw [← hp.1, hx1, zero_mul])).resolve_right h1.2))
  refine ((mk_vec3_eq_mk_vec3_of_scale (fun h ↦ hx1 (congr_fun h 1)) _
    (div_ne_zero (mul_ne_zero h1.1 h1.2) hx1) ?_ (div_mul_cancel₀ _ hx1) ?_).symm.trans
    (by congr 1; exact vec3_eq_vec x)).symm
  · calc ((f₁ * d₀) / x 1) * x 0 = d₀ * (x 0 * f₁) / x 1 := by ring
    _ = (x 1 * (f₀ * d₀)) / x 1 := by rw [hp.2.2]; ring
    _ = f₀ * d₀ := mul_div_cancel_left₀ _ hx1
  · calc ((f₁ * d₀) / x 1) * x 2 = f₁ * (x 2 * d₀) / x 1 := by ring
    _ = (x 1 * (f₁ * d₁)) / x 1 := by rw [← hp.1]; ring
    _ = f₁ * d₁ := mul_div_cancel_left₀ _ hx1
/-- If `(P, l) ∈ delPezzoSixIncidence K` and `l ∈ U₂`, then `P = cevaChartMapTwo l`. -/
theorem eq_cevaChartMapTwo_of_mem_delPezzoSixIncidence {K : Type*} [Field K]
    {P : ℙ K (Fin 3 → K)} {l : Fin 3 → ℙ K (Fin 2 → K)}
    (hp : (P, l) ∈ delPezzoSixIncidence K) (h2 : l ∈ cevaChartOpenTwo K) :
    P = cevaChartMapTwo l := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  induction P using Projectivization.ind with | h x hx =>
  rw [mk_mem_delPezzoSixIncidence_iff] at hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  rw [mem_cevaChartOpenTwo_iff] at h2
  rw [cevaChartMapTwo_mk d₀ d₁ e₀ e₁ f₀ f₁ hd he hf h2.1 h2.2]
  have hx2 : x 2 ≠ 0 := fun hx2 ↦ hx (fin3_ext
    ((mul_eq_zero.mp (by rw [← hp.2.1, hx2, zero_mul])).resolve_right h2.2)
    ((mul_eq_zero.mp (by rw [hp.1, hx2, zero_mul])).resolve_right h2.1) hx2)
  refine ((mk_vec3_eq_mk_vec3_of_scale (fun h ↦ hx2 (congr_fun h 2)) _
    (div_ne_zero (mul_ne_zero h2.1 h2.2) hx2) ?_ ?_ (div_mul_cancel₀ _ hx2)).symm.trans
    (by congr 1; exact vec3_eq_vec x)).symm
  · calc ((d₁ * e₀) / x 2) * x 0 = d₁ * (x 0 * e₀) / x 2 := by ring
    _ = (x 2 * (d₁ * e₁)) / x 2 := by rw [← hp.2.1]; ring
    _ = d₁ * e₁ := mul_div_cancel_left₀ _ hx2
  · calc ((d₁ * e₀) / x 2) * x 1 = e₀ * (x 1 * d₁) / x 2 := by ring
    _ = (x 2 * (d₀ * e₀)) / x 2 := by rw [hp.1]; ring
    _ = d₀ * e₀ := mul_div_cancel_left₀ _ hx2
/-- Piecewise section of `delPezzoSixProj` over `cevaCubicHypersurface K`. -/
noncomputable def cevaHypersurfaceSection {K : Type*} [Field K]
    (l : cevaCubicHypersurface K) : ℙ K (Fin 3 → K) := by
  classical
  exact if l.1 ∈ cevaChartOpenZero K then cevaChartMapZero l.1
  else if l.1 ∈ cevaChartOpenOne K then cevaChartMapOne l.1
  else cevaChartMapTwo l.1
private lemma cevaHypersurfaceSection_eq_zero {K : Type*} [Field K]
    (l : cevaCubicHypersurface K) (h0 : l.1 ∈ cevaChartOpenZero K) :
    cevaHypersurfaceSection l = cevaChartMapZero l.1 := by
  classical
  simp [cevaHypersurfaceSection, h0]
private lemma cevaHypersurfaceSection_eq_one {K : Type*} [Field K]
    (l : cevaCubicHypersurface K) (h1 : l.1 ∈ cevaChartOpenOne K) :
    cevaHypersurfaceSection l = cevaChartMapOne l.1 := by
  classical
  by_cases h0 : l.1 ∈ cevaChartOpenZero K
  · exact (cevaHypersurfaceSection_eq_zero l h0).trans
      (cevaChartMapZero_eq_cevaChartMapOne_of_mem l.2 h0 h1)
  · simp [cevaHypersurfaceSection, h0, h1]
private lemma cevaHypersurfaceSection_eq_two {K : Type*} [Field K]
    (l : cevaCubicHypersurface K) (h2 : l.1 ∈ cevaChartOpenTwo K) :
    cevaHypersurfaceSection l = cevaChartMapTwo l.1 := by
  classical
  by_cases h0 : l.1 ∈ cevaChartOpenZero K
  · exact (cevaHypersurfaceSection_eq_zero l h0).trans
      (cevaChartMapTwo_eq_cevaChartMapZero_of_mem l.2 h2 h0).symm
  · by_cases h1 : l.1 ∈ cevaChartOpenOne K
    · exact (cevaHypersurfaceSection_eq_one l h1).trans
        (cevaChartMapOne_eq_cevaChartMapTwo_of_mem l.2 h1 h2)
    · simp [cevaHypersurfaceSection, h0, h1]
/-- Every `l ∈ cevaCubicHypersurface K` lifts via `cevaHypersurfaceSection l`. -/
theorem cevaHypersurfaceSection_mem {K : Type*} [Field K] (l : cevaCubicHypersurface K) :
    (cevaHypersurfaceSection l, l.1) ∈ delPezzoSixIncidence K := by
  rcases cevaCubicHypersurface_subset_union_charts K l.2 with (h0 | h1) | h2
  · rw [cevaHypersurfaceSection_eq_zero l h0]
    exact cevaChartMapZero_mem_delPezzoSixIncidence l.2 h0
  · rw [cevaHypersurfaceSection_eq_one l h1]
    exact cevaChartMapOne_mem_delPezzoSixIncidence l.2 h1
  · rw [cevaHypersurfaceSection_eq_two l h2]
    exact cevaChartMapTwo_mem_delPezzoSixIncidence l.2 h2
/-- Explicit equivalence `delPezzoSixIncidence K ≃ cevaCubicHypersurface K`. -/
noncomputable def delPezzoSixIsoCevaHypersurface (K : Type*) [Field K] :
    delPezzoSixIncidence K ≃ cevaCubicHypersurface K where
  toFun p := ⟨delPezzoSixProj p.1, delPezzoSixProj_mem_cevaCubicHypersurface p.2⟩
  invFun l := ⟨(cevaHypersurfaceSection l, l.1), cevaHypersurfaceSection_mem l⟩
  left_inv p := by
    rcases p with ⟨⟨P, l⟩, hp⟩
    have hl : l ∈ cevaCubicHypersurface K := delPezzoSixProj_mem_cevaCubicHypersurface hp
    apply Subtype.ext; refine Prod.ext ?_ rfl
    dsimp only [delPezzoSixProj]
    rcases cevaCubicHypersurface_subset_union_charts K hl with (h0 | h1) | h2
    · rw [cevaHypersurfaceSection_eq_zero ⟨l, hl⟩ h0]
      exact (eq_cevaChartMapZero_of_mem_delPezzoSixIncidence hp h0).symm
    · rw [cevaHypersurfaceSection_eq_one ⟨l, hl⟩ h1]
      exact (eq_cevaChartMapOne_of_mem_delPezzoSixIncidence hp h1).symm
    · rw [cevaHypersurfaceSection_eq_two ⟨l, hl⟩ h2]
      exact (eq_cevaChartMapTwo_of_mem_delPezzoSixIncidence hp h2).symm
  right_inv _ := rfl
/-- Evaluating `delPezzoSixIsoCevaHypersurface` applies `delPezzoSixProj`. -/
@[simp] theorem delPezzoSixIsoCevaHypersurface_apply {K : Type*} [Field K]
    (p : delPezzoSixIncidence K) :
    (delPezzoSixIsoCevaHypersurface K p : Fin 3 → ℙ K (Fin 2 → K)) = delPezzoSixProj p.1 := rfl
/-- On `U₀`, `(delPezzoSixIsoCevaHypersurface K).symm` equals `cevaChartMapZero`. -/
theorem delPezzoSixIsoCevaHypersurface_symm_apply_of_mem_zero {K : Type*} [Field K]
    (l : cevaCubicHypersurface K) (h0 : l.1 ∈ cevaChartOpenZero K) :
    ((delPezzoSixIsoCevaHypersurface K).symm l :
        ℙ K (Fin 3 → K) × (Fin 3 → ℙ K (Fin 2 → K))) = (cevaChartMapZero l.1, l.1) := by
  change (cevaHypersurfaceSection l, l.1) = (cevaChartMapZero l.1, l.1)
  rw [cevaHypersurfaceSection_eq_zero l h0]
/-- On `U₁`, `(delPezzoSixIsoCevaHypersurface K).symm` equals `cevaChartMapOne`. -/
theorem delPezzoSixIsoCevaHypersurface_symm_apply_of_mem_one {K : Type*} [Field K]
    (l : cevaCubicHypersurface K) (h1 : l.1 ∈ cevaChartOpenOne K) :
    ((delPezzoSixIsoCevaHypersurface K).symm l :
        ℙ K (Fin 3 → K) × (Fin 3 → ℙ K (Fin 2 → K))) = (cevaChartMapOne l.1, l.1) := by
  change (cevaHypersurfaceSection l, l.1) = (cevaChartMapOne l.1, l.1)
  rw [cevaHypersurfaceSection_eq_one l h1]
/-- On `U₂`, `(delPezzoSixIsoCevaHypersurface K).symm` equals `cevaChartMapTwo`. -/
theorem delPezzoSixIsoCevaHypersurface_symm_apply_of_mem_two {K : Type*} [Field K]
    (l : cevaCubicHypersurface K) (h2 : l.1 ∈ cevaChartOpenTwo K) :
    ((delPezzoSixIsoCevaHypersurface K).symm l :
        ℙ K (Fin 3 → K) × (Fin 3 → ℙ K (Fin 2 → K))) = (cevaChartMapTwo l.1, l.1) := by
  change (cevaHypersurfaceSection l, l.1) = (cevaChartMapTwo l.1, l.1)
  rw [cevaHypersurfaceSection_eq_two l h2]
/-- The image of `delPezzoSixIncidence K` under `delPezzoSixProj` is `cevaCubicHypersurface K`. -/
theorem image_delPezzoSixProj_eq (K : Type*) [Field K] :
    delPezzoSixProj '' (delPezzoSixIncidence K) = cevaCubicHypersurface K := Set.ext fun l ↦
    ⟨fun ⟨_, hp, hpl⟩ ↦ hpl ▸ delPezzoSixProj_mem_cevaCubicHypersurface hp,
     fun hl ↦ ⟨(cevaHypersurfaceSection ⟨l, hl⟩, l), cevaHypersurfaceSection_mem ⟨l, hl⟩, rfl⟩⟩

end DelPezzoSix

/-! ### Section 4: Birational Projection and Rank-1 Matrix Completion -/

section BirationalProjectionAndMatrixCompletion

/-- The open domain `tripleProjDomain K ⊂ ℙ²_K` where at most one coordinate vanishes. -/
def tripleProjDomain (K : Type*) [Field K] : Set (ℙ K (Fin 3 → K)) :=
  { P | ∀ x ∈ P.submodule, x ≠ 0 →
    (x 1, x 2) ≠ (0, 0) ∧ (x 2, x 0) ≠ (0, 0) ∧ (x 0, x 1) ≠ (0, 0) }
/-- Definitional unfolding of `tripleProjDomain`. -/
theorem tripleProjDomain_def (K : Type*) [Field K] : tripleProjDomain K =
      { P | ∀ x ∈ P.submodule, x ≠ 0 →
        (x 1, x 2) ≠ (0, 0) ∧ (x 2, x 0) ≠ (0, 0) ∧ (x 0, x 1) ≠ (0, 0) } := rfl
private lemma pair_smul_ne_zero_iff {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (a b : K) :
    (c * a, c * b) ≠ (0, 0) ↔ (a, b) ≠ (0, 0) := by
  simp only [ne_eq, Prod.mk.injEq, mul_eq_zero, hc, false_or]
/-- Membership of `[x]` in `tripleProjDomain K` in arbitrary homogeneous coordinates. -/
theorem mk_mem_tripleProjDomain_iff {K : Type*} [Field K] {x : Fin 3 → K} (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ tripleProjDomain K ↔
      (x 1, x 2) ≠ (0, 0) ∧ (x 2, x 0) ≠ (0, 0) ∧ (x 0, x 1) ≠ (0, 0) := by
  rw [tripleProjDomain_def, Set.mem_ofPred, Projectivization.submodule_mk]
  refine ⟨fun h ↦ h x (Submodule.mem_span_singleton_self x) hx, fun ⟨h12, h20, h01⟩ u hu hu0 ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hc : c ≠ 0 := by rintro rfl; exact hu0 (zero_smul K x)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨(pair_smul_ne_zero_iff hc _ _).mpr h12, (pair_smul_ne_zero_iff hc _ _).mpr h20,
    (pair_smul_ne_zero_iff hc _ _).mpr h01⟩
/-- `[x₀ : x₁ : x₂]` lies in `tripleProjDomain K` iff no two coordinates both vanish. -/
@[simp] theorem mem_tripleProjDomain_iff {K : Type*} [Field K] (x₀ x₁ x₂ : K)
    (hx : ![x₀, x₁, x₂] ≠ 0) : Projectivization.mk K ![x₀, x₁, x₂] hx ∈ tripleProjDomain K ↔
      (x₁, x₂) ≠ (0, 0) ∧ (x₂, x₀) ≠ (0, 0) ∧ (x₀, x₁) ≠ (0, 0) := mk_mem_tripleProjDomain_iff hx
/-- Rational projection `tripleProj K : tripleProjDomain K → (ℙ¹_K)³`. -/
noncomputable def tripleProj (K : Type*) [Field K] :
    tripleProjDomain K → (Fin 3 → ℙ K (Fin 2 → K)) := fun P ↦
    have hP := P.2 P.1.rep
      (by have h := congrArg Projectivization.submodule (Projectivization.mk_rep P.1)
          rw [← h, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _)
      (Projectivization.rep_ne_zero P.1)
    ![Projectivization.mk K ![P.1.rep 1, P.1.rep 2] ((vec2_pair_ne_zero_iff _ _).mpr hP.1),
      Projectivization.mk K ![P.1.rep 2, P.1.rep 0] ((vec2_pair_ne_zero_iff _ _).mpr hP.2.1),
      Projectivization.mk K ![P.1.rep 0, P.1.rep 1] ((vec2_pair_ne_zero_iff _ _).mpr hP.2.2)]
/-- Evaluating `tripleProj K` in arbitrary homogeneous coordinates. -/
theorem tripleProj_mk {K : Type*} [Field K] {x : Fin 3 → K} (hx : x ≠ 0)
    (hdom : Projectivization.mk K x hx ∈ tripleProjDomain K)
    (h12 : ![x 1, x 2] ≠ 0) (h20 : ![x 2, x 0] ≠ 0) (h01 : ![x 0, x 1] ≠ 0) :
    tripleProj K ⟨Projectivization.mk K x hx, hdom⟩ =
      ![Projectivization.mk K ![x 1, x 2] h12, Projectivization.mk K ![x 2, x 0] h20,
        Projectivization.mk K ![x 0, x 1] h01] := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  have hr0 : (Projectivization.mk K x hx).rep 0 = (c : K) * x 0 := congr_fun hc.symm 0
  have hr1 : (Projectivization.mk K x hx).rep 1 = (c : K) * x 1 := congr_fun hc.symm 1
  have hr2 : (Projectivization.mk K x hx).rep 2 = (c : K) * x 2 := congr_fun hc.symm 2
  dsimp only [tripleProj]
  refine fin3_ext ?_ ?_ ?_
  · simp only [Matrix.cons_val_zero]; rw [mk_vec2_eq_mk_vec2_iff (K := K), hr1, hr2]; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mk_vec2_eq_mk_vec2_iff (K := K), hr2, hr0]; ring
  · simp only [Matrix.cons_val]; rw [mk_vec2_eq_mk_vec2_iff (K := K), hr0, hr1]; ring
/-- On `[x₀ : x₁ : x₂]`, `tripleProj K` returns `([x₁ : x₂], [x₂ : x₀], [x₀ : x₁])`. -/
@[simp] theorem tripleProj_apply {K : Type*} [Field K] (x₀ x₁ x₂ : K) (hx : ![x₀, x₁, x₂] ≠ 0)
    (hdom : Projectivization.mk K ![x₀, x₁, x₂] hx ∈ tripleProjDomain K)
    (h12 : ![x₁, x₂] ≠ 0) (h20 : ![x₂, x₀] ≠ 0) (h01 : ![x₀, x₁] ≠ 0) :
    tripleProj K ⟨Projectivization.mk K ![x₀, x₁, x₂] hx, hdom⟩ =
      ![Projectivization.mk K ![x₁, x₂] h12, Projectivization.mk K ![x₂, x₀] h20,
        Projectivization.mk K ![x₀, x₁] h01] := tripleProj_mk hx hdom h12 h20 h01
private lemma exists_rep_tripleProjDomain {K : Type*} [Field K] (P : tripleProjDomain K) :
    ∃ (x : Fin 3 → K) (hx : x ≠ 0) (h12 : ![x 1, x 2] ≠ 0) (h20 : ![x 2, x 0] ≠ 0)
      (h01 : ![x 0, x 1] ≠ 0),
      P.1 = Projectivization.mk K x hx ∧
      tripleProj K P =
        ![Projectivization.mk K ![x 1, x 2] h12,
          Projectivization.mk K ![x 2, x 0] h20,
          Projectivization.mk K ![x 0, x 1] h01] := by
  rcases P with ⟨P, hdom⟩
  induction P using Projectivization.ind with | h x hx =>
  have hdom' := (mk_mem_tripleProjDomain_iff hx).mp hdom
  have h12 : ![x 1, x 2] ≠ 0 := (vec2_pair_ne_zero_iff _ _).mpr hdom'.1
  have h20 : ![x 2, x 0] ≠ 0 := (vec2_pair_ne_zero_iff _ _).mpr hdom'.2.1
  have h01 : ![x 0, x 1] ≠ 0 := (vec2_pair_ne_zero_iff _ _).mpr hdom'.2.2
  exact ⟨x, hx, h12, h20, h01, rfl, tripleProj_mk hx hdom h12 h20 h01⟩
private lemma tripleProj_mem_delPezzoSixIncidence {K : Type*} [Field K]
    (P : tripleProjDomain K) : (P.1, tripleProj K P) ∈ delPezzoSixIncidence K := by
  obtain ⟨x, hx, h12, h20, h01, hP1, hP2⟩ := exists_rep_tripleProjDomain P
  rw [hP1, hP2, mk_mem_delPezzoSixIncidence_iff]
  exact ⟨mul_comm _ _, mul_comm _ _, mul_comm _ _⟩
/-- The `3 × 3` Ceva partial matrix completion with diagonal `(u, v, w)`. -/
def cevaPartialMatrix21 {K : Type*} (d₀ d₁ e₀ e₁ f₀ f₁ : K) (u v w : K) :
    Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u | 0, 1 => d₀ | 0, 2 => d₁
    | 1, 0 => e₁ | 1, 1 => v | 1, 2 => e₀
    | 2, 0 => f₀ | 2, 1 => f₁ | 2, 2 => w
/-- Whether the partial `3 × 3` Ceva matrix of `l ∈ (ℙ¹_K)³` has a rank-1 completion. -/
def CanCompleteCevaMatrix21 {K : Type*} [Field K] (l : Fin 3 → ℙ K (Fin 2 → K)) : Prop :=
  ∃ u v w : K, (cevaPartialMatrix21 ((l 0).rep 0) ((l 0).rep 1)
      ((l 1).rep 0) ((l 1).rep 1) ((l 2).rep 0) ((l 2).rep 1) u v w).rank = 1
private lemma matrix_rank_eq_one_iff {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K) :
    A.rank = 1 ↔ ∃ (r x : Fin 3 → K), r ≠ 0 ∧ x ≠ 0 ∧ ∀ i j, A i j = r i * x j := by
  rw [Matrix.rank_eq_finrank_span_row]
  constructor
  · intro h
    obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp h
    have hrow : ∀ i : Fin 3, ∃ c : K, c • v.1 = A.row i := fun i ↦ by
      obtain ⟨c, hc⟩ := hv_span ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose r hr using hrow
    have hx : v.1 ≠ 0 := Subtype.coe_injective.ne hv_ne
    have hr0 : r ≠ 0 := fun hr0 ↦ by
      have hspan0 : Submodule.span K (Set.range A.row) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩
        rw [← hr i, hr0, Pi.zero_apply, zero_smul]
      have hv0 : v.1 = 0 := by rw [← Submodule.mem_bot (R := K), ← hspan0]; exact v.2
      exact hv_ne (Subtype.ext hv0)
    exact ⟨r, v.1, hr0, hx, fun i j ↦ (congr_fun (hr i) j).symm⟩
  · rintro ⟨r, x, hr0, hx0, hA⟩
    have hrow : ∀ i : Fin 3, A.row i = r i • x := fun i ↦ funext fun j ↦ hA i j
    have hle : Submodule.span K (Set.range A.row) ≤ K ∙ x := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [hrow i]
      exact Submodule.mem_span_singleton.mpr ⟨r i, rfl⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr0
    have hx_mem : x ∈ Submodule.span K (Set.range A.row) := by
      have h1 : (r i₀)⁻¹ • A.row i₀ = x := by
        rw [hrow i₀, smul_smul, inv_mul_cancel₀ hi₀, one_smul]
      rw [← h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, rfl⟩)
    rw [le_antisymm hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)),
      finrank_span_singleton hx0]
private lemma exists_rank_one_completion_iff {K : Type*} [Field K]
    (d₀ d₁ e₀ e₁ f₀ f₁ : K) :
    (∃ u v w : K, (cevaPartialMatrix21 d₀ d₁ e₀ e₁ f₀ f₁ u v w).rank = 1) ↔
      ∃ (r x : Fin 3 → K), r ≠ 0 ∧ x ≠ 0 ∧ d₀ = r 0 * x 1 ∧ d₁ = r 0 * x 2 ∧
        e₁ = r 1 * x 0 ∧ e₀ = r 1 * x 2 ∧ f₀ = r 2 * x 0 ∧ f₁ = r 2 * x 1 := by
  constructor
  · rintro ⟨u, v, w, hrank⟩
    obtain ⟨r, x, hr0, hx0, hA⟩ := (matrix_rank_eq_one_iff _).mp hrank
    exact ⟨r, x, hr0, hx0, hA 0 1, hA 0 2, hA 1 0, hA 1 2, hA 2 0, hA 2 1⟩
  · rintro ⟨r, x, hr0, hx0, hd0, hd1, he1, he0, hf0, hf1⟩
    refine ⟨r 0 * x 0, r 1 * x 1, r 2 * x 2, (matrix_rank_eq_one_iff _).mpr ⟨r, x, hr0, hx0, ?_⟩⟩
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [cevaPartialMatrix21, hd0, hd1, he1, he0, hf0, hf1]
private lemma exists_rank_one_completion_smul {K : Type*} [Field K]
    {c₀ c₁ c₂ d₀ d₁ e₀ e₁ f₀ f₁ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h : ∃ u v w : K, (cevaPartialMatrix21 d₀ d₁ e₀ e₁ f₀ f₁ u v w).rank = 1) : ∃ u v w : K,
      (cevaPartialMatrix21 (c₀ * d₀) (c₀ * d₁) (c₁ * e₀) (c₁ * e₁)
        (c₂ * f₀) (c₂ * f₁) u v w).rank = 1 := by
  rw [exists_rank_one_completion_iff] at h ⊢
  rcases h with ⟨r, x, hr0, hx0, h01, h02, h10, h12, h20, h21⟩
  refine ⟨![c₀ * r 0, c₁ * r 1, c₂ * r 2], x, fun hr' ↦ hr0 (fin3_ext
      ((mul_eq_zero.mp (congr_fun hr' 0)).resolve_left hc₀)
      ((mul_eq_zero.mp (congr_fun hr' 1)).resolve_left hc₁)
      ((mul_eq_zero.mp (congr_fun hr' 2)).resolve_left hc₂)), hx0,
    by change c₀ * d₀ = (c₀ * r 0) * x 1; rw [h01, mul_assoc],
    by change c₀ * d₁ = (c₀ * r 0) * x 2; rw [h02, mul_assoc],
    by change c₁ * e₁ = (c₁ * r 1) * x 0; rw [h10, mul_assoc],
    by change c₁ * e₀ = (c₁ * r 1) * x 2; rw [h12, mul_assoc],
    by change c₂ * f₀ = (c₂ * r 2) * x 0; rw [h20, mul_assoc],
    by change c₂ * f₁ = (c₂ * r 2) * x 1; rw [h21, mul_assoc]⟩
/-- `CanCompleteCevaMatrix21` is independent of homogeneous representatives. -/
theorem canCompleteCevaMatrix21_iff_of_mk {K : Type*} [Field K]
    {l : Fin 3 → ℙ K (Fin 2 → K)} {d e f : Fin 2 → K} (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hl0 : l 0 = Projectivization.mk K d hd) (hl1 : l 1 = Projectivization.mk K e he)
    (hl2 : l 2 = Projectivization.mk K f hf) : CanCompleteCevaMatrix21 l ↔
      ∃ u v w : K, (cevaPartialMatrix21 (d 0) (d 1) (e 0) (e 1) (f 0) (f 1) u v w).rank = 1 := by
  obtain ⟨c₀, hc₀⟩ := Projectivization.exists_smul_eq_mk_rep K d hd
  obtain ⟨c₁, hc₁⟩ := Projectivization.exists_smul_eq_mk_rep K e he
  obtain ⟨c₂, hc₂⟩ := Projectivization.exists_smul_eq_mk_rep K f hf
  rw [← hl0] at hc₀; rw [← hl1] at hc₁; rw [← hl2] at hc₂
  have hd0 : (l 0).rep 0 = (c₀ : K) * d 0 := congr_fun hc₀.symm 0
  have hd1 : (l 0).rep 1 = (c₀ : K) * d 1 := congr_fun hc₀.symm 1
  have he0 : (l 1).rep 0 = (c₁ : K) * e 0 := congr_fun hc₁.symm 0
  have he1 : (l 1).rep 1 = (c₁ : K) * e 1 := congr_fun hc₁.symm 1
  have hf0 : (l 2).rep 0 = (c₂ : K) * f 0 := congr_fun hc₂.symm 0
  have hf1 : (l 2).rep 1 = (c₂ : K) * f 1 := congr_fun hc₂.symm 1
  rw [CanCompleteCevaMatrix21, hd0, hd1, he0, he1, hf0, hf1]
  refine ⟨fun h ↦ ?_, exists_rank_one_completion_smul
    (Units.ne_zero c₀) (Units.ne_zero c₁) (Units.ne_zero c₂)⟩
  have h' := exists_rank_one_completion_smul
    (inv_ne_zero (Units.ne_zero c₀)) (inv_ne_zero (Units.ne_zero c₁))
    (inv_ne_zero (Units.ne_zero c₂)) h
  simpa only [inv_mul_cancel_left₀ (Units.ne_zero c₀), inv_mul_cancel_left₀ (Units.ne_zero c₁),
    inv_mul_cancel_left₀ (Units.ne_zero c₂)] using h'
/-- `CanCompleteCevaMatrix21` in explicit homogeneous coordinates. -/
@[simp] theorem canCompleteCevaMatrix21_mk {K : Type*} [Field K]
    (d₀ d₁ e₀ e₁ f₀ f₁ : K) (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    CanCompleteCevaMatrix21
      ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
        Projectivization.mk K ![f₀, f₁] hf] ↔
      ∃ u v w : K, (cevaPartialMatrix21 d₀ d₁ e₀ e₁ f₀ f₁ u v w).rank = 1 :=
  canCompleteCevaMatrix21_iff_of_mk (d := ![d₀, d₁]) (e := ![e₀, e₁]) (f := ![f₀, f₁])
    hd he hf rfl rfl rfl
/-- `l ∈ (ℙ¹_K)³` lies in `Set.range (tripleProj K)` iff its Ceva matrix has a rank-1 completion. -/
theorem mem_range_tripleProj_iff_canCompleteCevaMatrix21 {K : Type*} [Field K]
    (l : Fin 3 → ℙ K (Fin 2 → K)) : l ∈ Set.range (tripleProj K) ↔ CanCompleteCevaMatrix21 l := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [canCompleteCevaMatrix21_mk, exists_rank_one_completion_iff]
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨x, hx, h12, h20, h01, _, hP2⟩ := exists_rep_tripleProjDomain P
    rw [hP2] at hP
    obtain ⟨c₀, hc₀⟩ := (Projectivization.mk_eq_mk_iff K _ _ h12 hd).mp (congr_fun hP 0)
    obtain ⟨c₁, hc₁⟩ := (Projectivization.mk_eq_mk_iff K _ _ h20 he).mp (congr_fun hP 1)
    obtain ⟨c₂, hc₂⟩ := (Projectivization.mk_eq_mk_iff K _ _ h01 hf).mp (congr_fun hP 2)
    refine ⟨![(c₀ : K)⁻¹, (c₁ : K)⁻¹, (c₂ : K)⁻¹], x, fun hr ↦ ?_, hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hc0_inv : (c₀ : K)⁻¹ = 0 := by simpa using congr_fun hr 0
      exact Units.ne_zero c₀ (inv_eq_zero.mp hc0_inv)
    · simp only [Matrix.cons_val_zero]
      exact (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero c₀)).mpr (congr_fun hc₀ 0)
    · simp only [Matrix.cons_val_zero]
      exact (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero c₀)).mpr (congr_fun hc₀ 1)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero c₁)).mpr (congr_fun hc₁ 1)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero c₁)).mpr (congr_fun hc₁ 0)
    · simp only [Matrix.cons_val]
      exact (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero c₂)).mpr (congr_fun hc₂ 0)
    · simp only [Matrix.cons_val]
      exact (eq_inv_mul_iff_mul_eq₀ (Units.ne_zero c₂)).mpr (congr_fun hc₂ 1)
  · rintro ⟨r, x, _, hx, hd0, hd1, he1, he0, hf0, hf1⟩
    have h12 : ![x 1, x 2] ≠ 0 := fun h ↦ hd (fin2_ext
      (by change d₀ = 0; rw [hd0, show x 1 = 0 from congr_fun h 0, mul_zero])
      (by change d₁ = 0; rw [hd1, show x 2 = 0 from congr_fun h 1, mul_zero]))
    have h20 : ![x 2, x 0] ≠ 0 := fun h ↦ he (fin2_ext
      (by change e₀ = 0; rw [he0, show x 2 = 0 from congr_fun h 0, mul_zero])
      (by change e₁ = 0; rw [he1, show x 0 = 0 from congr_fun h 1, mul_zero]))
    have h01 : ![x 0, x 1] ≠ 0 := fun h ↦ hf (fin2_ext
      (by change f₀ = 0; rw [hf0, show x 0 = 0 from congr_fun h 0, mul_zero])
      (by change f₁ = 0; rw [hf1, show x 1 = 0 from congr_fun h 1, mul_zero]))
    have hdom : Projectivization.mk K x hx ∈ tripleProjDomain K :=
      (mk_mem_tripleProjDomain_iff hx).mpr
        ⟨(vec2_pair_ne_zero_iff _ _).mp h12, (vec2_pair_ne_zero_iff _ _).mp h20,
         (vec2_pair_ne_zero_iff _ _).mp h01⟩
    refine ⟨⟨Projectivization.mk K x hx, hdom⟩, ?_⟩
    rw [tripleProj_mk hx hdom h12 h20 h01]
    refine fin3_ext ?_ ?_ ?_
    · simp only [Matrix.cons_val_zero]; rw [mk_vec2_eq_mk_vec2_iff, hd0, hd1]; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mk_vec2_eq_mk_vec2_iff, he0, he1]; ring
    · simp only [Matrix.cons_val]; rw [mk_vec2_eq_mk_vec2_iff, hf0, hf1]; ring
/-- First exceptional line `E_A = { (_, [0:1], [1:0]) } ⊂ (ℙ¹_K)³` over `A = [1:0:0]`. -/
def cevaExceptionalLineA (K : Type*) [Field K] : Set (Fin 3 → ℙ K (Fin 2 → K)) :=
  { l | l 1 = Projectivization.mk K ![0, 1] (vec2_one_snd_ne_zero 0) ∧
        l 2 = Projectivization.mk K ![1, 0] (vec2_one_fst_ne_zero 0) }
/-- Second exceptional line `E_B = { ([1:0], _, [0:1]) } ⊂ (ℙ¹_K)³` over `B = [0:1:0]`. -/
def cevaExceptionalLineB (K : Type*) [Field K] : Set (Fin 3 → ℙ K (Fin 2 → K)) :=
  { l | l 0 = Projectivization.mk K ![1, 0] (vec2_one_fst_ne_zero 0) ∧
        l 2 = Projectivization.mk K ![0, 1] (vec2_one_snd_ne_zero 0) }
/-- Third exceptional line `E_C = { ([0:1], [1:0], _) } ⊂ (ℙ¹_K)³` over `C = [0:0:1]`. -/
def cevaExceptionalLineC (K : Type*) [Field K] : Set (Fin 3 → ℙ K (Fin 2 → K)) :=
  { l | l 0 = Projectivization.mk K ![0, 1] (vec2_one_snd_ne_zero 0) ∧
        l 1 = Projectivization.mk K ![1, 0] (vec2_one_fst_ne_zero 0) }
/-- Coordinate characterization of `cevaExceptionalLineA K`: `e₀ = 0 ∧ f₁ = 0`. -/
@[simp] theorem mem_cevaExceptionalLineA_iff {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] ∈ cevaExceptionalLineA K ↔ e₀ = 0 ∧ f₁ = 0 := by
  rw [cevaExceptionalLineA, Set.mem_ofPred]
  simp only [Matrix.cons_val_one, Matrix.cons_val, mk_vec2_eq_mk_vec2_iff,
    mul_one, mul_zero, eq_comm (a := (0 : K))]
/-- Coordinate characterization of `cevaExceptionalLineB K`: `d₁ = 0 ∧ f₀ = 0`. -/
@[simp] theorem mem_cevaExceptionalLineB_iff {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] ∈ cevaExceptionalLineB K ↔ d₁ = 0 ∧ f₀ = 0 := by
  rw [cevaExceptionalLineB, Set.mem_ofPred]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, mk_vec2_eq_mk_vec2_iff,
    mul_one, mul_zero, eq_comm (a := (0 : K))]
/-- Coordinate characterization of `cevaExceptionalLineC K`: `d₀ = 0 ∧ e₁ = 0`. -/
@[simp] theorem mem_cevaExceptionalLineC_iff {K : Type*} [Field K] (d₀ d₁ e₀ e₁ f₀ f₁ : K)
    (hd : ![d₀, d₁] ≠ 0) (he : ![e₀, e₁] ≠ 0) (hf : ![f₀, f₁] ≠ 0) :
    ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
      Projectivization.mk K ![f₀, f₁] hf] ∈ cevaExceptionalLineC K ↔ d₀ = 0 ∧ e₁ = 0 := by
  rw [cevaExceptionalLineC, Set.mem_ofPred]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mk_vec2_eq_mk_vec2_iff,
    mul_one, mul_zero, eq_comm (a := (0 : K))]
/-- The image of `tripleProj K` is `cevaCubicHypersurface K \ (E_A ∪ E_B ∪ E_C)`. -/
theorem mem_range_tripleProj_iff_mem_cevaCubicHypersurface {K : Type*} [Field K]
    (l : Fin 3 → ℙ K (Fin 2 → K)) : l ∈ Set.range (tripleProj K) ↔
      l ∈ cevaCubicHypersurface K ∧ l ∉ cevaExceptionalLineA K ∧
        l ∉ cevaExceptionalLineB K ∧ l ∉ cevaExceptionalLineC K := by
  obtain ⟨d₀, d₁, e₀, e₁, f₀, f₁, hd, he, hf, rfl⟩ := exists_mk_triple l
  rw [mem_cevaCubicHypersurface_iff, mem_cevaExceptionalLineA_iff,
    mem_cevaExceptionalLineB_iff, mem_cevaExceptionalLineC_iff]
  constructor
  · rintro ⟨P, hP⟩
    have hcube :=
      delPezzoSixProj_mem_cevaCubicHypersurface (tripleProj_mem_delPezzoSixIncidence P)
    rw [delPezzoSixProj_apply, hP, mem_cevaCubicHypersurface_iff] at hcube
    obtain ⟨x, hx, h12, h20, h01, hP1, hP2⟩ := exists_rep_tripleProjDomain P
    have hdom' := (mk_mem_tripleProjDomain_iff hx).mp (hP1 ▸ P.2)
    rw [hP2] at hP
    have h0 : x 1 * d₁ = x 2 * d₀ := by simpa [mk_vec2_eq_mk_vec2_iff] using congr_fun hP 0
    have h1 : x 2 * e₁ = x 0 * e₀ := by simpa [mk_vec2_eq_mk_vec2_iff] using congr_fun hP 1
    have h2 : x 0 * f₁ = x 1 * f₀ := by simpa [mk_vec2_eq_mk_vec2_iff] using congr_fun hP 2
    refine ⟨hcube, ?_, ?_, ?_⟩
    · rintro ⟨he0, hf1⟩
      exact hdom'.1 (Prod.ext
        ((mul_eq_zero.mp (show x 1 * f₀ = 0 by rw [← h2, hf1]; simp)).resolve_right
          fun hf0 ↦ hf (fin2_ext hf0 hf1))
        ((mul_eq_zero.mp (show x 2 * e₁ = 0 by rw [h1, he0]; simp)).resolve_right
          fun he1 ↦ he (fin2_ext he0 he1)))
    · rintro ⟨hd1, hf0⟩
      exact hdom'.2.1 (Prod.ext
        ((mul_eq_zero.mp (show x 2 * d₀ = 0 by rw [← h0, hd1]; simp)).resolve_right
          fun hd0 ↦ hd (fin2_ext hd0 hd1))
        ((mul_eq_zero.mp (show x 0 * f₁ = 0 by rw [h2, hf0]; simp)).resolve_right
          fun hf1 ↦ hf (fin2_ext hf0 hf1)))
    · rintro ⟨hd0, he1⟩
      exact hdom'.2.2 (Prod.ext
        ((mul_eq_zero.mp (show x 0 * e₀ = 0 by rw [← h1, he1]; simp)).resolve_right
          fun he0 ↦ he (fin2_ext he0 he1))
        ((mul_eq_zero.mp (show x 1 * d₁ = 0 by rw [h0, hd0]; simp)).resolve_right
          fun hd1 ↦ hd (fin2_ext hd0 hd1)))
  · rintro ⟨hcube, hnA, hnB, hnC⟩
    have hl' : ![Projectivization.mk K ![d₀, d₁] hd, Projectivization.mk K ![e₀, e₁] he,
        Projectivization.mk K ![f₀, f₁] hf] ∈ cevaCubicHypersurface K :=
      (mem_cevaCubicHypersurface_iff d₀ d₁ e₀ e₁ f₀ f₁ hd he hf).mpr hcube
    obtain ⟨⟨P, l''⟩, hp, hpl⟩ := (image_delPezzoSixProj_eq K).symm ▸ hl'
    dsimp only [delPezzoSixProj] at hpl
    subst l''
    induction P using Projectivization.ind with | h x hx =>
    rw [mk_mem_delPezzoSixIncidence_iff] at hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    rcases hp with ⟨h0, h1, h2⟩
    have h12_pair : (x 1, x 2) ≠ (0, 0) := fun h12 ↦ have hx1 : x 1 = 0 := congrArg Prod.fst h12
      have hx2 : x 2 = 0 := congrArg Prod.snd h12
      have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (fin3_ext hx0 hx1 hx2)
      hnA ⟨(mul_eq_zero.mp (show x 0 * e₀ = 0 by rw [← h1, hx2]; simp)).resolve_left hx0,
        (mul_eq_zero.mp (show x 0 * f₁ = 0 by rw [h2, hx1]; simp)).resolve_left hx0⟩
    have h20_pair : (x 2, x 0) ≠ (0, 0) := fun h20 ↦ have hx2 : x 2 = 0 := congrArg Prod.fst h20
      have hx0 : x 0 = 0 := congrArg Prod.snd h20
      have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (fin3_ext hx0 hx1 hx2)
      hnB ⟨(mul_eq_zero.mp (show x 1 * d₁ = 0 by rw [h0, hx2]; simp)).resolve_left hx1,
        (mul_eq_zero.mp (show x 1 * f₀ = 0 by rw [← h2, hx0]; simp)).resolve_left hx1⟩
    have h01_pair : (x 0, x 1) ≠ (0, 0) := fun h01 ↦ have hx0 : x 0 = 0 := congrArg Prod.fst h01
      have hx1 : x 1 = 0 := congrArg Prod.snd h01
      have hx2 : x 2 ≠ 0 := fun hx2 ↦ hx (fin3_ext hx0 hx1 hx2)
      hnC ⟨(mul_eq_zero.mp (show x 2 * d₀ = 0 by rw [← h0, hx1]; simp)).resolve_left hx2,
        (mul_eq_zero.mp (show x 2 * e₁ = 0 by rw [h1, hx0]; simp)).resolve_left hx2⟩
    have h12 : ![x 1, x 2] ≠ 0 := (vec2_pair_ne_zero_iff _ _).mpr h12_pair
    have h20 : ![x 2, x 0] ≠ 0 := (vec2_pair_ne_zero_iff _ _).mpr h20_pair
    have h01 : ![x 0, x 1] ≠ 0 := (vec2_pair_ne_zero_iff _ _).mpr h01_pair
    have hdom : Projectivization.mk K x hx ∈ tripleProjDomain K :=
      (mk_mem_tripleProjDomain_iff hx).mpr ⟨h12_pair, h20_pair, h01_pair⟩
    refine ⟨⟨Projectivization.mk K x hx, hdom⟩, ?_⟩
    rw [tripleProj_mk hx hdom h12 h20 h01]
    exact fin3_ext ((mk_vec2_eq_mk_vec2_iff h12 hd).mpr h0)
      ((mk_vec2_eq_mk_vec2_iff h20 he).mpr h1) ((mk_vec2_eq_mk_vec2_iff h01 hf).mpr h2)
/-- The point `([1:1], [0:1], [1:0]) ∈ cevaCubicHypersurface ℚ` has no rank-1 completion. -/
theorem exceptionalFiber_not_canCompleteCevaMatrix21 :
    ![Projectivization.mk ℚ ![1, 1] (vec2_one_fst_ne_zero 1),
      Projectivization.mk ℚ ![0, 1] (vec2_one_snd_ne_zero 0),
      Projectivization.mk ℚ ![1, 0] (vec2_one_fst_ne_zero 0)] ∈
      cevaCubicHypersurface ℚ ∧ ¬ CanCompleteCevaMatrix21
      ![Projectivization.mk ℚ ![1, 1] (vec2_one_fst_ne_zero 1),
        Projectivization.mk ℚ ![0, 1] (vec2_one_snd_ne_zero 0),
        Projectivization.mk ℚ ![1, 0] (vec2_one_fst_ne_zero 0)] := by
  refine ⟨(mem_cevaCubicHypersurface_iff 1 1 0 1 1 0 _ _ _).mpr (by ring), ?_⟩
  rw [← mem_range_tripleProj_iff_canCompleteCevaMatrix21,
    mem_range_tripleProj_iff_mem_cevaCubicHypersurface]
  rintro ⟨_, hnA, _, _⟩
  exact hnA ((mem_cevaExceptionalLineA_iff 1 1 0 1 1 0 _ _ _).mpr ⟨rfl, rfl⟩)

end BirationalProjectionAndMatrixCompletion

end Papers.arxiv_2406_08378
