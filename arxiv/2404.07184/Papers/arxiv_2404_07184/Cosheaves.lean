/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoe Cooperband, Allan McRobie, Cameron Millar, and Bernd Schulze, "Homology of Moment Frames",
arXiv:2404.07184 (v1), https://arxiv.org/abs/2404.07184v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_07184.Defs

/-!
# Axial Force, Moment, and Anchored Cosheaves over Bar-Joint Frameworks

This module formalizes the cellular cosheaves and short exact sequence introduced in Sections 2–4
of Cooperband, McRobie, Millar, and Schulze, *Homology of Moment Frames* (`arXiv:2404.07184v1`):

1. **Axial force cosheaf (`forceCosheaf`)**: edge stalks `ℝ`, vertex stalks `ℝ^n`, and axial
   direction extension maps along each bar.
2. **Moment cosheaf (`momentCosheaf`) and trivialization (`momentCosheafIsoConstant`)**: edge and
   vertex stalks `⋀^2 ℝ^n × ℝ^n` of force-couples `(M, F)` with lever-arm extension map
   `(M, F) ↦ (M + F ∧ (p_v - p_u)/2, F)`, together with the canonical cosheaf isomorphism to the
   constant cosheaf `⋀^2 ℝ^n × ℝ^n`.
3. **Anchored cosheaf and short exact sequence (`forceToMomentCosheafMap`, `anchoredCosheaf`,
   `momentToAnchoredCosheafMap`, `forceMomentAnchoredShortExact`)**: the injective cosheaf map
   `φ : F → M`, quotient anchored cosheaf `N = M / φ(F)` with edge stalks
   `⋀^2 ℝ^n × (ℝ^n ⧸ span{p_v - p_u})` and vertex stalks `⋀^2 ℝ^n`, quotient projection
   `π : M → N`, and proof of the short exact sequence `0 → F → M → N → 0`.

## Main declarations

* `Papers.arxiv_2404_07184.forceCosheaf`: the axial force cellular cosheaf `F`.
* `Papers.arxiv_2404_07184.ForceCouple`, `Papers.arxiv_2404_07184.momentCosheaf`,
  `Papers.arxiv_2404_07184.momentCosheafIsoConstant`: the moment cellular cosheaf `M` and its
  canonical isomorphism with the constant cosheaf `⋀^2 ℝ^n × ℝ^n`.
* `Papers.arxiv_2404_07184.forceToMomentCosheafMap`,
  `Papers.arxiv_2404_07184.anchoredCosheaf`,
  `Papers.arxiv_2404_07184.momentToAnchoredCosheafMap`,
  `Papers.arxiv_2404_07184.forceMomentAnchoredShortExact`: the cosheaf embedding `φ : F → M`,
  anchored cosheaf `N`, quotient projection `π : M → N`, and short exact sequence
  `0 → F → M → N → 0`.

## Source correspondence

* `main2.tex` (`arXiv:2404.07184v1`):
  - Section 2, Example 2: `forceCosheaf`.
  - Section 3, Definition 5, Equation (7): `ForceCouple`, `momentCosheaf`,
    `momentCosheafIsoConstant`.
  - Section 4, Definition 6, Example 7,
    Equation (9): `forceToMomentCosheafMap`, `anchoredCosheaf`,
    `momentToAnchoredCosheafMap`, `forceMomentAnchoredShortExact`.

## Formalization Notes

* Section 2, Example 2 (`main2.tex`, line 119) prints the 2D edge direction vector with swapped
  coordinates `(p_{uy} - p_{vy}, p_{ux} - p_{vx})ᵀ`; `forceCosheaf` uses the genuine edge vector
  `p_dst - p_src = (p_{ux} - p_{vx}, p_{uy} - p_{vy})ᵀ` required by Section 4 (`(p_u - p_v) ∈ e`).
  See `README.md#formalization-notes` and `Papers.arxiv_2404_07184.Errata`.
-/

public section

namespace Papers.arxiv_2404_07184

open SimpleGraph PaperLib.SimpleGraph

/-! ### Axial Force Cosheaf, Moment Cosheaf, and Anchored Cosheaf -/

section Cosheaves

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- The axial force cosheaf `F` over a framework `(G, p)` in `ℝ^n`, with edge stalks `ℝ`,
vertex stalks `ℝ^n`, and extension maps embedding scalar axial loads along each bar's direction
vector `p(dst e) - p(src e)`. -/
@[expose, reducible] noncomputable def forceCosheaf (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) : CellularCosheaf G ℝ where
  vertexStalk _ := EuclideanSpace ℝ (Fin n)
  edgeStalk _ := ℝ
  extendMap e _ _ := LinearMap.toSpanSingleton ℝ _ (edgeDirection F orient e)

@[simp]
theorem forceCosheaf_vertexStalk (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (v : V) :
    (forceCosheaf F orient).vertexStalk v = EuclideanSpace ℝ (Fin n) := by rfl

@[simp]
theorem forceCosheaf_edgeStalk (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) :
    (forceCosheaf F orient).edgeStalk e = ℝ := by rfl

theorem forceCosheaf_extendMap_apply (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.1) (t : ℝ) :
    (forceCosheaf F orient).extendMap e v hv t = t • edgeDirection F orient e := by rfl

/-- A force-couple `(M, F) ∈ ⋀^2 ℝ^n × ℝ^n` representing a moment bivector `M` and force `F`. -/
abbrev ForceCouple (n : ℕ) : Type :=
  Bivector n × EuclideanSpace ℝ (Fin n)

/-- The linear stalk extension map `M_{e ▷ v}(M, F) = (M + F ∧ (p_v - p_u)/2, F)` transporting a
force-couple at the midpoint of edge `e` to vertex `v`. -/
noncomputable def momentExtendLinear (F : BarJointFramework V G n)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.1) : ForceCouple n →ₗ[ℝ] ForceCouple n where
  toFun mf :=
    (mf.1 + wedge2 mf.2 ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))), mf.2)
  map_add' mf₁ mf₂ := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, wedge2_add_left]
      abel
    · rfl
  map_smul' r mf := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, wedge2_smul_left, smul_add]
    · rfl

/-- The moment cosheaf `M` over a framework `(G, p)` in `ℝ^n`, with stalks `⋀^2 ℝ^n × ℝ^n` at
every edge and vertex and lever-arm extension maps `momentExtendLinear`. -/
@[expose, reducible] noncomputable def momentCosheaf (F : BarJointFramework V G n) :
    CellularCosheaf G ℝ where
  vertexStalk _ := ForceCouple n
  edgeStalk _ := ForceCouple n
  extendMap := momentExtendLinear F

@[simp]
theorem momentCosheaf_extendMap_apply (F : BarJointFramework V G n)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.1) (mf : ForceCouple n) :
    (momentCosheaf F).extendMap e v hv mf =
      (mf.1 + wedge2 mf.2 ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))), mf.2) := by rfl

/-- Linear equivalence translating a force-couple `(M, F)` by a spatial lever arm `a ∈ ℝ^n`. -/
noncomputable def shiftForceCoupleEquiv (a : EuclideanSpace ℝ (Fin n)) :
    ForceCouple n ≃ₗ[ℝ] ForceCouple n where
  toFun mf := (mf.1 - wedge2 mf.2 a, mf.2)
  invFun mf := (mf.1 + wedge2 mf.2 a, mf.2)
  left_inv mf := by
    apply Prod.ext <;> simp
  right_inv mf := by
    apply Prod.ext <;> simp
  map_add' mf₁ mf₂ := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, wedge2_add_left]
      abel
    · rfl
  map_smul' r mf := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, wedge2_smul_left, smul_sub]
    · rfl

@[simp]
theorem shiftForceCoupleEquiv_apply (a : EuclideanSpace ℝ (Fin n)) (mf : ForceCouple n) :
    shiftForceCoupleEquiv a mf = (mf.1 - wedge2 mf.2 a, mf.2) := by rfl

/-- Canonical cosheaf isomorphism `M ≃ constantCosheaf G ℝ (⋀^2 ℝ^n × ℝ^n)` translating
force-couples at vertex `p_v` and edge midpoint `(p_u + p_v)/2` to the origin. -/
noncomputable def momentCosheafIsoConstant (F : BarJointFramework V G n) :
    CellularCosheaf.Iso (momentCosheaf F) (constantCosheaf G ℝ (ForceCouple n)) where
  edgeEquiv e :=
    shiftForceCoupleEquiv ((1 / 2 : ℝ) •
      (F.pos (G.defaultOrientation.src e) + F.pos (G.defaultOrientation.dst e)))
  vertexEquiv v := shiftForceCoupleEquiv (F.pos v)
  comm_extend e v hv (mf : ForceCouple n) := by
    rcases mf with ⟨M, f⟩
    change (M - wedge2 f ((1 / 2 : ℝ) •
        (F.pos (G.defaultOrientation.src e) + F.pos (G.defaultOrientation.dst e))), f) =
      (M + wedge2 f ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))) -
        wedge2 f (F.pos v), f)
    apply Prod.ext
    · let o₀ := G.defaultOrientation
      have hpair : s(o₀.src e, o₀.dst e) = s(v, Sym2.Mem.other hv) := by
        rw [o₀.mk_eq, Sym2.other_spec hv]
      have hsum_pts : F.pos (o₀.src e) + F.pos (o₀.dst e) =
          F.pos v + F.pos (Sym2.Mem.other hv) := by
        rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, add_comm]
      have hvec : (1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv)) - F.pos v =
          - ((1 / 2 : ℝ) • (F.pos (o₀.src e) + F.pos (o₀.dst e))) := by
        rw [hsum_pts, smul_sub, smul_add]
        module
      have hwedge : wedge2 f ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))) -
          wedge2 f (F.pos v) =
          - wedge2 f ((1 / 2 : ℝ) • (F.pos (o₀.src e) + F.pos (o₀.dst e))) := by
        rw [← wedge2_sub_right, hvec, wedge2_neg_right]
      calc
        M - wedge2 f ((1 / 2 : ℝ) • (F.pos (o₀.src e) + F.pos (o₀.dst e)))
            = M + (wedge2 f ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))) -
                wedge2 f (F.pos v)) := by rw [hwedge, sub_eq_add_neg]
        _ = M + wedge2 f ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))) -
              wedge2 f (F.pos v) := by abel
    · rfl

@[simp]
theorem momentCosheafIsoConstant_vertexEquiv_apply (F : BarJointFramework V G n)
    (v : V) (mf : ForceCouple n) :
    (momentCosheafIsoConstant F).vertexEquiv v mf =
      (mf.1 - wedge2 mf.2 (F.pos v), mf.2) := by rfl

@[simp]
theorem momentCosheafIsoConstant_edgeEquiv_apply (F : BarJointFramework V G n)
    (e : G.edgeSet) (mf : ForceCouple n) :
    (momentCosheafIsoConstant F).edgeEquiv e mf =
      (mf.1 - wedge2 mf.2 ((1 / 2 : ℝ) •
        (F.pos (G.defaultOrientation.src e) + F.pos (G.defaultOrientation.dst e))), mf.2) := by rfl

/-- The injective cosheaf embedding `φ : F → M` mapping axial bar forces into force-couples with
zero moment component. -/
noncomputable def forceToMomentCosheafMap (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) :
    CellularCosheaf.Hom (forceCosheaf F orient) (momentCosheaf F) where
  onEdge e :=
    { toFun := fun (t : ℝ) ↦ ((0, t • edgeDirection F orient e) : ForceCouple n)
      map_add' := fun (t₁ : ℝ) (t₂ : ℝ) ↦ by
        apply Prod.ext
        · exact (add_zero 0).symm
        · exact add_smul t₁ t₂ _
      map_smul' := fun r (t : ℝ) ↦ by
        apply Prod.ext
        · exact (smul_zero r).symm
        · exact mul_smul r t _ }
  onVertex _ :=
    { toFun := fun (f : EuclideanSpace ℝ (Fin n)) ↦ ((0, f) : ForceCouple n)
      map_add' := fun _ _ ↦ by
        apply Prod.ext
        · exact (add_zero 0).symm
        · rfl
      map_smul' := fun r _ ↦ by
        apply Prod.ext
        · exact (smul_zero r).symm
        · rfl }
  comm_extend e v hv (t : ℝ) := by
    change (0 + wedge2 (t • edgeDirection F orient e)
        ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))), t • edgeDirection F orient e) =
      (0, t • edgeDirection F orient e)
    apply Prod.ext
    · have hmem := edgeDirection_mem_edgeLineSubmodule F orient e
      rw [mem_edgeLineSubmodule_iff F hv] at hmem
      rcases hmem with ⟨c, hc⟩
      rw [← hc, smul_smul, wedge2_smul_left, wedge2_smul_right, wedge2_self, smul_zero, smul_zero,
        add_zero]
    · rfl

@[simp]
theorem forceToMomentCosheafMap_onEdge_apply (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (e : G.edgeSet) (t : ℝ) :
    (forceToMomentCosheafMap F orient).onEdge e t = (0, t • edgeDirection F orient e) := by rfl

@[simp]
theorem forceToMomentCosheafMap_onVertex_apply (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (v : V) (f : EuclideanSpace ℝ (Fin n)) :
    (forceToMomentCosheafMap F orient).onVertex v f = (0, f) := by rfl

/-- The quotient linear map `ℝ^n ⧸ e →ₗ[ℝ] ⋀^2 ℝ^n` induced by `f ↦ f ∧ (p_v - p_u)/2` on an
edge `e` incident to `v`. -/
noncomputable def anchoredEdgeMomentMap (F : BarJointFramework V G n)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.1) :
    (EuclideanSpace ℝ (Fin n) ⧸ edgeLineSubmodule F e) →ₗ[ℝ] Bivector n :=
  Submodule.liftQ (edgeLineSubmodule F e)
    { toFun := fun f ↦ wedge2 f ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv)))
      map_add' := fun f₁ f₂ ↦ wedge2_add_left f₁ f₂ _
      map_smul' := fun r f ↦ wedge2_smul_left r f _ } <| by
    intro f hf
    rw [mem_edgeLineSubmodule_iff F hv] at hf
    rcases hf with ⟨t, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
    rw [wedge2_smul_left, wedge2_smul_right, wedge2_self, smul_zero, smul_zero]

/-- The anchored cosheaf `N = M / φ(F)` over `(G, p)` in `ℝ^n`, with edge stalks
`⋀^2 ℝ^n × (ℝ^n ⧸ e)` (bending/torsion moments and transverse shears) and vertex stalks
`⋀^2 ℝ^n` (nodal moments). -/
@[expose, reducible] noncomputable def anchoredCosheaf (F : BarJointFramework V G n) :
    CellularCosheaf G ℝ where
  vertexStalk _ := Bivector n
  edgeStalk e := Bivector n × (EuclideanSpace ℝ (Fin n) ⧸ edgeLineSubmodule F e)
  extendMap e v hv :=
    { toFun := fun mq ↦ mq.1 + anchoredEdgeMomentMap F e v hv mq.2
      map_add' := fun mq₁ mq₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun r mq ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add] }

@[simp]
theorem anchoredCosheaf_vertexStalk (F : BarJointFramework V G n) (v : V) :
    (anchoredCosheaf F).vertexStalk v = Bivector n := by rfl

@[simp]
theorem anchoredCosheaf_edgeStalk (F : BarJointFramework V G n) (e : G.edgeSet) :
    (anchoredCosheaf F).edgeStalk e =
      (Bivector n × (EuclideanSpace ℝ (Fin n) ⧸ edgeLineSubmodule F e)) := by rfl

theorem anchoredCosheaf_extendMap_apply (F : BarJointFramework V G n)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.1) (M : Bivector n)
    (f : EuclideanSpace ℝ (Fin n)) :
    (anchoredCosheaf F).extendMap e v hv (M, Submodule.Quotient.mk f) =
      M + wedge2 f ((1 / 2 : ℝ) • (F.pos v - F.pos (Sym2.Mem.other hv))) := by rfl

/-- The quotient cosheaf projection `π : M → N` eliminating axial bar forces and nodal
translational reactions. -/
noncomputable def momentToAnchoredCosheafMap (F : BarJointFramework V G n) :
    CellularCosheaf.Hom (momentCosheaf F) (anchoredCosheaf F) where
  onEdge _ :=
    { toFun := fun (mf : ForceCouple n) ↦ (mf.1, Submodule.Quotient.mk mf.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  onVertex _ :=
    { toFun := fun (mf : ForceCouple n) ↦ mf.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comm_extend _ _ _ _ := rfl

@[simp]
theorem momentToAnchoredCosheafMap_onEdge_apply (F : BarJointFramework V G n)
    (e : G.edgeSet) (mf : ForceCouple n) :
    (momentToAnchoredCosheafMap F).onEdge e mf = (mf.1, Submodule.Quotient.mk mf.2) := by rfl

@[simp]
theorem momentToAnchoredCosheafMap_onVertex_apply (F : BarJointFramework V G n)
    (v : V) (mf : ForceCouple n) :
    (momentToAnchoredCosheafMap F).onVertex v mf = mf.1 := by rfl

/-- Short exactness of `0 → F --φ--> M --π--> N → 0` at every vertex and edge stalk for any
non-degenerate bar-joint framework `(G, p)` in `ℝ^n`. -/
theorem forceMomentAnchoredShortExact (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) :
    CellularCosheaf.IsShortExact (forceToMomentCosheafMap F orient)
      (momentToAnchoredCosheafMap F) where
  onEdge_injective e (t₁ : ℝ) (t₂ : ℝ) h := by
    have h2 : t₁ • edgeDirection F orient e = t₂ • edgeDirection F orient e :=
      congr_arg Prod.snd h
    exact smul_left_injective ℝ (edgeDirection_ne_zero F orient e) h2
  onEdge_surjective e mq := by
    rcases mq with ⟨M, q⟩
    induction q using Submodule.Quotient.induction_on with
    | H f => exact ⟨((M, f) : ForceCouple n), rfl⟩
  onEdge_exact e := by
    apply Submodule.ext
    intro (mf : ForceCouple n)
    rcases mf with ⟨M, f⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨(t : ℝ), ht⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
      apply Prod.ext
      · rfl
      · exact (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.smul_mem _ t (edgeDirection_mem_edgeLineSubmodule F orient e))
    · intro hker
      have hM : M = 0 := congr_arg Prod.fst hker
      have hf : f ∈ edgeLineSubmodule F e :=
        (Submodule.Quotient.mk_eq_zero _).mp (congr_arg Prod.snd hker)
      have hmem : edgeDirection F orient e ∈ edgeLineSubmodule F e :=
        edgeDirection_mem_edgeLineSubmodule F orient e
      rw [edgeLineSubmodule_def, Submodule.mem_span_singleton] at hf hmem
      rcases hf with ⟨a, ha⟩
      rcases hmem with ⟨b, hb⟩
      have hb0 : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_smul] at hb
        exact edgeDirection_ne_zero F orient e hb.symm
      refine ⟨a * b⁻¹, Prod.ext hM.symm ?_⟩
      change (a * b⁻¹) • edgeDirection F orient e = f
      rw [mul_smul, ← hb, inv_smul_smul₀ hb0, ha]
  onVertex_injective _ (f₁ : EuclideanSpace ℝ (Fin n)) (f₂ : EuclideanSpace ℝ (Fin n)) h :=
    congr_arg Prod.snd h
  onVertex_surjective _ M := ⟨((M, 0) : ForceCouple n), rfl⟩
  onVertex_exact _ := by
    apply Submodule.ext
    intro (mf : ForceCouple n)
    rcases mf with ⟨M, f⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨(g : EuclideanSpace ℝ (Fin n)), hg⟩
      exact congr_arg Prod.fst hg |>.symm
    · intro hM
      exact ⟨f, Prod.ext hM.symm rfl⟩

end Cosheaves

end Papers.arxiv_2404_07184
