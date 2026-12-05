module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.DobsonClassification
public import Papers.arxiv_2411_07652.Extensions
public import Papers.arxiv_2411_07652.SylowAbelian

/-!
# Pointed Disconnected Component Lifts and Aligned Reductions

This module formalizes the pointed coset-component equivalences, coset-preserving Haar-graph
lifts, and aligned disconnected component reduction (Section 4, Lemma 4.22) of Dobson and Robson
("On the BCI Problem", arXiv:2411.07652v1) under standard Lean axioms:

1. **Pointed coset-component equivalences and coset-preserving lifts**:
   `pointedCosetProdEquiv`, `pointedHaarComponentEquiv`, `pointedHaarGraphSubsetIsoWreath`,
   `liftCosetComponentEquiv`, `liftComponentPermToHaar`, `liftComponentPermToHaarHom`, and the
   exact Haar-graph pushforward identities `permMapGraph_liftCosetComponentEquiv` and
   `permMapGraph_liftComponentPermToHaar`.
2. **Aligned disconnected component reduction**:
   `haarGraph_reachable_zero_one_eq_subgroup_iff`,
   `disconnected_aligned_iso_by_component_solvingSet`, and
   `disconnected_component_eq_iso_by_solvingSet`.

## Main declarations

* `Papers.«arxiv-2411.07652».pointedCosetProdEquiv`,
  `Papers.«arxiv-2411.07652».pointedHaarComponentEquiv`,
  `Papers.«arxiv-2411.07652».pointedHaarGraphSubsetIsoWreath`,
  `Papers.«arxiv-2411.07652».liftCosetComponentEquiv`,
  `Papers.«arxiv-2411.07652».liftComponentPermToHaar`,
  `Papers.«arxiv-2411.07652».liftComponentPermToHaarHom`,
  `Papers.«arxiv-2411.07652».permMapGraph_liftCosetComponentEquiv`,
  `Papers.«arxiv-2411.07652».permMapGraph_liftComponentPermToHaar`
* `Papers.«arxiv-2411.07652».haarGraph_reachable_zero_one_eq_subgroup_iff`,
  `Papers.«arxiv-2411.07652».disconnected_aligned_iso_by_component_solvingSet`,
  `Papers.«arxiv-2411.07652».disconnected_component_eq_iso_by_solvingSet`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Lemma 4.22 (`\label{disconnected main}`, L1048–1059):
    `disconnected_aligned_iso_by_component_solvingSet`,
    `disconnected_component_eq_iso_by_solvingSet`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### 1. Pointed Coset-Component Equivalences and Coset-Preserving Lifts -/

section PointedCosetAndComponentLift

/-- Pointed coset-product equivalence `G ≃ (G ⧸ H) × H` choosing `1 : G` as the representative of
the identity left coset `((1 : G) : G ⧸ H)`, so that `(h : G) ↦ (((1 : G) : G ⧸ H), h)` for every
`h : H`. -/
noncomputable def pointedCosetProdEquiv {G : Type*} [Group G] (H : Subgroup G) :
    G ≃ (G ⧸ H) × H where
  toFun g :=
    let _ := Classical.propDecidable
    ((g : G ⧸ H),
      ⟨(if (g : G ⧸ H) = ((1 : G) : G ⧸ H) then (1 : G) else Quotient.out (g : G ⧸ H))⁻¹ * g,
        QuotientGroup.eq.mp (by
          split_ifs with hq
          · exact hq.symm
          · exact Quotient.out_eq (g : G ⧸ H))⟩)
  invFun p :=
    let _ := Classical.propDecidable
    (if p.1 = ((1 : G) : G ⧸ H) then (1 : G) else Quotient.out p.1) * p.2.1
  left_inv g := mul_inv_cancel_left _ _
  right_inv := fun ⟨q, h⟩ ↦ by
    let _ := Classical.propDecidable
    dsimp only
    let r : G := if q = ((1 : G) : G ⧸ H) then 1 else Quotient.out q
    have hrep : (r : G ⧸ H) = q := by
      dsimp [r]; split_ifs with hq
      · exact hq.symm
      · exact Quotient.out_eq q
    have hcos : ((r * h.1 : G) : G ⧸ H) = q :=
      (QuotientGroup.eq.mpr (by simp)).symm.trans hrep
    ext
    · exact hcos
    · dsimp only
      change ((if ((r * h.1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) then (1 : G)
        else Quotient.out ((r * h.1 : G) : G ⧸ H))⁻¹ * (r * h.1)) = h.1
      rw [hcos]
      exact inv_mul_cancel_left r h.1

/-- First coordinate of `pointedCosetProdEquiv H g`. -/
@[simp, grind =]
theorem pointedCosetProdEquiv_fst {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    (pointedCosetProdEquiv H g).1 = (g : G ⧸ H) := rfl

/-- On elements `(h : G)` of `H`, `pointedCosetProdEquiv H` evaluates to
`(((1 : G) : G ⧸ H), h)`. -/
@[simp, grind =]
theorem pointedCosetProdEquiv_coe {G : Type*} [Group G] (H : Subgroup G) (h : H) :
    pointedCosetProdEquiv H (h : G) = (((1 : G) : G ⧸ H), h) := by
  have hmk : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    QuotientGroup.eq.mpr (by simp)
  ext
  · exact hmk
  · simp [pointedCosetProdEquiv, hmk]

/-- `pointedCosetProdEquiv H` sends `1 : G` to `(((1 : G) : G ⧸ H), 1)`. -/
@[simp]
theorem pointedCosetProdEquiv_one {G : Type*} [Group G] (H : Subgroup G) :
    pointedCosetProdEquiv H (1 : G) = (((1 : G) : G ⧸ H), 1) :=
  pointedCosetProdEquiv_coe H 1

/-- `(pointedCosetProdEquiv H).symm` sends `(((1 : G) : G ⧸ H), h)` to `(h : G)`. -/
@[simp, grind =]
theorem pointedCosetProdEquiv_symm_one {G : Type*} [Group G] (H : Subgroup G) (h : H) :
    (pointedCosetProdEquiv H).symm (((1 : G) : G ⧸ H), h) = (h : G) := by
  simp [pointedCosetProdEquiv]

private lemma pointedCosetProdEquiv_snd_inv_mul {G : Type*} [Group G] (H : Subgroup G) {x y : G}
    (hcos : (x : G ⧸ H) = (y : G ⧸ H)) :
    ((pointedCosetProdEquiv H x).2 : G)⁻¹ * (pointedCosetProdEquiv H y).2 = x⁻¹ * y := by
  dsimp [pointedCosetProdEquiv]
  rw [← hcos]
  group

/-- Pointed coset-component equivalence `ZMod 2 × G ≃ (G ⧸ H) × (ZMod 2 × H)` sending `(i, h.1)`
to `(((1 : G) : G ⧸ H), (i, h))` for every `i : ZMod 2` and `h : H`. -/
noncomputable def pointedHaarComponentEquiv {G : Type*} [Group G] (H : Subgroup G) :
    ZMod 2 × G ≃ (G ⧸ H) × (ZMod 2 × H) where
  toFun p := ((pointedCosetProdEquiv H p.2).1, (p.1, (pointedCosetProdEquiv H p.2).2))
  invFun q := (q.2.1, (pointedCosetProdEquiv H).symm (q.1, q.2.2))
  left_inv p := Prod.ext rfl ((pointedCosetProdEquiv H).symm_apply_apply p.2)
  right_inv := fun ⟨q₁, i, h₂⟩ ↦ by
    dsimp only
    rw [(pointedCosetProdEquiv H).apply_symm_apply]

/-- Coset coordinate of `pointedHaarComponentEquiv H p`. -/
@[simp, grind =]
theorem pointedHaarComponentEquiv_fst {G : Type*} [Group G] (H : Subgroup G) (p : ZMod 2 × G) :
    (pointedHaarComponentEquiv H p).1 = (p.2 : G ⧸ H) := rfl

/-- Bipartition coordinate of `pointedHaarComponentEquiv H p`. -/
@[simp, grind =]
theorem pointedHaarComponentEquiv_snd_fst {G : Type*} [Group G] (H : Subgroup G)
    (p : ZMod 2 × G) :
    (pointedHaarComponentEquiv H p).2.1 = p.1 := rfl

/-- On `(i, (h : G))`, `pointedHaarComponentEquiv H` evaluates to
`(((1 : G) : G ⧸ H), (i, h))`. -/
@[simp, grind =]
theorem pointedHaarComponentEquiv_coe {G : Type*} [Group G] (H : Subgroup G) (i : ZMod 2)
    (h : H) :
    pointedHaarComponentEquiv H (i, (h : G)) = (((1 : G) : G ⧸ H), (i, h)) := by
  change ((pointedCosetProdEquiv H (h : G)).1, (i, (pointedCosetProdEquiv H (h : G)).2)) = _
  rw [pointedCosetProdEquiv_coe]

/-- On `(i, 1)`, `pointedHaarComponentEquiv H` evaluates to `(((1 : G) : G ⧸ H), (i, 1))`. -/
@[simp]
theorem pointedHaarComponentEquiv_one {G : Type*} [Group G] (H : Subgroup G) (i : ZMod 2) :
    pointedHaarComponentEquiv H (i, (1 : G)) = (((1 : G) : G ⧸ H), (i, 1)) :=
  pointedHaarComponentEquiv_coe H i 1

/-- `(pointedHaarComponentEquiv H).symm` sends `(((1 : G) : G ⧸ H), p)` to `(p.1, (p.2 : G))`. -/
@[simp, grind =]
theorem pointedHaarComponentEquiv_symm_one {G : Type*} [Group G] (H : Subgroup G)
    (p : ZMod 2 × H) :
    (pointedHaarComponentEquiv H).symm (((1 : G) : G ⧸ H), p) = (p.1, (p.2 : G)) := by
  change (p.1, (pointedCosetProdEquiv H).symm (((1 : G) : G ⧸ H), p.2)) = _
  rw [pointedCosetProdEquiv_symm_one]

/-- Explicit pointed graph isomorphism `haarGraph G T ≃g graphWreath (⊥ : SimpleGraph (G ⧸ H))
(haarGraph H (Subtype.val ⁻¹' T))` with underlying equivalence `pointedHaarComponentEquiv H`
whenever `T ⊆ (H : Set G)`. -/
noncomputable def pointedHaarGraphSubsetIsoWreath {G : Type*} [Group G] {T : Set G}
    {H : Subgroup G} (hTH : T ⊆ (H : Set G)) :
    haarGraph G T ≃g
      graphWreath (⊥ : SimpleGraph (G ⧸ H)) (haarGraph H (Subtype.val ⁻¹' T)) where
  toEquiv := pointedHaarComponentEquiv H
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    rw [graphWreath_adj]
    simp only [SimpleGraph.bot_adj, or_false, pointedHaarComponentEquiv_fst]
    constructor
    · rintro ⟨hcos, hadj⟩
      rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
      · exact False.elim (haarGraph_not_adj_same _ 0 _ _ hadj)
      · rw [haarGraph_adj_zero_one]
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (0, (pointedCosetProdEquiv H x).2)
          (1, (pointedCosetProdEquiv H y).2) at hadj
        rw [haarGraph_adj_zero_one, Set.mem_preimage] at hadj
        change (((pointedCosetProdEquiv H x).2 : G)⁻¹ * (pointedCosetProdEquiv H y).2) ∈ T at hadj
        rwa [pointedCosetProdEquiv_snd_inv_mul H hcos] at hadj
      · rw [haarGraph_adj_one_zero]
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (1, (pointedCosetProdEquiv H x).2)
          (0, (pointedCosetProdEquiv H y).2) at hadj
        rw [haarGraph_adj_one_zero, Set.mem_preimage] at hadj
        change (((pointedCosetProdEquiv H y).2 : G)⁻¹ * (pointedCosetProdEquiv H x).2) ∈ T at hadj
        rwa [pointedCosetProdEquiv_snd_inv_mul H hcos.symm] at hadj
      · exact False.elim (haarGraph_not_adj_same _ 1 _ _ hadj)
    · rintro (⟨rfl, rfl, hxy⟩ | ⟨rfl, rfl, hyx⟩)
      · have hcos : (x : G ⧸ H) = (y : G ⧸ H) := QuotientGroup.eq.mpr (hTH hxy)
        refine ⟨hcos, ?_⟩
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (0, (pointedCosetProdEquiv H x).2)
          (1, (pointedCosetProdEquiv H y).2)
        rw [haarGraph_adj_zero_one, Set.mem_preimage]
        change (((pointedCosetProdEquiv H x).2 : G)⁻¹ * (pointedCosetProdEquiv H y).2) ∈ T
        rwa [pointedCosetProdEquiv_snd_inv_mul H hcos]
      · have hcos : (x : G ⧸ H) = (y : G ⧸ H) := (QuotientGroup.eq.mpr (hTH hyx)).symm
        refine ⟨hcos, ?_⟩
        change (haarGraph H (Subtype.val ⁻¹' T)).Adj (1, (pointedCosetProdEquiv H x).2)
          (0, (pointedCosetProdEquiv H y).2)
        rw [haarGraph_adj_one_zero, Set.mem_preimage]
        change (((pointedCosetProdEquiv H y).2 : G)⁻¹ * (pointedCosetProdEquiv H x).2) ∈ T
        rwa [pointedCosetProdEquiv_snd_inv_mul H hcos.symm]

/-- Underlying equivalence of `pointedHaarGraphSubsetIsoWreath hTH`. -/
@[simp]
theorem pointedHaarGraphSubsetIsoWreath_toEquiv {G : Type*} [Group G] {T : Set G}
    {H : Subgroup G} (hTH : T ⊆ (H : Set G)) :
    (pointedHaarGraphSubsetIsoWreath hTH).toEquiv = pointedHaarComponentEquiv H := rfl

private def isoOfPermMapGraphEq {V : Type*} {Γ₁ Γ₂ : SimpleGraph V} {φ : Equiv.Perm V}
    (h : permMapGraph φ Γ₁ = Γ₂) : Γ₁ ≃g Γ₂ where
  toEquiv := φ
  map_rel_iff' := by intro u v; rw [← h]; exact permMapGraph_adj_apply φ Γ₁ u v

/-- Coset-preserving permutation of `ZMod 2 × G` lifting a quotient bijection
`α_Q : (G ⧸ K) ≃ (G ⧸ H)` and a component bijection `ω : ZMod 2 × K ≃ ZMod 2 × H` across
`pointedHaarComponentEquiv K` and `pointedHaarComponentEquiv H`. -/
noncomputable def liftCosetComponentEquiv {G : Type*} [Group G] {K H : Subgroup G}
    (α_Q : (G ⧸ K) ≃ (G ⧸ H)) (ω : ZMod 2 × K ≃ ZMod 2 × H) : Equiv.Perm (ZMod 2 × G) :=
  ((pointedHaarComponentEquiv K).trans (Equiv.prodCongr α_Q ω)).trans
    (pointedHaarComponentEquiv H).symm

/-- Inverse of `liftCosetComponentEquiv α_Q ω`. -/
@[simp]
theorem liftCosetComponentEquiv_inv {G : Type*} [Group G] {K H : Subgroup G}
    (α_Q : (G ⧸ K) ≃ (G ⧸ H)) (ω : ZMod 2 × K ≃ ZMod 2 × H) :
    (liftCosetComponentEquiv α_Q ω)⁻¹ = liftCosetComponentEquiv α_Q.symm ω.symm :=
  Equiv.ext fun _ ↦ rfl

/-- Action of `liftCosetComponentEquiv α_Q ω` on the coset projection to `G ⧸ H`. -/
@[simp]
theorem liftCosetComponentEquiv_coset {G : Type*} [Group G] {K H : Subgroup G}
    (α_Q : (G ⧸ K) ≃ (G ⧸ H)) (ω : ZMod 2 × K ≃ ZMod 2 × H) (p : ZMod 2 × G) :
    ((liftCosetComponentEquiv α_Q ω p).2 : G ⧸ H) = α_Q (p.2 : G ⧸ K) := by
  have h := (pointedHaarComponentEquiv H).apply_symm_apply
    (Equiv.prodCongr α_Q ω (pointedHaarComponentEquiv K p))
  exact congrArg Prod.fst h

/-- When `α_Q` sends the identity coset of `K` to the identity coset of `H`,
`liftCosetComponentEquiv α_Q ω` restricts on `ZMod 2 × K` to `ω`. -/
theorem liftCosetComponentEquiv_apply_coe {G : Type*} [Group G] {K H : Subgroup G}
    {α_Q : (G ⧸ K) ≃ (G ⧸ H)} (hα1 : α_Q ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ H))
    (ω : ZMod 2 × K ≃ ZMod 2 × H) (i : ZMod 2) (k : K) :
    liftCosetComponentEquiv α_Q ω (i, (k : G)) = ((ω (i, k)).1, ((ω (i, k)).2 : G)) := by
  dsimp [liftCosetComponentEquiv]
  rw [pointedHaarComponentEquiv_coe]
  change (pointedHaarComponentEquiv H).symm (α_Q ((1 : G) : G ⧸ K), ω (i, k)) = _
  rw [hα1, pointedHaarComponentEquiv_symm_one]

/-- When `α_Q` fixes the identity coset and `ω (0, 1) = (0, 1)`, `liftCosetComponentEquiv α_Q ω`
fixes `(0, 1)`. -/
theorem liftCosetComponentEquiv_fix_zero_one {G : Type*} [Group G] {K H : Subgroup G}
    {α_Q : (G ⧸ K) ≃ (G ⧸ H)} (hα1 : α_Q ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ H))
    {ω : ZMod 2 × K ≃ ZMod 2 × H} (hω1 : ω (0, 1) = (0, 1)) :
    liftCosetComponentEquiv α_Q ω (0, 1) = (0, 1) := by
  have h := liftCosetComponentEquiv_apply_coe hα1 ω 0 1
  rw [hω1] at h
  exact h

/-- Exact Haar-graph pushforward along `liftCosetComponentEquiv α_Q ω`: if `T ⊆ K`, `U ⊆ H`, and
`ω` underlies a graph isomorphism `haarGraph K (Subtype.val ⁻¹' T) ≃g haarGraph H (Subtype.val ⁻¹'
U)`, then `permMapGraph (liftCosetComponentEquiv α_Q ω) (haarGraph G T) = haarGraph G U`. -/
theorem permMapGraph_liftCosetComponentEquiv {G : Type*} [Group G] {K H : Subgroup G}
    (α_Q : (G ⧸ K) ≃ (G ⧸ H)) {ω : ZMod 2 × K ≃ ZMod 2 × H} {T U : Set G}
    (hTK : T ⊆ (K : Set G)) (hUH : U ⊆ (H : Set G))
    (e_ω : haarGraph K (Subtype.val ⁻¹' T) ≃g haarGraph H (Subtype.val ⁻¹' U))
    (hω : e_ω.toEquiv = ω) :
    permMapGraph (liftCosetComponentEquiv α_Q ω) (haarGraph G T) = haarGraph G U := by
  let isoK := pointedHaarGraphSubsetIsoWreath hTK
  let isoH := pointedHaarGraphSubsetIsoWreath hUH
  have heK (u : ZMod 2 × G) :
      isoK ((liftCosetComponentEquiv α_Q ω)⁻¹ u) =
        (α_Q.symm (isoH u).1, e_ω.symm (isoH u).2) := by
    have h := (pointedHaarComponentEquiv K).apply_symm_apply
      (Equiv.prodCongr α_Q.symm ω.symm (pointedHaarComponentEquiv H u))
    have hsymm : e_ω.symm (pointedHaarComponentEquiv H u).2 =
        ω.symm (pointedHaarComponentEquiv H u).2 := by
      change e_ω.toEquiv.symm _ = _; rw [hω]
    change pointedHaarComponentEquiv K (liftCosetComponentEquiv α_Q.symm ω.symm u) =
      (α_Q.symm (pointedHaarComponentEquiv H u).1, e_ω.symm (pointedHaarComponentEquiv H u).2)
    rw [hsymm]
    exact h
  ext u v
  rw [permMapGraph_adj, ← isoK.map_rel_iff, ← isoH.map_rel_iff, heK u, heK v,
    graphWreath_adj, graphWreath_adj]
  simp only [SimpleGraph.bot_adj, or_false, α_Q.symm.injective.eq_iff, e_ω.symm.map_rel_iff]

/-- Lift `(1_{G/H} × s)` of a component permutation `s : Equiv.Perm (ZMod 2 × H)` to
`Equiv.Perm (ZMod 2 × G)` via `pointedHaarComponentEquiv H`. -/
noncomputable def liftComponentPermToHaar {G : Type*} [Group G] (H : Subgroup G)
    (s : Equiv.Perm (ZMod 2 × H)) : Equiv.Perm (ZMod 2 × G) :=
  Equiv.permCongr (pointedHaarComponentEquiv H).symm (Equiv.prodCongr (Equiv.refl (G ⧸ H)) s)

/-- Agreement between `liftComponentPermToHaar H s` and
`liftCosetComponentEquiv (Equiv.refl (G ⧸ H)) s`. -/
theorem liftComponentPermToHaar_eq_liftCosetComponentEquiv {G : Type*} [Group G] (H : Subgroup G)
    (s : Equiv.Perm (ZMod 2 × H)) :
    liftComponentPermToHaar H s = liftCosetComponentEquiv (Equiv.refl (G ⧸ H)) s :=
  Equiv.ext fun _ ↦ rfl

/-- Group homomorphism `Equiv.Perm (ZMod 2 × H) →* Equiv.Perm (ZMod 2 × G)` sending `s` to
`liftComponentPermToHaar H s`. -/
noncomputable def liftComponentPermToHaarHom {G : Type*} [Group G] (H : Subgroup G) :
    Equiv.Perm (ZMod 2 × H) →* Equiv.Perm (ZMod 2 × G) where
  toFun := liftComponentPermToHaar H
  map_one' := Equiv.ext fun p ↦ (pointedHaarComponentEquiv H).symm_apply_apply p
  map_mul' s₁ s₂ := Equiv.ext fun p ↦ by
    dsimp [liftComponentPermToHaar]
    rw [(pointedHaarComponentEquiv H).apply_symm_apply]
    rfl

/-- Evaluation of `liftComponentPermToHaarHom H`. -/
@[simp, grind =]
theorem liftComponentPermToHaarHom_apply {G : Type*} [Group G] (H : Subgroup G)
    (s : Equiv.Perm (ZMod 2 × H)) :
    liftComponentPermToHaarHom H s = liftComponentPermToHaar H s := rfl

/-- `liftComponentPermToHaar H` maps `1` to `1`. -/
@[simp]
theorem liftComponentPermToHaar_one {G : Type*} [Group G] (H : Subgroup G) :
    liftComponentPermToHaar H 1 = 1 :=
  map_one (liftComponentPermToHaarHom H)

/-- `liftComponentPermToHaar H` preserves multiplication. -/
@[simp]
theorem liftComponentPermToHaar_mul {G : Type*} [Group G] (H : Subgroup G)
    (s₁ s₂ : Equiv.Perm (ZMod 2 × H)) :
    liftComponentPermToHaar H (s₁ * s₂) =
      liftComponentPermToHaar H s₁ * liftComponentPermToHaar H s₂ :=
  map_mul (liftComponentPermToHaarHom H) s₁ s₂

/-- `liftComponentPermToHaar H` preserves inverses. -/
@[simp]
theorem liftComponentPermToHaar_inv {G : Type*} [Group G] (H : Subgroup G)
    (s : Equiv.Perm (ZMod 2 × H)) :
    (liftComponentPermToHaar H s)⁻¹ = liftComponentPermToHaar H s⁻¹ :=
  (map_inv (liftComponentPermToHaarHom H) s).symm

/-- On elements `(i, (h : G))` of `ZMod 2 × H`, `liftComponentPermToHaar H s` acts directly via
`s`. -/
@[simp, grind =]
theorem liftComponentPermToHaar_apply_coe {G : Type*} [Group G] (H : Subgroup G)
    (s : Equiv.Perm (ZMod 2 × H)) (i : ZMod 2) (h : H) :
    liftComponentPermToHaar H s (i, (h : G)) = ((s (i, h)).1, ((s (i, h)).2 : G)) := by
  rw [liftComponentPermToHaar_eq_liftCosetComponentEquiv]
  exact liftCosetComponentEquiv_apply_coe rfl s i h

/-- Action of `liftComponentPermToHaar H s` on `(0, 1)`. -/
theorem liftComponentPermToHaar_apply_zero_one {G : Type*} [Group G] (H : Subgroup G)
    (s : Equiv.Perm (ZMod 2 × H)) :
    liftComponentPermToHaar H s (0, (1 : G)) = ((s (0, 1)).1, ((s (0, 1)).2 : G)) :=
  liftComponentPermToHaar_apply_coe H s 0 1

/-- If `s (0, 1) = (0, 1)`, then `liftComponentPermToHaar H s (0, 1) = (0, 1)`. -/
theorem liftComponentPermToHaar_fix_zero_one {G : Type*} [Group G] (H : Subgroup G)
    {s : Equiv.Perm (ZMod 2 × H)} (hs : s (0, 1) = (0, 1)) :
    liftComponentPermToHaar H s (0, 1) = (0, 1) := by
  rw [liftComponentPermToHaar_apply_zero_one, hs]; rfl

/-- Preservation of the solving-set normalization condition on `haarPart _ 0` under
`liftComponentPermToHaar H`. -/
theorem liftComponentPermToHaar_mem_haarPart_zero_imp {G : Type*} [Group G] (H : Subgroup G)
    {s : Equiv.Perm (ZMod 2 × H)} (hs : s (0, 1) ∈ haarPart H 0 → s (0, 1) = (0, 1))
    (h0 : liftComponentPermToHaar H s (0, 1) ∈ haarPart G 0) :
    liftComponentPermToHaar H s (0, 1) = (0, 1) := by
  rw [mem_haarPart_iff, liftComponentPermToHaar_apply_zero_one] at h0
  exact liftComponentPermToHaar_fix_zero_one H (hs h0)

/-- Exact Haar-graph pushforward under `liftComponentPermToHaar H s`: if `S ⊆ H`, `T ⊆ H`, and
`permMapGraph s (haarGraph H (Subtype.val ⁻¹' S)) = haarGraph H (Subtype.val ⁻¹' T)`, then
`permMapGraph (liftComponentPermToHaar H s) (haarGraph G S) = haarGraph G T`. -/
theorem permMapGraph_liftComponentPermToHaar {G : Type*} [Group G] {H : Subgroup G}
    {S T : Set G} (hSH : S ⊆ (H : Set G)) (hTH : T ⊆ (H : Set G))
    {s : Equiv.Perm (ZMod 2 × H)}
    (hs : permMapGraph s (haarGraph H (Subtype.val ⁻¹' S)) = haarGraph H (Subtype.val ⁻¹' T)) :
    permMapGraph (liftComponentPermToHaar H s) (haarGraph G S) = haarGraph G T := by
  rw [liftComponentPermToHaar_eq_liftCosetComponentEquiv]
  exact permMapGraph_liftCosetComponentEquiv (Equiv.refl (G ⧸ H)) hSH hTH
    (isoOfPermMapGraphEq hs) rfl

end PointedCosetAndComponentLift

/-! ### 2. Aligned Disconnected Component Reduction -/

section AlignedComponentReduction

private lemma reachable_map_iso_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (Φ : Γ₁ ≃g Γ₂) (x y : V₁) :
    Γ₂.Reachable (Φ x) (Φ y) ↔ Γ₁.Reachable x y := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨w⟩ ↦ ⟨w.map Φ.toHom⟩⟩
  have hw := w.map Φ.symm.toHom
  change Γ₁.Walk (Φ.symm (Φ x)) (Φ.symm (Φ y)) at hw
  rw [Φ.symm_apply_apply, Φ.symm_apply_apply] at hw
  exact ⟨hw⟩

private lemma connected_of_iso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (hconn : Γ₁.Connected) (Φ : Γ₁ ≃g Γ₂) : Γ₂.Connected := by
  have : Nonempty V₂ := ⟨Φ hconn.nonempty.some⟩
  exact ⟨fun u v ↦ by
    have hr := (reachable_map_iso_iff Φ (Φ.symm u) (Φ.symm v)).mpr
      (hconn.preconnected (Φ.symm u) (Φ.symm v))
    rwa [Φ.apply_symm_apply, Φ.apply_symm_apply] at hr⟩

private def connectedComponentMapIso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (Φ : Γ₁ ≃g Γ₂) (x : V₁) :
    (Γ₁.connectedComponentMk x).toSimpleGraph ≃g
      (Γ₂.connectedComponentMk (Φ x)).toSimpleGraph where
  toFun p :=
    ⟨Φ p.1, by
      change Γ₂.connectedComponentMk (Φ p.1) = Γ₂.connectedComponentMk (Φ x)
      rw [SimpleGraph.ConnectedComponent.eq, reachable_map_iso_iff]
      exact SimpleGraph.ConnectedComponent.eq.mp p.2⟩
  invFun q :=
    ⟨Φ.symm q.1, by
      change Γ₁.connectedComponentMk (Φ.symm q.1) = Γ₁.connectedComponentMk x
      rw [SimpleGraph.ConnectedComponent.eq, ← reachable_map_iso_iff Φ, Φ.apply_symm_apply]
      exact SimpleGraph.ConnectedComponent.eq.mp q.2⟩
  left_inv p := Subtype.ext (Φ.symm_apply_apply p.1)
  right_inv q := Subtype.ext (Φ.apply_symm_apply q.1)
  map_rel_iff' := Φ.map_rel_iff

private def graphWreathBotComponentIso {Q V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    (q₀ : Q) (v₀ : V) :
    ((graphWreath (⊥ : SimpleGraph Q) Γ).connectedComponentMk (q₀, v₀)).toSimpleGraph ≃g Γ where
  toFun p := p.1.2
  invFun u :=
    ⟨(q₀, u), by
      change (graphWreath (⊥ : SimpleGraph Q) Γ).connectedComponentMk (q₀, u) =
        (graphWreath (⊥ : SimpleGraph Q) Γ).connectedComponentMk (q₀, v₀)
      rw [SimpleGraph.ConnectedComponent.eq, graphWreath_def, lexProd_bot_left_reachable_iff]
      exact ⟨rfl, hconn.preconnected u v₀⟩⟩
  left_inv p := by
    have hr := SimpleGraph.ConnectedComponent.eq.mp p.2
    have hq := (lexProd_bot_left_reachable_iff Γ p.1 (q₀, v₀)).mp hr |>.1
    exact Subtype.ext (Prod.ext hq.symm rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    intro p₁ p₂
    have hq₁ := (lexProd_bot_left_reachable_iff Γ p₁.1 (q₀, v₀)).mp
      (SimpleGraph.ConnectedComponent.eq.mp p₁.2) |>.1
    have hq₂ := (lexProd_bot_left_reachable_iff Γ p₂.1 (q₀, v₀)).mp
      (SimpleGraph.ConnectedComponent.eq.mp p₂.2) |>.1
    change Γ.Adj p₁.1.2 p₂.1.2 ↔ (graphWreath (⊥ : SimpleGraph Q) Γ).Adj p₁.1 p₂.1
    rw [graphWreath_adj, hq₁, hq₂]; simp

private noncomputable def graphWreathBotFiberIsoOfIso {Q₁ Q₂ V₁ V₂ : Type*} [Nonempty Q₁]
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (hconn₁ : Γ₁.Connected) (hconn₂ : Γ₂.Connected)
    (Ψ : graphWreath (⊥ : SimpleGraph Q₁) Γ₁ ≃g graphWreath (⊥ : SimpleGraph Q₂) Γ₂) :
    Γ₁ ≃g Γ₂ :=
  let q₁ : Q₁ := Classical.arbitrary Q₁
  let v₁ : V₁ := hconn₁.nonempty.some
  ((graphWreathBotComponentIso hconn₁ q₁ v₁).symm.trans
    (connectedComponentMapIso Ψ (q₁, v₁))).trans
      (graphWreathBotComponentIso hconn₂ (Ψ (q₁, v₁)).1 (Ψ (q₁, v₁)).2)

private theorem haarGraphSubsetComponentIso {G : Type*} [Group G] {S : Set G} {H : Subgroup G}
    (hSH : S ⊆ (H : Set G)) (hconn : (haarGraph H (Subtype.val ⁻¹' S)).Connected)
    (C : (haarGraph G S).ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g haarGraph H (Subtype.val ⁻¹' S)) := by
  refine C.ind fun v₀ ↦ ?_
  let isoW := pointedHaarGraphSubsetIsoWreath hSH
  exact ⟨(connectedComponentMapIso isoW v₀).trans
    (graphWreathBotComponentIso hconn (isoW v₀).1 (isoW v₀).2)⟩

/-- The connected component of `(0, 1)` in `haarGraph G S` has vertex set `Set.univ ×ˢ (H : Set G)`
if and only if `S ⊆ (H : Set G)` and `haarGraph H (Subtype.val ⁻¹' S)` is connected. -/
theorem haarGraph_reachable_zero_one_eq_subgroup_iff {G : Type*} [Group G] (H : Subgroup G)
    (S : Set G) :
    {p : ZMod 2 × G | (haarGraph G S).Reachable (0, 1) p} = Set.univ ×ˢ (H : Set G) ↔
      S ⊆ (H : Set G) ∧ (haarGraph H (Subtype.val ⁻¹' S)).Connected := by
  constructor
  · intro hcomp
    have hSH : S ⊆ (H : Set G) := fun s hs ↦ by
      have hadj : (haarGraph G S).Adj (0, 1) (1, s) := by
        rw [haarGraph_adj_zero_one, inv_one, one_mul]; exact hs
      have hmem : (1, s) ∈ {p : ZMod 2 × G | (haarGraph G S).Reachable (0, 1) p} := hadj.reachable
      rw [hcomp] at hmem; exact hmem.2
    refine ⟨hSH, ?_⟩
    let isoW := pointedHaarGraphSubsetIsoWreath hSH
    have hreach0 (u : ZMod 2 × H) : (haarGraph H (Subtype.val ⁻¹' S)).Reachable (0, 1) u := by
      have hmem : (u.1, (u.2 : G)) ∈ Set.univ ×ˢ (H : Set G) := ⟨trivial, u.2.2⟩
      rw [← hcomp] at hmem
      have hrW := (reachable_map_iso_iff isoW (0, 1) (u.1, (u.2 : G))).mpr hmem
      change ((⊥ : SimpleGraph (G ⧸ H)).lexProd (haarGraph H (Subtype.val ⁻¹' S))).Reachable
        (pointedHaarComponentEquiv H (0, 1))
        (pointedHaarComponentEquiv H (u.1, (u.2 : G))) at hrW
      rw [pointedHaarComponentEquiv_one, pointedHaarComponentEquiv_coe,
        lexProd_bot_left_reachable_iff] at hrW
      exact hrW.2
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  · rintro ⟨hSH, hconn⟩
    let isoW := pointedHaarGraphSubsetIsoWreath hSH
    ext ⟨i, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, SetLike.mem_coe, true_and]
    rw [← reachable_map_iso_iff isoW]
    change ((⊥ : SimpleGraph (G ⧸ H)).lexProd (haarGraph H (Subtype.val ⁻¹' S))).Reachable
      (pointedHaarComponentEquiv H (0, 1)) (pointedHaarComponentEquiv H (i, x)) ↔ x ∈ H
    rw [pointedHaarComponentEquiv_one, lexProd_bot_left_reachable_iff,
      pointedHaarComponentEquiv_fst, QuotientGroup.eq, inv_one, one_mul]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hconn.preconnected (0, 1) _⟩⟩

/-- Aligned disconnected component isomorphism reduction: if `S ⊆ H` and `T ⊆ H` induce connected
component Haar graphs on `H`, and `Sol_H` is a Haar-graph solving set for
`haarGraph H (Subtype.val ⁻¹' S)`, then any isomorphism `haarGraph G S ≃g haarGraph G T` induces a
component isomorphism `haarGraph H (Subtype.val ⁻¹' S) ≃g haarGraph H (Subtype.val ⁻¹' T)` and is
realized on `ZMod 2 × G` by `liftComponentPermToHaar H s` for some `s ∈ Sol_H`. -/
theorem disconnected_aligned_iso_by_component_solvingSet {G : Type*} [Group G] {S T : Set G}
    {H : Subgroup G} (hSH : S ⊆ (H : Set G))
    (hconnS : (haarGraph H (Subtype.val ⁻¹' S)).Connected)
    (hTH : T ⊆ (H : Set G)) (hconnT : (haarGraph H (Subtype.val ⁻¹' T)).Connected)
    {Sol_H : Set (Equiv.Perm (ZMod 2 × H))}
    (hSol : IsHaarGraphSolvingSet H (Subtype.val ⁻¹' S) Sol_H)
    (hiso : Nonempty (haarGraph G S ≃g haarGraph G T)) :
    Nonempty (haarGraph H (Subtype.val ⁻¹' S) ≃g haarGraph H (Subtype.val ⁻¹' T)) ∧
      ∃ s ∈ Sol_H, permMapGraph (liftComponentPermToHaar H s) (haarGraph G S) = haarGraph G T := by
  rcases hiso with ⟨Φ⟩
  let Ψ := ((pointedHaarGraphSubsetIsoWreath hSH).symm.trans Φ).trans
    (pointedHaarGraphSubsetIsoWreath hTH)
  have hisoH : Nonempty (haarGraph H (Subtype.val ⁻¹' S) ≃g haarGraph H (Subtype.val ⁻¹' T)) :=
    ⟨graphWreathBotFiberIsoOfIso hconnS hconnT Ψ⟩
  obtain ⟨s, hs_mem, hs_map⟩ := ((isHaarGraphSolvingSet_iff H _ Sol_H).mp hSol).1 _ hisoH
  exact ⟨hisoH, s, hs_mem, permMapGraph_liftComponentPermToHaar hSH hTH hs_map⟩

/-- Component-subset reformulation of `disconnected_aligned_iso_by_component_solvingSet`: if the
connected components of `(0, 1)` in both `haarGraph G S` and `haarGraph G T` equal
`Set.univ ×ˢ (H : Set G)`, then any isomorphism between `haarGraph G S` and `haarGraph G T` is
realized by `liftComponentPermToHaar H s` for some `s ∈ Sol_H`. -/
theorem disconnected_component_eq_iso_by_solvingSet {G : Type*} [Group G] {S T : Set G}
    {H : Subgroup G}
    (hcompS : {p : ZMod 2 × G | (haarGraph G S).Reachable (0, 1) p} = Set.univ ×ˢ (H : Set G))
    (hcompT : {p : ZMod 2 × G | (haarGraph G T).Reachable (0, 1) p} = Set.univ ×ˢ (H : Set G))
    {Sol_H : Set (Equiv.Perm (ZMod 2 × H))}
    (hSol : IsHaarGraphSolvingSet H (Subtype.val ⁻¹' S) Sol_H)
    (hiso : Nonempty (haarGraph G S ≃g haarGraph G T)) :
    Nonempty (haarGraph H (Subtype.val ⁻¹' S) ≃g haarGraph H (Subtype.val ⁻¹' T)) ∧
      ∃ s ∈ Sol_H, permMapGraph (liftComponentPermToHaar H s) (haarGraph G S) = haarGraph G T := by
  obtain ⟨hSH, hconnS⟩ := (haarGraph_reachable_zero_one_eq_subgroup_iff H S).mp hcompS
  obtain ⟨hTH, hconnT⟩ := (haarGraph_reachable_zero_one_eq_subgroup_iff H T).mp hcompT
  exact disconnected_aligned_iso_by_component_solvingSet hSH hconnS hTH hconnT hSol hiso

end AlignedComponentReduction

end Papers.arxiv_2411_07652
