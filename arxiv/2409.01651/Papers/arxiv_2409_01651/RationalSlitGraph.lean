module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.RationalSlitGraphBase

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Slit-Sphere Ribbon Graph Vertex Target, Euler Characteristic, and Planarity

Establishes the bijection `vertexTargetEquiv` between vertices of `slitSphereRG Φ` and the
critical fiber `Φ.map ⁻¹' Φ.allCritSet`, vertex degree formula at real critical points,
real-dart first-return periods, `slitSphereRG_eulerChar = 2`, connectedness, and planarity
(`arXiv:2409.01651v1`, Section 3), under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Equiv Equiv.Perm Filter Finset Function Metric OnePoint Set Topology PaperLib TauCeti
open TauCeti.RiemannSurface
open scoped Manifold

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-! ### 1. Vertex Target Bijection, Degrees, and Euler Characteristic -/

private theorem exists_upperOrigEquiv (i : Fin Φ.numSlits) :
    ∃ f : Φ.Sheet → {p : OnePoint ℂ // Φ.map p = (Φ.upperVal i : OnePoint ℂ)},
      Function.Surjective f ∧
      (∀ s₁ s₂ : Φ.Sheet, (Φ.slitGluePerm i).SameCycle s₁ s₂ ↔ f s₁ = f s₂) := by
  let fQ : Fintype (Quotient (SameCycle.setoid (Φ.slitGluePerm i))) := Fintype.ofFinite _
  let fY : Fintype {p : OnePoint ℂ // Φ.map p = (Φ.upperVal i : OnePoint ℂ)} :=
    Φ.fintypeFiber (Φ.upperVal i : OnePoint ℂ)
  have hcard : @Fintype.card _ fQ = @Fintype.card _ fY := by
    rw [← @Nat.card_eq_fintype_card _ fQ, ← orbitCount_def, Φ.orbitCount_slitGluePerm i,
      ← Nat.card_coe_set_eq]; exact @Nat.card_eq_fintype_card _ fY
  let e := @Fintype.equivOfCardEq _ _ fQ fY hcard
  refine ⟨fun s ↦ e (Quotient.mk _ s), fun y ↦ ?_, fun s₁ s₂ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := e.surjective y; obtain ⟨s, rfl⟩ := Quotient.exists_rep q; exact ⟨s, hq⟩
  · rw [e.apply_eq_iff_eq]; exact Quotient.eq (r := SameCycle.setoid _).symm

private def realOrig (m : Fin Φ.numRealVals) (s : Φ.Sheet) := (realGlueLoop_spec Φ m).choose s
private def inftyOrig (s : Φ.Sheet) := Φ.inftyMonodromy_spec.choose s
private def upperOrig (i : Fin Φ.numSlits) (s : Φ.Sheet) := (exists_upperOrigEquiv Φ i).choose s
private def lowerOrig (i : Fin Φ.numSlits) (s : Φ.Sheet) :
    {p : OnePoint ℂ // Φ.map p = ((starRingEnd ℂ (Φ.upperVal i) : ℂ) : OnePoint ℂ)} :=
  ⟨RealDessin.conjProj (upperOrig Φ i s).1, by
    rw [Φ.map_conjProj, (upperOrig Φ i s).2, RealDessin.conjProj_coe]⟩

private inductive DartOrbit (Φ : RealHolomorphicCover)
  | inf (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2))
  | real (m : Fin Φ.numRealVals) (s : Φ.Sheet) (k : Fin 2)
  | upper (i : Fin Φ.numSlits) (s : Φ.Sheet)
  | lower (i : Fin Φ.numSlits) (s : Φ.Sheet)

private def classifyDart : Φ.slitSphereRG.D → DartOrbit Φ
  | (true, s, .real ⟨k, _⟩) =>
    if _ : k = 0 then .inf s 0 else .real ⟨k - 1, by omega⟩ s 0
  | (false, s, .real ⟨k, hk⟩) =>
    if hK : k < Φ.numRealVals then .real ⟨k, hK⟩ (Φ.realGluePerm ⟨k, hk⟩ s) 1
    else .inf (Φ.slitProd (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ s))
      ⟨Φ.numSlits + 1, by omega⟩
  | (true, s, .slitRight i) =>
    .inf ((slitPrefInv Φ (i.1 + 1))⁻¹ s) ⟨i.1 + 1, by have := i.2; omega⟩
  | (false, s, .slitLeft i) =>
    .inf (Φ.slitProd (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ ((slitSuffix Φ i.1)⁻¹ s)))
      ⟨2 * Φ.numSlits + 1 - i.1, by have := i.2; omega⟩
  | (true, s, .slitLeft i) => .upper i s
  | (false, s, .slitRight i) => .lower i s

private def dartRep : DartOrbit Φ → Φ.slitSphereRG.D
  | .inf s k => infDartOf Φ s k
  | .real m s k => realDartOf Φ m s k
  | .upper i s => ((true, s, .slitLeft i) : Φ.slitSphereRG.D)
  | .lower i s => ((false, s, .slitRight i) : Φ.slitSphereRG.D)

private theorem dartRep_classifyDart (d : Φ.slitSphereRG.D) :
    dartRep Φ (classifyDart Φ d) = d := by
  obtain ⟨b, s, t, rfl⟩ : ∃ b s t, d = ((b, s, t) : Φ.slitSphereRG.D) := ⟨d.1, d.2.1, d.2.2, rfl⟩
  cases t with
  | real j =>
    rcases j with ⟨k, hk⟩; cases b
    · by_cases h : k < Φ.numRealVals
      · simp only [classifyDart, h, ↓reduceDIte, dartRep, realDartOf_def, Fin.val_one,
          one_ne_zero, ↓reduceIte, Φ.realGluePerm_apply_apply]
        rfl
      · obtain rfl : k = Φ.numRealVals := by omega
        dsimp only [classifyDart]
        rw [dite_eq_right (lt_irrefl Φ.numRealVals)]
        change Φ.infDartOf (Φ.slitProd (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ s))
          ⟨Φ.numSlits + 1, by omega⟩ = _
        rw [infDartOf_mid Φ _ _ rfl, Perm.inv_def, Equiv.symm_apply_apply,
          Φ.realGluePerm_apply_apply]
    · by_cases h0 : k = 0
      · subst h0
        simp only [classifyDart, ↓reduceDIte, dartRep]
        rw [infDartOf_zero Φ s 0 rfl]
        rfl
      · simp only [classifyDart, dite_eq_right h0, dartRep, realDartOf_def, Fin.val_zero,
          ↓reduceIte]
        exact congrArg (fun x ↦ ((true, s, .real x) : Φ.slitSphereRG.D))
          (Fin.ext (by dsimp only; omega))
  | slitRight i =>
    cases b
    · rfl
    · have hi := i.2
      have hne0 : i.1 + 1 ≠ 0 := by omega
      have hle : i.1 + 1 ≤ Φ.numSlits := hi
      dsimp only [classifyDart, dartRep]
      rw [infDartOf_slitRight Φ _ _ hne0 hle, Perm.inv_def, Equiv.apply_symm_apply]
      exact congrArg (fun x ↦ ((true, s, .slitRight x) : Φ.slitSphereRG.D))
        (Fin.ext (by dsimp only; omega))
  | slitLeft i =>
    cases b
    · have hi := i.2
      have hL : Φ.numSlits + 1 < 2 * Φ.numSlits + 1 - i.1 := by omega
      have hsub : 2 * Φ.numSlits + 1 -
          (⟨2 * Φ.numSlits + 1 - i.1, by omega⟩ : Fin (2 * Φ.numSlits + 2)).1 = i.1 := by
        dsimp only; omega
      dsimp only [classifyDart, dartRep]
      rw [infDartOf_slitLeft Φ _ _ hL]
      refine congrArg₂ (fun (a : Φ.Sheet) (b : Fin Φ.numSlits) ↦
          ((false, a, .slitLeft b) : Φ.slitSphereRG.D)) ?_ (Fin.ext hsub)
      simp only [hsub, Perm.inv_def, Equiv.symm_apply_apply, Φ.realGluePerm_apply_apply,
        Equiv.apply_symm_apply]
    · rfl

private def dartTargetFun (d : Φ.slitSphereRG.D) : Φ.map ⁻¹' Φ.allCritSet :=
  match classifyDart Φ d with
  | .inf s _ => ⟨(inftyOrig Φ s).1, by
      rw [Set.mem_preimage, (inftyOrig Φ s).2]; exact Φ.infty_mem_allCritSet⟩
  | .real m s _ => ⟨(realOrig Φ m s).1, by
      rw [Set.mem_preimage, (realOrig Φ m s).2]
      exact Φ.realCritSet_subset_allCritSet (Or.inr ⟨_, (Φ.realVal _).2, rfl⟩)⟩
  | .upper i s => ⟨(upperOrig Φ i s).1, by
      rw [Set.mem_preimage, (upperOrig Φ i s).2]
      exact Or.inl (Or.inr ⟨Φ.upperVal i, Φ.upperVal_mem i, rfl⟩)⟩
  | .lower i s => ⟨(lowerOrig Φ i s).1, by
      rw [Set.mem_preimage, (lowerOrig Φ i s).2]
      exact Or.inr ⟨Φ.upperVal i, Φ.upperVal_mem i, rfl⟩⟩

private theorem dartTargetFun_realDartOf (m : Fin Φ.numRealVals) (s : Φ.Sheet) (k : Fin 2) :
    (dartTargetFun Φ (realDartOf Φ m s k)).1 = (realOrig Φ m s).1 := by
  fin_cases k
  · simp [dartTargetFun, classifyDart, realDartOf_def]
  · simp [dartTargetFun, classifyDart, realDartOf_def, m.2, Φ.realGluePerm_apply_apply]

private theorem dartTargetFun_infDartOf (s : Φ.Sheet) (k : Fin (2 * Φ.numSlits + 2)) :
    (dartTargetFun Φ (infDartOf Φ s k)).1 = (inftyOrig Φ s).1 := by
  by_cases h0 : k.1 = 0
  · rw [infDartOf_zero Φ s k h0]; simp [dartTargetFun, classifyDart]
  · by_cases hR : k.1 ≤ Φ.numSlits
    · have hk1 : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      rw [infDartOf_slitRight Φ s k h0 hR]
      simp only [dartTargetFun, classifyDart, hk1, Perm.inv_def, Equiv.symm_apply_apply]
    · by_cases hM : k.1 = Φ.numSlits + 1
      · rw [infDartOf_mid Φ s k hM]
        simp only [dartTargetFun, classifyDart, lt_irrefl, ↓reduceDIte,
          Φ.realGluePerm_apply_apply, Perm.inv_def, Equiv.apply_symm_apply]
      · have hL : Φ.numSlits + 1 < k.1 := by omega
        rw [infDartOf_slitLeft Φ s k hL]
        simp only [dartTargetFun, classifyDart, Perm.inv_def, Equiv.symm_apply_apply,
          Φ.realGluePerm_apply_apply, Equiv.apply_symm_apply]

private theorem dartTargetFun_rot (d : Φ.slitSphereRG.D) :
    dartTargetFun Φ (Φ.slitSphereRG.rot d) = dartTargetFun Φ d := by
  apply Subtype.ext; nth_rw 1 2 [← dartRep_classifyDart Φ d]
  cases hc : classifyDart Φ d with
  | inf s k =>
    dsimp only [dartRep]; rw [infDartOf_step]; split_ifs <;>
      rw [dartTargetFun_infDartOf, dartTargetFun_infDartOf]
    exact congrArg Subtype.val
      ((Φ.inftyMonodromy_spec.choose_spec.2.2.1 s _).mp ⟨1, by simp⟩).symm
  | real m s k =>
    dsimp only [dartRep]; rw [realDartOf_step]; split_ifs <;>
      rw [dartTargetFun_realDartOf, dartTargetFun_realDartOf]
    exact congrArg Subtype.val
      (((realGlueLoop_spec Φ m).choose_spec.2.1 s _).mp ⟨1, by simp⟩).symm
  | upper i s =>
    dsimp only [dartRep]; rw [slitSphereRG_rot_mk]
    change (dartTargetFun Φ ((Φ.slitEdgeRev (true, s, Φ.targetNext⁻¹ (.slitLeft i)) : Bool × _) :
      Φ.slitSphereRG.D)).1 = _
    rw [Φ.targetNext_inv_slitLeft, slitEdgeRev_slitRight]
    simp only [dartTargetFun, classifyDart]
    exact congrArg Subtype.val
      (((exists_upperOrigEquiv Φ i).choose_spec.2 s (Φ.slitGluePerm i s)).mp ⟨1, by simp⟩).symm
  | lower i s =>
    dsimp only [dartRep]; rw [slitSphereRG_rot_mk]
    change (dartTargetFun Φ ((Φ.slitEdgeRev (false, s, Φ.targetNext (.slitRight i)) : Bool × _) :
      Φ.slitSphereRG.D)).1 = _
    rw [Φ.targetNext_slitRight, slitEdgeRev_slitLeft]
    simp only [dartTargetFun, classifyDart]
    change RealDessin.conjProj (upperOrig Φ i ((Φ.slitGluePerm i)⁻¹ s)).1 =
      RealDessin.conjProj (upperOrig Φ i s).1
    congr 1; exact congrArg Subtype.val
      (((exists_upperOrigEquiv Φ i).choose_spec.2 ((Φ.slitGluePerm i)⁻¹ s) s).mp ⟨1, by simp⟩)

/-- Assigns to each vertex of `slitSphereRG Φ` its fiber point in `Φ.map ⁻¹' Φ.allCritSet`. -/
def vertexTarget (v : Φ.slitSphereRG.Vertex) : OnePoint ℂ :=
  (Quotient.lift (dartTargetFun Φ) (fun _ _ h ↦ eq_of_sameCycle (dartTargetFun_rot Φ) h) v).1

theorem vertexTarget_mem_preimage (v : Φ.slitSphereRG.Vertex) :
    Φ.vertexTarget v ∈ Φ.map ⁻¹' Φ.allCritSet :=
  (Quotient.lift (dartTargetFun Φ) (fun _ _ h ↦ eq_of_sameCycle (dartTargetFun_rot Φ) h) v).2

private theorem map_dartTargetFun_eq {d : Φ.slitSphereRG.D} {o : DartOrbit Φ}
    (hc : classifyDart Φ d = o) :
    match o with
    | .inf _ _ => Φ.map (dartTargetFun Φ d).1 = ∞
    | .real m _ _ => Φ.map (dartTargetFun Φ d).1 = ((Φ.realVal m).1 : ℂ)
    | .upper i _ => Φ.map (dartTargetFun Φ d).1 = (Φ.upperVal i : OnePoint ℂ)
    | .lower i _ => Φ.map (dartTargetFun Φ d).1 =
        ((starRingEnd ℂ (Φ.upperVal i) : ℂ) : OnePoint ℂ) := by
  cases o <;> simp only [dartTargetFun, hc]
  · exact (inftyOrig Φ _).2
  · exact (realOrig Φ _ _).2
  · exact (upperOrig Φ _ _).2
  · exact (lowerOrig Φ _ _).2

private def orbLoc : OnePoint ℂ → Fin 4
  | ∞ => 0
  | (z : ℂ) => if z.im = 0 then 1 else if 0 < z.im then 2 else 3

private theorem orbLoc_dartTargetFun {d : Φ.slitSphereRG.D} {o : DartOrbit Φ}
    (hc : classifyDart Φ d = o) :
    orbLoc (Φ.map (dartTargetFun Φ d).1) = match o with
      | .inf _ _ => 0 | .real _ _ _ => 1 | .upper _ _ => 2 | .lower _ _ => 3 := by
  have hup (i : Fin Φ.numSlits) : 0 < (Φ.upperVal i).im :=
    ((Φ.mem_upperBranchFinset_iff _).mp (Φ.upperVal_mem i)).1
  have hm := map_dartTargetFun_eq Φ hc; cases o <;> dsimp only at hm <;> rw [hm]
  · rfl
  · simp [orbLoc]
  · simp [orbLoc, (hup _).ne', hup _]
  · simp [orbLoc, (hup _).ne', not_lt_of_gt (hup _)]

private theorem vertexTarget_bijective :
    Function.Bijective (fun v : Φ.slitSphereRG.Vertex ↦
      (⟨Φ.vertexTarget v, Φ.vertexTarget_mem_preimage v⟩ : Φ.map ⁻¹' Φ.allCritSet)) := by
  refine ⟨fun v₁ v₂ hv ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨d₁, rfl⟩ := Φ.slitSphereRG.vertexOf_surjective v₁
    obtain ⟨d₂, rfl⟩ := Φ.slitSphereRG.vertexOf_surjective v₂
    have ht : (dartTargetFun Φ d₁).1 = (dartTargetFun Φ d₂).1 := congrArg Subtype.val hv
    have hm : Φ.map (dartTargetFun Φ d₁).1 = Φ.map (dartTargetFun Φ d₂).1 := congrArg Φ.map ht
    have hloc := congrArg orbLoc hm
    rw [Φ.slitSphereRG.vertexOf_eq_vertexOf_iff]
    cases hc1 : classifyDart Φ d₁ <;> cases hc2 : classifyDart Φ d₂
    · rw [orbLoc_dartTargetFun Φ hc1, orbLoc_dartTargetFun Φ hc2] at hloc
      rename_i s₁ k₁ s₂ k₂
      have he1 := (dartRep_classifyDart Φ d₁).symm.trans (congrArg (dartRep Φ) hc1)
      have he2 := (dartRep_classifyDart Φ d₂).symm.trans (congrArg (dartRep Φ) hc2)
      rw [he1, he2] at ht ⊢; dsimp only [dartRep] at ht ⊢
      rw [dartTargetFun_infDartOf, dartTargetFun_infDartOf] at ht
      exact ((minimalPeriod_of_fin Φ.inftyMonodromy Φ.slitSphereRG.rot (2 * Φ.numSlits + 2)
        (Nat.succ_pos _) (infDartOf Φ) (infDartOf_inj Φ) (infDartOf_step Φ)).1 s₁ s₂ k₁ k₂).mpr
        ((Φ.inftyMonodromy_spec.choose_spec.2.2.1 s₁ s₂).mpr (Subtype.ext ht))
    all_goals try {
      rw [orbLoc_dartTargetFun Φ hc1, orbLoc_dartTargetFun Φ hc2] at hloc
      dsimp only at hloc
      exact absurd hloc (by decide)
    }
    · rw [map_dartTargetFun_eq Φ hc1, map_dartTargetFun_eq Φ hc2] at hm
      obtain rfl : _ = _ := Φ.realVal.injective (Subtype.ext
        (Complex.ofReal_injective (OnePoint.coe_injective hm)))
      rename_i m s₁ k₁ s₂ k₂
      have he1 := (dartRep_classifyDart Φ d₁).symm.trans (congrArg (dartRep Φ) hc1)
      have he2 := (dartRep_classifyDart Φ d₂).symm.trans (congrArg (dartRep Φ) hc2)
      rw [he1, he2] at ht ⊢; dsimp only [dartRep] at ht ⊢
      rw [dartTargetFun_realDartOf, dartTargetFun_realDartOf] at ht
      exact ((minimalPeriod_of_fin (realGlueLoop Φ m) Φ.slitSphereRG.rot 2 (by norm_num)
        (realDartOf Φ m) (realDartOf_inj Φ m) (realDartOf_step Φ m)).1 s₁ s₂ k₁ k₂).mpr
        (((realGlueLoop_spec Φ m).choose_spec.2.1 s₁ s₂).mpr (Subtype.ext ht))
    · rw [map_dartTargetFun_eq Φ hc1, map_dartTargetFun_eq Φ hc2] at hm
      obtain rfl : _ = _ := Φ.upperVal_injective (OnePoint.coe_injective hm)
      rename_i i s₁ s₂
      have hts : (upperOrig Φ i s₁).1 = (upperOrig Φ i s₂).1 := by
        simpa [dartTargetFun, hc1, hc2] using ht
      obtain ⟨k, hk⟩ := ((exists_upperOrigEquiv Φ i).choose_spec.2 s₁ s₂).mpr (Subtype.ext hts)
      have hsemi (s : Φ.Sheet) :
          ((true, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D) =
            Φ.slitSphereRG.rot ((true, s, .slitLeft i) : Φ.slitSphereRG.D) := by
        rw [slitSphereRG_rot_mk]
        change _ = ((Φ.slitEdgeRev (true, s, Φ.targetNext⁻¹ (.slitLeft i)) : Bool × _) :
          Φ.slitSphereRG.D)
        rw [Φ.targetNext_inv_slitLeft]; rfl
      rw [(dartRep_classifyDart Φ d₁).symm.trans (congrArg (dartRep Φ) hc1),
        (dartRep_classifyDart Φ d₂).symm.trans (congrArg (dartRep Φ) hc2)]
      dsimp only [dartRep]
      exact ⟨k, (semiconj_zpow (g := fun x ↦ ((true, x, .slitLeft i) : Φ.slitSphereRG.D))
        (σ := Φ.slitGluePerm i) (τ := Φ.slitSphereRG.rot) hsemi k s₁).symm.trans
        (congrArg (fun x ↦ ((true, x, .slitLeft i) : Φ.slitSphereRG.D)) hk)⟩
    · rw [map_dartTargetFun_eq Φ hc1, map_dartTargetFun_eq Φ hc2] at hm
      obtain rfl : _ = _ := Φ.upperVal_injective ((starRingEnd ℂ).injective
        (OnePoint.coe_injective hm))
      rename_i i s₁ s₂
      have hts : (lowerOrig Φ i s₁).1 = (lowerOrig Φ i s₂).1 := by
        simpa [dartTargetFun, hc1, hc2] using ht
      have hct : (upperOrig Φ i s₁).1 = (upperOrig Φ i s₂).1 :=
        RealDessin.conjProjHomeomorph.injective (by
          simp only [RealDessin.conjProjHomeomorph_apply]; exact hts)
      obtain ⟨k, hk⟩ := Equiv.Perm.sameCycle_inv.mpr
        (((exists_upperOrigEquiv Φ i).choose_spec.2 s₁ s₂).mpr (Subtype.ext hct))
      have hsemi (s : Φ.Sheet) :
          ((false, (Φ.slitGluePerm i)⁻¹ s, .slitRight i) : Φ.slitSphereRG.D) =
            Φ.slitSphereRG.rot ((false, s, .slitRight i) : Φ.slitSphereRG.D) := by
        rw [slitSphereRG_rot_mk]
        change _ = ((Φ.slitEdgeRev (false, s, Φ.targetNext (.slitRight i)) : Bool × _) :
          Φ.slitSphereRG.D)
        rw [Φ.targetNext_slitRight]; rfl
      rw [(dartRep_classifyDart Φ d₁).symm.trans (congrArg (dartRep Φ) hc1),
        (dartRep_classifyDart Φ d₂).symm.trans (congrArg (dartRep Φ) hc2)]
      dsimp only [dartRep]
      exact ⟨k, (semiconj_zpow (g := fun x ↦ ((false, x, .slitRight i) : Φ.slitSphereRG.D))
        (σ := (Φ.slitGluePerm i)⁻¹) (τ := Φ.slitSphereRG.rot) hsemi k s₁).symm.trans
        (congrArg (fun x ↦ ((false, x, .slitRight i) : Φ.slitSphereRG.D)) hk)⟩
  · rcases hp with ((hinf | ⟨y, hy, hy_eq⟩) | ⟨b, hb, hb_eq⟩) | ⟨b, hb, hb_eq⟩
    · obtain ⟨s, hs⟩ := Φ.inftyMonodromy_spec.choose_spec.2.1 ⟨p, hinf⟩
      refine ⟨Φ.slitSphereRG.vertexOf ((true, s, .real 0) : Φ.slitSphereRG.D), Subtype.ext ?_⟩
      change (dartTargetFun Φ ((true, s, .real 0) : Φ.slitSphereRG.D)).1 = p
      simpa [dartTargetFun, classifyDart, inftyOrig] using congrArg Subtype.val hs
    · let m : Fin Φ.numRealVals := Φ.realVal.symm ⟨y, hy⟩
      have hym := congrArg Subtype.val (Φ.realVal.apply_symm_apply ⟨y, hy⟩)
      obtain ⟨s, hs⟩ := (realGlueLoop_spec Φ m).choose_spec.1 ⟨p, by rw [← hy_eq, hym]⟩
      refine ⟨Φ.slitSphereRG.vertexOf
        ((true, s, .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) : Φ.slitSphereRG.D),
        Subtype.ext ?_⟩
      change (dartTargetFun Φ
        ((true, s, .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) : Φ.slitSphereRG.D)).1 = p
      simpa [dartTargetFun, classifyDart, realOrig] using congrArg Subtype.val hs
    · have hbu : b ∈ Finset.univ.image Φ.upperVal := by rwa [Φ.image_upperVal_eq]
      rcases Finset.mem_image.mp hbu with ⟨i, _, rfl⟩
      obtain ⟨s, hs⟩ := (exists_upperOrigEquiv Φ i).choose_spec.1 ⟨p, hb_eq.symm⟩
      refine ⟨Φ.slitSphereRG.vertexOf ((true, s, .slitLeft i) : Φ.slitSphereRG.D), Subtype.ext ?_⟩
      change (dartTargetFun Φ ((true, s, .slitLeft i) : Φ.slitSphereRG.D)).1 = p
      simpa [dartTargetFun, classifyDart, upperOrig] using congrArg Subtype.val hs
    · have hbu : b ∈ Finset.univ.image Φ.upperVal := by rwa [Φ.image_upperVal_eq]
      rcases Finset.mem_image.mp hbu with ⟨i, _, rfl⟩
      have hc : Φ.map (RealDessin.conjProj p) = (Φ.upperVal i : OnePoint ℂ) := by
        rw [Φ.map_conjProj, ← hb_eq, RealDessin.conjProj_coe, starRingEnd_self_apply]
      obtain ⟨s, hs⟩ := (exists_upperOrigEquiv Φ i).choose_spec.1 ⟨RealDessin.conjProj p, hc⟩
      refine ⟨Φ.slitSphereRG.vertexOf ((false, s, .slitRight i) : Φ.slitSphereRG.D), Subtype.ext ?_⟩
      change RealDessin.conjProj (upperOrig Φ i s).1 = p
      have hs' := congrArg (fun x : {q : OnePoint ℂ // Φ.map q = _} ↦ RealDessin.conjProj x.1) hs
      simpa [upperOrig, RealDessin.conjProj_conjProj] using hs'

/-- Bijection between vertices of `slitSphereRG Φ` and `Φ.map ⁻¹' Φ.allCritSet`. -/
def vertexTargetEquiv : Φ.slitSphereRG.Vertex ≃ (Φ.map ⁻¹' Φ.allCritSet) :=
  Equiv.ofBijective
    (fun v ↦ ⟨Φ.vertexTarget v, Φ.vertexTarget_mem_preimage v⟩) (vertexTarget_bijective Φ)

theorem vertexTargetEquiv_apply_val (v : Φ.slitSphereRG.Vertex) :
    (Φ.vertexTargetEquiv v).1 = Φ.vertexTarget v := by rw [vertexTargetEquiv, Equiv.coe_ofBijective]

theorem vertexTarget_injective : Function.Injective Φ.vertexTarget := fun _ _ h ↦
  Φ.vertexTargetEquiv.injective (Subtype.ext ((Φ.vertexTargetEquiv_apply_val _).trans
    (h.trans (Φ.vertexTargetEquiv_apply_val _).symm)))

theorem map_vertexTarget_realDart_true (s : Φ.Sheet) (j : Fin (Φ.numRealVals + 1)) :
    (j.1 = 0 →
      Φ.map (Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((true, s, .real j) : Φ.slitSphereRG.D))) =
        ∞) ∧
    (∀ m : Fin Φ.numRealVals, j.1 = m.1 + 1 →
      Φ.map (Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((true, s, .real j) : Φ.slitSphereRG.D))) =
        ((Φ.realVal m).1 : ℂ)) := by
  refine ⟨fun hj ↦ ?_, fun m hm ↦ ?_⟩
  · obtain rfl : j = 0 := Fin.ext hj
    exact map_dartTargetFun_eq Φ (d := ((true, s, .real 0) : Φ.slitSphereRG.D)) rfl
  · obtain rfl : j = ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩ := Fin.ext hm
    exact map_dartTargetFun_eq Φ (o := .real m s 0)
      (d := ((true, s, .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) : Φ.slitSphereRG.D))
      (by simp [classifyDart])

theorem map_vertexTarget_realDart_false (s : Φ.Sheet) (j : Fin (Φ.numRealVals + 1)) :
    (∀ m : Fin Φ.numRealVals, j.1 = m.1 →
      Φ.map (Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((false, s, .real j) : Φ.slitSphereRG.D))) =
        ((Φ.realVal m).1 : ℂ)) ∧
    (j.1 = Φ.numRealVals →
      Φ.map (Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((false, s, .real j) : Φ.slitSphereRG.D))) =
        ∞) := by
  refine ⟨fun m hm ↦ ?_, fun hj ↦ ?_⟩
  · obtain rfl : j = ⟨m.1, Nat.lt_succ_of_lt m.2⟩ := Fin.ext hm
    exact map_dartTargetFun_eq Φ
      (o := .real m (Φ.realGluePerm ⟨m.1, Nat.lt_succ_of_lt m.2⟩ s) 1)
      (d := ((false, s, .real ⟨m.1, Nat.lt_succ_of_lt m.2⟩) : Φ.slitSphereRG.D))
      (by simp [classifyDart, m.2])
  · obtain rfl : j = ⟨Φ.numRealVals, Nat.lt_add_one _⟩ := Fin.ext hj
    exact map_dartTargetFun_eq Φ
      (o := .inf (Φ.slitProd (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ s))
        ⟨Φ.numSlits + 1, by omega⟩)
      (d := ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D))
      (by simp [classifyDart])

theorem vertexTarget_tendsto_of_realDart_true {s : Φ.Sheet} {j : Fin (Φ.numRealVals + 1)} :
    (j.1 = 0 → ∀ g : ℝ → OnePoint ℂ,
      (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : -r⁻¹ ∈ Φ.realIntervalSet 0,
        g r = Φ.liftRealStrip 0 s ⟨((-r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
      Tendsto g (𝓝[>] 0)
        (𝓝 (Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((true, s, .real j) : Φ.slitSphereRG.D))))) ∧
    (∀ m : Fin Φ.numRealVals, j.1 = m.1 + 1 → ∀ g : ℝ → OnePoint ℂ,
      (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : (Φ.realVal m).1 + r ∈ Φ.realIntervalSet j,
        g r = Φ.liftRealStrip j s
          ⟨(((Φ.realVal m).1 + r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
      Tendsto g (𝓝[>] 0)
        (𝓝 (Φ.vertexTarget (Φ.slitSphereRG.vertexOf
          ((true, s, .real j) : Φ.slitSphereRG.D))))) := by
  refine ⟨fun hj g hg ↦ ?_, fun m hm g hg ↦ ?_⟩
  · obtain rfl : j = 0 := Fin.ext hj
    exact Φ.inftyMonodromy_spec.choose_spec.2.2.2.2.1 s g hg
  · obtain rfl : j = ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩ := Fin.ext hm
    change Tendsto g (𝓝[>] 0)
      (𝓝 (dartTargetFun Φ ((true, s, .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) :
        Φ.slitSphereRG.D)).1)
    have hd : (dartTargetFun Φ
        ((true, s, .real ⟨m.1 + 1, Nat.add_lt_add_right m.2 1⟩) : Φ.slitSphereRG.D)).1 =
        (realOrig Φ m s).1 := by simp [dartTargetFun, classifyDart]
    rw [hd]; exact (realGlueLoop_spec Φ m).choose_spec.2.2.2.1 s g hg

theorem vertexTarget_tendsto_of_realDart_false {s : Φ.Sheet} {j : Fin (Φ.numRealVals + 1)}
    (hs : Φ.realGluePerm j s = s) :
    (∀ m : Fin Φ.numRealVals, j.1 = m.1 → ∀ g : ℝ → OnePoint ℂ,
      (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : (Φ.realVal m).1 - r ∈ Φ.realIntervalSet j,
        g r = Φ.liftRealStrip j s
          ⟨(((Φ.realVal m).1 - r : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
      Tendsto g (𝓝[>] 0)
        (𝓝 (Φ.vertexTarget (Φ.slitSphereRG.vertexOf ((false, s, .real j) : Φ.slitSphereRG.D))))) ∧
    (j.1 = Φ.numRealVals → ∀ g : ℝ → OnePoint ℂ,
      (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr : r⁻¹ ∈ Φ.realIntervalSet j,
        g r = Φ.liftRealStrip j s ⟨((r⁻¹ : ℝ) : ℂ), Φ.coe_mem_realStrip_of_mem hr⟩) →
      Tendsto g (𝓝[>] 0)
        (𝓝 (Φ.vertexTarget (Φ.slitSphereRG.vertexOf
          ((false, s, .real j) : Φ.slitSphereRG.D))))) := by
  refine ⟨fun m hm g hg ↦ ?_, fun hj g hg ↦ ?_⟩
  · obtain rfl : j = ⟨m.1, Nat.lt_succ_of_lt m.2⟩ := Fin.ext hm
    change Tendsto g (𝓝[>] 0)
      (𝓝 (dartTargetFun Φ ((false, s, .real ⟨m.1, Nat.lt_succ_of_lt m.2⟩) : Φ.slitSphereRG.D)).1)
    have hd : (dartTargetFun Φ
        ((false, s, .real ⟨m.1, Nat.lt_succ_of_lt m.2⟩) : Φ.slitSphereRG.D)).1 =
        (realOrig Φ m s).1 := by simp [dartTargetFun, classifyDart, m.2, hs]
    rw [hd]; exact (realGlueLoop_spec Φ m).choose_spec.2.2.2.2 s g hg
  · obtain rfl : j = ⟨Φ.numRealVals, Nat.lt_add_one _⟩ := Fin.ext hj
    change Tendsto g (𝓝[>] 0)
      (𝓝 (dartTargetFun Φ
        ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D)).1)
    have hd : (dartTargetFun Φ
        ((false, s, .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D)).1 =
        (inftyOrig Φ (Φ.slitProd s)).1 := by simp [dartTargetFun, classifyDart, hs]
    rw [hd]; exact Φ.inftyMonodromy_spec.choose_spec.2.2.2.2.2 s g hg

private theorem minimalPeriod_apply_sameCycle {α : Type} (σ : Perm α)
    {x y : α} (h : σ.SameCycle x y) :
    Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  rw [← σ.ncard_setOf_sameCycle x, ← σ.ncard_setOf_sameCycle y]
  congr 1; ext z; exact ⟨fun hz ↦ h.symm.trans hz, fun hz ↦ h.trans hz⟩

theorem slitSphereRG_vertexDegree_of_realCrit {v : Φ.slitSphereRG.Vertex}
    (hv : Φ.map (Φ.vertexTarget v) ∈ Φ.realCritSet) (hne : Φ.map (Φ.vertexTarget v) ≠ ∞) :
    Φ.slitSphereRG.vertexDegree v = 2 * localMultiplicity Φ.map (Φ.vertexTarget v) := by
  obtain ⟨d, rfl⟩ := Φ.slitSphereRG.vertexOf_surjective v
  rw [Φ.slitSphereRG.vertexDegree_vertexOf_eq_minimalPeriod]
  change Function.minimalPeriod Φ.slitSphereRG.rot d =
    2 * localMultiplicity Φ.map (dartTargetFun Φ d).1
  nth_rw 1 2 [← dartRep_classifyDart Φ d]
  cases hc : classifyDart Φ d with
  | inf s u => exact absurd (map_dartTargetFun_eq Φ hc) hne
  | real m s k =>
    have hsc : Φ.slitSphereRG.rot.SameCycle (realDartOf Φ m s k) (realDartOf Φ m s 0) := by
      fin_cases k
      · exact SameCycle.refl _ _
      · exact ⟨-1, by
          rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]; exact (realDartOf_step Φ m s 0).symm⟩
    dsimp only [dartRep]
    rw [minimalPeriod_apply_sameCycle _ hsc, dartTargetFun_realDartOf]
    exact ((minimalPeriod_of_fin (realGlueLoop Φ m) Φ.slitSphereRG.rot 2 (by norm_num)
      (realDartOf Φ m) (realDartOf_inj Φ m) (realDartOf_step Φ m)).2 s).trans
      (by rw [(realGlueLoop_spec Φ m).choose_spec.2.2.1 s]; rfl)
  | upper i s | lower i s =>
    exfalso; have hm := map_dartTargetFun_eq Φ hc
    change Φ.map (dartTargetFun Φ d).1 ∈ Φ.realCritSet at hv
    rcases hv with hinf | ⟨y, _, hy⟩
    · exact OnePoint.coe_ne_infty _ (hm.symm.trans hinf)
    · have him := congrArg Complex.im (OnePoint.coe_injective (hm.symm.trans hy.symm))
      have hup : 0 < (Φ.upperVal i).im := ((Φ.mem_upperBranchFinset_iff _).mp (Φ.upperVal_mem i)).1
      simp at him; linarith

private def infRealDart (s : Φ.Sheet) (k : Fin 2) :
    {d : Φ.slitSphereRG.D // Φ.isRealDart d = true} :=
  if k.1 = 0 then ⟨((true, s, .real 0) : Φ.slitSphereRG.D), rfl⟩
  else ⟨((false, Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ (Φ.slitProd⁻¹ s),
    .real ⟨Φ.numRealVals, Nat.lt_add_one _⟩) : Φ.slitSphereRG.D), rfl⟩

private theorem infRealDart_inj (s₁ s₂ : Φ.Sheet) (k₁ k₂ : Fin 2)
    (h : infRealDart Φ s₁ k₁ = infRealDart Φ s₂ k₂) : s₁ = s₂ ∧ k₁ = k₂ := by
  have hv := congrArg Subtype.val h
  fin_cases k₁ <;> fin_cases k₂ <;> simp only [infRealDart, ↓reduceIte, one_ne_zero] at hv
  · exact ⟨(Prod.mk.inj (Prod.mk.inj hv).2).1, rfl⟩
  · cases (Prod.mk.inj hv).1
  · cases (Prod.mk.inj hv).1
  · exact ⟨Φ.slitProd⁻¹.injective ((Φ.realGluePerm _).injective
      (Prod.mk.inj (Prod.mk.inj hv).2).1), rfl⟩

private theorem infRealDart_step (s : Φ.Sheet) (k : Fin 2) :
    (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true) (infRealDart Φ s k) =
      if h : k.1 + 1 < 2 then infRealDart Φ s ⟨k.1 + 1, h⟩
      else infRealDart Φ (Φ.inftyMonodromy s) ⟨0, by norm_num⟩ := by
  fin_cases k
  · simp only [infRealDart, ↓reduceIte]
    exact Φ.firstReturn_isRealDart_true_zero s
  · simp only [infRealDart, one_ne_zero, ↓reduceIte, dite_eq_right (by omega : ¬ (1 + 1 < 2))]
    rw [Φ.firstReturn_isRealDart_false_last]
    refine Subtype.ext (congrArg (fun x ↦ ((true, x, .real 0) : Φ.slitSphereRG.D)) ?_)
    rw [Φ.inftyMonodromy_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]

theorem minimalPeriod_firstReturn_isRealDart
    (x : {d : Φ.slitSphereRG.D // Φ.isRealDart d = true}) :
    Function.minimalPeriod (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true) x =
      2 * localMultiplicity Φ.map (Φ.vertexTarget (Φ.slitSphereRG.vertexOf x.1)) := by
  let realReal (m : Fin Φ.numRealVals) (s : Φ.Sheet) (k : Fin 2) :
      {d : Φ.slitSphereRG.D // Φ.isRealDart d = true} :=
    ⟨realDartOf Φ m s k, by fin_cases k <;> rfl⟩
  have hreal_inj (m : Fin Φ.numRealVals) (s₁ s₂ : Φ.Sheet) (k₁ k₂ : Fin 2)
      (h : realReal m s₁ k₁ = realReal m s₂ k₂) : s₁ = s₂ ∧ k₁ = k₂ :=
    realDartOf_inj Φ m s₁ s₂ k₁ k₂ (congrArg Subtype.val h)
  have hreal_step (m : Fin Φ.numRealVals) (s : Φ.Sheet) (k : Fin 2) :
      (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true) (realReal m s k) =
        if h : k.1 + 1 < 2 then realReal m s ⟨k.1 + 1, h⟩
        else realReal m (realGlueLoop Φ m s) ⟨0, by norm_num⟩ := by
    have hr : Φ.isRealDart (Φ.slitSphereRG.rot (realDartOf Φ m s k)) = true := by
      rw [realDartOf_step]; split_ifs <;> simp [realDartOf_def]
    rw [Equiv.Perm.firstReturn_apply_of_apply _ _ hr]
    apply Subtype.ext; dsimp only [realReal]; rw [realDartOf_step]; split_ifs <;> rfl
  have hfr_cyc (f : Φ.Sheet → Fin 2 → {d : Φ.slitSphereRG.D // Φ.isRealDart d = true})
      (σ : Perm Φ.Sheet)
      (hinj : ∀ a₁ a₂ k₁ k₂, f a₁ k₁ = f a₂ k₂ → a₁ = a₂ ∧ k₁ = k₂)
      (hstep : ∀ a (k : Fin 2), (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true)
        (f a k) = if h : k.1 + 1 < 2 then f a ⟨k.1 + 1, h⟩ else f (σ a) ⟨0, by norm_num⟩)
      (a : Φ.Sheet) (k : Fin 2) :
      Function.minimalPeriod (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true)
        (f a k) = 2 * Function.minimalPeriod σ a := by
    have h0 : (Φ.slitSphereRG.rot.firstReturn fun d ↦ Φ.isRealDart d = true).SameCycle
        (f a k) (f a 0) := by
      fin_cases k
      · exact SameCycle.refl _ _
      · exact ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]; exact (hstep a 0).symm⟩
    rw [minimalPeriod_apply_sameCycle _ h0]
    exact (minimalPeriod_of_fin σ _ 2 (by norm_num) f hinj hstep).2 a
  rcases x with ⟨d, hx⟩
  obtain ⟨b, s, t, rfl⟩ : ∃ b s t, d = ((b, s, t) : Φ.slitSphereRG.D) := ⟨d.1, d.2.1, d.2.2, rfl⟩
  cases t with
  | slitRight i | slitLeft i => cases hx
  | real j =>
    rcases j with ⟨k, hk⟩; cases b with
    | false =>
      by_cases hK : k < Φ.numRealVals
      · let m : Fin Φ.numRealVals := ⟨k, hK⟩; let s' := Φ.realGluePerm ⟨k, hk⟩ s
        have heq : (⟨((false, s, .real ⟨k, hk⟩) : Φ.slitSphereRG.D), hx⟩ :
            {d : Φ.slitSphereRG.D // Φ.isRealDart d = true}) = realReal m s' 1 :=
          Subtype.ext (by
            simp only [realReal, realDartOf_def, Fin.val_one, one_ne_zero, ↓reduceIte, s']
            rw [show (⟨m.1, Nat.lt_succ_of_lt m.2⟩ : Fin (Φ.numRealVals + 1)) = ⟨k, hk⟩ from rfl,
              Φ.realGluePerm_apply_apply])
        rw [heq, hfr_cyc (realReal m) (realGlueLoop Φ m) (hreal_inj m) (hreal_step m) s' 1,
          (realGlueLoop_spec Φ m).choose_spec.2.2.1 s', ← heq]
        change 2 * localMultiplicity Φ.map (realOrig Φ m s').1 =
          2 * localMultiplicity Φ.map (dartTargetFun Φ ((false, s, .real ⟨k, hk⟩) : _)).1
        simp [dartTargetFun, classifyDart, hK, m, s']
      · obtain rfl : k = Φ.numRealVals := by omega
        let s' := Φ.slitProd (Φ.realGluePerm ⟨Φ.numRealVals, Nat.lt_add_one _⟩ s)
        have heq : (⟨((false, s, .real ⟨Φ.numRealVals, hk⟩) : Φ.slitSphereRG.D), hx⟩ :
            {d : Φ.slitSphereRG.D // Φ.isRealDart d = true}) = infRealDart Φ s' 1 :=
          Subtype.ext (by
            simp only [infRealDart, Fin.val_one, one_ne_zero, ↓reduceIte, s', Perm.inv_def,
              Equiv.symm_apply_apply, Φ.realGluePerm_apply_apply]
            exact congrArg (fun x ↦ ((false, s, .real x) : Φ.slitSphereRG.D)) (Fin.ext rfl))
        rw [heq, hfr_cyc (infRealDart Φ) Φ.inftyMonodromy (infRealDart_inj Φ) (infRealDart_step Φ)
          s' 1, Φ.inftyMonodromy_spec.choose_spec.2.2.2.1 s', ← heq]
        change 2 * localMultiplicity Φ.map (inftyOrig Φ s').1 =
          2 * localMultiplicity Φ.map
            (dartTargetFun Φ ((false, s, .real ⟨Φ.numRealVals, hk⟩) : _)).1
        simp [dartTargetFun, classifyDart, s', inftyOrig]
    | true =>
      by_cases h0 : k = 0
      · subst h0
        have heq : (⟨((true, s, .real ⟨0, hk⟩) : Φ.slitSphereRG.D), hx⟩ :
            {d : Φ.slitSphereRG.D // Φ.isRealDart d = true}) = infRealDart Φ s 0 :=
          Subtype.ext (congrArg (fun x ↦ ((true, s, .real x) : Φ.slitSphereRG.D)) (Fin.ext rfl))
        rw [heq, hfr_cyc (infRealDart Φ) Φ.inftyMonodromy (infRealDart_inj Φ) (infRealDart_step Φ)
          s 0, Φ.inftyMonodromy_spec.choose_spec.2.2.2.1 s, ← heq]
        change 2 * localMultiplicity Φ.map (inftyOrig Φ s).1 =
          2 * localMultiplicity Φ.map (dartTargetFun Φ ((true, s, .real ⟨0, hk⟩) : _)).1
        simp [dartTargetFun, classifyDart, inftyOrig]
      · let m : Fin Φ.numRealVals := ⟨k - 1, by omega⟩
        have heq : (⟨((true, s, .real ⟨k, hk⟩) : Φ.slitSphereRG.D), hx⟩ :
            {d : Φ.slitSphereRG.D // Φ.isRealDart d = true}) = realReal m s 0 :=
          Subtype.ext (congrArg (fun x ↦ ((true, s, .real x) : Φ.slitSphereRG.D))
            (Fin.ext (by dsimp [m]; omega)))
        rw [heq, hfr_cyc (realReal m) (realGlueLoop Φ m) (hreal_inj m) (hreal_step m) s 0,
          (realGlueLoop_spec Φ m).choose_spec.2.2.1 s, ← heq]
        change 2 * localMultiplicity Φ.map (realOrig Φ m s).1 =
          2 * localMultiplicity Φ.map (dartTargetFun Φ ((true, s, .real ⟨k, hk⟩) : _)).1
        simp [dartTargetFun, classifyDart, h0, m, realOrig]

theorem slitSphereRG_vertexCount :
    Φ.slitSphereRG.vertexCount = (Φ.map ⁻¹' Φ.allCritSet).ncard := by
  rw [RibbonGraph.vertexCount_def, ← Nat.card_eq_fintype_card,
    Nat.card_congr Φ.vertexTargetEquiv, Nat.card_coe_set_eq]

theorem slitSphereRG_eulerChar : Φ.slitSphereRG.eulerChar = 2 := by
  have hnc := Φ.map.ncard_preimage_add_ramificationDegree Φ.finite_allCritSet
    Φ.branchValues_subset_allCritSet
  have hram := Φ.map.ramificationDegree_eq_two_mul_degree_sub_two
  have hall := Φ.ncard_allCritSet
  have hV := Φ.slitSphereRG_vertexCount; have hE := Φ.slitSphereRG_edgeCount
  have hF := Φ.slitSphereRG_faceCount; have hS := Φ.card_sheet
  rw [Φ.slitSphereRG.eulerChar_def]
  have hmul : (Φ.map ⁻¹' Φ.allCritSet).ncard + ramificationDegree Φ.map =
      degree Φ.map * (1 + Φ.numRealVals + 2 * Φ.numSlits) := by rwa [hall] at hnc
  zify [hV, hE, hF] at *; nlinarith [hram, hmul]

/-! ### 2. Real Interval Partition, Connectedness, and Planarity -/

theorem realIntervalSet_lt_of_lt {j₁ j₂ : Fin (Φ.numRealVals + 1)} (hlt : j₁ < j₂) {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ Φ.realIntervalSet j₁) (h₂ : x₂ ∈ Φ.realIntervalSet j₂) : x₁ < x₂ := by
  have hK1 : j₁.1 < Φ.numRealVals := by have := j₂.2; omega
  have h02 : 0 < j₂.1 := by omega
  have hx₁ : x₁ < (Φ.realVal ⟨j₁.1, hK1⟩).1 := by
    rw [Φ.realIntervalSet_def] at h₁; by_cases h01 : j₁.1 = 0
    · rw [dite_eq_left h01] at h₁; simpa [h01] using h₁
    · rw [dite_eq_right h01, dite_eq_left hK1] at h₁; exact h₁.2
  have hx₂ : (Φ.realVal ⟨j₂.1 - 1, by omega⟩).1 < x₂ := by
    rw [Φ.realIntervalSet_def, dite_eq_right h02.ne'] at h₂; by_cases hK2 : j₂.1 < Φ.numRealVals
    · rw [dite_eq_left hK2] at h₂; exact h₂.1
    · rw [dite_eq_right hK2] at h₂
      have heq : Φ.numRealVals - 1 = j₂.1 - 1 := by have := j₂.2; omega
      simpa [heq] using h₂
  linarith [show (Φ.realVal ⟨j₁.1, hK1⟩).1 ≤ (Φ.realVal ⟨j₂.1 - 1, by omega⟩).1 from
    Φ.realVal.monotone (Fin.mk_le_mk.mpr (by omega))]

theorem realIntervalSet_eq_of_mem {j₁ j₂ : Fin (Φ.numRealVals + 1)} {x : ℝ}
    (h₁ : x ∈ Φ.realIntervalSet j₁) (h₂ : x ∈ Φ.realIntervalSet j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd (Φ.realIntervalSet_lt_of_lt hlt h₁ h₂) (lt_irrefl x)
  · rfl
  · exact absurd (Φ.realIntervalSet_lt_of_lt hgt h₂ h₁) (lt_irrefl x)

theorem exists_realIntervalSet_of_notMem {x : ℝ} (hx : x ∉ Φ.realValueFinset) :
    ∃ j : Fin (Φ.numRealVals + 1), x ∈ Φ.realIntervalSet j := by
  let T : Finset (Fin Φ.numRealVals) := Finset.univ.filter fun k ↦ x < (Φ.realVal k).1
  by_cases hT : T.Nonempty
  · let k₀ := T.min' hT
    have hk₀ : x < (Φ.realVal k₀).1 := (Finset.mem_filter.mp (T.min'_mem hT)).2
    by_cases h0 : k₀.1 = 0
    · refine ⟨0, ?_⟩; rw [Φ.realIntervalSet_def, dite_eq_left (rfl : (0 : Fin _).1 = 0)]
      simpa [show k₀ = ⟨0, by have := Φ.two_le_numRealVals; omega⟩ from Fin.ext h0] using hk₀
    · have hk₀_pos : 0 < k₀.1 := Nat.pos_of_ne_zero h0
      let k₁ : Fin Φ.numRealVals := ⟨k₀.1 - 1, by omega⟩
      have hk₁_le : (Φ.realVal k₁).1 ≤ x := not_lt.mp fun hlt ↦
        not_le.mpr (Fin.mk_lt_mk.mpr (Nat.sub_lt hk₀_pos Nat.zero_lt_one) : k₁ < k₀)
          (T.min'_le k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      refine ⟨⟨k₀.1, Nat.lt_succ_of_lt k₀.2⟩, ?_⟩
      rw [Φ.realIntervalSet_def, dite_eq_right h0, dite_eq_left k₀.2]
      exact ⟨lt_of_le_of_ne hk₁_le fun heq ↦ hx (heq ▸ (Φ.realVal k₁).2), hk₀⟩
  · refine ⟨⟨Φ.numRealVals, Nat.lt_add_one _⟩, ?_⟩
    have hne0 : Φ.numRealVals ≠ 0 := by have := Φ.two_le_numRealVals; omega
    rw [Φ.realIntervalSet_def, dite_eq_right hne0, dite_eq_right (lt_irrefl _)]
    let k₁ : Fin Φ.numRealVals := ⟨Φ.numRealVals - 1, by omega⟩
    have hk₁_le : (Φ.realVal k₁).1 ≤ x :=
      not_lt.mp fun hlt ↦ hT ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    exact lt_of_le_of_ne hk₁_le fun heq ↦ hx (heq ▸ (Φ.realVal k₁).2)

theorem conjProj_mem_allCritSet_iff (p : OnePoint ℂ) :
    RealDessin.conjProj p ∈ Φ.allCritSet ↔ p ∈ Φ.allCritSet := by
  suffices h : ∀ q : OnePoint ℂ, q ∈ Φ.allCritSet → RealDessin.conjProj q ∈ Φ.allCritSet from
    ⟨fun hp ↦ by simpa [RealDessin.conjProj_conjProj] using h _ hp, h p⟩
  rintro q (((rfl | ⟨y, hy, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
  · rw [RealDessin.conjProj_infty]; exact Φ.infty_mem_allCritSet
  · exact Φ.realCritSet_subset_allCritSet (Or.inr ⟨y, hy, by simp⟩)
  · exact Or.inr ⟨b, hb, by simp⟩
  · exact Or.inl (Or.inr ⟨b, hb, by simp⟩)

theorem ball_sec_constant {W : Set ℂ} (hW_open : IsOpen W)
    (hW_reg : ∀ w ∈ W, (w : OnePoint ℂ) ∉ Φ.map.branchValues)
    (sec : C(W, OnePoint ℂ)) (hsec_map : ∀ w : W, Φ.map (sec w) = (w.1 : OnePoint ℂ))
    (z w : ℂ) (hw : w ∈ W) (hm : Φ.map (z : OnePoint ℂ) = (w : OnePoint ℂ))
    (hz : (z : OnePoint ℂ) = sec ⟨w, hw⟩) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z' ∈ Metric.ball z ε,
      ∃ (w' : ℂ) (hw' : w' ∈ W), Φ.map (z' : OnePoint ℂ) = (w' : OnePoint ℂ) ∧
        (z' : OnePoint ℂ) = sec ⟨w', hw'⟩ := by
  let V : Set ℂ := (fun z' : ℂ ↦ Φ.map (z' : OnePoint ℂ)) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' W)
  have hV_open : IsOpen V := (OnePoint.isOpenEmbedding_coe.isOpenMap W hW_open).preimage
    (Φ.map.holomorphic.continuous.comp OnePoint.continuous_coe)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open z ⟨w, hw, hm.symm⟩
  let _ : PreconnectedSpace (Metric.ball z ε) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball z ε).isPreconnected
  let wFun : ℂ → ℂ := fun z' ↦ OnePoint.affineChart (Φ.map (z' : OnePoint ℂ))
  have hwFun_mem (z' : Metric.ball z ε) : wFun z'.1 ∈ W ∧
      Φ.map (z'.1 : OnePoint ℂ) = (wFun z'.1 : OnePoint ℂ) := by
    obtain ⟨u, hu, hu_eq⟩ := hball z'.2
    dsimp only at hu_eq
    have hwu : wFun z'.1 = u := by
      dsimp only [wFun]; rw [← hu_eq]; exact OnePoint.affineChart_coe u
    exact ⟨hwu ▸ hu, hu_eq.symm.trans (congrArg ((↑) : ℂ → OnePoint ℂ) hwu.symm)⟩
  have hwFun_cont : Continuous fun z' : Metric.ball z ε ↦ wFun z'.1 := by
    have hsub : Set.MapsTo (fun z' : ℂ ↦ Φ.map (z' : OnePoint ℂ)) (Metric.ball z ε)
        (OnePoint.affineChart (𝕜 := ℂ)).source := fun z' hz' ↦ by
      rw [OnePoint.affineChart_source, Set.mem_compl_iff, Set.mem_singleton_iff]
      obtain ⟨u, _, hu⟩ := hball hz'; rw [← hu]; exact OnePoint.coe_ne_infty u
    exact ((OnePoint.affineChart (𝕜 := ℂ)).continuousOn.comp
      (Φ.map.holomorphic.continuous.comp OnePoint.continuous_coe).continuousOn hsub).domRestrict
  let g₂ : Metric.ball z ε → OnePoint ℂ := fun z' ↦ sec ⟨wFun z'.1, (hwFun_mem z').1⟩
  have hz_eq : ((fun z' : Metric.ball z ε ↦ (z'.1 : OnePoint ℂ))
      ⟨z, Metric.mem_ball_self hε⟩) = g₂ ⟨z, Metric.mem_ball_self hε⟩ := by
    have hwz : wFun z = w := by dsimp only [wFun]; rw [hm, OnePoint.affineChart_coe]
    exact hz.trans (congrArg sec (Subtype.ext hwz.symm))
  have heq := Φ.eq_of_continuous_lifts (A := Metric.ball z ε)
    (g₁ := fun z' : Metric.ball z ε ↦ (z'.1 : OnePoint ℂ)) (g₂ := g₂)
    (γ := fun z' ↦ Φ.map (z'.1 : OnePoint ℂ))
    (fun z' ↦ (hwFun_mem z').2 ▸ hW_reg _ (hwFun_mem z').1)
    (OnePoint.continuous_coe.comp continuous_subtype_val)
    (sec.continuous.comp (Continuous.subtype_mk hwFun_cont _))
    (fun _ ↦ rfl) (fun z' ↦ (hsec_map ⟨wFun z'.1, (hwFun_mem z').1⟩).trans (hwFun_mem z').2.symm)
    hz_eq
  exact ⟨ε, hε, fun z' hz' ↦ ⟨wFun z', (hwFun_mem ⟨z', hz'⟩).1, (hwFun_mem ⟨z', hz'⟩).2,
    heq ⟨z', hz'⟩⟩⟩

private def compOf (b : Bool) (s : Φ.Sheet) : Φ.slitSphereRG.ConnectedComponent :=
  Φ.slitSphereRG.componentOf ((b, s, .real 0) : Φ.slitSphereRG.D)

private theorem compOf_faceOf (d : Φ.slitSphereRG.D) :
    Φ.slitSphereRG.componentOf d = compOf Φ d.1 d.2.1 := by
  obtain ⟨b, s, t, rfl⟩ : ∃ b s t, d = ((b, s, t) : Φ.slitSphereRG.D) := ⟨d.1, d.2.1, d.2.2, rfl⟩
  obtain ⟨k, hk⟩ := Φ.slitSphereRG.faceOf_eq_faceOf_iff.mp
    ((Φ.slitSphereRG_faceOf_eq_iff b b s s (.real 0) t).mpr ⟨rfl, rfl⟩)
  exact Φ.slitSphereRG.componentOf_eq_componentOf_iff.mpr
    ⟨⟨Φ.slitSphereRG.facePerm ^ k, zpow_mem Φ.slitSphereRG.facePerm_mem_monodromyGroup k⟩, hk⟩

private theorem compOf_realGlue (b : Bool) (j : Fin (Φ.numRealVals + 1)) (s : Φ.Sheet) :
    compOf Φ (!b) (Φ.realGluePerm j s) = compOf Φ b s := by
  have h1 : Φ.slitSphereRG.componentOf ((b, s, .real j) : Φ.slitSphereRG.D) =
      Φ.slitSphereRG.componentOf (Φ.slitSphereRG.edgeRev ((b, s, .real j) : Φ.slitSphereRG.D)) :=
    (Φ.slitSphereRG.componentOf_edgeRev ((b, s, .real j) : Φ.slitSphereRG.D)).symm
  have h2 : Φ.slitSphereRG.edgeRev ((b, s, .real j) : Φ.slitSphereRG.D) =
      ((!b, Φ.realGluePerm j s, .real j) : Φ.slitSphereRG.D) := rfl
  rw [h2] at h1
  exact (compOf_faceOf Φ ((!b, Φ.realGluePerm j s, .real j) : Φ.slitSphereRG.D)).symm.trans
    (h1.symm.trans (compOf_faceOf Φ ((b, s, .real j) : Φ.slitSphereRG.D)))

private theorem compOf_slitGlue (b : Bool) (i : Fin Φ.numSlits) (s : Φ.Sheet) :
    compOf Φ b (Φ.slitGluePerm i s) = compOf Φ b s := by
  have h1 : Φ.slitSphereRG.componentOf ((b, s, .slitRight i) : Φ.slitSphereRG.D) =
      Φ.slitSphereRG.componentOf
        (Φ.slitSphereRG.edgeRev ((b, s, .slitRight i) : Φ.slitSphereRG.D)) :=
    (Φ.slitSphereRG.componentOf_edgeRev ((b, s, .slitRight i) : Φ.slitSphereRG.D)).symm
  have h2 : Φ.slitSphereRG.edgeRev ((b, s, .slitRight i) : Φ.slitSphereRG.D) =
      ((b, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D) := rfl
  rw [h2] at h1
  exact (compOf_faceOf Φ ((b, Φ.slitGluePerm i s, .slitLeft i) : Φ.slitSphereRG.D)).symm.trans
    (h1.symm.trans (compOf_faceOf Φ ((b, s, .slitRight i) : Φ.slitSphereRG.D)))

private def UpperComp (b : Bool) (q : OnePoint ℂ)
    (c : Φ.slitSphereRG.ConnectedComponent) : Prop :=
  (∃ (w : ℂ) (hw : w ∈ Φ.slitUpperSet) (s : Φ.Sheet),
    Φ.map q = (w : OnePoint ℂ) ∧ q = Φ.secUpper s ⟨w, hw⟩ ∧ c = compOf Φ b s) ∨
  (∃ (i : Fin Φ.numSlits) (w : ℂ) (hw : w ∈ Φ.slitWedge i) (s : Φ.Sheet),
    Φ.map q = (w : OnePoint ℂ) ∧ q = Φ.liftSlitWedge i s ⟨w, hw⟩ ∧ c = compOf Φ b s)

private def RealComp (p : OnePoint ℂ) (c : Φ.slitSphereRG.ConnectedComponent) : Prop :=
  ∃ (j : Fin (Φ.numRealVals + 1)) (w : ℂ) (hw : w ∈ Φ.realStrip j) (s : Φ.Sheet),
    Φ.map p = (w : OnePoint ℂ) ∧ p = Φ.liftRealStrip j s ⟨w, hw⟩ ∧ c = compOf Φ true s

private def ChartComp (p : OnePoint ℂ) (c : Φ.slitSphereRG.ConnectedComponent) : Prop :=
  UpperComp Φ true p c ∨ UpperComp Φ false (RealDessin.conjProj p) c ∨ RealComp Φ p c

private theorem raySlope_ne_of_mem_slitUpperSet {w : ℂ} (hw : w ∈ Φ.slitUpperSet)
    (i : Fin Φ.numSlits) (him : (Φ.upperVal i).im ≤ w.im) :
    Φ.raySlope w ≠ Φ.raySlope (Φ.upperVal i) := fun hslope ↦ by
  have hbi : 0 < (Φ.upperVal i).im - Φ.baseIm :=
    sub_pos.mpr (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))
  have hwi : 0 < w.im - Φ.baseIm := by linarith
  rw [Φ.raySlope_def, Φ.raySlope_def, div_eq_div_iff hwi.ne' hbi.ne'] at hslope
  exact hw.2 (Set.mem_iUnion.mpr ⟨i, hslope.trans (mul_comm _ _), him⟩)

private theorem upperComp_unique {b : Bool} {q : OnePoint ℂ}
    {c₁ c₂ : Φ.slitSphereRG.ConnectedComponent}
    (h₁ : UpperComp Φ b q c₁) (h₂ : UpperComp Φ b q c₂) : c₁ = c₂ := by
  have h_up_wedge (w : ℂ) (hwu : w ∈ Φ.slitUpperSet) (i : Fin Φ.numSlits)
      (hww : w ∈ Φ.slitWedge i) (s₁ s₂ : Φ.Sheet)
      (hsec : Φ.secUpper s₁ ⟨w, hwu⟩ = Φ.liftSlitWedge i s₂ ⟨w, hww⟩) :
      compOf Φ b s₁ = compOf Φ b s₂ := by
    have hne := raySlope_ne_of_mem_slitUpperSet Φ hwu i ((Φ.mem_slitWedge_iff i w).mp hww).1.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hleft : Φ.secUpper s₁ ⟨w, hwu⟩ = Φ.secUpper (Φ.slitGluePerm i s₂)
          ⟨w, Φ.slitWedge_side_mem_slitUpperSet hww hlt.ne⟩ :=
        hsec.trans (Φ.liftSlitWedge_left_eq_secUpper i s₂ hww hlt)
      have hs : s₁ = Φ.slitGluePerm i s₂ := (Φ.upperEquiv ⟨w, hwu⟩).injective (Subtype.ext (by
        rw [Φ.upperEquiv_apply_val, Φ.upperEquiv_apply_val]; exact hleft))
      rw [hs, compOf_slitGlue]
    · have hright : Φ.secUpper s₁ ⟨w, hwu⟩ = Φ.secUpper s₂
          ⟨w, Φ.slitWedge_side_mem_slitUpperSet hww hgt.ne'⟩ :=
        hsec.trans (Φ.liftSlitWedge_right_eq_secUpper i s₂ hww hgt)
      exact congrArg (compOf Φ b) ((Φ.upperEquiv ⟨w, hwu⟩).injective (Subtype.ext (by
        rw [Φ.upperEquiv_apply_val, Φ.upperEquiv_apply_val]; exact hright)))
  rcases h₁ with ⟨w₁, hw₁, s₁, hm₁, hq₁, rfl⟩ | ⟨i₁, w₁, hw₁, s₁, hm₁, hq₁, rfl⟩ <;>
  rcases h₂ with ⟨w₂, hw₂, s₂, hm₂, hq₂, rfl⟩ | ⟨i₂, w₂, hw₂, s₂, hm₂, hq₂, rfl⟩
  · obtain rfl := OnePoint.coe_injective (hm₁.symm.trans hm₂)
    exact congrArg (compOf Φ b) ((Φ.upperEquiv ⟨w₁, hw₁⟩).injective (Subtype.ext (by
      rw [Φ.upperEquiv_apply_val, Φ.upperEquiv_apply_val]; exact hq₁.symm.trans hq₂)))
  · obtain rfl := OnePoint.coe_injective (hm₁.symm.trans hm₂)
    exact h_up_wedge w₁ hw₁ i₂ hw₂ s₁ s₂ (hq₁.symm.trans hq₂)
  · obtain rfl := OnePoint.coe_injective (hm₁.symm.trans hm₂)
    exact (h_up_wedge w₁ hw₂ i₁ hw₁ s₂ s₁ (hq₂.symm.trans hq₁)).symm
  · obtain rfl := OnePoint.coe_injective (hm₁.symm.trans hm₂)
    by_cases hij : i₁ = i₂
    · subst hij
      exact congrArg (compOf Φ b) ((Φ.slitWedgeEquiv i₁ ⟨w₁, hw₁⟩).injective (Subtype.ext (by
        rw [Φ.slitWedgeEquiv_apply_val, Φ.slitWedgeEquiv_apply_val]; exact hq₁.symm.trans hq₂)))
    · have hne : Φ.raySlope w₁ ≠ Φ.raySlope (Φ.upperVal i₁) := fun hslope ↦ by
        have hs := ((Φ.mem_slitWedge_iff i₂ w₁).mp hw₂).2
        rw [hslope] at hs; exact not_lt_of_ge hs.le (Φ.slitSlopeGap_lt_abs_sub hij)
      have hwu : w₁ ∈ Φ.slitUpperSet := Φ.slitWedge_side_mem_slitUpperSet hw₁ hne
      let s₀ := (Φ.upperEquiv ⟨w₁, hwu⟩).symm ⟨q, hm₁⟩
      have hq₀ : q = Φ.secUpper s₀ ⟨w₁, hwu⟩ := by
        rw [← Φ.upperEquiv_apply_val]
        exact (congrArg Subtype.val ((Φ.upperEquiv ⟨w₁, hwu⟩).apply_symm_apply ⟨q, hm₁⟩)).symm
      exact (h_up_wedge w₁ hwu i₁ hw₁ s₀ s₁ (hq₀.symm.trans hq₁)).symm.trans
        (h_up_wedge w₁ hwu i₂ hw₂ s₀ s₂ (hq₀.symm.trans hq₂))

private theorem upperComp_im_pos {b : Bool} {q : OnePoint ℂ}
    {c : Φ.slitSphereRG.ConnectedComponent} (h : UpperComp Φ b q c) :
    ∃ w : ℂ, 0 < w.im ∧ Φ.map q = (w : OnePoint ℂ) := by
  rcases h with ⟨w, hw, _, hm, _⟩ | ⟨i, w, hw, _, hm, _⟩
  · exact ⟨w, hw.1, hm⟩
  · exact ⟨w, (Φ.baseIm_pos.trans (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))).trans
      ((Φ.mem_slitWedge_iff i w).mp hw).1, hm⟩

private theorem chartComp_unique {p : OnePoint ℂ} {c₁ c₂ : Φ.slitSphereRG.ConnectedComponent}
    (h₁ : ChartComp Φ p c₁) (h₂ : ChartComp Φ p c₂) : c₁ = c₂ := by
  have h_real_to_upper {c : Φ.slitSphereRG.ConnectedComponent} (h : RealComp Φ p c)
      {w : ℂ} (hm : Φ.map p = (w : OnePoint ℂ)) (hne : w.im ≠ 0) :
      UpperComp Φ true p c ∨ UpperComp Φ false (RealDessin.conjProj p) c := by
    rcases h with ⟨j, w', hw', s, hm', hp', rfl⟩
    obtain rfl := OnePoint.coe_injective (hm.symm.trans hm')
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      refine Or.inl ⟨starRingEnd ℂ w,
        Φ.realStrip_upper_mem_slitUpperSet (Φ.conj_mem_realStrip hw') (by simpa using hlt),
        Φ.realGluePerm j s, by rw [Φ.map_conjProj, hm, RealDessin.conjProj_coe],
        ?_, (compOf_realGlue Φ true j s).symm⟩
      have hcr : RealDessin.conjProj p = Φ.liftRealStrip j (Φ.realGluePerm j s)
          ⟨starRingEnd ℂ w, Φ.conj_mem_realStrip hw'⟩ := by
        rw [hp', ← Φ.conjProj_liftRealStrip j s ⟨w, hw'⟩, RealDessin.conjProj_conjProj]
      exact hcr.trans (Φ.liftRealStrip_eq_secUpper j (Φ.realGluePerm j s)
        (Φ.conj_mem_realStrip hw') (by simpa using hlt))
    · left; exact Or.inl ⟨w, Φ.realStrip_upper_mem_slitUpperSet hw' hgt, s, hm,
        hp'.trans (Φ.liftRealStrip_eq_secUpper j s hw' hgt), rfl⟩
  have h_disj {c₁ c₂ : Φ.slitSphereRG.ConnectedComponent}
      (ha : UpperComp Φ true p c₁) (hb : UpperComp Φ false (RealDessin.conjProj p) c₂) : False := by
    obtain ⟨w₁, hw₁, hm₁⟩ := upperComp_im_pos Φ ha
    obtain ⟨w₂, hw₂, hm₂⟩ := upperComp_im_pos Φ hb
    rw [Φ.map_conjProj, hm₁, RealDessin.conjProj_coe] at hm₂
    have := congrArg Complex.im (OnePoint.coe_injective hm₂); simp at this; linarith
  have hs : ∀ {a b : Φ.slitSphereRG.ConnectedComponent},
      ChartComp Φ p a → ChartComp Φ p b →
      (UpperComp Φ true p a ∨ UpperComp Φ false (RealDessin.conjProj p) a) → a = b := by
    intro a b ha hb hor; rcases hor with hta | hfa <;> rcases hb with htb | hfb | hrb
    · exact upperComp_unique Φ hta htb
    · exact absurd hfb fun h ↦ h_disj hta h
    · obtain ⟨w, hw, hm⟩ := upperComp_im_pos Φ hta
      exact (h_real_to_upper hrb hm hw.ne').elim (upperComp_unique Φ hta)
        fun h ↦ absurd h (h_disj hta)
    · exact absurd hfa fun h ↦ h_disj htb h
    · exact upperComp_unique Φ hfa hfb
    · obtain ⟨w', hw', hm'⟩ := upperComp_im_pos Φ hfa
      have hm : Φ.map p = (starRingEnd ℂ w' : OnePoint ℂ) := by
        have h1 := congrArg RealDessin.conjProj hm'
        rwa [← Φ.map_conjProj, RealDessin.conjProj_conjProj, RealDessin.conjProj_coe] at h1
      exact (h_real_to_upper hrb hm (by simp; linarith)).elim
        (fun h ↦ absurd h (fun h' ↦ h_disj h' hfa)) (upperComp_unique Φ hfa)
  rcases h₁ with ha₁ | hb₁ | hr₁
  · exact hs (Or.inl ha₁) h₂ (Or.inl ha₁)
  · exact hs (Or.inr (Or.inl hb₁)) h₂ (Or.inr hb₁)
  · rcases h₂ with ha₂ | hb₂ | hr₂
    · exact (hs (Or.inl ha₂) (Or.inr (Or.inr hr₁)) (Or.inl ha₂)).symm
    · exact (hs (Or.inr (Or.inl hb₂)) (Or.inr (Or.inr hr₁)) (Or.inr hb₂)).symm
    · rcases hr₁ with ⟨j₁, w₁, hw₁, s₁, hm₁, hp₁, rfl⟩
      rcases hr₂ with ⟨j₂, w₂, hw₂, s₂, hm₂, hp₂, rfl⟩
      obtain rfl := OnePoint.coe_injective (hm₁.symm.trans hm₂)
      obtain rfl := Φ.realIntervalSet_eq_of_mem hw₁.1 hw₂.1
      exact congrArg (compOf Φ true) ((Φ.realStripEquiv j₁ ⟨w₁, hw₁⟩).injective (Subtype.ext (by
        rw [Φ.realStripEquiv_apply_val, Φ.realStripEquiv_apply_val]; exact hp₁.symm.trans hp₂)))

private theorem upperComp_exists_of_im_pos (b : Bool) (q : OnePoint ℂ) (w : ℂ) (hw_im : 0 < w.im)
    (hm : Φ.map q = (w : OnePoint ℂ)) (hnc : (w : OnePoint ℂ) ∉ Φ.allCritSet) :
    ∃ c : Φ.slitSphereRG.ConnectedComponent, UpperComp Φ b q c := by
  by_cases hwu : w ∈ Φ.slitUpperSet
  · let s := (Φ.upperEquiv ⟨w, hwu⟩).symm ⟨q, hm⟩
    have hq : q = Φ.secUpper s ⟨w, hwu⟩ := by
      rw [← Φ.upperEquiv_apply_val]
      exact (congrArg Subtype.val ((Φ.upperEquiv ⟨w, hwu⟩).apply_symm_apply ⟨q, hm⟩)).symm
    exact ⟨compOf Φ b s, Or.inl ⟨w, hwu, s, hm, hq, rfl⟩⟩
  · have hray : w ∈ ⋃ i : Fin Φ.numSlits, Φ.slitRay i := by by_contra hnr; exact hwu ⟨hw_im, hnr⟩
    rcases Set.mem_iUnion.mp hray with ⟨i, hi⟩
    have hne : w ≠ Φ.upperVal i := fun heq ↦ hnc (Or.inl (Or.inr ⟨Φ.upperVal i,
      Φ.upperVal_mem i, heq ▸ rfl⟩))
    have him_gt : (Φ.upperVal i).im < w.im := lt_of_le_of_ne hi.2 fun him_eq ↦ by
      have hbi : 0 < (Φ.upperVal i).im - Φ.baseIm :=
        sub_pos.mpr (Φ.baseIm_lt_of_mem (Φ.upperVal_mem i))
      have h1 := hi.1; rw [← him_eq] at h1
      have hre : w.re = (Φ.upperVal i).re := by
        have hmul : (w.re - Φ.baseRe) * ((Φ.upperVal i).im - Φ.baseIm) =
            ((Φ.upperVal i).re - Φ.baseRe) * ((Φ.upperVal i).im - Φ.baseIm) := by linarith
        linarith [mul_right_cancel₀ hbi.ne' hmul]
      exact hne (Complex.ext hre him_eq.symm)
    have hww : w ∈ Φ.slitWedge i := (Φ.mem_slitWedge_iff i w).mpr
      ⟨him_gt, by rw [(Φ.raySlope_of_mem_slitRay hi).2, sub_self, abs_zero]
                  exact Φ.slitSlopeGap_pos i⟩
    let s := (Φ.slitWedgeEquiv i ⟨w, hww⟩).symm ⟨q, hm⟩
    have hq : q = Φ.liftSlitWedge i s ⟨w, hww⟩ := by
      rw [← Φ.slitWedgeEquiv_apply_val]
      exact (congrArg Subtype.val ((Φ.slitWedgeEquiv i ⟨w, hww⟩).apply_symm_apply ⟨q, hm⟩)).symm
    exact ⟨compOf Φ b s, Or.inr ⟨i, w, hww, s, hm, hq, rfl⟩⟩

theorem slitSphereRG_isConnected : Φ.slitSphereRG.IsConnected := by
  have hS_pos : 0 < Fintype.card Φ.Sheet := by
    rw [Φ.card_sheet]; exact TauCeti.RiemannSurface.degree_pos Φ.map
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp hS_pos
  let S_dom : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' (Φ.map ⁻¹' Φ.allCritSet)
  have hPre_fin : (Φ.map ⁻¹' Φ.allCritSet).Finite := by
    rw [show Φ.map ⁻¹' Φ.allCritSet = ⋃ y ∈ Φ.allCritSet, Φ.map ⁻¹' {y} by ext; simp]
    exact Φ.finite_allCritSet.biUnion fun y _ ↦ Φ.map.finite_fiber y
  have hPath : IsPathConnected S_domᶜ := (hPre_fin.preimage OnePoint.coe_injective.injOn
    ).countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  let _ : PreconnectedSpace ↥S_domᶜ :=
    isPreconnected_iff_preconnectedSpace.mp hPath.isConnected.isPreconnected
  have hex_comp (z : ↥S_domᶜ) :
      ∃ c : Φ.slitSphereRG.ConnectedComponent, ChartComp Φ (z.1 : OnePoint ℂ) c := by
    have hz_nc : Φ.map (z.1 : OnePoint ℂ) ∉ Φ.allCritSet := z.2
    have hne_inf : Φ.map (z.1 : OnePoint ℂ) ≠ ∞ := fun h ↦ hz_nc (h ▸ Φ.infty_mem_allCritSet)
    obtain ⟨w, hw⟩ : ∃ w : ℂ, Φ.map (z.1 : OnePoint ℂ) = (w : OnePoint ℂ) := by
      lift Φ.map (z.1 : OnePoint ℂ) to ℂ using hne_inf with w; exact ⟨w, rfl⟩
    rcases lt_trichotomy w.im 0 with hlt | heq | hgt
    · obtain ⟨c, hc⟩ := upperComp_exists_of_im_pos Φ false (RealDessin.conjProj (z.1 : OnePoint ℂ))
        (starRingEnd ℂ w) (by simpa using hlt) (by rw [Φ.map_conjProj, hw, RealDessin.conjProj_coe])
        (by rw [← RealDessin.conjProj_coe, Φ.conjProj_mem_allCritSet_iff]; exact hw ▸ hz_nc)
      exact ⟨c, Or.inr (Or.inl hc)⟩
    · have hw_re_nc : w.re ∉ Φ.realValueFinset := fun hr ↦ hz_nc (hw ▸
        Φ.realCritSet_subset_allCritSet
          (Or.inr ⟨w.re, hr, congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext rfl heq.symm)⟩))
      obtain ⟨j, hj⟩ := Φ.exists_realIntervalSet_of_notMem hw_re_nc
      have hws : w ∈ Φ.realStrip j := ⟨hj, by rw [heq, abs_zero]; exact Φ.baseIm_pos⟩
      let s := (Φ.realStripEquiv j ⟨w, hws⟩).symm ⟨(z.1 : OnePoint ℂ), hw⟩
      have hz_eq : (z.1 : OnePoint ℂ) = Φ.liftRealStrip j s ⟨w, hws⟩ := by
        rw [← Φ.realStripEquiv_apply_val]
        exact (congrArg Subtype.val
          ((Φ.realStripEquiv j ⟨w, hws⟩).apply_symm_apply ⟨(z.1 : OnePoint ℂ), hw⟩)).symm
      exact ⟨compOf Φ true s, Or.inr (Or.inr ⟨j, w, hws, s, hw, hz_eq, rfl⟩)⟩
    · obtain ⟨c, hc⟩ := upperComp_exists_of_im_pos Φ true (z.1 : OnePoint ℂ) w hgt hw (hw ▸ hz_nc)
      exact ⟨c, Or.inl hc⟩
  let f : ↥S_domᶜ → Φ.slitSphereRG.ConnectedComponent := fun z ↦ (hex_comp z).choose
  have hf_spec (z : ↥S_domᶜ) : ChartComp Φ (z.1 : OnePoint ℂ) (f z) := (hex_comp z).choose_spec
  have hf_lc : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open f).mpr fun z ↦ by
    have hupper_ball : ∀ (b : Bool) (z₀ : ℂ) (c : Φ.slitSphereRG.ConnectedComponent),
        UpperComp Φ b (z₀ : OnePoint ℂ) c →
        ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Metric.ball z₀ ε,
          (u : OnePoint ℂ) ∉ Φ.map ⁻¹' Φ.allCritSet ∧ UpperComp Φ b (u : OnePoint ℂ) c := by
      rintro b z₀ c (⟨w, hw, s, hm, hz, rfl⟩ | ⟨i, w, hw, s, hm, hz, rfl⟩)
      · obtain ⟨ε, hε, hb⟩ := ball_sec_constant Φ Φ.isOpen_slitUpperSet
          (fun _ ↦ Φ.slitUpperSet_notMem_branchValues) (Φ.secUpper s)
          (Φ.map_secUpper s) z₀ w hw hm hz
        exact ⟨ε, hε, fun u hu ↦ let ⟨w', hw', hm', hu'⟩ := hb u hu
          ⟨fun h ↦ Φ.slitUpperSet_notMem_allCritSet hw' (hm' ▸ h),
            Or.inl ⟨w', hw', s, hm', hu', rfl⟩⟩⟩
      · obtain ⟨ε, hε, hb⟩ := ball_sec_constant Φ (Φ.isOpen_slitWedge i)
          (fun _ ↦ Φ.slitWedge_notMem_branchValues) (Φ.liftSlitWedge i s)
          (Φ.map_liftSlitWedge i s) z₀ w hw hm hz
        exact ⟨ε, hε, fun u hu ↦ let ⟨w', hw', hm', hu'⟩ := hb u hu
          ⟨fun h ↦ Φ.slitWedge_notMem_allCritSet hw' (hm' ▸ h),
            Or.inr ⟨i, w', hw', s, hm', hu', rfl⟩⟩⟩
    obtain ⟨ε, hε, hball⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z' ∈ Metric.ball z.1 ε,
        z' ∈ S_domᶜ ∧ ChartComp Φ (z' : OnePoint ℂ) (f z) := by
      rcases hf_spec z with ha | hb | ⟨j, w, hw, s, hm, hz, heq⟩
      · obtain ⟨ε, hε, h⟩ := hupper_ball true z.1 (f z) ha
        exact ⟨ε, hε, fun z' hz' ↦ ⟨(h z' hz').1, Or.inl (h z' hz').2⟩⟩
      · have hconj : RealDessin.conjProj (z.1 : OnePoint ℂ) = (starRingEnd ℂ z.1 : OnePoint ℂ) :=
          RealDessin.conjProj_coe z.1
        obtain ⟨ε, hε, h⟩ := hupper_ball false (starRingEnd ℂ z.1) (f z) (hconj ▸ hb)
        refine ⟨ε, hε, fun z' hz' ↦ ?_⟩
        obtain ⟨hnc, hc⟩ := h (starRingEnd ℂ z') (by
          simpa [Metric.mem_ball, dist_eq_norm, ← map_sub] using hz')
        refine ⟨fun hmem ↦ hnc ?_, Or.inr (Or.inl (by simpa [RealDessin.conjProj_coe] using hc))⟩
        rwa [Set.mem_preimage, ← RealDessin.conjProj_coe, Φ.map_conjProj,
          Φ.conjProj_mem_allCritSet_iff]
      · obtain ⟨ε, hε, hb⟩ := ball_sec_constant Φ (Φ.isOpen_realStrip j)
          (fun _ ↦ Φ.realStrip_notMem_branchValues) (Φ.liftRealStrip j s)
          (Φ.map_liftRealStrip j s) z.1 w hw hm hz
        exact ⟨ε, hε, fun z' hz' ↦ let ⟨w', hw', hm', hz'⟩ := hb z' hz'
          ⟨fun h ↦ Φ.realStrip_notMem_allCritSet hw' (hm' ▸ h),
           Or.inr (Or.inr ⟨j, w', hw', s, hm', hz', heq⟩)⟩⟩
    exact ⟨Subtype.val ⁻¹' Metric.ball z.1 ε, Metric.isOpen_ball.preimage continuous_subtype_val,
      Metric.mem_ball_self hε, fun z' hz' ↦ chartComp_unique Φ (hf_spec z') (hball z'.1 hz').2⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Φ.isOpen_slitUpperSet Φ.basePoint
    Φ.basePoint_mem_slitUpperSet
  let w₁ : ℂ := Φ.basePoint + ((δ / 2 : ℝ) : ℂ); let w₂ : ℂ := Φ.basePoint + ((δ / 3 : ℝ) : ℂ)
  have hw₁_up : w₁ ∈ Φ.slitUpperSet := hsub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]; linarith)
  have hw₂_up : w₂ ∈ Φ.slitUpperSet := hsub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]; linarith)
  obtain ⟨w₀, hw₀_up, hw₀_inf⟩ : ∃ w₀ : ℂ, w₀ ∈ Φ.slitUpperSet ∧ (w₀ : OnePoint ℂ) ≠ Φ.map ∞ := by
    by_cases h1 : (w₁ : OnePoint ℂ) = Φ.map ∞
    · exact ⟨w₂, hw₂_up, fun h2 ↦ by
        have := congrArg Complex.re (add_left_cancel (OnePoint.coe_injective (h1.trans h2.symm)))
        simp at this; linarith⟩
    · exact ⟨w₁, hw₁_up, h1⟩
  have hconst_sheet (b : Bool) (s : Φ.Sheet) : compOf Φ b s = compOf Φ true s₀ := by
    let p_of (s' : Φ.Sheet) := Φ.secUpper s' ⟨w₀, hw₀_up⟩
    have hmap_p (s' : Φ.Sheet) : Φ.map (p_of s') = (w₀ : OnePoint ℂ) := Φ.map_secUpper s' _
    have hfind (s' : Φ.Sheet) : ∃ z : ℂ, p_of s' = (z : OnePoint ℂ) ∧ z ∈ S_domᶜ := by
      lift p_of s' to ℂ using fun h ↦ hw₀_inf ((hmap_p s').symm.trans (h ▸ rfl)) with z hz
      exact ⟨z, rfl, fun hmem ↦ by
        rw [Set.mem_preimage] at hmem
        have hmem' : Φ.map (p_of s') ∈ Φ.allCritSet := by simpa [hz] using hmem
        exact Φ.slitUpperSet_notMem_allCritSet hw₀_up (hmap_p s' ▸ hmem')⟩
    obtain ⟨z, hz_eq, hz_mem⟩ := hfind s; obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := hfind s₀
    have hfz₀ : f ⟨z₀, hz₀_mem⟩ = compOf Φ true s₀ := chartComp_unique Φ (hf_spec ⟨z₀, hz₀_mem⟩)
      (Or.inl (Or.inl ⟨w₀, hw₀_up, s₀, hz₀_eq ▸ hmap_p s₀, hz₀_eq.symm, rfl⟩))
    cases b
    · have hcz : starRingEnd ℂ z ∈ S_domᶜ := fun hmem ↦ hz_mem (by
        change (z : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.allCritSet
        rw [Set.mem_preimage, ← Φ.conjProj_mem_allCritSet_iff, ← Φ.map_conjProj,
          RealDessin.conjProj_coe]
        exact hmem)
      have hfz : f ⟨starRingEnd ℂ z, hcz⟩ = compOf Φ false s :=
        chartComp_unique Φ (hf_spec ⟨starRingEnd ℂ z, hcz⟩)
          (Or.inr (Or.inl (Or.inl ⟨w₀, hw₀_up, s,
            by rw [RealDessin.conjProj_coe, starRingEnd_self_apply, ← hz_eq, hmap_p s],
            by rw [RealDessin.conjProj_coe, starRingEnd_self_apply, ← hz_eq], rfl⟩)))
      exact hfz.symm.trans ((hf_lc.apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ _) (Set.mem_univ _)).trans hfz₀)
    · have hfz : f ⟨z, hz_mem⟩ = compOf Φ true s := chartComp_unique Φ (hf_spec ⟨z, hz_mem⟩)
        (Or.inl (Or.inl ⟨w₀, hw₀_up, s, hz_eq ▸ hmap_p s, hz_eq.symm, rfl⟩))
      exact hfz.symm.trans ((hf_lc.apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ _) (Set.mem_univ _)).trans hfz₀)
  rw [Φ.slitSphereRG.isConnected_iff_componentCount_eq_one, Φ.slitSphereRG.componentCount_def,
    ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨compOf Φ true s₀⟩⟩
  obtain ⟨d₁, rfl⟩ := Φ.slitSphereRG.componentOf_surjective c₁
  obtain ⟨d₂, rfl⟩ := Φ.slitSphereRG.componentOf_surjective c₂
  exact ((compOf_faceOf Φ d₁).trans (hconst_sheet d₁.1 d₁.2.1)).trans
    ((compOf_faceOf Φ d₂).trans (hconst_sheet d₂.1 d₂.2.1)).symm

theorem slitSphereRG_isPlanar : Φ.slitSphereRG.IsPlanar :=
  Φ.slitSphereRG.isPlanar_iff_eulerChar_eq_two.mpr
    ⟨Φ.slitSphereRG_isConnected, Φ.slitSphereRG_eulerChar⟩

end RealHolomorphicCover

end Papers.arxiv_2409_01651
