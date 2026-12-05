module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.CurveWinding
public import Papers.arxiv_2402_17322.LineArrangementFaces

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.JordanCurve
import TauCeti.Topology.ConnectedComponents

/-!
# Topological Arc Arrangements and Janiszewski Face-Splitting Induction

This module proves the general topological arrangement face theorem
(`exists_curveArrangement_faces`) for any finite family of `PlanarCurve`s with pairwise disjoint
open interiors (`IsArcArrangement`), unconditionally under standard Lean axioms using
`TauCeti.janiszewski` and the Jordan index theorem:

1. `Kᶜ` has finitely many connected components.
2. Every arc `i ∈ G` has canonical side faces `leftF i`, `rightF i` independent of the regular
   interior point `t₀ ∈ (0, 1)`.
3. For every face weight `χ : ConnectedComponents ↥Kᶜ → ℤ` vanishing on `outerFace K`, the edge
   difference `c i := χ (leftF i) - χ (rightF i)` is a vertex-balanced circulation satisfying
   `∑ i ∈ G, (c i : ℂ) * windingNumber (arc i).gamma 0 1 z = χ (faceOf z)` for all `z ∈ Kᶜ`.
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Contour

section ArcArrangement

/-- A finite indexed family of `PlanarCurve`s forms a **topological arc arrangement** if the open
interior of every arc is disjoint from the trace of every other arc. -/
def IsArcArrangement {ι : Type*} (G : Finset ι) (arc : ι → PlanarCurve) : Prop :=
  ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (arc i).openInterior (arc j).toSet

/-- Pointwise characterization of `IsArcArrangement`. -/
theorem isArcArrangement_iff {ι : Type*} {G : Finset ι} {arc : ι → PlanarCurve} :
    IsArcArrangement G arc ↔
      ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (arc i).openInterior (arc j).toSet := by
  rfl

theorem IsArcArrangement.mono {ι : Type*} {G₁ G₂ : Finset ι} {arc : ι → PlanarCurve}
    (h : IsArcArrangement G₂ arc) (hsub : G₁ ⊆ G₂) : IsArcArrangement G₁ arc :=
  fun i hi j hj hne ↦ h i (hsub hi) j (hsub hj) hne

private def orientArc {ι : Type*} (arc : ι → PlanarCurve) (p : ι × Bool) : PlanarCurve :=
  if p.2 then arc p.1 else (arc p.1).reverse

private theorem orientArc_toSet {ι : Type*} (arc : ι → PlanarCurve) (p : ι × Bool) :
    (orientArc arc p).toSet = (arc p.1).toSet := by unfold orientArc; split_ifs <;> simp

private theorem orientArc_openInterior {ι : Type*} (arc : ι → PlanarCurve) (p : ι × Bool) :
    (orientArc arc p).openInterior = (arc p.1).openInterior := by
  unfold orientArc; split_ifs <;> simp

private def arcAdj {ι : Type*} (G : Finset ι) (arc : ι → PlanarCurve) (u v : ℂ) : Prop :=
  ∃ i ∈ G, ((arc i).gamma 0 = u ∧ (arc i).gamma 1 = v) ∨ ((arc i).gamma 1 = u ∧ (arc i).gamma 0 = v)

private theorem arcAdj_symm {ι : Type*} {G : Finset ι} {arc : ι → PlanarCurve} {u v : ℂ}
    (h : arcAdj G arc u v) : arcAdj G arc v u := by
  obtain ⟨i, hi, h1 | h2⟩ := h
  · exact ⟨i, hi, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨i, hi, Or.inl ⟨h2.2, h2.1⟩⟩

private theorem arcReach_symm {ι : Type*} {G : Finset ι} {arc : ι → PlanarCurve} {u v : ℂ}
    (h : Relation.ReflTransGen (arcAdj G arc) u v) : Relation.ReflTransGen (arcAdj G arc) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (arcAdj_symm hstep) ih

private theorem eventually_normal_mem_open {U : Set ℂ} (hU : IsOpen U) {z v : ℂ} (hz : z ∈ U) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, z + h • (Complex.I * v) ∈ U ∧ z - h • (Complex.I * v) ∈ U := by
  have h1 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), z + h • (Complex.I * v) ∈ U :=
    (show ContinuousAt (fun h : ℝ ↦ z + h • (Complex.I * v)) 0 by fun_prop).eventually
      (hU.mem_nhds (by simpa using hz))
  have h2 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), z - h • (Complex.I * v) ∈ U :=
    (show ContinuousAt (fun h : ℝ ↦ z - h • (Complex.I * v)) 0 by fun_prop).eventually
      (hU.mem_nhds (by simpa using hz))
  exact (h1.and h2).filter_mono nhdsWithin_le_nhds

private theorem exists_simple_arcPath {ι : Type*} {G : Finset ι} {arc : ι → PlanarCurve}
    {u v : ℂ} (hreach : Relation.ReflTransGen (arcAdj G arc) u v) (huv : u ≠ v) :
    ∃ P : List (ι × Bool),
      P ≠ [] ∧
      (∀ p ∈ P, p.1 ∈ G) ∧
      (P.map Prod.fst).Nodup ∧
      IsCurveChain (P.map (orientArc arc)) ∧
      (∀ h0 : 0 < P.length, (orientArc arc (P[0]'h0)).gamma 0 = u) ∧
      (∀ hl : P.length - 1 < P.length, (orientArc arc (P[P.length - 1]'hl)).gamma 1 = v) ∧
      (P.map fun p ↦ (orientArc arc p).gamma 0).Nodup ∧
      ∀ p ∈ P, (orientArc arc p).gamma 0 ≠ v := by
  classical
  have hex_walk : ∃ P : List (ι × Bool),
      P ≠ [] ∧ (∀ p ∈ P, p.1 ∈ G) ∧
      IsCurveChain (P.map (orientArc arc)) ∧
      (∀ h0 : 0 < P.length, (orientArc arc (P[0]'h0)).gamma 0 = u) ∧
      (∀ hl : P.length - 1 < P.length, (orientArc arc (P[P.length - 1]'hl)).gamma 1 = v) := by
    induction hreach with
    | refl => exact absurd rfl huv
    | @tail w y hruw hwy ih =>
      obtain ⟨i, hi, hdir⟩ := hwy
      set step : ι × Bool :=
        if (arc i).gamma 0 = w ∧ (arc i).gamma 1 = y then (i, true) else (i, false)
      have hstep0 : (orientArc arc step).gamma 0 = w := by
        dsimp only [step]
        by_cases h : (arc i).gamma 0 = w ∧ (arc i).gamma 1 = y
        · rw [ite_eq_left h]; exact h.1
        · rw [ite_eq_right h]
          have h2 := hdir.resolve_left h
          simpa [orientArc] using h2.1
      have hstep1 : (orientArc arc step).gamma 1 = y := by
        dsimp only [step]
        by_cases h : (arc i).gamma 0 = w ∧ (arc i).gamma 1 = y
        · rw [ite_eq_left h]; exact h.2
        · rw [ite_eq_right h]
          have h2 := hdir.resolve_left h
          simpa [orientArc] using h2.2
      have hstep_mem : step.1 ∈ G := by
        dsimp only [step]; split_ifs <;> exact hi
      by_cases huw : u = w
      · subst huw
        refine ⟨[step], by simp, by simpa using hstep_mem, ?_, ?_, ?_⟩
        · rw [isCurveChain_iff]; intro k hk; simp at hk
        · intro _; simpa using hstep0
        · intro _; simpa using hstep1
      · obtain ⟨P, hPne, hPG, hPch, hP0, hPl⟩ := ih huw
        have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
        refine ⟨P ++ [step], by simp, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact hPG p h
          · rw [List.mem_singleton.mp h]; exact hstep_mem
        · rw [isCurveChain_iff]
          intro k hk
          simp only [List.map_append, List.map_singleton, List.length_append, List.length_map,
            List.length_singleton] at hk
          simp only [List.map_append, List.map_singleton]
          by_cases hk1 : k + 1 < P.length
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            exact (isCurveChain_iff _).mp hPch k (by simp; omega)
          · have hkeq : k = P.length - 1 := by omega
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_map, List.getElem_singleton]
            have h1 : (orientArc arc (P[k]'(by omega))).gamma 1 = w := by
              simpa [hkeq] using hPl (by omega)
            rw [h1, hstep0]
        · intro _
          rw [List.getElem_append_left hPpos]
          exact hP0 hPpos
        · intro _
          rw [List.getElem_append_right (by simp)]
          simp [hstep1]
  let Good (P : List (ι × Bool)) : Prop :=
    P ≠ [] ∧ (∀ p ∈ P, p.1 ∈ G) ∧
    IsCurveChain (P.map (orientArc arc)) ∧
    (∀ h0 : 0 < P.length, (orientArc arc (P[0]'h0)).gamma 0 = u) ∧
    (∀ hl : P.length - 1 < P.length, (orientArc arc (P[P.length - 1]'hl)).gamma 1 = v)
  have hex_len : ∃ n : ℕ, ∃ P : List (ι × Bool), P.length = n ∧ Good P := by
    obtain ⟨P, hP⟩ := hex_walk
    exact ⟨P.length, P, rfl, hP⟩
  let m := Nat.find hex_len
  obtain ⟨P, hPlen, hPne, hPG, hPch, hP0, hPl⟩ := Nat.find_spec hex_len
  have hmin : ∀ Q : List (ι × Bool), Good Q → m ≤ Q.length := fun Q hQ ↦
    Nat.find_min' hex_len ⟨Q, rfl, hQ⟩
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
  have hPch_idx : ∀ k (hk : k + 1 < P.length),
      (orientArc arc (P[k]'(by omega))).gamma 1 = (orientArc arc (P[k + 1]'hk)).gamma 0 := by
    intro k hk
    have h := (isCurveChain_iff _).mp hPch k (by simpa using hk)
    simpa [List.getElem_map] using h
  have hnd_start : (P.map fun p ↦ (orientArc arc p).gamma 0).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this (a := b) (b := a) hab.symm (Ne.symm hne) (by omega)
    have ha : a.1 < P.length := by simpa using a.2
    have hb : b.1 < P.length := by simpa using b.2
    have hveq : (orientArc arc (P[a.1]'ha)).gamma 0 = (orientArc arc (P[b.1]'hb)).gamma 0 := by
      simpa using hab
    let Q := P.take a.1 ++ P.drop b.1
    have hQlen : Q.length = a.1 + (P.length - b.1) := by
      simp only [Q, List.length_append, List.length_take, List.length_drop]; omega
    have hQlt : Q.length < m := by omega
    have hQgood : Good Q := by
      refine ⟨by intro h; have := congrArg List.length h; rw [hQlen] at this; simp at this; omega,
        fun p hp ↦ (List.mem_append.mp hp).elim (fun h ↦ hPG p (List.mem_of_mem_take h))
          (fun h ↦ hPG p (List.mem_of_mem_drop h)), ?_, ?_, ?_⟩
      · rw [isCurveChain_iff]
        intro k hk
        simp only [Q, List.map_append, List.length_append, List.length_map, List.length_take,
          List.length_drop] at hk ⊢
        by_cases hk1 : k + 1 < a.1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_take]
          exact hPch_idx k (by omega)
        · by_cases hka : k < a.1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
              List.length_map, List.length_take]
            have h1 := hPch_idx k (by omega)
            have hk_eq : k + 1 = a.1 := by omega
            have hidx : b.1 + (a.1 - min a.1 P.length) = b.1 := by omega
            rw [h1]
            simpa [hk_eq, hidx] using hveq
          · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_map, List.getElem_drop, List.length_map, List.length_take]
            have hidx : b.1 + (k + 1 - min a.1 P.length) =
                b.1 + (k - min a.1 P.length) + 1 := by omega
            simpa [hidx] using hPch_idx (b.1 + (k - min a.1 P.length)) (by omega)
      · intro _
        dsimp only [Q]
        by_cases ha0 : a.1 = 0
        · rw [List.getElem_append_right (by simp [ha0])]
          simp only [List.getElem_drop, List.length_take, ha0, min_eq_left (Nat.zero_le _),
            Nat.sub_zero, add_zero]
          rw [← hveq]
          simpa [ha0] using hP0 hPpos
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          exact hP0 hPpos
      · intro _
        dsimp only [Q]
        rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        have hidx : b.1 + ((P.take a.1 ++ P.drop b.1).length - 1 - (P.take a.1).length) =
            P.length - 1 := by
          simp only [List.length_append, List.length_take, List.length_drop]; omega
        simpa only [hidx] using hPl (by omega)
    exact absurd (hmin Q hQgood) (not_le.mpr hQlt)
  have hno_v : ∀ p ∈ P, (orientArc arc p).gamma 0 ≠ v := by
    intro p hp heq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    by_cases hk0 : k = 0
    · subst hk0
      exact huv ((hP0 hPpos).symm.trans heq)
    · let Q := P.take k
      have hQlen : Q.length = k := by simp [Q]; omega
      have hQgood : Good Q := by
        refine ⟨by intro h; have := congrArg List.length h; rw [hQlen] at this; simp at this; omega,
          fun q hq ↦ hPG q (List.mem_of_mem_take hq), ?_, ?_, ?_⟩
        · rw [isCurveChain_iff]
          intro r hr
          simp only [Q, List.length_map, List.length_take] at hr
          simp only [Q, List.getElem_map, List.getElem_take]
          exact hPch_idx r (by omega)
        · intro _
          simp only [Q, List.getElem_take]
          exact hP0 hPpos
        · intro _
          simp only [Q, List.getElem_take, List.length_take]
          have h1 := hPch_idx (k - 1) (by omega)
          have hidx : min k P.length - 1 = k - 1 := by omega
          have hidx2 : k - 1 + 1 = k := by omega
          simp only [hidx]
          rw [h1]
          simpa [hidx2] using heq
      have hQlt : Q.length < m := by omega
      exact absurd (hmin Q hQgood) (not_le.mpr hQlt)
  have hnd_fst : (P.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this (a := b) (b := a) hab.symm (Ne.symm hne) (by omega)
    have ha : a.1 < P.length := by simpa using a.2
    have hb : b.1 < P.length := by simpa using b.2
    have hfeq : (P[a.1]'ha).1 = (P[b.1]'hb).1 := by simpa using hab
    by_cases hdir : (P[a.1]'ha).2 = (P[b.1]'hb).2
    · have hpeq : P[a.1]'ha = P[b.1]'hb := Prod.ext hfeq hdir
      have hst : (P.map fun p ↦ (orientArc arc p).gamma 0)[a.1]'(by simpa using ha) =
          (P.map fun p ↦ (orientArc arc p).gamma 0)[b.1]'(by simpa using hb) := by
        simp [hpeq]
      exact absurd ((List.Nodup.getElem_inj_iff hnd_start).mp hst) (by omega)
    · have h01 : (orientArc arc (P[a.1]'ha)).gamma 0 = (orientArc arc (P[b.1]'hb)).gamma 1 := by
        unfold orientArc
        cases ha2 : (P[a.1]'ha).2 <;> cases hb2 : (P[b.1]'hb).2
        · exact absurd (ha2.trans hb2.symm) hdir
        · simp [hfeq]
        · simp [hfeq]
        · exact absurd (ha2.trans hb2.symm) hdir
      by_cases hbl : b.1 + 1 < P.length
      · have hchb := hPch_idx b.1 hbl
        have hst : (P.map fun p ↦ (orientArc arc p).gamma 0)[a.1]'(by simpa using ha) =
            (P.map fun p ↦ (orientArc arc p).gamma 0)[b.1 + 1]'(by simpa using hbl) := by
          simpa using h01.trans hchb
        exact absurd ((List.Nodup.getElem_inj_iff hnd_start).mp hst) (by omega)
      · have hbeq : b.1 = P.length - 1 := by omega
        have hv1 : (orientArc arc (P[b.1]'hb)).gamma 1 = v := by
          simpa [hbeq] using hPl (by omega)
        exact hno_v (P[a.1]'ha) (List.getElem_mem ha) (h01.trans hv1)
  exact ⟨P, hPne, hPG, hnd_fst, hPch, hP0, hPl, hnd_start, hno_v⟩

private theorem connectedComponentIn_insert_no_cycle {ι : Type*} [DecidableEq ι] {G : Finset ι}
    {arc : ι → PlanarCurve} (harr : IsArcArrangement G arc) {i₀ : ι} (hi₀ : i₀ ∈ G)
    (hno : ¬ Relation.ReflTransGen (arcAdj (G.erase i₀) arc)
      ((arc i₀).gamma 0) ((arc i₀).gamma 1)) :
    let K₀ := unionObjects (fun i ↦ (arc i).toSet) (G.erase i₀)
    let K₁ := unionObjects (fun i ↦ (arc i).toSet) G
    ∀ a b : ℂ, a ∈ K₁ᶜ → b ∈ K₁ᶜ →
      b ∈ connectedComponentIn K₀ᶜ a → b ∈ connectedComponentIn K₁ᶜ a := by
  classical
  intro K₀ K₁ a b ha hb hab
  let G₀ := G.erase i₀
  let u := (arc i₀).gamma 0
  let v := (arc i₀).gamma 1
  let A_set : Finset ι := G₀.filter fun j ↦
    Relation.ReflTransGen (arcAdj G₀ arc) u ((arc j).gamma 0)
  let B_set : Finset ι := G₀.filter fun j ↦
    ¬ Relation.ReflTransGen (arcAdj G₀ arc) u ((arc j).gamma 0)
  let KA : Set ℂ := unionObjects (fun i ↦ (arc i).toSet) A_set
  let KB : Set ℂ := unionObjects (fun i ↦ (arc i).toSet) B_set
  let E : Set ℂ := (arc i₀).toSet
  have hKA_comp : IsCompact KA := isCompact_unionObjects fun j _ ↦ (arc j).isCompact_toSet
  have hKB_comp : IsCompact KB := isCompact_unionObjects fun j _ ↦ (arc j).isCompact_toSet
  have hE_comp : IsCompact E := (arc i₀).isCompact_toSet
  have hK₀_eq : K₀ = KA ∪ KB := by
    ext z
    simp only [K₀, KA, KB, mem_unionObjects_iff, Set.mem_union, A_set, B_set, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, hzj⟩
      by_cases hr : Relation.ReflTransGen (arcAdj G₀ arc) u ((arc j).gamma 0)
      · exact Or.inl ⟨j, ⟨hj, hr⟩, hzj⟩
      · exact Or.inr ⟨j, ⟨hj, hr⟩, hzj⟩
    · rintro (⟨j, ⟨hj, _⟩, hzj⟩ | ⟨j, ⟨hj, _⟩, hzj⟩)
      · exact ⟨j, hj, hzj⟩
      · exact ⟨j, hj, hzj⟩
  have hK₁_eq : K₁ = (KA ∪ E) ∪ KB := by
    ext z
    simp only [K₁, E, Set.mem_union, mem_unionObjects_iff]
    constructor
    · rintro ⟨j, hj, hzj⟩
      by_cases hji : j = i₀
      · subst hji; exact Or.inl (Or.inr hzj)
      · have hj₀ : j ∈ G₀ := Finset.mem_erase.mpr ⟨hji, hj⟩
        have hzK₀ : z ∈ K₀ := mem_unionObjects_iff.mpr ⟨j, hj₀, hzj⟩
        rw [hK₀_eq] at hzK₀
        rcases hzK₀ with hA | hB
        · exact Or.inl (Or.inl hA)
        · exact Or.inr hB
    · rintro ((hA | hE) | hB)
      · obtain ⟨j, hj, hzj⟩ := mem_unionObjects_iff.mp hA
        exact ⟨j, Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1, hzj⟩
      · exact ⟨i₀, hi₀, hE⟩
      · obtain ⟨j, hj, hzj⟩ := mem_unionObjects_iff.mp hB
        exact ⟨j, Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1, hzj⟩
  have hKA_KB_disj : Disjoint KA KB := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    obtain ⟨i, hi, hzi⟩ := mem_unionObjects_iff.mp hzA
    obtain ⟨j, hj, hzj⟩ := mem_unionObjects_iff.mp hzB
    have hi₀' : i ∈ G₀ := (Finset.mem_filter.mp hi).1
    have hj₀' : j ∈ G₀ := (Finset.mem_filter.mp hj).1
    have hri := (Finset.mem_filter.mp hi).2
    have hrj := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun h ↦ hrj (h ▸ hri)
    have hzi_end : z = (arc i).gamma 0 ∨ z = (arc i).gamma 1 := by
      rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzi
      rcases hzi with hint | hend
      · exact absurd hzj (Set.disjoint_left.mp
          (harr i (Finset.mem_of_mem_erase hi₀') j (Finset.mem_of_mem_erase hj₀') hij) hint)
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hend
    have hzj_end : z = (arc j).gamma 0 ∨ z = (arc j).gamma 1 := by
      rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzj
      rcases hzj with hint | hend
      · exact absurd hzi (Set.disjoint_left.mp
          (harr j (Finset.mem_of_mem_erase hj₀') i (Finset.mem_of_mem_erase hi₀') hij.symm) hint)
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hend
    have hru_z : Relation.ReflTransGen (arcAdj G₀ arc) u z := by
      rcases hzi_end with rfl | rfl
      · exact hri
      · exact hri.tail ⟨i, hi₀', Or.inl ⟨rfl, rfl⟩⟩
    rcases hzj_end with rfl | rfl
    · exact hrj hru_z
    · exact hrj (hru_z.tail ⟨j, hj₀', Or.inr ⟨rfl, rfl⟩⟩)
  have hKA_E_sub : KA ∩ E ⊆ {u} := by
    intro z ⟨hzA, hzE⟩
    obtain ⟨j, hj, hzj⟩ := mem_unionObjects_iff.mp hzA
    have hj₀' : j ∈ G₀ := (Finset.mem_filter.mp hj).1
    have hrj := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj₀').1
    change z ∈ (arc i₀).toSet at hzE
    rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzE
    rcases hzE with hint | hend
    · exact absurd hzj (Set.disjoint_left.mp
        (harr i₀ hi₀ j (Finset.mem_of_mem_erase hj₀') hji.symm) hint)
    · rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hend :
        z = u ∨ z = v) with rfl | rfl
      · exact Set.mem_singleton _
      · exfalso
        rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzj
        rcases hzj with hintj | hendj
        · exact absurd (PlanarCurve.end_mem_toSet _)
            (Set.disjoint_left.mp (harr j (Finset.mem_of_mem_erase hj₀') i₀ hi₀ hji) hintj)
        · rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hendj :
            v = (arc j).gamma 0 ∨ v = (arc j).gamma 1) with hv0 | hv1
          · exact hno (by dsimp only [v] at hv0; rw [hv0]; exact hrj)
          · exact hno (by dsimp only [v] at hv1; rw [hv1]
                          exact hrj.tail ⟨j, hj₀', Or.inl ⟨rfl, rfl⟩⟩)
  have hKAE_KB_sub : (KA ∪ E) ∩ KB ⊆ {v} := by
    intro z ⟨hzAE, hzB⟩
    rcases hzAE with hzA | hzE
    · exact absurd hzB (Set.disjoint_left.mp hKA_KB_disj hzA)
    · obtain ⟨j, hj, hzj⟩ := mem_unionObjects_iff.mp hzB
      have hj₀' : j ∈ G₀ := (Finset.mem_filter.mp hj).1
      have hnrj := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj₀').1
      change z ∈ (arc i₀).toSet at hzE
      rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzE
      rcases hzE with hint | hend
      · exact absurd hzj (Set.disjoint_left.mp
          (harr i₀ hi₀ j (Finset.mem_of_mem_erase hj₀') hji.symm) hint)
      · rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hend :
          z = u ∨ z = v) with rfl | rfl
        · exfalso
          rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzj
          rcases hzj with hintj | hendj
          · exact absurd (PlanarCurve.start_mem_toSet _)
              (Set.disjoint_left.mp (harr j (Finset.mem_of_mem_erase hj₀') i₀ hi₀ hji) hintj)
          · rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hendj :
              u = (arc j).gamma 0 ∨ u = (arc j).gamma 1) with hu0 | hu1
            · exact hnrj (hu0 ▸ Relation.ReflTransGen.refl)
            · exact hnrj (Relation.ReflTransGen.single ⟨j, hj₀', Or.inr ⟨hu1.symm, rfl⟩⟩)
        · exact Set.mem_singleton _
  have hab_KA : b ∈ connectedComponentIn KAᶜ a :=
    connectedComponentIn_mono a (compl_subset_compl.mpr (hK₀_eq ▸ Set.subset_union_left)) hab
  have hab_KB : b ∈ connectedComponentIn KBᶜ a :=
    connectedComponentIn_mono a (compl_subset_compl.mpr (hK₀_eq ▸ Set.subset_union_right)) hab
  have haE : a ∈ Eᶜ := fun h ↦ ha (hK₁_eq ▸ Or.inl (Or.inr h))
  have hbE : b ∈ Eᶜ := fun h ↦ hb (hK₁_eq ▸ Or.inl (Or.inr h))
  have hab_E : b ∈ connectedComponentIn Eᶜ a :=
    (arc i₀).isConnected_compl_toSet.isPreconnected.subset_connectedComponentIn haE subset_rfl hbE
  have hab_KAE : b ∈ connectedComponentIn (KA ∪ E)ᶜ a :=
    TauCeti.janiszewski hKA_comp.isClosed hE_comp.isClosed hKA_comp.isBounded hE_comp.isBounded
      (subsingleton_singleton.anti hKA_E_sub).isPreconnected hab_KA hab_E
  rw [hK₁_eq]
  exact TauCeti.janiszewski (hKA_comp.union hE_comp).isClosed hKB_comp.isClosed
    (hKA_comp.union hE_comp).isBounded hKB_comp.isBounded
    (subsingleton_singleton.anti hKAE_KB_sub).isPreconnected hab_KAE hab_KB

/-- Helper: normal-ray classification along an oriented segment `(c, dir)` embedded as cell `j` of
a simple closed AC chain `L`. -/
private theorem eventually_normal_side_of_mem_chain {L : List PlanarCurve}
    (hch : IsCurveChain L) (hclosed : concatCurve L 0 = concatCurve L (L.length : ℝ))
    (hinj : Set.InjOn (concatCurve L) (Set.Ico 0 (L.length : ℝ)))
    {c : PlanarCurve} {dir : Bool} {j : ℕ} (hj : j < L.length)
    (hLj : L[j]'hj = if dir then c else c.reverse)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) {v : ℂ} (hv : v ≠ 0) (hd : HasDerivAt c.gamma v t₀) :
    let σ : ℤ := jordanSign (concatCurve L) 0 (L.length : ℝ)
    let C : Set ℂ := concatCurve L '' uIcc 0 (L.length : ℝ)
    let leftIn : Bool := if dir then decide (σ = 1) else decide (σ = -1)
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ((c.gamma t₀ + h • (Complex.I * v) ∈ filledHull C \ C ↔ leftIn = true) ∧
       (c.gamma t₀ - h • (Complex.I * v) ∈ filledHull C \ C ↔ leftIn = false) ∧
       (c.gamma t₀ + h • (Complex.I * v) ∉ filledHull C ↔ leftIn = false) ∧
       (c.gamma t₀ - h • (Complex.I * v) ∉ filledHull C ↔ leftIn = true)) := by
  intro σ C leftIn
  have hLpos : (0 : ℝ) < (L.length : ℝ) := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hΓ_ac := ac_concatCurve hch
  have hσ : σ = 1 ∨ σ = -1 := hΓ_ac.jordanSign_eq_one_or_neg_one hLpos hclosed hinj
  cases dir
  · -- `dir = false`: `L[j] = c.reverse`, velocity `-v` at `j + (1 - t₀)`.
    have hLj' : L[j]'hj = c.reverse := by simpa using hLj
    have ht₀' : 1 - t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
    have hd_rev : HasDerivAt (L[j]'hj).gamma (-v) (1 - t₀) := by
      rw [hLj']
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) (1 - t₀) := by
        have h := (hasDerivAt_const (1 - t₀) (1 : ℝ)).sub (hasDerivAt_id (1 - t₀))
        norm_num at h
        exact h
      have h2 : HasDerivAt c.gamma v (1 - (1 - t₀)) := by simpa using hd
      have hcomp := h2.scomp (1 - t₀) h1
      have hfun : (c.gamma ∘ fun s : ℝ ↦ (1 : ℝ) - s) = c.reverse.gamma := by
        ext s; simp
      simpa [hfun, neg_one_smul] using hcomp
    have hΓ_d := hasDerivAt_concatCurve hch hj ht₀' hd_rev
    have hev := hΓ_ac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hclosed hinj
      (t₀ := (j : ℝ) + (1 - t₀))
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) j, ht₀'.1], by
        have : (j : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast hj
        linarith [ht₀'.2]⟩ hΓ_d (neg_ne_zero.mpr hv)
    have hval : concatCurve L ((j : ℝ) + (1 - t₀)) = c.gamma t₀ := by
      rw [concatCurve_apply_of_mem_Icc hch hj ⟨by linarith [ht₀'.1], by linarith [ht₀'.2]⟩]
      simp [hLj']
    filter_upwards [hev] with h ⟨hin, hout⟩
    rw [hval] at hin hout
    rcases hσ with hσ1 | hσn1
    · dsimp only [σ] at hσ1
      rw [hσ1] at hin hout
      simp only [Int.cast_one, one_smul, mul_neg, smul_neg, sub_neg_eq_add] at hin hout
      have hli : leftIn = false := by simp [leftIn, σ, hσ1]
      rw [hli]
      exact ⟨⟨fun hm ↦ absurd hm.1 hout, by simp⟩, ⟨fun _ ↦ rfl, fun _ ↦ hin⟩,
        ⟨fun _ ↦ rfl, fun _ ↦ hout⟩, ⟨fun hn ↦ absurd hin.1 hn, by simp⟩⟩
    · dsimp only [σ] at hσn1
      rw [hσn1] at hin hout
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, mul_neg, neg_neg] at hin hout
      have hli : leftIn = true := by simp [leftIn, σ, hσn1]
      rw [hli]
      exact ⟨⟨fun _ ↦ rfl, fun _ ↦ hin⟩, ⟨fun hm ↦ absurd hm.1 hout, by simp⟩,
        ⟨fun hn ↦ absurd hin.1 hn, by simp⟩, ⟨fun _ ↦ rfl, fun _ ↦ hout⟩⟩
  · -- `dir = true`: `L[j] = c`, velocity `v` at `j + t₀`.
    have hLj' : L[j]'hj = c := by simpa using hLj
    have hΓ_d := hasDerivAt_concatCurve hch hj ht₀ (hLj' ▸ hd)
    have hev := hΓ_ac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hclosed hinj
      (t₀ := (j : ℝ) + t₀)
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) j, ht₀.1], by
        have : (j : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast hj
        linarith [ht₀.2]⟩ hΓ_d hv
    have hval : concatCurve L ((j : ℝ) + t₀) = c.gamma t₀ := by
      rw [concatCurve_apply_of_mem_Icc hch hj ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩]
      simp [hLj']
    filter_upwards [hev] with h ⟨hin, hout⟩
    rw [hval] at hin hout
    rcases hσ with hσ1 | hσn1
    · dsimp only [σ] at hσ1
      rw [hσ1] at hin hout
      simp only [Int.cast_one, one_smul] at hin hout
      have hli : leftIn = true := by simp [leftIn, σ, hσ1]
      rw [hli]
      exact ⟨⟨fun _ ↦ rfl, fun _ ↦ hin⟩, ⟨fun hm ↦ absurd hm.1 hout, by simp⟩,
        ⟨fun hn ↦ absurd hin.1 hn, by simp⟩, ⟨fun _ ↦ rfl, fun _ ↦ hout⟩⟩
    · dsimp only [σ] at hσn1
      rw [hσn1] at hin hout
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, smul_neg,
        sub_neg_eq_add] at hin hout
      have hli : leftIn = false := by simp [leftIn, σ, hσn1]
      rw [hli]
      exact ⟨⟨fun hm ↦ absurd hm.1 hout, by simp⟩, ⟨fun _ ↦ rfl, fun _ ↦ hin⟩,
        ⟨fun _ ↦ rfl, fun _ ↦ hout⟩, ⟨fun hn ↦ absurd hin.1 hn, by simp⟩⟩

/-- **Topological arc-arrangement face theorem (Janiszewski induction)**:
For any finite `IsArcArrangement G arc` (`K := unionObjects (fun i ↦ (arc i).toSet) G`):
1. `Kᶜ` has finitely many connected components.
2. There exist canonical `leftF, rightF : ι → ConnectedComponents ↥Kᶜ` such that at every regular
   interior point `t₀ ∈ (0, 1)` of `arc i`, the left/right normal rays `γ t₀ ± h • (I * v)` enter
   `leftF i` and `rightF i` for all sufficiently small `h > 0`.
3. For every face weight `χ : ConnectedComponents ↥Kᶜ → ℤ` vanishing on `outerFace K`, the edge
   difference `c i := χ (leftF i) - χ (rightF i)` is a vertex-balanced circulation satisfying the
   exact winding formula `∑ i ∈ G, (c i : ℂ) * windingNumber (arc i).gamma 0 1 z = χ (faceOf z)`
   for all `z ∈ Kᶜ`. -/
theorem exists_curveArrangement_faces {ι : Type*} (G : Finset ι)
    (arc : ι → PlanarCurve) (harr : IsArcArrangement G arc) :
    let K := unionObjects (fun i ↦ (arc i).toSet) G
    have hK_comp : IsCompact K := isCompact_unionObjects fun i _ ↦ (arc i).isCompact_toSet
    Finite (ConnectedComponents ↥Kᶜ) ∧
    ∃ leftF rightF : ι → ConnectedComponents ↥Kᶜ,
      (∀ i ∈ G, ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℂ, v ≠ 0 → HasDerivAt (arc i).gamma v t₀ →
        ∀ᶠ h : ℝ in 𝓝[>] 0,
          (arc i).gamma t₀ + h • (Complex.I * v) ∈ faceSet (leftF i) ∧
          (arc i).gamma t₀ - h • (Complex.I * v) ∈ faceSet (rightF i)) ∧
      (∀ χ : ConnectedComponents ↥Kᶜ → ℤ, χ (outerFace K hK_comp) = 0 →
        let c : ι → ℤ := fun i ↦ χ (leftF i) - χ (rightF i)
        (∀ v : ℂ, ∑ i ∈ G,
          ((if (arc i).gamma 0 = v then c i else 0) -
           (if (arc i).gamma 1 = v then c i else 0)) = 0) ∧
        (∀ z : ℂ, ∀ hz : z ∈ Kᶜ,
          ∑ i ∈ G, (c i : ℂ) * windingNumber (arc i).gamma 0 1 z =
            (χ (ConnectedComponents.mk ⟨z, hz⟩) : ℂ))) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    intro K hK_comp
    have hK_empty : K = ∅ := unionObjects_empty _
    have hsub : Subsingleton (ConnectedComponents ↥Kᶜ) := by
      refine ⟨fun f₁ f₂ ↦ ?_⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep f₁
      obtain ⟨⟨b, hb⟩, rfl⟩ := Quotient.exists_rep f₂
      have hconn : a ∈ connectedComponentIn Kᶜ b := by
        rw [hK_empty, Set.compl_empty]
        exact isPreconnected_univ.subset_connectedComponentIn (Set.mem_univ b) Set.Subset.rfl
          (Set.mem_univ a)
      exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hconn
    refine ⟨Finite.of_subsingleton, fun _ ↦ outerFace K hK_comp, fun _ ↦ outerFace K hK_comp,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun χ hχ ↦ ⟨fun _ ↦ by simp, fun z hz ↦ ?_⟩⟩
    have heq : ConnectedComponents.mk (⟨z, hz⟩ : ↥Kᶜ) = outerFace K hK_comp :=
      @Subsingleton.elim _ hsub _ _
    simp [heq, hχ]
  | @insert i₀ G₀ hi₀_not ih =>
    intro K₁ hK₁_comp
    let K₀ := unionObjects (fun i ↦ (arc i).toSet) G₀
    have hK₀_comp : IsCompact K₀ := isCompact_unionObjects fun i _ ↦ (arc i).isCompact_toSet
    have hsub_K : K₀ ⊆ K₁ := unionObjects_mono (Finset.subset_insert i₀ G₀)
    have hcompl_sub : K₁ᶜ ⊆ K₀ᶜ := Set.compl_subset_compl.mpr hsub_K
    have harr₀ : IsArcArrangement G₀ arc := harr.mono (Finset.subset_insert i₀ G₀)
    obtain ⟨hfin₀, leftF₀, rightF₀, hreg₀, hcirc₀⟩ := ih harr₀
    have hE_eq : (insert i₀ G₀).erase i₀ = G₀ := Finset.erase_insert hi₀_not
    have hK₁_union : K₁ = K₀ ∪ (arc i₀).toSet := by
      ext z; simp only [K₁, K₀, mem_unionObjects_iff, Finset.mem_insert, Set.mem_union]
      exact ⟨fun ⟨j, hj, hzj⟩ ↦ hj.elim (fun h ↦ Or.inr (h ▸ hzj)) (fun h ↦ Or.inl ⟨j, h, hzj⟩),
        fun h ↦ h.elim (fun ⟨j, hj, hzj⟩ ↦ ⟨j, Or.inr hj, hzj⟩) (fun hz ↦ ⟨i₀, Or.inl rfl, hz⟩)⟩
    let proj : ConnectedComponents ↥K₁ᶜ → ConnectedComponents ↥K₀ᶜ :=
      Quotient.lift (fun x : ↥K₁ᶜ ↦ ConnectedComponents.mk ⟨x.1, hcompl_sub x.2⟩)
        (fun x y hxy ↦ by
          have hmk : ConnectedComponents.mk x = ConnectedComponents.mk y := Quotient.sound hxy
          have hmem : y.1 ∈ connectedComponentIn K₁ᶜ x.1 :=
            ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hmk.symm
          exact (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr
            (connectedComponentIn_mono x.1 hcompl_sub hmem)).symm)
    have hproj_mk : ∀ (x : ℂ) (hx : x ∈ K₁ᶜ),
        proj (ConnectedComponents.mk ⟨x, hx⟩) = ConnectedComponents.mk ⟨x, hcompl_sub hx⟩ :=
      fun _ _ ↦ rfl
    have hproj_outer : proj (outerFace K₁ hK₁_comp) = outerFace K₀ hK₀_comp := by
      obtain ⟨z, hz⟩ := nonempty_compl_filledHull hK₁_comp.isBounded
      have hz₁ : z ∈ K₁ᶜ := fun h ↦ hz (subset_filledHull h)
      have hz₀ : z ∉ filledHull K₀ := fun h ↦ hz (filledHull_mono hsub_K h)
      have hf₁ : ConnectedComponents.mk (⟨z, hz₁⟩ : ↥K₁ᶜ) = outerFace K₁ hK₁_comp :=
        not_not.mp ((isEnclosed_iff_ne_outerFace hK₁_comp hz₁).not.mp (fun h ↦ hz h.mem_filledHull))
      have hf₀ : ConnectedComponents.mk (⟨z, hcompl_sub hz₁⟩ : ↥K₀ᶜ) = outerFace K₀ hK₀_comp :=
        not_not.mp ((isEnclosed_iff_ne_outerFace hK₀_comp (hcompl_sub hz₁)).not.mp
          (fun h ↦ hz₀ h.mem_filledHull))
      rw [← hf₁, hproj_mk, hf₀]
    have hint_disj : (arc i₀).openInterior ⊆ K₀ᶜ := by
      intro z hz hzK₀
      obtain ⟨j, hj, hzj⟩ := mem_unionObjects_iff.mp hzK₀
      have hne : i₀ ≠ j := fun h ↦ hi₀_not (h ▸ hj)
      exact Set.disjoint_left.mp (harr i₀ (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) hne) hz hzj
    have hmid_in : (arc i₀).gamma (1 / 2) ∈ K₀ᶜ :=
      hint_disj (PlanarCurve.mem_openInterior_iff _ _ |>.mpr ⟨1 / 2, by norm_num, rfl⟩)
    let F₀ : ConnectedComponents ↥K₀ᶜ := ConnectedComponents.mk ⟨(arc i₀).gamma (1 / 2), hmid_in⟩
    have hint_sub_F₀ : (arc i₀).openInterior ⊆ faceSet F₀ := by
      rw [faceSet_mk_eq_connectedComponentIn hmid_in]
      exact (arc i₀).isConnected_openInterior.isPreconnected.subset_connectedComponentIn
        (PlanarCurve.mem_openInterior_iff _ _ |>.mpr ⟨1 / 2, by norm_num, rfl⟩) hint_disj
    by_cases hreach : Relation.ReflTransGen (arcAdj G₀ arc) ((arc i₀).gamma 0) ((arc i₀).gamma 1)
    · -- **Case 2 (Cycle closed)**
      obtain ⟨P, hPne, hPG₀, hPnd, hPch, hPstart, hPend, hPstart_nd, hPno_u⟩ :=
        exists_simple_arcPath (arcReach_symm hreach) (arc i₀).start_ne_end.symm
      have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
      let L : List PlanarCurve := arc i₀ :: P.map (orientArc arc)
      have hLne : L ≠ [] := List.cons_ne_nil _ _
      have hLlen : L.length = P.length + 1 := by simp [L]
      have hLpos : (0 : ℝ) < (L.length : ℝ) := by rw [hLlen]; positivity
      have hLch : IsCurveChain L := by
        rw [isCurveChain_iff]
        intro k hk
        cases k with
        | zero => simpa [L] using (hPstart hPpos).symm
        | succ k' =>
          have hk' : k' + 1 < (P.map (orientArc arc)).length := by simpa [L] using hk
          simpa [L] using (isCurveChain_iff _).mp hPch k' hk'
      let Γ : ℝ → ℂ := concatCurve L
      have hΓ_ac : AbsolutelyContinuousOnInterval Γ 0 (L.length : ℝ) := ac_concatCurve hLch
      have hΓ_closed : Γ 0 = Γ (L.length : ℝ) := by
        dsimp only [Γ]
        rw [concatCurve_zero hLne, concatCurve_length hLch hLne]
        have hidx : L.length - 1 = (P.length - 1) + 1 := by omega
        have h1 : (L[L.length - 1]'(by omega)).gamma 1 =
            (orientArc arc (P[P.length - 1]'(by omega))).gamma 1 := by
          simp only [hidx, L, List.getElem_cons_succ, List.getElem_map]
        rw [h1, hPend (by omega)]; rfl
      have hL_start_nd : (L.map fun c ↦ c.gamma 0).Nodup := by
        simp only [L, List.map_cons, List.nodup_cons, List.map_map]
        refine ⟨fun hmem ↦ ?_, hPstart_nd⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
        exact hPno_u p hp hpeq
      have hL_disj : ∀ a (ha : a < L.length), ∀ b (hb : b < L.length), a ≠ b →
          Disjoint (L[a]'ha).openInterior (L[b]'hb).toSet := by
        intro a ha b hb hab
        cases a with
        | zero =>
          cases b with
          | zero => exact absurd rfl hab
          | succ b' =>
            have hb' : b' < P.length := by simpa [L] using hb
            simp only [L, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
              orientArc_toSet]
            have hmemG₀ := hPG₀ _ (List.getElem_mem hb')
            exact harr i₀ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hmemG₀)
              (fun h ↦ hi₀_not (h ▸ hmemG₀))
        | succ a' =>
          have ha' : a' < P.length := by simpa [L] using ha
          have hmemA := hPG₀ _ (List.getElem_mem ha')
          cases b with
          | zero =>
            simp only [L, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
              orientArc_openInterior]
            exact harr _ (Finset.mem_insert_of_mem hmemA) i₀ (Finset.mem_insert_self _ _)
              (fun h ↦ hi₀_not (h ▸ hmemA))
          | succ b' =>
            have hb' : b' < P.length := by simpa [L] using hb
            have hmemB := hPG₀ _ (List.getElem_mem hb')
            have hne_idx : (P[a']'ha').1 ≠ (P[b']'hb').1 := fun h ↦
              hab (congrArg Nat.succ ((List.Nodup.getElem_inj_iff hPnd).mp
                (show (P.map Prod.fst)[a']'(by simpa using ha') =
                  (P.map Prod.fst)[b']'(by simpa using hb') by simpa using h)))
            simp only [L, List.getElem_cons_succ, List.getElem_map, orientArc_openInterior,
              orientArc_toSet]
            exact harr _ (Finset.mem_insert_of_mem hmemA) _ (Finset.mem_insert_of_mem hmemB) hne_idx
      have hΓ_inj : Set.InjOn Γ (Set.Ico 0 (L.length : ℝ)) :=
        injOn_concatCurve hLch hL_start_nd hL_disj
      set C : Set ℂ := Γ '' uIcc 0 (L.length : ℝ)
      have hC_jordan : TauCeti.IsJordanCurve C :=
        hΓ_ac.isJordanCurve_image_uIcc hLpos hΓ_closed hΓ_inj
      set σ : ℤ := jordanSign Γ 0 (L.length : ℝ)
      have hσ : σ = 1 ∨ σ = -1 := hΓ_ac.jordanSign_eq_one_or_neg_one hLpos hΓ_closed hΓ_inj
      set P_set : Set ℂ := ⋃ c ∈ P.map (orientArc arc), c.toSet
      have hC_eq : C = (arc i₀).toSet ∪ P_set := by
        rw [show C = ⋃ c ∈ L, c.toSet from image_concatCurve hLch hLne]; simp [L, P_set]
      have hP_sub_K₀ : P_set ⊆ K₀ := by
        intro z hz
        obtain ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, hzc⟩ := hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        rw [orientArc_toSet] at hzc
        exact mem_unionObjects_iff.mpr ⟨p.1, hPG₀ p hp, hzc⟩
      have hC_sub_K₁ : C ⊆ K₁ := by
        rw [hC_eq, hK₁_union]
        exact Set.union_subset Set.subset_union_right (hP_sub_K₀.trans Set.subset_union_left)
      have hK₀_inter_C : K₀ ∩ C = P_set := by
        refine Set.Subset.antisymm ?_ (Set.subset_inter hP_sub_K₀ (hC_eq ▸ Set.subset_union_right))
        intro z ⟨hzK₀, hzC⟩
        rw [hC_eq] at hzC
        rcases hzC with hzi₀ | hzP
        · rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzi₀
          rcases hzi₀ with hint | hend
          · exact absurd hzK₀ (hint_disj hint)
          · rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hend :
              z = (arc i₀).gamma 0 ∨ z = (arc i₀).gamma 1) with rfl | rfl
            · refine Set.mem_iUnion₂.mpr ⟨orientArc arc (P[P.length - 1]'(by omega)),
                List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, ?_⟩
              rw [← hPend (by omega)]; exact PlanarCurve.end_mem_toSet _
            · refine Set.mem_iUnion₂.mpr ⟨orientArc arc (P[0]'hPpos),
                List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, ?_⟩
              rw [← hPstart hPpos]; exact PlanarCurve.start_mem_toSet _
        · exact hzP
      have hP_preconn : IsPreconnected P_set := by
        have himg : P_set = concatCurve (P.map (orientArc arc)) '' uIcc 0 (P.length : ℝ) := by
          have hPne' : P.map (orientArc arc) ≠ [] := by simp [hPne]
          simpa [P_set] using (image_concatCurve hPch hPne').symm
        rw [himg, Set.uIcc_of_le (Nat.cast_nonneg P.length)]
        have hcont :
            ContinuousOn (concatCurve (P.map (orientArc arc))) (Set.Icc 0 (P.length : ℝ)) := by
          have h := (ac_concatCurve hPch).continuousOn
          simpa [Set.uIcc_of_le (Nat.cast_nonneg P.length)] using h
        exact isPreconnected_Icc.image _ hcont
      have hjan : ∀ a b : ℂ, a ∈ K₁ᶜ → b ∈ K₁ᶜ →
          b ∈ connectedComponentIn K₀ᶜ a →
          ((a ∈ filledHull C) ↔ (b ∈ filledHull C)) →
          b ∈ connectedComponentIn K₁ᶜ a := by
        intro a b ha hb hab hside
        have haC : a ∉ C := fun h ↦ ha (hC_sub_K₁ h)
        have hbC : b ∉ C := fun h ↦ hb (hC_sub_K₁ h)
        have habC : b ∈ connectedComponentIn Cᶜ a := by
          by_cases haH : a ∈ filledHull C
          · exact hC_jordan.mem_connectedComponentIn_of_mem_filledHull_sdiff
              ⟨haH, haC⟩ ⟨hside.mp haH, hbC⟩
          · have hbH : b ∉ filledHull C := fun h ↦ haH (hside.mpr h)
            have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
              rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
            exact (TauCeti.isConnected_compl_filledHull hrank
              hC_jordan.isCompact.isBounded).isPreconnected.subset_connectedComponentIn haH
              (Set.compl_subset_compl.mpr subset_filledHull) hbH
        have hK₁_KC : K₁ = K₀ ∪ C := by
          refine Set.Subset.antisymm ?_ (Set.union_subset hsub_K hC_sub_K₁)
          rw [hK₁_union, hC_eq]
          exact Set.union_subset Set.subset_union_left
            (Set.subset_union_left.trans Set.subset_union_right)
        rw [hK₁_KC]
        exact TauCeti.janiszewski hK₀_comp.isClosed hC_jordan.isClosed
          hK₀_comp.isBounded hC_jordan.isCompact.isBounded
          (hK₀_inter_C ▸ hP_preconn) hab habC
      let inC : ConnectedComponents ↥K₁ᶜ → Bool :=
        Quotient.lift (fun x : ↥K₁ᶜ ↦ decide (x.1 ∈ filledHull C))
          (fun x y hxy ↦ by
            have hmk : ConnectedComponents.mk x = ConnectedComponents.mk y := Quotient.sound hxy
            have hmem : y.1 ∈ connectedComponentIn K₁ᶜ x.1 :=
              ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hmk.symm
            have hmemC : y.1 ∈ connectedComponentIn Cᶜ x.1 :=
              connectedComponentIn_mono x.1 (Set.compl_subset_compl.mpr hC_sub_K₁) hmem
            simp [mem_filledHull_iff_of_mem_connectedComponentIn hmemC])
      have hinC_mk : ∀ (x : ℂ) (hx : x ∈ K₁ᶜ),
          inC (ConnectedComponents.mk ⟨x, hx⟩) = decide (x ∈ filledHull C) := fun _ _ ↦ rfl
      have hinC_outer : inC (outerFace K₁ hK₁_comp) = false := by
        obtain ⟨z, hz⟩ := nonempty_compl_filledHull hK₁_comp.isBounded
        have hz₁ : z ∈ K₁ᶜ := fun h ↦ hz (subset_filledHull h)
        have hzC : z ∉ filledHull C := fun h ↦ hz (filledHull_mono hC_sub_K₁ h)
        have hf₁ : ConnectedComponents.mk (⟨z, hz₁⟩ : ↥K₁ᶜ) = outerFace K₁ hK₁_comp :=
          not_not.mp ((isEnclosed_iff_ne_outerFace hK₁_comp hz₁).not.mp
            (fun h ↦ hz h.mem_filledHull))
        rw [← hf₁, hinC_mk, decide_eq_false hzC]
      have hpair_inj : Function.Injective (fun f : ConnectedComponents ↥K₁ᶜ ↦ (proj f, inC f)) := by
        intro f₁ f₂ heq
        obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep f₁
        obtain ⟨⟨b, hb⟩, rfl⟩ := Quotient.exists_rep f₂
        have hp : ConnectedComponents.mk (⟨a, hcompl_sub ha⟩ : ↥K₀ᶜ) =
            ConnectedComponents.mk ⟨b, hcompl_sub hb⟩ := congrArg Prod.fst heq
        have hi : decide (a ∈ filledHull C) = decide (b ∈ filledHull C) := congrArg Prod.snd heq
        have hab₀ : b ∈ connectedComponentIn K₀ᶜ a :=
          ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hp.symm
        have hside : a ∈ filledHull C ↔ b ∈ filledHull C := by simpa [decide_eq_decide] using hi
        exact (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr
          (hjan a b ha hb hab₀ hside)).symm
      have hfin₁ : Finite (ConnectedComponents ↥K₁ᶜ) := Finite.of_injective _ hpair_inj
      obtain ⟨tStar, htStar, vStar, hvStar, hdStar⟩ := (arc i₀).exists_regular_pt
      have hevStar := eventually_normal_side_of_mem_chain hLch hΓ_closed hΓ_inj (dir := true)
        (j := 0) (by simp [L]) (by simp [L]) htStar hvStar hdStar
      have hF₀_open : IsOpen (faceSet F₀) := isOpen_faceSet hK₀_comp.isClosed F₀
      have hpt_F₀ : (arc i₀).gamma tStar ∈ faceSet F₀ :=
        hint_sub_F₀ ((arc i₀).mem_openInterior htStar)
      have hev_F₀ := eventually_normal_mem_open hF₀_open (v := vStar) hpt_F₀
      obtain ⟨hStar, ⟨h1, h2, h3, h4⟩, hLF₀, hRF₀⟩ := (hevStar.and hev_F₀).exists
      have hσ_def : jordanSign (concatCurve L) 0 (L.length : ℝ) = σ := rfl
      have hC_def : concatCurve L '' uIcc 0 (L.length : ℝ) = C := rfl
      have hF_in_out_ex : ∃ F_in F_out : ConnectedComponents ↥K₁ᶜ,
          proj F_in = F₀ ∧ proj F_out = F₀ ∧ inC F_in = true ∧ inC F_out = false := by
        rcases hσ with hσ1 | hσn1
        · have hL_in : (arc i₀).gamma tStar + hStar • (Complex.I * vStar) ∈ filledHull C \ C :=
            h1.mpr (by simp [hσ_def, hσ1])
          have hR_out : (arc i₀).gamma tStar - hStar • (Complex.I * vStar) ∉ filledHull C :=
            h4.mpr (by simp [hσ_def, hσ1])
          have hLK₁ : (arc i₀).gamma tStar + hStar • (Complex.I * vStar) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl F₀ hLF₀ hm
            · exact hL_in.2 (hC_eq ▸ Or.inl hm)
          have hRK₁ : (arc i₀).gamma tStar - hStar • (Complex.I * vStar) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl F₀ hRF₀ hm
            · exact hR_out (subset_filledHull (hC_eq ▸ Or.inl hm))
          exact ⟨ConnectedComponents.mk ⟨_, hLK₁⟩, ConnectedComponents.mk ⟨_, hRK₁⟩,
            (mem_faceSet_iff.mp hLF₀).2, (mem_faceSet_iff.mp hRF₀).2,
            by rw [hinC_mk, decide_eq_true hL_in.1], by rw [hinC_mk, decide_eq_false hR_out]⟩
        · have hR_in : (arc i₀).gamma tStar - hStar • (Complex.I * vStar) ∈ filledHull C \ C :=
            h2.mpr (by simp [hσ_def, hσn1])
          have hL_out : (arc i₀).gamma tStar + hStar • (Complex.I * vStar) ∉ filledHull C :=
            h3.mpr (by simp [hσ_def, hσn1])
          have hRK₁ : (arc i₀).gamma tStar - hStar • (Complex.I * vStar) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl F₀ hRF₀ hm
            · exact hR_in.2 (hC_eq ▸ Or.inl hm)
          have hLK₁ : (arc i₀).gamma tStar + hStar • (Complex.I * vStar) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl F₀ hLF₀ hm
            · exact hL_out (subset_filledHull (hC_eq ▸ Or.inl hm))
          exact ⟨ConnectedComponents.mk ⟨_, hRK₁⟩, ConnectedComponents.mk ⟨_, hLK₁⟩,
            (mem_faceSet_iff.mp hRF₀).2, (mem_faceSet_iff.mp hLF₀).2,
            by rw [hinC_mk, decide_eq_true hR_in.1], by rw [hinC_mk, decide_eq_false hL_out]⟩
      obtain ⟨F_in, F_out, hFin_proj, hFout_proj, hFin_inC, hFout_inC⟩ := hF_in_out_ex
      have hnonF₀_inK₁ : ∀ f : ConnectedComponents ↥K₀ᶜ, f ≠ F₀ → faceSet f ⊆ K₁ᶜ := by
        intro f hf z hzf hzK₁
        rw [hK₁_union] at hzK₁
        rcases hzK₁ with hzK₀ | hzi₀
        · exact faceSet_subset_compl f hzf hzK₀
        · rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzi₀
          rcases hzi₀ with hint | hend
          · exact hf ((mem_faceSet_iff.mp hzf).2.symm.trans
              (mem_faceSet_iff.mp (hint_sub_F₀ hint)).2)
          · have hzP : z ∈ P_set := by
              rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hend :
                z = (arc i₀).gamma 0 ∨ z = (arc i₀).gamma 1) with rfl | rfl
              · refine Set.mem_iUnion₂.mpr ⟨orientArc arc (P[P.length - 1]'(by omega)),
                  List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, ?_⟩
                rw [← hPend (by omega)]; exact PlanarCurve.end_mem_toSet _
              · refine Set.mem_iUnion₂.mpr ⟨orientArc arc (P[0]'hPpos),
                  List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, ?_⟩
                rw [← hPstart hPpos]; exact PlanarCurve.start_mem_toSet _
            exact faceSet_subset_compl f hzf (hP_sub_K₀ hzP)
      have hlift_ex : ∀ f : ConnectedComponents ↥K₀ᶜ, f ≠ F₀ →
          ∃ g : ConnectedComponents ↥K₁ᶜ, proj g = f ∧ faceSet f = faceSet g := by
        intro f hf
        obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.exists_rep f
        have hz₁ : z ∈ K₁ᶜ := hnonF₀_inK₁ _ hf (mem_faceSet_iff.mpr ⟨hz, rfl⟩)
        refine ⟨ConnectedComponents.mk ⟨z, hz₁⟩, rfl, ?_⟩
        ext w
        constructor
        · intro hw
          obtain ⟨hw₀, hwf⟩ := mem_faceSet_iff.mp hw
          have hw₁ : w ∈ K₁ᶜ := hnonF₀_inK₁ _ hf hw
          refine mem_faceSet_iff.mpr ⟨hw₁, hpair_inj (Prod.ext hwf ?_)⟩
          dsimp only
          rw [hinC_mk, hinC_mk]
          have hconn_f : IsConnected (faceSet (ConnectedComponents.mk (⟨z, hz⟩ : ↥K₀ᶜ))) := by
            rw [faceSet_mk_eq_connectedComponentIn hz]
            exact isConnected_connectedComponentIn_iff.mpr hz
          have hwC : w ∈ connectedComponentIn Cᶜ z :=
            hconn_f.isPreconnected.subset_connectedComponentIn (mem_faceSet_iff.mpr ⟨hz, rfl⟩)
              ((hnonF₀_inK₁ _ hf).trans (Set.compl_subset_compl.mpr hC_sub_K₁)) hw
          simp only [decide_eq_decide]
          exact mem_filledHull_iff_of_mem_connectedComponentIn hwC
        · intro hw
          obtain ⟨hw₁, hwg⟩ := mem_faceSet_iff.mp hw
          refine mem_faceSet_iff.mpr ⟨hcompl_sub hw₁, ?_⟩
          change ConnectedComponents.mk (⟨w, hcompl_sub hw₁⟩ : ↥K₀ᶜ) =
            ConnectedComponents.mk (⟨z, hz⟩ : ↥K₀ᶜ)
          simpa only [hproj_mk] using congrArg proj hwg
      let liftFace (f₀ : ConnectedComponents ↥K₀ᶜ) (b : Bool) : ConnectedComponents ↥K₁ᶜ :=
        if hf : f₀ = F₀ then (if b then F_in else F_out) else Classical.choose (hlift_ex f₀ hf)
      have hliftFace_proj : ∀ f₀ b, proj (liftFace f₀ b) = f₀ := by
        intro f₀ b; dsimp only [liftFace]
        split_ifs with hf hb
        · rw [hf, hFin_proj]
        · rw [hf, hFout_proj]
        · exact (Classical.choose_spec (hlift_ex f₀ hf)).1
      let sideOf (i : ι) (isLeft : Bool) : Bool :=
        if i = i₀ then if isLeft then decide (σ = 1) else decide (σ = -1)
        else if hP : ∃ k : Fin P.length, (P[k.1]'k.2).1 = i then
          if (P[(Classical.choose hP).1]'(Classical.choose hP).2).2 then
            if isLeft then decide (σ = 1) else decide (σ = -1)
          else if isLeft then decide (σ = -1) else decide (σ = 1)
        else decide ((arc i).gamma (1 / 2) ∈ filledHull C)
      let leftF₁ : ι → ConnectedComponents ↥K₁ᶜ := fun i ↦
        if i = i₀ then liftFace F₀ (sideOf i true) else liftFace (leftF₀ i) (sideOf i true)
      let rightF₁ : ι → ConnectedComponents ↥K₁ᶜ := fun i ↦
        if i = i₀ then liftFace F₀ (sideOf i false) else liftFace (rightF₀ i) (sideOf i false)
      have hmem_lift : ∀ (f₀ : ConnectedComponents ↥K₀ᶜ) (b : Bool) (z : ℂ) (hz₁ : z ∈ K₁ᶜ),
          z ∈ faceSet f₀ → (f₀ = F₀ → decide (z ∈ filledHull C) = b) →
          z ∈ faceSet (liftFace f₀ b) := by
        intro f₀ b z hz₁ hzf hdec
        by_cases hf : f₀ = F₀
        · subst hf
          refine mem_faceSet_iff.mpr ⟨hz₁, hpair_inj (Prod.ext ?_ ?_)⟩
          · dsimp only; rw [hproj_mk, hliftFace_proj]; exact (mem_faceSet_iff.mp hzf).2
          · dsimp only; rw [hinC_mk, hdec rfl]
            dsimp only [liftFace]; simp only [↓reduceDIte]
            cases b <;> simp [hFin_inC, hFout_inC]
        · dsimp only [liftFace]
          rw [dite_eq_right hf, ← (Classical.choose_spec (hlift_ex f₀ hf)).2]
          exact hzf
      -- Unified regular-point proof using `eventually_normal_side_of_mem_chain`!
      have hreg₁ : ∀ i ∈ insert i₀ G₀, ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℂ, v ≠ 0 →
          HasDerivAt (arc i).gamma v t₀ →
          ∀ᶠ h : ℝ in 𝓝[>] 0,
            (arc i).gamma t₀ + h • (Complex.I * v) ∈ faceSet (leftF₁ i) ∧
            (arc i).gamma t₀ - h • (Complex.I * v) ∈ faceSet (rightF₁ i) := by
        intro i hi t₀ ht₀ v hv hd
        by_cases hii₀ : i = i₀
        · subst i
          have hev := eventually_normal_side_of_mem_chain hLch hΓ_closed hΓ_inj (dir := true)
            (j := 0) (by simp [L]) (by simp [L]) ht₀ hv hd
          have hpt : (arc i₀).gamma t₀ ∈ faceSet F₀ :=
            hint_sub_F₀ ((arc i₀).mem_openInterior ht₀)
          have hev_F₀' := eventually_normal_mem_open hF₀_open (v := v) hpt
          filter_upwards [hev, hev_F₀'] with h ⟨h1, h2, h3, h4⟩ ⟨hLF₀, hRF₀⟩
          simp only [leftF₁, rightF₁, ↓reduceIte]
          have hsideL : sideOf i₀ true = decide (σ = 1) := by simp [sideOf]
          have hsideR : sideOf i₀ false = !decide (σ = 1) := by
            rcases hσ with hσ1 | hσn1
            · simp [sideOf, hσ1]
            · simp [sideOf, hσn1]
          rw [hsideL, hsideR]
          simp only [hσ_def, hC_def] at h1 h2 h3 h4
          cases hdec : decide (σ = 1)
          · have hLout := h3.mpr hdec; have hRin := h2.mpr hdec
            have hLK₁ : (arc i₀).gamma t₀ + h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl F₀ hLF₀ hm
              · exact hLout (subset_filledHull (hC_eq ▸ Or.inl hm))
            have hRK₁ : (arc i₀).gamma t₀ - h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl F₀ hRF₀ hm
              · exact hRin.2 (hC_eq ▸ Or.inl hm)
            exact ⟨hmem_lift F₀ false _ hLK₁ hLF₀ (fun _ ↦ decide_eq_false hLout),
              hmem_lift F₀ true _ hRK₁ hRF₀ (fun _ ↦ decide_eq_true hRin.1)⟩
          · have hLin := h1.mpr hdec; have hRout := h4.mpr hdec
            have hLK₁ : (arc i₀).gamma t₀ + h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl F₀ hLF₀ hm
              · exact hLin.2 (hC_eq ▸ Or.inl hm)
            have hRK₁ : (arc i₀).gamma t₀ - h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl F₀ hRF₀ hm
              · exact hRout (subset_filledHull (hC_eq ▸ Or.inl hm))
            exact ⟨hmem_lift F₀ true _ hLK₁ hLF₀ (fun _ ↦ decide_eq_true hLin.1),
              hmem_lift F₀ false _ hRK₁ hRF₀ (fun _ ↦ decide_eq_false hRout)⟩
        · have hiG₀ : i ∈ G₀ := (Finset.mem_insert.mp hi).resolve_left hii₀
          have hev₀ := hreg₀ i hiG₀ t₀ ht₀ v hv hd
          have hnot_i₀ : (arc i).gamma t₀ ∉ (arc i₀).toSet :=
            Set.disjoint_left.mp (harr i hi i₀ (Finset.mem_insert_self _ _) hii₀)
              ((arc i).mem_openInterior ht₀)
          have hev_noti₀ := eventually_normal_mem_open
            (arc i₀).isCompact_toSet.isClosed.isOpen_compl (v := v) hnot_i₀
          by_cases hP : ∃ k : Fin P.length, (P[k.1]'k.2).1 = i
          · set k := Classical.choose hP
            have hk_eq : (P[k.1]'k.2).1 = i := Classical.choose_spec hP
            have hkL : k.1 + 1 < L.length := by rw [hLlen]; omega
            have hLk : L[k.1 + 1]'hkL = if (P[k.1]'k.2).2 then arc i else (arc i).reverse := by
              simp [L, orientArc, hk_eq]
            have hev := eventually_normal_side_of_mem_chain hLch hΓ_closed hΓ_inj hkL hLk ht₀ hv hd
            filter_upwards [hev₀, hev_noti₀, hev] with h ⟨hLF₀, hRF₀⟩ ⟨hLni₀, hRni₀⟩
              ⟨h1, h2, h3, h4⟩
            simp only [hσ_def, hC_def] at h1 h2 h3 h4
            have hLK₁ : (arc i).gamma t₀ + h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl _ hLF₀ hm
              · exact hLni₀ hm
            have hRK₁ : (arc i).gamma t₀ - h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl _ hRF₀ hm
              · exact hRni₀ hm
            set leftIn : Bool := if (P[k.1]'k.2).2 then decide (σ = 1) else decide (σ = -1)
            have hsideL : sideOf i true = leftIn := by simp [sideOf, hii₀, hP, k, leftIn]
            have hsideR : sideOf i false = !leftIn := by
              simp only [sideOf, hii₀, ↓reduceIte, hP, ↓reduceDIte, leftIn]
              cases (P[k.1]'k.2).2 <;> rcases hσ with hσ1 | hσn1
              · simp [hσ1]
              · simp [hσn1]
              · simp [hσ1]
              · simp [hσn1]
            simp only [leftF₁, rightF₁, hii₀, ↓reduceIte, hsideL, hsideR]
            cases hli : leftIn
            · exact ⟨hmem_lift (leftF₀ i) false _ hLK₁ hLF₀ (fun _ ↦ decide_eq_false (h3.mpr hli)),
                hmem_lift (rightF₀ i) true _ hRK₁ hRF₀ (fun _ ↦ decide_eq_true (h2.mpr hli).1)⟩
            · exact ⟨hmem_lift (leftF₀ i) true _ hLK₁ hLF₀ (fun _ ↦ decide_eq_true (h1.mpr hli).1),
                hmem_lift (rightF₀ i) false _ hRK₁ hRF₀ (fun _ ↦ decide_eq_false (h4.mpr hli))⟩
          · have hint_C : (arc i).openInterior ⊆ Cᶜ := by
              intro z hz hzC
              rw [hC_eq] at hzC
              rcases hzC with hzi₀ | hzP
              · exact Set.disjoint_left.mp (harr i hi i₀ (Finset.mem_insert_self _ _) hii₀) hz hzi₀
              · obtain ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, hzc⟩ := hzP
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
                rw [orientArc_toSet] at hzc
                obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
                have hne : i ≠ (P[r]'hr).1 := fun h ↦ hP ⟨⟨r, hr⟩, h.symm⟩
                exact Set.disjoint_left.mp
                  (harr i hi _ (Finset.mem_insert_of_mem (hPG₀ _ (List.getElem_mem hr))) hne) hz hzc
            have hsame_C : ((arc i).gamma t₀ ∈ filledHull C) ↔
                ((arc i).gamma (1 / 2) ∈ filledHull C) :=
              mem_filledHull_iff_of_mem_connectedComponentIn
                ((arc i).isConnected_openInterior.isPreconnected.subset_connectedComponentIn
                  ((arc i).mem_openInterior (by norm_num)) hint_C ((arc i).mem_openInterior ht₀))
            have hpt_notC : (arc i).gamma t₀ ∉ C := hint_C ((arc i).mem_openInterior ht₀)
            have hcomp_open : IsOpen (connectedComponentIn Cᶜ ((arc i).gamma t₀)) :=
              hC_jordan.isClosed.isOpen_compl.connectedComponentIn
            have hev_C := eventually_normal_mem_open hcomp_open (v := v)
              (mem_connectedComponentIn hpt_notC)
            filter_upwards [hev₀, hev_noti₀, hev_C] with h ⟨hLF₀, hRF₀⟩ ⟨hLni₀, hRni₀⟩ ⟨hLC, hRC⟩
            have hLK₁ : (arc i).gamma t₀ + h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl _ hLF₀ hm
              · exact hLni₀ hm
            have hRK₁ : (arc i).gamma t₀ - h • (Complex.I * v) ∈ K₁ᶜ := by
              rw [hK₁_union]; rintro (hm | hm)
              · exact faceSet_subset_compl _ hRF₀ hm
              · exact hRni₀ hm
            simp only [leftF₁, rightF₁, hii₀, ↓reduceIte, sideOf, hP, ↓reduceDIte]
            refine ⟨hmem_lift (leftF₀ i) _ _ hLK₁ hLF₀ (fun _ ↦ ?_),
              hmem_lift (rightF₀ i) _ _ hRK₁ hRF₀ (fun _ ↦ ?_)⟩
            · simp only [decide_eq_decide]
              exact (mem_filledHull_iff_of_mem_connectedComponentIn hLC).trans hsame_C
            · simp only [decide_eq_decide]
              exact (mem_filledHull_iff_of_mem_connectedComponentIn hRC).trans hsame_C
      refine ⟨hfin₁, leftF₁, rightF₁, hreg₁, fun χ₁ hχ₁_out ↦ ?_⟩
      let k : ℤ := χ₁ F_in - χ₁ F_out
      let indC (g : ConnectedComponents ↥K₁ᶜ) : ℤ := if inC g then 1 else 0
      let χ₀ : ConnectedComponents ↥K₀ᶜ → ℤ := fun f ↦
        if hf : f = F₀ then χ₁ F_out
        else χ₁ (Classical.choose (hlift_ex f hf)) - k * indC (Classical.choose (hlift_ex f hf))
      have hχ₁_decomp : ∀ g : ConnectedComponents ↥K₁ᶜ, χ₁ g = χ₀ (proj g) + k * indC g := by
        intro g
        by_cases hpg : proj g = F₀
        · have hg_eq : g = if inC g then F_in else F_out := by
            apply hpair_inj
            cases hin : inC g <;> simp [hpg, hFin_proj, hFout_proj, hFin_inC, hFout_inC, hin]
          dsimp only [χ₀, indC]
          rw [hpg, dite_eq_left rfl]
          cases hin : inC g <;> (rw [hin] at hg_eq; simp [hg_eq, k])
        · have hg_eq : g = Classical.choose (hlift_ex (proj g) hpg) := by
            have hspec := Classical.choose_spec (hlift_ex (proj g) hpg)
            obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.exists_rep g
            have hz_in : z ∈ faceSet (proj ⟦⟨z, hz⟩⟧) := by
              change z ∈ faceSet (proj (ConnectedComponents.mk ⟨z, hz⟩))
              rw [hproj_mk]; exact mem_faceSet_iff.mpr ⟨hcompl_sub hz, rfl⟩
            rw [hspec.2] at hz_in
            exact (mem_faceSet_iff.mp hz_in).2
          dsimp only [χ₀]
          rw [dite_eq_right hpg, ← hg_eq]; ring
      have hχ₀_out : χ₀ (outerFace K₀ hK₀_comp) = 0 := by
        have h1 := hχ₁_decomp (outerFace K₁ hK₁_comp)
        rw [hproj_outer, hχ₁_out, show indC (outerFace K₁ hK₁_comp) = 0 by
          simp [indC, hinC_outer]] at h1
        linarith
      let cΓ : ι → ℤ := fun i ↦
        if i = i₀ then σ
        else if hP : ∃ r : Fin P.length, (P[r.1]'r.2).1 = i then
          if (P[(Classical.choose hP).1]'(Classical.choose hP).2).2 then σ else -σ
        else 0
      have hc_eq : ∀ i ∈ insert i₀ G₀,
          χ₁ (leftF₁ i) - χ₁ (rightF₁ i) =
            (if i = i₀ then 0 else χ₀ (leftF₀ i) - χ₀ (rightF₀ i)) + k * cΓ i := by
        intro i hi
        rw [hχ₁_decomp (leftF₁ i), hχ₁_decomp (rightF₁ i)]
        have hprojL : proj (leftF₁ i) = if i = i₀ then F₀ else leftF₀ i := by
          dsimp only [leftF₁]; split_ifs <;> exact hliftFace_proj _ _
        have hprojR : proj (rightF₁ i) = if i = i₀ then F₀ else rightF₀ i := by
          dsimp only [rightF₁]; split_ifs <;> exact hliftFace_proj _ _
        rw [hprojL, hprojR]
        have hind_diff : indC (leftF₁ i) - indC (rightF₁ i) = cΓ i := by
          obtain ⟨t₀, ht₀, v, hv, hd⟩ := (arc i).exists_regular_pt
          have hreg_i := hreg₁ i hi t₀ ht₀ v hv hd
          by_cases hii₀ : i = i₀
          · subst i
            simp only [leftF₁, rightF₁, ↓reduceIte, cΓ, liftFace, ↓reduceDIte, sideOf, indC]
            rcases hσ with hσ1 | hσn1
            · simp [hσ1, hFin_inC, hFout_inC]
            · simp [hσn1, hFin_inC, hFout_inC]
          · by_cases hP : ∃ r : Fin P.length, (P[r.1]'r.2).1 = i
            · set r := Classical.choose hP
              have hr_eq : (P[r.1]'r.2).1 = i := Classical.choose_spec hP
              have hrL : r.1 + 1 < L.length := by rw [hLlen]; omega
              have hLr : L[r.1 + 1]'hrL = if (P[r.1]'r.2).2 then arc i else (arc i).reverse := by
                simp [L, orientArc, hr_eq]
              have hev :=
                eventually_normal_side_of_mem_chain hLch hΓ_closed hΓ_inj hrL hLr ht₀ hv hd
              obtain ⟨h, ⟨hLF, hRF⟩, h1, h2, h3, h4⟩ := (hreg_i.and hev).exists
              simp only [hσ_def, hC_def] at h1 h2 h3 h4
              have hL_eq := (mem_faceSet_iff.mp hLF).2
              have hR_eq := (mem_faceSet_iff.mp hRF).2
              simp only [cΓ, hii₀, ↓reduceIte, hP, ↓reduceDIte, indC]
              cases hdir : (P[r.1]'r.2).2 <;> rcases hσ with hσ1 | hσn1
              · have hLout := h3.mpr (by simp [hdir, hσ1])
                have hRin := h2.mpr (by simp [hdir, hσ1])
                rw [← hL_eq, ← hR_eq, hinC_mk, hinC_mk,
                  decide_eq_false hLout, decide_eq_true hRin.1]
                simp [hσ1]
              · have hLin := h1.mpr (by simp [hdir, hσn1])
                have hRout := h4.mpr (by simp [hdir, hσn1])
                rw [← hL_eq, ← hR_eq, hinC_mk, hinC_mk,
                  decide_eq_true hLin.1, decide_eq_false hRout]
                simp [hσn1]
              · have hLin := h1.mpr (by simp [hdir, hσ1])
                have hRout := h4.mpr (by simp [hdir, hσ1])
                rw [← hL_eq, ← hR_eq, hinC_mk, hinC_mk,
                  decide_eq_true hLin.1, decide_eq_false hRout]
                simp [hσ1]
              · have hLout := h3.mpr (by simp [hdir, hσn1])
                have hRin := h2.mpr (by simp [hdir, hσn1])
                rw [← hL_eq, ← hR_eq, hinC_mk, hinC_mk,
                  decide_eq_false hLout, decide_eq_true hRin.1]
                simp [hσn1]
            · have hpt_notC : (arc i).gamma t₀ ∉ C := by
                intro hzC; rw [hC_eq] at hzC
                rcases hzC with hzi₀ | hzP
                · exact Set.disjoint_left.mp (harr i hi i₀ (Finset.mem_insert_self _ _) hii₀)
                    ((arc i).mem_openInterior ht₀) hzi₀
                · obtain ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, hzc⟩ := hzP
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
                  rw [orientArc_toSet] at hzc
                  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
                  exact Set.disjoint_left.mp
                    (harr i hi _ (Finset.mem_insert_of_mem (hPG₀ _ (List.getElem_mem hr)))
                      (fun h ↦ hP ⟨⟨r, hr⟩, h.symm⟩)) ((arc i).mem_openInterior ht₀) hzc
              have hcomp_open : IsOpen (connectedComponentIn Cᶜ ((arc i).gamma t₀)) :=
                hC_jordan.isClosed.isOpen_compl.connectedComponentIn
              have hev_C := eventually_normal_mem_open hcomp_open (v := v)
                (mem_connectedComponentIn hpt_notC)
              obtain ⟨h, ⟨hLF, hRF⟩, hLC, hRC⟩ := (hreg_i.and hev_C).exists
              have heq_inC : inC (leftF₁ i) = inC (rightF₁ i) := by
                rw [← (mem_faceSet_iff.mp hLF).2, ← (mem_faceSet_iff.mp hRF).2, hinC_mk, hinC_mk]
                simp only [decide_eq_decide]
                exact (mem_filledHull_iff_of_mem_connectedComponentIn hLC).trans
                  (mem_filledHull_iff_of_mem_connectedComponentIn hRC).symm
              simp [cΓ, hii₀, hP, indC, heq_inC]
        split_ifs with hii₀
        · rw [← hind_diff]; ring
        · rw [← hind_diff]; ring
      have hcΓ_sum_G₀ : ∀ {M : Type} [AddCommMonoid M] (f : ι → ℤ → M),
          (∀ i, f i 0 = 0) →
          ∑ i ∈ G₀, f i (cΓ i) =
            ∑ r : Fin P.length,
              f (P[r.1]'r.2).1 (if (P[r.1]'r.2).2 then σ else -σ) := by
        intro M _ f hf0
        let S_P : Finset ι := (P.map Prod.fst).toFinset
        have hS_sub : S_P ⊆ G₀ := fun i hi ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi); exact hPG₀ p hp
        rw [← Finset.sum_subset hS_sub]
        · refine (Finset.sum_bij (fun (r : Fin P.length) _ ↦ (P[r.1]'r.2).1) ?_ ?_ ?_ ?_).symm
          · intro r _
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨P[r.1]'r.2, List.getElem_mem r.2, rfl⟩)
          · intro r₁ _ r₂ _ heq
            exact Fin.ext ((List.Nodup.getElem_inj_iff hPnd).mp
              (show (P.map Prod.fst)[r₁.1]'(by simp) =
                (P.map Prod.fst)[r₂.1]'(by simp) by simpa using heq))
          · intro i hi
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
            exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
          · intro r _
            have hne_i₀ : (P[r.1]'r.2).1 ≠ i₀ := fun h ↦
              hi₀_not (h ▸ hPG₀ _ (List.getElem_mem r.2))
            have hEx : ∃ r' : Fin P.length, (P[r'.1]'r'.2).1 = (P[r.1]'r.2).1 := ⟨r, rfl⟩
            let r' := Classical.choose hEx
            have hch_eq : Classical.choose hEx = r := Fin.ext ((List.Nodup.getElem_inj_iff hPnd).mp
              (show (P.map Prod.fst)[r'.1]'(by simp) =
                (P.map Prod.fst)[r.1]'(by simp) by
                  simpa [r'] using Classical.choose_spec hEx))
            simp only [cΓ, hne_i₀, ↓reduceIte, hEx, ↓reduceDIte, hch_eq]
        · intro i hi hnot
          have hne_i₀ : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ hi)
          have hnoP : ¬ ∃ r : Fin P.length, (P[r.1]'r.2).1 = i := by
            rintro ⟨r, rfl⟩
            exact hnot (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem r.2, rfl⟩))
          simp [cΓ, hne_i₀, hnoP, hf0]
      have hcΓ_div : ∀ v : ℂ, ∑ i ∈ insert i₀ G₀,
          ((if (arc i).gamma 0 = v then cΓ i else 0) -
           (if (arc i).gamma 1 = v then cΓ i else 0)) = 0 := by
        intro v
        have hstep_sum : ∀ p : ι × Bool,
            ((if (arc p.1).gamma 0 = v then (if p.2 then σ else -σ) else 0) -
             (if (arc p.1).gamma 1 = v then (if p.2 then σ else -σ) else 0)) =
            σ * ((if (orientArc arc p).gamma 0 = v then (1 : ℤ) else 0) -
                 (if (orientArc arc p).gamma 1 = v then 1 else 0)) := by
          intro ⟨i, b⟩; cases b <;> simp [orientArc] <;> split_ifs <;> ring
        have hsum_G₀ : ∑ i ∈ G₀,
            ((if (arc i).gamma 0 = v then cΓ i else 0) -
             (if (arc i).gamma 1 = v then cΓ i else 0)) =
            ∑ r : Fin P.length,
              σ * ((if (orientArc arc (P[r.1]'r.2)).gamma 0 = v then (1 : ℤ) else 0) -
                   (if (orientArc arc (P[r.1]'r.2)).gamma 1 = v then 1 else 0)) := by
          have h := hcΓ_sum_G₀ (f := fun i a ↦ (if (arc i).gamma 0 = v then a else 0) -
            (if (arc i).gamma 1 = v then a else 0)) (fun _ ↦ by simp)
          rw [h]
          exact Finset.sum_congr rfl fun r _ ↦ hstep_sum (P[r.1]'r.2)
        rw [Finset.sum_insert hi₀_not, hsum_G₀]
        have hcomb :
            ((if (arc i₀).gamma 0 = v then cΓ i₀ else 0) -
             (if (arc i₀).gamma 1 = v then cΓ i₀ else 0)) +
            ∑ r : Fin P.length,
              σ * ((if (orientArc arc (P[r.1]'r.2)).gamma 0 = v then (1 : ℤ) else 0) -
                   (if (orientArc arc (P[r.1]'r.2)).gamma 1 = v then 1 else 0)) =
            σ * ∑ j : Fin (P.length + 1),
              ((if (L[j.1]'(by rw [hLlen]; exact j.2)).gamma 0 = v then (1 : ℤ) else 0) -
               (if (L[j.1]'(by rw [hLlen]; exact j.2)).gamma 1 = v then 1 else 0)) := by
          rw [Finset.mul_sum, Fin.sum_univ_succ]
          congr 1
          · by_cases h0 : (arc i₀).gamma 0 = v <;> by_cases h1 : (arc i₀).gamma 1 = v <;>
              simp [cΓ, L, h0, h1]
          · refine Finset.sum_congr rfl fun r _ ↦ by simp [L]
        rw [hcomb]
        suffices htel : ∑ j : Fin (P.length + 1),
            ((if (L[j.1]'(by rw [hLlen]; exact j.2)).gamma 0 = v then (1 : ℤ) else 0) -
             (if (L[j.1]'(by rw [hLlen]; exact j.2)).gamma 1 = v then 1 else 0)) = 0 by
          rw [htel, mul_zero]
        rw [Finset.sum_sub_distrib, sub_eq_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hch_r := (isCurveChain_iff _).mp hLch r.1 (by rw [hLlen]; omega)
          simp only [Fin.val_succ, Fin.val_castSucc, hch_r]
        · have hcl : (L[0]'(by omega)).gamma 0 = (L[P.length]'(by omega)).gamma 1 := by
            have h1 := hΓ_closed
            dsimp only [Γ] at h1
            rw [concatCurve_zero hLne, concatCurve_length hLch hLne] at h1
            have hpl : L.length - 1 = P.length := by omega
            simpa only [hpl] using h1
          simp only [Fin.val_zero, Fin.val_last, hcl]
      have hcΓ_wind : ∀ z : ℂ, ∀ hz : z ∈ K₁ᶜ,
          ∑ i ∈ insert i₀ G₀, (cΓ i : ℂ) * windingNumber (arc i).gamma 0 1 z =
            (indC (ConnectedComponents.mk ⟨z, hz⟩) : ℂ) := by
        intro z hz
        have hzC : z ∉ C := fun h ↦ hz (hC_sub_K₁ h)
        have hL_avoid : ∀ c ∈ L, z ∉ c.toSet := fun c hc hzc ↦ by
          dsimp only [C, Γ] at hzC
          rw [image_concatCurve hLch hLne] at hzC
          exact hzC (Set.mem_iUnion₂.mpr ⟨c, hc, hzc⟩)
        have hsum_G₀ : ∑ i ∈ G₀, (cΓ i : ℂ) * windingNumber (arc i).gamma 0 1 z =
            ∑ r : Fin P.length,
              (σ : ℂ) * windingNumber (orientArc arc (P[r.1]'r.2)).gamma 0 1 z := by
          have h := hcΓ_sum_G₀ (f := fun i a ↦ (a : ℂ) * windingNumber (arc i).gamma 0 1 z)
            (fun _ ↦ by simp)
          rw [h]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hz_r : z ∉ (arc (P[r.1]'r.2).1).toSet := fun h ↦
            hz (mem_unionObjects_iff.mpr
              ⟨_, Finset.mem_insert_of_mem (hPG₀ _ (List.getElem_mem r.2)), h⟩)
          cases hb : (P[r.1]'r.2).2
          · simp only [orientArc, hb, Bool.false_eq_true, ↓reduceIte,
              PlanarCurve.windingNumber_reverse _ hz_r, Int.cast_neg]; ring
          · simp [orientArc, hb]
        rw [Finset.sum_insert hi₀_not, hsum_G₀, show cΓ i₀ = σ by simp [cΓ]]
        have hlist_sum :
            (σ : ℂ) * windingNumber (arc i₀).gamma 0 1 z +
              ∑ r : Fin P.length,
                (σ : ℂ) * windingNumber (orientArc arc (P[r.1]'r.2)).gamma 0 1 z =
            (σ : ℂ) * (L.map fun c ↦ windingNumber c.gamma 0 1 z).sum := by
          rw [← Finset.mul_sum, ← mul_add]; congr 1
          simp only [L, List.map_cons, List.sum_cons]; congr 1
          rw [← Fin.sum_univ_getElem
            (l := (P.map (orientArc arc)).map fun c ↦ windingNumber c.gamma 0 1 z)]
          let e : Fin P.length ≃
              Fin ((P.map (orientArc arc)).map fun c ↦ windingNumber c.gamma 0 1 z).length :=
            finCongr (by simp)
          rw [← Equiv.sum_comp e]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [e]
        rw [hlist_sum, ← windingNumber_concatCurve hLch hL_avoid,
          show indC (ConnectedComponents.mk ⟨z, hz⟩) = if z ∈ filledHull C then 1 else 0 by
            simp [indC, hinC_mk]]
        by_cases hzH : z ∈ filledHull C
        · rw [ite_eq_left hzH,
            hΓ_ac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hLpos hΓ_closed hΓ_inj
              ⟨hzH, hzC⟩]
          change (σ : ℂ) * (σ : ℂ) = ((1 : ℤ) : ℂ)
          rcases hσ with hσ1 | hσn1 <;> [simp [hσ1]; simp [hσn1]]
        · rw [ite_eq_right hzH, hΓ_ac.windingNumber_eq_zero_of_notMem_filledHull hΓ_closed hzH]
          simp
      obtain ⟨hdiv₀, hwind₀⟩ := hcirc₀ χ₀ hχ₀_out
      refine ⟨fun v ↦ ?_, fun z hz ↦ ?_⟩
      · have hsplit : ∀ i ∈ insert i₀ G₀,
            ((if (arc i).gamma 0 = v then χ₁ (leftF₁ i) - χ₁ (rightF₁ i) else 0) -
             (if (arc i).gamma 1 = v then χ₁ (leftF₁ i) - χ₁ (rightF₁ i) else 0)) =
            ((if (arc i).gamma 0 = v then
                (if i = i₀ then 0 else χ₀ (leftF₀ i) - χ₀ (rightF₀ i)) else 0) -
             (if (arc i).gamma 1 = v then
                (if i = i₀ then 0 else χ₀ (leftF₀ i) - χ₀ (rightF₀ i)) else 0)) +
            k * ((if (arc i).gamma 0 = v then cΓ i else 0) -
                 (if (arc i).gamma 1 = v then cΓ i else 0)) := fun i hi ↦ by
          rw [hc_eq i hi]; split_ifs <;> ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hcΓ_div v,
          mul_zero, add_zero, Finset.sum_insert hi₀_not]
        simp only [↓reduceIte, ite_self, sub_self, zero_add]
        have hcong : ∑ i ∈ G₀,
            ((if (arc i).gamma 0 = v then
                (if i = i₀ then 0 else χ₀ (leftF₀ i) - χ₀ (rightF₀ i)) else 0) -
             (if (arc i).gamma 1 = v then
                (if i = i₀ then 0 else χ₀ (leftF₀ i) - χ₀ (rightF₀ i)) else 0)) =
            ∑ i ∈ G₀,
              ((if (arc i).gamma 0 = v then χ₀ (leftF₀ i) - χ₀ (rightF₀ i) else 0) -
               (if (arc i).gamma 1 = v then χ₀ (leftF₀ i) - χ₀ (rightF₀ i) else 0)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ hi); simp [hne]
        rw [hcong, hdiv₀ v]
      · have hsplit : ∀ i ∈ insert i₀ G₀,
            ((χ₁ (leftF₁ i) - χ₁ (rightF₁ i) : ℤ) : ℂ) * windingNumber (arc i).gamma 0 1 z =
            ((if i = i₀ then (0 : ℤ) else χ₀ (leftF₀ i) - χ₀ (rightF₀ i) : ℤ) : ℂ) *
              windingNumber (arc i).gamma 0 1 z +
            (k : ℂ) * ((cΓ i : ℂ) * windingNumber (arc i).gamma 0 1 z) := fun i hi ↦ by
          rw [hc_eq i hi]; push_cast; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
          hcΓ_wind z hz, Finset.sum_insert hi₀_not]
        simp only [↓reduceIte, Int.cast_zero, zero_mul, zero_add]
        have hcong : ∑ i ∈ G₀,
            ((if i = i₀ then (0 : ℤ) else χ₀ (leftF₀ i) - χ₀ (rightF₀ i) : ℤ) : ℂ) *
              windingNumber (arc i).gamma 0 1 z =
            ∑ i ∈ G₀, ((χ₀ (leftF₀ i) - χ₀ (rightF₀ i) : ℤ) : ℂ) *
              windingNumber (arc i).gamma 0 1 z :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ hi); simp [hne]
        rw [hcong, hwind₀ z (hcompl_sub hz), hχ₁_decomp (ConnectedComponents.mk ⟨z, hz⟩), hproj_mk]
        push_cast; ring
    · -- **Case 1 (No cycle closed)**: `proj` is bijective!
      have hproj_inj : Function.Injective proj := by
        intro f₁ f₂ heq
        obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep f₁
        obtain ⟨⟨b, hb⟩, rfl⟩ := Quotient.exists_rep f₂
        have hab₀ : b ∈ connectedComponentIn K₀ᶜ a :=
          ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp heq.symm
        have hab₁ : b ∈ connectedComponentIn K₁ᶜ a :=
          connectedComponentIn_insert_no_cycle harr (Finset.mem_insert_self i₀ G₀)
            (by rwa [hE_eq]) a b ha hb (by rwa [hE_eq])
        exact (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hab₁).symm
      have hfin₁ : Finite (ConnectedComponents ↥K₁ᶜ) := Finite.of_injective proj hproj_inj
      have hproj_surj : Function.Surjective proj := by
        intro f
        obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.exists_rep f
        have hopen : IsOpen (faceSet (ConnectedComponents.mk (⟨z, hz⟩ : ↥K₀ᶜ))) :=
          isOpen_faceSet hK₀_comp.isClosed _
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen z (mem_faceSet_iff.mpr ⟨hz, rfl⟩)
        obtain ⟨w, hw_ball, hw_noti₀⟩ := exists_mem_ball_notMem_planarCurve (arc i₀) hr_pos
        have hw_f : w ∈ faceSet (ConnectedComponents.mk (⟨z, hz⟩ : ↥K₀ᶜ)) := hr_sub hw_ball
        have hw₁ : w ∈ K₁ᶜ := by
          rw [hK₁_union]; rintro (hm | hm)
          · exact faceSet_subset_compl _ hw_f hm
          · exact hw_noti₀ hm
        exact ⟨ConnectedComponents.mk ⟨w, hw₁⟩, (mem_faceSet_iff.mp hw_f).2⟩
      let eProj : ConnectedComponents ↥K₁ᶜ ≃ ConnectedComponents ↥K₀ᶜ :=
        Equiv.ofBijective proj ⟨hproj_inj, hproj_surj⟩
      let leftF₁ : ι → ConnectedComponents ↥K₁ᶜ := fun i ↦
        if i = i₀ then eProj.symm F₀ else eProj.symm (leftF₀ i)
      let rightF₁ : ι → ConnectedComponents ↥K₁ᶜ := fun i ↦
        if i = i₀ then eProj.symm F₀ else eProj.symm (rightF₀ i)
      have hmem_symm : ∀ (f₀ : ConnectedComponents ↥K₀ᶜ) (z : ℂ) (hz₁ : z ∈ K₁ᶜ),
          z ∈ faceSet f₀ → z ∈ faceSet (eProj.symm f₀) := fun f₀ z hz₁ hzf ↦
        mem_faceSet_iff.mpr ⟨hz₁, hproj_inj (by
          change proj (ConnectedComponents.mk ⟨z, hz₁⟩) = eProj (eProj.symm f₀)
          rw [Equiv.apply_symm_apply, hproj_mk]
          exact (mem_faceSet_iff.mp hzf).2)⟩
      have hreg₁ : ∀ i ∈ insert i₀ G₀, ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℂ, v ≠ 0 →
          HasDerivAt (arc i).gamma v t₀ →
          ∀ᶠ h : ℝ in 𝓝[>] 0,
            (arc i).gamma t₀ + h • (Complex.I * v) ∈ faceSet (leftF₁ i) ∧
            (arc i).gamma t₀ - h • (Complex.I * v) ∈ faceSet (rightF₁ i) := by
        intro i hi t₀ ht₀ v hv hd
        by_cases hii₀ : i = i₀
        · subst i
          have hpt : (arc i₀).gamma t₀ ∈ faceSet F₀ :=
            hint_sub_F₀ ((arc i₀).mem_openInterior ht₀)
          have hF₀_open : IsOpen (faceSet F₀) := isOpen_faceSet hK₀_comp.isClosed F₀
          have hev_F₀ := eventually_normal_mem_open hF₀_open (v := v) hpt
          have huniq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (arc i₀).gamma t = (arc i₀).gamma t₀ → t = t₀ :=
            fun t ht h ↦ (arc i₀).inj ht ⟨ht₀.1.le, ht₀.2.le⟩ h
          have hev_avoid : ∀ᶠ h : ℝ in 𝓝[>] 0,
              (arc i₀).gamma t₀ + h • (Complex.I * v) ∉ (arc i₀).toSet ∧
              (arc i₀).gamma t₀ - h • (Complex.I * v) ∉ (arc i₀).toSet := by
            have h1 :=
              ((arc i₀).ac.tendsto_windingNumber_add_I_mul_sub zero_lt_one ht₀ hd hv huniq).1
            simpa [Set.uIcc_of_le (zero_le_one' ℝ), PlanarCurve.toSet_eq] using h1
          filter_upwards [hev_F₀, hev_avoid] with h ⟨hLF₀, hRF₀⟩ ⟨hLni₀, hRni₀⟩
          simp only [leftF₁, rightF₁, ↓reduceIte]
          have hLK₁ : (arc i₀).gamma t₀ + h • (Complex.I * v) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl _ hLF₀ hm
            · exact hLni₀ hm
          have hRK₁ : (arc i₀).gamma t₀ - h • (Complex.I * v) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl _ hRF₀ hm
            · exact hRni₀ hm
          exact ⟨hmem_symm F₀ _ hLK₁ hLF₀, hmem_symm F₀ _ hRK₁ hRF₀⟩
        · have hiG₀ : i ∈ G₀ := (Finset.mem_insert.mp hi).resolve_left hii₀
          have hev₀ := hreg₀ i hiG₀ t₀ ht₀ v hv hd
          have hnot_i₀ : (arc i).gamma t₀ ∉ (arc i₀).toSet :=
            Set.disjoint_left.mp (harr i hi i₀ (Finset.mem_insert_self _ _) hii₀)
              ((arc i).mem_openInterior ht₀)
          have hev_noti₀ := eventually_normal_mem_open
            (arc i₀).isCompact_toSet.isClosed.isOpen_compl (v := v) hnot_i₀
          filter_upwards [hev₀, hev_noti₀] with h ⟨hLF₀, hRF₀⟩ ⟨hLni₀, hRni₀⟩
          simp only [leftF₁, rightF₁, hii₀, ↓reduceIte]
          have hLK₁ : (arc i).gamma t₀ + h • (Complex.I * v) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl _ hLF₀ hm
            · exact hLni₀ hm
          have hRK₁ : (arc i).gamma t₀ - h • (Complex.I * v) ∈ K₁ᶜ := by
            rw [hK₁_union]; rintro (hm | hm)
            · exact faceSet_subset_compl _ hRF₀ hm
            · exact hRni₀ hm
          exact ⟨hmem_symm (leftF₀ i) _ hLK₁ hLF₀, hmem_symm (rightF₀ i) _ hRK₁ hRF₀⟩
      refine ⟨hfin₁, leftF₁, rightF₁, hreg₁, fun χ₁ hχ₁_out ↦ ?_⟩
      let χ₀ : ConnectedComponents ↥K₀ᶜ → ℤ := fun f ↦ χ₁ (eProj.symm f)
      have hχ₀_out : χ₀ (outerFace K₀ hK₀_comp) = 0 := by
        dsimp only [χ₀]
        have : eProj.symm (outerFace K₀ hK₀_comp) = outerFace K₁ hK₁_comp :=
          hproj_inj (by
            change eProj (eProj.symm (outerFace K₀ hK₀_comp)) = proj (outerFace K₁ hK₁_comp)
            rw [Equiv.apply_symm_apply, hproj_outer])
        rw [this, hχ₁_out]
      obtain ⟨hdiv₀, hwind₀⟩ := hcirc₀ χ₀ hχ₀_out
      refine ⟨fun v ↦ ?_, fun z hz ↦ ?_⟩
      · rw [Finset.sum_insert hi₀_not]
        simp only [leftF₁, rightF₁, ↓reduceIte, sub_self, ite_self, zero_add]
        have hcong : ∑ i ∈ G₀,
            ((if (arc i).gamma 0 = v then χ₁ (leftF₁ i) - χ₁ (rightF₁ i) else 0) -
             (if (arc i).gamma 1 = v then χ₁ (leftF₁ i) - χ₁ (rightF₁ i) else 0)) =
            ∑ i ∈ G₀,
              ((if (arc i).gamma 0 = v then χ₀ (leftF₀ i) - χ₀ (rightF₀ i) else 0) -
               (if (arc i).gamma 1 = v then χ₀ (leftF₀ i) - χ₀ (rightF₀ i) else 0)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ hi); simp [leftF₁, rightF₁, hne, χ₀]
        simpa [leftF₁, rightF₁] using hcong.trans (hdiv₀ v)
      · rw [Finset.sum_insert hi₀_not]
        simp only [leftF₁, rightF₁, ↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_add]
        have hcong : ∑ i ∈ G₀,
            ((χ₁ (leftF₁ i) - χ₁ (rightF₁ i) : ℤ) : ℂ) * windingNumber (arc i).gamma 0 1 z =
            ∑ i ∈ G₀, ((χ₀ (leftF₀ i) - χ₀ (rightF₀ i) : ℤ) : ℂ) *
              windingNumber (arc i).gamma 0 1 z :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ hi); simp [leftF₁, rightF₁, hne, χ₀]
        rw [show (∑ i ∈ G₀, ((χ₁ (if i = i₀ then eProj.symm F₀ else eProj.symm (leftF₀ i)) -
            χ₁ (if i = i₀ then eProj.symm F₀ else eProj.symm (rightF₀ i)) : ℤ) : ℂ) *
            windingNumber (arc i).gamma 0 1 z) = _ from hcong, hwind₀ z (hcompl_sub hz)]
        dsimp only [χ₀]; congr 2
        exact hproj_inj (by
          change eProj (eProj.symm _) = proj _
          rw [Equiv.apply_symm_apply, hproj_mk])

end ArcArrangement

end Papers.arxiv_2402_17322
