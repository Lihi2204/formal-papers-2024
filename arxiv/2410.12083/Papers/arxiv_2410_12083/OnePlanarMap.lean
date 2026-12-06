module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.KPlanarDrawing
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity
public import Papers.arxiv_2410_12083.PlanarMapFaces

import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Planarization of 1-Planar Drawings and Subgraph Restriction of Combinatorial Planar Maps

Establishes the combinatorial bridge from topological 1-planarity (`SimpleGraph.IsKPlanar 1`)
to 2-connected combinatorial 1-planar maps (`OnePlanarMap`):

* `planarMap_of_le_connected`: restricting a combinatorial `PlanarMap T` to any connected spanning
  subgraph `G ≤ T` on `≥ 2` vertices yields a `PlanarMap G`, proved algebraically by deleting edges
  one at a time and ruling out face-splitting bridges via
  `TauCeti.dartEulerChar_le_two_of_isPretransitive`.
* `exists_planarMap_of_isTopologicallyPlanar_connected`: every finite connected topologically
  planar graph on `≥ 3` vertices admits a combinatorial `PlanarMap`.
* `Planarized1Planar`, `exists_planarized_of_isKPlanar_one`: planarizes any 1-planar topological
  drawing by inserting a degree-4 crossing vertex at each interior crossing incidence, yielding a
  topologically planar graph `G_×` on `V ⊕ X`.
* `augment_to_two_connected_onePlanar`: augments any connected planar map on `V ⊕ X` (with
  independent degree-4 crossing vertices `X`) to a 2-vertex-connected planar map by inserting only
  real-to-real chords via `PlanarMap.addChord`, preserving `M.rot` at every `x : X`.
-/

public section

open SimpleGraph Equiv Equiv.Perm Complex Set
open scoped unitInterval

namespace Papers.arxiv_2410_12083

/-! ### 1. Restricting a `PlanarMap` to Any Connected Spanning Subgraph -/

section SubgraphPlanarMap

variable {V : Type*}

/-- Deleting a single edge `s(u, v)` from a simple graph `T`. -/
private def delEdgeGraph (T : SimpleGraph V) (u v : V) : SimpleGraph V :=
  T \ SimpleGraph.fromEdgeSet {s(u, v)}

private lemma delEdgeGraph_adj (T : SimpleGraph V) (u v a b : V) :
    (delEdgeGraph T u v).Adj a b ↔ T.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  simp only [delEdgeGraph, sdiff_adj, fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
  constructor
  · rintro ⟨h, hne⟩
    exact ⟨h, fun heq ↦ hne heq h.ne⟩
  · rintro ⟨h, hne⟩
    exact ⟨h, fun heq _ ↦ hne heq⟩

private lemma delEdgeGraph_le (T : SimpleGraph V) (u v : V) : delEdgeGraph T u v ≤ T :=
  sdiff_le

/-- Equivalence between `(delEdgeGraph T u v).Dart` and `{d : T.Dart // d ≠ e ∧ d ≠ e.symm}`. -/
private def dartEquivDelEdge {T : SimpleGraph V} (e : T.Dart) :
    (delEdgeGraph T e.fst e.snd).Dart ≃ {d : T.Dart // d ≠ e ∧ d ≠ e.symm} where
  toFun d :=
    ⟨⟨d.toProd, ((delEdgeGraph_adj T e.fst e.snd d.fst d.snd).mp d.adj).1⟩,
      fun h ↦ ((delEdgeGraph_adj T e.fst e.snd d.fst d.snd).mp d.adj).2
        (by rw [congrArg (fun x : T.Dart ↦ x.fst) h, congrArg (fun x : T.Dart ↦ x.snd) h]),
      fun h ↦ ((delEdgeGraph_adj T e.fst e.snd d.fst d.snd).mp d.adj).2
        (by
          rw [congrArg (fun x : T.Dart ↦ x.fst) h, congrArg (fun x : T.Dart ↦ x.snd) h]
          exact Sym2.eq_swap)⟩
  invFun d :=
    ⟨d.1.toProd, (delEdgeGraph_adj T e.fst e.snd d.1.fst d.1.snd).mpr ⟨d.1.adj, fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact d.2.1 (by ext <;> assumption)
      · exact d.2.2 (by ext <;> assumption)⟩⟩
  left_inv d := by ext <;> rfl
  right_inv d := by apply Subtype.ext; ext <;> rfl

/-- Orbit-count lemma for a permutation fixing two distinct points `a ≠ b`: restricting to the
complement `{x // x ≠ a ∧ x ≠ b}` drops `orbitCount` by exactly `2`. -/
private lemma orbitCount_subtypePerm_compl_pair {X : Type*} [Finite X]
    (π : Perm X) {a b : X} (hab : a ≠ b) (ha : π a = a) (hb : π b = b)
    (hinv : ∀ x, (π x ≠ a ∧ π x ≠ b) ↔ (x ≠ a ∧ x ≠ b)) :
    TauCeti.orbitCount (π.subtypePerm (p := fun x ↦ x ≠ a ∧ x ≠ b) hinv) + 2 =
      TauCeti.orbitCount π := by
  classical
  let _ := Fintype.ofFinite X
  let P : X → Prop := fun x ↦ x ≠ a ∧ x ≠ b
  have hP : ∀ x, P (π x) ↔ P x := hinv
  let π₁ : Perm {x // P x} := π.subtypePerm hP
  let π₂ : Perm {x // ¬ P x} := π.subtypePerm fun x ↦ not_congr (hP x)
  have hπ₂ : π₂ = 1 := by
    apply Equiv.ext; rintro ⟨x, hx⟩
    apply Subtype.ext
    dsimp only [π₂, P] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; exact ha
    · by_cases hxb : x = b
      · subst hxb; exact hb
      · exact (hx ⟨hxa, hxb⟩).elim
  have hcard2 : Fintype.card {x // ¬ P x} = 2 := by
    let f : Bool → {x // ¬ P x} := fun t ↦
      if t then ⟨b, fun h ↦ h.2 rfl⟩ else ⟨a, fun h ↦ h.1 rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro t₁ t₂ h
        cases t₁ <;> cases t₂
        · rfl
        · exact (hab (congrArg Subtype.val h)).elim
        · exact (hab (congrArg Subtype.val h).symm).elim
        · rfl
      · rintro ⟨x, hx⟩
        by_cases hxa : x = a
        · exact ⟨false, Subtype.ext hxa.symm⟩
        · by_cases hxb : x = b
          · exact ⟨true, Subtype.ext hxb.symm⟩
          · exact (hx ⟨hxa, hxb⟩).elim
    rw [← Fintype.card_bool]
    exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have heq : e.permCongr (π₁.sumCongr π₂) = π := by
    apply Equiv.ext; intro x
    by_cases hx : P x
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hx, π₁]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx, π₂]
  have hcalc : TauCeti.orbitCount π = TauCeti.orbitCount π₁ + 2 := by
    rw [← heq, Equiv.orbitCount_permCongr, orbitCount_sumCongr, hπ₂, TauCeti.orbitCount_one,
      Nat.card_eq_fintype_card, hcard2]
  exact hcalc.symm

/-- Pretransitivity of `⟨ρ, G.dartSymmPerm⟩` on `G.Dart` when `G` is connected and every vertex's
outgoing darts form a single cycle of `ρ`. -/
private lemma isPretransitive_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (ρ : Perm G.Dart)
    (hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    MulAction.IsPretransitive (Subgroup.closure ({ρ, G.dartSymmPerm} : Set (Perm G.Dart)))
      G.Dart := by
  let K := Subgroup.closure ({ρ, G.dartSymmPerm} : Set (Perm G.Dart))
  have hρ_mem : ρ ∈ K := Subgroup.subset_closure (by simp)
  have hα_mem : G.dartSymmPerm ∈ K := Subgroup.subset_closure (by simp)
  have hfst_reach : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst →
      ∃ g : K, g • d₁ = d₂ := fun d₁ d₂ h ↦ by
    obtain ⟨k, hk⟩ := hsame d₁ d₂ h
    exact ⟨⟨ρ ^ k, zpow_mem hρ_mem k⟩, hk⟩
  have hwalk_reach : ∀ {u v : V} (p : G.Walk u v) (d₁ d₂ : G.Dart),
      d₁.fst = u → d₂.fst = v → ∃ g : K, g • d₁ = d₂ := by
    intro u v p
    induction p with
    | nil => intro d₁ d₂ h1 h2; exact hfst_reach d₁ d₂ (h1.trans h2.symm)
    | @cons a b c hab p ih =>
      intro d₁ d₂ h1 h2
      let dab : G.Dart := ⟨(a, b), hab⟩
      obtain ⟨g1, hg1⟩ := hfst_reach d₁ dab h1
      obtain ⟨g2, hg2⟩ := ih dab.symm d₂ rfl h2
      refine ⟨g2 * ⟨G.dartSymmPerm, hα_mem⟩ * g1, ?_⟩
      rw [mul_smul, mul_smul, hg1]
      exact hg2
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  obtain ⟨p⟩ := hconn d₁.fst d₂.fst
  exact hwalk_reach p d₁ d₂ rfl rfl

/-- **Single-Edge Deletion in a Connected Planar Map**: if `T' = T \ {s(e.fst, e.snd)}` remains
connected on a finite vertex set of size `≥ 2`, then deleting `e` from `M : PlanarMap T` yields
a valid `PlanarMap T'`. -/
private theorem planarMap_deleteEdge_of_connected [Fintype V] {T : SimpleGraph V}
    (M : PlanarMap T) (e : T.Dart)
    (hconn' : (delEdgeGraph T e.fst e.snd).Connected) (hcard : 2 ≤ Fintype.card V) :
    Nonempty (PlanarMap (delEdgeGraph T e.fst e.snd)) := by
  classical
  let T' := delEdgeGraph T e.fst e.snd
  have he_ne_symm : e ≠ e.symm := (T.dartSymmPerm_ne_self e).symm
  -- Both `e.fst` and `e.snd` have degree `≥ 1` in `T'`, so `M.rot` moves `e` and `e.symm`.
  have hdeg'_pos : ∀ w : V, ∃ z : V, T'.Adj w z := fun w ↦ by
    have hex : ∃ v : V, v ≠ w := by
      by_contra hnone; push Not at hnone
      have : Subsingleton V := ⟨fun a b ↦ (hnone a).trans (hnone b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr this; omega
    obtain ⟨v, hvw⟩ := hex
    obtain ⟨p⟩ := hconn' w v
    cases p with
    | nil => exact (hvw rfl).elim
    | @cons _ z _ hwz _ => exact ⟨z, hwz⟩
  have hrot_e_ne : M.rot e ≠ e := by
    intro hfix
    obtain ⟨z, hz⟩ := hdeg'_pos e.fst
    have hT : T.Adj e.fst z := ((delEdgeGraph_adj T e.fst e.snd _ _).mp hz).1
    have hne_s : s(e.fst, z) ≠ s(e.fst, e.snd) := ((delEdgeGraph_adj T e.fst e.snd _ _).mp hz).2
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq e ⟨(e.fst, z), hT⟩ rfl
    have hfixk : ∀ m : ℤ, (M.rot ^ m) e = e := fun m ↦
      Int.induction_on m rfl
        (fun n ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
        (fun n ih ↦ by
          have hinv : M.rot⁻¹ e = e := (Equiv.symm_apply_eq M.rot).mpr hfix.symm
          rw [zpow_sub_one, Perm.mul_apply, hinv, ih])
    rw [hfixk k] at hk
    have hzs : z = e.snd := (congrArg (fun d : T.Dart ↦ d.snd) hk).symm
    exact hne_s (by rw [hzs])
  have hrot_es_ne : M.rot e.symm ≠ e.symm := by
    intro hfix
    obtain ⟨z, hz⟩ := hdeg'_pos e.snd
    have hT : T.Adj e.snd z := ((delEdgeGraph_adj T e.fst e.snd _ _).mp hz).1
    have hne_s : s(e.snd, z) ≠ s(e.fst, e.snd) := ((delEdgeGraph_adj T e.fst e.snd _ _).mp hz).2
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq e.symm ⟨(e.snd, z), hT⟩ rfl
    have hfixk : ∀ m : ℤ, (M.rot ^ m) e.symm = e.symm := fun m ↦
      Int.induction_on m rfl
        (fun n ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
        (fun n ih ↦ by
          have hinv : M.rot⁻¹ e.symm = e.symm := (Equiv.symm_apply_eq M.rot).mpr hfix.symm
          rw [zpow_sub_one, Perm.mul_apply, hinv, ih])
    rw [hfixk k] at hk
    have hzs : z = e.fst := (congrArg (fun d : T.Dart ↦ d.snd) hk).symm
    exact hne_s (by rw [hzs, Sym2.eq_swap])
  -- Spliced rotation `τ` and edge involution `α'` fixing `e` and `e.symm`.
  let τ : Perm T.Dart := Equiv.swap e (M.rot e) * Equiv.swap e.symm (M.rot e.symm) * M.rot
  let α' : Perm T.Dart := T.dartSymmPerm * Equiv.swap e e.symm
  have hfst_ne : ∀ d₁ d₂ : T.Dart, d₁.fst = e.fst → d₂.fst = e.snd → d₁ ≠ d₂ := fun _ _ h1 h2 h ↦
    e.adj.ne (h1.symm.trans ((congrArg (fun x : T.Dart ↦ x.fst) h).trans h2))
  have he_ne_mres : e ≠ M.rot e.symm := hfst_ne e (M.rot e.symm) rfl (M.rot_fst e.symm)
  have hmre_ne_es : M.rot e ≠ e.symm := hfst_ne (M.rot e) e.symm (M.rot_fst e) rfl
  have hmre_ne_mres : M.rot e ≠ M.rot e.symm :=
    hfst_ne (M.rot e) (M.rot e.symm) (M.rot_fst e) (M.rot_fst e.symm)
  have hτ_e : τ e = e := by
    dsimp only [τ]
    rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmre_ne_es hmre_ne_mres,
      Equiv.swap_apply_right]
  have hτ_es : τ e.symm = e.symm := by
    dsimp only [τ]
    rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne he_ne_symm.symm hmre_ne_es.symm]
  have hα'_e : α' e = e := by
    dsimp only [α']; rw [Perm.mul_apply, Equiv.swap_apply_left]; exact Dart.symm_symm e
  have hα'_es : α' e.symm = e.symm := by
    dsimp only [α']; rw [Perm.mul_apply, Equiv.swap_apply_right]; rfl
  have hτ_fst : ∀ d : T.Dart, (τ d).fst = d.fst := fun d ↦ by
    dsimp only [τ]; rw [Perm.mul_apply, Perm.mul_apply]
    by_cases h1 : M.rot d = e.symm
    · rw [h1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne he_ne_mres.symm hmre_ne_mres.symm, M.rot_fst]
      have := M.rot_fst d; rw [h1] at this; exact this
    · by_cases h2 : M.rot d = M.rot e.symm
      · rw [h2, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne he_ne_symm.symm hmre_ne_es.symm]
        have := M.rot_fst d; rw [h2, M.rot_fst] at this; exact this
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        by_cases h3 : M.rot d = e
        · rw [h3, Equiv.swap_apply_left, M.rot_fst]
          have := M.rot_fst d; rw [h3] at this; exact this
        · by_cases h4 : M.rot d = M.rot e
          · rw [h4, Equiv.swap_apply_right]
            have := M.rot_fst d; rw [h4, M.rot_fst] at this; exact this
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, M.rot_fst]
  -- Rewriting `τ` as right-multiplication by swaps for `sameCycle_mul_swap_iff_of_apply_eq`.
  let p₁ := M.rot⁻¹ e
  let p₂ := M.rot⁻¹ e.symm
  have hτ_right : τ = M.rot * Equiv.swap p₁ e * Equiv.swap p₂ e.symm := by
    have hp1 : M.rot p₁ = e := Equiv.apply_symm_apply M.rot e
    have hp2 : M.rot p₂ = e.symm := Equiv.apply_symm_apply M.rot e.symm
    have hp1_fst : p₁.fst = e.fst := by
      have := M.rot_fst p₁; rw [hp1] at this; exact this.symm
    have hp2_fst : p₂.fst = e.snd := by
      have := M.rot_fst p₂; rw [hp2] at this; exact this.symm
    have hp1_ne_p2 : p₁ ≠ p₂ := hfst_ne p₁ p₂ hp1_fst hp2_fst
    have hp1_ne_es : p₁ ≠ e.symm := hfst_ne p₁ e.symm hp1_fst rfl
    have he_ne_p2 : e ≠ p₂ := hfst_ne e p₂ rfl hp2_fst
    have hp1_ne_e : p₁ ≠ e := fun h ↦ hrot_e_ne (h ▸ hp1)
    have hp2_ne_es : p₂ ≠ e.symm := fun h ↦ hrot_es_ne (h ▸ hp2)
    apply Equiv.ext; intro d
    by_cases h1 : d = e
    · subst h1
      rw [hτ_e, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne he_ne_p2 he_ne_symm,
        Equiv.swap_apply_right, hp1]
    · by_cases h2 : d = e.symm
      · subst h2
        rw [hτ_es, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hp1_ne_p2.symm he_ne_p2.symm, hp2]
      · by_cases h3 : d = p₁
        · subst h3
          dsimp only [τ]
          rw [Perm.mul_apply, Perm.mul_apply, hp1,
            Equiv.swap_apply_of_ne_of_ne he_ne_symm he_ne_mres, Equiv.swap_apply_left,
            Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp1_ne_p2 hp1_ne_es,
            Equiv.swap_apply_left]
        · by_cases h4 : d = p₂
          · subst h4
            dsimp only [τ]
            rw [Perm.mul_apply, Perm.mul_apply, hp2, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne he_ne_mres.symm hmre_ne_mres.symm,
              Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hp1_ne_es.symm he_ne_symm.symm]
          · dsimp only [τ]
            have hmd1 : M.rot d ≠ e := fun h ↦ h3 (M.rot.injective (h.trans hp1.symm))
            have hmd2 : M.rot d ≠ M.rot e := fun h ↦ h1 (M.rot.injective h)
            have hmd3 : M.rot d ≠ e.symm := fun h ↦ h4 (M.rot.injective (h.trans hp2.symm))
            have hmd4 : M.rot d ≠ M.rot e.symm := fun h ↦ h2 (M.rot.injective h)
            rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmd3 hmd4,
              Equiv.swap_apply_of_ne_of_ne hmd1 hmd2, Perm.mul_apply, Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h4 h2, Equiv.swap_apply_of_ne_of_ne h3 h1]
  -- `τ` preserves `SameCycle` on `{d // d ≠ e ∧ d ≠ e.symm}`.
  have hτ_sc : ∀ d₁ d₂ : T.Dart, d₁ ≠ e → d₁ ≠ e.symm → d₂ ≠ e → d₂ ≠ e.symm →
      (τ.SameCycle d₁ d₂ ↔ M.rot.SameCycle d₁ d₂) := by
    intro d₁ d₂ h1e h1es h2e h2es
    have hp1 : M.rot p₁ = e := Equiv.apply_symm_apply M.rot e
    have hp2 : M.rot p₂ = e.symm := Equiv.apply_symm_apply M.rot e.symm
    have hp1_fst : p₁.fst = e.fst := by
      have := M.rot_fst p₁; rw [hp1] at this; exact this.symm
    have hp2_fst : p₂.fst = e.snd := by
      have := M.rot_fst p₂; rw [hp2] at this; exact this.symm
    have hp2_eq : (M.rot * Equiv.swap p₁ e) p₂ = e.symm := by
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hfst_ne p₁ p₂ hp1_fst hp2_fst).symm
        (hfst_ne e p₂ rfl hp2_fst).symm, hp2]
    rw [hτ_right, sameCycle_mul_swap_iff_of_apply_eq hp2_eq h1es h2es,
      sameCycle_mul_swap_iff_of_apply_eq hp1 h1e h2e]
  -- Restrict `τ` and `α'` to `D' := {d : T.Dart // d ≠ e ∧ d ≠ e.symm}` and transport to `T'.Dart`.
  let P : T.Dart → Prop := fun d ↦ d ≠ e ∧ d ≠ e.symm
  have hP_τ : ∀ d, P (τ d) ↔ P d := fun d ↦ by
    dsimp only [P]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (h ▸ hτ_e), fun h ↦ h2 (h ▸ hτ_es)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (τ.injective (h.trans hτ_e.symm)),
        fun h ↦ h2 (τ.injective (h.trans hτ_es.symm))⟩⟩
  have hP_α : ∀ d, P (α' d) ↔ P d := fun d ↦ by
    dsimp only [P]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (h ▸ hα'_e), fun h ↦ h2 (h ▸ hα'_es)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (α'.injective (h.trans hα'_e.symm)),
        fun h ↦ h2 (α'.injective (h.trans hα'_es.symm))⟩⟩
  let eqD : T'.Dart ≃ {d : T.Dart // P d} := dartEquivDelEdge e
  let ρ' : Perm T'.Dart := eqD.symm.permCongr (τ.subtypePerm hP_τ)
  have hα_conj : eqD.symm.permCongr (α'.subtypePerm hP_α) = T'.dartSymmPerm := by
    apply Equiv.ext; intro d
    apply Dart.ext; apply Prod.ext
    · change (α' (eqD d).1).fst = d.snd
      dsimp only [α']; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (eqD d).2.1 (eqD d).2.2]
      rfl
    · change (α' (eqD d).1).snd = d.fst
      dsimp only [α']; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (eqD d).2.1 (eqD d).2.2]
      rfl
  have hρ'_fst : ∀ d : T'.Dart, (ρ' d).fst = d.fst := fun d ↦ by
    change (τ (eqD d).1).fst = d.fst; exact hτ_fst (eqD d).1
  have hρ'_sc : ∀ d₁ d₂ : T'.Dart, d₁.fst = d₂.fst → ρ'.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    have hsc : τ.SameCycle (eqD d₁).1 (eqD d₂).1 :=
      (hτ_sc _ _ (eqD d₁).2.1 (eqD d₁).2.2 (eqD d₂).2.1 (eqD d₂).2.2).mpr
        (M.sameCycle_of_fst_eq _ _ hfst)
    obtain ⟨k, hk⟩ := hsc
    refine ⟨k, ?_⟩
    have hz : ρ' ^ k = eqD.symm.permCongr ((τ.subtypePerm hP_τ) ^ k) :=
      (map_zpow eqD.symm.permCongrHom _ k).symm
    rw [hz, Equiv.permCongr_apply, Equiv.symm_symm]
    apply eqD.injective; rw [Equiv.apply_symm_apply]; apply Subtype.ext
    have hsub : ∀ (m : ℤ) (x : {d : T.Dart // P d}),
        (((τ.subtypePerm hP_τ) ^ m) x).1 = (τ ^ m) x.1 := fun m ↦ by
      induction m using Int.induction_on with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]
        exact (ih _).trans rfl
      | pred n ih =>
        intro x
        rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
        have hinv_val : ((τ.subtypePerm hP_τ)⁻¹ x).1 = τ⁻¹ x.1 := by
          apply τ.injective
          change (τ.subtypePerm hP_τ ((τ.subtypePerm hP_τ)⁻¹ x)).1 = τ (τ⁻¹ x.1)
          simp only [Perm.inv_def, Equiv.apply_symm_apply]
        rw [ih, hinv_val]
    exact (hsub k (eqD d₁)).trans hk
  -- Orbit counts of `τ`, `α'`, and `φ' = τ * α'`!
  have hcardD : Fintype.card T'.Dart + 2 = Fintype.card T.Dart := by
    rw [Fintype.card_congr eqD]
    have hsum : Fintype.card {d : T.Dart // P d} + Fintype.card {d : T.Dart // ¬ P d} =
        Fintype.card T.Dart := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl P)
    have h2 : Fintype.card {d : T.Dart // ¬ P d} = 2 := by
      let f : Bool → {d : T.Dart // ¬ P d} := fun b ↦
        if b then ⟨e.symm, fun h ↦ h.2 rfl⟩ else ⟨e, fun h ↦ h.1 rfl⟩
      have hf : Function.Bijective f := by
        constructor
        · intro b₁ b₂ h; cases b₁ <;> cases b₂
          · rfl
          · exact (he_ne_symm (congrArg Subtype.val h)).elim
          · exact (he_ne_symm (congrArg Subtype.val h).symm).elim
          · rfl
        · rintro ⟨d, hd⟩
          by_cases h1 : d = e
          · exact ⟨false, Subtype.ext h1.symm⟩
          · by_cases h2 : d = e.symm
            · exact ⟨true, Subtype.ext h2.symm⟩
            · exact (hd ⟨h1, h2⟩).elim
      rw [← Fintype.card_bool]; exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm
    omega
  have horb_τ : TauCeti.orbitCount τ = TauCeti.orbitCount M.rot + 2 := by
    have h1 : (Equiv.swap e.symm (M.rot e.symm) * M.rot).SameCycle e (M.rot e) := by
      refine ⟨1, ?_⟩
      rw [zpow_one, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmre_ne_es hmre_ne_mres]
    have h2 : M.rot.SameCycle e.symm (M.rot e.symm) := ⟨1, by simp⟩
    have hc1 := TauCeti.orbitCount_swap_mul_of_sameCycle hrot_e_ne.symm h1
    have hc2 := TauCeti.orbitCount_swap_mul_of_sameCycle hrot_es_ne.symm h2
    dsimp only [τ]; rw [mul_assoc, hc1, hc2]
  have horb_ρ' : TauCeti.orbitCount ρ' = TauCeti.orbitCount M.rot := by
    have hsub := orbitCount_subtypePerm_compl_pair τ he_ne_symm hτ_e hτ_es hP_τ
    have hcong : TauCeti.orbitCount ρ' = TauCeti.orbitCount (τ.subtypePerm hP_τ) :=
      Equiv.orbitCount_permCongr eqD.symm _
    omega
  have horb_α' : TauCeti.orbitCount α' = TauCeti.orbitCount T.dartSymmPerm + 1 := by
    have hsc : T.dartSymmPerm.SameCycle e e.symm := ⟨1, rfl⟩
    rw [show α' = T.dartSymmPerm * Equiv.swap e e.symm from rfl, TauCeti.orbitCount_mul_comm]
    exact TauCeti.orbitCount_swap_mul_of_sameCycle he_ne_symm hsc
  have horb_αT' : TauCeti.orbitCount T'.dartSymmPerm + 1 = TauCeti.orbitCount T.dartSymmPerm := by
    have hsub := orbitCount_subtypePerm_compl_pair α' he_ne_symm hα'_e hα'_es hP_α
    have hcong : TauCeti.orbitCount T'.dartSymmPerm = TauCeti.orbitCount (α'.subtypePerm hP_α) := by
      rw [← hα_conj, Equiv.orbitCount_permCongr]
    omega
  -- Compute `orbitCount (τ * α')` from `ψ₁ = M.facePerm * swap e e.symm`.
  let ψ₁ : Perm T.Dart := M.facePerm * Equiv.swap e e.symm
  have hτα_eq : τ * α' = Equiv.swap e (M.rot e) * Equiv.swap e.symm (M.rot e.symm) * ψ₁ := by
    dsimp only [τ, α', ψ₁]; rw [PlanarMap.facePerm_def]; group
  have hψ₁_es : ψ₁ e.symm = M.rot e.symm := by
    dsimp only [ψ₁]; rw [Perm.mul_apply, Equiv.swap_apply_right, M.facePerm_apply]
  have hψ₁_e : ψ₁ e = M.rot e := by
    dsimp only [ψ₁]; rw [Perm.mul_apply, Equiv.swap_apply_left, M.facePerm_apply, Dart.symm_symm]
  have hsc_es : ψ₁.SameCycle e.symm (M.rot e.symm) := ⟨1, by simpa using hψ₁_es⟩
  have hsc_e : (Equiv.swap e.symm (M.rot e.symm) * ψ₁).SameCycle e (M.rot e) := by
    refine ⟨1, ?_⟩
    rw [zpow_one, Perm.mul_apply, hψ₁_e, Equiv.swap_apply_of_ne_of_ne hmre_ne_es hmre_ne_mres]
  have horb_τα : TauCeti.orbitCount (τ * α') = TauCeti.orbitCount ψ₁ + 2 := by
    rw [hτα_eq, mul_assoc, TauCeti.orbitCount_swap_mul_of_sameCycle hrot_e_ne.symm hsc_e,
      TauCeti.orbitCount_swap_mul_of_sameCycle hrot_es_ne.symm hsc_es]
  have hφ_sub : TauCeti.orbitCount (T'.dartSymmPerm * ρ') + 2 = TauCeti.orbitCount (τ * α') := by
    rw [TauCeti.orbitCount_mul_comm]
    have hP_τα : ∀ d, P ((τ * α') d) ↔ P d := fun d ↦ (hP_τ (α' d)).trans (hP_α d)
    have hcong : TauCeti.orbitCount (ρ' * T'.dartSymmPerm) =
        TauCeti.orbitCount ((τ * α').subtypePerm hP_τα) := by
      rw [← hα_conj, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr]
      congr 1
    rw [hcong]
    exact orbitCount_subtypePerm_compl_pair (τ * α') he_ne_symm
      (by rw [Perm.mul_apply, hα'_e, hτ_e]) (by rw [Perm.mul_apply, hα'_es, hτ_es]) hP_τα
  have hM_euler := M.euler_eq_two
  rw [Nat.card_eq_fintype_card, TauCeti.orbitCount_mul_comm T.dartSymmPerm M.rot] at hM_euler
  change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount T.dartSymmPerm +
    TauCeti.orbitCount M.facePerm = (Fintype.card T.Dart : ℤ) + 2 at hM_euler
  by_cases hsf : M.SameFace e e.symm
  · -- Contradiction: `dartEulerChar ρ' T'.dartSymmPerm = 4`, violating pretransitivity (`≤ 2`)!
    exfalso
    have hψ₁_orb : TauCeti.orbitCount ψ₁ = TauCeti.orbitCount M.facePerm + 1 := by
      dsimp only [ψ₁]; rw [TauCeti.orbitCount_mul_comm]
      exact TauCeti.orbitCount_swap_mul_of_sameCycle he_ne_symm hsf
    have hpre := isPretransitive_of_connected hconn' ρ' hρ'_sc
    have hneD' : Nonempty T'.Dart := by
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨w⟩ := this; obtain ⟨z, hz⟩ := hdeg'_pos w; exact ⟨⟨(w, z), hz⟩⟩
    have hle2 := TauCeti.dartEulerChar_le_two_of_isPretransitive (ρ := ρ') (α := T'.dartSymmPerm)
      hpre
    rw [TauCeti.dartEulerChar_eq_sum_sub_card] at hle2
    omega
  · -- `¬ M.SameFace e e.symm`: `orbitCount ψ₁ = orbitCount M.facePerm - 1`, so Euler char = 2!
    have hψ₁_orb : TauCeti.orbitCount ψ₁ + 1 = TauCeti.orbitCount M.facePerm := by
      dsimp only [ψ₁]; rw [TauCeti.orbitCount_mul_comm]
      exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hsf
    refine ⟨{
      rot := ρ'
      rot_fst := hρ'_fst
      sameCycle_of_fst_eq := hρ'_sc
      euler_eq_two := by
        rw [Nat.card_eq_fintype_card]
        change (TauCeti.orbitCount ρ' : ℤ) + TauCeti.orbitCount T'.dartSymmPerm +
          TauCeti.orbitCount (T'.dartSymmPerm * ρ') = (Fintype.card T'.Dart : ℤ) + 2
        omega }⟩

/-- **Connected Subgraph Restriction of a Planar Map**: if `G ≤ T` is a connected spanning
subgraph on a finite vertex type of size `≥ 2` and `T` admits a combinatorial `PlanarMap`,
then `G` also admits a combinatorial `PlanarMap`. -/
theorem planarMap_of_le_connected [Fintype V] {G T : SimpleGraph V}
    (hle : G ≤ T) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (M : PlanarMap T) :
    Nonempty (PlanarMap G) := by
  classical
  -- Induction on `n = (T.edgeFinset \ G.edgeFinset).card`.
  suffices ∀ n : ℕ, ∀ T : SimpleGraph V, G ≤ T → (T.edgeFinset \ G.edgeFinset).card = n →
      PlanarMap T → Nonempty (PlanarMap G) from
    this (T.edgeFinset \ G.edgeFinset).card T hle rfl M
  intro n
  induction n with
  | zero =>
    intro T hle h0 MT
    have hEq : G = T := by
      apply le_antisymm hle
      intro u v huv
      have hmem : s(u, v) ∈ T.edgeFinset := mem_edgeFinset.mpr huv
      by_contra hnot
      have hsdiff : s(u, v) ∈ T.edgeFinset \ G.edgeFinset :=
        Finset.mem_sdiff.mpr ⟨hmem, fun h ↦ hnot (mem_edgeFinset.mp h)⟩
      have hpos : 0 < (T.edgeFinset \ G.edgeFinset).card := Finset.card_pos.mpr ⟨_, hsdiff⟩
      omega
    exact ⟨hEq ▸ MT⟩
  | succ n ih =>
    intro T hle hcard_sdiff MT
    obtain ⟨e_s, he_s⟩ := Finset.card_pos.mp (by omega : 0 < (T.edgeFinset \ G.edgeFinset).card)
    obtain ⟨u, v, rfl⟩ : ∃ u v : V, e_s = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e_s
    have hT_uv : T.Adj u v := mem_edgeFinset.mp (Finset.mem_sdiff.mp he_s).1
    have hG_not : ¬ G.Adj u v := fun h ↦ (Finset.mem_sdiff.mp he_s).2 (mem_edgeFinset.mpr h)
    let e : T.Dart := ⟨(u, v), hT_uv⟩
    have hle' : G ≤ delEdgeGraph T e.fst e.snd := fun a b hab ↦
      (delEdgeGraph_adj T u v a b).mpr ⟨hle hab, fun hEq ↦ hG_not (by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm)⟩
    have hconn' : (delEdgeGraph T e.fst e.snd).Connected := hconn.mono hle'
    obtain ⟨M'⟩ := planarMap_deleteEdge_of_connected MT e hconn' hcard
    have hsdiff_eq : ((delEdgeGraph T e.fst e.snd).edgeFinset \ G.edgeFinset) =
        (T.edgeFinset \ G.edgeFinset).erase s(u, v) := by
      ext x
      refine Sym2.ind (fun a b ↦ ?_) x
      simp only [Finset.mem_sdiff, Finset.mem_erase, mem_edgeFinset, mem_edgeSet,
        delEdgeGraph_adj]
      tauto
    have hcard' : ((delEdgeGraph T e.fst e.snd).edgeFinset \ G.edgeFinset).card = n := by
      rw [hsdiff_eq, Finset.card_erase_of_mem he_s]; omega
    exact ih (delEdgeGraph T e.fst e.snd) hle' hcard' M'

/-- **Existence of a Combinatorial Planar Map**: every finite connected topologically planar
simple graph on `≥ 3` vertices admits a combinatorial `PlanarMap`. -/
theorem exists_planarMap_of_isTopologicallyPlanar_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hplan : G.IsTopologicallyPlanar) (hcard3 : 3 ≤ Fintype.card V) :
    Nonempty (PlanarMap G) := by
  classical
  by_cases hn4 : 4 ≤ Fintype.card V
  · have hGK : G.IsKuratowskiPlanar := (isTopologicallyPlanar_iff_isKuratowskiPlanar G).mp hplan
    obtain ⟨H, hGH, hHK, hmax⟩ := exists_maximal_isKuratowskiPlanar hGK
    have hn4' : 4 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
    have h2 : H.IsVertexConnected 2 :=
      isVertexConnected_two_of_maximal_isKuratowskiPlanar hHK hn4' hmax
    have h3 : H.IsVertexConnected 3 := by
      by_contra hnot3
      rw [isVertexConnected_iff] at hnot3
      push Not at hnot3
      have hcard_enat : (3 : ENat) + 1 ≤ ENat.card V := by
        rw [ENat.card_eq_coe_natCard]; exact_mod_cast hn4'
      obtain ⟨s, hs_lt, hdisc⟩ := hnot3 hcard_enat
      have hs_ge2 : (2 : ENat) ≤ s.encard := by
        by_contra hlt2; push Not at hlt2
        exact hdisc ((isVertexConnected_iff.mp h2).2 hlt2)
      have hs_eq2 : s.encard = 2 := by
        have hfin : s.Finite := Set.toFinite s
        rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
        have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
        have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
        exact_mod_cast (show s.ncard = 2 by omega)
      obtain ⟨x, y, hxy_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
      obtain ⟨hxy_adj, A, B, hAne, hBne, hdisj, hxA, hyA, hxB, hyB, hcov, hnoedge⟩ :=
        adj_of_two_separator_of_maximal_isKuratowskiPlanar hHK hn4' hmax hxy_ne hdisc
      have hcover_set : A ∪ B ∪ ({x, y} : Set V) = Set.univ := by
        ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
          iff_true]
        rcases hcov v with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have h1 : ∃ ν : ↥(A ∪ ({x, y} : Set V)) → ℂ,
          (H.induce (A ∪ {x, y})).IsPlanarDrawing ν
            (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
        exists_straightLine_planarDrawing_of_isKuratowskiPlanar
          (fun _ h ↦ h.isWagnerPlanar)
          (hHK.of_isTopologicalMinor (Copy.induce H _).isTopologicalMinor)
      have h2' : ∃ ν : ↥(B ∪ ({x, y} : Set V)) → ℂ,
          (H.induce (B ∪ {x, y})).IsPlanarDrawing ν
            (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
        exists_straightLine_planarDrawing_of_isKuratowskiPlanar
          (fun _ h ↦ h.isWagnerPlanar)
          (hHK.of_isTopologicalMinor (Copy.induce H _).isTopologicalMinor)
      obtain ⟨a, haA, b, hbB, htop⟩ := exists_isTopologicallyPlanar_sup_edge_of_two_separator
        hxy_adj hAne hBne hdisj hxA hyA hxB hyB hcover_set
        (fun a ha b hb hadj ↦ hnoedge hadj ha hb) h1 h2'
      have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj haA (h ▸ hbB)
      exact hmax a b hab_ne (fun hadj ↦ hnoedge hadj haA hbB) htop.isKuratowskiPlanar
    obtain ⟨MH⟩ := hHK.isWagnerPlanar.exists_planarMap_of_isVertexConnected_three h3
    exact planarMap_of_le_connected hGH hconn (by omega) MH
  · have hn3 : Fintype.card V = 3 := by omega
    let e : V ≃ Fin 3 := (Fintype.equivFin V).trans (finCongr hn3)
    let iso : (⊤ : SimpleGraph V) ≃g completeGraph (Fin 3) :=
      { toEquiv := e
        map_rel_iff' := fun {a b} ↦ by simp [e.injective.ne_iff] }
    have MK3 : PlanarMap (⊤ : SimpleGraph V) := k3PlanarMap.1.ofIso iso.symm
    exact planarMap_of_le_connected le_top hconn (by omega) MK3

end SubgraphPlanarMap

/-! ### 2. Planarization of a Topological 1-Planar Drawing -/

section Planarization

universe u
variable {V : Type u}

/-- Planarized data extracted from a 1-planar simple topological drawing of `G`: a finite set `X`
of crossing vertices, a topologically planar graph `G_×` on `V ⊕ X` where `X` is independent of
degree `4`, and a crossing pairing `(a, c), (b, d)` at each `x : X` whose union with the uncrossed
edges of `G_×` contains `G`. -/
structure Planarized1Planar (G : SimpleGraph V) where
  /-- Type of crossing vertices. -/
  X : Type u
  /-- Finiteness of the crossing vertex type. -/
  [instFintypeX : Fintype X]
  /-- Planarized simple graph on `V ⊕ X`. -/
  G_x : SimpleGraph (V ⊕ X)
  /-- `G_x` is topologically planar. -/
  planar : G_x.IsTopologicallyPlanar
  /-- No two crossing vertices are adjacent. -/
  no_xx : ∀ x₁ x₂ : X, ¬ G_x.Adj (Sum.inr x₁) (Sum.inr x₂)
  /-- Ordered 4-tuple `(a, c, b, d)` of real neighbors of each crossing `x`, pairing `(a, c)` and
  `(b, d)` as the two crossing edges. -/
  pair : X → (V × V) × (V × V)
  /-- The four endpoints `(a, c, b, d)` at each crossing `x` are pairwise distinct. -/
  pair_distinct : ∀ x : X,
    let a := (pair x).1.1; let c := (pair x).1.2
    let b := (pair x).2.1; let d := (pair x).2.2
    a ≠ c ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧ b ≠ d
  /-- Exact neighborhood of each crossing vertex `x` in `G_x`. -/
  adj_inr_iff : ∀ (x : X) (v : V),
    G_x.Adj (Sum.inr x) (Sum.inl v) ↔
      v = (pair x).1.1 ∨ v = (pair x).1.2 ∨ v = (pair x).2.1 ∨ v = (pair x).2.2
  /-- Every edge of `G` is either uncrossed in `G_x` or a crossed pair at some `x : X`. -/
  covers : ∀ ⦃u v : V⦄, G.Adj u v →
    G_x.Adj (Sum.inl u) (Sum.inl v) ∨
      ∃ x : X, s(u, v) = s((pair x).1.1, (pair x).1.2) ∨
        s(u, v) = s((pair x).2.1, (pair x).2.2)

/-- Typeclass synthesis of `Fintype P.X` for a `Planarized1Planar G`. -/
instance Planarized1Planar.fintypeX {V : Type*} {G : SimpleGraph V}
    (P : Planarized1Planar G) : Fintype P.X := P.instFintypeX

/-- Affine subpath of `γ : Path a b` from `0` to `t₀ ∈ (0, 1)`. -/
private noncomputable def pathPrefix {a b : ℂ} (γ : _root_.Path a b) (t₀ : I) :
    _root_.Path a (γ t₀) where
  toFun s := γ ⟨(s : ℝ) * (t₀ : ℝ),
    mul_nonneg s.2.1 t₀.2.1, by nlinarith [s.2.1, s.2.2, t₀.2.1, t₀.2.2]⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
    (continuous_subtype_val.mul continuous_const) _)
  source' := by simp
  target' := by simp

/-- Affine subpath of `γ : Path a b` from `t₀ ∈ (0, 1)` to `1`. -/
private noncomputable def pathSuffix {a b : ℂ} (γ : _root_.Path a b) (t₀ : I) :
    _root_.Path (γ t₀) b where
  toFun s := γ ⟨(t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)),
    by nlinarith [s.2.1, t₀.2.1, t₀.2.2],
    by nlinarith [s.2.1, s.2.2, t₀.2.1, t₀.2.2]⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
    (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)
  source' := by simp
  target' := by simp

private lemma pathPrefix_injective {a b : ℂ} {γ : _root_.Path a b} (hγ : Function.Injective γ)
    {t₀ : I} (ht₀ : (0 : ℝ) < (t₀ : ℝ)) : Function.Injective (pathPrefix γ t₀) := by
  intro s₁ s₂ h
  have h1 := congrArg Subtype.val (hγ h)
  dsimp only at h1
  exact Subtype.ext (mul_right_cancel₀ ht₀.ne' h1)

private lemma pathSuffix_injective {a b : ℂ} {γ : _root_.Path a b} (hγ : Function.Injective γ)
    {t₀ : I} (ht₀ : (t₀ : ℝ) < 1) : Function.Injective (pathSuffix γ t₀) := by
  intro s₁ s₂ h
  have h1 := congrArg Subtype.val (hγ h)
  dsimp only at h1
  have hpos : (1 : ℝ) - (t₀ : ℝ) ≠ 0 := by linarith
  exact Subtype.ext (mul_right_cancel₀ hpos (add_left_cancel h1))

private lemma pathPrefix_image_Ioo {a b : ℂ} (γ : _root_.Path a b) {t₀ : I}
    (ht₀0 : (0 : ℝ) < (t₀ : ℝ)) :
    pathPrefix γ t₀ '' Ioo (0 : I) 1 = γ '' Ioo (0 : I) t₀ := by
  ext z; constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨⟨(s : ℝ) * (t₀ : ℝ), mul_nonneg s.2.1 t₀.2.1,
      by nlinarith [s.2.1, s.2.2, t₀.2.1, t₀.2.2]⟩,
      ⟨by change (0 : ℝ) < (s : ℝ) * (t₀ : ℝ); exact mul_pos hs0 ht₀0,
       by change (s : ℝ) * (t₀ : ℝ) < (t₀ : ℝ); nlinarith [show (s : ℝ) < 1 from hs1]⟩, rfl⟩
  · rintro ⟨r, ⟨hr0, hrt⟩, rfl⟩
    have hr0' : (0 : ℝ) < (r : ℝ) := hr0
    have hrt' : (r : ℝ) < (t₀ : ℝ) := hrt
    let s : I := ⟨(r : ℝ) / (t₀ : ℝ), div_nonneg hr0'.le ht₀0.le,
      (div_le_one ht₀0).mpr hrt'.le⟩
    refine ⟨s, ⟨by change (0 : ℝ) < (r : ℝ) / (t₀ : ℝ); exact div_pos hr0' ht₀0,
      by change (r : ℝ) / (t₀ : ℝ) < 1; exact (div_lt_one ht₀0).mpr hrt'⟩, ?_⟩
    change γ ⟨(s : ℝ) * (t₀ : ℝ), _⟩ = γ r
    congr 1; apply Subtype.ext
    exact div_mul_cancel₀ _ ht₀0.ne'

private lemma pathSuffix_image_Ioo {a b : ℂ} (γ : _root_.Path a b) {t₀ : I}
    (ht₀1 : (t₀ : ℝ) < 1) :
    pathSuffix γ t₀ '' Ioo (0 : I) 1 = γ '' Ioo t₀ (1 : I) := by
  have h1t : (0 : ℝ) < 1 - (t₀ : ℝ) := by linarith
  ext z; constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hs0' : (0 : ℝ) < (s : ℝ) := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    refine ⟨⟨(t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)),
      by nlinarith [s.2.1, t₀.2.1, t₀.2.2], by nlinarith [s.2.1, s.2.2, t₀.2.1, t₀.2.2]⟩,
      ⟨by change (t₀ : ℝ) < (t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)); nlinarith,
       by change (t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)) < 1; nlinarith⟩, rfl⟩
  · rintro ⟨r, ⟨htr, hr1⟩, rfl⟩
    have htr' : (t₀ : ℝ) < (r : ℝ) := htr
    have hr1' : (r : ℝ) < 1 := hr1
    let s : I := ⟨((r : ℝ) - (t₀ : ℝ)) / (1 - (t₀ : ℝ)),
      div_nonneg (by linarith) h1t.le, (div_le_one h1t).mpr (by linarith)⟩
    refine ⟨s, ⟨by change (0 : ℝ) < ((r : ℝ) - (t₀ : ℝ)) / (1 - (t₀ : ℝ))
                   exact div_pos (by linarith) h1t,
      by change ((r : ℝ) - (t₀ : ℝ)) / (1 - (t₀ : ℝ)) < 1
         exact (div_lt_one h1t).mpr (by linarith)⟩, ?_⟩
    change γ ⟨(t₀ : ℝ) + (s : ℝ) * (1 - (t₀ : ℝ)), _⟩ = γ r
    congr 1; apply Subtype.ext
    change (t₀ : ℝ) + ((r : ℝ) - (t₀ : ℝ)) / (1 - (t₀ : ℝ)) * (1 - (t₀ : ℝ)) = (r : ℝ)
    rw [div_mul_cancel₀ _ h1t.ne']; ring

/-- **Planarization Theorem for 1-Planar Graphs**: every finite simple graph `G` with
`G.IsKPlanar 1` admits a `Planarized1Planar G`. -/
theorem exists_planarized_of_isKPlanar_one [Finite V] {G : SimpleGraph V}
    (h1p : G.IsKPlanar 1) : Nonempty (Planarized1Planar G) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨ν, γ, hD1⟩ := (isKPlanar_iff.mp h1p)
  obtain ⟨hD, hbound⟩ := isKPlanarDrawing_iff.mp hD1
  have hG := hD.isGoodDrawing
  -- Define the finite set `Xset` of crossing incidences `(s(e₁, e₂), z)`.
  let Xset : Set (Sym2 (Sym2 V) × ℂ) :=
    {q | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
      q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}
  have hXfin : Xset.Finite := by
    let F : V × V × V × V → Set (Sym2 (Sym2 V) × ℂ) := fun ⟨u, v, u', v'⟩ ↦
      if h : G.Adj u v ∧ G.Adj u' v' ∧ s(u, v) ≠ s(u', v') then
        Prod.mk s(s(u, v), s(u', v')) ''
          ((γ h.1 '' Ioo (0 : I) 1) ∩ (γ h.2.1 '' Ioo (0 : I) 1))
      else ∅
    refine ((Set.toFinite (Set.univ : Set (V × V × V × V))).biUnion (t := F) fun ⟨u, v, u', v'⟩ _ ↦
      ?_).subset ?_
    · dsimp only [F]; split_ifs with h
      · exact (hD.2.1 h.1 h.2.1 h.2.2).image _
      · exact Set.finite_empty
    · rintro ⟨p, z⟩ ⟨u, v, u', v', h, h', rfl, hne, hz⟩
      refine Set.mem_biUnion (Set.mem_univ (u, v, u', v')) ?_
      dsimp only [F]; split_ifs with hcond
      · exact ⟨z, hz, rfl⟩
      · exact (hcond ⟨h, h', hne⟩).elim
  let X := {q : Sym2 (Sym2 V) × ℂ // q ∈ Xset}
  let _ : Fintype X := hXfin.fintype
  -- Key uniqueness: each edge `e ∈ G.edgeSet` appears in at most ONE `x : X`!
  have hedge_unique_x : ∀ (e : Sym2 V), ∀ x₁ x₂ : X, e ∈ x₁.1.1 → e ∈ x₂.1.1 → x₁ = x₂ := by
    intro e x₁ x₂ hx₁ hx₂
    by_contra hne
    have he_mem : e ∈ G.edgeSet := by
      rcases x₁.2 with ⟨u, v, u', v', h, h', hq1, -, -⟩
      rw [hq1, Sym2.mem_iff] at hx₁
      rcases hx₁ with rfl | rfl <;> assumption
    have hle1 := hbound e he_mem
    rw [edgeCrossingCount_def] at hle1
    change {q : Sym2 (Sym2 V) × ℂ | q ∈ Xset ∧ e ∈ q.1}.ncard ≤ 1 at hle1
    have hsub : ({x₁.1, x₂.1} : Set (Sym2 (Sym2 V) × ℂ)) ⊆
        {q : Sym2 (Sym2 V) × ℂ | q ∈ Xset ∧ e ∈ q.1} := by
      intro q hq; rcases hq with rfl | rfl
      · exact ⟨x₁.2, hx₁⟩
      · exact ⟨x₂.2, hx₂⟩
    have hfin_e : {q : Sym2 (Sym2 V) × ℂ | q ∈ Xset ∧ e ∈ q.1}.Finite :=
      hXfin.subset fun _ h ↦ h.1
    have hcard2 : ({x₁.1, x₂.1} : Set _).ncard = 2 := Set.ncard_pair (Subtype.coe_ne_coe.mpr hne)
    have hle := Set.ncard_le_ncard hsub hfin_e
    omega
  -- Also distinct `x₁ ≠ x₂` have distinct crossing points `x₁.1.2 ≠ x₂.1.2`!
  have hz_inj : Function.Injective (fun x : X ↦ x.1.2) := by
    intro x₁ x₂ hzeq
    dsimp only at hzeq
    by_contra hne
    rcases x₁.2 with ⟨u₁, v₁, u₁', v₁', h₁, h₁', hq1, hne1, hz1, hz1'⟩
    rcases x₂.2 with ⟨u₂, v₂, u₂', v₂', h₂, h₂', hq2, hne2, hz2, hz2'⟩
    have he1_ne : s(u₁, v₁) ≠ s(u₂, v₂) := fun hEq ↦ hne (hedge_unique_x (s(u₁, v₁)) x₁ x₂
      (by rw [hq1]; simp) (by rw [hq2, hEq]; simp))
    have he1'_ne : s(u₁', v₁') ≠ s(u₂, v₂) := fun hEq ↦ hne (hedge_unique_x (s(u₁', v₁')) x₁ x₂
      (by rw [hq1]; simp) (by rw [hq2, hEq]; simp))
    have h3 := hD.2.2 h₁ h₁' h₂ hne1 he1_ne he1'_ne
    have hmem : x₁.1.2 ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₁' '' Ioo (0 : I) 1) ∩
        (γ h₂ '' Ioo (0 : I) 1) := ⟨⟨hz1, hz1'⟩, hzeq.symm ▸ hz2⟩
    rw [h3] at hmem; exact hmem
  -- For each `x : X`, choose canonical endpoints `pair x = ((a, c), (b, d))`.
  have hpair_ex : ∀ x : X, ∃ p : (V × V) × (V × V),
      ∃ (h1 : G.Adj p.1.1 p.1.2) (h2 : G.Adj p.2.1 p.2.2),
        x.1.1 = s(s(p.1.1, p.1.2), s(p.2.1, p.2.2)) ∧
        s(p.1.1, p.1.2) ≠ s(p.2.1, p.2.2) ∧
        x.1.2 ∈ (γ h1 '' Ioo (0 : I) 1) ∩ (γ h2 '' Ioo (0 : I) 1) ∧
        (p.1.1 ≠ p.1.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧
         p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) := by
    intro x
    rcases x.2 with ⟨a, c, b, d, h1, h2, hq1, hne, hz⟩
    have hdisj_ep : ∀ w : V, ¬ (w ∈ s(a, c) ∧ w ∈ s(b, d)) := fun w hw ↦
      Set.disjoint_left.mp (hG.2.2.2.2 h1 h2 hne ⟨w, hw⟩) hz.1 hz.2
    refine ⟨((a, c), (b, d)), h1, h2, hq1, hne, hz,
      h1.ne, fun h ↦ hdisj_ep a ⟨by simp, by dsimp only at h; simp [h]⟩,
      fun h ↦ hdisj_ep a ⟨by simp, by dsimp only at h; simp [h]⟩,
      fun h ↦ hdisj_ep c ⟨by simp, by dsimp only at h; simp [h]⟩,
      fun h ↦ hdisj_ep c ⟨by simp, by dsimp only at h; simp [h]⟩, h2.ne⟩
  let pair : X → (V × V) × (V × V) := fun x ↦ (hpair_ex x).choose
  have hpair_spec := fun x : X ↦ (hpair_ex x).choose_spec
  -- Define `G_x : SimpleGraph (V ⊕ X)`!
  let isCrossedEdge : Sym2 V → Prop := fun e ↦ ∃ x : X, e ∈ x.1.1
  let G_x : SimpleGraph (V ⊕ X) :=
    { Adj := fun a b ↦ match a, b with
        | Sum.inl u, Sum.inl v => G.Adj u v ∧ ¬ isCrossedEdge s(u, v)
        | Sum.inr x, Sum.inl v =>
            v = (pair x).1.1 ∨ v = (pair x).1.2 ∨ v = (pair x).2.1 ∨ v = (pair x).2.2
        | Sum.inl v, Sum.inr x =>
            v = (pair x).1.1 ∨ v = (pair x).1.2 ∨ v = (pair x).2.1 ∨ v = (pair x).2.2
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨fun a b h ↦ by
        cases a <;> cases b
        · dsimp only at h; exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨fun a h ↦ by
        cases a
        · dsimp only at h; exact h.1.ne rfl
        · exact h⟩ }
  -- Construct topological planar drawing `(ν_x, γ_x)` of `G_x`.
  let ν_x : V ⊕ X → ℂ := Sum.elim ν (fun x ↦ x.1.2)
  have hν_x_inj : Function.Injective ν_x := by
    rintro (u | x) (v | y) h
    · exact congrArg Sum.inl (hG.1 h)
    · exfalso
      dsimp only [ν_x, Sum.elim] at h
      obtain ⟨h1, _, _, _, hz, _⟩ := hpair_spec y
      exact hG.2.2.2.1 h1 u (by rw [h]; exact hz.1)
    · exfalso
      dsimp only [ν_x, Sum.elim] at h
      obtain ⟨h1, _, _, _, hz, _⟩ := hpair_spec x
      exact hG.2.2.2.1 h1 v (by rw [← h]; exact hz.1)
    · exact congrArg Sum.inr (hz_inj h)
  -- For each crossing `x : X`, pick `t₁, t₂ ∈ Ioo 0 1` where `γ h1 t₁ = x.1.2 = γ h2 t₂`.
  have hcross_t1 : ∀ x : X, ∃ t : I, t ∈ Ioo (0 : I) 1 ∧
      γ (hpair_spec x).choose t = x.1.2 := fun x ↦ by
    obtain ⟨t, ht, hEq⟩ := (hpair_spec x).choose_spec.choose_spec.2.2.1.1
    exact ⟨t, ht, hEq⟩
  have hcross_t2 : ∀ x : X, ∃ t : I, t ∈ Ioo (0 : I) 1 ∧
      γ (hpair_spec x).choose_spec.choose t = x.1.2 := fun x ↦ by
    obtain ⟨t, ht, hEq⟩ := (hpair_spec x).choose_spec.choose_spec.2.2.1.2
    exact ⟨t, ht, hEq⟩
  let t1 : X → I := fun x ↦ (hcross_t1 x).choose
  let t2 : X → I := fun x ↦ (hcross_t2 x).choose
  have ht1_spec := fun x : X ↦ (hcross_t1 x).choose_spec
  have ht2_spec := fun x : X ↦ (hcross_t2 x).choose_spec
  let halfPath (x : X) (v : V) (hv : G_x.Adj (Sum.inl v) (Sum.inr x)) :
      _root_.Path (ν v) x.1.2 :=
    if h1 : v = (pair x).1.1 then
      (pathPrefix (γ (hpair_spec x).choose) (t1 x)).cast (by rw [h1]) (ht1_spec x).2.symm
    else if h2 : v = (pair x).1.2 then
      (pathSuffix (γ (hpair_spec x).choose) (t1 x)).symm.cast (by rw [h2]) (ht1_spec x).2.symm
    else if h3 : v = (pair x).2.1 then
      (pathPrefix (γ (hpair_spec x).choose_spec.choose) (t2 x)).cast
        (by rw [h3]) (ht2_spec x).2.symm
    else
      have h4 : v = (pair x).2.2 := by
        rcases hv with h | h | h | h
        · exact (h1 h).elim
        · exact (h2 h).elim
        · exact (h3 h).elim
        · exact h
      (pathSuffix (γ (hpair_spec x).choose_spec.choose) (t2 x)).symm.cast
        (by rw [h4]) (ht2_spec x).2.symm
  have halfPath_inj : ∀ (x : X) (v : V) (hv : G_x.Adj (Sum.inl v) (Sum.inr x)),
      Function.Injective (halfPath x v hv) := by
    intro x v hv
    dsimp only [halfPath]
    split_ifs with h1 h2 h3
    · exact pathPrefix_injective (hG.2.1 _) (ht1_spec x).1.1
    · exact (pathSuffix_injective (hG.2.1 _) (ht1_spec x).1.2).comp (fun a b h ↦ by
        apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this; linarith)
    · exact pathPrefix_injective (hG.2.1 _) (ht2_spec x).1.1
    · exact (pathSuffix_injective (hG.2.1 _) (ht2_spec x).1.2).comp (fun a b h ↦ by
        apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this; linarith)
  -- Tag every `G_x`-edge with its original `G`-edge `origEdge` and exact open-interior image!
  have hsymm_Ioo : ∀ {a b : ℂ} (p : _root_.Path a b),
      p.symm '' Ioo (0 : I) 1 = p '' Ioo (0 : I) 1 := fun p ↦ by
    ext z; constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨σ s, ⟨by change (0 : ℝ) < 1 - (s : ℝ); linarith [show (s : ℝ) < 1 from hs1],
        by change 1 - (s : ℝ) < 1; linarith [show (0 : ℝ) < (s : ℝ) from hs0]⟩, rfl⟩
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨σ s, ⟨by change (0 : ℝ) < 1 - (s : ℝ); linarith [show (s : ℝ) < 1 from hs1],
        by change 1 - (s : ℝ) < 1; linarith [show (0 : ℝ) < (s : ℝ) from hs0]⟩, ?_⟩
      simp [_root_.Path.symm_apply]
  have halfPath_sub : ∀ (x : X) (v : V) (hv : G_x.Adj (Sum.inl v) (Sum.inr x)),
      let h1 := (hpair_spec x).choose
      let h2 := (hpair_spec x).choose_spec.choose
      (v = (pair x).1.1 ∧ halfPath x v hv '' Ioo (0 : I) 1 = γ h1 '' Ioo (0 : I) (t1 x)) ∨
      (v = (pair x).1.2 ∧ halfPath x v hv '' Ioo (0 : I) 1 = γ h1 '' Ioo (t1 x) (1 : I)) ∨
      (v = (pair x).2.1 ∧ halfPath x v hv '' Ioo (0 : I) 1 = γ h2 '' Ioo (0 : I) (t2 x)) ∨
      (v = (pair x).2.2 ∧ halfPath x v hv '' Ioo (0 : I) 1 = γ h2 '' Ioo (t2 x) (1 : I)) := by
    intro x v hv h1 h2
    dsimp only [halfPath]
    split_ifs with c1 c2 c3
    · left; exact ⟨c1, by simpa using pathPrefix_image_Ioo (γ h1) (ht1_spec x).1.1⟩
    · right; left; refine ⟨c2, ?_⟩
      change (pathSuffix (γ h1) (t1 x)).symm '' Ioo (0 : I) 1 = _
      rw [hsymm_Ioo, pathSuffix_image_Ioo (γ h1) (ht1_spec x).1.2]
    · right; right; left
      exact ⟨c3, by simpa using pathPrefix_image_Ioo (γ h2) (ht2_spec x).1.1⟩
    · right; right; right
      have c4 : v = (pair x).2.2 := by
        rcases hv with h | h | h | h
        · exact (c1 h).elim
        · exact (c2 h).elim
        · exact (c3 h).elim
        · exact h
      refine ⟨c4, ?_⟩
      change (pathSuffix (γ h2) (t2 x)).symm '' Ioo (0 : I) 1 = _
      rw [hsymm_Ioo, pathSuffix_image_Ioo (γ h2) (ht2_spec x).1.2]
  -- Define `γ_raw` for every adjacency `G_x.Adj a b` (reversal-symmetric on `X`).
  let γ_raw : ∀ ⦃a b : V ⊕ X⦄, G_x.Adj a b → _root_.Path (ν_x a) (ν_x b) := fun a b h ↦
    match a, b, h with
    | Sum.inl _, Sum.inl _, h => γ h.1
    | Sum.inl v, Sum.inr x, h => halfPath x v h
    | Sum.inr x, Sum.inl v, h => (halfPath x v h).symm
    | Sum.inr _, Sum.inr _, h => False.elim h
  have hγ_raw_inj : ∀ ⦃a b : V ⊕ X⦄ (h : G_x.Adj a b), Function.Injective (γ_raw h) := by
    rintro (u | x) (v | y) h
    · exact hG.2.1 h.1
    · exact halfPath_inj y u h
    · exact (halfPath_inj x v h).comp (fun a b hab ↦ by
        apply Subtype.ext; have := congrArg Subtype.val hab; dsimp at this; linarith)
    · exact False.elim h
  have hγ_raw_symm : ∀ ⦃a b : V ⊕ X⦄ (h : G_x.Adj a b),
      range (γ_raw h.symm) = range (γ_raw h) := by
    rintro (u | x) (v | y) h
    · exact hG.2.2.1 h.1
    · exact _root_.Path.symm_range (halfPath y u h)
    · exact (_root_.Path.symm_range (halfPath x v h)).symm
    · exact False.elim h
  -- Helper: every `halfPath x v h '' Ioo 0 1` lies inside one of `x`'s two `G`-edge curves and
  -- avoids `x.1.2` (and hence `s(u, v) ∉ x'.1.1` whenever `x'.1.2` lies in the half-path interior).
  have hhalf_orig : ∀ (x : X) (v : V) (hv : G_x.Adj (Sum.inl v) (Sum.inr x)),
      ∃ (u₁ u₂ : V) (hG_e : G.Adj u₁ u₂),
        s(u₁, u₂) ∈ x.1.1 ∧
        halfPath x v hv '' Ioo (0 : I) 1 ⊆ γ hG_e '' Ioo (0 : I) 1 ∧
        x.1.2 ∉ halfPath x v hv '' Ioo (0 : I) 1 := by
    intro x v hv
    have hq1 := (hpair_spec x).choose_spec.choose_spec.1
    rcases halfPath_sub x v hv with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · refine ⟨(pair x).1.1, (pair x).1.2, (hpair_spec x).choose,
        hq1.symm ▸ Sym2.mem_mk_left _ _,
        heq ▸ Set.image_mono (Set.Ioo_subset_Ioo_right (ht1_spec x).1.2.le), fun hx ↦ ?_⟩
      rw [heq] at hx; rcases hx with ⟨s, hs, hEq⟩
      exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (ht1_spec x).2.symm)) ▸ hs.2)
    · refine ⟨(pair x).1.1, (pair x).1.2, (hpair_spec x).choose,
        hq1.symm ▸ Sym2.mem_mk_left _ _,
        heq ▸ Set.image_mono (Set.Ioo_subset_Ioo_left (ht1_spec x).1.1.le), fun hx ↦ ?_⟩
      rw [heq] at hx; rcases hx with ⟨s, hs, hEq⟩
      exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (ht1_spec x).2.symm)) ▸ hs.1)
    · refine ⟨(pair x).2.1, (pair x).2.2, (hpair_spec x).choose_spec.choose,
        hq1.symm ▸ Sym2.mem_mk_right _ _,
        heq ▸ Set.image_mono (Set.Ioo_subset_Ioo_right (ht2_spec x).1.2.le), fun hx ↦ ?_⟩
      rw [heq] at hx; rcases hx with ⟨s, hs, hEq⟩
      exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (ht2_spec x).2.symm)) ▸ hs.2)
    · refine ⟨(pair x).2.1, (pair x).2.2, (hpair_spec x).choose_spec.choose,
        hq1.symm ▸ Sym2.mem_mk_right _ _,
        heq ▸ Set.image_mono (Set.Ioo_subset_Ioo_left (ht2_spec x).1.1.le), fun hx ↦ ?_⟩
      rw [heq] at hx; rcases hx with ⟨s, hs, hEq⟩
      exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (ht2_spec x).2.symm)) ▸ hs.1)
  have hγ_raw_sub : ∀ ⦃a b : V ⊕ X⦄ (h : G_x.Adj a b),
      ∃ (u v : V) (hG_uv : G.Adj u v),
        γ_raw h '' Ioo (0 : I) 1 ⊆ γ hG_uv '' Ioo (0 : I) 1 ∧
        (∀ x : X, x.1.2 ∈ γ_raw h '' Ioo (0 : I) 1 → s(u, v) ∉ x.1.1) := by
    rintro (u | x) (v | y) h
    · refine ⟨u, v, h.1, Subset.rfl, fun x _ hmem ↦ h.2 ⟨x, hmem⟩⟩
    · obtain ⟨u₁, u₂, hG_e, hmem, hsub, hnot⟩ := hhalf_orig y u h
      refine ⟨u₁, u₂, hG_e, hsub, fun x hx hmem' ↦ ?_⟩
      exact hnot (hedge_unique_x _ x y hmem' hmem ▸ hx)
    · obtain ⟨u₁, u₂, hG_e, hmem, hsub, hnot⟩ := hhalf_orig x v h
      have hsame_img : γ_raw h '' Ioo (0 : I) 1 = halfPath x v h '' Ioo (0 : I) 1 :=
        hsymm_Ioo (halfPath x v h)
      refine ⟨u₁, u₂, hG_e, hsame_img ▸ hsub, fun x' hx' hmem' ↦ ?_⟩
      rw [hsame_img] at hx'
      exact hnot (hedge_unique_x _ x' x hmem' hmem ▸ hx')
    · exact False.elim h
  have hplanar_Gx : G_x.IsPlanarDrawing ν_x γ_raw := by
    rw [isPlanarDrawing_iff]
    refine ⟨hν_x_inj, hγ_raw_inj, hγ_raw_symm, ?_, ?_⟩
    · -- No vertex `ν_x w` lies in `γ_raw h '' Ioo 0 1`.
      intro a b h w hw
      obtain ⟨u, v, hG_uv, hsub, hnotx⟩ := hγ_raw_sub h
      rcases w with wv | wx
      · exact hG.2.2.2.1 hG_uv wv (hsub hw)
      · have hnot_in := hnotx wx hw
        obtain ⟨h1, h2, hq1, hne12, hz, -⟩ := hpair_spec wx
        have hne1 : s(u, v) ≠ s((pair wx).1.1, (pair wx).1.2) := fun hEq ↦
          hnot_in (hq1.symm ▸ hEq ▸ Sym2.mem_mk_left _ _)
        have hne2 : s(u, v) ≠ s((pair wx).2.1, (pair wx).2.2) := fun hEq ↦
          hnot_in (hq1.symm ▸ hEq ▸ Sym2.mem_mk_right _ _)
        have h3 := hD.2.2 hG_uv h1 h2 hne1 hne2 hne12
        have hmem : wx.1.2 ∈ (γ hG_uv '' Ioo (0 : I) 1) ∩ (γ h1 '' Ioo (0 : I) 1) ∩
            (γ h2 '' Ioo (0 : I) 1) := ⟨⟨hsub hw, hz.1⟩, hz.2⟩
        rw [h3] at hmem; exact hmem
    · -- Distinct edges `s(a, b) ≠ s(a', b')` of `G_x` have disjoint open interiors.
      intro a b a' b' h₁ h₂ hne_e
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨u₁, v₁, hG₁, hsub1, hnotx1⟩ := hγ_raw_sub h₁
      obtain ⟨u₂, v₂, hG₂, hsub2, hnotx2⟩ := hγ_raw_sub h₂
      by_cases hsame_orig : s(u₁, v₁) = s(u₂, v₂)
      · -- Same original `G`-edge: MUST be the two opposite halves of the SAME crossing `x`!
        -- Same original `G`-edge: cannot be two distinct uncrossed edges or mixed uncrossed/half.
        -- Check all cases on `(a, b)` and `(a', b')`!
        have h_half_disj : ∀ (x : X) (w₁ w₂ : V)
            (hw₁ : G_x.Adj (Sum.inl w₁) (Sum.inr x))
            (hw₂ : G_x.Adj (Sum.inl w₂) (Sum.inr x)), w₁ ≠ w₂ →
            z ∈ halfPath x w₁ hw₁ '' Ioo (0 : I) 1 →
            z ∈ halfPath x w₂ hw₂ '' Ioo (0 : I) 1 → False := by
          intro x w₁ w₂ hw₁ hw₂ hwne h1z h2z
          have hdist := (hpair_spec x).choose_spec.choose_spec.2.2.2
          have hne_12 := (hpair_spec x).choose_spec.choose_spec.2.1
          have h1_eq := (hpair_spec x).choose_spec.choose_spec.1
          have hdisj_t1 : Disjoint (γ (hpair_spec x).choose '' Ioo (0 : I) (t1 x))
              (γ (hpair_spec x).choose '' Ioo (t1 x) (1 : I)) := by
            rw [Set.disjoint_left]; rintro p ⟨s, hs, rfl⟩ ⟨r, hr, hEq⟩
            have hsr : (r : ℝ) = (s : ℝ) := congrArg Subtype.val (hG.2.1 _ hEq)
            linarith [show (s : ℝ) < (t1 x : ℝ) from hs.2, show (t1 x : ℝ) < (r : ℝ) from hr.1]
          have hdisj_t2 : Disjoint (γ (hpair_spec x).choose_spec.choose '' Ioo (0 : I) (t2 x))
              (γ (hpair_spec x).choose_spec.choose '' Ioo (t2 x) (1 : I)) := by
            rw [Set.disjoint_left]; rintro p ⟨s, hs, rfl⟩ ⟨r, hr, hEq⟩
            have hsr : (r : ℝ) = (s : ℝ) := congrArg Subtype.val (hG.2.1 _ hEq)
            linarith [show (s : ℝ) < (t2 x : ℝ) from hs.2, show (t2 x : ℝ) < (r : ℝ) from hr.1]
          have hcross_only : ∀ p, p ∈ (γ (hpair_spec x).choose '' Ioo (0 : I) 1) ∩
              (γ (hpair_spec x).choose_spec.choose '' Ioo (0 : I) 1) → p = x.1.2 := by
            intro p hp
            let q' : X := ⟨(s(s((pair x).1.1, (pair x).1.2), s((pair x).2.1, (pair x).2.2)), p),
              ⟨(pair x).1.1, (pair x).1.2, (pair x).2.1, (pair x).2.2,
                (hpair_spec x).choose, (hpair_spec x).choose_spec.choose, rfl, hne_12, hp⟩⟩
            have hqx : q' = x := hedge_unique_x (s((pair x).1.1, (pair x).1.2)) q' x
              (Sym2.mem_mk_left _ _) (h1_eq.symm ▸ Sym2.mem_mk_left _ _)
            exact congrArg (fun y : X ↦ y.1.2) hqx
          rcases halfPath_sub x w₁ hw₁ with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;>
            rcases halfPath_sub x w₂ hw₂ with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩
          all_goals try exact hwne rfl
          all_goals rw [e1] at h1z; rw [e2] at h2z
          · exact Set.disjoint_left.mp hdisj_t1 h1z h2z
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_right (ht1_spec x).1.2.le) h1z,
               Set.image_mono (Set.Ioo_subset_Ioo_right (ht2_spec x).1.2.le) h2z⟩
            rcases h1z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.2)
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_right (ht1_spec x).1.2.le) h1z,
               Set.image_mono (Set.Ioo_subset_Ioo_left (ht2_spec x).1.1.le) h2z⟩
            rcases h1z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.2)
          · exact Set.disjoint_left.mp hdisj_t1 h2z h1z
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_left (ht1_spec x).1.1.le) h1z,
               Set.image_mono (Set.Ioo_subset_Ioo_right (ht2_spec x).1.2.le) h2z⟩
            rcases h1z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.1)
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_left (ht1_spec x).1.1.le) h1z,
               Set.image_mono (Set.Ioo_subset_Ioo_left (ht2_spec x).1.1.le) h2z⟩
            rcases h1z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.1)
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_right (ht1_spec x).1.2.le) h2z,
               Set.image_mono (Set.Ioo_subset_Ioo_right (ht2_spec x).1.2.le) h1z⟩
            rcases h2z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.2)
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_left (ht1_spec x).1.1.le) h2z,
               Set.image_mono (Set.Ioo_subset_Ioo_right (ht2_spec x).1.2.le) h1z⟩
            rcases h2z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.1)
          · exact Set.disjoint_left.mp hdisj_t2 h1z h2z
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_right (ht1_spec x).1.2.le) h2z,
               Set.image_mono (Set.Ioo_subset_Ioo_left (ht2_spec x).1.1.le) h1z⟩
            rcases h2z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.2)
          · have hz_eq := hcross_only z
              ⟨Set.image_mono (Set.Ioo_subset_Ioo_left (ht1_spec x).1.1.le) h2z,
               Set.image_mono (Set.Ioo_subset_Ioo_left (ht2_spec x).1.1.le) h1z⟩
            rcases h2z with ⟨s, hs, hEq⟩
            exact lt_irrefl _ ((hG.2.1 _ (hEq.trans (hz_eq.trans (ht1_spec x).2.symm))) ▸ hs.1)
          · exact Set.disjoint_left.mp hdisj_t2 h2z h1z
        have hcase_edge : ∀ ⦃p q : V ⊕ X⦄ (hpq : G_x.Adj p q),
            (∃ (u v : V) (hG_uv : G.Adj u v), p = Sum.inl u ∧ q = Sum.inl v ∧
              ¬ isCrossedEdge s(u, v) ∧ γ_raw hpq '' Ioo (0 : I) 1 = γ hG_uv '' Ioo (0 : I) 1) ∨
            (∃ (x : X) (w : V) (hw : G_x.Adj (Sum.inl w) (Sum.inr x)),
              s(p, q) = s(Sum.inl w, Sum.inr x) ∧
              γ_raw hpq '' Ioo (0 : I) 1 = halfPath x w hw '' Ioo (0 : I) 1) := by
          rintro (u | x) (v | y) hpq
          · exact Or.inl ⟨u, v, hpq.1, rfl, rfl, hpq.2, rfl⟩
          · exact Or.inr ⟨y, u, hpq, rfl, rfl⟩
          · exact Or.inr ⟨x, v, hpq, Sym2.eq_swap, hsymm_Ioo _⟩
          · exact False.elim hpq
        have hcross_of_half : ∀ (x : X) (w : V) (hw : G_x.Adj (Sum.inl w) (Sum.inr x)),
            ∀ (a' b' : V) (h' : G.Adj a' b'),
              (halfPath x w hw '' Ioo (0 : I) 1 ∩ γ h' '' Ioo (0 : I) 1).Nonempty →
              isCrossedEdge s(a', b') := by
          intro x w hw a' b' h' ⟨p, hp1, hp2⟩
          obtain ⟨a0, b0, h0, hmem0, hsub0, -⟩ := hhalf_orig x w hw
          by_cases hEq : s(a', b') = s(a0, b0)
          · exact ⟨x, hEq ▸ hmem0⟩
          · exact ⟨⟨(s(s(a0, b0), s(a', b')), p),
              ⟨a0, b0, a', b', h0, h', rfl, Ne.symm hEq, hsub0 hp1, hp2⟩⟩, by simp⟩
        rcases hcase_edge h₁ with ⟨u, v, _, rfl, rfl, hnc1, himg1⟩ | ⟨x₁, w₁, hw₁, hs1, himg1⟩
        · rcases hcase_edge h₂ with ⟨u', v', _, rfl, rfl, hnc2, himg2⟩ | ⟨x₂, w₂, hw₂, hs2, himg2⟩
          · by_cases hEq : s(u, v) = s(u', v')
            · apply hne_e
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · exact hnc1 ⟨⟨(s(s(u, v), s(u', v')), z),
                ⟨u, v, u', v', h₁.1, h₂.1, rfl, hEq, hz1, hz2⟩⟩, by simp⟩
          · exact hnc1 (hcross_of_half x₂ w₂ hw₂ u v h₁.1 ⟨z, himg2 ▸ hz2, hz1⟩)
        · rcases hcase_edge h₂ with ⟨u', v', _, rfl, rfl, hnc2, himg2⟩ | ⟨x₂, w₂, hw₂, hs2, himg2⟩
          · exact hnc2 (hcross_of_half x₁ w₁ hw₁ u' v' h₂.1 ⟨z, himg1 ▸ hz1, hz2⟩)
          · by_cases hxEq : x₁ = x₂
            · subst hxEq
              have hwne : w₁ ≠ w₂ := fun h ↦ by
                subst h; exact hne_e (hs1.trans hs2.symm)
              exact h_half_disj x₁ w₁ w₂ hw₁ hw₂ hwne (himg1 ▸ hz1) (himg2 ▸ hz2)
            · obtain ⟨p1, q1, hpq1, hm1, hsub1', -⟩ := hhalf_orig x₁ w₁ hw₁
              obtain ⟨p2, q2, hpq2, hm2, hsub2', -⟩ := hhalf_orig x₂ w₂ hw₂
              have hne12 : s(p1, q1) ≠ s(p2, q2) := fun hEq ↦
                hxEq (hedge_unique_x _ x₁ x₂ hm1 (hEq ▸ hm2))
              let q_new : X := ⟨(s(s(p1, q1), s(p2, q2)), z),
                ⟨p1, q1, p2, q2, hpq1, hpq2, rfl, hne12,
                  hsub1' (himg1 ▸ hz1), hsub2' (himg2 ▸ hz2)⟩⟩
              have hq1 : q_new = x₁ := hedge_unique_x _ q_new x₁ (by simp [q_new]) hm1
              have hq2 : q_new = x₂ := hedge_unique_x _ q_new x₂ (by simp [q_new]) hm2
              exact hxEq (hq1.symm.trans hq2)
      · -- Different original `G`-edges meeting at `z`, contradicting `hnotx1`.
        let q_z : X := ⟨(s(s(u₁, v₁), s(u₂, v₂)), z),
          ⟨u₁, v₁, u₂, v₂, hG₁, hG₂, rfl, hsame_orig, hsub1 hz1, hsub2 hz2⟩⟩
        exact hnotx1 q_z hz1 (by simp [q_z])
  refine ⟨{
    X := X
    G_x := G_x
    planar := isTopologicallyPlanar_iff.mpr ⟨ν_x, γ_raw, hplanar_Gx⟩
    no_xx := fun _ _ h ↦ h
    pair := pair
    pair_distinct := fun x ↦ (hpair_spec x).choose_spec.choose_spec.2.2.2
    adj_inr_iff := fun _ _ ↦ Iff.rfl
    covers := fun u v huv ↦ by
      by_cases hc : isCrossedEdge s(u, v)
      · right
        obtain ⟨x, hx⟩ := hc
        refine ⟨x, ?_⟩
        rw [(hpair_spec x).choose_spec.choose_spec.1, Sym2.mem_iff] at hx
        exact hx
      · left; exact ⟨huv, hc⟩ }⟩

end Planarization

/-! ### 3. Augmenting a Connected Planar Map on `V ⊕ X` to `2`-Connectivity -/

section TwoConnectAugment

variable {V X : Type*}

/-- Every face of a connected planar map on a graph with a cut vertex `w` that separates `A` and
`B` contains a corner passing from `A` through `w` to `B`. -/
private lemma exists_cut_face_real_chord [Fintype V] [Finite X]
    {G : SimpleGraph (V ⊕ X)} (M : PlanarMap G) (hconn : G.Connected)
    (hno_xx : ∀ x₁ x₂ : X, ¬ G.Adj (Sum.inr x₁) (Sum.inr x₂))
    (hdeg4 : ∀ x : X, (G.neighborSet (Sum.inr x)).ncard = 4)
    (hcardV : 3 ≤ Fintype.card V)
    (hnot2 : ¬ G.IsVertexConnected 2) :
    ∃ (d₁ d₂ : G.Dart) (u₁ u₂ : V),
      M.SameFace d₁ d₂ ∧ d₁.fst = Sum.inl u₁ ∧ d₂.fst = Sum.inl u₂ ∧
      u₁ ≠ u₂ ∧ ¬ G.Adj (Sum.inl u₁) (Sum.inl u₂) := by
  classical
  cases nonempty_fintype X
  -- Since `G` is connected and `|V ⊕ X| ≥ 3`, `¬ G.IsVertexConnected 2` yields a cut vertex `w`!
  have hcard3 : 3 ≤ Fintype.card (V ⊕ X) := by rw [Fintype.card_sum]; omega
  rw [isVertexConnected_iff] at hnot2
  push Not at hnot2
  have hcard_enat : (2 : ENat) + 1 ≤ ENat.card (V ⊕ X) := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard3
  obtain ⟨s, hs_lt, hdisc⟩ := hnot2 hcard_enat
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hconn_top : (G.induce (∅ : Set (V ⊕ X))ᶜ).Connected := by
      have e : G.induce (∅ : Set (V ⊕ X))ᶜ ≃g G :=
        { toEquiv := Equiv.ofBijective Subtype.val
            ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, Set.notMem_empty x⟩, rfl⟩⟩
          map_rel_iff' := fun {a b} ↦ Iff.rfl }
      exact (e.symm.connected_iff).mp hconn
    exact hdisc hconn_top.preconnected
  have hs_card1 : s.ncard = 1 := by
    have hfin := Set.toFinite s
    rw [← hfin.cast_ncard_eq] at hs_lt
    have hlt2 : s.ncard < 2 := by exact_mod_cast hs_lt
    have hpos : 0 < s.ncard := (Set.ncard_pos hfin).mpr hs_ne
    omega
  obtain ⟨w, rfl⟩ := Set.ncard_eq_one.mp hs_card1
  -- Pick a connected component `A` of `G - w`; then `A` and `B = {w}ᶜ \ A` are both nonempty.
  have hne_compl : ({w}ᶜ : Set (V ⊕ X)).Nonempty := by
    have hlt : ({w} : Set (V ⊕ X)).ncard < (Set.univ : Set (V ⊕ X)).ncard := by
      rw [Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
    have hss : ({w} : Set (V ⊕ X)) ⊂ Set.univ :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ by
        rw [hEq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨z, _, hzw⟩ := Set.exists_of_ssubset hss
    exact ⟨z, hzw⟩
  obtain ⟨a₀, ha₀⟩ := hne_compl
  let G_w := G.induce ({w}ᶜ : Set (V ⊕ X))
  let A : Set (V ⊕ X) := {z | ∃ hz : z ≠ w, G_w.Reachable ⟨a₀, ha₀⟩ ⟨z, hz⟩}
  let B : Set (V ⊕ X) := {z | z ≠ w ∧ z ∉ A}
  have hAne : A.Nonempty := ⟨a₀, ha₀, Reachable.refl _⟩
  have hBne : B.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hdisc
    intro x y
    have hx : x.1 ∈ A := by
      by_contra hnx; exact Set.eq_empty_iff_forall_notMem.mp hemp x.1 ⟨x.2, hnx⟩
    have hy : y.1 ∈ A := by
      by_contra hny; exact Set.eq_empty_iff_forall_notMem.mp hemp y.1 ⟨y.2, hny⟩
    exact hx.choose_spec.symm.trans hy.choose_spec
  have hno_AB : ∀ ⦃x y : V ⊕ X⦄, x ∈ A → y ∈ B → ¬ G.Adj x y := fun x y hx hy hadj ↦
    hy.2 ⟨hy.1, hx.choose_spec.trans (Adj.reachable hadj)⟩
  -- Since `G` is connected, `w` has at least one neighbor in `A` and at least one neighbor in `B`.
  have hw_adj_A : ∃ a ∈ A, G.Adj w a := by
    obtain ⟨a, ha⟩ := hAne; obtain ⟨p⟩ := hconn a w
    have hback : ∀ {u v : V ⊕ X} (q : G.Walk u v), v = w → u ∈ A → ∃ z ∈ A, G.Adj w z := by
      intro u v q; induction q with
      | nil => intro hvw hu; exact (hu.choose hvw).elim
      | @cons c d e hcd tail ih =>
        intro hew hc
        by_cases hdw : d = w
        · subst hdw; exact ⟨c, hc, hcd.symm⟩
        · exact ih hew ⟨hdw, hc.choose_spec.trans (Adj.reachable hcd)⟩
    exact hback p rfl ha
  have hw_adj_B : ∃ b ∈ B, G.Adj w b := by
    obtain ⟨b, hb⟩ := hBne; obtain ⟨p⟩ := hconn b w
    have hback : ∀ {u v : V ⊕ X} (q : G.Walk u v), v = w → u ∈ B → ∃ z ∈ B, G.Adj w z := by
      intro u v q; induction q with
      | nil => intro hvw hu; exact (hu.1 hvw).elim
      | @cons c d e hcd tail ih =>
        intro hew hc
        by_cases hdw : d = w
        · subst hdw; exact ⟨c, hc, hcd.symm⟩
        · have hdB : d ∈ B := ⟨hdw, fun hdA ↦ hno_AB hdA hc hcd.symm⟩
          exact ih hew hdB
    exact hback p rfl hb
  obtain ⟨a, haA, hwa⟩ := hw_adj_A
  obtain ⟨b, hbB, hwb⟩ := hw_adj_B
  -- Around `w` in `M.rot`, find a transition `d₁` (`d₁.snd ∈ A`) → `d₂ = M.rot d₁` (`d₂.snd ∈ B`)!
  let d_a : G.Dart := ⟨(w, a), hwa⟩
  let d_b : G.Dart := ⟨(w, b), hwb⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (M.rot ^ k) d_a = d_b :=
    (M.sameCycle_of_fst_eq d_a d_b rfl).exists_nat_pow_eq
  let S : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦ ((M.rot ^ i) d_a).snd ∈ B
  have hSne : S.Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hk]⟩⟩
  let j := S.min' hSne
  have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  have hj_pos : 1 ≤ j := by
    by_contra h0; have hj0 : j = 0 := by omega
    have hjB : ((M.rot ^ j) d_a).snd ∈ B := hj_mem.2
    rw [hj0, pow_zero, Perm.one_apply] at hjB
    exact hjB.2 haA
  have hpow_fst : ∀ n : ℕ, ((M.rot ^ n) d_a).fst = w := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  let dA := (M.rot ^ (j - 1)) d_a
  let dB := (M.rot ^ j) d_a
  have hdA_fst : dA.fst = w := hpow_fst (j - 1)
  have hdB_fst : dB.fst = w := hpow_fst j
  have hrot_AB : M.rot dA = dB := by
    dsimp only [dA, dB]; rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hj_pos]
  have hdB_inB : dB.snd ∈ B := hj_mem.2
  have hdA_inA : dA.snd ∈ A := by
    have hnotB : dA.snd ∉ B := fun hB ↦ by
      have hmem' : j - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj_mem.1; omega), hB⟩
      have := Finset.min'_le S (j - 1) hmem'; omega
    have hne : dA.snd ≠ w := hdA_fst ▸ dA.adj.ne.symm
    by_contra hnotA; exact hnotB ⟨hne, hnotA⟩
  -- Now `dA.symm` (tail `dA.snd ∈ A`) and `M.facePerm dB` (tail `dB.snd ∈ B`) are on the SAME face!
  have hstep1 : M.facePerm dA.symm = dB := by
    rw [M.facePerm_apply, Dart.symm_symm, hrot_AB]
  have hsf_AB : M.SameFace dA.symm (M.facePerm dB) :=
    ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two, Perm.mul_apply, hstep1]⟩
  -- Helper: from any dart `d` with `d.fst ∈ A` (resp. `B`), step along the same face by 0 or 1
  -- step to a dart with REAL tail in `A` (resp. `B`)!
  have hreal_in_side : ∀ (Side : Set (V ⊕ X)), (∀ z ∈ Side, z ≠ w) →
      (∀ ⦃x y : V ⊕ X⦄, x ∈ Side → y ≠ w → G.Adj x y → y ∈ Side) →
      ∀ d : G.Dart, d.fst ∈ Side →
      ∃ (d' : G.Dart) (u : V), M.SameFace d d' ∧ d'.fst = Sum.inl u ∧ Sum.inl u ∈ Side := by
    intro Side hSide_ne hSide_closed d hd
    cases hfst : d.fst with
    | inl u => exact ⟨d, u, M.sameFace_refl d, hfst, hfst ▸ hd⟩
    | inr x =>
      -- If `d.snd = w`, step backward along `M.facePerm⁻¹`; otherwise step forward.
      by_cases hdw : d.snd = w
      · let dp := M.facePerm⁻¹ d
        have hstep : M.facePerm dp = d := Equiv.apply_symm_apply M.facePerm d
        have hdp_snd : dp.snd = Sum.inr x := by rw [← M.facePerm_fst, hstep, hfst]
        have hdp_fst_ne_x : ∀ y : X, dp.fst ≠ Sum.inr y := fun y h ↦
          hno_xx y x (h ▸ hdp_snd ▸ dp.adj)
        cases hpf : dp.fst with
        | inr y => exact (hdp_fst_ne_x y hpf).elim
        | inl u =>
          have hne_w : Sum.inl u ≠ w := by
            intro huw
            have hd_eq : d = dp.symm := by ext <;> simp [hfst, hdw, hpf, huw, hdp_snd]
            have hfix : M.rot dp.symm = dp.symm := by
              rw [← M.facePerm_apply, hstep, hd_eq]
            have hsub : G.neighborSet (Sum.inr x) ⊆ {dp.fst} := by
              intro z hz
              obtain ⟨m, hm⟩ := M.sameCycle_of_fst_eq dp.symm ⟨(Sum.inr x, z), hz⟩ hdp_snd
              have hfixk : ∀ k : ℤ, (M.rot ^ k) dp.symm = dp.symm := fun k ↦
                Int.induction_on k rfl
                  (fun n ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
                  (fun n ih ↦ by
                    have hinv : M.rot⁻¹ dp.symm = dp.symm :=
                      (Equiv.symm_apply_eq M.rot).mpr hfix.symm
                    rw [zpow_sub_one, Perm.mul_apply, hinv, ih])
              rw [hfixk m] at hm
              exact Set.mem_singleton_iff.mpr (congrArg (fun e : G.Dart ↦ e.snd) hm).symm
            have hle := Set.ncard_le_ncard hsub (Set.finite_singleton _)
            rw [hdeg4 x, Set.ncard_singleton] at hle; omega
          have hu_side : Sum.inl u ∈ Side :=
            hSide_closed (hfst ▸ hd) hne_w (hpf ▸ hdp_snd ▸ dp.adj.symm)
          exact ⟨dp, u, M.sameFace_symm ⟨1, by rw [zpow_one, hstep]⟩, hpf, hu_side⟩
      · cases hsnd : d.snd with
        | inr y => exact (hno_xx x y (hfst ▸ hsnd ▸ d.adj)).elim
        | inl u =>
          have hu_side : Sum.inl u ∈ Side :=
            hSide_closed (hfst ▸ hd) (hsnd ▸ hdw) (hfst ▸ hsnd ▸ d.adj)
          exact ⟨M.facePerm d, u, ⟨1, by simp⟩, by rw [M.facePerm_fst, hsnd], hu_side⟩
  obtain ⟨d₁, u₁, hsf1, hfst1, hu₁A⟩ := hreal_in_side A (fun _ h ↦ h.choose)
    (fun _ _ hx hy hadj ↦ ⟨hy, hx.choose_spec.trans (Adj.reachable hadj)⟩) dA.symm hdA_inA
  obtain ⟨d₂, u₂, hsf2, hfst2, hu₂B⟩ := hreal_in_side B (fun _ h ↦ h.1)
    (fun _ _ hx hy hadj ↦ ⟨hy, fun hA ↦ hno_AB hA hx hadj.symm⟩) (M.facePerm dB)
    (by rw [M.facePerm_fst]; exact hdB_inB)
  have hne_u : u₁ ≠ u₂ := fun h ↦ hu₂B.2 (h ▸ hu₁A)
  have hnadj : ¬ G.Adj (Sum.inl u₁) (Sum.inl u₂) := hno_AB hu₁A hu₂B
  exact ⟨d₁, d₂, u₁, u₂, M.sameFace_trans (M.sameFace_symm hsf1) (M.sameFace_trans hsf_AB hsf2),
    hfst1, hfst2, hne_u, hnadj⟩

/-- **Real-Chord `2`-Connection Augmentation**: any connected planar map `M` on `V ⊕ X`
(`3 ≤ |V|`, independent degree-4 crossing vertices `X`) can be augmented by adding ONLY real-real
edges via `PlanarMap.addChord` to a `2`-vertex-connected planar map `M'` on `G' ≥ G` whose
rotation around every crossing vertex `Sum.inr x` is identical to `M.rot` (preserving all crossed
edge pairings). -/
theorem augment_to_two_connected_onePlanar [Fintype V] [Finite X]
    {G : SimpleGraph (V ⊕ X)} (M : PlanarMap G) (hconn : G.Connected)
    (hno_xx : ∀ x₁ x₂ : X, ¬ G.Adj (Sum.inr x₁) (Sum.inr x₂))
    (hdeg4 : ∀ x : X, (G.neighborSet (Sum.inr x)).ncard = 4)
    (hcardV : 3 ≤ Fintype.card V) :
    ∃ (G' : SimpleGraph (V ⊕ X)) (M' : PlanarMap G') (hGG' : G ≤ G'),
      G'.IsVertexConnected 2 ∧
      (∀ x₁ x₂ : X, ¬ G'.Adj (Sum.inr x₁) (Sum.inr x₂)) ∧
      (∀ x : X, ∀ v : V, G'.Adj (Sum.inr x) (Sum.inl v) ↔ G.Adj (Sum.inr x) (Sum.inl v)) ∧
      (∀ (x : X) (d : G.Dart), d.fst = Sum.inr x →
        (M'.rot ⟨d.toProd, hGG' d.adj⟩).toProd = (M.rot d).toProd) := by
  classical
  cases nonempty_fintype X
  suffices ∀ n : ℕ, ∀ (G : SimpleGraph (V ⊕ X)) (M : PlanarMap G),
      G.Connected →
      (∀ x₁ x₂ : X, ¬ G.Adj (Sum.inr x₁) (Sum.inr x₂)) →
      (∀ x : X, (G.neighborSet (Sum.inr x)).ncard = 4) →
      ((⊤ : SimpleGraph (V ⊕ X)).edgeFinset \ G.edgeFinset).card ≤ n →
      ∃ (G' : SimpleGraph (V ⊕ X)) (M' : PlanarMap G') (hGG' : G ≤ G'),
        G'.IsVertexConnected 2 ∧
        (∀ x₁ x₂ : X, ¬ G'.Adj (Sum.inr x₁) (Sum.inr x₂)) ∧
        (∀ x : X, ∀ v : V, G'.Adj (Sum.inr x) (Sum.inl v) ↔ G.Adj (Sum.inr x) (Sum.inl v)) ∧
        (∀ (x : X) (d : G.Dart), d.fst = Sum.inr x →
          (M'.rot ⟨d.toProd, hGG' d.adj⟩).toProd = (M.rot d).toProd) from
    this ((⊤ : SimpleGraph (V ⊕ X)).edgeFinset \ G.edgeFinset).card G M hconn hno_xx hdeg4 le_rfl
  intro n
  induction n with
  | zero =>
    intro G M hconn hno_xx hdeg4 hle0
    by_cases h2 : G.IsVertexConnected 2
    · exact ⟨G, M, le_rfl, h2, hno_xx, fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩
    · exfalso
      obtain ⟨_, _, u₁, u₂, _, _, _, hne, hnadj⟩ :=
        exists_cut_face_real_chord M hconn hno_xx hdeg4 hcardV h2
      have hmem : s(Sum.inl u₁, Sum.inl u₂) ∈
          (⊤ : SimpleGraph (V ⊕ X)).edgeFinset \ G.edgeFinset :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (by simp [hne]),
          fun h ↦ hnadj (mem_edgeFinset.mp h)⟩
      have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
  | succ n ih =>
    intro G M hconn hno_xx hdeg4 hlen
    by_cases h2 : G.IsVertexConnected 2
    · exact ⟨G, M, le_rfl, h2, hno_xx, fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩
    · obtain ⟨d₁, d₂, u₁, u₂, hsf, hfst1, hfst2, hne_u, hnadj_u⟩ :=
        exists_cut_face_real_chord M hconn hno_xx hdeg4 hcardV h2
      have hne_d : d₁.fst ≠ d₂.fst := by rw [hfst1, hfst2]; exact fun h ↦ hne_u (Sum.inl.inj h)
      have hnadj_d : ¬ G.Adj d₁.fst d₂.fst := by rw [hfst1, hfst2]; exact hnadj_u
      let G₁ := addEdgeGraph G d₁.fst d₂.fst
      let M₁ : PlanarMap G₁ := M.addChord hsf hne_d hnadj_d
      have hG_le_G₁ : G ≤ G₁ := le_addEdgeGraph G d₁.fst d₂.fst
      have hno_xx₁ : ∀ x₁ x₂ : X, ¬ G₁.Adj (Sum.inr x₁) (Sum.inr x₂) := fun x₁ x₂ h ↦ by
        rw [addEdgeGraph_adj] at h
        rcases h with hG | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact hno_xx x₁ x₂ hG
        · rw [hfst1] at h1; cases h1
        · rw [hfst2] at h1; cases h1
      have hadj_x₁ : ∀ (x : X) (v : V),
          G₁.Adj (Sum.inr x) (Sum.inl v) ↔ G.Adj (Sum.inr x) (Sum.inl v) := fun x v ↦ by
        rw [addEdgeGraph_adj]; constructor
        · rintro (hG | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
          · exact hG
          · rw [hfst1] at h1; cases h1
          · rw [hfst2] at h1; cases h1
        · exact Or.inl
      have hdeg4₁ : ∀ x : X, (G₁.neighborSet (Sum.inr x)).ncard = 4 := fun x ↦ by
        have hEq : G₁.neighborSet (Sum.inr x) = G.neighborSet (Sum.inr x) := by
          ext z; cases z with
          | inl v => exact hadj_x₁ x v
          | inr y => simp [mem_neighborSet, hno_xx₁ x y, hno_xx x y]
        rw [hEq, hdeg4 x]
      -- `M₁.rot` agrees with `M.rot` on every dart leaving `Sum.inr x`!
      have hrot_x₁ : ∀ (x : X) (d : G.Dart), d.fst = Sum.inr x →
          (M₁.rot ⟨d.toProd, hG_le_G₁ d.adj⟩).toProd = (M.rot d).toProd := by
        intro x d hd
        let _ := Classical.decEq G.Dart
        have hstep : M₁.rot (dartEquivAddEdge G hne_d hnadj_d (Sum.inl d)) =
            dartEquivAddEdge G hne_d hnadj_d (addChordSumRot M d₁ d₂ (Sum.inl d)) := by
          change ((dartEquivAddEdge G hne_d hnadj_d).permCongr (addChordSumRot M d₁ d₂))
            (dartEquivAddEdge G hne_d hnadj_d (Sum.inl d)) = _
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        have hne1 : M.rot d ≠ d₁ := fun h ↦ by
          have := M.rot_fst d; rw [h, hfst1, hd] at this; cases this
        have hne2 : M.rot d ≠ d₂ := fun h ↦ by
          have := M.rot_fst d; rw [h, hfst2, hd] at this; cases this
        have hrot_inl : addChordSumRot M d₁ d₂ (Sum.inl d) = Sum.inl (M.rot d) := by
          change Equiv.swap (Sum.inr false) (Sum.inl d₁)
            (Equiv.swap (Sum.inr true) (Sum.inl d₂) (Sum.inl (M.rot d))) = Sum.inl (M.rot d)
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne2 (Sum.inl.inj h)),
            Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (fun h ↦ hne1 (Sum.inl.inj h))]
        rw [hrot_inl] at hstep
        exact congrArg Dart.toProd hstep
      have hmiss_lt : ((⊤ : SimpleGraph (V ⊕ X)).edgeFinset \ G₁.edgeFinset).card ≤ n := by
        have hss : (⊤ : SimpleGraph (V ⊕ X)).edgeFinset \ G₁.edgeFinset ⊂
            (⊤ : SimpleGraph (V ⊕ X)).edgeFinset \ G.edgeFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨s(d₁.fst, d₂.fst),
              Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (by simp [hne_d]),
                fun h ↦ hnadj_d (mem_edgeFinset.mp h)⟩,
              fun h ↦ (Finset.mem_sdiff.mp h).2 (mem_edgeFinset.mpr
                (addEdgeGraph_adj_of_ne G hne_d))⟩
          · intro e he
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1,
              fun hG ↦ (Finset.mem_sdiff.mp he).2
                (mem_edgeFinset.mpr (edgeSet_mono hG_le_G₁ (mem_edgeFinset.mp hG)))⟩
        have := Finset.card_lt_card hss; omega
      obtain ⟨G', M', hG₁G', h2', hno_xx', hadj_x', hrot_x'⟩ :=
        ih G₁ M₁ (hconn.mono hG_le_G₁) hno_xx₁ hdeg4₁ hmiss_lt
      refine ⟨G', M', hG_le_G₁.trans hG₁G', h2', hno_xx',
        fun x v ↦ (hadj_x' x v).trans (hadj_x₁ x v), fun x d hd ↦ ?_⟩
      have h1 := hrot_x' x ⟨d.toProd, hG_le_G₁ d.adj⟩ hd
      exact h1.trans (hrot_x₁ x d hd)

end TwoConnectAugment

end Papers.arxiv_2410_12083
