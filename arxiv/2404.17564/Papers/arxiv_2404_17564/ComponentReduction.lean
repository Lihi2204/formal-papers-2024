module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v1),
   https://arxiv.org/abs/2404.17564v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17564.ReachabilityPoly

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Connected-Component Reduction for Monophonic Half-Space Separation

This module formalizes the connected-component reduction from Section 3 (`content.tex` lines
161–163) of Mohammed Elaroussi, Lhouari Nourine, and Simon Vilmin, *"Half-space separation in
monophonic convexity"* (`arXiv:2404.17564v1`), under standard Lean axioms:

1. **Component-wise separability and isomorphism invariance (`SimpleGraph`)**:
   - `isMonophonicConvex_iff_forall_component`: a subset `C` is monophonically convex in `G` iff
     its pullback to each `c : G.ConnectedComponent` is monophonically convex in `G.induce c.supp`.
   - `areMonophonicHalfSpaceSeparable_iff_forall_component`: `A, B` are monophonic half-space
     separable in `G` iff they are separable on every connected component `G.induce c.supp`.
   - `areMonophonicHalfSpaceSeparable_congr`: preservation under `SimpleGraph.Iso`.
   - `areMonophonicHalfSpaceSeparable_empty_left`, `_empty_right`: trivial boundary cases.
2. **Polynomial-time component graph and subset compression (`SimpleGraph.FinGraph`)**:
   - `compVertCount`, `compVertEquiv`, `compMask`, `compFinGraph`, `compressSubset`,
     `compSepInstance`.
   - `compFinGraphIso`: `G.induce {x | mask.getD x.1 false = true} ≃g (compFinGraph I mask).2`.
   - `compFinGraph_connected`: `(compFinGraph I (compMask I r.1)).2.Connected` for all
     `r : Fin I.1`.
   - `compSepInstance_separable_iff`: exact equivalence of half-space separability on
     `compSepInstance J r.1` with separability on component `J.graph.2.connectedComponentMk r`.
   - `computableInPolyTime_compSepInstance`.

## Main declarations

- `Papers.arxiv_2404_17564.isMonophonicConvex_iff_forall_component`
- `Papers.arxiv_2404_17564.areMonophonicHalfSpaceSeparable_iff_forall_component`
- `Papers.arxiv_2404_17564.areMonophonicHalfSpaceSeparable_congr`
- `Papers.arxiv_2404_17564.compVertCount`, `Papers.arxiv_2404_17564.compMask`
- `Papers.arxiv_2404_17564.compFinGraph`, `Papers.arxiv_2404_17564.compressSubset`
- `Papers.arxiv_2404_17564.compSepInstance`, `Papers.arxiv_2404_17564.compFinGraph_connected`
- `Papers.arxiv_2404_17564.compSepInstance_separable_iff`
- `Papers.arxiv_2404_17564.computableInPolyTime_compSepInstance`

## Source correspondence

Corresponds to `content.tex` (§3 lines 161–163).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Componentwise Convexity, Separability, and Isomorphism Invariance -/

section ComponentReductionTheory

private lemma connectedComponentMk_eq_of_mem_walk {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) :
    G.connectedComponentMk w = G.connectedComponentMk u := by
  classical
  exact SimpleGraph.ConnectedComponent.eq.mpr ⟨(p.takeUntil w hw).reverse⟩

/-- A subset `C : Set V` is monophonically convex in `G` if and only if for every connected
component `c : G.ConnectedComponent`, its restriction `Subtype.val ⁻¹' C` is monophonically convex
in `G.induce c.supp`. -/
theorem isMonophonicConvex_iff_forall_component {V : Type*} {G : SimpleGraph V} (C : Set V) :
    G.IsMonophonicConvex C ↔
      ∀ c : G.ConnectedComponent, (G.induce c.supp).IsMonophonicConvex (Subtype.val ⁻¹' C) := by
  constructor
  · intro hC c
    exact hC.induce_preimage c.supp
  · intro hcomp u v hu hv z hz
    obtain ⟨p, hp, hzp⟩ := SimpleGraph.mem_monophonicInterval_iff.mp hz
    let c := G.connectedComponentMk u
    have hpsupp : ∀ w ∈ p.support, w ∈ c.supp := fun w hw ↦
      connectedComponentMk_eq_of_mem_walk p hw
    have hu_supp : u ∈ c.supp := hpsupp u p.start_mem_support
    have hv_supp : v ∈ c.supp := hpsupp v p.end_mem_support
    have hz_supp : z ∈ c.supp := hpsupp z hzp
    let p_ind := p.induce c.supp hpsupp
    have hp_ind : p_ind.IsInducedPath := (SimpleGraph.Walk.isInducedPath_induce_iff hpsupp).mpr hp
    have hz_ind : (⟨z, hz_supp⟩ : c.supp) ∈ p_ind.support := by
      have hm : z ∈ (p_ind.map (SimpleGraph.Embedding.induce c.supp).toHom).support := by
        rwa [SimpleGraph.Walk.map_induce p hpsupp]
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
      obtain ⟨w, hwp, hwz⟩ := hm
      exact (Subtype.ext hwz : w = ⟨z, hz_supp⟩) ▸ hwp
    exact hcomp c hu hv (SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p_ind, hp_ind, hz_ind⟩)

/-- **Connected-component reduction (`content.tex` lines 161–162)**: `A` and `B` are monophonic
half-space separable in `G` if and only if their restrictions are monophonic half-space separable
in every connected component `G.induce c.supp`. -/
theorem areMonophonicHalfSpaceSeparable_iff_forall_component {V : Type*} {G : SimpleGraph V}
    (A B : Set V) :
    G.AreMonophonicHalfSpaceSeparable A B ↔
      ∀ c : G.ConnectedComponent,
        (G.induce c.supp).AreMonophonicHalfSpaceSeparable
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) := by
  constructor
  · intro hsep c
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep ⊢
    obtain ⟨H, hH1, hH2, hAH, hBH⟩ := hsep
    refine ⟨Subtype.val ⁻¹' H, hH1.induce_preimage c.supp, ?_, fun _ hx ↦ hAH hx,
      fun _ hx ↦ hBH hx⟩
    exact hH2.induce_preimage c.supp
  · intro hcomp
    have hfam : ∀ c : G.ConnectedComponent,
        ∃ Hc : Set c.supp, (G.induce c.supp).IsMonophonicConvex Hc ∧
          (G.induce c.supp).IsMonophonicConvex Hcᶜ ∧
          Subtype.val ⁻¹' A ⊆ Hc ∧ Subtype.val ⁻¹' B ⊆ Hcᶜ := fun c ↦
      (SimpleGraph.areMonophonicHalfSpaceSeparable_iff _).mp (hcomp c)
    choose Hc hHc1 hHc2 hHcA hHcB using hfam
    let H : Set V := {v : V | (⟨v, rfl⟩ : (G.connectedComponentMk v).supp) ∈
      Hc (G.connectedComponentMk v)}
    have hH_pull : ∀ c : G.ConnectedComponent, Subtype.val ⁻¹' H = Hc c := fun c ↦ by
      ext ⟨v, hv⟩
      have heq : G.connectedComponentMk v = c := hv
      change (⟨v, rfl⟩ : (G.connectedComponentMk v).supp) ∈ Hc (G.connectedComponentMk v) ↔
        (⟨v, hv⟩ : c.supp) ∈ Hc c
      subst heq
      rfl
    refine (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr ⟨H, ?_, ?_, ?_, ?_⟩
    · rw [isMonophonicConvex_iff_forall_component]
      intro c
      rw [hH_pull c]
      exact hHc1 c
    · rw [isMonophonicConvex_iff_forall_component]
      intro c
      have hpullc :
          (Subtype.val : c.supp → V) ⁻¹' Hᶜ = ((Subtype.val : c.supp → V) ⁻¹' H)ᶜ := rfl
      rw [hpullc, hH_pull c]
      exact hHc2 c
    · intro a ha
      exact hHcA (G.connectedComponentMk a) ha
    · intro b hb
      exact hHcB (G.connectedComponentMk b) hb

private theorem isMonophonicConvex_preimage_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {C : Set W} (hC : H.IsMonophonicConvex C) :
    G.IsMonophonicConvex (e ⁻¹' C) := by
  intro u v hu hv z hz
  obtain ⟨p, hp, hzp⟩ := SimpleGraph.mem_monophonicInterval_iff.mp hz
  refine hC hu hv (SimpleGraph.mem_monophonicInterval_iff.mpr
    ⟨p.map e.toEmbedding.toHom,
      (SimpleGraph.Walk.isInducedPath_map_embedding_iff e.toEmbedding).mpr hp, ?_⟩)
  rw [SimpleGraph.Walk.support_map, List.mem_map]
  exact ⟨z, hzp, rfl⟩

/-- Monophonic half-space separability is invariant under `SimpleGraph.Iso`. -/
theorem areMonophonicHalfSpaceSeparable_congr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {A B : Set V} :
    G.AreMonophonicHalfSpaceSeparable A B ↔
      H.AreMonophonicHalfSpaceSeparable (e.symm ⁻¹' A) (e.symm ⁻¹' B) := by
  rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff,
    SimpleGraph.areMonophonicHalfSpaceSeparable_iff]
  constructor
  · rintro ⟨K, hK1, hK2, hAK, hBK⟩
    refine ⟨e.symm ⁻¹' K, isMonophonicConvex_preimage_iso e.symm hK1,
      isMonophonicConvex_preimage_iso e.symm hK2, fun _ hx ↦ hAK hx, fun _ hx ↦ hBK hx⟩
  · rintro ⟨K, hK1, hK2, hAK, hBK⟩
    refine ⟨e ⁻¹' K, isMonophonicConvex_preimage_iso e hK1,
      isMonophonicConvex_preimage_iso e hK2, ?_, ?_⟩
    · intro a ha
      have ha' : a ∈ e ⁻¹' (e.symm ⁻¹' A) := by simp [ha]
      exact hAK ha'
    · intro b hb
      have hb' : b ∈ e ⁻¹' (e.symm ⁻¹' B) := by simp [hb]
      exact hBK hb'

/-- Empty left set is always monophonic half-space separable from any `B` (via `H = ∅`). -/
theorem areMonophonicHalfSpaceSeparable_empty_left {V : Type*} (G : SimpleGraph V) (B : Set V) :
    G.AreMonophonicHalfSpaceSeparable ∅ B :=
  (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr
    ⟨∅, G.isMonophonicConvex_empty, by simp [G.isMonophonicConvex_univ],
      Set.empty_subset _, by simp⟩

/-- Empty right set is always monophonic half-space separable from any `A` (via `H = Set.univ`). -/
theorem areMonophonicHalfSpaceSeparable_empty_right {V : Type*} (G : SimpleGraph V) (A : Set V) :
    G.AreMonophonicHalfSpaceSeparable A ∅ :=
  (SimpleGraph.areMonophonicHalfSpaceSeparable_iff G).mpr
    ⟨Set.univ, G.isMonophonicConvex_univ, by simp [G.isMonophonicConvex_empty],
      Set.subset_univ _, by simp⟩

end ComponentReductionTheory

/-! ### 2. Polynomial-Time Component Graph and Subset Compression -/

section PolyComponentCompression

open Computability

section LocalPolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma reencode_out {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma computableInPolyTime_encodeFinGraph_id :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma pfinGraphAdjBit {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ SimpleGraph.finGraphAdjBit (fI x) (fu x) (fv x)) :=
  pgetD (hI.comp computableInPolyTime_encodeFinGraph_id)
    (padd (pmul hu (hI.comp computableInPolyTime_numVertices_finGraph)) hv)

private lemma preachList {fI : α → SimpleGraph.FinGraph} {fC : α → List Bool} {fu ft : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hC : ComputableInPolyTime ea (id : List Bool → List Bool) fC)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.reachList (fI x) (fC x) (fu x) (ft x)) :=
  (((hI.prodMk hC).prodMk hu).prodMk ht).comp SimpleGraph.computableInPolyTime_reachList

end LocalPolyHelpers

/-- Number of `true` entries of `mask` among indices `< k`. -/
def compVertCount (mask : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).filter fun y ↦ mask.getD y false).length

/-- Definitional unfolding of `compVertCount`. -/
lemma compVertCount_def (mask : List Bool) (k : ℕ) :
    compVertCount mask k = ((List.range k).filter fun y ↦ mask.getD y false).length := by
  rfl

private lemma pcompVertCount {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fm : α → List Bool} {fk : α → ℕ}
    (hm : ComputableInPolyTime ea (id : List Bool → List Bool) fm)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ compVertCount (fm x) (fk x)) :=
  (hk.count_lt (pgetD (pfst.comp hm) psnd)).of_eq fun _ ↦ rfl

private lemma compVertCount_lt_of_getD {mask : List Bool} {x k : ℕ} (hxk : x < k)
    (hmask : mask.getD x false = true) :
    compVertCount mask x < compVertCount mask k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [compVertCount_def, compVertCount_def, List.range_succ, List.filter_append,
      List.length_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hxk with hlt | rfl
    · have ih' := ih hlt
      rw [compVertCount_def, compVertCount_def] at ih'
      omega
    · have h1 : ([x].filter fun y ↦ mask.getD y false) = [x] :=
        List.filter_eq_self.mpr fun y hy ↦ by
          simp only [List.mem_singleton] at hy
          exact hy ▸ hmask
      rw [h1, List.length_singleton]
      omega

private lemma compVertCount_strictMono {mask : List Bool} {x y : ℕ}
    (hxy : x < y) (hx : mask.getD x false = true) :
    compVertCount mask x < compVertCount mask y :=
  compVertCount_lt_of_getD hxy hx

private lemma card_filter_fin_eq_compVertCount (n : ℕ) (mask : List Bool) :
    Fintype.card {x : Fin n // mask.getD x.1 false = true} = compVertCount mask n := by
  classical
  have hrange : ((Finset.range n).filter fun i ↦ mask.getD i false = true).card =
      compVertCount mask n := by
    induction n with
    | zero => simp [compVertCount_def]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, compVertCount_def, List.range_succ,
        List.filter_append, List.length_append]
      rw [compVertCount_def] at ih
      by_cases hn : mask.getD n false = true
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, Finset.card_insert_of_notMem (by simp), ih]
        have h1 : ([n].filter fun y ↦ mask.getD y false) = [n] :=
          List.filter_eq_self.mpr fun y hy ↦ by
            simp only [List.mem_singleton] at hy
            exact hy ▸ hn
        rw [h1, List.length_singleton]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, ih]
        have h0 : ([n].filter fun y ↦ mask.getD y false) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy ↦ by
            simp only [List.mem_singleton] at hy
            exact hy ▸ hn
        rw [h0, List.length_nil]
        omega
  rw [Fintype.card_subtype, ← hrange]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun x _ y _ h ↦ Fin.ext h)
    (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.2, hx⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩

/-- Canonical order-preserving bijection between `{x : Fin I.1 // mask.getD x.1 false = true}`
and `Fin (compVertCount mask I.1)`. -/
noncomputable def compVertEquiv (I : SimpleGraph.FinGraph) (mask : List Bool) :
    {x : Fin I.1 // mask.getD x.1 false = true} ≃ Fin (compVertCount mask I.1) :=
  Equiv.ofBijective
    (fun x ↦ ⟨compVertCount mask x.1.1, compVertCount_lt_of_getD x.1.2 x.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y hxy ↦ by
        have hval : compVertCount mask x.1.1 = compVertCount mask y.1.1 := congrArg Fin.val hxy
        rcases lt_trichotomy x.1.1 y.1.1 with hlt | heq | hgt
        · exact False.elim ((Nat.ne_of_lt (compVertCount_strictMono hlt x.2)) hval)
        · exact Subtype.ext (Fin.ext heq)
        · exact False.elim ((Nat.ne_of_gt (compVertCount_strictMono hgt y.2)) hval),
      by rw [card_filter_fin_eq_compVertCount, Fintype.card_fin]⟩)

private lemma compVertEquiv_apply (I : SimpleGraph.FinGraph) (mask : List Bool)
    (x : {x : Fin I.1 // mask.getD x.1 false = true}) :
    (compVertEquiv I mask x).1 = compVertCount mask x.1.1 :=
  rfl

/-- Compressed adjacency bit on `compVertCount mask I.1` vertices. -/
noncomputable def compAdjBit (I : SimpleGraph.FinGraph) (mask : List Bool) (u' v' : ℕ) : Bool :=
  (List.range I.1).any fun x ↦
    mask.getD x false && decide (compVertCount mask x = u') &&
      (List.range I.1).any fun y ↦
        mask.getD y false && decide (compVertCount mask y = v') && SimpleGraph.finGraphAdjBit I x y

/-- Definitional unfolding of `compAdjBit`. -/
lemma compAdjBit_def (I : SimpleGraph.FinGraph) (mask : List Bool) (u' v' : ℕ) :
    compAdjBit I mask u' v' =
      (List.range I.1).any fun x ↦
        mask.getD x false && decide (compVertCount mask x = u') &&
          (List.range I.1).any fun y ↦
            mask.getD y false && decide (compVertCount mask y = v') &&
              SimpleGraph.finGraphAdjBit I x y := by
  rfl

private lemma compAdjBit_eq_true_iff (I : SimpleGraph.FinGraph) (mask : List Bool)
    (u' v' : Fin (compVertCount mask I.1)) :
    compAdjBit I mask u'.1 v'.1 = true ↔
      I.2.Adj ((compVertEquiv I mask).symm u').1 ((compVertEquiv I mask).symm v').1 := by
  let e := compVertEquiv I mask
  rw [compAdjBit_def]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, ⟨hxM, hxu'⟩, y, hy, ⟨hyM, hyv'⟩, hadj⟩
    have hx_eq : e ⟨⟨x, hx⟩, hxM⟩ = u' := Fin.ext hxu'
    have hy_eq : e ⟨⟨y, hy⟩, hyM⟩ = v' := Fin.ext hyv'
    have h1 : e.symm u' = ⟨⟨x, hx⟩, hxM⟩ := by rw [← hx_eq, Equiv.symm_apply_apply]
    have h2 : e.symm v' = ⟨⟨y, hy⟩, hyM⟩ := by rw [← hy_eq, Equiv.symm_apply_apply]
    rw [h1, h2]
    exact (finGraphAdjBit_eq_true_iff I hx hy).mp hadj
  · intro hadj
    let x := (e.symm u').1
    let y := (e.symm v').1
    have hxM : mask.getD x.1 false = true := (e.symm u').2
    have hyM : mask.getD y.1 false = true := (e.symm v').2
    have hxu' : compVertCount mask x.1 = u'.1 :=
      (compVertEquiv_apply I mask (e.symm u')).symm.trans (congrArg Fin.val (e.apply_symm_apply u'))
    have hyv' : compVertCount mask y.1 = v'.1 :=
      (compVertEquiv_apply I mask (e.symm v')).symm.trans (congrArg Fin.val (e.apply_symm_apply v'))
    exact ⟨x.1, x.2, ⟨hxM, hxu'⟩, y.1, y.2, ⟨hyM, hyv'⟩,
      (finGraphAdjBit_eq_true_iff I x.2 y.2).mpr hadj⟩

/-- Induced `SimpleGraph` on `Fin (compVertCount mask I.1)` via `compAdjBit`. -/
noncomputable def compGraph (I : SimpleGraph.FinGraph) (mask : List Bool) :
    SimpleGraph (Fin (compVertCount mask I.1)) where
  Adj u' v' := compAdjBit I mask u'.1 v'.1 = true
  symm := ⟨fun u' v' h ↦ by
    rw [compAdjBit_eq_true_iff] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun u' h ↦ by
    rw [compAdjBit_eq_true_iff] at h
    exact I.2.loopless.irrefl _ h⟩

/-- `SimpleGraph.FinGraph` wrapper for `compGraph`. -/
noncomputable abbrev compFinGraph (I : SimpleGraph.FinGraph) (mask : List Bool) :
    SimpleGraph.FinGraph :=
  ⟨compVertCount mask I.1, compGraph I mask⟩

/-- Canonical graph isomorphism between the induced subgraph on `mask` and `compFinGraph`. -/
noncomputable def compFinGraphIso (I : SimpleGraph.FinGraph) (mask : List Bool) :
    I.2.induce {x : Fin I.1 | mask.getD x.1 false = true} ≃g (compFinGraph I mask).2 where
  toEquiv := compVertEquiv I mask
  map_rel_iff' := fun {x y} ↦ by
    change compAdjBit I mask (compVertEquiv I mask x).1 (compVertEquiv I mask y).1 = true ↔
      I.2.Adj x.1 y.1
    rw [compAdjBit_eq_true_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Bit-vector encoding the connected component of vertex `r` in `I`. -/
noncomputable def compMask (I : SimpleGraph.FinGraph) (r : ℕ) : List Bool :=
  (List.range I.1).map fun v ↦
    decide (r = v) || (SimpleGraph.reachList I [] r I.1).getD v false

/-- Definitional unfolding of `compMask`. -/
lemma compMask_def (I : SimpleGraph.FinGraph) (r : ℕ) :
    compMask I r =
      (List.range I.1).map fun v ↦
        decide (r = v) || (SimpleGraph.reachList I [] r I.1).getD v false := by
  rfl

/-- Set of vertices selected by `compMask I r.1` equals the connected component of `r`. -/
theorem set_compMask_eq_reachable (I : SimpleGraph.FinGraph) (r : Fin I.1) :
    {x : Fin I.1 | (compMask I r.1).getD x.1 false = true} = {x : Fin I.1 | I.2.Reachable r x} := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, compMask_def, list_getD_map_range _ x.2,
    Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff.symm, reachList_nil_reachable_iff I r x]

/-- For every `r : Fin I.1`, `compFinGraph I (compMask I r.1)` is connected. -/
theorem compFinGraph_connected (I : SimpleGraph.FinGraph) (r : Fin I.1) :
    (compFinGraph I (compMask I r.1)).2.Connected := by
  have hr_mem : r ∈ {x : Fin I.1 | (compMask I r.1).getD x.1 false = true} := by
    rw [set_compMask_eq_reachable]
    exact SimpleGraph.Reachable.refl r
  have hind : (I.2.induce {x : Fin I.1 | (compMask I r.1).getD x.1 false = true}).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨⟨r, hr_mem⟩⟩⟩
    have hrx : I.2.Reachable r x.1 :=
      (Set.ext_iff.mp (set_compMask_eq_reachable I r) x.1).mp x.2
    have hry : I.2.Reachable r y.1 :=
      (Set.ext_iff.mp (set_compMask_eq_reachable I r) y.1).mp y.2
    have hcomp_rx : (I.2.induce {z | (compMask I r.1).getD z.1 false = true}).Reachable
        ⟨r, hr_mem⟩ x := by
      obtain ⟨p⟩ := hrx
      classical
      exact ⟨p.induce _ fun w hw ↦ (Set.ext_iff.mp (set_compMask_eq_reachable I r) w).mpr
        ⟨p.takeUntil w hw⟩⟩
    have hcomp_ry : (I.2.induce {z | (compMask I r.1).getD z.1 false = true}).Reachable
        ⟨r, hr_mem⟩ y := by
      obtain ⟨p⟩ := hry
      classical
      exact ⟨p.induce _ fun w hw ↦ (Set.ext_iff.mp (set_compMask_eq_reachable I r) w).mpr
        ⟨p.takeUntil w hw⟩⟩
    exact hcomp_rx.symm.trans hcomp_ry
  let e := compFinGraphIso I (compMask I r.1)
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u' v' ↦ ?_, ⟨e ⟨r, hr_mem⟩⟩⟩
  obtain ⟨p⟩ := hind.preconnected (e.symm u') (e.symm v')
  exact ⟨(p.map e.toEmbedding.toHom).copy (e.apply_symm_apply u') (e.apply_symm_apply v')⟩

/-- Compressed subset bit-vector on `Fin (compVertCount mask n)`. -/
noncomputable def compressSubset (n : ℕ) (mask S : List Bool) : List Bool :=
  (List.range (compVertCount mask n)).map fun u' ↦
    (List.range n).any fun x ↦
      mask.getD x false && decide (compVertCount mask x = u') && S.getD x false

/-- Definitional unfolding of `compressSubset`. -/
lemma compressSubset_def (n : ℕ) (mask S : List Bool) :
    compressSubset n mask S =
      (List.range (compVertCount mask n)).map fun u' ↦
        (List.range n).any fun x ↦
          mask.getD x false && decide (compVertCount mask x = u') && S.getD x false := by
  rfl

/-- Length of `compressSubset n mask S`. -/
@[simp]
lemma length_compressSubset (n : ℕ) (mask S : List Bool) :
    (compressSubset n mask S).length = compVertCount mask n := by
  simp [compressSubset_def]

/-- Exact characterization of `compressSubset`. -/
theorem compressSubset_getD_eq_true_iff (I : SimpleGraph.FinGraph) (mask S : List Bool)
    (u' : Fin (compVertCount mask I.1)) :
    (compressSubset I.1 mask S).getD u'.1 false = true ↔
      S.getD ((compVertEquiv I mask).symm u').1.1 false = true := by
  let e := compVertEquiv I mask
  rw [compressSubset_def, list_getD_map_range _ u'.2, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, ⟨hxM, hxu'⟩, hxS⟩
    have hx_eq : e ⟨⟨x, hx⟩, hxM⟩ = u' := Fin.ext hxu'
    have h1 : e.symm u' = ⟨⟨x, hx⟩, hxM⟩ := by rw [← hx_eq, Equiv.symm_apply_apply]
    rwa [h1]
  · intro hS
    let x := (e.symm u').1
    have hxM : mask.getD x.1 false = true := (e.symm u').2
    have hxu' : compVertCount mask x.1 = u'.1 :=
      (compVertEquiv_apply I mask (e.symm u')).symm.trans (congrArg Fin.val (e.apply_symm_apply u'))
    exact ⟨x.1, x.2, ⟨hxM, hxu'⟩, hS⟩

/-- Connected-component `SimpleGraph.FinGraphSepInstance` induced by vertex `r`. -/
noncomputable def compSepInstance (J : SimpleGraph.FinGraphSepInstance) (r : ℕ) :
    SimpleGraph.FinGraphSepInstance where
  graph := compFinGraph J.graph (compMask J.graph r)
  leftSet u' :=
    (compressSubset J.graph.1 (compMask J.graph r)
      ((List.finRange J.graph.1).map J.leftSet)).getD u'.1 false
  rightSet u' :=
    (compressSubset J.graph.1 (compMask J.graph r)
      ((List.finRange J.graph.1).map J.rightSet)).getD u'.1 false

/-- The finite graph of `compSepInstance J r.1` is connected for every `r : Fin J.graph.1`. -/
theorem compSepInstance_connected (J : SimpleGraph.FinGraphSepInstance) (r : Fin J.graph.1) :
    (compSepInstance J r.1).graph.2.Connected :=
  compFinGraph_connected J.graph r

/-- Half-space separability on `compSepInstance J r.1` is equivalent to half-space separability on
the connected component `J.graph.2.connectedComponentMk r`. -/
theorem compSepInstance_separable_iff (J : SimpleGraph.FinGraphSepInstance) (r : Fin J.graph.1) :
    compSepInstance J r.1 ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage ↔
      (J.graph.2.induce (J.graph.2.connectedComponentMk r).supp).AreMonophonicHalfSpaceSeparable
        (Subtype.val ⁻¹' {v : Fin J.graph.1 | J.leftSet v = true})
        (Subtype.val ⁻¹' {v : Fin J.graph.1 | J.rightSet v = true}) := by
  let mask := compMask J.graph r.1
  let e := compFinGraphIso J.graph mask
  have hS : {x : Fin J.graph.1 | mask.getD x.1 false = true} =
      (J.graph.2.connectedComponentMk r).supp := by
    rw [set_compMask_eq_reachable]
    ext x
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm]
  let e₀ : J.graph.2.induce (J.graph.2.connectedComponentMk r).supp ≃g
      J.graph.2.induce {x : Fin J.graph.1 | mask.getD x.1 false = true} :=
    { toFun := fun x ↦ ⟨x.1, hS.symm ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hS ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e' : J.graph.2.induce (J.graph.2.connectedComponentMk r).supp ≃g
      (compFinGraph J.graph mask).2 :=
    e₀.trans e
  have hL : e'.symm ⁻¹' (Subtype.val ⁻¹' {v : Fin J.graph.1 | J.leftSet v = true}) =
      {u' : Fin (compVertCount mask J.graph.1) | (compSepInstance J r.1).leftSet u' = true} := by
    ext u'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hcomp := compressSubset_getD_eq_true_iff J.graph mask
      ((List.finRange J.graph.1).map J.leftSet) u'
    change _ ↔ (compressSubset J.graph.1 mask ((List.finRange J.graph.1).map J.leftSet)).getD
      u'.1 false = true
    rw [hcomp, list_getD_map_finRange _ ((compVertEquiv J.graph mask).symm u').1.1
      ((compVertEquiv J.graph mask).symm u').1.2]
    rfl
  have hR : e'.symm ⁻¹' (Subtype.val ⁻¹' {v : Fin J.graph.1 | J.rightSet v = true}) =
      {u' : Fin (compVertCount mask J.graph.1) | (compSepInstance J r.1).rightSet u' = true} := by
    ext u'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hcomp := compressSubset_getD_eq_true_iff J.graph mask
      ((List.finRange J.graph.1).map J.rightSet) u'
    change _ ↔ (compressSubset J.graph.1 mask ((List.finRange J.graph.1).map J.rightSet)).getD
      u'.1 false = true
    rw [hcomp, list_getD_map_finRange _ ((compVertEquiv J.graph mask).symm u').1.1
      ((compVertEquiv J.graph mask).symm u').1.2]
    rfl
  rw [SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff,
    areMonophonicHalfSpaceSeparable_congr e', hL, hR]
  rfl

private lemma pcompMask {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fr : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ compMask (fI x) (fr x)) :=
  ((hI.comp computableInPolyTime_numVertices_finGraph).build_bool_list
    ((peq (pfst.comp hr) psnd).or
      (pgetD (preachList (pfst.comp hI) (pconst []) (pfst.comp hr)
        ((pfst.comp hI).comp computableInPolyTime_numVertices_finGraph)) psnd))).of_eq
    fun _ ↦ rfl

private lemma pcompFinGraph {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fmask : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hmask : ComputableInPolyTime ea (id : List Bool → List Bool) fmask) :
    ComputableInPolyTime ea SimpleGraph.encodeFinGraph
      (fun x ↦ compFinGraph (fI x) (fmask x)) := by
  let encU := encodeProdList ea unaryUnit
  let encV := encodeProdList encU unaryUnit
  have hI_V : ComputableInPolyTime encV SimpleGraph.encodeFinGraph (fun q ↦ fI q.1.1) :=
    pfst.comp (pfst.comp hI)
  have hmask_V : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q ↦ fmask q.1.1) := pfst.comp (pfst.comp hmask)
  have hu' : ComputableInPolyTime encV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  let encX := encodeProdList encV unaryUnit
  let encY := encodeProdList encX unaryUnit
  have hI_Y : ComputableInPolyTime encY SimpleGraph.encodeFinGraph (fun q ↦ fI q.1.1.1.1) :=
    pfst.comp (pfst.comp hI_V)
  have hm_Y : ComputableInPolyTime encY (id : List Bool → List Bool)
      (fun q ↦ fmask q.1.1.1.1) := pfst.comp (pfst.comp hmask_V)
  have hx_Y : ComputableInPolyTime encY unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hExY := ((pfst.comp hI_V).comp computableInPolyTime_numVertices_finGraph).exists_lt
    (((pgetD hm_Y psnd).and (peq (pcompVertCount hm_Y psnd) (pfst.comp (pfst.comp psnd)))).and
      (pfinGraphAdjBit hI_Y hx_Y psnd))
  have hExX := (hI_V.comp computableInPolyTime_numVertices_finGraph).exists_lt
    (((pgetD (pfst.comp hmask_V) psnd).and
      (peq (pcompVertCount (pfst.comp hmask_V) psnd) (pfst.comp hu'))).and hExY)
  have hbit : ComputableInPolyTime encV encodeBool
      (fun q ↦ compAdjBit (fI q.1.1) (fmask q.1.1) q.1.2 q.2) := hExX.of_eq fun _ ↦ rfl
  exact computableInPolyTime_finGraph_of_bit
    (pcompVertCount hmask (hI.comp computableInPolyTime_numVertices_finGraph))
    hbit fun _ _ _ ↦ by classical exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; rfl)

private lemma pcompressSubset {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn : α → ℕ} {fmask fS : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hmask : ComputableInPolyTime ea (id : List Bool → List Bool) fmask)
    (hS : ComputableInPolyTime ea (id : List Bool → List Bool) fS) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ compressSubset (fn x) (fmask x) (fS x)) := by
  let encU := encodeProdList ea unaryUnit
  have hEx := (pfst.comp hn).exists_lt
    (((pgetD (pfst.comp (pfst.comp hmask)) psnd).and
      (peq (pcompVertCount (pfst.comp (pfst.comp hmask)) psnd) (pfst.comp psnd))).and
      (pgetD (pfst.comp (pfst.comp hS)) psnd))
  exact ((pcompVertCount hmask hn).build_bool_list hEx).of_eq fun _ ↦ rfl

private lemma map_finRange_getD_eq {n : ℕ} {L : List Bool} (hlen : L.length = n) :
    (List.finRange n).map (fun v : Fin n ↦ L.getD v.1 false) = L := by
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
  have hi : i < n := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- `compSepInstance` is computable in polynomial time. -/
theorem computableInPolyTime_compSepInstance :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraphSep unaryUnit)
      SimpleGraph.encodeFinGraphSep (fun q ↦ compSepInstance q.1 q.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraphSep unaryUnit
  have hPair : ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun I : SimpleGraph.FinGraphSepInstance ↦
        (I.graph, ((List.finRange I.graph.1).map I.leftSet,
          (List.finRange I.graph.1).map I.rightSet))) :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun q ↦ q.1.graph) :=
    (pfst.comp hPair).comp pfst
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.graph.1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  have hA : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ (List.finRange q.1.graph.1).map q.1.leftSet) :=
    (pfst.comp hPair).comp (psnd.comp pfst)
  have hB : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ (List.finRange q.1.graph.1).map q.1.rightSet) :=
    (pfst.comp hPair).comp (psnd.comp psnd)
  have hmask := pcompMask hG psnd
  have hcompG := pcompFinGraph hG hmask
  have hcompA := pcompressSubset hN hmask hA
  have hcompB := pcompressSubset hN hmask hB
  refine reencode_out (hcompG.prodMk (hcompA.prodMk hcompB)) fun q ↦ ?_
  rw [SimpleGraph.encodeFinGraphSep_def]
  exact congrArg (encodeProdList SimpleGraph.encodeFinGraph
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
    (Prod.ext rfl (Prod.ext
      (map_finRange_getD_eq (length_compressSubset _ _ _))
      (map_finRange_getD_eq (length_compressSubset _ _ _))))

end PolyComponentCompression

end Papers.arxiv_2404_17564
