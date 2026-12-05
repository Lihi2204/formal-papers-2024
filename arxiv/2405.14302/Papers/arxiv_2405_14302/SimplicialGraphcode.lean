module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kerber and Florian Russold,
   "Graphcode: Learning from multiparameter persistent homology using graph neural networks",
   arXiv:2405.14302v1, https://arxiv.org/abs/2405.14302v1. Original paper copyright (c) 2024
   Michael Kerber and Florian Russold, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2405_14302.BarcodeBasis
public import Papers.arxiv_2405_14302.ModuleGraphcode

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplicial Graphcodes, Homology Map Recovery, Bifiltration Embeddings, and Module Bridge

Simplicial graphcodes of filtration inclusions and bifiltrations over `ZMod 2`, stagewise homology
map recovery, basis-dependence and non-invariance on concrete simplicial filtrations, layered
`ℝ × ℝ × ℝ` embeddings, persistence-threshold relevance subgraphs, and the bridge to general
persistence module graphcodes under standard Lean axioms.

## Main declarations
* `simplicialGraphcodeWeight`, `simplicialInclusionGraphcode`,
  `isBipartiteWith_simplicialInclusionGraphcode`, `simplicialInclusionVertexBar`.
* `simplicialInclusion_alreadyBorn_of_adj`, `simplicialInclusion_hasDiedAt_of_adj`,
  `simplicialInclusion_birth_and_death_le_of_adj`,
  `zmodTwoHomologyMap_aliveHomologyBasis_repr_eq`, `zmodTwoHomologyMap_aliveHomologyBasis_eq_sum`.
* `fig3Graphcode_abd_bcd`, `fig3Graphcode_abd_abcd`, `fig3Graphcode_not_iso`.
* `SimplicialBifiltration`, `horizSimplicialFiltration`, `simplicialBifiltrationGraphcode`,
  `simplicialGraphcodeEmbedR3`, `barPersistence`, `relevantSubgraph`.
* `simplicialPersistenceModule`, `simplicialPersistenceHom`, `BarcodeBasis.toModuleBarcodeBasis`,
  `morphismMatrix_toModuleBarcodeBasis`, `morphGraphcodeSimpleGraph_toModuleBarcodeBasis_adj_iff`.

## Source correspondence
* `arXiv:2405.14302v1`: Section 3 (`\label{sec:graphcodes}`, lines 364–422), Figure 3 right
  (`\label{fig:graphcode_basis}`, lines 345–351, 383–386), Section 5 (`\label{sec:NN}`, lines
  468–469), Appendix B (`\label{app:computation}`, lines 845–850), and Appendix D.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2405_14302
open PreAbstractSimplicialComplex CategoryTheory CategoryTheory.Limits
universe u
local notation "SFil" => SimplicialFiltration
local notation "TrivLast" => HasTrivialTerminalHomology
local instance instHasFiniteBiproductsFinModSG (k : Type u) [Ring k] (n : ℕ) :
    HasFiniteBiproducts (Fin n ⥤ ModuleCat.{u} k) := HasFiniteBiproducts.of_hasFiniteProducts
private noncomputable abbrev hoMod (k : Type u) [Ring k] {n : ℕ} (a b : Fin (n + 1)) :=
  halfOpenIntervalModule k a b
private noncomputable abbrev hoEquiv (k : Type u) [Ring k] {n : ℕ} {a b : Fin (n + 1)} {i : Fin n}
    (hi : a ≤ i.castSucc ∧ i.castSucc < b) := halfOpenIntervalModuleObjLinearEquiv k hi
private lemma zmod2_eq_zero_or_one_sg : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmod2_smul_eq_ite {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (c : ZMod 2) [Decidable (c = 1)] (w : W) : c • w = if c = 1 then w else 0 := by
  rcases zmod2_eq_zero_or_one_sg c with rfl | rfl <;> simp
private lemma dite_pos_sg {α : Sort*} {c : Prop} [inst : Decidable c] (hc : c) {t : c → α}
    {e : ¬ c → α} : dite c t e = t hc := by cases inst <;> [exact False.elim (‹¬ c› hc); rfl]
private lemma dite_neg_sg {α : Sort*} {c : Prop} [inst : Decidable c] (hc : ¬ c) {t : c → α}
    {e : ¬ c → α} : dite c t e = e hc := by cases inst <;> [rfl; exact False.elim (hc ‹c›)]
private lemma ite_pos_sg {α : Sort*} {c : Prop} [inst : Decidable c] (hc : c) {t e : α} :
    ite c t e = t := by cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hc)
private lemma ite_neg_sg {α : Sort*} {c : Prop} [inst : Decidable c] (hc : ¬ c) {t e : α} :
    ite c t e = e := by cases inst with | isTrue h => exact False.elim (hc h) | isFalse _ => rfl
private lemma single_one_ne {α R : Type*} [Zero R] [One R] {a x : α} (h : a ≠ x) :
    (Finsupp.single a (1 : R)) x = 0 := by classical exact Finsupp.single_eq_of_ne h.symm

/-! ### 1. Simplicial Filtration Inclusions and Bipartite Graphcodes -/

section SimplicialInclusionGraphcode
variable {V : Type u} {n : ℕ}
/-- Decidability of `IsAliveAt` via decidable order comparisons in `Fin (n + 1)`. -/
noncomputable instance instDecidableIsAliveAt (F : SFil V n) {p : ℕ} (htriv : TrivLast F p)
    (α : filtrationTerminalCycle F p) (ℓ : Fin (n + 1)) : Decidable (IsAliveAt F htriv α ℓ) :=
  inferInstanceAs (Decidable (cycleBirthIndex F α ≤ ℓ ∧ ℓ < cycleDeathIndex F htriv α))
/-- Coordinate weight over `ZMod 2` of `AL.basis u` along `AK.basis v` under the terminal cycle
inclusion map induced by `hLK (Fin.last n)`. -/
@[expose] noncomputable def simplicialGraphcodeWeight {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ} {htrivL : TrivLast L p} {htrivK : TrivLast K p}
    {ιL ιK : Type*} (AL : BarcodeBasis L p htrivL ιL) (AK : BarcodeBasis K p htrivK ιK)
    (v : ιK) (u : ιL) : ZMod 2 :=
  AK.basis.repr (zmodTwoCycleMap (hLK (Fin.last n)) p (AL.basis u)) v
/-- Unweighted bipartite `SimpleGraph` on `ιL ⊕ ιK` encoding the terminal cycle inclusion map
relative to barcode bases `AL` and `AK`. -/
@[expose] noncomputable def simplicialInclusionGraphcode {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ} {htrivL : TrivLast L p} {htrivK : TrivLast K p}
    {ιL ιK : Type*} (AL : BarcodeBasis L p htrivL ιL) (AK : BarcodeBasis K p htrivK ιK) :
    SimpleGraph (ιL ⊕ ιK) where
  Adj
    | .inl u, .inr v | .inr v, .inl u => simplicialGraphcodeWeight hLK AL AK v u = 1
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by rcases x with u | v <;> rcases y with u' | v' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with u | v <;> exact h⟩
/-- Vertex persistence-bar labeling on `ιL ⊕ ιK` attaching `cycleBar L htrivL (AL.basis u)` to
`.inl u` and `cycleBar K htrivK (AK.basis v)` to `.inr v`. -/
@[expose] noncomputable def simplicialInclusionVertexBar {L K : SFil V n} {p : ℕ}
    {htrivL : TrivLast L p} {htrivK : TrivLast K p} {ιL ιK : Type*}
    (AL : BarcodeBasis L p htrivL ιL) (AK : BarcodeBasis K p htrivK ιK) :
    ιL ⊕ ιK → Fin (n + 1) × Fin (n + 1)
  | .inl u => cycleBar L htrivL (AL.basis u)
  | .inr v => cycleBar K htrivK (AK.basis v)
section InclusionAPI
variable {L K : SFil V n} (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ}
  {htrivL : TrivLast L p} {htrivK : TrivLast K p} {ιL ιK : Type*}
  (AL : BarcodeBasis L p htrivL ιL) (AK : BarcodeBasis K p htrivK ιK)

/-- Definitional unfolding of `simplicialGraphcodeWeight`. -/
theorem simplicialGraphcodeWeight_def (v : ιK) (u : ιL) : simplicialGraphcodeWeight hLK AL AK v u =
    AK.basis.repr (zmodTwoCycleMap (hLK (Fin.last n)) p (AL.basis u)) v := rfl
/-- Decidability of adjacency in `simplicialInclusionGraphcode`. -/
noncomputable instance instDecidableRelSimplicialInclusionGraphcodeAdj :
    DecidableRel (simplicialInclusionGraphcode hLK AL AK).Adj
  | .inl u, .inr v => inferInstanceAs (Decidable (simplicialGraphcodeWeight hLK AL AK v u = 1))
  | .inr v, .inl u => inferInstanceAs (Decidable (simplicialGraphcodeWeight hLK AL AK v u = 1))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id
/-- Adjacency from `.inl u` to `.inr v` holds iff `simplicialGraphcodeWeight = 1`. -/
@[simp, grind =] theorem simplicialInclusionGraphcode_adj_inl_inr (u : ιL) (v : ιK) :
    (simplicialInclusionGraphcode hLK AL AK).Adj (.inl u) (.inr v) ↔
      simplicialGraphcodeWeight hLK AL AK v u = 1 := Iff.rfl
/-- Adjacency from `.inr v` to `.inl u` holds iff `simplicialGraphcodeWeight = 1`. -/
@[simp, grind =] theorem simplicialInclusionGraphcode_adj_inr_inl (v : ιK) (u : ιL) :
    (simplicialInclusionGraphcode hLK AL AK).Adj (.inr v) (.inl u) ↔
      simplicialGraphcodeWeight hLK AL AK v u = 1 := Iff.rfl
/-- Left-part vertices have no intra-part edges in `simplicialInclusionGraphcode`. -/
@[simp] theorem simplicialInclusionGraphcode_not_adj_inl_inl (u₁ u₂ : ιL) :
    ¬ (simplicialInclusionGraphcode hLK AL AK).Adj (.inl u₁) (.inl u₂) := id
/-- Right-part vertices have no intra-part edges in `simplicialInclusionGraphcode`. -/
@[simp] theorem simplicialInclusionGraphcode_not_adj_inr_inr (v₁ v₂ : ιK) :
    ¬ (simplicialInclusionGraphcode hLK AL AK).Adj (.inr v₁) (.inr v₂) := id
/-- Complete case characterization of adjacency in `simplicialInclusionGraphcode`. -/
theorem simplicialInclusionGraphcode_adj_iff (x y : ιL ⊕ ιK) :
    (simplicialInclusionGraphcode hLK AL AK).Adj x y ↔
      (∃ u v, x = .inl u ∧ y = .inr v ∧ simplicialGraphcodeWeight hLK AL AK v u = 1) ∨
        (∃ u v, x = .inr v ∧ y = .inl u ∧ simplicialGraphcodeWeight hLK AL AK v u = 1) := by
  rcases x with u | v <;> rcases y with u' | v' <;> simp
/-- Every simplicial inclusion graphcode is bipartite between `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_simplicialInclusionGraphcode :
    (simplicialInclusionGraphcode hLK AL AK).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_range_iff.mpr fun _ _ ↦ Sum.inl_ne_inr
  mem_of_adj x y h := by
    rcases x with u | v <;> rcases y with u' | v'
    · exact False.elim h
    · exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exact False.elim h
/-- Left-vertex evaluation of `simplicialInclusionVertexBar`. -/
@[simp, grind =] theorem simplicialInclusionVertexBar_inl (u : ιL) :
    simplicialInclusionVertexBar AL AK (.inl u) = cycleBar L htrivL (AL.basis u) := rfl
/-- Right-vertex evaluation of `simplicialInclusionVertexBar`. -/
@[simp, grind =] theorem simplicialInclusionVertexBar_inr (v : ιK) :
    simplicialInclusionVertexBar AL AK (.inr v) = cycleBar K htrivK (AK.basis v) := rfl
end InclusionAPI

/-! ### 2. Stagewise Cycle Restriction and Homology Map Recovery -/

/-- Commutativity of stage-`i` and terminal cycle maps across `hLK : ∀ i, L i ≤ K i`. -/
theorem zmodTwoCycleMap_last_comp_stage {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) (p : ℕ) (i : Fin (n + 1))
    (α : zmodTwoCycleSubmodule (L i) p) :
    zmodTwoCycleMap (hLK (Fin.last n)) p (zmodTwoCycleMap (L.monotone (Fin.le_last i)) p α) =
      zmodTwoCycleMap (K.monotone (Fin.le_last i)) p (zmodTwoCycleMap (hLK i) p α) :=
  (LinearMap.congr_fun (zmodTwoCycleMap_comp (L.monotone (Fin.le_last i)) (hLK (Fin.last n)) p)
    α).trans (LinearMap.congr_fun (zmodTwoCycleMap_comp (hLK i) (K.monotone (Fin.le_last i)) p)
      α).symm
/-- Terminal cycle inclusion maps `filtrationCycleSubmodule L p i` into
`filtrationCycleSubmodule K p i` at every filtration stage `i`. -/
theorem zmodTwoCycleMap_mem_filtrationCycleSubmodule {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ} {i : Fin (n + 1)}
    {γ : filtrationTerminalCycle L p} (hγ : γ ∈ filtrationCycleSubmodule L p i) :
    zmodTwoCycleMap (hLK (Fin.last n)) p γ ∈ filtrationCycleSubmodule K p i := by
  rcases hγ with ⟨α, rfl⟩
  exact ⟨zmodTwoCycleMap (hLK i) p α, (zmodTwoCycleMap_last_comp_stage hLK p i α).symm⟩
/-- Terminal cycle inclusion maps `filtrationBoundarySubmodule L p i` into
`filtrationBoundarySubmodule K p i` at every filtration stage `i`. -/
theorem zmodTwoCycleMap_mem_filtrationBoundarySubmodule {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ} {i : Fin (n + 1)}
    {γ : filtrationTerminalCycle L p} (hγ : γ ∈ filtrationBoundarySubmodule L p i) :
    zmodTwoCycleMap (hLK (Fin.last n)) p γ ∈ filtrationBoundarySubmodule K p i := by
  rcases hγ with ⟨c, hc, hEq⟩
  refine ⟨zmodTwoChainMap (hLK i) p c, zmodTwoChainMap_mem_zmodTwoBoundarySubmodule (hLK i) hc, ?_⟩
  have h1 := LinearMap.congr_fun (zmodTwoChainMap_comp (hLK i) (K.monotone (Fin.le_last i)) p) c
  have h2 := LinearMap.congr_fun
    (zmodTwoChainMap_comp (L.monotone (Fin.le_last i)) (hLK (Fin.last n)) p) c
  exact h1.trans (h2.symm.trans (congrArg (zmodTwoChainMap (hLK (Fin.last n)) p) hEq))

private lemma bornCycleBasis_repr_eq_terminal_repr {F : SFil V n} {p : ℕ} {htriv : TrivLast F p}
    {ι : Type*} (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1)) (β : zmodTwoCycleSubmodule (F i) p)
    (w : {w : ι // IsAlreadyBornAt F (B.basis w) i}) :
    (B.bornCycleBasis i).repr β w =
      B.basis.repr (zmodTwoCycleMap (F.monotone (Fin.le_last i)) p β) w.1 := by
  classical
  have hlin : (B.bornCycleBasis i).coord w =
      (B.basis.coord w.1).comp (zmodTwoCycleMap (F.monotone (Fin.le_last i)) p) := by
    refine (B.bornCycleBasis i).ext fun w' ↦ ?_
    simp only [Module.Basis.coord_apply, LinearMap.comp_apply, B.zmodTwoCycleMap_bornCycleBasis i,
      (B.bornCycleBasis i).repr_self, B.basis.repr_self]
    exact (Finsupp.single_apply_left Subtype.val_injective w' w 1).symm
  exact LinearMap.congr_fun hlin β
private lemma aliveHomologyBasis_repr_class_eq_born_repr {F : SFil V n} {p : ℕ}
    {htriv : TrivLast F p} {ι : Type*} (B : BarcodeBasis F p htriv ι) (i : Fin (n + 1))
    (β : zmodTwoCycleSubmodule (F i) p) (v : {v : ι // IsAliveAt F htriv (B.basis v) i}) :
    let hvBorn : IsAlreadyBornAt F (B.basis v.1) i := v.2.1
    (B.aliveHomologyBasis i).repr (zmodTwoHomologyClass (F i) β) v =
      (B.bornCycleBasis i).repr β ⟨v.1, hvBorn⟩ := by
  classical
  intro hvBorn
  let vBorn : {k : ι // IsAlreadyBornAt F (B.basis k) i} := ⟨v.1, hvBorn⟩
  let P := (zmodTwoBoundarySubmodule (F i) p).comap (zmodTwoCycleSubmodule (F i) p).subtype
  have hlin : ((B.aliveHomologyBasis i).coord v).comp P.mkQ = (B.bornCycleBasis i).coord vBorn := by
    refine (B.bornCycleBasis i).ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply, Submodule.mkQ_apply,
      ← zmodTwoHomologyClass_def]
    by_cases hw : IsAliveAt F htriv (B.basis w.1) i
    · rw [(B.aliveHomologyBasis_apply i ⟨w.1, hw⟩).symm, (B.aliveHomologyBasis i).repr_self,
        (B.bornCycleBasis i).repr_self]
      by_cases hEq : w.1 = v.1
      · rw [show (⟨w.1, hw⟩ : {k : ι // IsAliveAt F htriv (B.basis k) i}) = v from Subtype.ext hEq,
          show w = vBorn from Subtype.ext hEq, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne1 : (⟨w.1, hw⟩ : {k : ι // IsAliveAt F htriv (B.basis k) i}) ≠ v :=
          fun h ↦ hEq (congrArg Subtype.val h)
        have hne2 : w ≠ vBorn := fun h ↦ hEq (congrArg Subtype.val h)
        rw [single_one_ne hne1, single_one_ne hne2]
    · have hd := (hasDiedAt_iff_born_and_not_alive F htriv (B.basis w.1) i).mpr ⟨w.2, hw⟩
      rcases (cycleDeathIndex_le_iff F htriv (B.basis w.1) i).mp hd with ⟨c, hc, hEq⟩
      have hEq' : (B.bornCycleBasis i w : (F i).ZModTwoChain p) = c :=
        zmodTwoChainMap_injective (F.monotone (Fin.le_last i)) p
          ((congrArg Subtype.val (B.zmodTwoCycleMap_bornCycleBasis i w)).trans hEq.symm)
      have h0 : zmodTwoHomologyClass (F i) (B.bornCycleBasis i w) = 0 :=
        (zmodTwoHomologyClass_eq_zero_iff (F i) _).mpr (hEq'.symm ▸ hc)
      have hne : w ≠ vBorn := fun h ↦ hw (congrArg Subtype.val h ▸ v.2)
      rw [h0, map_zero, Finsupp.zero_apply, (B.bornCycleBasis i).repr_self, single_one_ne hne]
  exact LinearMap.congr_fun hlin β

section HomologyRecovery
variable {L K : SFil V n} (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ}
  {htrivL : TrivLast L p} {htrivK : TrivLast K p} {ιL ιK : Type*}
  (AL : BarcodeBasis L p htrivL ιL) (AK : BarcodeBasis K p htrivK ιK)

/-- If `AL.basis u` is already born at stage `i` and `.inl u` is adjacent to `.inr v` in the
simplicial inclusion graphcode, then `AK.basis v` is also already born at stage `i`. -/
theorem simplicialInclusion_alreadyBorn_of_adj {u : ιL} {v : ιK} {i : Fin (n + 1)}
    (hu : IsAlreadyBornAt L (AL.basis u) i)
    (hadj : (simplicialInclusionGraphcode hLK AL AK).Adj (.inl u) (.inr v)) :
    IsAlreadyBornAt K (AK.basis v) i := by
  have hmemK : zmodTwoCycleMap (hLK (Fin.last n)) p (AL.basis u) ∈
      basisSubspan AK.basis (fun w ↦ IsAlreadyBornAt K (AK.basis w) i) := by
    rw [AK.span_isAlreadyBornAt i]
    exact zmodTwoCycleMap_mem_filtrationCycleSubmodule hLK
      ((cycleBirthIndex_le_iff L (AL.basis u) i).mp hu)
  by_contra hv
  exact zero_ne_one (((mem_span_basis_subset_iff AK.basis
    {w | IsAlreadyBornAt K (AK.basis w) i} _).mp hmemK v hv).symm.trans hadj)
/-- If `AL.basis u` has died by stage `i` and `.inl u` is adjacent to `.inr v` in the simplicial
inclusion graphcode, then `AK.basis v` has also died by stage `i`. -/
theorem simplicialInclusion_hasDiedAt_of_adj {u : ιL} {v : ιK} {i : Fin (n + 1)}
    (hu : HasDiedAt L htrivL (AL.basis u) i)
    (hadj : (simplicialInclusionGraphcode hLK AL AK).Adj (.inl u) (.inr v)) :
    HasDiedAt K htrivK (AK.basis v) i := by
  have hmemK : zmodTwoCycleMap (hLK (Fin.last n)) p (AL.basis u) ∈
      basisSubspan AK.basis (fun w ↦ HasDiedAt K htrivK (AK.basis w) i) := by
    rw [AK.span_hasDiedAt i]
    exact zmodTwoCycleMap_mem_filtrationBoundarySubmodule hLK
      ((cycleDeathIndex_le_iff L htrivL (AL.basis u) i).mp hu)
  by_contra hv
  exact zero_ne_one (((mem_span_basis_subset_iff AK.basis
    {w | HasDiedAt K htrivK (AK.basis w) i} _).mp hmemK v hv).symm.trans hadj)
/-- Every graphcode edge from `u` in `L` to `v` in `K` satisfies both `birth_K(v) ≤ birth_L(u)` and
`death_K(v) ≤ death_L(u)`. -/
theorem simplicialInclusion_birth_and_death_le_of_adj {u : ιL} {v : ιK}
    (hadj : (simplicialInclusionGraphcode hLK AL AK).Adj (.inl u) (.inr v)) :
    cycleBirthIndex K (AK.basis v) ≤ cycleBirthIndex L (AL.basis u) ∧
      cycleDeathIndex K htrivK (AK.basis v) ≤ cycleDeathIndex L htrivL (AL.basis u) :=
  ⟨simplicialInclusion_alreadyBorn_of_adj hLK AL AK le_rfl hadj,
   simplicialInclusion_hasDiedAt_of_adj hLK AL AK le_rfl hadj⟩
/-- **Stagewise homology coordinate recovery**: at every filtration stage `i`, the coordinate of
`zmodTwoHomologyMap (hLK i) p (AL.aliveHomologyBasis i u)` along `AK.aliveHomologyBasis i v` equals
the terminal graphcode weight `simplicialGraphcodeWeight hLK AL AK v.1 u.1`. -/
theorem zmodTwoHomologyMap_aliveHomologyBasis_repr_eq (i : Fin (n + 1))
    (u : {u : ιL // IsAliveAt L htrivL (AL.basis u) i})
    (v : {v : ιK // IsAliveAt K htrivK (AK.basis v) i}) :
    (AK.aliveHomologyBasis i).repr
        (zmodTwoHomologyMap (hLK i) p (AL.aliveHomologyBasis i u)) v =
      simplicialGraphcodeWeight hLK AL AK v.1 u.1 := by
  let huBorn : IsAlreadyBornAt L (AL.basis u.1) i := u.2.1
  have huApp : AL.aliveHomologyBasis i u =
      zmodTwoHomologyClass (L i) (AL.bornCycleBasis i ⟨u.1, huBorn⟩) :=
    AL.aliveHomologyBasis_apply i u
  rw [huApp, zmodTwoHomologyMap_class, aliveHomologyBasis_repr_class_eq_born_repr,
    bornCycleBasis_repr_eq_terminal_repr, ← zmodTwoCycleMap_last_comp_stage hLK p i,
    AL.zmodTwoCycleMap_bornCycleBasis i, simplicialGraphcodeWeight_def]
/-- Adjacency characterization of stagewise homology coordinates on alive basis elements. -/
theorem zmodTwoHomologyMap_aliveHomologyBasis_repr_eq_one_iff (i : Fin (n + 1))
    (u : {u : ιL // IsAliveAt L htrivL (AL.basis u) i})
    (v : {v : ιK // IsAliveAt K htrivK (AK.basis v) i}) :
    (AK.aliveHomologyBasis i).repr
        (zmodTwoHomologyMap (hLK i) p (AL.aliveHomologyBasis i u)) v = 1 ↔
      (simplicialInclusionGraphcode hLK AL AK).Adj (.inl u.1) (.inr v.1) := by
  rw [zmodTwoHomologyMap_aliveHomologyBasis_repr_eq, simplicialInclusionGraphcode_adj_inl_inr]
/-- **Stagewise homology map recovery theorem**: discarding dead target cycles from the graphcode
neighbors of `u` recovers `zmodTwoHomologyMap (hLK i) p (AL.aliveHomologyBasis i u)` in
`ZModTwoHomology (K i) p`. -/
theorem zmodTwoHomologyMap_aliveHomologyBasis_eq_sum [Fintype ιK] (i : Fin (n + 1))
    (u : {u : ιL // IsAliveAt L htrivL (AL.basis u) i}) :
    zmodTwoHomologyMap (hLK i) p (AL.aliveHomologyBasis i u) =
      ∑ v : {v : ιK // IsAliveAt K htrivK (AK.basis v) i},
        if (simplicialInclusionGraphcode hLK AL AK).Adj (.inl u.1) (.inr v.1) then
          AK.aliveHomologyBasis i v else 0 := by
  refine ((AK.aliveHomologyBasis i).sum_repr _).symm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [zmodTwoHomologyMap_aliveHomologyBasis_repr_eq hLK AL AK i u v, zmod2_smul_eq_ite]; rfl
end HomologyRecovery
end SimplicialInclusionGraphcode

/-! ### 3. Basis Dependence and Non-Invariance on Simplicial Filtrations -/

section Fig3GraphcodeBasisDependence

/-- Simplicial inclusion graphcode for `fig3Lower_le_fig3Upper` using `(abcd, abd)` on the lower
filtration and `(abd, bcd)` on the upper filtration. -/
noncomputable abbrev fig3Graphcode_abd_bcd : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  simplicialInclusionGraphcode (V := Fin 4) (n := 3)
    (htrivL := subsingleton_zmodTwoHomology_fig3Terminal)
    (htrivK := subsingleton_zmodTwoHomology_fig3Terminal) fig3Lower_le_fig3Upper
    fig3LowerFiltration_abcd_abd_barcodeBasis fig3UpperFiltration_abd_bcd_barcodeBasis
/-- Simplicial inclusion graphcode for `fig3Lower_le_fig3Upper` using `(abcd, abd)` on the lower
filtration and `(abd, abcd)` on the upper filtration. -/
noncomputable abbrev fig3Graphcode_abd_abcd : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  simplicialInclusionGraphcode (V := Fin 4) (n := 3)
    (htrivL := subsingleton_zmodTwoHomology_fig3Terminal)
    (htrivK := subsingleton_zmodTwoHomology_fig3Terminal) fig3Lower_le_fig3Upper
    fig3LowerFiltration_abcd_abd_barcodeBasis fig3UpperFiltration_abd_abcd_barcodeBasis
private lemma fig3LastCycleMap_apply (α : zmodTwoCycleSubmodule fig3TerminalComplex 1) :
    zmodTwoCycleMap (fig3Lower_le_fig3Upper (Fin.last 3)) 1 α = α := by
  have hle : fig3Lower_le_fig3Upper (Fin.last 3) = le_refl fig3TerminalComplex :=
    Subsingleton.elim _ _
  exact LinearMap.congr_fun (hle ▸ zmodTwoCycleMap_id fig3TerminalComplex 1) α
/-- In `fig3Graphcode_abd_bcd`, `.inl 0` (`abcd`) is adjacent to both `.inr 0` (`abd`) and
`.inr 1` (`bcd`), while `.inl 1` (`abd`) is adjacent only to `.inr 0`. -/
theorem fig3Graphcode_abd_bcd_adj_iff (u v : Fin 2) :
    fig3Graphcode_abd_bcd.Adj (.inl u) (.inr v) ↔
      (u = 0 ∧ (v = 0 ∨ v = 1)) ∨ (u = 1 ∧ v = 0) := by
  let α : zmodTwoCycleSubmodule fig3TerminalComplex 1 := fig3BasisABCD_ABD u
  have hmap : fig3Graphcode_abd_bcd.Adj (.inl u) (.inr v) ↔ fig3BasisABD_BCD.repr α v = 1 :=
    iff_of_eq (congrArg (fun z ↦ fig3BasisABD_BCD.repr z v = 1) (fig3LastCycleMap_apply α))
  rw [hmap]; fin_cases u
  · have hα : α = fig3BasisABD_BCD 0 + fig3BasisABD_BCD 1 := by
      change fig3BasisABCD_ABD 0 = _; rw [bLA_ev.1, bAB_ev.1, bAB_ev.2]; rfl
    rw [hα, map_add, Finsupp.add_apply, fig3BasisABD_BCD.repr_self, fig3BasisABD_BCD.repr_self]
    fin_cases v <;> simp
  · rw [show α = fig3BasisABD_BCD 0 from bLA_ev.2.trans bAB_ev.1.symm, fig3BasisABD_BCD.repr_self]
    fin_cases v <;> simp
/-- In `fig3Graphcode_abd_abcd`, `.inl 0` (`abcd`) is adjacent only to `.inr 1` (`abcd`), and
`.inl 1` (`abd`) is adjacent only to `.inr 0` (`abd`). -/
theorem fig3Graphcode_abd_abcd_adj_iff (u v : Fin 2) :
    fig3Graphcode_abd_abcd.Adj (.inl u) (.inr v) ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  let α : filtrationTerminalCycle fig3UpperFiltration 1 := fig3BasisABCD_ABD u
  have hmap : fig3Graphcode_abd_abcd.Adj (.inl u) (.inr v) ↔ fig3BasisABD_ABCD.repr α v = 1 :=
    iff_of_eq (congrArg (fun z ↦ fig3BasisABD_ABCD.repr z v = 1) (fig3LastCycleMap_apply α))
  rw [hmap]; have hbUA1 : fig3BasisABD_ABCD 1 = fig3CycleABCD := mkFig3_1 _ _ _ _
  fin_cases u
  · rw [show α = fig3BasisABD_ABCD 1 from bLA_ev.1.trans hbUA1.symm, fig3BasisABD_ABCD.repr_self]
    fin_cases v <;> simp
  · rw [show α = fig3BasisABD_ABCD 0 from bLA_ev.2.trans bUA_0.symm, fig3BasisABD_ABCD.repr_self]
    fin_cases v <;> simp
private lemma fig3Graphcode_abd_abcd_unique_neighbor {x y₀ y₁ : Fin 2 ⊕ Fin 2}
    (h0 : fig3Graphcode_abd_abcd.Adj x y₀) (h1 : fig3Graphcode_abd_abcd.Adj x y₁) : y₀ = y₁ := by
  have hadj : ∀ a b : Fin 2 ⊕ Fin 2, fig3Graphcode_abd_abcd.Adj a b ↔
      (a = .inl 0 ∧ b = .inr 1) ∨ (a = .inl 1 ∧ b = .inr 0) ∨
        (a = .inr 1 ∧ b = .inl 0) ∨ (a = .inr 0 ∧ b = .inl 1) := fun a b ↦ by
    rcases a with u | v <;> rcases b with u' | v'
    · exact iff_of_false id (by simp)
    · rw [fig3Graphcode_abd_abcd_adj_iff]; revert u v'; decide
    · rw [SimpleGraph.adj_comm, fig3Graphcode_abd_abcd_adj_iff]; revert u' v; decide
    · exact iff_of_false id (by simp)
  rw [hadj] at h0 h1; revert x y₀ y₁ h0 h1; decide
/-- **Basis dependence / non-invariance of simplicial graphcodes**: changing the upper barcode
basis on the same simplicial filtration inclusion produces non-isomorphic graphcodes. -/
theorem fig3Graphcode_not_iso : IsEmpty (fig3Graphcode_abd_bcd ≃g fig3Graphcode_abd_abcd) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 := (fig3Graphcode_abd_bcd_adj_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have h1 := (fig3Graphcode_abd_bcd_adj_iff 0 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  exact absurd (e.injective (fig3Graphcode_abd_abcd_unique_neighbor
    (e.map_adj_iff.mpr h0) (e.map_adj_iff.mpr h1))) (by decide)

end Fig3GraphcodeBasisDependence

/-! ### 4. Simplicial Bifiltrations, Layered `ℝ³` Embedding, and Relevance Subgraphs -/

section SimplicialBifiltrations
variable {V : Type u}

/-- A finite `(m + 1) × (n + 1)` simplicial bifiltration on vertex type `V`, monotone with respect
to the product order on `Fin (m + 1) × Fin (n + 1)`. -/
abbrev SimplicialBifiltration (V : Type u) (m n : ℕ) :=
  Fin (m + 1) × Fin (n + 1) →o PreAbstractSimplicialComplex V
/-- Horizontal `1`-parameter simplicial filtration `j ↦ B (i, j)` of a bifiltration `B`. -/
@[expose] def horizSimplicialFiltration {m n : ℕ} (B : SimplicialBifiltration V m n)
    (i : Fin (m + 1)) : SFil V n where
  toFun j := B (i, j)
  monotone' _ _ h := B.monotone ⟨le_rfl, h⟩
/-- Stage evaluation of `horizSimplicialFiltration`. -/
@[simp, grind =] theorem horizSimplicialFiltration_apply {m n : ℕ}
    (B : SimplicialBifiltration V m n) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    horizSimplicialFiltration B i j = B (i, j) := rfl
/-- Stagewise subcomplex inclusion between horizontal slices `i₁ ≤ i₂` of a bifiltration `B`. -/
theorem horizSimplicialFiltration_le {m n : ℕ} (B : SimplicialBifiltration V m n)
    {i₁ i₂ : Fin (m + 1)} (hi : i₁ ≤ i₂) (j : Fin (n + 1)) :
    horizSimplicialFiltration B i₁ j ≤ horizSimplicialFiltration B i₂ j :=
  B.monotone ⟨hi, le_rfl⟩

private def bifiltrationStepRel {m n : ℕ} (B : SimplicialBifiltration V m n) {p : ℕ}
    (htriv : ∀ i : Fin (m + 1), TrivLast (horizSimplicialFiltration B i) p)
    {ι : Fin (m + 1) → Type*}
    (A : ∀ i : Fin (m + 1), BarcodeBasis (horizSimplicialFiltration B i) p (htriv i) (ι i))
    (u v : Σ i : Fin (m + 1), ι i) : Prop :=
  ∃ (hi : u.1.val + 1 < m + 1) (w : ι ⟨u.1.val + 1, hi⟩), v = ⟨⟨u.1.val + 1, hi⟩, w⟩ ∧
    (simplicialInclusionGraphcode
      (horizSimplicialFiltration_le B (Nat.le_succ u.1.val : u.1 ≤ ⟨u.1.val + 1, hi⟩))
      (A u.1) (A ⟨u.1.val + 1, hi⟩)).Adj (.inl u.2) (.inr w)
/-- Layered `SimpleGraph` on `Σ i : Fin (m + 1), ι i` formed as the union of consecutive
horizontal-slice simplicial inclusion graphcodes. -/
noncomputable def simplicialBifiltrationGraphcode {m n : ℕ} (B : SimplicialBifiltration V m n)
    {p : ℕ} (htriv : ∀ i : Fin (m + 1), TrivLast (horizSimplicialFiltration B i) p)
    {ι : Fin (m + 1) → Type*}
    (A : ∀ i : Fin (m + 1), BarcodeBasis (horizSimplicialFiltration B i) p (htriv i) (ι i)) :
    SimpleGraph (Σ i : Fin (m + 1), ι i) where
  Adj u v := bifiltrationStepRel B htriv A u v ∨ bifiltrationStepRel B htriv A v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hu, _⟩ | ⟨_, _, hu, _⟩ <;>
    · have hval := congrArg (fun x : Σ i : Fin (m + 1), ι i ↦ x.1.val) hu; dsimp at hval; omega⟩
/-- Natural layered embedding of bifiltration graphcode vertices into `ℝ × ℝ × ℝ` sending `⟨i, k⟩`
with bar `[b, d)` in horizontal slice `i` to `(b, d, i)`. -/
@[expose] noncomputable def simplicialGraphcodeEmbedR3 {m n : ℕ}
    (B : SimplicialBifiltration V m n) {p : ℕ}
    (htriv : ∀ i : Fin (m + 1), TrivLast (horizSimplicialFiltration B i) p)
    {ι : Fin (m + 1) → Type*}
    (A : ∀ i : Fin (m + 1), BarcodeBasis (horizSimplicialFiltration B i) p (htriv i) (ι i))
    (x : Σ i : Fin (m + 1), ι i) : ℝ × ℝ × ℝ :=
  (((cycleBirthIndex (horizSimplicialFiltration B x.1) ((A x.1).basis x.2)).val : ℝ),
   ((cycleDeathIndex (horizSimplicialFiltration B x.1) (htriv x.1) ((A x.1).basis x.2)).val : ℝ),
   (x.1.val : ℝ))

section BifiltrationAPI
variable {m n : ℕ} (B : SimplicialBifiltration V m n) {p : ℕ}
  (htriv : ∀ i : Fin (m + 1), TrivLast (horizSimplicialFiltration B i) p)
  {ι : Fin (m + 1) → Type*}
  (A : ∀ i : Fin (m + 1), BarcodeBasis (horizSimplicialFiltration B i) p (htriv i) (ι i))

/-- Adjacency between consecutive slices `i` and `i + 1` in `simplicialBifiltrationGraphcode`
agrees with the pairwise `simplicialInclusionGraphcode`. -/
theorem simplicialBifiltrationGraphcode_adj_step_iff (i : Fin (m + 1)) (hi : i.val + 1 < m + 1)
    (u : ι i) (w : ι ⟨i.val + 1, hi⟩) :
    (simplicialBifiltrationGraphcode B htriv A).Adj ⟨i, u⟩ ⟨⟨i.val + 1, hi⟩, w⟩ ↔
      (simplicialInclusionGraphcode
        (horizSimplicialFiltration_le B (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩))
        (A i) (A ⟨i.val + 1, hi⟩)).Adj (.inl u) (.inr w) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hi, w, rfl, h⟩⟩
  rcases h with ⟨_, _, heq, hadj⟩ | ⟨_, _, heq, _⟩
  · cases heq; exact hadj
  · have hval := congrArg (fun x : Σ j : Fin (m + 1), ι j ↦ x.1.val) heq; dsimp at hval; omega
/-- Every edge of `simplicialBifiltrationGraphcode` connects consecutive horizontal layers. -/
theorem simplicialBifiltrationGraphcode_layer_dist {u v : Σ i : Fin (m + 1), ι i}
    (h : (simplicialBifiltrationGraphcode B htriv A).Adj u v) :
    |((u.1.val : ℤ) - (v.1.val : ℤ))| = 1 := by
  rcases h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
  · rw [show (u.1.val : ℤ) - ↑(u.1.val + 1) = -1 by push_cast; ring]; norm_num
  · rw [show (↑(v.1.val + 1) : ℤ) - (v.1.val : ℤ) = 1 by push_cast; ring]; norm_num
/-- Evaluation of `simplicialGraphcodeEmbedR3` on `⟨i, k⟩`. -/
@[simp, grind =] theorem simplicialGraphcodeEmbedR3_apply (i : Fin (m + 1)) (k : ι i) :
    simplicialGraphcodeEmbedR3 B htriv A ⟨i, k⟩ =
      (((cycleBirthIndex (horizSimplicialFiltration B i) ((A i).basis k)).val : ℝ),
       ((cycleDeathIndex (horizSimplicialFiltration B i) (htriv i) ((A i).basis k)).val : ℝ),
       (i.val : ℝ)) := rfl
/-- Every embedded vertex `(b, d, i)` in `ℝ × ℝ × ℝ` lies on or above the birth-death diagonal
(`b ≤ d`), and adjacent vertices have third-coordinate distance equal to `1`. -/
theorem simplicialGraphcodeEmbedR3_layered :
    (∀ x : Σ i : Fin (m + 1), ι i, (simplicialGraphcodeEmbedR3 B htriv A x).1 ≤
        (simplicialGraphcodeEmbedR3 B htriv A x).2.1) ∧
    (∀ {u v : Σ i : Fin (m + 1), ι i}, (simplicialBifiltrationGraphcode B htriv A).Adj u v →
        |(simplicialGraphcodeEmbedR3 B htriv A u).2.2 -
          (simplicialGraphcodeEmbedR3 B htriv A v).2.2| = 1) := by
  refine ⟨fun ⟨i, k⟩ ↦ Nat.cast_le.mpr
    (cycleBirthIndex_le_cycleDeathIndex (horizSimplicialFiltration B i) (htriv i) ((A i).basis k)),
    fun {u v} hadj ↦ ?_⟩
  have habs := congrArg (Int.cast (R := ℝ))
    (simplicialBifiltrationGraphcode_layer_dist B htriv A hadj)
  have hcast : (((u.1.val : ℤ) - (v.1.val : ℤ) : ℤ) : ℝ) = (u.1.val : ℝ) - (v.1.val : ℝ) := by
    push_cast; ring
  rwa [Int.cast_abs, hcast, Int.cast_one] at habs
end BifiltrationAPI

/-- Additive persistence `d - b` of a discrete persistence bar `(b, d)`. -/
@[expose] def barPersistence {n : ℕ} (bar : Fin (n + 1) × Fin (n + 1)) : ℕ := bar.2.val - bar.1.val
/-- Evaluation of `barPersistence`. -/
@[simp, grind =] theorem barPersistence_apply {n : ℕ} (bar : Fin (n + 1) × Fin (n + 1)) :
    barPersistence bar = bar.2.val - bar.1.val := rfl
/-- `barPersistence bar` is strictly positive iff `bar.1 < bar.2`. -/
theorem barPersistence_pos_iff_lt {n : ℕ} (bar : Fin (n + 1) × Fin (n + 1)) :
    0 < barPersistence bar ↔ bar.1 < bar.2 := by simp only [barPersistence, Fin.lt_def]; omega
/-- Exactness without truncation of `barPersistence` on every `cycleBar`. -/
theorem cycleBirthIndex_add_barPersistence {n : ℕ} {F : SFil V n} {p : ℕ} (htriv : TrivLast F p)
    (α : filtrationTerminalCycle F p) :
    (cycleBirthIndex F α).val + barPersistence (cycleBar F htriv α) =
      (cycleDeathIndex F htriv α).val := by
  have hle : (cycleBirthIndex F α).val ≤ (cycleDeathIndex F htriv α).val :=
    cycleBirthIndex_le_cycleDeathIndex F htriv α
  change (cycleBirthIndex F α).val + ((cycleDeathIndex F htriv α).val - (cycleBirthIndex F α).val) =
    (cycleDeathIndex F htriv α).val; omega
/-- Induced subgraph of `G` on relevant vertices whose bar persistence strictly exceeds
`threshold`. -/
abbrev relevantSubgraph {W : Type*} {n : ℕ} (G : SimpleGraph W)
    (vertexBar : W → Fin (n + 1) × Fin (n + 1)) (threshold : ℕ) :
    SimpleGraph {w : W // threshold < barPersistence (vertexBar w)} :=
  G.induce {w : W | threshold < barPersistence (vertexBar w)}
/-- Adjacency in `relevantSubgraph` is inherited from the ambient graph `G`. -/
theorem relevantSubgraph_adj_iff {W : Type*} {n : ℕ} (G : SimpleGraph W)
    (vertexBar : W → Fin (n + 1) × Fin (n + 1)) (threshold : ℕ)
    (u v : {w : W // threshold < barPersistence (vertexBar w)}) :
    (relevantSubgraph G vertexBar threshold).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl
/-- Concrete `2 × 4` simplicial bifiltration stacking `fig3LowerFiltration` below
`fig3UpperFiltration`. -/
def fig3Bifiltration : SimplicialBifiltration (Fin 4) 1 3 where
  toFun q := if q.1 = 0 then fig3LowerFiltration q.2 else fig3UpperFiltration q.2
  monotone' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ ↦ by
    dsimp only at hi hj ⊢; fin_cases i₁ <;> fin_cases i₂
    · exact fig3LowerFiltration.monotone hj
    · exact (fig3LowerFiltration.monotone hj).trans (fig3Lower_le_fig3Upper j₂)
    · exact absurd hi (by decide)
    · exact fig3UpperFiltration.monotone hj
private lemma fig3Upper_abd_bcd_bars :
    cycleBar fig3UpperFiltration subsingleton_zmodTwoHomology_fig3Terminal
        (fig3UpperFiltration_abd_bcd_barcodeBasis.basis 0) = (0, 2) ∧
      cycleBar fig3UpperFiltration subsingleton_zmodTwoHomology_fig3Terminal
        (fig3UpperFiltration_abd_bcd_barcodeBasis.basis 1) = (1, 3) := by
  let hb0 : (fig3BasisABD_BCD :
      Module.Basis (Fin 2) (ZMod 2) (filtrationTerminalCycle fig3UpperFiltration 1)) 0 =
      fig3BasisABD_ABCD 0 := Subtype.ext (congrArg Subtype.val (bAB_ev.1.trans bUA_0.symm))
  have h := indices_of_spanFin2Ite subsingleton_zmodTwoHomology_fig3Terminal fig3BasisABD_BCD
    (fig3Upper_cycle_ite hb0) (upper_bdy_ite hb0)
  exact ⟨Prod.ext h.1 h.2.1, Prod.ext h.2.2.1 h.2.2.2⟩
/-- At `threshold = 0`, relevance filtering on the two-row benchmark excludes `.inl 1` (bar
`[2, 2)`, persistence `0`) while retaining `.inl 0` (`[1, 3)`), `.inr 0` (`[0, 2)`), and
`.inr 1` (`[1, 3)`). -/
theorem fig3RelevantVertex_iff (w : Fin 2 ⊕ Fin 2) :
    0 < barPersistence (simplicialInclusionVertexBar
      (L := fig3LowerFiltration) (K := fig3UpperFiltration)
      (htrivL := subsingleton_zmodTwoHomology_fig3Terminal)
      (htrivK := subsingleton_zmodTwoHomology_fig3Terminal)
      fig3LowerFiltration_abcd_abd_barcodeBasis fig3UpperFiltration_abd_bcd_barcodeBasis w) ↔
      w = .inl 0 ∨ w = .inr 0 ∨ w = .inr 1 := by
  rcases fig3LowerFiltration_abcd_abd_bars with ⟨hL0, hL1⟩
  rcases fig3Upper_abd_bcd_bars with ⟨hU0, hU1⟩
  have hL0' : cycleBar fig3LowerFiltration subsingleton_zmodTwoHomology_fig3Terminal
      (fig3LowerFiltration_abcd_abd_barcodeBasis.basis 0) = (1, 3) := hL0
  have hL1' : cycleBar fig3LowerFiltration subsingleton_zmodTwoHomology_fig3Terminal
      (fig3LowerFiltration_abcd_abd_barcodeBasis.basis 1) = (2, 2) := hL1
  rcases w with u | v
  · fin_cases u
    · change 0 < barPersistence (cycleBar fig3LowerFiltration
        subsingleton_zmodTwoHomology_fig3Terminal
        (fig3LowerFiltration_abcd_abd_barcodeBasis.basis 0)) ↔ _; rw [hL0']; decide
    · change 0 < barPersistence (cycleBar fig3LowerFiltration
        subsingleton_zmodTwoHomology_fig3Terminal
        (fig3LowerFiltration_abcd_abd_barcodeBasis.basis 1)) ↔ _; rw [hL1']; decide
  · fin_cases v
    · change 0 < barPersistence (cycleBar fig3UpperFiltration
        subsingleton_zmodTwoHomology_fig3Terminal
        (fig3UpperFiltration_abd_bcd_barcodeBasis.basis 0)) ↔ _; rw [hU0]; decide
    · change 0 < barPersistence (cycleBar fig3UpperFiltration
        subsingleton_zmodTwoHomology_fig3Terminal
        (fig3UpperFiltration_abd_bcd_barcodeBasis.basis 1)) ↔ _; rw [hU1]; decide
/-- Both outgoing edges from `.inl 0` (`abcd`) to `.inr 0` (`abd`) and `.inr 1` (`bcd`) survive in
the `threshold = 0` relevance-filtered subgraph. -/
theorem fig3RelevantSubgraph_adj_iff :
    let vertexBar := simplicialInclusionVertexBar
      (L := fig3LowerFiltration) (K := fig3UpperFiltration)
      (htrivL := subsingleton_zmodTwoHomology_fig3Terminal)
      (htrivK := subsingleton_zmodTwoHomology_fig3Terminal)
      fig3LowerFiltration_abcd_abd_barcodeBasis fig3UpperFiltration_abd_bcd_barcodeBasis
    let Grel := relevantSubgraph fig3Graphcode_abd_bcd vertexBar 0
    Grel.Adj ⟨.inl 0, (fig3RelevantVertex_iff (.inl 0)).mpr (Or.inl rfl)⟩
        ⟨.inr 0, (fig3RelevantVertex_iff (.inr 0)).mpr (Or.inr (Or.inl rfl))⟩ ∧
      Grel.Adj ⟨.inl 0, (fig3RelevantVertex_iff (.inl 0)).mpr (Or.inl rfl)⟩
        ⟨.inr 1, (fig3RelevantVertex_iff (.inr 1)).mpr (Or.inr (Or.inr rfl))⟩ :=
  ⟨(fig3Graphcode_abd_bcd_adj_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩),
   (fig3Graphcode_abd_bcd_adj_iff 0 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩

end SimplicialBifiltrations

/-! ### 5. Bridge to General Persistence Module Graphcodes -/

section PersistenceModuleBridge

/-- The `1`-parameter persistence module `Fin n ⥤ ModuleCat.{u} (ZMod 2)` sending `i : Fin n` to
`ZModTwoHomology (F i.castSucc) p` along the non-terminal stages of `F`. -/
@[expose] noncomputable def simplicialPersistenceModule {V : Type u} {n : ℕ}
    (F : SFil V n) (p : ℕ) : Fin n ⥤ ModuleCat.{u} (ZMod 2) where
  obj i := ModuleCat.of (ZMod 2) (ZModTwoHomology (F i.castSucc) p)
  map {_ _} f := ModuleCat.ofHom
    (zmodTwoHomologyMap (F.monotone (Fin.castSucc_le_castSucc_iff.mpr (leOfHom f))) p)
  map_id i := ModuleCat.hom_ext (zmodTwoHomologyMap_id (F i.castSucc) p)
  map_comp _ _ := ModuleCat.hom_ext (zmodTwoHomologyMap_comp _ _ p).symm
/-- Object evaluation of `simplicialPersistenceModule`. -/
@[simp, grind =] theorem simplicialPersistenceModule_obj {V : Type u} {n : ℕ}
    (F : SFil V n) (p : ℕ) (i : Fin n) : (simplicialPersistenceModule F p).obj i =
      ModuleCat.of (ZMod 2) (ZModTwoHomology (F i.castSucc) p) := rfl
/-- Morphism evaluation of `simplicialPersistenceModule`. -/
@[simp, grind =] theorem simplicialPersistenceModule_map {V : Type u} {n : ℕ}
    (F : SFil V n) (p : ℕ) {i j : Fin n} (f : i ⟶ j) :
    (simplicialPersistenceModule F p).map f = ModuleCat.ofHom
      (zmodTwoHomologyMap (F.monotone (Fin.castSucc_le_castSucc_iff.mpr (leOfHom f))) p) := rfl
/-- Induced morphism of persistence modules `simplicialPersistenceModule L p ⟶
simplicialPersistenceModule K p` from a stagewise filtration inclusion `hLK : ∀ i, L i ≤ K i`. -/
@[expose] noncomputable def simplicialPersistenceHom {V : Type u} {n : ℕ} {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) (p : ℕ) :
    simplicialPersistenceModule L p ⟶ simplicialPersistenceModule K p where
  app i := ModuleCat.ofHom (zmodTwoHomologyMap (hLK i.castSucc) p)
  naturality {_ _} _ := ModuleCat.hom_ext
    ((zmodTwoHomologyMap_comp _ _ p).trans (zmodTwoHomologyMap_comp _ _ p).symm)
/-- Componentwise evaluation of `simplicialPersistenceHom`. -/
@[simp, grind =] theorem simplicialPersistenceHom_app {V : Type u} {n : ℕ} {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) (p : ℕ) (i : Fin n) :
    (simplicialPersistenceHom hLK p).app i =
      ModuleCat.ofHom (zmodTwoHomologyMap (hLK i.castSucc) p) := rfl

private lemma moduleCat_hom_sum_sg {k : Type u} [Ring k] {X Y : ModuleCat.{u} k} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) (x : X) : (∑ a ∈ s, f a).hom x = ∑ a ∈ s, (f a).hom x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ModuleCat.hom_add, LinearMap.add_apply, ih]
private lemma sum_dite_fin_subtype {α : Type*} [AddCommMonoid α] {N : ℕ} (P : Fin N → Prop)
    [DecidablePred P] (g : {s : Fin N // P s} → α) :
    (∑ s : Fin N, if hs : P s then g ⟨s, hs⟩ else 0) = ∑ x : {s : Fin N // P s}, g x := by
  let g' : Fin N → α := fun s ↦ if hs : P s then g ⟨s, hs⟩ else 0
  let emb : {s : Fin N // P s} ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
  change ∑ s ∈ Finset.univ, g' s = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun x _ ↦ dite_pos_sg x.2
  · intro s _ hs
    exact dite_neg_sg fun hP ↦ hs (Finset.mem_map.mpr ⟨⟨s, hP⟩, Finset.mem_univ _, rfl⟩)
private structure StageBasisSystem (k : Type u) [Ring k] {n : ℕ}
    (M : Fin n ⥤ ModuleCat.{u} k) (N : ℕ) (birth death : Fin N → Fin (n + 1)) where
  hlt : ∀ s : Fin N, birth s < death s
  basis : ∀ i : Fin n,
    Module.Basis {s : Fin N // birth s ≤ i.castSucc ∧ i.castSucc < death s} k (M.obj i)
  hmap : ∀ {i j : Fin n} (hij : i ≤ j)
    (s : {s : Fin N // birth s ≤ i.castSucc ∧ i.castSucc < death s}),
    M.map (homOfLE hij) (basis i s) =
      if hsj : birth s.1 ≤ j.castSucc ∧ j.castSucc < death s.1 then basis j ⟨s.1, hsj⟩ else 0
private noncomputable def StageBasisSystem.inHom {k : Type u} [Ring k] {n N : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} {birth death : Fin N → Fin (n + 1)}
    (S : StageBasisSystem k M N birth death) (s : Fin N) : hoMod k (birth s) (death s) ⟶ M :=
  let fn : ∀ i : Fin n, (hoMod k (birth s) (death s)).obj i ⟶ M.obj i := fun i ↦
    if hs : birth s ≤ i.castSucc ∧ i.castSucc < death s then
      (hoEquiv k hs).toModuleIso.hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (S.basis i ⟨s, hs⟩)) else 0
  { app := fn, naturality := fun {i j} f ↦ by
      by_cases hsi : birth s ≤ i.castSucc ∧ i.castSucc < death s
      · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
        dsimp only [fn]; rw [dite_pos_sg hsi, show ((hoEquiv k hsi).toModuleIso.hom ≫
          ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (S.basis i ⟨s, hsi⟩))).hom x =
          (hoEquiv k hsi x) • S.basis i ⟨s, hsi⟩ from rfl,
          Subsingleton.elim f (homOfLE (leOfHom f)), map_smul, S.hmap (leOfHom f)]
        by_cases hsj : birth s ≤ j.castSucc ∧ j.castSucc < death s
        · rw [dite_pos_sg hsj, dite_pos_sg hsj]
          exact congrArg (· • S.basis j ⟨s, hsj⟩)
            (halfOpenIntervalModule_map_coord k (homOfLE (leOfHom f)) hsi hsj x)
        · rw [dite_neg_sg hsj, dite_neg_sg hsj, smul_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
      · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hsi).eq_of_src _ _ }
private noncomputable def StageBasisSystem.outHom {k : Type u} [Ring k] {n N : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} {birth death : Fin N → Fin (n + 1)}
    (S : StageBasisSystem k M N birth death) (s : Fin N) : M ⟶ hoMod k (birth s) (death s) :=
  let fn : ∀ i : Fin n, M.obj i ⟶ (hoMod k (birth s) (death s)).obj i := fun i ↦
    if hs : birth s ≤ i.castSucc ∧ i.castSucc < death s then
      ModuleCat.ofHom ((S.basis i).coord ⟨s, hs⟩) ≫ (hoEquiv k hs).toModuleIso.inv else 0
  { app := fn, naturality := fun {i j} f ↦ by
      by_cases hsj : birth s ≤ j.castSucc ∧ j.castSucc < death s
      · apply ModuleCat.hom_ext; refine (S.basis i).ext fun r ↦ ?_; apply (hoEquiv k hsj).injective
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
        dsimp only [fn]; rw [dite_pos_sg hsj, Subsingleton.elim f (homOfLE (leOfHom f)),
          S.hmap (leOfHom f) r]
        have hLHS : hoEquiv k hsj ((ModuleCat.ofHom ((S.basis j).coord ⟨s, hsj⟩) ≫
              (hoEquiv k hsj).toModuleIso.inv).hom
              (if hrj : birth r.1 ≤ j.castSucc ∧ j.castSucc < death r.1 then
                S.basis j ⟨r.1, hrj⟩ else 0)) = if r.1 = s then (1 : k) else 0 := by
          change hoEquiv k hsj ((hoEquiv k hsj).symm ((S.basis j).repr
            (if hrj : birth r.1 ≤ j.castSucc ∧ j.castSucc < death r.1 then
              S.basis j ⟨r.1, hrj⟩ else 0) ⟨s, hsj⟩)) = _
          rw [LinearEquiv.apply_symm_apply]
          by_cases hrj : birth r.1 ≤ j.castSucc ∧ j.castSucc < death r.1
          · rw [dite_pos_sg hrj, (S.basis j).repr_self]
            by_cases hrs : r.1 = s
            · subst hrs; rw [ite_pos_sg rfl, Finsupp.single_eq_same]
            · rw [ite_neg_sg hrs, single_one_ne (fun h ↦ hrs (congrArg Subtype.val h))]
          · have hrs : r.1 ≠ s := fun h ↦ hrj (h ▸ hsj)
            rw [dite_neg_sg hrj, map_zero, Finsupp.zero_apply, ite_neg_sg hrs]
        rw [hLHS]
        by_cases hsi : birth s ≤ i.castSucc ∧ i.castSucc < death s
        · rw [dite_pos_sg hsi]
          change _ = hoEquiv k hsj ((hoMod k (birth s) (death s)).map (homOfLE (leOfHom f))
            ((hoEquiv k hsi).symm ((S.basis i).repr (S.basis i r) ⟨s, hsi⟩)))
          rw [halfOpenIntervalModule_map_coord k (homOfLE (leOfHom f)) hsi hsj,
            LinearEquiv.apply_symm_apply, (S.basis i).repr_self]
          by_cases hrs : r.1 = s
          · rw [show r = ⟨s, hsi⟩ from Subtype.ext hrs, ite_pos_sg rfl, Finsupp.single_eq_same]
          · rw [ite_neg_sg hrs, single_one_ne (fun h ↦ hrs (congrArg Subtype.val h))]
        · have hrs : r.1 ≠ s := fun h ↦ hsi (h ▸ r.2)
          rw [dite_neg_sg hsi, ite_neg_sg hrs, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
            map_zero]
      · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hsj).eq_of_tgt _ _ }
private noncomputable def StageBasisSystem.toModuleBarcodeBasis {k : Type u} [Ring k] {n N : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} {birth death : Fin N → Fin (n + 1)}
    (S : StageBasisSystem k M N birth death) : ModuleBarcodeBasis k M where
  length := N; birth := birth; death := death; birth_lt_death := S.hlt
  iso :=
    { hom := biproduct.lift S.outHom, inv := biproduct.desc S.inHom
      hom_inv_id := by
        rw [biproduct.lift_desc]; apply NatTrans.ext; funext i
        simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
        rw [moduleCat_hom_sum_sg, ModuleCat.hom_id, LinearMap.id_apply]
        have hterm : ∀ s : Fin N, ((S.outHom s).app i ≫ (S.inHom s).app i).hom y =
            if hs : birth s ≤ i.castSucc ∧ i.castSucc < death s then
              ((S.basis i).repr y ⟨s, hs⟩) • S.basis i ⟨s, hs⟩ else 0 := fun s ↦ by
          rw [ModuleCat.hom_comp, LinearMap.comp_apply]
          dsimp only [StageBasisSystem.outHom, StageBasisSystem.inHom]
          by_cases hs : birth s ≤ i.castSucc ∧ i.castSucc < death s
          · rw [dite_pos_sg hs, dite_pos_sg hs, dite_pos_sg hs]
            exact congrArg (· • S.basis i ⟨s, hs⟩) ((hoEquiv k hs).apply_symm_apply _)
          · rw [dite_neg_sg hs, dite_neg_sg hs, dite_neg_sg hs, ModuleCat.hom_zero,
              LinearMap.zero_apply]
        simp_rw [hterm]
        exact (sum_dite_fin_subtype _ (fun x ↦ ((S.basis i).repr y x) • S.basis i x)).trans
          ((S.basis i).sum_repr y)
      inv_hom_id := by
        apply biproduct.hom_ext'; intro r; apply biproduct.hom_ext; intro s
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
        apply NatTrans.ext; funext i
        by_cases hri : birth r ≤ i.castSucc ∧ i.castSucc < death r
        · by_cases hsi : birth s ≤ i.castSucc ∧ i.castSucc < death s
          · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hsi).injective
            rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
            dsimp only [StageBasisSystem.inHom, StageBasisSystem.outHom]
            rw [dite_pos_sg hri, dite_pos_sg hsi]
            change hoEquiv k hsi ((hoEquiv k hsi).symm
              ((S.basis i).repr ((hoEquiv k hri x) • S.basis i ⟨r, hri⟩) ⟨s, hsi⟩)) = _
            rw [LinearEquiv.apply_symm_apply, map_smul, Finsupp.smul_apply, (S.basis i).repr_self]
            by_cases hrs : r = s
            · subst hrs; rw [Finsupp.single_eq_same, smul_eq_mul, mul_one, biproduct.ι_π_self,
                NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply]
            · rw [single_one_ne (fun h ↦ hrs (congrArg Subtype.val h)), smul_zero,
                biproduct.ι_π_ne _ hrs, NatTrans.app_zero, ModuleCat.hom_zero,
                LinearMap.zero_apply, map_zero]
          · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hsi).eq_of_tgt _ _
        · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hri).eq_of_src _ _ }
private lemma morphismMatrix_stageBasisSystem_eq {k : Type u} [CommRing k] {n N₁ N₂ : ℕ}
    {M₁ M₂ : Fin n ⥤ ModuleCat.{u} k} {b₁ d₁ : Fin N₁ → Fin (n + 1)}
    {b₂ d₂ : Fin N₂ → Fin (n + 1)} (S₁ : StageBasisSystem k M₁ N₁ b₁ d₁)
    (S₂ : StageBasisSystem k M₂ N₂ b₂ d₂) (φ : M₁ ⟶ M₂) (t : Fin N₂) (s : Fin N₁) (lam : k)
    (hlam : ∀ (i : Fin n) (his : b₁ s ≤ i.castSucc ∧ i.castSucc < d₁ s)
      (hit : b₂ t ≤ i.castSucc ∧ i.castSucc < d₂ t),
      (S₂.basis i).repr ((φ.app i).hom (S₁.basis i ⟨s, his⟩)) ⟨t, hit⟩ = lam) :
    morphismMatrix S₁.toModuleBarcodeBasis S₂.toModuleBarcodeBasis φ t s =
      if IntervalsOverlap (b₁ s) (d₁ s) (b₂ t) (d₂ t) then lam else 0 := by
  let μ := S₁.toModuleBarcodeBasis; let ν := S₂.toModuleBarcodeBasis
  by_cases hov : IntervalsOverlap (b₁ s) (d₁ s) (b₂ t) (d₂ t)
  · rw [ite_pos_sg hov]
    change (if h : IntervalsOverlap (b₁ s) (d₁ s) (b₂ t) (d₂ t) then
      homHalfOpenIntervalOverlapLinearEquiv k h (homDirectSumLinearEquiv μ ν φ s t) else 0) = lam
    rw [dite_pos_sg hov]
    suffices hhom : homDirectSumLinearEquiv μ ν φ s t = overlapHom k hov lam by
      rw [hhom, ← homHalfOpenIntervalOverlapLinearEquiv_symm_apply k hov lam,
        LinearEquiv.apply_symm_apply]
    have hds : homDirectSumLinearEquiv μ ν φ s t = S₁.inHom s ≫ φ ≫ S₂.outHom t := by
      change biproduct.ι _ s ≫ biproduct.desc S₁.inHom ≫ φ ≫
        biproduct.lift S₂.outHom ≫ biproduct.π _ t = _
      rw [biproduct.ι_desc_assoc, biproduct.lift_π]
    rw [hds]; apply NatTrans.ext; funext i
    by_cases his : b₁ s ≤ i.castSucc ∧ i.castSucc < d₁ s
    · by_cases hit : b₂ t ≤ i.castSucc ∧ i.castSucc < d₂ t
      · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hit).injective
        rw [overlapHom_app_coord k hov lam his hit, NatTrans.comp_app, NatTrans.comp_app,
          ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
        dsimp only [StageBasisSystem.inHom, StageBasisSystem.outHom]
        rw [dite_pos_sg his, dite_pos_sg hit]
        change hoEquiv k hit ((hoEquiv k hit).symm ((S₂.basis i).repr
          ((φ.app i).hom ((hoEquiv k his x) • S₁.basis i ⟨s, his⟩)) ⟨t, hit⟩)) = _
        rw [LinearEquiv.apply_symm_apply, map_smul, map_smul, Finsupp.smul_apply,
          hlam i his hit, smul_eq_mul, mul_comm]
      · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hit).eq_of_tgt _ _
    · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k his).eq_of_src _ _
  · rw [morphismMatrix_apply_eq_zero_of_not_overlap μ ν φ t s hov, ite_neg_sg hov]

/-- Subtype of barcode basis indices whose persistence bar is strictly nonempty
(`birth < death`). -/
abbrev BarcodeBasis.PosBar {V : Type u} {n : ℕ} {F : SFil V n} {p : ℕ} {htriv : TrivLast F p}
    {ι : Type*} (A : BarcodeBasis F p htriv ι) :=
  {k : ι // cycleBirthIndex F (A.basis k) < cycleDeathIndex F htriv (A.basis k)}

section PosBarBridge
variable {V : Type} {n N : ℕ} {F : SFil V n} {p : ℕ} {htriv : TrivLast F p} {ι : Type*}

private def posBarAliveEquiv (A : BarcodeBasis F p htriv ι) (e : A.PosBar ≃ Fin N) (i : Fin n) :
    {s : Fin N // cycleBirthIndex F (A.basis (e.symm s).1) ≤ i.castSucc ∧
        i.castSucc < cycleDeathIndex F htriv (A.basis (e.symm s).1)} ≃
      {k : ι // IsAliveAt F htriv (A.basis k) i.castSucc} where
  toFun s := ⟨(e.symm s.1).1, s.2⟩
  invFun k := ⟨e ⟨k.1, k.2.1.trans_lt k.2.2⟩, by
    have hEq : (e.symm (e ⟨k.1, k.2.1.trans_lt k.2.2⟩)).1 = k.1 :=
      congrArg Subtype.val (e.symm_apply_apply ⟨k.1, k.2.1.trans_lt k.2.2⟩)
    rw [hEq]; exact ⟨k.2.1, k.2.2⟩⟩
  left_inv s := Subtype.ext (e.apply_symm_apply s.1)
  right_inv := by
    intro k; apply Subtype.ext; dsimp only
    exact congrArg Subtype.val (e.symm_apply_apply ⟨k.1, k.2.1.trans_lt k.2.2⟩)
private lemma aliveReindex_apply (A : BarcodeBasis F p htriv ι) (e : A.PosBar ≃ Fin N) (i : Fin n)
    (s : {s : Fin N // cycleBirthIndex F (A.basis (e.symm s).1) ≤ i.castSucc ∧
      i.castSucc < cycleDeathIndex F htriv (A.basis (e.symm s).1)}) :
    let hs : IsAliveAt F htriv (A.basis (e.symm s.1).1) i.castSucc := s.2
    ((A.aliveHomologyBasis i.castSucc).reindex (posBarAliveEquiv A e i).symm) s =
      A.aliveHomologyBasis i.castSucc ⟨(e.symm s.1).1, hs⟩ := by
  intro hs; rw [Module.Basis.reindex_apply]; rfl
private lemma aliveReindex_repr (A : BarcodeBasis F p htriv ι) (e : A.PosBar ≃ Fin N) (i : Fin n)
    (x : ZModTwoHomology (F i.castSucc) p)
    (s : {s : Fin N // cycleBirthIndex F (A.basis (e.symm s).1) ≤ i.castSucc ∧
      i.castSucc < cycleDeathIndex F htriv (A.basis (e.symm s).1)}) :
    let hs : IsAliveAt F htriv (A.basis (e.symm s.1).1) i.castSucc := s.2
    ((A.aliveHomologyBasis i.castSucc).reindex (posBarAliveEquiv A e i).symm).repr x s =
      (A.aliveHomologyBasis i.castSucc).repr x ⟨(e.symm s.1).1, hs⟩ := by
  intro hs; rw [Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply]; rfl
private noncomputable def barcodeStageBasisSystem (A : BarcodeBasis F p htriv ι)
    (e : A.PosBar ≃ Fin N) : StageBasisSystem (ZMod 2) (simplicialPersistenceModule F p) N
      (fun s ↦ cycleBirthIndex F (A.basis (e.symm s).1))
      (fun s ↦ cycleDeathIndex F htriv (A.basis (e.symm s).1)) where
  hlt s := (e.symm s).2
  basis i := (A.aliveHomologyBasis i.castSucc).reindex (posBarAliveEquiv A e i).symm
  hmap {i j} hij s := by
    have hij' : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hij
    let hsi : IsAliveAt F htriv (A.basis (e.symm s.1).1) i.castSucc := s.2
    have hdiag := A.zmodTwoHomologyMap_aliveHomologyBasis hij' ⟨(e.symm s.1).1, hsi⟩
    change zmodTwoHomologyMap (F.monotone hij') p
      (((A.aliveHomologyBasis i.castSucc).reindex (posBarAliveEquiv A e i).symm) s) = _
    rw [aliveReindex_apply A e i s]
    by_cases hsj : cycleBirthIndex F (A.basis (e.symm s.1).1) ≤ j.castSucc ∧
        j.castSucc < cycleDeathIndex F htriv (A.basis (e.symm s.1).1)
    · let hsj' : IsAliveAt F htriv (A.basis (e.symm s.1).1) j.castSucc := hsj
      rw [dite_pos_sg hsj, hdiag.1 hsj', (aliveReindex_apply A e j ⟨s.1, hsj⟩).symm]; rfl
    · have hd : HasDiedAt F htriv (A.basis (e.symm s.1).1) j.castSucc :=
        (hasDiedAt_iff_born_and_not_alive F htriv _ j.castSucc).mpr ⟨s.2.1.trans hij', hsj⟩
      rw [dite_neg_sg hsj]; exact hdiag.2 hd
/-- Canonical persistence-module isomorphism decomposing `simplicialPersistenceModule F p` along
the positive-persistence bars of a `BarcodeBasis`. -/
noncomputable def BarcodeBasis.moduleIso (A : BarcodeBasis F p htriv ι) (e : A.PosBar ≃ Fin N) :
    simplicialPersistenceModule F p ≅
      ⨁ fun s : Fin N ↦ halfOpenIntervalModule (ZMod 2)
        (cycleBirthIndex F (A.basis (e.symm s).1))
        (cycleDeathIndex F htriv (A.basis (e.symm s).1)) :=
  (barcodeStageBasisSystem A e).toModuleBarcodeBasis.iso
/-- Convert a simplicial `BarcodeBasis` together with a `Fin N` indexing `e` of its
positive-persistence bars into an algebraic `ModuleBarcodeBasis` of
`simplicialPersistenceModule F p`. -/
@[expose] noncomputable def BarcodeBasis.toModuleBarcodeBasis (A : BarcodeBasis F p htriv ι)
    (e : A.PosBar ≃ Fin N) : ModuleBarcodeBasis (ZMod 2) (simplicialPersistenceModule F p) where
  length := N; birth s := cycleBirthIndex F (A.basis (e.symm s).1)
  death s := cycleDeathIndex F htriv (A.basis (e.symm s).1)
  birth_lt_death s := (e.symm s).2; iso := A.moduleIso e
/-- Bar length of `A.toModuleBarcodeBasis e`. -/
@[simp, grind =] theorem BarcodeBasis.toModuleBarcodeBasis_length (A : BarcodeBasis F p htriv ι)
    (e : A.PosBar ≃ Fin N) : (A.toModuleBarcodeBasis e).length = N := rfl
/-- Birth endpoint of `s` in `A.toModuleBarcodeBasis e`. -/
@[simp] theorem BarcodeBasis.toModuleBarcodeBasis_birth (A : BarcodeBasis F p htriv ι)
    (e : A.PosBar ≃ Fin N) (s : Fin N) :
    (A.toModuleBarcodeBasis e).birth s = cycleBirthIndex F (A.basis (e.symm s).1) := rfl
/-- Death endpoint of `s` in `A.toModuleBarcodeBasis e`. -/
@[simp] theorem BarcodeBasis.toModuleBarcodeBasis_death (A : BarcodeBasis F p htriv ι)
    (e : A.PosBar ≃ Fin N) (s : Fin N) :
    (A.toModuleBarcodeBasis e).death s = cycleDeathIndex F htriv (A.basis (e.symm s).1) := rfl
end PosBarBridge

/-- **Bridge between simplicial and persistence-module graphcode matrices**: for any filtration
inclusion `hLK : ∀ i, L i ≤ K i`, the `(t, s)` entry of `morphismMatrix` on
`simplicialPersistenceHom hLK p` equals `simplicialGraphcodeWeight` on overlapping positive
persistence bars and `0` on non-overlapping bars. -/
theorem morphismMatrix_toModuleBarcodeBasis {V : Type} {n NL NK : ℕ} {L K : SFil V n}
    (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ} {htrivL : TrivLast L p} {htrivK : TrivLast K p}
    {ιL ιK : Type*} (AL : BarcodeBasis L p htrivL ιL) (AK : BarcodeBasis K p htrivK ιK)
    (eL : AL.PosBar ≃ Fin NL) (eK : AK.PosBar ≃ Fin NK) (t : Fin NK) (s : Fin NL) :
    morphismMatrix (AL.toModuleBarcodeBasis eL) (AK.toModuleBarcodeBasis eK)
        (simplicialPersistenceHom hLK p) t s =
      if IntervalsOverlap
          (cycleBirthIndex L (AL.basis (eL.symm s).1))
          (cycleDeathIndex L htrivL (AL.basis (eL.symm s).1))
          (cycleBirthIndex K (AK.basis (eK.symm t).1))
          (cycleDeathIndex K htrivK (AK.basis (eK.symm t).1)) then
        simplicialGraphcodeWeight hLK AL AK (eK.symm t).1 (eL.symm s).1
      else 0 := by
  refine morphismMatrix_stageBasisSystem_eq (barcodeStageBasisSystem AL eL)
    (barcodeStageBasisSystem AK eK) (simplicialPersistenceHom hLK p) t s
    (simplicialGraphcodeWeight hLK AL AK (eK.symm t).1 (eL.symm s).1) fun i his hit ↦ ?_
  let his' : IsAliveAt L htrivL (AL.basis (eL.symm s).1) i.castSucc := his
  let hit' : IsAliveAt K htrivK (AK.basis (eK.symm t).1) i.castSucc := hit
  exact (aliveReindex_repr AK eK i _ ⟨t, hit⟩).trans
    ((congrArg (fun z ↦ (AK.aliveHomologyBasis i.castSucc).repr
        (zmodTwoHomologyMap (hLK i.castSucc) p z) ⟨(eK.symm t).1, hit'⟩)
      (aliveReindex_apply AL eL i ⟨s, his⟩)).trans
    (zmodTwoHomologyMap_aliveHomologyBasis_repr_eq hLK AL AK i.castSucc
      ⟨(eL.symm s).1, his'⟩ ⟨(eK.symm t).1, hit'⟩))
/-- Unweighted graphcode edges of `simplicialPersistenceHom hLK p` agree with edges of
`simplicialInclusionGraphcode hLK AL AK` whose positive-persistence bars overlap in time
(`birth_L(u) < death_K(v)`). -/
theorem morphGraphcodeSimpleGraph_toModuleBarcodeBasis_adj_iff {V : Type} {n NL NK : ℕ}
    {L K : SFil V n} (hLK : ∀ i : Fin (n + 1), L i ≤ K i) {p : ℕ}
    {htrivL : TrivLast L p} {htrivK : TrivLast K p} {ιL ιK : Type*}
    (AL : BarcodeBasis L p htrivL ιL) (AK : BarcodeBasis K p htrivK ιK)
    (eL : AL.PosBar ≃ Fin NL) (eK : AK.PosBar ≃ Fin NK) (s : Fin NL) (t : Fin NK) :
    (morphGraphcodeSimpleGraph
        (morphGraphcodeOf (AL.toModuleBarcodeBasis eL) (AK.toModuleBarcodeBasis eK)
          (simplicialPersistenceHom hLK p))).Adj (.inl s) (.inr t) ↔
      cycleBirthIndex L (AL.basis (eL.symm s).1) <
          cycleDeathIndex K htrivK (AK.basis (eK.symm t).1) ∧
        (simplicialInclusionGraphcode hLK AL AK).Adj (.inl (eL.symm s).1) (.inr (eK.symm t).1) := by
  refine (morphGraphcodeSimpleGraph_adj_inl_inr
    (morphGraphcodeOf (AL.toModuleBarcodeBasis eL) (AK.toModuleBarcodeBasis eK)
      (simplicialPersistenceHom hLK p)) s t).trans ?_
  change morphismMatrix (AL.toModuleBarcodeBasis eL) (AK.toModuleBarcodeBasis eK)
    (simplicialPersistenceHom hLK p) t s = 1 ↔ _
  rw [morphismMatrix_toModuleBarcodeBasis]
  split_ifs with hov
  · rw [simplicialInclusionGraphcode_adj_inl_inr]
    exact ⟨fun hw ↦ ⟨hov.2.1, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩
  · refine ⟨fun h ↦ False.elim (zero_ne_one h), fun ⟨hlt, hadj⟩ ↦ ?_⟩
    rcases simplicialInclusion_birth_and_death_le_of_adj hLK AL AK hadj with ⟨hb, hd⟩
    exact False.elim (hov ⟨hb, hlt, hd⟩)

end PersistenceModuleBridge
end Papers.arxiv_2405_14302
end
