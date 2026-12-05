module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Martin Vu, "Attributed
   Tree Transducers for Partial Functions", arXiv:2406.06141, https://arxiv.org/abs/2406.06141.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06141.ATT

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Root-Marker Determinization, Domain Regularity, and Range Restriction for ATTs

This module proves Propositions 1 and 2 from Section 3 and the regular range-restriction
construction for `att`/`att^U` used in Section 6 of Sebastian Maneth and Martin Vu, *Attributed
Tree Transducers for Partial Functions* (`arXiv:2406.06141`), unconditionally under standard Lean
axioms.

## Main definitions

* `ATT.toDetRoot`: transforms an arbitrary $att$ into an equivalent $att$ whose root-marker rule
  set $R_\#$ is deterministic (`\label{assumption}`, `main.tex:499-503`).
* `ATT.domainAutomaton`, `ATTU.domainAutomaton`: deterministic bottom-up finite tree automata
  recognizing $\mathrm{dom}(A)$ and $\mathrm{dom}(\hat{A})$ via bottom-up productivity summaries
  (`Finset I → Finset S`) (`\label{domain}`, `main.tex:510-512`).
* `ATT.restrictRange`, `ATTU.restrictRange`: product construction running a tree automaton in
  parallel with an $att$ / $att^U$ to restrict its range to a regular tree language
  (`main.tex:1054-1060`).

## Main results

* `ATT.hasDeterministicRoot_toDetRoot`, `ATT.translation_toDetRoot` (Proposition 1 /
  `\label{assumption}`, `main.tex:499-503`).
* `ATT.isRegularTreeLang_dom`, `ATTU.isRegularTreeLang_dom` (Proposition 2 /
  `\label{domain}`, `main.tex:510-512`).
* `ATT.translation_restrictRange`, `ATTU.translation_restrictRange`.
-/

public section

namespace Papers.arxiv_2406_06141

universe u

/-! ### Proposition 1 (`\label{assumption}`, `main.tex:499-503`): Deterministic Root Rules -/

/-- Enlarged inherited attribute set $I' = I \oplus R_\#$ used to push nondeterministic choices
out of the root-marker rule set $R_\#$. -/
abbrev DetRootInh {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) : Type u :=
  I ⊕ ((b : I) × { ξ : LeafTree Δ S // ξ ∈ A.rootRules b })

/-- Projection from `DetRootInh A` back to the original inherited attribute set `I`. -/
def detRootProj {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) :
    DetRootInh A → I
  | .inl b => b
  | .inr ⟨b, _⟩ => b

/-- Finite set of all liftings of an RHS tree $\xi$ obtained by replacing each inherited leaf
$b(\pi)$ independently by any $b' \in I'$ projecting to $b$. -/
private noncomputable def liftRhs {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype I] [DecidableEq I] [DecidableEq S]
    (A : ATT Γ Δ S I) (k : ℕ) :
    LeafTree Δ (RhsVar S I k) → Finset (LeafTree Δ (RhsVar S (DetRootInh A) k))
  | .leaf (.synth a i) => {.leaf (.synth a i)}
  | .leaf (.inh b) => by
      classical
      exact (Finset.univ.filter fun b' : DetRootInh A ↦ detRootProj A b' = b).image
        fun b' ↦ .leaf (.inh b')
  | .node σ ch => by
      classical
      exact (Fintype.piFinset fun i ↦ liftRhs A k (ch i)).image (.node σ)

/-- Erase `DetRootInh A` back to `I` on `RhsVar`. -/
private def eraseRhsVar {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) {k : ℕ} :
    RhsVar S (DetRootInh A) k → RhsVar S I k
  | .synth a i => .synth a i
  | .inh b' => .inh (detRootProj A b')

/-- Erase `DetRootInh A` back to `I` on `AttrInst`. -/
private def eraseAttrInst {Γ Δ : RankedAlphabet.{u}} {S I : Type u} (A : ATT Γ Δ S I) :
    AttrInst S (DetRootInh A) → AttrInst S I
  | .synth a v => .synth a v
  | .inh b' v => .inh (detRootProj A b') v

private theorem mem_liftRhs_iff {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype I] [DecidableEq I] [DecidableEq S]
    (A : ATT Γ Δ S I) (k : ℕ)
    (ξ : LeafTree Δ (RhsVar S I k)) (ξ' : LeafTree Δ (RhsVar S (DetRootInh A) k)) :
    ξ' ∈ liftRhs A k ξ ↔ ξ'.mapLeaf (eraseRhsVar A) = ξ := by
  classical
  induction ξ generalizing ξ' with
  | leaf x =>
    cases x with
    | synth a i =>
      simp only [liftRhs, Finset.mem_singleton]
      constructor
      · rintro rfl; simp [eraseRhsVar]
      · intro h
        cases ξ' with
        | node _ _ => simp at h
        | leaf y =>
          cases y with
          | synth a' i' =>
            simp only [LeafTree.mapLeaf_leaf, eraseRhsVar, LeafTree.leaf.injEq,
              RhsVar.synth.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rfl
          | inh _ => simp [eraseRhsVar] at h
    | inh b =>
      simp only [liftRhs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hb', rfl⟩
        simp [eraseRhsVar, hb']
      · intro h
        cases ξ' with
        | node _ _ => simp at h
        | leaf y =>
          cases y with
          | synth _ _ => simp [eraseRhsVar] at h
          | inh b' =>
            simp only [LeafTree.mapLeaf_leaf, eraseRhsVar, LeafTree.leaf.injEq,
              RhsVar.inh.injEq] at h
            exact ⟨b', h, rfl⟩
  | node σ ch ih =>
    simp only [liftRhs, Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ch', hch', rfl⟩
      simp only [LeafTree.mapLeaf_node]
      congr 1
      funext i
      exact (ih i (ch' i)).mp (hch' i)
    · intro h
      cases ξ' with
      | leaf _ => simp at h
      | node σ' ch' =>
        simp only [LeafTree.mapLeaf_node, LeafTree.node.injEq] at h
        rcases h with ⟨rfl, hchEq⟩
        have hchFun := eq_of_heq hchEq
        refine ⟨ch', fun i ↦ (ih i (ch' i)).mpr (congrFun hchFun i), rfl⟩

/-- Construct an equivalent $att$ whose root-marker rule set $R_\#$ contains at most one rule
per left-hand side (`\label{assumption}`, `main.tex:499-503`). -/
noncomputable def ATT.toDetRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype I] [DecidableEq I] [DecidableEq S]
    (A : ATT Γ Δ S I) : ATT Γ Δ S (DetRootInh A) where
  init := A.init
  synthRules σ a := by
    classical
    exact (A.synthRules σ a).biUnion (liftRhs A (Γ.rank σ))
  inhRules σ b' j := by
    classical
    exact (A.inhRules σ (detRootProj A b') j).biUnion (liftRhs A (Γ.rank σ))
  rootRules
    | .inl _ => ∅
    | .inr ⟨_, ξ⟩ => {ξ.1}

/-- Proposition 1 (part 1, `main.tex:499-503`):
`A.toDetRoot` has a deterministic root-marker rule set $R_\#$. -/
theorem ATT.hasDeterministicRoot_toDetRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype I] [DecidableEq I] [DecidableEq S] (A : ATT Γ Δ S I) :
    A.toDetRoot.HasDeterministicRoot := by
  rw [ATT.hasDeterministicRoot_iff]
  intro b'
  cases b' with
  | inl b => simp [ATT.toDetRoot]
  | inr r => simp [ATT.toDetRoot]

private theorem ATT.derivesN_toDetRoot_sound {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype I] [DecidableEq I] [DecidableEq S] (A : ATT Γ Δ S I) (s : RankedTree Γ)
    {n : ℕ} {t : LeafTree Δ (AttrInst S (DetRootInh A))} {g : RankedTree Δ}
    (h : A.toDetRoot.DerivesN s n t g) :
    A.DerivesN s n (t.mapLeaf (eraseAttrInst A)) g := by
  classical
  induction h with
  | node hch ih =>
    rw [LeafTree.mapLeaf_node]
    exact ATT.DerivesN.node ih
  | @leaf m α rhs g hrule hrest ih =>
    rw [LeafTree.mapLeaf_leaf]
    cases hrule with
    | @synth v σ a ξ' hl hξ' =>
      dsimp only [ATT.toDetRoot] at hξ'
      rw [Finset.mem_biUnion] at hξ'
      rcases hξ' with ⟨ξ, hξ, hlift⟩
      have herase := (mem_liftRhs_iff A _ ξ ξ').mp hlift
      have hmap : (instRhs (1 :: v) ξ').mapLeaf (eraseAttrInst A) = instRhs (1 :: v) ξ := by
        rw [← herase]
        simp only [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp]
        congr 1
        funext x
        cases x <;> simp [eraseAttrInst, eraseRhsVar]
      rw [hmap] at ih
      exact ATT.DerivesN.leaf (ATT.HasRule.synth hl hξ) ih
    | @inh v σ b j ξ' hl hξ' =>
      dsimp only [ATT.toDetRoot] at hξ'
      rw [Finset.mem_biUnion] at hξ'
      rcases hξ' with ⟨ξ, hξ, hlift⟩
      have herase := (mem_liftRhs_iff A _ ξ ξ').mp hlift
      have hmap : (instRhs (1 :: v) ξ').mapLeaf (eraseAttrInst A) = instRhs (1 :: v) ξ := by
        rw [← herase]
        simp only [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp]
        congr 1
        funext x
        cases x <;> simp [eraseAttrInst, eraseRhsVar]
      rw [hmap] at ih
      exact ATT.DerivesN.leaf (ATT.HasRule.inh hl hξ) ih
    | @root b' ξ₁ hξ' =>
      cases b' with
      | inl b => simp [ATT.toDetRoot] at hξ'
      | inr r =>
        rcases r with ⟨b, ⟨ξ₀, hξ₀⟩⟩
        simp only [ATT.toDetRoot, Finset.mem_singleton] at hξ'
        rw [hξ'] at ih
        have hmap : (instRootRhs (I := DetRootInh A) ξ₀).mapLeaf (eraseAttrInst A) =
            instRootRhs (I := I) ξ₀ := by
          simp only [instRootRhs_eq_mapLeaf, LeafTree.mapLeaf_comp]
          rfl
        rw [hmap] at ih
        exact ATT.DerivesN.leaf (ATT.HasRule.root hξ₀) ih

private theorem ATT.derivesN_toDetRoot_complete {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype I] [DecidableEq I] [DecidableEq S] (A : ATT Γ Δ S I) (s : RankedTree Γ) :
    ∀ n : ℕ,
      (∀ (v : List ℕ) (a : S) (g : RankedTree Δ),
        A.DerivesN s n (.leaf (.synth a (1 :: v))) g →
        A.toDetRoot.DerivesN s n (.leaf (.synth a (1 :: v))) g) ∧
      (∀ (b : I) (g : RankedTree Δ),
        A.DerivesN s n (.leaf (.inh b [1])) g →
        ∃ b' : DetRootInh A, detRootProj A b' = b ∧
          A.toDetRoot.DerivesN s n (.leaf (.inh b' [1])) g) ∧
      (∀ (v : List ℕ) (j : ℕ) (b : I) (g : RankedTree Δ),
        A.DerivesN s n (.leaf (.inh b ((1 :: v) ++ [j + 1]))) g →
        ∀ b' : DetRootInh A, detRootProj A b' = b →
          A.toDetRoot.DerivesN s n (.leaf (.inh b' ((1 :: v) ++ [j + 1]))) g) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have liftDeriv : ∀ (m : ℕ) (hm : m < n) (v : List ℕ) (k : ℕ)
        (ξ : LeafTree Δ (RhsVar S I k)) (g : RankedTree Δ),
        A.DerivesN s m (instRhs (1 :: v) ξ) g →
        ∃ ξ' ∈ liftRhs A k ξ, A.toDetRoot.DerivesN s m (instRhs (1 :: v) ξ') g := by
      intro m hm v k ξ g hd
      induction ξ generalizing m g with
      | node δ ch ich =>
        rw [instRhs_node] at hd
        rcases (A.derivesN_node_iff s m δ _ g).mp hd with ⟨ns, gs, rfl, rfl, hch⟩
        have hsub : ∀ i, ∃ ξ' ∈ liftRhs A k (ch i),
            A.toDetRoot.DerivesN s (ns i) (instRhs (1 :: v) ξ') (gs i) := by
          intro i
          have hle : ns i ≤ ∑ j, ns j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          exact ich i (ns i) (lt_of_le_of_lt hle hm) (gs i) (hch i)
        choose ch' hch'Mem hch'Der using hsub
        refine ⟨.node δ ch', ?_, ?_⟩
        · rw [mem_liftRhs_iff]
          rw [LeafTree.mapLeaf_node]
          congr 1
          funext i
          exact (mem_liftRhs_iff A k (ch i) (ch' i)).mp (hch'Mem i)
        · rw [instRhs_node]
          exact ATT.DerivesN.node hch'Der
      | leaf x =>
        cases x with
        | synth a' i =>
          rw [instRhs_leaf_synth] at hd
          refine ⟨.leaf (.synth a' i), by simp [liftRhs], ?_⟩
          rw [instRhs_leaf_synth]
          have hhd : A.DerivesN s m (.leaf (.synth a' (1 :: (v ++ [i.val + 1])))) g := hd
          exact (ih m hm).1 (v ++ [i.val + 1]) a' g hhd
        | inh b' =>
          rw [instRhs_leaf_inh] at hd
          cases v with
          | nil =>
            rcases (ih m hm).2.1 b' g hd with ⟨b'', hb'', hb''Der⟩
            refine ⟨.leaf (.inh b''), ?_, ?_⟩
            · rw [mem_liftRhs_iff]
              simp [eraseRhsVar, hb'']
            · rw [instRhs_leaf_inh]
              exact hb''Der
          | cons k₁ v' =>
            rcases (A.derivesN_leaf_iff s m _ g).mp hd with ⟨m', rhs, rfl, hrule, hrest⟩
            generalize hα : AttrInst.inh b' (1 :: k₁ :: v') = α at hrule
            cases hrule with
            | synth _ _ => cases hα
            | root _ =>
              have hv := (AttrInst.inh.inj hα).2
              cases hv
            | @inh v₀ σ₀ b₀ j₀ ξ₀ hl₀ hξ₀ =>
              rcases AttrInst.inh.inj hα with ⟨rfl, hv⟩
              rw [hv] at hd
              have hder' := (ih (m' + 1) hm).2.2 v₀ j₀.val b' g hd (.inl b') rfl
              refine ⟨.leaf (.inh (.inl b')), ?_, ?_⟩
              · rw [mem_liftRhs_iff]; simp [eraseRhsVar, detRootProj]
              · rw [instRhs_leaf_inh, hv]
                exact hder'
    refine ⟨?_, ?_, ?_⟩
    · intro v a g hd
      rcases (A.derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.synth a (1 :: v) = α at hrule
      cases hrule with
      | inh _ _ => cases hα
      | root _ => cases hα
      | @synth v₀ σ₀ a₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.synth.inj hα with ⟨rfl, hv⟩
        have hvEq : v = v₀ := (List.cons.inj hv).2
        subst hvEq
        rcases liftDeriv m (Nat.lt_succ_self m) v (Γ.rank σ₀) ξ₀ g hrest with ⟨ξ', hξ'Mem, hξ'Der⟩
        have hmem : ξ' ∈ A.toDetRoot.synthRules σ₀ a := by
          dsimp only [ATT.toDetRoot]
          exact Finset.mem_biUnion.mpr ⟨ξ₀, hξ₀, hξ'Mem⟩
        exact ATT.DerivesN.leaf (ATT.HasRule.synth hl₀ hmem) hξ'Der
    · intro b g hd
      rcases (A.derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.inh b [1] = α at hrule
      cases hrule with
      | synth _ _ => cases hα
      | inh _ _ =>
        have hv := (AttrInst.inh.inj hα).2
        have hlen := congrArg List.length hv
        simp at hlen
      | @root b₀ ξ₀ hξ₀ =>
        rcases AttrInst.inh.inj hα with ⟨rfl, _⟩
        have hrootDer : ∀ (k : ℕ) (hk : k < m + 1) (η : LeafTree Δ S) (g' : RankedTree Δ),
            A.DerivesN s k (instRootRhs (I := I) η) g' →
            A.toDetRoot.DerivesN s k (instRootRhs (I := DetRootInh A) η) g' := by
          intro k hk η g' hη
          induction η generalizing k g' with
          | node δ ch ich =>
            rw [instRootRhs_node] at hη ⊢
            rcases (A.derivesN_node_iff s k δ _ g').mp hη with ⟨ns, gs, rfl, rfl, hch⟩
            refine ATT.DerivesN.node fun i ↦ ?_
            have hle : ns i ≤ ∑ j, ns j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            exact ich i (ns i) (lt_of_le_of_lt hle hk) (gs i) (hch i)
          | leaf a' =>
            rw [instRootRhs_leaf] at hη ⊢
            exact (ih k hk).1 [] a' g' hη
        refine ⟨.inr ⟨b, ⟨ξ₀, hξ₀⟩⟩, rfl, ?_⟩
        refine ATT.DerivesN.leaf
          (ATT.HasRule.root (A := A.toDetRoot) (b := .inr ⟨b, ⟨ξ₀, hξ₀⟩⟩) (ξ := ξ₀)
            (by simp [ATT.toDetRoot])) ?_
        exact hrootDer m (Nat.lt_succ_self m) ξ₀ g hrest
    · intro v j b g hd b' hb'
      rcases (A.derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.inh b ((1 :: v) ++ [j + 1]) = α at hrule
      cases hrule with
      | synth _ _ => cases hα
      | root _ =>
        have hv := (AttrInst.inh.inj hα).2
        have hlen := congrArg List.length hv
        simp at hlen
      | @inh v₀ σ₀ b₀ j₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.inh.inj hα with ⟨rfl, hv⟩
        have happ : v ++ [j + 1] = v₀ ++ [j₀.val + 1] := by
          simpa [List.cons_append] using (List.cons.inj hv).2
        have hvEq : v = v₀ := List.append_inj_left' happ rfl
        subst hvEq
        have hlast : [j + 1] = [j₀.val + 1] := List.append_cancel_left happ
        have hjEq : j = j₀.val := by have := (List.cons.inj hlast).1; omega
        subst hjEq
        rcases liftDeriv m (Nat.lt_succ_self m) v (Γ.rank σ₀) ξ₀ g hrest with ⟨ξ', hξ'Mem, hξ'Der⟩
        have hmem : ξ' ∈ A.toDetRoot.inhRules σ₀ b' j₀ := by
          dsimp only [ATT.toDetRoot]
          rw [hb']
          exact Finset.mem_biUnion.mpr ⟨ξ₀, hξ₀, hξ'Mem⟩
        exact ATT.DerivesN.leaf (ATT.HasRule.inh hl₀ hmem) hξ'Der

/-- Proposition 1 (`\label{assumption}`, `main.tex:499-503`):
`A.toDetRoot` realizes the exact same tree translation as `A`. -/
theorem ATT.translation_toDetRoot {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype I] [DecidableEq I] [DecidableEq S] (A : ATT Γ Δ S I) :
    A.toDetRoot.translation = A.translation := by
  ext ⟨s, g⟩
  rw [ATT.mem_translation_iff_exists_derivesN, ATT.mem_translation_iff_exists_derivesN]
  constructor
  · rintro ⟨n, hn⟩
    have h := A.derivesN_toDetRoot_sound s hn
    rw [LeafTree.mapLeaf_leaf] at h
    exact ⟨n, h⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (A.derivesN_toDetRoot_complete s n).1 [] A.init g hn⟩

/-! ### Proposition 2 (`\label{domain}`, `main.tex:510-512`): Regularity of ATT and ATT^U Domains -/

/-- Local attribute productivity on a subtree `u` assuming inherited attributes in `J` are
productive at the root `[]` of `u`. -/
private inductive ProdLocal {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (u : RankedTree Γ) (J : Finset I) : AttrInst S I → Prop where
  | boundary {b : I} (hb : b ∈ J) : ProdLocal A u J (.inh b [])
  | synth {v : List ℕ} {σ : Γ.Sym} {a : S} {ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))}
      (hl : u.labelAt v = some σ) (hξ : ξ ∈ A.synthRules σ a)
      (hS : ∀ a' i, RhsVar.synth a' i ∈ ξ.leafSet →
        ProdLocal A u J (.synth a' (v ++ [i.val + 1])))
      (hI : ∀ b', RhsVar.inh b' ∈ ξ.leafSet → ProdLocal A u J (.inh b' v)) :
      ProdLocal A u J (.synth a v)
  | inh {v : List ℕ} {σ : Γ.Sym} {b : I} {j : Fin (Γ.rank σ)}
      {ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))}
      (hl : u.labelAt v = some σ) (hξ : ξ ∈ A.inhRules σ b j)
      (hS : ∀ a' i, RhsVar.synth a' i ∈ ξ.leafSet →
        ProdLocal A u J (.synth a' (v ++ [i.val + 1])))
      (hI : ∀ b', RhsVar.inh b' ∈ ξ.leafSet → ProdLocal A u J (.inh b' v)) :
      ProdLocal A u J (.inh b (v ++ [j.val + 1]))

/-- Monotonicity of `ProdLocal` in the boundary set `J`. -/
private theorem ProdLocal.mono {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {u : RankedTree Γ} {J₁ J₂ : Finset I} (hJ : J₁ ⊆ J₂)
    {α : AttrInst S I} (h : ProdLocal A u J₁ α) : ProdLocal A u J₂ α := by
  induction h with
  | boundary hb => exact ProdLocal.boundary (hJ hb)
  | synth hl hξ _ _ ihS ihI => exact ProdLocal.synth hl hξ ihS ihI
  | inh hl hξ _ _ ihS ihI => exact ProdLocal.inh hl hξ ihS ihI

/-- Prepend a child index to an attribute instance's node address. -/
private def AttrInst.prepend {S I : Type u} (k : ℕ) : AttrInst S I → AttrInst S I
  | .synth a v => .synth a (k :: v)
  | .inh b v => .inh b (k :: v)

/-- Embed local productivity on child `ch j` into local productivity on `.node σ ch`. -/
private theorem ProdLocal.shift_child {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {σ : Γ.Sym} {ch : Fin (Γ.rank σ) → RankedTree Γ}
    {J Jc : Finset I} {j : Fin (Γ.rank σ)}
    (hJc : ∀ b ∈ Jc, ProdLocal A (.node σ ch) J (.inh b [j.val + 1]))
    {α : AttrInst S I} (h : ProdLocal A (ch j) Jc α) :
    ProdLocal A (.node σ ch) J (α.prepend (j.val + 1)) := by
  induction h with
  | boundary hb => exact hJc _ hb
  | @synth v σ' a ξ hl hξ _ _ ihS ihI =>
    have hl' : (RankedTree.node σ ch).labelAt ((j.val + 1) :: v) = some σ' := by
      rw [RankedTree.labelAt_cons]
      have hb : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ Γ.rank σ := ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = j := by ext; simp
      simpa [hj] using hl
    exact ProdLocal.synth hl' hξ ihS ihI
  | @inh v σ' b k ξ hl hξ _ _ ihS ihI =>
    have hl' : (RankedTree.node σ ch).labelAt ((j.val + 1) :: v) = some σ' := by
      rw [RankedTree.labelAt_cons]
      have hb : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ Γ.rank σ := ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = j := by ext; simp
      simpa [hj] using hl
    exact ProdLocal.inh hl' hξ ihS ihI

/-- Productivity summary function $f_u : \mathcal{P}(I) \to \mathcal{P}(S)$ of a subtree `u`. -/
private noncomputable def summaryFun {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] (A : ATT Γ Δ S I) (u : RankedTree Γ) : Finset I → Finset S := by
  classical
  exact fun J ↦ Finset.univ.filter fun a ↦ ProdLocal A u J (.synth a [])

/-- One-level compositional closure combining symbol `σ` with child summary functions `fs`. -/
private inductive StepClosure {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (σ : Γ.Sym)
    (fs : Fin (Γ.rank σ) → Finset I → Finset S) (J : Finset I) :
    (S ⊕ (Fin (Γ.rank σ) × (S ⊕ I))) → Prop where
  | rootSynth {a : S} {ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))}
      (hξ : ξ ∈ A.synthRules σ a)
      (hS : ∀ a' i, RhsVar.synth a' i ∈ ξ.leafSet → StepClosure A σ fs J (.inr (i, .inl a')))
      (hI : ∀ b', RhsVar.inh b' ∈ ξ.leafSet → b' ∈ J) :
      StepClosure A σ fs J (.inl a)
  | childInh {b : I} {j : Fin (Γ.rank σ)} {ξ : LeafTree Δ (RhsVar S I (Γ.rank σ))}
      (hξ : ξ ∈ A.inhRules σ b j)
      (hS : ∀ a' i, RhsVar.synth a' i ∈ ξ.leafSet → StepClosure A σ fs J (.inr (i, .inl a')))
      (hI : ∀ b', RhsVar.inh b' ∈ ξ.leafSet → b' ∈ J) :
      StepClosure A σ fs J (.inr (j, .inr b))
  | childSynth {j : Fin (Γ.rank σ)} {a : S} {Jc : Finset I}
      (hJc : ∀ b ∈ Jc, StepClosure A σ fs J (.inr (j, .inr b)))
      (ha : a ∈ fs j Jc) :
      StepClosure A σ fs J (.inr (j, .inl a))

/-- Bottom-up transition on summary functions `Finset I → Finset S`. -/
private noncomputable def stepSummary {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] (A : ATT Γ Δ S I) (σ : Γ.Sym)
    (fs : Fin (Γ.rank σ) → Finset I → Finset S) : Finset I → Finset S := by
  classical
  exact fun J ↦ Finset.univ.filter fun a ↦ StepClosure A σ fs J (.inl a)

/-- Compositionality of productivity summaries:
`summaryFun A (.node σ ch) = stepSummary A σ (fun i ↦ summaryFun A (ch i))`. -/
private theorem summaryFun_node {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [Finite I]
    (A : ATT Γ Δ S I) (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) :
    summaryFun A (.node σ ch) = stepSummary A σ (fun i ↦ summaryFun A (ch i)) := by
  have := Fintype.ofFinite I
  classical
  funext J
  ext a
  simp only [summaryFun, stepSummary, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · -- `ProdLocal → StepClosure`
    let Jc : Fin (Γ.rank σ) → Finset I := fun j ↦
      Finset.univ.filter fun b ↦
        StepClosure A σ (fun i ↦ summaryFun A (ch i)) J (.inr (j, .inr b))
    have hInv : ∀ α, ProdLocal A (.node σ ch) J α →
        match α with
        | .synth a₀ [] => StepClosure A σ (fun i ↦ summaryFun A (ch i)) J (.inl a₀)
        | .inh b₀ [] => b₀ ∈ J
        | .synth a₀ (k :: w) =>
            ∀ (hk : 1 ≤ k ∧ k ≤ Γ.rank σ),
              ProdLocal A (ch ⟨k - 1, by omega⟩) (Jc ⟨k - 1, by omega⟩) (.synth a₀ w)
        | .inh b₀ (k :: w) =>
            ∀ (hk : 1 ≤ k ∧ k ≤ Γ.rank σ),
              ProdLocal A (ch ⟨k - 1, by omega⟩) (Jc ⟨k - 1, by omega⟩) (.inh b₀ w) := by
      intro α hα
      induction hα with
      | boundary hb => exact hb
      | @synth v τ a₀ ξ hl hξ _ _ ihS ihI =>
        cases v with
        | nil =>
          rw [RankedTree.labelAt_nil] at hl
          have hτ := Option.some.inj hl
          subst hτ
          refine StepClosure.rootSynth hξ (fun a' i hmem ↦ ?_) (fun b' hmem ↦ ihI b' hmem)
          have hch := ihS a' i hmem ⟨by omega, by omega⟩
          have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = i := by ext; simp
          rw [hi] at hch
          refine StepClosure.childSynth (Jc := Jc i) (fun b hb ↦ ?_) ?_
          · simp only [Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact hb
          · simp only [summaryFun, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hch
        | cons k w =>
          intro hk
          rw [RankedTree.labelAt_cons] at hl
          rw [dite_eq_left_of_eq_true (eq_true hk)] at hl
          exact ProdLocal.synth hl hξ
            (fun a' i hmem ↦ ihS a' i hmem hk) (fun b' hmem ↦ ihI b' hmem hk)
      | @inh v τ b₀ j₀ ξ hl hξ _ _ ihS ihI =>
        cases v with
        | nil =>
          intro hk
          rw [RankedTree.labelAt_nil] at hl
          have hτ := Option.some.inj hl
          subst hτ
          have hjEq : (⟨j₀.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = j₀ := by ext; simp
          rw [hjEq]
          apply ProdLocal.boundary
          simp only [Jc, Finset.mem_filter, Finset.mem_univ, true_and]
          refine StepClosure.childInh hξ (fun a' i hmem ↦ ?_) (fun b' hmem ↦ ihI b' hmem)
          have hch := ihS a' i hmem ⟨by omega, by omega⟩
          have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = i := by ext; simp
          rw [hi] at hch
          refine StepClosure.childSynth (Jc := Jc i) (fun b hb ↦ ?_) ?_
          · simp only [Jc, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact hb
          · simp only [summaryFun, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hch
        | cons k w =>
          intro hk
          rw [RankedTree.labelAt_cons] at hl
          rw [dite_eq_left_of_eq_true (eq_true hk)] at hl
          exact ProdLocal.inh hl hξ
            (fun a' i hmem ↦ ihS a' i hmem hk) (fun b' hmem ↦ ihI b' hmem hk)
    exact fun h ↦ hInv (.synth a []) h
  · -- `StepClosure → ProdLocal`
    have hSound : ∀ x, StepClosure A σ (fun i ↦ summaryFun A (ch i)) J x →
        match x with
        | .inl a₀ => ProdLocal A (.node σ ch) J (.synth a₀ [])
        | .inr (j, .inl a₀) => ProdLocal A (.node σ ch) J (.synth a₀ [j.val + 1])
        | .inr (j, .inr b₀) => ProdLocal A (.node σ ch) J (.inh b₀ [j.val + 1]) := by
      intro x hx
      induction hx with
      | rootSynth hξ _ hI ihS =>
        exact ProdLocal.synth (RankedTree.labelAt_nil σ ch) hξ ihS
          (fun b' hmem ↦ ProdLocal.boundary (hI b' hmem))
      | childInh hξ _ hI ihS =>
        exact ProdLocal.inh (RankedTree.labelAt_nil σ ch) hξ ihS
          (fun b' hmem ↦ ProdLocal.boundary (hI b' hmem))
      | childSynth _ ha ihJc =>
        simp only [summaryFun, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ProdLocal.shift_child ihJc ha
    exact fun h ↦ hSound (.inl a) h

/-- Root-marker closure combining a tree summary `f : Finset I → Finset S` with $R_\#$. -/
private inductive RootClosure {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    (A : ATT Γ Δ S I) (f : Finset I → Finset S) : S ⊕ I → Prop where
  | synth {a : S} {J : Finset I}
      (hJ : ∀ b ∈ J, RootClosure A f (.inr b)) (ha : a ∈ f J) :
      RootClosure A f (.inl a)
  | root {b : I} {ξ : LeafTree Δ S} (hξ : ξ ∈ A.rootRules b)
      (hS : ∀ a' ∈ ξ.leafSet, RootClosure A f (.inl a')) :
      RootClosure A f (.inr b)

/-- Deterministic bottom-up finite tree automaton recognizing $\mathrm{dom}(A)$ for any
(possibly circular, nondeterministic) $att$ `A`. -/
noncomputable def ATT.domainAutomaton {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : BottomUpTreeAutomaton Γ (Finset I → Finset S) where
  final := by
    classical
    exact Finset.univ.filter fun f ↦ RootClosure A f (.inl A.init)
  transition σ fs := some (stepSummary A σ fs)

private theorem ATT.eval_domainAutomaton {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) (s : RankedTree Γ) :
    A.domainAutomaton.eval s = some (summaryFun A s) := by
  induction s with
  | node σ ch ih =>
    rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
    exact ⟨fun i ↦ summaryFun A (ch i), ih, congrArg some (summaryFun_node A σ ch).symm⟩

/-- Helper: build a ground derivation from a tree whose every leaf has a ground derivation. -/
private theorem ATT.exists_derivesN_of_leaves {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} (t : LeafTree Δ (AttrInst S I))
    (h : ∀ α ∈ t.leafSet, ∃ n g, A.DerivesN s n (.leaf α) g) :
    ∃ n g, A.DerivesN s n t g := by
  induction t with
  | leaf α => exact h α (by simp)
  | node δ ch ih =>
    have hch : ∀ i, ∃ n g, A.DerivesN s n (ch i) g :=
      fun i ↦ ih i fun α hα ↦
        h α (by simp only [LeafTree.leafSet_node, Set.mem_iUnion]; exact ⟨i, hα⟩)
    choose ns gs hgs using hch
    exact ⟨∑ i, ns i, .node δ gs, ATT.DerivesN.node hgs⟩

private theorem ProdLocal.toDerivesN {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    {A : ATT Γ Δ S I} {s : RankedTree Γ} {J : Finset I}
    (hJ : ∀ b ∈ J, ∃ n g, A.DerivesN s n (.leaf (.inh b [1])) g)
    {α : AttrInst S I} (h : ProdLocal A s J α) :
    ∃ n g, A.DerivesN s n (.leaf (α.prepend 1)) g := by
  induction h with
  | boundary hb => exact hJ _ hb
  | @synth v σ a ξ hl hξ _ _ ihS ihI =>
    have hleaves : ∀ β ∈ (instRhs (1 :: v) ξ).leafSet, ∃ n g, A.DerivesN s n (.leaf β) g := by
      intro β hβ
      rcases (mem_leafSet_instRhs (1 :: v) ξ β).mp hβ with ⟨x, hx, rfl⟩
      cases x with
      | synth a' i => simpa [AttrInst.prepend] using ihS a' i hx
      | inh b' => simpa [AttrInst.prepend] using ihI b' hx
    rcases ATT.exists_derivesN_of_leaves _ hleaves with ⟨m, g, hm⟩
    exact ⟨m + 1, g, ATT.DerivesN.leaf (ATT.HasRule.synth hl hξ) hm⟩
  | @inh v σ b j ξ hl hξ _ _ ihS ihI =>
    have hleaves : ∀ β ∈ (instRhs (1 :: v) ξ).leafSet, ∃ n g, A.DerivesN s n (.leaf β) g := by
      intro β hβ
      rcases (mem_leafSet_instRhs (1 :: v) ξ β).mp hβ with ⟨x, hx, rfl⟩
      cases x with
      | synth a' i => simpa [AttrInst.prepend] using ihS a' i hx
      | inh b' => simpa [AttrInst.prepend] using ihI b' hx
    rcases ATT.exists_derivesN_of_leaves _ hleaves with ⟨m, g, hm⟩
    exact ⟨m + 1, g, ATT.DerivesN.leaf (ATT.HasRule.inh hl hξ) hm⟩

private theorem rootClosure_iff_exists_derivesN {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [Finite I]
    (A : ATT Γ Δ S I) (s : RankedTree Γ) :
    (∀ a, RootClosure A (summaryFun A s) (.inl a) ↔
      ∃ n g, A.DerivesN s n (.leaf (.synth a [1])) g) ∧
    (∀ b, RootClosure A (summaryFun A s) (.inr b) ↔
      ∃ n g, A.DerivesN s n (.leaf (.inh b [1])) g) := by
  have := Fintype.ofFinite I
  classical
  have hSound : ∀ x, RootClosure A (summaryFun A s) x →
      match x with
      | .inl a => ∃ n g, A.DerivesN s n (.leaf (.synth a [1])) g
      | .inr b => ∃ n g, A.DerivesN s n (.leaf (.inh b [1])) g := by
    intro x hx
    induction hx with
    | synth _ ha ihJ =>
      simp only [summaryFun, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha.toDerivesN ihJ
    | @root b ξ hξ _ ihS =>
      have hleaves : ∀ β ∈ (instRootRhs (I := I) ξ).leafSet,
          ∃ n g, A.DerivesN s n (.leaf β) g := by
        intro β hβ
        rcases (mem_leafSet_instRootRhs ξ β).mp hβ with ⟨a', ha', rfl⟩
        exact ihS a' ha'
      rcases ATT.exists_derivesN_of_leaves _ hleaves with ⟨m, g, hm⟩
      exact ⟨m + 1, g, ATT.DerivesN.leaf (ATT.HasRule.root hξ) hm⟩
  let J₀ : Finset I := Finset.univ.filter fun b ↦ RootClosure A (summaryFun A s) (.inr b)
  have hComp : ∀ n (t : LeafTree Δ (AttrInst S I)) (g : RankedTree Δ),
      A.DerivesN s n t g →
      (∀ a v, AttrInst.synth a (1 :: v) ∈ t.leafSet → ProdLocal A s J₀ (.synth a v)) ∧
      (∀ b v, AttrInst.inh b (1 :: v) ∈ t.leafSet → ProdLocal A s J₀ (.inh b v)) := by
    intro n t g hd
    induction hd with
    | node hch ih =>
      constructor
      · intro a v hmem
        simp only [LeafTree.leafSet_node, Set.mem_iUnion] at hmem
        rcases hmem with ⟨i, hi⟩
        exact (ih i).1 a v hi
      · intro b v hmem
        simp only [LeafTree.leafSet_node, Set.mem_iUnion] at hmem
        rcases hmem with ⟨i, hi⟩
        exact (ih i).2 b v hi
    | @leaf m α rhs g hrule hrest ih =>
      have memInst : ∀ {k : ℕ} {v : List ℕ} {ξ : LeafTree Δ (RhsVar S I k)},
          (∀ a' i, RhsVar.synth a' i ∈ ξ.leafSet →
            AttrInst.synth a' (1 :: (v ++ [i.val + 1])) ∈ (instRhs (1 :: v) ξ).leafSet) ∧
          (∀ b', RhsVar.inh b' ∈ ξ.leafSet →
            AttrInst.inh b' (1 :: v) ∈ (instRhs (1 :: v) ξ).leafSet) := by
        intro k v ξ
        induction ξ with
        | leaf x =>
          cases x with
          | synth a' i =>
            exact ⟨fun a'' i' h ↦ by
              simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff, RhsVar.synth.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp [instRhs_leaf_synth],
              fun b' h ↦ by simp at h⟩
          | inh b' =>
            exact ⟨fun a'' i' h ↦ by simp at h,
              fun b'' h ↦ by
                simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff, RhsVar.inh.injEq] at h
                subst h
                simp [instRhs_leaf_inh]⟩
        | node δ ch ich =>
          constructor
          · intro a' i h
            simp only [LeafTree.leafSet_node, Set.mem_iUnion] at h
            rcases h with ⟨r, hr⟩
            simp only [instRhs_node, LeafTree.leafSet_node, Set.mem_iUnion]
            exact ⟨r, (ich r).1 a' i hr⟩
          · intro b' h
            simp only [LeafTree.leafSet_node, Set.mem_iUnion] at h
            rcases h with ⟨r, hr⟩
            simp only [instRhs_node, LeafTree.leafSet_node, Set.mem_iUnion]
            exact ⟨r, (ich r).2 b' hr⟩
      have memRootInst : ∀ {ξ : LeafTree Δ S} {a' : S},
          a' ∈ ξ.leafSet → AttrInst.synth (I := I) a' [1] ∈ (instRootRhs (I := I) ξ).leafSet := by
        intro ξ a' h
        induction ξ with
        | leaf a'' =>
          simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff] at h
          subst h
          simp [instRootRhs_leaf]
        | node δ ch ich =>
          simp only [LeafTree.leafSet_node, Set.mem_iUnion] at h
          rcases h with ⟨r, hr⟩
          simp only [instRootRhs_node, LeafTree.leafSet_node, Set.mem_iUnion]
          exact ⟨r, ich r hr⟩
      cases hrule with
      | @synth v₀ σ₀ a₀ ξ₀ hl₀ hξ₀ =>
        constructor
        · intro a v hmem
          simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff, AttrInst.synth.injEq] at hmem
          rcases hmem with ⟨rfl, hv⟩
          have hvEq : v = v₀ := (List.cons.inj hv).2
          subst hvEq
          exact ProdLocal.synth hl₀ hξ₀
            (fun a' i hi ↦ ih.1 a' (v ++ [i.val + 1]) (memInst.1 a' i hi))
            (fun b' hb ↦ ih.2 b' v (memInst.2 b' hb))
        · intro b v hmem; simp at hmem
      | @inh v₀ σ₀ b₀ j₀ ξ₀ hl₀ hξ₀ =>
        constructor
        · intro a v hmem; simp at hmem
        · intro b v hmem
          simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff, AttrInst.inh.injEq] at hmem
          rcases hmem with ⟨rfl, hv⟩
          have hvEq : v = v₀ ++ [j₀.val + 1] := by
            rw [List.cons_append] at hv
            exact (List.cons.inj hv).2
          subst hvEq
          exact ProdLocal.inh hl₀ hξ₀
            (fun a' i hi ↦ ih.1 a' (v₀ ++ [i.val + 1]) (memInst.1 a' i hi))
            (fun b' hb ↦ ih.2 b' v₀ (memInst.2 b' hb))
      | @root b₀ ξ₀ hξ₀ =>
        constructor
        · intro a v hmem; simp at hmem
        · intro b v hmem
          simp only [LeafTree.leafSet_leaf, Set.mem_singleton_iff, AttrInst.inh.injEq] at hmem
          rcases hmem with ⟨rfl, hv⟩
          have hvNil : v = [] := (List.cons.inj hv).2
          subst hvNil
          apply ProdLocal.boundary
          simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and]
          refine RootClosure.root hξ₀ fun a' ha' ↦ ?_
          have hpl : ProdLocal A s J₀ (.synth a' []) := ih.1 a' [] (memRootInst ha')
          refine RootClosure.synth (J := J₀) (fun b' hb' ↦ ?_) ?_
          · simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
            exact hb'
          · simp only [summaryFun, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hpl
  constructor
  · intro a
    constructor
    · exact hSound (.inl a)
    · rintro ⟨n, g, hd⟩
      have hpl := (hComp n _ g hd).1 a [] (by simp)
      refine RootClosure.synth (J := J₀) (fun b' hb' ↦ ?_) ?_
      · simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        exact hb'
      · simp only [summaryFun, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpl
  · intro b
    constructor
    · exact hSound (.inr b)
    · rintro ⟨n, g, hd⟩
      have hpl := (hComp n _ g hd).2 b [] (by simp)
      generalize hα : AttrInst.inh (S := S) b [] = α at hpl
      cases hpl with
      | boundary hb =>
        rcases AttrInst.inh.inj hα with ⟨rfl, _⟩
        simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact hb
      | synth _ _ _ _ => cases hα
      | @inh v _ _ j _ _ _ _ _ =>
        have hv := (AttrInst.inh.inj hα).2
        have hlen := congrArg List.length hv
        simp at hlen

/-- The bottom-up automaton `A.domainAutomaton` recognizes exactly $\mathrm{dom}(A)$. -/
theorem ATT.lang_domainAutomaton {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Fintype S] [Fintype I] [DecidableEq I]
    (A : ATT Γ Δ S I) : A.domainAutomaton.lang = A.dom := by
  classical
  ext s
  rw [BottomUpTreeAutomaton.mem_lang, ATT.mem_dom, A.eval_domainAutomaton s]
  constructor
  · rintro ⟨f, hf, hEq⟩
    have hfEq : summaryFun A s = f := Option.some.inj hEq
    subst hfEq
    simp only [ATT.domainAutomaton, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases (rootClosure_iff_exists_derivesN A s).1 A.init |>.mp hf with ⟨n, g, hd⟩
    exact ⟨g, (A.mem_translation_iff_exists_derivesN s g).mpr ⟨n, hd⟩⟩
  · rintro ⟨g, hg⟩
    rcases (A.mem_translation_iff_exists_derivesN s g).mp hg with ⟨n, hd⟩
    refine ⟨summaryFun A s, ?_, rfl⟩
    simp only [ATT.domainAutomaton, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (rootClosure_iff_exists_derivesN A s).1 A.init |>.mpr ⟨n, g, hd⟩

/-- The domain of any (possibly circular, nondeterministic) $att$ is regular. -/
theorem ATT.isRegularTreeLang_dom {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Finite S] [Finite I]
    (A : ATT Γ Δ S I) : IsRegularTreeLang A.dom := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite I
  classical
  exact isRegularTreeLang_iff.mpr
    ⟨Finset I → Finset S, inferInstance, inferInstance, A.domainAutomaton, A.lang_domainAutomaton⟩

/-- Deterministic bottom-up tree automaton recognizing $\mathrm{dom}(\hat{A})$ for an $att^U$
$\hat{A}$ (`\label{domain}`, `main.tex:510-512`). -/
noncomputable def ATTU.domainAutomaton {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    BottomUpTreeAutomaton Γ (A.lookAround.BuState ×
      (A.lookAround.TdState → Option (Finset A.Inh → Finset A.Synth))) :=
  A.att.domainAutomaton.preimageLookAround A.lookAround

theorem ATTU.lang_domainAutomaton {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    A.domainAutomaton.lang = A.dom := by
  rw [ATTU.domainAutomaton, BottomUpTreeAutomaton.lang_preimageLookAround,
    ATT.lang_domainAutomaton]
  ext s
  simp only [Set.mem_ofPred_eq, ATTU.mem_dom, ATTU.mem_translation, ATT.mem_dom]
  constructor
  · rintro ⟨m, hm, t, ht⟩
    exact ⟨t, m, hm, ht⟩
  · rintro ⟨t, m, hm, ht⟩
    exact ⟨m, hm, t, ht⟩

/-- Proposition 2 (`\label{domain}`, `main.tex:510-512`):
The domain of any $att^U$ is regular (equivalently recognized by a finite deterministic bottom-up
or nondeterministic top-down tree automaton). -/
theorem ATTU.isRegularTreeLang_dom {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    IsRegularTreeLang A.dom :=
  isRegularTreeLang_iff.mpr
    ⟨_, inferInstance, inferInstance, A.domainAutomaton, A.lang_domainAutomaton⟩

/-! ### Restricting the Range of an ATT / ATT^U to a Regular Tree Language (`main.tex:1054-1060`) -/

/-- Bottom-up compatible `M`-annotations of `ξ : LeafTree Δ Λ` reaching root state `p`. -/
private noncomputable def annotRhs {Δ : RankedAlphabet.{u}} {Λ P : Type u}
    [DecidableEq Λ] [Fintype P] [DecidableEq P]
    (M : BottomUpTreeAutomaton Δ P) :
    LeafTree Δ Λ → P → Finset (LeafTree Δ (Λ × P))
  | .leaf x, p => {.leaf (x, p)}
  | .node δ ch, p => by
      classical
      exact (Finset.univ.filter fun ps : Fin (Δ.rank δ) → P ↦ M.transition δ ps = some p).biUnion
        fun ps ↦ (Fintype.piFinset fun i ↦ annotRhs M (ch i) (ps i)).image (.node δ)

private theorem mem_annotRhs_iff {Δ : RankedAlphabet.{u}} {Λ P : Type u}
    [DecidableEq Λ] [Fintype P] [DecidableEq P]
    (M : BottomUpTreeAutomaton Δ P) (ξ : LeafTree Δ Λ) (p : P) (ξ' : LeafTree Δ (Λ × P)) :
    ξ' ∈ annotRhs M ξ p ↔
      ξ'.mapLeaf Prod.fst = ξ ∧
      ∃ (eval : LeafTree Δ (Λ × P) → Option P),
        (∀ x q, eval (.leaf (x, q)) = some q) ∧
        (∀ δ ch, eval (.node δ ch) =
          if h : ∀ i, (eval (ch i)).isSome then M.transition δ fun i ↦ (eval (ch i)).get (h i)
          else none) ∧
        eval ξ' = some p := by
  classical
  let evalAnnot : LeafTree Δ (Λ × P) → Option P := fun t ↦
    LeafTree.rec
      (fun δ _ rs ↦
        if h : ∀ i, (rs i).isSome then M.transition δ fun i ↦ (rs i).get (h i) else none)
      (fun x ↦ some x.2) t
  have hevalLeaf : ∀ x q, evalAnnot (.leaf (x, q)) = some q := fun _ _ ↦ rfl
  have hevalNode : ∀ δ ch, evalAnnot (.node δ ch) =
      if h : ∀ i, (evalAnnot (ch i)).isSome then
        M.transition δ fun i ↦ (evalAnnot (ch i)).get (h i)
      else none := fun _ _ ↦ rfl
  have hevalUnique : ∀ (eval : LeafTree Δ (Λ × P) → Option P),
      (∀ x q, eval (.leaf (x, q)) = some q) →
      (∀ δ ch, eval (.node δ ch) =
        if h : ∀ i, (eval (ch i)).isSome then M.transition δ fun i ↦ (eval (ch i)).get (h i)
        else none) →
      ∀ t, eval t = evalAnnot t := by
    intro eval hL hN t
    induction t with
    | leaf x => rcases x with ⟨a, q⟩; exact hL a q
    | node δ ch ih =>
      rw [hN, hevalNode]
      simp only [ih]
  suffices h : ξ' ∈ annotRhs M ξ p ↔ ξ'.mapLeaf Prod.fst = ξ ∧ evalAnnot ξ' = some p by
    rw [h]
    constructor
    · rintro ⟨hm, he⟩; exact ⟨hm, evalAnnot, hevalLeaf, hevalNode, he⟩
    · rintro ⟨hm, eval, hL, hN, he⟩
      rw [hevalUnique eval hL hN ξ'] at he
      exact ⟨hm, he⟩
  induction ξ generalizing p ξ' with
  | leaf x =>
    simp only [annotRhs, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp, rfl⟩
    · rintro ⟨hm, he⟩
      cases ξ' with
      | node _ _ => simp at hm
      | leaf y =>
        rcases y with ⟨x', q⟩
        simp only [LeafTree.mapLeaf_leaf, LeafTree.leaf.injEq] at hm
        have hq : q = p := Option.some.inj he
        subst hm; subst hq; rfl
  | node δ ch ih =>
    simp only [annotRhs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ps, htr, ch', hch', rfl⟩
      have hboth : ∀ i, (ch' i).mapLeaf Prod.fst = ch i ∧ evalAnnot (ch' i) = some (ps i) :=
        fun i ↦ (ih i (ps i) (ch' i)).mp (hch' i)
      refine ⟨?_, ?_⟩
      · simp only [LeafTree.mapLeaf_node]
        congr 1; funext i; exact (hboth i).1
      · rw [hevalNode]
        have hall : ∀ i, (evalAnnot (ch' i)).isSome := fun i ↦ by rw [(hboth i).2]; rfl
        rw [dite_eq_left_of_eq_true (eq_true hall)]
        have hfun : (fun i ↦ (evalAnnot (ch' i)).get (hall i)) = ps := by
          funext i
          have aux : ∀ {o : Option P} {a : P} (ho : o = some a) (h : o.isSome), o.get h = a := by
            intro o a ho _; subst ho; rfl
          exact aux (hboth i).2 (hall i)
        rw [hfun, htr]
    · rintro ⟨hm, he⟩
      cases ξ' with
      | leaf _ => simp at hm
      | node δ' ch' =>
        simp only [LeafTree.mapLeaf_node, LeafTree.node.injEq] at hm
        rcases hm with ⟨rfl, hchEq⟩
        have hchFun := eq_of_heq hchEq
        rw [hevalNode] at he
        split_ifs at he with hall
        refine ⟨fun i ↦ (evalAnnot (ch' i)).get (hall i), he, ch', fun i ↦ ?_, rfl⟩
        exact (ih i _ (ch' i)).mpr ⟨congrFun hchFun i, (Option.some_get (hall i)).symm⟩

private def annotToRhsVar {S I P : Type u} {k : ℕ} :
    RhsVar S I k × P → RhsVar (Option (S × P)) (I × P) k
  | (.synth a i, p) => .synth (some (a, p)) i
  | (.inh b, p) => .inh (b, p)

private def unannotAttrInst {S I P : Type u} :
    AttrInst (Option (S × P)) (I × P) → Option (AttrInst S I × P)
  | .synth (some (a, p)) v => some (.synth a v, p)
  | .synth none _ => none
  | .inh (b, p) v => some (.inh b v, p)

/-- Product construction restricting the range of an $att$ `A` to the regular tree language
recognized by `M` (`main.tex:1054-1060`). -/
noncomputable def ATT.restrictRange {Γ Δ : RankedAlphabet.{u}} {S I P : Type u}
    [DecidableEq S] [DecidableEq I] [Fintype P] [DecidableEq P]
    (A : ATT Γ Δ S I) (M : BottomUpTreeAutomaton Δ P) :
    ATT Γ Δ (Option (S × P)) (I × P) where
  init := none
  synthRules σ
    | some (a, p) => by
        classical
        exact (A.synthRules σ a).biUnion fun ξ ↦
          (annotRhs M ξ p).image (LeafTree.mapLeaf annotToRhsVar)
    | none => by
        classical
        exact M.final.biUnion fun p ↦
          (A.synthRules σ A.init).biUnion fun ξ ↦
            (annotRhs M ξ p).image (LeafTree.mapLeaf annotToRhsVar)
  inhRules σ
    | (b, p), j => by
        classical
        exact (A.inhRules σ b j).biUnion fun ξ ↦
          (annotRhs M ξ p).image (LeafTree.mapLeaf annotToRhsVar)
  rootRules
    | (b, p) => by
        classical
        exact (A.rootRules b).biUnion fun ξ ↦
          (annotRhs M ξ p).image (LeafTree.mapLeaf some)

private theorem ATT.restrictRange_derivesN_sound {Γ Δ : RankedAlphabet.{u}} {S I P : Type u}
    [DecidableEq S] [DecidableEq I] [Fintype P] [DecidableEq P]
    (A : ATT Γ Δ S I) (M : BottomUpTreeAutomaton Δ P) (s : RankedTree Γ) :
    ∀ n (t : LeafTree Δ (AttrInst (Option (S × P)) (I × P))) (g : RankedTree Δ),
      (A.restrictRange M).DerivesN s n t g →
      (∀ a p v, t = .leaf (.synth (some (a, p)) v) →
        A.DerivesN s n (.leaf (.synth a v)) g ∧ M.eval g = some p) ∧
      (∀ b p v, t = .leaf (.inh (b, p) v) →
        A.DerivesN s n (.leaf (.inh b v)) g ∧ M.eval g = some p) ∧
      (t = .leaf (.synth none [1]) →
        A.DerivesN s n (.leaf (.synth A.init [1])) g ∧ g ∈ M.lang) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have liftAnnot : ∀ {Λ : Type u} [DecidableEq Λ]
        (f : Λ → AttrInst S I) (f' : Λ × P → AttrInst (Option (S × P)) (I × P))
        (hfg : ∀ x q (m : ℕ) (g : RankedTree Δ), m < n →
          (A.restrictRange M).DerivesN s m (.leaf (f' (x, q))) g →
          A.DerivesN s m (.leaf (f x)) g ∧ M.eval g = some q)
        (m : ℕ) (hm : m < n) (ξ : LeafTree Δ Λ) (p : P) (ξ' : LeafTree Δ (Λ × P))
        (hξ' : ξ' ∈ annotRhs M ξ p) (g : RankedTree Δ)
        (hd : (A.restrictRange M).DerivesN s m (ξ'.mapLeaf f') g),
        A.DerivesN s m (ξ.mapLeaf f) g ∧ M.eval g = some p := by
      intro Λ _ f f' hfg m hm ξ p ξ' hξ' g hd
      rcases (mem_annotRhs_iff M ξ p ξ').mp hξ' with ⟨hmap, eval, hL, hN, heval⟩
      subst hmap
      clear hξ'
      induction ξ' generalizing m p g with
      | leaf y =>
        rcases y with ⟨x, q⟩
        have hqp : q = p := Option.some.inj (by rw [← hL x q, heval])
        subst hqp
        simp only [LeafTree.mapLeaf_leaf] at hd ⊢
        exact hfg x q m g hm hd
      | node δ ch ich =>
        simp only [LeafTree.mapLeaf_node] at hd ⊢
        rcases ((A.restrictRange M).derivesN_node_iff s m δ _ g).mp hd with ⟨ns, gs, rfl, rfl, hch⟩
        rw [hN] at heval
        split_ifs at heval with hall
        have hsub : ∀ i, A.DerivesN s (ns i) ((ch i).mapLeaf Prod.fst |>.mapLeaf f) (gs i) ∧
            M.eval (gs i) = some ((eval (ch i)).get (hall i)) := by
          intro i
          have hle : ns i ≤ ∑ j, ns j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          exact ich i (ns i) (lt_of_le_of_lt hle hm) _ (gs i) (hch i)
            (Option.some_get (hall i)).symm
        refine ⟨ATT.DerivesN.node fun i ↦ (hsub i).1, ?_⟩
        rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
        exact ⟨fun i ↦ (eval (ch i)).get (hall i), fun i ↦ (hsub i).2, heval⟩
    intro t g hd
    have hfgRhs : ∀ (v : List ℕ) (k : ℕ) (x : RhsVar S I k) (q : P) (m : ℕ) (g' : RankedTree Δ),
        m < n →
        (A.restrictRange M).DerivesN s m (.leaf (RhsVar.inst v (annotToRhsVar (x, q)))) g' →
        A.DerivesN s m (.leaf (RhsVar.inst v x)) g' ∧ M.eval g' = some q := by
      intro v k x q m g' hm hdm
      cases x with
      | synth a i =>
        simp only [annotToRhsVar, RhsVar.inst_synth] at hdm ⊢
        exact (ih m hm _ g' hdm).1 a q (v ++ [i.val + 1]) rfl
      | inh b =>
        simp only [annotToRhsVar, RhsVar.inst_inh] at hdm ⊢
        exact (ih m hm _ g' hdm).2.1 b q v rfl
    refine ⟨?_, ?_, ?_⟩
    · intro a p v ht
      subst ht
      rcases ((A.restrictRange M).derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.synth (some (a, p)) v = α at hrule
      cases hrule with
      | inh _ _ => cases hα
      | root _ => cases hα
      | @synth v₀ σ₀ a₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.synth.inj hα with ⟨rfl, rfl⟩
        dsimp only [ATT.restrictRange] at hξ₀
        rw [Finset.mem_biUnion] at hξ₀
        rcases hξ₀ with ⟨ξ, hξ, hmem⟩
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨ξ', hξ', rfl⟩
        have hrest' : (A.restrictRange M).DerivesN s m
            (ξ'.mapLeaf (RhsVar.inst (1 :: v₀) ∘ annotToRhsVar)) g := by
          simpa [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp] using hrest
        rcases liftAnnot (RhsVar.inst (1 :: v₀)) (RhsVar.inst (1 :: v₀) ∘ annotToRhsVar)
            (hfgRhs (1 :: v₀) (Γ.rank σ₀)) m (Nat.lt_succ_self m) ξ p ξ' hξ' g hrest' with
          ⟨hder, heval⟩
        rw [← instRhs_eq_mapLeaf] at hder
        exact ⟨ATT.DerivesN.leaf (ATT.HasRule.synth hl₀ hξ) hder, heval⟩
    · intro b p v ht
      subst ht
      rcases ((A.restrictRange M).derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.inh (b, p) v = α at hrule
      cases hrule with
      | synth _ _ => cases hα
      | @inh v₀ σ₀ b₀ j₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.inh.inj hα with ⟨rfl, rfl⟩
        dsimp only [ATT.restrictRange] at hξ₀
        rw [Finset.mem_biUnion] at hξ₀
        rcases hξ₀ with ⟨ξ, hξ, hmem⟩
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨ξ', hξ', rfl⟩
        have hrest' : (A.restrictRange M).DerivesN s m
            (ξ'.mapLeaf (RhsVar.inst (1 :: v₀) ∘ annotToRhsVar)) g := by
          simpa [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp] using hrest
        rcases liftAnnot (RhsVar.inst (1 :: v₀)) (RhsVar.inst (1 :: v₀) ∘ annotToRhsVar)
            (hfgRhs (1 :: v₀) (Γ.rank σ₀)) m (Nat.lt_succ_self m) ξ p ξ' hξ' g hrest' with
          ⟨hder, heval⟩
        rw [← instRhs_eq_mapLeaf] at hder
        exact ⟨ATT.DerivesN.leaf (ATT.HasRule.inh hl₀ hξ) hder, heval⟩
      | @root b₀ ξ₀ hξ₀ =>
        rcases AttrInst.inh.inj hα with ⟨rfl, rfl⟩
        dsimp only [ATT.restrictRange] at hξ₀
        rw [Finset.mem_biUnion] at hξ₀
        rcases hξ₀ with ⟨ξ, hξ, hmem⟩
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨ξ', hξ', rfl⟩
        have hrest' : (A.restrictRange M).DerivesN s m
            (ξ'.mapLeaf fun ap ↦ AttrInst.synth (some ap) [1]) g := by
          rw [instRootRhs_eq_mapLeaf, LeafTree.mapLeaf_comp] at hrest
          exact hrest
        rcases liftAnnot (fun a' ↦ AttrInst.synth a' [1])
            (fun ap ↦ AttrInst.synth (some ap) [1])
            (fun a' q k g' hk hdk ↦ (ih k hk _ g' hdk).1 a' q [1] rfl)
            m (Nat.lt_succ_self m) ξ p ξ' hξ' g hrest' with ⟨hder, heval⟩
        rw [← instRootRhs_eq_mapLeaf] at hder
        exact ⟨ATT.DerivesN.leaf (ATT.HasRule.root hξ) hder, heval⟩
    · intro ht
      subst ht
      rcases ((A.restrictRange M).derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.synth (I := I × P) none [1] = α at hrule
      cases hrule with
      | inh _ _ => cases hα
      | root _ => cases hα
      | @synth v₀ σ₀ a₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.synth.inj hα with ⟨rfl, hv⟩
        have hvNil : v₀ = [] := (List.cons.inj hv).2.symm
        subst hvNil
        dsimp only [ATT.restrictRange] at hξ₀
        rw [Finset.mem_biUnion] at hξ₀
        rcases hξ₀ with ⟨p, hp, hξ₁⟩
        rw [Finset.mem_biUnion] at hξ₁
        rcases hξ₁ with ⟨ξ, hξ, hmem⟩
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨ξ', hξ', rfl⟩
        have hrest' : (A.restrictRange M).DerivesN s m
            (ξ'.mapLeaf (RhsVar.inst [1] ∘ annotToRhsVar)) g := by
          simpa [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp] using hrest
        rcases liftAnnot (RhsVar.inst [1]) (RhsVar.inst [1] ∘ annotToRhsVar)
            (hfgRhs [1] (Γ.rank σ₀)) m (Nat.lt_succ_self m) ξ p ξ' hξ' g hrest' with
          ⟨hder, heval⟩
        rw [← instRhs_eq_mapLeaf] at hder
        exact ⟨ATT.DerivesN.leaf (ATT.HasRule.synth hl₀ hξ) hder,
          (BottomUpTreeAutomaton.mem_lang).mpr ⟨p, hp, heval⟩⟩

private theorem ATT.restrictRange_derivesN_complete {Γ Δ : RankedAlphabet.{u}} {S I P : Type u}
    [DecidableEq S] [DecidableEq I] [Fintype P] [DecidableEq P]
    (A : ATT Γ Δ S I) (M : BottomUpTreeAutomaton Δ P) (s : RankedTree Γ) :
    ∀ n,
      (∀ a v g p, A.DerivesN s n (.leaf (.synth a v)) g → M.eval g = some p →
        (A.restrictRange M).DerivesN s n (.leaf (.synth (some (a, p)) v)) g) ∧
      (∀ b v g p, A.DerivesN s n (.leaf (.inh b v)) g → M.eval g = some p →
        (A.restrictRange M).DerivesN s n (.leaf (.inh (b, p) v)) g) ∧
      (∀ g p, p ∈ M.final → A.DerivesN s n (.leaf (.synth A.init [1])) g → M.eval g = some p →
        (A.restrictRange M).DerivesN s n (.leaf (.synth none [1])) g) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have buildAnnot : ∀ {Λ : Type u} [DecidableEq Λ]
        (f : Λ → AttrInst S I) (f' : Λ × P → AttrInst (Option (S × P)) (I × P))
        (hfg : ∀ x q (m : ℕ) (g : RankedTree Δ), m < n →
          A.DerivesN s m (.leaf (f x)) g → M.eval g = some q →
          (A.restrictRange M).DerivesN s m (.leaf (f' (x, q))) g)
        (m : ℕ) (hm : m < n) (ξ : LeafTree Δ Λ) (g : RankedTree Δ) (p : P),
        A.DerivesN s m (ξ.mapLeaf f) g → M.eval g = some p →
        ∃ ξ' ∈ annotRhs M ξ p, (A.restrictRange M).DerivesN s m (ξ'.mapLeaf f') g := by
      intro Λ _ f f' hfg m hm ξ g p hd heval
      induction ξ generalizing m g p with
      | leaf x =>
        rw [LeafTree.mapLeaf_leaf] at hd
        refine ⟨.leaf (x, p), by simp [annotRhs], ?_⟩
        rw [LeafTree.mapLeaf_leaf]
        exact hfg x p m g hm hd heval
      | node δ ch ich =>
        rw [LeafTree.mapLeaf_node] at hd
        rcases (A.derivesN_node_iff s m δ _ g).mp hd with ⟨ns, gs, rfl, rfl, hch⟩
        rw [BottomUpTreeAutomaton.eval_node_eq_some_iff] at heval
        rcases heval with ⟨ps, hpsEval, htr⟩
        have hsub : ∀ i, ∃ ξ' ∈ annotRhs M (ch i) (ps i),
            (A.restrictRange M).DerivesN s (ns i) (ξ'.mapLeaf f') (gs i) := by
          intro i
          have hle : ns i ≤ ∑ j, ns j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          exact ich i (ns i) (lt_of_le_of_lt hle hm) (gs i) (ps i) (hch i) (hpsEval i)
        choose ch' hch'Mem hch'Der using hsub
        refine ⟨.node δ ch', ?_, ?_⟩
        · simp only [annotRhs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Fintype.mem_piFinset]
          exact ⟨ps, htr, ch', hch'Mem, rfl⟩
        · rw [LeafTree.mapLeaf_node]
          exact ATT.DerivesN.node hch'Der
    have hfgRhs : ∀ (v : List ℕ) (k : ℕ) (x : RhsVar S I k) (q : P) (m : ℕ) (g' : RankedTree Δ),
        m < n →
        A.DerivesN s m (.leaf (RhsVar.inst v x)) g' →
        M.eval g' = some q →
        (A.restrictRange M).DerivesN s m (.leaf (RhsVar.inst v (annotToRhsVar (x, q)))) g' := by
      intro v k x q m g' hm hdm hq
      cases x with
      | synth a i =>
        simp only [annotToRhsVar, RhsVar.inst_synth] at hdm ⊢
        exact (ih m hm).1 a (v ++ [i.val + 1]) g' q hdm hq
      | inh b =>
        simp only [annotToRhsVar, RhsVar.inst_inh] at hdm ⊢
        exact (ih m hm).2.1 b v g' q hdm hq
    refine ⟨?_, ?_, ?_⟩
    · intro a v g p hd heval
      rcases (A.derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.synth a v = α at hrule
      cases hrule with
      | inh _ _ => cases hα
      | root _ => cases hα
      | @synth v₀ σ₀ a₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.synth.inj hα with ⟨rfl, rfl⟩
        rw [instRhs_eq_mapLeaf] at hrest
        rcases buildAnnot (RhsVar.inst (1 :: v₀)) (RhsVar.inst (1 :: v₀) ∘ annotToRhsVar)
            (hfgRhs (1 :: v₀) (Γ.rank σ₀)) m (Nat.lt_succ_self m) ξ₀ g p hrest heval with
          ⟨ξ', hξ', hder⟩
        have hmem : ξ'.mapLeaf annotToRhsVar ∈ (A.restrictRange M).synthRules σ₀ (some (a, p)) := by
          dsimp only [ATT.restrictRange]
          exact Finset.mem_biUnion.mpr ⟨ξ₀, hξ₀, Finset.mem_image.mpr ⟨ξ', hξ', rfl⟩⟩
        have hder' : (A.restrictRange M).DerivesN s m
            (instRhs (1 :: v₀) (ξ'.mapLeaf annotToRhsVar)) g := by
          simpa [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp] using hder
        exact ATT.DerivesN.leaf (ATT.HasRule.synth hl₀ hmem) hder'
    · intro b v g p hd heval
      rcases (A.derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.inh b v = α at hrule
      cases hrule with
      | synth _ _ => cases hα
      | @inh v₀ σ₀ b₀ j₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.inh.inj hα with ⟨rfl, rfl⟩
        rw [instRhs_eq_mapLeaf] at hrest
        rcases buildAnnot (RhsVar.inst (1 :: v₀)) (RhsVar.inst (1 :: v₀) ∘ annotToRhsVar)
            (hfgRhs (1 :: v₀) (Γ.rank σ₀)) m (Nat.lt_succ_self m) ξ₀ g p hrest heval with
          ⟨ξ', hξ', hder⟩
        have hmem : ξ'.mapLeaf annotToRhsVar ∈ (A.restrictRange M).inhRules σ₀ (b, p) j₀ := by
          dsimp only [ATT.restrictRange]
          exact Finset.mem_biUnion.mpr ⟨ξ₀, hξ₀, Finset.mem_image.mpr ⟨ξ', hξ', rfl⟩⟩
        have hder' : (A.restrictRange M).DerivesN s m
            (instRhs (1 :: v₀) (ξ'.mapLeaf annotToRhsVar)) g := by
          simpa [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp] using hder
        exact ATT.DerivesN.leaf (ATT.HasRule.inh hl₀ hmem) hder'
      | @root b₀ ξ₀ hξ₀ =>
        rcases AttrInst.inh.inj hα with ⟨rfl, rfl⟩
        rw [instRootRhs_eq_mapLeaf] at hrest
        rcases buildAnnot (fun a' ↦ AttrInst.synth a' [1])
            (fun ap ↦ AttrInst.synth (some ap) [1])
            (fun a' q k g' hk hdk hq ↦ (ih k hk).1 a' [1] g' q hdk hq)
            m (Nat.lt_succ_self m) ξ₀ g p hrest heval with ⟨ξ', hξ', hder⟩
        have hmem : ξ'.mapLeaf some ∈ (A.restrictRange M).rootRules (b, p) := by
          dsimp only [ATT.restrictRange]
          exact Finset.mem_biUnion.mpr ⟨ξ₀, hξ₀, Finset.mem_image.mpr ⟨ξ', hξ', rfl⟩⟩
        have hder' : (A.restrictRange M).DerivesN s m
            (instRootRhs (I := I × P) (ξ'.mapLeaf some)) g := by
          rw [instRootRhs_eq_mapLeaf, LeafTree.mapLeaf_comp]
          exact hder
        exact ATT.DerivesN.leaf (ATT.HasRule.root hmem) hder'
    · intro g p hp hd heval
      rcases (A.derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      generalize hα : AttrInst.synth A.init [1] = α at hrule
      cases hrule with
      | inh _ _ => cases hα
      | root _ => cases hα
      | @synth v₀ σ₀ a₀ ξ₀ hl₀ hξ₀ =>
        rcases AttrInst.synth.inj hα with ⟨rfl, hv⟩
        have hvNil : v₀ = [] := (List.cons.inj hv).2.symm
        subst hvNil
        rw [instRhs_eq_mapLeaf] at hrest
        rcases buildAnnot (RhsVar.inst [1]) (RhsVar.inst [1] ∘ annotToRhsVar)
            (hfgRhs [1] (Γ.rank σ₀)) m (Nat.lt_succ_self m) ξ₀ g p hrest heval with
          ⟨ξ', hξ', hder⟩
        have hmem : ξ'.mapLeaf annotToRhsVar ∈ (A.restrictRange M).synthRules σ₀ none := by
          dsimp only [ATT.restrictRange]
          exact Finset.mem_biUnion.mpr ⟨p, hp,
            Finset.mem_biUnion.mpr ⟨ξ₀, hξ₀, Finset.mem_image.mpr ⟨ξ', hξ', rfl⟩⟩⟩
        have hder' : (A.restrictRange M).DerivesN s m
            (instRhs [1] (ξ'.mapLeaf annotToRhsVar)) g := by
          simpa [instRhs_eq_mapLeaf, LeafTree.mapLeaf_comp] using hder
        exact ATT.DerivesN.leaf (ATT.HasRule.synth hl₀ hmem) hder'

/-- Range restriction of an $att$ to the regular tree language of a DBTA `M`. -/
theorem ATT.translation_restrictRange {Γ Δ : RankedAlphabet.{u}} {S I P : Type u}
    [DecidableEq S] [DecidableEq I] [Fintype P] [DecidableEq P]
    (A : ATT Γ Δ S I) (M : BottomUpTreeAutomaton Δ P) :
    (A.restrictRange M).translation = { x | x ∈ A.translation ∧ x.2 ∈ M.lang } := by
  ext ⟨s, g⟩
  simp only [ATT.mem_translation_iff_exists_derivesN, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    rcases (A.restrictRange_derivesN_sound M s n _ g hn).2.2 rfl with ⟨hder, hlang⟩
    exact ⟨⟨n, hder⟩, hlang⟩
  · rintro ⟨⟨n, hn⟩, hlang⟩
    rcases (BottomUpTreeAutomaton.mem_lang).mp hlang with ⟨p, hp, heval⟩
    exact ⟨n, (A.restrictRange_derivesN_complete M s n).2.2 g p hp hn heval⟩

/-- Restrict the range of an $att^U$ to the regular tree language recognized by a DBTA `M`
(`main.tex:1054-1060`). -/
noncomputable def ATTU.restrictRange {Γ Δ : RankedAlphabet.{u}} {P : Type u}
    [Fintype P] [DecidableEq P]
    (A : ATTU Γ Δ) (M : BottomUpTreeAutomaton Δ P) : ATTU Γ Δ where
  Mid := A.Mid
  Synth := Option (A.Synth × P)
  Inh := A.Inh × P
  lookAround := A.lookAround
  att := A.att.restrictRange M

theorem ATTU.translation_restrictRange {Γ Δ : RankedAlphabet.{u}} {P : Type u}
    [Fintype P] [DecidableEq P]
    (A : ATTU Γ Δ) (M : BottomUpTreeAutomaton Δ P) :
    (A.restrictRange M).translation = { x | x ∈ A.translation ∧ x.2 ∈ M.lang } := by
  ext ⟨s, g⟩
  simp only [ATTU.mem_translation, ATTU.restrictRange, ATT.translation_restrictRange,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, hg, hlang⟩
    exact ⟨⟨m, hm, hg⟩, hlang⟩
  · rintro ⟨⟨m, hm, hg⟩, hlang⟩
    exact ⟨m, hm, hg, hlang⟩

end Papers.arxiv_2406_06141
