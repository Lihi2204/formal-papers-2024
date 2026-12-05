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
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi

/-!
# Uniformization of Top-Down Tree Transducers and Top-Down Relabelings

This module proves Proposition 3 (`\label{engelfriet}`, `main.tex:842-845`, originally Engelfriet
1978) and its specialization to top-down relabelings (`main.tex:865-867`) from Section 5 of
Sebastian Maneth and Martin Vu, *Attributed Tree Transducers for Partial Functions*
(`arXiv:2406.06141`), unconditionally under standard Lean axioms.

## Main definitions

* `tdLookAheadAlphabet`: ranked alphabet annotating each input symbol $\sigma$ of rank $k$ with
  a $k$-tuple of finite sets of productive states on its children.
* `ATT.topDownUniformizer`: for any top-down tree transducer (an $att$ without inherited
  attributes), the deterministic top-down tree transducer with regular look-ahead (`ATTR`)
  uniformizing its translation.
* `TopDownRelabeling.uniformizerLookAround`: for any (nondeterministic) top-down relabeling, the
  regular look-around (`LookAround`) uniformizing its translation (`main.tex:865-867`).

## Main results

* `ATT.isDeterministic_topDownUniformizer`, `ATT.isEmpty_inh_topDownUniformizer`,
  `ATT.isUniformizer_topDownUniformizer`, and `ATT.exists_topDown_uniformizer` (Proposition 3 /
  `\label{engelfriet}`, `main.tex:842-845`).
* `TopDownRelabeling.isUniformizer_uniformizerLookAround` and
  `TopDownRelabeling.exists_uniformizer_lookAround` (`main.tex:865-867`).
-/

public section

namespace Papers.arxiv_2406_06141

universe u

/-- Ranked alphabet annotating each input symbol `σ : Γ.Sym` with a tuple of subsets of `Q`
recording the productive top-down states on each child subtree. -/
abbrev tdLookAheadAlphabet (Γ : RankedAlphabet.{u}) (Q : Type u)
    [Fintype Q] [DecidableEq Q] : RankedAlphabet.{u} where
  Sym := Σ σ : Γ.Sym, Fin (Γ.rank σ) → Finset Q
  rank x := Γ.rank x.1

/-! ### Proposition 3: Top-Down Tree Transducer Uniformization (`main.tex:842-845`) -/

private noncomputable def stepTdProd {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] (M : ATT Γ Δ Q I) (σ : Γ.Sym) (ps : Fin (Γ.rank σ) → Finset Q) : Finset Q := by
  classical
  exact Finset.univ.filter fun q ↦
    ∃ ξ ∈ M.synthRules σ q, ∀ (q' : Q) (i : Fin (Γ.rank σ)),
      RhsVar.synth q' i ∈ ξ.leafSet → q' ∈ ps i

private noncomputable def tdProdStates {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] (M : ATT Γ Δ Q I) : RankedTree Γ → Finset Q
  | .node σ ch => stepTdProd M σ fun i ↦ tdProdStates M (ch i)

private noncomputable def tdAnnotTree {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] (M : ATT Γ Δ Q I) :
    RankedTree Γ → RankedTree (tdLookAheadAlphabet Γ Q)
  | .node σ ch =>
    .node ⟨σ, fun i ↦ tdProdStates M (ch i)⟩ fun i ↦ tdAnnotTree M (ch i)

private theorem tdAnnotTree_labelAt {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] (M : ATT Γ Δ Q I) :
    ∀ (s : RankedTree Γ) (v : List ℕ) (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ),
      s.subtreeAt v = some (.node σ ch) →
      (tdAnnotTree M s).labelAt v = some ⟨σ, fun i ↦ tdProdStates M (ch i)⟩ := by
  intro s
  induction s with
  | node σ₀ ch₀ ih =>
    intro v σ ch hsub
    cases v with
    | nil =>
      rw [RankedTree.subtreeAt_nil] at hsub
      rcases RankedTree.node.inj (Option.some.inj hsub) with ⟨rfl, hch⟩
      have hchFun : ch₀ = ch := eq_of_heq hch
      subst hchFun
      simp [tdAnnotTree]
    | cons k w =>
      rw [RankedTree.subtreeAt_cons] at hsub
      split_ifs at hsub with hk
      simp only [tdAnnotTree, RankedTree.labelAt_cons, tdLookAheadAlphabet]
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      exact ih ⟨k - 1, by omega⟩ w σ ch hsub

private theorem tdAnnotTree_labelAt_proj {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] (M : ATT Γ Δ Q I) :
    ∀ (s : RankedTree Γ) (v : List ℕ) (x : (tdLookAheadAlphabet Γ Q).Sym),
      (tdAnnotTree M s).labelAt v = some x → s.labelAt v = some x.1 := by
  intro s
  induction s with
  | node σ₀ ch₀ ih =>
    intro v x hl
    cases v with
    | nil =>
      simp only [tdAnnotTree, RankedTree.labelAt_nil, Option.some.injEq] at hl
      subst hl
      simp
    | cons k w =>
      simp only [tdAnnotTree, RankedTree.labelAt_cons, tdLookAheadAlphabet] at hl
      split_ifs at hl with hk
      rw [RankedTree.labelAt_cons, dite_eq_left_of_eq_true (eq_true hk)]
      exact ih ⟨k - 1, by omega⟩ w x hl

private theorem exists_derivesN_of_leaves {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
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

private theorem mem_tdProdStates_iff_exists_derivesN {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [IsEmpty I] (M : ATT Γ Δ Q I) (s : RankedTree Γ) :
    ∀ (v : List ℕ) (sub : RankedTree Γ), s.subtreeAt v = some sub →
      ∀ q : Q, q ∈ tdProdStates M sub ↔
        ∃ n g, M.DerivesN s n (.leaf (.synth q (1 :: v))) g := by
  classical
  intro v sub hsub
  induction sub generalizing v with
  | node σ ch ih =>
    intro q
    have hl : s.labelAt v = some σ := (s.labelAt_eq_some_iff_subtreeAt v σ).mpr ⟨ch, hsub⟩
    have hchSub : ∀ i : Fin (Γ.rank σ), s.subtreeAt (v ++ [i.val + 1]) = some (ch i) :=
      fun i ↦ RankedTree.subtreeAt_append_child hsub i
    simp only [tdProdStates, stepTdProd, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ξ, hξ, hleaves⟩
      have hL : ∀ β ∈ (instRhs (1 :: v) ξ).leafSet, ∃ n g, M.DerivesN s n (.leaf β) g := by
        intro β hβ
        rcases (mem_leafSet_instRhs (1 :: v) ξ β).mp hβ with ⟨x, hx, rfl⟩
        cases x with
        | synth q' i =>
          rw [RhsVar.inst_synth, List.cons_append]
          exact (ih i (v ++ [i.val + 1]) (hchSub i) q').mp (hleaves q' i hx)
        | inh b => exact IsEmpty.elim ‹IsEmpty I› b
      rcases exists_derivesN_of_leaves _ hL with ⟨m, g, hm⟩
      exact ⟨m + 1, g, ATT.DerivesN.leaf (ATT.HasRule.synth hl hξ) hm⟩
    · rintro ⟨n, g, hd⟩
      rcases (M.derivesN_leaf_iff s n _ g).mp hd with ⟨m, rhs, rfl, hrule, hrest⟩
      cases hrule with
      | synth hl' hξ =>
        rw [hl] at hl'
        have hσ := Option.some.inj hl'
        subst hσ
        refine ⟨_, hξ, fun q' i hi ↦ ?_⟩
        have hmem : AttrInst.synth (I := I) q' (1 :: (v ++ [i.val + 1])) ∈
            (instRhs (1 :: v) _).leafSet :=
          (mem_leafSet_instRhs (1 :: v) _ _).mpr ⟨.synth q' i, hi, by simp⟩
        rcases M.derivesN_of_leaf_mem hrest hmem with ⟨m', g', _, hdm'⟩
        exact (ih i (v ++ [i.val + 1]) (hchSub i) q').mpr ⟨m', g', hdm'⟩

/-- Bottom-up look-ahead relabeling annotating each node with the productive state sets of its
children for a top-down tree transducer `M`. -/
noncomputable def tdLookAheadBu {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] (M : ATT Γ Δ Q I) :
    BottomUpRelabeling Γ (tdLookAheadAlphabet Γ Q) (Finset Q) where
  final := Finset.univ
  transition σ ps := some (stepTdProd M σ ps, ⟨⟨σ, ps⟩, rfl⟩)

private theorem tdLookAheadBu_eval {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] (M : ATT Γ Δ Q I) (s : RankedTree Γ) :
    (tdLookAheadBu M).eval s = some (tdProdStates M s, tdAnnotTree M s) := by
  rw [← BottomUpRelabeling.derives_iff_eval]
  induction s with
  | node σ ch ih =>
    have htr : (tdLookAheadBu M).transition σ (fun i ↦ tdProdStates M (ch i)) =
        some (tdProdStates M (.node σ ch), ⟨⟨σ, fun i ↦ tdProdStates M (ch i)⟩, rfl⟩) := rfl
    have hd := BottomUpRelabeling.Derives.node ih htr
    simpa only [tdAnnotTree, RankedTree.mkNodeCast_eq, Fin.cast_refl, id_eq] using hd

private theorem tdLookAheadBu_mem_translation_iff {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] (M : ATT Γ Δ Q I) (s : RankedTree Γ)
    (t : RankedTree (tdLookAheadAlphabet Γ Q)) :
    (s, t) ∈ (tdLookAheadBu M).translation ↔ t = tdAnnotTree M s := by
  rw [BottomUpRelabeling.mem_translation]
  constructor
  · rintro ⟨p, _, hd⟩
    have hev := (BottomUpRelabeling.derives_iff_eval (tdLookAheadBu M) s p t).mp hd
    rw [tdLookAheadBu_eval] at hev
    exact (Prod.mk.inj (Option.some.inj hev)).2.symm
  · rintro rfl
    refine ⟨tdProdStates M s, by dsimp [tdLookAheadBu]; exact Finset.mem_univ _, ?_⟩
    exact (BottomUpRelabeling.derives_iff_eval (tdLookAheadBu M) s _ _).mpr (tdLookAheadBu_eval M s)

/-- Deterministic top-down tree transducer selecting one applicable rule at each look-ahead
annotated node (`main.tex:854-862`). -/
noncomputable def tdDetTransducer {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [IsEmpty I] (M : ATT Γ Δ Q I) :
    ATT (tdLookAheadAlphabet Γ Q) Δ Q I where
  init := M.init
  synthRules x q := by
    classical
    let appl := (M.synthRules x.1 q).filter fun ξ ↦
      ∀ (q' : Q) (i : Fin (Γ.rank x.1)), RhsVar.synth q' i ∈ ξ.leafSet → q' ∈ x.2 i
    exact if h : appl.Nonempty then {h.choose} else ∅
  inhRules _ b := IsEmpty.elim ‹IsEmpty I› b
  rootRules b := IsEmpty.elim ‹IsEmpty I› b

private theorem tdDetTransducer_isDeterministic {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [IsEmpty I] (M : ATT Γ Δ Q I) :
    (tdDetTransducer M).IsDeterministic := by
  classical
  rw [ATT.isDeterministic_iff]
  refine ⟨fun x q ↦ ?_, fun _ b ↦ IsEmpty.elim ‹IsEmpty I› b, fun b ↦ IsEmpty.elim ‹IsEmpty I› b⟩
  dsimp only [tdDetTransducer]
  split_ifs <;> simp

private theorem tdDetTransducer_derivesN_sound {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [IsEmpty I] (M : ATT Γ Δ Q I) (s : RankedTree Γ)
    {n : ℕ} {t : LeafTree Δ (AttrInst Q I)} {g : RankedTree Δ}
    (hd : (tdDetTransducer M).DerivesN (tdAnnotTree M s) n t g) :
    M.DerivesN s n t g := by
  classical
  induction hd with
  | node _ ih => exact ATT.DerivesN.node ih
  | @leaf m α rhs g hrule _ ih =>
    cases hrule with
    | @synth v x q ξ hl hξ =>
      dsimp only [tdDetTransducer] at hξ
      split_ifs at hξ with happ
      · rw [Finset.mem_singleton] at hξ
        subst hξ
        have hmem : happ.choose ∈ M.synthRules x.1 q := (Finset.mem_filter.mp happ.choose_spec).1
        have hl' : s.labelAt v = some x.1 := tdAnnotTree_labelAt_proj M s v x hl
        exact ATT.DerivesN.leaf (ATT.HasRule.synth hl' hmem) ih
      · simp at hξ
    | @inh _ _ b _ _ _ _ => exact IsEmpty.elim ‹IsEmpty I› b
    | @root b _ _ => exact IsEmpty.elim ‹IsEmpty I› b

private theorem tdDetTransducer_derivesN_complete {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [IsEmpty I] (M : ATT Γ Δ Q I) (s : RankedTree Γ) :
    ∀ (v : List ℕ) (sub : RankedTree Γ), s.subtreeAt v = some sub →
      ∀ q ∈ tdProdStates M sub,
        ∃ n g, (tdDetTransducer M).DerivesN (tdAnnotTree M s) n (.leaf (.synth q (1 :: v))) g := by
  classical
  intro v sub hsub
  induction sub generalizing v with
  | node σ ch ih =>
    intro q hq
    have hl : (tdAnnotTree M s).labelAt v = some ⟨σ, fun i ↦ tdProdStates M (ch i)⟩ :=
      tdAnnotTree_labelAt M s v σ ch hsub
    have hchSub : ∀ i : Fin (Γ.rank σ), s.subtreeAt (v ++ [i.val + 1]) = some (ch i) :=
      fun i ↦ RankedTree.subtreeAt_append_child hsub i
    simp only [tdProdStates, stepTdProd, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    let appl := (M.synthRules σ q).filter fun ξ ↦
      ∀ (q' : Q) (i : Fin (Γ.rank σ)), RhsVar.synth q' i ∈ ξ.leafSet → q' ∈ tdProdStates M (ch i)
    have happ : appl.Nonempty := by
      rcases hq with ⟨ξ, hξ, hcond⟩
      exact ⟨ξ, Finset.mem_filter.mpr ⟨hξ, hcond⟩⟩
    have hmem : happ.choose ∈
        (tdDetTransducer M).synthRules ⟨σ, fun i ↦ tdProdStates M (ch i)⟩ q := by
      dsimp only [tdDetTransducer]
      rw [dite_eq_left_of_eq_true (eq_true happ)]
      exact Finset.mem_singleton_self _
    have hcond := (Finset.mem_filter.mp happ.choose_spec).2
    have hL : ∀ β ∈ (instRhs (1 :: v) happ.choose).leafSet,
        ∃ n g, (tdDetTransducer M).DerivesN (tdAnnotTree M s) n (.leaf β) g := by
      intro β hβ
      rcases (mem_leafSet_instRhs (1 :: v) happ.choose β).mp hβ with ⟨x, hx, rfl⟩
      cases x with
      | synth q' i =>
        rw [RhsVar.inst_synth, List.cons_append]
        exact ih i (v ++ [i.val + 1]) (hchSub i) q' (hcond q' i hx)
      | inh b => exact IsEmpty.elim ‹IsEmpty I› b
    rcases exists_derivesN_of_leaves _ hL with ⟨m, g, hm⟩
    exact ⟨m + 1, g, ATT.DerivesN.leaf (ATT.HasRule.synth hl hmem) hm⟩

/-- The deterministic top-down tree transducer with regular look-ahead (`ATTR`) uniformizing a
top-down tree transducer `M` (`\label{engelfriet}`, `main.tex:842-863`). -/
noncomputable def ATT.topDownUniformizer {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [IsEmpty I]
    (M : ATT Γ Δ Q I) : ATTR Γ Δ where
  Mid := tdLookAheadAlphabet Γ Q
  BuState := Finset Q
  Synth := Q
  Inh := I
  bu := tdLookAheadBu M
  att := tdDetTransducer M

theorem ATT.isDeterministic_topDownUniformizer {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [IsEmpty I]
    (M : ATT Γ Δ Q I) : M.topDownUniformizer.IsDeterministic :=
  ATTR.isDeterministic_iff.mpr (tdDetTransducer_isDeterministic M)

theorem ATT.isEmpty_inh_topDownUniformizer {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [IsEmpty I]
    (M : ATT Γ Δ Q I) : IsEmpty M.topDownUniformizer.Inh :=
  ‹IsEmpty I›

theorem ATT.isUniformizer_topDownUniformizer {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [IsEmpty I]
    (M : ATT Γ Δ Q I) : IsUniformizer M.topDownUniformizer.translation M.translation := by
  rw [isUniformizer_iff]
  refine ⟨M.topDownUniformizer.isFunctionalRel_of_isDeterministic
    M.isDeterministic_topDownUniformizer, ?_, ?_⟩
  · intro ⟨s, g⟩ hmem
    rw [ATTR.mem_translation] at hmem
    rcases hmem with ⟨m, hm, hg⟩
    dsimp only [ATT.topDownUniformizer] at m hm hg
    have hm' : m = tdAnnotTree M s := (tdLookAheadBu_mem_translation_iff M s m).mp hm
    subst hm'
    rcases (ATT.mem_translation_iff_exists_derivesN _ _ _).mp hg with ⟨n, hn⟩
    exact (ATT.mem_translation_iff_exists_derivesN _ _ _).mpr
      ⟨n, tdDetTransducer_derivesN_sound M s hn⟩
  · ext s
    simp only [mem_relDom, ATTR.mem_translation, ATT.topDownUniformizer,
      tdLookAheadBu_mem_translation_iff]
    constructor
    · rintro ⟨g, m, rfl, hg⟩
      rcases (ATT.mem_translation_iff_exists_derivesN _ _ _).mp hg with ⟨n, hn⟩
      exact ⟨g, (ATT.mem_translation_iff_exists_derivesN _ _ _).mpr
        ⟨n, tdDetTransducer_derivesN_sound M s hn⟩⟩
    · rintro ⟨g, hg⟩
      have hprod : M.init ∈ tdProdStates M s := by
        rw [mem_tdProdStates_iff_exists_derivesN M s [] s (RankedTree.subtreeAt_nil s) M.init]
        rcases (ATT.mem_translation_iff_exists_derivesN M s g).mp hg with ⟨n, hn⟩
        exact ⟨n, g, hn⟩
      rcases tdDetTransducer_derivesN_complete M s [] s (RankedTree.subtreeAt_nil s)
          M.init hprod with ⟨n, g', hg'⟩
      exact ⟨g', tdAnnotTree M s, rfl,
        (ATT.mem_translation_iff_exists_derivesN _ _ _).mpr ⟨n, hg'⟩⟩

/-- Proposition 3 (`\label{engelfriet}`, `main.tex:842-845`):
For any top-down tree transducer `M` (an $att$ without inherited attributes), there exists a
deterministic top-down tree transducer with regular look-ahead `M'` (a deterministic `ATTR` without
inherited attributes) realizing a uniformizer of $\tau_M$. -/
theorem ATT.exists_topDown_uniformizer {Γ Δ : RankedAlphabet.{u}} {Q I : Type u}
    [Finite Q] [IsEmpty I] (M : ATT Γ Δ Q I) :
    ∃ M' : ATTR Γ Δ,
      M'.IsDeterministic ∧ IsEmpty M'.Inh ∧ IsUniformizer M'.translation M.translation := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite I
  classical
  exact ⟨M.topDownUniformizer, M.isDeterministic_topDownUniformizer,
    M.isEmpty_inh_topDownUniformizer, M.isUniformizer_topDownUniformizer⟩

/-! ### Top-Down Relabeling Uniformization Yields a Regular Look-Around (`main.tex:865-867`) -/

private noncomputable def stepTdRelProd {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] (T : TopDownRelabeling Γ Γ' Q) (σ : Γ.Sym) (ps : Fin (Γ.rank σ) → Finset Q) :
    Finset Q := by
  classical
  exact Finset.univ.filter fun q ↦ ∃ r ∈ T.rules σ q, ∀ i, r.2 i ∈ ps i

private noncomputable def tdRelProdStates {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] (T : TopDownRelabeling Γ Γ' Q) : RankedTree Γ → Finset Q
  | .node σ ch => stepTdRelProd T σ fun i ↦ tdRelProdStates T (ch i)

private noncomputable def tdRelAnnotTree {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) :
    RankedTree Γ → RankedTree (tdLookAheadAlphabet Γ Q)
  | .node σ ch =>
    .node ⟨σ, fun i ↦ tdRelProdStates T (ch i)⟩ fun i ↦ tdRelAnnotTree T (ch i)

private theorem mem_tdRelProdStates_iff {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] (T : TopDownRelabeling Γ Γ' Q) :
    ∀ (s : RankedTree Γ) (q : Q), q ∈ tdRelProdStates T s ↔ ∃ t, T.Derives q s t := by
  classical
  intro s
  induction s with
  | node σ ch ih =>
    intro q
    simp only [tdRelProdStates, stepTdRelProd, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ', qs⟩, hrule, hqs⟩
      have hch : ∀ i, ∃ t, T.Derives (qs i) (ch i) t := fun i ↦ (ih i (qs i)).mp (hqs i)
      choose ch' hch' using hch
      exact ⟨RankedTree.mkNodeCast σ'.1 σ'.2 ch',
        (T.derives_node_iff q σ ch _).mpr ⟨σ', qs, ch', hrule, hch', rfl⟩⟩
    · rintro ⟨t, ht⟩
      rcases (T.derives_node_iff q σ ch t).mp ht with ⟨σ', qs, ch', hrule, hch', rfl⟩
      exact ⟨(σ', qs), hrule, fun i ↦ (ih i (qs i)).mpr ⟨ch' i, hch' i⟩⟩

private noncomputable def tdRelLookAheadBu {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) :
    BottomUpRelabeling Γ (tdLookAheadAlphabet Γ Q) (Finset Q) where
  final := Finset.univ
  transition σ ps := some (stepTdRelProd T σ ps, ⟨⟨σ, ps⟩, rfl⟩)

private theorem tdRelLookAheadBu_eval {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) (s : RankedTree Γ) :
    (tdRelLookAheadBu T).eval s = some (tdRelProdStates T s, tdRelAnnotTree T s) := by
  rw [← BottomUpRelabeling.derives_iff_eval]
  induction s with
  | node σ ch ih =>
    have htr : (tdRelLookAheadBu T).transition σ (fun i ↦ tdRelProdStates T (ch i)) =
        some (tdRelProdStates T (.node σ ch), ⟨⟨σ, fun i ↦ tdRelProdStates T (ch i)⟩, rfl⟩) := rfl
    have hd := BottomUpRelabeling.Derives.node ih htr
    simpa only [tdRelAnnotTree, RankedTree.mkNodeCast_eq, Fin.cast_refl, id_eq] using hd

private theorem tdRelLookAheadBu_mem_translation_iff {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) (s : RankedTree Γ)
    (m : RankedTree (tdLookAheadAlphabet Γ Q)) :
    (s, m) ∈ (tdRelLookAheadBu T).translation ↔ m = tdRelAnnotTree T s := by
  rw [BottomUpRelabeling.mem_translation]
  constructor
  · rintro ⟨p, _, hd⟩
    have hev := (BottomUpRelabeling.derives_iff_eval (tdRelLookAheadBu T) s p m).mp hd
    rw [tdRelLookAheadBu_eval] at hev
    exact (Prod.mk.inj (Option.some.inj hev)).2.symm
  · rintro rfl
    refine ⟨tdRelProdStates T s, by dsimp [tdRelLookAheadBu]; exact Finset.mem_univ _, ?_⟩
    exact (BottomUpRelabeling.derives_iff_eval (tdRelLookAheadBu T) s _ _).mpr
      (tdRelLookAheadBu_eval T s)

private noncomputable def tdRelDet {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) :
    TopDownRelabeling (tdLookAheadAlphabet Γ Q) Γ' Q where
  init := T.init
  rules x q := by
    classical
    let appl := (T.rules x.1 q).filter fun r ↦ ∀ i, r.2 i ∈ x.2 i
    exact if h : appl.Nonempty then {h.choose} else ∅

private theorem tdRelDet_isDeterministic {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) : (tdRelDet T).IsDeterministic := by
  classical
  rw [TopDownRelabeling.isDeterministic_iff]
  intro x q
  dsimp only [tdRelDet]
  split_ifs <;> simp

private theorem tdRelDet_derives_sound {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) :
    ∀ (s : RankedTree Γ) (q : Q) (t : RankedTree Γ'),
      (tdRelDet T).Derives q (tdRelAnnotTree T s) t → T.Derives q s t := by
  classical
  intro s
  induction s with
  | node σ ch ih =>
    intro q t ht
    rw [tdRelAnnotTree, (tdRelDet T).derives_node_iff] at ht
    rcases ht with ⟨σ', qs, ch', hrule, hch', rfl⟩
    dsimp only [tdRelDet] at hrule
    split_ifs at hrule with happ
    · rw [Finset.mem_singleton] at hrule
      have hmem : (σ', qs) ∈ T.rules σ q := by
        rw [hrule]
        exact (Finset.mem_filter.mp happ.choose_spec).1
      exact (T.derives_node_iff q σ ch _).mpr
        ⟨σ', qs, ch', hmem, fun i ↦ ih i (qs i) _ (hch' i), rfl⟩
    · simp at hrule

private theorem tdRelDet_derives_complete {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) :
    ∀ (s : RankedTree Γ) (q : Q), q ∈ tdRelProdStates T s →
      ∃ t, (tdRelDet T).Derives q (tdRelAnnotTree T s) t := by
  classical
  intro s
  induction s with
  | node σ ch ih =>
    intro q hq
    simp only [tdRelProdStates, stepTdRelProd, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    let appl := (T.rules σ q).filter fun r ↦ ∀ i, r.2 i ∈ tdRelProdStates T (ch i)
    have happ : appl.Nonempty := by
      rcases hq with ⟨r, hr, hcond⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨hr, hcond⟩⟩
    have hmem : happ.choose ∈
        (tdRelDet T).rules ⟨σ, fun i ↦ tdRelProdStates T (ch i)⟩ q := by
      dsimp only [tdRelDet]
      rw [dite_eq_left_of_eq_true (eq_true happ)]
      exact Finset.mem_singleton_self _
    have hcond := (Finset.mem_filter.mp happ.choose_spec).2
    have hch : ∀ i, ∃ t, (tdRelDet T).Derives (happ.choose.2 i) (tdRelAnnotTree T (ch i)) t :=
      fun i ↦ ih i (happ.choose.2 i) (hcond i)
    choose ch' hch' using hch
    refine ⟨RankedTree.mkNodeCast happ.choose.1.1 happ.choose.1.2 ch', ?_⟩
    rw [tdRelAnnotTree, (tdRelDet T).derives_node_iff]
    exact ⟨happ.choose.1, happ.choose.2, ch', hmem, hch', rfl⟩

/-- The regular look-around uniformizing any (nondeterministic) top-down relabeling `T`
(`main.tex:865-867`). -/
noncomputable def TopDownRelabeling.uniformizerLookAround {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) : LookAround Γ Γ' where
  Mid := tdLookAheadAlphabet Γ Q
  BuState := Finset Q
  TdState := Q
  bu := tdRelLookAheadBu T
  td := tdRelDet T
  td_det := tdRelDet_isDeterministic T

theorem TopDownRelabeling.isUniformizer_uniformizerLookAround {Γ Γ' : RankedAlphabet.{u}}
    {Q : Type u} [Fintype Q] [DecidableEq Q] (T : TopDownRelabeling Γ Γ' Q) :
    IsUniformizer T.uniformizerLookAround.translation T.translation := by
  rw [isUniformizer_iff]
  refine ⟨T.uniformizerLookAround.isFunctionalRel_translation, ?_, ?_⟩
  · intro ⟨s, t⟩ hmem
    rw [LookAround.mem_translation] at hmem
    rcases hmem with ⟨m, hm, ht⟩
    dsimp only [TopDownRelabeling.uniformizerLookAround] at m hm ht
    have hm' : m = tdRelAnnotTree T s := (tdRelLookAheadBu_mem_translation_iff T s m).mp hm
    subst hm'
    exact TopDownRelabeling.mem_translation.mpr
      (tdRelDet_derives_sound T s T.init t (TopDownRelabeling.mem_translation.mp ht))
  · ext s
    simp only [mem_relDom, LookAround.mem_translation, TopDownRelabeling.uniformizerLookAround,
      tdRelLookAheadBu_mem_translation_iff, TopDownRelabeling.mem_translation]
    constructor
    · rintro ⟨t, m, rfl, ht⟩
      exact ⟨t, tdRelDet_derives_sound T s T.init t ht⟩
    · rintro ⟨t, ht⟩
      have hprod : T.init ∈ tdRelProdStates T s :=
        (mem_tdRelProdStates_iff T s T.init).mpr ⟨t, ht⟩
      rcases tdRelDet_derives_complete T s T.init hprod with ⟨t', ht'⟩
      exact ⟨t', tdRelAnnotTree T s, rfl, ht'⟩

/-- Existential form of top-down relabeling uniformization (`main.tex:865-867`): every
nondeterministic top-down relabeling has a regular look-around uniformizer. -/
theorem TopDownRelabeling.exists_uniformizer_lookAround {Γ Γ' : RankedAlphabet.{u}} {Q : Type u}
    [Finite Q] (T : TopDownRelabeling Γ Γ' Q) :
    ∃ U : LookAround Γ Γ', IsUniformizer U.translation T.translation := by
  have := Fintype.ofFinite Q
  classical
  exact ⟨T.uniformizerLookAround, T.isUniformizer_uniformizerLookAround⟩

end Papers.arxiv_2406_06141
