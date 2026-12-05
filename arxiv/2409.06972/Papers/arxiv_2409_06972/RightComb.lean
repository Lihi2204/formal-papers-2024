module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Havel, Zbyněk Křivka, Alexander
   Meduna, "How to Demonstrate Metalinearness and Regularity by Tree-Restricted General
   Grammars", arXiv:2409.06972, https://arxiv.org/abs/2409.06972, DOI:
   https://doi.org/10.4204/EPTCS.407.7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06972.RegularSimulation

/-!
# Right-Comb Slow-Branching Conversion for `k`-Linear Grammars

This module converts any linear grammar `G_lin` paired with a finite set `starts` of non-empty
starting nonterminal tuples into a context-free, linear core grammar `rightCombGrammar G_lin starts`
(preserving `IsPropagating`) such that:

* `ctxPairs_eq_nil_of_isContextFree` & `ctxConditions_of_ctxPairs_nil`: context-free derivation
  trees have `ctxPairs = []` and trivially satisfy Conditions (1) and (2) with bound `u = 0`.
* `mem_rightCombGrammar_language_iff`: exact language characterization of
  `rightCombGrammar G_lin starts`.
* `rightCombGrammar_tree_properties`: every terminal derivation tree of
  `rightCombGrammar G_lin starts` is slow-branching (`IsSlowBranching`) with `ctxPairs = []` and
  branching degree `ws.length - 1` for some `ws ∈ starts`.
-/

public section

namespace Papers.arxiv_2409_06972

universe u v

variable {T : Type u}

/-! ### Context-free derivation trees have no context-dependent node pairs -/

/-- Every derivation tree of a context-free general grammar has `ctxPairs = []`. -/
theorem ctxPairs_eq_nil_of_isContextFree {N : Type v} {G : GeneralGrammar T N}
    (hcf : G.IsContextFree) {X : Symbol T N} {d : DerivationTree T N}
    (hd : IsDerivationTree G X d) : d.ctxPairs = [] := by
  induction hd with
  | single => rfl
  | cfStep _ _ _ _ _ _ _ _ _ ih => exact ih
  | csStep _ r hr _ _ _ _ hl _ _ _ _ _ _ =>
    rcases GeneralRule.isContextFree_iff.mp ((GeneralGrammar.isContextFree_iff.mp hcf) r hr)
      with ⟨A, hA⟩
    have := congrArg List.length (hl.symm.trans hA)
    simp at this

/-- A derivation tree with `ctxPairs = []` trivially satisfies `CtxBoundOnNeighboring u` and
`CtxOnlyOnNeighboring`. -/
theorem ctxConditions_of_ctxPairs_nil {N : Type v} {d : DerivationTree T N}
    (h : d.ctxPairs = []) (u : ℕ) :
    d.CtxBoundOnNeighboring u ∧ d.CtxOnlyOnNeighboring := by
  constructor
  · rw [DerivationTree.ctxBoundOnNeighboring_iff]
    intro α β _
    simp [h]
  · rw [DerivationTree.ctxOnlyOnNeighboring_iff]
    intro p hp
    simp [h] at hp

/-! ### Right-comb linear core grammar -/

/-- Nonterminal alphabet of the right-comb linear core grammar:
* `none` is the fresh start symbol,
* `some (.inl A)` represents a linear-phase nonterminal `A`,
* `some (.inr tail)` represents a right-comb suffix of length `≥ 2`. -/
abbrev CombNT (N : Type v) := Option (N ⊕ List N)

/-- Map a non-empty list of linear nonterminals to its right-comb symbol: singletons map directly
to `some (.inl A)`, while lists of length `≥ 2` map to `some (.inr tail)`. -/
def combSym {N : Type v} : List N → CombNT N
  | [A] => some (Sum.inl A)
  | A :: B :: rest => some (Sum.inr (A :: B :: rest))
  | [] => none

/-- All suffixes of lists in `starts` (built classically without requiring `[DecidableEq N]`). -/
noncomputable def combSuffixes {N : Type v} (starts : Finset (List N)) : Finset (List N) := by
  classical
  exact starts.biUnion listSuffixes

theorem mem_combSuffixes_of_mem {N : Type v} {starts : Finset (List N)} {ws : List N}
    (h : ws ∈ starts) : ws ∈ combSuffixes starts := by
  classical
  exact Finset.mem_biUnion.mpr ⟨ws, h, self_mem_listSuffixes ws⟩

theorem tail_mem_combSuffixes {N : Type v} {starts : Finset (List N)} {A : N} {rest : List N}
    (h : A :: rest ∈ combSuffixes starts) : rest ∈ combSuffixes starts := by
  classical
  rcases Finset.mem_biUnion.mp h with ⟨W, hW, hsuf⟩
  exact Finset.mem_biUnion.mpr ⟨W, hW, tail_mem_listSuffixes hsuf⟩

/-- Right-comb linear core grammar built from a linear grammar `G_lin` and a finite set `starts`
of non-empty starting nonterminal tuples. -/
noncomputable def rightCombGrammar {N : Type v} (G_lin : GeneralGrammar T N)
    (starts : Finset (List N)) : GeneralGrammar T (CombNT N) := by
  classical
  let sufs : Finset (List N) := combSuffixes starts
  let linR : Finset (GeneralRule T (CombNT N)) :=
    G_lin.rules.image (GeneralRule.mapNT fun A => some (Sum.inl A))
  let startR : Finset (GeneralRule T (CombNT N)) :=
    starts.biUnion fun ws =>
      match ws with
      | [] => ∅
      | [A] =>
        {⟨[.nonterminal none], [.nonterminal (some (Sum.inl A))], ⟨none, List.mem_cons_self⟩⟩}
      | A :: B :: rest =>
        {⟨[.nonterminal none],
          [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: rest))],
          ⟨none, List.mem_cons_self⟩⟩}
  let sufR : Finset (GeneralRule T (CombNT N)) :=
    sufs.biUnion fun tail =>
      match tail with
      | A :: B :: rest =>
        {⟨[.nonterminal (some (Sum.inr (A :: B :: rest)))],
          [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: rest))],
          ⟨some (Sum.inr (A :: B :: rest)), List.mem_cons_self⟩⟩}
      | _ => ∅
  exact
    { initial := none
      rules := linR ∪ startR ∪ sufR }

theorem rightCombGrammar_initial {N : Type v} (G_lin : GeneralGrammar T N)
    (starts : Finset (List N)) :
    (rightCombGrammar G_lin starts).initial = none := by
  classical
  rfl

private theorem mem_rightCombGrammar_rules_iff {N : Type v} {G_lin : GeneralGrammar T N}
    {starts : Finset (List N)} {r : GeneralRule T (CombNT N)} :
    r ∈ (rightCombGrammar G_lin starts).rules ↔
      (∃ r₀ ∈ G_lin.rules, r = r₀.mapNT fun A => some (Sum.inl A)) ∨
      (∃ A : N, [A] ∈ starts ∧
        r.lhs = [.nonterminal none] ∧ r.rhs = [.nonterminal (some (Sum.inl A))]) ∨
      (∃ (A B : N) (rest : List N), A :: B :: rest ∈ starts ∧
        r.lhs = [.nonterminal none] ∧
        r.rhs = [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: rest))]) ∨
      (∃ (A B : N) (rest : List N), A :: B :: rest ∈ combSuffixes starts ∧
        r.lhs = [.nonterminal (some (Sum.inr (A :: B :: rest)))] ∧
        r.rhs = [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: rest))]) := by
  classical
  unfold rightCombGrammar
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ((⟨r₀, hr₀, rfl⟩ | ⟨ws, hws, hr⟩) | ⟨tail, htail, hr⟩)
    · exact Or.inl ⟨r₀, hr₀, rfl⟩
    · cases ws with
      | nil => simp at hr
      | cons A rest =>
        cases rest with
        | nil =>
          simp only [Finset.mem_singleton] at hr; subst hr
          exact Or.inr (Or.inl ⟨A, hws, rfl, rfl⟩)
        | cons B tail =>
          simp only [Finset.mem_singleton] at hr; subst hr
          exact Or.inr (Or.inr (Or.inl ⟨A, B, tail, hws, rfl, rfl⟩))
    · cases tail with
      | nil => simp at hr
      | cons A rest =>
        cases rest with
        | nil => simp at hr
        | cons B bs =>
          simp only [Finset.mem_singleton] at hr; subst hr
          exact Or.inr (Or.inr (Or.inr ⟨A, B, bs, htail, rfl, rfl⟩))
  · rintro (⟨r₀, hr₀, rfl⟩ | ⟨A, hws, hl, hrhs⟩ | ⟨A, B, rest, hws, hl, hrhs⟩ |
      ⟨A, B, rest, htail, hl, hrhs⟩)
    · exact Or.inl (Or.inl ⟨r₀, hr₀, rfl⟩)
    · left; right
      refine ⟨[A], hws, ?_⟩
      simp only [Finset.mem_singleton]
      ext1 <;> simp [hl, hrhs]
    · left; right
      refine ⟨A :: B :: rest, hws, ?_⟩
      simp only [Finset.mem_singleton]
      ext1 <;> simp [hl, hrhs]
    · right
      refine ⟨A :: B :: rest, htail, ?_⟩
      simp only [Finset.mem_singleton]
      ext1 <;> simp [hl, hrhs]

theorem rightCombGrammar_isContextFree_and_linearCore {N : Type v}
    {G_lin : GeneralGrammar T N} (hlin : G_lin.IsLinear) (starts : Finset (List N)) :
    (rightCombGrammar G_lin starts).IsContextFree ∧
      (rightCombGrammar G_lin starts).IsLinearCore := by
  constructor
  · rw [GeneralGrammar.isContextFree_iff]
    intro r hr
    rcases mem_rightCombGrammar_rules_iff.mp hr with
      ⟨r₀, hr₀, rfl⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩
    · rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff.mp hlin) r₀ hr₀) with
        ⟨A, _, _, _, hl₀, _⟩
      exact GeneralRule.isContextFree_iff.mpr ⟨some (Sum.inl A), by simp [hl₀]⟩
    · exact GeneralRule.isContextFree_iff.mpr ⟨none, hl⟩
    · exact GeneralRule.isContextFree_iff.mpr ⟨none, hl⟩
    · exact GeneralRule.isContextFree_iff.mpr ⟨_, hl⟩
  · rw [GeneralGrammar.isLinearCore_iff]
    intro r hr
    rcases mem_rightCombGrammar_rules_iff.mp hr with
      ⟨r₀, hr₀, rfl⟩ | ⟨A, _, hl, hrhs⟩ | ⟨A, B, rest, _, hl, hrhs⟩ |
      ⟨A, B, rest, _, hl, hrhs⟩
    · rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff.mp hlin) r₀ hr₀) with
        ⟨A, x, y, E, hl₀, hrhs₀⟩
      refine GeneralRule.isLinearCore_iff.mpr (Or.inr (Or.inr
        (GeneralRule.isLinearRule_iff.mpr
          ⟨some (Sum.inl A), x, y, E.map (fun B => some (Sum.inl B)), by simp [hl₀], ?_⟩)))
      cases E <;> simp [hrhs₀, List.map_append, List.map_map, Function.comp_def]
    · exact GeneralRule.isLinearCore_iff.mpr (Or.inr (Or.inr
        (GeneralRule.isLinearRule_iff.mpr
          ⟨none, [], [], some (some (Sum.inl A)), hl, by simpa using hrhs⟩)))
    · exact GeneralRule.isLinearCore_iff.mpr (Or.inr (Or.inl
        (GeneralRule.isBranching_iff.mpr
          ⟨none, some (Sum.inl A), combSym (B :: rest), hl, hrhs⟩)))
    · exact GeneralRule.isLinearCore_iff.mpr (Or.inr (Or.inl
        (GeneralRule.isBranching_iff.mpr
          ⟨some (Sum.inr (A :: B :: rest)), some (Sum.inl A), combSym (B :: rest), hl, hrhs⟩)))

theorem rightCombGrammar_isPropagating {N : Type v}
    {G_lin : GeneralGrammar T N} (hprop : G_lin.IsPropagating) (starts : Finset (List N)) :
    (rightCombGrammar G_lin starts).IsPropagating := by
  rw [GeneralGrammar.isPropagating_iff]
  intro r hr
  rcases mem_rightCombGrammar_rules_iff.mp hr with
    ⟨r₀, hr₀, rfl⟩ | ⟨_, _, _, hrhs⟩ | ⟨_, _, _, _, _, hrhs⟩ | ⟨_, _, _, _, _, hrhs⟩
  · have hne :=
      GeneralRule.isPropagating_iff.mp ((GeneralGrammar.isPropagating_iff.mp hprop) r₀ hr₀)
    exact GeneralRule.isPropagating_iff.mpr (by simp [hne])
  · exact GeneralRule.isPropagating_iff.mpr (by simp [hrhs])
  · exact GeneralRule.isPropagating_iff.mpr (by simp [hrhs])
  · exact GeneralRule.isPropagating_iff.mpr (by simp [hrhs])

theorem mem_rightCombGrammar_language_iff {N : Type v}
    {G_lin : GeneralGrammar T N} (hlin : G_lin.IsLinear) (starts : Finset (List N))
    (hpos : ∀ ws ∈ starts, 1 ≤ ws.length) (w : List T) :
    w ∈ (rightCombGrammar G_lin starts).language ↔
      ∃ ws ∈ starts, G_lin.Derives (ws.map Symbol.nonterminal) (w.map Symbol.terminal) := by
  classical
  have hcf := (rightCombGrammar_isContextFree_and_linearCore hlin starts).1
  have hcf_lin : G_lin.IsContextFree := by
    rw [GeneralGrammar.isContextFree_iff]
    intro r hr
    rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff.mp hlin) r hr) with
      ⟨A, _, _, _, hl, _⟩
    exact GeneralRule.isContextFree_iff.mpr ⟨A, hl⟩
  constructor
  · intro hw
    let P : CombNT N → List T → Prop
      | none, x => ∃ ws ∈ starts, G_lin.Derives (ws.map Symbol.nonterminal) (x.map Symbol.terminal)
      | some (Sum.inl A), x => G_lin.Derives [.nonterminal A] (x.map Symbol.terminal)
      | some (Sum.inr tail), x =>
        G_lin.Derives (tail.map Symbol.nonterminal) (x.map Symbol.terminal)
    have hP : ∀ q x,
        (rightCombGrammar G_lin starts).Derives [.nonterminal q] (x.map Symbol.terminal) →
        P q x := by
      refine cf_derives_terminal_ind (rightCombGrammar G_lin starts) hcf P ?_
      intro r hr q hl subs hlen hmatch
      rcases mem_rightCombGrammar_rules_iff.mp hr with
        ⟨r₀, hr₀, rfl⟩ | ⟨A, hws, hrl, hrr⟩ | ⟨A, B, rest, hws, hrl, hrr⟩ |
        ⟨A, B, rest, _, hrl, hrr⟩
      · rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff.mp hlin) r₀ hr₀) with
          ⟨A, x, y, E, hl₀, hrhs₀⟩
        have hq : q = some (Sum.inl A) := by
          have : ([.nonterminal q] : List (Symbol T (CombNT N))) =
              [.nonterminal (some (Sum.inl A))] := by rw [← hl]; simp [hl₀]
          exact Symbol.nonterminal.inj (List.cons.inj this).1
        subst hq
        cases E with
        | none =>
          simp only [Option.map_none, Option.toList_none, List.append_nil] at hrhs₀
          have hrhs' : (r₀.mapNT fun B => (some (Sum.inl B) : CombNT N)).rhs =
              (x ++ y).map Symbol.terminal := by
            simp [hrhs₀, List.map_append, List.map_map, Function.comp_def]
          dsimp only [P]
          rw [subs_flatten_terminals (P := P) hrhs' hlen hmatch]
          exact (GeneralGrammar.Derives.refl _ _).tail (GeneralGrammar.produces_iff.mpr
            ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr
              ⟨[], [], by simp [hl₀], by simp [hrhs₀, List.map_append]⟩⟩)
        | some B =>
          simp only [Option.map_some, Option.toList_some] at hrhs₀
          have hrhs' : (r₀.mapNT fun C => (some (Sum.inl C) : CombNT N)).rhs =
              x.map Symbol.terminal ++ [.nonterminal (some (Sum.inl B))] ++
                y.map Symbol.terminal := by
            simp [hrhs₀, List.map_append, List.map_map, Function.comp_def]
          rcases subs_flatten_linear (P := P) hrhs' hlen hmatch with ⟨wB, hflat, hPB⟩
          dsimp only [P] at hPB ⊢
          rw [hflat, List.map_append, List.map_append]
          have hprod : G_lin.Produces [.nonterminal A]
              (x.map Symbol.terminal ++ [.nonterminal B] ++ y.map Symbol.terminal) :=
            GeneralGrammar.produces_iff.mpr
              ⟨r₀, hr₀, GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [hl₀], by simp [hrhs₀]⟩⟩
          exact hprod.head
            ((hPB.append_left (x.map Symbol.terminal)).append_right (y.map Symbol.terminal))
      · have hq : q = none := Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
        subst hq
        have hlen1 : subs.length = 1 := by rw [hlen, hrr]; rfl
        rcases List.length_eq_one_iff.mp hlen1 with ⟨wA, rfl⟩
        have hA : G_lin.Derives [.nonterminal A] (wA.map Symbol.terminal) := by
          have hm := hmatch 0 (by rw [hrr]; simp)
          simpa [hrr, P] using hm
        exact ⟨[A], hws, by simpa using hA⟩
      · have hq : q = none := Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
        subst hq
        have hlen2 : subs.length = 2 := by rw [hlen, hrr]; rfl
        rcases List.length_eq_two.mp hlen2 with ⟨wA, wR, rfl⟩
        have hA : G_lin.Derives [.nonterminal A] (wA.map Symbol.terminal) := by
          have hm := hmatch 0 (by rw [hrr]; simp)
          simpa [hrr, P] using hm
        have hR : G_lin.Derives ((B :: rest).map Symbol.nonterminal) (wR.map Symbol.terminal) := by
          have hm := hmatch 1 (by rw [hrr]; simp)
          cases rest with
          | nil => simpa [hrr, combSym, P] using hm
          | cons C cs => simpa [hrr, combSym, P] using hm
        refine ⟨A :: B :: rest, hws, ?_⟩
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
        exact hA.append hR
      · have hq : q = some (Sum.inr (A :: B :: rest)) :=
          Symbol.nonterminal.inj (List.cons.inj (hl.symm.trans hrl)).1
        subst hq
        have hlen2 : subs.length = 2 := by rw [hlen, hrr]; rfl
        rcases List.length_eq_two.mp hlen2 with ⟨wA, wR, rfl⟩
        have hA : G_lin.Derives [.nonterminal A] (wA.map Symbol.terminal) := by
          have hm := hmatch 0 (by rw [hrr]; simp)
          simpa [hrr, P] using hm
        have hR : G_lin.Derives ((B :: rest).map Symbol.nonterminal) (wR.map Symbol.terminal) := by
          have hm := hmatch 1 (by rw [hrr]; simp)
          cases rest with
          | nil => simpa [hrr, combSym, P] using hm
          | cons C cs => simpa [hrr, combSym, P] using hm
        dsimp only [P]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
        exact hA.append hR
    have hw' : (rightCombGrammar G_lin starts).Derives [.nonterminal none]
        (w.map Symbol.terminal) := by
      rw [← rightCombGrammar_initial G_lin starts]
      exact (GeneralGrammar.mem_language_iff _ w).mp hw
    exact hP none w hw'
  · rintro ⟨ws, hws, hder⟩
    have hlift : ∀ {U V : List (Symbol T N)}, G_lin.Derives U V →
        (rightCombGrammar G_lin starts).Derives
          (U.map (mapSymbolNT fun A => some (Sum.inl A)))
          (V.map (mapSymbolNT fun A => some (Sum.inl A))) := by
      intro U V h
      have h' := GeneralGrammar.derives_iff.mp h
      clear h
      induction h' with
      | refl => exact .refl _ _
      | tail _ hst ih =>
        rcases GeneralGrammar.produces_iff.mp hst with ⟨r, hr, hrw⟩
        exact ih.tail (GeneralGrammar.produces_iff.mpr
          ⟨r.mapNT fun A => some (Sum.inl A),
            mem_rightCombGrammar_rules_iff.mpr (Or.inl ⟨r, hr, rfl⟩), hrw.mapNT _⟩)
    have htail_der : ∀ (tail : List N), tail ∈ combSuffixes starts → 1 ≤ tail.length →
        ∀ x : List T, G_lin.Derives (tail.map Symbol.nonterminal) (x.map Symbol.terminal) →
        (rightCombGrammar G_lin starts).Derives
          [.nonterminal (combSym tail)] (x.map Symbol.terminal) := by
      intro tail
      induction tail with
      | nil => intro _ h; simp at h
      | cons A rest ih =>
        intro hmem _ x hderx
        cases rest with
        | nil =>
          simpa [combSym, List.map_map, Function.comp_def, mapSymbolNT_nonterminal,
            mapSymbolNT_terminal] using hlift hderx
        | cons B bs =>
          rcases (cf_derives_list_nt_iff hcf_lin (A :: B :: bs) x).mp hderx with
            ⟨xs, hlen, rfl, hall⟩
          cases xs with
          | nil => simp at hlen
          | cons xA xs' =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            have hA : (rightCombGrammar G_lin starts).Derives [.nonterminal (some (Sum.inl A))]
                (xA.map Symbol.terminal) := by
              have h0 := hall 0 (Nat.zero_lt_succ _)
              simpa [List.map_map, Function.comp_def, mapSymbolNT_nonterminal,
                mapSymbolNT_terminal] using hlift h0
            have hBbs_mem : B :: bs ∈ combSuffixes starts := tail_mem_combSuffixes hmem
            have hR_lin : G_lin.Derives ((B :: bs).map Symbol.nonterminal)
                (xs'.flatten.map Symbol.terminal) :=
              (cf_derives_list_nt_iff hcf_lin (B :: bs) xs'.flatten).mpr
                ⟨xs', hlen, rfl, fun j hj => by simpa using hall (j + 1) (Nat.succ_lt_succ hj)⟩
            have hR := ih hBbs_mem (by simp) xs'.flatten hR_lin
            have hstep : (rightCombGrammar G_lin starts).Produces
                [.nonterminal (combSym (A :: B :: bs))]
                [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: bs))] :=
              GeneralGrammar.produces_iff.mpr
                ⟨⟨[.nonterminal (some (Sum.inr (A :: B :: bs)))],
                  [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: bs))],
                  ⟨_, List.mem_cons_self⟩⟩,
                 mem_rightCombGrammar_rules_iff.mpr (Or.inr (Or.inr (Or.inr
                   ⟨A, B, bs, hmem, rfl, rfl⟩))),
                 GeneralRule.rewrites_iff.mpr ⟨[], [], by simp [combSym], by simp⟩⟩
            simp only [List.flatten_cons, List.map_append]
            exact hstep.head (by simpa using hA.append hR)
    rw [GeneralGrammar.mem_language_iff, rightCombGrammar_initial]
    cases ws with
    | nil => have := hpos [] hws; simp at this
    | cons A rest =>
      cases rest with
      | nil =>
        have hstep : (rightCombGrammar G_lin starts).Produces [.nonterminal none]
            [.nonterminal (some (Sum.inl A))] :=
          GeneralGrammar.produces_iff.mpr
            ⟨⟨[.nonterminal none], [.nonterminal (some (Sum.inl A))], ⟨none, List.mem_cons_self⟩⟩,
             mem_rightCombGrammar_rules_iff.mpr (Or.inr (Or.inl ⟨A, hws, rfl, rfl⟩)),
             GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
        exact hstep.head (by
          simpa [List.map_map, Function.comp_def, mapSymbolNT_nonterminal,
            mapSymbolNT_terminal] using hlift hder)
      | cons B bs =>
        rcases (cf_derives_list_nt_iff hcf_lin (A :: B :: bs) w).mp hder with
          ⟨xs, hlen, rfl, hall⟩
        cases xs with
        | nil => simp at hlen
        | cons xA xs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hA : (rightCombGrammar G_lin starts).Derives [.nonterminal (some (Sum.inl A))]
              (xA.map Symbol.terminal) := by
            have h0 := hall 0 (Nat.zero_lt_succ _)
            simpa [List.map_map, Function.comp_def, mapSymbolNT_nonterminal,
              mapSymbolNT_terminal] using hlift h0
          have hBbs_mem : B :: bs ∈ combSuffixes starts :=
            tail_mem_combSuffixes (mem_combSuffixes_of_mem hws)
          have hR_lin : G_lin.Derives ((B :: bs).map Symbol.nonterminal)
              (xs'.flatten.map Symbol.terminal) :=
            (cf_derives_list_nt_iff hcf_lin (B :: bs) xs'.flatten).mpr
              ⟨xs', hlen, rfl, fun j hj => by simpa using hall (j + 1) (Nat.succ_lt_succ hj)⟩
          have hR := htail_der (B :: bs) hBbs_mem (by simp) xs'.flatten hR_lin
          have hstep : (rightCombGrammar G_lin starts).Produces [.nonterminal none]
              [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: bs))] :=
            GeneralGrammar.produces_iff.mpr
              ⟨⟨[.nonterminal none],
                [.nonterminal (some (Sum.inl A)), .nonterminal (combSym (B :: bs))],
                ⟨none, List.mem_cons_self⟩⟩,
               mem_rightCombGrammar_rules_iff.mpr (Or.inr (Or.inr (Or.inl
                 ⟨A, B, bs, hws, rfl, rfl⟩))),
               GeneralRule.rewrites_iff.mpr ⟨[], [], by simp, by simp⟩⟩
          simp only [List.flatten_cons, List.map_append]
          exact hstep.head (by simpa using hA.append hR)

/-- Any labeled ordered tree whose branching nonterminal nodes are precisely the right-spine
prefixes `List.replicate j 1` for `j < m` is slow-branching of exact degree `m`. -/
theorem isSlowBranchingOfDegree_of_rightSpine {N : Type v}
    {t : LabeledOrderedTree (Option (Symbol T N))} {m : ℕ}
    (hall_br : ∀ b, t.IsBranchingNonterminal b → ∃ j < m, b = List.replicate j 1)
    (hmk_br : ∀ j < m, t.IsBranchingNonterminal (List.replicate j 1)) :
    t.IsSlowBranchingOfDegree m := by
  rw [LabeledOrderedTree.isSlowBranchingOfDegree_iff, LabeledOrderedTree.isSlowBranching_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [LabeledOrderedTree.isAltSlowBranching_iff]
    intro α β hnb
    rcases (LabeledOrderedTree.isNonterminalNeighboringPaths_iff _ _ _).mp hnb with
      ⟨hPα, hPβ, hlenα, hlenβ, ⟨hα1, hβ1, h0eq, hsib⟩, _, hβ_mid, _, hβ_last⟩
    have hpath_pre : ∀ (γ : List TreeAddr), t.IsPath γ →
        ∀ (i j : ℕ) (hi : i ≤ j) (hj : j < γ.length), γ[i] <+: γ[j] := by
      intro γ hP i j hij hj
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact List.prefix_rfl
      | succ k ih =>
        by_cases hik : i = k + 1
        · subst hik; exact List.prefix_rfl
        · have hpar := ((LabeledOrderedTree.isPath_iff _ _).mp hP).2.2 k hj
          rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar with ⟨_, c, hc⟩
          exact (ih (by omega) (by omega)).trans ⟨[c], hc.symm⟩
    have hsub2 : ∀ v ∈ t.branchingNodes.filter (fun v => decide (v ∈ α ∨ v ∈ β)),
        v = α[0] ∨ v = β[1] := by
      intro v hv
      rcases List.mem_filter.mp hv with ⟨hv_br_m, hv_ab⟩
      have hv_br := (LabeledOrderedTree.mem_branchingNodes_iff _ _).mp hv_br_m
      rcases hall_br v hv_br with ⟨jv, hjv, rfl⟩
      have h0_pre_v : α[0] <+: List.replicate jv 1 := by
        rcases of_decide_eq_true hv_ab with hαm | hβm
        · rcases List.mem_iff_getElem.mp hαm with ⟨i, hi, hget⟩
          exact hget ▸ hpath_pre α hPα 0 i (Nat.zero_le i) hi
        · rcases List.mem_iff_getElem.mp hβm with ⟨i, hi, hget⟩
          exact h0eq ▸ hget ▸ hpath_pre β hPβ 0 i (Nat.zero_le i) hi
      have h0_rep : ∃ j₀ ≤ jv, α[0] = List.replicate j₀ 1 := by
        rcases h0_pre_v with ⟨suf, hsuf⟩
        refine ⟨α[0].length, by have := congrArg List.length hsuf; simp at this; omega, ?_⟩
        have htake := congrArg (List.take α[0].length) hsuf
        rw [List.take_left, List.take_replicate,
          Nat.min_eq_left (by have := congrArg List.length hsuf; simp at this; omega)] at htake
        exact htake
      rcases h0_rep with ⟨j₀, hj₀, hα0_eq⟩
      have hα0_br : t.IsBranchingNonterminal α[0] := hα0_eq ▸ hmk_br j₀ (by omega)
      have hdeg0 : t.outDegree α[0] = 2 :=
        ((LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hα0_br).2.1
      rcases (LabeledOrderedTree.isDirectLeftSibling_iff _ _ _).mp hsib with
        ⟨hα1_nd, hβ1_nd, p, k, hp1, hp2⟩
      have hpar_α : t.IsParentOf α[0] α[1] :=
        ((LabeledOrderedTree.isPath_iff _ _).mp hPα).2.2 0 hα1
      rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar_α with ⟨_, c₀, hc₀⟩
      have hp_eq : p = α[0] := by
        have := hc₀.symm.trans hp1
        exact (List.append_inj_left' this rfl).symm
      subst hp_eq
      have hklt : k + 1 < 2 := hdeg0 ▸ lt_outDegree_of_isNode_child (hp2 ▸ hβ1_nd)
      have hk0 : k = 0 := by omega
      subst hk0
      have hno_zero_pre : ∀ (u : TreeAddr), ¬ (u ++ [0] <+: List.replicate jv 1) := by
        intro u ⟨suf, hsuf⟩
        have hmem : 0 ∈ List.replicate jv 1 := by rw [← hsuf]; simp
        have := List.eq_of_mem_replicate hmem
        omega
      rcases of_decide_eq_true hv_ab with hαm | hβm
      · rcases List.mem_iff_getElem.mp hαm with ⟨i, hi, hget⟩
        cases i with
        | zero => exact Or.inl hget.symm
        | succ i' =>
          exfalso
          have hpre1 : α[1] <+: List.replicate jv 1 :=
            hget ▸ hpath_pre α hPα 1 (i' + 1) (Nat.succ_le_succ (Nat.zero_le _)) hi
          rw [hp1] at hpre1
          exact hno_zero_pre α[0] hpre1
      · rcases List.mem_iff_getElem.mp hβm with ⟨i, hi, hget⟩
        cases i with
        | zero => exact Or.inl (hget.symm.trans h0eq.symm)
        | succ i' =>
          cases i' with
          | zero => exact Or.inr hget.symm
          | succ i'' =>
            exfalso
            have hβ2_lt : 2 < β.length := by omega
            have hpre2 : β[2] <+: List.replicate jv 1 :=
              hget ▸ hpath_pre β hPβ 2 (i'' + 2) (by omega) hi
            have hβ1_par : t.IsParentOf β[1] β[2] :=
              ((LabeledOrderedTree.isPath_iff _ _).mp hPβ).2.2 1 hβ2_lt
            rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hβ1_par with ⟨hβ2_nd, c₂, hc₂⟩
            have hβ1_eq : β[1] = List.replicate (j₀ + 1) 1 := by
              rw [hp2, hα0_eq, List.replicate_succ']
            have hβ1_len : j₀ + 1 < jv := by
              have hlen_le := hpre2.length_le
              rw [hc₂, hβ1_eq] at hlen_le
              simp at hlen_le; omega
            have hβ1_br : t.IsBranchingNonterminal β[1] :=
              hβ1_eq ▸ hmk_br (j₀ + 1) (by omega)
            rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hβ1_br with
              ⟨_, hdeg1, hnt0, hnt1⟩
            have hc₂_lt : c₂ < 2 := hdeg1 ▸ lt_outDegree_of_isNode_child (hc₂ ▸ hβ2_nd)
            have hc₂_01 : c₂ = 0 ∨ c₂ = 1 := by omega
            rcases hc₂_01 with rfl | rfl
            · exact hno_zero_pre β[1] (hc₂ ▸ hpre2)
            · have hlsib : t.IsLeftSibling (β[1] ++ [0]) β[2] :=
                (LabeledOrderedTree.isLeftSibling_iff _ _ _).mpr
                  ⟨LabeledOrderedTree.isNode_of_isNonterminalNode hnt0, hβ2_nd,
                    β[1], 0, 1, Nat.zero_lt_one, rfl, hc₂⟩
              have hterm0 : t.IsTerminalNode (β[1] ++ [0]) := by
                by_cases hmid : 2 + 1 < β.length
                · exact (hβ_mid 2 le_rfl hmid).2 (β[1] ++ [0]) hlsib
                · have hβ_eq : β[β.length - 1]'(by omega) = β[2] := by congr 1; omega
                  have hβ2_nt : t.IsNonterminalNode β[2] := hc₂ ▸ hnt1
                  have hnot_t : ¬ t.IsTerminalNode (β[β.length - 1]'(by omega)) := by
                    rw [hβ_eq]
                    exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hβ2_nt
                  have hlsib' : t.IsLeftSibling (β[1] ++ [0])
                      (β[β.length - 1]'(by omega)) := by rw [hβ_eq]; exact hlsib
                  exact (hβ_last (by omega)).2 hnot_t (β[1] ++ [0]) hlsib'
              exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hnt0 hterm0
    set L := t.branchingNodes.filter fun v => decide (v ∈ α ∨ v ∈ β)
    have hnodup : L.Nodup := t.branchingNodes_nodup.filter _
    have hsub_fin : L.toFinset ⊆ ({α[0], β[1]} : Finset TreeAddr) := by
      intro v hv
      simp only [List.mem_toFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub2 v hv
    calc
      L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ ({α[0], β[1]} : Finset TreeAddr).card := Finset.card_le_card hsub_fin
      _ ≤ 2 := Finset.card_le_two
  · intro b hb u hpre c hpar hcterm
    rcases hall_br b hb with ⟨jb, hjb, rfl⟩
    rcases hpre with ⟨suf, hsuf⟩
    have hu_eq : u = List.replicate u.length 1 := by
      have htake := congrArg (List.take u.length) hsuf
      rw [List.take_left, List.take_replicate,
        Nat.min_eq_left (by have := congrArg List.length hsuf; simp at this; omega)] at htake
      exact htake
    have hu_lt : u.length ≤ jb := by
      have := congrArg List.length hsuf; simp at this; omega
    have hu_br : t.IsBranchingNonterminal u := hu_eq ▸ hmk_br u.length (by omega)
    rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hu_br with
      ⟨_, hdeg, hnt0, hnt1⟩
    rcases (LabeledOrderedTree.isParentOf_iff _ _ _).mp hpar with ⟨hc_nd, k, rfl⟩
    have hklt : k < 2 := hdeg ▸ lt_outDegree_of_isNode_child hc_nd
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hnt0 hcterm
    · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hnt1 hcterm
  · rw [LabeledOrderedTree.branchingDegree_eq,
      ← List.toFinset_card_of_nodup t.branchingNodes_nodup]
    have hfin : t.branchingNodes.toFinset =
        (Finset.range m).image (fun j => List.replicate j 1) := by
      ext b
      simp only [List.mem_toFinset, LabeledOrderedTree.mem_branchingNodes_iff, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro hb
        rcases hall_br b hb with ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact hmk_br j hj
    rw [hfin, Finset.card_image_of_injective _ (fun i j hij => by
      have := congrArg List.length hij; simpa using this), Finset.card_range]

/-- Structural analysis of every terminal derivation tree of `rightCombGrammar G_lin starts`:
every such tree is slow-branching with `ctxPairs = []`, and its branching degree equals
`ws.length - 1` for some `ws ∈ starts`. -/
theorem rightCombGrammar_tree_properties {N : Type v}
    {G_lin : GeneralGrammar T N} (hlin : G_lin.IsLinear) (starts : Finset (List N))
    {d : DerivationTree T (CombNT N)} {w : List T}
    (hd : IsDerivationTree (rightCombGrammar G_lin starts)
      (.nonterminal (rightCombGrammar G_lin starts).initial) d)
    (hfront : d.frontier = w.map Symbol.terminal) :
    d.tree.IsSlowBranching ∧
    (∃ ws ∈ starts, 1 ≤ ws.length ∧ d.tree.branchingDegree = ws.length - 1) ∧
    d.ctxPairs = [] := by
  have ⟨hcf, hlc⟩ := rightCombGrammar_isContextFree_and_linearCore hlin starts
  have hctx_nil : d.ctxPairs = [] := ctxPairs_eq_nil_of_isContextFree hcf hd
  have inv : TreeInv (rightCombGrammar G_lin starts) d := treeInv_of_isDerivationTree hlc hd
  have hroot_lab : d.tree.labelAt [] = some (some (.nonterminal none)) := by
    have := isDerivationTree_root_label hd
    rwa [rightCombGrammar_initial] at this
  -- Part 1: Any subtree rooted at `some (Sum.inl A)` has zero branching nodes.
  have hlin_no_br : ∀ (n : ℕ) (v : TreeAddr)
      (s : LabeledOrderedTree (Option (Symbol T (CombNT N)))) (A : N),
      sizeOf s = n →
      d.tree.subtreeAt v = some s →
      d.tree.labelAt v = some (some (.nonterminal (some (Sum.inl A)))) →
      subtreeBranchingCount d.tree v = 0 ∧
        ∀ b, d.tree.IsBranchingNonterminal b → ¬ (v <+: b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v s A hsz hs hlab
      have hv_node : d.tree.IsNode v := by rw [LabeledOrderedTree.isNode_iff, hs]; rfl
      have hv_nl : ¬ d.tree.IsLeaf v :=
        not_isLeaf_of_isNonterminalNode_of_terminal_frontier
          (by simpa [DerivationTree.frontier_eq] using hfront)
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨some (Sum.inl A), hlab⟩)
      rcases (nodeRuleAt_iff _ d v (some (Sum.inl A))).mp
          (inv.node_rule v _ hv_node hv_nl hlab) with
        ⟨_, B, C, _, _, _, r, hr, hrl, hrr⟩ |
        ⟨_, x, y, E, hdeg, hx, hE, hy, r, hr, hrl, hrr⟩ |
        ⟨_, x, hnil, hcons, _, _, _, _⟩ |
        ⟨hctx, _, _, _⟩
      · exfalso
        rcases mem_rightCombGrammar_rules_iff.mp hr with
          ⟨r₀, hr₀, rfl⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩
        · rcases GeneralRule.isLinearRule_iff.mp ((GeneralGrammar.isLinear_iff.mp hlin) r₀ hr₀) with
            ⟨A₀, x, y, E, hl₀, hrhs₀⟩
          have hlin_r : (r₀.mapNT fun X => (some (Sum.inl X) : CombNT N)).IsLinearRule := by
            refine GeneralRule.isLinearRule_iff.mpr
              ⟨some (Sum.inl A₀), x, y, E.map (fun X => (some (Sum.inl X) : CombNT N)),
                by simp [hl₀], ?_⟩
            cases E <;> simp [hrhs₀, List.map_append, List.map_map, Function.comp_def]
          rcases GeneralRule.isLinearRule_iff.mp hlin_r with ⟨_, x', y', E', _, hrhs''⟩
          let isNT : Symbol T (CombNT N) → Bool
            | .terminal _ => false
            | .nonterminal _ => true
          have hfilt_le :
              ((r₀.mapNT fun X => (some (Sum.inl X) : CombNT N)).rhs.filter isNT).length ≤ 1 := by
            rw [hrhs'', List.filter_append, List.filter_append, List.length_append,
              List.length_append]
            have hx' : (x'.map (Symbol.terminal (N := CombNT N)) |>.filter isNT) = [] := by
              rw [List.filter_eq_nil_iff]; intro sym hsym
              rcases List.mem_map.mp hsym with ⟨_, _, rfl⟩; simp [isNT]
            have hy' : (y'.map (Symbol.terminal (N := CombNT N)) |>.filter isNT) = [] := by
              rw [List.filter_eq_nil_iff]; intro sym hsym
              rcases List.mem_map.mp hsym with ⟨_, _, rfl⟩; simp [isNT]
            rw [hx', hy']
            cases E' <;> simp [isNT]
          rw [hrr] at hfilt_le; simp [isNT] at hfilt_le
        · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
        · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
        · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
      · have hE_inl : ∃ B : N, E = some (Sum.inl B) := by
          rcases mem_rightCombGrammar_rules_iff.mp hr with
            ⟨r₀, hr₀, rfl⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩
          · have hmem : Symbol.nonterminal E ∈ (r₀.mapNT fun X => some (Sum.inl X)).rhs := by
              rw [hrr]; simp
            rw [GeneralRule.mapNT_rhs] at hmem
            rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
            cases sym with
            | terminal _ => rw [mapSymbolNT_terminal] at hsym; cases hsym
            | nonterminal B =>
              rw [mapSymbolNT_nonterminal] at hsym
              exact ⟨B, (Symbol.nonterminal.inj hsym).symm⟩
          · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
        rcases hE_inl with ⟨B, rfl⟩
        have hE_node : d.tree.IsNode (v ++ [x.length]) := isNode_child_of_lt_outDegree (by omega)
        rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp hE_node) with
          ⟨sE, hsE⟩
        rcases ih (sizeOf sE) (by rw [← hsz]; exact subtreeAt_child_sizeOf_lt hs hsE)
          (v ++ [x.length]) sE B rfl hsE hE with ⟨hcntE, hnoE⟩
        refine ⟨by rw [subtreeBranchingCount_linear_nt inv hdeg hx hy]; exact hcntE, ?_⟩
        intro b hb hpre
        have hne_v : b ≠ v := by
          rintro rfl
          rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb with
            ⟨_, hd2, hnt0, hnt1⟩
          by_cases hx0 : x.length = 0
          · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hnt1
              ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
                (Or.inl ⟨y[0]'(by omega), by simpa [hx0] using hy 0 (by omega)⟩))
          · exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hnt0
              ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
                (Or.inl ⟨x[0]'(by omega), hx 0 (by omega)⟩))
        rcases hpre with ⟨suf, hsuf⟩
        cases suf with
        | nil => exact hne_v (by simpa using hsuf.symm)
        | cons k ks =>
          have hb_nt := ((LabeledOrderedTree.isBranchingNonterminal_iff _ _).mp hb).1
          have hb_nd := LabeledOrderedTree.isNode_of_isNonterminalNode hb_nt
          have hk_nd : d.tree.IsNode (v ++ [k]) :=
            isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hsuf⟩ hb_nd
          have hk_lt : k < x.length + 1 + y.length := hdeg ▸ lt_outDegree_of_isNode_child hk_nd
          by_cases hkx : k = x.length
          · subst hkx
            exact hnoE b hb ⟨ks, by simpa [List.append_assoc] using hsuf⟩
          · have hterm : d.tree.IsTerminalNode (v ++ [k]) := by
              rcases lt_or_gt_of_ne hkx with hlt | hgt
              · exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨x[k], hx k hlt⟩)
              · have hky : k - (x.length + 1) < y.length := by omega
                have heq : x.length + 1 + (k - (x.length + 1)) = k := by omega
                exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr
                  (Or.inl ⟨y[k - (x.length + 1)], heq ▸ hy (k - (x.length + 1)) hky⟩)
            have hleaf := inv.term_isLeaf (v ++ [k]) hterm
            have hbk : v ++ [k] = b := by
              by_contra hne'
              exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hb_nd hne'
                ⟨ks, by simpa [List.append_assoc] using hsuf⟩
            exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hb_nt (hbk ▸ hterm)
      · refine ⟨subtreeBranchingCount_term inv hnil hcons, fun b hb hpre => ?_⟩
        have hb_nt := ((LabeledOrderedTree.isBranchingNonterminal_iff _ _).mp hb).1
        have hb_nd := LabeledOrderedTree.isNode_of_isNonterminalNode hb_nt
        rcases hpre with ⟨suf, hsuf⟩
        cases suf with
        | nil =>
          have hbv : b = v := by simpa using hsuf.symm
          subst hbv
          rcases (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mp hb with
            ⟨_, hd2, hnt0, _⟩
          by_cases hx0 : x = []
          · rcases hnil hx0 with ⟨h1, _⟩; omega
          · rcases hcons hx0 with ⟨hlen, hlab'⟩
            exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hnt0
              ((LabeledOrderedTree.isTerminalNode_iff _ _).mpr
                (Or.inl ⟨x[0]'(by omega), hlab' 0 (by omega)⟩))
        | cons k ks =>
          have hk_nd : d.tree.IsNode (v ++ [k]) :=
            isNode_of_prefix ⟨ks, by simpa [List.append_assoc] using hsuf⟩ hb_nd
          have hterm : d.tree.IsTerminalNode (v ++ [k]) := by
            by_cases hx0 : x = []
            · rcases hnil hx0 with ⟨hdeg, h0⟩
              have hk0 : k = 0 := by have := lt_outDegree_of_isNode_child hk_nd; omega
              subst hk0
              exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inr h0)
            · rcases hcons hx0 with ⟨hdeg, hlab'⟩
              have hk_lt : k < x.length := hdeg ▸ lt_outDegree_of_isNode_child hk_nd
              exact (LabeledOrderedTree.isTerminalNode_iff _ _).mpr (Or.inl ⟨x[k], hlab' k hk_lt⟩)
          have hleaf := inv.term_isLeaf (v ++ [k]) hterm
          have hbk : v ++ [k] = b := by
            by_contra hne'
            exact LabeledOrderedTree.not_prefix_of_isLeaf hleaf hb_nd hne'
              ⟨ks, by simpa [List.append_assoc] using hsuf⟩
          exact LabeledOrderedTree.not_isTerminalNode_of_isNonterminalNode hb_nt (hbk ▸ hterm)
      · rcases hctx with ⟨_, hp⟩ | ⟨_, hp⟩ <;> simp [hctx_nil] at hp
  -- Part 2: Any subtree rooted at `some (Sum.inr (A :: B :: rest))` has exact right-comb branching.
  have hsuf_br : ∀ (tail : List N) (A B : N) (rest : List N), tail = A :: B :: rest →
      ∀ (v : TreeAddr), d.tree.labelAt v = some (some (.nonterminal (some (Sum.inr tail)))) →
      subtreeBranchingCount d.tree v = tail.length - 1 ∧
      (∀ b, d.tree.IsBranchingNonterminal b → v <+: b →
        ∃ j < tail.length - 1, b = v ++ List.replicate j 1) ∧
      (∀ j < tail.length - 1, d.tree.IsBranchingNonterminal (v ++ List.replicate j 1)) := by
    intro tail
    induction tail with
    | nil => intro _ _ _ h; cases h
    | cons A₁ tail' ih =>
      intro A B rest heq v hlab
      rcases List.cons.inj heq.symm with ⟨rfl, rfl⟩
      have hv_node : d.tree.IsNode v :=
        LabeledOrderedTree.isNode_of_isNonterminalNode
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨_, hlab⟩)
      have hv_nl : ¬ d.tree.IsLeaf v :=
        not_isLeaf_of_isNonterminalNode_of_terminal_frontier
          (by simpa [DerivationTree.frontier_eq] using hfront)
          ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨_, hlab⟩)
      have hrule_br : d.tree.outDegree v = 2 ∧
          d.tree.labelAt (v ++ [0]) = some (some (.nonterminal (some (Sum.inl A)))) ∧
          d.tree.labelAt (v ++ [1]) = some (some (.nonterminal (combSym (B :: rest)))) := by
        rcases (nodeRuleAt_iff _ d v (some (Sum.inr (A :: B :: rest)))).mp
            (inv.node_rule v _ hv_node hv_nl hlab) with
          ⟨_, C₁, C₂, hdeg, hC₁, hC₂, r, hr, hrl, hrr⟩ |
          ⟨_, x, y, E, _, _, _, _, r, hr, hrl, hrr⟩ |
          ⟨_, x, _, _, r, hr, hrl, hrr⟩ |
          ⟨hctx, _, _, _⟩
        · rcases mem_rightCombGrammar_rules_iff.mp hr with
            ⟨r₀, _, rfl⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨A', B', rest', _, hl, hrhs⟩
          · exfalso
            have hmem : Symbol.nonterminal (some (Sum.inr (A :: B :: rest))) ∈
                (r₀.mapNT fun X => some (Sum.inl X)).lhs := by rw [hrl]; simp
            rw [GeneralRule.mapNT_lhs] at hmem
            rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
            cases sym with
            | terminal _ => rw [mapSymbolNT_terminal] at hsym; cases hsym
            | nonterminal X => rw [mapSymbolNT_nonterminal] at hsym; cases hsym
          · exfalso
            have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · exfalso
            have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · have htail_eq : A :: B :: rest = A' :: B' :: rest' :=
              Sum.inr.inj (Option.some.inj
                (Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1))
            rcases List.cons.inj htail_eq with ⟨rfl, htail2⟩
            rcases List.cons.inj htail2 with ⟨rfl, rfl⟩
            have hCeq := hrr.symm.trans hrhs
            have hC1 : C₁ = some (Sum.inl A) := Symbol.nonterminal.inj (List.cons.inj hCeq).1
            have hC2 : C₂ = combSym (B :: rest) :=
              Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hCeq).2).1
            exact ⟨hdeg, hC1 ▸ hC₁, hC2 ▸ hC₂⟩
        · exfalso
          rcases mem_rightCombGrammar_rules_iff.mp hr with
            ⟨r₀, _, rfl⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, _, hrhs⟩
          · have hmem : Symbol.nonterminal (some (Sum.inr (A :: B :: rest))) ∈
                (r₀.mapNT fun X => some (Sum.inl X)).lhs := by rw [hrl]; simp
            rw [GeneralRule.mapNT_lhs] at hmem
            rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
            cases sym <;> simp [mapSymbolNT_terminal, mapSymbolNT_nonterminal] at hsym
          · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · let isNT : Symbol T (CombNT N) → Bool
              | .terminal _ => false
              | .nonterminal _ => true
            have hfilt_le : (r.rhs.filter isNT).length ≤ 1 := by
              rw [hrr, List.filter_append, List.filter_append, List.length_append,
                List.length_append]
              have hx' : (x.map (Symbol.terminal (N := CombNT N)) |>.filter isNT) = [] := by
                rw [List.filter_eq_nil_iff]; intro sym hsym
                rcases List.mem_map.mp hsym with ⟨_, _, rfl⟩; simp [isNT]
              have hy' : (y.map (Symbol.terminal (N := CombNT N)) |>.filter isNT) = [] := by
                rw [List.filter_eq_nil_iff]; intro sym hsym
                rcases List.mem_map.mp hsym with ⟨_, _, rfl⟩; simp [isNT]
              rw [hx', hy']; simp [isNT]
            rw [hrhs] at hfilt_le; simp [isNT] at hfilt_le
        · exfalso
          rcases mem_rightCombGrammar_rules_iff.mp hr with
            ⟨r₀, _, rfl⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨A', _, _, _, _, hrhs⟩
          · have hmem : Symbol.nonterminal (some (Sum.inr (A :: B :: rest))) ∈
                (r₀.mapNT fun X => some (Sum.inl X)).lhs := by rw [hrl]; simp
            rw [GeneralRule.mapNT_lhs] at hmem
            rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
            cases sym <;> simp [mapSymbolNT_terminal, mapSymbolNT_nonterminal] at hsym
          · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
          · have hmem : Symbol.nonterminal (some (Sum.inl A') : CombNT N) ∈
                x.map Symbol.terminal := by rw [← hrr, hrhs]; simp
            rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
        · rcases hctx with ⟨_, hp⟩ | ⟨_, hp⟩ <;> simp [hctx_nil] at hp
      rcases hrule_br with ⟨hdeg, h0, h1⟩
      have hv_br : d.tree.IsBranchingNonterminal v :=
        (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
          ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨_, hlab⟩, hdeg,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨_, h0⟩,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨_, h1⟩⟩
      have h0_node : d.tree.IsNode (v ++ [0]) := isNode_child_of_lt_outDegree (by omega)
      rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h0_node) with
        ⟨s₀, hs₀⟩
      rcases hlin_no_br (sizeOf s₀) (v ++ [0]) s₀ A rfl hs₀ h0 with ⟨hcnt0, hno0⟩
      cases rest with
      | nil =>
        have h1_node : d.tree.IsNode (v ++ [1]) := isNode_child_of_lt_outDegree (by omega)
        rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h1_node) with
          ⟨s₁, hs₁⟩
        rcases hlin_no_br (sizeOf s₁) (v ++ [1]) s₁ B rfl hs₁ (by simpa [combSym] using h1) with
          ⟨hcnt1, hno1⟩
        refine ⟨by rw [subtreeBranchingCount_branch hv_br, hcnt0, hcnt1]; simp, ?_, ?_⟩
        · intro b hb hpre
          by_cases hbv : b = v
          · exact ⟨0, by simp, by simp [hbv]⟩
          · rcases hpre with ⟨suf, hsuf⟩
            cases suf with
            | nil => exact (hbv (by simpa using hsuf.symm)).elim
            | cons c cs =>
              have hc_node : d.tree.IsNode (v ++ [c]) :=
                isNode_of_prefix ⟨cs, by simpa [List.append_assoc] using hsuf⟩
                  (LabeledOrderedTree.isNode_of_isNonterminalNode
                    ((LabeledOrderedTree.isBranchingNonterminal_iff _ _).mp hb).1)
              have hclt : c < 2 := hdeg ▸ lt_outDegree_of_isNode_child hc_node
              have hc01 : c = 0 ∨ c = 1 := by omega
              rcases hc01 with rfl | rfl
              · exact (hno0 b hb ⟨cs, by simpa [List.append_assoc] using hsuf⟩).elim
              · exact (hno1 b hb ⟨cs, by simpa [List.append_assoc] using hsuf⟩).elim
        · intro j hj
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simpa using hv_br
      | cons C cs =>
        rcases ih B C cs rfl (v ++ [1]) (by simpa [combSym] using h1) with
          ⟨hcnt1, hall1, hbr1⟩
        refine ⟨by rw [subtreeBranchingCount_branch hv_br, hcnt0, hcnt1]; simp, ?_, ?_⟩
        · intro b hb hpre
          by_cases hbv : b = v
          · exact ⟨0, by simp, by simp [hbv]⟩
          · rcases hpre with ⟨suf, hsuf⟩
            cases suf with
            | nil => exact (hbv (by simpa using hsuf.symm)).elim
            | cons c ctail =>
              have hc_node : d.tree.IsNode (v ++ [c]) :=
                isNode_of_prefix ⟨ctail, by simpa [List.append_assoc] using hsuf⟩
                  (LabeledOrderedTree.isNode_of_isNonterminalNode
                    ((LabeledOrderedTree.isBranchingNonterminal_iff _ _).mp hb).1)
              have hclt : c < 2 := hdeg ▸ lt_outDegree_of_isNode_child hc_node
              have hc01 : c = 0 ∨ c = 1 := by omega
              rcases hc01 with rfl | rfl
              · exact (hno0 b hb ⟨ctail, by simpa [List.append_assoc] using hsuf⟩).elim
              · rcases hall1 b hb ⟨ctail, by simpa [List.append_assoc] using hsuf⟩ with
                  ⟨j, hj, rfl⟩
                refine ⟨j + 1, by simp at hj ⊢; omega, ?_⟩
                rw [List.replicate_succ, List.append_assoc]; rfl
        · intro j hj
          cases j with
          | zero => simpa using hv_br
          | succ j' =>
            have hj' : j' < (B :: C :: cs).length - 1 := by simp at hj ⊢; omega
            simpa [List.append_assoc, List.replicate_succ] using hbr1 j' hj'
  -- Part 3: Helper proving `IsSlowBranching` for a pure right-spine of `m` branching nodes.
  have hslow_of_spine : ∀ (m : ℕ),
      (∀ b, d.tree.IsBranchingNonterminal b → ∃ j < m, b = List.replicate j 1) →
      (∀ j < m, d.tree.IsBranchingNonterminal (List.replicate j 1)) →
      d.tree.IsSlowBranching := fun _ hall hmk =>
    ((LabeledOrderedTree.isSlowBranchingOfDegree_iff _ _).mp
      (isSlowBranchingOfDegree_of_rightSpine hall hmk)).1
  -- Part 4: Inspect the root `[]` (labeled `none`).
  have hroot_node : d.tree.IsNode [] := LabeledOrderedTree.isNode_nil d.tree
  have hroot_nl : ¬ d.tree.IsLeaf [] :=
    not_isLeaf_of_isNonterminalNode_of_terminal_frontier
      (by simpa [DerivationTree.frontier_eq] using hfront)
      ((LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨none, hroot_lab⟩)
  rcases (nodeRuleAt_iff _ d [] none).mp (inv.node_rule [] none hroot_node hroot_nl hroot_lab) with
    ⟨_, C₁, C₂, hdeg, hC₁, hC₂, r, hr, hrl, hrr⟩ |
    ⟨_, x, y, E, hdeg, hx, hE, hy, r, hr, hrl, hrr⟩ |
    ⟨_, x, _, _, r, hr, hrl, hrr⟩ |
    ⟨hctx, _, _, _⟩
  · rcases mem_rightCombGrammar_rules_iff.mp hr with
      ⟨r₀, _, rfl⟩ | ⟨_, _, _, hrhs⟩ | ⟨A, B, rest, hws, _, hrhs⟩ | ⟨_, _, _, _, hl, _⟩
    · exfalso
      have hmem : Symbol.nonterminal (none : CombNT N) ∈
          (r₀.mapNT fun X => some (Sum.inl X)).lhs := by rw [hrl]; simp
      rw [GeneralRule.mapNT_lhs] at hmem
      rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
      cases sym <;> simp [mapSymbolNT_terminal, mapSymbolNT_nonterminal] at hsym
    · exfalso; have := congrArg List.length (hrr.symm.trans hrhs); simp at this
    · have hCeq := hrr.symm.trans hrhs
      have hC1 : C₁ = some (Sum.inl A) := Symbol.nonterminal.inj (List.cons.inj hCeq).1
      have hC2 : C₂ = combSym (B :: rest) :=
        Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hCeq).2).1
      subst hC1; subst hC2
      have hroot_br : d.tree.IsBranchingNonterminal [] :=
        (LabeledOrderedTree.isBranchingNonterminal_iff_outDegree _ _).mpr
          ⟨(LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨none, hroot_lab⟩, hdeg,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨_, hC₁⟩,
            (LabeledOrderedTree.isNonterminalNode_iff _ _).mpr ⟨_, hC₂⟩⟩
      have h0_node : d.tree.IsNode [0] := isNode_child_of_lt_outDegree (v := []) (by omega)
      rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h0_node) with
        ⟨s₀, hs₀⟩
      rcases hlin_no_br (sizeOf s₀) [0] s₀ A rfl hs₀ (by simpa using hC₁) with ⟨hcnt0, hno0⟩
      cases rest with
      | nil =>
        have h1_node : d.tree.IsNode [1] := isNode_child_of_lt_outDegree (v := []) (by omega)
        rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h1_node) with
          ⟨s₁, hs₁⟩
        rcases hlin_no_br (sizeOf s₁) [1] s₁ B rfl hs₁ (by simpa [combSym] using hC₂) with
          ⟨hcnt1, hno1⟩
        have hdeg_eq : d.tree.branchingDegree = 1 := by
          rw [← subtreeBranchingCount_nil, subtreeBranchingCount_branch hroot_br]
          simp [hcnt0, hcnt1]
        have hslow := hslow_of_spine 1 (fun b hb => by
          cases b with
          | nil => exact ⟨0, Nat.zero_lt_one, rfl⟩
          | cons c cs =>
            have hc_node : d.tree.IsNode [c] :=
              isNode_of_prefix ⟨cs, rfl⟩
                (LabeledOrderedTree.isNode_of_isNonterminalNode
                  ((LabeledOrderedTree.isBranchingNonterminal_iff _ _).mp hb).1)
            have hclt : c < 2 := hdeg ▸ lt_outDegree_of_isNode_child (v := []) hc_node
            have hc01 : c = 0 ∨ c = 1 := by omega
            rcases hc01 with rfl | rfl
            · exact (hno0 _ hb ⟨cs, rfl⟩).elim
            · exact (hno1 _ hb ⟨cs, rfl⟩).elim)
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            exact hroot_br)
        exact ⟨hslow, ⟨[A, B], hws, by simp, by simp [hdeg_eq]⟩, hctx_nil⟩
      | cons C cs =>
        rcases hsuf_br (B :: C :: cs) B C cs rfl [1] (by simpa [combSym] using hC₂) with
          ⟨hcnt1, hall1, hbr1⟩
        have hdeg_eq : d.tree.branchingDegree = (A :: B :: C :: cs).length - 1 := by
          rw [← subtreeBranchingCount_nil, subtreeBranchingCount_branch hroot_br]
          simp only [List.nil_append, hcnt0, hcnt1, List.length_cons]
          omega
        have hslow := hslow_of_spine ((A :: B :: C :: cs).length - 1) (fun b hb => by
          cases b with
          | nil => exact ⟨0, by simp, rfl⟩
          | cons c ctail =>
            have hc_node : d.tree.IsNode [c] :=
              isNode_of_prefix ⟨ctail, rfl⟩
                (LabeledOrderedTree.isNode_of_isNonterminalNode
                  ((LabeledOrderedTree.isBranchingNonterminal_iff _ _).mp hb).1)
            have hclt : c < 2 := hdeg ▸ lt_outDegree_of_isNode_child (v := []) hc_node
            have hc01 : c = 0 ∨ c = 1 := by omega
            rcases hc01 with rfl | rfl
            · exact (hno0 _ hb ⟨ctail, rfl⟩).elim
            · rcases hall1 _ hb ⟨ctail, rfl⟩ with ⟨j, hj, hb_eq⟩
              refine ⟨j + 1, by simp at hj ⊢; omega, ?_⟩
              simpa [List.replicate_succ] using hb_eq)
          (fun j hj => by
            cases j with
            | zero => exact hroot_br
            | succ j' =>
              have hj' : j' < (B :: C :: cs).length - 1 := by simp at hj ⊢; omega
              simpa [List.replicate_succ] using hbr1 j' hj')
        exact ⟨hslow, ⟨A :: B :: C :: cs, hws, by simp, hdeg_eq⟩, hctx_nil⟩
    · exfalso; have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
  · rcases mem_rightCombGrammar_rules_iff.mp hr with
      ⟨r₀, _, rfl⟩ | ⟨A, hws, _, hrhs⟩ | ⟨_, _, _, _, _, hrhs⟩ | ⟨_, _, _, _, hl, _⟩
    · exfalso
      have hmem : Symbol.nonterminal (none : CombNT N) ∈
          (r₀.mapNT fun X => some (Sum.inl X)).lhs := by rw [hrl]; simp
      rw [GeneralRule.mapNT_lhs] at hmem
      rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
      cases sym <;> simp [mapSymbolNT_terminal, mapSymbolNT_nonterminal] at hsym
    · have hx0 : x = [] := by
        have := congrArg List.length (hrr.symm.trans hrhs)
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hy0 : y = [] := by
        have := congrArg List.length (hrr.symm.trans hrhs)
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hx0; subst hy0
      have hEA : E = some (Sum.inl A) := by
        have heq := hrr.symm.trans hrhs
        simp only [List.map_nil, List.nil_append, List.append_nil] at heq
        exact Symbol.nonterminal.inj (List.cons.inj heq).1
      subst hEA
      have h0_node : d.tree.IsNode [0] := isNode_child_of_lt_outDegree (v := []) (by omega)
      rcases Option.isSome_iff_exists.mp ((LabeledOrderedTree.isNode_iff _ _).mp h0_node) with
        ⟨s₀, hs₀⟩
      rcases hlin_no_br (sizeOf s₀) [0] s₀ A rfl hs₀ (by simpa using hE) with ⟨hcnt0, _⟩
      have hdeg0 : d.tree.branchingDegree = 0 := by
        rw [← subtreeBranchingCount_nil, subtreeBranchingCount_linear_nt inv hdeg hx hy]
        simpa using hcnt0
      have hslow := hslow_of_spine 0 (fun b hb => by
        exfalso
        have hpos : 0 < d.tree.branchingDegree := by
          rw [LabeledOrderedTree.branchingDegree_eq]
          exact List.length_pos_of_ne_nil (List.ne_nil_of_mem
            ((LabeledOrderedTree.mem_branchingNodes_iff _ _).mpr hb))
        omega) (fun _ hj => by omega)
      exact ⟨hslow, ⟨[A], hws, by simp, by simp [hdeg0]⟩, hctx_nil⟩
    · exfalso
      let isNT : Symbol T (CombNT N) → Bool
        | .terminal _ => false
        | .nonterminal _ => true
      have hfilt_le : (r.rhs.filter isNT).length ≤ 1 := by
        rw [hrr, List.filter_append, List.filter_append, List.length_append, List.length_append]
        have hx' : (x.map (Symbol.terminal (N := CombNT N)) |>.filter isNT) = [] := by
          rw [List.filter_eq_nil_iff]; intro sym hsym
          rcases List.mem_map.mp hsym with ⟨_, _, rfl⟩; simp [isNT]
        have hy' : (y.map (Symbol.terminal (N := CombNT N)) |>.filter isNT) = [] := by
          rw [List.filter_eq_nil_iff]; intro sym hsym
          rcases List.mem_map.mp hsym with ⟨_, _, rfl⟩; simp [isNT]
        rw [hx', hy']; simp [isNT]
      rw [hrhs] at hfilt_le; simp [isNT] at hfilt_le
    · exfalso; have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
  · exfalso
    rcases mem_rightCombGrammar_rules_iff.mp hr with
      ⟨r₀, _, rfl⟩ | ⟨A', _, _, hrhs⟩ | ⟨A', _, _, _, _, hrhs⟩ | ⟨_, _, _, _, hl, _⟩
    · have hmem : Symbol.nonterminal (none : CombNT N) ∈
          (r₀.mapNT fun X => some (Sum.inl X)).lhs := by rw [hrl]; simp
      rw [GeneralRule.mapNT_lhs] at hmem
      rcases List.mem_map.mp hmem with ⟨sym, _, hsym⟩
      cases sym <;> simp [mapSymbolNT_terminal, mapSymbolNT_nonterminal] at hsym
    · have hmem : Symbol.nonterminal (some (Sum.inl A') : CombNT N) ∈
          x.map Symbol.terminal := by rw [← hrr, hrhs]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    · have hmem : Symbol.nonterminal (some (Sum.inl A') : CombNT N) ∈
          x.map Symbol.terminal := by rw [← hrr, hrhs]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
    · have := Symbol.nonterminal.inj (List.cons.inj (hrl.symm.trans hl)).1; cases this
  · rcases hctx with ⟨_, hp⟩ | ⟨_, hp⟩ <;> simp [hctx_nil] at hp

end Papers.arxiv_2409_06972
