module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Yong Li, Sven Schewe,
   "DFAMiner: Mining minimal separating DFAs from labelled samples", arXiv:2405.18871,
   https://arxiv.org/abs/2405.18871. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18871.IncrementalSuffix

/-!
# Incremental Minimal 3DFA and Double DFA Theorems (`arXiv:2405.18871`)

Completes the loop-invariant proof of Algorithm 1 (Appendix A, `main.tex:588-618`) and proves
Theorem 1 (`main.tex:284-286`), Theorem 3 (`main.tex:620-623`), the intermediate size bound
(`main.tex:356`), and the double DFA (dDFA) construction (Section 3.2, `main.tex:340-345`) of
Dell'Erba, Li, and Schewe, *DFAMiner: Mining minimal separating DFAs from labelled samples*
(`arXiv:2405.18871`).

## Main definitions

- `incremental3DFAOfSorted`: partial 3DFA returned by Algorithm 1 on a sorted sample list.
- `incremental3DFA`: minimal 3DFA for an arbitrary `LabelledSample`.
- `buildDoubleDFA`: double DFA (dDFA) combining minimal 3DFAs for `(S⁺, ∅)` and `(S⁻, ∅)`.

## Main results

- `incremental3DFAOfSorted_isMinimal3DFA` (**Theorem 3**, `main.tex:620-623`): Algorithm 1 returns
  the correct and minimal 3DFA recognising an ordered finite sample list `S`.
- `incremental3DFA_isMinimal3DFA` (**Theorem 1**, `main.tex:284-286`): sorting `S` and running
  Algorithm 1 returns a minimal 3DFA recognising `S`.
- `foldl_processSample_card_le_prefixes` (`main.tex:356`): intermediate state count during
  Algorithm 1 never exceeds `|prefixes(S)|` for nonempty `S`.
- `buildDoubleDFA_recognises` (`main.tex:345`): the dDFA recognises `S` exactly.
-/

public section

namespace Papers.arxiv_2405_18871

universe u

variable {α : Type u} [Fintype α] [LinearOrder α]

/-- Combined loop invariant after processing a prefix `U` of the sorted sample list. -/
private structure LoopInv (st : BuilderState α) (U : List (List α × Bool))
    (hU : SampleListSorted U) (path : List (α × ℕ)) : Prop where
  core : BuilderCoreInv st U hU
  spine : BuilderSpineInv st path
  leaf_none : ∀ c, st.trans (lastNode path) c = none
  empty_eq : U = [] → st.states = {0} ∧ path = []
  last_word : ∀ hne : U ≠ [], (U.getLast hne).1 = path.map Prod.fst

omit [Fintype α] in
private theorem loopInv_init : LoopInv (BuilderState.init (α := α)) [] sampleListSorted_nil [] where
  core := builderCoreInv_init
  spine := builderSpineInv_init
  leaf_none := fun _ ↦ rfl
  empty_eq := fun _ ↦ ⟨rfl, rfl⟩
  last_word := fun h ↦ absurd rfl h

omit [Fintype α] in
private theorem le_getLast_of_sorted {U : List (List α × Bool)} (hU : SampleListSorted U)
    (hne : U ≠ []) {w : List α} {b : Bool} (hm : (w, b) ∈ U) :
    w ≤ (U.getLast hne).1 := by
  have hsplit : U = U.dropLast ++ [U.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [hsplit] at hU hm
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | hm
  · exact le_of_lt ((sampleListSorted_append_iff.mp hU).2.2 (w, b) hm _ List.mem_cons_self)
  · rw [← hm]

/-- One step of the main loop (`processSample`, `main.tex:593-601`) preserves `LoopInv`. -/
private theorem processSample_inv {st : BuilderState α} {U : List (List α × Bool)}
    {hU : SampleListSorted U} {path : List (α × ℕ)} (hInv : LoopInv st U hU path)
    {u : List α} {b : Bool} (hU' : SampleListSorted (U ++ [(u, b)])) :
    ∃ path' : List (α × ℕ),
      LoopInv (st.processSample (u, b)) (U ++ [(u, b)]) hU' path' := by
  rw [BuilderState.processSample_eq]
  dsimp only
  rcases BuilderState.commonPrefixAux_spec st 0 u with ⟨happ, heval, hrem⟩
  change (st.commonPrefix u).1 ++ (st.commonPrefix u).2.2 = u at happ
  change st.eval? (st.commonPrefix u).1 = some (st.commonPrefix u).2.1 at heval
  change (st.commonPrefix u).2.2 = [] ∨
    ∃ a y', (st.commonPrefix u).2.2 = a :: y' ∧ st.trans (st.commonPrefix u).2.1 a = none at hrem
  set x := (st.commonPrefix u).1
  set p := (st.commonPrefix u).2.1
  set y := (st.commonPrefix u).2.2
  by_cases hU0 : U = []
  · subst hU0
    rcases hInv.empty_eq rfl with ⟨hst0, hpath0⟩
    subst hpath0
    have htr0 : ∀ c, st.trans 0 c = none := hInv.leaf_none
    have hch0 : st.hasChildren 0 = false := (st.hasChildren_eq_false_iff 0).mpr htr0
    have hx_nil : x = [] ∧ p = 0 ∧ y = u := by
      cases hx : x with
      | nil =>
        rw [hx] at heval happ
        simp only [BuilderState.eval?_nil, Option.some.injEq] at heval
        simp only [List.nil_append] at happ
        exact ⟨rfl, heval.symm, happ⟩
      | cons c x' =>
        rw [hx] at heval
        simp only [BuilderState.eval?_cons, htr0 c, Option.bind_none] at heval
        cases heval
    rcases hx_nil with ⟨_, hp0, hyu⟩
    rw [hp0, hyu, hch0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases u with
    | nil =>
      refine ⟨[], ?_⟩
      rw [BuilderState.addSuffix_nil]
      let st' : BuilderState α :=
        { st with label := fun s ↦ if s = 0 then ThreeVal.ofBool b else st.label s }
      have hCore' : BuilderCoreInv st' ([] ++ [([], b)]) hU' :=
        { zero_mem := hInv.core.zero_mem
          reg_sub := hInv.core.reg_sub
          zero_not_reg := hInv.core.zero_not_reg
          lt_next := hInv.core.lt_next
          fresh_clean := fun q hq ↦ by
            have hq0 : q ≠ 0 := by
              have h0 := hInv.core.lt_next 0 hInv.core.zero_mem
              change st.nextId ≤ q at hq
              omega
            refine ⟨by simp [st', hq0, (hInv.core.fresh_clean q hq).1],
              (hInv.core.fresh_clean q hq).2⟩
          closed := hInv.core.closed
          reg_closed := hInv.core.reg_closed
          recog := fun w ↦ by
            rw [classify_sampleOfList_append_singleton hU' w]
            cases w with
            | nil => simp [st', BuilderState.classify_nil]
            | cons c w' =>
              have hne : c :: w' ≠ [] := List.cons_ne_nil c w'
              simp only [hne, ↓reduceIte]
              have hcl0 : st'.classify (c :: w') = .dontCare := by
                rw [BuilderState.classify_eq_classifyFrom, BuilderState.classifyFrom_cons]
                change (match st.trans 0 c with
                  | none => ThreeVal.dontCare
                  | some q' => st'.classifyFrom q' w') = ThreeVal.dontCare
                rw [htr0 c]
              rw [hcl0]
              symm
              rw [LabelledSample.classify_eq_dontCare_iff, mem_sampleOfList_pos,
                mem_sampleOfList_neg]
              simp
          reach := fun q hq ↦ by
            have hev : ∀ (u : List α) (s : ℕ), st'.evalFrom? s u = st.evalFrom? s u := by
              intro u
              induction u with
              | nil => intro _; rfl
              | cons c u ih =>
                intro s
                rw [BuilderState.evalFrom?_cons, BuilderState.evalFrom?_cons]
                change (st.trans s c).bind (fun q' ↦ st'.evalFrom? q' u) =
                  (st.trans s c).bind (fun q' ↦ st.evalFrom? q' u)
                cases st.trans s c with
                | none => rfl
                | some q' => exact ih q'
            rcases hInv.core.reach q hq with ⟨w, hw⟩
            exact ⟨w, by rw [BuilderState.eval?_eq_evalFrom?, hev w 0]; exact hw⟩
          nonDead := fun _ q hq ↦ by
            change q ∈ st.states at hq
            rw [hst0, Finset.mem_singleton] at hq
            subst hq
            exact ⟨[], by simp [st']⟩
          reg_min := fun q₁ hq₁ ↦ by
            have h1 := hInv.core.reg_sub hq₁
            rw [hst0, Finset.mem_singleton] at h1
            exact absurd (h1 ▸ hq₁) hInv.core.zero_not_reg }
      exact
        { core := hCore'
          spine :=
            { partition := hInv.spine.partition
              nodup := hInv.spine.nodup
              disj := hInv.spine.disj
              edges := hInv.spine.edges
              no_in_zero := hInv.spine.no_in_zero
              unique_in := hInv.spine.unique_in
              children_order := hInv.spine.children_order
              leaf_children_reg := hInv.spine.leaf_children_reg }
          leaf_none := htr0
          empty_eq := fun h ↦ by cases h
          last_word := fun _ ↦ rfl }
    | cons a rest =>
      have hadd := addSuffix_cons_inv (p₁ := []) (a := a) (rest := rest) (b := b) hU'
        hInv.core hInv.spine (fun _ ↦ ⟨hst0, rfl⟩)
        (fun c t htr ↦ by rw [lastNode_nil, htr0 c] at htr; cases htr)
      rcases hadd with ⟨hCore', hSpine', hleaf'⟩
      refine ⟨freshChain st.nextId (a :: rest), ?_⟩
      exact
        { core := hCore'
          spine := hSpine'
          leaf_none := hleaf'
          empty_eq := fun h ↦ by cases h
          last_word := fun _ ↦ by
            simp only [List.nil_append, List.getLast_singleton, freshChain_map_fst] }
  · have hlast_eq : (U.getLast hU0).1 = path.map Prod.fst := hInv.last_word hU0
    have hult : path.map Prod.fst < u := by
      rw [← hlast_eq]
      exact (sampleListSorted_append_iff.mp hU').2.2 _ (List.getLast_mem hU0) (u, b)
        List.mem_cons_self
    have hp_mem : p ∈ st.states := evalFrom?_mem_states hInv.core.closed hInv.core.zero_mem heval
    rcases hInv.core.nonDead hU0 p hp_mem with ⟨v₀, hv₀⟩
    have hxv_mem : x ++ v₀ ∈ (sampleOfList U hU).words := by
      rw [← LabelledSample.classify_ne_dontCare_iff, ← hInv.core.recog (x ++ v₀),
        BuilderState.classify_append, heval]
      exact hv₀
    rcases (mem_sampleOfList_words hU (x ++ v₀)).mp hxv_mem with ⟨b₀, hb₀⟩
    have hx_le : x ≤ path.map Prod.fst := by
      rw [← hlast_eq]
      exact le_trans (list_le_of_prefix (List.prefix_append x v₀))
        (le_getLast_of_sorted hU hU0 hb₀)
    have hx_pre : x <+: path.map Prod.fst :=
      list_prefix_of_le_of_prefix_of_lt hx_le ⟨y, happ⟩ hult
    let m := x.length
    let p₁ := path.take m
    let p₂ := path.drop m
    have hpath_eq : path = p₁ ++ p₂ := (List.take_append_drop m path).symm
    have hp1_fst : p₁.map Prod.fst = x := by
      rcases hx_pre with ⟨s, hs⟩
      have h1 : (path.map Prod.fst).take m = x := by
        rw [← hs, List.take_left]
      simpa only [p₁, List.map_take] using h1
    have hp_eq : p = lastNode p₁ := by
      have hev1 : st.eval? x = some (lastNode p₁) := by
        rw [← hp1_fst]
        refine eval?_path_eq (fun u' c' v' hmem ↦ hInv.spine.edges u' c' v' ?_)
        rw [hpath_eq, pathSteps_append_from_zero]
        exact List.mem_append_left _ hmem
      rw [hev1, Option.some.injEq] at heval
      exact heval.symm
    have hy_ne : y ≠ [] := by
      intro hy0
      rw [hy0, List.append_nil] at happ
      rw [← happ] at hult
      exact not_le_of_gt hult hx_le
    rcases hrem with hy0 | ⟨a, rest, hy_eq, hpa_none⟩
    · exact absurd hy0 hy_ne
    cases hp2 : p₂ with
    | nil =>
      have hp1_eq_path : p₁ = path := by rw [hpath_eq, hp2, List.append_nil]
      have htr_p : ∀ c, st.trans p c = none := by
        rw [hp_eq, hp1_eq_path]
        exact hInv.leaf_none
      have hch_p : st.hasChildren p = false := (st.hasChildren_eq_false_iff p).mpr htr_p
      rw [hch_p, hy_eq, hp_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hu_eq : p₁.map Prod.fst ++ a :: rest = u := by rw [hp1_fst, ← hy_eq, happ]
      have hU'' : SampleListSorted (U ++ [(p₁.map Prod.fst ++ a :: rest, b)]) := hu_eq.symm ▸ hU'
      have hSpine1 : BuilderSpineInv st p₁ := hp1_eq_path.symm ▸ hInv.spine
      have hadd := addSuffix_cons_inv hU'' hInv.core hSpine1
        (fun h ↦ absurd h hU0) (fun c t htr ↦ by rw [← hp_eq, htr_p c] at htr; cases htr)
      rcases hadd with ⟨hCore', hSpine', hleaf'⟩
      refine ⟨p₁ ++ freshChain st.nextId (a :: rest), ?_⟩
      refine
        { core := by simpa only [hu_eq] using hCore'
          spine := hSpine'
          leaf_none := hleaf'
          empty_eq := fun h ↦ by simp at h
          last_word := fun _ ↦ by
            simp only [List.getLast_append_singleton, List.map_append, freshChain_map_fst, hu_eq] }
    | cons head rest₂ =>
      rcases head with ⟨b_old, r_old⟩
      have hpath_split : path = p₁ ++ (b_old, r_old) :: rest₂ := by rw [hpath_eq, hp2]
      have hp_step : (p, b_old, r_old) ∈ pathSteps 0 path := by
        rw [hpath_split, hp_eq, pathSteps_append_from_zero]
        simp [pathSteps_cons]
      have hpb : st.trans p b_old = some r_old := hInv.spine.edges _ _ _ hp_step
      have hch_p : st.hasChildren p = true :=
        (st.hasChildren_eq_true_iff p).mpr ⟨b_old, r_old, hpb⟩
      have hba : b_old < a := by
        have hlt_app : x ++ b_old :: rest₂.map Prod.fst < x ++ a :: rest := by
          have hleft : path.map Prod.fst = x ++ b_old :: rest₂.map Prod.fst := by
            rw [hpath_split, List.map_append, hp1_fst, List.map_cons]
          have hright : u = x ++ a :: rest := by rw [← hy_eq, happ]
          rw [← hleft, ← hright]
          exact hult
        have hle : b_old ≤ a := list_head_le_of_append_lt hlt_app
        have hne : b_old ≠ a := by
          intro hEq
          rw [hEq, hpa_none] at hpb
          cases hpb
        exact lt_of_le_of_ne hle hne
      have hfuel : ((b_old, r_old) :: rest₂).length ≤ st.states.card := by
        have hsub : (((b_old, r_old) :: rest₂).map Prod.snd).toFinset ⊆ st.states := by
          intro s hs
          rw [hInv.spine.partition]
          refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
          rw [hpath_split, spineNodes_eq, List.map_append]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_toFinset.mp hs))
        have hnd_p2 : (((b_old, r_old) :: rest₂).map Prod.snd).Nodup := by
          have hnd := hInv.spine.nodup
          rw [hpath_split, spineNodes_eq, List.map_append] at hnd
          exact (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
        calc
          ((b_old, r_old) :: rest₂).length
              = (((b_old, r_old) :: rest₂).map Prod.snd).length := (List.length_map _).symm
          _ = (((b_old, r_old) :: rest₂).map Prod.snd).toFinset.card :=
              (List.toFinset_card_of_nodup hnd_p2).symm
          _ ≤ st.states.card := Finset.card_le_card hsub
      rw [hch_p, hy_eq, hp_eq]
      simp only [↓reduceIte]
      have hSpine_split : BuilderSpineInv st (p₁ ++ (b_old, r_old) :: rest₂) :=
        hpath_split ▸ hInv.spine
      have hleaf_split : ∀ c, st.trans (lastNode (p₁ ++ (b_old, r_old) :: rest₂)) c = none :=
        hpath_split ▸ hInv.leaf_none
      have hror := replaceOrRegisterAux_spine hU0 ((b_old, r_old) :: rest₂) st.states.card st p₁
        (List.cons_ne_nil _ _) hfuel hInv.core hSpine_split hleaf_split
      rcases hror with ⟨hCore₁, hSpine₁, _, _, hout_le⟩
      have hu_eq : p₁.map Prod.fst ++ a :: rest = u := by rw [hp1_fst, ← hy_eq, happ]
      have hU'' : SampleListSorted (U ++ [(p₁.map Prod.fst ++ a :: rest, b)]) := hu_eq.symm ▸ hU'
      have hadd := addSuffix_cons_inv hU'' hCore₁ hSpine₁ (fun h ↦ absurd h hU0)
        (fun c t htr ↦ lt_of_le_of_lt (hout_le c t htr) hba)
      rcases hadd with ⟨hCore', hSpine', hleaf'⟩
      refine ⟨p₁ ++ freshChain (st.replaceOrRegister (lastNode p₁)).nextId (a :: rest), ?_⟩
      exact
        { core := by simpa only [BuilderState.replaceOrRegister_eq_aux, hu_eq] using hCore'
          spine := hSpine'
          leaf_none := hleaf'
          empty_eq := fun h ↦ by simp at h
          last_word := fun _ ↦ by
            simp only [List.getLast_append_singleton, List.map_append, freshChain_map_fst, hu_eq] }

private theorem foldl_processSample_inv (U : List (List α × Bool)) (hU : SampleListSorted U) :
    ∃ path : List (α × ℕ),
      LoopInv (U.foldl BuilderState.processSample BuilderState.init) U hU path := by
  induction U using List.reverseRecOn with
  | nil => exact ⟨[], loopInv_init⟩
  | append_singleton U' s ih =>
    rcases s with ⟨u, b⟩
    have hU' : SampleListSorted U' := (sampleListSorted_append_iff.mp hU).1
    rcases ih hU' with ⟨path, hInv⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact processSample_inv hInv hU

private theorem runAlgorithm1_inv (U : List (List α × Bool)) (hU : SampleListSorted U) :
    BuilderCoreInv (BuilderState.runAlgorithm1 U) U hU ∧
    BuilderSpineInv (BuilderState.runAlgorithm1 U) [] ∧
    (U = [] → (BuilderState.runAlgorithm1 U).states = {0}) := by
  rcases foldl_processSample_inv U hU with ⟨path, hInv⟩
  set st := U.foldl BuilderState.processSample BuilderState.init
  rw [BuilderState.runAlgorithm1_eq]
  dsimp only
  cases hpath : path with
  | nil =>
    have htr0 : ∀ c, st.trans 0 c = none := by
      have := hInv.leaf_none
      rw [hpath, lastNode_nil] at this
      exact this
    have hch0 : st.hasChildren 0 = false := (st.hasChildren_eq_false_iff 0).mpr htr0
    rw [hch0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hInv.core, hpath ▸ hInv.spine, fun h ↦ (hInv.empty_eq h).1⟩
  | cons head rest =>
    have hUne : U ≠ [] := by
      intro h0
      have := (hInv.empty_eq h0).2
      rw [hpath] at this
      cases this
    have hstep0 : (0, head.1, head.2) ∈ pathSteps 0 path := by
      rcases head with ⟨a₀, r₀⟩
      rw [hpath, pathSteps_cons]
      exact List.mem_cons_self
    have hch0 : st.hasChildren 0 = true :=
      (st.hasChildren_eq_true_iff 0).mpr ⟨head.1, head.2, hInv.spine.edges _ _ _ hstep0⟩
    have hfuel : path.length ≤ st.states.card := by
      have hsub : (path.map Prod.snd).toFinset ⊆ st.states := by
        intro s hs
        rw [hInv.spine.partition]
        exact Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hs)))
      have hnd : (path.map Prod.snd).Nodup := (List.nodup_cons.mp hInv.spine.nodup).2
      calc
        path.length = (path.map Prod.snd).length := (List.length_map _).symm
        _ = (path.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ st.states.card := Finset.card_le_card hsub
    rw [hch0]
    simp only [↓reduceIte]
    have hSpine_app : BuilderSpineInv st ([] ++ path) := hInv.spine
    have hleaf_app : ∀ c, st.trans (lastNode ([] ++ path)) c = none := hInv.leaf_none
    have hror := replaceOrRegisterAux_spine hUne path st.states.card st []
      (by rw [hpath]; exact List.cons_ne_nil _ _) hfuel hInv.core hSpine_app hleaf_app
    exact ⟨hror.1, hror.2.1, fun h ↦ absurd h hUne⟩

/-- Initial state `0` is always present in `(runAlgorithm1 U).states`. -/
theorem zero_mem_runAlgorithm1_states (U : List (List α × Bool)) (hU : SampleListSorted U) :
    0 ∈ (BuilderState.runAlgorithm1 U).states :=
  (runAlgorithm1_inv U hU).1.zero_mem

/-- The partial 3DFA returned by Algorithm 1 on a sorted sample list `U` (`main.tex:588-618`). -/
@[expose] def incremental3DFAOfSorted (U : List (List α × Bool)) (hU : SampleListSorted U) :
    Partial3DFA α {q : ℕ // q ∈ (BuilderState.runAlgorithm1 U).states} :=
  (BuilderState.runAlgorithm1 U).toPartial3DFA (zero_mem_runAlgorithm1_states U hU)

/-- **Theorem 3** (Appendix A, `main.tex:620-623`): Let `S` be a finite labelled set of ordered
samples. Algorithm 1 returns a correct and minimal 3DFA recognising `S`. -/
theorem incremental3DFAOfSorted_isMinimal3DFA (U : List (List α × Bool))
    (hU : SampleListSorted U) :
    (incremental3DFAOfSorted U hU).IsMinimal3DFA (sampleOfList U hU) := by
  rcases runAlgorithm1_inv U hU with ⟨hCore, hSpine, hempty⟩
  set st := BuilderState.runAlgorithm1 U
  have hrec : (incremental3DFAOfSorted U hU).Recognises (sampleOfList U hU) := by
    intro w
    rw [incremental3DFAOfSorted, BuilderState.toPartial3DFA_classify st _ hCore.closed w]
    exact hCore.recog w
  by_cases hU0 : U = []
  · refine isMinimal3DFA_of_card_eq_one hrec ?_
    rw [Fintype.card_coe]
    change st.states.card = 1
    rw [hempty hU0, Finset.card_singleton]
  · refine (isMinimal3DFA_of_reachable_nonDead_reduced hrec ?_ ?_ ?_).2
    · intro ⟨q, hq⟩
      rcases hCore.reach q hq with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hev := BuilderState.toPartial3DFA_evalFrom? st hCore.zero_mem hCore.closed
        ⟨0, hCore.zero_mem⟩ w
      change ((incremental3DFAOfSorted U hU).eval? w).map Subtype.val = st.eval? w at hev
      rw [hw] at hev
      cases h : (incremental3DFAOfSorted U hU).eval? w with
      | none => simp [h] at hev
      | some r =>
        simp only [h, Option.map_some, Option.some.injEq] at hev
        congr 1
        exact Subtype.ext hev
    · intro ⟨q, hq⟩
      rcases hCore.nonDead hU0 q hq with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [incremental3DFAOfSorted, BuilderState.toPartial3DFA_classifyFrom st _ hCore.closed]
      exact hv
    · intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
      apply Subtype.ext
      have heq' : ∀ v, st.classifyFrom q₁ v = st.classifyFrom q₂ v := by
        intro v
        have hv := heq v
        rw [incremental3DFAOfSorted, BuilderState.toPartial3DFA_classifyFrom st _ hCore.closed,
          BuilderState.toPartial3DFA_classifyFrom st _ hCore.closed] at hv
        exact hv
      have hpart : st.states = st.register ∪ {0} := by
        simpa only [spineNodes_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq] using hSpine.partition
      rw [hpart, Finset.mem_union, Finset.mem_singleton] at hq₁ hq₂
      rcases hq₁ with hq₁ | rfl <;> rcases hq₂ with hq₂ | rfl
      · exact hCore.reg_min q₁ hq₁ q₂ hq₂ heq'
      · exfalso
        rcases hCore.reach q₁ (hCore.reg_sub hq₁) with ⟨w, hw⟩
        have hwne : w ≠ [] := by
          intro hw0
          rw [hw0] at hw
          simp only [BuilderState.eval?_nil, Option.some.injEq] at hw
          exact hCore.zero_not_reg (hw ▸ hq₁)
        exact not_stateEquiv_of_evalFrom?_nonempty hCore hU0 hCore.zero_mem hwne hw
          (fun v ↦ (heq' v).symm)
      · exfalso
        rcases hCore.reach q₂ (hCore.reg_sub hq₂) with ⟨w, hw⟩
        have hwne : w ≠ [] := by
          intro hw0
          rw [hw0] at hw
          simp only [BuilderState.eval?_nil, Option.some.injEq] at hw
          exact hCore.zero_not_reg (hw ▸ hq₂)
        exact not_stateEquiv_of_evalFrom?_nonempty hCore hU0 hCore.zero_mem hwne hw heq'
      · rfl

/-- The minimal 3DFA for an arbitrary finite labelled sample `S`, obtained by sorting `S`
lexicographically and running Algorithm 1 (Section 3.1, `main.tex:280-286`). -/
@[expose] def incremental3DFA (S : LabelledSample α) :
    Partial3DFA α {q : ℕ // q ∈ (BuilderState.runAlgorithm1 S.toSortedList).states} :=
  incremental3DFAOfSorted S.toSortedList S.toSortedList_sorted

/-- **Theorem 1** (Section 3.1, `main.tex:284-286`): The incremental construction produces a
minimal 3DFA recognising exactly the sample set `S`. -/
theorem incremental3DFA_isMinimal3DFA (S : LabelledSample α) :
    (incremental3DFA S).IsMinimal3DFA S := by
  have h := incremental3DFAOfSorted_isMinimal3DFA S.toSortedList S.toSortedList_sorted
  rwa [LabelledSample.sampleOfList_toSortedList S] at h

/-- Intermediate size bound (`main.tex:356`): for any nonempty prefix `U₁` of a sorted sample list
`U = U₁ ++ U₂`, the number of states in the intermediate 3DFA after processing `U₁` does not
exceed `|prefixes(S)|`. -/
theorem foldl_processSample_card_le_prefixes {U₁ U₂ : List (List α × Bool)}
    (hU : SampleListSorted (U₁ ++ U₂)) (hU₁_ne : U₁ ≠ []) :
    (U₁.foldl BuilderState.processSample BuilderState.init).states.card ≤
      (sampleOfList (U₁ ++ U₂) hU).prefixes.card := by
  classical
  have hU₁ : SampleListSorted U₁ := (sampleListSorted_append_iff.mp hU).1
  rcases foldl_processSample_inv U₁ hU₁ with ⟨_, hInv⟩
  set st := U₁.foldl BuilderState.processSample BuilderState.init
  have hpick : ∀ q : st.states,
      ∃ w ∈ (sampleOfList (U₁ ++ U₂) hU).prefixes, st.eval? w = some q.1 := by
    intro ⟨q, hq⟩
    rcases hInv.core.reach q hq with ⟨w, hw⟩
    rcases hInv.core.nonDead hU₁_ne q hq with ⟨v, hv⟩
    have hcl : (sampleOfList U₁ hU₁).classify (w ++ v) ≠ .dontCare := by
      rw [← hInv.core.recog (w ++ v), BuilderState.classify_append, hw]
      exact hv
    rw [LabelledSample.classify_ne_dontCare_iff, mem_sampleOfList_words] at hcl
    rcases hcl with ⟨b, hb⟩
    have hw_pref : w ∈ (sampleOfList (U₁ ++ U₂) hU).prefixes := by
      rw [LabelledSample.mem_prefixes]
      exact ⟨w ++ v, (mem_sampleOfList_words hU _).mpr ⟨b, List.mem_append_left U₂ hb⟩,
        List.prefix_append w v⟩
    exact ⟨w, hw_pref, hw⟩
  let f : st.states → (sampleOfList (U₁ ++ U₂) hU).prefixes :=
    fun q ↦ ⟨(hpick q).choose, (hpick q).choose_spec.1⟩
  have hinj : Function.Injective f := by
    intro q₁ q₂ hEq
    apply Subtype.ext
    have h1 := (hpick q₁).choose_spec.2
    have h2 := (hpick q₂).choose_spec.2
    have hwEq : (hpick q₁).choose = (hpick q₂).choose := congrArg Subtype.val hEq
    rw [hwEq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe] using hcard

/-- Double DFA (dDFA) construction from Section 3.2 (`main.tex:340-345`): builds minimal 3DFAs
`D⁺` for `(S⁺, ∅)` and `D⁻` for `(S⁻, ∅)` via Algorithm 1 and combines them with disjoint state
spaces, marking accepting states of `D⁻` as rejecting. -/
@[expose] def buildDoubleDFA (S : LabelledSample α) :
    Multi3DFA α
      ({q : ℕ // q ∈ (BuilderState.runAlgorithm1 S.posOnly.toSortedList).states} ⊕
       {q : ℕ // q ∈ (BuilderState.runAlgorithm1 S.negAsPos.toSortedList).states}) :=
  Multi3DFA.ofPair (incremental3DFA S.posOnly) (incremental3DFA S.negAsPos)

/-- Section 3.2 (`main.tex:345`): The dDFA `N = buildDoubleDFA S` recognises `S` exactly. -/
theorem buildDoubleDFA_recognises (S : LabelledSample α) :
    (buildDoubleDFA S).Recognises S :=
  Multi3DFA.ofPair_recognises
    (incremental3DFA_isMinimal3DFA S.posOnly).1
    (incremental3DFA_isMinimal3DFA S.negAsPos).1

end Papers.arxiv_2405_18871
