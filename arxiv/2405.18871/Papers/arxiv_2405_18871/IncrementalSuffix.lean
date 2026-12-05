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

public import Papers.arxiv_2405_18871.IncrementalStep

/-!
# Suffix-Insertion Invariants for Algorithm 1 (`arXiv:2405.18871`)

Establishes the explicit specification and invariant preservation (`addSuffix_cons_inv`) for the
`add_suffix` subroutine of Algorithm 1 (Appendix A, `main.tex:584, 600`) of Dell'Erba, Li, and
Schewe, *DFAMiner: Mining minimal separating DFAs from labelled samples* (`arXiv:2405.18871`).

## Main results

- `addSuffix_cons_inv`: appending a non-empty suffix `a :: rest` at the end of a collapsed active
  spine preserves `BuilderCoreInv` and `BuilderSpineInv` and extends the recognised sample set by
  the single new sample word.
-/

public section

namespace Papers.arxiv_2405_18871

universe u

variable {α : Type u} [LinearOrder α]

private theorem addSuffix_cons_spec :
    ∀ (rest : List α) (st : BuilderState α) (p : ℕ) (a : α) (b : Bool),
      p < st.nextId →
      (∀ q, st.nextId ≤ q → st.label q = .dontCare ∧ ∀ c, st.trans q c = none) →
      let st' := st.addSuffix p (a :: rest) b
      let chain := freshChain st.nextId (a :: rest)
      st'.nextId = st.nextId + (a :: rest).length ∧
      st'.states = st.states ∪ (chain.map Prod.snd).toFinset ∧
      st'.register = st.register ∧
      (∀ s, st'.label s = if s = st.nextId + rest.length then ThreeVal.ofBool b else st.label s) ∧
      (∀ u c v, (u, c, v) ∈ pathSteps p chain → st'.trans u c = some v) ∧
      (∀ s c, (∀ v, (s, c, v) ∉ pathSteps p chain) → st'.trans s c = st.trans s c) ∧
      (∀ s, st.nextId ≤ s → s < st.nextId + (a :: rest).length →
        ∀ c v, st'.trans s c = some v → (s, c, v) ∈ pathSteps p chain) := by
  intro rest
  induction rest with
  | nil =>
    intro st p a b hp hfresh
    dsimp only
    rw [BuilderState.addSuffix_cons, BuilderState.addSuffix_nil, freshChain_cons, freshChain_nil,
      pathSteps_cons, pathSteps_nil]
    dsimp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, List.length_singleton, List.length_nil, add_zero]
    refine ⟨rfl, ?_, rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
    · ext s; simp
    · intro u c v hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      simp
    · intro s c hne
      have hne' : ¬ (s = p ∧ c = a) := fun ⟨h1, h2⟩ ↦
        hne st.nextId (by simp [h1, h2])
      simp [hne']
    · intro s hs1 hs2 c v htr
      have hsEq : s = st.nextId := by omega
      subst hsEq
      have hne : st.nextId ≠ p := ne_of_gt hp
      simp only [hne, false_and, ↓reduceIte] at htr
      rw [(hfresh st.nextId (le_refl _)).2 c] at htr
      cases htr
  | cons a' rest' ih =>
    intro st p a b hp hfresh
    let r := st.nextId
    let st₁ : BuilderState α :=
      { nextId := r + 1
        states := insert r st.states
        register := st.register
        label := st.label
        trans := fun s c ↦ if s = p ∧ c = a then some r else st.trans s c }
    have hstep_eq : st.addSuffix p (a :: a' :: rest') b = st₁.addSuffix r (a' :: rest') b := rfl
    have hfresh₁ : ∀ q, st₁.nextId ≤ q → st₁.label q = .dontCare ∧ ∀ c, st₁.trans q c = none := by
      intro q hq
      have hq' : st.nextId ≤ q := by dsimp only [st₁, r] at hq; omega
      refine ⟨(hfresh q hq').1, fun c ↦ ?_⟩
      have hne : q ≠ p := by dsimp only [st₁, r] at hq; omega
      simp only [st₁, hne, false_and, ↓reduceIte]
      exact (hfresh q hq').2 c
    rcases ih st₁ r a' b (by dsimp only [st₁]; omega) hfresh₁
      with ⟨hnext, hstates, hreg, hlbl, hedges, hother, hfresh_tr⟩
    dsimp only
    rw [hstep_eq]
    refine ⟨?_, ?_, hreg, ?_, ?_, ?_, ?_⟩
    · rw [hnext]; simp only [st₁, r, List.length_cons]; omega
    · rw [hstates]
      ext s
      simp only [st₁, r, freshChain_cons, List.map_cons, List.toFinset_cons, Finset.mem_union,
        Finset.mem_insert]
      tauto
    · intro s
      rw [hlbl s]
      simp only [st₁, r, List.length_cons]
      have hadd : st.nextId + 1 + rest'.length = st.nextId + (rest'.length + 1) := by omega
      rw [hadd]
    · intro u c v hmem
      rw [freshChain_cons, pathSteps_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hu, hc, hv⟩
        subst u; subst c; subst v
        have hnot : ∀ w, (p, a, w) ∉ pathSteps r (freshChain (r + 1) (a' :: rest')) := by
          intro w hw
          have hu' := (mem_pathSteps_nodes hw).1
          simp only [List.mem_cons] at hu'
          rcases hu' with hpr | hu'
          · omega
          · have := (mem_freshChain_snd_iff (r + 1) (a' :: rest') p).mp hu'; omega
        rw [hother p a hnot]
        simp [st₁, r]
      · exact hedges u c v hmem
    · intro s c hnot
      have hnot₁ : ∀ v, (s, c, v) ∉ pathSteps r (freshChain (r + 1) (a' :: rest')) :=
        fun v hv ↦ hnot v (List.mem_cons_of_mem _ hv)
      have hne_pa : ¬ (s = p ∧ c = a) := fun ⟨h1, h2⟩ ↦
        hnot r (by simp [freshChain_cons, pathSteps_cons, h1, h2, r])
      rw [hother s c hnot₁]
      simp [st₁, hne_pa]
    · intro s hs1 hs2 c v htr
      by_cases hsr : s = r
      · subst hsr
        by_cases hmem : ∃ w, (r, c, w) ∈ pathSteps r (freshChain (r + 1) (a' :: rest'))
        · rcases hmem with ⟨w, hw⟩
          have htr' := hedges r c w hw
          rw [htr', Option.some.injEq] at htr
          subst htr
          exact List.mem_cons_of_mem _ hw
        · push Not at hmem
          rw [hother r c hmem] at htr
          have hne : r ≠ p := ne_of_gt hp
          simp only [st₁, hne, false_and, ↓reduceIte] at htr
          rw [(hfresh r (le_refl _)).2 c] at htr
          cases htr
      · have hs' : st₁.nextId ≤ s := by dsimp only [st₁, r]; omega
        have hs2' : s < st₁.nextId + (a' :: rest').length := by
          dsimp only [st₁, r, List.length_cons] at hs2 ⊢; omega
        exact List.mem_cons_of_mem _ (hfresh_tr s hs' hs2' c v htr)

omit [LinearOrder α] in
private theorem pathSteps_freshChain_unique_in (ys : List α) (b₀ root : ℕ) (hrb : root < b₀)
    {u₁ u₂ w : ℕ} {c₁ c₂ : α}
    (hm1 : (u₁, c₁, w) ∈ pathSteps root (freshChain b₀ ys))
    (hm2 : (u₂, c₂, w) ∈ pathSteps root (freshChain b₀ ys)) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  induction ys generalizing b₀ root with
  | nil => cases hm1
  | cons e ys ihy =>
    simp only [freshChain_cons, pathSteps_cons, List.mem_cons, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨hu1, hc1, hw1⟩ | hm1 <;> rcases hm2 with ⟨hu2, hc2, hw2⟩ | hm2
    · exact ⟨hu1.trans hu2.symm, hc1.trans hc2.symm⟩
    · exfalso
      have := (mem_freshChain_snd_iff (b₀ + 1) ys w).mp (mem_pathSteps_nodes hm2).2
      omega
    · exfalso
      have := (mem_freshChain_snd_iff (b₀ + 1) ys w).mp (mem_pathSteps_nodes hm1).2
      omega
    · exact ihy (b₀ + 1) b₀ (by omega) hm1 hm2

omit [LinearOrder α] in
private theorem pathSteps_freshChain_unique_out (ys : List α) (b₀ root : ℕ) (hrb : root < b₀)
    {x t₁ t₂ : ℕ} {d₁ d₂ : α}
    (hm1 : (x, d₁, t₁) ∈ pathSteps root (freshChain b₀ ys))
    (hm2 : (x, d₂, t₂) ∈ pathSteps root (freshChain b₀ ys)) :
    d₁ = d₂ ∧ t₁ = t₂ := by
  induction ys generalizing b₀ root with
  | nil => cases hm1
  | cons e ys ihy =>
    simp only [freshChain_cons, pathSteps_cons, List.mem_cons, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨hx1, hd1, ht1⟩ | hm1 <;> rcases hm2 with ⟨hx2, hd2, ht2⟩ | hm2
    · exact ⟨hd1.trans hd2.symm, ht1.trans ht2.symm⟩
    · exfalso
      have hx := (mem_pathSteps_nodes hm2).1
      simp only [List.mem_cons] at hx
      rcases hx with hxb | hx
      · omega
      · have := (mem_freshChain_snd_iff (b₀ + 1) ys x).mp hx; omega
    · exfalso
      have hx := (mem_pathSteps_nodes hm1).1
      simp only [List.mem_cons] at hx
      rcases hx with hxb | hx
      · omega
      · have := (mem_freshChain_snd_iff (b₀ + 1) ys x).mp hx; omega
    · exact ihy (b₀ + 1) b₀ (by omega) hm1 hm2

omit [LinearOrder α] in
private theorem mem_pathSteps_freshChain_drop (ys : List α) (b₀ idx : ℕ) (hidx : idx ≤ ys.length)
    (c : α) (v : ℕ) :
    (b₀ + idx, c, v) ∈ pathSteps b₀ (freshChain (b₀ + 1) ys) ↔
      ∃ l, ys.drop idx = c :: l ∧ v = b₀ + idx + 1 := by
  induction ys generalizing b₀ idx with
  | nil => simp [freshChain_nil, pathSteps_nil]
  | cons d ys ihy =>
    cases idx with
    | zero =>
      simp only [add_zero, List.drop_zero, List.cons.injEq, freshChain_cons, pathSteps_cons,
        List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨_, hcd, hv⟩ | htail)
        · exact ⟨ys, ⟨hcd.symm, rfl⟩, hv⟩
        · exfalso
          have hu := (mem_pathSteps_nodes htail).1
          simp only [List.mem_cons] at hu
          rcases hu with h0 | hu
          · omega
          · have := (mem_freshChain_snd_iff (b₀ + 2) ys b₀).mp hu; omega
      · rintro ⟨l, ⟨hdc, _⟩, hv⟩
        exact Or.inl ⟨trivial, hdc.symm, hv⟩
    | succ idx' =>
      simp only [List.drop_succ_cons, freshChain_cons, pathSteps_cons, List.mem_cons, Prod.mk.injEq]
      have hidx' : idx' ≤ ys.length := by simp only [List.length_cons] at hidx; omega
      have hadd : b₀ + (idx' + 1) = (b₀ + 1) + idx' := by omega
      constructor
      · rintro (⟨heq, _, _⟩ | htail)
        · omega
        · rw [hadd] at htail
          rcases (ihy (b₀ + 1) idx' hidx').mp htail with ⟨l, hl, rfl⟩
          exact ⟨l, hl, by omega⟩
      · rintro ⟨l, hl, hv⟩
        right
        rw [hadd]
        exact (ihy (b₀ + 1) idx' hidx').mpr ⟨l, hl, by omega⟩

/-- Adding a non-empty suffix `a :: rest` at `p = lastNode p₁` preserves `BuilderCoreInv` and
`BuilderSpineInv` on `p₁ ++ freshChain st.nextId (a :: rest)` with zero outgoing edges at the new
leaf. -/
theorem addSuffix_cons_inv {st : BuilderState α} {U : List (List α × Bool)}
    {hU : SampleListSorted U} {p₁ : List (α × ℕ)} {a : α} {rest : List α} {b : Bool}
    (hU' : SampleListSorted (U ++ [(p₁.map Prod.fst ++ a :: rest, b)]))
    (hCore : BuilderCoreInv st U hU) (hSpine : BuilderSpineInv st p₁)
    (hUempty : U = [] → st.states = {0} ∧ p₁ = [])
    (hout_lt : ∀ c t, st.trans (lastNode p₁) c = some t → c < a) :
    let st' := st.addSuffix (lastNode p₁) (a :: rest) b
    let chain := freshChain st.nextId (a :: rest)
    BuilderCoreInv st' (U ++ [(p₁.map Prod.fst ++ a :: rest, b)]) hU' ∧
    BuilderSpineInv st' (p₁ ++ chain) ∧
    (∀ c, st'.trans (lastNode (p₁ ++ chain)) c = none) := by
  intro st' chain
  have hp_mem : lastNode p₁ ∈ st.states := by
    rw [hSpine.partition]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (mem_spineNodes_lastNode p₁))
  have hp_lt : lastNode p₁ < st.nextId := hCore.lt_next _ hp_mem
  rcases addSuffix_cons_spec rest st (lastNode p₁) a b hp_lt hCore.fresh_clean
    with ⟨hnext, hstates, hreg, hlbl, hedges, hother, hfresh_tr⟩
  change st'.nextId = _ at hnext
  change st'.states = st.states ∪ (chain.map Prod.snd).toFinset at hstates
  change st'.register = st.register at hreg
  change ∀ s, st'.label s = if s = st.nextId + rest.length then ThreeVal.ofBool b else st.label s
    at hlbl
  change ∀ u c v, (u, c, v) ∈ pathSteps (lastNode p₁) chain → st'.trans u c = some v at hedges
  change ∀ s c, (∀ v, (s, c, v) ∉ pathSteps (lastNode p₁) chain) → st'.trans s c = st.trans s c
    at hother
  change ∀ s, st.nextId ≤ s → s < st.nextId + (a :: rest).length →
    ∀ c v, st'.trans s c = some v → (s, c, v) ∈ pathSteps (lastNode p₁) chain at hfresh_tr
  have hchain_lt : ∀ s ∈ chain.map Prod.snd, st.nextId ≤ s ∧ s < st.nextId + (a :: rest).length :=
    fun s hs ↦ (mem_freshChain_snd_iff st.nextId (a :: rest) s).mp hs
  have hchain_not_old : ∀ s ∈ chain.map Prod.snd, s ∉ st.states := fun s hs hmem ↦
    not_lt_of_ge (hchain_lt s hs).1 (hCore.lt_next s hmem)
  have hnd' : (spineNodes (p₁ ++ chain)).Nodup := by
    rw [spineNodes_append, List.nodup_append]
    refine ⟨hSpine.nodup, freshChain_nodup_snd _ _, fun x hx y hy hEq ↦ ?_⟩
    subst hEq
    have hx_st : x ∈ st.states := by
      rw [hSpine.partition]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
    exact hchain_not_old x hy hx_st
  have hpart' : st'.states = st'.register ∪ (spineNodes (p₁ ++ chain)).toFinset := by
    rw [hstates, hreg, hSpine.partition, Finset.union_assoc]
    congr 1; ext s; simp [spineNodes_append]
  have hdisj' : Disjoint st'.register (spineNodes (p₁ ++ chain)).toFinset := by
    rw [hreg]
    refine Finset.disjoint_left.mpr (fun s hs hmem ↦ ?_)
    simp only [spineNodes_append, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset] at hmem
    rcases hmem with h1 | h2
    · exact Finset.disjoint_left.mp hSpine.disj hs (List.mem_toFinset.mpr h1)
    · exact hchain_not_old s h2 (hCore.reg_sub hs)
  have hp_tr_none : st.trans (lastNode p₁) a = none := by
    cases h : st.trans (lastNode p₁) a with
    | none => rfl
    | some t => exact absurd (hout_lt a t h) (lt_irrefl a)
  have htr_old : ∀ s ∈ st.states, ∀ c,
      st'.trans s c = if s = lastNode p₁ ∧ c = a then some st.nextId else st.trans s c := by
    intro s hs c
    by_cases hpa : s = lastNode p₁ ∧ c = a
    · rcases hpa with ⟨hsEq, hcEq⟩
      subst s; subst c
      simp only [and_self, ↓reduceIte]
      exact hedges (lastNode p₁) a st.nextId (by simp [chain, freshChain_cons, pathSteps_cons])
    · simp only [hpa, ↓reduceIte]
      refine hother s c (fun v hv ↦ ?_)
      simp only [chain, freshChain_cons, pathSteps_cons, List.mem_cons, Prod.mk.injEq] at hv
      rcases hv with ⟨h1, h2, _⟩ | hv
      · exact hpa ⟨h1, h2⟩
      · have hs_in := (mem_pathSteps_nodes hv).1
        simp only [List.mem_cons] at hs_in
        rcases hs_in with rfl | hs_in
        · exact not_lt_of_ge (le_refl st.nextId) (hCore.lt_next _ hs)
        · exact not_lt_of_ge (by
            have := (mem_freshChain_snd_iff (st.nextId + 1) rest s).mp hs_in; omega)
            (hCore.lt_next _ hs)
  have heval_fresh : ∀ (k : ℕ) (hk : k ≤ rest.length) (w : List α),
      st'.evalFrom? (st.nextId + k) w =
        if w <+: rest.drop k then some (st.nextId + k + w.length) else none := by
    intro k hk w
    induction w generalizing k with
    | nil => simp
    | cons c w ih =>
      rw [BuilderState.evalFrom?_cons]
      have hmem_iff : ∀ v, (st.nextId + k, c, v) ∈ pathSteps (lastNode p₁) chain ↔
          ∃ l, rest.drop k = c :: l ∧ v = st.nextId + k + 1 := by
        intro v
        simp only [chain, freshChain_cons, pathSteps_cons, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨h0, _, _⟩ | htail)
          · omega
          · exact (mem_pathSteps_freshChain_drop rest st.nextId k hk c v).mp htail
        · intro h
          exact Or.inr ((mem_pathSteps_freshChain_drop rest st.nextId k hk c v).mpr h)
      cases hd : rest.drop k with
      | nil =>
        have hnot : ∀ v, (st.nextId + k, c, v) ∉ pathSteps (lastNode p₁) chain := by
          intro v hv
          rcases (hmem_iff v).mp hv with ⟨l, hl, _⟩
          rw [hd] at hl; cases hl
        rw [hother _ _ hnot, (hCore.fresh_clean _ (by omega)).2 c]
        simp
      | cons d l =>
        by_cases hcd : c = d
        · subst hcd
          rw [hedges _ _ _ ((hmem_iff _).mpr ⟨l, hd, rfl⟩)]
          simp only [Option.bind_some, List.cons_prefix_cons, true_and]
          have hk1 : k + 1 ≤ rest.length := by
            have hlt : k < rest.length := by
              by_contra hge
              rw [List.drop_eq_nil_of_le (not_lt.mp hge)] at hd; cases hd
            omega
          have hdrop1 : rest.drop (k + 1) = l := by
            have hstep : (rest.drop k).drop 1 = rest.drop (k + 1) := by
              rw [List.drop_drop, Nat.add_comm]
            rw [← hstep, hd]; rfl
          have haddk : st.nextId + k + 1 = st.nextId + (k + 1) := by omega
          rw [haddk, ih (k + 1) hk1, hdrop1]
          split_ifs
          · simp only [List.length_cons, Option.some.injEq]; omega
          · rfl
        · have hnot : ∀ v, (st.nextId + k, c, v) ∉ pathSteps (lastNode p₁) chain := by
            intro v hv
            rcases (hmem_iff v).mp hv with ⟨l', hl', _⟩
            rw [hd, List.cons.injEq] at hl'
            exact hcd hl'.1.symm
          rw [hother _ _ hnot, (hCore.fresh_clean _ (by omega)).2 c]
          simp [hcd]
  have hleaf_eq : lastNode (p₁ ++ chain) = st.nextId + rest.length :=
    lastNode_freshChain_nonempty p₁ st.nextId a rest
  have hleaf_none : ∀ c, st'.trans (lastNode (p₁ ++ chain)) c = none := by
    intro c
    rw [hleaf_eq]
    have hnot : ∀ v, (st.nextId + rest.length, c, v) ∉ pathSteps (lastNode p₁) chain := by
      intro v hv
      have hev := heval_fresh rest.length (le_refl _) [c]
      rw [BuilderState.evalFrom?_cons, hedges _ _ _ hv, Option.bind_some,
        BuilderState.evalFrom?_nil] at hev
      simp [List.drop_length] at hev
    rw [hother _ _ hnot]
    exact (hCore.fresh_clean _ (by omega)).2 c
  have heval_old_eq : ∀ (w : List α) (s : ℕ), s ∈ st.states →
      (st.evalFrom? s w ≠ none → st'.evalFrom? s w = st.evalFrom? s w) := by
    intro w
    induction w with
    | nil => intro _ _ _; rfl
    | cons c w ih =>
      intro s hs hne
      rw [BuilderState.evalFrom?_cons] at hne
      rw [BuilderState.evalFrom?_cons, BuilderState.evalFrom?_cons]
      cases htr : st.trans s c with
      | none => simp [htr] at hne
      | some t =>
        simp only [htr, Option.bind_some] at hne
        have hne_pa : ¬ (s = lastNode p₁ ∧ c = a) := by
          rintro ⟨hsEq, hcEq⟩; subst s; subst c; rw [hp_tr_none] at htr; cases htr
        rw [htr_old s hs c]
        simp only [hne_pa, ↓reduceIte, htr, Option.bind_some]
        exact ih t (hCore.closed s hs c t htr) hne
  have hev_p₁ : st.eval? (p₁.map Prod.fst) = some (lastNode p₁) := eval?_path_eq hSpine.edges
  have hev_p₁' : st'.eval? (p₁.map Prod.fst) = some (lastNode p₁) := by
    rw [BuilderState.eval?_eq_evalFrom?] at hev_p₁ ⊢
    exact (heval_old_eq _ 0 hCore.zero_mem (by rw [hev_p₁]; simp)).trans hev_p₁
  have hlbl_old : ∀ q ∈ st.states, st'.label q = st.label q := by
    intro q hq
    rw [hlbl q]
    have hne : q ≠ st.nextId + rest.length := by have := hCore.lt_next q hq; omega
    simp [hne]
  have hclassify_st' : ∀ w : List α,
      st'.classify w = if w = p₁.map Prod.fst ++ a :: rest then ThreeVal.ofBool b
        else st.classify w := by
    intro w
    have hsplit : ∀ (u : List α) (s : ℕ), s ∈ st.states →
        (st'.evalFrom? s u = st.evalFrom? s u) ∨
        (∃ u₁ u₂, u = u₁ ++ a :: u₂ ∧ st.evalFrom? s u₁ = some (lastNode p₁) ∧
          u₂ <+: rest ∧ st'.evalFrom? s u = some (st.nextId + u₂.length)) := by
      intro u
      induction u with
      | nil => intro _ _; exact Or.inl rfl
      | cons c u ih =>
        intro s hs
        rw [BuilderState.evalFrom?_cons, BuilderState.evalFrom?_cons, htr_old s hs c]
        by_cases hpa : s = lastNode p₁ ∧ c = a
        · rcases hpa with ⟨hsEq, hcEq⟩
          subst s; subst c
          simp only [and_self, ↓reduceIte, Option.bind_some, hp_tr_none, Option.bind_none]
          have hfr := heval_fresh 0 (Nat.zero_le _) u
          simp only [add_zero, List.drop_zero] at hfr
          rw [hfr]
          split_ifs with hpre
          · exact Or.inr ⟨[], u, rfl, rfl, hpre, rfl⟩
          · exact Or.inl rfl
        · simp only [hpa, ↓reduceIte]
          cases htr : st.trans s c with
          | none => exact Or.inl rfl
          | some t =>
            simp only [Option.bind_some]
            rcases ih t (hCore.closed s hs c t htr) with heq | ⟨u₁, u₂, hu, hev1, hpre, hev2⟩
            · exact Or.inl heq
            · refine Or.inr ⟨c :: u₁, u₂, by simp [hu], ?_, hpre, hev2⟩
              rw [BuilderState.evalFrom?_cons, htr, Option.bind_some]
              exact hev1
    rcases hsplit w 0 hCore.zero_mem with heq | ⟨u₁, u₂, hw, hu1, hpre, hev⟩
    · by_cases hwu : w = p₁.map Prod.fst ++ a :: rest
      · exfalso
        subst hwu
        have hev_full : st'.eval? (p₁.map Prod.fst ++ a :: rest) =
            some (st.nextId + rest.length) := by
          rw [BuilderState.eval?_eq_evalFrom?]
          have hev_p₁'' : st'.evalFrom? 0 (p₁.map Prod.fst) = some (lastNode p₁) := hev_p₁'
          rw [BuilderState.evalFrom?_append, hev_p₁'', Option.bind_some,
            BuilderState.evalFrom?_cons, htr_old (lastNode p₁) hp_mem a]
          simp only [and_self, ↓reduceIte, Option.bind_some]
          have hfr := heval_fresh 0 (Nat.zero_le _) rest
          simp only [add_zero, List.drop_zero, List.prefix_refl, ↓reduceIte] at hfr
          exact hfr
        have hnone_old : st.eval? (p₁.map Prod.fst ++ a :: rest) = none := by
          rw [BuilderState.eval?_eq_evalFrom?]
          have hev_p₁'' : st.evalFrom? 0 (p₁.map Prod.fst) = some (lastNode p₁) := hev_p₁
          rw [BuilderState.evalFrom?_append, hev_p₁'', Option.bind_some,
            BuilderState.evalFrom?_cons, hp_tr_none]
          rfl
        have hbad : some (st.nextId + rest.length) = none :=
          hev_full.symm.trans (heq.trans hnone_old)
        cases hbad
      · simp only [hwu, ↓reduceIte]
        rw [BuilderState.classify_eq_classifyFrom, BuilderState.classify_eq_classifyFrom,
          BuilderState.classifyFrom_eq_elim, BuilderState.classifyFrom_eq_elim, heq]
        cases h0 : st.evalFrom? 0 w with
        | none => rfl
        | some q => exact hlbl_old q (evalFrom?_mem_states hCore.closed hCore.zero_mem h0)
    · have hu1_eq : u₁ = p₁.map Prod.fst :=
        eq_prefix_of_eval?_eq_lastNode hCore.zero_mem hCore.closed hSpine p₁ (List.prefix_refl _)
          u₁ hu1
      subst hu1_eq; subst hw
      by_cases hlen : u₂.length = rest.length
      · have hu2_eq : u₂ = rest := by
          rcases hpre with ⟨t, ht⟩
          have htlen : t.length = 0 := by
            have := congrArg List.length ht; rw [List.length_append] at this; omega
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero htlen
          subst ht0
          simpa only [List.append_nil] using ht
        subst hu2_eq
        simp only [↓reduceIte]
        rw [BuilderState.classify_eq_classifyFrom, BuilderState.classifyFrom_eq_elim, hev,
          Option.elim_some, hlbl]
        simp
      · have hwu : p₁.map Prod.fst ++ a :: u₂ ≠ p₁.map Prod.fst ++ a :: rest := by
          intro hEq
          exact hlen (congrArg List.length (List.cons.inj (List.append_cancel_left hEq)).2)
        simp only [hwu, ↓reduceIte]
        rw [BuilderState.classify_eq_classifyFrom, BuilderState.classify_eq_classifyFrom,
          BuilderState.classifyFrom_eq_elim, BuilderState.classifyFrom_eq_elim, hev]
        have hnone_old : st.evalFrom? 0 (p₁.map Prod.fst ++ a :: u₂) = none := by
          rw [BuilderState.evalFrom?_append, hu1, Option.bind_some, BuilderState.evalFrom?_cons,
            hp_tr_none]
          rfl
        rw [hnone_old]
        have hne_end : st.nextId + u₂.length ≠ st.nextId + rest.length := by omega
        rw [Option.elim_some, Option.elim_none, hlbl,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne_end)]
        exact (hCore.fresh_clean (st.nextId + u₂.length) (by omega)).1
  have hcl_old : ∀ q ∈ st.states, ∀ w, st.classifyFrom q w ≠ .dontCare →
      st'.classifyFrom q w = st.classifyFrom q w := by
    intro q hq w hw
    rw [BuilderState.classifyFrom_eq_elim] at hw ⊢
    rw [BuilderState.classifyFrom_eq_elim]
    cases hev : st.evalFrom? q w with
    | none => simp [hev] at hw
    | some t =>
      rw [heval_old_eq w q hq (by rw [hev]; simp), hev, Option.elim_some, Option.elim_some]
      exact hlbl_old t (evalFrom?_mem_states hCore.closed hq hev)
  have hreg_cl_eq : ∀ q ∈ st.register, ∀ w, st'.classifyFrom q w = st.classifyFrom q w := by
    intro q hq w
    have hreg_ev : ∀ (u : List α) (s : ℕ), s ∈ st.register →
        st'.evalFrom? s u = st.evalFrom? s u := by
      intro u
      induction u with
      | nil => intro _ _; rfl
      | cons c u ih =>
        intro s hs
        rw [BuilderState.evalFrom?_cons, BuilderState.evalFrom?_cons,
          htr_old s (hCore.reg_sub hs) c]
        have hne : s ≠ lastNode p₁ := fun h ↦
          Finset.disjoint_left.mp hSpine.disj (h ▸ hs)
            (List.mem_toFinset.mpr (mem_spineNodes_lastNode p₁))
        simp only [hne, false_and, ↓reduceIte]
        cases htr : st.trans s c with
        | none => rfl
        | some t => exact ih t (hCore.reg_closed s hs c t htr)
    rw [BuilderState.classifyFrom_eq_elim, BuilderState.classifyFrom_eq_elim, hreg_ev w q hq]
    cases hev : st.evalFrom? q w with
    | none => rfl
    | some t =>
      rw [Option.elim_some, Option.elim_some]
      exact hlbl_old t (evalFrom?_mem_states hCore.closed (hCore.reg_sub hq) hev)
  have hCore' : BuilderCoreInv st' (U ++ [(p₁.map Prod.fst ++ a :: rest, b)]) hU' :=
    { zero_mem := by rw [hstates]; exact Finset.mem_union_left _ hCore.zero_mem
      reg_sub := by rw [hreg, hstates]; exact hCore.reg_sub.trans Finset.subset_union_left
      zero_not_reg := hreg ▸ hCore.zero_not_reg
      lt_next := fun q hq ↦ by
        rw [hstates, Finset.mem_union] at hq
        rw [hnext]
        rcases hq with hq | hq
        · have := hCore.lt_next q hq; omega
        · exact (hchain_lt q (List.mem_toFinset.mp hq)).2
      fresh_clean := fun q hq ↦ by
        rw [hnext] at hq
        have hq1 : st.nextId ≤ q := by omega
        have hne_end : q ≠ st.nextId + rest.length := by simp only [List.length_cons] at hq; omega
        refine ⟨by
            rw [hlbl, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_end)]
            exact (hCore.fresh_clean q hq1).1,
          fun c ↦ ?_⟩
        have hnot : ∀ v, (q, c, v) ∉ pathSteps (lastNode p₁) chain := by
          intro v hv
          have hq_in := (mem_pathSteps_nodes hv).1
          simp only [List.mem_cons] at hq_in
          rcases hq_in with rfl | hq_in
          · omega
          · have := (hchain_lt q hq_in).2; omega
        rw [hother q c hnot]
        exact (hCore.fresh_clean q hq1).2 c
      closed := fun q hq c t htr ↦ by
        rw [hstates, Finset.mem_union] at hq ⊢
        rcases hq with hq | hq
        · rw [htr_old q hq c] at htr
          split_ifs at htr with hpa
          · simp only [Option.some.injEq] at htr
            subst htr
            exact Or.inr (List.mem_toFinset.mpr (by simp [chain, freshChain_cons]))
          · exact Or.inl (hCore.closed q hq c t htr)
        · have hq_lt := hchain_lt q (List.mem_toFinset.mp hq)
          exact Or.inr (List.mem_toFinset.mpr
            (mem_pathSteps_nodes (hfresh_tr q hq_lt.1 hq_lt.2 c t htr)).2)
      reg_closed := fun q hq c t htr ↦ by
        rw [hreg] at hq ⊢
        have hne : q ≠ lastNode p₁ := fun h ↦
          Finset.disjoint_left.mp hSpine.disj (h ▸ hq)
            (List.mem_toFinset.mpr (mem_spineNodes_lastNode p₁))
        rw [htr_old q (hCore.reg_sub hq) c] at htr
        simp only [hne, false_and, ↓reduceIte] at htr
        exact hCore.reg_closed q hq c t htr
      recog := fun w ↦ by
        rw [hclassify_st' w, classify_sampleOfList_append_singleton hU' w]
        split_ifs with hwu
        · rfl
        · exact hCore.recog w
      reach := fun q hq ↦ by
        rw [hstates, Finset.mem_union] at hq
        rcases hq with hq | hq
        · rcases hCore.reach q hq with ⟨w, hw⟩
          rw [BuilderState.eval?_eq_evalFrom?] at hw
          exact ⟨w, (heval_old_eq w 0 hCore.zero_mem (by rw [hw]; simp)).trans hw⟩
        · have hq_lt := hchain_lt q (List.mem_toFinset.mp hq)
          let k := q - st.nextId
          have hk : k ≤ rest.length := by simp only [List.length_cons] at hq_lt; omega
          refine ⟨p₁.map Prod.fst ++ a :: rest.take k, ?_⟩
          rw [BuilderState.eval?_eq_evalFrom?]
          have hev_p₁'' : st'.evalFrom? 0 (p₁.map Prod.fst) = some (lastNode p₁) := hev_p₁'
          rw [BuilderState.evalFrom?_append, hev_p₁'', Option.bind_some,
            BuilderState.evalFrom?_cons, htr_old (lastNode p₁) hp_mem a]
          simp only [and_self, ↓reduceIte, Option.bind_some]
          have hfr := heval_fresh 0 (Nat.zero_le _) (rest.take k)
          simp only [add_zero, List.drop_zero, List.take_prefix, ↓reduceIte] at hfr
          rw [hfr, List.length_take, min_eq_left hk]
          congr 1; omega
      nonDead := fun _ q hq ↦ by
        rw [hstates, Finset.mem_union] at hq
        rcases hq with hq | hq
        · by_cases hU0 : U = []
          · rcases hUempty hU0 with ⟨hst0, hp10⟩
            rw [hst0, Finset.mem_singleton] at hq
            subst hq
            refine ⟨a :: rest, ?_⟩
            have h0p : (0 : ℕ) = lastNode p₁ := by rw [hp10]; rfl
            rw [BuilderState.classifyFrom_eq_elim, BuilderState.evalFrom?_cons, h0p,
              htr_old (lastNode p₁) hp_mem a]
            simp only [and_self, ↓reduceIte, Option.bind_some]
            have hfr := heval_fresh 0 (Nat.zero_le _) rest
            simp only [add_zero, List.drop_zero, List.prefix_refl, ↓reduceIte] at hfr
            rw [hfr, Option.elim_some, hlbl]
            simp
          · rcases hCore.nonDead hU0 q hq with ⟨v, hv⟩
            exact ⟨v, by rw [hcl_old q hq v hv]; exact hv⟩
        · have hq_lt := hchain_lt q (List.mem_toFinset.mp hq)
          let k := q - st.nextId
          have hk : k ≤ rest.length := by simp only [List.length_cons] at hq_lt; omega
          refine ⟨rest.drop k, ?_⟩
          rw [BuilderState.classifyFrom_eq_elim]
          have hqeq : q = st.nextId + k := by omega
          rw [hqeq, heval_fresh k hk (rest.drop k)]
          simp only [List.prefix_refl, ↓reduceIte, Option.elim_some, List.length_drop]
          have hadd : st.nextId + k + (rest.length - k) = st.nextId + rest.length := by omega
          rw [hadd, hlbl]
          simp
      reg_min := fun q₁ hq₁ q₂ hq₂ heq ↦ by
        rw [hreg] at hq₁ hq₂
        refine hCore.reg_min q₁ hq₁ q₂ hq₂ (fun v ↦ ?_)
        rw [← hreg_cl_eq q₁ hq₁ v, ← hreg_cl_eq q₂ hq₂ v]
        exact heq v }
  have hSpine' : BuilderSpineInv st' (p₁ ++ chain) :=
    { nodup := hnd'
      partition := hpart'
      disj := hdisj'
      edges := fun u c v hmem ↦ by
        rw [pathSteps_append_from_zero, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have hu_in : u ∈ st.states := by
            rw [hSpine.partition]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (mem_pathSteps_nodes h1).1)
          have hne : u ≠ lastNode p₁ := fst_ne_last_of_mem_pathSteps hSpine.nodup h1
          rw [htr_old u hu_in c]
          simp only [hne, false_and, ↓reduceIte]
          exact hSpine.edges u c v h1
        · exact hedges u c v h2
      no_in_zero := fun q hq c htr ↦ by
        rw [hstates, Finset.mem_union] at hq
        rcases hq with hq | hq
        · rw [htr_old q hq c] at htr
          split_ifs at htr with hpa
          · simp only [Option.some.injEq] at htr
            have hpos : 0 < st.nextId := hCore.lt_next 0 hCore.zero_mem; omega
          · exact hSpine.no_in_zero q hq c htr
        · have hq_lt := hchain_lt q (List.mem_toFinset.mp hq)
          have h0_in :=
            (hchain_lt 0 (mem_pathSteps_nodes (hfresh_tr q hq_lt.1 hq_lt.2 c 0 htr)).2).1
          have hpos : 0 < st.nextId := hCore.lt_next 0 hCore.zero_mem; omega
      unique_in := fun u c v hmem q hq d htr ↦ by
        rw [pathSteps_append_from_zero, List.mem_append] at hmem
        rw [hstates, Finset.mem_union] at hq
        rcases hmem with h1 | h2
        · have hv_st : v ∈ st.states := by
            rw [hSpine.partition]
            exact Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (mem_pathSteps_nodes h1).2))
          rcases hq with hq | hq
          · rw [htr_old q hq d] at htr
            split_ifs at htr with hpa
            · simp only [Option.some.injEq] at htr
              exact absurd (hCore.lt_next v hv_st) (by omega)
            · exact hSpine.unique_in u c v h1 q hq d htr
          · have hq_lt := hchain_lt q (List.mem_toFinset.mp hq)
            exact absurd (hCore.lt_next v hv_st)
              (not_lt_of_ge
                (hchain_lt v (mem_pathSteps_nodes (hfresh_tr q hq_lt.1 hq_lt.2 d v htr)).2).1)
        · have hv_ge : st.nextId ≤ v := (hchain_lt v (mem_pathSteps_nodes h2).2).1
          have hqd_mem : (q, d, v) ∈ pathSteps (lastNode p₁) chain := by
            rcases hq with hq | hq
            · rw [htr_old q hq d] at htr
              split_ifs at htr with hpa
              · rcases hpa with ⟨hqEq, hdEq⟩
                subst q; subst d
                simp only [Option.some.injEq] at htr; subst v
                simp [chain, freshChain_cons, pathSteps_cons]
              · exact absurd (hCore.lt_next v (hCore.closed q hq d v htr)) (not_lt_of_ge hv_ge)
            · have hq_lt := hchain_lt q (List.mem_toFinset.mp hq)
              exact hfresh_tr q hq_lt.1 hq_lt.2 d v htr
          exact pathSteps_freshChain_unique_in (a :: rest) st.nextId (lastNode p₁) hp_lt hqd_mem h2
      children_order := fun u c v hmem d t htr ↦ by
        rw [pathSteps_append_from_zero, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have hu_st : u ∈ st.states := by
            rw [hSpine.partition]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (mem_pathSteps_nodes h1).1)
          have hne : u ≠ lastNode p₁ := fst_ne_last_of_mem_pathSteps hSpine.nodup h1
          rw [htr_old u hu_st d] at htr
          simp only [hne, false_and, ↓reduceIte] at htr
          rw [hreg]
          exact hSpine.children_order u c v h1 d t htr
        · simp only [chain, freshChain_cons, pathSteps_cons, List.mem_cons, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl, rfl⟩ | h2
          · rw [htr_old (lastNode p₁) hp_mem d] at htr
            split_ifs at htr with hpa
            · simp only [Option.some.injEq] at htr
              exact Or.inr ⟨hpa.2, htr.symm⟩
            · rw [hreg]
              exact Or.inl ⟨hout_lt d t htr, hSpine.leaf_children_reg d t htr⟩
          · have hu_in := (mem_pathSteps_nodes h2).1
            have hu_lt : st.nextId ≤ u ∧ u < st.nextId + (a :: rest).length := by
              simp only [List.mem_cons] at hu_in
              rcases hu_in with rfl | hu_in
              · simp
              · have := (mem_freshChain_snd_iff (st.nextId + 1) rest u).mp hu_in
                simp only [List.length_cons]; omega
            exact Or.inr (pathSteps_freshChain_unique_out (a :: rest) st.nextId (lastNode p₁) hp_lt
              (hfresh_tr u hu_lt.1 hu_lt.2 d t htr) (List.mem_cons_of_mem _ h2))
      leaf_children_reg := fun c r htr ↦ by rw [hleaf_none c] at htr; cases htr }
  exact ⟨hCore', hSpine', hleaf_none⟩

end Papers.arxiv_2405_18871
