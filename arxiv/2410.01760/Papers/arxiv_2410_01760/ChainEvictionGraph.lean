module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.ColoredEvictionGraph

/-!
# Chain-Structured Colored Eviction Graphs (Lemma 6.8)

This module formalizes **Lemma 6.8 (`Lemma_ColoredErrorGraphExistence`, `main.tex:648–660`)**:
for any cache capacity `k > 0` and feasible execution `tr : CacheTrace k σ`, there exists an
edge-colored eviction graph `H : ColoredEvictionGraph tr` such that:
* Same-color edges share the same source vertex `i`.
* All edges of each color `col ∈ H.usedColors` can be ordered as `(i, j₀), …, (i, j_{d-1})` so
  that `(j₀, …, j_{d-1})` forms a chain (`IsChain tr`).
* The total number of colors is at most `3 · OPT`.
* `tr.obj ≤ 2 · OPT + |E|` (in fact we prove the sharper `tr.obj ≤ OPT + |E|` by maintaining the
  stronger reservation invariant that every reserved vertex `c` remains in `X(t).isoQ`, which
  eliminates the auxiliary counter `ψ` completely).

## Main results

* `Papers.arxiv_2410_01760.prev_evicted_or_first_req`: every cache miss is either the first
  occurrence of the requested page or triggered by a unique earlier eviction.
* `Papers.arxiv_2410_01760.lemma_coloredErrorGraphExistence_of_trace`,
  `Papers.arxiv_2410_01760.lemma_coloredErrorGraphExistence`: Lemma 6.8.
-/

public section

namespace Papers.arxiv_2410_01760

section ChainGraph

variable {α : Type*} [DecidableEq α] {k T : ℕ} {σ : Fin T → α}

/-! ### Triggering predecessor of a cache miss -/

/-- Every cache miss `t` of `tr` is either the first occurrence of page `σ t` (hence a miss for
every trace), or triggered by a unique earlier eviction `tr.evicted t' = some b'` with
`b'.val < t'.val < t.val` and `nextReq σ b' = t.val`. -/
theorem prev_evicted_or_first_req (tr : CacheTrace k σ) {t : Fin T} (hmiss : tr.isMiss t) :
    (∀ j : Fin T, j.val < t.val → σ j ≠ σ t) ∨
    ∃ b' t' : Fin T, b'.val < t'.val ∧ t'.val < t.val ∧
      tr.evicted t' = some b' ∧ nextReq σ b' = t.val := by
  classical
  let P : Finset (Fin T) := Finset.univ.filter fun j : Fin T ↦ j.val < t.val ∧ σ j = σ t
  by_cases hne : P.Nonempty
  · right
    let b' := P.max' hne
    have hb'_mem := Finset.mem_filter.mp (Finset.max'_mem P hne)
    have hb'_lt : b'.val < t.val := hb'_mem.2.1
    have hσb' : σ b' = σ t := hb'_mem.2.2
    have hνb' : nextReq σ b' = t.val := by
      have hle : nextReq σ b' ≤ t.val := nextReq_le_of_eq (Fin.lt_def.mpr hb'_lt) hσb'.symm
      by_contra hne_ν
      have hlt_ν : nextReq σ b' < t.val := by omega
      let s : Fin T := ⟨nextReq σ b', lt_trans hlt_ν t.isLt⟩
      have hbs : b'.val < s.val := lt_nextReq σ b'
      have hσs : σ s = σ t := (sigma_nextReq (lt_trans hlt_ν t.isLt)).trans hσb'
      have hs_mem : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_ν, hσs⟩
      have hle_max : s ≤ b' := Finset.le_max' P s hs_mem
      have : s.val ≤ b'.val := Fin.le_iff_val_le_val.mp hle_max
      omega
    have hb'_in_succ : b' ∈ tr.idxSet b'.succ := tr.mem_idxSet_succ_self b'
    have hb'_not_t : b' ∉ tr.idxSet t.castSucc := fun hm ↦
      (tr.isMiss_iff t).mp hmiss b' hm hσb'
    -- Find the earliest step `t' ∈ (b', t)` where `b' ∉ tr.idxSet t'.succ`
    have hbt_gt : b'.val + 1 < t.val := by
      by_contra hge
      have heq : b'.succ = t.castSucc := Fin.ext (by simp; omega)
      exact hb'_not_t (heq ▸ hb'_in_succ)
    let Q : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦
      b'.val < s.val ∧ s.val < t.val ∧ b' ∉ tr.idxSet s.succ
    have hQ_ne : Q.Nonempty := by
      let lastS : Fin T := ⟨t.val - 1, by omega⟩
      have hlast_succ : lastS.succ = t.castSucc := Fin.ext (by simp [lastS]; omega)
      refine ⟨lastS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [lastS]; omega,
        by dsimp [lastS]; omega, hlast_succ ▸ hb'_not_t⟩⟩
    let t' := Q.min' hQ_ne
    have ht'_mem := Finset.mem_filter.mp (Finset.min'_mem Q hQ_ne)
    obtain ⟨_, hb'_lt_t', ht'_lt_t, hb'_not_succ⟩ := ht'_mem
    have hb'_in_prev : b' ∈ tr.idxSet t'.castSucc := by
      by_cases h1 : t'.val = b'.val + 1
      · have heq : t'.castSucc = b'.succ := Fin.ext (by simp; omega)
        exact heq ▸ hb'_in_succ
      · let prevS : Fin T := ⟨t'.val - 1, by omega⟩
        have hprev_succ : prevS.succ = t'.castSucc := Fin.ext (by simp [prevS]; omega)
        rw [← hprev_succ]
        by_contra hnot
        have hmemQ : prevS ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp [prevS]; omega, by dsimp [prevS]; omega, hnot⟩
        have hle := Finset.min'_le Q prevS hmemQ
        have : t'.val ≤ prevS.val := Fin.le_iff_val_le_val.mp hle
        dsimp [prevS] at this; omega
    have hσ_ne : σ b' ≠ σ t' :=
      (sigma_ne_of_lt_of_lt_nextReq (Fin.lt_def.mpr hb'_lt_t') (by omega)).symm
    have hev_t' : tr.evicted t' = some b' := by
      by_cases hhit : ∃ j ∈ tr.idxSet t'.castSucc, σ j = σ t'
      · obtain ⟨j, hj, hσj⟩ := hhit
        have hidx := (tr.step_hit t' j hj hσj).2
        have hne_j : b' ≠ j := fun h ↦ hσ_ne (h ▸ hσj)
        exact absurd (hidx ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_j, hb'_in_prev⟩))
          hb'_not_succ
      · push Not at hhit
        by_cases hlt_k : (tr.idxSet t'.castSucc).card < k
        · have hidx := (tr.step_insert t' hhit hlt_k).2
          exact absurd (hidx ▸ Finset.mem_insert_of_mem hb'_in_prev) hb'_not_succ
        · obtain ⟨a, _, heva, hidx⟩ := tr.step_evict t' hhit (Nat.le_of_not_lt hlt_k)
          by_cases hba : b' = a
          · exact hba ▸ heva
          · exact absurd (hidx ▸ Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hba, hb'_in_prev⟩)) hb'_not_succ
    exact ⟨b', t', hb'_lt_t', ht'_lt_t, hev_t', hνb'⟩
  · left
    intro j hj hσj
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hσj⟩⟩

/-! ### Dynamic reservation & chain-coloring state for Lemma 6.8 -/

/-- State of the chain-structured reservation and edge-coloring construction at time `m`. -/
private structure ChainState (optTr tr : CacheTrace k σ) (m : Fin (T + 1)) where
  /-- Active reservation matching `X̃(m)` between `X(m).isoA` and `X(m).isoQ`. -/
  res : Finset (Fin T × Fin T)
  res_left_isoA : ∀ e ∈ res, e.1 ∈ (matchingSeq optTr tr m).isoA
  res_right_isoQ : ∀ e ∈ res, e.2 ∈ (matchingSeq optTr tr m).isoQ
  res_left_inj : ∀ e₁ ∈ res, ∀ e₂ ∈ res, e₁.1 = e₂.1 → e₁ = e₂
  res_right_inj : ∀ e₁ ∈ res, ∀ e₂ ∈ res, e₁.2 = e₂.2 → e₁ = e₂
  /-- Eviction-graph edges added before time `m`. -/
  edges : Finset (Fin T × Fin T)
  edge_valid : ∀ e ∈ edges, ∃ t : Fin T, t.val < m.val ∧
    tr.evicted t = some e.2 ∧ e.1 ∈ tr.idxSet t.castSucc ∧ nextReq σ e.2 < nextReq σ e.1
  inDegree_le_one : ∀ i₁ i₂ j, (i₁, j) ∈ edges → (i₂, j) ∈ edges → i₁ = i₂
  card_edges : edges.card =
    (Finset.univ.filter fun s : Fin T ↦
      s.val < m.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome).card
  /-- Color assignment and set of used colors (`col = t₀.val < m.val`). -/
  color : Fin T × Fin T → ℕ
  usedColors : Finset ℕ
  color_mem : ∀ e ∈ edges, color e ∈ usedColors
  color_lt : ∀ col ∈ usedColors, col < m.val
  same_source : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, color e₁ = color e₂ → e₁.1 = e₂.1
  /-- Source vertex and reversed target chain `[b_d, …, b_1]` for each color `col ∈ usedColors`. -/
  chainSrc : ℕ → Fin T
  revChain : ℕ → List (Fin T)
  revChain_ne_nil : ∀ col ∈ usedColors, revChain col ≠ []
  revChain_nodup : ∀ col ∈ usedColors, (revChain col).Nodup
  revChain_triggers : ∀ col ∈ usedColors, ∀ (r : ℕ) (hr : r + 1 < (revChain col).length),
    Triggers tr ((revChain col)[r + 1]) ((revChain col)[r])
  revChain_mem_iff : ∀ col ∈ usedColors, ∀ e : Fin T × Fin T,
    (e ∈ edges ∧ color e = col) ↔ (e.1 = chainSrc col ∧ e.2 ∈ revChain col)
  /-- Per-mistake-step record `stepRes t' = some (b', h', c, col')`. -/
  stepRes : Fin T → Option (Fin T × Fin T × Fin T × ℕ)
  stepRes_isSome_iff : ∀ t' : Fin T,
    (stepRes t').isSome ↔ t'.val < m.val ∧ (matchingStepAt optTr tr t').mistakePair.isSome
  stepRes_spec : ∀ t' b' h' c col', stepRes t' = some (b', h', c, col') →
    t'.val < m.val ∧ (matchingStepAt optTr tr t').mistakePair = some (h', b') ∧
    (c, b') ∈ edges ∧ color (c, b') = col' ∧ col' ∈ usedColors ∧ chainSrc col' = c ∧
    c ∈ (matchingSeq optTr tr t'.succ).isoQ
  /-- Every active reservation `(h', c) ∈ res` is owned by a mistake step `t'` whose evicted target
  `b'` is the current head of `revChain col'`. -/
  res_owner : ∀ e ∈ res, ∃ t' b' col',
    stepRes t' = some (b', e.1, e.2, col') ∧ (revChain col').head? = some b'
  /-- Steps `< m` at which a brand-new color was created. -/
  newColorSteps : Finset (Fin T)
  usedColors_eq : usedColors = newColorSteps.image Fin.val
  newColorSteps_lt : ∀ t ∈ newColorSteps,
    t.val < m.val ∧ (matchingStepAt optTr tr t).mistakePair.isSome

/-- Initial empty state at `m = 0`. -/
private def chainInit (optTr tr : CacheTrace k σ) (hT : 0 < T) : ChainState optTr tr 0 where
  res := ∅
  res_left_isoA _ h := absurd h (Finset.notMem_empty _)
  res_right_isoQ _ h := absurd h (Finset.notMem_empty _)
  res_left_inj _ h := absurd h (Finset.notMem_empty _)
  res_right_inj _ h := absurd h (Finset.notMem_empty _)
  edges := ∅
  edge_valid _ h := absurd h (Finset.notMem_empty _)
  inDegree_le_one _ _ _ h := absurd h (Finset.notMem_empty _)
  card_edges := by simp
  color _ := 0
  usedColors := ∅
  color_mem _ h := absurd h (Finset.notMem_empty _)
  color_lt _ h := absurd h (Finset.notMem_empty _)
  same_source _ h := absurd h (Finset.notMem_empty _)
  chainSrc _ := ⟨0, hT⟩
  revChain _ := []
  revChain_ne_nil _ h := absurd h (Finset.notMem_empty _)
  revChain_nodup _ h := absurd h (Finset.notMem_empty _)
  revChain_triggers _ h := absurd h (Finset.notMem_empty _)
  revChain_mem_iff _ h := absurd h (Finset.notMem_empty _)
  stepRes _ := none
  stepRes_isSome_iff _ := by simp
  stepRes_spec _ _ _ _ _ h := by cases h
  res_owner _ h := absurd h (Finset.notMem_empty _)
  newColorSteps := ∅
  usedColors_eq := by simp
  newColorSteps_lt _ h := absurd h (Finset.notMem_empty _)

/-- Filtered surviving reservations from `st` to step `t.succ`. -/
private noncomputable def chainResBase {optTr tr : CacheTrace k σ} {t : Fin T}
    (st : ChainState optTr tr t.castSucc) : Finset (Fin T × Fin T) := by
  classical
  exact st.res.filter fun e ↦
    e.1 ∈ optTr.idxSet t.succ ∧ e.2 ∈ (matchingSeq optTr tr t.succ).isoQ

/-- Condition for extending an active chain reservation at step `t`: `b'` (evicted at `t'`)
triggers step `t`, `(h', c)` is still reserved in `st.res` just before step `t`, and `c` remains
isolated in `X(t+1)`. -/
private def ChainExtCond {optTr tr : CacheTrace k σ} {t : Fin T}
    (st : ChainState optTr tr t.castSucc) : Prop :=
  ∃ (b' t' h' c : Fin T) (col' : ℕ),
    t'.val < t.val ∧ tr.evicted t' = some b' ∧ nextReq σ b' = t.val ∧
    st.stepRes t' = some (b', h', c, col') ∧ (h', c) ∈ st.res ∧
    c ∈ (matchingSeq optTr tr t.succ).isoQ

/-- Helper for one step of the chain-colored eviction graph construction, matching structurally on
`mp` so each branch reduces definitionally without `Eq.rec`. -/
private noncomputable def chainStepAux (optTr tr : CacheTrace k σ) (t : Fin T)
    (st : ChainState optTr tr t.castSucc) :
    (mp : Option (Fin T × Fin T)) → (matchingStepAt optTr tr t).mistakePair = mp →
    ChainState optTr tr t.succ := by
  classical
  intro mp hmp
  let resBase := chainResBase st
  have hresBase_isoA : ∀ e ∈ resBase, e.1 ∈ (matchingSeq optTr tr t.succ).isoA := by
    intro e he
    obtain ⟨he_res, he1, _⟩ := Finset.mem_filter.mp he
    rw [matchingSeq_succ]
    exact Finset.mem_sdiff.mpr
      ⟨he1, (matchingStepAt optTr tr t).left_iso_preserved e.1 (st.res_left_isoA e he_res)⟩
  have hresBase_isoQ : ∀ e ∈ resBase, e.2 ∈ (matchingSeq optTr tr t.succ).isoQ :=
    fun e he ↦ (Finset.mem_filter.mp he).2.2
  have hresBase_linj : ∀ e₁ ∈ resBase, ∀ e₂ ∈ resBase, e₁.1 = e₂.1 → e₁ = e₂ :=
    fun e₁ h₁ e₂ h₂ ↦ st.res_left_inj e₁ (Finset.mem_filter.mp h₁).1 e₂
      (Finset.mem_filter.mp h₂).1
  have hresBase_rinj : ∀ e₁ ∈ resBase, ∀ e₂ ∈ resBase, e₁.2 = e₂.2 → e₁ = e₂ :=
    fun e₁ h₁ e₂ h₂ ↦ st.res_right_inj e₁ (Finset.mem_filter.mp h₁).1 e₂
      (Finset.mem_filter.mp h₂).1
  have hfilt_card :
      (Finset.univ.filter fun s : Fin T ↦
        s.val < t.succ.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome).card =
      (Finset.univ.filter fun s : Fin T ↦
        s.val < t.castSucc.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome).card +
      if (matchingStepAt optTr tr t).mistakePair.isSome then 1 else 0 := by
    have hsub :
        (Finset.univ.filter fun s : Fin T ↦
          s.val < t.succ.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome) =
        (Finset.univ.filter fun s : Fin T ↦
          s.val < t.castSucc.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome) ∪
        (if (matchingStepAt optTr tr t).mistakePair.isSome then {t} else ∅) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_succ, Fin.val_castSucc]
      by_cases hst : s = t
      · subst hst; by_cases hm : (matchingStepAt optTr tr s).mistakePair.isSome <;> simp [hm]
      · have hne : s.val ≠ t.val := fun h ↦ hst (Fin.ext h)
        by_cases hm : (matchingStepAt optTr tr t).mistakePair.isSome <;> simp [hm, hst] <;> omega
    rw [hsub, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      have hlt := (Finset.mem_filter.mp hs₁).2.1
      split_ifs at hs₂ with hm
      · simp only [Finset.mem_singleton] at hs₂; subst hs₂; exact Nat.lt_irrefl _ hlt
      · exact absurd hs₂ (Finset.notMem_empty s)
  cases mp with
  | none =>
    exact
      { res := resBase
        res_left_isoA := hresBase_isoA
        res_right_isoQ := hresBase_isoQ
        res_left_inj := hresBase_linj
        res_right_inj := hresBase_rinj
        edges := st.edges
        edge_valid := fun e he ↦ by
          obtain ⟨s, hs, h1, h2, h3⟩ := st.edge_valid e he
          exact ⟨s, lt_trans hs (by simp), h1, h2, h3⟩
        inDegree_le_one := st.inDegree_le_one
        card_edges := by rw [st.card_edges, hfilt_card, hmp]; simp
        color := st.color
        usedColors := st.usedColors
        color_mem := st.color_mem
        color_lt := fun col hcol ↦ lt_trans (st.color_lt col hcol) (by simp)
        same_source := st.same_source
        chainSrc := st.chainSrc
        revChain := st.revChain
        revChain_ne_nil := st.revChain_ne_nil
        revChain_nodup := st.revChain_nodup
        revChain_triggers := st.revChain_triggers
        revChain_mem_iff := st.revChain_mem_iff
        stepRes := st.stepRes
        stepRes_isSome_iff := fun t' ↦ by
          rw [st.stepRes_isSome_iff]
          by_cases h : t' = t
          · subst h; simp [hmp]
          · have hne : t'.val ≠ t.val := fun heq ↦ h (Fin.ext heq)
            simp only [Fin.val_castSucc, Fin.val_succ]; constructor <;>
              · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        stepRes_spec := fun t' b' h' c col' hs ↦ by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.stepRes_spec t' b' h' c col' hs
          exact ⟨lt_trans h1 (by simp), h2, h3, h4, h5, h6, h7⟩
        res_owner := fun e he ↦ st.res_owner e (Finset.mem_filter.mp he).1
        newColorSteps := st.newColorSteps
        usedColors_eq := st.usedColors_eq
        newColorSteps_lt := fun s hs ↦ by
          obtain ⟨h1, h2⟩ := st.newColorSteps_lt s hs
          exact ⟨lt_trans h1 (by simp), h2⟩ }
  | some p =>
    let h_b := p.1
    let b := p.2
    have hmp' : (matchingStepAt optTr tr t).mistakePair = some (h_b, b) := hmp
    obtain ⟨hevQ, hmatch_hb, hhb_iso_next, hall_isoQ⟩ :=
      (matchingStepAt optTr tr t).mistake_spec h_b b hmp'
    have hhb_iso_succ : h_b ∈ (matchingSeq optTr tr t.succ).isoA := by
      rwa [matchingSeq_succ]
    have hhb_not_resBase : h_b ∉ resBase.image Prod.fst := by
      intro hmem
      obtain ⟨e, he, he1⟩ := Finset.mem_image.mp hmem
      have he1_iso := st.res_left_isoA e (Finset.mem_filter.mp he).1
      rw [he1] at he1_iso
      exact (Finset.mem_sdiff.mp he1_iso).2
        (Finset.mem_image.mpr ⟨(h_b, b), hmatch_hb, rfl⟩)
    have hnot_in_edges : ∀ i : Fin T, (i, b) ∉ st.edges := by
      intro i hi
      obtain ⟨s, hs, hevs, _, _⟩ := st.edge_valid (i, b) hi
      have heq := tr.eq_of_evicted_eq_some hevs hevQ
      subst heq; simp only [Fin.val_castSucc] at hs; exact Nat.lt_irrefl _ hs
    by_cases hext : ChainExtCond st
    · -- **Extend branch**: replace `(h', c)` with `(h_b, c)` and extend color `col'`
      let b' := Classical.choose hext
      have h1 := Classical.choose_spec hext
      let t' := Classical.choose h1
      have h2 := Classical.choose_spec h1
      let h' := Classical.choose h2
      have h3 := Classical.choose_spec h2
      let c := Classical.choose h3
      have h4 := Classical.choose_spec h3
      let col' := Classical.choose h4
      obtain ⟨ht'_lt, hev_b', hν_b', hsr_t', hhc_res, hc_isoQ⟩ := Classical.choose_spec h4
      obtain ⟨_, hmp_t', hcb'_edge, hcb'_col, hcol'_mem, hsrc_col', _⟩ :=
        st.stepRes_spec t' b' h' c col' hsr_t'
      -- Confirm `(st.revChain col').head? = some b'` via `st.res_owner` + `mistakePair_left_unique`
      have hhead : (st.revChain col').head? = some b' := by
        obtain ⟨t₀, b₀, col₀, hsr_t₀, hhd₀⟩ := st.res_owner (h', c) hhc_res
        have hmp_t₀ := (st.stepRes_spec t₀ b₀ h' c col₀ hsr_t₀).2.1
        have ht_eq : t₀ = t' := mistakePair_left_unique optTr tr hmp_t₀ hmp_t' rfl
        rw [ht_eq, hsr_t'] at hsr_t₀
        simp only [Option.some.injEq, Prod.mk.injEq] at hsr_t₀
        rcases hsr_t₀ with ⟨hb_eq, _, _, hcol_eq⟩
        change b' = b₀ at hb_eq
        change col' = col₀ at hcol_eq
        rwa [hcol_eq, hb_eq]
      have hc_isoQ' : c ∈ (matchingStepAt optTr tr t).next.isoQ := by rwa [← matchingSeq_succ]
      obtain ⟨hc_mem_prev, hν_lt⟩ := hall_isoQ c hc_isoQ'
      have htrig : Triggers tr b' b :=
        ⟨⟨t', hev_b'⟩, ⟨hν_b'.symm ▸ t.isLt, by convert hevQ⟩⟩
      let resNext := insert (h_b, c) (resBase.erase (h', c))
      let edgesNext := insert (c, b) st.edges
      let colorNext := Function.update st.color (c, b) col'
      let revChainNext := Function.update st.revChain col' (b :: st.revChain col')
      let stepResNext := Function.update st.stepRes t (some (b, h_b, c, col'))
      have hb_not_rev : b ∉ st.revChain col' := by
        intro hmem
        have hedge := ((st.revChain_mem_iff col' hcol'_mem (c, b)).mpr ⟨hsrc_col'.symm, hmem⟩).1
        exact hnot_in_edges c hedge
      refine
        { res := resNext
          res_left_isoA := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact hhb_iso_succ
            · exact hresBase_isoA e (Finset.mem_of_mem_erase he')
          res_right_isoQ := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact hc_isoQ
            · exact hresBase_isoQ e (Finset.mem_of_mem_erase he')
          res_left_inj := fun e₁ h₁ e₂ h₂ heq ↦ by
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rfl
            · exact absurd (Finset.mem_image.mpr ⟨e₂, Finset.mem_of_mem_erase h₂', heq.symm⟩)
                hhb_not_resBase
            · exact absurd (Finset.mem_image.mpr ⟨e₁, Finset.mem_of_mem_erase h₁', heq⟩)
                hhb_not_resBase
            · exact hresBase_linj e₁ (Finset.mem_of_mem_erase h₁') e₂
                (Finset.mem_of_mem_erase h₂') heq
          res_right_inj := fun e₁ h₁ e₂ h₂ heq ↦ by
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rfl
            · exact absurd (st.res_right_inj e₂
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase h₂')).1 (h', c) hhc_res heq.symm)
                (Finset.ne_of_mem_erase h₂')
            · exact absurd (st.res_right_inj e₁
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase h₁')).1 (h', c) hhc_res heq)
                (Finset.ne_of_mem_erase h₁')
            · exact hresBase_rinj e₁ (Finset.mem_of_mem_erase h₁') e₂
                (Finset.mem_of_mem_erase h₂') heq
          edges := edgesNext
          edge_valid := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨t, by simp, hevQ, hc_mem_prev, hν_lt⟩
            · obtain ⟨s, hs, h1, h2, h3⟩ := st.edge_valid e he'
              exact ⟨s, lt_trans hs (by simp), h1, h2, h3⟩
          inDegree_le_one := fun i₁ i₂ j h₁ h₂ ↦ by
            rcases Finset.mem_insert.mp h₁ with he₁ | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with he₂ | h₂'
            · exact (Prod.mk.inj he₁).1.trans (Prod.mk.inj he₂).1.symm
            · exact absurd ((Prod.mk.inj he₁).2 ▸ h₂') (hnot_in_edges i₂)
            · exact absurd ((Prod.mk.inj he₂).2 ▸ h₁') (hnot_in_edges i₁)
            · exact st.inDegree_le_one i₁ i₂ j h₁' h₂'
          card_edges := by
            rw [Finset.card_insert_of_notMem (hnot_in_edges c), st.card_edges, hfilt_card, hmp]
            simp
          color := colorNext
          usedColors := st.usedColors
          color_mem := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · simpa [colorNext] using hcol'_mem
            · have hne : e ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ he')
              simpa [colorNext, hne] using st.color_mem e he'
          color_lt := fun col hcol ↦ lt_trans (st.color_lt col hcol) (by simp)
          same_source := fun e₁ h₁ e₂ h₂ hcol ↦ by
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rfl
            · have hne₂ : e₂ ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ h₂')
              simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hcol
              exact st.same_source (c, b') hcb'_edge e₂ h₂' (hcb'_col.trans hcol)
            · have hne₁ : e₁ ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ h₁')
              simp only [colorNext, Function.update_self, Function.update_of_ne hne₁] at hcol
              exact st.same_source e₁ h₁' (c, b') hcb'_edge (hcol.trans hcb'_col.symm)
            · have hne₁ : e₁ ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ h₁')
              have hne₂ : e₂ ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ h₂')
              simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
              exact st.same_source e₁ h₁' e₂ h₂' hcol
          chainSrc := st.chainSrc
          revChain := revChainNext
          revChain_ne_nil := fun col hcol ↦ by
            by_cases hc : col = col'
            · rw [hc]; simp [revChainNext]
            · simpa [revChainNext, hc] using st.revChain_ne_nil col hcol
          revChain_nodup := fun col hcol ↦ by
            by_cases hc : col = col'
            · rw [hc]
              simp only [revChainNext, Function.update_self, List.nodup_cons]
              exact ⟨hb_not_rev, st.revChain_nodup col' hcol'_mem⟩
            · simpa [revChainNext, hc] using st.revChain_nodup col hcol
          revChain_triggers := fun col hcol r hr ↦ by
            by_cases hc : col = col'
            · subst col
              simp only [revChainNext, Function.update_self] at hr ⊢
              cases r with
              | zero =>
                have hpos : 0 < (st.revChain col').length :=
                  List.length_pos_of_ne_nil (st.revChain_ne_nil col' hcol'_mem)
                have h0 : (st.revChain col')[0] = b' := by
                  have hget : (st.revChain col')[0]? = some (st.revChain col')[0] :=
                    List.getElem?_eq_getElem hpos
                  rw [← List.head?_eq_getElem?, hhead] at hget
                  exact Option.some.inj hget.symm
                simpa [h0] using htrig
              | succ r' =>
                have hr' : r' + 1 < (st.revChain col').length := by simp at hr; omega
                simpa using st.revChain_triggers col' hcol'_mem r' hr'
            · simp only [revChainNext, Function.update_of_ne hc] at hr ⊢
              exact st.revChain_triggers col hcol r hr
          revChain_mem_iff := fun col hcol e ↦ by
            by_cases hc : col = col'
            · rw [hc]
              simp only [revChainNext, Function.update_self, List.mem_cons]
              constructor
              · rintro ⟨he, hce⟩
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact ⟨hsrc_col'.symm, Or.inl rfl⟩
                · have hne : e ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ he')
                  simp only [colorNext, Function.update_of_ne hne] at hce
                  obtain ⟨hs, hm⟩ := (st.revChain_mem_iff col' hcol'_mem e).mp ⟨he', hce⟩
                  exact ⟨hs, Or.inr hm⟩
              · rintro ⟨hs, hm | hm⟩
                · have heq : e = (c, b) := Prod.ext (hs.trans hsrc_col') hm
                  rw [heq]; exact ⟨Finset.mem_insert_self _ _, by simp [colorNext]⟩
                · obtain ⟨he', hce⟩ := (st.revChain_mem_iff col' hcol'_mem e).mpr ⟨hs, hm⟩
                  have hne : e ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ he')
                  exact ⟨Finset.mem_insert_of_mem he', by simp [colorNext, hne, hce]⟩
            · simp only [revChainNext, Function.update_of_ne hc]
              constructor
              · rintro ⟨he, hce⟩
                rcases Finset.mem_insert.mp he with rfl | he'
                · simp only [colorNext, Function.update_self] at hce
                  exact absurd hce.symm hc
                · have hne : e ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ he')
                  simp only [colorNext, Function.update_of_ne hne] at hce
                  exact (st.revChain_mem_iff col hcol e).mp ⟨he', hce⟩
              · intro h
                obtain ⟨he', hce⟩ := (st.revChain_mem_iff col hcol e).mpr h
                have hne : e ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ he')
                exact ⟨Finset.mem_insert_of_mem he', by simp [colorNext, hne, hce]⟩
          stepRes := stepResNext
          stepRes_isSome_iff := fun s ↦ by
            by_cases hst : s = t
            · subst hst; simp [stepResNext, hmp]
            · have hne : s.val ≠ t.val := fun heq ↦ hst (Fin.ext heq)
              simp only [stepResNext, Function.update_of_ne hst, st.stepRes_isSome_iff,
                Fin.val_castSucc, Fin.val_succ]
              constructor <;> · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          stepRes_spec := fun s b₀ h₀ c₀ col₀ hs ↦ by
            by_cases hst : s = t
            · subst hst
              simp only [stepResNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by simp, hmp', Finset.mem_insert_self _ _, by simp [colorNext],
                hcol'_mem, hsrc_col', hc_isoQ⟩
            · simp only [stepResNext, Function.update_of_ne hst] at hs
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.stepRes_spec s b₀ h₀ c₀ col₀ hs
              have hne : (c₀, b₀) ≠ (c, b) := fun h ↦ hnot_in_edges c (h ▸ h3)
              exact ⟨lt_trans h1 (by simp), h2, Finset.mem_insert_of_mem h3,
                by simp [colorNext, hne, h4], h5, h6, h7⟩
          res_owner := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨t, b, col', by simp [stepResNext], by simp [revChainNext]⟩
            · have he_base := Finset.mem_of_mem_erase he'
              obtain ⟨t₀, b₀, col₀, hsr_t₀, hhd₀⟩ := st.res_owner e (Finset.mem_filter.mp he_base).1
              have hne_t : t₀ ≠ t := by
                intro h; subst h
                have := (st.stepRes_spec t₀ b₀ e.1 e.2 col₀ hsr_t₀).1
                simp only [Fin.val_castSucc] at this; exact Nat.lt_irrefl _ this
              have hne_c : e.2 ≠ c := fun h ↦
                Finset.ne_of_mem_erase he'
                  (st.res_right_inj e (Finset.mem_filter.mp he_base).1 (h', c) hhc_res h)
              have hne_col : col₀ ≠ col' := by
                intro h
                have hs1 := (st.stepRes_spec t₀ b₀ e.1 e.2 col₀ hsr_t₀).2.2.2.2.2.1
                rw [h] at hs1
                exact hne_c (hs1.symm.trans hsrc_col')
              exact ⟨t₀, b₀, col₀, by simp [stepResNext, hne_t, hsr_t₀],
                by simp [revChainNext, hne_col, hhd₀]⟩
          newColorSteps := st.newColorSteps
          usedColors_eq := st.usedColors_eq
          newColorSteps_lt := fun s hs ↦ by
            obtain ⟨h1, h2⟩ := st.newColorSteps_lt s hs
            exact ⟨lt_trans h1 (by simp), h2⟩ }
    · -- **New-color branch**: pick an unreserved isolated vertex `x ∈ X(t+1).isoQ \ resBase.snd`
      have hsub_isoA : resBase.image Prod.fst ⊆ (matchingSeq optTr tr t.succ).isoA.erase h_b := by
        intro a ha
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hhb_not_resBase (heq ▸ ha), hresBase_isoA e he⟩
      have hcard_lt : (resBase.image Prod.snd).card < (matchingSeq optTr tr t.succ).isoQ.card := by
        have h1 : (resBase.image Prod.fst).card = resBase.card :=
          Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ ↦ hresBase_linj e₁ h₁ e₂ h₂
        have h2 : (resBase.image Prod.snd).card = resBase.card :=
          Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ ↦ hresBase_rinj e₁ h₁ e₂ h₂
        have h3 : (resBase.image Prod.fst).card ≤
            ((matchingSeq optTr tr t.succ).isoA.erase h_b).card := Finset.card_le_card hsub_isoA
        have h4 := Finset.card_erase_add_one hhb_iso_succ
        have h5 := (matchingSeq optTr tr t.succ).card_isoA_eq_card_isoQ
        omega
      have hunres_ne : ((matchingSeq optTr tr t.succ).isoQ \ resBase.image Prod.snd).Nonempty := by
        rw [← Finset.card_pos]
        have hle := Finset.card_le_card_sdiff_add_card (s := (matchingSeq optTr tr t.succ).isoQ)
          (t := resBase.image Prod.snd)
        omega
      let x := Classical.choose hunres_ne
      have hx_spec := Finset.mem_sdiff.mp (Classical.choose_spec hunres_ne)
      have hx_isoQ : x ∈ (matchingSeq optTr tr t.succ).isoQ := hx_spec.1
      have hx_unres : x ∉ resBase.image Prod.snd := hx_spec.2
      have hx_isoQ' : x ∈ (matchingStepAt optTr tr t).next.isoQ := by rwa [← matchingSeq_succ]
      obtain ⟨hx_mem_prev, hν_lt⟩ := hall_isoQ x hx_isoQ'
      have hcol_not_mem : t.val ∉ st.usedColors := fun hm ↦
        Nat.lt_irrefl t.val (st.color_lt t.val hm)
      let resNext := insert (h_b, x) resBase
      let edgesNext := insert (x, b) st.edges
      let colorNext := Function.update st.color (x, b) t.val
      let usedColorsNext := insert t.val st.usedColors
      let chainSrcNext := Function.update st.chainSrc t.val x
      let revChainNext := Function.update st.revChain t.val [b]
      let stepResNext := Function.update st.stepRes t (some (b, h_b, x, t.val))
      let newColorStepsNext := insert t st.newColorSteps
      refine
        { res := resNext
          res_left_isoA := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact hhb_iso_succ
            · exact hresBase_isoA e he'
          res_right_isoQ := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact hx_isoQ
            · exact hresBase_isoQ e he'
          res_left_inj := fun e₁ h₁ e₂ h₂ heq ↦ by
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rfl
            · exact absurd (Finset.mem_image.mpr ⟨e₂, h₂', heq.symm⟩) hhb_not_resBase
            · exact absurd (Finset.mem_image.mpr ⟨e₁, h₁', heq⟩) hhb_not_resBase
            · exact hresBase_linj e₁ h₁' e₂ h₂' heq
          res_right_inj := fun e₁ h₁ e₂ h₂ heq ↦ by
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rfl
            · exact absurd (Finset.mem_image.mpr ⟨e₂, h₂', heq.symm⟩) hx_unres
            · exact absurd (Finset.mem_image.mpr ⟨e₁, h₁', heq⟩) hx_unres
            · exact hresBase_rinj e₁ h₁' e₂ h₂' heq
          edges := edgesNext
          edge_valid := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨t, by simp, hevQ, hx_mem_prev, hν_lt⟩
            · obtain ⟨s, hs, h1, h2, h3⟩ := st.edge_valid e he'
              exact ⟨s, lt_trans hs (by simp), h1, h2, h3⟩
          inDegree_le_one := fun i₁ i₂ j h₁ h₂ ↦ by
            rcases Finset.mem_insert.mp h₁ with he₁ | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with he₂ | h₂'
            · exact (Prod.mk.inj he₁).1.trans (Prod.mk.inj he₂).1.symm
            · exact absurd ((Prod.mk.inj he₁).2 ▸ h₂') (hnot_in_edges i₂)
            · exact absurd ((Prod.mk.inj he₂).2 ▸ h₁') (hnot_in_edges i₁)
            · exact st.inDegree_le_one i₁ i₂ j h₁' h₂'
          card_edges := by
            rw [Finset.card_insert_of_notMem (hnot_in_edges x), st.card_edges, hfilt_card, hmp]
            simp
          color := colorNext
          usedColors := usedColorsNext
          color_mem := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · simp [colorNext, usedColorsNext]
            · have hne : e ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ he')
              exact Finset.mem_insert_of_mem (by simpa [colorNext, hne] using st.color_mem e he')
          color_lt := fun col hcol ↦ by
            rcases Finset.mem_insert.mp hcol with rfl | hcol'
            · simp
            · exact lt_trans (st.color_lt col hcol') (by simp)
          same_source := fun e₁ h₁ e₂ h₂ hcol ↦ by
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · rfl
            · have hne₂ : e₂ ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ h₂')
              simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hcol
              exact absurd (hcol ▸ st.color_mem e₂ h₂') hcol_not_mem
            · have hne₁ : e₁ ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ h₁')
              simp only [colorNext, Function.update_self, Function.update_of_ne hne₁] at hcol
              exact absurd (hcol.symm ▸ st.color_mem e₁ h₁') hcol_not_mem
            · have hne₁ : e₁ ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ h₁')
              have hne₂ : e₂ ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ h₂')
              simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
              exact st.same_source e₁ h₁' e₂ h₂' hcol
          chainSrc := chainSrcNext
          revChain := revChainNext
          revChain_ne_nil := fun col hcol ↦ by
            rcases Finset.mem_insert.mp hcol with rfl | hcol'
            · simp [revChainNext]
            · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
              simpa [revChainNext, hne] using st.revChain_ne_nil col hcol'
          revChain_nodup := fun col hcol ↦ by
            rcases Finset.mem_insert.mp hcol with rfl | hcol'
            · simp [revChainNext]
            · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
              simpa [revChainNext, hne] using st.revChain_nodup col hcol'
          revChain_triggers := fun col hcol r hr ↦ by
            rcases Finset.mem_insert.mp hcol with rfl | hcol'
            · simp [revChainNext] at hr
            · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
              simp only [revChainNext, Function.update_of_ne hne] at hr ⊢
              exact st.revChain_triggers col hcol' r hr
          revChain_mem_iff := fun col hcol e ↦ by
            rcases Finset.mem_insert.mp hcol with rfl | hcol'
            · simp only [chainSrcNext, revChainNext, Function.update_self, List.mem_singleton]
              constructor
              · rintro ⟨he, hce⟩
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact ⟨rfl, rfl⟩
                · have hne : e ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ he')
                  simp only [colorNext, Function.update_of_ne hne] at hce
                  exact absurd (hce ▸ st.color_mem e he') hcol_not_mem
              · rintro ⟨h1, h2⟩
                have heq : e = (x, b) := Prod.ext h1 h2
                subst heq; exact ⟨Finset.mem_insert_self _ _, by simp [colorNext]⟩
            · have hne_col : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
              simp only [chainSrcNext, revChainNext, Function.update_of_ne hne_col]
              constructor
              · rintro ⟨he, hce⟩
                rcases Finset.mem_insert.mp he with rfl | he'
                · simp only [colorNext, Function.update_self] at hce
                  exact absurd hce.symm hne_col
                · have hne : e ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ he')
                  simp only [colorNext, Function.update_of_ne hne] at hce
                  exact (st.revChain_mem_iff col hcol' e).mp ⟨he', hce⟩
              · intro h
                obtain ⟨he', hce⟩ := (st.revChain_mem_iff col hcol' e).mpr h
                have hne : e ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ he')
                exact ⟨Finset.mem_insert_of_mem he', by simp [colorNext, hne, hce]⟩
          stepRes := stepResNext
          stepRes_isSome_iff := fun s ↦ by
            by_cases hst : s = t
            · subst hst; simp [stepResNext, hmp]
            · have hne : s.val ≠ t.val := fun heq ↦ hst (Fin.ext heq)
              simp only [stepResNext, Function.update_of_ne hst, st.stepRes_isSome_iff,
                Fin.val_castSucc, Fin.val_succ]
              constructor <;> · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          stepRes_spec := fun s b₀ h₀ c₀ col₀ hs ↦ by
            by_cases hst : s = t
            · subst hst
              simp only [stepResNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by simp, hmp', Finset.mem_insert_self _ _, by simp [colorNext],
                Finset.mem_insert_self _ _, by simp [chainSrcNext], hx_isoQ⟩
            · simp only [stepResNext, Function.update_of_ne hst] at hs
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.stepRes_spec s b₀ h₀ c₀ col₀ hs
              have hne : (c₀, b₀) ≠ (x, b) := fun h ↦ hnot_in_edges x (h ▸ h3)
              have hne_col : col₀ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h5)
              exact ⟨lt_trans h1 (by simp), h2, Finset.mem_insert_of_mem h3,
                by simp [colorNext, hne, h4], Finset.mem_insert_of_mem h5,
                by simp [chainSrcNext, hne_col, h6], h7⟩
          res_owner := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨t, b, t.val, by simp [stepResNext], by simp [revChainNext]⟩
            · obtain ⟨t₀, b₀, col₀, hsr_t₀, hhd₀⟩ := st.res_owner e (Finset.mem_filter.mp he').1
              have hne_t : t₀ ≠ t := by
                intro h; subst h
                have := (st.stepRes_spec t₀ b₀ e.1 e.2 col₀ hsr_t₀).1
                simp only [Fin.val_castSucc] at this; exact Nat.lt_irrefl _ this
              have hcol₀_mem := (st.stepRes_spec t₀ b₀ e.1 e.2 col₀ hsr_t₀).2.2.2.2.1
              have hne_col : col₀ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol₀_mem)
              exact ⟨t₀, b₀, col₀, by simp [stepResNext, hne_t, hsr_t₀],
                by simp [revChainNext, hne_col, hhd₀]⟩
          newColorSteps := newColorStepsNext
          usedColors_eq := by simp [usedColorsNext, newColorStepsNext, st.usedColors_eq]
          newColorSteps_lt := fun s hs ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · exact ⟨by simp, by simp [hmp]⟩
            · obtain ⟨h1, h2⟩ := st.newColorSteps_lt s hs'
              exact ⟨lt_trans h1 (by simp), h2⟩ }

/-- One step of the chain-colored eviction graph construction. -/
private noncomputable def chainStep (optTr tr : CacheTrace k σ) (t : Fin T)
    (st : ChainState optTr tr t.castSucc) : ChainState optTr tr t.succ :=
  chainStepAux optTr tr t st (matchingStepAt optTr tr t).mistakePair rfl

private theorem chainStep_eq_aux {optTr tr : CacheTrace k σ} {t : Fin T}
    {st : ChainState optTr tr t.castSucc} {mp : Option (Fin T × Fin T)}
    (hmp : (matchingStepAt optTr tr t).mistakePair = mp) :
    chainStep optTr tr t st = chainStepAux optTr tr t st mp hmp := by
  subst hmp; rfl

private noncomputable def chainSeq (optTr tr : CacheTrace k σ) (hT : 0 < T) :
    (m : Fin (T + 1)) → ChainState optTr tr m :=
  Fin.induction (chainInit optTr tr hT) fun t st ↦ chainStep optTr tr t st

private theorem chainSeq_succ (optTr tr : CacheTrace k σ) (hT : 0 < T) (t : Fin T) :
    chainSeq optTr tr hT t.succ = chainStep optTr tr t (chainSeq optTr tr hT t.castSucc) := by
  simp [chainSeq]

/-! ### Post-hoc persistence and color-count lemmas on `chainSeq` -/

/-- `stepRes t'` is immutable once step `t'` has been processed. -/
private theorem chainSeq_stepRes_eq (optTr tr : CacheTrace k σ) (hT : 0 < T)
    {t' : Fin T} {m : Fin (T + 1)} (hle : t'.succ ≤ m) :
    (chainSeq optTr tr hT m).stepRes t' = (chainSeq optTr tr hT t'.succ).stepRes t' := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
  induction d generalizing m with
  | zero =>
    have heq : m = t'.succ := Fin.ext (by omega)
    rw [heq]
  | succ d ih =>
    let u : Fin T := ⟨m.val - 1, by omega⟩
    have hu_val : u.val = m.val - 1 := rfl
    have hm_eq : m = u.succ := Fin.ext (by simp only [Fin.val_succ, hu_val]; omega)
    have hle' : t'.succ ≤ u.castSucc := Fin.le_iff_val_le_val.mpr (by
      simp only [Fin.val_castSucc, Fin.val_succ, hu_val] at hd ⊢; omega)
    have hne : t' ≠ u := fun h ↦ by
      have : t'.val + 1 ≤ u.val := by
        simpa only [Fin.val_succ, Fin.val_castSucc] using Fin.le_iff_val_le_val.mp hle'
      rw [h] at this; omega
    rw [hm_eq, chainSeq_succ]
    have hstep : (chainStep optTr tr u (chainSeq optTr tr hT u.castSucc)).stepRes t' =
        (chainSeq optTr tr hT u.castSucc).stepRes t' := by
      cases hmp : (matchingStepAt optTr tr u).mistakePair with
      | none => rw [chainStep_eq_aux hmp]; rfl
      | some p =>
        rw [chainStep_eq_aux hmp]; unfold chainStepAux; dsimp only
        split_ifs <;> simp [hne]
    rw [hstep]
    exact ih hle' (by simp only [Fin.val_castSucc, hu_val]; omega)

/-- Immediately after step `t'`, its recorded reservation `(h', c)` belongs to `res`. -/
private theorem chainSeq_res_at_succ (optTr tr : CacheTrace k σ) (hT : 0 < T)
    {t' b' h' c : Fin T} {col' : ℕ}
    (hsr : (chainSeq optTr tr hT t'.succ).stepRes t' = some (b', h', c, col')) :
    (h', c) ∈ (chainSeq optTr tr hT t'.succ).res := by
  rw [chainSeq_succ] at hsr ⊢
  cases hmp : (matchingStepAt optTr tr t').mistakePair with
  | none =>
    rw [chainStep_eq_aux hmp] at hsr
    have hnone : (chainSeq optTr tr hT t'.castSucc).stepRes t' = none := by
      by_contra hne
      have hs : ((chainSeq optTr tr hT t'.castSucc).stepRes t').isSome :=
        Option.isSome_iff_ne_none.mpr hne
      have hlt := ((chainSeq optTr tr hT t'.castSucc).stepRes_isSome_iff t').mp hs |>.1
      simp only [Fin.val_castSucc] at hlt; exact Nat.lt_irrefl _ hlt
    change (chainSeq optTr tr hT t'.castSucc).stepRes t' = some (b', h', c, col') at hsr
    rw [hnone] at hsr; cases hsr
  | some p =>
    rw [chainStep_eq_aux hmp] at hsr ⊢
    unfold chainStepAux at hsr ⊢; dsimp only at hsr ⊢
    split_ifs at hsr ⊢
    · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hsr
      rcases hsr with ⟨_, rfl, rfl, _⟩
      exact Finset.mem_insert_self _ _
    · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hsr
      rcases hsr with ⟨_, rfl, rfl, _⟩
      exact Finset.mem_insert_self _ _

/-- Key persistence lemma: if `(h', c)` was reserved at mistake step `t'` (evicting `b'`), and
up through time `m ≤ ν(b')` we have `h' ∈ optTr.idxSet m` and `c ∈ X(u).isoQ` for all
`t'.succ ≤ u ≤ m`, then `(h', c)` stays in `(chainSeq m).res`. -/
private theorem chainSeq_res_persists (optTr tr : CacheTrace k σ) (hT : 0 < T)
    {t' b' h' c : Fin T} {col' : ℕ}
    (hsr : (chainSeq optTr tr hT t'.succ).stepRes t' = some (b', h', c, col'))
    {m : Fin (T + 1)} (hle : t'.succ ≤ m) (hν : m.val ≤ nextReq σ b')
    (hh_mem : h' ∈ optTr.idxSet m)
    (hc_stay : ∀ u : Fin (T + 1), t'.succ ≤ u → u ≤ m → c ∈ (matchingSeq optTr tr u).isoQ) :
    (h', c) ∈ (chainSeq optTr tr hT m).res := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
  induction d generalizing m with
  | zero =>
    have heq : m = t'.succ := Fin.ext (by omega)
    rw [heq]; exact chainSeq_res_at_succ optTr tr hT hsr
  | succ d ih =>
    let u : Fin T := ⟨m.val - 1, by omega⟩
    have hu_val : u.val = m.val - 1 := rfl
    have hm_eq : m = u.succ := Fin.ext (by simp only [Fin.val_succ, hu_val]; omega)
    have hle' : t'.succ ≤ u.castSucc := Fin.le_iff_val_le_val.mpr (by
      simp only [Fin.val_castSucc, Fin.val_succ, hu_val] at hd ⊢; omega)
    have hmp_t' := ((chainSeq optTr tr hT t'.succ).stepRes_spec t' b' h' c col' hsr).2.1
    have hh_lt_u : h'.val < u.castSucc.val := by
      have h1 := optTr.lt_of_mem_idxSet t'.castSucc
        ((matchingSeq optTr tr t'.castSucc).left_mem _
          ((matchingStepAt optTr tr t').mistake_spec h' b' hmp_t').2.1)
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 hd ⊢; omega
    have hh_prev : h' ∈ optTr.idxSet u.castSucc :=
      optTr.mem_idxSet_of_le_of_mem hh_lt_u (hm_eq ▸ Fin.castSucc_le_succ u) hh_mem
    have hih : (h', c) ∈ (chainSeq optTr tr hT u.castSucc).res :=
      ih hle' (by simp only [Fin.val_castSucc, hu_val]; omega) hh_prev
        (fun w h1 h2 ↦ hc_stay w h1 (le_trans h2 (hm_eq ▸ Fin.castSucc_le_succ u)))
        (by simp only [Fin.val_castSucc, hu_val]; omega)
    have hc_u : c ∈ (matchingSeq optTr tr u.succ).isoQ :=
      hc_stay u.succ (hm_eq ▸ hle) (hm_eq ▸ le_rfl)
    have hbase : (h', c) ∈ chainResBase (chainSeq optTr tr hT u.castSucc) := by
      unfold chainResBase
      exact Finset.mem_filter.mpr ⟨hih, hm_eq ▸ hh_mem, hc_u⟩
    rw [hm_eq, chainSeq_succ]
    cases hmp_u0 : (matchingStepAt optTr tr u).mistakePair with
    | none => rw [chainStep_eq_aux hmp_u0]; exact hbase
    | some p =>
      rw [chainStep_eq_aux hmp_u0]; unfold chainStepAux; dsimp only
      split_ifs with hext
      · -- Extend branch at step `u`: can only erase `(h_u', c_u)` whose owner has `ν(b_u') = u`
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hbase⟩)
        intro heq
        let b_u := Classical.choose hext
        have h1 := Classical.choose_spec hext
        let t_u := Classical.choose h1
        have h2 := Classical.choose_spec h1
        let h_u := Classical.choose h2
        have h3 := Classical.choose_spec h2
        let c_u := Classical.choose h3
        have h4 := Classical.choose_spec h3
        let col_u := Classical.choose h4
        obtain ⟨_, _, hν_u, hsr_u, _⟩ := Classical.choose_spec h4
        have hh_eq : h' = h_u := congrArg Prod.fst heq
        have hmp_u :=
          ((chainSeq optTr tr hT u.castSucc).stepRes_spec t_u b_u h_u c_u col_u hsr_u).2.1
        have ht_eq : t' = t_u := mistakePair_left_unique optTr tr hmp_t' hmp_u hh_eq
        rw [← ht_eq, hmp_t'] at hmp_u
        have hb_eq : b' = b_u := congrArg Prod.snd (Option.some.inj hmp_u)
        have hν_eq : nextReq σ b' = u.val := hb_eq ▸ hν_u
        have : m.val = u.val + 1 := congrArg Fin.val hm_eq
        omega
      · exact Finset.mem_insert_of_mem hbase

/-- Every step `t ∈ newColorSteps` failed `ChainExtCond` at step `t`. -/
private theorem chainSeq_newColorSteps_spec (optTr tr : CacheTrace k σ) (hT : 0 < T)
    {m : Fin (T + 1)} {t : Fin T} (ht : t ∈ (chainSeq optTr tr hT m).newColorSteps) :
    (matchingStepAt optTr tr t).mistakePair.isSome ∧
    ¬ ChainExtCond (chainSeq optTr tr hT t.castSucc) := by
  induction m using Fin.induction with
  | zero => exact absurd ht (Finset.notMem_empty t)
  | succ s ih =>
    rw [chainSeq_succ] at ht
    cases hmp : (matchingStepAt optTr tr s).mistakePair with
    | none =>
      rw [chainStep_eq_aux hmp] at ht
      exact ih ht
    | some p =>
      rw [chainStep_eq_aux hmp] at ht
      unfold chainStepAux at ht; dsimp only at ht
      split_ifs at ht with hext
      · exact ih ht
      · rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ⟨by simp [hmp], hext⟩
        · exact ih ht'

/-- Contradiction when two distinct mistake steps `lo < hi` both reserve the same vertex `c` while
`(h_lo, c)` stays alive in `chainResBase` at step `hi`. -/
private theorem chainSeq_no_double_reserve_same_c (optTr tr : CacheTrace k σ) (hT : 0 < T)
    {lo hi b_lo h_lo b_hi h_hi c : Fin T} {col_lo col_hi : ℕ}
    (hlo_lt : lo.val < hi.val)
    (hhi_lt_ν : hi.val < nextReq σ b_lo)
    (hsr_lo : (chainSeq optTr tr hT lo.succ).stepRes lo = some (b_lo, h_lo, c, col_lo))
    (hsr_hi : (chainSeq optTr tr hT hi.succ).stepRes hi = some (b_hi, h_hi, c, col_hi))
    (hh_mem : h_lo ∈ optTr.idxSet hi.succ)
    (hc_stay : ∀ u : Fin (T + 1), lo.succ ≤ u → u ≤ hi.succ → c ∈ (matchingSeq optTr tr u).isoQ) :
    False := by
  have hle_prev : lo.succ ≤ hi.castSucc :=
    Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  have hmp_lo := ((chainSeq optTr tr hT lo.succ).stepRes_spec lo b_lo h_lo c col_lo hsr_lo).2.1
  have hmp_hi := ((chainSeq optTr tr hT hi.succ).stepRes_spec hi b_hi h_hi c col_hi hsr_hi).2.1
  have hh_lt_hi : h_lo.val < hi.castSucc.val := by
    have h1 := optTr.lt_of_mem_idxSet lo.castSucc
      ((matchingSeq optTr tr lo.castSucc).left_mem _
        ((matchingStepAt optTr tr lo).mistake_spec h_lo b_lo hmp_lo).2.1)
    simp only [Fin.val_castSucc] at h1 ⊢; omega
  have hh_prev : h_lo ∈ optTr.idxSet hi.castSucc :=
    optTr.mem_idxSet_of_le_of_mem hh_lt_hi (Fin.castSucc_le_succ hi) hh_mem
  have hmem_prev : (h_lo, c) ∈ (chainSeq optTr tr hT hi.castSucc).res :=
    chainSeq_res_persists optTr tr hT hsr_lo hle_prev
      (by simp only [Fin.val_castSucc]; omega) hh_prev
      (fun u h1 h2 ↦ hc_stay u h1 (le_trans h2 (Fin.castSucc_le_succ hi)))
  have hbase : (h_lo, c) ∈ chainResBase (chainSeq optTr tr hT hi.castSucc) := by
    unfold chainResBase
    exact Finset.mem_filter.mpr ⟨hmem_prev, hh_mem,
      hc_stay hi.succ (le_trans hle_prev (Fin.castSucc_le_succ hi)) le_rfl⟩
  -- Now inspect `chainStep` at `hi`: `(h_hi, c)` is inserted into `res`, contradicting `hbase`!
  have hres_hi := chainSeq_res_at_succ optTr tr hT hsr_hi
  rw [chainSeq_succ, chainStep_eq_aux hmp_hi] at hsr_hi
  unfold chainStepAux at hsr_hi; dsimp only at hsr_hi
  split_ifs at hsr_hi with hext
  · -- Extend branch at `hi`: `(h_lo, c)` cannot be erased (since `hi < ν(b_lo)`), so both
    -- `(h_lo, c)` and `(h_hi, c)` lie in `(chainSeq hi.succ).res` with `h_lo ≠ h_hi`!
    have hne_erased : (h_lo, c) ≠
        (Classical.choose (Classical.choose_spec (Classical.choose_spec hext)),
         Classical.choose (Classical.choose_spec (Classical.choose_spec
           (Classical.choose_spec hext)))) := by
      intro heq
      let b_u := Classical.choose hext
      have h1 := Classical.choose_spec hext
      let t_u := Classical.choose h1
      have h2 := Classical.choose_spec h1
      let h_u := Classical.choose h2
      have h3 := Classical.choose_spec h2
      let c_u := Classical.choose h3
      have h4 := Classical.choose_spec h3
      let col_u := Classical.choose h4
      obtain ⟨_, _, hν_u, hsr_u, _⟩ := Classical.choose_spec h4
      have hh_eq : h_lo = h_u := congrArg Prod.fst heq
      have hmp_u :=
        ((chainSeq optTr tr hT hi.castSucc).stepRes_spec t_u b_u h_u c_u col_u hsr_u).2.1
      have ht_eq : lo = t_u := mistakePair_left_unique optTr tr hmp_lo hmp_u hh_eq
      rw [← ht_eq, hmp_lo] at hmp_u
      have hb_eq : b_lo = b_u := congrArg Prod.snd (Option.some.inj hmp_u)
      have : nextReq σ b_lo = hi.val := hb_eq ▸ hν_u
      omega
    have hlo_in_hi : (h_lo, c) ∈ (chainSeq optTr tr hT hi.succ).res := by
      rw [chainSeq_succ, chainStep_eq_aux hmp_hi]; unfold chainStepAux; dsimp only
      split_ifs
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_erased, hbase⟩)
    have hpair_eq := (chainSeq optTr tr hT hi.succ).res_right_inj
      (h_lo, c) hlo_in_hi (h_hi, c) hres_hi rfl
    have ht_eq := mistakePair_left_unique optTr tr hmp_lo hmp_hi (congrArg Prod.fst hpair_eq)
    omega
  · -- New-color branch at `hi`: picked `x ∉ resBase.image Prod.snd`, so `x ≠ c`!
    simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hsr_hi
    have hx_eq : Classical.choose _ = c := hsr_hi.2.2.1
    have hx_not_mem : c ∉ (chainResBase (chainSeq optTr tr hT hi.castSucc)).image Prod.snd := by
      rw [← hx_eq]
      exact (Finset.mem_sdiff.mp (Classical.choose_spec _)).2
    exact hx_not_mem (Finset.mem_image.mpr ⟨(h_lo, c), hbase, rfl⟩)

/-! ### Main theorem: Lemma 6.8 (`Lemma_ColoredErrorGraphExistence`) -/

/-- **Lemma 6.8 (`Lemma_ColoredErrorGraphExistence`, reference-trace version)**:
For any reference trace `optTr` and execution `tr`, there exists a `ColoredEvictionGraph tr`
such that every color forms a chain `IsChain tr`, the number of colors is at most `3 * optTr.obj`,
and `tr.obj ≤ optTr.obj + |E|`. -/
theorem lemma_coloredErrorGraphExistence_of_trace (optTr tr : CacheTrace k σ) :
    ∃ H : ColoredEvictionGraph tr,
      (∀ col ∈ H.usedColors, ∃ (i : Fin T) (d : ℕ) (j : Fin d → Fin T),
        0 < d ∧ IsChain tr j ∧ Function.Injective j ∧
        Finset.univ.image (fun r : Fin d ↦ (i, j r)) =
          H.edges.filter fun e ↦ H.color e = col) ∧
      H.usedColors.card ≤ 3 * optTr.obj ∧
      tr.obj ≤ optTr.obj + H.edges.card := by
  classical
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨{
      edges := ∅
      edge_valid := fun _ h ↦ absurd h (Finset.notMem_empty _)
      inDegree_le_one := fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)
      color := fun _ ↦ 0
      usedColors := ∅
      color_mem := fun _ h ↦ absurd h (Finset.notMem_empty _)
      same_source := fun _ h ↦ absurd h (Finset.notMem_empty _) },
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      Nat.zero_le _, by simp [CacheTrace.obj_eq_card_filter]⟩
  let st := chainSeq optTr tr hT (Fin.last T)
  let H : ColoredEvictionGraph tr :=
    { edges := st.edges
      edge_valid := fun e he ↦ by
        obtain ⟨t, _, h1, h2, h3⟩ := st.edge_valid e he
        exact ⟨t, h1, h2, h3⟩
      inDegree_le_one := st.inDegree_le_one
      color := st.color
      usedColors := st.usedColors
      color_mem := st.color_mem
      same_source := st.same_source }
  refine ⟨H, ?_, ?_, ?_⟩
  · -- Part 1: Every color `col ∈ H.usedColors` gives a chain `j : Fin d → Fin T`
    intro col hcol
    let L := (st.revChain col).reverse
    have hL_ne : L ≠ [] := by simp [L, st.revChain_ne_nil col hcol]
    have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
    have hL_nodup : L.Nodup := List.nodup_reverse.mpr (st.revChain_nodup col hcol)
    let j : Fin L.length → Fin T := fun r ↦ L[r.val]
    refine ⟨st.chainSrc col, L.length, j, hL_pos, ?_, ?_, ?_⟩
    · intro r hr
      have hlen : L.length = (st.revChain col).length := List.length_reverse
      have hr' : (L.length - 1 - (r + 1)) + 1 < (st.revChain col).length := by omega
      have htrig := st.revChain_triggers col hcol (L.length - 1 - (r + 1)) hr'
      have h1 : (st.revChain col)[(L.length - 1 - (r + 1)) + 1] = j ⟨r, by omega⟩ := by
        simp only [j, L, List.getElem_reverse]
        congr 1; simp only [List.length_reverse]; omega
      have h2 : (st.revChain col)[L.length - 1 - (r + 1)] = j ⟨r + 1, hr⟩ := by
        simp only [j, L, List.getElem_reverse]
        congr 1; simp only [List.length_reverse]
      rwa [h1, h2] at htrig
    · intro r₁ r₂ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
    · ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, H]
      rw [st.revChain_mem_iff col hcol e]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨rfl, List.mem_reverse.mp (List.getElem_mem r.isLt)⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (List.mem_reverse.mpr h2)
        exact ⟨⟨idx, hidx⟩, Prod.ext h1.symm heq⟩
  · -- Part 2: Bound `H.usedColors.card = st.newColorSteps.card ≤ 3 * optTr.obj`
    have hcol_card : H.usedColors.card = st.newColorSteps.card := by
      change st.usedColors.card = st.newColorSteps.card
      rw [st.usedColors_eq]
      exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ Fin.ext h
    rw [hcol_card]
    -- Partition `st.newColorSteps` into Types 1, 2, and 3
    let S1 := st.newColorSteps.filter fun t ↦ ∀ j : Fin T, j.val < t.val → σ j ≠ σ t
    let S2 := st.newColorSteps.filter fun t ↦
      ∃ b' t' : Fin T, t'.val < t.val ∧ tr.evicted t' = some b' ∧ nextReq σ b' = t.val ∧
        (matchingStepAt optTr tr t').mistakePair = none
    let S3 := st.newColorSteps.filter fun t ↦
      ∃ b' t' : Fin T, t'.val < t.val ∧ tr.evicted t' = some b' ∧ nextReq σ b' = t.val ∧
        (matchingStepAt optTr tr t').mistakePair.isSome
    have hcover : st.newColorSteps ⊆ S1 ∪ (S2 ∪ S3) := by
      intro t ht
      have hmp_isSome := (st.newColorSteps_lt t ht).2
      obtain ⟨p, hmp⟩ := Option.isSome_iff_exists.mp hmp_isSome
      have hev_t := ((matchingStepAt optTr tr t).mistake_spec p.1 p.2 hmp).1
      have hmiss_t := (tr.evicted_eq_some_spec hev_t).1
      rcases prev_evicted_or_first_req tr hmiss_t with hfirst | ⟨b', t', _, ht'_lt, hev', hν'⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hfirst⟩)
      · cases hmp' : (matchingStepAt optTr tr t').mistakePair with
        | none =>
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ht, b', t', ht'_lt, hev', hν', hmp'⟩))
        | some q =>
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨ht, b', t', ht'_lt, hev', hν', by simp [hmp']⟩))
    -- Type 1 bound: `S1.card ≤ optTr.obj`
    have hS1_le : S1.card ≤ optTr.obj := by
      have hsub : S1 ⊆ Finset.univ.filter fun t : Fin T ↦ optTr.isMiss t := by
        intro t ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (optTr.isMiss_iff t).mpr fun j hj ↦ ?_⟩
        exact (Finset.mem_filter.mp ht).2 j (optTr.lt_of_mem_idxSet t.castSucc hj)
      exact Finset.card_le_card hsub
    -- Type 2 bound: `S2.card ≤ optTr.obj` (injection `t ↦ t'` into non-mistake misses of `tr`)
    have hS2_le : S2.card ≤ optTr.obj := by
      let f2 (t : Fin T) : Fin T :=
        if h : ∃ b' t' : Fin T, t'.val < t.val ∧ tr.evicted t' = some b' ∧
            nextReq σ b' = t.val ∧ (matchingStepAt optTr tr t').mistakePair = none then
          Classical.choose (Classical.choose_spec h)
        else t
      have hf2_mem : ∀ t ∈ S2, f2 t ∈ Finset.univ.filter fun s : Fin T ↦
          tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none := by
        intro t ht
        have hex := (Finset.mem_filter.mp ht).2
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        have hft : f2 t = Classical.choose (Classical.choose_spec hex) := by
          dsimp only [f2]; split_ifs; rfl
        rw [hft]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (tr.evicted_eq_some_spec hspec.2.1).1, hspec.2.2.2⟩
      have hf2_inj : Set.InjOn f2 (S2 : Set (Fin T)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have hex₁ := (Finset.mem_filter.mp ht₁).2
        have hex₂ := (Finset.mem_filter.mp ht₂).2
        have h1 := Classical.choose_spec (Classical.choose_spec hex₁)
        have h2 := Classical.choose_spec (Classical.choose_spec hex₂)
        simp only [f2, hex₁, hex₂, ↓reduceDIte] at heq
        have hev_eq := h1.2.1.symm.trans (heq ▸ h2.2.1)
        have hb_eq := Option.some.inj hev_eq
        exact Fin.ext (h1.2.2.1.symm.trans ((congrArg (nextReq σ) hb_eq).trans h2.2.2.1))
      have hcard_nonmist : (Finset.univ.filter fun s : Fin T ↦
          tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none).card ≤ optTr.obj := by
        have hlast := matchingSeq_obj_add_phi_le optTr tr (Fin.last T)
        rw [tr.objUpTo_last, optTr.objUpTo_last] at hlast
        have hsplit : (Finset.univ.filter fun s : Fin T ↦ tr.isMiss s) =
            (Finset.univ.filter fun s : Fin T ↦
              tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none) ∪
            (Finset.univ.filter fun s : Fin T ↦
              s.val < (Fin.last T).val ∧ (matchingStepAt optTr tr s).mistakePair.isSome) := by
          ext s
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_last, s.isLt]
          cases hmp : (matchingStepAt optTr tr s).mistakePair with
          | none => simp
          | some p =>
            have hmiss := (tr.evicted_eq_some_spec
              ((matchingStepAt optTr tr s).mistake_spec p.1 p.2 hmp).1).1
            simp [hmiss]
        have hdisj : Disjoint
            (Finset.univ.filter fun s : Fin T ↦
              tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none)
            (Finset.univ.filter fun s : Fin T ↦
              s.val < (Fin.last T).val ∧ (matchingStepAt optTr tr s).mistakePair.isSome) := by
          rw [Finset.disjoint_left]; intro s h1 h2
          have hnone : (matchingStepAt optTr tr s).mistakePair = none :=
            (Finset.mem_filter.mp h1).2.2
          have hsome : (matchingStepAt optTr tr s).mistakePair.isSome = true :=
            (Finset.mem_filter.mp h2).2.2
          rw [hnone] at hsome; cases hsome
        have hobj_eq : tr.obj =
            (Finset.univ.filter fun s : Fin T ↦
              tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none).card +
            (Finset.univ.filter fun s : Fin T ↦
              s.val < (Fin.last T).val ∧ (matchingStepAt optTr tr s).mistakePair.isSome).card := by
          rw [CacheTrace.obj_eq_card_filter]
          have heq_f : (Finset.univ.filter (fun t : Fin T ↦ tr.isMiss t)) =
              (Finset.univ.filter fun s : Fin T ↦ tr.isMiss s) := by congr
          rw [heq_f, hsplit, Finset.card_union_of_disjoint hdisj]
        omega
      calc S2.card = (S2.image f2).card := (Finset.card_image_of_injOn hf2_inj).symm
        _ ≤ (Finset.univ.filter fun s : Fin T ↦
            tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hf2_mem)
        _ ≤ optTr.obj := hcard_nonmist
    -- Type 3 bound: `S3.card ≤ optTr.evictionCount ≤ optTr.obj`
    -- Every `t ∈ S3` yields an eviction step `s : Fin T` of `optTr`:
    -- Case 3(a): `optTr.evicted s = some h'` with `h' ∈ X(s).isoA` (and `h'` determines `t'`)
    -- Case 3(b): `optTr.evicted s = some a*` with `(a*, c) ∈ X(s).edges`
    -- (`last_transition_to_isoQ`)
    have hS3_witness : ∀ t ∈ S3, ∃ s : Fin T, (optTr.evicted s).isSome ∧
        ∃ b' t' h' c : Fin T, ∃ col' : ℕ,
          t'.val < t.val ∧ tr.evicted t' = some b' ∧ nextReq σ b' = t.val ∧
          (chainSeq optTr tr hT t'.succ).stepRes t' = some (b', h', c, col') ∧
          ((optTr.evicted s = some h' ∧ h' ∈ (matchingSeq optTr tr s.castSucc).isoA) ∨
           (h' ∈ optTr.idxSet t.castSucc ∧
            (∃ u : Fin (T + 1), t'.succ ≤ u ∧ u ≤ t.succ ∧
              c ∉ (matchingSeq optTr tr u).isoQ) ∧
            c.val < s.val ∧ s.val < t'.succ.val ∧
            (∀ u : Fin (T + 1), s.succ ≤ u → u ≤ t'.succ →
              c ∈ (matchingSeq optTr tr u).isoQ) ∧
            ∃ a : Fin T, (a, c) ∈ (matchingSeq optTr tr s.castSucc).edges ∧
              optTr.evicted s = some a)) := by
      intro t ht
      obtain ⟨ht_nc, b', t', ht'_lt, hev', hν', hmp'_some⟩ := Finset.mem_filter.mp ht
      have hnot_ext := (chainSeq_newColorSteps_spec optTr tr hT ht_nc).2
      have hsr_some : ((chainSeq optTr tr hT t'.succ).stepRes t').isSome :=
        ((chainSeq optTr tr hT t'.succ).stepRes_isSome_iff t').mpr ⟨by simp, hmp'_some⟩
      obtain ⟨⟨b₀, h', c, col'⟩, hsr⟩ := Option.isSome_iff_exists.mp hsr_some
      have hspec := (chainSeq optTr tr hT t'.succ).stepRes_spec t' b₀ h' c col' hsr
      have hb₀_eq : b₀ = b' := Option.some.inj
        ((((matchingStepAt optTr tr t').mistake_spec h' b₀ hspec.2.1).1).symm.trans hev')
      rw [hb₀_eq] at hsr hspec
      by_cases hh_prev : h' ∈ optTr.idxSet t.castSucc
      · -- Case 3(b): `h' ∈ optTr.idxSet t.castSucc`, so `c` must have left `isoQ` during
        -- `[t'.succ, t.succ]`
        have hnot_stay : ¬ ∀ u : Fin (T + 1), t'.succ ≤ u → u ≤ t.succ →
            c ∈ (matchingSeq optTr tr u).isoQ := by
          intro hstay
          have hle_prev : t'.succ ≤ t.castSucc :=
            Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
          have hres_t := chainSeq_res_persists optTr tr hT hsr hle_prev
            (by simp only [Fin.val_castSucc]; omega) hh_prev
            (fun u h1 h2 ↦ hstay u h1 (le_trans h2 (Fin.castSucc_le_succ t)))
          have hsr_prev : (chainSeq optTr tr hT t.castSucc).stepRes t' = some (b', h', c, col') :=
            (chainSeq_stepRes_eq optTr tr hT hle_prev).trans hsr
          exact hnot_ext ⟨b', t', h', c, col', ht'_lt, hev', hν', hsr_prev, hres_t,
            hstay t.succ (le_trans hle_prev (Fin.castSucc_le_succ t)) le_rfl⟩
        push Not at hnot_stay
        obtain ⟨u, hu1, hu2, hcu⟩ := hnot_stay
        obtain ⟨s, hcs, hst', hstay_s, a, hac, heva⟩ :=
          last_transition_to_isoQ optTr tr hspec.2.2.2.2.2.2
        exact ⟨s, by simp [heva], b', t', h', c, col', ht'_lt, hev', hν', hsr,
          Or.inr ⟨hh_prev, ⟨u, hu1, hu2, hcu⟩, hcs, hst', hstay_s, a, hac, heva⟩⟩
      · -- Case 3(a): `h' ∉ optTr.idxSet t.castSucc`, so `optTr` evicted `h'` at some `s ∈ (t', t)`
        have hhb_iso_t' : h' ∈ (matchingSeq optTr tr t'.succ).isoA := by
          rw [matchingSeq_succ]
          exact ((matchingStepAt optTr tr t').mistake_spec h' b' hspec.2.1).2.2.1
        have hhb_in_t' : h' ∈ optTr.idxSet t'.succ := (Finset.mem_sdiff.mp hhb_iso_t').1
        have hν_hb : nextReq σ b' ≤ nextReq σ h' :=
          (matchingSeq optTr tr t'.castSucc).nextReq_ge (h', b')
            ((matchingStepAt optTr tr t').mistake_spec h' b' hspec.2.1).2.1
        have hhb_lt_t' : h'.val < t'.val :=
          optTr.lt_of_mem_idxSet t'.castSucc
            ((matchingSeq optTr tr t'.castSucc).left_mem _
              ((matchingStepAt optTr tr t').mistake_spec h' b' hspec.2.1).2.1)
        have ht'_succ_lt : t'.val + 1 < t.val := by
          by_contra hge
          have heq : t'.succ = t.castSucc := Fin.ext (by simp; omega)
          exact hh_prev (heq ▸ hhb_in_t')
        let Q : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦
          t'.val < s.val ∧ s.val < t.val ∧ h' ∉ optTr.idxSet s.succ
        have hQ_ne : Q.Nonempty := by
          let lastS : Fin T := ⟨t.val - 1, by omega⟩
          have hlast_succ : lastS.succ = t.castSucc := Fin.ext (by simp [lastS]; omega)
          refine ⟨lastS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [lastS]; omega,
            by dsimp [lastS]; omega, hlast_succ ▸ hh_prev⟩⟩
        let s := Q.min' hQ_ne
        obtain ⟨_, hs_gt, hs_lt, hh_not_s⟩ := Finset.mem_filter.mp (Finset.min'_mem Q hQ_ne)
        have hh_in_prev : h' ∈ optTr.idxSet s.castSucc := by
          by_cases h1 : s.val = t'.val + 1
          · have heq : s.castSucc = t'.succ := Fin.ext (by simp; omega)
            exact heq ▸ hhb_in_t'
          · let prevS : Fin T := ⟨s.val - 1, by omega⟩
            have hprev_succ : prevS.succ = s.castSucc := Fin.ext (by simp [prevS]; omega)
            rw [← hprev_succ]
            by_contra hnot
            have hmemQ : prevS ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp [prevS]; omega, by dsimp [prevS]; omega, hnot⟩
            have hle := Finset.min'_le Q prevS hmemQ
            have : s.val ≤ prevS.val := Fin.le_iff_val_le_val.mp hle
            dsimp [prevS] at this; omega
        have hσ_ne : σ h' ≠ σ s :=
          (sigma_ne_of_lt_of_lt_nextReq (Fin.lt_def.mpr (by omega)) (by omega)).symm
        have hev_opt : optTr.evicted s = some h' := by
          by_cases hhit : ∃ j ∈ optTr.idxSet s.castSucc, σ j = σ s
          · obtain ⟨j, hj, hσj⟩ := hhit
            have hidx := (optTr.step_hit s j hj hσj).2
            have hne_j : h' ≠ j := fun h ↦ hσ_ne (h ▸ hσj)
            exact absurd (hidx ▸ Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hne_j, hh_in_prev⟩)) hh_not_s
          · push Not at hhit
            by_cases hlt_k : (optTr.idxSet s.castSucc).card < k
            · have hidx := (optTr.step_insert s hhit hlt_k).2
              exact absurd (hidx ▸ Finset.mem_insert_of_mem hh_in_prev) hh_not_s
            · obtain ⟨a, _, heva, hidx⟩ := optTr.step_evict s hhit (Nat.le_of_not_lt hlt_k)
              by_cases hha : h' = a
              · exact hha ▸ heva
              · exact absurd (hidx ▸ Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hha, hh_in_prev⟩)) hh_not_s
        have hhb_iso_s : h' ∈ (matchingSeq optTr tr s.castSucc).isoA :=
          isoA_preserved_le optTr tr
            (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
            hhb_iso_t' hh_in_prev
        exact ⟨s, by simp [hev_opt], b', t', h', c, col', ht'_lt, hev', hν', hsr,
          Or.inl ⟨hev_opt, hhb_iso_s⟩⟩
    let f3 (t : Fin T) : Fin T :=
      if h : t ∈ S3 then Classical.choose (hS3_witness t h) else t
    have hf3_mem : ∀ t ∈ S3,
      f3 t ∈ Finset.univ.filter fun s : Fin T ↦ (optTr.evicted s).isSome := by
      intro t ht
      have hspec := Classical.choose_spec (hS3_witness t ht)
      rw [show f3 t = Classical.choose (hS3_witness t ht) by simp [f3, ht]]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩
    have hf3_inj : Set.InjOn f3 (S3 : Set (Fin T)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have aux : ∀ {u₁ u₂ : Fin T}, u₁ ∈ S3 → u₂ ∈ S3 → u₁.val < u₂.val →
          f3 u₁ = f3 u₂ → False := by
        intro u₁ u₂ hu₁ hu₂ hlt heqf
        set s := f3 u₁
        have hs₁_eq : Classical.choose (hS3_witness u₁ hu₁) = s := by
          dsimp only [s, f3]; split_ifs; rfl
        have hs₂_eq : Classical.choose (hS3_witness u₂ hu₂) = s := by
          rw [heqf]; dsimp only [f3]; split_ifs; rfl
        obtain ⟨_, b₁, t₁', h₁, c₁, col₁, ht₁'_lt, hev₁', hν₁', hsr₁, hcase₁⟩ :=
          hs₁_eq ▸ Classical.choose_spec (hS3_witness u₁ hu₁)
        obtain ⟨_, b₂, t₂', h₂, c₂, col₂, ht₂'_lt, hev₂', hν₂', hsr₂, hcase₂⟩ :=
          hs₂_eq ▸ Classical.choose_spec (hS3_witness u₂ hu₂)
        have hmp₁ := ((chainSeq optTr tr hT t₁'.succ).stepRes_spec t₁' b₁ h₁ c₁ col₁ hsr₁).2.1
        have hmp₂ := ((chainSeq optTr tr hT t₂'.succ).stepRes_spec t₂' b₂ h₂ c₂ col₂ hsr₂).2.1
        rcases hcase₁ with ⟨hev_s₁, hiso_s₁⟩ |
            ⟨hh₁_prev, ⟨w₁, hw₁_lo, hw₁_hi, hcw₁⟩, _, hst₁', hstay₁, a₁, ha₁_m, hev_a₁⟩ <;>
          rcases hcase₂ with ⟨hev_s₂, hiso_s₂⟩ |
            ⟨hh₂_prev, ⟨w₂, hw₂_lo, hw₂_hi, hcw₂⟩, _, hst₂', hstay₂, a₂, ha₂_m, hev_a₂⟩
        · -- Both 3(a): `optTr.evicted s = some h₁ = some h₂` ⇒ `t₁' = t₂'` ⇒ `u₁ = u₂`
          have hh_eq : h₁ = h₂ := Option.some.inj (hev_s₁.symm.trans hev_s₂)
          have ht'_eq : t₁' = t₂' := mistakePair_left_unique optTr tr hmp₁ hmp₂ hh_eq
          have hb_eq : b₁ = b₂ := Option.some.inj (hev₁'.symm.trans (ht'_eq ▸ hev₂'))
          have : u₁.val = u₂.val := hν₁'.symm.trans ((congrArg (nextReq σ) hb_eq).trans hν₂')
          omega
        · -- 3(a) vs 3(b): `h₁ ∈ isoA` vs `a₂ ∈ leftMatched` at `s.castSucc`
          have ha_eq : h₁ = a₂ := Option.some.inj (hev_s₁.symm.trans hev_a₂)
          exact (Finset.mem_sdiff.mp hiso_s₁).2
            (Finset.mem_image.mpr ⟨(a₂, c₂), ha₂_m, ha_eq.symm⟩)
        · -- 3(b) vs 3(a): symmetric
          have ha_eq : a₁ = h₂ := Option.some.inj (hev_a₁.symm.trans hev_s₂)
          exact (Finset.mem_sdiff.mp hiso_s₂).2
            (Finset.mem_image.mpr ⟨(a₁, c₁), ha₁_m, ha_eq⟩)
        · -- Both 3(b): `c₁ = c₂`, and `w₁` forces `t₂' < u₁`, giving a double-reservation
          -- contradiction
          have ha_eq : a₁ = a₂ := Option.some.inj (hev_a₁.symm.trans hev_a₂)
          have hc_eq : c₁ = c₂ :=
            congrArg Prod.snd ((matchingSeq optTr tr s.castSucc).left_inj _ ha₁_m _ ha₂_m ha_eq)
          subst hc_eq
          have ht'_ne : t₁' ≠ t₂' := by
            intro h; subst h
            have hb_eq : b₁ = b₂ := Option.some.inj (hev₁'.symm.trans hev₂')
            have : u₁.val = u₂.val := hν₁'.symm.trans ((congrArg (nextReq σ) hb_eq).trans hν₂')
            omega
          -- Since `c₁ ∈ isoQ` on `[s.succ, t₂'.succ]` and `c₁ ∉ isoQ` at `w₁ ≥ t₁'.succ ≥ s.succ`,
          -- we must have `t₂'.succ < w₁ ≤ u₁.succ`, hence `t₂'.val < u₁.val`!
          have ht₂'_lt_u₁ : t₂'.val < u₁.val := by
            by_contra hge
            have hw_le : w₁ ≤ t₂'.succ := le_trans hw₁_hi
              (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ]; omega))
            have hs_le : s.succ ≤ w₁ := le_trans
              (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ] at hst₁' ⊢; omega)) hw₁_lo
            exact hcw₁ (hstay₂ w₁ hs_le hw_le)
          rcases lt_or_gt_of_ne ht'_ne with h12 | h21
          · -- `t₁' < t₂' < u₁`: `(h₁, c₁)` stays alive through `t₂'.succ`!
            have hh₁_lt : h₁.val < t₂'.succ.val := by
              have hlt1 := optTr.lt_of_mem_idxSet t₁'.castSucc
                ((matchingSeq optTr tr t₁'.castSucc).left_mem _
                  ((matchingStepAt optTr tr t₁').mistake_spec h₁ b₁ hmp₁).2.1)
              have : t₁'.val < t₂'.val := Fin.lt_def.mp h12
              simp only [Fin.val_castSucc, Fin.val_succ] at hlt1 ⊢; omega
            have hh₁_at_t₂' : h₁ ∈ optTr.idxSet t₂'.succ :=
              optTr.mem_idxSet_of_le_of_mem hh₁_lt
                (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
                hh₁_prev
            exact chainSeq_no_double_reserve_same_c optTr tr hT (Fin.lt_def.mp h12)
              (by omega) hsr₁ hsr₂ hh₁_at_t₂' (fun w hw1 hw2 ↦ hstay₂ w
                (le_trans (Fin.le_iff_val_le_val.mpr
                  (by simp only [Fin.val_succ] at hst₁' ⊢; omega)) hw1) hw2)
          · -- `t₂' < t₁' < u₁ < u₂`: `(h₂, c₁)` stays alive through `t₁'.succ`!
            have hh₂_lt : h₂.val < t₁'.succ.val := by
              have hlt2 := optTr.lt_of_mem_idxSet t₂'.castSucc
                ((matchingSeq optTr tr t₂'.castSucc).left_mem _
                  ((matchingStepAt optTr tr t₂').mistake_spec h₂ b₂ hmp₂).2.1)
              have : t₂'.val < t₁'.val := Fin.lt_def.mp h21
              simp only [Fin.val_castSucc, Fin.val_succ] at hlt2 ⊢; omega
            have hh₂_at_t₁' : h₂ ∈ optTr.idxSet t₁'.succ :=
              optTr.mem_idxSet_of_le_of_mem hh₂_lt
                (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
                hh₂_prev
            exact chainSeq_no_double_reserve_same_c optTr tr hT (Fin.lt_def.mp h21)
              (by omega) hsr₂ hsr₁ hh₂_at_t₁' (fun w hw1 hw2 ↦ hstay₁ w
                (le_trans (Fin.le_iff_val_le_val.mpr
                  (by simp only [Fin.val_succ] at hst₂' ⊢; omega)) hw1) hw2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact aux ht₁ ht₂ (Fin.lt_def.mp hlt) heq
      · exact aux ht₂ ht₁ (Fin.lt_def.mp hgt) heq.symm
    have hS3_le : S3.card ≤ optTr.obj := by
      have hev_le : optTr.evictionCount ≤ optTr.obj := by
        have h := optTr.evictionCount_add_min_distinct_eq_obj; omega
      calc S3.card = (S3.image f3).card := (Finset.card_image_of_injOn hf3_inj).symm
        _ ≤ (Finset.univ.filter fun s : Fin T ↦ (optTr.evicted s).isSome).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hf3_mem)
        _ = optTr.evictionCount := rfl
        _ ≤ optTr.obj := hev_le
    have hcard_le : st.newColorSteps.card ≤ S1.card + S2.card + S3.card := by
      calc st.newColorSteps.card
          ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hcover
        _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le _ _
        _ ≤ S1.card + (S2.card + S3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = S1.card + S2.card + S3.card := by omega
    omega
  · -- Part 3: `tr.obj ≤ optTr.obj + H.edges.card`
    have hlast := matchingSeq_obj_add_phi_le optTr tr (Fin.last T)
    rw [tr.objUpTo_last, optTr.objUpTo_last] at hlast
    have hcard := st.card_edges
    change tr.obj ≤ optTr.obj + st.edges.card
    omega

/-- **Lemma 6.8 (`Lemma_ColoredErrorGraphExistence`, `main.tex:648–660`)**:
For any cache capacity `k > 0` and feasible execution `tr : CacheTrace k σ`, there exists an
edge-colored eviction graph `H : ColoredEvictionGraph tr` using at most `3 · OPT` colors such that
edges of each color share the same source vertex `i` and can be ordered as
`(i, j₀), …, (i, j_{d-1})` forming a chain `IsChain tr j`, and `tr.obj ≤ 2 · OPT + |E|`. -/
theorem lemma_coloredErrorGraphExistence (hk : 0 < k) (tr : CacheTrace k σ) :
    ∃ H : ColoredEvictionGraph tr,
      (∀ col ∈ H.usedColors, ∃ (i : Fin T) (d : ℕ) (j : Fin d → Fin T),
        0 < d ∧ IsChain tr j ∧ Function.Injective j ∧
        Finset.univ.image (fun r : Fin d ↦ (i, j r)) =
          H.edges.filter fun e ↦ H.color e = col) ∧
      H.usedColors.card ≤ 3 * opt hk σ ∧
      tr.obj ≤ 2 * opt hk σ + H.edges.card := by
  obtain ⟨H, hchains, hcol, hobj⟩ :=
    lemma_coloredErrorGraphExistence_of_trace (beladyTrace hk σ) tr
  rw [← opt_eq] at hcol hobj
  exact ⟨H, hchains, hcol, by omega⟩

end ChainGraph

end Papers.arxiv_2410_01760
