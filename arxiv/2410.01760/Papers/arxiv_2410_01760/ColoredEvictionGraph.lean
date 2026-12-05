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

public import Papers.arxiv_2410_01760.EvictionGraph

/-!
# Edge-Colored Eviction Graphs (Lemma 6.6)

This module formalizes:
* Shared structural lemmas on the dynamic bipartite matching sequence `matchingSeq`
  (`isoA_preserved_le`, `mistakePair_left_unique`, `last_transition_to_isoQ`), reused in
  `ChainEvictionGraph.lean`.
* **Lemma 6.6 (`Lemma_ColoredErrorGraphExistence1`, `main.tex:528–540`)**: existence of an
  edge-colored eviction graph `H` for any feasible execution `tr : CacheTrace k σ` using at most
  `optTr.evictionCount ≤ OPT` colors such that same-color edges share the same source vertex and
  correspond to non-overlapping evictions, with chronological color ordering at each source and
  `tr.obj ≤ OPT + |E|`.

## Main definitions

* `Papers.arxiv_2410_01760.ColoredEvictionGraph`: edge-colored eviction graph whose colors
  partition edges by shared source vertex.

## Main results

* `Papers.arxiv_2410_01760.isoA_preserved_le`,
  `Papers.arxiv_2410_01760.mistakePair_left_unique`,
  `Papers.arxiv_2410_01760.last_transition_to_isoQ`: structural invariants of `matchingSeq`.
* `Papers.arxiv_2410_01760.lemma_coloredErrorGraphExistence1_of_trace`,
  `Papers.arxiv_2410_01760.lemma_coloredErrorGraphExistence1`: Lemma 6.6.
-/

public section

namespace Papers.arxiv_2410_01760

section ColoredGraph

variable {α : Type*} [DecidableEq α] {k T : ℕ} {σ : Fin T → α}

/-! ### Shared structural lemmas on `matchingSeq` -/

/-- If `a` is isolated in `matchingSeq optTr tr m₁` and stays in `optTr.idxSet m₂` (`m₁ ≤ m₂`),
then `a` remains isolated in `matchingSeq optTr tr m₂`. -/
theorem isoA_preserved_le (optTr tr : CacheTrace k σ) {m₁ m₂ : Fin (T + 1)} (hle : m₁ ≤ m₂)
    {a : Fin T} (ha_iso : a ∈ (matchingSeq optTr tr m₁).isoA) (ha_mem : a ∈ optTr.idxSet m₂) :
    a ∈ (matchingSeq optTr tr m₂).isoA := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
  induction d generalizing m₂ with
  | zero =>
    have heq : m₂ = m₁ := Fin.ext (by omega)
    rwa [heq]
  | succ d ih =>
    have hm₂_pos : 0 < m₂.val := by omega
    let t : Fin T := ⟨m₂.val - 1, by omega⟩
    have hm₂_eq : m₂ = t.succ := Fin.ext (by simp [t]; omega)
    have hle' : m₁ ≤ t.castSucc := Fin.le_iff_val_le_val.mpr (by simp [t]; omega)
    have hlt_a : a.val < t.castSucc.val := by
      have ha₁ : a.val < m₁.val := optTr.lt_of_mem_idxSet m₁ (Finset.mem_sdiff.mp ha_iso).1
      simp only [Fin.val_castSucc, t]; omega
    have ha_prev : a ∈ optTr.idxSet t.castSucc :=
      optTr.mem_idxSet_of_le_of_mem hlt_a (Fin.castSucc_le_succ t) (hm₂_eq ▸ ha_mem)
    have ha_iso_prev : a ∈ (matchingSeq optTr tr t.castSucc).isoA :=
      ih hle' ha_prev (by simp [t]; omega)
    rw [hm₂_eq, matchingSeq_succ]
    exact Finset.mem_sdiff.mpr
      ⟨hm₂_eq ▸ ha_mem, (matchingStepAt optTr tr t).left_iso_preserved a ha_iso_prev⟩

/-- Each vertex `h_b` can appear as the left entry of `(matchingStepAt optTr tr t).mistakePair`
at most once across the entire trace. -/
theorem mistakePair_left_unique (optTr tr : CacheTrace k σ) {t₁ t₂ : Fin T} {h₁ b₁ h₂ b₂ : Fin T}
    (hm₁ : (matchingStepAt optTr tr t₁).mistakePair = some (h₁, b₁))
    (hm₂ : (matchingStepAt optTr tr t₂).mistakePair = some (h₂, b₂))
    (heq : h₁ = h₂) : t₁ = t₂ := by
  subst heq
  by_contra hne
  have aux : ∀ {u v : Fin T} {b_u b_v : Fin T}, u < v →
      (matchingStepAt optTr tr u).mistakePair = some (h₁, b_u) →
      (matchingStepAt optTr tr v).mistakePair = some (h₁, b_v) → False := by
    intro u v b_u b_v huv hmu hmv
    obtain ⟨_, _, hh_iso_u, _⟩ := (matchingStepAt optTr tr u).mistake_spec h₁ b_u hmu
    obtain ⟨_, hmatch_v, _, _⟩ := (matchingStepAt optTr tr v).mistake_spec h₁ b_v hmv
    have hle : u.succ ≤ v.castSucc := Fin.le_iff_val_le_val.mpr (by
      simp only [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp huv)
    have hh_iso_u' : h₁ ∈ (matchingSeq optTr tr u.succ).isoA := by
      rwa [matchingSeq_succ]
    have hh_mem_v : h₁ ∈ optTr.idxSet v.castSucc :=
      (matchingSeq optTr tr v.castSucc).left_mem _ hmatch_v
    have hh_iso_v : h₁ ∈ (matchingSeq optTr tr v.castSucc).isoA :=
      isoA_preserved_le optTr tr hle hh_iso_u' hh_mem_v
    exact (Finset.mem_sdiff.mp hh_iso_v).2
      (Finset.mem_image.mpr ⟨(h₁, b_v), hmatch_v, rfl⟩)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux hlt hm₁ hm₂
  · exact aux hgt hm₂ hm₁

/-- If `c ∈ (matchingSeq optTr tr m).isoQ`, then there is a last step `s < m` at which `c`
transitioned from `rightMatched` to `isoQ`: `c` stays in `isoQ` throughout `(s, m]`, and at step
`s` there is `a` with `(a, c) ∈ (matchingSeq optTr tr s.castSucc).edges` and
`optTr.evicted s = some a`. -/
theorem last_transition_to_isoQ (optTr tr : CacheTrace k σ) {m : Fin (T + 1)} {c : Fin T}
    (hc : c ∈ (matchingSeq optTr tr m).isoQ) :
    ∃ s : Fin T, c.val < s.val ∧ s.val < m.val ∧
      (∀ u : Fin (T + 1), s.succ ≤ u → u ≤ m → c ∈ (matchingSeq optTr tr u).isoQ) ∧
      ∃ a : Fin T, (a, c) ∈ (matchingSeq optTr tr s.castSucc).edges ∧
        optTr.evicted s = some a := by
  classical
  have hc_mem : c ∈ tr.idxSet m := (Finset.mem_sdiff.mp hc).1
  have hc_lt_m : c.val < m.val := tr.lt_of_mem_idxSet m hc_mem
  have hc_matched_at_c : c ∈ (matchingSeq optTr tr c.succ).rightMatched := by
    rw [matchingSeq_succ]
    exact Finset.mem_image.mpr ⟨(c, c), (matchingStepAt optTr tr c).mem_self, rfl⟩
  let S : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦
    c.val < s.val ∧ s.val < m.val ∧ c ∈ (matchingSeq optTr tr s.castSucc).rightMatched ∧
      c ∈ (matchingSeq optTr tr s.succ).isoQ
  -- Prove existence of a transition by downward induction on `m`
  have hS_ne : S.Nonempty := by
    have hgen : ∀ (d : ℕ) (u : Fin (T + 1)), u.val = c.succ.val + d → u ≤ m →
        c ∈ (matchingSeq optTr tr u).isoQ →
        ∃ s : Fin T, c.val < s.val ∧ s.val < u.val ∧
          c ∈ (matchingSeq optTr tr s.castSucc).rightMatched ∧
          c ∈ (matchingSeq optTr tr s.succ).isoQ := by
      intro d
      induction d with
      | zero =>
        intro u hu _ hcu
        have heq : u = c.succ := Fin.ext (by omega)
        rw [heq] at hcu
        exact absurd hc_matched_at_c (Finset.mem_sdiff.mp hcu).2
      | succ d ih =>
        intro u hu hum hcu
        let s : Fin T := ⟨u.val - 1, by omega⟩
        have hs_val : s.val = u.val - 1 := rfl
        have hu_eq : u = s.succ := Fin.ext (by simp only [Fin.val_succ, hs_val]; omega)
        have hcs : c.val < s.val := by simp only [Fin.val_succ] at hu; omega
        have hc_s : c ∈ tr.idxSet s.castSucc :=
          tr.mem_idxSet_of_le_of_mem (by simp only [Fin.val_castSucc]; exact hcs)
            (Fin.le_iff_val_le_val.mpr (by
              have : u.val ≤ m.val := Fin.le_iff_val_le_val.mp hum
              simp only [Fin.val_castSucc, hs_val]; omega)) hc_mem
        by_cases hrm : c ∈ (matchingSeq optTr tr s.castSucc).rightMatched
        · exact ⟨s, hcs, by omega, hrm, hu_eq ▸ hcu⟩
        · have hc_iso_s : c ∈ (matchingSeq optTr tr s.castSucc).isoQ :=
            Finset.mem_sdiff.mpr ⟨hc_s, hrm⟩
          obtain ⟨s', h1, h2, h3, h4⟩ := ih s.castSucc
            (by simp only [Fin.val_castSucc, Fin.val_succ, hs_val] at hu ⊢; omega)
            (le_trans (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc, hs_val]; omega))
              hum) hc_iso_s
          exact ⟨s', h1, by simp only [Fin.val_castSucc, hs_val] at h2; omega, h3, h4⟩
    obtain ⟨s, h1, h2, h3, h4⟩ := hgen (m.val - c.succ.val) m (by simp; omega) le_rfl hc
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4⟩⟩
  let s := S.max' hS_ne
  have hs_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  obtain ⟨_, hcs, hsm, hs_rm, hs_iso⟩ := hs_mem
  have hstay : ∀ u : Fin (T + 1), s.succ ≤ u → u ≤ m → c ∈ (matchingSeq optTr tr u).isoQ := by
    intro u hsu hum
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hsu)
    induction d generalizing u with
    | zero =>
      have heq : u = s.succ := Fin.ext (by omega)
      rwa [heq]
    | succ d ih =>
      -- If `c` is not in `isoQ` at `u`, then since `c ∈ isoQ` at `m`, there must be a later
      -- transition `s' > s` in `S`, contradicting maximality of `s`!
      by_contra hnot
      have hc_u : c ∈ tr.idxSet u :=
        tr.mem_idxSet_of_le_of_mem (by
          have : s.succ.val ≤ u.val := Fin.le_iff_val_le_val.mp hsu
          simp only [Fin.val_succ] at this; omega) hum hc_mem
      have hrm_u : c ∈ (matchingSeq optTr tr u).rightMatched := by
        by_contra hnot_rm
        exact hnot (Finset.mem_sdiff.mpr ⟨hc_u, hnot_rm⟩)
      have hlater : ∀ (e : ℕ) (v : Fin (T + 1)), v.val = u.val + e → v ≤ m →
          c ∈ (matchingSeq optTr tr v).isoQ →
          ∃ s' : Fin T, u.val ≤ s'.val ∧ s'.val < v.val ∧
            c ∈ (matchingSeq optTr tr s'.castSucc).rightMatched ∧
            c ∈ (matchingSeq optTr tr s'.succ).isoQ := by
        intro e
        induction e with
        | zero =>
          intro v hv _ hcv
          have heq : v = u := Fin.ext (by omega)
          exact absurd (heq ▸ hcv) hnot
        | succ e ihe =>
          intro v hv hvm hcv
          let s' : Fin T := ⟨v.val - 1, by omega⟩
          have hs'_val : s'.val = v.val - 1 := rfl
          have hv_eq : v = s'.succ := Fin.ext (by simp only [Fin.val_succ, hs'_val]; omega)
          have hcs' : c.val < s'.val := by
            have : s.succ.val ≤ u.val := Fin.le_iff_val_le_val.mp hsu
            simp only [Fin.val_succ] at this; omega
          have hc_s' : c ∈ tr.idxSet s'.castSucc :=
            tr.mem_idxSet_of_le_of_mem (by simp only [Fin.val_castSucc]; exact hcs')
              (Fin.le_iff_val_le_val.mpr (by
                have : v.val ≤ m.val := Fin.le_iff_val_le_val.mp hvm
                simp only [Fin.val_castSucc, hs'_val]; omega)) hc_mem
          by_cases hrm' : c ∈ (matchingSeq optTr tr s'.castSucc).rightMatched
          · exact ⟨s', by omega, by omega, hrm', hv_eq ▸ hcv⟩
          · have hle_v : s'.castSucc ≤ v := Fin.le_iff_val_le_val.mpr (by
              simp only [Fin.val_castSucc, hs'_val]; omega)
            obtain ⟨s'', h1, h2, h3, h4⟩ := ihe s'.castSucc
              (by simp only [Fin.val_castSucc, hs'_val]; omega)
              (le_trans hle_v hvm) (Finset.mem_sdiff.mpr ⟨hc_s', hrm'⟩)
            exact ⟨s'', h1, by simp only [Fin.val_castSucc, hs'_val] at h2; omega, h3, h4⟩
      have hum_val : u.val ≤ m.val := Fin.le_iff_val_le_val.mp hum
      obtain ⟨s', h1, h2, h3, h4⟩ := hlater (m.val - u.val) m (by omega) le_rfl hc
      have hs'_mem : s' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have : s.succ.val ≤ u.val := Fin.le_iff_val_le_val.mp hsu
        simp only [Fin.val_succ] at this; omega, h2, h3, h4⟩
      have hle_max : s' ≤ s := Finset.le_max' S s' hs'_mem
      have : s.succ.val ≤ u.val := Fin.le_iff_val_le_val.mp hsu
      have : s'.val ≤ s.val := Fin.le_iff_val_le_val.mp hle_max
      simp only [Fin.val_succ] at *
      omega
  have hs_iso' : c ∈ (matchingStepAt optTr tr s).next.isoQ := by
    rwa [← matchingSeq_succ]
  obtain ⟨a, hac, hev⟩ := (matchingStepAt optTr tr s).newly_isoQ_evicted_by_opt c hs_iso' hs_rm
  exact ⟨s, hcs, hsm, hstay, a, hac, hev⟩

/-! ### Edge-colored eviction graphs and Lemma 6.6 (`Lemma_ColoredErrorGraphExistence1`) -/

/-- An edge-colored eviction graph whose colors partition edges into groups sharing the same
source vertex. -/
structure ColoredEvictionGraph (tr : CacheTrace k σ) extends EvictionGraph tr where
  /-- Color assigned to each edge. -/
  color : Fin T × Fin T → ℕ
  /-- Finite set of colors appearing on `edges`. -/
  usedColors : Finset ℕ
  /-- Every edge has a color in `usedColors`. -/
  color_mem : ∀ e ∈ edges, color e ∈ usedColors
  /-- Edges of the same color share the same source vertex. -/
  same_source : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, color e₁ = color e₂ → e₁.1 = e₂.1

/-- Inductive reservation state for the proof of Lemma 6.6 (`Lemma_ColoredErrorGraphExistence1`). -/
private structure Res1State (optTr tr : CacheTrace k σ) (m : Fin (T + 1)) where
  /-- Reservation matching `X̃(m)` between `isoA(X(m))` and `tr.idxSet m`. -/
  res : Finset (Fin T × Fin T)
  res_left_isoA : ∀ e ∈ res, e.1 ∈ (matchingSeq optTr tr m).isoA
  res_right_mem : ∀ e ∈ res, e.2 ∈ tr.idxSet m
  res_left_inj : ∀ e₁ ∈ res, ∀ e₂ ∈ res, e₁.1 = e₂.1 → e₁ = e₂
  res_right_inj : ∀ e₁ ∈ res, ∀ e₂ ∈ res, e₁.2 = e₂.2 → e₁ = e₂
  /-- Edges added to `H` at mistake steps `t < m`. -/
  edges : Finset (Fin T × Fin T)
  edge_valid : ∀ e ∈ edges, ∃ t : Fin T, t.val < m.val ∧
    tr.evicted t = some e.2 ∧ e.1 ∈ tr.idxSet t.castSucc ∧ nextReq σ e.2 < nextReq σ e.1
  inDegree_le_one : ∀ i₁ i₂ j, (i₁, j) ∈ edges → (i₂, j) ∈ edges → i₁ = i₂
  card_edges : edges.card =
    (Finset.univ.filter fun t : Fin T ↦
      t.val < m.val ∧ (matchingStepAt optTr tr t).mistakePair.isSome).card
  /-- Color map `Fin T × Fin T → ℕ` (each color equals the creation step `t₀.val < m.val`). -/
  color : Fin T × Fin T → ℕ
  usedColors : Finset ℕ
  color_mem : ∀ e ∈ edges, color e ∈ usedColors
  color_lt : ∀ col ∈ usedColors, col < m.val
  same_source : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, color e₁ = color e₂ → e₁.1 = e₂.1
  /-- Chronological ordering across colors at the same source vertex. -/
  color_chron : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.1 = e₂.1 → color e₁ < color e₂ →
    ∀ t₁ t₂ : Fin T, tr.evicted t₁ = some e₁.2 → tr.evicted t₂ = some e₂.2 → t₁.val < t₂.val
  /-- Non-overlapping evictions within each color. -/
  nonOverlapping : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → color e₁ = color e₂ →
    NonOverlapping tr e₁.2 e₂.2
  /-- Most recent edge `(b', h_b', col, t')` added out of vertex `c`. -/
  lastInfo : Fin T → Option (Fin T × Fin T × ℕ × Fin T)
  lastInfo_spec : ∀ c b' h_b' col t', lastInfo c = some (b', h_b', col, t') →
    t'.val < m.val ∧
    (matchingStepAt optTr tr t').mistakePair = some (h_b', b') ∧
    (c, b') ∈ edges ∧ color (c, b') = col ∧
    nextReq σ b' ≤ nextReq σ h_b' ∧ h_b'.val < t'.val ∧
    (∀ e ∈ edges, e.1 = c → color e ≤ col) ∧
    (∀ e ∈ edges, color e = col → ∀ t_e : Fin T, tr.evicted t_e = some e.2 →
      t_e = t' ∨ nextReq σ e.2 ≤ t'.val) ∧
    (c ∈ tr.idxSet m → m.val ≤ nextReq σ b' →
      (h_b', c) ∈ res ∨ ∃ s : Fin T, t'.val < s.val ∧ s.val < m.val ∧
        optTr.evicted s = some h_b' ∧ h_b' ∈ (matchingSeq optTr tr s.castSucc).isoA)
  /-- Every existing edge `(c, b)` has `lastInfo c` populated. -/
  edge_has_lastInfo : ∀ e ∈ edges, (lastInfo e.1).isSome
  /-- Distinct `c` with `lastInfo` have distinct creation steps `t'` (hence distinct `h_b'`). -/
  lastInfo_step_inj : ∀ c₁ c₂ b₁ h₁ col₁ t₁ b₂ h₂ col₂ t₂,
    lastInfo c₁ = some (b₁, h₁, col₁, t₁) → lastInfo c₂ = some (b₂, h₂, col₂, t₂) →
    t₁ = t₂ → c₁ = c₂
  /-- Witness injection from `usedColors` into eviction steps of `optTr` before `m`. -/
  witness : ℕ → Fin T
  witness_lt : ∀ col ∈ usedColors, (witness col).val < m.val
  witness_evict : ∀ col ∈ usedColors, (optTr.evicted (witness col)).isSome
  witness_inj : Set.InjOn witness (usedColors : Set ℕ)
  /-- Disjointness between `usedColors` witnesses and future first-edge / active-reservation
  witnesses. -/
  witness_fresh_first : ∀ col ∈ usedColors, ∀ c : Fin T, lastInfo c = none →
    ∀ a : Fin T, (a, c) ∈ (matchingSeq optTr tr (witness col).castSucc).edges →
      optTr.evicted (witness col) ≠ some a
  witness_fresh_active : ∀ col ∈ usedColors, ∀ c b' h_b' col' t',
    lastInfo c = some (b', h_b', col', t') → optTr.evicted (witness col) ≠ some h_b'

/-- Base state at `m = 0`. -/
private def res1Init (optTr tr : CacheTrace k σ) (hT : 0 < T) : Res1State optTr tr 0 where
  res := ∅
  res_left_isoA _ h := absurd h (Finset.notMem_empty _)
  res_right_mem _ h := absurd h (Finset.notMem_empty _)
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
  color_chron _ h := absurd h (Finset.notMem_empty _)
  nonOverlapping _ h := absurd h (Finset.notMem_empty _)
  lastInfo _ := none
  lastInfo_spec _ _ _ _ _ h := by cases h
  edge_has_lastInfo _ h := absurd h (Finset.notMem_empty _)
  lastInfo_step_inj _ _ _ _ _ _ _ _ _ _ h := by cases h
  witness _ := ⟨0, hT⟩
  witness_lt _ h := absurd h (Finset.notMem_empty _)
  witness_evict _ h := absurd h (Finset.notMem_empty _)
  witness_inj _ h := absurd h (Finset.notMem_empty _)
  witness_fresh_first _ h := absurd h (Finset.notMem_empty _)
  witness_fresh_active _ h := absurd h (Finset.notMem_empty _)

/-- One step of the reservation & coloring construction for Lemma 6.6. -/
private noncomputable def res1Step (optTr tr : CacheTrace k σ) (t : Fin T)
    (st : Res1State optTr tr t.castSucc) : Res1State optTr tr t.succ := by
  classical
  let resBase := st.res.filter fun e ↦ e.1 ∈ optTr.idxSet t.succ ∧ e.2 ∈ tr.idxSet t.succ
  have hresBase_isoA : ∀ e ∈ resBase, e.1 ∈ (matchingSeq optTr tr t.succ).isoA := by
    intro e he
    obtain ⟨he_res, he1, _⟩ := Finset.mem_filter.mp he
    rw [matchingSeq_succ]
    exact Finset.mem_sdiff.mpr
      ⟨he1, (matchingStepAt optTr tr t).left_iso_preserved e.1 (st.res_left_isoA e he_res)⟩
  have hresBase_right : ∀ e ∈ resBase, e.2 ∈ tr.idxSet t.succ :=
    fun e he ↦ (Finset.mem_filter.mp he).2.2
  have hresBase_linj : ∀ e₁ ∈ resBase, ∀ e₂ ∈ resBase, e₁.1 = e₂.1 → e₁ = e₂ :=
    fun e₁ h₁ e₂ h₂ ↦ st.res_left_inj e₁ (Finset.mem_filter.mp h₁).1 e₂
      (Finset.mem_filter.mp h₂).1
  have hresBase_rinj : ∀ e₁ ∈ resBase, ∀ e₂ ∈ resBase, e₁.2 = e₂.2 → e₁ = e₂ :=
    fun e₁ h₁ e₂ h₂ ↦ st.res_right_inj e₁ (Finset.mem_filter.mp h₁).1 e₂
      (Finset.mem_filter.mp h₂).1
  -- Key reservation preservation for `resBase`
  have hresBase_keep : ∀ c b' h_b' col t', st.lastInfo c = some (b', h_b', col, t') →
      c ∈ tr.idxSet t.succ → t.succ.val ≤ nextReq σ b' →
      (h_b', c) ∈ resBase ∨ ∃ s : Fin T, t'.val < s.val ∧ s.val < t.succ.val ∧
        optTr.evicted s = some h_b' ∧ h_b' ∈ (matchingSeq optTr tr s.castSucc).isoA := by
    intro c b' h_b' col t' hli hc_succ hle_ν
    obtain ⟨ht'_lt, _, hc_edge, _, hν_le, hhb_lt, _, _, hres_prev⟩ :=
      st.lastInfo_spec c b' h_b' col t' hli
    have hc_lt_t : c.val < t.castSucc.val := by
      obtain ⟨t_e, ht_e_lt, _, hc_mem_e, _⟩ := st.edge_valid (c, b') hc_edge
      have hc_lt_e := tr.lt_of_mem_idxSet t_e.castSucc hc_mem_e
      simp only [Fin.val_castSucc] at ht_e_lt hc_lt_e ⊢
      omega
    have hc_prev : c ∈ tr.idxSet t.castSucc :=
      tr.mem_idxSet_of_le_of_mem hc_lt_t (Fin.castSucc_le_succ t) hc_succ
    have hle_prev : t.castSucc.val ≤ nextReq σ b' := by
      simp only [Fin.val_castSucc, Fin.val_succ] at hle_ν ⊢; omega
    rcases hres_prev hc_prev hle_prev with hmem | ⟨s, h1, h2, h3, h4⟩
    · by_cases hhb_succ : h_b' ∈ optTr.idxSet t.succ
      · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, hhb_succ, hc_succ⟩)
      · right
        have hhb_iso : h_b' ∈ (matchingSeq optTr tr t.castSucc).isoA := st.res_left_isoA _ hmem
        have hhb_prev : h_b' ∈ optTr.idxSet t.castSucc := (Finset.mem_sdiff.mp hhb_iso).1
        have hhb_lt_t : h_b'.val < t.val := by
          simp only [Fin.val_castSucc] at ht'_lt; omega
        have hσ_ne : σ h_b' ≠ σ t :=
          (sigma_ne_of_lt_of_lt_nextReq (Fin.lt_def.mpr hhb_lt_t) (by
            simp only [Fin.val_succ] at hle_ν; omega)).symm
        -- Since `h_b'` left `optTr.idxSet` at step `t` and `σ h_b' ≠ σ t`, `optTr` evicted `h_b'`
        have hev_opt : optTr.evicted t = some h_b' := by
          by_cases hhit : ∃ j ∈ optTr.idxSet t.castSucc, σ j = σ t
          · obtain ⟨j, hj, hσj⟩ := hhit
            have hidx := (optTr.step_hit t j hj hσj).2
            have hne_j : h_b' ≠ j := fun h ↦ hσ_ne (h ▸ hσj)
            exact absurd (hidx ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_j, hhb_prev⟩))
              hhb_succ
          · push Not at hhit
            by_cases hlt_k : (optTr.idxSet t.castSucc).card < k
            · have hidx := (optTr.step_insert t hhit hlt_k).2
              exact absurd (hidx ▸ Finset.mem_insert_of_mem hhb_prev) hhb_succ
            · obtain ⟨a, _, heva, hidx⟩ := optTr.step_evict t hhit (Nat.le_of_not_lt hlt_k)
              by_cases hha : h_b' = a
              · exact hha ▸ heva
              · exact absurd (hidx ▸ Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hha, hhb_prev⟩)) hhb_succ
        exact ⟨t, by simp only [Fin.val_castSucc] at ht'_lt; omega,
          by simp, hev_opt, hhb_iso⟩
    · exact Or.inr ⟨s, h1, lt_trans h2 (by simp), h3, h4⟩
  -- Helper for updating mistake-step count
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
  cases hmp : (matchingStepAt optTr tr t).mistakePair with
  | none =>
    exact
      { res := resBase
        res_left_isoA := hresBase_isoA
        res_right_mem := hresBase_right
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
        color_chron := st.color_chron
        nonOverlapping := st.nonOverlapping
        lastInfo := st.lastInfo
        lastInfo_spec := fun c b' h_b' col t' hli ↦ by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := st.lastInfo_spec c b' h_b' col t' hli
          exact ⟨lt_trans h1 (by simp), h2, h3, h4, h5, h6, h7, h8,
            hresBase_keep c b' h_b' col t' hli⟩
        edge_has_lastInfo := st.edge_has_lastInfo
        lastInfo_step_inj := st.lastInfo_step_inj
        witness := st.witness
        witness_lt := fun col hcol ↦ lt_trans (st.witness_lt col hcol) (by simp)
        witness_evict := st.witness_evict
        witness_inj := st.witness_inj
        witness_fresh_first := st.witness_fresh_first
        witness_fresh_active := st.witness_fresh_active }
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
      have he_res := (Finset.mem_filter.mp he).1
      have he1_iso := st.res_left_isoA e he_res
      rw [he1] at he1_iso
      exact (Finset.mem_sdiff.mp he1_iso).2
        (Finset.mem_image.mpr ⟨(h_b, b), hmatch_hb, rfl⟩)
    -- Show `(isoQ \ resBase.image Prod.snd).Nonempty` via `card resBase < card isoA = card isoQ`
    have hsub_isoA : resBase.image Prod.fst ⊆ (matchingSeq optTr tr t.succ).isoA.erase h_b := by
      intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_erase.mpr ⟨fun heq ↦ hhb_not_resBase (heq ▸ ha), hresBase_isoA e he⟩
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
    let bt := Classical.choose hunres_ne
    have hbt_spec := Finset.mem_sdiff.mp (Classical.choose_spec hunres_ne)
    have hbt_isoQ : bt ∈ (matchingSeq optTr tr t.succ).isoQ := hbt_spec.1
    have hbt_unres : bt ∉ resBase.image Prod.snd := hbt_spec.2
    have hbt_isoQ' : bt ∈ (matchingStepAt optTr tr t).next.isoQ := by
      rwa [← matchingSeq_succ]
    obtain ⟨hbt_mem_prev, hν_lt⟩ := hall_isoQ bt hbt_isoQ'
    have hbt_mem_succ : bt ∈ tr.idxSet t.succ := (Finset.mem_sdiff.mp hbt_isoQ).1
    have hnot_in_edges : ∀ i : Fin T, (i, b) ∉ st.edges := by
      intro i hi
      obtain ⟨s, hs, hevs, _, _⟩ := st.edge_valid (i, b) hi
      have heq := tr.eq_of_evicted_eq_some hevs hevQ
      subst heq; simp only [Fin.val_castSucc] at hs; exact Nat.lt_irrefl _ hs
    have hhb_not_evicted : ∀ s : Fin T, s.val < t.succ.val → optTr.evicted s ≠ some h_b := by
      intro s hs hevs
      have hnot := optTr.evicted_eq_some_spec hevs
      have hmem : h_b ∈ optTr.idxSet t.succ := (Finset.mem_sdiff.mp hhb_iso_succ).1
      -- `h_b` was evicted at `s ≤ t`, so `h_b ∉ optTr.idxSet t.succ`!
      have hhb_lt_s : h_b.val < s.val := by
        simpa only [Fin.val_castSucc] using optTr.lt_of_mem_idxSet s.castSucc hnot.2.1
      have hnot_s : h_b ∉ optTr.idxSet s.succ := by
        rw [hnot.2.2.2]
        simp [Finset.mem_insert, Finset.mem_erase, ne_of_lt (Fin.lt_def.mpr hhb_lt_s)]
      by_cases hst : s = t
      · subst hst; exact hnot_s hmem
      · have hs_lt_t : s.val < t.val := by simp only [Fin.val_succ] at hs; omega
        have hlt_hb : h_b.val < s.succ.val := by simp only [Fin.val_succ]; omega
        exact hnot_s (optTr.mem_idxSet_of_le_of_mem hlt_hb
          (Fin.le_iff_val_le_val.mpr (by simp; omega)) hmem)
    let resNext := insert (h_b, bt) resBase
    let edgesNext := insert (bt, b) st.edges
    have hresNext_isoA : ∀ e ∈ resNext, e.1 ∈ (matchingSeq optTr tr t.succ).isoA := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hhb_iso_succ
      · exact hresBase_isoA e he'
    have hresNext_right : ∀ e ∈ resNext, e.2 ∈ tr.idxSet t.succ := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hbt_mem_succ
      · exact hresBase_right e he'
    have hresNext_linj : ∀ e₁ ∈ resNext, ∀ e₂ ∈ resNext, e₁.1 = e₂.1 → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ heq
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd (Finset.mem_image.mpr ⟨e₂, h₂', heq.symm⟩) hhb_not_resBase
      · exact absurd (Finset.mem_image.mpr ⟨e₁, h₁', heq⟩) hhb_not_resBase
      · exact hresBase_linj e₁ h₁' e₂ h₂' heq
    have hresNext_rinj : ∀ e₁ ∈ resNext, ∀ e₂ ∈ resNext, e₁.2 = e₂.2 → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ heq
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd (Finset.mem_image.mpr ⟨e₂, h₂', heq.symm⟩) hbt_unres
      · exact absurd (Finset.mem_image.mpr ⟨e₁, h₁', heq⟩) hbt_unres
      · exact hresBase_rinj e₁ h₁' e₂ h₂' heq
    have hedge_valid_next : ∀ e ∈ edgesNext, ∃ s : Fin T, s.val < t.succ.val ∧
        tr.evicted s = some e.2 ∧ e.1 ∈ tr.idxSet s.castSucc ∧ nextReq σ e.2 < nextReq σ e.1 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨t, by simp, hevQ, hbt_mem_prev, hν_lt⟩
      · obtain ⟨s, hs, h1, h2, h3⟩ := st.edge_valid e he'
        exact ⟨s, lt_trans hs (by simp), h1, h2, h3⟩
    have hinDeg_next : ∀ i₁ i₂ j, (i₁, j) ∈ edgesNext → (i₂, j) ∈ edgesNext → i₁ = i₂ := by
      intro i₁ i₂ j h₁ h₂
      rcases Finset.mem_insert.mp h₁ with he₁ | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with he₂ | h₂'
      · exact (congrArg Prod.fst he₁).trans (congrArg Prod.fst he₂).symm
      · have hjb : j = b := congrArg Prod.snd he₁
        exact absurd (hjb ▸ h₂') (hnot_in_edges i₂)
      · have hjb : j = b := congrArg Prod.snd he₂
        exact absurd (hjb ▸ h₁') (hnot_in_edges i₁)
      · exact st.inDegree_le_one i₁ i₂ j h₁' h₂'
    have hcard_edges_next : edgesNext.card =
        (Finset.univ.filter fun s : Fin T ↦
          s.val < t.succ.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome).card := by
      rw [Finset.card_insert_of_notMem (hnot_in_edges bt), st.card_edges, hfilt_card, hmp]
      simp
    have hν_hb : nextReq σ b ≤ nextReq σ h_b :=
      (matchingSeq optTr tr t.castSucc).nextReq_ge (h_b, b) hmatch_hb
    have hhb_lt_t : h_b.val < t.val :=
      optTr.lt_of_mem_idxSet t.castSucc
        ((matchingSeq optTr tr t.castSucc).left_mem (h_b, b) hmatch_hb)
    -- Split on `st.lastInfo bt`: Subcase 1 (first edge), Subcase 2 (overlap), Subcase 3 (reuse)
    cases hli_bt : st.lastInfo bt with
    | none =>
      -- **Subcase 1**: first outgoing edge from `bt`, new color `t.val`, witness `s₁`
      have htrans := last_transition_to_isoQ optTr tr hbt_isoQ
      let s₁ := Classical.choose htrans
      have hs₁_spec := Classical.choose_spec htrans
      have hs₁_lt : s₁.val < t.succ.val := hs₁_spec.2.1
      let a₁ := Classical.choose hs₁_spec.2.2.2
      have ha₁_match : (a₁, bt) ∈ (matchingSeq optTr tr s₁.castSucc).edges :=
        (Classical.choose_spec hs₁_spec.2.2.2).1
      have ha₁_ev : optTr.evicted s₁ = some a₁ := (Classical.choose_spec hs₁_spec.2.2.2).2
      have hs₁_fresh : ∀ col ∈ st.usedColors, st.witness col ≠ s₁ := by
        intro col hcol heq
        have hfr := st.witness_fresh_first col hcol bt hli_bt a₁ (heq ▸ ha₁_match)
        exact hfr (heq ▸ ha₁_ev)
      have hcol_not_mem : t.val ∉ st.usedColors := fun h ↦
        Nat.lt_irrefl t.val (st.color_lt t.val h)
      have hbt_no_edges : ∀ e ∈ st.edges, e.1 ≠ bt := by
        intro e he h1
        have hsome := st.edge_has_lastInfo e he
        rw [h1, hli_bt] at hsome; simp at hsome
      let colorNext := Function.update st.color (bt, b) t.val
      let usedNext := insert t.val st.usedColors
      let lastInfoNext := Function.update st.lastInfo bt (some (b, h_b, t.val, t))
      let witnessNext := Function.update st.witness t.val s₁
      refine
        { res := resNext
          res_left_isoA := hresNext_isoA
          res_right_mem := hresNext_right
          res_left_inj := hresNext_linj
          res_right_inj := hresNext_rinj
          edges := edgesNext
          edge_valid := hedge_valid_next
          inDegree_le_one := hinDeg_next
          card_edges := hcard_edges_next
          color := colorNext
          usedColors := usedNext
          color_mem := ?_
          color_lt := ?_
          same_source := ?_
          color_chron := ?_
          nonOverlapping := ?_
          lastInfo := lastInfoNext
          lastInfo_spec := ?_
          edge_has_lastInfo := ?_
          lastInfo_step_inj := ?_
          witness := witnessNext
          witness_lt := ?_
          witness_evict := ?_
          witness_inj := ?_
          witness_fresh_first := ?_
          witness_fresh_active := ?_ }
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · simp [colorNext, usedNext]
        · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
          exact Finset.mem_insert_of_mem (by simpa [colorNext, hne] using st.color_mem e he')
      · intro col hcol
        rcases Finset.mem_insert.mp hcol with rfl | hcol'
        · simp
        · exact lt_trans (st.color_lt col hcol') (by simp)
      · intro e₁ h₁ e₂ h₂ hcol
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · rfl
        · have hne : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
          simp only [colorNext, Function.update_self, Function.update_of_ne hne] at hcol
          exact absurd (hcol ▸ st.color_mem e₂ h₂') hcol_not_mem
        · have hne : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
          simp only [colorNext, Function.update_self, Function.update_of_ne hne] at hcol
          exact absurd (hcol.symm ▸ st.color_mem e₁ h₁') hcol_not_mem
        · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
          have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
          simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
          exact st.same_source e₁ h₁' e₂ h₂' hcol
      · intro e₁ h₁ e₂ h₂ hsrc hclt t₁ t₂ hev₁ hev₂
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact absurd hclt (Nat.lt_irrefl _)
        · exact absurd hsrc.symm (hbt_no_edges e₂ h₂')
        · exact absurd hsrc (hbt_no_edges e₁ h₁')
        · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
          have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
          simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hclt
          exact st.color_chron e₁ h₁' e₂ h₂' hsrc hclt t₁ t₂ hev₁ hev₂
      · intro e₁ h₁ e₂ h₂ hne hcol
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact absurd rfl hne
        · have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
          simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hcol
          exact absurd (hcol ▸ st.color_mem e₂ h₂') hcol_not_mem
        · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
          simp only [colorNext, Function.update_self, Function.update_of_ne hne₁] at hcol
          exact absurd (hcol.symm ▸ st.color_mem e₁ h₁') hcol_not_mem
        · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
          have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
          simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
          exact st.nonOverlapping e₁ h₁' e₂ h₂' hne hcol
      · intro c b' h_b' col t' hli
        by_cases hcb : c = bt
        · subst hcb
          simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hli
          rcases hli with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨by simp, hmp', Finset.mem_insert_self _ _, by simp [colorNext],
            hν_hb, hhb_lt_t, ?_, ?_, fun _ _ ↦ Or.inl (Finset.mem_insert_self _ _)⟩
          · intro e he he1
            rcases Finset.mem_insert.mp he with rfl | he'
            · simp [colorNext]
            · exact absurd he1 (hbt_no_edges e he')
          · intro e he hcol t_e hev_e
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact Or.inl (tr.eq_of_evicted_eq_some hev_e hevQ)
            · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
              simp only [colorNext, Function.update_of_ne hne] at hcol
              exact absurd (hcol ▸ st.color_mem e he') hcol_not_mem
        · simp only [lastInfoNext, Function.update_of_ne hcb] at hli
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := st.lastInfo_spec c b' h_b' col t' hli
          refine ⟨lt_trans h1 (by simp), h2, Finset.mem_insert_of_mem h3, ?_, h5, h6, ?_, ?_, ?_⟩
          · have hne : (c, b') ≠ (bt, b) := fun h ↦ hcb (congrArg Prod.fst h)
            simpa [colorNext, hne] using h4
          · intro e he he1
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact absurd he1.symm hcb
            · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
              simpa [colorNext, hne] using h7 e he' he1
          · intro e he hcol t_e hev_e
            rcases Finset.mem_insert.mp he with rfl | he'
            · simp only [colorNext, Function.update_self] at hcol
              have hcm : col ∈ st.usedColors := h4 ▸ st.color_mem (c, b') h3
              exact absurd (hcol ▸ hcm) hcol_not_mem
            · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
              simp only [colorNext, Function.update_of_ne hne] at hcol
              exact h8 e he' hcol t_e hev_e
          · intro hc_succ hle_ν
            rcases hresBase_keep c b' h_b' col t' hli hc_succ hle_ν with hm | hex
            · exact Or.inl (Finset.mem_insert_of_mem hm)
            · exact Or.inr hex
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · simp [lastInfoNext]
        · by_cases hcb : e.1 = bt
          · simp [lastInfoNext, hcb]
          · simpa [lastInfoNext, hcb] using st.edge_has_lastInfo e he'
      · intro c₁ c₂ b₁ h₁ col₁ t₁ b₂ h₂ col₂ t₂ hl₁ hl₂ ht_eq
        by_cases hc₁ : c₁ = bt <;> by_cases hc₂ : c₂ = bt
        · exact hc₁.trans hc₂.symm
        · subst hc₁
          simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hl₁
          simp only [lastInfoNext, Function.update_of_ne hc₂] at hl₂
          have ht₂ := (st.lastInfo_spec c₂ b₂ h₂ col₂ t₂ hl₂).1
          rw [← ht_eq, hl₁.2.2.2] at ht₂; exact absurd ht₂ (Nat.lt_irrefl _)
        · subst hc₂
          simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hl₂
          simp only [lastInfoNext, Function.update_of_ne hc₁] at hl₁
          have ht₁ := (st.lastInfo_spec c₁ b₁ h₁ col₁ t₁ hl₁).1
          rw [ht_eq, hl₂.2.2.2] at ht₁; exact absurd ht₁ (Nat.lt_irrefl _)
        · simp only [lastInfoNext, Function.update_of_ne hc₁] at hl₁
          simp only [lastInfoNext, Function.update_of_ne hc₂] at hl₂
          exact st.lastInfo_step_inj c₁ c₂ b₁ h₁ col₁ t₁ b₂ h₂ col₂ t₂ hl₁ hl₂ ht_eq
      · intro col hcol
        rcases Finset.mem_insert.mp hcol with rfl | hcol'
        · simpa [witnessNext] using hs₁_lt
        · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
          simpa [witnessNext, hne] using lt_trans (st.witness_lt col hcol') (by simp)
      · intro col hcol
        rcases Finset.mem_insert.mp hcol with rfl | hcol'
        · simp [witnessNext, ha₁_ev]
        · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
          simpa [witnessNext, hne] using st.witness_evict col hcol'
      · intro col₁ h₁ col₂ h₂ heq
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · rfl
        · have hne₂ : col₂ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₂')
          simp only [witnessNext, Function.update_self, Function.update_of_ne hne₂] at heq
          exact absurd heq.symm (hs₁_fresh col₂ h₂')
        · have hne₁ : col₁ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₁')
          simp only [witnessNext, Function.update_self, Function.update_of_ne hne₁] at heq
          exact absurd heq (hs₁_fresh col₁ h₁')
        · have hne₁ : col₁ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₁')
          have hne₂ : col₂ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₂')
          simp only [witnessNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at heq
          exact st.witness_inj h₁' h₂' heq
      · intro col hcol c hli_c a hac
        have hcb : c ≠ bt := by intro h; subst h; simp [lastInfoNext] at hli_c
        simp only [lastInfoNext, Function.update_of_ne hcb] at hli_c
        rcases Finset.mem_insert.mp hcol with rfl | hcol'
        · rw [show witnessNext t.val = s₁ by simp [witnessNext]] at hac ⊢
          intro hev_a
          have ha_eq : a₁ = a := Option.some.inj (ha₁_ev.symm.trans hev_a)
          have hpair := (matchingSeq optTr tr s₁.castSucc).left_inj (a₁, bt) ha₁_match (a, c) hac
            ha_eq
          exact hcb (congrArg Prod.snd hpair).symm
        · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
          rw [show witnessNext col = st.witness col by simp [witnessNext, hne]] at hac ⊢
          exact st.witness_fresh_first col hcol' c hli_c a hac
      · intro col hcol c b' h_b' col' t' hli_c
        by_cases hcb : c = bt
        · subst hcb
          simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hli_c
          rcases hli_c with ⟨rfl, rfl, rfl, rfl⟩
          rcases Finset.mem_insert.mp hcol with rfl | hcol'
          · simp only [witnessNext, Function.update_self]
            exact hhb_not_evicted s₁ hs₁_lt
          · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
            simp only [witnessNext, Function.update_of_ne hne]
            exact hhb_not_evicted (st.witness col) (lt_trans (st.witness_lt col hcol') (by simp))
        · simp only [lastInfoNext, Function.update_of_ne hcb] at hli_c
          rcases Finset.mem_insert.mp hcol with rfl | hcol'
          · simp only [witnessNext, Function.update_self]
            intro hev_hb
            have ha_eq : a₁ = h_b' := Option.some.inj (ha₁_ev.symm.trans hev_hb)
            -- `h_b'` became `isoA` at `t'.succ` and `a₁` is `leftMatched` at `s₁`, so `s₁ ≤ t'`,
            -- wait: could `optTr` have evicted `h_b'` at `s₁ ≤ t'`? NO, `h_b' ∈ optTr.idxSet
            -- t'.succ`!
            obtain ⟨_, hmp_t', _, _, _, _, _, _, _⟩ := st.lastInfo_spec c b' h_b' col' t' hli_c
            obtain ⟨_, hmatch_t', hhb'_iso, _⟩ :=
              (matchingStepAt optTr tr t').mistake_spec h_b' b' hmp_t'
            by_cases hle_st' : t'.succ ≤ s₁.castSucc
            · have hhb'_iso' : h_b' ∈ (matchingSeq optTr tr t'.succ).isoA := by
                rwa [matchingSeq_succ]
              have hmem_s₁ : h_b' ∈ optTr.idxSet s₁.castSucc :=
                ha_eq ▸ (matchingSeq optTr tr s₁.castSucc).left_mem _ ha₁_match
              have hiso_s₁ := isoA_preserved_le optTr tr hle_st' hhb'_iso' hmem_s₁
              exact (Finset.mem_sdiff.mp hiso_s₁).2
                (Finset.mem_image.mpr ⟨(a₁, bt), ha₁_match, ha_eq⟩)
            · have hs₁_le_t' : s₁.succ ≤ t'.castSucc ∨ s₁ = t' := by
                have hlt : s₁.castSucc < t'.succ := lt_of_not_ge hle_st'
                have hval : s₁.val < t'.val + 1 := Fin.lt_def.mp hlt
                by_cases heqs : s₁ = t'
                · exact Or.inr heqs
                · have hne : s₁.val ≠ t'.val := fun h ↦ heqs (Fin.ext h)
                  exact Or.inl (Fin.le_iff_val_le_val.mpr (by simp; omega))
              have hspec_s₁ := optTr.evicted_eq_some_spec hev_hb
              have hhb'_lt_s₁ : h_b'.val < s₁.val := by
                simpa only [Fin.val_castSucc] using optTr.lt_of_mem_idxSet s₁.castSucc hspec_s₁.2.1
              have hnot_s₁ : h_b' ∉ optTr.idxSet s₁.succ := by
                rw [hspec_s₁.2.2.2]
                simp [Finset.mem_insert, Finset.mem_erase, ne_of_lt (Fin.lt_def.mpr hhb'_lt_s₁)]
              rcases hs₁_le_t' with hle | rfl
              · have hmem_t' := (matchingSeq optTr tr t'.castSucc).left_mem _ hmatch_t'
                have hlt_hb' : h_b'.val < s₁.succ.val := by simp only [Fin.val_succ]; omega
                exact hnot_s₁ (optTr.mem_idxSet_of_le_of_mem hlt_hb' hle hmem_t')
              · exact hnot_s₁ (Finset.mem_sdiff.mp hhb'_iso).1
          · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
            simp only [witnessNext, Function.update_of_ne hne]
            exact st.witness_fresh_active col hcol' c b' h_b' col' t' hli_c
    | some info =>
      let b' := info.1
      let h_b' := info.2.1
      let col' := info.2.2.1
      let t' := info.2.2.2
      have hli_bt' : st.lastInfo bt = some (b', h_b', col', t') := hli_bt
      obtain ⟨ht'_lt, hmp_t', hbt_edge', hcol'_eq, hν_hb', hhb'_lt, hcol'_max, hcol'_nonov, _⟩ :=
        st.lastInfo_spec bt b' h_b' col' t' hli_bt'
      have hev_b' : tr.evicted t' = some b' :=
        ((matchingStepAt optTr tr t').mistake_spec h_b' b' hmp_t').1
      by_cases hov : t.val < nextReq σ b'
      · -- **Subcase 2**: overlap (`t < ν(b')`), new color `t.val`, witness `s₂` (evicts `h_b'`)
        have hkeep := hresBase_keep bt b' h_b' col' t' hli_bt' hbt_mem_succ
          (by simp only [Fin.val_succ]; omega)
        have hnot_res : (h_b', bt) ∉ resBase := fun h ↦
          hbt_unres (Finset.mem_image.mpr ⟨(h_b', bt), h, rfl⟩)
        have hex_s₂ : ∃ s : Fin T, t'.val < s.val ∧ s.val < t.succ.val ∧
            optTr.evicted s = some h_b' ∧ h_b' ∈ (matchingSeq optTr tr s.castSucc).isoA :=
          hkeep.resolve_left hnot_res
        let s₂ := Classical.choose hex_s₂
        have hs₂_spec := Classical.choose_spec hex_s₂
        have hs₂_lt : s₂.val < t.succ.val := hs₂_spec.2.1
        have hs₂_ev : optTr.evicted s₂ = some h_b' := hs₂_spec.2.2.1
        have hs₂_isoA : h_b' ∈ (matchingSeq optTr tr s₂.castSucc).isoA := hs₂_spec.2.2.2
        have hs₂_fresh : ∀ col ∈ st.usedColors, st.witness col ≠ s₂ := by
          intro col hcol heq
          exact st.witness_fresh_active col hcol bt b' h_b' col' t' hli_bt' (heq ▸ hs₂_ev)
        have hcol_not_mem : t.val ∉ st.usedColors := fun h ↦
          Nat.lt_irrefl t.val (st.color_lt t.val h)
        let colorNext := Function.update st.color (bt, b) t.val
        let usedNext := insert t.val st.usedColors
        let lastInfoNext := Function.update st.lastInfo bt (some (b, h_b, t.val, t))
        let witnessNext := Function.update st.witness t.val s₂
        refine
          { res := resNext
            res_left_isoA := hresNext_isoA
            res_right_mem := hresNext_right
            res_left_inj := hresNext_linj
            res_right_inj := hresNext_rinj
            edges := edgesNext
            edge_valid := hedge_valid_next
            inDegree_le_one := hinDeg_next
            card_edges := hcard_edges_next
            color := colorNext
            usedColors := usedNext
            color_mem := ?_
            color_lt := ?_
            same_source := ?_
            color_chron := ?_
            nonOverlapping := ?_
            lastInfo := lastInfoNext
            lastInfo_spec := ?_
            edge_has_lastInfo := ?_
            lastInfo_step_inj := ?_
            witness := witnessNext
            witness_lt := ?_
            witness_evict := ?_
            witness_inj := ?_
            witness_fresh_first := ?_
            witness_fresh_active := ?_ }
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp [colorNext, usedNext]
          · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
            exact Finset.mem_insert_of_mem (by simpa [colorNext, hne] using st.color_mem e he')
        · intro col hcol
          rcases Finset.mem_insert.mp hcol with rfl | hcol'
          · simp
          · exact lt_trans (st.color_lt col hcol') (by simp)
        · intro e₁ h₁ e₂ h₂ hcol
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · rfl
          · have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hcol
            exact absurd (hcol ▸ st.color_mem e₂ h₂') hcol_not_mem
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₁] at hcol
            exact absurd (hcol.symm ▸ st.color_mem e₁ h₁') hcol_not_mem
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
            exact st.same_source e₁ h₁' e₂ h₂' hcol
        · intro e₁ h₁ e₂ h₂ hsrc hclt t₁ t₂ hev₁ hev₂
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact absurd hclt (Nat.lt_irrefl _)
          · have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hclt
            exact absurd (lt_trans hclt (st.color_lt _ (st.color_mem e₂ h₂'))) (Nat.lt_irrefl _)
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            have ht₂_eq : t₂ = t := tr.eq_of_evicted_eq_some hev₂ hevQ
            obtain ⟨s₁, hs₁, hevs₁, _, _⟩ := st.edge_valid e₁ h₁'
            have ht₁_eq : t₁ = s₁ := tr.eq_of_evicted_eq_some hev₁ hevs₁
            rw [ht₁_eq, ht₂_eq]; exact hs₁
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hclt
            exact st.color_chron e₁ h₁' e₂ h₂' hsrc hclt t₁ t₂ hev₁ hev₂
        · intro e₁ h₁ e₂ h₂ hne hcol
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact absurd rfl hne
          · have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hcol
            exact absurd (hcol ▸ st.color_mem e₂ h₂') hcol_not_mem
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₁] at hcol
            exact absurd (hcol.symm ▸ st.color_mem e₁ h₁') hcol_not_mem
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
            exact st.nonOverlapping e₁ h₁' e₂ h₂' hne hcol
        · intro c b₀ h_b₀ col₀ t₀ hli
          by_cases hcb : c = bt
          · subst hcb
            simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hli
            rcases hli with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨by simp, hmp', Finset.mem_insert_self _ _, by simp [colorNext],
              hν_hb, hhb_lt_t, ?_, ?_, fun _ _ ↦ Or.inl (Finset.mem_insert_self _ _)⟩
            · intro e he _
              rcases Finset.mem_insert.mp he with rfl | he'
              · simp [colorNext]
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simp only [colorNext, Function.update_of_ne hne]
                exact Nat.le_of_lt (st.color_lt _ (st.color_mem e he'))
            · intro e he hcol t_e hev_e
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact Or.inl (tr.eq_of_evicted_eq_some hev_e hevQ)
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simp only [colorNext, Function.update_of_ne hne] at hcol
                exact absurd (hcol ▸ st.color_mem e he') hcol_not_mem
          · simp only [lastInfoNext, Function.update_of_ne hcb] at hli
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := st.lastInfo_spec c b₀ h_b₀ col₀ t₀ hli
            refine ⟨lt_trans h1 (by simp), h2, Finset.mem_insert_of_mem h3, ?_, h5, h6, ?_, ?_, ?_⟩
            · have hne : (c, b₀) ≠ (bt, b) := fun h ↦ hcb (congrArg Prod.fst h)
              simpa [colorNext, hne] using h4
            · intro e he he1
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact absurd he1.symm hcb
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simpa [colorNext, hne] using h7 e he' he1
            · intro e he hcol t_e hev_e
              rcases Finset.mem_insert.mp he with rfl | he'
              · simp only [colorNext, Function.update_self] at hcol
                exact absurd (hcol.symm ▸ (h4 ▸ st.color_mem (c, b₀) h3)) hcol_not_mem
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simp only [colorNext, Function.update_of_ne hne] at hcol
                exact h8 e he' hcol t_e hev_e
            · intro hc_succ hle_ν
              rcases hresBase_keep c b₀ h_b₀ col₀ t₀ hli hc_succ hle_ν with hm | hex
              · exact Or.inl (Finset.mem_insert_of_mem hm)
              · exact Or.inr hex
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp [lastInfoNext]
          · by_cases hcb : e.1 = bt
            · simp [lastInfoNext, hcb]
            · simpa [lastInfoNext, hcb] using st.edge_has_lastInfo e he'
        · intro c₁ c₂ b₁ h₁ col₁ t₁ b₂ h₂ col₂ t₂ hl₁ hl₂ ht_eq
          by_cases hc₁ : c₁ = bt <;> by_cases hc₂ : c₂ = bt
          · exact hc₁.trans hc₂.symm
          · subst hc₁
            simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hl₁
            simp only [lastInfoNext, Function.update_of_ne hc₂] at hl₂
            have ht₂ := (st.lastInfo_spec c₂ b₂ h₂ col₂ t₂ hl₂).1
            rw [← ht_eq, hl₁.2.2.2] at ht₂; exact absurd ht₂ (Nat.lt_irrefl _)
          · subst hc₂
            simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hl₂
            simp only [lastInfoNext, Function.update_of_ne hc₁] at hl₁
            have ht₁ := (st.lastInfo_spec c₁ b₁ h₁ col₁ t₁ hl₁).1
            rw [ht_eq, hl₂.2.2.2] at ht₁; exact absurd ht₁ (Nat.lt_irrefl _)
          · simp only [lastInfoNext, Function.update_of_ne hc₁] at hl₁
            simp only [lastInfoNext, Function.update_of_ne hc₂] at hl₂
            exact st.lastInfo_step_inj c₁ c₂ b₁ h₁ col₁ t₁ b₂ h₂ col₂ t₂ hl₁ hl₂ ht_eq
        · intro col hcol
          rcases Finset.mem_insert.mp hcol with rfl | hcol'
          · simpa [witnessNext] using hs₂_lt
          · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
            simpa [witnessNext, hne] using lt_trans (st.witness_lt col hcol') (by simp)
        · intro col hcol
          rcases Finset.mem_insert.mp hcol with rfl | hcol'
          · simp [witnessNext, hs₂_ev]
          · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
            simpa [witnessNext, hne] using st.witness_evict col hcol'
        · intro col₁ h₁ col₂ h₂ heq
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · rfl
          · have hne₂ : col₂ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₂')
            simp only [witnessNext, Function.update_self, Function.update_of_ne hne₂] at heq
            exact absurd heq.symm (hs₂_fresh col₂ h₂')
          · have hne₁ : col₁ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₁')
            simp only [witnessNext, Function.update_self, Function.update_of_ne hne₁] at heq
            exact absurd heq (hs₂_fresh col₁ h₁')
          · have hne₁ : col₁ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₁')
            have hne₂ : col₂ ≠ t.val := fun h ↦ hcol_not_mem (h ▸ h₂')
            simp only [witnessNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at heq
            exact st.witness_inj h₁' h₂' heq
        · intro col hcol c hli_c a hac
          have hcb : c ≠ bt := by intro h; subst h; simp [lastInfoNext] at hli_c
          simp only [lastInfoNext, Function.update_of_ne hcb] at hli_c
          rcases Finset.mem_insert.mp hcol with rfl | hcol'
          · rw [show witnessNext t.val = s₂ by simp [witnessNext]] at hac ⊢
            intro hev_a
            have ha_eq : h_b' = a := Option.some.inj (hs₂_ev.symm.trans hev_a)
            exact (Finset.mem_sdiff.mp hs₂_isoA).2
              (Finset.mem_image.mpr ⟨(a, c), hac, ha_eq.symm⟩)
          · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
            rw [show witnessNext col = st.witness col by simp [witnessNext, hne]] at hac ⊢
            exact st.witness_fresh_first col hcol' c hli_c a hac
        · intro col hcol c b₀ h_b₀ col₀ t₀ hli_c
          by_cases hcb : c = bt
          · subst hcb
            simp only [lastInfoNext, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hli_c
            rcases hli_c with ⟨rfl, rfl, rfl, rfl⟩
            rcases Finset.mem_insert.mp hcol with rfl | hcol'
            · simp only [witnessNext, Function.update_self]
              exact hhb_not_evicted s₂ hs₂_lt
            · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
              simp only [witnessNext, Function.update_of_ne hne]
              exact hhb_not_evicted (st.witness col) (lt_trans (st.witness_lt col hcol') (by simp))
          · simp only [lastInfoNext, Function.update_of_ne hcb] at hli_c
            rcases Finset.mem_insert.mp hcol with rfl | hcol'
            · simp only [witnessNext, Function.update_self]
              intro hev_hb₀
              have h_eq : h_b' = h_b₀ := Option.some.inj (hs₂_ev.symm.trans hev_hb₀)
              have hmp_t₀ := (st.lastInfo_spec c b₀ h_b₀ col₀ t₀ hli_c).2.1
              have ht_eq := mistakePair_left_unique optTr tr hmp_t' hmp_t₀ h_eq
              exact hcb (st.lastInfo_step_inj bt c b' h_b' col' t' b₀ h_b₀ col₀ t₀ hli_bt' hli_c
                ht_eq).symm
            · have hne : col ≠ t.val := fun h ↦ hcol_not_mem (h ▸ hcol')
              simp only [witnessNext, Function.update_of_ne hne]
              exact st.witness_fresh_active col hcol' c b₀ h_b₀ col₀ t₀ hli_c
      · -- **Subcase 3**: non-overlapping (`ν(b') ≤ t`), reuse color `col'`!
        push Not at hov
        let colorNext := Function.update st.color (bt, b) col'
        let lastInfoNext := Function.update st.lastInfo bt (some (b, h_b, col', t))
        have hcol'_mem : col' ∈ st.usedColors := hcol'_eq ▸ st.color_mem (bt, b') hbt_edge'
        refine
          { res := resNext
            res_left_isoA := hresNext_isoA
            res_right_mem := hresNext_right
            res_left_inj := hresNext_linj
            res_right_inj := hresNext_rinj
            edges := edgesNext
            edge_valid := hedge_valid_next
            inDegree_le_one := hinDeg_next
            card_edges := hcard_edges_next
            color := colorNext
            usedColors := st.usedColors
            color_mem := ?_
            color_lt := fun col hcol ↦ lt_trans (st.color_lt col hcol) (by simp)
            same_source := ?_
            color_chron := ?_
            nonOverlapping := ?_
            lastInfo := lastInfoNext
            lastInfo_spec := ?_
            edge_has_lastInfo := ?_
            lastInfo_step_inj := ?_
            witness := st.witness
            witness_lt := fun col hcol ↦ lt_trans (st.witness_lt col hcol) (by simp)
            witness_evict := st.witness_evict
            witness_inj := st.witness_inj
            witness_fresh_first := ?_
            witness_fresh_active := ?_ }
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · simpa [colorNext] using hcol'_mem
          · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
            simpa [colorNext, hne] using st.color_mem e he'
        · intro e₁ h₁ e₂ h₂ hcol
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · rfl
          · have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hcol
            exact (st.same_source (bt, b') hbt_edge' e₂ h₂' (hcol'_eq.trans hcol))
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₁] at hcol
            exact (st.same_source e₁ h₁' (bt, b') hbt_edge' (hcol.trans hcol'_eq.symm))
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
            exact st.same_source e₁ h₁' e₂ h₂' hcol
        · intro e₁ h₁ e₂ h₂ hsrc hclt t₁ t₂ hev₁ hev₂
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact absurd hclt (Nat.lt_irrefl _)
          · have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hclt
            have hle := hcol'_max e₂ h₂' hsrc.symm
            omega
          · have ht₂_eq : t₂ = t := tr.eq_of_evicted_eq_some hev₂ hevQ
            obtain ⟨s₁, hs₁, hevs₁, _, _⟩ := st.edge_valid e₁ h₁'
            have ht₁_eq : t₁ = s₁ := tr.eq_of_evicted_eq_some hev₁ hevs₁
            rw [ht₁_eq, ht₂_eq]; exact hs₁
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hclt
            exact st.color_chron e₁ h₁' e₂ h₂' hsrc hclt t₁ t₂ hev₁ hev₂
        · intro e₁ h₁ e₂ h₂ hne hcol
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact absurd rfl hne
          · have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₂] at hcol
            obtain ⟨t₂, ht₂_lt, hev₂, _, _⟩ := st.edge_valid e₂ h₂'
            intro s₁ s₂ hs₁ hs₂
            have h1 := tr.eq_of_evicted_eq_some hs₁ hevQ; subst h1
            have h2 := tr.eq_of_evicted_eq_some hs₂ hev₂; subst h2
            refine ⟨fun hlt ↦ absurd (Fin.lt_def.mp hlt) (by simp at ht₂_lt; omega), fun _ ↦ ?_⟩
            rcases hcol'_nonov e₂ h₂' hcol.symm s₂ hev₂ with rfl | hle
            · have heq : e₂.2 = b' := Option.some.inj (hev₂.symm.trans hev_b')
              exact heq ▸ hov
            · have h1 : t'.val < nextReq σ b' := tr.lt_nextReq_of_evicted hev_b'
              omega
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            simp only [colorNext, Function.update_self, Function.update_of_ne hne₁] at hcol
            obtain ⟨t₁, ht₁_lt, hev₁, _, _⟩ := st.edge_valid e₁ h₁'
            intro s₁ s₂ hs₁ hs₂
            have h1 := tr.eq_of_evicted_eq_some hs₁ hev₁; subst h1
            have h2 := tr.eq_of_evicted_eq_some hs₂ hevQ; subst h2
            refine ⟨fun _ ↦ ?_, fun hlt ↦ absurd (Fin.lt_def.mp hlt) (by simp at ht₁_lt; omega)⟩
            rcases hcol'_nonov e₁ h₁' hcol s₁ hev₁ with rfl | hle
            · have heq : e₁.2 = b' := Option.some.inj (hev₁.symm.trans hev_b')
              exact heq ▸ hov
            · have h1 : t'.val < nextReq σ b' := tr.lt_nextReq_of_evicted hev_b'
              omega
          · have hne₁ : e₁ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₁')
            have hne₂ : e₂ ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ h₂')
            simp only [colorNext, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hcol
            exact st.nonOverlapping e₁ h₁' e₂ h₂' hne hcol
        · intro c b₀ h_b₀ col₀ t₀ hli
          by_cases hcb : c = bt
          · subst hcb
            simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hli
            rcases hli with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨by simp, hmp', Finset.mem_insert_self _ _, by simp [colorNext],
              hν_hb, hhb_lt_t, ?_, ?_, fun _ _ ↦ Or.inl (Finset.mem_insert_self _ _)⟩
            · intro e he he1
              rcases Finset.mem_insert.mp he with rfl | he'
              · simp [colorNext]
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simpa [colorNext, hne] using hcol'_max e he' he1
            · intro e he hcol t_e hev_e
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact Or.inl (tr.eq_of_evicted_eq_some hev_e hevQ)
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simp only [colorNext, Function.update_of_ne hne] at hcol
                right
                rcases hcol'_nonov e he' hcol t_e hev_e with rfl | hle
                · have heq : e.2 = b' := Option.some.inj (hev_e.symm.trans hev_b')
                  exact heq ▸ hov
                · have h1 : t'.val < nextReq σ b' := tr.lt_nextReq_of_evicted hev_b'
                  omega
          · simp only [lastInfoNext, Function.update_of_ne hcb] at hli
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := st.lastInfo_spec c b₀ h_b₀ col₀ t₀ hli
            refine ⟨lt_trans h1 (by simp), h2, Finset.mem_insert_of_mem h3, ?_, h5, h6, ?_, ?_, ?_⟩
            · have hne : (c, b₀) ≠ (bt, b) := fun h ↦ hcb (congrArg Prod.fst h)
              simpa [colorNext, hne] using h4
            · intro e he he1
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact absurd he1.symm hcb
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simpa [colorNext, hne] using h7 e he' he1
            · intro e he hcol t_e hev_e
              rcases Finset.mem_insert.mp he with rfl | he'
              · simp only [colorNext, Function.update_self] at hcol
                exact absurd (st.same_source (bt, b') hbt_edge' (c, b₀) h3
                  (hcol'_eq.trans (hcol.trans h4.symm))) (Ne.symm hcb)
              · have hne : e ≠ (bt, b) := fun h ↦ hnot_in_edges bt (h ▸ he')
                simp only [colorNext, Function.update_of_ne hne] at hcol
                exact h8 e he' hcol t_e hev_e
            · intro hc_succ hle_ν
              rcases hresBase_keep c b₀ h_b₀ col₀ t₀ hli hc_succ hle_ν with hm | hex
              · exact Or.inl (Finset.mem_insert_of_mem hm)
              · exact Or.inr hex
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp [lastInfoNext]
          · by_cases hcb : e.1 = bt
            · simp [lastInfoNext, hcb]
            · simpa [lastInfoNext, hcb] using st.edge_has_lastInfo e he'
        · intro c₁ c₂ b₁ h₁ col₁ t₁ b₂ h₂ col₂ t₂ hl₁ hl₂ ht_eq
          by_cases hc₁ : c₁ = bt <;> by_cases hc₂ : c₂ = bt
          · exact hc₁.trans hc₂.symm
          · subst hc₁
            simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hl₁
            simp only [lastInfoNext, Function.update_of_ne hc₂] at hl₂
            have ht₂ := (st.lastInfo_spec c₂ b₂ h₂ col₂ t₂ hl₂).1
            rw [← ht_eq, hl₁.2.2.2] at ht₂; exact absurd ht₂ (Nat.lt_irrefl _)
          · subst hc₂
            simp only [lastInfoNext, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hl₂
            simp only [lastInfoNext, Function.update_of_ne hc₁] at hl₁
            have ht₁ := (st.lastInfo_spec c₁ b₁ h₁ col₁ t₁ hl₁).1
            rw [ht_eq, hl₂.2.2.2] at ht₁; exact absurd ht₁ (Nat.lt_irrefl _)
          · simp only [lastInfoNext, Function.update_of_ne hc₁] at hl₁
            simp only [lastInfoNext, Function.update_of_ne hc₂] at hl₂
            exact st.lastInfo_step_inj c₁ c₂ b₁ h₁ col₁ t₁ b₂ h₂ col₂ t₂ hl₁ hl₂ ht_eq
        · intro col hcol c hli_c a hac
          have hcb : c ≠ bt := by intro h; subst h; simp [lastInfoNext] at hli_c
          simp only [lastInfoNext, Function.update_of_ne hcb] at hli_c
          exact st.witness_fresh_first col hcol c hli_c a hac
        · intro col hcol c b₀ h_b₀ col₀ t₀ hli_c
          by_cases hcb : c = bt
          · subst hcb
            simp only [lastInfoNext, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hli_c
            rcases hli_c with ⟨rfl, rfl, rfl, rfl⟩
            exact hhb_not_evicted (st.witness col) (lt_trans (st.witness_lt col hcol) (by simp))
          · simp only [lastInfoNext, Function.update_of_ne hcb] at hli_c
            exact st.witness_fresh_active col hcol c b₀ h_b₀ col₀ t₀ hli_c

private noncomputable def res1Seq (optTr tr : CacheTrace k σ) (hT : 0 < T) :
    (m : Fin (T + 1)) → Res1State optTr tr m :=
  Fin.induction (res1Init optTr tr hT) fun t st ↦ res1Step optTr tr t st

/-- **Lemma 6.6 (`Lemma_ColoredErrorGraphExistence1`, sharp reference-trace version)**:
For any reference trace `optTr` and execution `tr`, there exists a `ColoredEvictionGraph tr`
with non-overlapping same-color evictions, chronological color ordering at each source, at most
`optTr.evictionCount` colors, and `tr.obj ≤ optTr.obj + |E|`. -/
theorem lemma_coloredErrorGraphExistence1_of_trace (optTr tr : CacheTrace k σ) :
    ∃ H : ColoredEvictionGraph tr,
      (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → H.color e₁ = H.color e₂ →
        NonOverlapping tr e₁.2 e₂.2) ∧
      (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁.1 = e₂.1 → H.color e₁ < H.color e₂ →
        ∀ t₁ t₂ : Fin T, tr.evicted t₁ = some e₁.2 → tr.evicted t₂ = some e₂.2 →
          t₁.val < t₂.val) ∧
      H.usedColors.card ≤ optTr.evictionCount ∧
      tr.obj ≤ optTr.obj + H.edges.card := by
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
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      Nat.zero_le _, by simp [CacheTrace.obj_eq_card_filter]⟩
  let st := res1Seq optTr tr hT (Fin.last T)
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
  refine ⟨H, st.nonOverlapping, st.color_chron, ?_, ?_⟩
  · have hsub : st.usedColors.image st.witness ⊆
        Finset.univ.filter fun t : Fin T ↦ (optTr.evicted t).isSome := by
      intro s hs
      obtain ⟨col, hcol, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, st.witness_evict col hcol⟩
    calc H.usedColors.card
        = (st.usedColors.image st.witness).card := (Finset.card_image_of_injOn st.witness_inj).symm
      _ ≤ (Finset.univ.filter fun t : Fin T ↦ (optTr.evicted t).isSome).card :=
          Finset.card_le_card hsub
      _ = optTr.evictionCount := rfl
  · have hlast := matchingSeq_obj_add_phi_le optTr tr (Fin.last T)
    rw [tr.objUpTo_last, optTr.objUpTo_last] at hlast
    have hcard := st.card_edges
    change tr.obj ≤ optTr.obj + st.edges.card
    omega

/-- **Lemma 6.6 (`Lemma_ColoredErrorGraphExistence1`)**:
For any cache capacity `k > 0` and feasible execution `tr : CacheTrace k σ`, there exists an
edge-colored eviction graph `H` using at most `OPT` colors such that same-color edges share the
same source vertex and have non-overlapping evictions, and `tr.obj ≤ OPT + |E|`. -/
theorem lemma_coloredErrorGraphExistence1 (hk : 0 < k) (tr : CacheTrace k σ) :
    ∃ H : ColoredEvictionGraph tr,
      (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → H.color e₁ = H.color e₂ →
        NonOverlapping tr e₁.2 e₂.2) ∧
      H.usedColors.card ≤ opt hk σ ∧
      tr.obj ≤ opt hk σ + H.edges.card := by
  obtain ⟨H, hnov, _, hcol, hobj⟩ :=
    lemma_coloredErrorGraphExistence1_of_trace (beladyTrace hk σ) tr
  have hev_le : (beladyTrace hk σ).evictionCount ≤ opt hk σ := by
    rw [opt_eq]
    have h := (beladyTrace hk σ).evictionCount_add_min_distinct_eq_obj
    omega
  refine ⟨H, hnov, hcol.trans hev_le, ?_⟩
  rwa [opt_eq]


end ColoredGraph

end Papers.arxiv_2410_01760
