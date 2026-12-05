module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07602.PackedDAWG
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Non-Degenerate Witnesses

Unconditional, non-degenerate joint-hypothesis witnesses instantiating every main structure and
theorem of the formalization of Shibata, Ishihata, and Inenaga,
*Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`):

1. **Figure 1 / Figure 2 minADFA** (`fig1ADFA`): the exact 7-state minimal ADFA over
   `{a, b, $, #}` accepting `{ab$, abab$, ababa$, bb$, bbab$, bbaba$}` (`main.tex:418`),
   instantiating `ADFA.IsWellFormed`, `ADFA.EndSymTerminated`, `ADFA.NoPadSym`, `ADFA.IsMinimal`,
   `lemma4_bound_deg`, `lemma5_bound_light`, `theorem1_padfa_time`, `theorem2_padfa_space`, and
   exact positive/negative `PADFA.search` queries.
2. **Fully Indexable Dictionary (`witnessFID`)**: a 20-bit (`≥ 16`) vector exercising the full
   two-level Jacobson `rank` + Clark `select` data structure with exact `access`, `rank`, `select`,
   constant step bounds, and space bound.
3. **Succinct Biased BST (`witnessBST`)**: a 4-key weighted dictionary with skewed positive weights
   instantiating exact `access` hit/miss and Properties 3 and 4.
4. **Packed DAWG (`witnessPackedDAWG`)**: the packed DAWG for `"ababa"` over `{a, b, $, #}`,
   instantiating `minDAWG_isWellFormed`, `minDAWG_isMinimal`, `packedDAWG_substring_iff`, and
   Corollary 3.
5. **Small-dictionary asymptotic family (`branchPathADFA`)**: a non-degenerate family of minimal
   ADFAs with `n(t) = t + 3 → ∞`, `k(t) = 2`, and `σ = 4` jointly satisfying every hypothesis of
   Corollary 2 (`corollary2_space_when_k_small`).

## Main definitions

* `Papers.arxiv_2410_07602.fig1ADFA`, `fig1PADFA`: Figure 1/2 minimal ADFA and its PADFA.
* `Papers.arxiv_2410_07602.witnessFIDBits`, `witnessFID`: length-20 FID witness.
* `Papers.arxiv_2410_07602.witnessBSTSet`, `witnessBSTWeight`, `witnessBST`: 4-key weighted BST.
* `Papers.arxiv_2410_07602.witnessDAWGText`, `witnessPackedDAWG`: `"ababa"` packed DAWG witness.
* `Papers.arxiv_2410_07602.branchPathADFA`: 2-string minimal ADFA family witnessing Corollary 2.

## Main results

* `Papers.arxiv_2410_07602.fig1ADFA_isWellFormed`, `fig1ADFA_isMinimal`,
  `fig1ADFA_languageCard`, `fig1PADFA_bounds`: joint non-vacuity for Lemmas 1–5 and Theorems 1–2.
* `Papers.arxiv_2410_07602.witnessFID_spec`, `witnessBST_spec`: joint non-vacuity for Properties
  3, 4, and 5.
* `Papers.arxiv_2410_07602.witnessPackedDAWG_spec`: joint non-vacuity for Corollary 3.
* `Papers.arxiv_2410_07602.branchPathADFA_corollary2`: joint non-vacuity for Corollary 2.
-/

public section

namespace Papers.arxiv_2410_07602

/-! ## 1. Exact Figure 1 / Figure 2 MinADFA (`S = {ab$, abab$, ababa$, bb$, bbab$, bbaba$}`) -/

/-- Exact 7-state minimal ADFA from Figure 1 (`main.tex:418`) over alphabet `Fin 4`
(`0 = a`, `1 = b`, `2 = $`, `3 = #`), accepting `{ab$, abab$, ababa$, bb$, bbab$, bbaba$}`. -/
def fig1ADFA : ADFA (Fin 7) (Fin 4) where
  step u c :=
    match u.val, c.val with
    | 0, 0 => some ⟨1, by omega⟩
    | 0, 1 => some ⟨1, by omega⟩
    | 1, 1 => some ⟨2, by omega⟩
    | 2, 0 => some ⟨3, by omega⟩
    | 2, 2 => some ⟨6, by omega⟩
    | 3, 1 => some ⟨4, by omega⟩
    | 4, 0 => some ⟨5, by omega⟩
    | 4, 2 => some ⟨6, by omega⟩
    | 5, 2 => some ⟨6, by omega⟩
    | _, _ => none
  start := ⟨0, by omega⟩
  accept := {⟨6, by omega⟩}

private theorem fig1ADFA_step_lt {u v : Fin 7} {c : Fin 4}
    (h : fig1ADFA.step u c = some v) : u.val < v.val := by
  revert u v c h
  decide

theorem fig1ADFA_isAcyclic : fig1ADFA.IsAcyclic := by
  rw [ADFA.isAcyclic_iff]
  intro v htrans
  have hlt : ∀ {a b : Fin 7}, Relation.TransGen fig1ADFA.adj a b → a.val < b.val := by
    intro a b h
    induction h with
    | single h1 =>
      obtain ⟨c, hc⟩ := (ADFA.adj_iff _ _ _).mp h1
      exact fig1ADFA_step_lt hc
    | tail _ h2 ih =>
      obtain ⟨c, hc⟩ := (ADFA.adj_iff _ _ _).mp h2
      exact lt_trans ih (fig1ADFA_step_lt hc)
  exact lt_irrefl _ (hlt htrans)

theorem fig1ADFA_uniqueSource : fig1ADFA.UniqueSource := by
  rw [ADFA.uniqueSource_iff]
  intro v
  rw [ADFA.inDeg_eq_card_inEdges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hno
    fin_cases v
    · rfl
    · exact absurd ((ADFA.mem_inEdges_iff _ _ _).mpr (by decide : fig1ADFA.step 0 0 = some 1))
        (hno (0, 0))
    · exact absurd ((ADFA.mem_inEdges_iff _ _ _).mpr (by decide : fig1ADFA.step 1 1 = some 2))
        (hno (1, 1))
    · exact absurd ((ADFA.mem_inEdges_iff _ _ _).mpr (by decide : fig1ADFA.step 2 0 = some 3))
        (hno (2, 0))
    · exact absurd ((ADFA.mem_inEdges_iff _ _ _).mpr (by decide : fig1ADFA.step 3 1 = some 4))
        (hno (3, 1))
    · exact absurd ((ADFA.mem_inEdges_iff _ _ _).mpr (by decide : fig1ADFA.step 4 0 = some 5))
        (hno (4, 0))
    · exact absurd ((ADFA.mem_inEdges_iff _ _ _).mpr (by decide : fig1ADFA.step 5 2 = some 6))
        (hno (5, 2))
  · intro hv ⟨u, c⟩ huc
    rw [ADFA.mem_inEdges_iff] at huc
    have hlt := fig1ADFA_step_lt huc
    rw [hv] at hlt
    simp [fig1ADFA] at hlt

theorem fig1ADFA_trim : fig1ADFA.Trim := by
  rw [ADFA.trim_iff]
  intro v
  refine ⟨6, Finset.mem_singleton_self _, ?_⟩
  have h56 : fig1ADFA.adj 5 6 := (ADFA.adj_iff _ _ _).mpr ⟨2, rfl⟩
  have h46 : fig1ADFA.adj 4 6 := (ADFA.adj_iff _ _ _).mpr ⟨2, rfl⟩
  have h34 : fig1ADFA.adj 3 4 := (ADFA.adj_iff _ _ _).mpr ⟨1, rfl⟩
  have h26 : fig1ADFA.adj 2 6 := (ADFA.adj_iff _ _ _).mpr ⟨2, rfl⟩
  have h12 : fig1ADFA.adj 1 2 := (ADFA.adj_iff _ _ _).mpr ⟨1, rfl⟩
  have h01 : fig1ADFA.adj 0 1 := (ADFA.adj_iff _ _ _).mpr ⟨0, rfl⟩
  fin_cases v
  · exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.head h12
      (Relation.ReflTransGen.single h26))
  · exact Relation.ReflTransGen.head h12 (Relation.ReflTransGen.single h26)
  · exact Relation.ReflTransGen.single h26
  · exact Relation.ReflTransGen.head h34 (Relation.ReflTransGen.single h46)
  · exact Relation.ReflTransGen.single h46
  · exact Relation.ReflTransGen.single h56
  · exact Relation.ReflTransGen.refl

theorem fig1ADFA_isWellFormed : fig1ADFA.IsWellFormed :=
  ⟨fig1ADFA_isAcyclic, fig1ADFA_uniqueSource, fig1ADFA_trim⟩

private theorem fig1ADFA_step_sink_iff {u v : Fin 7} {c : Fin 4}
    (h : fig1ADFA.step u c = some v) : v = 6 ↔ c = 2 := by
  revert u v c h
  decide

private theorem fig1ADFA_step_six (c : Fin 4) : fig1ADFA.step 6 c = none := by
  fin_cases c <;> decide

theorem fig1ADFA_endSymTerminated : fig1ADFA.EndSymTerminated 2 := by
  rw [ADFA.endSymTerminated_iff]
  intro s hs
  rw [ADFA.mem_toDFA_accepts_iff] at hs
  obtain ⟨v, hv, hev⟩ := hs
  have hv6 : v = 6 := by simpa [fig1ADFA] using hv
  subst hv6
  cases s using List.reverseRecOn with
  | nil => simp [fig1ADFA] at hev
  | append_singleton w c =>
    rw [ADFA.evalFrom_append_singleton] at hev
    cases hw : fig1ADFA.evalFrom fig1ADFA.start w with
    | none => simp [hw] at hev
    | some u =>
      simp only [hw, Option.bind_some] at hev
      have hc2 : c = 2 := (fig1ADFA_step_sink_iff hev).mp rfl
      refine ⟨by simp [hc2], ?_⟩
      simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil]
      intro x hx hxeq
      subst x
      rw [List.mem_iff_append] at hx
      obtain ⟨a, b, rfl⟩ := hx
      rw [ADFA.evalFrom_append] at hw
      cases ha : fig1ADFA.evalFrom fig1ADFA.start a with
      | none => simp [ha] at hw
      | some qa =>
        simp only [ha, Option.bind_some, ADFA.evalFrom_cons] at hw
        cases hstep : fig1ADFA.step qa 2 with
        | none => simp [hstep] at hw
        | some qb =>
          have hqb : qb = 6 := (fig1ADFA_step_sink_iff hstep).mpr rfl
          subst hqb
          simp only [hstep, Option.bind_some] at hw
          cases b with
          | nil =>
            simp only [ADFA.evalFrom_nil, Option.some.injEq] at hw
            subst hw
            rw [fig1ADFA_step_six] at hev
            simp at hev
          | cons b₀ bs =>
            simp only [ADFA.evalFrom_cons, fig1ADFA_step_six, Option.bind_none] at hw
            simp at hw

theorem fig1ADFA_noPadSym : fig1ADFA.NoPadSym 3 := by
  rw [ADFA.noPadSym_iff]
  intro s hs hmem
  rw [ADFA.mem_toDFA_accepts_iff] at hs
  obtain ⟨v, _, hev⟩ := hs
  rw [List.mem_iff_append] at hmem
  obtain ⟨a, b, rfl⟩ := hmem
  rw [ADFA.evalFrom_append] at hev
  cases ha : fig1ADFA.evalFrom fig1ADFA.start a with
  | none => simp [ha] at hev
  | some qa =>
    simp only [ha, Option.bind_some, ADFA.evalFrom_cons] at hev
    have hnone : fig1ADFA.step qa 3 = none := by fin_cases qa <;> decide
    simp [hnone] at hev

private theorem fig1ADFA_eval_nil (u : Fin 7) :
    fig1ADFA.evalFrom u [] = some 6 ↔ u = 6 := by
  simp [ADFA.evalFrom_nil]

private theorem fig1ADFA_eval_02 (u : Fin 7) :
    fig1ADFA.evalFrom u [0, 2] = some 6 ↔ u = 4 := by
  fin_cases u <;> simp [ADFA.evalFrom_cons, ADFA.evalFrom_nil, fig1ADFA]

private theorem fig1ADFA_eval_112 (u : Fin 7) :
    fig1ADFA.evalFrom u [1, 1, 2] = some 6 ↔ u = 0 := by
  fin_cases u <;> simp [ADFA.evalFrom_cons, ADFA.evalFrom_nil, fig1ADFA]

private theorem fig1ADFA_eval_1012 (u : Fin 7) :
    fig1ADFA.evalFrom u [1, 0, 1, 2] = some 6 ↔ u = 1 := by
  fin_cases u <;> simp [ADFA.evalFrom_cons, ADFA.evalFrom_nil, fig1ADFA]

private theorem fig1ADFA_eval_12 (u : Fin 7) :
    fig1ADFA.evalFrom u [1, 2] = some 6 ↔ u = 1 ∨ u = 3 := by
  fin_cases u <;> simp [ADFA.evalFrom_cons, ADFA.evalFrom_nil, fig1ADFA]

private theorem fig1ADFA_eval_012 (u : Fin 7) :
    fig1ADFA.evalFrom u [0, 1, 2] = some 6 ↔ u = 0 ∨ u = 2 := by
  fin_cases u <;> simp [ADFA.evalFrom_cons, ADFA.evalFrom_nil, fig1ADFA]

theorem fig1ADFA_isMinimal : fig1ADFA.IsMinimal := by
  rw [ADFA.isMinimal_iff]
  intro u v heq
  have hiff : ∀ w : List (Fin 4),
      fig1ADFA.evalFrom u w = some 6 ↔ fig1ADFA.evalFrom v w = some 6 := by
    intro w
    have h1 : w ∈ fig1ADFA.toDFA.acceptsFrom (some u) ↔
        w ∈ fig1ADFA.toDFA.acceptsFrom (some v) := by rw [heq]
    simpa [ADFA.mem_toDFA_acceptsFrom_iff, fig1ADFA] using h1
  have h0 : u = 6 ↔ v = 6 := by rw [← fig1ADFA_eval_nil, ← fig1ADFA_eval_nil, hiff]
  have h2 : u = 4 ↔ v = 4 := by rw [← fig1ADFA_eval_02, ← fig1ADFA_eval_02, hiff]
  have h4 : u = 0 ↔ v = 0 := by rw [← fig1ADFA_eval_112, ← fig1ADFA_eval_112, hiff]
  have h5 : u = 1 ↔ v = 1 := by rw [← fig1ADFA_eval_1012, ← fig1ADFA_eval_1012, hiff]
  have h3 : (u = 1 ∨ u = 3) ↔ (v = 1 ∨ v = 3) := by
    rw [← fig1ADFA_eval_12, ← fig1ADFA_eval_12, hiff]
  have h6 : (u = 0 ∨ u = 2) ↔ (v = 0 ∨ v = 2) := by
    rw [← fig1ADFA_eval_012, ← fig1ADFA_eval_012, hiff]
  fin_cases u <;> fin_cases v <;> simp_all

/-- Exact 6-string dictionary accepted by `fig1ADFA` (`main.tex:418`). -/
def fig1Dict : Finset (List (Fin 4)) :=
  {[0, 1, 2], [0, 1, 0, 1, 2], [0, 1, 0, 1, 0, 2],
   [1, 1, 2], [1, 1, 0, 1, 2], [1, 1, 0, 1, 0, 2]}

private theorem fig1ADFA_evalFrom_1_iff (w : List (Fin 4)) :
    fig1ADFA.evalFrom 1 w = some 6 ↔
      w = [1, 2] ∨ w = [1, 0, 1, 2] ∨ w = [1, 0, 1, 0, 2] := by
  constructor
  · intro hev
    cases w with
    | nil => simp [ADFA.evalFrom_nil] at hev
    | cons c₁ w₂ =>
      simp only [ADFA.evalFrom_cons] at hev
      have hc1 : c₁ = 1 := by
        fin_cases c₁ <;> simp [fig1ADFA] at hev
        rfl
      subst hc1
      have h1 : fig1ADFA.step 1 1 = some 2 := rfl
      rw [h1, Option.bind_some] at hev
      cases w₂ with
      | nil => simp [ADFA.evalFrom_nil] at hev
      | cons c₂ w₃ =>
        simp only [ADFA.evalFrom_cons] at hev
        have hc2 : c₂ = 0 ∨ c₂ = 2 := by
          fin_cases c₂ <;> simp [fig1ADFA] at hev <;> decide
        rcases hc2 with rfl | rfl
        · have h2 : fig1ADFA.step 2 0 = some 3 := rfl
          rw [h2, Option.bind_some] at hev
          cases w₃ with
          | nil => simp [ADFA.evalFrom_nil] at hev
          | cons c₃ w₄ =>
            simp only [ADFA.evalFrom_cons] at hev
            have hc3 : c₃ = 1 := by
              fin_cases c₃ <;> simp [fig1ADFA] at hev
              rfl
            subst hc3
            have h3 : fig1ADFA.step 3 1 = some 4 := rfl
            rw [h3, Option.bind_some] at hev
            cases w₄ with
            | nil => simp [ADFA.evalFrom_nil] at hev
            | cons c₄ w₅ =>
              simp only [ADFA.evalFrom_cons] at hev
              have hc4 : c₄ = 0 ∨ c₄ = 2 := by
                fin_cases c₄ <;> simp [fig1ADFA] at hev <;> decide
              rcases hc4 with rfl | rfl
              · have h4 : fig1ADFA.step 4 0 = some 5 := rfl
                rw [h4, Option.bind_some] at hev
                cases w₅ with
                | nil => simp [ADFA.evalFrom_nil] at hev
                | cons c₅ w₆ =>
                  simp only [ADFA.evalFrom_cons] at hev
                  have hc5 : c₅ = 2 := by
                    fin_cases c₅ <;> simp [fig1ADFA] at hev
                    rfl
                  subst hc5
                  have h5 : fig1ADFA.step 5 2 = some 6 := rfl
                  rw [h5, Option.bind_some] at hev
                  cases w₆ with
                  | nil => exact Or.inr (Or.inr rfl)
                  | cons _ _ => simp [ADFA.evalFrom_cons, fig1ADFA_step_six] at hev
              · have h4 : fig1ADFA.step 4 2 = some 6 := rfl
                rw [h4, Option.bind_some] at hev
                cases w₅ with
                | nil => exact Or.inr (Or.inl rfl)
                | cons _ _ => simp [ADFA.evalFrom_cons, fig1ADFA_step_six] at hev
        · have h2 : fig1ADFA.step 2 2 = some 6 := rfl
          rw [h2, Option.bind_some] at hev
          cases w₃ with
          | nil => exact Or.inl rfl
          | cons _ _ => simp [ADFA.evalFrom_cons, fig1ADFA_step_six] at hev
  · rintro (rfl | rfl | rfl) <;>
      simp [ADFA.evalFrom_cons, ADFA.evalFrom_nil, fig1ADFA]

theorem fig1ADFA_accepts_iff (w : List (Fin 4)) :
    w ∈ fig1ADFA.toDFA.accepts ↔ w ∈ fig1Dict := by
  rw [ADFA.mem_toDFA_accepts_iff]
  have hacc : ∀ q : Fin 7, q ∈ fig1ADFA.accept ↔ q = 6 := by
    intro q; simp [fig1ADFA]
  simp only [hacc, exists_eq_left]
  cases w with
  | nil => simp [fig1ADFA, fig1Dict]
  | cons c₀ w₁ =>
    have hstart : fig1ADFA.start = 0 := rfl
    rw [hstart, ADFA.evalFrom_cons]
    constructor
    · intro hev
      have hc0 : c₀ = 0 ∨ c₀ = 1 := by
        fin_cases c₀ <;> simp [fig1ADFA] at hev <;> decide
      rcases hc0 with rfl | rfl
      · have hs : fig1ADFA.step 0 0 = some 1 := rfl
        rw [hs, Option.bind_some, fig1ADFA_evalFrom_1_iff] at hev
        rcases hev with rfl | rfl | rfl <;> simp [fig1Dict]
      · have hs : fig1ADFA.step 0 1 = some 1 := rfl
        rw [hs, Option.bind_some, fig1ADFA_evalFrom_1_iff] at hev
        rcases hev with rfl | rfl | rfl <;> simp [fig1Dict]
    · intro hmem
      simp only [fig1Dict, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;>
        (obtain ⟨rfl, rfl⟩ := List.cons.inj h;
         simp [ADFA.evalFrom_cons, ADFA.evalFrom_nil, fig1ADFA])

theorem fig1ADFA_languageCard : fig1ADFA.languageCard = 6 := by
  rw [ADFA.languageCard_eq_card_languageFinset]
  have heq : fig1ADFA.languageFinset = fig1Dict := by
    ext w
    rw [ADFA.mem_languageFinset_iff fig1ADFA_isAcyclic, fig1ADFA_accepts_iff]
  rw [heq]
  decide

/-- The PADFA constructed from Figure 1's minimal ADFA (`fig1ADFA`). -/
noncomputable def fig1PADFA : PADFA (Fin 4) :=
  PADFA.build fig1ADFA 3 fig1ADFA_isAcyclic fig1ADFA_uniqueSource

/-- Joint non-vacuity witness on Figure 1's 6-string minimal ADFA: exact hit/miss search
correctness plus Lemmas 4–5 and Theorems 1–2 simultaneously satisfied on `fig1ADFA`. -/
theorem fig1PADFA_bounds :
    (fig1PADFA.search [0, 1, 0, 1, 0, 2] 2).matched = true ∧
    (fig1PADFA.search [0, 0, 2] 2).matched = false ∧
    (∑ u ∈ fig1ADFA.highOutDegVertices, fig1ADFA.outDeg u ≤ 12) ∧
    (∑ v ∈ fig1ADFA.highInDegVertices, fig1ADFA.inDeg v ≤ 12) ∧
    fig1ADFA.lightEdges.card ≤ 24 ∧
    (fig1PADFA.search [0, 1, 0, 1, 0, 2] 2).totalSteps ≤ 6 / 2 + 96 * Nat.log 2 6 + 132 ∧
    fig1PADFA.totalBits 4 ≤
      7 * (1 + Nat.clog 2 4) + padfaSpaceConst * 6 * (Nat.clog 2 8 + Nat.clog 2 4) +
        fidOverheadBound 7 := by
  have hwf := fig1ADFA_isWellFormed
  have hend := fig1ADFA_endSymTerminated
  have hk := fig1ADFA_languageCard
  have hhit : (fig1PADFA.search [0, 1, 0, 1, 0, 2] 2).matched = true := by
    rw [fig1PADFA, PADFA.search_build_endSym_accepts_iff hwf hend (by decide) (by decide)
      (by decide), fig1ADFA_accepts_iff]
    simp [fig1Dict]
  have hmiss : (fig1PADFA.search [0, 0, 2] 2).matched = false := by
    by_contra hne
    have ht : (fig1PADFA.search [0, 0, 2] 2).matched = true := by
      cases h : (fig1PADFA.search [0, 0, 2] 2).matched <;> simp_all
    rw [fig1PADFA, PADFA.search_build_endSym_accepts_iff hwf hend (by decide) (by decide)
      (by decide), fig1ADFA_accepts_iff] at ht
    simp [fig1Dict] at ht
  have hlem4 := ADFA.lemma4_bound_deg hwf hend
  have hlem5 := ADFA.lemma5_bound_light hwf hend
  have hthm1 := theorem1_padfa_time (A := fig1ADFA) (padSym := 3) (P := [0, 1, 0, 1, 0, 2])
    (α_pack := 2) hwf hend (by decide) (by omega)
  have hthm2 := theorem2_padfa_space (A := fig1ADFA) (padSym := 3) (by decide) hwf hend
  rw [hk] at hlem4 hlem5 hthm1 hthm2
  refine ⟨hhit, hmiss, hlem4.1, hlem4.2, hlem5, hthm1, ?_⟩
  simpa [fig1PADFA, Fintype.card_fin] using hthm2

/-! ## 2. Non-Trivial Length-20 FID Witness (`n = 20 ≥ 16`) -/

/-- A 20-bit vector (`length ≥ 16`) exercising the full Jacobson + Clark two-level FID. -/
def witnessFIDBits : List Bool :=
  [true, false, true, true, false, false, true, false, true, true,
   false, true, false, false, true, true, false, true, false, false]

/-- Concrete FID built on `witnessFIDBits`. -/
def witnessFID : FID := FID.build witnessFIDBits

/-- Joint non-vacuity witness for `FID`: exact `access`, `rank`, `select`, `O(1)` step counts,
and `n + fidOverheadBound n` bit space on a 20-bit vector. -/
theorem witnessFID_spec :
    witnessFID.bits.length = 20 ∧
    witnessFID.access 6 = true ∧
    witnessFID.rank 10 = 6 ∧
    witnessFID.select 5 = some 9 ∧
    witnessFID.rankSteps ≤ 16 ∧
    witnessFID.selectSteps ≤ 16 ∧
    witnessFID.totalBits ≤ 20 + fidOverheadBound 20 := by
  have hlen : witnessFIDBits.length = 20 := by decide
  refine ⟨?_, ?_, ?_, ?_, FID.rankSteps_le _, FID.selectSteps_le _, ?_⟩
  · rw [witnessFID, FID.bits_build, hlen]
  · rw [witnessFID, FID.access_build, bitAccess_eq]; decide
  · rw [witnessFID, FID.rank_build _ (by omega), bitRank_eq]; decide
  · rw [witnessFID, FID.select_build, bitSelect_eq]
    have hcnt : (onesPositions witnessFIDBits).length = 10 := by
      rw [onesPositions_length]; decide
    have h5lt : 5 < (onesPositions witnessFIDBits).length := by omega
    rw [List.getElem?_eq_getElem h5lt, Option.some.injEq]
    set p := (onesPositions witnessFIDBits)[5]'h5lt
    have hrank_p : bitRank witnessFIDBits p = 5 := bitRank_onesPositions witnessFIDBits h5lt
    have hrank8 : bitRank witnessFIDBits 8 = 4 := by rw [bitRank_eq]; decide
    have hrank10 : bitRank witnessFIDBits 10 = 6 := by rw [bitRank_eq]; decide
    have hge9 : 9 ≤ p := by
      by_contra hlt
      have h1 := bitRank_mono witnessFIDBits (by omega : p ≤ 8)
      omega
    have hle9 : p ≤ 9 := by
      by_contra hgt
      have h1 := bitRank_mono witnessFIDBits (by omega : 10 ≤ p)
      omega
    omega
  · simpa [witnessFID, hlen] using FID.totalBits_build_le witnessFIDBits

/-! ## 3. Non-Trivial 4-Key Succinct Biased BST Witness (Properties 3 and 4) -/

/-- Four keys `{0, 1, 2, 3}` in `Fin 5` (leaving `4 ∉ witnessBSTSet`). -/
def witnessBSTSet : Finset (Fin 5) := {0, 1, 2, 3}

/-- Skewed positive weight function `w(0) = 1, w(1) = 10, w(2) = 2, w(3) = 5`. -/
def witnessBSTWeight : Fin 5 → ℕ := ![1, 10, 2, 5, 1]

/-- Concrete succinct biased BST built on `(witnessBSTSet, witnessBSTWeight)`. -/
def witnessBST : SuccinctBiasedBST (Fin 5) :=
  SuccinctBiasedBST.build witnessBSTSet witnessBSTWeight

/-- Joint non-vacuity witness for `SuccinctBiasedBST` (Properties 3 and 4): exact hit/miss
lookup, space bound, and weighted search-time bounds. -/
theorem witnessBST_spec :
    (witnessBST.access 1).isSome = true ∧
    witnessBST.access 4 = none ∧
    witnessBST.totalBits 5 ≤ (2 + Nat.clog 2 5) * 4 + fidOverheadBound (2 * 4) ∧
    witnessBST.accessSteps 1 ≤ 18 * (1 + Nat.log 2 (18 / 10)) + 1 ∧
    witnessBST.accessSteps 4 ≤ 18 * (1 + Nat.log 2 18) + 1 := by
  have hpos : ∀ y ∈ witnessBSTSet, 0 < witnessBSTWeight y := by decide
  have hcard : witnessBSTSet.card = 4 := by decide
  have hsum : ∑ x ∈ witnessBSTSet, witnessBSTWeight x = 18 := by decide
  have hhit : (witnessBST.access 1).isSome = true :=
    (SuccinctBiasedBST.access_build_isSome_iff witnessBSTSet witnessBSTWeight 1).mpr (by decide)
  have hmiss : witnessBST.access 4 = none :=
    (SuccinctBiasedBST.access_build_none_iff witnessBSTSet witnessBSTWeight 4).mpr (by decide)
  have hspace := property3_bst_space_bound witnessBSTSet witnessBSTWeight 5
  have hmem_time := property4_bst_time_mem hpos (c := 1) (by decide)
  have hnotmem_time := property4_bst_time_notMem ⟨0, by decide⟩ hpos 4
  have hw1 : witnessBSTWeight 1 = 10 := rfl
  rw [hcard] at hspace
  rw [hsum, hw1] at hmem_time
  rw [hsum] at hnotmem_time
  exact ⟨hhit, hmiss, hspace, hmem_time, hnotmem_time⟩

/-! ## 4. Non-Trivial Packed DAWG Witness (`text = "ababa"`, Corollary 3) -/

/-- Text `"ababa"` over `Fin 4` (`0 = a`, `1 = b`, `2 = $`, `3 = #`). -/
def witnessDAWGText : List (Fin 4) := [0, 1, 0, 1, 0]

/-- Packed DAWG for `witnessDAWGText`. -/
noncomputable def witnessPackedDAWG : PADFA (Fin 4) :=
  packedDAWG witnessDAWGText 2 3 (by decide)

/-- Joint non-vacuity witness for `minDAWG` and `packedDAWG` (Corollary 3): minimality, exact
language size `n + 1 = 6`, linear state count `≤ 2n + 2 = 12`, exact substring hit/miss, and
space/time bounds. -/
theorem witnessPackedDAWG_spec :
    (minDAWG witnessDAWGText 2).IsWellFormed ∧
    (minDAWG witnessDAWGText 2).IsMinimal ∧
    (minDAWG witnessDAWGText 2).languageCard = 6 ∧
    Fintype.card (DAWGState witnessDAWGText) ≤ 12 ∧
    (witnessPackedDAWG.search [1, 0, 1] 2).matched = true ∧
    (witnessPackedDAWG.search [0, 0] 2).matched = false ∧
    witnessPackedDAWG.totalBits 4 ≤
      packedDAWGSpaceConst * 6 * (Nat.clog 2 7 + Nat.clog 2 4) ∧
    (witnessPackedDAWG.search [1, 0, 1] 2).totalSteps ≤ 3 / 2 + 96 * Nat.log 2 6 + 132 := by
  have hte : (2 : Fin 4) ∉ witnessDAWGText := by decide
  have hwf := minDAWG_isWellFormed hte
  have hmin := minDAWG_isMinimal hte
  have hk : (minDAWG witnessDAWGText 2).languageCard = 6 := by
    simpa [witnessDAWGText] using minDAWG_languageCard hte
  have hcard : Fintype.card (DAWGState witnessDAWGText) ≤ 12 := by
    simpa [witnessDAWGText] using card_dawgState_le witnessDAWGText
  have hhit : (witnessPackedDAWG.search [1, 0, 1] 2).matched = true := by
    rw [witnessPackedDAWG, packedDAWG_substring_iff hte (by decide) (by decide) (by omega)]
    exact ⟨[0], [0], by decide⟩
  have hmiss : (witnessPackedDAWG.search [0, 0] 2).matched = false := by
    by_contra hne
    have ht : (witnessPackedDAWG.search [0, 0] 2).matched = true := by
      cases h : (witnessPackedDAWG.search [0, 0] 2).matched <;> simp_all
    rw [witnessPackedDAWG, packedDAWG_substring_iff hte (by decide) (by decide) (by omega)] at ht
    obtain ⟨p, s, hps⟩ := ht
    have hlen := congrArg List.length hps
    simp only [List.length_append, List.length_cons, List.length_nil, witnessDAWGText] at hlen
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp [witnessDAWGText] at hps
    · simp [witnessDAWGText] at hps
    · simp [witnessDAWGText] at hps
    · simp [witnessDAWGText] at hps
    · simp only [List.length_cons] at hlen; omega
  have hspace := corollary3_packed_dawg_space (text := witnessDAWGText) (endSym := 2) (padSym := 3)
    (by decide) hte
  have htime := corollary3_packed_dawg_time (text := witnessDAWGText) (endSym := 2) (padSym := 3)
    hte (P := [1, 0, 1]) (by decide) (α_pack := 2) (by omega)
  refine ⟨hwf, hmin, hk, hcard, hhit, hmiss, ?_, ?_⟩
  · simpa [witnessPackedDAWG, witnessDAWGText, Fintype.card_fin] using hspace
  · simpa [witnessPackedDAWG, witnessDAWGText] using htime

/-! ## 5. Non-Degenerate Asymptotic Family Witnessing Corollary 2 -/

/-- Family of branching-and-merging minimal ADFAs `branchPathADFA t` over `Fin 4`
(`0 = a`, `1 = b`, `2 = $`, `3 = #`) with `t + 3` states accepting the two distinct strings
`a · a^t · $` and `b · a^t · $`. -/
def branchPathADFA (t : ℕ) : ADFA (Fin (t + 3)) (Fin 4) where
  step u c :=
    if u.val = 0 then
      if c = 0 ∨ c = 1 then some ⟨1, by omega⟩ else none
    else if hu : u.val ≤ t then
      if c = 0 then some ⟨u.val + 1, by omega⟩ else none
    else if u.val = t + 1 then
      if c = 2 then some ⟨t + 2, by omega⟩ else none
    else none
  start := ⟨0, by omega⟩
  accept := {⟨t + 2, by omega⟩}

private theorem branchPathADFA_step_lt (t : ℕ) {u v : Fin (t + 3)} {c : Fin 4}
    (h : (branchPathADFA t).step u c = some v) : u.val < v.val := by
  simp only [branchPathADFA] at h
  by_cases h0 : u.val = 0
  · simp only [h0, ↓reduceIte] at h
    by_cases hc : c = 0 ∨ c = 1
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      have hv : v.val = 1 := by rw [← h]
      omega
    · simp [hc] at h
  · simp only [h0, ↓reduceIte] at h
    by_cases hle : u.val ≤ t
    · simp only [hle, ↓reduceDIte] at h
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h
        have hv : v.val = u.val + 1 := by rw [← h]
        omega
      · simp [hc0] at h
    · simp only [hle, ↓reduceDIte] at h
      by_cases h1 : u.val = t + 1
      · simp only [h1, ↓reduceIte] at h
        by_cases hc2 : c = 2
        · simp only [hc2, ↓reduceIte, Option.some.injEq] at h
          have hv : v.val = t + 2 := by rw [← h]
          omega
        · simp [hc2] at h
      · simp [h1] at h

private theorem branchPathADFA_isAcyclic (t : ℕ) : (branchPathADFA t).IsAcyclic := by
  rw [ADFA.isAcyclic_iff]
  intro v htrans
  have hlt : ∀ {a b : Fin (t + 3)},
      Relation.TransGen (branchPathADFA t).adj a b → a.val < b.val := by
    intro a b h
    induction h with
    | single h1 =>
      obtain ⟨c, hc⟩ := (ADFA.adj_iff _ _ _).mp h1
      exact branchPathADFA_step_lt t hc
    | tail _ h2 ih =>
      obtain ⟨c, hc⟩ := (ADFA.adj_iff _ _ _).mp h2
      exact lt_trans ih (branchPathADFA_step_lt t hc)
  exact lt_irrefl _ (hlt htrans)

private theorem branchPathADFA_uniqueSource (t : ℕ) : (branchPathADFA t).UniqueSource := by
  rw [ADFA.uniqueSource_iff]
  intro v
  rw [ADFA.inDeg_eq_card_inEdges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hno
    by_cases hv0 : v.val = 0
    · exact Fin.ext hv0
    · exfalso
      by_cases hv1 : v.val = 1
      · have hv_eq : (⟨1, by omega⟩ : Fin (t + 3)) = v := Fin.ext hv1.symm
        have hin : ((⟨0, by omega⟩ : Fin (t + 3)), (0 : Fin 4)) ∈
            (branchPathADFA t).inEdges v := by
          rw [ADFA.mem_inEdges_iff]
          simp only [branchPathADFA, ↓reduceIte, true_or, Option.some.injEq]
          exact hv_eq
        exact hno _ hin
      · by_cases hvt : v.val ≤ t + 1
        · have hne0 : v.val - 1 ≠ 0 := by omega
          have hle : v.val - 1 ≤ t := by omega
          have hv_eq : (⟨v.val - 1 + 1, by omega⟩ : Fin (t + 3)) = v :=
            Fin.ext (by simp only; omega)
          have hin : ((⟨v.val - 1, by omega⟩ : Fin (t + 3)), (0 : Fin 4)) ∈
              (branchPathADFA t).inEdges v := by
            rw [ADFA.mem_inEdges_iff]
            simp only [branchPathADFA, hne0, ↓reduceIte, hle, ↓reduceDIte, Option.some.injEq]
            exact hv_eq
          exact hno _ hin
        · have hv2 : v.val = t + 2 := by omega
          have hv_eq : (⟨t + 2, by omega⟩ : Fin (t + 3)) = v := Fin.ext hv2.symm
          have hne0 : t + 1 ≠ 0 := by omega
          have hnle : ¬ t + 1 ≤ t := by omega
          have hin : ((⟨t + 1, by omega⟩ : Fin (t + 3)), (2 : Fin 4)) ∈
              (branchPathADFA t).inEdges v := by
            rw [ADFA.mem_inEdges_iff]
            simp only [branchPathADFA, hne0, ↓reduceIte, hnle, ↓reduceDIte, Option.some.injEq]
            exact hv_eq
          exact hno _ hin
  · intro hv ⟨u, c⟩ huc
    rw [ADFA.mem_inEdges_iff] at huc
    have hlt := branchPathADFA_step_lt t huc
    rw [hv] at hlt
    simp [branchPathADFA] at hlt

private theorem branchPathADFA_trim (t : ℕ) : (branchPathADFA t).Trim := by
  rw [ADFA.trim_iff]
  intro v
  refine ⟨⟨t + 2, by omega⟩, Finset.mem_singleton_self _, ?_⟩
  have hdown : ∀ d : ℕ, ∀ u : Fin (t + 3), u.val + d = t + 2 →
      Relation.ReflTransGen (branchPathADFA t).adj u ⟨t + 2, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have heq : u = ⟨t + 2, by omega⟩ := Fin.ext (by omega)
      rw [heq]
    | succ d ih =>
      intro u hu
      by_cases hu0 : u.val = 0
      · have hstep : (branchPathADFA t).step u 0 = some ⟨1, by omega⟩ := by
          simp only [branchPathADFA, hu0, ↓reduceIte, true_or]
        have hval1 : (⟨1, by omega⟩ : Fin (t + 3)).val = 1 := rfl
        exact Relation.ReflTransGen.head ((ADFA.adj_iff _ _ _).mpr ⟨0, hstep⟩)
          (ih ⟨1, by omega⟩ (by rw [hval1]; omega))
      · by_cases hle : u.val ≤ t
        · have hstep : (branchPathADFA t).step u 0 = some ⟨u.val + 1, by omega⟩ := by
            simp only [branchPathADFA, hu0, ↓reduceIte, hle, ↓reduceDIte]
          have hvalS : (⟨u.val + 1, by omega⟩ : Fin (t + 3)).val = u.val + 1 := rfl
          exact Relation.ReflTransGen.head ((ADFA.adj_iff _ _ _).mpr ⟨0, hstep⟩)
            (ih ⟨u.val + 1, by omega⟩ (by rw [hvalS]; omega))
        · have hu1 : u.val = t + 1 := by omega
          have hstep : (branchPathADFA t).step u 2 = some ⟨t + 2, by omega⟩ := by
            simp only [branchPathADFA, hu0, ↓reduceIte, hle, ↓reduceDIte]
            simp only [hu1, ↓reduceIte]
          have hval2 : (⟨t + 2, by omega⟩ : Fin (t + 3)).val = t + 2 := rfl
          exact Relation.ReflTransGen.head ((ADFA.adj_iff _ _ _).mpr ⟨2, hstep⟩)
            (ih ⟨t + 2, by omega⟩ (by rw [hval2]; omega))
  exact hdown (t + 2 - v.val) v (by omega)

theorem branchPathADFA_isWellFormed (t : ℕ) : (branchPathADFA t).IsWellFormed :=
  ⟨branchPathADFA_isAcyclic t, branchPathADFA_uniqueSource t, branchPathADFA_trim t⟩

private theorem branchPathADFA_step_sink_iff (t : ℕ) {u v : Fin (t + 3)} {c : Fin 4}
    (h : (branchPathADFA t).step u c = some v) : v.val = t + 2 ↔ c = 2 := by
  simp only [branchPathADFA] at h
  by_cases h0 : u.val = 0
  · simp only [h0, ↓reduceIte] at h
    by_cases hc : c = 0 ∨ c = 1
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      have hv : v.val = 1 := by rw [← h]
      rw [hv]
      rcases hc with rfl | rfl <;> constructor <;> intro h' <;> omega
    · simp [hc] at h
  · simp only [h0, ↓reduceIte] at h
    by_cases hle : u.val ≤ t
    · simp only [hle, ↓reduceDIte] at h
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h
        have hv : v.val = u.val + 1 := by rw [← h]
        rw [hv, hc0]
        constructor <;> intro h' <;> omega
      · simp [hc0] at h
    · simp only [hle, ↓reduceDIte] at h
      by_cases h1 : u.val = t + 1
      · simp only [h1, ↓reduceIte] at h
        by_cases hc2 : c = 2
        · simp only [hc2, ↓reduceIte, Option.some.injEq] at h
          have hv : v.val = t + 2 := by rw [← h]
          rw [hv, hc2]; simp
        · simp [hc2] at h
      · simp [h1] at h

private theorem branchPathADFA_step_sink (t : ℕ) (c : Fin 4) :
    (branchPathADFA t).step ⟨t + 2, by omega⟩ c = none := by
  have h1 : t + 2 ≠ 0 := by omega
  have h2 : ¬ t + 2 ≤ t := by omega
  have h3 : t + 2 ≠ t + 1 := by omega
  simp only [branchPathADFA, h1, ↓reduceIte, h2, ↓reduceDIte, h3]

theorem branchPathADFA_endSymTerminated (t : ℕ) :
    (branchPathADFA t).EndSymTerminated 2 := by
  rw [ADFA.endSymTerminated_iff]
  intro s hs
  rw [ADFA.mem_toDFA_accepts_iff] at hs
  obtain ⟨v, hv, hev⟩ := hs
  have hv2 : v = ⟨t + 2, by omega⟩ := by simpa [branchPathADFA] using hv
  subst hv2
  cases s using List.reverseRecOn with
  | nil =>
    simp only [ADFA.evalFrom_nil, Option.some.injEq, branchPathADFA, Fin.mk.injEq] at hev
    omega
  | append_singleton w c =>
    rw [ADFA.evalFrom_append_singleton] at hev
    cases hw : (branchPathADFA t).evalFrom (branchPathADFA t).start w with
    | none => simp [hw] at hev
    | some u =>
      simp only [hw, Option.bind_some] at hev
      have hc2 : c = 2 := (branchPathADFA_step_sink_iff t hev).mp rfl
      refine ⟨by simp [hc2], ?_⟩
      simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil]
      intro x hx hxeq
      subst x
      rw [List.mem_iff_append] at hx
      obtain ⟨a, b, rfl⟩ := hx
      rw [ADFA.evalFrom_append] at hw
      cases ha : (branchPathADFA t).evalFrom (branchPathADFA t).start a with
      | none => simp [ha] at hw
      | some qa =>
        simp only [ha, Option.bind_some, ADFA.evalFrom_cons] at hw
        cases hstep : (branchPathADFA t).step qa 2 with
        | none => simp [hstep] at hw
        | some qb =>
          have hqb : qb = ⟨t + 2, by omega⟩ :=
            Fin.ext ((branchPathADFA_step_sink_iff t hstep).mpr rfl)
          subst hqb
          simp only [hstep, Option.bind_some] at hw
          cases b with
          | nil =>
            simp only [ADFA.evalFrom_nil, Option.some.injEq] at hw
            subst hw
            rw [branchPathADFA_step_sink] at hev
            simp at hev
          | cons b₀ bs =>
            simp only [ADFA.evalFrom_cons, branchPathADFA_step_sink, Option.bind_none] at hw
            simp at hw

private theorem branchPathADFA_evalFrom_tail (t : ℕ) :
    ∀ d : ℕ, ∀ (hd : d ≤ t + 1) (w : List (Fin 4)),
      (branchPathADFA t).evalFrom ⟨t + 2 - d, by omega⟩ w = some ⟨t + 2, by omega⟩ ↔
        (if d = 0 then w = [] else w = List.replicate (d - 1) 0 ++ [2]) := by
  intro d
  induction d with
  | zero =>
    intro _ w
    simp only [Nat.sub_zero, ↓reduceIte]
    cases w with
    | nil => simp [ADFA.evalFrom_nil]
    | cons c cs =>
      simp [ADFA.evalFrom_cons, branchPathADFA_step_sink]
  | succ d ih =>
    intro hd w
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [List.replicate_zero, List.nil_append]
      cases w with
      | nil =>
        simp only [ADFA.evalFrom_nil, Option.some.injEq, Fin.mk.injEq]
        constructor <;> intro h <;> first | omega | cases h
      | cons c cs =>
        simp only [ADFA.evalFrom_cons, List.cons.injEq]
        have hne0 : t + 1 ≠ 0 := by omega
        have hnle : ¬ t + 1 ≤ t := by omega
        have hstep : (branchPathADFA t).step ⟨t + 1, by omega⟩ c =
            if c = 2 then some ⟨t + 2, by omega⟩ else none := by
          simp only [branchPathADFA, hne0, ↓reduceIte, hnle, ↓reduceDIte]
        have hidx : (⟨t + 2 - 1, by omega⟩ : Fin (t + 3)) = ⟨t + 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [hidx, hstep]
        by_cases hc2 : c = 2
        · simp only [hc2, ↓reduceIte, Option.bind_some, true_and]
          have h0 := ih (by omega) cs
          simpa using h0
        · simp [hc2]
    · cases w with
      | nil =>
        simp only [ADFA.evalFrom_nil, Option.some.injEq, Fin.mk.injEq, List.nil_eq]
        constructor
        · intro h; omega
        · intro h; exact absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      | cons c cs =>
        simp only [ADFA.evalFrom_cons]
        have hne0 : t + 2 - (d + 1) ≠ 0 := by omega
        have hle : t + 2 - (d + 1) ≤ t := by omega
        have hstep : (branchPathADFA t).step ⟨t + 2 - (d + 1), by omega⟩ c =
            if c = 0 then some ⟨t + 2 - d, by omega⟩ else none := by
          simp only [branchPathADFA, hne0, ↓reduceIte, hle, ↓reduceDIte]
          by_cases hc0 : c = 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq]
            exact Fin.ext (by simp only; omega)
          · simp [hc0]
        rw [hstep]
        have hrep : List.replicate d (0 : Fin 4) ++ [(2 : Fin 4)] =
            (0 : Fin 4) :: (List.replicate (d - 1) (0 : Fin 4) ++ [(2 : Fin 4)]) := by
          have hd1 : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd1, List.replicate_succ]
          rfl
        rw [hrep, List.cons.injEq]
        by_cases hc0 : c = 0
        · simp only [hc0, ↓reduceIte, Option.bind_some, true_and]
          have hih := ih (by omega) cs
          simpa [hd0] using hih
        · simp [hc0]

theorem branchPathADFA_languageCard (t : ℕ) : (branchPathADFA t).languageCard = 2 := by
  rw [ADFA.languageCard_eq_card_languageFinset]
  set s₀ : List (Fin 4) := 0 :: (List.replicate t 0 ++ [2])
  set s₁ : List (Fin 4) := 1 :: (List.replicate t 0 ++ [2])
  have hfin : (branchPathADFA t).languageFinset = {s₀, s₁} := by
    ext w
    rw [ADFA.mem_languageFinset_iff (branchPathADFA_isAcyclic t), ADFA.mem_toDFA_accepts_iff]
    have hacc : ∀ q : Fin (t + 3), q ∈ (branchPathADFA t).accept ↔ q = ⟨t + 2, by omega⟩ := by
      intro q; simp [branchPathADFA]
    have hstart : (branchPathADFA t).start = ⟨0, by omega⟩ := rfl
    simp only [hacc, exists_eq_left, hstart, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | nil =>
      simp only [ADFA.evalFrom_nil, Option.some.injEq, Fin.mk.injEq, s₀, s₁]
      constructor
      · intro h; omega
      · rintro (h | h) <;> simp at h
    | cons c cs =>
      simp only [ADFA.evalFrom_cons]
      have hstep : (branchPathADFA t).step ⟨0, by omega⟩ c =
          if c = 0 ∨ c = 1 then some ⟨1, by omega⟩ else none := by
        simp only [branchPathADFA, ↓reduceIte]
      rw [hstep]
      have htail := branchPathADFA_evalFrom_tail t (t + 1) (le_refl _) cs
      have hidx : (⟨t + 2 - (t + 1), by omega⟩ : Fin (t + 3)) = ⟨1, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [hidx] at htail
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at htail
      by_cases hc : c = 0 ∨ c = 1
      · simp only [hc, ↓reduceIte, Option.bind_some, htail, s₀, s₁, List.cons.injEq]
        rcases hc with rfl | rfl <;> simp
      · simp only [hc, ↓reduceIte, Option.bind_none, s₀, s₁, List.cons.injEq]
        constructor
        · intro h; simp at h
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact absurd (Or.inl rfl) hc
          · exact absurd (Or.inr rfl) hc
  rw [hfin, Finset.card_pair]
  intro heq
  have := (List.cons.inj heq).1
  simp at this

/-- Joint non-vacuity witness for **Corollary 2 (`corollary2_space_when_k_small`)**: on the
non-degenerate family `branchPathADFA t` (`n(t) = t + 3 → ∞`, `k(t) = 2`, `σ = 4`), the excess
PADFA space above `(t + 3) · (1 + ⌈log₂ 4⌉)` is `o(t + 3)`. -/
theorem branchPathADFA_corollary2 :
    (fun t : ℕ ↦
      (((PADFA.build (branchPathADFA t) 3 (branchPathADFA_isWellFormed t).acyclic
          (branchPathADFA_isWellFormed t).uniqueSource).totalBits 4 : ℝ) -
        ((t + 3 : ℕ) : ℝ) * (1 + (Nat.clog 2 4 : ℝ))))
    =o[Filter.atTop] (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ)) := by
  have ht_nat : Filter.Tendsto (fun t : ℕ ↦ t + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t ↦ Nat.le_add_right t 3) Filter.tendsto_id
  have hcor := corollary2_space_when_k_small
    (V := fun t ↦ Fin (t + 3)) (α := fun _ ↦ Fin 4)
    branchPathADFA (fun _ ↦ 2) (fun _ ↦ 3)
    (fun _ ↦ by rw [Fintype.card_fin]; omega)
    branchPathADFA_isWellFormed
    branchPathADFA_endSymTerminated
    (by
      have hfn : (fun t : ℕ ↦ Fintype.card (Fin (t + 3))) = fun t ↦ t + 3 := by
        ext t; exact Fintype.card_fin _
      rw [hfn]
      exact ht_nat)
    (by
      have hcard_eq : ∀ t : ℕ, Fintype.card (Fin (t + 3)) = t + 3 := fun _ ↦ Fintype.card_fin _
      have h4 : ((1 + 3 : ℕ) : ℝ) = 4 := by norm_num
      simp only [branchPathADFA_languageCard, hcard_eq, Nat.cast_ofNat, h4]
      have ht_real : Filter.Tendsto (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ) + 1)
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp ht_nat)
      have hlog_o : (fun t : ℕ ↦ Real.log (((t + 3 : ℕ) : ℝ) + 1)) =o[Filter.atTop]
          (fun t : ℕ ↦ (((t + 3 : ℕ) : ℝ) + 1) ^ (1 : ℝ)) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto ht_real
      have hlog_o' : (fun t : ℕ ↦ Real.log (((t + 3 : ℕ) : ℝ) + 1)) =o[Filter.atTop]
          (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ)) := by
        refine hlog_o.trans_isBigO ?_
        refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards with t
        rw [Real.rpow_one, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        have : (1 : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 3)
        linarith
      have hlogb_o : (fun t : ℕ ↦ (2 : ℝ) * Real.logb 2 (((t + 3 : ℕ) : ℝ) + 1)) =o[Filter.atTop]
          (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ)) := by
        have hrew : (fun t : ℕ ↦ (2 : ℝ) * Real.logb 2 (((t + 3 : ℕ) : ℝ) + 1)) =
            (fun t : ℕ ↦ (2 / Real.log 2) * Real.log (((t + 3 : ℕ) : ℝ) + 1)) := by
          ext t; simp only [Real.logb]; ring
        rw [hrew]
        exact hlog_o'.const_mul_left _
      have hconst_o : (fun _ : ℕ ↦ (2 : ℝ) * Real.logb 2 (4 : ℝ)) =o[Filter.atTop]
          (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ)) := by
        have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ)) :=
          (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto
            (tendsto_natCast_atTop_atTop.comp ht_nat)
        simpa using h1.const_mul_left ((2 : ℝ) * Real.logb 2 (4 : ℝ))
      refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
      filter_upwards [hlogb_o.bound hc, hconst_o.bound hc] with t ht1 ht2
      have hnonneg1 : 0 ≤ (2 : ℝ) * Real.logb 2 (((t + 3 : ℕ) : ℝ) + 1) := by
        apply mul_nonneg (by norm_num)
        apply Real.logb_nonneg (by norm_num)
        have : (1 : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 3)
        linarith
      have hnonneg2 : 0 ≤ (2 : ℝ) * Real.logb 2 (4 : ℝ) :=
        mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num))
      rw [Real.norm_of_nonneg (le_max_of_le_left hnonneg1)]
      rw [Real.norm_of_nonneg hnonneg1] at ht1
      rw [Real.norm_of_nonneg hnonneg2] at ht2
      exact max_le ht1 ht2)
  simp only [Fintype.card_fin] at hcor
  exact hcor

end Papers.arxiv_2410_07602
