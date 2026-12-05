module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22761.Derivation
public import Papers.arxiv_2410_22761.Minimality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of DSA Minimization: Vertex Cover Reduction Gadget

This file formalizes the graph-to-DFA gadget `M_G` of Section 7 (`main.tex:1806-1985`), proving:
1. `mgDFA_isMinimal`: `M_G` is minimal (`DFAIsDistinguishable (mgDFA G Δ)`) for every normalized
   graph `G` whose distinct vertices have distinct incident-edge sets.
2. `mgDFA_exists_dsa_of_vc`: if `G` has a vertex cover of size `≤ k`, then `M_G` admits an
   equivalent DSA of total size `≤ (k + 1) * (2 * Δ) + 10 * (n + m + 2) ^ 3`, and in particular
   `≤ (k + 1) * (2 * Δ) + (2 * Δ - 1)` for `Δ ≥ 10 * (n + m + 2) ^ 3 + 1`.
3. `mgDFA_exists_vc_of_dsa`: conversely, any DSA equivalent to `M_G` of total size
   `≤ (k + 1) * (2 * Δ) + (2 * Δ - 1)` (with `0 < Δ`) yields a vertex cover of `G` of size `≤ k`.
4. `paper_reduction_threshold_counterexample`: on `G = K_3` (minimum vertex cover `2`) with
   `k' = 1`, the paper's literal threshold `(k' + 2) * (2 * Δ) + (2 * Δ - 1)` (`main.tex:1817,
   1947, 1982`) is exceeded by the sharp repair because all outgoing transitions from `q^{acc}`
   target `q^{sink}` and can be deleted without changing `L(M_G)`.
-/

public section

namespace Papers.arxiv_2410_22761

/-! ### Normalized Graphs and the Reduction DFA `M_G` -/

/-- A simple undirected graph on `Fin n` (`n ≥ 3`) with ordered deduplicated edges whose distinct
vertices have distinct incident-edge sets (ensuring `M_G` has no equivalent states). -/
structure NormGraph where
  /-- Number of vertices `|V|`. -/
  n : ℕ
  /-- At least three vertices (`main.tex:1909`). -/
  hn : 3 ≤ n
  /-- Ordered list of undirected edges `(u, v)` with `u < v`. -/
  edges : List (Fin n × Fin n)
  /-- Every edge satisfies `u < v`. -/
  edges_lt : ∀ e ∈ edges, e.1.1 < e.2.1
  /-- No duplicate edges. -/
  edges_nodup : edges.Nodup
  /-- Distinct vertices are separated by at least one incident edge. -/
  separable : ∀ u v : Fin n, u ≠ v →
    ∃ e : Fin edges.length,
      ((edges[e].1 = u ∨ edges[e].2 = u) ∧ edges[e].1 ≠ v ∧ edges[e].2 ≠ v) ∨
      ((edges[e].1 = v ∨ edges[e].2 = v) ∧ edges[e].1 ≠ u ∧ edges[e].2 ≠ u)

/-- A vertex cover of a `NormGraph`: a finset `C` meeting every edge of `G`. -/
def NormGraph.IsVC (G : NormGraph) (C : Finset (Fin G.n)) : Prop :=
  ∀ e : Fin G.edges.length, G.edges[e].1 ∈ C ∨ G.edges[e].2 ∈ C

theorem NormGraph.isVC_iff (G : NormGraph) (C : Finset (Fin G.n)) :
    G.IsVC C ↔ ∀ e : Fin G.edges.length, G.edges[e].1 ∈ C ∨ G.edges[e].2 ∈ C :=
  Iff.rfl

/-- Sufficiently large polynomial padding parameter `Δ = 10·(n + m + 2)^3 + 1`. -/
def NormGraph.thresholdDelta (G : NormGraph) : ℕ :=
  10 * (G.n + G.edges.length + 2) ^ 3 + 1

theorem NormGraph.thresholdDelta_eq (G : NormGraph) :
    G.thresholdDelta = 10 * (G.n + G.edges.length + 2) ^ 3 + 1 := by rfl

/-- State type of `M_G`: vertices `V` plus `q^{init}`, `q^{acc}`, `q^{sink}` (`main.tex:1884`). -/
inductive MGState (G : NormGraph) : Type
  | vertex (v : Fin G.n) : MGState G
  | init : MGState G
  | acc : MGState G
  | sink : MGState G
  deriving DecidableEq

/-- Alphabet `Σ_G = V ∪ E ∪ {$} ∪ D` of `M_G` (`main.tex:1883`). -/
inductive MGAlpha (G : NormGraph) (Δ : ℕ) : Type
  | vLetter (v : Fin G.n) : MGAlpha G Δ
  | eLetter (e : Fin G.edges.length) : MGAlpha G Δ
  | dollar : MGAlpha G Δ
  | dLetter (d : Fin Δ) : MGAlpha G Δ
  deriving DecidableEq

/-- Equivalence between `MGState G` and `Fin G.n ⊕ Fin 3`. -/
def MGState.equivSum (G : NormGraph) : MGState G ≃ Fin G.n ⊕ Fin 3 where
  toFun
    | .vertex v => Sum.inl v
    | .init => Sum.inr 0
    | .acc => Sum.inr 1
    | .sink => Sum.inr 2
  invFun
    | Sum.inl v => .vertex v
    | Sum.inr ⟨0, _⟩ => .init
    | Sum.inr ⟨1, _⟩ => .acc
    | Sum.inr ⟨_, _⟩ => .sink
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with v | ⟨i, hi⟩
    · rfl
    · interval_cases i <;> rfl

/-- Equivalence between `MGAlpha G Δ` and `Fin G.n ⊕ Fin G.edges.length ⊕ Unit ⊕ Fin Δ`. -/
def MGAlpha.equivSum (G : NormGraph) (Δ : ℕ) :
    MGAlpha G Δ ≃ Fin G.n ⊕ Fin G.edges.length ⊕ Unit ⊕ Fin Δ where
  toFun
    | .vLetter v => Sum.inl v
    | .eLetter e => Sum.inr (Sum.inl e)
    | .dollar => Sum.inr (Sum.inr (Sum.inl ()))
    | .dLetter d => Sum.inr (Sum.inr (Sum.inr d))
  invFun
    | Sum.inl v => .vLetter v
    | Sum.inr (Sum.inl e) => .eLetter e
    | Sum.inr (Sum.inr (Sum.inl ())) => .dollar
    | Sum.inr (Sum.inr (Sum.inr d)) => .dLetter d
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with v | e | ⟨⟩ | d <;> rfl

instance MGState.instFintype (G : NormGraph) : Fintype (MGState G) :=
  Fintype.ofEquiv _ (MGState.equivSum G).symm

instance MGAlpha.instFintype (G : NormGraph) (Δ : ℕ) : Fintype (MGAlpha G Δ) :=
  Fintype.ofEquiv _ (MGAlpha.equivSum G Δ).symm

/-- The reduction DFA `M_G` over `Σ_G` (`main.tex:1883-1900`, Figure 14). -/
@[expose] def mgDFA (G : NormGraph) (Δ : ℕ) : DFA (MGAlpha G Δ) (MGState G) where
  start := .init
  accept := {.acc}
  step q a :=
    match q, a with
    | .init, .vLetter v => .vertex v
    | .init, _ => .sink
    | .vertex v, .eLetter e =>
      if v = G.edges[e].1 then .vertex G.edges[e].2
      else if v = G.edges[e].2 then .vertex G.edges[e].1
      else .sink
    | .vertex _, .dollar => .acc
    | .vertex _, _ => .sink
    | .acc, _ => .sink
    | .sink, _ => .sink

theorem mgDFA_start (G : NormGraph) (Δ : ℕ) : (mgDFA G Δ).start = .init := rfl

theorem mem_mgDFA_accept (G : NormGraph) (Δ : ℕ) (q : MGState G) :
    q ∈ (mgDFA G Δ).accept ↔ q = .acc := Iff.rfl

theorem mgDFA_step_init_vLetter (G : NormGraph) (Δ : ℕ) (v : Fin G.n) :
    (mgDFA G Δ).step .init (.vLetter v) = .vertex v := rfl

theorem mgDFA_step_init_eLetter (G : NormGraph) (Δ : ℕ) (e : Fin G.edges.length) :
    (mgDFA G Δ).step .init (.eLetter e) = .sink := rfl

theorem mgDFA_step_init_dollar (G : NormGraph) (Δ : ℕ) :
    (mgDFA G Δ).step .init .dollar = .sink := rfl

theorem mgDFA_step_init_dLetter (G : NormGraph) (Δ : ℕ) (d : Fin Δ) :
    (mgDFA G Δ).step .init (.dLetter d) = .sink := rfl

theorem mgDFA_step_vertex_vLetter (G : NormGraph) (Δ : ℕ) (v u : Fin G.n) :
    (mgDFA G Δ).step (.vertex v) (.vLetter u) = .sink := rfl

theorem mgDFA_step_vertex_dollar (G : NormGraph) (Δ : ℕ) (v : Fin G.n) :
    (mgDFA G Δ).step (.vertex v) .dollar = .acc := rfl

theorem mgDFA_step_vertex_dLetter (G : NormGraph) (Δ : ℕ) (v : Fin G.n) (d : Fin Δ) :
    (mgDFA G Δ).step (.vertex v) (.dLetter d) = .sink := rfl

theorem mgDFA_step_vertex_eLetter (G : NormGraph) (Δ : ℕ) (v : Fin G.n) (e : Fin G.edges.length) :
    (mgDFA G Δ).step (.vertex v) (.eLetter e) =
      if v = G.edges[e].1 then .vertex G.edges[e].2
      else if v = G.edges[e].2 then .vertex G.edges[e].1
      else .sink := rfl

theorem mgDFA_step_acc (G : NormGraph) (Δ : ℕ) (a : MGAlpha G Δ) :
    (mgDFA G Δ).step .acc a = .sink := rfl

theorem mgDFA_step_sink (G : NormGraph) (Δ : ℕ) (a : MGAlpha G Δ) :
    (mgDFA G Δ).step .sink a = .sink := rfl

private theorem mgDFA_evalFrom_sink (G : NormGraph) (Δ : ℕ) (w : List (MGAlpha G Δ)) :
    (mgDFA G Δ).evalFrom .sink w = .sink := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom_cons, mgDFA] using ih

/-- `M_G` is a minimal DFA (`main.tex:1905-1910`): all states are pairwise distinguishable. -/
theorem mgDFA_isMinimal (G : NormGraph) (Δ : ℕ) :
    DFAIsDistinguishable (mgDFA G Δ) := by
  rw [dfaIsDistinguishable_iff]
  intro q₁ q₂ h
  have hmem : ∀ w : List (MGAlpha G Δ),
      (mgDFA G Δ).evalFrom q₁ w ∈ (mgDFA G Δ).accept ↔
        (mgDFA G Δ).evalFrom q₂ w ∈ (mgDFA G Δ).accept := fun w => by
    have hw : w ∈ dfaAcceptsFrom (mgDFA G Δ) q₁ ↔ w ∈ dfaAcceptsFrom (mgDFA G Δ) q₂ := by rw [h]
    simpa only [mem_dfaAcceptsFrom] using hw
  cases q₁ with
  | acc =>
    have h0 := (hmem []).mp (by simp [mgDFA])
    cases q₂ <;> simp [mgDFA] at h0 ⊢
  | sink =>
    cases q₂ with
    | sink => rfl
    | acc => exact absurd ((hmem []).mpr (by simp [mgDFA])) (by simp [mgDFA])
    | init =>
      have hv0 : Fin G.n := ⟨0, by have := G.hn; omega⟩
      exact absurd ((hmem [.vLetter hv0, .dollar]).mpr (by simp [mgDFA])) (by simp [mgDFA])
    | vertex v =>
      exact absurd ((hmem [.dollar]).mpr (by simp [mgDFA])) (by simp [mgDFA])
  | init =>
    cases q₂ with
    | init => rfl
    | acc => exact absurd ((hmem []).mpr (by simp [mgDFA])) (by simp [mgDFA])
    | sink =>
      have hv0 : Fin G.n := ⟨0, by have := G.hn; omega⟩
      exact absurd ((hmem [.vLetter hv0, .dollar]).mp (by simp [mgDFA])) (by simp [mgDFA])
    | vertex v =>
      exact absurd ((hmem [.dollar]).mpr (by simp [mgDFA])) (by simp [mgDFA])
  | vertex u =>
    cases q₂ with
    | acc => exact absurd ((hmem []).mpr (by simp [mgDFA])) (by simp [mgDFA])
    | sink => exact absurd ((hmem [.dollar]).mp (by simp [mgDFA])) (by simp [mgDFA])
    | init => exact absurd ((hmem [.dollar]).mp (by simp [mgDFA])) (by simp [mgDFA])
    | vertex v =>
      by_contra hne
      have huv : u ≠ v := fun he => hne (congrArg MGState.vertex he)
      obtain ⟨e, he⟩ := G.separable u v huv
      have htest := hmem [.eLetter e, .dollar]
      rcases he with ⟨hu, hv1, hv2⟩ | ⟨hv, hu1, hu2⟩
      · have hL : (mgDFA G Δ).evalFrom (.vertex u) [.eLetter e, .dollar] ∈ (mgDFA G Δ).accept := by
          simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, mgDFA, Set.mem_singleton_iff]
          rcases hu with h1 | h2
          · have h1' : u = G.edges[e.1].1 := h1.symm
            simp [h1']
          · rw [← h2]; split_ifs with h1' h2'
            · rfl
            · rfl
            · exact absurd rfl h2'
        have hR : (mgDFA G Δ).evalFrom (.vertex v) [.eLetter e, .dollar] ∉ (mgDFA G Δ).accept := by
          simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, mgDFA, Set.mem_singleton_iff]
          have h1' : v ≠ G.edges[e.1].1 := hv1.symm
          have h2' : v ≠ G.edges[e.1].2 := hv2.symm
          simp [h1', h2']
        exact hR (htest.mp hL)
      · have hR : (mgDFA G Δ).evalFrom (.vertex v) [.eLetter e, .dollar] ∈ (mgDFA G Δ).accept := by
          simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, mgDFA, Set.mem_singleton_iff]
          rcases hv with h1 | h2
          · have h1' : v = G.edges[e.1].1 := h1.symm
            simp [h1']
          · rw [← h2]; split_ifs with h1' h2'
            · rfl
            · rfl
            · exact absurd rfl h2'
        have hL : (mgDFA G Δ).evalFrom (.vertex u) [.eLetter e, .dollar] ∉ (mgDFA G Δ).accept := by
          simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, mgDFA, Set.mem_singleton_iff]
          have h1' : u ≠ G.edges[e.1].1 := hu1.symm
          have h2' : u ≠ G.edges[e.1].2 := hu2.symm
          simp [h1', h2']
        exact hL (htest.mpr hR)

/-! ### Helper: Deleting Outgoing Transitions Whose Targets Are Dead Non-Accepting States -/

private theorem eq_singleton_of_isSuffix_singleton' {α : Type*} {l : List α} {a : α}
    (hne : l ≠ []) (hsuf : l <:+ [a]) : l = [a] := by
  obtain ⟨u, hu⟩ := hsuf
  cases u with
  | nil => simpa using hu
  | cons _ _ =>
    have h1 := congrArg List.length hu
    have h2 := List.length_pos_of_ne_nil hne
    simp only [List.length_cons, List.length_append, List.length_nil] at h1
    omega

private def removeOutOf {α : Type*} {σ : Type*} [DecidableEq σ]
    (A : DSA α σ) (q₀ : σ) : DSA α σ where
  start := A.start
  accept := A.accept
  transitions := A.transitions.filter fun t => t.1 ≠ q₀
  nonempty_label := fun t ht => A.nonempty_label t (Finset.mem_filter.mp ht).1
  deterministic := fun q l q₁ q₂ h₁ h₂ =>
    A.deterministic q l q₁ q₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1

private theorem accepts_removeOutOf_of_dead {α : Type*} {σ : Type*} [DecidableEq σ]
    (A : DSA α σ) (q₀ : σ)
    (hdead : ∀ l q', (q₀, l, q') ∈ A.transitions →
      q' ∉ A.accept ∧ ∀ l' q'', (q', l', q'') ∉ A.transitions) :
    (removeOutOf A q₀).accepts = A.accepts := by
  set B := removeOutOf A q₀
  have htr_ne : ∀ {q q' : σ} {l : List α}, q ≠ q₀ →
      ((q, l, q') ∈ B.transitions ↔ (q, l, q') ∈ A.transitions) := fun hne => by
    simp [B, removeOutOf, hne]
  have hmove_ne : ∀ {q q' : σ} {l w : List α}, q ≠ q₀ →
      (B.IsMove q l w q' ↔ A.IsMove q l w q') := fun hne => by
    simp only [DSA.isMove_iff, htr_ne hne]
  have hq₀_not_acc_A : ∀ w : List α, w ≠ [] → w ∉ A.acceptsFrom q₀ := by
    intro w hne hw
    rw [DSA.mem_acceptsFrom] at hw
    obtain ⟨qf, hqf, hrun⟩ := hw
    cases hrun with
    | stop _ _ _ => exact hne rfl
    | @step _ q' _ l w₁ w₂ _ hm hrest =>
      have ⟨hnot, hno⟩ := hdead l q' hm.mem_transitions
      have hnom : A.NoMovePrefix q' w₂ := DSA.noMovePrefix_iff.mpr
        fun _ _ l' q'' ht' _ => hno l' q'' ht'
      have ⟨heq, _⟩ := hrest.unique (DSA.RunFrom.stop q' w₂ hnom)
      exact hnot (heq ▸ hqf)
  have hto : ∀ {q qf : σ} {w : List α}, A.RunFrom q w qf [] → qf ∈ A.accept →
      B.RunFrom q w qf [] := by
    intro q qf w hrun
    generalize hrem : ([] : List α) = rem at hrun
    induction hrun with
    | stop q w hno =>
      intro hqf
      subst hrem
      exact DSA.RunFrom.stop q [] (B.noMovePrefix_nil q)
    | @step q q' qf l w₁ w₂ rem hm hrest ih =>
      intro hqf
      by_cases hq : q = q₀
      · subst hq
        exfalso
        apply hq₀_not_acc_A (w₁ ++ w₂)
        · intro hnil
          exact hm.word_ne_nil (List.append_eq_nil_iff.mp hnil).1
        · rw [DSA.mem_acceptsFrom]
          exact ⟨qf, hqf, hrem ▸ DSA.RunFrom.step hm hrest⟩
      · exact DSA.RunFrom.step ((hmove_ne hq).mpr hm) (ih hrem hqf)
  have hfrom : ∀ {q qf : σ} {w : List α}, B.RunFrom q w qf [] → qf ∈ B.accept →
      A.RunFrom q w qf [] := by
    intro q qf w hrun
    generalize hrem : ([] : List α) = rem at hrun
    induction hrun with
    | stop q w hno =>
      intro hqf
      subst hrem
      exact DSA.RunFrom.stop q [] (A.noMovePrefix_nil q)
    | @step q q' qf l w₁ w₂ rem hm hrest ih =>
      intro hqf
      by_cases hq : q = q₀
      · subst hq
        exact absurd (Finset.mem_filter.mp hm.mem_transitions).2 (not_not.mpr rfl)
      · exact DSA.RunFrom.step ((hmove_ne hq).mp hm) (ih hrem hqf)
  ext w
  simp only [DSA.mem_accepts]
  exact ⟨fun ⟨qf, hqf, hrun⟩ => ⟨qf, hqf, hfrom hrun hqf⟩,
    fun ⟨qf, hqf, hrun⟩ => ⟨qf, hqf, hto hrun hqf⟩⟩

/-! ### Forward Direction: Vertex Cover `≤ k` Implies Equivalent DSA of Size `≤ (k+1)·2Δ + 2Δ-1` -/

/-- Forward direction of Section 7 (`main.tex:1950-1967`) with the sharp `q^{acc}` repair:
given a vertex cover `C` of `G`, there exists an equivalent DSA of total size at most
`(C.card + 1) * (2 * Δ) + 10 * (G.n + G.edges.length + 2) ^ 3`. -/
theorem mgDFA_exists_dsa_of_vc (G : NormGraph) (Δ : ℕ) (C : Finset (Fin G.n)) (hC : G.IsVC C) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (A : DSA (MGAlpha G Δ) σ),
      A.accepts = (mgDFA G Δ).accepts ∧
      A.size ≤ (C.card + 1) * (2 * Δ) + 10 * (G.n + G.edges.length + 2) ^ 3 := by
  classical
  let Sfin : Finset (MGState G) := {.init, .acc, .sink} ∪ C.image MGState.vertex
  let S : Set (MGState G) := (Sfin : Set (MGState G))
  have hmemS : ∀ q : MGState G, q ∈ S ↔
      q = .init ∨ q = .acc ∨ q = .sink ∨ ∃ v ∈ C, q = .vertex v := by
    intro q
    simp only [S, Sfin, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨v, hv, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))
    · rintro (rfl | rfl | rfl | ⟨v, hv, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr ⟨v, hv, rfl⟩
  have hstep_in_S : ∀ q : MGState G, ∀ a : MGAlpha G Δ,
      q ∈ S ∨ (mgDFA G Δ).step q a ∈ S := by
    intro q a
    by_cases hq : q ∈ S
    · exact Or.inl hq
    · right
      cases q with
      | init => exact absurd ((hmemS .init).mpr (Or.inl rfl)) hq
      | acc => exact absurd ((hmemS .acc).mpr (Or.inr (Or.inl rfl))) hq
      | sink => exact absurd ((hmemS .sink).mpr (Or.inr (Or.inr (Or.inl rfl)))) hq
      | vertex u =>
        have hu_not : u ∉ C := fun hu => hq ((hmemS _).mpr (Or.inr (Or.inr (Or.inr ⟨u, hu, rfl⟩))))
        cases a with
        | vLetter _ => exact (hmemS _).mpr (Or.inr (Or.inr (Or.inl rfl)))
        | dollar => exact (hmemS _).mpr (Or.inr (Or.inl rfl))
        | dLetter _ => exact (hmemS _).mpr (Or.inr (Or.inr (Or.inl rfl)))
        | eLetter e =>
          simp only [mgDFA]
          split_ifs with h1 h2
          · rcases hC e with hc1 | hc2
            · exact absurd (h1 ▸ hc1) hu_not
            · exact (hmemS _).mpr (Or.inr (Or.inr (Or.inr ⟨_, hc2, rfl⟩)))
          · rcases hC e with hc1 | hc2
            · exact (hmemS _).mpr (Or.inr (Or.inr (Or.inr ⟨_, hc1, rfl⟩)))
            · exact absurd (h2 ▸ hc2) hu_not
          · exact (hmemS _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  -- Step 1: `S` is a suffix-tracking set of `mgDFA G Δ`.
  have hst : IsSuffixTrackingSet (mgDFA G Δ) S := by
    refine
      { start_mem := (hmemS .init).mpr (Or.inl rfl)
        accept_subset := fun q hq => by
          simp only [mgDFA, Set.mem_singleton_iff] at hq
          rw [hq]; exact (hmemS .acc).mpr (Or.inr (Or.inl rfl))
        suffix_compatible := by
          rw [allTransitionsSuffixCompatible_iff]
          intro q a
          rw [isSuffixCompatibleTransition_iff]
          rcases hstep_in_S q a with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        well_formed := by
          rw [isWellFormedSet_iff]
          intro r hr q hq s hsNot l b hl hb hlb
          have hblen : b.length = 1 := by
            have hpos := List.length_pos_of_ne_nil hb.ne_nil
            by_contra hne
            have hge2 : 2 ≤ b.length := by omega
            have hmid := hb.mid_not_mem (b.length - 1) (by omega) (by omega)
            have hlast_eq : b = b.take (b.length - 1) ++ [b[b.length - 1]'(by omega)] := by
              have h1 := List.take_append_drop (b.length - 1) b
              have hdrop : b.drop (b.length - 1) = [b[b.length - 1]'(by omega)] := by
                apply List.ext_getElem (by simp; omega)
                intro i hi1 hi2
                have hi0 : i = 0 := by simp at hi2; omega
                subst hi0
                simp [List.getElem_drop]
              rw [hdrop] at h1
              exact h1.symm
            have hstep := hb.evalFrom_eq
            conv_lhs at hstep => rw [hlast_eq]
            rw [DFA.evalFrom_append_singleton] at hstep
            rcases hstep_in_S ((mgDFA G Δ).evalFrom r (b.take (b.length - 1)))
                (b[b.length - 1]'(by omega)) with h1 | h2
            · exact hmid h1
            · exact hsNot (hstep ▸ h2)
          have hleq : l = b := eq_of_isSuffix_of_length_eq hlb (List.suffix_refl b) (by
            have h1 := hlb.length_le
            have h2 := List.length_pos_of_ne_nil hl.ne_nil
            omega)
          have hqs : q = s := by
            rw [← hl.evalFrom_eq, hleq, hb.evalFrom_eq]
          exact hsNot (hqs ▸ hq) }
  let I : DSA (MGAlpha G Δ) { q // q ∈ S } := inducedDSA (mgDFA G Δ) S hst.start_mem
  have hI_wf : I.IsWellFormed := inducedDSA_isWellFormed hst.start_mem hst.well_formed
  have hI_acc : I.accepts = (mgDFA G Δ).accepts :=
    suffix_tracking_is_correct hst
  -- Every transition of `I` has label length 1 or 2.
  have hI_len : ∀ t ∈ I.transitions, t.2.1.length = 1 ∨ t.2.1.length = 2 := by
    intro ⟨p, l, p'⟩ ht
    have hsim := (mem_transitions_inducedDSA (mgDFA G Δ) S hst.start_mem).mp ht
    have hpos := List.length_pos_of_ne_nil hsim.ne_nil
    by_cases hle2 : l.length ≤ 2
    · dsimp only; omega
    · exfalso
      have hmid1 := hsim.mid_not_mem 1 (by omega) (by omega)
      have hmid2 := hsim.mid_not_mem 2 (by omega) (by omega)
      have htake2 : l.take 2 = l.take 1 ++ [l[1]'(by omega)] := by
        cases l with
        | nil => simp at hle2
        | cons a₁ l₁ =>
          cases l₁ with
          | nil => simp at hle2
          | cons a₂ l₂ => rfl
      rw [htake2, DFA.evalFrom_append_singleton] at hmid2
      rcases hstep_in_S ((mgDFA G Δ).evalFrom p.1 (l.take 1)) (l[1]'(by omega)) with h1 | h2
      · exact hmid1 h1
      · exact hmid2 h2
  -- No transition of `I` has length 2 starting with `dLetter`.
  have hI_no_d_head2 : ∀ p a₁ a₂ p', (p, [a₁, a₂], p') ∈ I.transitions →
      ∀ d : Fin Δ, a₁ ≠ .dLetter d := by
    intro p a₁ a₂ p' ht d hEq
    subst hEq
    have hsim := (mem_transitions_inducedDSA (mgDFA G Δ) S hst.start_mem).mp ht
    have hmid := hsim.mid_not_mem 1 (by omega) (by simp)
    have hst_d : (mgDFA G Δ).step p.1 (.dLetter d) = .sink := by
      cases hp : p.1 <;> rfl
    apply hmid
    simp only [List.take_succ_cons, List.take_zero, DFA.evalFrom_cons, DFA.evalFrom_nil, hst_d]
    exact (hmemS .sink).mpr (Or.inr (Or.inr (Or.inl rfl)))
  -- Step 2: Remove all length-2 transitions ending in `dLetter d` (useless bigger-suffix!).
  let isBigD : ({ q // q ∈ S } × List (MGAlpha G Δ) × { q // q ∈ S }) → Prop :=
    fun t => ∃ a d, t.2.1 = [a, .dLetter d]
  let sinkS : { q // q ∈ S } := ⟨.sink, (hmemS .sink).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let accS : { q // q ∈ S } := ⟨.acc, (hmemS .acc).mpr (Or.inr (Or.inl rfl))⟩
  have hd_in_I : ∀ (p : { q // q ∈ S }) (d : Fin Δ), (p, [.dLetter d], sinkS) ∈ I.transitions := by
    intro p d
    rw [mem_transitions_inducedDSA]
    have hstep : (mgDFA G Δ).step p.1 (.dLetter d) = .sink := by cases p.1 <;> rfl
    simpa [sinkS, hstep] using isSimpleWord_singleton (mgDFA G Δ) S p.1 (.dLetter d)
  let A₁ : DSA (MGAlpha G Δ) { q // q ∈ S } :=
    { start := I.start
      accept := I.accept
      transitions := I.transitions.filter fun t => ¬ isBigD t
      nonempty_label := fun t ht => I.nonempty_label t (Finset.mem_filter.mp ht).1
      deterministic := fun q l q₁ q₂ h₁ h₂ =>
        I.deterministic q l q₁ q₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 }
  have hred1 : DSA.UselessReduction I A₁ := by
    have hgen : ∀ C : DSA (MGAlpha G Δ) { q // q ∈ S },
        C.start = A₁.start → C.accept = A₁.accept →
        A₁.transitions ⊆ C.transitions → C.transitions ⊆ I.transitions →
        DSA.UselessReduction C A₁ := by
      intro C hstC haccC hAC hCI
      induction hdiff : (C.transitions \ A₁.transitions).card using Nat.strong_induction_on
          generalizing C with
      | _ m ih =>
        by_cases h0 : C.transitions \ A₁.transitions = ∅
        · have heq : C = A₁ := by
            apply DSA.ext hstC haccC
            ext t
            exact ⟨fun ht => by
              by_contra hnot
              have : t ∈ C.transitions \ A₁.transitions := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
              rw [h0] at this; exact Finset.notMem_empty _ this, fun ht => hAC ht⟩
          rw [heq]; exact DSA.UselessReduction.refl A₁
        · obtain ⟨⟨p, l, p'⟩, htdiff⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          rcases Finset.mem_sdiff.mp htdiff with ⟨htC, htnot⟩
          have hbig : isBigD (p, l, p') := by
            by_contra hnb
            exact htnot (Finset.mem_filter.mpr ⟨hCI htC, hnb⟩)
          obtain ⟨a, d, rfl⟩ := hbig
          have hp'_eq : p' = sinkS := by
            have hsim := (mem_transitions_inducedDSA (mgDFA G Δ) S hst.start_mem).mp (hCI htC)
            have hev := hsim.evalFrom_eq
            rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_nil] at hev
            have hsd : (mgDFA G Δ).step ((mgDFA G Δ).step p.1 a) (.dLetter d) = .sink := by
              cases (mgDFA G Δ).step p.1 a <;> rfl
            exact Subtype.ext (hev.symm.trans hsd)
          subst hp'_eq
          have hd_in_A₁ : (p, [.dLetter d], sinkS) ∈ A₁.transitions := by
            refine Finset.mem_filter.mpr ⟨hd_in_I p d, ?_⟩
            rintro ⟨_, _, h⟩; simp at h
          have hu_big : C.IsUselessBiggerSuffixTransition p [a, .dLetter d] sinkS := by
            rw [DSA.isUselessBiggerSuffixTransition_iff]
            refine ⟨htC, [.dLetter d], by simp, hAC hd_in_A₁, ⟨[a], rfl⟩,
              fun g q'' htg hdg hgad => ?_⟩
            have hsim_g := (mem_transitions_inducedDSA (mgDFA G Δ) S hst.start_mem).mp (hCI htg)
            obtain ⟨u, rfl⟩ := hdg
            have hev_g := hsim_g.evalFrom_eq
            rw [DFA.evalFrom_append_singleton] at hev_g
            have hsd : (mgDFA G Δ).step ((mgDFA G Δ).evalFrom p.1 u) (.dLetter d) = .sink := by
              cases (mgDFA G Δ).evalFrom p.1 u <;> rfl
            exact Subtype.ext (hev_g.symm.trans hsd)
          let C' := C.removeTransition (p, [a, .dLetter d], sinkS)
          have hAC' : A₁.transitions ⊆ C'.transitions := fun x hx =>
            (C.mem_transitions_removeTransition).mpr ⟨fun h => htnot (h ▸ hx), hAC hx⟩
          have hC'I : C'.transitions ⊆ I.transitions := fun x hx =>
            hCI ((C.mem_transitions_removeTransition).mp hx).2
          have hlt : (C'.transitions \ A₁.transitions).card < m := by
            rw [← hdiff]
            refine Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩)
            · rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
              exact Finset.mem_sdiff.mpr ⟨((C.mem_transitions_removeTransition).mp hx1).2, hx2⟩
            · have hmem : (p, [a, .dLetter d], sinkS) ∈ C'.transitions \ A₁.transitions :=
                heq ▸ htdiff
              exact ((C.mem_transitions_removeTransition).mp (Finset.mem_sdiff.mp hmem).1).1 rfl
          exact DSA.UselessReduction.step (DSA.isUselessTransition_iff.mpr (Or.inl hu_big))
            (ih _ hlt C' ((C.removeTransition_start _).trans hstC)
              ((C.removeTransition_accept _).trans haccC) hAC' hC'I rfl)
    exact hgen I rfl rfl (Finset.filter_subset _ _) Finset.Subset.rfl
  have hA₁_res := hred1.accepts_eq hI_wf
  have hA₁_acc : A₁.accepts = (mgDFA G Δ).accepts := hA₁_res.1.trans hI_acc
  have hA₁_wf : A₁.IsWellFormed := hA₁_res.2
  -- Step 3: Remove all outgoing transitions from `sinkS` (all are length-1 self-loops on non-acc).
  have hsink_tr : ∀ t ∈ A₁.transitions, t.1 = sinkS → ∃ a, t.2.1 = [a] ∧ t.2.2 = sinkS := by
    intro ⟨p, l, p'⟩ ht hp
    subst hp
    have hsim := (mem_transitions_inducedDSA (mgDFA G Δ) S hst.start_mem).mp
      (Finset.mem_filter.mp ht).1
    cases l with
    | nil => exact absurd rfl hsim.ne_nil
    | cons a l' =>
      cases l' with
      | nil =>
        have hev := hsim.evalFrom_eq
        simp only [sinkS, DFA.evalFrom_cons, DFA.evalFrom_nil] at hev
        have hs : (mgDFA G Δ).step .sink a = .sink := by cases a <;> rfl
        exact ⟨a, rfl, Subtype.ext (hev.symm.trans hs)⟩
      | cons b l'' =>
        exfalso
        have hmid := hsim.mid_not_mem 1 (by omega) (by simp)
        apply hmid
        simp only [sinkS, List.take_succ_cons, List.take_zero, DFA.evalFrom_cons, DFA.evalFrom_nil]
        have hs : (mgDFA G Δ).step .sink a = .sink := by cases a <;> rfl
        rw [hs]
        exact (hmemS .sink).mpr (Or.inr (Or.inr (Or.inl rfl)))
  let A₂ : DSA (MGAlpha G Δ) { q // q ∈ S } := removeOutOf A₁ sinkS
  have hA₂_acc : A₂.accepts = (mgDFA G Δ).accepts := by
    have hred2 : DSA.UselessReduction A₁ A₂ := by
      have hgen : ∀ C : DSA (MGAlpha G Δ) { q // q ∈ S },
          C.start = A₂.start → C.accept = A₂.accept →
          A₂.transitions ⊆ C.transitions → C.transitions ⊆ A₁.transitions →
          DSA.UselessReduction C A₂ := by
        intro C hstC haccC hAC hCA
        induction hdiff : (C.transitions \ A₂.transitions).card using Nat.strong_induction_on
            generalizing C with
        | _ m ih =>
          by_cases h0 : C.transitions \ A₂.transitions = ∅
          · have heq : C = A₂ := by
              apply DSA.ext hstC haccC
              ext t
              exact ⟨fun ht => by
                by_contra hnot
                have : t ∈ C.transitions \ A₂.transitions := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
                rw [h0] at this; exact Finset.notMem_empty _ this, fun ht => hAC ht⟩
            rw [heq]; exact DSA.UselessReduction.refl A₂
          · obtain ⟨⟨p, l, p'⟩, htdiff⟩ := Finset.nonempty_iff_ne_empty.mpr h0
            rcases Finset.mem_sdiff.mp htdiff with ⟨htC, htnot⟩
            have hp_eq : p = sinkS := by
              by_contra hne
              exact htnot (Finset.mem_filter.mpr ⟨hCA htC, hne⟩)
            subst hp_eq
            obtain ⟨a, rfl, rfl⟩ := hsink_tr _ (hCA htC) rfl
            have hloop : C.IsUselessSelfLoop sinkS [a] := by
              rw [DSA.isUselessSelfLoop_iff]
              refine ⟨htC, ?_, fun v hv hv_suf b q'' htb hne hv_pre => ?_⟩
              · rw [haccC]
                change sinkS ∉ I.accept
                rw [mem_inducedDSA_accept]
                simp [sinkS, mgDFA]
              · have hv_eq : v = [a] := eq_singleton_of_isSuffix_singleton' hv hv_suf
                subst hv_eq
                obtain ⟨b', rfl, _⟩ := hsink_tr _ (hCA htb) rfl
                obtain ⟨r, hr⟩ := hv_pre
                have hab : a = b' := (List.cons.inj hr).1
                subst hab
                exact hne rfl
            let C' := C.removeTransition (sinkS, [a], sinkS)
            have hAC' : A₂.transitions ⊆ C'.transitions := fun x hx =>
              (C.mem_transitions_removeTransition).mpr ⟨fun h => htnot (h ▸ hx), hAC hx⟩
            have hC'A : C'.transitions ⊆ A₁.transitions := fun x hx =>
              hCA ((C.mem_transitions_removeTransition).mp hx).2
            have hlt : (C'.transitions \ A₂.transitions).card < m := by
              rw [← hdiff]
              refine Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩)
              · rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
                exact Finset.mem_sdiff.mpr ⟨((C.mem_transitions_removeTransition).mp hx1).2, hx2⟩
              · have hmem : (sinkS, [a], sinkS) ∈ C'.transitions \ A₂.transitions := heq ▸ htdiff
                exact ((C.mem_transitions_removeTransition).mp (Finset.mem_sdiff.mp hmem).1).1 rfl
            exact DSA.UselessReduction.step
              (DSA.isUselessTransition_iff.mpr (Or.inr ⟨rfl, hloop⟩))
              (ih _ hlt C' ((C.removeTransition_start _).trans hstC)
                ((C.removeTransition_accept _).trans haccC) hAC' hC'A rfl)
      exact hgen A₁ rfl rfl (Finset.filter_subset _ _) Finset.Subset.rfl
    exact (hred2.accepts_eq hA₁_wf).1.trans hA₁_acc
  -- Step 4: Remove all outgoing transitions from `accS` (all target dead non-accepting `sinkS`).
  let A₃ : DSA (MGAlpha G Δ) { q // q ∈ S } := removeOutOf A₂ accS
  have hA₃_acc : A₃.accepts = (mgDFA G Δ).accepts := by
    have hdead : ∀ l q', (accS, l, q') ∈ A₂.transitions →
        q' ∉ A₂.accept ∧ ∀ l' q'', (q', l', q'') ∉ A₂.transitions := by
      intro l q' ht
      have htI : (accS, l, q') ∈ I.transitions :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      have hsim := (mem_transitions_inducedDSA (mgDFA G Δ) S hst.start_mem).mp htI
      cases l with
      | nil => exact absurd rfl hsim.ne_nil
      | cons a l' =>
        have hq' : q' = sinkS := by
          have hev := hsim.evalFrom_eq
          rw [DFA.evalFrom_cons] at hev
          have hs : (mgDFA G Δ).step .acc a = .sink := by cases a <;> rfl
          rw [hs, mgDFA_evalFrom_sink] at hev
          exact Subtype.ext hev.symm
        subst hq'
        refine ⟨?_, fun l'' q'' h'' => (Finset.mem_filter.mp h'').2 rfl⟩
        change sinkS ∉ I.accept
        rw [mem_inducedDSA_accept]
        simp [sinkS, mgDFA]
    exact (accepts_removeOutOf_of_dead A₂ accS hdead).trans hA₂_acc
  -- Step 5: Bound `A₃.size`.
  refine ⟨{ q // q ∈ S }, inferInstance, inferInstance, A₃, hA₃_acc, ?_⟩
  have hSfin_card : Sfin.card = C.card + 3 := by
    have hdisj : Disjoint ({.init, .acc, .sink} : Finset (MGState G)) (C.image MGState.vertex) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx2
      simp at hx1
    have h3 : ({.init, .acc, .sink} : Finset (MGState G)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp
    have hCimg : (C.image MGState.vertex).card = C.card :=
      Finset.card_image_of_injective C (fun _ _ h => MGState.vertex.inj h)
    rw [Finset.card_union_of_disjoint hdisj, h3, hCimg]
    omega
  have hcard_S : Fintype.card { q // q ∈ S } = C.card + 3 := by
    change Fintype.card { q // q ∈ Sfin } = C.card + 3
    rw [Fintype.card_coe]; exact hSfin_card
  let activeFin : Finset { q // q ∈ S } := Finset.univ.filter fun q => q ≠ accS ∧ q ≠ sinkS
  have hcard_active : activeFin.card = C.card + 1 := by
    have hcompl : activeFin ∪ {accS, sinkS} = Finset.univ := by
      ext q
      simp only [activeFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      tauto
    have hdisj : Disjoint activeFin {accS, sinkS} := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have := (Finset.mem_filter.mp h1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      tauto
    have h2 : ({accS, sinkS} : Finset { q // q ∈ S }).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp [accS, sinkS]
    have hsum := congrArg Finset.card hcompl
    rw [Finset.card_union_of_disjoint hdisj, h2, Finset.card_univ, hcard_S] at hsum
    omega
  -- Split `A₃.transitions` into length-1 `dLetter` edges `T_D` and non-`dLetter` edges `T_O`.
  let isD1 : ({ q // q ∈ S } × List (MGAlpha G Δ) × { q // q ∈ S }) → Prop :=
    fun t => ∃ d : Fin Δ, t.2.1 = [.dLetter d]
  let T_D := A₃.transitions.filter isD1
  let T_O := A₃.transitions.filter fun t => ¬ isD1 t
  have hpart_card : A₃.transitions.card = T_D.card + T_O.card :=
    (Finset.card_filter_add_card_filter_not isD1).symm
  have hpart_sum : A₃.transitions.sum (fun t => t.2.1.length) =
      T_D.sum (fun t => t.2.1.length) + T_O.sum (fun t => t.2.1.length) :=
    (Finset.sum_filter_add_sum_filter_not A₃.transitions isD1 _).symm
  have hact_of_mem : ∀ t ∈ A₃.transitions, t.1 ∈ activeFin := by
    intro t ht
    have hne_acc : t.1 ≠ accS := (Finset.mem_filter.mp ht).2
    have hne_sink : t.1 ≠ sinkS := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_acc, hne_sink⟩
  have hmemI_of_mem : ∀ t ∈ A₃.transitions, t ∈ I.transitions ∧ ¬ isBigD t := by
    intro t ht
    exact Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  -- Bound `T_D`: at most `(C.card + 1) * Δ` transitions, each of length 1.
  have hTD_card : T_D.card ≤ (C.card + 1) * Δ := by
    by_cases hΔ0 : Δ = 0
    · subst hΔ0
      have hTD_empty : T_D = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        obtain ⟨d, _⟩ := (Finset.mem_filter.mp ht).2
        exact Fin.elim0 d
      simp [hTD_empty]
    · have hΔpos : 0 < Δ := Nat.pos_of_ne_zero hΔ0
      have hle : T_D.card ≤ (activeFin ×ˢ (Finset.univ : Finset (Fin Δ))).card := by
        refine Finset.card_le_card_of_injOn
          (fun t => (t.1, if h : isD1 t then h.choose else ⟨0, hΔpos⟩)) ?_ ?_
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨ht3, hd⟩
          exact Finset.mem_product.mpr ⟨hact_of_mem t ht3, Finset.mem_univ _⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          rcases Finset.mem_filter.mp ht₁ with ⟨ht₁', hd₁⟩
          rcases Finset.mem_filter.mp ht₂ with ⟨ht₂', hd₂⟩
          simp only [hd₁, hd₂, ↓reduceDIte, Prod.mk.injEq] at heq
          have hq : t₁.1 = t₂.1 := heq.1
          have hl : t₁.2.1 = t₂.2.1 := by rw [hd₁.choose_spec, hd₂.choose_spec, heq.2]
          have hq' : t₁.2.2 = t₂.2.2 := A₃.deterministic t₁.1 t₁.2.1 t₁.2.2 t₂.2.2 ht₁'
            (by rw [hq, hl]; exact ht₂')
          exact Prod.ext hq (Prod.ext hl hq')
      simpa [Finset.card_product, hcard_active] using hle
  have hTD_sum : T_D.sum (fun t => t.2.1.length) = T_D.card := by
    have h1 : ∀ t ∈ T_D, t.2.1.length = 1 := by
      intro t ht
      obtain ⟨d, hd⟩ := (Finset.mem_filter.mp ht).2
      simp [hd]
    rw [Finset.sum_congr rfl h1]
    simp
  -- Bound `T_O`: every `t ∈ T_O` has label length 1 or 2 over the non-`D` alphabet of size `K`.
  let NonD := Fin G.n ⊕ Fin G.edges.length ⊕ Unit
  let toNonD : MGAlpha G Δ → NonD
    | .vLetter v => Sum.inl v
    | .eLetter e => Sum.inr (Sum.inl e)
    | .dollar => Sum.inr (Sum.inr ())
    | .dLetter _ => Sum.inr (Sum.inr ())
  have htoNonD_inj : ∀ a₁ a₂ : MGAlpha G Δ,
      (∀ d, a₁ ≠ .dLetter d) → (∀ d, a₂ ≠ .dLetter d) → toNonD a₁ = toNonD a₂ → a₁ = a₂ := by
    intro a₁ a₂ h1 h2 heq
    cases a₁ with
    | dLetter d => exact absurd rfl (h1 d)
    | vLetter v₁ =>
      cases a₂ with
      | vLetter v₂ => exact congrArg MGAlpha.vLetter (Sum.inl.inj heq)
      | dLetter d => exact absurd rfl (h2 d)
      | eLetter _ => simp [toNonD] at heq
      | dollar => simp [toNonD] at heq
    | eLetter e₁ =>
      cases a₂ with
      | eLetter e₂ => exact congrArg MGAlpha.eLetter (Sum.inl.inj (Sum.inr.inj heq))
      | dLetter d => exact absurd rfl (h2 d)
      | vLetter _ => cases heq
      | dollar => cases heq
    | dollar =>
      cases a₂ with
      | dollar => rfl
      | dLetter d => exact absurd rfl (h2 d)
      | vLetter _ => cases heq
      | eLetter _ => cases heq
  have hTO_spec : ∀ t ∈ T_O,
      (∃ a, t.2.1 = [a] ∧ ∀ d, a ≠ .dLetter d) ∨
      (∃ a₁ a₂, t.2.1 = [a₁, a₂] ∧ (∀ d, a₁ ≠ .dLetter d) ∧ (∀ d, a₂ ≠ .dLetter d)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht3, hnotD1⟩
    obtain ⟨htI, hnotBigD⟩ := hmemI_of_mem t ht3
    rcases hI_len t htI with h1 | h2
    · cases hl : t.2.1 with
      | nil => simp [hl] at h1
      | cons a l' =>
        cases l' with
        | nil =>
          left
          refine ⟨a, rfl, fun d hd => hnotD1 ⟨d, by rw [hl, hd]⟩⟩
        | cons _ _ => simp [hl] at h1
    · cases hl : t.2.1 with
      | nil => simp [hl] at h2
      | cons a₁ l₁ =>
        cases l₁ with
        | nil => simp [hl] at h2
        | cons a₂ l₂ =>
          cases l₂ with
          | nil =>
            right
            refine ⟨a₁, a₂, rfl, hI_no_d_head2 t.1 a₁ a₂ t.2.2 (by rwa [← hl]),
              fun d hd => hnotBigD ⟨a₁, d, by rw [hl, hd]⟩⟩
          | cons _ _ => simp [hl] at h2
  let K := G.n + G.edges.length + 1
  have hcard_NonD : Fintype.card NonD = K := by
    simp [NonD, K, add_assoc]
  have hTO_card : T_O.card ≤ (C.card + 1) * (K + K * K) := by
    let emb : ({ q // q ∈ S } × List (MGAlpha G Δ) × { q // q ∈ S }) →
        { q // q ∈ S } × (NonD ⊕ (NonD × NonD)) := fun t =>
      (t.1, match t.2.1 with
        | [a] => Sum.inl (toNonD a)
        | [a₁, a₂] => Sum.inr (toNonD a₁, toNonD a₂)
        | _ => Sum.inl (Sum.inr (Sum.inr ())))
    have hle : T_O.card ≤
        (activeFin ×ˢ (Finset.univ : Finset (NonD ⊕ (NonD × NonD)))).card := by
      refine Finset.card_le_card_of_injOn emb ?_ ?_
      · intro t ht
        exact Finset.mem_product.mpr ⟨hact_of_mem t (Finset.mem_filter.mp ht).1, Finset.mem_univ _⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' := (Finset.mem_filter.mp ht₁).1
        have ht₂' := (Finset.mem_filter.mp ht₂).1
        have hq : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
        have hl : t₁.2.1 = t₂.2.1 := by
          rcases hTO_spec t₁ ht₁ with ⟨a₁, hl₁, ha₁⟩ | ⟨a₁, b₁, hl₁, ha₁, hb₁⟩ <;>
          rcases hTO_spec t₂ ht₂ with ⟨a₂, hl₂, ha₂⟩ | ⟨a₂, b₂, hl₂, ha₂, hb₂⟩
          · simp only [emb, hl₁, hl₂, Prod.mk.injEq, Sum.inl.injEq] at heq
            rw [hl₁, hl₂, htoNonD_inj a₁ a₂ ha₁ ha₂ heq.2]
          · simp [emb, hl₁, hl₂] at heq
          · simp [emb, hl₁, hl₂] at heq
          · simp only [emb, hl₁, hl₂, Prod.mk.injEq, Sum.inr.injEq] at heq
            rw [hl₁, hl₂, htoNonD_inj a₁ a₂ ha₁ ha₂ heq.2.1, htoNonD_inj b₁ b₂ hb₁ hb₂ heq.2.2]
        have hq' : t₁.2.2 = t₂.2.2 := A₃.deterministic t₁.1 t₁.2.1 t₁.2.2 t₂.2.2 ht₁'
          (by rw [hq, hl]; exact ht₂')
        exact Prod.ext hq (Prod.ext hl hq')
    simpa [Finset.card_product, hcard_active, Fintype.card_sum, Fintype.card_prod, hcard_NonD]
      using hle
  have hTO_sum : T_O.sum (fun t => t.2.1.length) ≤ 2 * T_O.card := by
    calc T_O.sum (fun t => t.2.1.length)
        ≤ T_O.sum (fun _ => 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases hTO_spec t ht with ⟨a, hl, _⟩ | ⟨a₁, a₂, hl, _, _⟩ <;> simp [hl]
      _ = 2 * T_O.card := by simp [mul_comm]
  have hC_le_n : C.card ≤ G.n := by
    have := Finset.card_le_univ C
    simpa only [Fintype.card_fin] using this
  rw [DSA.size_eq, hcard_S, hpart_card, hpart_sum, hTD_sum]
  have hM_def : K ≤ G.n + G.edges.length + 2 := by dsimp only [K]; omega
  set M := G.n + G.edges.length + 2
  have hC1 : C.card + 1 ≤ M := by omega
  have hKK : K + K * K ≤ M + M * M := by nlinarith
  have h3TO : 3 * T_O.card ≤ 3 * (M * (M + M * M)) := by nlinarith
  have hpoly : C.card + 3 + 3 * (M * (M + M * M)) ≤ 10 * M ^ 3 := by
    have hM5 : 5 ≤ M := by have := G.hn; omega
    nlinarith [sq_nonneg M]
  nlinarith

/-! ### Backward Direction: Small Equivalent DSA Implies Small Vertex Cover -/

/-- Well-formed tracking DFA accepts from `(q, ε)` exactly the words accepted by `B` from `q`. -/
private theorem mem_trackingDFA_acceptsFrom_mainNil {α : Type*} {σ : Type*}
    [DecidableEq α] [DecidableEq σ] {B : DSA α σ} (hwf : B.IsWellFormed) (q : σ) (w : List α) :
    w ∈ dfaAcceptsFrom B.trackingDFA (B.trackingMainNil q) ↔ w ∈ B.acceptsFrom q := by
  rw [mem_dfaAcceptsFrom, DSA.mem_trackingDFA_accept, DSA.mem_acceptsFrom]
  obtain ⟨⟨qf, rem⟩, hrun⟩ := (B.exists_unique_runFrom q w).exists
  have heval : ∀ {q₁ q₂ : σ} {u rem' : List α}, B.RunFrom q₁ u q₂ rem' →
      B.trackingDFA.evalFrom (B.trackingMainNil q₁) u =
        B.trackingDFA.evalFrom (B.trackingMainNil q₂) rem' := by
    intro q₁ q₂ u rem' hr
    induction hr with
    | stop _ _ _ => rfl
    | @step q₁ q' q₂ l w₁ w₂ rem' hm hrest ih =>
      rw [DFA.evalFrom_of_append, B.trackingDFA_evalFrom_of_isMove hwf hm, ih]
  rw [heval hrun]
  cases hrem : rem with
  | nil =>
    rw [DFA.evalFrom_nil]
    constructor
    · rintro ⟨r, hr, heq⟩
      have hqr : qf = r := B.trackingMainNil_injective heq
      exact ⟨qf, hqr ▸ hr, hrem ▸ hrun⟩
    · rintro ⟨qf', hqf', hrun'⟩
      have ⟨h1, _⟩ := (hrem ▸ hrun).unique hrun'
      dsimp only at h1
      exact ⟨qf, h1 ▸ hqf', rfl⟩
  | cons a rest =>
    have hno : B.NoMovePrefix qf (a :: rest) := by
      have : ∀ {q₁ q₂ : σ} {u r : List α}, B.RunFrom q₁ u q₂ r → B.NoMovePrefix q₂ r := by
        intro q₁ q₂ u r hr
        induction hr with
        | stop _ _ h => exact h
        | step _ _ ih => exact ih
      exact hrem ▸ this hrun
    have hev := B.trackingDFA_evalFrom_of_noMovePrefix (q := qf) (w := a :: rest)
      (List.cons_ne_nil a rest) hno
    rw [hev]
    constructor
    · rintro ⟨r, _, heq⟩
      exfalso
      split_ifs at heq with h0
      · rw [DSA.trackingMainNil_eq] at heq; cases heq
      · rw [DSA.trackingMainNil_eq] at heq
        have hqr : qf = r := by injection heq
        subst hqr
        have hsub : B.longestPrefixSuffix qf (a :: rest) = [] := by
          injection heq with _ h2
          exact congrArg Subtype.val h2
        exact h0 hsub
    · rintro ⟨qf', _, hrun'⟩
      have ⟨_, h2⟩ := (hrem ▸ hrun).unique hrun'
      exact absurd h2 (List.cons_ne_nil a rest)

/-- Key transition-forcing lemma: if `B` accepts `w_acc` from `q`, rejects `[]` from `q`, and
rejects `d :: w_acc` from `q`, then `B` must have an outgoing transition from `q` whose label
begins with `d`. -/
private theorem dsa_exists_trans_head_eq {α : Type*} {σ : Type*}
    {B : DSA α σ} {q : σ} {d : α} {w_acc : List α}
    (hnot_nil : [] ∉ B.acceptsFrom q)
    (hacc : w_acc ∈ B.acceptsFrom q)
    (hrej : (d :: w_acc) ∉ B.acceptsFrom q) :
    ∃ l r, (q, l, r) ∈ B.transitions ∧ l.head? = some d := by
  rw [DSA.mem_acceptsFrom] at hnot_nil hacc hrej
  obtain ⟨qf, hqf, hrun_acc⟩ := hacc
  -- `w_acc ≠ []` since `[]` is rejected; extract first move `hm₀` on `w_acc`.
  have hnot_nomove : ¬ B.NoMovePrefix q (d :: w_acc) := by
    cases hrun_acc with
    | stop _ _ _ => exact absurd ⟨q, hqf, DSA.RunFrom.stop q [] (B.noMovePrefix_nil q)⟩ hnot_nil
    | @step _ r₀ _ l₀ w₀ rem₀ _ hm₀ _ =>
      intro hno
      have hpre : (d :: w₀) <+: d :: (w₀ ++ rem₀) := ⟨rem₀, rfl⟩
      have hsuf : l₀ <:+ d :: w₀ := by
        obtain ⟨z, hz⟩ := hm₀.isSuffix
        exact ⟨d :: z, by simpa using congrArg (List.cons d) hz⟩
      exact DSA.noMovePrefix_iff.mp hno (d :: w₀) hpre l₀ r₀ hm₀.mem_transitions hsuf
  obtain ⟨⟨qf', rem'⟩, hrun_d⟩ := (B.exists_unique_runFrom q (d :: w_acc)).exists
  generalize hdw : d :: w_acc = dw at hrun_d
  cases hrun_d with
  | stop _ _ hno => exact absurd (hdw ▸ hno) hnot_nomove
  | @step _ r _ l w₁ rem₁ _ hm₁ _ =>
    cases hw₁ : w₁ with
    | nil => exact absurd hw₁ hm₁.word_ne_nil
    | cons a u₁ =>
      rw [hw₁, List.cons_append] at hdw
      obtain ⟨rfl, hw_eq⟩ := List.cons.inj hdw
      rw [hw₁] at hm₁
      obtain ⟨z, hz⟩ := hm₁.isSuffix
      cases z with
      | nil =>
        simp only [List.nil_append] at hz
        exact ⟨l, r, hm₁.mem_transitions, by rw [hz]; rfl⟩
      | cons b z' =>
        exfalso
        have hl_suf : l <:+ u₁ := ⟨z', (List.cons.inj hz).2⟩
        have hu₁_ne : u₁ ≠ [] := by
          intro hnil
          rw [hnil] at hl_suf
          exact B.nonempty_label _ hm₁.mem_transitions (List.suffix_nil.mp hl_suf)
        have hm_u : B.IsMove q l u₁ r := by
          rw [DSA.isMove_iff]
          refine ⟨hm₁.mem_transitions, hl_suf, fun l' q'' ht' hsuf' => ?_,
            fun p hp hne l' q'' ht' hsuf' => ?_⟩
          · exact hm₁.longest l' q'' ht'
              (by obtain ⟨y, hy⟩ := hsuf'; exact ⟨d :: y, by simp [hy]⟩)
          · exact hm₁.no_proper_prefix (d :: p)
              (by obtain ⟨y, hy⟩ := hp; exact ⟨y, by simp [hy]⟩)
              (fun h => hne (List.cons.inj h).2) l' q'' ht'
              (by obtain ⟨y, hy⟩ := hsuf'; exact ⟨d :: y, by simp [hy]⟩)
        -- By uniqueness of runs, `hrun_acc` on `w_acc = u₁ ++ rem₁` must start with `hm_u`.
        rw [hw_eq] at hrun_acc
        generalize hw_acc' : u₁ ++ rem₁ = w_acc' at hrun_acc
        generalize hrem_acc : ([] : List α) = rem_acc at hrun_acc
        cases hrun_acc with
        | stop _ _ hno =>
          rw [← hw_acc'] at hno
          exact DSA.noMovePrefix_iff.mp hno u₁ ⟨rem₁, rfl⟩ l r hm_u.mem_transitions hl_suf
        | @step _ r₀ _ l₀ w₀ rem₀ _ hm₀ hrest₀ =>
          subst hrem_acc
          obtain ⟨rfl, rfl, rfl⟩ := hm₀.eq_of_prefix_same hm_u ⟨rem₀, hw_acc'.symm⟩ ⟨rem₁, rfl⟩
          have hrem_eq : rem₀ = rem₁ := List.append_cancel_left hw_acc'.symm
          subst hrem_eq
          exact hrej ⟨qf, hqf, by
            rw [hw_eq]
            exact DSA.RunFrom.step hm₁ hrest₀⟩

/-- Backward direction of Section 7 (`main.tex:1971-1983`) with the sharp threshold:
any DSA equivalent to `mgDFA G Δ` (`0 < Δ`) of total size `≤ (k + 1) * (2 * Δ) + (2 * Δ - 1)`
implies that `G` has a vertex cover of size `≤ k`. -/
theorem mgDFA_exists_vc_of_dsa (G : NormGraph) (Δ k : ℕ) (hΔ : 0 < Δ)
    {σ : Type*} [Fintype σ] (A : DSA (MGAlpha G Δ) σ)
    (hacc : A.accepts = (mgDFA G Δ).accepts)
    (hsz : A.size ≤ (k + 1) * (2 * Δ) + (2 * Δ - 1)) :
    ∃ C : Finset (Fin G.n), G.IsVC C ∧ C.card ≤ k := by
  classical
  -- Step 1: Replace `A` by a well-formed, no-useless DSA `B` of size `≤ A.size`.
  obtain ⟨B, hB_acc, hB_wf, hB_no, hB_sz⟩ := A.exists_wellFormed_no_useless_le
  have hB_eq : B.accepts = (mgDFA G Δ).accepts := hB_acc.trans hacc
  let M_B := B.trackingDFA
  have hMB_acc : M_B.accepts = (mgDFA G Δ).accepts := (B.trackingDFA_accepts hB_wf).trans hB_eq
  have hst_B : IsSuffixTrackingSet M_B (trackingMainSet B) :=
    trackingDFA_isSuffixTrackingSet hB_wf
  -- Step 2: Project reachable states of `M_B` onto the minimal DFA `mgDFA G Δ`.
  let π : B.TrackingState → MGState G := fun r =>
    if h : r ∈ dfaReachable M_B then dfaProjectToMinimal M_B (mgDFA G Δ) ⟨r, h⟩ else .sink
  have hπ_eval : ∀ w, π (M_B.eval w) = (mgDFA G Δ).eval w := fun w => by
    have hr : M_B.eval w ∈ dfaReachable M_B := mem_dfaReachable.mpr ⟨w, rfl⟩
    simp only [π, hr, ↓reduceDIte]
    exact dfaProjectToMinimal_eval hMB_acc (mgDFA_isMinimal G Δ) w
  have hπ_evalFrom : ∀ {r}, r ∈ dfaReachable M_B → ∀ w,
      π (M_B.evalFrom r w) = (mgDFA G Δ).evalFrom (π r) w := fun {r} hr w => by
    have hrw : M_B.evalFrom r w ∈ dfaReachable M_B := by
      obtain ⟨u, hu⟩ := mem_dfaReachable.mp hr
      exact mem_dfaReachable.mpr ⟨u ++ w, by
        rw [DFA.eval, DFA.evalFrom_of_append]; exact congrArg (M_B.evalFrom · w) hu⟩
    simp only [π, hr, hrw, ↓reduceDIte]
    exact dfaProjectToMinimal_evalFrom hMB_acc (mgDFA_isMinimal G Δ) ⟨r, hr⟩ w hrw
  have hπ_acc : ∀ {r}, r ∈ dfaReachable M_B →
      (r ∈ M_B.accept ↔ π r ∈ (mgDFA G Δ).accept) := fun {r} hr => by
    simp only [π, hr, ↓reduceDIte]
    exact dfaProjectToMinimal_accept_iff hMB_acc ⟨r, hr⟩
  -- Step 3: Extract `C = { v | ∃ q, (q, ε) reachable in M_B ∧ π(q, ε) = vertex v }`.
  let C : Finset (Fin G.n) := Finset.univ.filter fun v =>
    ∃ q : σ, B.trackingMainNil q ∈ dfaReachable M_B ∧ π (B.trackingMainNil q) = .vertex v
  -- Step 4: Prove `C` is a vertex cover of `G` via pigeonhole on `v · e^{N+1}` (`main.tex:1977`).
  have hC_vc : G.IsVC C := by
    rw [NormGraph.isVC_iff]
    intro e
    set u := G.edges[e].1
    set v := G.edges[e].2
    have huv : u ≠ v := by
      have hlt := G.edges_lt G.edges[e] (List.getElem_mem e.2)
      intro h
      have hval := congrArg Fin.val h
      dsimp only [u, v] at hval
      omega
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨hu_not, hv_not⟩
    let wm : ℕ → List (MGAlpha G Δ) := fun m => .vLetter v :: List.replicate m (.eLetter e)
    let sm : ℕ → B.TrackingState := fun m => M_B.eval (wm m)
    have hsm_proj : ∀ m, π (sm m) = if Even m then .vertex v else .vertex u := by
      intro m
      rw [show π (sm m) = (mgDFA G Δ).eval (wm m) from hπ_eval (wm m)]
      induction m with
      | zero => simp [wm, DFA.eval, mgDFA]
      | succ m ih =>
        have hwm : wm (m + 1) = wm m ++ [.eLetter e] := by
          simp [wm, List.replicate_succ']
        rw [hwm, DFA.eval, DFA.evalFrom_append_singleton]
        change (mgDFA G Δ).step ((mgDFA G Δ).eval (wm m)) (.eLetter e) = _
        rw [ih]
        by_cases hev : Even m
        · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hev
          have hne' : G.edges[e].2 ≠ G.edges[e].1 := huv.symm
          simp only [hev, ↓reduceIte, hodd, mgDFA, u, v, hne']
        · have hev' : Even (m + 1) := by simpa [Nat.even_add_one] using hev
          simp only [hev, ↓reduceIte, hev', mgDFA, u, v]
    have hsm_not_S : ∀ m, sm m ∉ trackingMainSet B := by
      intro m hmem
      obtain ⟨q, hq⟩ := (mem_trackingMainSet B (sm m)).mp hmem
      have hreach : B.trackingMainNil q ∈ dfaReachable M_B :=
        hq ▸ mem_dfaReachable.mpr ⟨wm m, rfl⟩
      have hp := hsm_proj m
      rw [← hq] at hp
      split_ifs at hp with hev
      · exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, q, hreach, hp⟩)
      · exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, q, hreach, hp⟩)
    -- By pigeonhole, some `i < j ≤ N` satisfies `sm i = sm j`.
    let N := Fintype.card B.TrackingState
    have hex_rep : ∃ j, ∃ i < j, sm i = sm j := by
      have hnotinj : ¬ Function.Injective (fun idx : Fin (N + 1) => sm idx.1) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at this
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨a, b, hab, hne⟩ := hnotinj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨b.1, a.1, hlt, hab⟩
      · exact ⟨a.1, b.1, hgt, hab.symm⟩
    -- Take the minimal `j` such that `∃ i < j, sm i = sm j`.
    let j := Nat.find hex_rep
    have hj_spec : ∃ i < j, sm i = sm j := Nat.find_spec hex_rep
    have hj_min : ∀ j' < j, ∀ i < j', sm i ≠ sm j' := by
      intro j' hj' i hi heq
      exact Nat.find_min hex_rep hj' ⟨i, hi, heq⟩
    obtain ⟨i₀, hi₀, hsi₀⟩ := hj_spec
    have hj_pos : 0 < j := by omega
    -- `wm (j - 1)` is a simple word from `M_B.start` to `sm (j - 1)`.
    have hsim : IsSimpleWord M_B (trackingMainSet B) M_B.start (sm (j - 1)) (wm (j - 1)) := by
      rw [isSimpleWord_iff]
      refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_⟩
      · intro t ht1 ht2
        have htake : (wm (j - 1)).take t = wm (t - 1) := by
          simp only [wm]
          cases t with
          | zero => omega
          | succ t' =>
            simp only [List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel]
            have hle : t' ≤ j - 1 := by
              simp only [wm, List.length_cons, List.length_replicate] at ht2; omega
            rw [Nat.min_eq_left hle]
        rw [htake]
        exact hsm_not_S (t - 1)
      · intro t₁ t₂ ht12 ht2 heq
        have hlen : (wm (j - 1)).length = j := by
          simp only [wm, List.length_cons, List.length_replicate]; omega
        rw [hlen] at ht2
        have htake_eq : ∀ t, 1 ≤ t → t ≤ j → (wm (j - 1)).take t = wm (t - 1) := by
          intro t h1 h2
          cases t with
          | zero => omega
          | succ t' =>
            simp only [wm, List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel,
              Nat.min_eq_left (by omega : t' ≤ j - 1)]
        cases t₁ with
        | zero =>
          simp only [List.take_zero, DFA.evalFrom_nil] at heq
          rw [htake_eq t₂ (by omega) ht2] at heq
          change M_B.start = sm (t₂ - 1) at heq
          exact absurd (heq ▸ hst_B.start_mem) (hsm_not_S (t₂ - 1))
        | succ t₁' =>
          rw [htake_eq (t₁' + 1) (by omega) (by omega), htake_eq t₂ (by omega) ht2] at heq
          exact absurd heq (hj_min (t₂ - 1) (by omega) t₁' (by omega))
    -- Apply suffix compatibility of `trackingMainSet B` on `sm (j - 1) →^{eLetter e} sm j`.
    have hstep_j : M_B.step (sm (j - 1)) (.eLetter e) = sm j := by
      have hwm : wm j = wm (j - 1) ++ [.eLetter e] := by
        simp only [wm]
        have hj1 : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hj1, List.replicate_succ']
        rfl
      change M_B.step (M_B.eval (wm (j - 1))) (.eLetter e) = M_B.eval (wm j)
      rw [hwm, DFA.eval, DFA.evalFrom_append_singleton]
    have hcomp := (isSuffixCompatibleTransition_iff.mp
      ((allTransitionsSuffixCompatible_iff.mp hst_B.suffix_compatible)
        (sm (j - 1)) (.eLetter e)))
    rcases hcomp with h1 | h2 | hcomp'
    · exact hsm_not_S (j - 1) h1
    · exact hsm_not_S j (hstep_j ▸ h2)
    · obtain ⟨g, hg_sim, hg_suf, _⟩ := hcomp' M_B.start hst_B.start_mem (wm (j - 1)) hsim
      have hwm_eq : wm (j - 1) ++ [.eLetter e] = wm j := by
        simp only [wm]
        have hj1 : j = (j - 1) + 1 := by omega
        conv_rhs => rw [hj1, List.replicate_succ']
        rfl
      rw [hwm_eq] at hg_suf
      have hg_ne_all : g ≠ wm j := by
        intro hEq
        subst hEq
        have hlen : (wm j).length = j + 1 := by simp [wm]
        have htake_eq : ∀ t, 1 ≤ t → t ≤ j + 1 → (wm j).take t = wm (t - 1) := by
          intro t h1 h2
          cases t with
          | zero => omega
          | succ t' =>
            simp only [wm, List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel,
              Nat.min_eq_left (by omega : t' ≤ j)]
        have hcyc := hg_sim.no_cycle (i₀ + 1) (j + 1) (by omega) (by omega) (by
          rw [htake_eq (i₀ + 1) (by omega) (by omega), htake_eq (j + 1) (by omega) (by omega)]
          simpa [sm, DFA.eval] using hsi₀)
        omega
      -- Since `g <:+ .vLetter v :: replicate j (.eLetter e)` and `g ≠ wm j`, `g` starts with `e`.
      have hg_head : ∃ g', g = .eLetter e :: g' := by
        obtain ⟨z, hz⟩ := hg_suf
        cases z with
        | nil => exact absurd (by simpa using hz) hg_ne_all
        | cons _ z' =>
          have hrep : z' ++ g = List.replicate j (.eLetter e) := (List.cons.inj hz).2
          cases hg_eq : g with
          | nil => exact absurd hg_eq hg_sim.ne_nil
          | cons a g' =>
            have ha_mem : a ∈ List.replicate j (.eLetter e) := by
              rw [← hrep, hg_eq]; simp
            have ha_eq : a = .eLetter e := (List.mem_replicate.mp ha_mem).2
            exact ⟨g', by rw [ha_eq]⟩
      obtain ⟨g', rfl⟩ := hg_head
      have hπg : π (M_B.evalFrom M_B.start (.eLetter e :: g')) = .sink := by
        change π (M_B.eval (.eLetter e :: g')) = .sink
        rw [hπ_eval, DFA.eval, DFA.evalFrom_cons]
        simpa [mgDFA] using mgDFA_evalFrom_sink G Δ g'
      have hπj := hsm_proj j
      rw [hg_sim.evalFrom_eq, hstep_j] at hπg
      rw [hπg] at hπj
      split_ifs at hπj
  -- Step 5: Bound `C.card ≤ k` by counting ≥ `2Δ` transitions from `B.start` and each `q_v`.
  have hacc_from_eq : ∀ q : σ, B.trackingMainNil q ∈ dfaReachable M_B → ∀ w,
      w ∈ B.acceptsFrom q ↔ w ∈ dfaAcceptsFrom (mgDFA G Δ) (π (B.trackingMainNil q)) := by
    intro q hreach w
    rw [← mem_trackingDFA_acceptsFrom_mainNil hB_wf q w]
    rw [mem_dfaAcceptsFrom, mem_dfaAcceptsFrom]
    have hreach_w : M_B.evalFrom (B.trackingMainNil q) w ∈ dfaReachable M_B := by
      obtain ⟨u, hu⟩ := mem_dfaReachable.mp hreach
      exact mem_dfaReachable.mpr ⟨u ++ w, by
        rw [DFA.eval, DFA.evalFrom_of_append]; exact congrArg (M_B.evalFrom · w) hu⟩
    rw [hπ_acc hreach_w, hπ_evalFrom hreach w]
  -- Choose one state `qOf v : σ` for each `v ∈ C`, plus `qInit := B.start`.
  have hpick : ∀ v ∈ C, ∃ q : σ,
      B.trackingMainNil q ∈ dfaReachable M_B ∧ π (B.trackingMainNil q) = .vertex v :=
    fun v hv => (Finset.mem_filter.mp hv).2
  let pickQ : { v // v ∈ C } → σ := fun x => (hpick x.1 x.2).choose
  let qSet : Finset σ := insert B.start (C.attach.image pickQ)
  have hstart_reach : B.trackingMainNil B.start ∈ dfaReachable M_B :=
    mem_dfaReachable.mpr ⟨[], by simp [M_B, DFA.eval, DSA.trackingDFA_start]⟩
  have hstart_proj : π (B.trackingMainNil B.start) = .init := by
    have := hπ_eval []
    simpa [M_B, DFA.eval, DSA.trackingDFA_start, mgDFA] using this
  have hqSet_card : qSet.card = C.card + 1 := by
    have hnot_mem : B.start ∉ C.attach.image pickQ := by
      intro hmem
      obtain ⟨⟨v, hv⟩, _, heq⟩ := Finset.mem_image.mp hmem
      have h1 : π (B.trackingMainNil (pickQ ⟨v, hv⟩)) = .vertex v := (hpick v hv).choose_spec.2
      rw [heq, hstart_proj] at h1
      cases h1
    have hinj : Function.Injective pickQ := by
      intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      apply Subtype.ext
      have h1 : π (B.trackingMainNil (pickQ ⟨v₁, hv₁⟩)) = .vertex v₁ := (hpick v₁ hv₁).choose_spec.2
      have h2 : π (B.trackingMainNil (pickQ ⟨v₂, hv₂⟩)) = .vertex v₂ := (hpick v₂ hv₂).choose_spec.2
      rw [heq] at h1
      exact MGState.vertex.inj (h1.symm.trans h2)
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hinj,
      Finset.card_attach]
  -- For every `q ∈ qSet` and every `d : Fin Δ`, `B` has a transition from `q` starting with `d`.
  have hq_has_d : ∀ q ∈ qSet, ∀ d : Fin Δ,
      ∃ l r, (q, l, r) ∈ B.transitions ∧ l.head? = some (.dLetter d) := by
    intro q hq d
    rcases Finset.mem_insert.mp hq with rfl | himg
    · -- `q = B.start` (`π = .init`): use `w_acc = [.vLetter v₀, .dollar]`.
      let v₀ : Fin G.n := ⟨0, by have := G.hn; omega⟩
      refine dsa_exists_trans_head_eq (w_acc := [.vLetter v₀, .dollar]) ?_ ?_ ?_
      · rw [hacc_from_eq B.start hstart_reach, hstart_proj]; simp [mem_dfaAcceptsFrom, mgDFA]
      · rw [hacc_from_eq B.start hstart_reach, hstart_proj]; simp [mem_dfaAcceptsFrom, mgDFA]
      · rw [hacc_from_eq B.start hstart_reach, hstart_proj]; simp [mem_dfaAcceptsFrom, mgDFA]
    · obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp himg
      have hspec := (hpick v hv).choose_spec
      refine dsa_exists_trans_head_eq (w_acc := [.dollar]) ?_ ?_ ?_
      · rw [hacc_from_eq _ hspec.1, hspec.2]; simp [mem_dfaAcceptsFrom, mgDFA]
      · rw [hacc_from_eq _ hspec.1, hspec.2]; simp [mem_dfaAcceptsFrom, mgDFA]
      · rw [hacc_from_eq _ hspec.1, hspec.2]; simp [mem_dfaAcceptsFrom, mgDFA]
  -- Inject `qSet × Fin Δ` into `B.transitions`, each contributing `1 + length ≥ 2`.
  have hB_tr_card : (C.card + 1) * Δ ≤ B.transitions.card := by
    let f : { p : σ × Fin Δ // p ∈ qSet ×ˢ (Finset.univ : Finset (Fin Δ)) } →
        σ × List (MGAlpha G Δ) × σ := fun ⟨⟨q, d⟩, hmem⟩ =>
      let h := hq_has_d q (Finset.mem_product.mp hmem).1 d
      (q, h.choose, h.choose_spec.choose)
    have hcard : (qSet ×ˢ (Finset.univ : Finset (Fin Δ))).card ≤ B.transitions.card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if h : p.1 ∈ qSet then
          let hex := hq_has_d p.1 h p.2
          (p.1, hex.choose, hex.choose_spec.choose)
        else (B.start, [.dollar], B.start)) ?_ ?_
      · intro ⟨q, d⟩ hp
        have hq : q ∈ qSet := (Finset.mem_product.mp hp).1
        simp only [hq, ↓reduceDIte]
        exact (hq_has_d q hq d).choose_spec.choose_spec.1
      · intro ⟨q₁, d₁⟩ hp₁ ⟨q₂, d₂⟩ hp₂ heq
        have hq₁ : q₁ ∈ qSet := (Finset.mem_product.mp hp₁).1
        have hq₂ : q₂ ∈ qSet := (Finset.mem_product.mp hp₂).1
        simp only [hq₁, hq₂, ↓reduceDIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hl_eq, _⟩
        have hd₁ := (hq_has_d q₁ hq₁ d₁).choose_spec.choose_spec.2
        have hd₂ := (hq_has_d q₁ hq₂ d₂).choose_spec.choose_spec.2
        rw [hl_eq] at hd₁
        have hsome : some (MGAlpha.dLetter d₁) = some (MGAlpha.dLetter d₂) := hd₁.symm.trans hd₂
        exact Prod.ext rfl (MGAlpha.dLetter.inj (Option.some.inj hsome))
    simpa only [Finset.card_product, hqSet_card, Finset.card_univ, Fintype.card_fin] using hcard
  have hB_tr_sum : B.transitions.card ≤ B.transitions.sum (fun t => t.2.1.length) := by
    calc B.transitions.card = B.transitions.sum (fun _ => 1) := by simp
      _ ≤ B.transitions.sum (fun t => t.2.1.length) :=
        Finset.sum_le_sum fun t ht => List.length_pos_of_ne_nil (B.nonempty_label t ht)
  have hB_lower : (C.card + 1) * (2 * Δ) ≤ B.size := by
    rw [DSA.size_eq]
    nlinarith
  refine ⟨C, hC_vc, ?_⟩
  have htot : (C.card + 1) * (2 * Δ) ≤ (k + 1) * (2 * Δ) + (2 * Δ - 1) :=
    hB_lower.trans (hB_sz.trans hsz)
  have hlt : (C.card + 1) * (2 * Δ) < (k + 2) * (2 * Δ) := by
    have h2Δ : 1 ≤ 2 * Δ := by omega
    have hmul : (k + 2) * (2 * Δ) = (k + 1) * (2 * Δ) + 2 * Δ := by ring
    omega
  nlinarith

/-! ### Case-1 Public Counterexample to the Paper's Literal Reduction Threshold -/

/-- The complete graph `K_3` on `Fin 3` as a `NormGraph`. -/
@[expose] def normK3 : NormGraph where
  n := 3
  hn := le_rfl
  edges := [(0, 1), (0, 2), (1, 2)]
  edges_lt := by decide
  edges_nodup := by decide
  separable := by decide

/-- **Section 7 Threshold Counterexample (`main.tex:1817, 1947, 1982`)**:
The paper's literal reduction threshold `k = (k' + 2) * (2 * Δ) + (2 * Δ - 1)` is false on
`G = K_3` (connected, `|V| = 3`, minimum vertex cover `2`) with `k' = 1`: `(K_3, 1)` has no
vertex cover of size `≤ 1`, yet `mgDFA normK3 Δ` admits an equivalent DSA of total size
`≤ (1 + 2) * (2 * Δ) + (2 * Δ - 1)` because all outgoing transitions from `q^{acc}` lead to
`q^{sink}` and can be deleted without changing `L(M_G)`. -/
theorem paper_reduction_threshold_counterexample :
    (¬ ∃ C : Finset (Fin normK3.n), normK3.IsVC C ∧ C.card ≤ 1) ∧
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ)
      (A : DSA (MGAlpha normK3 normK3.thresholdDelta) σ),
      A.accepts = (mgDFA normK3 normK3.thresholdDelta).accepts ∧
      A.size ≤ (1 + 2) * (2 * normK3.thresholdDelta) + (2 * normK3.thresholdDelta - 1) := by
  constructor
  · rintro ⟨C, hC, hcard⟩
    rw [NormGraph.isVC_iff] at hC
    have h01 : (0 : Fin 3) ∈ C ∨ (1 : Fin 3) ∈ C := hC ⟨0, by decide⟩
    have h02 : (0 : Fin 3) ∈ C ∨ (2 : Fin 3) ∈ C := hC ⟨1, by decide⟩
    have h12 : (1 : Fin 3) ∈ C ∨ (2 : Fin 3) ∈ C := hC ⟨2, by decide⟩
    have hge2 : 2 ≤ C.card := by
      rcases h01 with h0 | h1
      · rcases h12 with h1 | h2
        · have : ({0, 1} : Finset (Fin 3)) ⊆ C := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact le_trans (by decide) (Finset.card_le_card this)
        · have : ({0, 2} : Finset (Fin 3)) ⊆ C := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact le_trans (by decide) (Finset.card_le_card this)
      · rcases h02 with h0 | h2
        · have : ({0, 1} : Finset (Fin 3)) ⊆ C := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact le_trans (by decide) (Finset.card_le_card this)
        · have : ({1, 2} : Finset (Fin 3)) ⊆ C := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact le_trans (by decide) (Finset.card_le_card this)
    omega
  · let C2 : Finset (Fin normK3.n) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    have hC2_vc : normK3.IsVC C2 := by
      rw [NormGraph.isVC_iff]
      intro e
      fin_cases e <;> decide
    have hC2_card : C2.card = 2 := by decide
    obtain ⟨σ, hfin, hdec, A, hacc, hsz⟩ :=
      mgDFA_exists_dsa_of_vc normK3 normK3.thresholdDelta C2 hC2_vc
    refine ⟨σ, hfin, hdec, A, hacc, ?_⟩
    rw [hC2_card] at hsz
    have hΔ : normK3.thresholdDelta = 10 * (normK3.n + normK3.edges.length + 2) ^ 3 + 1 :=
      normK3.thresholdDelta_eq
    omega

end Papers.arxiv_2410_22761
