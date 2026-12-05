module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.PeierlsStep

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Combinatorial Counting of Toom Cycles

Formalizes the constructive bit-encodings, cardinality bounds, and finiteness of Toom cycles in
the four semidirect-product game-graphs from Section 2.5 of Cardona-Tobón–Sturm–Swart
(`arXiv:2409.02660v1`, `minmax.tex` L1168–1175, L1195–1196):

1. **Alice-starts (`ltimes`) injective encodings** (`card_toomCycle_gameAb_le`,
   `card_toomCycle_gameab_le`): every Toom cycle with step-count parameter $m$ in
   $G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$ is uniquely determined by $3m$ binary choices
   ($\le 2^{3m}$), and in $G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2)$ by $3m + m$ binary choices
   ($\le 2^{4m}$).
2. **Bob-starts (`rtimes`) injective encodings** (`card_toomCycle_gameAb'_le`,
   `card_toomCycle_gameab'_le`): every Toom cycle with parameter $m$ in
   $G'_{2n}(\mathbb{T} \rtimes \mathbb{N}^2)$ is uniquely determined by $4m$ binary choices
   ($\le 2^{4m}$), and in $G'_{2n}(\mathbb{N}^2 \rtimes \mathbb{N}^2)$ by $4m + 2m$ binary choices
   ($\le 2^{6m}$).
3. **Finiteness of Toom cycles** (`finite_toomCycle_gameAb`, `finite_toomCycle_gameab`,
   `finite_toomCycle_gameAb'`, `finite_toomCycle_gameab'`): since a Toom cycle with parameter $m$
   visits $m + 1 \le |\partial G|$ distinct outcomes, `ToomCycle` is finite on all four games.

## Main declarations

- `Papers.arxiv_2409_02660.card_toomCycle_gameAb_le`,
  `Papers.arxiv_2409_02660.card_toomCycle_gameab_le`,
  `Papers.arxiv_2409_02660.card_toomCycle_gameAb'_le`,
  `Papers.arxiv_2409_02660.card_toomCycle_gameab'_le`
- `Papers.arxiv_2409_02660.finite_toomCycle_gameAb`,
  `Papers.arxiv_2409_02660.finite_toomCycle_gameab`,
  `Papers.arxiv_2409_02660.finite_toomCycle_gameAb'`,
  `Papers.arxiv_2409_02660.finite_toomCycle_gameab'`

## Source correspondence

- `minmax.tex` §2.5 (`arXiv:2409.02660v1`, L1168–1175, L1195–1196).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_02660

/-! ### Local Edge-Choice Encodings and Ranked Bit Tables -/

section DecisionBitHelpers

private lemma gridStep_left_inj (c : Fin 2) {p q : ℕ × ℕ} (h : gridStep p c = gridStep q c) :
    p = q := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  fin_cases c <;> simp_all

private def binTreeFwdBit (a b : List (Fin 2)) : Bool := decide (b = a ++ [1])

private lemma binTreeFwdBit_inj {a b₁ b₂ : List (Fin 2)}
    (h₁ : binTreeGraph.graph.Adj a b₁) (h₂ : binTreeGraph.graph.Adj a b₂)
    (hb : binTreeFwdBit a b₁ = binTreeFwdBit a b₂) : b₁ = b₂ := by
  obtain ⟨c₁, rfl⟩ := (binTreeGraph_adj a b₁).mp h₁
  obtain ⟨c₂, rfl⟩ := (binTreeGraph_adj a b₂).mp h₂
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [binTreeFwdBit]

private lemma binTreeRev_inj {a b₁ b₂ : List (Fin 2)}
    (h₁ : binTreeGraph.graph.Adj b₁ a) (h₂ : binTreeGraph.graph.Adj b₂ a) : b₁ = b₂ := by
  obtain ⟨c₁, hc₁⟩ := (binTreeGraph_adj b₁ a).mp h₁
  obtain ⟨c₂, hc₂⟩ := (binTreeGraph_adj b₂ a).mp h₂
  simpa using congrArg List.dropLast (hc₁.symm.trans hc₂)

private def gridFwdBit (a b : ℕ × ℕ) : Bool := decide (b = gridStep a 1)

private lemma gridFwdBit_inj {a b₁ b₂ : ℕ × ℕ}
    (h₁ : gridGraph.graph.Adj a b₁) (h₂ : gridGraph.graph.Adj a b₂)
    (hb : gridFwdBit a b₁ = gridFwdBit a b₂) : b₁ = b₂ := by
  obtain ⟨c₁, rfl⟩ := gridGraph_adj_iff_exists_gridStep.mp h₁
  obtain ⟨c₂, rfl⟩ := gridGraph_adj_iff_exists_gridStep.mp h₂
  rcases a with ⟨i, j⟩
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [gridFwdBit]

private def gridRevBit (a b : ℕ × ℕ) : Bool := decide (b.1 = a.1)

private lemma gridRevBit_inj {a b₁ b₂ : ℕ × ℕ}
    (h₁ : gridGraph.graph.Adj b₁ a) (h₂ : gridGraph.graph.Adj b₂ a)
    (hb : gridRevBit a b₁ = gridRevBit a b₂) : b₁ = b₂ := by
  rcases a with ⟨i, j⟩; rcases b₁ with ⟨i₁, j₁⟩; rcases b₂ with ⟨i₂, j₂⟩
  rw [gridGraph_adj] at h₁ h₂
  simp only [gridRevBit, decide_eq_decide] at hb
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    simp only [Prod.mk.injEq] at h₁ h₂ ⊢ <;> omega

private lemma ltimes_leDepth_ext {α : Type*} {D₁ : DecisionGraph α} [IsDecisionGraph D₁]
    {m : ℕ} {u v : (D₁.ltimes gridGraph).LeDepth m}
    (h₁ : u.1.1.1 = v.1.1.1) (h₂ : u.1.1.2 = v.1.1.2) : u = v :=
  Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))

private lemma rtimes_leDepth_ext {α : Type*} {D₁ : DecisionGraph α} [IsDecisionGraph D₁]
    {m : ℕ} {u v : (D₁.rtimes gridGraph).LeDepth m}
    (h₁ : u.1.1.1 = v.1.1.1) (h₂ : u.1.1.2 = v.1.1.2) : u = v :=
  Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))

private def prefixRank (P : ℕ → Bool) (j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun i ↦ P i = true)).card

private lemma prefixRank_lt_of_lt {P : ℕ → Bool} {j₁ j₂ : ℕ} (hLt : j₁ < j₂) (hP : P j₁ = true) :
    prefixRank P j₁ < prefixRank P j₂ := by
  have hNotMem : j₁ ∉ (Finset.range j₁).filter (fun i ↦ P i = true) := by simp
  have hSub : insert j₁ ((Finset.range j₁).filter (fun i ↦ P i = true)) ⊆
      (Finset.range j₂).filter (fun i ↦ P i = true) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hLt, hP⟩
    · obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans hLt), hp⟩
  have hCard := Finset.card_le_card hSub
  rwa [Finset.card_insert_of_notMem hNotMem] at hCard

private lemma prefixRank_inj {P : ℕ → Bool} {j₁ j₂ : ℕ}
    (h₁ : P j₁ = true) (h₂ : P j₂ = true) (hEq : prefixRank P j₁ = prefixRank P j₂) :
    j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · exact absurd hEq (prefixRank_lt_of_lt h h₁).ne
  · rfl
  · exact absurd hEq.symm (prefixRank_lt_of_lt h h₂).ne

private lemma prefixRank_congr {P Q : ℕ → Bool} {j : ℕ} (h : ∀ i < j, P i = Q i) :
    prefixRank P j = prefixRank Q j := by
  simp only [prefixRank]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hi ↦ by rw [h i hi]

private def rankBitTable (N K : ℕ) (P : ℕ → Bool) (bitAt : Fin N → Bool) (r : Fin K) : Bool :=
  if h : ∃ j : Fin N, P j.1 = true ∧ prefixRank P j.1 = r.1 then bitAt (Classical.choose h)
  else false

private lemma rankBitTable_apply {N K : ℕ} {P : ℕ → Bool} {bitAt : Fin N → Bool}
    (j : Fin N) (hP : P j.1 = true) (hLt : prefixRank P j.1 < K) :
    rankBitTable N K P bitAt ⟨prefixRank P j.1, hLt⟩ = bitAt j := by
  have hEx : ∃ j' : Fin N, P j'.1 = true ∧ prefixRank P j'.1 = prefixRank P j.1 := ⟨j, hP, rfl⟩
  dsimp only [rankBitTable]
  simp only [hEx, ↓reduceDIte]
  obtain ⟨hP', hRank'⟩ := Classical.choose_spec hEx
  rw [Fin.ext (prefixRank_inj hP' hP hRank')]

private lemma rankBitTable_const_false (N K : ℕ) (P : ℕ → Bool) :
    rankBitTable N K P (fun _ ↦ false) = fun _ ↦ false := by
  ext r; dsimp only [rankBitTable]; split_ifs <;> rfl

private lemma walkStep_congr_prefix {V : Type*} {G : GameGraph V} {bc : V → ℕ × ℕ}
    {ψ₁ ψ₂ : List V} (hLen : ψ₁.length = ψ₂.length) {k : ℕ} (hk : k + 1 < ψ₁.length)
    (h0 : ψ₁[k] = ψ₂[k]'(by omega)) (h1 : ψ₁[k + 1] = ψ₂[k + 1]'(by omega)) :
    walkStep G bc ψ₁ k = walkStep G bc ψ₂ k :=
  walkStep_eq_of_adj_eq hk (by omega) (by rw [h0, h1])

end DecisionBitHelpers

/-! ### Injective Bit-Encoding for Alice-Starts Games (`ltimes`) -/

section LtimesEncoding

private abbrev GLtimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ) :=
  (D₁.ltimes gridGraph).truncateGraph (2 * n)

private abbrev bcLtimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ) :=
  bobCoordLtimes D₁ (2 * n)

private abbrev LtimesCycle {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n m : ℕ) :=
  {ψ : ToomCycle (GLtimes D₁ n) (bcLtimes D₁ n) //
    ψ.stepCount (GLtimes D₁ n) (bcLtimes D₁ n) .ru = m}

private lemma ltimes_len_and_counts {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (x : LtimesCycle D₁ n m) :
    n ≤ m ∧ (∀ s, x.1.stepCount (GLtimes D₁ n) (bcLtimes D₁ n) s = m) ∧
      x.1.length = 6 * m ∧ x.1.vertices.length = 6 * m + 1 := by
  obtain ⟨m', hnm', hAll, _⟩ := toomCycle_step_counts_ltimes D₁ hn x.1
  have hmEq : m' = m := (hAll .ru).symm.trans x.2
  subst hmEq
  have hSum := x.1.sum_stepCount_explicit (GLtimes D₁ n) (bcLtimes D₁ n)
  rw [hAll .su, hAll .sd, hAll .ru, hAll .rd, hAll .lu, hAll .ld] at hSum
  have hLen : x.1.length = 6 * m' := by omega
  have hVLen : x.1.vertices.length = 6 * m' + 1 := by
    have := x.1.isToomCycle.len_ge; have := x.1.length_def; omega
  exact ⟨hnm', hAll, hLen, hVLen⟩

private lemma ltimes_even_su_iff {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (x : LtimesCycle D₁ n m) {j : ℕ} (hj : j < 3 * m) :
    walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x.1.vertices (2 * j) = .su ↔
      j = 0 ∨ (walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x.1.vertices (2 * j - 1) ≠ .sd ∧
        x.1.vertices[2 * j]'(by have := (ltimes_len_and_counts D₁ hn x).2.2.2; omega) ∈
          (GLtimes D₁ n).interior) := by
  obtain ⟨_, _, hLen, _⟩ := ltimes_len_and_counts D₁ hn x
  by_cases hj0 : j = 0
  · subst hj0; simp only [Nat.mul_zero, true_or, iff_true]
    rcases (toomCycle_ltimes_pair D₁ x.1 (j := 0) (by omega)).2 with
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · rcases x.1.isToomCycle.first_step with h0 | h0 <;> rw [h1] at h0 <;> cases h0
    · rcases x.1.isToomCycle.first_step with h0 | h0 <;> rw [h1] at h0 <;> cases h0
  · simp only [hj0, false_or]
    have hPrevPair := (toomCycle_ltimes_pair D₁ x.1 (j := j - 1) (by omega)).2
    have hIdx : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
    have hPrevCases : walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x.1.vertices (2 * j - 1) ∈
        ({.ru, .lu, .sd} : Set ToomStep) := by
      rcases hPrevPair with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [← hIdx, h2]
    have hRules := x.1.isToomCycle.rules (2 * j) (by omega) (by omega)
    by_cases hInt : x.1.vertices[2 * j]'(by omega) ∈ (GLtimes D₁ n).interior
    · have hRI := (ToomStep.ruleInterior_eq_true_iff _ _).mp (hRules.1 hInt)
      simp only [hInt, and_true]
      rcases hPrevCases with hp | hp | hp <;> rw [hp] at hRI ⊢ <;>
        (rcases hRI with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
          cases h <;> simp [h'])
    · have hBnd : x.1.vertices[2 * j]'(by omega) ∈ (GLtimes D₁ n).boundary := by
        by_contra hNB; exact hInt ((GameGraph.not_mem_boundary_iff_mem_interior _).mp hNB)
      have hRB := (ToomStep.ruleBoundary_eq_true_iff _ _).mp (hRules.2 hBnd)
      simp only [hInt, and_false, iff_false]
      rcases hRB with ⟨_, h⟩ | ⟨_, h | h⟩ <;> simp [h]

private def ltimesPairCode {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) (fwdBit : α → α → Bool) {m : ℕ} (x : LtimesCycle D₁ n m)
    (j : Fin (3 * m)) : Bool :=
  have hV : 2 * j.1 + 1 < x.1.vertices.length := by
    have := (ltimes_len_and_counts D₁ hn x).2.2.2; omega
  if walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x.1.vertices (2 * j.1) = .su then
    fwdBit (x.1.vertices[2 * j.1]'(by omega)).1.1.1 (x.1.vertices[2 * j.1 + 1]'hV).1.1.1
  else decide (walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x.1.vertices (2 * j.1) = .rd)

private def ltimesSdPred {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ)
    (ψ : ToomCycle (GLtimes D₁ n) (bcLtimes D₁ n)) (i : ℕ) : Bool :=
  decide (walkStep (GLtimes D₁ n) (bcLtimes D₁ n) ψ.vertices (2 * i + 1) = .sd)

private lemma ltimes_sd_rank_lt {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (x : LtimesCycle D₁ n m) {j : ℕ} (hj : j < 3 * m)
    (hsd : ltimesSdPred D₁ n x.1 j = true) :
    prefixRank (ltimesSdPred D₁ n x.1) j < m := by
  obtain ⟨_, hAll, hLen, _⟩ := ltimes_len_and_counts D₁ hn x
  have hInj : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b h ↦ by dsimp at h; omega
  have hSub : ((Finset.range (3 * m)).filter (fun i ↦ ltimesSdPred D₁ n x.1 i = true)).map
      ⟨_, hInj⟩ ⊆ (Finset.range x.1.length).filter
        (fun k ↦ walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x.1.vertices k = .sd) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hiR, hiSd⟩ := Finset.mem_filter.mp hi
    have hiLt := Finset.mem_range.mp hiR
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega), of_decide_eq_true hiSd⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_map, ← ToomCycle.stepCount_def, hAll .sd] at hCard
  exact (prefixRank_lt_of_lt hj hsd).trans_le hCard

private def ltimesSdCode {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) (revBit : α → α → Bool) {m : ℕ} (x : LtimesCycle D₁ n m) :
    Fin m → Bool :=
  rankBitTable (3 * m) m (ltimesSdPred D₁ n x.1) fun j ↦
    have hV : 2 * j.1 + 2 < x.1.vertices.length := by
      have := (ltimes_len_and_counts D₁ hn x).2.2.2; omega
    revBit (x.1.vertices[2 * j.1 + 1]'(by omega)).1.1.1 (x.1.vertices[2 * j.1 + 2]'hV).1.1.1

private lemma ltimes_code_injective {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) (fwdBit revBit : α → α → Bool)
    (hfwd : ∀ {a b₁ b₂ : α}, D₁.graph.Adj a b₁ → D₁.graph.Adj a b₂ →
      fwdBit a b₁ = fwdBit a b₂ → b₁ = b₂)
    (hrev : ∀ {a b₁ b₂ : α}, D₁.graph.Adj b₁ a → D₁.graph.Adj b₂ a →
      revBit a b₁ = revBit a b₂ → b₁ = b₂)
    (m : ℕ) :
    Function.Injective (fun x : LtimesCycle D₁ n m ↦
      (ltimesPairCode D₁ hn fwdBit x, ltimesSdCode D₁ hn revBit x)) := by
  intro x₁ x₂ hCode
  obtain ⟨hPair, hSd⟩ := Prod.mk.inj hCode
  obtain ⟨_, _, hLen₁, hVLen₁⟩ := ltimes_len_and_counts D₁ hn x₁
  obtain ⟨_, _, hLen₂, hVLen₂⟩ := ltimes_len_and_counts D₁ hn x₂
  have hInd : ∀ (j : ℕ) (_ : j ≤ 3 * m) (r : ℕ) (_ : r ≤ 2 * j),
      x₁.1.vertices[r]'(by rw [hVLen₁]; omega) = x₂.1.vertices[r]'(by rw [hVLen₂]; omega) := by
    intro j
    induction j with
    | zero =>
      intro _ r hr; obtain rfl : r = 0 := by omega
      rw [x₁.1.isToomCycle.head_eq (by omega), x₂.1.isToomCycle.head_eq (by omega)]
    | succ j ih =>
      intro hjSucc
      have hj : j < 3 * m := by omega
      have hPrev := ih (by omega)
      have huEq : x₁.1.vertices[2 * j]'(by omega) = x₂.1.vertices[2 * j]'(by omega) :=
        hPrev (2 * j) le_rfl
      have hSuIff : walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₁.1.vertices (2 * j) = .su ↔
          walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₂.1.vertices (2 * j) = .su := by
        rw [ltimes_even_su_iff D₁ hn x₁ hj, ltimes_even_su_iff D₁ hn x₂ hj]
        by_cases hj0 : j = 0
        · simp [hj0]
        · have hPrevStep := walkStep_congr_prefix (hVLen₁.trans hVLen₂.symm)
            (G := GLtimes D₁ n) (bc := bcLtimes D₁ n) (k := 2 * j - 1) (by omega)
            (hPrev (2 * j - 1) (by omega))
            (by simpa [show 2 * j - 1 + 1 = 2 * j by omega] using huEq)
          rw [hPrevStep, huEq]
      have hBit := congrFun hPair ⟨j, hj⟩
      dsimp only [ltimesPairCode] at hBit
      have hMidAndNext : x₁.1.vertices[2 * j + 1]'(by omega) =
            x₂.1.vertices[2 * j + 1]'(by omega) ∧
          x₁.1.vertices[2 * j + 2]'(by omega) = x₂.1.vertices[2 * j + 2]'(by omega) := by
        by_cases hSu₁ : walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₁.1.vertices (2 * j) = .su
        · have hSu₂ := hSuIff.mp hSu₁
          simp only [hSu₁, hSu₂, ↓reduceIte] at hBit
          have he₁ := (toomCycle_ltimes_edge D₁ x₁.1 (k := 2 * j) (by omega)).1 hSu₁
          have he₂ := (toomCycle_ltimes_edge D₁ x₂.1 (k := 2 * j) (by omega)).1 hSu₂
          have hvEq : x₁.1.vertices[2 * j + 1]'(by omega) =
              x₂.1.vertices[2 * j + 1]'(by omega) :=
            ltimes_leDepth_ext (hfwd he₁.1 (huEq ▸ he₂.1) (by simpa [huEq] using hBit))
              (by rw [he₁.2, he₂.2, huEq])
          have hRu₁ :
              walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₁.1.vertices (2 * j + 1) = .ru := by
            rcases (toomCycle_ltimes_pair D₁ x₁.1 (j := j) (by omega)).2 with
              ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> first | exact h2 | (rw [hSu₁] at h1; cases h1)
          have hRu₂ :
              walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₂.1.vertices (2 * j + 1) = .ru := by
            rcases (toomCycle_ltimes_pair D₁ x₂.1 (j := j) (by omega)).2 with
              ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> first | exact h2 | (rw [hSu₂] at h1; cases h1)
          have hf₁ := (toomCycle_ltimes_edge D₁ x₁.1 (k := 2 * j + 1) (by omega)).2.2.1 hRu₁
          have hf₂ := (toomCycle_ltimes_edge D₁ x₂.1 (k := 2 * j + 1) (by omega)).2.2.1 hRu₂
          exact ⟨hvEq, ltimes_leDepth_ext (by rw [hf₁.1, hf₂.1, hvEq])
            (by rw [hf₁.2, hf₂.2, hvEq])⟩
        · have hSu₂ := mt hSuIff.mpr hSu₁
          simp only [hSu₁, hSu₂, ↓reduceIte, decide_eq_decide] at hBit
          rcases (toomCycle_ltimes_pair D₁ x₁.1 (j := j) (by omega)).2 with
            ⟨h1, _⟩ | ⟨hLd₁, hLu₁⟩ | ⟨hRd₁, hSd₁⟩
          · exact absurd h1 hSu₁
          · have hNotRd₂ : walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₂.1.vertices (2 * j) ≠ .rd :=
              mt hBit.mpr (by simp [hLd₁])
            have hPair₂ : walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₂.1.vertices (2 * j) = .ld ∧
                walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₂.1.vertices (2 * j + 1) = .lu := by
              rcases (toomCycle_ltimes_pair D₁ x₂.1 (j := j) (by omega)).2 with
                ⟨h1, _⟩ | hP | ⟨h1, _⟩ <;>
                first | exact hP | exact absurd h1 hSu₂ | exact absurd h1 hNotRd₂
            have he₁ := (toomCycle_ltimes_edge D₁ x₁.1 (k := 2 * j) (by omega)).2.2.2.2.1 hLd₁
            have he₂ := (toomCycle_ltimes_edge D₁ x₂.1 (k := 2 * j) (by omega)).2.2.2.2.1 hPair₂.1
            have hvEq : x₁.1.vertices[2 * j + 1]'(by omega) =
                x₂.1.vertices[2 * j + 1]'(by omega) :=
              ltimes_leDepth_ext (by rw [he₁.1, he₂.1, huEq]) (gridStep_left_inj 0
                (he₁.2.symm.trans ((congrArg (fun v ↦ v.1.1.2) huEq).trans he₂.2)))
            have hf₁ := (toomCycle_ltimes_edge D₁ x₁.1 (k := 2 * j + 1) (by omega)).2.2.2.1 hLu₁
            have hf₂ :=
              (toomCycle_ltimes_edge D₁ x₂.1 (k := 2 * j + 1) (by omega)).2.2.2.1 hPair₂.2
            exact ⟨hvEq, ltimes_leDepth_ext (by rw [hf₁.1, hf₂.1, hvEq])
              (by rw [hf₁.2, hf₂.2, hvEq])⟩
          · have hRd₂ := hBit.mp hRd₁
            have hSd₂ :
                walkStep (GLtimes D₁ n) (bcLtimes D₁ n) x₂.1.vertices (2 * j + 1) = .sd := by
              rcases (toomCycle_ltimes_pair D₁ x₂.1 (j := j) (by omega)).2 with
                ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> first | exact h2 | (rw [hRd₂] at h1; cases h1)
            have he₁ := (toomCycle_ltimes_edge D₁ x₁.1 (k := 2 * j) (by omega)).2.2.2.2.2 hRd₁
            have he₂ := (toomCycle_ltimes_edge D₁ x₂.1 (k := 2 * j) (by omega)).2.2.2.2.2 hRd₂
            have hvEq : x₁.1.vertices[2 * j + 1]'(by omega) =
                x₂.1.vertices[2 * j + 1]'(by omega) :=
              ltimes_leDepth_ext (by rw [he₁.1, he₂.1, huEq]) (gridStep_left_inj 1
                (he₁.2.symm.trans ((congrArg (fun v ↦ v.1.1.2) huEq).trans he₂.2)))
            have hRankEq : prefixRank (ltimesSdPred D₁ n x₁.1) j =
                prefixRank (ltimesSdPred D₁ n x₂.1) j :=
              prefixRank_congr fun i hi ↦ by
                have hStepEq := walkStep_congr_prefix (hVLen₁.trans hVLen₂.symm)
                  (G := GLtimes D₁ n) (bc := bcLtimes D₁ n) (k := 2 * i + 1) (by omega)
                  (hPrev (2 * i + 1) (by omega)) (hPrev (2 * i + 2) (by omega))
                simp only [ltimesSdPred, hStepEq]
            have hSd₁B : ltimesSdPred D₁ n x₁.1 j = true := decide_eq_true hSd₁
            have hSd₂B : ltimesSdPred D₁ n x₂.1 j = true := decide_eq_true hSd₂
            let r₁ : Fin m := ⟨prefixRank (ltimesSdPred D₁ n x₁.1) j,
              ltimes_sd_rank_lt D₁ hn x₁ hj hSd₁B⟩
            let r₂ : Fin m := ⟨prefixRank (ltimesSdPred D₁ n x₂.1) j,
              ltimes_sd_rank_lt D₁ hn x₂ hj hSd₂B⟩
            have hrEq : r₁ = r₂ := Fin.ext hRankEq
            have hSdBit := congrFun hSd r₁
            dsimp only [ltimesSdCode] at hSdBit
            rw [rankBitTable_apply ⟨j, hj⟩ hSd₁B (ltimes_sd_rank_lt D₁ hn x₁ hj hSd₁B), hrEq,
              rankBitTable_apply ⟨j, hj⟩ hSd₂B (ltimes_sd_rank_lt D₁ hn x₂ hj hSd₂B)] at hSdBit
            have hf₁ := (toomCycle_ltimes_edge D₁ x₁.1 (k := 2 * j + 1) (by omega)).2.1 hSd₁
            have hf₂ := (toomCycle_ltimes_edge D₁ x₂.1 (k := 2 * j + 1) (by omega)).2.1 hSd₂
            exact ⟨hvEq, ltimes_leDepth_ext
              (hrev hf₁.1 (hvEq ▸ hf₂.1) (by simpa [hvEq] using hSdBit))
              (by rw [hf₁.2, hf₂.2, hvEq])⟩
      intro r hr
      rcases le_or_gt r (2 * j) with hLe | hGt
      · exact hPrev r hLe
      · rcases eq_or_ne r (2 * j + 1) with rfl | hNe
        · exact hMidAndNext.1
        · obtain rfl : r = 2 * j + 2 := by omega
          exact hMidAndNext.2
  have hLenEq := hVLen₁.trans hVLen₂.symm
  exact Subtype.ext (ToomCycle.ext (List.ext_getElem hLenEq fun r hr₁ _ ↦
    hInd (3 * m) le_rfl r (by rw [hVLen₁] at hr₁; omega)))

end LtimesEncoding

/-! ### Injective Bit-Encoding for Bob-Starts Games (`rtimes`) -/

section RtimesEncoding

private abbrev GRtimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ) :=
  (D₁.rtimes gridGraph).truncateGraph' (2 * n)

private abbrev bcRtimes {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ) :=
  bobCoordRtimes D₁ (2 * n)

private abbrev RtimesCycle {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n m : ℕ) :=
  {ψ : ToomCycle (GRtimes D₁ n) (bcRtimes D₁ n) //
    ψ.stepCount (GRtimes D₁ n) (bcRtimes D₁ n) .ru = m}

private lemma rtimes_len_and_counts {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (x : RtimesCycle D₁ n m) :
    n ≤ m ∧ x.1.stepCount (GRtimes D₁ n) (bcRtimes D₁ n) .sd = 2 * m ∧
      x.1.length = 8 * m ∧ x.1.vertices.length = 8 * m + 1 := by
  obtain ⟨m', hnm', hRu, hRd, hLu, hLd, hSu, hSd, _⟩ :=
    toomCycle_step_counts_rtimes D₁ hn x.1
  have hmEq : m' = m := hRu.symm.trans x.2
  subst hmEq
  have hSum := x.1.sum_stepCount_explicit (GRtimes D₁ n) (bcRtimes D₁ n)
  rw [hSu, hSd, hRu, hRd, hLu, hLd] at hSum
  have hLen : x.1.length = 8 * m' := by omega
  have hVLen : x.1.vertices.length = 8 * m' + 1 := by
    have := x.1.isToomCycle.len_ge; have := x.1.length_def; omega
  exact ⟨hnm', hSd, hLen, hVLen⟩

private def rtimesNextEven (isInt : Bool) : ToomStep → ToomStep
  | .su => if isInt then .ru else .sd
  | .ld => if isInt then .lu else .sd
  | _ => .sd

private lemma rtimes_even_step_eq {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (x : RtimesCycle D₁ n m) {j : ℕ} (hj : j < 4 * m) :
    walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x.1.vertices (2 * j) =
      if j = 0 then .ru
      else rtimesNextEven
        (decide ((D₁.rtimes gridGraph).depth
          (x.1.vertices[2 * j]'(by have := (rtimes_len_and_counts D₁ hn x).2.2.2; omega)).1 ≠
            2 * n))
        (walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x.1.vertices (2 * j - 1)) := by
  obtain ⟨_, _, hLen, _⟩ := rtimes_len_and_counts D₁ hn x
  by_cases hj0 : j = 0
  · subst hj0; simp only [Nat.mul_zero, ↓reduceIte]
    rcases (toomCycle_rtimes_pair D₁ x.1 (j := 0) (by omega)).2 with
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · rcases x.1.isToomCycle.first_step with h0 | h0 <;> rw [h1] at h0 <;> cases h0
    · rcases x.1.isToomCycle.first_step with h0 | h0 <;> rw [h1] at h0 <;> cases h0
  · simp only [hj0, ↓reduceIte]
    have hPrevPair := (toomCycle_rtimes_pair D₁ x.1 (j := j - 1) (by omega)).2
    have hIdx : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
    have hPrevCases : walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x.1.vertices (2 * j - 1) ∈
        ({.su, .rd, .ld} : Set ToomStep) := by
      rcases hPrevPair with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2 | h2⟩ <;> simp [← hIdx, h2]
    have hRules := x.1.isToomCycle.rules (2 * j) (by omega) (by omega)
    by_cases hInt : x.1.vertices[2 * j]'(by omega) ∈ (GRtimes D₁ n).interior
    · have hDepthNe : (D₁.rtimes gridGraph).depth (x.1.vertices[2 * j]'(by omega)).1 ≠ 2 * n :=
        fun hD ↦ ((GameGraph.not_mem_boundary_iff_mem_interior _).mpr hInt)
          (((D₁.rtimes gridGraph).mem_boundary_truncateGraph'_iff (2 * n) _).mpr hD)
      have hRI := (ToomStep.ruleInterior_eq_true_iff _ _).mp (hRules.1 hInt)
      simp only [ne_eq, hDepthNe, not_false_eq_true, decide_true]
      rcases hPrevCases with hp | hp | hp <;> rw [hp] at hRI ⊢ <;> dsimp only [rtimesNextEven] <;>
        (rcases hRI with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
          first | exact absurd h (by decide) | exact h')
    · have hBnd : x.1.vertices[2 * j]'(by omega) ∈ (GRtimes D₁ n).boundary := by
        by_contra hNB; exact hInt ((GameGraph.not_mem_boundary_iff_mem_interior _).mp hNB)
      have hDepthEq := ((D₁.rtimes gridGraph).mem_boundary_truncateGraph'_iff (2 * n) _).mp hBnd
      have hRB := (ToomStep.ruleBoundary_eq_true_iff _ _).mp (hRules.2 hBnd)
      simp only [hDepthEq, ne_eq, not_true_eq_false, decide_false]
      rcases hPrevCases with hp | hp | hp <;> rw [hp] at hRB ⊢ <;> dsimp only [rtimesNextEven] <;>
        (rcases hRB with ⟨h, h'⟩ | ⟨h | h, h'⟩ <;>
          first | exact absurd h (by decide) | exact h')

private def rtimesPairCode {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) (fwdBit : α → α → Bool) {m : ℕ} (x : RtimesCycle D₁ n m)
    (j : Fin (4 * m)) : Bool :=
  have hV : 2 * j.1 + 2 < x.1.vertices.length := by
    have := (rtimes_len_and_counts D₁ hn x).2.2.2; omega
  if walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x.1.vertices (2 * j.1) = .sd then
    decide (walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x.1.vertices (2 * j.1 + 1) = .rd)
  else
    fwdBit (x.1.vertices[2 * j.1 + 1]'(by omega)).1.1.1 (x.1.vertices[2 * j.1 + 2]'hV).1.1.1

private def rtimesSdPred {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁] (n : ℕ)
    (ψ : ToomCycle (GRtimes D₁ n) (bcRtimes D₁ n)) (i : ℕ) : Bool :=
  decide (walkStep (GRtimes D₁ n) (bcRtimes D₁ n) ψ.vertices (2 * i) = .sd)

private lemma rtimes_sd_rank_lt {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (x : RtimesCycle D₁ n m) {j : ℕ} (hj : j < 4 * m)
    (hsd : rtimesSdPred D₁ n x.1 j = true) :
    prefixRank (rtimesSdPred D₁ n x.1) j < 2 * m := by
  obtain ⟨_, hSd, hLen, _⟩ := rtimes_len_and_counts D₁ hn x
  have hInj : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b h ↦ by dsimp at h; omega
  have hSub : ((Finset.range (4 * m)).filter (fun i ↦ rtimesSdPred D₁ n x.1 i = true)).map
      ⟨_, hInj⟩ ⊆ (Finset.range x.1.length).filter
        (fun k ↦ walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x.1.vertices k = .sd) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hiR, hiSd⟩ := Finset.mem_filter.mp hi
    have hiLt := Finset.mem_range.mp hiR
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp; omega),
      of_decide_eq_true hiSd⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_map, ← ToomCycle.stepCount_def, hSd] at hCard
  exact (prefixRank_lt_of_lt hj hsd).trans_le hCard

private def rtimesSdCode {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) (revBit : α → α → Bool) {m : ℕ} (x : RtimesCycle D₁ n m) :
    Fin (2 * m) → Bool :=
  rankBitTable (4 * m) (2 * m) (rtimesSdPred D₁ n x.1) fun j ↦
    have hV : 2 * j.1 + 1 < x.1.vertices.length := by
      have := (rtimes_len_and_counts D₁ hn x).2.2.2; omega
    revBit (x.1.vertices[2 * j.1]'(by omega)).1.1.1 (x.1.vertices[2 * j.1 + 1]'hV).1.1.1

private lemma rtimes_code_injective {α : Type*} (D₁ : DecisionGraph α) [IsDecisionGraph D₁]
    {n : ℕ} (hn : 1 ≤ n) (fwdBit revBit : α → α → Bool)
    (hfwd : ∀ {a b₁ b₂ : α}, D₁.graph.Adj a b₁ → D₁.graph.Adj a b₂ →
      fwdBit a b₁ = fwdBit a b₂ → b₁ = b₂)
    (hrev : ∀ {a b₁ b₂ : α}, D₁.graph.Adj b₁ a → D₁.graph.Adj b₂ a →
      revBit a b₁ = revBit a b₂ → b₁ = b₂)
    (m : ℕ) :
    Function.Injective (fun x : RtimesCycle D₁ n m ↦
      (rtimesPairCode D₁ hn fwdBit x, rtimesSdCode D₁ hn revBit x)) := by
  intro x₁ x₂ hCode
  obtain ⟨hPair, hSd⟩ := Prod.mk.inj hCode
  obtain ⟨_, _, hLen₁, hVLen₁⟩ := rtimes_len_and_counts D₁ hn x₁
  obtain ⟨_, _, hLen₂, hVLen₂⟩ := rtimes_len_and_counts D₁ hn x₂
  have hInd : ∀ (j : ℕ) (_ : j ≤ 4 * m) (r : ℕ) (_ : r ≤ 2 * j),
      x₁.1.vertices[r]'(by rw [hVLen₁]; omega) = x₂.1.vertices[r]'(by rw [hVLen₂]; omega) := by
    intro j
    induction j with
    | zero =>
      intro _ r hr; obtain rfl : r = 0 := by omega
      rw [x₁.1.isToomCycle.head_eq (by omega), x₂.1.isToomCycle.head_eq (by omega)]
    | succ j ih =>
      intro hjSucc
      have hj : j < 4 * m := by omega
      have hPrev := ih (by omega)
      have huEq : x₁.1.vertices[2 * j]'(by omega) = x₂.1.vertices[2 * j]'(by omega) :=
        hPrev (2 * j) le_rfl
      have hEvenStepEq : walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j) =
          walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₂.1.vertices (2 * j) := by
        rw [rtimes_even_step_eq D₁ hn x₁ hj, rtimes_even_step_eq D₁ hn x₂ hj]
        by_cases hj0 : j = 0
        · simp [hj0]
        · have hPrevStep := walkStep_congr_prefix (hVLen₁.trans hVLen₂.symm)
            (G := GRtimes D₁ n) (bc := bcRtimes D₁ n) (k := 2 * j - 1) (by omega)
            (hPrev (2 * j - 1) (by omega))
            (by simpa [show 2 * j - 1 + 1 = 2 * j by omega] using huEq)
          rw [hPrevStep, huEq]
      have hBit := congrFun hPair ⟨j, hj⟩
      dsimp only [rtimesPairCode] at hBit
      have hMidAndNext : x₁.1.vertices[2 * j + 1]'(by omega) =
            x₂.1.vertices[2 * j + 1]'(by omega) ∧
          x₁.1.vertices[2 * j + 2]'(by omega) = x₂.1.vertices[2 * j + 2]'(by omega) := by
        have hPair₁ : ((walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j) = .ru ∨
              walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j) = .lu) ∧
            walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j + 1) = .su) ∨
            (walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j) = .sd ∧
              (walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j + 1) = .rd ∨
                walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j + 1) = .ld)) := by
          rcases (toomCycle_rtimes_pair D₁ x₁.1 (j := j) (by omega)).2 with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | hSd
          · exact Or.inl ⟨Or.inl h1, h2⟩
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inr hSd
        rcases hPair₁ with ⟨hUp₁, hSu₁⟩ | ⟨hSd₁, hOdd₁⟩
        · have hvEq : x₁.1.vertices[2 * j + 1]'(by omega) =
              x₂.1.vertices[2 * j + 1]'(by omega) := by
            rcases hUp₁ with hRu₁ | hLu₁
            · have hRu₂ := hEvenStepEq.symm.trans hRu₁
              have he₁ := (toomCycle_rtimes_edge D₁ x₁.1 (k := 2 * j) (by omega)).2.2.1 hRu₁
              have he₂ := (toomCycle_rtimes_edge D₁ x₂.1 (k := 2 * j) (by omega)).2.2.1 hRu₂
              exact rtimes_leDepth_ext (by rw [he₁.1, he₂.1, huEq]) (by rw [he₁.2, he₂.2, huEq])
            · have hLu₂ := hEvenStepEq.symm.trans hLu₁
              have he₁ := (toomCycle_rtimes_edge D₁ x₁.1 (k := 2 * j) (by omega)).2.2.2.1 hLu₁
              have he₂ := (toomCycle_rtimes_edge D₁ x₂.1 (k := 2 * j) (by omega)).2.2.2.1 hLu₂
              exact rtimes_leDepth_ext (by rw [he₁.1, he₂.1, huEq]) (by rw [he₁.2, he₂.2, huEq])
          have hNotSd₁ : walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₁.1.vertices (2 * j) ≠ .sd := by
            rcases hUp₁ with h | h <;> simp [h]
          have hNotSd₂ : walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₂.1.vertices (2 * j) ≠ .sd :=
            hEvenStepEq ▸ hNotSd₁
          have hSu₂ :
              walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₂.1.vertices (2 * j + 1) = .su := by
            rcases (toomCycle_rtimes_pair D₁ x₂.1 (j := j) (by omega)).2 with
              ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> first | exact h2 | exact absurd h1 hNotSd₂
          simp only [hNotSd₁, hNotSd₂, ↓reduceIte] at hBit
          have hf₁ := (toomCycle_rtimes_edge D₁ x₁.1 (k := 2 * j + 1) (by omega)).1 hSu₁
          have hf₂ := (toomCycle_rtimes_edge D₁ x₂.1 (k := 2 * j + 1) (by omega)).1 hSu₂
          exact ⟨hvEq, rtimes_leDepth_ext (hfwd hf₁.1 (hvEq ▸ hf₂.1) (by simpa [hvEq] using hBit))
            (by rw [hf₁.2, hf₂.2, hvEq])⟩
        · have hSd₂ := hEvenStepEq.symm.trans hSd₁
          rw [hSd₁, hSd₂] at hBit; simp only [↓reduceIte, decide_eq_decide] at hBit
          have hRankEq : prefixRank (rtimesSdPred D₁ n x₁.1) j =
              prefixRank (rtimesSdPred D₁ n x₂.1) j :=
            prefixRank_congr fun i hi ↦ by
              have hStepEq := walkStep_congr_prefix (hVLen₁.trans hVLen₂.symm)
                (G := GRtimes D₁ n) (bc := bcRtimes D₁ n) (k := 2 * i) (by omega)
                (hPrev (2 * i) (by omega)) (hPrev (2 * i + 1) (by omega))
              simp only [rtimesSdPred, hStepEq]
          have hSd₁B : rtimesSdPred D₁ n x₁.1 j = true := decide_eq_true hSd₁
          have hSd₂B : rtimesSdPred D₁ n x₂.1 j = true := decide_eq_true hSd₂
          let r₁ : Fin (2 * m) := ⟨prefixRank (rtimesSdPred D₁ n x₁.1) j,
            rtimes_sd_rank_lt D₁ hn x₁ hj hSd₁B⟩
          let r₂ : Fin (2 * m) := ⟨prefixRank (rtimesSdPred D₁ n x₂.1) j,
            rtimes_sd_rank_lt D₁ hn x₂ hj hSd₂B⟩
          have hrEq : r₁ = r₂ := Fin.ext hRankEq
          have hSdBit := congrFun hSd r₁
          dsimp only [rtimesSdCode] at hSdBit
          rw [rankBitTable_apply ⟨j, hj⟩ hSd₁B (rtimes_sd_rank_lt D₁ hn x₁ hj hSd₁B), hrEq,
            rankBitTable_apply ⟨j, hj⟩ hSd₂B (rtimes_sd_rank_lt D₁ hn x₂ hj hSd₂B)] at hSdBit
          have he₁ := (toomCycle_rtimes_edge D₁ x₁.1 (k := 2 * j) (by omega)).2.1 hSd₁
          have he₂ := (toomCycle_rtimes_edge D₁ x₂.1 (k := 2 * j) (by omega)).2.1 hSd₂
          have hvEq : x₁.1.vertices[2 * j + 1]'(by omega) =
              x₂.1.vertices[2 * j + 1]'(by omega) :=
            rtimes_leDepth_ext (hrev he₁.1 (huEq ▸ he₂.1) (by simpa [huEq] using hSdBit))
              (by rw [he₁.2, he₂.2, huEq])
          have hOdd₂ : walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₂.1.vertices (2 * j + 1) = .rd ∨
              walkStep (GRtimes D₁ n) (bcRtimes D₁ n) x₂.1.vertices (2 * j + 1) = .ld := by
            rcases (toomCycle_rtimes_pair D₁ x₂.1 (j := j) (by omega)).2 with
              ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> first | exact h2 | (rw [hSd₂] at h1; cases h1)
          rcases hOdd₁ with hRd₁ | hLd₁
          · have hRd₂ := hBit.mp hRd₁
            have hf₁ := (toomCycle_rtimes_edge D₁ x₁.1 (k := 2 * j + 1) (by omega)).2.2.2.2.2 hRd₁
            have hf₂ := (toomCycle_rtimes_edge D₁ x₂.1 (k := 2 * j + 1) (by omega)).2.2.2.2.2 hRd₂
            exact ⟨hvEq, rtimes_leDepth_ext (by rw [hf₁.1, hf₂.1, hvEq])
              (gridStep_left_inj 1 (hf₁.2.symm.trans
                ((congrArg (fun v ↦ v.1.1.2) hvEq).trans hf₂.2)))⟩
          · have hLd₂ := hOdd₂.resolve_left (mt hBit.mpr (by simp [hLd₁]))
            have hf₁ := (toomCycle_rtimes_edge D₁ x₁.1 (k := 2 * j + 1) (by omega)).2.2.2.2.1 hLd₁
            have hf₂ := (toomCycle_rtimes_edge D₁ x₂.1 (k := 2 * j + 1) (by omega)).2.2.2.2.1 hLd₂
            exact ⟨hvEq, rtimes_leDepth_ext (by rw [hf₁.1, hf₂.1, hvEq])
              (gridStep_left_inj 0 (hf₁.2.symm.trans
                ((congrArg (fun v ↦ v.1.1.2) hvEq).trans hf₂.2)))⟩
      intro r hr
      rcases le_or_gt r (2 * j) with hLe | hGt
      · exact hPrev r hLe
      · rcases eq_or_ne r (2 * j + 1) with rfl | hNe
        · exact hMidAndNext.1
        · obtain rfl : r = 2 * j + 2 := by omega
          exact hMidAndNext.2
  have hLenEq := hVLen₁.trans hVLen₂.symm
  exact Subtype.ext (ToomCycle.ext (List.ext_getElem hLenEq fun r hr₁ _ ↦
    hInd (4 * m) le_rfl r (by rw [hVLen₁] at hr₁; omega)))

end RtimesEncoding

/-! ### Cardinality Bounds and Finiteness on the Four Game-Graphs -/

section MainCountingBounds

private lemma nat_card_fin_bool (k : ℕ) : Nat.card (Fin k → Bool) = 2 ^ k := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma nat_card_prod_fin_bool (a b : ℕ) :
    Nat.card ((Fin a → Bool) × (Fin b → Bool)) = 2 ^ (a + b) := by
  rw [Nat.card_prod, nat_card_fin_bool, nat_card_fin_bool, ← pow_add]

private lemma inj_gameAb {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Function.Injective (ltimesPairCode binTreeGraph hn binTreeFwdBit (m := m)) := fun _ _ hEq ↦
  ltimes_code_injective binTreeGraph hn binTreeFwdBit (fun _ _ ↦ false)
    binTreeFwdBit_inj (fun h₁ h₂ _ ↦ binTreeRev_inj h₁ h₂) m
    (Prod.ext hEq (by dsimp only [ltimesSdCode]; rw [rankBitTable_const_false,
      rankBitTable_const_false]))

private lemma inj_gameab {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Function.Injective (fun x : LtimesCycle gridGraph n m ↦
      (ltimesPairCode gridGraph hn gridFwdBit x, ltimesSdCode gridGraph hn gridRevBit x)) :=
  ltimes_code_injective gridGraph hn gridFwdBit gridRevBit gridFwdBit_inj gridRevBit_inj m

private lemma inj_gameAb' {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Function.Injective (rtimesPairCode binTreeGraph hn binTreeFwdBit (m := m)) := fun _ _ hEq ↦
  rtimes_code_injective binTreeGraph hn binTreeFwdBit (fun _ _ ↦ false)
    binTreeFwdBit_inj (fun h₁ h₂ _ ↦ binTreeRev_inj h₁ h₂) m
    (Prod.ext hEq (by dsimp only [rtimesSdCode]; rw [rankBitTable_const_false,
      rankBitTable_const_false]))

private lemma inj_gameab' {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Function.Injective (fun x : RtimesCycle gridGraph n m ↦
      (rtimesPairCode gridGraph hn gridFwdBit x, rtimesSdCode gridGraph hn gridRevBit x)) :=
  rtimes_code_injective gridGraph hn gridFwdBit gridRevBit gridFwdBit_inj gridRevBit_inj m

/-- Upper bound $M_m \le 2^{3m}$ on the number of Toom cycles with step-count parameter `m` in
`gameAb n` ($G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$). -/
theorem card_toomCycle_gameAb_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Nat.card {ψ : ToomCycle (gameAb n) (bobCoordLtimes binTreeGraph (2 * n)) //
      ψ.stepCount (gameAb n) (bobCoordLtimes binTreeGraph (2 * n)) .ru = m} ≤ 2 ^ (3 * m) := by
  rw [← nat_card_fin_bool (3 * m)]
  exact Nat.card_le_card_of_injective _ (inj_gameAb hn m)

/-- Upper bound $\le 2^{4m}$ on the number of Toom cycles with step-count parameter `m` in
`gameab n` ($G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2)$). -/
theorem card_toomCycle_gameab_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Nat.card {ψ : ToomCycle (gameab n) (bobCoordLtimes gridGraph (2 * n)) //
      ψ.stepCount (gameab n) (bobCoordLtimes gridGraph (2 * n)) .ru = m} ≤ 2 ^ (4 * m) := by
  rw [show 4 * m = 3 * m + m by omega, ← nat_card_prod_fin_bool (3 * m) m]
  exact Nat.card_le_card_of_injective _ (inj_gameab hn m)

/-- Upper bound $\le 2^{4m}$ on the number of Toom cycles with step-count parameter `m` in
`gameAb' n` ($G'_{2n}(\mathbb{T} \rtimes \mathbb{N}^2)$). -/
theorem card_toomCycle_gameAb'_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Nat.card {ψ : ToomCycle (gameAb' n) (bobCoordRtimes binTreeGraph (2 * n)) //
      ψ.stepCount (gameAb' n) (bobCoordRtimes binTreeGraph (2 * n)) .ru = m} ≤ 2 ^ (4 * m) := by
  rw [← nat_card_fin_bool (4 * m)]
  exact Nat.card_le_card_of_injective _ (inj_gameAb' hn m)

/-- Upper bound $\le 2^{6m}$ on the number of Toom cycles with step-count parameter `m` in
`gameab' n` ($G'_{2n}(\mathbb{N}^2 \rtimes \mathbb{N}^2)$). -/
theorem card_toomCycle_gameab'_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Nat.card {ψ : ToomCycle (gameab' n) (bobCoordRtimes gridGraph (2 * n)) //
      ψ.stepCount (gameab' n) (bobCoordRtimes gridGraph (2 * n)) .ru = m} ≤ 2 ^ (6 * m) := by
  rw [show 6 * m = 4 * m + 2 * m by omega, ← nat_card_prod_fin_bool (4 * m) (2 * m)]
  exact Nat.card_le_card_of_injective _ (inj_gameab' hn m)

private lemma finite_toomCycle_of_fiber_finite {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (bc : V → ℕ × ℕ)
    (hCard : ∀ ψ : ToomCycle G bc, (ψ.boundarySet G bc).card = ψ.stepCount G bc .ru + 1)
    (hFib : ∀ m : ℕ, Finite {ψ : ToomCycle G bc // ψ.stepCount G bc .ru = m}) :
    Finite (ToomCycle G bc) := by
  classical
  have := G.finite_boundary
  let _ := Fintype.ofFinite G.boundary
  have hLt : ∀ ψ : ToomCycle G bc, ψ.stepCount G bc .ru < Fintype.card G.boundary := fun ψ ↦ by
    have hLe := Finset.card_le_univ (ψ.boundarySet G bc); rw [hCard ψ] at hLe; omega
  have : ∀ m : Fin (Fintype.card G.boundary),
      Finite {ψ : ToomCycle G bc // ψ.stepCount G bc .ru = m.1} := fun m ↦ hFib m.1
  exact Finite.of_injective
    (fun ψ : ToomCycle G bc ↦
      (⟨⟨ψ.stepCount G bc .ru, hLt ψ⟩, ⟨ψ, rfl⟩⟩ :
        (m : Fin (Fintype.card G.boundary)) ×
          {ψ' : ToomCycle G bc // ψ'.stepCount G bc .ru = m.1}))
    fun _ _ h ↦ congrArg (fun p ↦ p.2.1) h

private lemma finite_toomCycle_zero_depth {α : Type*} (D : DecisionGraph α)
    [hD : IsDecisionGraph D] {G : GameGraph (D.LeDepth 0)}
    (hAdj : ∀ u w : D.LeDepth 0, G.graph.Adj u w → D.graph.Adj u.1 w.1)
    (bc : D.LeDepth 0 → ℕ × ℕ) : Finite (ToomCycle G bc) := by
  have : IsEmpty (ToomCycle G bc) := ⟨fun ψ ↦ by
    obtain ⟨w, hw⟩ := ψ.isToomCycle.root_interior
    have := hD.depth_adj (hAdj G.root w hw); have := w.2; omega⟩
  infer_instance

/-- The type of Toom cycles in `gameAb n` is finite for every `n`. -/
theorem finite_toomCycle_gameAb (n : ℕ) :
    Finite (ToomCycle (gameAb n) (bobCoordLtimes binTreeGraph (2 * n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact finite_toomCycle_zero_depth treeGrid (fun _ _ h ↦ h) _
  · refine finite_toomCycle_of_fiber_finite (gameAb n) _ (fun ψ ↦ ?_)
      (fun m ↦ Finite.of_injective _ (inj_gameAb hn m))
    obtain ⟨_, _, _, hEq, hCard⟩ := toomCycle_step_counts_gameAb hn ψ; rw [hCard, hEq .ru]

/-- The type of Toom cycles in `gameab n` is finite for every `n`. -/
theorem finite_toomCycle_gameab (n : ℕ) :
    Finite (ToomCycle (gameab n) (bobCoordLtimes gridGraph (2 * n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact finite_toomCycle_zero_depth gridGrid (fun _ _ h ↦ h) _
  · refine finite_toomCycle_of_fiber_finite (gameab n) _ (fun ψ ↦ ?_)
      (fun m ↦ Finite.of_injective _ (inj_gameab hn m))
    obtain ⟨_, _, _, hEq, hCard⟩ := toomCycle_step_counts_gameab hn ψ; rw [hCard, hEq .ru]

/-- The type of Toom cycles in `gameAb' n` is finite for every `n`. -/
theorem finite_toomCycle_gameAb' (n : ℕ) :
    Finite (ToomCycle (gameAb' n) (bobCoordRtimes binTreeGraph (2 * n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact finite_toomCycle_zero_depth treeGridR (fun _ _ h ↦ h) _
  · refine finite_toomCycle_of_fiber_finite (gameAb' n) _ (fun ψ ↦ ?_)
      (fun m ↦ Finite.of_injective _ (inj_gameAb' hn m))
    obtain ⟨_, _, hRu, _, _, _, _, _, hCard⟩ := toomCycle_step_counts_rtimes binTreeGraph hn ψ
    exact hCard.trans (congrArg (· + 1) hRu.symm)

/-- The type of Toom cycles in `gameab' n` is finite for every `n`. -/
theorem finite_toomCycle_gameab' (n : ℕ) :
    Finite (ToomCycle (gameab' n) (bobCoordRtimes gridGraph (2 * n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact finite_toomCycle_zero_depth gridGridR (fun _ _ h ↦ h) _
  · refine finite_toomCycle_of_fiber_finite (gameab' n) _ (fun ψ ↦ ?_)
      (fun m ↦ Finite.of_injective _ (inj_gameab' hn m))
    obtain ⟨_, _, hRu, _, _, _, _, _, hCard⟩ := toomCycle_step_counts_rtimes gridGraph hn ψ
    exact hCard.trans (congrArg (· + 1) hRu.symm)

end MainCountingBounds

end Papers.arxiv_2409_02660
