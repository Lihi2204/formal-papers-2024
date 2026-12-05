module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, G. Gkyzis, A. Karakoulakis,
   A. Kyprianidis, "A Game Theoretic Analysis of the Three-Gambler Ruin Game", arXiv:2406.07878
   (v1), https://arxiv.org/abs/2406.07878v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Order.MonotoneConvergence
public import PaperLib.Probability.MarkovGame.Basic

/-!
# Three-Gambler Ruin Game Setup

Formalization of Section 2 of *A Game Theoretic Analysis of the Three-Gambler Ruin Game*:
game parameters $\Gamma_3(\mathbf{p}, K)$, state space $S$ and its terminal, interior, and boundary
subsets with exact cardinalities, game histories, admissible/deterministic/stationary/pure
stationary strategies, the stationary transition matrix $\Pi(\mathbf{x})$, and finite- and
infinite-horizon expected payoffs $Q_n(\mathbf{s}_0, \sigma)$.

## References
* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis,
  *A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`), Section 2.
-/

public section

namespace Papers.arxiv_2406_07878

open Filter
open scoped Topology

/-! ### Game Parameters and Pairwise Win Probabilities -/

/-- Parameters $\mathbf{p} = (p_1, p_2, p_3) \in (0, 1)^3$ and total capital $K \ge 3$ of the
three-gambler ruin game $\Gamma_3(\mathbf{p}, K)$. -/
structure GameParams where
  /-- Pairwise win probability of player 1 against player 2. -/
  p₁ : ℝ
  /-- Pairwise win probability of player 2 against player 3. -/
  p₂ : ℝ
  /-- Pairwise win probability of player 3 against player 1. -/
  p₃ : ℝ
  /-- Condition $p_1 \in (0, 1)$. -/
  hp₁ : p₁ ∈ Set.Ioo 0 1
  /-- Condition $p_2 \in (0, 1)$. -/
  hp₂ : p₂ ∈ Set.Ioo 0 1
  /-- Condition $p_3 \in (0, 1)$. -/
  hp₃ : p₃ ∈ Set.Ioo 0 1
  /-- Total conserved capital $K$. -/
  K : ℕ
  /-- Condition $K \ge 3$. -/
  hK : 3 ≤ K

/-- Indexed vector of pairwise win probabilities $(p_1, p_2, p_3)$ on `Fin 3`. -/
def GameParams.p (G : GameParams) : Fin 3 → ℝ
  | ⟨0, _⟩ => G.p₁
  | ⟨1, _⟩ => G.p₂
  | ⟨2, _⟩ => G.p₃

lemma GameParams.p_def (G : GameParams) :
    G.p = fun n : Fin 3 ↦ match n with
      | ⟨0, _⟩ => G.p₁
      | ⟨1, _⟩ => G.p₂
      | ⟨2, _⟩ => G.p₃ := by
  unfold GameParams.p
  rfl

@[simp]
lemma GameParams.p_zero (G : GameParams) : G.p 0 = G.p₁ := by
  unfold GameParams.p
  rfl

@[simp]
lemma GameParams.p_one (G : GameParams) : G.p 1 = G.p₂ := by
  unfold GameParams.p
  rfl

@[simp]
lemma GameParams.p_two (G : GameParams) : G.p 2 = G.p₃ := by
  unfold GameParams.p
  rfl

lemma GameParams.p_mem_Ioo (G : GameParams) (n : Fin 3) : G.p n ∈ Set.Ioo 0 1 := by
  fin_cases n <;> simp [G.hp₁, G.hp₂, G.hp₃]

/-- Pairwise win probability $p_{mn}$ that player $m$ wins one unit from player $n$ when matched
($p_{12} = p_1$, $p_{23} = p_2$, $p_{31} = p_3$, $p_{nm} = 1 - p_{mn}$ for $m \ne n$, and
$p_{mm} = 0$). -/
def pairWinProb (G : GameParams) (m n : Fin 3) : ℝ :=
  if n = m + 1 then G.p m
  else if m = n + 1 then 1 - G.p n
  else 0

lemma pairWinProb_def (G : GameParams) :
    pairWinProb G = fun m n ↦
      if n = m + 1 then G.p m else if m = n + 1 then 1 - G.p n else 0 := by
  unfold pairWinProb
  rfl

@[simp]
lemma pairWinProb_self (G : GameParams) (m : Fin 3) : pairWinProb G m m = 0 := by
  simp [pairWinProb]

@[simp]
lemma pairWinProb_zero_one (G : GameParams) : pairWinProb G 0 1 = G.p₁ := by
  simp [pairWinProb]

@[simp]
lemma pairWinProb_one_zero (G : GameParams) : pairWinProb G 1 0 = 1 - G.p₁ := by
  simp [pairWinProb]

@[simp]
lemma pairWinProb_one_two (G : GameParams) : pairWinProb G 1 2 = G.p₂ := by
  simp [pairWinProb]

@[simp]
lemma pairWinProb_two_one (G : GameParams) : pairWinProb G 2 1 = 1 - G.p₂ := by
  simp [pairWinProb]

@[simp]
lemma pairWinProb_two_zero (G : GameParams) : pairWinProb G 2 0 = G.p₃ := by
  simp [pairWinProb]

@[simp]
lemma pairWinProb_zero_two (G : GameParams) : pairWinProb G 0 2 = 1 - G.p₃ := by
  simp [pairWinProb]

lemma pairWinProb_add_symm (G : GameParams) {m n : Fin 3} (hmn : m ≠ n) :
    pairWinProb G m n + pairWinProb G n m = 1 := by
  fin_cases m <;> fin_cases n <;> simp_all

lemma pairWinProb_mem_Icc (G : GameParams) (m n : Fin 3) :
    pairWinProb G m n ∈ Set.Icc 0 1 := by
  rw [pairWinProb_def]
  dsimp only
  split_ifs
  · exact Set.Ioo_subset_Icc_self (G.p_mem_Ioo m)
  · constructor <;> linarith [(G.p_mem_Ioo n).1, (G.p_mem_Ioo n).2]
  · simp

lemma pairWinProb_nonneg (G : GameParams) (m n : Fin 3) : 0 ≤ pairWinProb G m n :=
  (pairWinProb_mem_Icc G m n).1

lemma pairWinProb_le_one (G : GameParams) (m n : Fin 3) : pairWinProb G m n ≤ 1 :=
  (pairWinProb_mem_Icc G m n).2

lemma pairWinProb_pos (G : GameParams) {m n : Fin 3} (hmn : m ≠ n) :
    0 < pairWinProb G m n := by
  rw [pairWinProb_def]
  dsimp only
  split_ifs with h1 h2
  · exact (G.p_mem_Ioo m).1
  · linarith [(G.p_mem_Ioo n).2]
  · exfalso
    fin_cases m <;> fin_cases n <;> simp_all

lemma pairWinProb_lt_one (G : GameParams) (m n : Fin 3) : pairWinProb G m n < 1 := by
  by_cases hmn : m = n
  · subst hmn
    simp
  · linarith [pairWinProb_add_symm G hmn, pairWinProb_pos G (Ne.symm hmn)]

lemma pairWinProb_mem_Ioo (G : GameParams) {m n : Fin 3} (hmn : m ≠ n) :
    pairWinProb G m n ∈ Set.Ioo 0 1 :=
  ⟨pairWinProb_pos G hmn, pairWinProb_lt_one G m n⟩

/-! ### State Space and Cardinalities -/

/-- State space $S = \{(s_1, s_2, s_3) \in \mathbb{N}^3 : s_1 + s_2 + s_3 = K\}$. -/
abbrev State (K : ℕ) := {s : ℕ × ℕ × ℕ // s.1 + s.2.1 + s.2.2 = K}

/-- Coordinate equivalence between `State K` and the triangular index set
$\Sigma_{i=0}^K \{0, \dots, K - i\}$. -/
def stateEquivSigma (K : ℕ) : State K ≃ Σ i : Fin (K + 1), Fin (K + 1 - i.1) where
  toFun s := ⟨⟨s.1.1, by have := s.2; omega⟩,
    ⟨s.1.2.1, by have := s.2; dsimp only; omega⟩⟩
  invFun p := ⟨(p.1.1, p.2.1, K - p.1.1 - p.2.1), by
    have h1 := p.1.2
    have h2 := p.2.2
    dsimp only
    omega⟩
  left_inv s := by
    apply Subtype.ext
    have hs := s.2
    ext <;> dsimp only
    omega
  right_inv p := by
    ext <;> simp

/-- Scoped `Fintype` instance on the simplex state space `State K`. -/
scoped instance instFintypeState (K : ℕ) : Fintype (State K) :=
  Fintype.ofEquiv _ (stateEquivSigma K).symm

private lemma two_mul_sum_fin_sub (K : ℕ) :
    2 * ∑ i : Fin (K + 1), (K + 1 - i.1) = (K + 1) * (K + 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, tsub_zero, Fin.val_succ, Nat.add_sub_add_right]
    linarith

/-- Total number of states $|S| = \frac{(K + 1)(K + 2)}{2}$. -/
theorem card_state (K : ℕ) : Fintype.card (State K) = (K + 1) * (K + 2) / 2 := by
  rw [Fintype.card_congr (stateEquivSigma K), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := two_mul_sum_fin_sub K
  omega

/-- Capital $s_n$ of player $n \in \{0, 1, 2\}$ in state $\mathbf{s} = (s_1, s_2, s_3)$. -/
def cap {K : ℕ} (s : State K) : Fin 3 → ℕ
  | ⟨0, _⟩ => s.1.1
  | ⟨1, _⟩ => s.1.2.1
  | ⟨2, _⟩ => s.1.2.2

lemma cap_def {K : ℕ} (s : State K) :
    cap s = fun n : Fin 3 ↦ match n with
      | ⟨0, _⟩ => s.1.1
      | ⟨1, _⟩ => s.1.2.1
      | ⟨2, _⟩ => s.1.2.2 := by
  unfold cap
  rfl

@[simp] lemma cap_zero {K : ℕ} (s : State K) : cap s 0 = s.1.1 := by unfold cap; rfl

@[simp] lemma cap_one {K : ℕ} (s : State K) : cap s 1 = s.1.2.1 := by unfold cap; rfl

@[simp] lemma cap_two {K : ℕ} (s : State K) : cap s 2 = s.1.2.2 := by unfold cap; rfl

lemma sum_cap_eq {K : ℕ} (s : State K) : ∑ n : Fin 3, cap s n = K := by
  rw [Fin.sum_univ_three]
  exact s.2

lemma cap_le {K : ℕ} (s : State K) (n : Fin 3) : cap s n ≤ K := by
  have h := s.2
  fin_cases n <;> dsimp only [cap] <;> omega

/-- Terminal state in which player $n$ holds all capital $K$ and the other players hold $0$. -/
def terminalState (K : ℕ) : Fin 3 → State K
  | ⟨0, _⟩ => ⟨(K, 0, 0), by dsimp only; omega⟩
  | ⟨1, _⟩ => ⟨(0, K, 0), by dsimp only; omega⟩
  | ⟨2, _⟩ => ⟨(0, 0, K), by dsimp only; omega⟩

lemma terminalState_def (K : ℕ) :
    terminalState K = fun n : Fin 3 ↦ match n with
      | ⟨0, _⟩ => ⟨(K, 0, 0), by dsimp only; omega⟩
      | ⟨1, _⟩ => ⟨(0, K, 0), by dsimp only; omega⟩
      | ⟨2, _⟩ => ⟨(0, 0, K), by dsimp only; omega⟩ := by
  unfold terminalState
  rfl

@[simp]
lemma terminalState_zero (K : ℕ) : terminalState K 0 = ⟨(K, 0, 0), by dsimp only; omega⟩ := by
  unfold terminalState
  rfl

@[simp]
lemma terminalState_one (K : ℕ) : terminalState K 1 = ⟨(0, K, 0), by dsimp only; omega⟩ := by
  unfold terminalState
  rfl

@[simp]
lemma terminalState_two (K : ℕ) : terminalState K 2 = ⟨(0, 0, K), by dsimp only; omega⟩ := by
  unfold terminalState
  rfl

@[simp]
lemma cap_terminalState_self (K : ℕ) (n : Fin 3) : cap (terminalState K n) n = K := by
  fin_cases n <;> rfl

lemma cap_terminalState_of_ne (K : ℕ) {m n : Fin 3} (hmn : m ≠ n) :
    cap (terminalState K n) m = 0 := by
  fin_cases m <;> fin_cases n <;> simp_all

lemma terminalState_injective {K : ℕ} (hK : 0 < K) : Function.Injective (terminalState K) := by
  intro m n h
  have h0 := congrArg (fun s : State K ↦ cap s 0) h
  have h1 := congrArg (fun s : State K ↦ cap s 1) h
  have h2 := congrArg (fun s : State K ↦ cap s 2) h
  fin_cases m <;> fin_cases n <;> simp at h0 h1 h2 <;> omega

/-- Set of terminal states $S_\tau = \{(K,0,0), (0,K,0), (0,0,K)\}$. -/
def terminalSet (K : ℕ) : Finset (State K) :=
  Finset.univ.image (terminalState K)

lemma mem_terminalSet_iff {K : ℕ} (s : State K) :
    s ∈ terminalSet K ↔ ∃ n : Fin 3, s = terminalState K n := by
  simp [terminalSet, eq_comm]

@[simp]
lemma terminalState_mem_terminalSet (K : ℕ) (n : Fin 3) :
    terminalState K n ∈ terminalSet K :=
  Finset.mem_image_of_mem _ (Finset.mem_univ n)

lemma mem_terminalSet_iff_cap_eq {K : ℕ} (s : State K) :
    s ∈ terminalSet K ↔ ∃ n : Fin 3, cap s n = K := by
  rw [mem_terminalSet_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, cap_terminalState_self K n⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, Subtype.ext ?_⟩
    have hsum := s.2
    fin_cases n <;> simp at hn <;> ext <;> simp <;> omega

/-- Predicate characterizing interior states $S_i = \{\mathbf{s} \in S : s_1, s_2, s_3 > 0\}$. -/
def IsInterior {K : ℕ} (s : State K) : Prop :=
  0 < s.1.1 ∧ 0 < s.1.2.1 ∧ 0 < s.1.2.2

lemma isInterior_def {K : ℕ} (s : State K) :
    IsInterior s = (0 < s.1.1 ∧ 0 < s.1.2.1 ∧ 0 < s.1.2.2) := by
  unfold IsInterior
  rfl

instance instDecidablePredIsInterior (K : ℕ) : DecidablePred (@IsInterior K) :=
  fun s ↦ inferInstanceAs (Decidable (0 < s.1.1 ∧ 0 < s.1.2.1 ∧ 0 < s.1.2.2))

lemma isInterior_iff_forall_cap_pos {K : ℕ} (s : State K) :
    IsInterior s ↔ ∀ n : Fin 3, 0 < cap s n := by
  rw [isInterior_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

lemma not_mem_terminalSet_of_isInterior {K : ℕ} (_hK : 3 ≤ K) {s : State K} (hs : IsInterior s) :
    s ∉ terminalSet K := by
  rw [mem_terminalSet_iff]
  rintro ⟨n, rfl⟩
  rw [isInterior_def] at hs
  fin_cases n <;> simp at hs

/-- Set of interior states $S_i$. -/
def interiorSet (K : ℕ) : Finset (State K) :=
  Finset.univ.filter IsInterior

@[simp]
lemma mem_interiorSet_iff {K : ℕ} (s : State K) : s ∈ interiorSet K ↔ IsInterior s := by
  simp [interiorSet]

/-- Set of boundary states $S_b = S \setminus S_i$. -/
def boundarySet (K : ℕ) : Finset (State K) :=
  Finset.univ \ interiorSet K

@[simp]
lemma mem_boundarySet_iff {K : ℕ} (s : State K) : s ∈ boundarySet K ↔ ¬ IsInterior s := by
  simp [boundarySet]

lemma terminalSet_subset_boundarySet {K : ℕ} (hK : 3 ≤ K) : terminalSet K ⊆ boundarySet K := by
  intro s hs
  rw [mem_boundarySet_iff]
  intro hi
  exact not_mem_terminalSet_of_isInterior hK hi hs

/-- Bijection between interior states of total capital $K \ge 3$ and all states of total
capital $K - 3$ via $(s_1, s_2, s_3) \mapsto (s_1 - 1, s_2 - 1, s_3 - 1)$. -/
def interiorEquivStateSubThree {K : ℕ} (hK : 3 ≤ K) :
    {s : State K // IsInterior s} ≃ State (K - 3) where
  toFun s := ⟨(s.1.1.1 - 1, s.1.1.2.1 - 1, s.1.1.2.2 - 1), by
    have hs := s.1.2
    have hi := s.2
    rw [isInterior_def] at hi
    dsimp only
    omega⟩
  invFun t := ⟨⟨(t.1.1 + 1, t.1.2.1 + 1, t.1.2.2 + 1), by
    have ht := t.2
    dsimp only
    omega⟩, by
    rw [isInterior_def]
    dsimp only
    omega⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    have hi := s.2
    rw [isInterior_def] at hi
    ext <;> dsimp only <;> omega
  right_inv t := by
    apply Subtype.ext
    ext <;> simp

/-- Number of interior states $|S_i| = \frac{(K - 1)(K - 2)}{2}$ for $K \ge 3$. -/
theorem card_interiorSet {K : ℕ} (hK : 3 ≤ K) :
    (interiorSet K).card = (K - 1) * (K - 2) / 2 := by
  rw [interiorSet, ← Fintype.card_subtype]
  rw [Fintype.card_congr (interiorEquivStateSubThree hK), card_state]
  have h1 : K - 3 + 1 = K - 2 := by omega
  have h2 : K - 3 + 2 = K - 1 := by omega
  rw [h1, h2, Nat.mul_comm]

/-- Number of boundary states $|S_b| = 3K$ for $K \ge 3$. -/
theorem card_boundarySet {K : ℕ} (hK : 3 ≤ K) : (boundarySet K).card = 3 * K := by
  rw [boundarySet, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_state,
    card_interiorSet hK]
  have he1 : 2 ∣ (K + 1) * (K + 2) := by
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m + 1, by ring⟩ _
    · exact dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ _
  have he2 : 2 ∣ (K - 1) * (K - 2) := by
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m - 1, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
  have h1 : 2 * ((K + 1) * (K + 2) / 2) = (K + 1) * (K + 2) := Nat.mul_div_cancel' he1
  have h2 : 2 * ((K - 1) * (K - 2) / 2) = (K - 1) * (K - 2) := Nat.mul_div_cancel' he2
  have hle : (K - 1) * (K - 2) / 2 ≤ (K + 1) * (K + 2) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  zify [hK, show 1 ≤ K by omega, show 2 ≤ K by omega, hle] at h1 h2 ⊢
  linarith

/-! ### Game Histories and Terminal Payoffs -/

/-- A game history $\mathbf{h}(t) = \mathbf{s}(0)\mathbf{s}(1)\dots\mathbf{s}(t)$ starting at
`init` with subsequent transitions `steps`. -/
structure History (K : ℕ) where
  /-- Initial state $\mathbf{s}(0)$. -/
  init : State K
  /-- Sequence of subsequent states $[\mathbf{s}(1), \dots, \mathbf{s}(t)]$. -/
  steps : List (State K)
  deriving DecidableEq

/-- Last state $\mathbf{s}(t)$ of history $\mathbf{h}(t)$. -/
def History.lastState {K : ℕ} (h : History K) : State K :=
  h.steps.getLastD h.init

lemma History.lastState_def {K : ℕ} (h : History K) :
    h.lastState = h.steps.getLastD h.init := by
  unfold History.lastState
  rfl

@[simp]
lemma History.lastState_nil {K : ℕ} (s₀ : State K) :
    (⟨s₀, []⟩ : History K).lastState = s₀ := by
  unfold History.lastState
  rfl

@[simp]
lemma History.lastState_append_singleton {K : ℕ} (h : History K) (s' : State K) :
    (⟨h.init, h.steps ++ [s']⟩ : History K).lastState = s' := by
  simp [History.lastState]

/-- A history is *terminal* iff its final state belongs to $S_\tau$. -/
def IsTerminalHistory {K : ℕ} (h : History K) : Prop :=
  h.lastState ∈ terminalSet K

lemma isTerminalHistory_def {K : ℕ} (h : History K) :
    IsTerminalHistory h = (h.lastState ∈ terminalSet K) := by
  unfold IsTerminalHistory
  rfl

instance instDecidablePredIsTerminalHistory (K : ℕ) : DecidablePred (@IsTerminalHistory K) :=
  fun h ↦ inferInstanceAs (Decidable (h.lastState ∈ terminalSet K))

/-- Terminal payoff $\mathsf{Q}_n(\mathbf{h})$ to player $n$ ($1$ iff $\mathbf{s}(t)$ is player
$n$'s winning terminal state, and $0$ otherwise). -/
def rawPayoff {K : ℕ} (n : Fin 3) (h : History K) : ℝ :=
  if h.lastState = terminalState K n then 1 else 0

lemma rawPayoff_def {K : ℕ} (n : Fin 3) (h : History K) :
    rawPayoff n h = if h.lastState = terminalState K n then 1 else 0 := by
  unfold rawPayoff
  rfl

lemma rawPayoff_nonneg {K : ℕ} (n : Fin 3) (h : History K) : 0 ≤ rawPayoff n h := by
  rw [rawPayoff_def]
  split_ifs <;> norm_num

lemma rawPayoff_le_one {K : ℕ} (n : Fin 3) (h : History K) : rawPayoff n h ≤ 1 := by
  rw [rawPayoff_def]
  split_ifs <;> norm_num

lemma rawPayoff_eq_zero_of_not_isTerminalHistory {K : ℕ} (n : Fin 3) {h : History K}
    (hh : ¬ IsTerminalHistory h) : rawPayoff n h = 0 := by
  rw [rawPayoff_def, ite_eq_right_iff]
  intro heq
  rw [isTerminalHistory_def, heq] at hh
  exact absurd (terminalState_mem_terminalSet K n) hh

/-! ### Admissible, Deterministic, Stationary, and Pure Stationary Strategies -/

/-- Admissible history-dependent strategy profile $\sigma = (\sigma_1, \sigma_2, \sigma_3)$ for
$\Gamma_3(\mathbf{p}, K)$, where `prob n h m` is the probability that player $n$ selects
opponent $m$ after history `h`. -/
structure StrategyProfile (K : ℕ) where
  /-- Action probability `prob n h m` that player $n$ selects player $m$ given history `h`. -/
  prob : Fin 3 → History K → Fin 3 → ℝ
  /-- Action probabilities are nonnegative. -/
  nonneg : ∀ n h m, 0 ≤ prob n h m
  /-- A player never selects themselves ($x_{nn} = 0$). -/
  self_zero : ∀ n h, prob n h n = 0
  /-- A player assigns zero probability to selecting a ruined player ($s_m(t) = 0$). -/
  zero_cap_zero : ∀ n h m, cap h.lastState m = 0 → prob n h m = 0
  /-- On nonterminal states where player $n$ has positive capital, probabilities sum to $1$;
  otherwise $\sigma_n(\mathbf{h}) = (0, 0, 0)$. -/
  sum_or_zero : ∀ n h,
    if h.lastState ∉ terminalSet K ∧ 0 < cap h.lastState n then
      ∑ m : Fin 3, prob n h m = 1
    else
      ∀ m : Fin 3, prob n h m = 0

lemma StrategyProfile.sum_eq_one {K : ℕ} (σ : StrategyProfile K) (n : Fin 3) (h : History K)
    (ht : h.lastState ∉ terminalSet K) (hn : 0 < cap h.lastState n) :
    ∑ m : Fin 3, σ.prob n h m = 1 := by
  have h0 := σ.sum_or_zero n h
  split_ifs at h0 with h'
  · exact h0
  · exact absurd ⟨ht, hn⟩ h'

lemma StrategyProfile.eq_zero_of_terminal {K : ℕ} (σ : StrategyProfile K) (n : Fin 3)
    (h : History K) (ht : h.lastState ∈ terminalSet K) (m : Fin 3) :
    σ.prob n h m = 0 := by
  have h0 := σ.sum_or_zero n h
  split_ifs at h0 with h'
  · exact absurd ht h'.1
  · exact h0 m

lemma StrategyProfile.eq_zero_of_cap_eq_zero {K : ℕ} (σ : StrategyProfile K) (n : Fin 3)
    (h : History K) (hn : cap h.lastState n = 0) (m : Fin 3) :
    σ.prob n h m = 0 := by
  have h0 := σ.sum_or_zero n h
  split_ifs at h0 with h'
  · exfalso; have := h'.2; omega
  · exact h0 m

lemma StrategyProfile.prob_le_one {K : ℕ} (σ : StrategyProfile K) (n : Fin 3) (h : History K)
    (m : Fin 3) : σ.prob n h m ≤ 1 := by
  by_cases hact : h.lastState ∉ terminalSet K ∧ 0 < cap h.lastState n
  · calc σ.prob n h m ≤ ∑ j : Fin 3, σ.prob n h j :=
          Finset.single_le_sum (fun j _ ↦ σ.nonneg n h j) (Finset.mem_univ m)
      _ = 1 := σ.sum_eq_one n h hact.1 hact.2
  · have h0 := σ.sum_or_zero n h
    split_ifs at h0
    rw [h0 m]
    norm_num

/-- A strategy profile $\sigma$ is *deterministic* if every action probability takes values in
$\{0, 1\}$. -/
def IsDeterministicStrategy {K : ℕ} (σ : StrategyProfile K) : Prop :=
  ∀ n h m, σ.prob n h m = 0 ∨ σ.prob n h m = 1

lemma isDeterministicStrategy_def {K : ℕ} (σ : StrategyProfile K) :
    IsDeterministicStrategy σ = ∀ n h m, σ.prob n h m = 0 ∨ σ.prob n h m = 1 := by
  unfold IsDeterministicStrategy
  rfl

/-- Stationary strategy profile $\mathbf{x} = (x_1, x_2, x_3)$ parameterized on interior states
$S_i$: at $\mathbf{s} \in S_i$, $x_1(\mathbf{s}) = x_{12}(\mathbf{s})$,
$x_2(\mathbf{s}) = x_{23}(\mathbf{s})$, and $x_3(\mathbf{s}) = x_{31}(\mathbf{s})$. -/
@[ext]
structure StationaryProfile (K : ℕ) where
  /-- Probability $x_1(\mathbf{s}) = x_{12}(\mathbf{s})$ that player 1 selects player 2. -/
  x₁ : {s : State K // IsInterior s} → ℝ
  /-- Probability $x_2(\mathbf{s}) = x_{23}(\mathbf{s})$ that player 2 selects player 3. -/
  x₂ : {s : State K // IsInterior s} → ℝ
  /-- Probability $x_3(\mathbf{s}) = x_{31}(\mathbf{s})$ that player 3 selects player 1. -/
  x₃ : {s : State K // IsInterior s} → ℝ
  /-- Bound $x_1(\mathbf{s}) \in [0, 1]$ for every interior state $\mathbf{s}$. -/
  hx₁ : ∀ s, x₁ s ∈ Set.Icc 0 1
  /-- Bound $x_2(\mathbf{s}) \in [0, 1]$ for every interior state $\mathbf{s}$. -/
  hx₂ : ∀ s, x₂ s ∈ Set.Icc 0 1
  /-- Bound $x_3(\mathbf{s}) \in [0, 1]$ for every interior state $\mathbf{s}$. -/
  hx₃ : ∀ s, x₃ s ∈ Set.Icc 0 1

/-- Player-indexed coordinate $(x_1, x_2, x_3)$ of a stationary strategy profile. -/
def StationaryProfile.coord {K : ℕ} (x : StationaryProfile K) :
    Fin 3 → {s : State K // IsInterior s} → ℝ
  | ⟨0, _⟩ => x.x₁
  | ⟨1, _⟩ => x.x₂
  | ⟨2, _⟩ => x.x₃

lemma StationaryProfile.coord_def {K : ℕ} (x : StationaryProfile K) :
    x.coord = fun n : Fin 3 ↦ match n with
      | ⟨0, _⟩ => x.x₁
      | ⟨1, _⟩ => x.x₂
      | ⟨2, _⟩ => x.x₃ := by
  unfold StationaryProfile.coord
  rfl

@[simp]
lemma StationaryProfile.coord_zero {K : ℕ} (x : StationaryProfile K) : x.coord 0 = x.x₁ := by
  unfold StationaryProfile.coord
  rfl

@[simp]
lemma StationaryProfile.coord_one {K : ℕ} (x : StationaryProfile K) : x.coord 1 = x.x₂ := by
  unfold StationaryProfile.coord
  rfl

@[simp]
lemma StationaryProfile.coord_two {K : ℕ} (x : StationaryProfile K) : x.coord 2 = x.x₃ := by
  unfold StationaryProfile.coord
  rfl

lemma StationaryProfile.coord_mem_Icc {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (s : {s : State K // IsInterior s}) : x.coord n s ∈ Set.Icc 0 1 := by
  fin_cases n <;> simp [x.hx₁, x.hx₂, x.hx₃]

/-- Unilateral deviation $\mathbf{x}_{-n}, y_n$ replacing player $n$'s stationary strategy with
`y`. -/
def StationaryProfile.update {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    StationaryProfile K :=
  match n with
  | ⟨0, _⟩ => ⟨y, x.x₂, x.x₃, hy, x.hx₂, x.hx₃⟩
  | ⟨1, _⟩ => ⟨x.x₁, y, x.x₃, x.hx₁, hy, x.hx₃⟩
  | ⟨2, _⟩ => ⟨x.x₁, x.x₂, y, x.hx₁, x.hx₂, hy⟩

lemma StationaryProfile.update_def {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    x.update n y hy = match n with
      | ⟨0, _⟩ => ⟨y, x.x₂, x.x₃, hy, x.hx₂, x.hx₃⟩
      | ⟨1, _⟩ => ⟨x.x₁, y, x.x₃, x.hx₁, hy, x.hx₃⟩
      | ⟨2, _⟩ => ⟨x.x₁, x.x₂, y, x.hx₁, x.hx₂, hy⟩ := by
  unfold StationaryProfile.update
  rfl

@[simp]
lemma StationaryProfile.update_zero {K : ℕ} (x : StationaryProfile K)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    x.update 0 y hy = ⟨y, x.x₂, x.x₃, hy, x.hx₂, x.hx₃⟩ := by
  unfold StationaryProfile.update
  rfl

@[simp]
lemma StationaryProfile.update_one {K : ℕ} (x : StationaryProfile K)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    x.update 1 y hy = ⟨x.x₁, y, x.x₃, x.hx₁, hy, x.hx₃⟩ := by
  unfold StationaryProfile.update
  rfl

@[simp]
lemma StationaryProfile.update_two {K : ℕ} (x : StationaryProfile K)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    x.update 2 y hy = ⟨x.x₁, x.x₂, y, x.hx₁, x.hx₂, hy⟩ := by
  unfold StationaryProfile.update
  rfl

@[simp]
lemma StationaryProfile.coord_update_self {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    (x.update n y hy).coord n = y := by
  fin_cases n <;> rfl

lemma StationaryProfile.coord_update_of_ne {K : ℕ} (x : StationaryProfile K) {m n : Fin 3}
    (hmn : m ≠ n) (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    (x.update n y hy).coord m = x.coord m := by
  fin_cases m <;> fin_cases n <;> simp_all

/-- State-dependent action probabilities induced by a stationary strategy profile $\mathbf{x}$. -/
def stationaryStateProb {K : ℕ} (x : StationaryProfile K) (n : Fin 3) (s : State K)
    (m : Fin 3) : ℝ :=
  if s ∉ terminalSet K ∧ 0 < cap s n then
    if hs : IsInterior s then
      if m = n + 1 then x.coord n ⟨s, hs⟩
      else if n = m + 1 then 1 - x.coord n ⟨s, hs⟩
      else 0
    else
      if m ≠ n ∧ 0 < cap s m then 1 else 0
  else 0

private lemma stationaryStateProb_nonneg {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (s : State K) (m : Fin 3) : 0 ≤ stationaryStateProb x n s m := by
  unfold stationaryStateProb
  by_cases hact : s ∉ terminalSet K ∧ 0 < cap s n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hact h)]
    by_cases hs : IsInterior s
    · rw [dite_eq_left hs]
      split_ifs
      · exact (x.coord_mem_Icc n ⟨s, hs⟩).1
      · linarith [(x.coord_mem_Icc n ⟨s, hs⟩).2]
      · exact le_rfl
    · rw [dite_eq_right hs]
      split_ifs <;> norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hact)]

private lemma stationaryStateProb_self_zero {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (s : State K) : stationaryStateProb x n s n = 0 := by
  unfold stationaryStateProb
  by_cases hact : s ∉ terminalSet K ∧ 0 < cap s n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hact h)]
    by_cases hs : IsInterior s
    · rw [dite_eq_left hs]
      fin_cases n <;> simp
    · rw [dite_eq_right hs]
      simp
  · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hact)

private lemma stationaryStateProb_zero_cap_zero {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (s : State K) (m : Fin 3) (hm : cap s m = 0) : stationaryStateProb x n s m = 0 := by
  unfold stationaryStateProb
  by_cases hact : s ∉ terminalSet K ∧ 0 < cap s n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hact h)]
    by_cases hs : IsInterior s
    · exfalso
      have hpos := (isInterior_iff_forall_cap_pos s).mp hs m
      omega
    · rw [dite_eq_right hs]
      simp [hm]
  · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hact)

private lemma stationaryStateProb_sum_one {K : ℕ} (x : StationaryProfile K) (n : Fin 3)
    (s : State K) (hact : s ∉ terminalSet K ∧ 0 < cap s n) :
    ∑ m : Fin 3, stationaryStateProb x n s m = 1 := by
  unfold stationaryStateProb
  simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hact h)]
  by_cases hs : IsInterior s
  · simp_rw [dite_eq_left hs]
    fin_cases n <;> simp [Fin.sum_univ_three]
  · simp_rw [dite_eq_right hs]
    have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = K := s.2
    rw [isInterior_def] at hs
    push Not at hs
    rw [mem_terminalSet_iff_cap_eq] at hact
    have h0 : cap s 0 ≠ K := fun hj ↦ hact.1 ⟨0, hj⟩
    have h1 : cap s 1 ≠ K := fun hj ↦ hact.1 ⟨1, hj⟩
    have h2 : cap s 2 ≠ K := fun hj ↦ hact.1 ⟨2, hj⟩
    have hn : (n = 0 ∧ 0 < s.1.1) ∨ (n = 1 ∧ 0 < s.1.2.1) ∨ (n = 2 ∧ 0 < s.1.2.2) := by
      have hact2 := hact.2
      fin_cases n
      · exact Or.inl ⟨rfl, hact2⟩
      · exact Or.inr (Or.inl ⟨rfl, hact2⟩)
      · exact Or.inr (Or.inr ⟨rfl, hact2⟩)
    rcases hn with ⟨rfl, hn'⟩ | ⟨rfl, hn'⟩ | ⟨rfl, hn'⟩ <;>
      (simp only [cap_zero, cap_one, cap_two, Fin.sum_univ_three, Fin.isValue, ne_eq,
        Fin.reduceEq, not_false_eq_true, not_true_eq_false, false_and, true_and,
        ↓reduceIte, zero_add, add_zero] at hs h0 h1 h2 ⊢
       split_ifs <;> norm_num <;> exfalso <;> omega)

/-- Embedding of a stationary strategy profile $\mathbf{x} = (x_1, x_2, x_3)$ as an admissible
history-dependent strategy profile. -/
def StationaryProfile.toStrategyProfile {K : ℕ} (x : StationaryProfile K) :
    StrategyProfile K where
  prob n h m := stationaryStateProb x n h.lastState m
  nonneg n h m := stationaryStateProb_nonneg x n h.lastState m
  self_zero n h := stationaryStateProb_self_zero x n h.lastState
  zero_cap_zero n h m hm := stationaryStateProb_zero_cap_zero x n h.lastState m hm
  sum_or_zero n h := by
    split_ifs with hact
    · exact stationaryStateProb_sum_one x n h.lastState hact
    · intro m
      unfold stationaryStateProb
      exact ite_eq_right_iff.mpr (fun h' ↦ absurd h' hact)

lemma StationaryProfile.toStrategyProfile_prob_interior {K : ℕ} (x : StationaryProfile K)
    (hK : 3 ≤ K) (n : Fin 3) (h : History K) (hs : IsInterior h.lastState) (m : Fin 3) :
    x.toStrategyProfile.prob n h m =
      if m = n + 1 then x.coord n ⟨h.lastState, hs⟩
      else if n = m + 1 then 1 - x.coord n ⟨h.lastState, hs⟩
      else 0 := by
  change stationaryStateProb x n h.lastState m = _
  unfold stationaryStateProb
  have hact : h.lastState ∉ terminalSet K ∧ 0 < cap h.lastState n :=
    ⟨not_mem_terminalSet_of_isInterior hK hs, (isInterior_iff_forall_cap_pos h.lastState).mp hs n⟩
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hact h'), dite_eq_left hs]

lemma StationaryProfile.toStrategyProfile_prob_boundary_active {K : ℕ} (x : StationaryProfile K)
    (h : History K) (ht : h.lastState ∉ terminalSet K) (hni : ¬ IsInterior h.lastState)
    {n m : Fin 3} (hn : 0 < cap h.lastState n) (hm : 0 < cap h.lastState m) (hmn : m ≠ n) :
    x.toStrategyProfile.prob n h m = 1 := by
  change stationaryStateProb x n h.lastState m = 1
  unfold stationaryStateProb
  rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨ht, hn⟩ h'), dite_eq_right hni,
    ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hmn, hm⟩ h')]

/-- Pure stationary strategy profile selecting a deterministic opponent at each interior state. -/
abbrev PureStationaryProfile (K : ℕ) := Fin 3 → {s : State K // IsInterior s} → Bool

/-- Conversion of a pure stationary strategy profile to a stationary strategy profile. -/
@[expose] def PureStationaryProfile.toStationaryProfile {K : ℕ} (b : PureStationaryProfile K) :
    StationaryProfile K where
  x₁ s := if b 0 s then 1 else 0
  x₂ s := if b 1 s then 1 else 0
  x₃ s := if b 2 s then 1 else 0
  hx₁ s := by split_ifs <;> simp
  hx₂ s := by split_ifs <;> simp
  hx₃ s := by split_ifs <;> simp

lemma PureStationaryProfile.isDeterministicStrategy {K : ℕ} (b : PureStationaryProfile K) :
    IsDeterministicStrategy b.toStationaryProfile.toStrategyProfile := by
  intro n h m
  change stationaryStateProb b.toStationaryProfile n h.lastState m = 0 ∨
    stationaryStateProb b.toStationaryProfile n h.lastState m = 1
  unfold stationaryStateProb PureStationaryProfile.toStationaryProfile StationaryProfile.coord
  by_cases hact : h.lastState ∉ terminalSet K ∧ 0 < cap h.lastState n
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hact h')]
    by_cases hs : IsInterior h.lastState
    · rw [dite_eq_left hs]
      fin_cases n <;> fin_cases m
      · left; simp
      · rcases hb0 : b 0 ⟨h.lastState, hs⟩ with _ | _ <;> simp [hb0]
      · rcases hb0 : b 0 ⟨h.lastState, hs⟩ with _ | _ <;> simp [hb0]
      · rcases hb1 : b 1 ⟨h.lastState, hs⟩ with _ | _ <;> simp [hb1]
      · left; simp
      · rcases hb1 : b 1 ⟨h.lastState, hs⟩ with _ | _ <;> simp [hb1]
      · rcases hb2 : b 2 ⟨h.lastState, hs⟩ with _ | _ <;> simp [hb2]
      · rcases hb2 : b 2 ⟨h.lastState, hs⟩ with _ | _ <;> simp [hb2]
      · left; simp
    · rw [dite_eq_right hs]
      by_cases hc : m ≠ n ∧ 0 < cap h.lastState m <;> simp [hc]
  · left
    exact ite_eq_right_iff.mpr (fun h' ↦ absurd h' hact)

/-- Total number of pure stationary strategy profiles $2^{3(K - 1)(K - 2)/2}$ for $K \ge 3$. -/
theorem card_pureStationaryProfile {K : ℕ} (hK : 3 ≤ K) :
    Fintype.card (PureStationaryProfile K) = 2 ^ (3 * (K - 1) * (K - 2) / 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hint : Fintype.card {s : State K // IsInterior s} = (K - 1) * (K - 2) / 2 := by
    have hcard := card_interiorSet hK
    rw [interiorSet, ← Fintype.card_subtype] at hcard
    exact hcard
  have heven : 2 ∣ (K - 1) * (K - 2) := by
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_right ⟨m - 1, by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
  rw [hint, ← pow_mul, Nat.mul_comm _ 3, ← Nat.mul_div_assoc 3 heven, Nat.mul_assoc]

/-! ### Transition Matrix and Step Kernel -/

/-- State obtained when player `n` wins one unit of capital from player `m` in state `s`. -/
def transferState {K : ℕ} (s : State K) (n m : Fin 3) (hm : 0 < cap s m) : State K :=
  let c (i : Fin 3) : ℕ := cap s i + (if i = n then 1 else 0) - (if i = m then 1 else 0)
  ⟨(c 0, c 1, c 2), by
    fin_cases n <;> fin_cases m <;> simp [c, cap] at hm ⊢ <;> omega⟩

/-- One-step state transition probability
$\Pr(\mathbf{s}(t+1) = \mathbf{s}' \mid \mathbf{h}, \sigma)$ from `h.lastState` to `s'` under
strategy profile `σ`. -/
noncomputable def stepTransition (G : GameParams) (σ : StrategyProfile G.K) (h : History G.K)
    (s' : State G.K) : ℝ :=
  let s := h.lastState
  if s ∈ terminalSet G.K then
    if s' = s then 1 else 0
  else
    let activeCount : ℕ := (Finset.univ.filter fun n : Fin 3 ↦ 0 < cap s n).card
    ((activeCount : ℝ)⁻¹) * ∑ n : Fin 3, ∑ m : Fin 3,
      if hnm : 0 < cap s n ∧ 0 < cap s m then
        σ.prob n h m *
          ((if s' = transferState s n m hnm.2 then pairWinProb G n m else 0) +
           (if s' = transferState s m n hnm.1 then pairWinProb G m n else 0))
      else 0

lemma stepTransition_def (G : GameParams) (σ : StrategyProfile G.K) (h : History G.K)
    (s' : State G.K) :
    stepTransition G σ h s' =
      let s := h.lastState
      if s ∈ terminalSet G.K then
        if s' = s then 1 else 0
      else
        let activeCount : ℕ := (Finset.univ.filter fun n : Fin 3 ↦ 0 < cap s n).card
        ((activeCount : ℝ)⁻¹) * ∑ n : Fin 3, ∑ m : Fin 3,
          if hnm : 0 < cap s n ∧ 0 < cap s m then
            σ.prob n h m *
              ((if s' = transferState s n m hnm.2 then pairWinProb G n m else 0) +
               (if s' = transferState s m n hnm.1 then pairWinProb G m n else 0))
          else 0 := by
  unfold stepTransition
  rfl

lemma stepTransition_terminal (G : GameParams) (σ : StrategyProfile G.K) (h : History G.K)
    (ht : h.lastState ∈ terminalSet G.K) (s' : State G.K) :
    stepTransition G σ h s' = if s' = h.lastState then 1 else 0 := by
  rw [stepTransition_def]
  dsimp only
  exact ite_eq_left_iff.mpr (fun h' ↦ absurd ht h')

lemma stepTransition_nonneg (G : GameParams) (σ : StrategyProfile G.K) (h : History G.K)
    (s' : State G.K) : 0 ≤ stepTransition G σ h s' := by
  rw [stepTransition_def]
  dsimp only
  by_cases ht : h.lastState ∈ terminalSet G.K
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ht h')]
    split_ifs <;> norm_num
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' ht)]
    refine mul_nonneg
      (inv_nonneg.mpr
        (Nat.cast_nonneg (Finset.univ.filter fun n : Fin 3 ↦ 0 < cap h.lastState n).card)) ?_
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
    split_ifs with hnm h1 h2
    · exact mul_nonneg (σ.nonneg n h m)
        (add_nonneg (pairWinProb_nonneg G n m) (pairWinProb_nonneg G m n))
    · exact mul_nonneg (σ.nonneg n h m) (add_nonneg (pairWinProb_nonneg G n m) le_rfl)
    · exact mul_nonneg (σ.nonneg n h m) (add_nonneg le_rfl (pairWinProb_nonneg G m n))
    · exact mul_nonneg (σ.nonneg n h m) (add_nonneg le_rfl le_rfl)
    · exact le_rfl

lemma sum_stepTransition_eq_one (G : GameParams) (σ : StrategyProfile G.K) (h : History G.K) :
    ∑ s' : State G.K, stepTransition G σ h s' = 1 := by
  simp_rw [stepTransition_def]
  set s := h.lastState
  by_cases ht : s ∈ terminalSet G.K
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    rw [← Finset.mul_sum]
    set A := Finset.univ.filter fun n : Fin 3 ↦ 0 < cap s n
    have hA_ne : A.Nonempty := by
      have hsum := h.lastState.2
      have hK := G.hK
      by_cases h0 : 0 < h.lastState.1.1
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩⟩
      · by_cases h1 : 0 < h.lastState.1.2.1
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩⟩
        · exact ⟨2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ 2, by change 0 < h.lastState.1.2.2; omega⟩⟩
    have hA_pos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA_ne)
    have hswap :
        ∑ s' : State G.K, ∑ n : Fin 3, ∑ m : Fin 3,
          (if hnm : 0 < cap s n ∧ 0 < cap s m then
            σ.prob n h m *
              ((if s' = transferState s n m hnm.2 then pairWinProb G n m else 0) +
               (if s' = transferState s m n hnm.1 then pairWinProb G m n else 0))
          else 0) =
        ∑ n : Fin 3, ∑ m : Fin 3,
          if 0 < cap s n ∧ 0 < cap s m then σ.prob n h m else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hnm
      · rw [← Finset.mul_sum]
        by_cases hmn : m = n
        · subst hmn
          simp [σ.self_zero]
        · have hsum_s' :
              ∑ s' : State G.K,
                ((if s' = transferState s n m hnm.2 then pairWinProb G n m else 0) +
                 (if s' = transferState s m n hnm.1 then pairWinProb G m n else 0)) = 1 := by
            rw [Finset.sum_add_distrib]
            simp [pairWinProb_add_symm G (Ne.symm hmn)]
          rw [hsum_s', mul_one]
      · simp
    rw [hswap]
    have hrow :
        ∑ n : Fin 3, ∑ m : Fin 3, (if 0 < cap s n ∧ 0 < cap s m then σ.prob n h m else 0) =
          (A.card : ℝ) := by
      have h1 : ∀ n : Fin 3,
          (∑ m : Fin 3, if 0 < cap s n ∧ 0 < cap s m then σ.prob n h m else 0) =
            if 0 < cap s n then 1 else 0 := by
        intro n
        split_ifs with hn
        · simp only [hn, true_and]
          have h2 : ∀ m : Fin 3,
              (if 0 < cap s m then σ.prob n h m else 0) = σ.prob n h m := by
            intro m
            split_ifs with hm
            · rfl
            · exact (σ.zero_cap_zero n h m (Nat.eq_zero_of_not_pos hm)).symm
          simp_rw [h2]
          exact σ.sum_eq_one n h ht hn
        · simp [hn]
      simp_rw [h1, A, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hrow, inv_mul_cancel₀ hA_pos]

/-- Transition probability matrix $\Pi(\mathbf{x})$ on $S \times S$ induced by stationary
strategy profile $\mathbf{x}$. -/
noncomputable def transitionMatrix (G : GameParams) (x : StationaryProfile G.K) :
    Matrix (State G.K) (State G.K) ℝ :=
  Matrix.of fun s s' ↦ stepTransition G x.toStrategyProfile ⟨s, []⟩ s'

lemma transitionMatrix_def (G : GameParams) (x : StationaryProfile G.K) :
    transitionMatrix G x =
      Matrix.of fun s s' ↦ stepTransition G x.toStrategyProfile ⟨s, []⟩ s' := by
  unfold transitionMatrix
  rfl

@[simp]
lemma transitionMatrix_apply (G : GameParams) (x : StationaryProfile G.K)
    (s s' : State G.K) :
    transitionMatrix G x s s' = stepTransition G x.toStrategyProfile ⟨s, []⟩ s' := by
  unfold transitionMatrix
  rfl

lemma stepTransition_stationary (G : GameParams) (x : StationaryProfile G.K)
    (h : History G.K) (s' : State G.K) :
    stepTransition G x.toStrategyProfile h s' = transitionMatrix G x h.lastState s' := by
  rw [transitionMatrix_apply, stepTransition_def, stepTransition_def]
  rfl

/-- $\Pi(\mathbf{x})$ is a row-stochastic matrix. -/
theorem isStochasticMatrix_transitionMatrix (G : GameParams) (x : StationaryProfile G.K) :
    ProbabilityTheory.IsStochasticMatrix (transitionMatrix G x) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  exact ⟨fun s s' ↦ stepTransition_nonneg G x.toStrategyProfile ⟨s, []⟩ s',
    fun s ↦ sum_stepTransition_eq_one G x.toStrategyProfile ⟨s, []⟩⟩

/-- Terminal states are absorbing under $\Pi(\mathbf{x})$. -/
theorem transitionMatrix_terminal (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (s' : State G.K) :
    transitionMatrix G x (terminalState G.K n) s' =
      if s' = terminalState G.K n then 1 else 0 :=
  stepTransition_terminal G x.toStrategyProfile ⟨terminalState G.K n, []⟩
    (terminalState_mem_terminalSet G.K n) s'

private lemma cap_eq_cases {K : ℕ} (s : State K) (i : Fin 3) :
    cap s i = s.1.1 ∨ cap s i = s.1.2.1 ∨ cap s i = s.1.2.2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma not_mem_terminalSet_of_ne_K {K : ℕ} {s : State K}
    (h0 : s.1.1 ≠ K) (h1 : s.1.2.1 ≠ K) (h2 : s.1.2.2 ≠ K) : s ∉ terminalSet K := by
  rw [mem_terminalSet_iff_cap_eq]
  rintro ⟨j, hj⟩
  rcases cap_eq_cases s j with hj' | hj' | hj' <;> (rw [hj'] at hj; omega)

private lemma fin3_univ_eq_triple {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
  ext j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all

private lemma transitionMatrix_two_player (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} (hnt : s ∉ terminalSet G.K) (hni : ¬ IsInterior s)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 < cap s a) (hb : 0 < cap s b) (hc : cap s c = 0) (s' : State G.K) :
    transitionMatrix G x s s' =
      (if s' = transferState s a b hb then pairWinProb G a b else 0) +
      (if s' = transferState s b a ha then pairWinProb G b a else 0) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := fin3_univ_eq_triple hab hac hbc
  have hfilt : (Finset.univ.filter fun n : Fin 3 ↦ 0 < cap s n) = {a, b} := by
    rw [huniv]
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hj⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, ha⟩
      · exact ⟨Or.inr (Or.inl rfl), hb⟩
  rw [transitionMatrix_apply, stepTransition_def, History.lastState_nil]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnt), hfilt, Finset.card_pair hab]
  have hpab : x.toStrategyProfile.prob a ⟨s, []⟩ b = 1 :=
    x.toStrategyProfile_prob_boundary_active ⟨s, []⟩ hnt hni ha hb hab.symm
  have hpba : x.toStrategyProfile.prob b ⟨s, []⟩ a = 1 :=
    x.toStrategyProfile_prob_boundary_active ⟨s, []⟩ hnt hni hb ha hab
  let g (n m : Fin 3) : ℝ :=
    if hnm : 0 < cap s n ∧ 0 < cap s m then
      x.toStrategyProfile.prob n ⟨s, []⟩ m *
        ((if s' = transferState s n m hnm.2 then pairWinProb G n m else 0) +
         (if s' = transferState s m n hnm.1 then pairWinProb G m n else 0))
    else 0
  have hgaa : g a a = 0 := by simp [g, x.toStrategyProfile.self_zero]
  have hgbb : g b b = 0 := by simp [g, x.toStrategyProfile.self_zero]
  have hgc1 : ∀ n, g n c = 0 := fun n ↦ by simp [g, hc]
  have hgc2 : ∀ m, g c m = 0 := fun m ↦ by simp [g, hc]
  have hgab : g a b = (if s' = transferState s a b hb then pairWinProb G a b else 0) +
      (if s' = transferState s b a ha then pairWinProb G b a else 0) := by
    simp [g, ha, hb, hpab]
  have hgba : g b a = (if s' = transferState s b a ha then pairWinProb G b a else 0) +
      (if s' = transferState s a b hb then pairWinProb G a b else 0) := by
    simp [g, ha, hb, hpba]
  have hsum3 : ∀ f : Fin 3 → ℝ, ∑ x : Fin 3, f x = f a + f b + f c := by
    intro f
    rw [huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, add_assoc]
  change ((2 : ℝ)⁻¹) * (∑ n : Fin 3, ∑ m : Fin 3, g n m) = _
  rw [hsum3]
  simp only [hsum3, hgaa, hgbb, hgc1, hgc2, hgab, hgba]
  ring

private lemma transitionMatrix_boundary_of_active (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} (s₁' s₂' : State G.K) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : s.1.1 ≠ G.K) (h1 : s.1.2.1 ≠ G.K) (h2 : s.1.2.2 ≠ G.K)
    (ha : 0 < cap s a) (hb : 0 < cap s b) (hc : cap s c = 0)
    (htab : transferState s a b hb = s₁') (htba : transferState s b a ha = s₂')
    (s' : State G.K) :
    transitionMatrix G x s s' =
      (if s' = s₁' then pairWinProb G a b else 0) +
      (if s' = s₂' then pairWinProb G b a else 0) := by
  have hnt : s ∉ terminalSet G.K := not_mem_terminalSet_of_ne_K h0 h1 h2
  have hni : ¬ IsInterior s := by
    rw [isInterior_def]
    rcases cap_eq_cases s c with hc' | hc' | hc' <;> (rw [hc'] at hc; omega)
  rw [transitionMatrix_two_player G x hnt hni hab hac hbc ha hb hc s', htab, htba]

/-- Transition probabilities from two-player boundary states $(s_1, K - s_1, 0)$ with
$1 \le s_1 \le K - 1$. -/
theorem transitionMatrix_boundary12 (G : GameParams) (x : StationaryProfile G.K)
    {s₁ : ℕ} (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < G.K) (s' : State G.K) :
    transitionMatrix G x ⟨(s₁, G.K - s₁, 0), by dsimp only; omega⟩ s' =
      (if s' = ⟨(s₁ + 1, G.K - s₁ - 1, 0), by dsimp only; omega⟩ then G.p₁ else 0) +
      (if s' = ⟨(s₁ - 1, G.K - s₁ + 1, 0), by dsimp only; omega⟩ then 1 - G.p₁ else 0) := by
  have hK := G.hK
  rw [transitionMatrix_boundary_of_active G x
    ⟨(s₁ + 1, G.K - s₁ - 1, 0), by dsimp only; omega⟩
    ⟨(s₁ - 1, G.K - s₁ + 1, 0), by dsimp only; omega⟩
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only [cap]; omega) (by dsimp only [cap]; omega) rfl
    (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)))
    (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl))) s',
    pairWinProb_zero_one, pairWinProb_one_zero]

/-- Transition probabilities from two-player boundary states $(s_1, 0, K - s_1)$ with
$1 \le s_1 \le K - 1$. -/
theorem transitionMatrix_boundary13 (G : GameParams) (x : StationaryProfile G.K)
    {s₁ : ℕ} (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < G.K) (s' : State G.K) :
    transitionMatrix G x ⟨(s₁, 0, G.K - s₁), by dsimp only; omega⟩ s' =
      (if s' = ⟨(s₁ + 1, 0, G.K - s₁ - 1), by dsimp only; omega⟩ then 1 - G.p₃ else 0) +
      (if s' = ⟨(s₁ - 1, 0, G.K - s₁ + 1), by dsimp only; omega⟩ then G.p₃ else 0) := by
  have hK := G.hK
  rw [transitionMatrix_boundary_of_active G x
    ⟨(s₁ + 1, 0, G.K - s₁ - 1), by dsimp only; omega⟩
    ⟨(s₁ - 1, 0, G.K - s₁ + 1), by dsimp only; omega⟩
    (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only [cap]; omega) (by dsimp only [cap]; omega) rfl
    (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)))
    (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl))) s',
    pairWinProb_zero_two, pairWinProb_two_zero]

/-- Transition probabilities from two-player boundary states $(0, s_2, K - s_2)$ with
$1 \le s_2 \le K - 1$. -/
theorem transitionMatrix_boundary23 (G : GameParams) (x : StationaryProfile G.K)
    {s₂ : ℕ} (hs₂_pos : 0 < s₂) (hs₂_lt : s₂ < G.K) (s' : State G.K) :
    transitionMatrix G x ⟨(0, s₂, G.K - s₂), by dsimp only; omega⟩ s' =
      (if s' = ⟨(0, s₂ + 1, G.K - s₂ - 1), by dsimp only; omega⟩ then G.p₂ else 0) +
      (if s' = ⟨(0, s₂ - 1, G.K - s₂ + 1), by dsimp only; omega⟩ then 1 - G.p₂ else 0) := by
  have hK := G.hK
  rw [transitionMatrix_boundary_of_active G x
    ⟨(0, s₂ + 1, G.K - s₂ - 1), by dsimp only; omega⟩
    ⟨(0, s₂ - 1, G.K - s₂ + 1), by dsimp only; omega⟩
    (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only [cap]; omega) (by dsimp only [cap]; omega) rfl
    (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl)))
    (Subtype.ext (Prod.ext rfl (Prod.ext rfl rfl))) s',
    pairWinProb_one_two, pairWinProb_two_one]

/-- Transition probabilities from an interior state $\mathbf{s} = (s_1, s_2, s_3) \in S_i$
matching equation (7) / (8) of the paper. -/
theorem transitionMatrix_interior_eq (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} (hs : IsInterior s) (s' : State G.K) :
    let si : {s : State G.K // IsInterior s} := ⟨s, hs⟩
    have h1 : 0 < s.1.1 := (isInterior_def s ▸ hs).1
    have h2 : 0 < s.1.2.1 := (isInterior_def s ▸ hs).2.1
    have h3 : 0 < s.1.2.2 := (isInterior_def s ▸ hs).2.2
    transitionMatrix G x s s' =
      (if s' = ⟨(s.1.1 + 1, s.1.2.1 - 1, s.1.2.2), by dsimp only; omega⟩ then
        (x.x₁ si + (1 - x.x₂ si)) / 3 * G.p₁ else 0) +
      (if s' = ⟨(s.1.1 - 1, s.1.2.1 + 1, s.1.2.2), by dsimp only; omega⟩ then
        (x.x₁ si + (1 - x.x₂ si)) / 3 * (1 - G.p₁) else 0) +
      (if s' = ⟨(s.1.1, s.1.2.1 + 1, s.1.2.2 - 1), by dsimp only; omega⟩ then
        (x.x₂ si + (1 - x.x₃ si)) / 3 * G.p₂ else 0) +
      (if s' = ⟨(s.1.1, s.1.2.1 - 1, s.1.2.2 + 1), by dsimp only; omega⟩ then
        (x.x₂ si + (1 - x.x₃ si)) / 3 * (1 - G.p₂) else 0) +
      (if s' = ⟨(s.1.1 - 1, s.1.2.1, s.1.2.2 + 1), by dsimp only; omega⟩ then
        (x.x₃ si + (1 - x.x₁ si)) / 3 * G.p₃ else 0) +
      (if s' = ⟨(s.1.1 + 1, s.1.2.1, s.1.2.2 - 1), by dsimp only; omega⟩ then
        (x.x₃ si + (1 - x.x₁ si)) / 3 * (1 - G.p₃) else 0) := by
  dsimp only
  have h1 : 0 < s.1.1 := (isInterior_def s ▸ hs).1
  have h2 : 0 < s.1.2.1 := (isInterior_def s ▸ hs).2.1
  have h3 : 0 < s.1.2.2 := (isInterior_def s ▸ hs).2.2
  have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = G.K := s.2
  rw [transitionMatrix_apply, stepTransition_def, History.lastState_nil]
  dsimp only
  have hnt : s ∉ terminalSet G.K := not_mem_terminalSet_of_isInterior G.hK hs
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnt)]
  have hcard : (Finset.univ.filter fun n : Fin 3 ↦ 0 < cap s n).card = 3 := by
    have hfilt : (Finset.univ.filter fun n : Fin 3 ↦ 0 < cap s n) = Finset.univ := by
      ext j
      fin_cases j <;> simp [h1, h2, h3]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have hp01 : x.toStrategyProfile.prob 0 ⟨s, []⟩ 1 = x.x₁ ⟨s, hs⟩ := by
    rw [x.toStrategyProfile_prob_interior G.hK 0 ⟨s, []⟩ hs 1]
    simp
  have hp02 : x.toStrategyProfile.prob 0 ⟨s, []⟩ 2 = 1 - x.x₁ ⟨s, hs⟩ := by
    rw [x.toStrategyProfile_prob_interior G.hK 0 ⟨s, []⟩ hs 2]
    simp
  have hp10 : x.toStrategyProfile.prob 1 ⟨s, []⟩ 0 = 1 - x.x₂ ⟨s, hs⟩ := by
    rw [x.toStrategyProfile_prob_interior G.hK 1 ⟨s, []⟩ hs 0]
    simp
  have hp12 : x.toStrategyProfile.prob 1 ⟨s, []⟩ 2 = x.x₂ ⟨s, hs⟩ := by
    rw [x.toStrategyProfile_prob_interior G.hK 1 ⟨s, []⟩ hs 2]
    simp
  have hp20 : x.toStrategyProfile.prob 2 ⟨s, []⟩ 0 = x.x₃ ⟨s, hs⟩ := by
    rw [x.toStrategyProfile_prob_interior G.hK 2 ⟨s, []⟩ hs 0]
    simp
  have hp21 : x.toStrategyProfile.prob 2 ⟨s, []⟩ 1 = 1 - x.x₃ ⟨s, hs⟩ := by
    rw [x.toStrategyProfile_prob_interior G.hK 2 ⟨s, []⟩ hs 1]
    simp
  have ht01 : transferState s 0 1 h2 =
      ⟨(s.1.1 + 1, s.1.2.1 - 1, s.1.2.2), by dsimp only; omega⟩ := by
    apply Subtype.ext; ext <;> simp [transferState]
  have ht10 : transferState s 1 0 h1 =
      ⟨(s.1.1 - 1, s.1.2.1 + 1, s.1.2.2), by dsimp only; omega⟩ := by
    apply Subtype.ext; ext <;> simp [transferState]
  have ht12 : transferState s 1 2 h3 =
      ⟨(s.1.1, s.1.2.1 + 1, s.1.2.2 - 1), by dsimp only; omega⟩ := by
    apply Subtype.ext; ext <;> simp [transferState]
  have ht21 : transferState s 2 1 h2 =
      ⟨(s.1.1, s.1.2.1 - 1, s.1.2.2 + 1), by dsimp only; omega⟩ := by
    apply Subtype.ext; ext <;> simp [transferState]
  have ht20 : transferState s 2 0 h1 =
      ⟨(s.1.1 - 1, s.1.2.1, s.1.2.2 + 1), by dsimp only; omega⟩ := by
    apply Subtype.ext; ext <;> simp [transferState]
  have ht02 : transferState s 0 2 h3 =
      ⟨(s.1.1 + 1, s.1.2.1, s.1.2.2 - 1), by dsimp only; omega⟩ := by
    apply Subtype.ext; ext <;> simp [transferState]
  simp only [Fin.sum_univ_three, Fin.isValue, cap_zero, cap_one, cap_two, h1, h2, h3, and_self,
    ↓reduceDIte, x.toStrategyProfile.self_zero, zero_mul, add_zero, zero_add]
  rw [hp01, hp02, hp10, hp12, hp20, hp21, ht01, ht10, ht12, ht21, ht20, ht02]
  simp only [pairWinProb_zero_one, pairWinProb_one_zero, pairWinProb_one_two,
    pairWinProb_two_one, pairWinProb_two_zero, pairWinProb_zero_two]
  split_ifs <;> norm_num <;> ring

/-! ### Finite- and Infinite-Horizon Expected Payoffs -/

/-- Finite set of all histories of length `t` (i.e., `h.steps.length = t`). -/
def historyFinset (K : ℕ) : ℕ → Finset (History K)
  | 0 => Finset.univ.image fun s₀ : State K ↦ (⟨s₀, []⟩ : History K)
  | t + 1 =>
    (historyFinset K t ×ˢ (Finset.univ : Finset (State K))).image fun p ↦
      (⟨p.1.init, p.1.steps ++ [p.2]⟩ : History K)

lemma mem_historyFinset_iff {K : ℕ} {t : ℕ} {h : History K} :
    h ∈ historyFinset K t ↔ h.steps.length = t := by
  induction t generalizing h with
  | zero =>
    unfold historyFinset
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.length_eq_zero_iff]
    constructor
    · rintro ⟨s₀, rfl⟩
      rfl
    · intro hl
      exact ⟨h.init, by cases h; cases hl; rfl⟩
  | succ t ih =>
    unfold historyFinset
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨h₀, s', hh₀, rfl⟩
      simp [ih.mp hh₀]
    · intro hl
      have hne : h.steps ≠ [] := by
        intro hnil
        simp [hnil] at hl
      refine ⟨⟨h.init, h.steps.dropLast⟩, h.steps.getLast hne, ?_, ?_⟩
      · rw [ih]
        simp [hl]
      · cases h with
        | mk init steps =>
          simp [List.dropLast_append_getLast hne]

private lemma append_singleton_injective {K : ℕ} :
    Function.Injective
      (fun p : History K × State K ↦ (⟨p.1.init, p.1.steps ++ [p.2]⟩ : History K)) := by
  rintro ⟨⟨i₁, l₁⟩, s₁⟩ ⟨⟨i₂, l₂⟩, s₂⟩ h
  have hi : i₁ = i₂ := congrArg History.init h
  have hs : l₁ ++ [s₁] = l₂ ++ [s₂] := congrArg History.steps h
  subst hi
  have hlen : l₁.length = l₂.length := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at this
    exact this
  obtain ⟨rfl, htail⟩ := List.append_inj hs hlen
  cases htail
  rfl

/-- Probability $\Pr_{\mathbf{s}_0, \sigma}(\mathbf{h}(t) = \mathbf{h})$ of observing history
$\mathbf{h}$ at time $t$ starting from $\mathbf{s}_0$ under strategy profile $\sigma$. -/
noncomputable def historyProb (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K) :
    (t : ℕ) → History G.K → ℝ
  | 0, h => if h = ⟨s₀, []⟩ then 1 else 0
  | t + 1, h =>
    match h.steps.reverse with
    | [] => 0
    | s' :: revRest =>
      let hPrev : History G.K := ⟨h.init, revRest.reverse⟩
      historyProb G σ s₀ t hPrev * stepTransition G σ hPrev s'

@[simp]
lemma historyProb_zero (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K)
    (h : History G.K) :
    historyProb G σ s₀ 0 h = if h = ⟨s₀, []⟩ then 1 else 0 := by
  unfold historyProb
  rfl

@[simp]
lemma historyProb_succ_append (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K)
    (t : ℕ) (h : History G.K) (s' : State G.K) :
    historyProb G σ s₀ (t + 1) ⟨h.init, h.steps ++ [s']⟩ =
      historyProb G σ s₀ t h * stepTransition G σ h s' := by
  rw [historyProb]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_reverse]

lemma historyProb_nonneg (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K)
    (t : ℕ) (h : History G.K) : 0 ≤ historyProb G σ s₀ t h := by
  induction t generalizing h with
  | zero =>
    rw [historyProb_zero]
    split_ifs <;> norm_num
  | succ t ih =>
    unfold historyProb
    cases h.steps.reverse with
    | nil => exact le_rfl
    | cons s' revRest =>
      exact mul_nonneg (ih _) (stepTransition_nonneg G σ _ s')

/-- Total probability over all histories of length $t$ equals $1$. -/
theorem sum_historyProb_eq_one (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K)
    (t : ℕ) :
    ∑ h ∈ historyFinset G.K t, historyProb G σ s₀ t h = 1 := by
  induction t with
  | zero =>
    unfold historyFinset
    rw [Finset.sum_image]
    · simp
    · intro a _ b _ hab
      cases hab
      rfl
  | succ t ih =>
    unfold historyFinset
    rw [Finset.sum_image (fun _ _ _ _ h ↦ append_singleton_injective h), Finset.sum_product]
    simp_rw [historyProb_succ_append, ← Finset.mul_sum, sum_stepTransition_eq_one, mul_one]
    exact ih

/-- State distribution $\Pr_{\mathbf{s}_0, \sigma}(\mathbf{s}(t) = \mathbf{s})$ at time $t$. -/
noncomputable def stateDist (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K)
    (t : ℕ) (s : State G.K) : ℝ :=
  ∑ h ∈ historyFinset G.K t, if h.lastState = s then historyProb G σ s₀ t h else 0

private lemma stateDist_zero (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K)
    (s : State G.K) :
    stateDist G σ s₀ 0 s = if s = s₀ then 1 else 0 := by
  unfold stateDist historyFinset
  rw [Finset.sum_image (fun a _ b _ hab ↦ by cases hab; rfl)]
  simp only [History.lastState_nil, historyProb_zero, History.mk.injEq, and_true]
  by_cases hs : s = s₀
  · subst hs
    simp
  · simp [hs]

private lemma stateDist_succ (G : GameParams) (σ : StrategyProfile G.K) (s₀ : State G.K)
    (t : ℕ) (s' : State G.K) :
    stateDist G σ s₀ (t + 1) s' =
      ∑ h ∈ historyFinset G.K t, historyProb G σ s₀ t h * stepTransition G σ h s' := by
  unfold stateDist
  rw [historyFinset, Finset.sum_image (fun _ _ _ _ h ↦ append_singleton_injective h),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [History.lastState_append_singleton, historyProb_succ_append]
  rw [Finset.sum_ite_eq' Finset.univ s']
  simp

/-- Finite-horizon probability $Q_{n, t}(\mathbf{s}_0, \sigma)$ that player $n$ has reached
their winning terminal state by time $t$. -/
noncomputable def winProbByTime (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) (t : ℕ) : ℝ :=
  ∑ h ∈ (historyFinset G.K t).filter (fun h : History G.K ↦ h.lastState = terminalState G.K n),
    historyProb G σ s₀ t h

lemma winProbByTime_def (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) (t : ℕ) :
    winProbByTime G σ n s₀ t =
      ∑ h ∈ (historyFinset G.K t).filter
          (fun h : History G.K ↦ h.lastState = terminalState G.K n),
        historyProb G σ s₀ t h := by
  unfold winProbByTime
  rfl

private lemma winProbByTime_eq_stateDist (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) (t : ℕ) :
    winProbByTime G σ n s₀ t = stateDist G σ s₀ t (terminalState G.K n) := by
  rw [winProbByTime_def, stateDist, Finset.sum_filter]

lemma winProbByTime_nonneg (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) (t : ℕ) : 0 ≤ winProbByTime G σ n s₀ t := by
  rw [winProbByTime_def]
  exact Finset.sum_nonneg fun h _ ↦ historyProb_nonneg G σ s₀ t h

lemma winProbByTime_le_one (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) (t : ℕ) : winProbByTime G σ n s₀ t ≤ 1 := by
  rw [winProbByTime_def]
  calc
    ∑ h ∈ (historyFinset G.K t).filter (fun h : History G.K ↦ h.lastState = terminalState G.K n),
        historyProb G σ s₀ t h
      ≤ ∑ h ∈ historyFinset G.K t, historyProb G σ s₀ t h :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun h _ _ ↦ historyProb_nonneg G σ s₀ t h)
    _ = 1 := sum_historyProb_eq_one G σ s₀ t

/-- Finite-horizon winning probabilities $t \mapsto Q_{n, t}(\mathbf{s}_0, \sigma)$ are
nondecreasing in $t$ because terminal states are absorbing. -/
theorem winProbByTime_mono (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) : Monotone (winProbByTime G σ n s₀) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [winProbByTime_eq_stateDist, winProbByTime_eq_stateDist, stateDist_succ, stateDist]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  split_ifs with hl
  · have ht : h.lastState ∈ terminalSet G.K := hl ▸ terminalState_mem_terminalSet G.K n
    rw [stepTransition_terminal G σ h ht, ite_eq_left_iff.mpr (fun h' ↦ absurd hl.symm h'),
      mul_one]
  · exact mul_nonneg (historyProb_nonneg G σ s₀ t h) (stepTransition_nonneg G σ h _)

/-- Infinite-horizon expected payoff $Q_n(\mathbf{s}_0, \sigma)$ to player $n$ starting from
$\mathbf{s}_0$ under strategy profile $\sigma$. -/
noncomputable def expectedPayoff (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) : ℝ :=
  ⨆ t : ℕ, winProbByTime G σ n s₀ t

lemma expectedPayoff_def (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) :
    expectedPayoff G σ n s₀ = ⨆ t : ℕ, winProbByTime G σ n s₀ t := by
  unfold expectedPayoff
  rfl

lemma expectedPayoff_nonneg (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) : 0 ≤ expectedPayoff G σ n s₀ := by
  rw [expectedPayoff_def]
  exact le_ciSup_of_le ⟨1, Set.forall_mem_range.mpr (winProbByTime_le_one G σ n s₀)⟩ 0
    (winProbByTime_nonneg G σ n s₀ 0)

lemma expectedPayoff_le_one (G : GameParams) (σ : StrategyProfile G.K) (n : Fin 3)
    (s₀ : State G.K) : expectedPayoff G σ n s₀ ≤ 1 := by
  rw [expectedPayoff_def]
  exact ciSup_le (winProbByTime_le_one G σ n s₀)

/-- Expected payoff $V_n(\mathbf{s}_0) = Q_n(\mathbf{s}_0, \mathbf{x})$ under a stationary
strategy profile $\mathbf{x}$. -/
noncomputable def stationaryPayoff (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (s₀ : State G.K) : ℝ :=
  expectedPayoff G x.toStrategyProfile n s₀

lemma stationaryPayoff_def (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (s₀ : State G.K) :
    stationaryPayoff G x n s₀ = expectedPayoff G x.toStrategyProfile n s₀ := by
  unfold stationaryPayoff
  rfl

private lemma stateDist_stationary_eq_pow (G : GameParams) (x : StationaryProfile G.K)
    (s₀ : State G.K) (t : ℕ) (s : State G.K) :
    stateDist G x.toStrategyProfile s₀ t s = (transitionMatrix G x ^ t) s₀ s := by
  induction t generalizing s with
  | zero =>
    rw [stateDist_zero, pow_zero, Matrix.one_apply]
    by_cases hs : s = s₀
    · subst hs; simp
    · have hs' : s₀ ≠ s := Ne.symm hs
      simp [hs, hs']
  | succ t ih =>
    rw [stateDist_succ, pow_succ, Matrix.mul_apply]
    simp_rw [stepTransition_stationary G x]
    let f (u : State G.K) : ℝ := transitionMatrix G x u s
    have hgroup :
        (∑ h ∈ historyFinset G.K t,
          historyProb G x.toStrategyProfile s₀ t h * f h.lastState) =
        ∑ u : State G.K,
          (∑ h ∈ historyFinset G.K t,
            if h.lastState = u then historyProb G x.toStrategyProfile s₀ t h else 0) * f u := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp
    change (∑ h ∈ historyFinset G.K t,
      historyProb G x.toStrategyProfile s₀ t h * f h.lastState) = _
    exact hgroup.trans (Finset.sum_congr rfl fun u _ ↦ by rw [← stateDist, ih u])

/-- Under a stationary profile $\mathbf{x}$, the $t$-step winning probability equals the
$(\mathbf{s}_0, \text{terminalState } K\ n)$ entry of $\Pi(\mathbf{x})^t$. -/
theorem winProbByTime_stationary_eq_pow (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (s₀ : State G.K) (t : ℕ) :
    winProbByTime G x.toStrategyProfile n s₀ t =
      (transitionMatrix G x ^ t) s₀ (terminalState G.K n) := by
  rw [winProbByTime_eq_stateDist, stateDist_stationary_eq_pow]

/-- The $t$-step absorbing probabilities $(\Pi(\mathbf{x})^t)_{\mathbf{s}_0, \text{terminal}_n}$
converge as $t \to \infty$ to the stationary expected payoff $Q_n(\mathbf{s}_0, \mathbf{x})$. -/
theorem tendsto_pow_terminal_stationaryPayoff (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (s₀ : State G.K) :
    Tendsto (fun t : ℕ ↦ (transitionMatrix G x ^ t) s₀ (terminalState G.K n))
      atTop (𝓝 (stationaryPayoff G x n s₀)) := by
  simp_rw [← winProbByTime_stationary_eq_pow G x n s₀]
  rw [stationaryPayoff_def, expectedPayoff_def]
  exact tendsto_atTop_ciSup (winProbByTime_mono G x.toStrategyProfile n s₀)
    ⟨1, Set.forall_mem_range.mpr (winProbByTime_le_one G x.toStrategyProfile n s₀)⟩

end Papers.arxiv_2406_07878
