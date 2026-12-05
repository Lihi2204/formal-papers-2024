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

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2406_07878.Game

/-!
# Payoff System and Absorbing Markov Chain Analysis

Formalization of Sections 4.1 ("Payoff Equations") and 4.2 ("Markov Chains") of
*A Game Theoretic Analysis of the Three-Gambler Ruin Game*:
boundary and interior payoff equations (`eq04001`–`eq04006`), the truncated matrix payoff system
(`eq04008b`), a concrete counterexample `literal_eq04004_false` to the printed typo in equation
(6), multi-step communication to terminal states (Proposition `prop04002`), convergence of
$\Pi(\mathbf{x})^t$ to $\overline{\Pi}(\mathbf{x})$ via the transient fundamental matrix
$(I - U)^{-1}$ (Proposition `prop04003`), identification
$\overline{\Pi}_{\mathbf{s}, (K,0,0)}(\mathbf{x}) = V_1(\mathbf{s})$ (Proposition `prop04004`),
harmonic uniqueness and iterative convergence of the payoff system (Proposition `eq04008a`), and
continuity of stationary payoffs $\mathbf{x} \mapsto V_n(\mathbf{s})$.

## References
* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis,
  *A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`),
  Sections 4.1–4.2.
-/

public section

namespace Papers.arxiv_2406_07878

open Filter Matrix
open scoped Topology

private lemma tendsto_finset_sum_nhds {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun t : ℕ ↦ ∑ i ∈ S, f i t) atTop (𝓝 (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_ite_eq_univ {α : Type*} [Fintype α] (a : α) (f : α → ℝ)
    {inst : ∀ x, Decidable (x = a)} :
    (∑ x : α, @ite ℝ (x = a) (inst x) (f x) 0) = f a := by
  rw [Finset.sum_eq_single a]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · intro b _ hb
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-! ### Section 4.1: Payoff System Equations -/

/-- Terminal states remain absorbing under all powers $\Pi(\mathbf{x})^t$. -/
theorem pow_transitionMatrix_terminal (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (t : ℕ) (s' : State G.K) :
    (transitionMatrix G x ^ t) (terminalState G.K n) s' =
      if s' = terminalState G.K n then 1 else 0 := by
  induction t with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp_rw [eq_comm]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [transitionMatrix_terminal G x n, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq_univ (terminalState G.K n) (fun u ↦ (transitionMatrix G x ^ t) u s'), ih]

/-- Equation (`eq04001`): player $n$'s stationary payoff at their own winning terminal state
equals $1$. -/
theorem stationaryPayoff_terminal_self (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) :
    stationaryPayoff G x n (terminalState G.K n) = 1 := by
  have hlim := tendsto_pow_terminal_stationaryPayoff G x n (terminalState G.K n)
  simp only [pow_transitionMatrix_terminal G x n _ (terminalState G.K n), ↓reduceIte] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Equation (`eq04002` at rival terminals): player $n$'s stationary payoff at a rival player
$m \ne n$'s terminal state equals $0$. -/
theorem stationaryPayoff_terminal_of_ne (G : GameParams) (x : StationaryProfile G.K)
    {m n : Fin 3} (hmn : m ≠ n) :
    stationaryPayoff G x n (terminalState G.K m) = 0 := by
  have hne : terminalState G.K n ≠ terminalState G.K m :=
    fun h ↦ hmn (terminalState_injective (by have := G.hK; omega) h).symm
  have hlim := tendsto_pow_terminal_stationaryPayoff G x n (terminalState G.K m)
  simp only [pow_transitionMatrix_terminal G x m _ (terminalState G.K n), hne, ↓reduceIte] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- One-step harmonic / Bellman equation satisfied by
$V_n(\mathbf{s}) = Q_n(\mathbf{s}, \mathbf{x})$ at every state $\mathbf{s} \in S$. -/
theorem stationaryPayoff_step_eq (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (s : State G.K) :
    stationaryPayoff G x n s =
      ∑ s' : State G.K, transitionMatrix G x s s' * stationaryPayoff G x n s' := by
  have h1 :
      Tendsto (fun t : ℕ ↦ (transitionMatrix G x ^ (t + 1)) s (terminalState G.K n))
        atTop (𝓝 (stationaryPayoff G x n s)) :=
    (tendsto_pow_terminal_stationaryPayoff G x n s).comp (tendsto_add_atTop_nat 1)
  have h2 :
      Tendsto
        (fun t : ℕ ↦ ∑ s' : State G.K,
          transitionMatrix G x s s' * (transitionMatrix G x ^ t) s' (terminalState G.K n))
        atTop
        (𝓝 (∑ s' : State G.K, transitionMatrix G x s s' * stationaryPayoff G x n s')) :=
    tendsto_finset_sum_nhds Finset.univ
      (fun s' t ↦ transitionMatrix G x s s' * (transitionMatrix G x ^ t) s' (terminalState G.K n))
      (fun s' ↦ transitionMatrix G x s s' * stationaryPayoff G x n s')
      (fun s' _ ↦ (tendsto_pow_terminal_stationaryPayoff G x n s').const_mul
        (transitionMatrix G x s s'))
  have heq :
      (fun t : ℕ ↦ (transitionMatrix G x ^ (t + 1)) s (terminalState G.K n)) =
      (fun t : ℕ ↦ ∑ s' : State G.K,
        transitionMatrix G x s s' * (transitionMatrix G x ^ t) s' (terminalState G.K n)) := by
    ext t
    rw [pow_succ', Matrix.mul_apply]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma transitionMatrix_eq_zero_of_cap_zero_pos (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) {s s' : State G.K} (hs : cap s n = 0) (hs' : 0 < cap s' n) :
    transitionMatrix G x s s' = 0 := by
  have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = G.K := s.2
  have hK := G.hK
  by_cases ht : s ∈ terminalSet G.K
  · rw [mem_terminalSet_iff] at ht
    rcases ht with ⟨m, rfl⟩
    rw [transitionMatrix_terminal]
    have hne : s' ≠ terminalState G.K m := fun h ↦ by subst h; omega
    simp [hne]
  · fin_cases n <;> simp only [cap_def] at hs hs'
    · by_cases h1z : s.1.2.1 = 0
      · have hs_eq : s = terminalState G.K 2 := by
          apply Subtype.ext; ext <;> simp [terminalState_two] <;> omega
        exact absurd (hs_eq ▸ terminalState_mem_terminalSet G.K 2) ht
      · by_cases h2z : s.1.2.2 = 0
        · have hs_eq : s = terminalState G.K 1 := by
            apply Subtype.ext; ext <;> simp [terminalState_one] <;> omega
          exact absurd (hs_eq ▸ terminalState_mem_terminalSet G.K 1) ht
        · have hs_eq : s = ⟨(0, s.1.2.1, G.K - s.1.2.1), by dsimp only; omega⟩ := by
            apply Subtype.ext; dsimp only; ext <;> simp <;> omega
          rw [hs_eq, transitionMatrix_boundary23 G x (by omega) (by omega) s']
          have hne1 : s' ≠ ⟨(0, s.1.2.1 + 1, G.K - s.1.2.1 - 1), by dsimp only; omega⟩ :=
            fun h ↦ by rw [h] at hs'; dsimp at hs'; omega
          have hne2 : s' ≠ ⟨(0, s.1.2.1 - 1, G.K - s.1.2.1 + 1), by dsimp only; omega⟩ :=
            fun h ↦ by rw [h] at hs'; dsimp at hs'; omega
          simp [hne1, hne2]
    · by_cases h0z : s.1.1 = 0
      · have hs_eq : s = terminalState G.K 2 := by
          apply Subtype.ext; ext <;> simp [terminalState_two] <;> omega
        exact absurd (hs_eq ▸ terminalState_mem_terminalSet G.K 2) ht
      · by_cases h2z : s.1.2.2 = 0
        · have hs_eq : s = terminalState G.K 0 := by
            apply Subtype.ext; ext <;> simp [terminalState_zero] <;> omega
          exact absurd (hs_eq ▸ terminalState_mem_terminalSet G.K 0) ht
        · have hs_eq : s = ⟨(s.1.1, 0, G.K - s.1.1), by dsimp only; omega⟩ := by
            apply Subtype.ext; dsimp only; ext <;> simp <;> omega
          rw [hs_eq, transitionMatrix_boundary13 G x (by omega) (by omega) s']
          have hne1 : s' ≠ ⟨(s.1.1 + 1, 0, G.K - s.1.1 - 1), by dsimp only; omega⟩ :=
            fun h ↦ by rw [h] at hs'; dsimp at hs'; omega
          have hne2 : s' ≠ ⟨(s.1.1 - 1, 0, G.K - s.1.1 + 1), by dsimp only; omega⟩ :=
            fun h ↦ by rw [h] at hs'; dsimp at hs'; omega
          simp [hne1, hne2]
    · by_cases h0z : s.1.1 = 0
      · have hs_eq : s = terminalState G.K 1 := by
          apply Subtype.ext; ext <;> simp [terminalState_one] <;> omega
        exact absurd (hs_eq ▸ terminalState_mem_terminalSet G.K 1) ht
      · by_cases h1z : s.1.2.1 = 0
        · have hs_eq : s = terminalState G.K 0 := by
            apply Subtype.ext; ext <;> simp [terminalState_zero] <;> omega
          exact absurd (hs_eq ▸ terminalState_mem_terminalSet G.K 0) ht
        · have hs_eq : s = ⟨(s.1.1, G.K - s.1.1, 0), by dsimp only; omega⟩ := by
            apply Subtype.ext; dsimp only; ext <;> simp <;> omega
          rw [hs_eq, transitionMatrix_boundary12 G x (by omega) (by omega) s']
          have hne1 : s' ≠ ⟨(s.1.1 + 1, G.K - s.1.1 - 1, 0), by dsimp only; omega⟩ :=
            fun h ↦ by rw [h] at hs'; dsimp at hs'; omega
          have hne2 : s' ≠ ⟨(s.1.1 - 1, G.K - s.1.1 + 1, 0), by dsimp only; omega⟩ :=
            fun h ↦ by rw [h] at hs'; dsimp at hs'; omega
          simp [hne1, hne2]

private lemma pow_transitionMatrix_eq_zero_of_cap_zero_pos (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3) (t : ℕ) {s s' : State G.K}
    (hs : cap s n = 0) (hs' : 0 < cap s' n) :
    (transitionMatrix G x ^ t) s s' = 0 := by
  induction t generalizing s with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hne : s ≠ s' := fun h ↦ by subst h; omega
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : cap u n = 0
    · rw [ih hu, mul_zero]
    · rw [transitionMatrix_eq_zero_of_cap_zero_pos G x n hs (Nat.pos_of_ne_zero hu), zero_mul]

/-- Once player $n$ has zero capital, their stationary expected payoff is $0$. -/
theorem stationaryPayoff_eq_zero_of_cap_eq_zero (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) {s : State G.K} (hs : cap s n = 0) :
    stationaryPayoff G x n s = 0 := by
  have hK : 0 < cap (terminalState G.K n) n := by
    rw [cap_terminalState_self]
    have := G.hK
    omega
  have hlim := tendsto_pow_terminal_stationaryPayoff G x n s
  simp_rw [pow_transitionMatrix_eq_zero_of_cap_zero_pos G x n _ hs hK] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Equation (`eq04002`): $V_1(0, s_2, K - s_2) = 0$ for all $0 \le s_2 \le K$. -/
theorem stationaryPayoff_zero_cap_one (G : GameParams) (x : StationaryProfile G.K)
    {s₂ : ℕ} (hs₂ : s₂ ≤ G.K) :
    stationaryPayoff G x 0 ⟨(0, s₂, G.K - s₂), by dsimp only; omega⟩ = 0 :=
  stationaryPayoff_eq_zero_of_cap_eq_zero G x 0 (by simp)

/-- Equation (`eq04003`): boundary payoff recurrence for $V_1(s_1, K - s_1, 0)$ when
$1 \le s_1 \le K - 1$. -/
theorem stationaryPayoff_boundary12 (G : GameParams) (x : StationaryProfile G.K)
    {s₁ : ℕ} (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < G.K) :
    stationaryPayoff G x 0 ⟨(s₁, G.K - s₁, 0), by dsimp only; omega⟩ =
      G.p₁ * stationaryPayoff G x 0 ⟨(s₁ + 1, G.K - s₁ - 1, 0), by dsimp only; omega⟩ +
      (1 - G.p₁) * stationaryPayoff G x 0 ⟨(s₁ - 1, G.K - s₁ + 1, 0), by dsimp only; omega⟩ := by
  rw [stationaryPayoff_step_eq]
  simp_rw [transitionMatrix_boundary12 G x hs₁_pos hs₁_lt, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  repeat (first | apply congrArg₂ (· + ·) |
    exact sum_ite_eq_univ ⟨_, by dsimp only; omega⟩ (fun u ↦ _ * stationaryPayoff G x _ u))

/-- Repaired equation (`eq04004`): boundary payoff recurrence for $V_1(s_1, 0, K - s_1)$ when
$1 \le s_1 \le K - 1$, with the true win probability $p_3 = p_{31}$ in place of the paper's
printed typo $p_1$. -/
theorem stationaryPayoff_boundary13 (G : GameParams) (x : StationaryProfile G.K)
    {s₁ : ℕ} (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < G.K) :
    stationaryPayoff G x 0 ⟨(s₁, 0, G.K - s₁), by dsimp only; omega⟩ =
      (1 - G.p₃) * stationaryPayoff G x 0 ⟨(s₁ + 1, 0, G.K - s₁ - 1), by dsimp only; omega⟩ +
      G.p₃ * stationaryPayoff G x 0 ⟨(s₁ - 1, 0, G.K - s₁ + 1), by dsimp only; omega⟩ := by
  rw [stationaryPayoff_step_eq]
  simp_rw [transitionMatrix_boundary13 G x hs₁_pos hs₁_lt, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  repeat (first | apply congrArg₂ (· + ·) |
    exact sum_ite_eq_univ ⟨_, by dsimp only; omega⟩ (fun u ↦ _ * stationaryPayoff G x _ u))

/-- Boundary payoff recurrence along the $(0, s_2, K - s_2)$ edge for $1 \le s_2 \le K - 1$. -/
theorem stationaryPayoff_boundary23 (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) {s₂ : ℕ} (hs₂_pos : 0 < s₂) (hs₂_lt : s₂ < G.K) :
    stationaryPayoff G x n ⟨(0, s₂, G.K - s₂), by dsimp only; omega⟩ =
      G.p₂ * stationaryPayoff G x n ⟨(0, s₂ + 1, G.K - s₂ - 1), by dsimp only; omega⟩ +
      (1 - G.p₂) * stationaryPayoff G x n ⟨(0, s₂ - 1, G.K - s₂ + 1), by dsimp only; omega⟩ := by
  rw [stationaryPayoff_step_eq]
  simp_rw [transitionMatrix_boundary23 G x hs₂_pos hs₂_lt, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  repeat (first | apply congrArg₂ (· + ·) |
    exact sum_ite_eq_univ ⟨_, by dsimp only; omega⟩ (fun u ↦ _ * stationaryPayoff G x _ u))

/-- Equation (`eq04006`): interior payoff recurrence for $V_n(s_1, s_2, s_3)$ when
$\mathbf{s} \in S_i$. -/
theorem stationaryPayoff_interior_eq (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) {s : State G.K} (hs : IsInterior s) :
    let si : {s : State G.K // IsInterior s} := ⟨s, hs⟩
    have h1 : 0 < s.1.1 := (isInterior_def s ▸ hs).1
    have h2 : 0 < s.1.2.1 := (isInterior_def s ▸ hs).2.1
    have h3 : 0 < s.1.2.2 := (isInterior_def s ▸ hs).2.2
    stationaryPayoff G x n s =
      (x.x₁ si + (1 - x.x₂ si)) / 3 * G.p₁ *
        stationaryPayoff G x n ⟨(s.1.1 + 1, s.1.2.1 - 1, s.1.2.2), by dsimp only; omega⟩ +
      (x.x₁ si + (1 - x.x₂ si)) / 3 * (1 - G.p₁) *
        stationaryPayoff G x n ⟨(s.1.1 - 1, s.1.2.1 + 1, s.1.2.2), by dsimp only; omega⟩ +
      (x.x₂ si + (1 - x.x₃ si)) / 3 * G.p₂ *
        stationaryPayoff G x n ⟨(s.1.1, s.1.2.1 + 1, s.1.2.2 - 1), by dsimp only; omega⟩ +
      (x.x₂ si + (1 - x.x₃ si)) / 3 * (1 - G.p₂) *
        stationaryPayoff G x n ⟨(s.1.1, s.1.2.1 - 1, s.1.2.2 + 1), by dsimp only; omega⟩ +
      (x.x₃ si + (1 - x.x₁ si)) / 3 * G.p₃ *
        stationaryPayoff G x n ⟨(s.1.1 - 1, s.1.2.1, s.1.2.2 + 1), by dsimp only; omega⟩ +
      (x.x₃ si + (1 - x.x₁ si)) / 3 * (1 - G.p₃) *
        stationaryPayoff G x n ⟨(s.1.1 + 1, s.1.2.1, s.1.2.2 - 1), by dsimp only; omega⟩ := by
  dsimp only
  rw [stationaryPayoff_step_eq]
  have htrans := transitionMatrix_interior_eq G x hs
  dsimp only at htrans
  simp_rw [htrans, add_mul, ite_mul, zero_mul]
  simp only [Finset.sum_add_distrib]
  have hsum := s.2
  have h1 := (isInterior_def s ▸ hs).1
  have h2 := (isInterior_def s ▸ hs).2.1
  have h3 := (isInterior_def s ▸ hs).2.2
  repeat (first | apply congrArg₂ (· + ·) |
    exact sum_ite_eq_univ ⟨_, by dsimp only; omega⟩ (fun u ↦ _ * stationaryPayoff G x _ u))

/-- Concrete counterexample showing that the literal printed equation (`eq04004`) in Section 4.1
(which prints $p_1$ instead of $p_3$ on the second term) is false for $K = 3$ and
$(p_1, p_2, p_3) = (1/4, 1/2, 3/4)$ at state $(2, 0, 1)$. -/
theorem literal_eq04004_false :
    ∃ (G : GameParams) (x : StationaryProfile G.K) (s₁ : ℕ)
      (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < G.K),
      stationaryPayoff G x 0 ⟨(s₁, 0, G.K - s₁), by dsimp only; omega⟩ ≠
        (1 - G.p₃) * stationaryPayoff G x 0 ⟨(s₁ + 1, 0, G.K - s₁ - 1), by dsimp only; omega⟩ +
        G.p₁ * stationaryPayoff G x 0 ⟨(s₁ - 1, 0, G.K - s₁ + 1), by dsimp only; omega⟩ := by
  let G : GameParams :=
    { p₁ := 1 / 4
      p₂ := 1 / 2
      p₃ := 3 / 4
      hp₁ := by norm_num
      hp₂ := by norm_num
      hp₃ := by norm_num
      K := 3
      hK := le_rfl }
  let x : StationaryProfile G.K :=
    { x₁ := fun _ ↦ 1 / 2
      x₂ := fun _ ↦ 1 / 2
      x₃ := fun _ ↦ 1 / 2
      hx₁ := fun _ ↦ by norm_num
      hx₂ := fun _ ↦ by norm_num
      hx₃ := fun _ ↦ by norm_num }
  refine ⟨G, x, 2, by decide, by decide, ?_⟩
  have h21 := stationaryPayoff_boundary13 G x (s₁ := 2) (by decide) (by decide)
  have h12 := stationaryPayoff_boundary13 G x (s₁ := 1) (by decide) (by decide)
  have h21' :
      stationaryPayoff G x 0 ⟨(2, 0, 1), by decide⟩ =
        (1 - G.p₃) * stationaryPayoff G x 0 (terminalState G.K 0) +
        G.p₃ * stationaryPayoff G x 0 ⟨(1, 0, 2), by decide⟩ := by
    simpa [G] using h21
  have h12' :
      stationaryPayoff G x 0 ⟨(1, 0, 2), by decide⟩ =
        (1 - G.p₃) * stationaryPayoff G x 0 ⟨(2, 0, 1), by decide⟩ +
        G.p₃ * stationaryPayoff G x 0 (terminalState G.K 2) := by
    simpa [G] using h12
  rw [stationaryPayoff_terminal_self] at h21'
  rw [stationaryPayoff_terminal_of_ne G x (by decide : (2 : Fin 3) ≠ 0)] at h12'
  have hv12_ne : stationaryPayoff G x 0 ⟨(1, 0, 2), by decide⟩ ≠ 0 := by
    intro hzero
    dsimp [G] at h21' h12'
    linarith
  have hK : G.K = 3 := rfl
  have hlhs :
      stationaryPayoff G x 0 ⟨(2, 0, G.K - 2), by dsimp only; omega⟩ =
        (1 - G.p₃) * 1 + G.p₃ * stationaryPayoff G x 0 ⟨(1, 0, 2), by decide⟩ := by
    have hs21 :
        stationaryPayoff G x 0 ⟨(2, 0, G.K - 2), by dsimp only; omega⟩ =
          stationaryPayoff G x 0 ⟨(2, 0, 1), by decide⟩ := by
      congr 1
    rw [hs21, h21']
  have hrhs :
      (1 - G.p₃) * stationaryPayoff G x 0 ⟨(2 + 1, 0, G.K - 2 - 1), by dsimp only; omega⟩ +
        G.p₁ * stationaryPayoff G x 0 ⟨(2 - 1, 0, G.K - 2 + 1), by dsimp only; omega⟩ =
      (1 - G.p₃) * 1 + G.p₁ * stationaryPayoff G x 0 ⟨(1, 0, 2), by decide⟩ := by
    have ht0 :
        stationaryPayoff G x 0 ⟨(2 + 1, 0, G.K - 2 - 1), by dsimp only; omega⟩ =
          stationaryPayoff G x 0 (terminalState G.K 0) := by
      congr 1
      apply Subtype.ext
      simp [hK, terminalState_zero]
    have hs12 :
        stationaryPayoff G x 0 ⟨(2 - 1, 0, G.K - 2 + 1), by dsimp only; omega⟩ =
          stationaryPayoff G x 0 ⟨(1, 0, 2), by decide⟩ := by
      congr 1
    rw [ht0, stationaryPayoff_terminal_self, hs12]
  rw [hlhs, hrhs]
  intro heq
  have hp : G.p₃ = G.p₁ := mul_right_cancel₀ hv12_ne (by linarith)
  dsimp [G] at hp
  norm_num at hp

/-- Truncated transition matrix $\widetilde{\Pi}(\mathbf{x})$ obtained by zeroing out the rows
corresponding to terminal states $S_\tau$. -/
@[expose] noncomputable def truncatedTransitionMatrix (G : GameParams) (x : StationaryProfile G.K) :
    Matrix (State G.K) (State G.K) ℝ :=
  Matrix.of fun s s' ↦ if s ∈ terminalSet G.K then 0 else transitionMatrix G x s s'

lemma truncatedTransitionMatrix_def (G : GameParams) (x : StationaryProfile G.K) :
    truncatedTransitionMatrix G x =
      Matrix.of fun s s' ↦ if s ∈ terminalSet G.K then 0 else transitionMatrix G x s s' :=
  rfl

@[simp]
lemma truncatedTransitionMatrix_apply (G : GameParams) (x : StationaryProfile G.K)
    (s s' : State G.K) :
    truncatedTransitionMatrix G x s s' =
      if s ∈ terminalSet G.K then 0 else transitionMatrix G x s s' :=
  rfl

/-- Terminal boundary vector $\mathbf{b}_n$ taking value $1$ at `terminalState K n` and $0$
elsewhere. -/
@[expose] def payoffBoundaryVec (K : ℕ) (n : Fin 3) : State K → ℝ :=
  fun s ↦ if s = terminalState K n then 1 else 0

lemma payoffBoundaryVec_def (K : ℕ) (n : Fin 3) :
    payoffBoundaryVec K n = fun s ↦ if s = terminalState K n then 1 else 0 :=
  rfl

@[simp]
lemma payoffBoundaryVec_apply (K : ℕ) (n : Fin 3) (s : State K) :
    payoffBoundaryVec K n s = if s = terminalState K n then 1 else 0 :=
  rfl

/-- Equation (`eq04008b`): $\mathbf{V}_n = \widetilde{\Pi}(\mathbf{x})\mathbf{V}_n +
\mathbf{b}_n$. -/
theorem stationaryPayoff_eq_truncated_mulVec_add (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) :
    stationaryPayoff G x n =
      truncatedTransitionMatrix G x *ᵥ stationaryPayoff G x n + payoffBoundaryVec G.K n := by
  ext s
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply,
    payoffBoundaryVec_apply]
  by_cases ht : s ∈ terminalSet G.K
  · rw [mem_terminalSet_iff] at ht
    rcases ht with ⟨m, rfl⟩
    simp only [terminalState_mem_terminalSet, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      zero_add]
    by_cases hmn : m = n
    · subst hmn
      simp [stationaryPayoff_terminal_self]
    · have hne : terminalState G.K m ≠ terminalState G.K n :=
        fun h ↦ hmn (terminalState_injective (by have := G.hK; omega) h)
      simp [hne, stationaryPayoff_terminal_of_ne G x hmn]
  · have hne : s ≠ terminalState G.K n := fun h ↦ ht (h ▸ terminalState_mem_terminalSet G.K n)
    simp only [ht, ↓reduceIte, hne, add_zero]
    exact stationaryPayoff_step_eq G x n s

/-! ### Section 4.2: Communication, Absorption, and Fundamental Matrix -/

/-- Minimum off-diagonal pairwise win probability
$\delta = \min_{m \ne n} p_{mn} \in (0, 1)$. -/
noncomputable def minPairProb (G : GameParams) : ℝ :=
  min (min G.p₁ (1 - G.p₁)) (min (min G.p₂ (1 - G.p₂)) (min G.p₃ (1 - G.p₃)))

lemma minPairProb_pos (G : GameParams) : 0 < minPairProb G := by
  dsimp only [minPairProb]
  refine lt_min (lt_min G.hp₁.1 (by linarith [G.hp₁.2]))
    (lt_min (lt_min G.hp₂.1 (by linarith [G.hp₂.2])) (lt_min G.hp₃.1 (by linarith [G.hp₃.2])))

lemma minPairProb_le_pairWinProb (G : GameParams) {m n : Fin 3} (hmn : m ≠ n) :
    minPairProb G ≤ pairWinProb G m n := by
  dsimp only [minPairProb]
  fin_cases m <;> fin_cases n <;> simp_all [min_le_iff]

lemma minPairProb_lt_one (G : GameParams) : minPairProb G < 1 :=
  lt_of_le_of_lt
    (pairWinProb_zero_one G ▸ minPairProb_le_pairWinProb G (m := 0) (n := 1) (by decide))
    G.hp₁.2

private lemma interior_step_ge_of_unique (G : GameParams) (x : StationaryProfile G.K)
    {s s' : State G.K} (c p : ℝ) (hc : 1 / 6 ≤ c) (hp : minPairProb G ≤ p)
    (heq : transitionMatrix G x s s' = c * p) :
    minPairProb G / 6 ≤ transitionMatrix G x s s' := by
  rw [heq]
  calc minPairProb G / 6 = (1 / 6) * minPairProb G := by ring
    _ ≤ c * p := mul_le_mul hc hp (le_of_lt (minPairProb_pos G)) (by linarith)

private lemma ite_zero_of_ne {K : ℕ} {a b : State K} [Decidable (a = b)]
    (h : a.1.1 ≠ b.1.1 ∨ a.1.2.1 ≠ b.1.2.1 ∨ a.1.2.2 ≠ b.1.2.2) (v : ℝ) :
    (if a = b then v else 0) = 0 :=
  ite_eq_right_iff.mpr fun hab ↦ False.elim (by subst hab; rcases h with h | h | h <;> exact h rfl)

private lemma minPairProb_div_six_le_pairWinProb (G : GameParams) {m n : Fin 3} (hmn : m ≠ n) :
    minPairProb G / 6 ≤ pairWinProb G m n :=
  le_trans (by linarith [minPairProb_pos G]) (minPairProb_le_pairWinProb G hmn)

private lemma single_step_cap_increase_interior (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} (hs : IsInterior s) (n : Fin 3) :
    ∃ s' : State G.K,
      cap s' n = cap s n + 1 ∧ minPairProb G / 6 ≤ transitionMatrix G x s s' := by
  have h1 : 0 < s.1.1 := (isInterior_def s ▸ hs).1
  have h2 : 0 < s.1.2.1 := (isInterior_def s ▸ hs).2.1
  have h3 : 0 < s.1.2.2 := (isInterior_def s ▸ hs).2.2
  have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = G.K := s.2
  let si : {s : State G.K // IsInterior s} := ⟨s, hs⟩
  have hx1 := x.hx₁ si
  have hx2 := x.hx₂ si
  have hx3 := x.hx₃ si
  have htrans := transitionMatrix_interior_eq G x hs
  dsimp only at htrans
  have hl : ∀ {a b : State G.K} [Decidable (a = b)] {v : ℝ},
      a.1.1 ≠ b.1.1 → (if a = b then v else 0) = 0 := fun h ↦ ite_zero_of_ne (Or.inl h) _
  have hm : ∀ {a b : State G.K} [Decidable (a = b)] {v : ℝ},
      a.1.2.1 ≠ b.1.2.1 → (if a = b then v else 0) = 0 :=
    fun h ↦ ite_zero_of_ne (Or.inr (Or.inl h)) _
  fin_cases n <;> simp only [cap_def]
  · by_cases hhalf : (1 / 2 : ℝ) ≤ x.x₁ si
    · refine ⟨⟨(s.1.1 + 1, s.1.2.1 - 1, s.1.2.2), by dsimp only; omega⟩, rfl, ?_⟩
      refine interior_step_ge_of_unique G x ((x.x₁ si + (1 - x.x₂ si)) / 3) G.p₁
        (by linarith [hx2.2]) (pairWinProb_zero_one G ▸ minPairProb_le_pairWinProb G (by decide)) ?_
      rw [htrans]; simp only [↓reduceIte]
      rw [hl (by dsimp only; omega), hl (by dsimp only; omega), hl (by dsimp only; omega),
        hl (by dsimp only; omega), hm (by dsimp only; omega)]; simp [si]
    · refine ⟨⟨(s.1.1 + 1, s.1.2.1, s.1.2.2 - 1), by dsimp only; omega⟩, rfl, ?_⟩
      refine interior_step_ge_of_unique G x ((x.x₃ si + (1 - x.x₁ si)) / 3) (1 - G.p₃)
        (by linarith [hx3.1]) (pairWinProb_zero_two G ▸ minPairProb_le_pairWinProb G (by decide)) ?_
      rw [htrans]; simp only [↓reduceIte]
      rw [hm (by dsimp only; omega), hl (by dsimp only; omega), hl (by dsimp only; omega),
        hl (by dsimp only; omega), hl (by dsimp only; omega)]; simp [si]
  · by_cases hhalf : (1 / 2 : ℝ) ≤ x.x₂ si
    · refine ⟨⟨(s.1.1, s.1.2.1 + 1, s.1.2.2 - 1), by dsimp only; omega⟩, rfl, ?_⟩
      refine interior_step_ge_of_unique G x ((x.x₂ si + (1 - x.x₃ si)) / 3) G.p₂
        (by linarith [hx3.2]) (pairWinProb_one_two G ▸ minPairProb_le_pairWinProb G (by decide)) ?_
      rw [htrans]; simp only [↓reduceIte]
      rw [hl (by dsimp only; omega), hl (by dsimp only; omega), hm (by dsimp only; omega),
        hl (by dsimp only; omega), hl (by dsimp only; omega)]; simp [si]
    · refine ⟨⟨(s.1.1 - 1, s.1.2.1 + 1, s.1.2.2), by dsimp only; omega⟩, rfl, ?_⟩
      refine interior_step_ge_of_unique G x ((x.x₁ si + (1 - x.x₂ si)) / 3) (1 - G.p₁)
        (by linarith [hx1.1]) (pairWinProb_one_zero G ▸ minPairProb_le_pairWinProb G (by decide)) ?_
      rw [htrans]; simp only [↓reduceIte]
      rw [hl (by dsimp only; omega), hl (by dsimp only; omega), hl (by dsimp only; omega),
        hm (by dsimp only; omega), hl (by dsimp only; omega)]; simp [si]
  · by_cases hhalf : (1 / 2 : ℝ) ≤ x.x₃ si
    · refine ⟨⟨(s.1.1 - 1, s.1.2.1, s.1.2.2 + 1), by dsimp only; omega⟩, rfl, ?_⟩
      refine interior_step_ge_of_unique G x ((x.x₃ si + (1 - x.x₁ si)) / 3) G.p₃
        (by linarith [hx1.2]) (pairWinProb_two_zero G ▸ minPairProb_le_pairWinProb G (by decide)) ?_
      rw [htrans]; simp only [↓reduceIte]
      rw [hl (by dsimp only; omega), hm (by dsimp only; omega), hl (by dsimp only; omega),
        hl (by dsimp only; omega), hl (by dsimp only; omega)]; simp [si]
    · refine ⟨⟨(s.1.1, s.1.2.1 - 1, s.1.2.2 + 1), by dsimp only; omega⟩, rfl, ?_⟩
      refine interior_step_ge_of_unique G x ((x.x₂ si + (1 - x.x₃ si)) / 3) (1 - G.p₂)
        (by linarith [hx2.1]) (pairWinProb_two_one G ▸ minPairProb_le_pairWinProb G (by decide)) ?_
      rw [htrans]; simp only [↓reduceIte]
      rw [hl (by dsimp only; omega), hl (by dsimp only; omega), hm (by dsimp only; omega),
        hl (by dsimp only; omega), hl (by dsimp only; omega)]; simp [si]

private lemma single_step_cap_increase_of_pos (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} {n : Fin 3} (hn_pos : 0 < cap s n) (hn_lt : cap s n < G.K) :
    ∃ s' : State G.K,
      cap s' n = cap s n + 1 ∧ minPairProb G / 6 ≤ transitionMatrix G x s s' := by
  by_cases hs : IsInterior s
  · exact single_step_cap_increase_interior G x hs n
  · have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = G.K := s.2
    have hK := G.hK
    have hl : ∀ {a b : State G.K} [Decidable (a = b)] {v : ℝ},
        a.1.1 ≠ b.1.1 → (if a = b then v else 0) = 0 := fun h ↦ ite_zero_of_ne (Or.inl h) _
    have hm : ∀ {a b : State G.K} [Decidable (a = b)] {v : ℝ},
        a.1.2.1 ≠ b.1.2.1 → (if a = b then v else 0) = 0 :=
      fun h ↦ ite_zero_of_ne (Or.inr (Or.inl h)) _
    rw [isInterior_def] at hs
    push Not at hs
    fin_cases n <;> simp only [cap_def] at hn_pos hn_lt ⊢
    · by_cases h2z : s.1.2.2 = 0
      · have hs_eq : s = ⟨(s.1.1, G.K - s.1.1, 0), by dsimp only; omega⟩ := by
          apply Subtype.ext; ext <;> simp <;> omega
        refine ⟨⟨(s.1.1 + 1, G.K - s.1.1 - 1, 0), by dsimp only; omega⟩, rfl, ?_⟩
        conv_rhs => pattern (transitionMatrix G x s); rw [hs_eq]
        rw [transitionMatrix_boundary12 G x hn_pos hn_lt]; simp only [↓reduceIte]
        rw [hl (by dsimp only; omega), add_zero]
        exact pairWinProb_zero_one G ▸
          minPairProb_div_six_le_pairWinProb G (m := 0) (n := 1) (by decide)
      · have h1z : s.1.2.1 = 0 := by
          by_contra h; have := hs hn_pos (Nat.pos_of_ne_zero h); omega
        have hs_eq : s = ⟨(s.1.1, 0, G.K - s.1.1), by dsimp only; omega⟩ := by
          apply Subtype.ext; ext <;> simp <;> omega
        refine ⟨⟨(s.1.1 + 1, 0, G.K - s.1.1 - 1), by dsimp only; omega⟩, rfl, ?_⟩
        conv_rhs => pattern (transitionMatrix G x s); rw [hs_eq]
        rw [transitionMatrix_boundary13 G x hn_pos hn_lt]; simp only [↓reduceIte]
        rw [hl (by dsimp only; omega), add_zero]
        exact pairWinProb_zero_two G ▸
          minPairProb_div_six_le_pairWinProb G (m := 0) (n := 2) (by decide)
    · by_cases h2z : s.1.2.2 = 0
      · have hs_eq : s = ⟨(G.K - s.1.2.1, s.1.2.1, 0), by dsimp only; omega⟩ := by
          apply Subtype.ext; ext <;> simp <;> omega
        refine ⟨⟨(G.K - s.1.2.1 - 1, s.1.2.1 + 1, 0), by dsimp only; omega⟩, rfl, ?_⟩
        conv_rhs => pattern (transitionMatrix G x s); rw [hs_eq]
        have hb := transitionMatrix_boundary12 G x (s₁ := G.K - s.1.2.1) (by omega) (by omega)
        simp only [Nat.sub_sub_self (by omega : s.1.2.1 ≤ G.K)] at hb
        rw [hb]; simp only [↓reduceIte]; rw [hl (by dsimp only; omega), zero_add]
        exact pairWinProb_one_zero G ▸
          minPairProb_div_six_le_pairWinProb G (m := 1) (n := 0) (by decide)
      · have h0z : s.1.1 = 0 := by
          by_contra h; have := hs (Nat.pos_of_ne_zero h) hn_pos; omega
        have hs_eq : s = ⟨(0, s.1.2.1, G.K - s.1.2.1), by dsimp only; omega⟩ := by
          apply Subtype.ext; ext <;> simp <;> omega
        refine ⟨⟨(0, s.1.2.1 + 1, G.K - s.1.2.1 - 1), by dsimp only; omega⟩, rfl, ?_⟩
        conv_rhs => pattern (transitionMatrix G x s); rw [hs_eq]
        rw [transitionMatrix_boundary23 G x hn_pos hn_lt]; simp only [↓reduceIte]
        rw [hm (by dsimp only; omega), add_zero]
        exact pairWinProb_one_two G ▸
          minPairProb_div_six_le_pairWinProb G (m := 1) (n := 2) (by decide)
    · by_cases h1z : s.1.2.1 = 0
      · have hs_eq : s = ⟨(G.K - s.1.2.2, 0, s.1.2.2), by dsimp only; omega⟩ := by
          apply Subtype.ext; ext <;> simp <;> omega
        refine ⟨⟨(G.K - s.1.2.2 - 1, 0, s.1.2.2 + 1), by dsimp only; omega⟩, rfl, ?_⟩
        conv_rhs => pattern (transitionMatrix G x s); rw [hs_eq]
        have hb := transitionMatrix_boundary13 G x (s₁ := G.K - s.1.2.2) (by omega) (by omega)
        simp only [Nat.sub_sub_self (by omega : s.1.2.2 ≤ G.K)] at hb
        rw [hb]; simp only [↓reduceIte]; rw [hl (by dsimp only; omega), zero_add]
        exact pairWinProb_two_zero G ▸
          minPairProb_div_six_le_pairWinProb G (m := 2) (n := 0) (by decide)
      · have h0z : s.1.1 = 0 := by
          by_contra h; have := hs (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero h1z); omega
        have hs_eq : s = ⟨(0, G.K - s.1.2.2, s.1.2.2), by dsimp only; omega⟩ := by
          apply Subtype.ext; ext <;> simp <;> omega
        refine ⟨⟨(0, G.K - s.1.2.2 - 1, s.1.2.2 + 1), by dsimp only; omega⟩, rfl, ?_⟩
        conv_rhs => pattern (transitionMatrix G x s); rw [hs_eq]
        have hb := transitionMatrix_boundary23 G x (s₂ := G.K - s.1.2.2) (by omega) (by omega)
        simp only [Nat.sub_sub_self (by omega : s.1.2.2 ≤ G.K)] at hb
        rw [hb]; simp only [↓reduceIte]; rw [hm (by dsimp only; omega), zero_add]
        exact pairWinProb_two_one G ▸
          minPairProb_div_six_le_pairWinProb G (m := 2) (n := 1) (by decide)

private lemma isStochasticMatrix_transitionMatrix_pow (G : GameParams) (x : StationaryProfile G.K)
    (t : ℕ) : ProbabilityTheory.IsStochasticMatrix (transitionMatrix G x ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact ProbabilityTheory.isStochasticMatrix_one
  | succ _ ih => rw [pow_succ]; exact ih.mul (isStochasticMatrix_transitionMatrix G x)

private lemma exists_pow_cap_ge_of_pos (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} {n : Fin 3} (hn_pos : 0 < cap s n) (k : ℕ) :
    ∃ s' : State G.K, min G.K (cap s n + k) ≤ cap s' n ∧
      (minPairProb G / 6) ^ k ≤ (transitionMatrix G x ^ k) s s' := by
  induction k with
  | zero => refine ⟨s, by simp, ?_⟩; rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | succ k ih =>
    rcases ih with ⟨u, hcap_u, hprob_u⟩
    have hu_pos : 0 < cap u n := by
      have : 1 ≤ min G.K (cap s n + k) := by have := G.hK; omega
      omega
    have hstep_pos : 0 ≤ minPairProb G / 6 :=
      div_nonneg (le_of_lt (minPairProb_pos G)) (by norm_num)
    by_cases hu_eq : cap u n = G.K
    · refine ⟨u, by omega, ?_⟩
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      calc (minPairProb G / 6) ^ k * (minPairProb G / 6)
          ≤ (transitionMatrix G x ^ k) s u * 1 := by
            refine mul_le_mul hprob_u ?_ hstep_pos
              ((isStochasticMatrix_transitionMatrix_pow G x k).nonneg s u)
            linarith [minPairProb_lt_one G]
        _ = (transitionMatrix G x ^ k) s u * transitionMatrix G x u u := by
            have hu_term : u = terminalState G.K n := by
              apply Subtype.ext; have hsum := u.2
              fin_cases n <;> simp at hu_eq <;> ext <;> simp <;> omega
            rw [hu_term, transitionMatrix_terminal]; simp
        _ ≤ ∑ w : State G.K, (transitionMatrix G x ^ k) s w * transitionMatrix G x w u :=
            Finset.single_le_sum
              (fun w _ ↦ mul_nonneg ((isStochasticMatrix_transitionMatrix_pow G x k).nonneg s w)
                ((isStochasticMatrix_transitionMatrix G x).nonneg w u))
              (Finset.mem_univ u)
    · have hu_lt : cap u n < G.K := lt_of_le_of_ne (cap_le u n) hu_eq
      rcases single_step_cap_increase_of_pos G x hu_pos hu_lt with ⟨v, hv_cap, hv_prob⟩
      refine ⟨v, by omega, ?_⟩
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      calc (minPairProb G / 6) ^ k * (minPairProb G / 6)
          ≤ (transitionMatrix G x ^ k) s u * transitionMatrix G x u v :=
            mul_le_mul hprob_u hv_prob hstep_pos
              ((isStochasticMatrix_transitionMatrix_pow G x k).nonneg s u)
        _ ≤ ∑ w : State G.K, (transitionMatrix G x ^ k) s w * transitionMatrix G x w v :=
            Finset.single_le_sum
              (fun w _ ↦ mul_nonneg ((isStochasticMatrix_transitionMatrix_pow G x k).nonneg s w)
                ((isStochasticMatrix_transitionMatrix G x).nonneg w v))
              (Finset.mem_univ u)

/-- Lower bound on the $K$-step probability of reaching player $n$'s winning terminal state from
any state in which player $n$ has positive initial capital. -/
theorem pow_K_terminal_ge_of_cap_pos (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} {n : Fin 3} (hn_pos : 0 < cap s n) :
    (minPairProb G / 6) ^ G.K ≤ (transitionMatrix G x ^ G.K) s (terminalState G.K n) := by
  rcases exists_pow_cap_ge_of_pos G x hn_pos G.K with ⟨s', hs'_cap, hs'_prob⟩
  have hmin : min G.K (cap s n + G.K) = G.K := Nat.min_eq_left (by omega)
  rw [hmin] at hs'_cap
  have hs'_eq : s' = terminalState G.K n := by
    have hle : cap s' n ≤ G.K := cap_le s' n
    have heq : cap s' n = G.K := le_antisymm hle hs'_cap
    apply Subtype.ext
    have hsum := s'.2
    fin_cases n <;> simp at heq <;> ext <;> simp <;> omega
  rwa [hs'_eq] at hs'_prob

/-- Proposition (`prop04002`): every interior state $\mathbf{s} \in S_i$ communicates in $K$ steps
with all three terminal states $(K, 0, 0), (0, K, 0), (0, 0, K)$. -/
theorem exists_pow_terminal_pos (G : GameParams) (x : StationaryProfile G.K)
    {s : State G.K} (hs : IsInterior s) (n : Fin 3) :
    0 < (transitionMatrix G x ^ G.K) s (terminalState G.K n) := by
  have hpos : 0 < (minPairProb G / 6) ^ G.K :=
    pow_pos (div_pos (minPairProb_pos G) (by norm_num)) G.K
  exact lt_of_lt_of_le hpos
    (pow_K_terminal_ge_of_cap_pos G x ((isInterior_iff_forall_cap_pos s).mp hs n))

/-- Subtype of nonterminal states $S \setminus S_\tau$. -/
abbrev NonterminalState (K : ℕ) := {s : State K // s ∉ terminalSet K}

/-- Transient submatrix $U(\mathbf{x})$ indexed by nonterminal states $S \setminus S_\tau$. -/
@[expose] noncomputable def transientMatrix (G : GameParams) (x : StationaryProfile G.K) :
    Matrix (NonterminalState G.K) (NonterminalState G.K) ℝ :=
  Matrix.of fun u v ↦ transitionMatrix G x u.1 v.1

lemma transientMatrix_def (G : GameParams) (x : StationaryProfile G.K) :
    transientMatrix G x = Matrix.of fun u v ↦ transitionMatrix G x u.1 v.1 :=
  rfl

@[simp]
lemma transientMatrix_apply (G : GameParams) (x : StationaryProfile G.K)
    (u v : NonterminalState G.K) :
    transientMatrix G x u v = transitionMatrix G x u.1 v.1 :=
  rfl

/-- Absorption submatrix $W(\mathbf{x})$ from nonterminal states $S \setminus S_\tau$ into the
three terminal states. -/
@[expose] noncomputable def absorptionMatrix (G : GameParams) (x : StationaryProfile G.K) :
    Matrix (NonterminalState G.K) (Fin 3) ℝ :=
  Matrix.of fun u n ↦ transitionMatrix G x u.1 (terminalState G.K n)

lemma absorptionMatrix_def (G : GameParams) (x : StationaryProfile G.K) :
    absorptionMatrix G x = Matrix.of fun u n ↦ transitionMatrix G x u.1 (terminalState G.K n) :=
  rfl

@[simp]
lemma absorptionMatrix_apply (G : GameParams) (x : StationaryProfile G.K)
    (u : NonterminalState G.K) (n : Fin 3) :
    absorptionMatrix G x u n = transitionMatrix G x u.1 (terminalState G.K n) :=
  rfl

private lemma sum_state_eq_sum_nonterminal_add_sum_terminal {K : ℕ} (hK : 3 ≤ K)
    (f : State K → ℝ) :
    ∑ s : State K, f s =
      (∑ u : NonterminalState K, f u.1) + ∑ n : Fin 3, f (terminalState K n) := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (State K))
      (fun s ↦ s ∉ terminalSet K) f).symm
  rw [hsplit]
  congr 1
  · rw [Finset.sum_subtype]
    intro s
    simp
  · have hfilt :
        (Finset.univ.filter fun s : State K ↦ ¬ s ∉ terminalSet K) =
          Finset.univ.image (terminalState K) := by
      ext s
      simp [mem_terminalSet_iff, eq_comm]
    rw [hfilt, Finset.sum_image]
    intro m _ n _ hmn
    exact terminalState_injective (by omega) hmn

/-- Block power formula (`eq04009`, transient block): $(\Pi(\mathbf{x})^t)_{u, v} =
(U(\mathbf{x})^t)_{u, v}$ for all nonterminal states $u, v$. -/
theorem pow_nonterminal_eq (G : GameParams) (x : StationaryProfile G.K) (t : ℕ)
    (u v : NonterminalState G.K) :
    (transitionMatrix G x ^ t) u.1 v.1 = (transientMatrix G x ^ t) u v := by
  induction t generalizing u with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (u.1 : State G.K) ≠ v.1 := Subtype.coe_ne_coe.mpr huv
      simp [huv, hne]
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply,
      sum_state_eq_sum_nonterminal_add_sum_terminal G.hK]
    have hterm :
        ∑ n : Fin 3,
          transitionMatrix G x u.1 (terminalState G.K n) *
            (transitionMatrix G x ^ t) (terminalState G.K n) v.1 = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hne : v.1 ≠ terminalState G.K n := fun h ↦ v.2 (h ▸ terminalState_mem_terminalSet G.K n)
      rw [pow_transitionMatrix_terminal]
      simp [hne]
    rw [hterm, add_zero]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [transientMatrix_apply, ih w]

/-- Block power formula (`eq04009`, absorption block):
$(\Pi(\mathbf{x})^t)_{u, \text{term}_n} =
\sum_{i=0}^{t-1} (U(\mathbf{x})^i W(\mathbf{x}))_{u, n}$. -/
theorem pow_terminal_eq_sum (G : GameParams) (x : StationaryProfile G.K) (t : ℕ)
    (u : NonterminalState G.K) (n : Fin 3) :
    (transitionMatrix G x ^ t) u.1 (terminalState G.K n) =
      ∑ i ∈ Finset.range t, (transientMatrix G x ^ i * absorptionMatrix G x) u n := by
  induction t with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Finset.range_zero, Finset.sum_empty]
    have hne : u.1 ≠ terminalState G.K n :=
      fun h ↦ u.2 (h ▸ terminalState_mem_terminalSet G.K n)
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, sum_state_eq_sum_nonterminal_add_sum_terminal G.hK,
      Finset.sum_range_succ, add_comm]
    have hnonterm :
        ∑ w : NonterminalState G.K,
          (transitionMatrix G x ^ t) u.1 w.1 * transitionMatrix G x w.1 (terminalState G.K n) =
        (transientMatrix G x ^ t * absorptionMatrix G x) u n := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [pow_nonterminal_eq, absorptionMatrix_apply]
    have hterm :
        ∑ m : Fin 3,
          (transitionMatrix G x ^ t) u.1 (terminalState G.K m) *
            transitionMatrix G x (terminalState G.K m) (terminalState G.K n) =
        (transitionMatrix G x ^ t) u.1 (terminalState G.K n) := by
      simp_rw [transitionMatrix_terminal]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        have hne : terminalState G.K n ≠ terminalState G.K m :=
          fun h ↦ hmn (terminalState_injective (by have := G.hK; omega) h).symm
        simp [hne]
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    rw [hnonterm, hterm, ih]

private lemma transientMatrix_pow_nonneg (G : GameParams) (x : StationaryProfile G.K) (t : ℕ)
    (u v : NonterminalState G.K) :
    0 ≤ (transientMatrix G x ^ t) u v := by
  rw [← pow_nonterminal_eq]
  exact (isStochasticMatrix_transitionMatrix_pow G x t).nonneg u.1 v.1

private lemma transientMatrix_pow_K_row_sum_le (G : GameParams) (x : StationaryProfile G.K)
    (u : NonterminalState G.K) :
    ∑ v : NonterminalState G.K, (transientMatrix G x ^ G.K) u v ≤
      1 - (minPairProb G / 6) ^ G.K := by
  have hstoch : ∑ s : State G.K, (transitionMatrix G x ^ G.K) u.1 s = 1 :=
    (isStochasticMatrix_transitionMatrix_pow G x G.K).row_sum u.1
  rw [sum_state_eq_sum_nonterminal_add_sum_terminal G.hK] at hstoch
  simp_rw [pow_nonterminal_eq] at hstoch
  have hex : ∃ n : Fin 3, 0 < cap u.1 n := by
    have hsum := u.1.2
    have hK := G.hK
    by_cases h0 : 0 < cap u.1 0
    · exact ⟨0, h0⟩
    · by_cases h1 : 0 < cap u.1 1
      · exact ⟨1, h1⟩
      · refine ⟨2, ?_⟩
        rw [cap_zero] at h0
        rw [cap_one] at h1
        rw [cap_two]
        omega
  rcases hex with ⟨n, hn⟩
  have hle :
      (minPairProb G / 6) ^ G.K ≤
        ∑ m : Fin 3, (transitionMatrix G x ^ G.K) u.1 (terminalState G.K m) :=
    le_trans (pow_K_terminal_ge_of_cap_pos G x hn)
      (Finset.single_le_sum
        (fun m _ ↦ (isStochasticMatrix_transitionMatrix_pow G x G.K).nonneg u.1
          (terminalState G.K m))
        (Finset.mem_univ n))
  linarith

private lemma transientMatrix_pow_row_sum_le_one (G : GameParams) (x : StationaryProfile G.K)
    (t : ℕ) (u : NonterminalState G.K) :
    ∑ v : NonterminalState G.K, (transientMatrix G x ^ t) u v ≤ 1 := by
  have hstoch : ∑ s : State G.K, (transitionMatrix G x ^ t) u.1 s = 1 :=
    (isStochasticMatrix_transitionMatrix_pow G x t).row_sum u.1
  rw [sum_state_eq_sum_nonterminal_add_sum_terminal G.hK] at hstoch
  simp_rw [pow_nonterminal_eq] at hstoch
  have hnonneg :
      0 ≤ ∑ m : Fin 3, (transitionMatrix G x ^ t) u.1 (terminalState G.K m) :=
    Finset.sum_nonneg fun m _ ↦
      (isStochasticMatrix_transitionMatrix_pow G x t).nonneg u.1 (terminalState G.K m)
  linarith

private lemma transientMatrix_pow_mul_K_row_sum_le (G : GameParams) (x : StationaryProfile G.K)
    (q : ℕ) (u : NonterminalState G.K) :
    ∑ v : NonterminalState G.K, (transientMatrix G x ^ (q * G.K)) u v ≤
      (1 - (minPairProb G / 6) ^ G.K) ^ q := by
  induction q generalizing u with
  | zero =>
    simpa using transientMatrix_pow_row_sum_le_one G x 0 u
  | succ q ih =>
    have hmul : (q + 1) * G.K = q * G.K + G.K := Nat.succ_mul q G.K
    rw [hmul, pow_add, pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hstep :
        ∑ w : NonterminalState G.K, ∑ v : NonterminalState G.K,
          (transientMatrix G x ^ (q * G.K)) u w * (transientMatrix G x ^ G.K) w v ≤
        ∑ w : NonterminalState G.K,
          (transientMatrix G x ^ (q * G.K)) u w * (1 - (minPairProb G / 6) ^ G.K) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (transientMatrix_pow_K_row_sum_le G x w)
        (transientMatrix_pow_nonneg G x (q * G.K) u w)
    refine le_trans hstep ?_
    rw [← Finset.sum_mul]
    have hρ : 0 ≤ 1 - (minPairProb G / 6) ^ G.K := by
      have hlt : minPairProb G / 6 < 1 := by linarith [minPairProb_lt_one G]
      have hpos : 0 < minPairProb G / 6 := div_pos (minPairProb_pos G) (by norm_num)
      linarith [pow_lt_one₀ (le_of_lt hpos) hlt (by have := G.hK; omega : G.K ≠ 0)]
    exact mul_le_mul_of_nonneg_right (ih u) hρ

private lemma transientMatrix_pow_entry_le (G : GameParams) (x : StationaryProfile G.K)
    (t : ℕ) (u v : NonterminalState G.K) :
    (transientMatrix G x ^ t) u v ≤ (1 - (minPairProb G / 6) ^ G.K) ^ (t / G.K) := by
  have hdiv : t = (t / G.K) * G.K + t % G.K := (Nat.div_add_mod' t G.K).symm
  have hle_row :
      (transientMatrix G x ^ t) u v ≤
        ∑ w : NonterminalState G.K, (transientMatrix G x ^ t) u w :=
    Finset.single_le_sum (fun w _ ↦ transientMatrix_pow_nonneg G x t u w) (Finset.mem_univ v)
  refine le_trans hle_row ?_
  conv_lhs => rw [hdiv, pow_add]
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  have hrem :
      ∑ z : NonterminalState G.K, ∑ w : NonterminalState G.K,
        (transientMatrix G x ^ ((t / G.K) * G.K)) u z * (transientMatrix G x ^ (t % G.K)) z w ≤
      ∑ z : NonterminalState G.K, (transientMatrix G x ^ ((t / G.K) * G.K)) u z := by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (transientMatrix_pow_nonneg G x ((t / G.K) * G.K) u z)
      (transientMatrix_pow_row_sum_le_one G x (t % G.K) z)
  exact le_trans hrem (transientMatrix_pow_mul_K_row_sum_le G x (t / G.K) u)

/-- Geometric convergence $U(\mathbf{x})^t \to 0$ as $t \to \infty$ for the transient submatrix
$U(\mathbf{x})$. -/
theorem tendsto_transientMatrix_pow_zero (G : GameParams) (x : StationaryProfile G.K) :
    Tendsto (fun t : ℕ ↦ transientMatrix G x ^ t) atTop (𝓝 0) := by
  have hpos : 0 < minPairProb G / 6 := div_pos (minPairProb_pos G) (by norm_num)
  have hlt : minPairProb G / 6 < 1 := by linarith [minPairProb_lt_one G]
  have hK_ne : G.K ≠ 0 := by have := G.hK; omega
  have hρ_nonneg : 0 ≤ 1 - (minPairProb G / 6) ^ G.K := by
    linarith [pow_lt_one₀ (le_of_lt hpos) hlt hK_ne]
  have hρ_lt : 1 - (minPairProb G / 6) ^ G.K < 1 := by
    linarith [pow_pos hpos G.K]
  refine tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ ?_
  have hgeom :
      Tendsto (fun t : ℕ ↦ (1 - (minPairProb G / 6) ^ G.K) ^ (t / G.K)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).comp
      (Nat.tendsto_div_const_atTop (by have := G.hK; omega))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun t ↦ transientMatrix_pow_nonneg G x t u v)
    (fun t ↦ transientMatrix_pow_entry_le G x t u v)

private lemma sum_range_mul_div_geom (ρ : ℝ) {K : ℕ} (hK : 0 < K) (q : ℕ) :
    ∑ t ∈ Finset.range (q * K), ρ ^ (t / K) = (K : ℝ) * ∑ j ∈ Finset.range q, ρ ^ j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * K = q * K + K := Nat.succ_mul q K
    rw [hmul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hblock : ∀ r ∈ Finset.range K, ρ ^ ((q * K + r) / K) = ρ ^ q := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hdiv : (q * K + r) / K = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hr, zero_add]
      rw [hdiv]
    rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma summable_transientMatrix_pow_entry (G : GameParams) (x : StationaryProfile G.K)
    (u v : NonterminalState G.K) :
    Summable (fun t : ℕ ↦ (transientMatrix G x ^ t) u v) := by
  have hpos : 0 < minPairProb G / 6 := div_pos (minPairProb_pos G) (by norm_num)
  have hlt : minPairProb G / 6 < 1 := by linarith [minPairProb_lt_one G]
  have hK_pos : 0 < G.K := by have := G.hK; omega
  set ρ : ℝ := 1 - (minPairProb G / 6) ^ G.K
  have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; linarith [pow_lt_one₀ (le_of_lt hpos) hlt hK_pos.ne']
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [pow_pos hpos G.K]
  have hsum_step : Summable (fun t : ℕ ↦ ρ ^ (t / G.K)) := by
    refine summable_of_sum_range_le (c := (G.K : ℝ) * (1 - ρ)⁻¹)
      (fun t ↦ pow_nonneg hρ_nonneg _) fun N ↦ ?_
    have hN_le : N ≤ (N + 1) * G.K := by nlinarith
    calc ∑ t ∈ Finset.range N, ρ ^ (t / G.K)
        ≤ ∑ t ∈ Finset.range ((N + 1) * G.K), ρ ^ (t / G.K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le)
            (fun t _ _ ↦ pow_nonneg hρ_nonneg _)
      _ = (G.K : ℝ) * ∑ j ∈ Finset.range (N + 1), ρ ^ j :=
          sum_range_mul_div_geom ρ hK_pos (N + 1)
      _ ≤ (G.K : ℝ) * (1 - ρ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg G.K)
          have hle :=
            (summable_geometric_of_lt_one hρ_nonneg hρ_lt).sum_le_tsum
              (Finset.range (N + 1)) (fun j _ ↦ pow_nonneg hρ_nonneg j)
          rwa [tsum_geometric_of_lt_one hρ_nonneg hρ_lt] at hle
  exact Summable.of_nonneg_of_le (fun t ↦ transientMatrix_pow_nonneg G x t u v)
    (fun t ↦ transientMatrix_pow_entry_le G x t u v) hsum_step

private noncomputable def transientNeumannSeries (G : GameParams) (x : StationaryProfile G.K) :
    Matrix (NonterminalState G.K) (NonterminalState G.K) ℝ :=
  Matrix.of fun u v ↦ ∑' t : ℕ, (transientMatrix G x ^ t) u v

private lemma one_sub_transientMatrix_mul_neumann (G : GameParams) (x : StationaryProfile G.K) :
    (1 - transientMatrix G x) * transientNeumannSeries G x = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext u v
  have hsum := summable_transientMatrix_pow_entry G x u v
  simp only [Matrix.sub_apply, Matrix.mul_apply, transientNeumannSeries, Matrix.of_apply]
  have htail :
      ∑ w : NonterminalState G.K,
        transientMatrix G x u w * (∑' t : ℕ, (transientMatrix G x ^ t) w v) =
      ∑' t : ℕ, (transientMatrix G x ^ (t + 1)) u v := by
    have hterm :
        ∀ w : NonterminalState G.K,
          transientMatrix G x u w * (∑' t : ℕ, (transientMatrix G x ^ t) w v) =
          ∑' t : ℕ, transientMatrix G x u w * (transientMatrix G x ^ t) w v :=
      fun _ ↦ (tsum_mul_left).symm
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum
      (fun w _ ↦ (summable_transientMatrix_pow_entry G x w v).mul_left _)]
    refine tsum_congr fun t ↦ ?_
    rw [pow_succ', Matrix.mul_apply]
  rw [htail, hsum.tsum_eq_zero_add]
  simp [pow_zero]

/-- $I - U(\mathbf{x})$ is invertible (a unit in the matrix ring). -/
theorem isUnit_one_sub_transientMatrix (G : GameParams) (x : StationaryProfile G.K) :
    IsUnit (1 - transientMatrix G x) := by
  have hmul := one_sub_transientMatrix_mul_neumann G x
  exact ⟨⟨1 - transientMatrix G x, transientNeumannSeries G x, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- Entrywise Neumann series $(I - U(\mathbf{x}))^{-1}_{u, v} =
\sum_{t=0}^\infty (U(\mathbf{x})^t)_{u, v}$. -/
theorem one_sub_transientMatrix_inv_apply_eq_tsum (G : GameParams) (x : StationaryProfile G.K)
    (u v : NonterminalState G.K) :
    (1 - transientMatrix G x)⁻¹ u v = ∑' t : ℕ, (transientMatrix G x ^ t) u v := by
  have hdet : IsUnit (1 - transientMatrix G x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_transientMatrix G x)
  have hEq : (1 - transientMatrix G x)⁻¹ = transientNeumannSeries G x := by
    rw [← Matrix.nonsing_inv_mul_cancel_left (1 - transientMatrix G x)
      (transientNeumannSeries G x) hdet,
      one_sub_transientMatrix_mul_neumann G x, Matrix.mul_one]
  rw [hEq, transientNeumannSeries, Matrix.of_apply]

/-- Limiting transition matrix $\overline{\Pi}(\mathbf{x}) = \lim_{t \to \infty}
\Pi(\mathbf{x})^t$. -/
noncomputable def limitTransitionMatrix (G : GameParams) (x : StationaryProfile G.K) :
    Matrix (State G.K) (State G.K) ℝ :=
  Matrix.of fun s s' ↦
    if hs : s ∈ terminalSet G.K then
      if s' = s then 1 else 0
    else if hs' : s' ∈ terminalSet G.K then
      ((1 - transientMatrix G x)⁻¹ * absorptionMatrix G x)
        ⟨s, hs⟩ (Classical.choose ((mem_terminalSet_iff s').mp hs'))
    else 0

@[simp]
lemma limitTransitionMatrix_terminal (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (s' : State G.K) :
    limitTransitionMatrix G x (terminalState G.K n) s' =
      if s' = terminalState G.K n then 1 else 0 := by
  unfold limitTransitionMatrix
  simp

@[simp]
lemma limitTransitionMatrix_nonterminal_terminal (G : GameParams) (x : StationaryProfile G.K)
    (u : NonterminalState G.K) (n : Fin 3) :
    limitTransitionMatrix G x u.1 (terminalState G.K n) =
      ((1 - transientMatrix G x)⁻¹ * absorptionMatrix G x) u n := by
  unfold limitTransitionMatrix
  simp only [Matrix.of_apply, u.2, ↓reduceDIte, terminalState_mem_terminalSet]
  have hspec :=
    Classical.choose_spec
      ((mem_terminalSet_iff (terminalState G.K n)).mp (terminalState_mem_terminalSet G.K n))
  have hchoose :
      Classical.choose
        ((mem_terminalSet_iff (terminalState G.K n)).mp (terminalState_mem_terminalSet G.K n)) =
      n :=
    terminalState_injective (by have := G.hK; omega) hspec.symm
  rw [hchoose]

@[simp]
lemma limitTransitionMatrix_nonterminal_nonterminal (G : GameParams) (x : StationaryProfile G.K)
    (u v : NonterminalState G.K) :
    limitTransitionMatrix G x u.1 v.1 = 0 := by
  unfold limitTransitionMatrix
  simp [u.2, v.2]

/-- Proposition (`prop04003`): $\lim_{t \to \infty} \Pi(\mathbf{x})^t =
\overline{\Pi}(\mathbf{x})$ for every stationary strategy profile $\mathbf{x}$. -/
theorem tendsto_transitionMatrix_pow (G : GameParams) (x : StationaryProfile G.K) :
    Tendsto (fun t : ℕ ↦ transitionMatrix G x ^ t) atTop (𝓝 (limitTransitionMatrix G x)) := by
  refine tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun s' ↦ ?_
  by_cases hs : s ∈ terminalSet G.K
  · rw [mem_terminalSet_iff] at hs
    rcases hs with ⟨m, rfl⟩
    simp_rw [pow_transitionMatrix_terminal, limitTransitionMatrix_terminal]
    exact tendsto_const_nhds
  · by_cases hs' : s' ∈ terminalSet G.K
    · rw [mem_terminalSet_iff] at hs'
      rcases hs' with ⟨n, rfl⟩
      rw [limitTransitionMatrix_nonterminal_terminal G x ⟨s, hs⟩ n]
      simp_rw [pow_terminal_eq_sum G x _ ⟨s, hs⟩ n]
      have hsummable :
          Summable (fun i : ℕ ↦ (transientMatrix G x ^ i * absorptionMatrix G x) ⟨s, hs⟩ n) := by
        simp_rw [Matrix.mul_apply]
        exact summable_sum fun w _ ↦
          (summable_transientMatrix_pow_entry G x ⟨s, hs⟩ w).mul_right _
      have htsum :
          ∑' i : ℕ, (transientMatrix G x ^ i * absorptionMatrix G x) ⟨s, hs⟩ n =
          ((1 - transientMatrix G x)⁻¹ * absorptionMatrix G x) ⟨s, hs⟩ n := by
        simp_rw [Matrix.mul_apply]
        rw [Summable.tsum_finsetSum
          (fun w _ ↦ (summable_transientMatrix_pow_entry G x ⟨s, hs⟩ w).mul_right _)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [tsum_mul_right, one_sub_transientMatrix_inv_apply_eq_tsum]
      rw [← htsum]
      exact hsummable.hasSum.tendsto_sum_nat
    · have hlim_uv :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_transientMatrix_pow_zero G x) ⟨s, hs⟩)
          ⟨s', hs'⟩
      simp only [Matrix.zero_apply] at hlim_uv
      simp_rw [pow_nonterminal_eq G x _ ⟨s, hs⟩ ⟨s', hs'⟩]
      rw [limitTransitionMatrix_nonterminal_nonterminal G x ⟨s, hs⟩ ⟨s', hs'⟩]
      exact hlim_uv

/-- Proposition (`prop04004`): for every state $\mathbf{s} \in S$ and player $n$,
$\overline{\Pi}_{\mathbf{s}, \text{term}_n}(\mathbf{x}) = V_n(\mathbf{s})$. -/
theorem limitTransitionMatrix_terminal_eq_stationaryPayoff (G : GameParams)
    (x : StationaryProfile G.K) (s : State G.K) (n : Fin 3) :
    limitTransitionMatrix G x s (terminalState G.K n) = stationaryPayoff G x n s := by
  have h1s :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_transitionMatrix_pow G x) s)
      (terminalState G.K n)
  exact tendsto_nhds_unique h1s (tendsto_pow_terminal_stationaryPayoff G x n s)

/-- With probability $1$, the stationary Markov chain reaches one of the three winning terminal
states: $\sum_{n=1}^3 V_n(\mathbf{s}) = 1$. -/
theorem sum_stationaryPayoff_eq_one (G : GameParams) (x : StationaryProfile G.K)
    (s : State G.K) :
    ∑ n : Fin 3, stationaryPayoff G x n s = 1 := by
  have hrow_eq :
      (fun t : ℕ ↦ ∑ s' : State G.K, (transitionMatrix G x ^ t) s s') = fun _ ↦ 1 := by
    ext t
    exact (isStochasticMatrix_transitionMatrix_pow G x t).row_sum s
  have hrow :
      Tendsto (fun t : ℕ ↦ ∑ s' : State G.K, (transitionMatrix G x ^ t) s s') atTop (𝓝 1) := by
    rw [hrow_eq]
    exact tendsto_const_nhds
  have hsplit_eq :
      (fun t : ℕ ↦ ∑ s' : State G.K, (transitionMatrix G x ^ t) s s') =
      (fun t : ℕ ↦
        (∑ u : NonterminalState G.K, (transitionMatrix G x ^ t) s u.1) +
        ∑ n : Fin 3, (transitionMatrix G x ^ t) s (terminalState G.K n)) := by
    ext t
    exact sum_state_eq_sum_nonterminal_add_sum_terminal G.hK _
  rw [hsplit_eq] at hrow
  have hnonterm :
      Tendsto (fun t : ℕ ↦ ∑ u : NonterminalState G.K, (transitionMatrix G x ^ t) s u.1)
        atTop (𝓝 0) := by
    have h0 :=
      tendsto_finset_sum_nhds Finset.univ
        (fun u : NonterminalState G.K ↦ fun t : ℕ ↦ (transitionMatrix G x ^ t) s u.1)
        (fun _ ↦ (0 : ℝ))
        (fun u _ ↦ by
          by_cases hs : s ∈ terminalSet G.K
          · rw [mem_terminalSet_iff] at hs
            rcases hs with ⟨m, rfl⟩
            have hne : u.1 ≠ terminalState G.K m :=
              fun h ↦ u.2 (h ▸ terminalState_mem_terminalSet G.K m)
            simp only [pow_transitionMatrix_terminal G x m _ u.1, hne, ↓reduceIte]
            exact tendsto_const_nhds
          · have hlim_uv :=
              tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_transientMatrix_pow_zero G x) ⟨s, hs⟩)
                u
            simp only [Matrix.zero_apply] at hlim_uv
            simp_rw [pow_nonterminal_eq G x _ ⟨s, hs⟩ u]
            exact hlim_uv)
    simpa using h0
  have hterm :
      Tendsto (fun t : ℕ ↦ ∑ n : Fin 3, (transitionMatrix G x ^ t) s (terminalState G.K n))
        atTop (𝓝 (∑ n : Fin 3, stationaryPayoff G x n s)) :=
    tendsto_finset_sum_nhds Finset.univ
      (fun n t ↦ (transitionMatrix G x ^ t) s (terminalState G.K n))
      (fun n ↦ stationaryPayoff G x n s)
      (fun n _ ↦ tendsto_pow_terminal_stationaryPayoff G x n s)
  have htot :
      Tendsto
        (fun t : ℕ ↦
          (∑ u : NonterminalState G.K, (transitionMatrix G x ^ t) s u.1) +
          ∑ n : Fin 3, (transitionMatrix G x ^ t) s (terminalState G.K n))
        atTop (𝓝 (∑ n : Fin 3, stationaryPayoff G x n s)) := by
    simpa [zero_add] using hnonterm.add hterm
  exact (tendsto_nhds_unique hrow htot).symm

/-! ### Harmonic Uniqueness, Iterative Convergence (`eq04008a`), and Continuity -/

private lemma truncatedTransitionMatrix_mulVec_terminal (G : GameParams)
    (x : StationaryProfile G.K) (W : State G.K → ℝ) (n : Fin 3) :
    (truncatedTransitionMatrix G x *ᵥ W) (terminalState G.K n) = 0 := by
  simp [Matrix.mulVec, dotProduct]

private lemma truncatedTransitionMatrix_mulVec_nonterminal_of_zero_terminal (G : GameParams)
    (x : StationaryProfile G.K) {W : State G.K → ℝ}
    (hW : ∀ n : Fin 3, W (terminalState G.K n) = 0) (u : NonterminalState G.K) :
    (truncatedTransitionMatrix G x *ᵥ W) u.1 =
      (transientMatrix G x *ᵥ (fun v : NonterminalState G.K ↦ W v.1)) u := by
  simp only [Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply, u.2, ↓reduceIte,
    transientMatrix_apply]
  rw [sum_state_eq_sum_nonterminal_add_sum_terminal G.hK]
  have hterm :
      ∑ n : Fin 3,
        transitionMatrix G x u.1 (terminalState G.K n) * W (terminalState G.K n) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [hW n, mul_zero]
  rw [hterm, add_zero]

private lemma iterate_truncatedTransitionMatrix_mulVec_eq_zero (G : GameParams)
    (x : StationaryProfile G.K) (W : State G.K → ℝ) :
    Tendsto (fun t : ℕ ↦ (fun v ↦ truncatedTransitionMatrix G x *ᵥ v)^[t] W)
      atTop (𝓝 0) := by
  let F : ℕ → State G.K → ℝ := fun t ↦ (fun v ↦ truncatedTransitionMatrix G x *ᵥ v)^[t] W
  have hterm : ∀ t : ℕ, ∀ n : Fin 3, F (t + 1) (terminalState G.K n) = 0 := by
    intro t n
    change (fun v ↦ truncatedTransitionMatrix G x *ᵥ v)^[t + 1] W (terminalState G.K n) = 0
    rw [Function.iterate_succ_apply', truncatedTransitionMatrix_mulVec_terminal]
  have hnonterm :
      ∀ t : ℕ, ∀ u : NonterminalState G.K,
        F (t + 1) u.1 =
          ((transientMatrix G x ^ t) *ᵥ (fun v : NonterminalState G.K ↦ F 1 v.1)) u := by
    intro t
    induction t with
    | zero =>
      intro u
      simp [pow_zero]
    | succ t ih =>
      intro u
      have hsucc : F (t + 2) u.1 = (truncatedTransitionMatrix G x *ᵥ F (t + 1)) u.1 := by
        change (fun v ↦ truncatedTransitionMatrix G x *ᵥ v)^[t + 2] W u.1 = _
        rw [Function.iterate_succ_apply']
      rw [hsucc, truncatedTransitionMatrix_mulVec_nonterminal_of_zero_terminal G x (hterm t) u,
        pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct] at ih ⊢
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ih w]
  refine tendsto_pi_nhds.mpr fun s ↦ ?_
  simp only [Pi.zero_apply]
  by_cases hs : s ∈ terminalSet G.K
  · rw [mem_terminalSet_iff] at hs
    rcases hs with ⟨n, rfl⟩
    have hev : ∀ᶠ t : ℕ in atTop, F t (terminalState G.K n) = 0 := by
      rw [eventually_atTop]
      refine ⟨1, fun t ht ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
      exact hterm k n
    exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)
  · have hlim_u := tendsto_pi_nhds.mp (tendsto_transientMatrix_pow_zero G x) ⟨s, hs⟩
    have hlim_vec :
        Tendsto
          (fun t : ℕ ↦ ((transientMatrix G x ^ t) *ᵥ (fun v : NonterminalState G.K ↦ F 1 v.1))
            ⟨s, hs⟩)
          atTop (𝓝 0) := by
      simp only [Matrix.mulVec, dotProduct]
      have h0 :=
        tendsto_finset_sum_nhds Finset.univ
          (fun v : NonterminalState G.K ↦ fun t : ℕ ↦
            (transientMatrix G x ^ t) ⟨s, hs⟩ v * F 1 v.1)
          (fun _ ↦ (0 : ℝ))
          (fun v _ ↦ by simpa using (tendsto_pi_nhds.mp hlim_u v).mul_const (F 1 v.1))
      simpa using h0
    have hshift : Tendsto (fun t : ℕ ↦ F (t + 1) s) atTop (𝓝 0) := by
      simp_rw [hnonterm _ ⟨s, hs⟩]
      exact hlim_vec
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Uniqueness of the solution to the payoff linear system (`eq04008b`): any vector
$\mathbf{V}$ satisfying $\mathbf{V} = \widetilde{\Pi}(\mathbf{x})\mathbf{V} + \mathbf{b}_n$
equals player $n$'s stationary expected payoff $\mathbf{V}_n$. -/
theorem eq_stationaryPayoff_of_payoffSystem (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) {V : State G.K → ℝ}
    (hV : V = truncatedTransitionMatrix G x *ᵥ V + payoffBoundaryVec G.K n) :
    V = stationaryPayoff G x n := by
  let D : State G.K → ℝ := V - stationaryPayoff G x n
  have hD : D = truncatedTransitionMatrix G x *ᵥ D := by
    ext s
    have h1 := congrFun hV s
    have h2 := congrFun (stationaryPayoff_eq_truncated_mulVec_add G x n) s
    simp only [D, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib] at h1 h2 ⊢
    linarith
  have hiter : ∀ t : ℕ, (fun v ↦ truncatedTransitionMatrix G x *ᵥ v)^[t] D = D := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, ← hD]
  have hlim := iterate_truncatedTransitionMatrix_mulVec_eq_zero G x D
  simp_rw [hiter] at hlim
  have hD0 : D = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  ext s
  have := congrFun hD0 s
  simp only [D, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- Value-iteration sequence (`eq04008a`): $\mathbf{U}_n^{(t+1)} =
\widetilde{\Pi}(\mathbf{x})\mathbf{U}_n^{(t)} + \mathbf{b}_n$ starting from $\mathbf{U}_0$. -/
@[expose] noncomputable def payoffIter (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (U₀ : State G.K → ℝ) : ℕ → State G.K → ℝ
  | 0 => U₀
  | t + 1 => truncatedTransitionMatrix G x *ᵥ payoffIter G x n U₀ t + payoffBoundaryVec G.K n

@[simp]
lemma payoffIter_zero (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (U₀ : State G.K → ℝ) :
    payoffIter G x n U₀ 0 = U₀ :=
  rfl

@[simp]
lemma payoffIter_succ (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (U₀ : State G.K → ℝ) (t : ℕ) :
    payoffIter G x n U₀ (t + 1) =
      truncatedTransitionMatrix G x *ᵥ payoffIter G x n U₀ t + payoffBoundaryVec G.K n :=
  rfl

/-- Proposition (`eq04008a`): for any initial vector $\mathbf{U}_0$, the payoff iteration
$\mathbf{U}_n^{(t+1)} = \widetilde{\Pi}(\mathbf{x})\mathbf{U}_n^{(t)} + \mathbf{b}_n$
converges as $t \to \infty$ to $\mathbf{V}_n$. -/
theorem tendsto_payoffIter_stationaryPayoff (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (U₀ : State G.K → ℝ) :
    Tendsto (payoffIter G x n U₀) atTop (𝓝 (stationaryPayoff G x n)) := by
  let E₀ : State G.K → ℝ := U₀ - stationaryPayoff G x n
  have hE :
      ∀ t : ℕ,
        payoffIter G x n U₀ t - stationaryPayoff G x n =
          (fun v ↦ truncatedTransitionMatrix G x *ᵥ v)^[t] E₀ := by
    intro t
    induction t with
    | zero =>
      rw [payoffIter_zero, Function.iterate_zero_apply]
    | succ t ih =>
      rw [payoffIter_succ, Function.iterate_succ_apply', ← ih]
      ext s
      have hV := congrFun (stationaryPayoff_eq_truncated_mulVec_add G x n) s
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub,
        Finset.sum_sub_distrib] at hV ⊢
      linarith
  have hlim := iterate_truncatedTransitionMatrix_mulVec_eq_zero G x E₀
  simp_rw [← hE] at hlim
  simpa using hlim.add_const (stationaryPayoff G x n)

/-- Product topology on stationary strategy profiles $\mathbf{x} = (x_1, x_2, x_3)$ induced by
the coordinate functions $x_1, x_2, x_3 : S_i \to \mathbb{R}$. -/
instance instTopologicalSpaceStationaryProfile (K : ℕ) :
    TopologicalSpace (StationaryProfile K) :=
  TopologicalSpace.induced (fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) inferInstance

/-- The coordinate projection `(x.x₁, x.x₂, x.x₃)` is a topological inducing map on
`StationaryProfile K`. -/
lemma isInducing_stationaryProfile_coords (K : ℕ) :
    Topology.IsInducing (fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) :=
  ⟨rfl⟩

private lemma continuous_stationaryProfile_coords (K : ℕ) :
    Continuous (fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) :=
  (isInducing_stationaryProfile_coords K).continuous

private lemma continuous_stationaryProfile_x₁ (K : ℕ) :
    Continuous (fun x : StationaryProfile K ↦ x.x₁) := (continuous_stationaryProfile_coords K).fst

private lemma continuous_stationaryProfile_x₂ (K : ℕ) :
    Continuous (fun x : StationaryProfile K ↦ x.x₂) :=
  (continuous_stationaryProfile_coords K).snd.fst

private lemma continuous_stationaryProfile_x₃ (K : ℕ) :
    Continuous (fun x : StationaryProfile K ↦ x.x₃) :=
  (continuous_stationaryProfile_coords K).snd.snd

private lemma continuous_ite_const {α : Type*} [TopologicalSpace α] (P : Prop) [Decidable P]
    {f : α → ℝ} (hf : Continuous f) : Continuous (fun x ↦ if P then f x else 0) := by
  by_cases hP : P
  · simpa [hP] using hf
  · simpa [hP] using continuous_const

private lemma continuous_transitionMatrix (G : GameParams) :
    Continuous (fun x : StationaryProfile G.K ↦ transitionMatrix G x) := by
  refine continuous_pi_iff.mpr fun s ↦ continuous_pi_iff.mpr fun s' ↦ ?_
  by_cases hs : IsInterior s
  · let si : {s : State G.K // IsInterior s} := ⟨s, hs⟩
    have hx1 : Continuous (fun x : StationaryProfile G.K ↦ x.x₁ si) :=
      (continuous_apply si).comp (continuous_stationaryProfile_x₁ G.K)
    have hx2 : Continuous (fun x : StationaryProfile G.K ↦ x.x₂ si) :=
      (continuous_apply si).comp (continuous_stationaryProfile_x₂ G.K)
    have hx3 : Continuous (fun x : StationaryProfile G.K ↦ x.x₃ si) :=
      (continuous_apply si).comp (continuous_stationaryProfile_x₃ G.K)
    simp_rw [transitionMatrix_interior_eq G _ hs s']
    refine (((((continuous_ite_const _ (by fun_prop)).add
      (continuous_ite_const _ (by fun_prop))).add
      (continuous_ite_const _ (by fun_prop))).add
      (continuous_ite_const _ (by fun_prop))).add
      (continuous_ite_const _ (by fun_prop))).add
      (continuous_ite_const _ (by fun_prop))
  · have hconst :
        ∀ x y : StationaryProfile G.K, transitionMatrix G x s s' = transitionMatrix G y s s' := by
      intro x y
      by_cases ht : s ∈ terminalSet G.K
      · rw [mem_terminalSet_iff] at ht
        rcases ht with ⟨m, rfl⟩
        rw [transitionMatrix_terminal, transitionMatrix_terminal]
      · have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = G.K := s.2
        have hK := G.hK
        rw [isInterior_def] at hs
        push Not at hs
        by_cases h0 : s.1.1 = 0
        · have h1 : 0 < s.1.2.1 := by
            by_contra h1z
            exact ht ((mem_terminalSet_iff_cap_eq s).mpr ⟨2, by rw [cap_two]; omega⟩)
          have h2 : 0 < s.1.2.2 := by
            by_contra h2z
            exact ht ((mem_terminalSet_iff_cap_eq s).mpr ⟨1, by rw [cap_one]; omega⟩)
          have h1lt : s.1.2.1 < G.K := by omega
          have hs_eq : s = ⟨(0, s.1.2.1, G.K - s.1.2.1), by dsimp only; omega⟩ :=
            Subtype.ext (Prod.ext h0 (Prod.ext rfl (by dsimp only; omega)))
          rw [hs_eq, transitionMatrix_boundary23 G x h1 h1lt s',
            transitionMatrix_boundary23 G y h1 h1lt s']
        · by_cases h1 : s.1.2.1 = 0
          · have h0' : 0 < s.1.1 := Nat.pos_of_ne_zero h0
            have h2 : 0 < s.1.2.2 := by
              by_contra h2z
              exact ht ((mem_terminalSet_iff_cap_eq s).mpr ⟨0, by rw [cap_zero]; omega⟩)
            have h0lt : s.1.1 < G.K := by omega
            have hs_eq : s = ⟨(s.1.1, 0, G.K - s.1.1), by dsimp only; omega⟩ :=
              Subtype.ext (Prod.ext rfl (Prod.ext h1 (by dsimp only; omega)))
            rw [hs_eq, transitionMatrix_boundary13 G x h0' h0lt s',
              transitionMatrix_boundary13 G y h0' h0lt s']
          · have h2 : s.1.2.2 = 0 := by omega
            have h0' : 0 < s.1.1 := Nat.pos_of_ne_zero h0
            have h1' : 0 < s.1.2.1 := Nat.pos_of_ne_zero h1
            have h0lt : s.1.1 < G.K := by omega
            have hs_eq : s = ⟨(s.1.1, G.K - s.1.1, 0), by dsimp only; omega⟩ :=
              Subtype.ext (Prod.ext rfl (Prod.ext (by dsimp only; omega) h2))
            rw [hs_eq, transitionMatrix_boundary12 G x h0' h0lt s',
              transitionMatrix_boundary12 G y h0' h0lt s']
    exact continuous_iff_continuousAt.mpr fun x ↦
      (continuousAt_const (y := transitionMatrix G x s s')).congr
        (Filter.Eventually.of_forall fun y ↦ hconst x y)

private lemma continuous_transientMatrix (G : GameParams) :
    Continuous (fun x : StationaryProfile G.K ↦ transientMatrix G x) :=
  continuous_pi_iff.mpr fun u ↦ continuous_pi_iff.mpr fun v ↦
    (continuous_apply v.1).comp ((continuous_apply u.1).comp (continuous_transitionMatrix G))

private lemma continuous_absorptionMatrix (G : GameParams) :
    Continuous (fun x : StationaryProfile G.K ↦ absorptionMatrix G x) :=
  continuous_pi_iff.mpr fun u ↦ continuous_pi_iff.mpr fun n ↦
    (continuous_apply (terminalState G.K n)).comp
      ((continuous_apply u.1).comp (continuous_transitionMatrix G))

private lemma continuous_one_sub_transientMatrix_inv (G : GameParams) :
    Continuous (fun x : StationaryProfile G.K ↦ (1 - transientMatrix G x)⁻¹) := by
  have hsub : Continuous (fun x : StationaryProfile G.K ↦ 1 - transientMatrix G x) :=
    continuous_const.sub (continuous_transientMatrix G)
  have hdet : Continuous fun x ↦ (1 - transientMatrix G x).det := hsub.matrix_det
  have hadj : Continuous fun x ↦ (1 - transientMatrix G x).adjugate := hsub.matrix_adjugate
  have hdet_ne : ∀ x, (1 - transientMatrix G x).det ≠ 0 := fun x ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_transientMatrix G x)).ne_zero
  have hinv_eq : (fun x : StationaryProfile G.K ↦ (1 - transientMatrix G x)⁻¹) =
      fun x ↦ (1 - transientMatrix G x).det⁻¹ • (1 - transientMatrix G x).adjugate := by
    ext x; simp [Matrix.inv_def]
  rw [hinv_eq]
  exact (hdet.inv₀ hdet_ne).smul hadj

/-- Continuity of player $n$'s stationary expected payoff $\mathbf{x} \mapsto
Q_n(\mathbf{s}, \mathbf{x})$ with respect to the product topology on stationary strategy
profiles. -/
theorem continuous_stationaryPayoff (G : GameParams) (n : Fin 3) (s : State G.K) :
    Continuous (fun x : StationaryProfile G.K ↦ stationaryPayoff G x n s) := by
  by_cases hs : s ∈ terminalSet G.K
  · rw [mem_terminalSet_iff] at hs
    rcases hs with ⟨m, rfl⟩
    by_cases hmn : m = n
    · subst hmn
      simp_rw [stationaryPayoff_terminal_self]
      exact continuous_const
    · simp_rw [stationaryPayoff_terminal_of_ne G _ hmn]
      exact continuous_const
  · simp_rw [← limitTransitionMatrix_terminal_eq_stationaryPayoff G _ s n,
      limitTransitionMatrix_nonterminal_terminal G _ ⟨s, hs⟩ n]
    have hmul : ∀ x : StationaryProfile G.K,
        ((1 - transientMatrix G x)⁻¹ * absorptionMatrix G x) ⟨s, hs⟩ n =
        ∑ w : NonterminalState G.K,
          (1 - transientMatrix G x)⁻¹ ⟨s, hs⟩ w * absorptionMatrix G x w n := fun _ ↦
      Matrix.mul_apply
    simp_rw [hmul]
    have hsum : ∀ S : Finset (NonterminalState G.K), Continuous (fun x : StationaryProfile G.K ↦
        ∑ w ∈ S, (1 - transientMatrix G x)⁻¹ ⟨s, hs⟩ w * absorptionMatrix G x w n) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a S' ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h1 : Continuous fun x : StationaryProfile G.K ↦
            (1 - transientMatrix G x)⁻¹ ⟨s, hs⟩ a := continuous_pi_iff.mp
          (continuous_pi_iff.mp (continuous_one_sub_transientMatrix_inv G) ⟨s, hs⟩) a
        have h2 : Continuous fun x : StationaryProfile G.K ↦ absorptionMatrix G x a n :=
          continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_absorptionMatrix G) a) n
        exact (h1.mul h2).add ih
    exact hsum Finset.univ

/-- Continuity of $t \mapsto Q_n(\mathbf{s}, \mathbf{x}(t))$ along any family of stationary
strategy profiles whose coordinate functions $x_1(t), x_2(t), x_3(t)$ vary continuously. -/
theorem continuous_stationaryPayoff_of_continuous_coords {T : Type*} [TopologicalSpace T]
    (G : GameParams) (n : Fin 3) (s : State G.K) (x : T → StationaryProfile G.K)
    (hx₁ : Continuous fun t ↦ (x t).x₁) (hx₂ : Continuous fun t ↦ (x t).x₂)
    (hx₃ : Continuous fun t ↦ (x t).x₃) :
    Continuous fun t ↦ stationaryPayoff G (x t) n s :=
  (continuous_stationaryPayoff G n s).comp
    (continuous_induced_rng.mpr (hx₁.prodMk (hx₂.prodMk hx₃)))

end Papers.arxiv_2406_07878
