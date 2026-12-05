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

public import Papers.arxiv_2406_07878.Game

/-!
# The Three-Gambler Ruin Game for $K = 3$

Formalization of Section 3 of *A Game Theoretic Analysis of the Three-Gambler Ruin Game*:
the one-step harmonic payoff equation, exact enumeration of the $10$-state space for $K = 3$,
closed-form stationary payoffs on all boundary states and at the unique interior state $(1, 1, 1)$,
the optimal stationary strategies $\widehat{x}_n(1, 1, 1)$, Nash equilibrium verification, strict
uniqueness under non-degeneracy, and symmetric tie non-uniqueness at $p_1 = p_2 = p_3 = 1/2$.

## References
* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis,
  *A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`), Section 3.
-/

public section

namespace Papers.arxiv_2406_07878

open Filter
open scoped Topology

/-! ### One-Step Harmonic Payoff Equation -/

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (fun t ↦ f i t) atTop (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- One-step Markov harmonic equation $V_n(\mathbf{s}) = \sum_{\mathbf{s}' \in S}
\Pi_{\mathbf{s}, \mathbf{s}'}(\mathbf{x}) V_n(\mathbf{s}')$ for stationary payoffs. -/
private theorem stationaryPayoff_step_eq (G : GameParams) (x : StationaryProfile G.K) (n : Fin 3)
    (s : State G.K) :
    stationaryPayoff G x n s =
      ∑ s' : State G.K, transitionMatrix G x s s' * stationaryPayoff G x n s' := by
  let P := transitionMatrix G x
  let w := terminalState G.K n
  have hlim : Tendsto (fun t : ℕ ↦ (P ^ t) s w) atTop (𝓝 (stationaryPayoff G x n s)) :=
    tendsto_pow_terminal_stationaryPayoff G x n s
  have hshift : Tendsto (fun t : ℕ ↦ (P ^ (t + 1)) s w) atTop (𝓝 (stationaryPayoff G x n s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hsum :
      Tendsto (fun t : ℕ ↦ ∑ s' : State G.K, P s s' * (P ^ t) s' w) atTop
        (𝓝 (∑ s' : State G.K, P s s' * stationaryPayoff G x n s')) := by
    refine tendsto_finset_sum_real Finset.univ _ _ fun s' _ ↦ ?_
    exact (tendsto_pow_terminal_stationaryPayoff G x n s').const_mul (P s s')
  have heq : (fun t : ℕ ↦ (P ^ (t + 1)) s w) =
      (fun t : ℕ ↦ ∑ s' : State G.K, P s s' * (P ^ t) s' w) := by
    funext t
    rw [pow_succ', Matrix.mul_apply]
  rw [heq] at hshift
  exact tendsto_nhds_unique hshift hsum

private lemma pow_terminal_eq (G : GameParams) (x : StationaryProfile G.K) (m n : Fin 3) (t : ℕ) :
    (transitionMatrix G x ^ t) (terminalState G.K m) (terminalState G.K n) =
      if m = n then 1 else 0 := by
  induction t with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hKpos : 0 < G.K := by have := G.hK; omega
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : terminalState G.K m ≠ terminalState G.K n :=
        fun h ↦ hmn (terminalState_injective hKpos h)
      simp [hmn, hne]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [transitionMatrix_terminal G x m, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (terminalState G.K m)]
    simp [ih]

private lemma stationaryPayoff_terminal_eq (G : GameParams) (x : StationaryProfile G.K)
    (m n : Fin 3) :
    stationaryPayoff G x n (terminalState G.K m) = if m = n then 1 else 0 := by
  have h1 := tendsto_pow_terminal_stationaryPayoff G x n (terminalState G.K m)
  simp_rw [pow_terminal_eq G x m n] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- Stationary payoff at player $n$'s own winning terminal state equals $1$. -/
private theorem stationaryPayoff_terminal_self (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) :
    stationaryPayoff G x n (terminalState G.K n) = 1 := by
  simp [stationaryPayoff_terminal_eq]

/-- Stationary payoff at another player's terminal state equals $0$. -/
private theorem stationaryPayoff_terminal_of_ne (G : GameParams) (x : StationaryProfile G.K)
    {m n : Fin 3} (hmn : m ≠ n) :
    stationaryPayoff G x n (terminalState G.K m) = 0 := by
  simp [stationaryPayoff_terminal_eq, hmn]

/-! ### Exact Enumeration of `State 3` -/

/-- Terminal state $(3, 0, 0)$ for $K = 3$. -/
def state3_300 : State 3 := ⟨(3, 0, 0), rfl⟩

/-- Terminal state $(0, 3, 0)$ for $K = 3$. -/
def state3_030 : State 3 := ⟨(0, 3, 0), rfl⟩

/-- Terminal state $(0, 0, 3)$ for $K = 3$. -/
def state3_003 : State 3 := ⟨(0, 0, 3), rfl⟩

/-- Boundary state $(2, 1, 0)$ for $K = 3$. -/
def state3_210 : State 3 := ⟨(2, 1, 0), rfl⟩

/-- Boundary state $(1, 2, 0)$ for $K = 3$. -/
def state3_120 : State 3 := ⟨(1, 2, 0), rfl⟩

/-- Boundary state $(2, 0, 1)$ for $K = 3$. -/
def state3_201 : State 3 := ⟨(2, 0, 1), rfl⟩

/-- Boundary state $(1, 0, 2)$ for $K = 3$. -/
def state3_102 : State 3 := ⟨(1, 0, 2), rfl⟩

/-- Boundary state $(0, 2, 1)$ for $K = 3$. -/
def state3_021 : State 3 := ⟨(0, 2, 1), rfl⟩

/-- Boundary state $(0, 1, 2)$ for $K = 3$. -/
def state3_012 : State 3 := ⟨(0, 1, 2), rfl⟩

/-- Unique interior state $(1, 1, 1)$ for $K = 3$. -/
def state3_111 : {s : State 3 // IsInterior s} :=
  ⟨⟨(1, 1, 1), rfl⟩, by decide⟩

/-- Exhaustive enumeration of the $10$ states in `State 3`. -/
theorem state3_eq_cases (s : State 3) :
    s = state3_300 ∨ s = state3_030 ∨ s = state3_003 ∨
    s = state3_210 ∨ s = state3_120 ∨ s = state3_201 ∨
    s = state3_102 ∨ s = state3_021 ∨ s = state3_012 ∨ s = state3_111.1 := by
  rcases s with ⟨⟨a, b, c⟩, h⟩
  dsimp only at h
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    (try omega) <;>
    simp_all [state3_300, state3_030, state3_003, state3_210, state3_120,
      state3_201, state3_102, state3_021, state3_012, state3_111]

/-- Uniqueness of the interior state $(1, 1, 1)$ for $K = 3$. -/
theorem interior_state3_eq (s : {s : State 3 // IsInterior s}) : s = state3_111 := by
  rcases s with ⟨⟨⟨a, b, c⟩, hsum⟩, hi⟩
  rw [isInterior_def] at hi
  dsimp only at hsum hi
  apply Subtype.ext
  apply Subtype.ext
  dsimp only [state3_111]
  ext <;> dsimp only <;> omega

private lemma finset_univ_state3 :
    (Finset.univ : Finset (State 3)) =
      {state3_300, state3_030, state3_003, state3_210, state3_120,
       state3_201, state3_102, state3_021, state3_012, state3_111.1} := by
  ext s
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact state3_eq_cases s

private lemma sum_state3 (f : State 3 → ℝ) :
    ∑ s : State 3, f s =
      f state3_300 + f state3_030 + f state3_003 +
      f state3_210 + f state3_120 + f state3_201 +
      f state3_102 + f state3_021 + f state3_012 + f state3_111.1 := by
  rw [finset_univ_state3]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-! ### Exact Boundary Payoffs for $K = 3$ -/

private lemma one_sub_add_sq_pos (a : ℝ) : 0 < 1 - a + a ^ 2 := by
  nlinarith [sq_nonneg (a - 1 / 2)]

private lemma one_sub_add_sq_ne_zero (a : ℝ) : 1 - a + a ^ 2 ≠ 0 :=
  (one_sub_add_sq_pos a).ne'

private lemma solve_two_state_chain {u w a : ℝ} (ha : 1 - a + a ^ 2 ≠ 0)
    (hu : u = a + (1 - a) * w) (hw : w = a * u) :
    u = a / (1 - a + a ^ 2) ∧ w = a ^ 2 / (1 - a + a ^ 2) := by
  have hu' : u * (1 - a + a ^ 2) = a := by linear_combination hu + (1 - a) * hw
  have hw' : w * (1 - a + a ^ 2) = a ^ 2 := by linear_combination a * hu + hw
  exact ⟨(eq_div_iff ha).mpr hu', (eq_div_iff ha).mpr hw'⟩

private lemma solve_zero_chain {u w a : ℝ} (ha : 1 - a + a ^ 2 ≠ 0)
    (hu : u = a * w) (hw : w = (1 - a) * u) :
    u = 0 ∧ w = 0 := by
  have hu' : u * (1 - a + a ^ 2) = 0 := by linear_combination hu + a * hw
  have hw' : w * (1 - a + a ^ 2) = 0 := by linear_combination (1 - a) * hu + hw
  exact ⟨(mul_eq_zero.mp hu').resolve_right ha, (mul_eq_zero.mp hw').resolve_right ha⟩

private lemma edge12_equations (G : GameParams) (hK3 : G.K = 3)
    (x : StationaryProfile G.K) (n : Fin 3) :
    stationaryPayoff G x n (hK3 ▸ state3_210) =
      G.p₁ * stationaryPayoff G x n (terminalState G.K 0) +
      (1 - G.p₁) * stationaryPayoff G x n (hK3 ▸ state3_120) ∧
    stationaryPayoff G x n (hK3 ▸ state3_120) =
      G.p₁ * stationaryPayoff G x n (hK3 ▸ state3_210) +
      (1 - G.p₁) * stationaryPayoff G x n (terminalState G.K 1) := by
  revert x
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
  dsimp only at hK3
  subst hK3
  intro x
  constructor
  · rw [stationaryPayoff_step_eq, sum_state3]
    dsimp only [state3_210]
    have htb := transitionMatrix_boundary12 _ x (s₁ := 2) (by omega) (by dsimp only; omega)
    dsimp only at htb
    simp_rw [htb]
    have hst : (⟨(2, 3 - 2, 0), rfl⟩ : State 3) = state3_210 := rfl
    have hhi : (⟨(2 + 1, 3 - 2 - 1, 0), rfl⟩ : State 3) = state3_300 := rfl
    have hlo : (⟨(2 - 1, 3 - 2 + 1, 0), rfl⟩ : State 3) = state3_120 := rfl
    rw [hst, hhi, hlo]
    simp only [state3_300, state3_030, state3_003, state3_210, state3_120,
      state3_201, state3_102, state3_021, state3_012, state3_111, terminalState_zero,
      Subtype.mk.injEq, Prod.mk.injEq]
    norm_num
  · rw [stationaryPayoff_step_eq, sum_state3]
    dsimp only [state3_120]
    have htb := transitionMatrix_boundary12 _ x (s₁ := 1) (by omega) (by dsimp only; omega)
    dsimp only at htb
    simp_rw [htb]
    have hst : (⟨(1, 3 - 1, 0), rfl⟩ : State 3) = state3_120 := rfl
    have hhi : (⟨(1 + 1, 3 - 1 - 1, 0), rfl⟩ : State 3) = state3_210 := rfl
    have hlo : (⟨(1 - 1, 3 - 1 + 1, 0), rfl⟩ : State 3) = state3_030 := rfl
    rw [hst, hhi, hlo]
    simp only [state3_300, state3_030, state3_003, state3_210, state3_120,
      state3_201, state3_102, state3_021, state3_012, state3_111, terminalState_one,
      Subtype.mk.injEq, Prod.mk.injEq]
    norm_num
    ring

private lemma edge13_equations (G : GameParams) (hK3 : G.K = 3)
    (x : StationaryProfile G.K) (n : Fin 3) :
    stationaryPayoff G x n (hK3 ▸ state3_201) =
      (1 - G.p₃) * stationaryPayoff G x n (terminalState G.K 0) +
      G.p₃ * stationaryPayoff G x n (hK3 ▸ state3_102) ∧
    stationaryPayoff G x n (hK3 ▸ state3_102) =
      (1 - G.p₃) * stationaryPayoff G x n (hK3 ▸ state3_201) +
      G.p₃ * stationaryPayoff G x n (terminalState G.K 2) := by
  revert x
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
  dsimp only at hK3
  subst hK3
  intro x
  constructor
  · rw [stationaryPayoff_step_eq, sum_state3]
    dsimp only [state3_201]
    have htb := transitionMatrix_boundary13 _ x (s₁ := 2) (by omega) (by dsimp only; omega)
    dsimp only at htb
    simp_rw [htb]
    have hst : (⟨(2, 0, 3 - 2), rfl⟩ : State 3) = state3_201 := rfl
    have hhi : (⟨(2 + 1, 0, 3 - 2 - 1), rfl⟩ : State 3) = state3_300 := rfl
    have hlo : (⟨(2 - 1, 0, 3 - 2 + 1), rfl⟩ : State 3) = state3_102 := rfl
    rw [hst, hhi, hlo]
    simp only [state3_300, state3_030, state3_003, state3_210, state3_120,
      state3_201, state3_102, state3_021, state3_012, state3_111, terminalState_zero,
      Subtype.mk.injEq, Prod.mk.injEq]
    norm_num
  · rw [stationaryPayoff_step_eq, sum_state3]
    dsimp only [state3_102]
    have htb := transitionMatrix_boundary13 _ x (s₁ := 1) (by omega) (by dsimp only; omega)
    dsimp only at htb
    simp_rw [htb]
    have hst : (⟨(1, 0, 3 - 1), rfl⟩ : State 3) = state3_102 := rfl
    have hhi : (⟨(1 + 1, 0, 3 - 1 - 1), rfl⟩ : State 3) = state3_201 := rfl
    have hlo : (⟨(1 - 1, 0, 3 - 1 + 1), rfl⟩ : State 3) = state3_003 := rfl
    rw [hst, hhi, hlo]
    simp only [state3_300, state3_030, state3_003, state3_210, state3_120,
      state3_201, state3_102, state3_021, state3_012, state3_111, terminalState_two,
      Subtype.mk.injEq, Prod.mk.injEq]
    norm_num
    ring

private lemma edge23_equations (G : GameParams) (hK3 : G.K = 3)
    (x : StationaryProfile G.K) (n : Fin 3) :
    stationaryPayoff G x n (hK3 ▸ state3_021) =
      G.p₂ * stationaryPayoff G x n (terminalState G.K 1) +
      (1 - G.p₂) * stationaryPayoff G x n (hK3 ▸ state3_012) ∧
    stationaryPayoff G x n (hK3 ▸ state3_012) =
      G.p₂ * stationaryPayoff G x n (hK3 ▸ state3_021) +
      (1 - G.p₂) * stationaryPayoff G x n (terminalState G.K 2) := by
  revert x
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
  dsimp only at hK3
  subst hK3
  intro x
  constructor
  · rw [stationaryPayoff_step_eq, sum_state3]
    dsimp only [state3_021]
    have htb := transitionMatrix_boundary23 _ x (s₂ := 2) (by omega) (by dsimp only; omega)
    dsimp only at htb
    simp_rw [htb]
    have hst : (⟨(0, 2, 3 - 2), rfl⟩ : State 3) = state3_021 := rfl
    have hhi : (⟨(0, 2 + 1, 3 - 2 - 1), rfl⟩ : State 3) = state3_030 := rfl
    have hlo : (⟨(0, 2 - 1, 3 - 2 + 1), rfl⟩ : State 3) = state3_012 := rfl
    rw [hst, hhi, hlo]
    simp only [state3_300, state3_030, state3_003, state3_210, state3_120,
      state3_201, state3_102, state3_021, state3_012, state3_111, terminalState_one,
      Subtype.mk.injEq, Prod.mk.injEq]
    norm_num
  · rw [stationaryPayoff_step_eq, sum_state3]
    dsimp only [state3_012]
    have htb := transitionMatrix_boundary23 _ x (s₂ := 1) (by omega) (by dsimp only; omega)
    dsimp only at htb
    simp_rw [htb]
    have hst : (⟨(0, 1, 3 - 1), rfl⟩ : State 3) = state3_012 := rfl
    have hhi : (⟨(0, 1 + 1, 3 - 1 - 1), rfl⟩ : State 3) = state3_021 := rfl
    have hlo : (⟨(0, 1 - 1, 3 - 1 + 1), rfl⟩ : State 3) = state3_003 := rfl
    rw [hst, hhi, hlo]
    simp only [state3_300, state3_030, state3_003, state3_210, state3_120,
      state3_201, state3_102, state3_021, state3_012, state3_111, terminalState_two,
      Subtype.mk.injEq, Prod.mk.injEq]
    norm_num
    ring

/-- Boundary payoff $V_1(2, 1, 0) = \frac{p_1}{1 - p_1 + p_1^2}$. -/
theorem v1_210 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 0 (hK3 ▸ state3_210) = G.p₁ / (1 - G.p₁ + G.p₁ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge12_equations G hK3 x 0
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h1 h2
  exact (solve_two_state_chain (one_sub_add_sq_ne_zero G.p₁) h1 h2).1

/-- Boundary payoff $V_1(1, 2, 0) = \frac{p_1^2}{1 - p_1 + p_1^2}$. -/
theorem v1_120 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 0 (hK3 ▸ state3_120) = G.p₁ ^ 2 / (1 - G.p₁ + G.p₁ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge12_equations G hK3 x 0
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h1 h2
  exact (solve_two_state_chain (one_sub_add_sq_ne_zero G.p₁) h1 h2).2

/-- Boundary payoff $V_1(2, 0, 1) = \frac{1 - p_3}{1 - p_3 + p_3^2}$. -/
theorem v1_201 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 0 (hK3 ▸ state3_201) = (1 - G.p₃) / (1 - G.p₃ + G.p₃ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge13_equations G hK3 x 0
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h1 h2
  have hsq : 1 - (1 - G.p₃) + (1 - G.p₃) ^ 2 = 1 - G.p₃ + G.p₃ ^ 2 := by ring
  have hsol := (solve_two_state_chain (hsq ▸ one_sub_add_sq_ne_zero G.p₃)
    (by linarith) h2).1
  rwa [hsq] at hsol

/-- Boundary payoff $V_1(1, 0, 2) = \frac{(1 - p_3)^2}{1 - p_3 + p_3^2}$. -/
theorem v1_102 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 0 (hK3 ▸ state3_102) = (1 - G.p₃) ^ 2 / (1 - G.p₃ + G.p₃ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge13_equations G hK3 x 0
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h1 h2
  have hsq : 1 - (1 - G.p₃) + (1 - G.p₃) ^ 2 = 1 - G.p₃ + G.p₃ ^ 2 := by ring
  have hsol := (solve_two_state_chain (hsq ▸ one_sub_add_sq_ne_zero G.p₃)
    (by linarith) h2).2
  rwa [hsq] at hsol

/-- Boundary payoff $V_1(0, 2, 1) = 0$. -/
theorem v1_021 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 0 (hK3 ▸ state3_021) = 0 := by
  obtain ⟨h1, h2⟩ := edge23_equations G hK3 x 0
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_add, add_zero] at h1 h2
  exact (solve_zero_chain (one_sub_add_sq_ne_zero G.p₂) h2 h1).2

/-- Boundary payoff $V_1(0, 1, 2) = 0$. -/
theorem v1_012 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 0 (hK3 ▸ state3_012) = 0 := by
  obtain ⟨h1, h2⟩ := edge23_equations G hK3 x 0
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_add, add_zero] at h1 h2
  exact (solve_zero_chain (one_sub_add_sq_ne_zero G.p₂) h2 h1).1

/-- Boundary payoff $V_2(1, 2, 0) = \frac{1 - p_1}{1 - p_1 + p_1^2}$. -/
theorem v2_120 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 1 (hK3 ▸ state3_120) = (1 - G.p₁) / (1 - G.p₁ + G.p₁ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge12_equations G hK3 x 1
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_add] at h1 h2
  have hsq : 1 - (1 - G.p₁) + (1 - G.p₁) ^ 2 = 1 - G.p₁ + G.p₁ ^ 2 := by ring
  have hsol := (solve_two_state_chain (hsq ▸ one_sub_add_sq_ne_zero G.p₁)
    (by linarith) h1).1
  rwa [hsq] at hsol

/-- Boundary payoff $V_2(2, 1, 0) = \frac{(1 - p_1)^2}{1 - p_1 + p_1^2}$. -/
theorem v2_210 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 1 (hK3 ▸ state3_210) = (1 - G.p₁) ^ 2 / (1 - G.p₁ + G.p₁ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge12_equations G hK3 x 1
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_add] at h1 h2
  have hsq : 1 - (1 - G.p₁) + (1 - G.p₁) ^ 2 = 1 - G.p₁ + G.p₁ ^ 2 := by ring
  have hsol := (solve_two_state_chain (hsq ▸ one_sub_add_sq_ne_zero G.p₁)
    (by linarith) h1).2
  rwa [hsq] at hsol

/-- Boundary payoff $V_2(0, 2, 1) = \frac{p_2}{1 - p_2 + p_2^2}$. -/
theorem v2_021 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 1 (hK3 ▸ state3_021) = G.p₂ / (1 - G.p₂ + G.p₂ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge23_equations G hK3 x 1
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h1 h2
  exact (solve_two_state_chain (one_sub_add_sq_ne_zero G.p₂) h1 h2).1

/-- Boundary payoff $V_2(0, 1, 2) = \frac{p_2^2}{1 - p_2 + p_2^2}$. -/
theorem v2_012 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 1 (hK3 ▸ state3_012) = G.p₂ ^ 2 / (1 - G.p₂ + G.p₂ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge23_equations G hK3 x 1
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h1 h2
  exact (solve_two_state_chain (one_sub_add_sq_ne_zero G.p₂) h1 h2).2

/-- Boundary payoff $V_2(2, 0, 1) = 0$. -/
theorem v2_201 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 1 (hK3 ▸ state3_201) = 0 := by
  obtain ⟨h1, h2⟩ := edge13_equations G hK3 x 1
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_add, add_zero] at h1 h2
  exact (solve_zero_chain (one_sub_add_sq_ne_zero G.p₃) h1 (by linarith)).1

/-- Boundary payoff $V_2(1, 0, 2) = 0$. -/
theorem v2_102 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 1 (hK3 ▸ state3_102) = 0 := by
  obtain ⟨h1, h2⟩ := edge13_equations G hK3 x 1
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_add, add_zero] at h1 h2
  exact (solve_zero_chain (one_sub_add_sq_ne_zero G.p₃) h1 (by linarith)).2

/-- Boundary payoff $V_3(1, 0, 2) = \frac{p_3}{1 - p_3 + p_3^2}$. -/
theorem v3_102 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 2 (hK3 ▸ state3_102) = G.p₃ / (1 - G.p₃ + G.p₃ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge13_equations G hK3 x 2
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_add] at h1 h2
  exact (solve_two_state_chain (one_sub_add_sq_ne_zero G.p₃) (by linarith) h1).1

/-- Boundary payoff $V_3(2, 0, 1) = \frac{p_3^2}{1 - p_3 + p_3^2}$. -/
theorem v3_201 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 2 (hK3 ▸ state3_201) = G.p₃ ^ 2 / (1 - G.p₃ + G.p₃ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge13_equations G hK3 x 2
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_add] at h1 h2
  exact (solve_two_state_chain (one_sub_add_sq_ne_zero G.p₃) (by linarith) h1).2

/-- Boundary payoff $V_3(0, 1, 2) = \frac{1 - p_2}{1 - p_2 + p_2^2}$. -/
theorem v3_012 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 2 (hK3 ▸ state3_012) = (1 - G.p₂) / (1 - G.p₂ + G.p₂ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge23_equations G hK3 x 2
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_add] at h1 h2
  have hsq : 1 - (1 - G.p₂) + (1 - G.p₂) ^ 2 = 1 - G.p₂ + G.p₂ ^ 2 := by ring
  have hsol := (solve_two_state_chain (hsq ▸ one_sub_add_sq_ne_zero G.p₂)
    (by linarith) h1).1
  rwa [hsq] at hsol

/-- Boundary payoff $V_3(0, 2, 1) = \frac{(1 - p_2)^2}{1 - p_2 + p_2^2}$. -/
theorem v3_021 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 2 (hK3 ▸ state3_021) = (1 - G.p₂) ^ 2 / (1 - G.p₂ + G.p₂ ^ 2) := by
  obtain ⟨h1, h2⟩ := edge23_equations G hK3 x 2
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, zero_add] at h1 h2
  have hsq : 1 - (1 - G.p₂) + (1 - G.p₂) ^ 2 = 1 - G.p₂ + G.p₂ ^ 2 := by ring
  have hsol := (solve_two_state_chain (hsq ▸ one_sub_add_sq_ne_zero G.p₂)
    (by linarith) h1).2
  rwa [hsq] at hsol

/-- Boundary payoff $V_3(2, 1, 0) = 0$. -/
theorem v3_210 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 2 (hK3 ▸ state3_210) = 0 := by
  obtain ⟨h1, h2⟩ := edge12_equations G hK3 x 2
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_add, add_zero] at h1 h2
  exact (solve_zero_chain (one_sub_add_sq_ne_zero G.p₁) h2 h1).2

/-- Boundary payoff $V_3(1, 2, 0) = 0$. -/
theorem v3_120 (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 2 (hK3 ▸ state3_120) = 0 := by
  obtain ⟨h1, h2⟩ := edge12_equations G hK3 x 2
  simp only [stationaryPayoff_terminal_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_add, add_zero] at h1 h2
  exact (solve_zero_chain (one_sub_add_sq_ne_zero G.p₁) h2 h1).1

/-! ### Exact Interior Payoff Formula at $(1, 1, 1)$ -/

/-- Affine remainder polynomial $\Pi_1(x_2, x_3)$ in the factored expression for $V_1(1, 1, 1)$. -/
def k3Remainder1 (p₁ p₂ p₃ x₂ x₃ : ℝ) : ℝ :=
  p₁ * (1 - p₃) * (1 - x₂) * (1 - p₁ + p₁ ^ 2) +
  p₁ * (1 - p₃) * (x₃ + 1) * (1 - p₃ + p₃ ^ 2) +
  (1 - p₃) ^ 2 * (1 - p₂) * (x₂ + 1 - x₃) * (1 - p₁ + p₁ ^ 2) +
  p₁ ^ 2 * p₂ * (x₂ + 1 - x₃) * (1 - p₃ + p₃ ^ 2)

/-- Cyclic affine remainder polynomial $\Pi_2(x_3, x_1)$ for $V_2(1, 1, 1)$. -/
def k3Remainder2 (p₁ p₂ p₃ x₃ x₁ : ℝ) : ℝ :=
  k3Remainder1 p₂ p₃ p₁ x₃ x₁

/-- Cyclic affine remainder polynomial $\Pi_3(x_1, x_2)$ for $V_3(1, 1, 1)$. -/
def k3Remainder3 (p₁ p₂ p₃ x₁ x₂ : ℝ) : ℝ :=
  k3Remainder1 p₃ p₁ p₂ x₁ x₂

private lemma interior_step_equation (G : GameParams) (hK3 : G.K = 3)
    (x : StationaryProfile G.K) (n : Fin 3) :
    let x₁ := x.x₁ (hK3 ▸ state3_111)
    let x₂ := x.x₂ (hK3 ▸ state3_111)
    let x₃ := x.x₃ (hK3 ▸ state3_111)
    stationaryPayoff G x n (hK3 ▸ state3_111.1) =
      (x₁ + 1 - x₂) / 3 * (G.p₁ * stationaryPayoff G x n (hK3 ▸ state3_201) +
        (1 - G.p₁) * stationaryPayoff G x n (hK3 ▸ state3_021)) +
      (x₂ + 1 - x₃) / 3 * (G.p₂ * stationaryPayoff G x n (hK3 ▸ state3_120) +
        (1 - G.p₂) * stationaryPayoff G x n (hK3 ▸ state3_102)) +
      (x₃ + 1 - x₁) / 3 * (G.p₃ * stationaryPayoff G x n (hK3 ▸ state3_012) +
        (1 - G.p₃) * stationaryPayoff G x n (hK3 ▸ state3_210)) := by
  revert x
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
  dsimp only at hK3
  subst hK3
  intro x
  dsimp only [state3_111]
  rw [stationaryPayoff_step_eq, sum_state3]
  simp_rw [transitionMatrix_interior_eq _ x (s := ⟨(1, 1, 1), rfl⟩)
    (by rw [isInterior_def]; dsimp only; omega)]
  have hs01 : (⟨(1 + 1, 1 - 1, 1), rfl⟩ : State 3) = state3_201 := rfl
  have hs10 : (⟨(1 - 1, 1 + 1, 1), rfl⟩ : State 3) = state3_021 := rfl
  have hs12 : (⟨(1, 1 + 1, 1 - 1), rfl⟩ : State 3) = state3_120 := rfl
  have hs21 : (⟨(1, 1 - 1, 1 + 1), rfl⟩ : State 3) = state3_102 := rfl
  have hs20 : (⟨(1 - 1, 1, 1 + 1), rfl⟩ : State 3) = state3_012 := rfl
  have hs02 : (⟨(1 + 1, 1, 1 - 1), rfl⟩ : State 3) = state3_210 := rfl
  rw [hs01, hs10, hs12, hs21, hs20, hs02]
  simp only [state3_111, state3_300, state3_030, state3_003,
    state3_210, state3_120, state3_201, state3_102, state3_021, state3_012,
    Subtype.mk.injEq, Prod.mk.injEq]
  norm_num
  ring

/-- Four-term rational expansion of player 1's interior payoff $V_1(1, 1, 1)$. -/
theorem v1_111_expanded (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    let x₁ := x.x₁ (hK3 ▸ state3_111)
    let x₂ := x.x₂ (hK3 ▸ state3_111)
    let x₃ := x.x₃ (hK3 ▸ state3_111)
    stationaryPayoff G x 0 (hK3 ▸ state3_111.1) =
      (1 - G.p₃) * (x₁ + 1 - x₂) * G.p₁ / (3 * (G.p₃ ^ 2 - G.p₃ + 1)) +
      G.p₁ * (x₃ + 1 - x₁) * (1 - G.p₃) / (3 * (G.p₁ ^ 2 - G.p₁ + 1)) +
      (1 - G.p₃) ^ 2 * (x₂ + 1 - x₃) * (1 - G.p₂) / (3 * (G.p₃ ^ 2 - G.p₃ + 1)) +
      G.p₁ ^ 2 * (x₂ + 1 - x₃) * G.p₂ / (3 * (G.p₁ ^ 2 - G.p₁ + 1)) := by
  dsimp only
  rw [interior_step_equation G hK3 x 0,
    v1_201 G hK3 x, v1_021 G hK3 x, v1_120 G hK3 x, v1_102 G hK3 x, v1_012 G hK3 x, v1_210 G hK3 x]
  have hd1 : G.p₁ ^ 2 - G.p₁ + 1 = 1 - G.p₁ + G.p₁ ^ 2 := by ring
  have hd3 : G.p₃ ^ 2 - G.p₃ + 1 = 1 - G.p₃ + G.p₃ ^ 2 := by ring
  have hne1 : 1 - G.p₁ + G.p₁ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₁
  have hne3 : 1 - G.p₃ + G.p₃ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₃
  rw [hd1, hd3]
  field_simp [hne1, hne3]
  ring

/-- Factored bilinear payoff formula `eq03001` for player 1 at $(1, 1, 1)$. -/
theorem v1_111_factored (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 0 (hK3 ▸ state3_111.1) =
      (G.p₁ * (1 - G.p₃) * (G.p₁ + G.p₃ - 1) * (G.p₁ - G.p₃) * x.x₁ (hK3 ▸ state3_111) +
        k3Remainder1 G.p₁ G.p₂ G.p₃ (x.x₂ (hK3 ▸ state3_111)) (x.x₃ (hK3 ▸ state3_111))) /
      (3 * (1 - G.p₃ + G.p₃ ^ 2) * (1 - G.p₁ + G.p₁ ^ 2)) := by
  rw [v1_111_expanded G hK3 x]
  have hd1 : G.p₁ ^ 2 - G.p₁ + 1 = 1 - G.p₁ + G.p₁ ^ 2 := by ring
  have hd3 : G.p₃ ^ 2 - G.p₃ + 1 = 1 - G.p₃ + G.p₃ ^ 2 := by ring
  have hne1 : 1 - G.p₁ + G.p₁ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₁
  have hne3 : 1 - G.p₃ + G.p₃ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₃
  rw [hd1, hd3, k3Remainder1]
  field_simp [hne1, hne3]
  ring

/-- Cyclic factored payoff formula for player 2 at $(1, 1, 1)$. -/
theorem v2_111_factored (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 1 (hK3 ▸ state3_111.1) =
      (G.p₂ * (1 - G.p₁) * (G.p₂ + G.p₁ - 1) * (G.p₂ - G.p₁) * x.x₂ (hK3 ▸ state3_111) +
        k3Remainder2 G.p₁ G.p₂ G.p₃ (x.x₃ (hK3 ▸ state3_111)) (x.x₁ (hK3 ▸ state3_111))) /
      (3 * (1 - G.p₁ + G.p₁ ^ 2) * (1 - G.p₂ + G.p₂ ^ 2)) := by
  rw [interior_step_equation G hK3 x 1,
    v2_201 G hK3 x, v2_021 G hK3 x, v2_120 G hK3 x, v2_102 G hK3 x, v2_012 G hK3 x, v2_210 G hK3 x]
  have hne1 : 1 - G.p₁ + G.p₁ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₁
  have hne2 : 1 - G.p₂ + G.p₂ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₂
  rw [k3Remainder2, k3Remainder1]
  field_simp [hne1, hne2]
  ring

/-- Cyclic factored payoff formula for player 3 at $(1, 1, 1)$. -/
theorem v3_111_factored (G : GameParams) (hK3 : G.K = 3) (x : StationaryProfile G.K) :
    stationaryPayoff G x 2 (hK3 ▸ state3_111.1) =
      (G.p₃ * (1 - G.p₂) * (G.p₃ + G.p₂ - 1) * (G.p₃ - G.p₂) * x.x₃ (hK3 ▸ state3_111) +
        k3Remainder3 G.p₁ G.p₂ G.p₃ (x.x₁ (hK3 ▸ state3_111)) (x.x₂ (hK3 ▸ state3_111))) /
      (3 * (1 - G.p₂ + G.p₂ ^ 2) * (1 - G.p₃ + G.p₃ ^ 2)) := by
  rw [interior_step_equation G hK3 x 2,
    v3_201 G hK3 x, v3_021 G hK3 x, v3_120 G hK3 x, v3_102 G hK3 x, v3_012 G hK3 x, v3_210 G hK3 x]
  have hne2 : 1 - G.p₂ + G.p₂ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₂
  have hne3 : 1 - G.p₃ + G.p₃ ^ 2 ≠ 0 := one_sub_add_sq_ne_zero G.p₃
  rw [k3Remainder3, k3Remainder1]
  field_simp [hne2, hne3]
  ring

/-! ### Optimal Strategies, Nash Equilibrium, and Uniqueness for $K = 3$ -/

/-- A stationary strategy profile $\mathbf{x}$ is a *stationary Nash equilibrium* if no player
$n \in \{0, 1, 2\}$ can strictly increase their expected payoff from any initial state
$\mathbf{s}_0 \in S$ by a unilateral stationary deviation $y_n$. -/
def IsStationaryNE (G : GameParams) (x : StationaryProfile G.K) : Prop :=
  ∀ (n : Fin 3) (s₀ : State G.K) (y : {s : State G.K // IsInterior s} → ℝ)
    (hy : ∀ s, y s ∈ Set.Icc 0 1),
    stationaryPayoff G (x.update n y hy) n s₀ ≤ stationaryPayoff G x n s₀

lemma isStationaryNE_def (G : GameParams) (x : StationaryProfile G.K) :
    IsStationaryNE G x =
      ∀ (n : Fin 3) (s₀ : State G.K) (y : {s : State G.K // IsInterior s} → ℝ)
        (hy : ∀ s, y s ∈ Set.Icc 0 1),
        stationaryPayoff G (x.update n y hy) n s₀ ≤ stationaryPayoff G x n s₀ := by
  unfold IsStationaryNE
  rfl

/-- Optimal stationary action probability $\widehat{x}_n(1, 1, 1)$ in equation (2) (`eq03002`). -/
noncomputable def k3OptCoord (a b : ℝ) : ℝ :=
  if 0 < (a + b - 1) * (a - b) then 1 else 0

lemma k3OptCoord_def (a b : ℝ) :
    k3OptCoord a b = if 0 < (a + b - 1) * (a - b) then 1 else 0 := by
  unfold k3OptCoord
  rfl

lemma k3OptCoord_mem_Icc (a b : ℝ) : k3OptCoord a b ∈ Set.Icc 0 1 := by
  rw [k3OptCoord_def]
  split_ifs <;> simp

lemma k3OptCoord_eq_zero_or_one (a b : ℝ) : k3OptCoord a b = 0 ∨ k3OptCoord a b = 1 := by
  rw [k3OptCoord_def]
  split_ifs <;> simp

lemma k3OptCoord_eq_one_iff (a b : ℝ) :
    k3OptCoord a b = 1 ↔ (0 < a + b - 1 ∧ 0 < a - b) ∨ (a + b - 1 < 0 ∧ a - b < 0) := by
  rw [k3OptCoord_def, ite_eq_left_iff]
  constructor
  · intro h
    by_contra hnot
    exact absurd (mul_pos_iff.mp (by by_contra hle; exact absurd (h hle) zero_ne_one)) hnot
  · intro h hle
    exact absurd (mul_pos_iff.mpr h) hle

/-- Candidate optimal stationary strategy profile $\widehat{\mathbf{x}}$ for $K = 3$. -/
noncomputable def k3OptProfile (G : GameParams) (_hK3 : G.K = 3) : StationaryProfile G.K where
  x₁ _ := k3OptCoord G.p₁ G.p₃
  x₂ _ := k3OptCoord G.p₂ G.p₁
  x₃ _ := k3OptCoord G.p₃ G.p₂
  hx₁ _ := k3OptCoord_mem_Icc G.p₁ G.p₃
  hx₂ _ := k3OptCoord_mem_Icc G.p₂ G.p₁
  hx₃ _ := k3OptCoord_mem_Icc G.p₃ G.p₂

/-- The optimal stationary profile $\widehat{\mathbf{x}}$ for $K = 3$ is deterministic. -/
theorem isDeterministicStrategy_k3OptProfile (G : GameParams) (hK3 : G.K = 3) :
    IsDeterministicStrategy (k3OptProfile G hK3).toStrategyProfile := by
  rw [isDeterministicStrategy_def]
  intro n h m
  by_cases ht : h.lastState ∈ terminalSet G.K
  · left
    exact StrategyProfile.eq_zero_of_terminal _ n h ht m
  · by_cases hn : cap h.lastState n = 0
    · left
      exact StrategyProfile.eq_zero_of_cap_eq_zero _ n h hn m
    · by_cases hs : IsInterior h.lastState
      · rw [StationaryProfile.toStrategyProfile_prob_interior _ G.hK n h hs m]
        fin_cases n <;> fin_cases m
        · left; simp
        · rcases k3OptCoord_eq_zero_or_one G.p₁ G.p₃ with h | h <;> simp [k3OptProfile, h]
        · rcases k3OptCoord_eq_zero_or_one G.p₁ G.p₃ with h | h <;> simp [k3OptProfile, h]
        · rcases k3OptCoord_eq_zero_or_one G.p₂ G.p₁ with h | h <;> simp [k3OptProfile, h]
        · left; simp
        · rcases k3OptCoord_eq_zero_or_one G.p₂ G.p₁ with h | h <;> simp [k3OptProfile, h]
        · rcases k3OptCoord_eq_zero_or_one G.p₃ G.p₂ with h | h <;> simp [k3OptProfile, h]
        · rcases k3OptCoord_eq_zero_or_one G.p₃ G.p₂ with h | h <;> simp [k3OptProfile, h]
        · left; simp
      · by_cases hmn : m = n
        · subst hmn
          left
          exact StrategyProfile.self_zero _ m h
        · by_cases hm : cap h.lastState m = 0
          · left
            exact StrategyProfile.zero_cap_zero _ n h m hm
          · right
            exact StationaryProfile.toStrategyProfile_prob_boundary_active _ h ht hs
              (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) hmn

private lemma stationaryPayoff_k3_noninterior_eq (G : GameParams) (hK3 : G.K = 3)
    (x x' : StationaryProfile G.K) (n : Fin 3) {s : State G.K} (hs : s ≠ hK3 ▸ state3_111.1) :
    stationaryPayoff G x n s = stationaryPayoff G x' n s := by
  revert x x' s
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
  dsimp only at hK3
  subst hK3
  intro x x' s hs
  rcases state3_eq_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [state3_300]
    rw [← terminalState_zero 3, stationaryPayoff_terminal_eq, stationaryPayoff_terminal_eq]
  · dsimp only [state3_030]
    rw [← terminalState_one 3, stationaryPayoff_terminal_eq, stationaryPayoff_terminal_eq]
  · dsimp only [state3_003]
    rw [← terminalState_two 3, stationaryPayoff_terminal_eq, stationaryPayoff_terminal_eq]
  · fin_cases n
    · exact (v1_210 _ rfl x).trans (v1_210 _ rfl x').symm
    · exact (v2_210 _ rfl x).trans (v2_210 _ rfl x').symm
    · exact (v3_210 _ rfl x).trans (v3_210 _ rfl x').symm
  · fin_cases n
    · exact (v1_120 _ rfl x).trans (v1_120 _ rfl x').symm
    · exact (v2_120 _ rfl x).trans (v2_120 _ rfl x').symm
    · exact (v3_120 _ rfl x).trans (v3_120 _ rfl x').symm
  · fin_cases n
    · exact (v1_201 _ rfl x).trans (v1_201 _ rfl x').symm
    · exact (v2_201 _ rfl x).trans (v2_201 _ rfl x').symm
    · exact (v3_201 _ rfl x).trans (v3_201 _ rfl x').symm
  · fin_cases n
    · exact (v1_102 _ rfl x).trans (v1_102 _ rfl x').symm
    · exact (v2_102 _ rfl x).trans (v2_102 _ rfl x').symm
    · exact (v3_102 _ rfl x).trans (v3_102 _ rfl x').symm
  · fin_cases n
    · exact (v1_021 _ rfl x).trans (v1_021 _ rfl x').symm
    · exact (v2_021 _ rfl x).trans (v2_021 _ rfl x').symm
    · exact (v3_021 _ rfl x).trans (v3_021 _ rfl x').symm
  · fin_cases n
    · exact (v1_012 _ rfl x).trans (v1_012 _ rfl x').symm
    · exact (v2_012 _ rfl x).trans (v2_012 _ rfl x').symm
    · exact (v3_012 _ rfl x).trans (v3_012 _ rfl x').symm
  · exact absurd rfl hs

private lemma optimal_linear_le {c u : ℝ} (d : ℝ) (hu : u ∈ Set.Icc 0 1) (hd : 0 < d) :
    d * c * u ≤ d * c * (if 0 < c then 1 else 0) := by
  split_ifs with hc
  · have hpos : 0 ≤ d * c := mul_nonneg hd.le hc.le
    nlinarith [hu.2]
  · push Not at hc
    have hneg : d * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hc
    nlinarith [hu.1]

/-- $\widehat{\mathbf{x}} = (\widehat{x}_1, \widehat{x}_2, \widehat{x}_3)$ is a stationary Nash
equilibrium of $\Gamma_3(\mathbf{p}, 3)$. -/
theorem isStationaryNE_k3OptProfile (G : GameParams) (hK3 : G.K = 3) :
    IsStationaryNE G (k3OptProfile G hK3) := by
  intro n s₀ y hy
  by_cases hs₀ : s₀ = hK3 ▸ state3_111.1
  · subst hs₀
    have hn0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hn1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hn2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases n
    · rw [hn0, v1_111_factored G hK3, v1_111_factored G hK3]
      have hden : 0 < 3 * (1 - G.p₃ + G.p₃ ^ 2) * (1 - G.p₁ + G.p₁ ^ 2) :=
        mul_pos (mul_pos (by norm_num) (one_sub_add_sq_pos G.p₃)) (one_sub_add_sq_pos G.p₁)
      refine div_le_div_of_nonneg_right ?_ hden.le
      simp only [StationaryProfile.update_zero, k3OptProfile, k3OptCoord_def]
      have hopt := optimal_linear_le (c := (G.p₁ + G.p₃ - 1) * (G.p₁ - G.p₃))
        (G.p₁ * (1 - G.p₃)) (hy (hK3 ▸ state3_111)) (mul_pos G.hp₁.1 (by linarith [G.hp₃.2]))
      linarith
    · rw [hn1, v2_111_factored G hK3, v2_111_factored G hK3]
      have hden : 0 < 3 * (1 - G.p₁ + G.p₁ ^ 2) * (1 - G.p₂ + G.p₂ ^ 2) :=
        mul_pos (mul_pos (by norm_num) (one_sub_add_sq_pos G.p₁)) (one_sub_add_sq_pos G.p₂)
      refine div_le_div_of_nonneg_right ?_ hden.le
      simp only [StationaryProfile.update_one, k3OptProfile, k3OptCoord_def]
      have hopt := optimal_linear_le (c := (G.p₂ + G.p₁ - 1) * (G.p₂ - G.p₁))
        (G.p₂ * (1 - G.p₁)) (hy (hK3 ▸ state3_111)) (mul_pos G.hp₂.1 (by linarith [G.hp₁.2]))
      linarith
    · rw [hn2, v3_111_factored G hK3, v3_111_factored G hK3]
      have hden : 0 < 3 * (1 - G.p₂ + G.p₂ ^ 2) * (1 - G.p₃ + G.p₃ ^ 2) :=
        mul_pos (mul_pos (by norm_num) (one_sub_add_sq_pos G.p₂)) (one_sub_add_sq_pos G.p₃)
      refine div_le_div_of_nonneg_right ?_ hden.le
      simp only [StationaryProfile.update_two, k3OptProfile, k3OptCoord_def]
      have hopt := optimal_linear_le (c := (G.p₃ + G.p₂ - 1) * (G.p₃ - G.p₂))
        (G.p₃ * (1 - G.p₂)) (hy (hK3 ▸ state3_111)) (mul_pos G.hp₃.1 (by linarith [G.hp₂.2]))
      linarith
  · exact (stationaryPayoff_k3_noninterior_eq G hK3 _ _ n hs₀).le

private lemma unique_optimal_linear {c u : ℝ} (d : ℝ) (hd : 0 < d) (hc : c ≠ 0)
    (hu : u ∈ Set.Icc 0 1) (hmax : ∀ y ∈ Set.Icc 0 1, d * c * y ≤ d * c * u) :
    u = if 0 < c then 1 else 0 := by
  split_ifs with hpos
  · have h1 := hmax 1 ⟨zero_le_one, le_rfl⟩
    have hdc : 0 < d * c := mul_pos hd hpos
    have : 1 ≤ u := by nlinarith
    linarith [hu.2]
  · push Not at hpos
    have hneg : c < 0 := lt_of_le_of_ne hpos hc
    have h0 := hmax 0 ⟨le_rfl, zero_le_one⟩
    have hdc : d * c < 0 := mul_neg_of_pos_of_neg hd hneg
    have : u ≤ 0 := by nlinarith
    linarith [hu.1]

/-- Strict uniqueness of the stationary Nash equilibrium $\widehat{\mathbf{x}}$ for $K = 3$
whenever $(p_1 + p_3 - 1)(p_1 - p_3) \ne 0$, $(p_2 + p_1 - 1)(p_2 - p_1) \ne 0$, and
$(p_3 + p_2 - 1)(p_3 - p_2) \ne 0$. -/
theorem unique_stationaryNE_k3_of_nondegenerate (G : GameParams) (hK3 : G.K = 3)
    (h1 : (G.p₁ + G.p₃ - 1) * (G.p₁ - G.p₃) ≠ 0)
    (h2 : (G.p₂ + G.p₁ - 1) * (G.p₂ - G.p₁) ≠ 0)
    (h3 : (G.p₃ + G.p₂ - 1) * (G.p₃ - G.p₂) ≠ 0)
    {x : StationaryProfile G.K} (hx : IsStationaryNE G x) :
    x = k3OptProfile G hK3 := by
  ext s
  · have hs : s = hK3 ▸ state3_111 := by
      revert s
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
      dsimp only at hK3
      subst hK3
      exact interior_state3_eq
    rw [hs]
    have hden : 0 < 3 * (1 - G.p₃ + G.p₃ ^ 2) * (1 - G.p₁ + G.p₁ ^ 2) :=
      mul_pos (mul_pos (by norm_num) (one_sub_add_sq_pos G.p₃)) (one_sub_add_sq_pos G.p₁)
    refine unique_optimal_linear (G.p₁ * (1 - G.p₃))
      (mul_pos G.hp₁.1 (by linarith [G.hp₃.2])) h1 (x.hx₁ (hK3 ▸ state3_111)) ?_
    intro y hy
    have hne := hx 0 (hK3 ▸ state3_111.1) (fun _ ↦ y) (fun _ ↦ hy)
    rw [v1_111_factored G hK3, v1_111_factored G hK3, div_le_div_iff_of_pos_right hden] at hne
    simp only [StationaryProfile.update_zero] at hne
    linarith
  · have hs : s = hK3 ▸ state3_111 := by
      revert s
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
      dsimp only at hK3
      subst hK3
      exact interior_state3_eq
    rw [hs]
    have hden : 0 < 3 * (1 - G.p₁ + G.p₁ ^ 2) * (1 - G.p₂ + G.p₂ ^ 2) :=
      mul_pos (mul_pos (by norm_num) (one_sub_add_sq_pos G.p₁)) (one_sub_add_sq_pos G.p₂)
    refine unique_optimal_linear (G.p₂ * (1 - G.p₁))
      (mul_pos G.hp₂.1 (by linarith [G.hp₁.2])) h2 (x.hx₂ (hK3 ▸ state3_111)) ?_
    intro y hy
    have hne := hx 1 (hK3 ▸ state3_111.1) (fun _ ↦ y) (fun _ ↦ hy)
    rw [v2_111_factored G hK3, v2_111_factored G hK3, div_le_div_iff_of_pos_right hden] at hne
    simp only [StationaryProfile.update_one] at hne
    linarith
  · have hs : s = hK3 ▸ state3_111 := by
      revert s
      obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, K, hK⟩ := G
      dsimp only at hK3
      subst hK3
      exact interior_state3_eq
    rw [hs]
    have hden : 0 < 3 * (1 - G.p₂ + G.p₂ ^ 2) * (1 - G.p₃ + G.p₃ ^ 2) :=
      mul_pos (mul_pos (by norm_num) (one_sub_add_sq_pos G.p₂)) (one_sub_add_sq_pos G.p₃)
    refine unique_optimal_linear (G.p₃ * (1 - G.p₂))
      (mul_pos G.hp₃.1 (by linarith [G.hp₂.2])) h3 (x.hx₃ (hK3 ▸ state3_111)) ?_
    intro y hy
    have hne := hx 2 (hK3 ▸ state3_111.1) (fun _ ↦ y) (fun _ ↦ hy)
    rw [v3_111_factored G hK3, v3_111_factored G hK3, div_le_div_iff_of_pos_right hden] at hne
    simp only [StationaryProfile.update_two] at hne
    linarith

/-- Symmetric tie witness at $p_1 = p_2 = p_3 = 1/2$ for $K = 3$: every stationary profile
$\mathbf{x}$ is a stationary Nash equilibrium with $V_n(1, 1, 1) = 1/3$, so the stationary
Nash equilibrium is not unique. -/
theorem not_unique_stationaryNE_k3_symm (G : GameParams) (hK3 : G.K = 3)
    (hp₁ : G.p₁ = 1 / 2) (hp₂ : G.p₂ = 1 / 2) (hp₃ : G.p₃ = 1 / 2) :
    (∀ x : StationaryProfile G.K,
      IsStationaryNE G x ∧ ∀ n : Fin 3, stationaryPayoff G x n (hK3 ▸ state3_111.1) = 1 / 3) ∧
    ∃ x x' : StationaryProfile G.K, IsStationaryNE G x ∧ IsStationaryNE G x' ∧ x ≠ x' := by
  have hint : ∀ (x : StationaryProfile G.K) (n : Fin 3),
      stationaryPayoff G x n (hK3 ▸ state3_111.1) = 1 / 3 := by
    intro x n
    have hn0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hn1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hn2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases n
    · rw [hn0, v1_111_factored G hK3 x, hp₁, hp₂, hp₃, k3Remainder1]
      ring
    · rw [hn1, v2_111_factored G hK3 x, hp₁, hp₂, hp₃, k3Remainder2, k3Remainder1]
      ring
    · rw [hn2, v3_111_factored G hK3 x, hp₁, hp₂, hp₃, k3Remainder3, k3Remainder1]
      ring
  have hne_all : ∀ x : StationaryProfile G.K, IsStationaryNE G x := by
    intro x n s₀ y hy
    by_cases hs₀ : s₀ = hK3 ▸ state3_111.1
    · subst hs₀
      rw [hint (x.update n y hy) n, hint x n]
    · exact (stationaryPayoff_k3_noninterior_eq G hK3 _ _ n hs₀).le
  let x₀ : StationaryProfile G.K := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : StationaryProfile G.K := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨fun x ↦ ⟨hne_all x, hint x⟩, x₀, x₁, hne_all x₀, hne_all x₁, ?_⟩
  intro heq
  have hval := congrFun (congrArg StationaryProfile.x₁ heq) (hK3 ▸ state3_111)
  norm_num [x₀, x₁] at hval

end Papers.arxiv_2406_07878
