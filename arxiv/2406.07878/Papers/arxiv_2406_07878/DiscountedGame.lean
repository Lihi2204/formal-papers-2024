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
public import Papers.arxiv_2406_07878.CaseK3
public import Papers.arxiv_2406_07878.MarkovAnalysis
public import PaperLib.Probability.MarkovGame.FinkEquilibrium

/-!
# Auxiliary Discounted Stochastic Game $\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$

Formalization of the auxiliary discounted stochastic game in Section 4.3 ("Stationary Equilibria")
of *A Game Theoretic Analysis of the Three-Gambler Ruin Game* under standard Lean axioms:

1. **Augmented state space and transition kernel**: `DiscountedState K = Option (State K)` with
   absorbing sink $\overline{s}$ (`none`), turn payoffs `discountedTurnPayoff`, row-stochastic
   transition matrix `discountedTransitionMatrix` (`isStochasticMatrix_discountedTransitionMatrix`),
   and expected total discounted payoff `discountedPayoff`.
2. **Existence of discounted stationary Nash equilibria**: `exists_discountedStationaryNE`,
   obtained by embedding $\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$ into Fink's equilibrium
   theorem (`ProbabilityTheory.exists_stationaryNashEquilibrium`).
3. **Unilateral deterministic best responses (`prop0401`)**:
   `exists_deterministic_discounted_bestResponse`, proving that against any fixed opposing profile
   $\mathbf{x}_{-n}$, player $n$ has a pure stationary best response simultaneously for all
   initial states $\mathbf{s}_0 \in S$.
4. **Hitting-time identity discrepancy (`prop0404` proof step)**:
   `discounted_payoff_ne_deterministic_power`, exhibiting a concrete instance where
   $\widetilde{Q}(\mathbf{s}_0, \widehat{\mathbf{x}}) \ne (\gamma^t, 0, 0)$ for every
   $t \in \mathbb{N}$ because absorption times are random.

## References
* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis,
  *A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`),
  Section 4.3.
-/

public section

namespace Papers.arxiv_2406_07878

open Filter Matrix Topology
open scoped Topology

/-! ### Auxiliary Discounted Stochastic Game $\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$ -/

/-- Augmented state space $S \cup \{\overline{s}\}$ of the auxiliary discounted game
$\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$, where `some s` represents $\mathbf{s} \in S$ and
`none` represents the absorbing sink state $\overline{s}$. -/
abbrev DiscountedState (K : ℕ) := Option (State K)

/-- Turn payoff function $q_n(s)$ in $\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$, equal to $1$
iff $s = \mathrm{some}(\text{terminal}_n)$ ($s \in S_n$) and $0$ otherwise. -/
@[expose] def discountedTurnPayoff (K : ℕ) (n : Fin 3) (s : DiscountedState K) : ℝ :=
  if s = some (terminalState K n) then 1 else 0

lemma discountedTurnPayoff_def (K : ℕ) (n : Fin 3) :
    discountedTurnPayoff K n = fun s ↦ if s = some (terminalState K n) then 1 else 0 :=
  rfl

@[simp]
lemma discountedTurnPayoff_apply (K : ℕ) (n : Fin 3) (s : DiscountedState K) :
    discountedTurnPayoff K n s = if s = some (terminalState K n) then 1 else 0 :=
  rfl

/-- Transition probability matrix $\widetilde{\Pi}(\mathbf{x})$ of
$\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$: `none` ($\overline{s}$) is absorbing, preterminal
states `some s` with $s \in S_\tau$ transit to `none` with probability $1$, and nonterminal
states `some s` evolve according to $\Pi(\mathbf{x})$. -/
@[expose] noncomputable def discountedTransitionMatrix (G : GameParams)
    (x : StationaryProfile G.K) :
    Matrix (DiscountedState G.K) (DiscountedState G.K) ℝ :=
  Matrix.of fun s s' ↦
    match s, s' with
    | none, none => 1
    | none, some _ => 0
    | some s, none => if s ∈ terminalSet G.K then 1 else 0
    | some s, some s' => if s ∈ terminalSet G.K then 0 else transitionMatrix G x s s'

lemma discountedTransitionMatrix_def (G : GameParams) (x : StationaryProfile G.K) :
    discountedTransitionMatrix G x =
      Matrix.of fun s s' ↦
        match s, s' with
        | none, none => 1
        | none, some _ => 0
        | some s, none => if s ∈ terminalSet G.K then 1 else 0
        | some s, some s' => if s ∈ terminalSet G.K then 0 else transitionMatrix G x s s' :=
  rfl

@[simp]
lemma discountedTransitionMatrix_none_none (G : GameParams) (x : StationaryProfile G.K) :
    discountedTransitionMatrix G x none none = 1 :=
  rfl

@[simp]
lemma discountedTransitionMatrix_none_some (G : GameParams) (x : StationaryProfile G.K)
    (s' : State G.K) :
    discountedTransitionMatrix G x none (some s') = 0 :=
  rfl

@[simp]
lemma discountedTransitionMatrix_some_none (G : GameParams) (x : StationaryProfile G.K)
    (s : State G.K) :
    discountedTransitionMatrix G x (some s) none = if s ∈ terminalSet G.K then 1 else 0 :=
  rfl

@[simp]
lemma discountedTransitionMatrix_some_some (G : GameParams) (x : StationaryProfile G.K)
    (s s' : State G.K) :
    discountedTransitionMatrix G x (some s) (some s') =
      if s ∈ terminalSet G.K then 0 else transitionMatrix G x s s' :=
  rfl

/-- The transition matrix $\widetilde{\Pi}(\mathbf{x})$ of
$\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$ is row-stochastic. -/
theorem isStochasticMatrix_discountedTransitionMatrix (G : GameParams)
    (x : StationaryProfile G.K) :
    ProbabilityTheory.IsStochasticMatrix (discountedTransitionMatrix G x) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · cases s with
    | none =>
      cases s' with
      | none => norm_num
      | some _ => norm_num
    | some u =>
      cases s' with
      | none =>
        simp only [discountedTransitionMatrix_some_none]
        split_ifs <;> norm_num
      | some v =>
        simp only [discountedTransitionMatrix_some_some]
        split_ifs
        · exact le_rfl
        · exact (isStochasticMatrix_transitionMatrix G x).nonneg u v
  · rw [Fintype.sum_option]
    cases s with
    | none => simp
    | some u =>
      simp only [discountedTransitionMatrix_some_none, discountedTransitionMatrix_some_some]
      by_cases hu : u ∈ terminalSet G.K
      · simp [hu]
      · simp only [hu, ↓reduceIte, zero_add]
        exact (isStochasticMatrix_transitionMatrix G x).row_sum u

/-- Discounted expected total payoff
$\widetilde{Q}_n(\mathbf{s}_0, \mathbf{x}) =
((I - \gamma \widetilde{\Pi}(\mathbf{x}))^{-1} q_n)(\mathbf{s}_0)$ for player $n$ starting from
$\mathbf{s}_0 \in S$ in $\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$. -/
@[expose] noncomputable def discountedPayoff (G : GameParams) (γ : ℝ) (x : StationaryProfile G.K)
    (n : Fin 3) (s₀ : State G.K) : ℝ :=
  ((1 - γ • discountedTransitionMatrix G x)⁻¹ *ᵥ discountedTurnPayoff G.K n) (some s₀)

lemma discountedPayoff_def (G : GameParams) (γ : ℝ) (x : StationaryProfile G.K)
    (n : Fin 3) (s₀ : State G.K) :
    discountedPayoff G γ x n s₀ =
      ((1 - γ • discountedTransitionMatrix G x)⁻¹ *ᵥ discountedTurnPayoff G.K n) (some s₀) :=
  rfl

/-- Stationary Nash equilibrium condition (`eq02011`) for the discounted game
$\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$. -/
@[expose] def IsDiscountedStationaryNE (G : GameParams) (γ : ℝ)
    (x : StationaryProfile G.K) : Prop :=
  ∀ (n : Fin 3) (s₀ : State G.K) (y : {s : State G.K // IsInterior s} → ℝ)
    (hy : ∀ s, y s ∈ Set.Icc 0 1),
    discountedPayoff G γ (x.update n y hy) n s₀ ≤ discountedPayoff G γ x n s₀

lemma isDiscountedStationaryNE_def (G : GameParams) (γ : ℝ) (x : StationaryProfile G.K) :
    IsDiscountedStationaryNE G γ x =
      ∀ (n : Fin 3) (s₀ : State G.K) (y : {s : State G.K // IsInterior s} → ℝ)
        (hy : ∀ s, y s ∈ Set.Icc 0 1),
        discountedPayoff G γ (x.update n y hy) n s₀ ≤ discountedPayoff G γ x n s₀ :=
  rfl

private def pureActionProfile (K : ℕ) (a : Fin 3 → Bool) : StationaryProfile K where
  x₁ _ := if a 0 then 1 else 0
  x₂ _ := if a 1 then 1 else 0
  x₃ _ := if a 2 then 1 else 0
  hx₁ _ := by split_ifs <;> simp
  hx₂ _ := by split_ifs <;> simp
  hx₃ _ := by split_ifs <;> simp

private noncomputable def discountedGameKernel (G : GameParams)
    (s : DiscountedState G.K) (a : Fin 3 → Bool) (s' : DiscountedState G.K) : ℝ :=
  discountedTransitionMatrix G (pureActionProfile G.K a) s s'

private def discountedGameReward (K : ℕ)
    (n : Fin 3) (s : DiscountedState K) (_a : Fin 3 → Bool) : ℝ :=
  discountedTurnPayoff K n s

private lemma isStochasticGameKernel_discountedGameKernel (G : GameParams) :
    ProbabilityTheory.IsStochasticGameKernel (discountedGameKernel G) := by
  intro a
  have hmat :
      (Matrix.of fun s s' ↦ discountedGameKernel G s a s') =
        discountedTransitionMatrix G (pureActionProfile G.K a) := by
    ext s s'
    rfl
  rw [hmat]
  exact isStochasticMatrix_discountedTransitionMatrix G (pureActionProfile G.K a)

private def behavioralToStationary (K : ℕ) (σ : Fin 3 → DiscountedState K → Bool → ℝ)
    (hσ : ∀ j s, ProbabilityTheory.IsProbDist (σ j s)) : StationaryProfile K where
  x₁ si := σ 0 (some si.1) true
  x₂ si := σ 1 (some si.1) true
  x₃ si := σ 2 (some si.1) true
  hx₁ si := (hσ 0 (some si.1)).mem_Icc true
  hx₂ si := (hσ 1 (some si.1)).mem_Icc true
  hx₃ si := (hσ 2 (some si.1)).mem_Icc true

private def stationaryToBehavioral {K : ℕ} (x : StationaryProfile K) :
    Fin 3 → DiscountedState K → Bool → ℝ :=
  fun j s b ↦
    match s with
    | none => if b then 1 else 0
    | some u =>
      if hs : IsInterior u then
        if b then x.coord j ⟨u, hs⟩ else 1 - x.coord j ⟨u, hs⟩
      else
        if b then 1 else 0

private lemma isProbDist_stationaryToBehavioral {K : ℕ} (x : StationaryProfile K) :
    ∀ j s, ProbabilityTheory.IsProbDist (stationaryToBehavioral x j s) := by
  intro j s
  rw [ProbabilityTheory.isProbDist_iff]
  cases s with
  | none =>
    refine ⟨fun b ↦ ?_, ?_⟩
    · simp only [stationaryToBehavioral]; split_ifs <;> norm_num
    · rw [Fintype.sum_bool]; simp [stationaryToBehavioral]
  | some u =>
    by_cases hs : IsInterior u
    · refine ⟨fun b ↦ ?_, ?_⟩
      · simp only [stationaryToBehavioral, hs, ↓reduceDIte]
        split_ifs
        · exact (x.coord_mem_Icc j ⟨u, hs⟩).1
        · linarith [(x.coord_mem_Icc j ⟨u, hs⟩).2]
      · rw [Fintype.sum_bool]
        simp only [stationaryToBehavioral, hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        ring
    · refine ⟨fun b ↦ ?_, ?_⟩
      · simp only [stationaryToBehavioral, hs, ↓reduceDIte]; split_ifs <;> norm_num
      · rw [Fintype.sum_bool]; simp [stationaryToBehavioral, hs]

private lemma sum_pi_bool_eq_one {p : Fin 3 → Bool → ℝ}
    (hp : ∀ j, ProbabilityTheory.IsProbDist (p j)) :
    ∑ a : Fin 3 → Bool, ∏ j : Fin 3, p j (a j) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ (hp j).sum_eq_one

private lemma sum_pi_bool_const {p : Fin 3 → Bool → ℝ}
    (hp : ∀ j, ProbabilityTheory.IsProbDist (p j)) (c : ℝ) :
    ∑ a : Fin 3 → Bool, (∏ j : Fin 3, p j (a j)) * c = c := by
  rw [← Finset.sum_mul, sum_pi_bool_eq_one hp, one_mul]

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun a := (a 0, a 1, a 2)
  invFun t := fun i ↦ match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨b0, b1, b2⟩; rfl

private lemma sum_pi_bool_zero_true {p : Fin 3 → Bool → ℝ}
    (hp : ∀ j, ProbabilityTheory.IsProbDist (p j)) :
    ∑ a : Fin 3 → Bool, (∏ j : Fin 3, p j (a j)) * (if a 0 then 1 else 0) = p 0 true := by
  rw [← Equiv.sum_comp fin3BoolEquiv.symm]
  simp only [fin3BoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.prod_univ_three, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  have h1 : p 1 true + p 1 false = 1 := by
    have := (hp 1).sum_eq_one; rwa [Fintype.sum_bool] at this
  have h2 : p 2 true + p 2 false = 1 := by
    have := (hp 2).sum_eq_one; rwa [Fintype.sum_bool] at this
  calc p 0 true * p 1 true * p 2 true + p 0 true * p 1 true * p 2 false +
      (p 0 true * p 1 false * p 2 true + p 0 true * p 1 false * p 2 false)
      = p 0 true * (p 1 true + p 1 false) * (p 2 true + p 2 false) := by ring
    _ = p 0 true := by rw [h1, h2, mul_one, mul_one]

private lemma sum_pi_bool_one_true {p : Fin 3 → Bool → ℝ}
    (hp : ∀ j, ProbabilityTheory.IsProbDist (p j)) :
    ∑ a : Fin 3 → Bool, (∏ j : Fin 3, p j (a j)) * (if a 1 then 1 else 0) = p 1 true := by
  rw [← Equiv.sum_comp fin3BoolEquiv.symm]
  simp only [fin3BoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.prod_univ_three, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  have h0 : p 0 true + p 0 false = 1 := by
    have := (hp 0).sum_eq_one; rwa [Fintype.sum_bool] at this
  have h2 : p 2 true + p 2 false = 1 := by
    have := (hp 2).sum_eq_one; rwa [Fintype.sum_bool] at this
  calc p 0 true * p 1 true * p 2 true + p 0 true * p 1 true * p 2 false +
      (p 0 false * p 1 true * p 2 true + p 0 false * p 1 true * p 2 false)
      = (p 0 true + p 0 false) * p 1 true * (p 2 true + p 2 false) := by ring
    _ = p 1 true := by rw [h0, h2, one_mul, mul_one]

private lemma sum_pi_bool_two_true {p : Fin 3 → Bool → ℝ}
    (hp : ∀ j, ProbabilityTheory.IsProbDist (p j)) :
    ∑ a : Fin 3 → Bool, (∏ j : Fin 3, p j (a j)) * (if a 2 then 1 else 0) = p 2 true := by
  rw [← Equiv.sum_comp fin3BoolEquiv.symm]
  simp only [fin3BoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.prod_univ_three, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  have h0 : p 0 true + p 0 false = 1 := by
    have := (hp 0).sum_eq_one; rwa [Fintype.sum_bool] at this
  have h1 : p 1 true + p 1 false = 1 := by
    have := (hp 1).sum_eq_one; rwa [Fintype.sum_bool] at this
  calc p 0 true * p 1 true * p 2 true + p 0 true * p 1 false * p 2 true +
      (p 0 false * p 1 true * p 2 true + p 0 false * p 1 false * p 2 true)
      = (p 0 true + p 0 false) * (p 1 true + p 1 false) * p 2 true := by ring
    _ = p 2 true := by rw [h0, h1, one_mul, one_mul]

private lemma transitionMatrix_noninterior_eq (G : GameParams)
    (x y : StationaryProfile G.K) {s : State G.K} (hs : ¬ IsInterior s) (s' : State G.K) :
    transitionMatrix G x s s' = transitionMatrix G y s s' := by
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

private lemma sgPolicyReward_discounted_eq (G : GameParams)
    {σ : Fin 3 → DiscountedState G.K → Bool → ℝ}
    (hσ : ∀ j s, ProbabilityTheory.IsProbDist (σ j s)) (n : Fin 3) :
    ProbabilityTheory.sgPolicyReward (discountedGameReward G.K) σ n =
      discountedTurnPayoff G.K n := by
  ext s
  rw [ProbabilityTheory.sgPolicyReward_apply]
  exact sum_pi_bool_const (fun j ↦ hσ j s) (discountedTurnPayoff G.K n s)

private lemma sgPolicyTransition_discounted_eq (G : GameParams)
    {σ : Fin 3 → DiscountedState G.K → Bool → ℝ}
    (hσ : ∀ j s, ProbabilityTheory.IsProbDist (σ j s)) :
    ProbabilityTheory.sgPolicyTransition (discountedGameKernel G) σ =
      discountedTransitionMatrix G (behavioralToStationary G.K σ hσ) := by
  ext s s'
  rw [ProbabilityTheory.sgPolicyTransition_apply]
  cases s with
  | none =>
    cases s' with
    | none =>
      simp only [discountedGameKernel, discountedTransitionMatrix_none_none]
      exact sum_pi_bool_const (fun j ↦ hσ j none) 1
    | some v =>
      simp only [discountedGameKernel, discountedTransitionMatrix_none_some]
      exact sum_pi_bool_const (fun j ↦ hσ j none) 0
  | some u =>
    cases s' with
    | none =>
      simp only [discountedGameKernel, discountedTransitionMatrix_some_none]
      exact sum_pi_bool_const (fun j ↦ hσ j (some u)) _
    | some v =>
      simp only [discountedGameKernel, discountedTransitionMatrix_some_some]
      by_cases hu : u ∈ terminalSet G.K
      · simp only [hu, ↓reduceIte]
        exact sum_pi_bool_const (fun j ↦ hσ j (some u)) 0
      · simp only [hu, ↓reduceIte]
        by_cases hint : IsInterior u
        · simp_rw [transitionMatrix_interior_eq G _ hint v, pureActionProfile]
          simp only [mul_add, Finset.sum_add_distrib]
          have hc0 : ∀ (c : ℝ) (d : State G.K),
              ∑ a : Fin 3 → Bool, (∏ j : Fin 3, σ j (some u) (a j)) *
                (if v = d then ((if a 0 then (1 : ℝ) else 0) +
                  (1 - if a 1 then (1 : ℝ) else 0)) / 3 * c else 0) =
              if v = d then ((σ 0 (some u) true + (1 - σ 1 (some u) true)) / 3 * c) else 0 := by
            intro c d
            split_ifs with hvd
            · have hlin : ∀ a : Fin 3 → Bool,
                  (∏ j : Fin 3, σ j (some u) (a j)) *
                    (((if a 0 then (1 : ℝ) else 0) +
                      (1 - if a 1 then (1 : ℝ) else 0)) / 3 * c) =
                  ((∏ j : Fin 3, σ j (some u) (a j)) * (if a 0 then 1 else 0) +
                   (∏ j : Fin 3, σ j (some u) (a j)) * 1 -
                   (∏ j : Fin 3, σ j (some u) (a j)) * (if a 1 then 1 else 0)) * (c / 3) := by
                intro a; ring
              simp_rw [hlin, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              rw [sum_pi_bool_zero_true (fun j ↦ hσ j (some u)),
                sum_pi_bool_const (fun j ↦ hσ j (some u)) 1,
                sum_pi_bool_one_true (fun j ↦ hσ j (some u))]
              ring
            · exact sum_pi_bool_const (fun j ↦ hσ j (some u)) 0
          have hc1 : ∀ (c : ℝ) (d : State G.K),
              ∑ a : Fin 3 → Bool, (∏ j : Fin 3, σ j (some u) (a j)) *
                (if v = d then ((if a 1 then (1 : ℝ) else 0) +
                  (1 - if a 2 then (1 : ℝ) else 0)) / 3 * c else 0) =
              if v = d then ((σ 1 (some u) true + (1 - σ 2 (some u) true)) / 3 * c) else 0 := by
            intro c d
            split_ifs with hvd
            · have hlin : ∀ a : Fin 3 → Bool,
                  (∏ j : Fin 3, σ j (some u) (a j)) *
                    (((if a 1 then (1 : ℝ) else 0) +
                      (1 - if a 2 then (1 : ℝ) else 0)) / 3 * c) =
                  ((∏ j : Fin 3, σ j (some u) (a j)) * (if a 1 then 1 else 0) +
                   (∏ j : Fin 3, σ j (some u) (a j)) * 1 -
                   (∏ j : Fin 3, σ j (some u) (a j)) * (if a 2 then 1 else 0)) * (c / 3) := by
                intro a; ring
              simp_rw [hlin, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              rw [sum_pi_bool_one_true (fun j ↦ hσ j (some u)),
                sum_pi_bool_const (fun j ↦ hσ j (some u)) 1,
                sum_pi_bool_two_true (fun j ↦ hσ j (some u))]
              ring
            · exact sum_pi_bool_const (fun j ↦ hσ j (some u)) 0
          have hc2 : ∀ (c : ℝ) (d : State G.K),
              ∑ a : Fin 3 → Bool, (∏ j : Fin 3, σ j (some u) (a j)) *
                (if v = d then ((if a 2 then (1 : ℝ) else 0) +
                  (1 - if a 0 then (1 : ℝ) else 0)) / 3 * c else 0) =
              if v = d then ((σ 2 (some u) true + (1 - σ 0 (some u) true)) / 3 * c) else 0 := by
            intro c d
            split_ifs with hvd
            · have hlin : ∀ a : Fin 3 → Bool,
                  (∏ j : Fin 3, σ j (some u) (a j)) *
                    (((if a 2 then (1 : ℝ) else 0) +
                      (1 - if a 0 then (1 : ℝ) else 0)) / 3 * c) =
                  ((∏ j : Fin 3, σ j (some u) (a j)) * (if a 2 then 1 else 0) +
                   (∏ j : Fin 3, σ j (some u) (a j)) * 1 -
                   (∏ j : Fin 3, σ j (some u) (a j)) * (if a 0 then 1 else 0)) * (c / 3) := by
                intro a; ring
              simp_rw [hlin, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              rw [sum_pi_bool_two_true (fun j ↦ hσ j (some u)),
                sum_pi_bool_const (fun j ↦ hσ j (some u)) 1,
                sum_pi_bool_zero_true (fun j ↦ hσ j (some u))]
              ring
            · exact sum_pi_bool_const (fun j ↦ hσ j (some u)) 0
          rw [hc0, hc0, hc1, hc1, hc2, hc2]
          rfl
        · simp_rw [transitionMatrix_noninterior_eq G _ (behavioralToStationary G.K σ hσ) hint v]
          exact sum_pi_bool_const (fun j ↦ hσ j (some u)) _

private lemma sgPolicyValue_discounted_eq (G : GameParams) (γ : ℝ)
    {σ : Fin 3 → DiscountedState G.K → Bool → ℝ}
    (hσ : ∀ j s, ProbabilityTheory.IsProbDist (σ j s)) (n : Fin 3) (s₀ : State G.K) :
    ProbabilityTheory.sgPolicyValue (discountedGameKernel G) (discountedGameReward G.K) γ σ n
        (some s₀) =
      discountedPayoff G γ (behavioralToStationary G.K σ hσ) n s₀ := by
  rw [ProbabilityTheory.sgPolicyValue_def, sgPolicyTransition_discounted_eq G hσ,
    sgPolicyReward_discounted_eq G hσ n, discountedPayoff_def]

/-- Existence of a stationary Nash equilibrium for $\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$
for every $\mathbf{p} \in (0, 1)^3$, $K \ge 3$, and $\gamma \in (0, 1)$, obtained by embedding
$\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$ into Fink's theorem (1964). -/
theorem exists_discountedStationaryNE (G : GameParams) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ x : StationaryProfile G.K, IsDiscountedStationaryNE G γ x := by
  obtain ⟨σ, hσ_ne⟩ :=
    ProbabilityTheory.exists_stationaryNashEquilibrium
      (isStochasticGameKernel_discountedGameKernel G) (discountedGameReward G.K) hγ₀.le hγ₁
  obtain ⟨hσ, hdev⟩ := hσ_ne
  refine ⟨behavioralToStationary G.K σ hσ, fun n s₀ y hy ↦ ?_⟩
  let τ : DiscountedState G.K → Bool → ℝ :=
    stationaryToBehavioral ((behavioralToStationary G.K σ hσ).update n y hy) n
  have hτ : ∀ s, ProbabilityTheory.IsProbDist (τ s) := fun s ↦
    isProbDist_stationaryToBehavioral _ n s
  have hσ' : ∀ j s, ProbabilityTheory.IsProbDist (Function.update σ n τ j s) := by
    intro j s
    rcases eq_or_ne j n with rfl | hjn
    · rw [Function.update_self]; exact hτ s
    · rw [Function.update_of_ne hjn]; exact hσ j s
  have hprof :
      behavioralToStationary G.K (Function.update σ n τ) hσ' =
        (behavioralToStationary G.K σ hσ).update n y hy := by
    ext si
    · fin_cases n <;> simp [behavioralToStationary, τ, stationaryToBehavioral, si.2]
    · fin_cases n <;> simp [behavioralToStationary, τ, stationaryToBehavioral, si.2]
    · fin_cases n <;> simp [behavioralToStationary, τ, stationaryToBehavioral, si.2]
  have hval := hdev n (some s₀) τ hτ
  rw [sgPolicyValue_discounted_eq G γ hσ' n s₀, hprof,
    sgPolicyValue_discounted_eq G γ hσ n s₀] at hval
  exact hval

/-! ### Unilateral Deterministic Best Responses (`prop0401`) -/

private noncomputable def singlePlayerDiscountedKernel (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3)
    (s : DiscountedState G.K) (a : Unit → Bool) (s' : DiscountedState G.K) : ℝ :=
  discountedTransitionMatrix G
    (x.update n (fun _ ↦ if a () then 1 else 0) (fun _ ↦ by split_ifs <;> simp)) s s'

private def singlePlayerDiscountedReward (K : ℕ) (n : Fin 3)
    (_ : Unit) (s : DiscountedState K) (_ : Unit → Bool) : ℝ :=
  discountedTurnPayoff K n s

private lemma isStochasticGameKernel_singlePlayerDiscountedKernel (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3) :
    ProbabilityTheory.IsStochasticGameKernel (singlePlayerDiscountedKernel G x n) := by
  intro a
  have hmat :
      (Matrix.of fun s s' ↦ singlePlayerDiscountedKernel G x n s a s') =
        discountedTransitionMatrix G
          (x.update n (fun _ ↦ if a () then 1 else 0) (fun _ ↦ by split_ifs <;> simp)) := by
    ext s s'; rfl
  rw [hmat]
  exact isStochasticMatrix_discountedTransitionMatrix G _

private def singlePlayerPolicyOfInterior {K : ℕ}
    (y : {s : State K // IsInterior s} → ℝ) :
    Unit → DiscountedState K → Bool → ℝ :=
  fun _ s b ↦
    match s with
    | none => if b then 1 else 0
    | some u =>
      if hs : IsInterior u then
        if b then y ⟨u, hs⟩ else 1 - y ⟨u, hs⟩
      else
        if b then 1 else 0

private lemma isProbDist_singlePlayerPolicyOfInterior {K : ℕ}
    {y : {s : State K // IsInterior s} → ℝ} (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    ∀ j s, ProbabilityTheory.IsProbDist (singlePlayerPolicyOfInterior y j s) := by
  intro j s
  rw [ProbabilityTheory.isProbDist_iff]
  cases s with
  | none =>
    refine ⟨fun b ↦ ?_, ?_⟩
    · simp only [singlePlayerPolicyOfInterior]; split_ifs <;> norm_num
    · rw [Fintype.sum_bool]; simp [singlePlayerPolicyOfInterior]
  | some u =>
    by_cases hs : IsInterior u
    · refine ⟨fun b ↦ ?_, ?_⟩
      · simp only [singlePlayerPolicyOfInterior, hs, ↓reduceDIte]
        split_ifs
        · exact (hy ⟨u, hs⟩).1
        · linarith [(hy ⟨u, hs⟩).2]
      · rw [Fintype.sum_bool]
        simp only [singlePlayerPolicyOfInterior, hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        ring
    · refine ⟨fun b ↦ ?_, ?_⟩
      · simp only [singlePlayerPolicyOfInterior, hs, ↓reduceDIte]; split_ifs <;> norm_num
      · rw [Fintype.sum_bool]; simp [singlePlayerPolicyOfInterior, hs]

private def unitBoolEquiv : (Unit → Bool) ≃ Bool where
  toFun a := a ()
  invFun b := fun _ ↦ b
  left_inv a := by ext u; cases u; rfl
  right_inv _ := rfl

private lemma transitionMatrix_update_interior_affine (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3)
    (y : {s : State G.K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1)
    {u : State G.K} (hu : IsInterior u) (v : State G.K) :
    transitionMatrix G (x.update n y hy) u v =
      y ⟨u, hu⟩ *
        transitionMatrix G (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) u v +
      (1 - y ⟨u, hu⟩) *
        transitionMatrix G (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) u v := by
  let si : {s : State G.K // IsInterior s} := ⟨u, hu⟩
  let y₁ : {s : State G.K // IsInterior s} → ℝ := fun _ ↦ 1
  let hy₁ : ∀ s, y₁ s ∈ Set.Icc 0 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  let y₀ : {s : State G.K // IsInterior s} → ℝ := fun _ ↦ 0
  let hy₀ : ∀ s, y₀ s ∈ Set.Icc 0 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  let x₁' := x.update n y₁ hy₁
  let x₀' := x.update n y₀ hy₀
  have h1 : (x.update n y hy).x₁ si = y si * x₁'.x₁ si + (1 - y si) * x₀'.x₁ si := by
    dsimp only [x₁', x₀']
    simp only [← StationaryProfile.coord_zero]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [StationaryProfile.coord_update_self, y₁, y₀]
      ring
    · simp only [StationaryProfile.coord_update_of_ne x (Ne.symm hn0)]
      ring
  have h2 : (x.update n y hy).x₂ si = y si * x₁'.x₂ si + (1 - y si) * x₀'.x₂ si := by
    dsimp only [x₁', x₀']
    simp only [← StationaryProfile.coord_one]
    by_cases hn1 : n = 1
    · subst hn1
      simp only [StationaryProfile.coord_update_self, y₁, y₀]
      ring
    · simp only [StationaryProfile.coord_update_of_ne x (Ne.symm hn1)]
      ring
  have h3 : (x.update n y hy).x₃ si = y si * x₁'.x₃ si + (1 - y si) * x₀'.x₃ si := by
    dsimp only [x₁', x₀']
    simp only [← StationaryProfile.coord_two]
    by_cases hn2 : n = 2
    · subst hn2
      simp only [StationaryProfile.coord_update_self, y₁, y₀]
      ring
    · simp only [StationaryProfile.coord_update_of_ne x (Ne.symm hn2)]
      ring
  change transitionMatrix G (x.update n y hy) si.1 v =
    y si * transitionMatrix G x₁' si.1 v + (1 - y si) * transitionMatrix G x₀' si.1 v
  rw [transitionMatrix_interior_eq G (x.update n y hy) hu v,
    transitionMatrix_interior_eq G x₁' hu v,
    transitionMatrix_interior_eq G x₀' hu v]
  dsimp only [si] at h1 h2 h3
  rw [h1, h2, h3]
  simp only [mul_add]
  have hrearr :
      ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ,
        (((((y si * a1 + y si * a2) + y si * a3) + y si * a4) + y si * a5) + y si * a6) +
        ((((((1 - y si) * b1 + (1 - y si) * b2) + (1 - y si) * b3) + (1 - y si) * b4) +
          (1 - y si) * b5) + (1 - y si) * b6) =
        (((((y si * a1 + (1 - y si) * b1) + (y si * a2 + (1 - y si) * b2)) +
          (y si * a3 + (1 - y si) * b3)) + (y si * a4 + (1 - y si) * b4)) +
          (y si * a5 + (1 - y si) * b5)) + (y si * a6 + (1 - y si) * b6) := by
    intros; ring
  rw [hrearr]
  repeat (first | apply congrArg₂ (· + ·) | (split_ifs <;> ring))

private lemma sgPolicyTransition_singlePlayer_eq (G : GameParams)
    (x : StationaryProfile G.K) (n : Fin 3)
    {y : {s : State G.K // IsInterior s} → ℝ} (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    ProbabilityTheory.sgPolicyTransition (singlePlayerDiscountedKernel G x n)
        (singlePlayerPolicyOfInterior y) =
      discountedTransitionMatrix G (x.update n y hy) := by
  ext s s'
  rw [ProbabilityTheory.sgPolicyTransition_apply, ← Equiv.sum_comp unitBoolEquiv.symm]
  simp only [unitBoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, Fintype.prod_unique,
    singlePlayerDiscountedKernel]
  cases s with
  | none =>
    cases s' with
    | none => simp [singlePlayerPolicyOfInterior]
    | some _ => simp [singlePlayerPolicyOfInterior]
  | some u =>
    cases s' with
    | none =>
      simp only [discountedTransitionMatrix_some_none, singlePlayerPolicyOfInterior]
      by_cases hint : IsInterior u
      · simp only [hint, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> ring
      · simp [hint]
    | some v =>
      simp only [discountedTransitionMatrix_some_some]
      by_cases hu : u ∈ terminalSet G.K
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        by_cases hint : IsInterior u
        · simp only [singlePlayerPolicyOfInterior, hint, ↓reduceDIte, ↓reduceIte,
            Bool.false_eq_true]
          rw [transitionMatrix_update_interior_affine G x n y hy hint v]
        · simp only [singlePlayerPolicyOfInterior, hint, ↓reduceDIte, ↓reduceIte,
            Bool.false_eq_true]
          rw [transitionMatrix_noninterior_eq G _ (x.update n y hy) hint v,
            transitionMatrix_noninterior_eq G _ (x.update n y hy) hint v]
          ring

private lemma sgPolicyReward_singlePlayer_eq (G : GameParams)
    (n : Fin 3) {τ : Unit → DiscountedState G.K → Bool → ℝ}
    (hτ : ∀ j s, ProbabilityTheory.IsProbDist (τ j s)) :
    ProbabilityTheory.sgPolicyReward (singlePlayerDiscountedReward G.K n) τ () =
      discountedTurnPayoff G.K n := by
  ext s
  rw [ProbabilityTheory.sgPolicyReward_apply, ← Equiv.sum_comp unitBoolEquiv.symm]
  simp only [unitBoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, Fintype.prod_unique,
    singlePlayerDiscountedReward]
  have hsum : τ () s true + τ () s false = 1 := by
    have := (hτ () s).sum_eq_one; rwa [Fintype.sum_bool] at this
  calc τ () s true * discountedTurnPayoff G.K n s + τ () s false * discountedTurnPayoff G.K n s
      = (τ () s true + τ () s false) * discountedTurnPayoff G.K n s := by ring
    _ = discountedTurnPayoff G.K n s := by rw [hsum, one_mul]

private lemma sgPolicyValue_singlePlayer_eq (G : GameParams) (γ : ℝ)
    (x : StationaryProfile G.K) (n : Fin 3)
    {y : {s : State G.K // IsInterior s} → ℝ} (hy : ∀ s, y s ∈ Set.Icc 0 1) (s₀ : State G.K) :
    ProbabilityTheory.sgPolicyValue (singlePlayerDiscountedKernel G x n)
        (singlePlayerDiscountedReward G.K n) γ (singlePlayerPolicyOfInterior y) () (some s₀) =
      discountedPayoff G γ (x.update n y hy) n s₀ := by
  rw [ProbabilityTheory.sgPolicyValue_def, sgPolicyTransition_singlePlayer_eq G x n hy,
    sgPolicyReward_singlePlayer_eq G n (isProbDist_singlePlayerPolicyOfInterior hy),
    discountedPayoff_def]

/-- Valid unilateral deterministic best-response theorem (`prop0401` / `eq02011`): for every
$\mathbf{p}$, $K \ge 3$, $\gamma \in (0, 1)$, opposing strategies $\mathbf{x}_{-n}$, and player
$n \in \{0, 1, 2\}$, player $n$ possesses a pure (deterministic) interior strategy achieving the
exact supremum discounted payoff against $\mathbf{x}_{-n}$ simultaneously from every initial
state $\mathbf{s}_0 \in S$. -/
theorem exists_deterministic_discounted_bestResponse (G : GameParams) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (x : StationaryProfile G.K) (n : Fin 3) :
    ∃ bₙ : {s : State G.K // IsInterior s} → Bool,
      let yₙ : {s : State G.K // IsInterior s} → ℝ := fun si ↦ if bₙ si then 1 else 0
      have hyₙ : ∀ s, yₙ s ∈ Set.Icc 0 1 := fun _ ↦ by dsimp only [yₙ]; split_ifs <;> simp
      ∀ (s₀ : State G.K) (y : {s : State G.K // IsInterior s} → ℝ)
        (hy : ∀ s, y s ∈ Set.Icc 0 1),
        discountedPayoff G γ (x.update n y hy) n s₀ ≤
          discountedPayoff G γ (x.update n yₙ hyₙ) n s₀ := by
  let P₁ := singlePlayerDiscountedKernel G x n
  let u₁ := singlePlayerDiscountedReward G.K n
  have hP₁ : ProbabilityTheory.IsStochasticGameKernel P₁ :=
    isStochasticGameKernel_singlePlayerDiscountedKernel G x n
  obtain ⟨τ, hτ_ne⟩ := ProbabilityTheory.exists_stationaryNashEquilibrium hP₁ u₁ hγ₀.le hγ₁
  obtain ⟨hτ, hopt⟩ := (ProbabilityTheory.isStationaryNashEquilibrium_iff_bellman
    hP₁ u₁ hγ₀.le hγ₁).mp hτ_ne
  let v : DiscountedState G.K → ℝ := ProbabilityTheory.sgPolicyValue P₁ u₁ γ τ ()
  let q1 (si : {s : State G.K // IsInterior s}) : ℝ :=
    ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () (some si.1) (fun b ↦ if b then 1 else 0)
  let q0 (si : {s : State G.K // IsInterior s}) : ℝ :=
    ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () (some si.1) (fun b ↦ if b then 0 else 1)
  let bₙ : {s : State G.K // IsInterior s} → Bool := fun si ↦ decide (q0 si < q1 si)
  let yₙ : {s : State G.K // IsInterior s} → ℝ := fun si ↦ if bₙ si then 1 else 0
  have hyₙ : ∀ s, yₙ s ∈ Set.Icc 0 1 := fun _ ↦ by dsimp only [yₙ]; split_ifs <;> simp
  refine ⟨bₙ, ?_⟩
  dsimp only
  have hv_eq :
      ProbabilityTheory.sgPolicyValue P₁ u₁ γ (singlePlayerPolicyOfInterior yₙ) () = v := by
    refine (ProbabilityTheory.eq_sgPolicyValue_of_bellman hP₁ u₁ hγ₀.le hγ₁
      (isProbDist_singlePlayerPolicyOfInterior hyₙ) () (v := v) fun s ↦ ?_).symm
    rw [← ProbabilityTheory.sgContinuationQ_self_eq]
    have hv_self :
        ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () s (τ () s) = v s := by
      rw [ProbabilityTheory.sgContinuationQ_self_eq,
        ← ProbabilityTheory.sgPolicyValue_bellman_eq hP₁ u₁ hγ₀.le hγ₁ hτ () s]
    have hq_indep : ∀ (y₁ y₂ : Bool → ℝ),
        ProbabilityTheory.sgContinuationQ P₁ u₁ γ v
          (singlePlayerPolicyOfInterior yₙ) () s y₁ =
        ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () s y₁ := by
      intro y₁ _
      simp only [ProbabilityTheory.sgContinuationQ_apply, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.erase_singleton, Finset.prod_empty, mul_one]
    rw [hq_indep (singlePlayerPolicyOfInterior yₙ () s) (τ () s)]
    cases s with
    | none =>
      have hconst : ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () none
          (singlePlayerPolicyOfInterior yₙ () none) =
          ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () none (τ () none) := by
        simp only [ProbabilityTheory.sgContinuationQ_apply, ← Equiv.sum_comp unitBoolEquiv.symm,
          unitBoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.erase_singleton, Finset.prod_empty, mul_one, P₁, u₁,
          singlePlayerDiscountedKernel, singlePlayerDiscountedReward,
          singlePlayerPolicyOfInterior, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul,
          Fintype.sum_option, discountedTransitionMatrix_none_none,
          discountedTransitionMatrix_none_some, Finset.sum_const_zero, add_zero]
        have hsum : τ () none true + τ () none false = 1 := by
          have := (hτ () none).sum_eq_one; rwa [Fintype.sum_bool] at this
        generalize discountedTurnPayoff G.K n none + γ * v none = c
        calc c = (τ () none true + τ () none false) * c := by rw [hsum, one_mul]
          _ = τ () none true * c + τ () none false * c := by ring
      rw [hconst, hv_self]
    | some u =>
      by_cases hint : IsInterior u
      · have hprob1 : ProbabilityTheory.IsProbDist (fun b : Bool ↦ if b then (1 : ℝ) else 0) := by
          rw [ProbabilityTheory.isProbDist_iff]
          exact ⟨fun b ↦ by split_ifs <;> norm_num, by rw [Fintype.sum_bool]; simp⟩
        have hprob0 : ProbabilityTheory.IsProbDist (fun b : Bool ↦ if b then (0 : ℝ) else 1) := by
          rw [ProbabilityTheory.isProbDist_iff]
          exact ⟨fun b ↦ by split_ifs <;> norm_num, by rw [Fintype.sum_bool]; simp⟩
        have hle1 : q1 ⟨u, hint⟩ ≤ v (some u) := hopt () (some u) _ hprob1
        have hle0 : q0 ⟨u, hint⟩ ≤ v (some u) := hopt () (some u) _ hprob0
        have hconv : v (some u) =
            τ () (some u) true * q1 ⟨u, hint⟩ + τ () (some u) false * q0 ⟨u, hint⟩ := by
          rw [← hv_self]
          simp only [q1, q0, ProbabilityTheory.sgContinuationQ_apply,
            ← Equiv.sum_comp unitBoolEquiv.symm, unitBoolEquiv, Equiv.coe_fn_symm_mk,
            Fintype.sum_bool, Finset.univ_unique, PUnit.default_eq_unit, Finset.erase_singleton,
            Finset.prod_empty, mul_one, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
            add_zero, zero_add]
        have hsum : τ () (some u) true + τ () (some u) false = 1 := by
          have := (hτ () (some u)).sum_eq_one; rwa [Fintype.sum_bool] at this
        have hp1 : 0 ≤ τ () (some u) true := (hτ () (some u)).nonneg true
        have hp0 : 0 ≤ τ () (some u) false := (hτ () (some u)).nonneg false
        by_cases hlt : q0 ⟨u, hint⟩ < q1 ⟨u, hint⟩
        · have hb : bₙ ⟨u, hint⟩ = true := decide_eq_true hlt
          have hpol : singlePlayerPolicyOfInterior yₙ () (some u) =
              fun b ↦ if b then 1 else 0 := by
            ext b; simp [singlePlayerPolicyOfInterior, hint, yₙ, hb]
          rw [hpol]
          change q1 ⟨u, hint⟩ = v (some u)
          have hprod : τ () (some u) false * q0 ⟨u, hint⟩ ≤
              τ () (some u) false * q1 ⟨u, hint⟩ :=
            mul_le_mul_of_nonneg_left (le_of_lt hlt) hp0
          have hv_le : v (some u) ≤ q1 ⟨u, hint⟩ := by
            calc v (some u)
                = τ () (some u) true * q1 ⟨u, hint⟩ +
                    τ () (some u) false * q0 ⟨u, hint⟩ := hconv
              _ ≤ τ () (some u) true * q1 ⟨u, hint⟩ +
                    τ () (some u) false * q1 ⟨u, hint⟩ := by linarith
              _ = (τ () (some u) true + τ () (some u) false) * q1 ⟨u, hint⟩ := by ring
              _ = q1 ⟨u, hint⟩ := by rw [hsum, one_mul]
          exact le_antisymm hle1 hv_le
        · have hb : bₙ ⟨u, hint⟩ = false := decide_eq_false hlt
          have hpol : singlePlayerPolicyOfInterior yₙ () (some u) =
              fun b ↦ if b then 0 else 1 := by
            ext b; simp [singlePlayerPolicyOfInterior, hint, yₙ, hb]
          rw [hpol]
          change q0 ⟨u, hint⟩ = v (some u)
          have hprod : τ () (some u) true * q1 ⟨u, hint⟩ ≤
              τ () (some u) true * q0 ⟨u, hint⟩ :=
            mul_le_mul_of_nonneg_left (le_of_not_gt hlt) hp1
          have hv_le : v (some u) ≤ q0 ⟨u, hint⟩ := by
            calc v (some u)
                = τ () (some u) true * q1 ⟨u, hint⟩ +
                    τ () (some u) false * q0 ⟨u, hint⟩ := hconv
              _ ≤ τ () (some u) true * q0 ⟨u, hint⟩ +
                    τ () (some u) false * q0 ⟨u, hint⟩ := by linarith
              _ = (τ () (some u) true + τ () (some u) false) * q0 ⟨u, hint⟩ := by ring
              _ = q0 ⟨u, hint⟩ := by rw [hsum, one_mul]
          exact le_antisymm hle0 hv_le
      · have hconst : ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () (some u)
            (singlePlayerPolicyOfInterior yₙ () (some u)) =
            ProbabilityTheory.sgContinuationQ P₁ u₁ γ v τ () (some u) (τ () (some u)) := by
          simp only [ProbabilityTheory.sgContinuationQ_apply, ← Equiv.sum_comp unitBoolEquiv.symm,
            unitBoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, Finset.univ_unique,
            PUnit.default_eq_unit, Finset.erase_singleton, Finset.prod_empty, mul_one, P₁, u₁,
            singlePlayerDiscountedKernel, singlePlayerDiscountedReward,
            singlePlayerPolicyOfInterior, hint, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
            zero_mul, one_mul]
          have hsum : τ () (some u) true + τ () (some u) false = 1 := by
            have := (hτ () (some u)).sum_eq_one; rwa [Fintype.sum_bool] at this
          have hker : ∀ s',
              discountedTransitionMatrix G
                (x.update n (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)) (some u) s' =
              discountedTransitionMatrix G
                (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) (some u) s' := by
            intro s'
            cases s' with
            | none => simp
            | some w =>
              simp only [discountedTransitionMatrix_some_some]
              split_ifs
              · rfl
              · exact transitionMatrix_noninterior_eq G _ _ hint w
          simp_rw [hker]
          generalize (discountedTurnPayoff G.K n (some u) +
            γ * ∑ s', discountedTransitionMatrix G
              (x.update n (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) (some u) s' * v s') = c
          calc c + 0 = (τ () (some u) true + τ () (some u) false) * c := by rw [hsum]; ring
            _ = τ () (some u) true * c + τ () (some u) false * c := by ring
        rw [hconst, hv_self]
  intro s₀ y hy
  rw [← sgPolicyValue_singlePlayer_eq G γ x n hy s₀,
    ← sgPolicyValue_singlePlayer_eq G γ x n hyₙ s₀, hv_eq]
  exact hτ_ne.2 () (some s₀) (singlePlayerPolicyOfInterior y ())
    (fun s ↦ isProbDist_singlePlayerPolicyOfInterior hy () s)

/-! ### Counterexample to Deterministic Hitting-Time Payoff Identity (`prop0404` Proof) -/

private abbrev d3_300 : State 3 := ⟨(3, 0, 0), rfl⟩
private abbrev d3_030 : State 3 := ⟨(0, 3, 0), rfl⟩
private abbrev d3_003 : State 3 := ⟨(0, 0, 3), rfl⟩
private abbrev d3_210 : State 3 := ⟨(2, 1, 0), rfl⟩
private abbrev d3_120 : State 3 := ⟨(1, 2, 0), rfl⟩
private abbrev d3_201 : State 3 := ⟨(2, 0, 1), rfl⟩
private abbrev d3_102 : State 3 := ⟨(1, 0, 2), rfl⟩
private abbrev d3_021 : State 3 := ⟨(0, 2, 1), rfl⟩
private abbrev d3_012 : State 3 := ⟨(0, 1, 2), rfl⟩
private abbrev d3_111 : {s : State 3 // IsInterior s} := ⟨⟨(1, 1, 1), rfl⟩, by decide⟩

private lemma d3_eq_cases (s : State 3) :
    s = d3_300 ∨ s = d3_030 ∨ s = d3_003 ∨
    s = d3_210 ∨ s = d3_120 ∨ s = d3_201 ∨
    s = d3_102 ∨ s = d3_021 ∨ s = d3_012 ∨ s = d3_111.1 := by
  rcases s with ⟨⟨a, b, c⟩, h⟩
  dsimp only at h
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    (try omega) <;> simp_all

private def k3DiscStateOfFin : Fin 11 → DiscountedState 3
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some d3_300
  | ⟨2, _⟩ => some d3_030
  | ⟨3, _⟩ => some d3_003
  | ⟨4, _⟩ => some d3_210
  | ⟨5, _⟩ => some d3_120
  | ⟨6, _⟩ => some d3_201
  | ⟨7, _⟩ => some d3_102
  | ⟨8, _⟩ => some d3_021
  | ⟨9, _⟩ => some d3_012
  | ⟨10, _⟩ => some d3_111.1

private def k3HalfVecNumZ (n : Fin 3) (i : Fin 11) : ℤ :=
  match n.1, i.1 with
  | 0, 1 => 180
  | 0, 4 => 48
  | 0, 5 => 12
  | 0, 6 => 48
  | 0, 7 => 12
  | 0, 10 => 10
  | 1, 2 => 180
  | 1, 4 => 12
  | 1, 5 => 48
  | 1, 8 => 48
  | 1, 9 => 12
  | 1, 10 => 10
  | 2, 3 => 180
  | 2, 6 => 12
  | 2, 7 => 48
  | 2, 8 => 12
  | 2, 9 => 48
  | 2, 10 => 10
  | _, _ => 0

private def k3HalfTransNumZ (i j : Fin 11) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 90
  | 1, 0 => 90
  | 2, 0 => 90
  | 3, 0 => 90
  | 4, 1 => 45
  | 4, 5 => 45
  | 5, 4 => 45
  | 5, 2 => 45
  | 6, 1 => 45
  | 6, 7 => 45
  | 7, 6 => 45
  | 7, 3 => 45
  | 8, 2 => 45
  | 8, 9 => 45
  | 9, 8 => 45
  | 9, 3 => 45
  | 10, 4 => 15
  | 10, 5 => 15
  | 10, 6 => 15
  | 10, 7 => 15
  | 10, 8 => 15
  | 10, 9 => 15
  | _, _ => 0

private def k3HalfRhsZ (n : Fin 3) (i : Fin 11) : ℤ :=
  if i.1 = n.1 + 1 then 180 else 0

private lemma k3Half_fin11_linear_check :
    ∀ (n : Fin 3) (i : Fin 11),
      180 * k3HalfVecNumZ n i - ∑ j : Fin 11, k3HalfTransNumZ i j * k3HalfVecNumZ n j =
        180 * k3HalfRhsZ n i := by
  decide

private lemma k3DiscStateOfFin_bijective : Function.Bijective k3DiscStateOfFin := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try rfl) <;>
      simp only [k3DiscStateOfFin, Option.some.injEq] at hij <;> exact absurd hij (by decide)
  · intro s
    cases s with
    | none => exact ⟨0, rfl⟩
    | some u =>
      rcases d3_eq_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
      · exact ⟨9, rfl⟩
      · exact ⟨10, rfl⟩

private noncomputable abbrev k3HalfGame : GameParams where
  p₁ := 1 / 2
  p₂ := 1 / 2
  p₃ := 1 / 2
  hp₁ := by norm_num
  hp₂ := by norm_num
  hp₃ := by norm_num
  K := 3
  hK := le_rfl

private def k3HalfProfile : StationaryProfile 3 where
  x₁ _ := 0
  x₂ _ := 0
  x₃ _ := 0
  hx₁ _ := ⟨le_rfl, zero_le_one⟩
  hx₂ _ := ⟨le_rfl, zero_le_one⟩
  hx₃ _ := ⟨le_rfl, zero_le_one⟩

private lemma k3Half_boundary_entry (u v : State 3)
    (hu : u = d3_210 ∨ u = d3_120 ∨ u = d3_201 ∨ u = d3_102 ∨ u = d3_021 ∨ u = d3_012) :
    transitionMatrix k3HalfGame k3HalfProfile u v =
      if u = d3_210 then (if v = d3_300 then 1 / 2 else 0) + (if v = d3_120 then 1 / 2 else 0)
      else if u = d3_120 then (if v = d3_210 then 1 / 2 else 0) + (if v = d3_030 then 1 / 2 else 0)
      else if u = d3_201 then (if v = d3_300 then 1 / 2 else 0) + (if v = d3_102 then 1 / 2 else 0)
      else if u = d3_102 then (if v = d3_201 then 1 / 2 else 0) + (if v = d3_003 then 1 / 2 else 0)
      else if u = d3_021 then (if v = d3_030 then 1 / 2 else 0) + (if v = d3_012 then 1 / 2 else 0)
      else (if v = d3_021 then 1 / 2 else 0) + (if v = d3_003 then 1 / 2 else 0) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · have hb := transitionMatrix_boundary12 k3HalfGame k3HalfProfile
      (s₁ := 2) (by decide) (by decide) v
    dsimp only [k3HalfGame, k3HalfProfile] at hb ⊢
    rw [hb]; norm_num
  · have hb := transitionMatrix_boundary12 k3HalfGame k3HalfProfile
      (s₁ := 1) (by decide) (by decide) v
    dsimp only [k3HalfGame, k3HalfProfile] at hb ⊢
    rw [hb]; norm_num
  · have hb := transitionMatrix_boundary13 k3HalfGame k3HalfProfile
      (s₁ := 2) (by decide) (by decide) v
    dsimp only [k3HalfGame, k3HalfProfile] at hb ⊢
    rw [hb]; norm_num
  · have hb := transitionMatrix_boundary13 k3HalfGame k3HalfProfile
      (s₁ := 1) (by decide) (by decide) v
    dsimp only [k3HalfGame, k3HalfProfile] at hb ⊢
    rw [hb]; norm_num
  · have hb := transitionMatrix_boundary23 k3HalfGame k3HalfProfile
      (s₂ := 2) (by decide) (by decide) v
    dsimp only [k3HalfGame, k3HalfProfile] at hb ⊢
    rw [hb]; norm_num
  · have hb := transitionMatrix_boundary23 k3HalfGame k3HalfProfile
      (s₂ := 1) (by decide) (by decide) v
    dsimp only [k3HalfGame, k3HalfProfile] at hb ⊢
    rw [hb]; norm_num

private lemma k3Half_interior_entry (v : State 3) :
    transitionMatrix k3HalfGame k3HalfProfile d3_111.1 v =
      (if v = d3_210 then 1 / 6 else 0) + (if v = d3_201 then 1 / 6 else 0) +
      (if v = d3_120 then 1 / 6 else 0) + (if v = d3_021 then 1 / 6 else 0) +
      (if v = d3_102 then 1 / 6 else 0) + (if v = d3_012 then 1 / 6 else 0) := by
  have hi := transitionMatrix_interior_eq k3HalfGame k3HalfProfile d3_111.2 v
  dsimp only [k3HalfGame, k3HalfProfile] at hi ⊢
  rw [hi]; norm_num; ring

private lemma k3Half_interior_upd (n : Fin 3)
    (y : {s : State 3 // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    let x' := k3HalfProfile.update n y hy
    (1 - (1 / 2 : ℝ) • discountedTransitionMatrix k3HalfGame x') (some d3_111.1) =
      fun s' ↦
        if s' = some d3_111.1 then 1
        else if s' = some d3_210 then -(1 / 2) * ((x'.x₃ d3_111 + (1 - x'.x₁ d3_111)) / 6)
        else if s' = some d3_120 then -(1 / 2) * ((x'.x₂ d3_111 + (1 - x'.x₃ d3_111)) / 6)
        else if s' = some d3_201 then -(1 / 2) * ((x'.x₁ d3_111 + (1 - x'.x₂ d3_111)) / 6)
        else if s' = some d3_102 then -(1 / 2) * ((x'.x₂ d3_111 + (1 - x'.x₃ d3_111)) / 6)
        else if s' = some d3_021 then -(1 / 2) * ((x'.x₁ d3_111 + (1 - x'.x₂ d3_111)) / 6)
        else if s' = some d3_012 then -(1 / 2) * ((x'.x₃ d3_111 + (1 - x'.x₁ d3_111)) / 6)
        else 0 := by
  intro x'
  have hnt3 : d3_111.1 ∉ terminalSet 3 := by
    rw [mem_terminalSet_iff_cap_eq]
    rintro ⟨m, hm⟩
    fin_cases m <;> simp at hm
  have h_int := transitionMatrix_interior_eq k3HalfGame x' d3_111.2
  ext s'
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  cases s' with
  | none =>
    have h1 : discountedTransitionMatrix k3HalfGame x' (some d3_111.1) none = 0 := by
      rw [discountedTransitionMatrix_some_none]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnt3
    rw [h1]
    simp
  | some v =>
    have h_up :
        discountedTransitionMatrix k3HalfGame x' (some d3_111.1) (some v) =
          transitionMatrix k3HalfGame x' d3_111.1 v := by
      rw [discountedTransitionMatrix_some_some]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnt3
    rw [h_up, h_int v]
    simp only [k3HalfGame, Option.some.injEq]
    by_cases hv : v = d3_111.1
    · subst hv
      have hn1 : d3_111.1 ≠ ⟨(2, 0, 1), rfl⟩ := by decide
      have hn2 : d3_111.1 ≠ ⟨(0, 2, 1), rfl⟩ := by decide
      have hn3 : d3_111.1 ≠ ⟨(1, 2, 0), rfl⟩ := by decide
      have hn4 : d3_111.1 ≠ ⟨(1, 0, 2), rfl⟩ := by decide
      have hn5 : d3_111.1 ≠ ⟨(0, 1, 2), rfl⟩ := by decide
      have hn6 : d3_111.1 ≠ ⟨(2, 1, 0), rfl⟩ := by decide
      simp [hn1, hn2, hn3, hn4, hn5, hn6]
    · simp only [hv, ↓reduceIte]
      by_cases hv210 : v = d3_210
      · subst hv210
        simp only [d3_210, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte]
        norm_num; ring
      · by_cases hv120 : v = d3_120
        · subst hv120
          simp only [d3_210, d3_120, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
            and_self, and_true, and_false, ↓reduceIte]
          ring
        · by_cases hv201 : v = d3_201
          · subst hv201
            simp only [d3_210, d3_120, d3_201, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
              and_self, and_true, and_false, ↓reduceIte]
            norm_num; ring
          · by_cases hv102 : v = d3_102
            · subst hv102
              simp only [d3_210, d3_120, d3_201, d3_102, Subtype.ext_iff, Prod.mk.injEq,
                Nat.reduceEqDiff, and_self, and_true, and_false, ↓reduceIte]
              norm_num; ring
            · by_cases hv021 : v = d3_021
              · subst hv021
                simp only [d3_210, d3_120, d3_201, d3_102, d3_021, Subtype.ext_iff, Prod.mk.injEq,
                  Nat.reduceEqDiff, and_self, and_true, and_false, ↓reduceIte]
                norm_num; ring
              · by_cases hv012 : v = d3_012
                · subst hv012
                  simp only [d3_210, d3_120, d3_201, d3_102, d3_021, d3_012, Subtype.ext_iff,
                    Prod.mk.injEq, Nat.reduceEqDiff, and_self, and_true, and_false, ↓reduceIte]
                  norm_num; ring
                · simp only [hv210, hv120, hv201, hv102, hv021, hv012, ↓reduceIte]
                  rw [ite_eq_right_iff.mpr (fun (h : d3_111.1 = v) ↦ False.elim (hv h.symm))]
                  norm_num

private lemma isDeterministicStrategy_k3HalfProfile :
    IsDeterministicStrategy k3HalfProfile.toStrategyProfile := by
  rw [isDeterministicStrategy_def]
  intro n h m
  by_cases ht : h.lastState ∈ terminalSet 3
  · left; exact StrategyProfile.eq_zero_of_terminal _ n h ht m
  · by_cases hn : cap h.lastState n = 0
    · left; exact StrategyProfile.eq_zero_of_cap_eq_zero _ n h hn m
    · by_cases hs : IsInterior h.lastState
      · rw [StationaryProfile.toStrategyProfile_prob_interior _ k3HalfGame.hK n h hs m]
        fin_cases n <;> fin_cases m <;> simp [k3HalfProfile]
      · by_cases hmn : m = n
        · subst hmn; left; exact StrategyProfile.self_zero _ m h
        · by_cases hm : cap h.lastState m = 0
          · left; exact StrategyProfile.zero_cap_zero _ n h m hm
          · right
            exact StationaryProfile.toStrategyProfile_prob_boundary_active _ h ht hs
              (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) hmn

private lemma one_div_eighteen_ne_half_pow (t : ℕ) : (1 / 18 : ℝ) ≠ (1 / 2 : ℝ) ^ t := by
  intro ht
  have hpow : (2 : ℝ) ^ t = 18 := by
    have h1 : (1 / 2 : ℝ) ^ t = ((2 : ℝ) ^ t)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at ht
    have hne : (2 : ℝ) ^ t ≠ 0 := by positivity
    field_simp at ht
    linarith
  have hnat : 2 ^ t = 18 := by exact_mod_cast hpow
  have hle : t ≤ 5 := by
    by_contra hgt
    have : 2 ^ 6 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases t <;> norm_num at hnat

/-- Concrete counterexample showing that the hitting-time identity
$\widetilde{Q}(\mathbf{s}_0, \widehat{\mathbf{x}}) = (\gamma^t, 0, 0)$ (up to player permutation)
assumed in the proof of Corollary 4.7 (`prop0404`) fails even for a *deterministic* stationary
Nash equilibrium $\widehat{\mathbf{x}}$ of $\widetilde{\Gamma}_3$: for $K = 3$,
$\mathbf{p} = (1/2, 1/2, 1/2)$, $\gamma = 1/2$, and $\mathbf{s}_0 = (1, 1, 1)$, every player
$n \in \{0, 1, 2\}$ has $\widetilde{Q}_n(\mathbf{s}_0, \widehat{\mathbf{x}}) = \frac{1}{18} > 0$
and $\widetilde{Q}_n(\mathbf{s}_0, \widehat{\mathbf{x}}) \ne \gamma^t$ for all
$t \in \mathbb{N}$. -/
theorem discounted_payoff_ne_deterministic_power :
    ∃ (G : GameParams) (γ : ℝ) (_ : 0 < γ) (_ : γ < 1)
      (xHat : StationaryProfile G.K) (s₀ : State G.K),
      IsDeterministicStrategy xHat.toStrategyProfile ∧
      IsDiscountedStationaryNE G γ xHat ∧
      ∀ n : Fin 3,
        0 < discountedPayoff G γ xHat n s₀ ∧
        ∀ t : ℕ, discountedPayoff G γ xHat n s₀ ≠ γ ^ t := by
  let e : Fin 11 ≃ DiscountedState 3 :=
    Equiv.ofBijective k3DiscStateOfFin k3DiscStateOfFin_bijective
  have he_apply : ∀ i : Fin 11, e i = k3DiscStateOfFin i := fun _ ↦ rfl
  have hdisc_eval : ∀ a b : DiscountedState 3,
      discountedTransitionMatrix k3HalfGame k3HalfProfile a b =
        match a, b with
        | none, none => 1
        | none, some _ => 0
        | some s, none => if s ∈ terminalSet 3 then 1 else 0
        | some s, some s' =>
          if s ∈ terminalSet 3 then 0 else transitionMatrix k3HalfGame k3HalfProfile s s' := by
    intro a b; cases a <;> cases b <;> rfl
  have ht300 : d3_300 ∈ terminalSet 3 := by
    rw [mem_terminalSet_iff]; exact ⟨0, (terminalState_zero (K := 3)).symm⟩
  have ht030 : d3_030 ∈ terminalSet 3 := by
    rw [mem_terminalSet_iff]; exact ⟨1, (terminalState_one (K := 3)).symm⟩
  have ht003 : d3_003 ∈ terminalSet 3 := by
    rw [mem_terminalSet_iff]; exact ⟨2, (terminalState_two (K := 3)).symm⟩
  have hnt_all : ∀ s : State 3,
      (s = d3_210 ∨ s = d3_120 ∨ s = d3_201 ∨ s = d3_102 ∨
        s = d3_021 ∨ s = d3_012 ∨ s = d3_111.1) → s ∉ terminalSet 3 := by
    intro s hs hm
    rw [mem_terminalSet_iff_cap_eq] at hm
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hm with ⟨m, hm⟩ <;> fin_cases m <;> simp at hm
  have htrans_cast : ∀ i j : Fin 11,
      ((k3HalfTransNumZ i j : ℝ) / 90) =
        discountedTransitionMatrix k3HalfGame k3HalfProfile (e i) (e j) := by
    intro i j
    rw [he_apply, he_apply]
    fin_cases i
    · fin_cases j <;> simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval] <;> norm_num
    · fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, ht300, ↓reduceIte] <;> norm_num
    · fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, ht030, ↓reduceIte] <;> norm_num
    · fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, ht003, ↓reduceIte] <;> norm_num
    · have hnt := hnt_all d3_210 (by simp)
      fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, hnt, k3Half_boundary_entry,
          or_self, true_or, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · have hnt := hnt_all d3_120 (by simp)
      fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, hnt, k3Half_boundary_entry,
          or_self, true_or, or_true, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · have hnt := hnt_all d3_201 (by simp)
      fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, hnt, k3Half_boundary_entry,
          or_self, true_or, or_true, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · have hnt := hnt_all d3_102 (by simp)
      fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, hnt, k3Half_boundary_entry,
          or_self, true_or, or_true, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · have hnt := hnt_all d3_021 (by simp)
      fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, hnt, k3Half_boundary_entry,
          true_or, or_true, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · have hnt := hnt_all d3_012 (by simp)
      fin_cases j <;>
        simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, hnt, k3Half_boundary_entry,
          or_true, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · have hnt := hnt_all d3_111.1 (by simp)
      fin_cases j
      · simp only [k3HalfTransNumZ, k3DiscStateOfFin, hdisc_eval, hnt, ↓reduceIte]; norm_num
      all_goals
        simp only [k3DiscStateOfFin]
        rw [hdisc_eval]
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnt), k3Half_interior_entry]
        simp only [k3HalfTransNumZ, Subtype.ext_iff, Prod.mk.injEq, Nat.reduceEqDiff,
          and_self, and_true, and_false, ↓reduceIte]
        norm_num
  have hrhs_cast : ∀ (n : Fin 3) (i : Fin 11),
      ((k3HalfRhsZ n i : ℝ) / 180) = discountedTurnPayoff 3 n (k3DiscStateOfFin i) := by
    intro n i
    rw [discountedTurnPayoff_apply]
    have hn0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hn1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hn2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases n
    · rw [hn0, terminalState_zero]
      fin_cases i <;>
        simp only [k3HalfRhsZ, k3DiscStateOfFin, Option.some.injEq, Subtype.ext_iff, Prod.mk.injEq,
          Nat.reduceEqDiff, and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · rw [hn1, terminalState_one]
      fin_cases i <;>
        simp only [k3HalfRhsZ, k3DiscStateOfFin, Option.some.injEq, Subtype.ext_iff, Prod.mk.injEq,
          Nat.reduceEqDiff, and_self, and_true, and_false, ↓reduceIte] <;>
        norm_num
    · rw [hn2, terminalState_two]
      fin_cases i <;>
        simp only [k3HalfRhsZ, k3DiscStateOfFin, Option.some.injEq, Subtype.ext_iff, Prod.mk.injEq,
          Nat.reduceEqDiff, and_self, and_false, ↓reduceIte] <;>
        norm_num
  have hγ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hM := isStochasticMatrix_discountedTransitionMatrix k3HalfGame k3HalfProfile
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (ProbabilityTheory.isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀.le hγ₁)
  have hpay : ∀ (n : Fin 3) (i : Fin 11),
      ((1 - (1 / 2 : ℝ) • discountedTransitionMatrix k3HalfGame k3HalfProfile)⁻¹ *ᵥ
        discountedTurnPayoff 3 n) (e i) = ((k3HalfVecNumZ n i : ℝ) / 180) := by
    intro n
    let V : DiscountedState 3 → ℝ :=
      fun s ↦ ((k3HalfVecNumZ n (e.symm s) : ℝ) / 180)
    have hlin : (1 - (1 / 2 : ℝ) • discountedTransitionMatrix k3HalfGame k3HalfProfile) *ᵥ V =
        discountedTurnPayoff 3 n := by
      ext s
      obtain ⟨i, rfl⟩ := e.surjective s
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, V,
        Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply]
      have hz :
          ((180 * k3HalfVecNumZ n i -
              ∑ j : Fin 11, k3HalfTransNumZ i j * k3HalfVecNumZ n j : ℤ) : ℝ) =
            ((180 * k3HalfRhsZ n i : ℤ) : ℝ) :=
        congrArg Int.cast (k3Half_fin11_linear_check n i)
      push_cast at hz
      have hz' :
          (k3HalfVecNumZ n i : ℝ) / 180 -
              (1 / 2 : ℝ) * ∑ j : Fin 11,
                ((k3HalfTransNumZ i j : ℝ) / 90) * ((k3HalfVecNumZ n j : ℝ) / 180) =
            (k3HalfRhsZ n i : ℝ) / 180 := by
        simp only [Finset.mul_sum] at hz ⊢
        calc (k3HalfVecNumZ n i : ℝ) / 180 -
              ∑ x : Fin 11, 1 / 2 * ((k3HalfTransNumZ i x : ℝ) / 90 *
                ((k3HalfVecNumZ n x : ℝ) / 180))
            = (180 * (k3HalfVecNumZ n i : ℝ) -
                ∑ x : Fin 11, (k3HalfTransNumZ i x : ℝ) * (k3HalfVecNumZ n x : ℝ)) /
              (180 * 180) := by
                simp only [Finset.sum_div, sub_div]
                congr 1
                · ring
                · refine Finset.sum_congr rfl fun x _ ↦ ?_
                  ring
          _ = (180 * (k3HalfRhsZ n i : ℝ)) / (180 * 180) := by rw [hz]
          _ = (k3HalfRhsZ n i : ℝ) / 180 := by ring
      have hrhs_i : ((k3HalfRhsZ n i : ℝ) / 180) = discountedTurnPayoff 3 n (e i) :=
        hrhs_cast n i
      simp_rw [htrans_cast] at hz'
      rw [hrhs_i] at hz'
      exact hz'
    have hsol : V = (1 - (1 / 2 : ℝ) • discountedTransitionMatrix k3HalfGame k3HalfProfile)⁻¹ *ᵥ
        discountedTurnPayoff 3 n := by
      rw [← hlin, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
    intro i
    have hi := congrFun hsol (e i)
    simpa [V] using hi.symm
  have he10 : e 10 = some d3_111.1 := rfl
  have hval : ∀ n : Fin 3,
      discountedPayoff k3HalfGame (1 / 2) k3HalfProfile n d3_111.1 = 1 / 18 := by
    intro n
    rw [discountedPayoff_def, ← he10, hpay n 10]
    fin_cases n <;> norm_num [k3HalfVecNumZ]
  have h111_eq : d3_111 = state3_111 := interior_state3_eq d3_111
  have hne_all : IsDiscountedStationaryNE k3HalfGame (1 / 2) k3HalfProfile := by
    intro n s₀ y hy
    let V : DiscountedState 3 → ℝ :=
      fun s ↦ ((k3HalfVecNumZ n (e.symm s) : ℝ) / 180)
    have hV_eq : V = (1 - (1 / 2 : ℝ) • discountedTransitionMatrix k3HalfGame k3HalfProfile)⁻¹ *ᵥ
        discountedTurnPayoff 3 n := by
      ext s
      obtain ⟨j, rfl⟩ := e.surjective s
      rw [hpay n j]
      simp [V]
    have hlin_orig :
        (1 - (1 / 2 : ℝ) • discountedTransitionMatrix k3HalfGame k3HalfProfile) *ᵥ V =
          discountedTurnPayoff 3 n := by
      rw [hV_eq, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
    have hlin_upd :
        (1 - (1 / 2 : ℝ) •
            discountedTransitionMatrix k3HalfGame (k3HalfProfile.update n y hy)) *ᵥ V =
          discountedTurnPayoff 3 n := by
      ext s
      obtain ⟨i, rfl⟩ := e.surjective s
      by_cases hi10 : i = 10
      · subst hi10
        rw [he10]
        change ∑ s' : DiscountedState 3,
          (1 - (1 / 2 : ℝ) •
            discountedTransitionMatrix k3HalfGame (k3HalfProfile.update n y hy))
              (some d3_111.1) s' * V s' = discountedTurnPayoff 3 n (some d3_111.1)
        simp_rw [congrFun (k3Half_interior_upd n y hy)]
        rw [← Equiv.sum_comp e]
        have huniv11 :
            (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
          decide
        rw [huniv11, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        simp only [V, Equiv.symm_apply_apply]
        simp only [he_apply, k3DiscStateOfFin, reduceCtorEq, Option.some.injEq, Subtype.ext_iff,
          Prod.mk.injEq, Nat.reduceEqDiff, and_self, and_true, and_false, ↓reduceIte,
          zero_mul, one_mul, zero_add]
        have hnt3 : d3_111.1 ∉ terminalSet 3 := hnt_all d3_111.1 (by simp)
        rw [discountedTurnPayoff_apply, ite_eq_right_iff.mpr (by
          intro h; injection h with h'
          have hm := terminalState_mem_terminalSet 3 n
          rw [← h'] at hm
          exact False.elim (hnt3 hm))]
        fin_cases n
        · change -(1 / 2) * (((k3HalfProfile.update 0 y hy).x₃ d3_111 +
              (1 - (k3HalfProfile.update 0 y hy).x₁ d3_111)) / 6) * ((48 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 0 y hy).x₂ d3_111 +
              (1 - (k3HalfProfile.update 0 y hy).x₃ d3_111)) / 6) * ((12 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 0 y hy).x₁ d3_111 +
              (1 - (k3HalfProfile.update 0 y hy).x₂ d3_111)) / 6) * ((48 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 0 y hy).x₂ d3_111 +
              (1 - (k3HalfProfile.update 0 y hy).x₃ d3_111)) / 6) * ((12 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 0 y hy).x₁ d3_111 +
              (1 - (k3HalfProfile.update 0 y hy).x₂ d3_111)) / 6) * ((0 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 0 y hy).x₃ d3_111 +
              (1 - (k3HalfProfile.update 0 y hy).x₁ d3_111)) / 6) * ((0 : ℤ) / 180) +
              ((10 : ℤ) / 180)))))) = 0
          push_cast
          simp only [StationaryProfile.update_zero, k3HalfProfile]
          norm_num; ring
        · change -(1 / 2) * (((k3HalfProfile.update 1 y hy).x₃ d3_111 +
              (1 - (k3HalfProfile.update 1 y hy).x₁ d3_111)) / 6) * ((12 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 1 y hy).x₂ d3_111 +
              (1 - (k3HalfProfile.update 1 y hy).x₃ d3_111)) / 6) * ((48 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 1 y hy).x₁ d3_111 +
              (1 - (k3HalfProfile.update 1 y hy).x₂ d3_111)) / 6) * ((0 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 1 y hy).x₂ d3_111 +
              (1 - (k3HalfProfile.update 1 y hy).x₃ d3_111)) / 6) * ((0 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 1 y hy).x₁ d3_111 +
              (1 - (k3HalfProfile.update 1 y hy).x₂ d3_111)) / 6) * ((48 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 1 y hy).x₃ d3_111 +
              (1 - (k3HalfProfile.update 1 y hy).x₁ d3_111)) / 6) * ((12 : ℤ) / 180) +
              ((10 : ℤ) / 180)))))) = 0
          push_cast
          simp only [StationaryProfile.update_one, k3HalfProfile]
          norm_num; ring
        · change -(1 / 2) * (((k3HalfProfile.update 2 y hy).x₃ d3_111 +
              (1 - (k3HalfProfile.update 2 y hy).x₁ d3_111)) / 6) * ((0 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 2 y hy).x₂ d3_111 +
              (1 - (k3HalfProfile.update 2 y hy).x₃ d3_111)) / 6) * ((0 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 2 y hy).x₁ d3_111 +
              (1 - (k3HalfProfile.update 2 y hy).x₂ d3_111)) / 6) * ((12 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 2 y hy).x₂ d3_111 +
              (1 - (k3HalfProfile.update 2 y hy).x₃ d3_111)) / 6) * ((48 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 2 y hy).x₁ d3_111 +
              (1 - (k3HalfProfile.update 2 y hy).x₂ d3_111)) / 6) * ((12 : ℤ) / 180) +
            (-(1 / 2) * (((k3HalfProfile.update 2 y hy).x₃ d3_111 +
              (1 - (k3HalfProfile.update 2 y hy).x₁ d3_111)) / 6) * ((48 : ℤ) / 180) +
              ((10 : ℤ) / 180)))))) = 0
          push_cast
          simp only [StationaryProfile.update_two, k3HalfProfile]
          norm_num; ring
      · have hrow : ∀ s',
            discountedTransitionMatrix k3HalfGame (k3HalfProfile.update n y hy) (e i) s' =
              discountedTransitionMatrix k3HalfGame k3HalfProfile (e i) s' := by
          intro s'
          have hne : e i ≠ some d3_111.1 := fun h ↦ hi10 (e.injective (h.trans he10.symm))
          cases h_ei : e i with
          | none =>
            cases s' with
            | none => rfl
            | some _ => rfl
          | some u =>
            cases s' with
            | none => rfl
            | some v =>
              simp only [discountedTransitionMatrix_some_some]
              split_ifs with hu
              · rfl
              · apply transitionMatrix_noninterior_eq
                intro hint
                apply hne
                rw [h_ei]
                congr 1
                have h := interior_state3_eq ⟨u, hint⟩
                rw [← h111_eq] at h
                exact congrArg Subtype.val h
        have h_orig_i := congrFun hlin_orig (e i)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h_orig_i ⊢
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
          at h_orig_i ⊢
        simp_rw [hrow]
        exact h_orig_i
    have hM_upd :=
      isStochasticMatrix_discountedTransitionMatrix k3HalfGame (k3HalfProfile.update n y hy)
    have hdet_upd := (Matrix.isUnit_iff_isUnit_det _).mp
      (ProbabilityTheory.isUnit_one_sub_smul_of_isStochasticMatrix hM_upd hγ₀.le hγ₁)
    have hsol_upd :
        V = (1 - (1 / 2 : ℝ) •
              discountedTransitionMatrix k3HalfGame (k3HalfProfile.update n y hy))⁻¹ *ᵥ
            discountedTurnPayoff 3 n := by
      rw [← hlin_upd, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_upd, one_mulVec]
    have h1 := congrFun hsol_upd (some s₀)
    have h2 := congrFun hV_eq (some s₀)
    rw [discountedPayoff_def, discountedPayoff_def, ← h1, ← h2]
  refine ⟨k3HalfGame, 1 / 2, hγ₀, hγ₁, k3HalfProfile, d3_111.1,
    isDeterministicStrategy_k3HalfProfile, hne_all, fun n ↦ ?_⟩
  rw [hval n]
  exact ⟨by norm_num, one_div_eighteen_ne_half_pow⟩

end Papers.arxiv_2406_07878
