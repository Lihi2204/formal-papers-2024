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
public import Papers.arxiv_2406_07878.DiscountedGame

/-!
# Stationary Nash Equilibria of the Three-Gambler Ruin Game

Formalization of Section 4.3 ("Stationary Equilibria") of
*A Game Theoretic Analysis of the Three-Gambler Ruin Game* under standard Lean axioms:

1. **Discounted-to-undiscounted limit (`tendsto_discountedPayoff_one`)**:
   $\lim_{\gamma \to 1^-} \widetilde{Q}_n(\mathbf{s}_0, \mathbf{x}) = V_n(\mathbf{s}_0)$ for every
   $\mathbf{p} \in (0, 1)^3$, $K \ge 3$, stationary profile $\mathbf{x}$, player $n$, and initial
   state $\mathbf{s}_0 \in S$.
2. **Existence of stationary Nash equilibria (`exists_stationaryNE`, `prop0404`)**:
   compactness of the stationary strategy space and continuity of payoffs establish that
   $\Gamma_3(\mathbf{p}, K)$ has a stationary Nash equilibrium $\mathbf{x}^*$ for all
   $\mathbf{p} \in (0, 1)^3$ and $K \ge 3$.
3. **Deterministic stationary equilibria for $K = 3$ vs. non-existence for $K = 4$**:
   `exists_deterministic_stationaryNE_k3` establishes existence for $K = 3$, whereas
   `not_exists_deterministic_stationaryNE_k4` and
   `not_exists_deterministic_discountedStationaryNE_k4` prove that for $K = 4$ and
   $\mathbf{p} = (1/2, 3/4, 1/8)$ neither $\Gamma_3(\mathbf{p}, 4)$ nor
   $\widetilde{\Gamma}_3(\mathbf{p}, 4, \gamma)$ (for $\gamma$ near $1$) possesses a deterministic
   stationary Nash equilibrium.
4. **Equivalence to Nash equilibrium over all history-dependent strategies (`eq04031`)**:
   `isNashEquilibrium_allStrategies_of_isStationaryNE` proves that any stationary Nash equilibrium
   cannot be strictly improved upon by arbitrary history-dependent deviations $\sigma_n$.

## References
* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis,
  *A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`),
  Section 4.3.
-/

public section

namespace Papers.arxiv_2406_07878

open Filter Matrix Topology
open scoped Topology

private lemma tendsto_finset_sum_nhds' {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun t : ℕ ↦ ∑ i ∈ S, f i t) atTop (𝓝 (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_state_split {K : ℕ} (hK : 3 ≤ K) (f : State K → ℝ) :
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

private lemma step_eq_stationaryPayoff (G : GameParams) (x : StationaryProfile G.K)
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
    tendsto_finset_sum_nhds' Finset.univ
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

private lemma transitionMatrix_noninterior_eq_aux (G : GameParams)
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

/-! ### Discounted-to-Undiscounted Limit (`prop0404`) -/

private lemma isStochasticMatrix_transitionMatrix_pow (G : GameParams)
    (x : StationaryProfile G.K) (k : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (transitionMatrix G x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact ProbabilityTheory.isStochasticMatrix_one
  | succ _ ih => rw [pow_succ]; exact ih.mul (isStochasticMatrix_transitionMatrix G x)

private lemma transientMatrix_entry_summable (G : GameParams) (x : StationaryProfile G.K)
    (u v : NonterminalState G.K) :
    Summable (fun t : ℕ ↦ (transientMatrix G x ^ t) u v) := by
  have hpos : 0 < minPairProb G / 6 := div_pos (minPairProb_pos G) (by norm_num)
  have hlt : minPairProb G / 6 < 1 := by linarith [minPairProb_lt_one G]
  have hK_ne : G.K ≠ 0 := by have := G.hK; omega
  have hρ_nonneg : 0 ≤ 1 - (minPairProb G / 6) ^ G.K := by
    linarith [pow_lt_one₀ (le_of_lt hpos) hlt hK_ne]
  have hρ_lt : 1 - (minPairProb G / 6) ^ G.K < 1 := by linarith [pow_pos hpos G.K]
  by_contra hns
  have hsumm_le : Summable (fun t : ℕ ↦ (1 - (minPairProb G / 6) ^ G.K) ^ (t / G.K)) := by
    have hK_pos : 0 < G.K := by omega
    set ρ := 1 - (minPairProb G / 6) ^ G.K
    refine summable_of_sum_range_le (c := (G.K : ℝ) * (1 - ρ)⁻¹)
      (fun t ↦ pow_nonneg hρ_nonneg _) fun N ↦ ?_
    have hblock : ∀ q : ℕ, ∑ t ∈ Finset.range (q * G.K), ρ ^ (t / G.K) =
        (G.K : ℝ) * ∑ j ∈ Finset.range q, ρ ^ j := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
        congr 1
        have hb : ∀ r ∈ Finset.range G.K, ρ ^ ((q * G.K + r) / G.K) = ρ ^ q := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hd : (q * G.K + r) / G.K = q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt hr, zero_add]
          rw [hd]
        rw [Finset.sum_congr rfl hb, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ∑ t ∈ Finset.range N, ρ ^ (t / G.K)
        ≤ ∑ t ∈ Finset.range ((N + 1) * G.K), ρ ^ (t / G.K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith))
            (fun _ _ _ ↦ pow_nonneg hρ_nonneg _)
      _ = (G.K : ℝ) * ∑ j ∈ Finset.range (N + 1), ρ ^ j := hblock (N + 1)
      _ ≤ (G.K : ℝ) * (1 - ρ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg G.K)
          have hle := (summable_geometric_of_lt_one hρ_nonneg hρ_lt).sum_le_tsum
            (Finset.range (N + 1)) (fun j _ ↦ pow_nonneg hρ_nonneg j)
          rwa [tsum_geometric_of_lt_one hρ_nonneg hρ_lt] at hle
  have hentry_nonneg : ∀ (t : ℕ) (w z : NonterminalState G.K),
      0 ≤ (transientMatrix G x ^ t) w z := by
    intro t w z
    rw [← pow_nonterminal_eq]
    exact (isStochasticMatrix_transitionMatrix_pow G x t).nonneg w.1 z.1
  have hrow_k : ∀ w : NonterminalState G.K,
      ∑ z : NonterminalState G.K, (transientMatrix G x ^ G.K) w z ≤
        1 - (minPairProb G / 6) ^ G.K := by
    intro w
    have hrs := (isStochasticMatrix_transitionMatrix_pow G x G.K).row_sum w.1
    rw [sum_state_split G.hK] at hrs
    simp_rw [pow_nonterminal_eq] at hrs
    have hex : ∃ m : Fin 3, 0 < cap w.1 m := by
      have hs := w.1.2
      by_cases h0 : 0 < cap w.1 0
      · exact ⟨0, h0⟩
      · by_cases h1 : 0 < cap w.1 1
        · exact ⟨1, h1⟩
        · exact ⟨2, by rw [cap_zero] at h0; rw [cap_one] at h1; rw [cap_two]; omega⟩
    rcases hex with ⟨m, hm⟩
    have hle := le_trans (pow_K_terminal_ge_of_cap_pos G x hm)
      (Finset.single_le_sum
        (fun j _ ↦ (isStochasticMatrix_transitionMatrix_pow G x G.K).nonneg w.1
          (terminalState G.K j))
        (Finset.mem_univ m))
    linarith
  have hrow_all : ∀ (k : ℕ) (w : NonterminalState G.K),
      ∑ z : NonterminalState G.K, (transientMatrix G x ^ k) w z ≤ 1 := by
    intro k w
    have hrs := (isStochasticMatrix_transitionMatrix_pow G x k).row_sum w.1
    rw [sum_state_split G.hK] at hrs
    simp_rw [pow_nonterminal_eq] at hrs
    have hnn : 0 ≤ ∑ j : Fin 3, (transitionMatrix G x ^ k) w.1 (terminalState G.K j) :=
      Finset.sum_nonneg fun j _ ↦
        (isStochasticMatrix_transitionMatrix_pow G x k).nonneg w.1 (terminalState G.K j)
    linarith
  have hq : ∀ (q : ℕ) (w : NonterminalState G.K),
      ∑ z : NonterminalState G.K, (transientMatrix G x ^ (q * G.K)) w z ≤
        (1 - (minPairProb G / 6) ^ G.K) ^ q := by
    intro q
    induction q with
    | zero => intro w; simpa using hrow_all 0 w
    | succ q ih =>
      intro w
      rw [Nat.succ_mul, pow_add, pow_succ]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hs1 : ∑ a : NonterminalState G.K, ∑ z : NonterminalState G.K,
          (transientMatrix G x ^ (q * G.K)) w a * (transientMatrix G x ^ G.K) a z ≤
          ∑ a : NonterminalState G.K,
            (transientMatrix G x ^ (q * G.K)) w a * (1 - (minPairProb G / 6) ^ G.K) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow_k a) (hentry_nonneg _ w a)
      refine le_trans hs1 ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (ih w) hρ_nonneg
  have hentry_le : ∀ t : ℕ, (transientMatrix G x ^ t) u v ≤
      (1 - (minPairProb G / 6) ^ G.K) ^ (t / G.K) := by
    intro t
    refine le_trans
      (Finset.single_le_sum (fun z _ ↦ hentry_nonneg t u z) (Finset.mem_univ v)) ?_
    have hdiv : t = (t / G.K) * G.K + t % G.K := (Nat.div_add_mod' t G.K).symm
    conv_lhs => rw [hdiv, pow_add]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hrem : ∑ a : NonterminalState G.K, ∑ z : NonterminalState G.K,
        (transientMatrix G x ^ ((t / G.K) * G.K)) u a * (transientMatrix G x ^ (t % G.K)) a z ≤
        ∑ a : NonterminalState G.K, (transientMatrix G x ^ ((t / G.K) * G.K)) u a := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hentry_nonneg _ u a) (hrow_all (t % G.K) a)
    exact le_trans hrem (hq (t / G.K) u)
  exact hns (Summable.of_nonneg_of_le (fun t ↦ hentry_nonneg t u v) hentry_le hsumm_le)

private lemma isUnit_one_sub_smul_transientMatrix (G : GameParams) (x : StationaryProfile G.K)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    IsUnit (1 - γ • transientMatrix G x) := by
  have hsumm : ∀ u v : NonterminalState G.K,
      Summable (fun t : ℕ ↦ γ ^ t * (transientMatrix G x ^ t) u v) := by
    intro u v
    refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) ?_)
      (fun t ↦ mul_le_of_le_one_left ?_ (pow_le_one₀ hγ₀ hγ₁))
      (transientMatrix_entry_summable G x u v)
    · rw [← pow_nonterminal_eq]
      exact (isStochasticMatrix_transitionMatrix_pow G x t).nonneg u.1 v.1
    · rw [← pow_nonterminal_eq]
      exact (isStochasticMatrix_transitionMatrix_pow G x t).nonneg u.1 v.1
  let N : Matrix (NonterminalState G.K) (NonterminalState G.K) ℝ :=
    Matrix.of fun u v ↦ ∑' t : ℕ, γ ^ t * (transientMatrix G x ^ t) u v
  have hmul : (1 - γ • transientMatrix G x) * N = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    ext u v
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, N,
      Matrix.of_apply]
    have htail :
        γ * ∑ w : NonterminalState G.K,
          transientMatrix G x u w * (∑' t : ℕ, γ ^ t * (transientMatrix G x ^ t) w v) =
        ∑' t : ℕ, γ ^ (t + 1) * (transientMatrix G x ^ (t + 1)) u v := by
      have hterm :
          ∀ w : NonterminalState G.K,
            transientMatrix G x u w * (∑' t : ℕ, γ ^ t * (transientMatrix G x ^ t) w v) =
            ∑' t : ℕ, γ ^ t * (transientMatrix G x u w * (transientMatrix G x ^ t) w v) := by
        intro w; rw [← tsum_mul_left]; refine tsum_congr fun t ↦ by ring
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun w _ ↦ ?_), ← tsum_mul_left]
      · refine tsum_congr fun t ↦ ?_
        simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ ↦ by ring
      · have hw : (fun t : ℕ ↦ γ ^ t * (transientMatrix G x u w * (transientMatrix G x ^ t) w v)) =
            fun t : ℕ ↦ transientMatrix G x u w * (γ ^ t * (transientMatrix G x ^ t) w v) := by
          ext t; ring
        rw [hw]; exact (hsumm w v).mul_left _
    rw [htail, (hsumm u v).tsum_eq_zero_add]
    simp [pow_zero]
  exact ⟨⟨1 - γ • transientMatrix G x, N, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

private noncomputable def discountedExtendedVec (G : GameParams) (γ : ℝ)
    (x : StationaryProfile G.K) (n : Fin 3) (s : DiscountedState G.K) : ℝ :=
  match s with
  | none => 0
  | some u =>
    if hu : u ∈ terminalSet G.K then
      if u = terminalState G.K n then 1 else 0
    else
      γ * ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
        (fun w : NonterminalState G.K ↦ absorptionMatrix G x w n)) ⟨u, hu⟩

private lemma discountedPayoff_eq_extended (G : GameParams) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : StationaryProfile G.K) (n : Fin 3) (s₀ : State G.K) :
    discountedPayoff G γ x n s₀ = discountedExtendedVec G γ x n (some s₀) := by
  have hM := isStochasticMatrix_discountedTransitionMatrix G x
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (ProbabilityTheory.isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hdetU := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_transientMatrix G x hγ₀ hγ₁.le)
  have hlin : (1 - γ • discountedTransitionMatrix G x) *ᵥ discountedExtendedVec G γ x n =
      discountedTurnPayoff G.K n := by
    ext s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_option]
    cases s with
    | none => simp [discountedExtendedVec]
    | some u =>
      by_cases hu : u ∈ terminalSet G.K
      · simp [discountedExtendedVec, hu]
      · simp only [discountedExtendedVec, hu, ↓reduceDIte, ↓reduceIte,
          discountedTransitionMatrix_some_none, discountedTransitionMatrix_some_some,
          zero_mul, zero_add, discountedTurnPayoff_apply, Option.some.injEq]
        have hne : u ≠ terminalState G.K n :=
          fun h ↦ hu (h ▸ terminalState_mem_terminalSet G.K n)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sum_state_split G.hK]
        have hterm :
            ∑ m : Fin 3, transitionMatrix G x u (terminalState G.K m) *
              (if htm : terminalState G.K m ∈ terminalSet G.K then
                if terminalState G.K m = terminalState G.K n then (1 : ℝ) else 0
              else 0) = absorptionMatrix G x ⟨u, hu⟩ n := by
          simp only [terminalState_mem_terminalSet, ↓reduceDIte]
          rw [Finset.sum_eq_single n]
          · simp [absorptionMatrix_apply]
          · intro m _ hmn
            have hne' : terminalState G.K m ≠ terminalState G.K n :=
              fun h ↦ hmn (terminalState_injective (by have := G.hK; omega) h)
            simp [hne']
          · intro hn; exact absurd (Finset.mem_univ n) hn
        have hnonterm :
            ∑ w : NonterminalState G.K, transitionMatrix G x u w.1 *
              (if hw : w.1 ∈ terminalSet G.K then 0 else
                γ * ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
                  (fun z : NonterminalState G.K ↦ absorptionMatrix G x z n)) ⟨w.1, hw⟩) =
            γ * (transientMatrix G x *ᵥ ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
              (fun z : NonterminalState G.K ↦ absorptionMatrix G x z n))) ⟨u, hu⟩ := by
          simp only [Matrix.mulVec, dotProduct, transientMatrix_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : w.1 ∈ terminalSet G.K
          · exact absurd hw w.2
          · simp only [hw, ↓reduceDIte]
            ring
        have hsum_eq :
            (∑ u₁ : NonterminalState G.K, transitionMatrix G x u u₁.1 *
              if hu₁ : u₁.1 ∈ terminalSet G.K then
                if u₁.1 = terminalState G.K n then (1 : ℝ) else 0
              else γ * ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
                (fun w : NonterminalState G.K ↦ absorptionMatrix G x w n)) ⟨u₁.1, hu₁⟩) +
            (∑ n₁ : Fin 3, transitionMatrix G x u (terminalState G.K n₁) *
              if hu₁ : terminalState G.K n₁ ∈ terminalSet G.K then
                if terminalState G.K n₁ = terminalState G.K n then (1 : ℝ) else 0
              else γ * ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
                (fun w : NonterminalState G.K ↦ absorptionMatrix G x w n))
                ⟨terminalState G.K n₁, hu₁⟩) =
            γ * (transientMatrix G x *ᵥ ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
              (fun z : NonterminalState G.K ↦ absorptionMatrix G x z n))) ⟨u, hu⟩ +
            absorptionMatrix G x ⟨u, hu⟩ n := by
          congr 1
          · convert hnonterm using 2 with w
            simp [w.2]
          · convert hterm using 2 with m
            simp [terminalState_mem_terminalSet]
        rw [hsum_eq]
        have hU_id :
            ((1 - γ • transientMatrix G x) *ᵥ ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
              (fun z : NonterminalState G.K ↦ absorptionMatrix G x z n))) ⟨u, hu⟩ =
            absorptionMatrix G x ⟨u, hu⟩ n := by
          rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetU, one_mulVec]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hU_id
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hU_id
        have hmul_id := congrArg (γ * ·) hU_id
        linarith
  have hsol : discountedExtendedVec G γ x n =
      (1 - γ • discountedTransitionMatrix G x)⁻¹ *ᵥ discountedTurnPayoff G.K n := by
    rw [← hlin, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  rw [discountedPayoff_def, ← hsol]

private noncomputable def unifiedPayoff (G : GameParams) (γ : ℝ)
    (x : StationaryProfile G.K) (n : Fin 3) (s₀ : State G.K) : ℝ :=
  if hs₀ : s₀ ∈ terminalSet G.K then
    if s₀ = terminalState G.K n then 1 else 0
  else
    γ * ((1 - γ • transientMatrix G x)⁻¹ *ᵥ
      (fun w : NonterminalState G.K ↦ absorptionMatrix G x w n)) ⟨s₀, hs₀⟩

private lemma unifiedPayoff_of_lt_one (G : GameParams) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : StationaryProfile G.K) (n : Fin 3) (s₀ : State G.K) :
    unifiedPayoff G γ x n s₀ = discountedPayoff G γ x n s₀ := by
  rw [discountedPayoff_eq_extended G hγ₀ hγ₁ x n s₀]
  simp only [unifiedPayoff, discountedExtendedVec]

private lemma unifiedPayoff_one (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (s₀ : State G.K) :
    unifiedPayoff G 1 x n s₀ = stationaryPayoff G x n s₀ := by
  simp only [unifiedPayoff]
  by_cases hs₀ : s₀ ∈ terminalSet G.K
  · simp only [hs₀, ↓reduceDIte]
    rw [mem_terminalSet_iff] at hs₀
    rcases hs₀ with ⟨m, rfl⟩
    by_cases hmn : m = n
    · subst hmn; simp [stationaryPayoff_terminal_self]
    · have hne : terminalState G.K m ≠ terminalState G.K n :=
        fun h ↦ hmn (terminalState_injective (by have := G.hK; omega) h)
      simp [hne, stationaryPayoff_terminal_of_ne G x hmn]
  · simp only [hs₀, ↓reduceDIte, one_mul, one_smul]
    rw [← limitTransitionMatrix_terminal_eq_stationaryPayoff G x s₀ n,
      limitTransitionMatrix_nonterminal_terminal G x ⟨s₀, hs₀⟩ n,
      Matrix.mulVec, Matrix.mul_apply]
    rfl

private lemma continuousOn_unifiedPayoff (G : GameParams) (n : Fin 3) (s₀ : State G.K) :
    ContinuousOn (fun p : ℝ × StationaryProfile G.K ↦ unifiedPayoff G p.1 p.2 n s₀)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  simp only [unifiedPayoff]
  by_cases hs₀ : s₀ ∈ terminalSet G.K
  · simp only [hs₀, ↓reduceDIte]; exact continuousOn_const
  · simp only [hs₀, ↓reduceDIte, Matrix.mulVec, dotProduct]
    refine continuousOn_fst.mul (continuousOn_finsetSum Finset.univ fun w _ ↦ ?_)
    have hcoords : Continuous (fun x : StationaryProfile G.K ↦ (x.x₁, x.x₂, x.x₃)) :=
      (isInducing_stationaryProfile_coords G.K).continuous
    have htrans : Continuous (fun x : StationaryProfile G.K ↦ transitionMatrix G x) := by
      refine continuous_pi_iff.mpr fun s ↦ continuous_pi_iff.mpr fun s' ↦ ?_
      by_cases hint : IsInterior s
      · let si : {s : State G.K // IsInterior s} := ⟨s, hint⟩
        have hx1 : Continuous (fun x : StationaryProfile G.K ↦ x.x₁ si) :=
          (continuous_apply si).comp hcoords.fst
        have hx2 : Continuous (fun x : StationaryProfile G.K ↦ x.x₂ si) :=
          (continuous_apply si).comp hcoords.snd.fst
        have hx3 : Continuous (fun x : StationaryProfile G.K ↦ x.x₃ si) :=
          (continuous_apply si).comp hcoords.snd.snd
        have hite : ∀ (P : Prop) [Decidable P] {f : StationaryProfile G.K → ℝ},
            Continuous f → Continuous (fun x ↦ if P then f x else 0) := by
          intro P _ f hf; by_cases hP : P <;> simp [hP, hf, continuous_const]
        simp_rw [transitionMatrix_interior_eq G _ hint s']
        exact (((((hite _ (by fun_prop)).add (hite _ (by fun_prop))).add
          (hite _ (by fun_prop))).add (hite _ (by fun_prop))).add
          (hite _ (by fun_prop))).add (hite _ (by fun_prop))
      · exact continuous_iff_continuousAt.mpr fun x ↦
          (continuousAt_const (y := transitionMatrix G x s s')).congr
            (Filter.Eventually.of_forall fun y ↦ transitionMatrix_noninterior_eq_aux G x y hint s')
    have hU_cont : Continuous (fun x : StationaryProfile G.K ↦ transientMatrix G x) :=
      continuous_pi_iff.mpr fun a ↦ continuous_pi_iff.mpr fun b ↦
        (continuous_apply b.1).comp ((continuous_apply a.1).comp htrans)
    have hW_cont : Continuous (fun x : StationaryProfile G.K ↦ absorptionMatrix G x w n) :=
      (continuous_apply (terminalState G.K n)).comp ((continuous_apply w.1).comp htrans)
    have hA_cont : Continuous (fun p : ℝ × StationaryProfile G.K ↦
        1 - p.1 • transientMatrix G p.2) :=
      continuous_const.sub (continuous_fst.smul (hU_cont.comp continuous_snd))
    have hdet_ne : ∀ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (StationaryProfile G.K))),
        (1 - p.1 • transientMatrix G p.2).det ≠ 0 := by
      rintro ⟨γ, x⟩ ⟨⟨hγ₀, hγ₁⟩, _⟩
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_one_sub_smul_transientMatrix G x hγ₀ hγ₁)).ne_zero
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (((hA_cont.matrix_det.continuousOn.inv₀ hdet_ne).mul
      (continuous_pi_iff.mp (continuous_pi_iff.mp hA_cont.matrix_adjugate ⟨s₀, hs₀⟩)
        w).continuousOn).mul (hW_cont.comp continuous_snd).continuousOn).congr
      fun _ _ ↦ by simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply]

/-- Continuity limit of discounted expected payoffs as $\gamma \to 1^-$: for every
$\mathbf{p} \in (0, 1)^3$, $K \ge 3$, stationary profile $\mathbf{x}$, player $n \in \{0, 1, 2\}$,
and initial state $\mathbf{s}_0 \in S$,
$\lim_{\gamma \to 1^-} \widetilde{Q}_n(\mathbf{s}_0, \mathbf{x}) = V_n(\mathbf{s}_0)$. -/
theorem tendsto_discountedPayoff_one (G : GameParams) (x : StationaryProfile G.K)
    (n : Fin 3) (s₀ : State G.K) :
    Tendsto (fun γ ↦ discountedPayoff G γ x n s₀) (𝓝[<] 1) (𝓝 (stationaryPayoff G x n s₀)) := by
  have hcont := continuousOn_unifiedPayoff G n s₀ (1, x) ⟨⟨zero_le_one, le_rfl⟩, Set.mem_univ x⟩
  have hmap : Tendsto (fun γ : ℝ ↦ (γ, x)) (𝓝[<] 1)
      (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.univ] (1, x)) := by
    rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
    refine ⟨(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk tendsto_const_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ hγ
    exact ⟨Set.Ioo_subset_Icc_self hγ, Set.mem_univ x⟩
  have hlim := hcont.tendsto.comp hmap
  rw [unifiedPayoff_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ hγ
  exact unifiedPayoff_of_lt_one G hγ.1.le hγ.2 x n s₀

private def stationaryToCube (K : ℕ) (x : StationaryProfile K) :
    ({s : State K // IsInterior s} → ℝ) ×
      ({s : State K // IsInterior s} → ℝ) ×
      ({s : State K // IsInterior s} → ℝ) :=
  (x.x₁, x.x₂, x.x₃)

private lemma isCompact_stationaryProfile_univ (K : ℕ) :
    IsCompact (Set.univ : Set (StationaryProfile K)) := by
  have hind : Topology.IsInducing (stationaryToCube K) := isInducing_stationaryProfile_coords K
  rw [hind.isCompact_iff, Set.image_univ]
  have hbox : IsCompact {f : {s : State K // IsInterior s} → ℝ | ∀ s, f s ∈ Set.Icc 0 1} := by
    have heq : {f : {s : State K // IsInterior s} → ℝ | ∀ s, f s ∈ Set.Icc 0 1} =
        Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hrange :
      Set.range (stationaryToCube K) =
        {f : {s : State K // IsInterior s} → ℝ | ∀ s, f s ∈ Set.Icc 0 1} ×ˢ
        ({f : {s : State K // IsInterior s} → ℝ | ∀ s, f s ∈ Set.Icc 0 1} ×ˢ
         {f : {s : State K // IsInterior s} → ℝ | ∀ s, f s ∈ Set.Icc 0 1}) := by
    ext ⟨f₁, f₂, f₃⟩
    simp only [Set.mem_range, stationaryToCube, Prod.mk.injEq, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, h1, h2, h3⟩ ↦ ⟨h1 ▸ x.hx₁, h2 ▸ x.hx₂, h3 ▸ x.hx₃⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨f₁, f₂, f₃, h1, h2, h3⟩, rfl, rfl, rfl⟩⟩
  rw [hrange]; exact hbox.prod (hbox.prod hbox)

private lemma continuous_stationaryUpdate (K : ℕ) (n : Fin 3)
    (y : {s : State K // IsInterior s} → ℝ) (hy : ∀ s, y s ∈ Set.Icc 0 1) :
    Continuous (fun x : StationaryProfile K ↦ x.update n y hy) := by
  have hind := isInducing_stationaryProfile_coords K
  rw [hind.continuous_iff]
  have hcoords : Continuous (fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) := hind.continuous
  have hx1 : Continuous (fun x : StationaryProfile K ↦ x.x₁) := hcoords.fst
  have hx2 : Continuous (fun x : StationaryProfile K ↦ x.x₂) := hcoords.snd.fst
  have hx3 : Continuous (fun x : StationaryProfile K ↦ x.x₃) := hcoords.snd.snd
  fin_cases n <;> dsimp only
  · have hfn : ((fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) ∘
        fun x : StationaryProfile K ↦ x.update ⟨0, by decide⟩ y hy) =
        fun x : StationaryProfile K ↦ (y, x.x₂, x.x₃) :=
      funext fun x ↦ by
        have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        simp only [Function.comp_apply, h0, StationaryProfile.update_zero]
    rw [hfn]; exact (continuous_const (y := y)).prodMk (hx2.prodMk hx3)
  · have hfn : ((fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) ∘
        fun x : StationaryProfile K ↦ x.update ⟨1, by decide⟩ y hy) =
        fun x : StationaryProfile K ↦ (x.x₁, y, x.x₃) :=
      funext fun x ↦ by
        have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        simp only [Function.comp_apply, h1, StationaryProfile.update_one]
    rw [hfn]; exact hx1.prodMk ((continuous_const (y := y)).prodMk hx3)
  · have hfn : ((fun x : StationaryProfile K ↦ (x.x₁, x.x₂, x.x₃)) ∘
        fun x : StationaryProfile K ↦ x.update ⟨2, by decide⟩ y hy) =
        fun x : StationaryProfile K ↦ (x.x₁, x.x₂, y) :=
      funext fun x ↦ by
        have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        simp only [Function.comp_apply, h2, StationaryProfile.update_two]
    rw [hfn]; exact hx1.prodMk (hx2.prodMk (continuous_const (y := y)))

/-- Existence of a stationary Nash equilibrium for the undiscounted three-gambler ruin game
$\Gamma_3(\mathbf{p}, K)$ (`prop0404`): for every $\mathbf{p} \in (0, 1)^3$ and $K \ge 3$,
there exists a stationary strategy profile $\mathbf{x}^*$ satisfying `IsStationaryNE G x*`,
obtained as a limit point of $\gamma_k$-discounted stationary Nash equilibria as
$\gamma_k = 1 - \frac{1}{k + 2} \to 1^-$. -/
theorem exists_stationaryNE (G : GameParams) :
    ∃ x : StationaryProfile G.K, IsStationaryNE G x := by
  have : FirstCountableTopology (StationaryProfile G.K) :=
    (isInducing_stationaryProfile_coords G.K).firstCountableTopology
  let γ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hγ_mem : ∀ k : ℕ, γ k ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact ⟨by dsimp [γ]; rw [sub_pos, div_lt_one hk]; exact hk1,
      by dsimp [γ]; linarith [div_pos zero_lt_one hk]⟩
  have hγ_lim : Tendsto γ atTop (𝓝 1) := by
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [γ] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  choose x hx using fun k : ℕ ↦ exists_discountedStationaryNE G (hγ_mem k).1 (hγ_mem k).2
  obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_stationaryProfile_univ G.K).tendsto_subseq (fun k ↦ Set.mem_univ (x k))
  refine ⟨xStar, ?_⟩
  rw [isStationaryNE_def]
  intro n s₀ y hy
  have hγφ_lim : Tendsto (fun m : ℕ ↦ γ (φ m)) atTop (𝓝 1) :=
    hγ_lim.comp hφ_mono.tendsto_atTop
  have hlim_of : ∀ (f : ℕ → StationaryProfile G.K) (y₀ : StationaryProfile G.K),
      Tendsto f atTop (𝓝 y₀) →
      Tendsto (fun m : ℕ ↦ discountedPayoff G (γ (φ m)) (f m) n s₀)
        atTop (𝓝 (stationaryPayoff G y₀ n s₀)) := by
    intro f y₀ hf
    have hcont := continuousOn_unifiedPayoff G n s₀ (1, y₀) ⟨⟨zero_le_one, le_rfl⟩, Set.mem_univ y₀⟩
    have hmap : Tendsto (fun m : ℕ ↦ (γ (φ m), f m)) atTop
        (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.univ] (1, y₀)) := by
      rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
      exact ⟨hγφ_lim.prodMk hf, Filter.Eventually.of_forall fun m ↦
        ⟨Set.Ioo_subset_Icc_self (hγ_mem (φ m)), Set.mem_univ _⟩⟩
    have hc := hcont.tendsto.comp hmap
    rw [unifiedPayoff_one] at hc
    exact hc.congr fun m ↦ unifiedPayoff_of_lt_one G (hγ_mem (φ m)).1.le (hγ_mem (φ m)).2 _ n s₀
  exact le_of_tendsto_of_tendsto
    (hlim_of _ _ ((continuous_stationaryUpdate G.K n y hy).continuousAt.tendsto.comp hφ_lim))
    (hlim_of _ _ hφ_lim)
    (Filter.Eventually.of_forall fun m ↦ hx (φ m) n s₀ y hy)

/-- For $K = 3$, the profile $\widehat{\mathbf{x}}$ (`k3OptProfile`) is a deterministic
stationary Nash equilibrium of $\Gamma_3(\mathbf{p}, 3)$. -/
theorem exists_deterministic_stationaryNE_k3 (G : GameParams) (hK3 : G.K = 3) :
    ∃ x : StationaryProfile G.K,
      IsDeterministicStrategy x.toStrategyProfile ∧ IsStationaryNE G x :=
  ⟨k3OptProfile G hK3, isDeterministicStrategy_k3OptProfile G hK3,
    isStationaryNE_k3OptProfile G hK3⟩

/-! ### Equivalence to Nash Equilibrium Over All History-Dependent Strategies (`eq04031`) -/

/-- Unilateral deviation of a general history-dependent strategy profile $\sigma$, replacing
player $n$'s strategy with $\sigma_n$. -/
def updateStrategyProfile {K : ℕ} (σ : StrategyProfile K) (n : Fin 3)
    (σₙ : StrategyProfile K) : StrategyProfile K where
  prob i h m := if i = n then σₙ.prob n h m else σ.prob i h m
  nonneg i h m := by
    by_cases hin : i = n
    · subst hin; simp only [↓reduceIte]; exact σₙ.nonneg i h m
    · simp only [hin, ↓reduceIte]; exact σ.nonneg i h m
  self_zero i h := by
    by_cases hin : i = n
    · subst hin; simp only [↓reduceIte]; exact σₙ.self_zero i h
    · simp only [hin, ↓reduceIte]; exact σ.self_zero i h
  zero_cap_zero i h m hm := by
    by_cases hin : i = n
    · subst hin; simp only [↓reduceIte]; exact σₙ.zero_cap_zero i h m hm
    · simp only [hin, ↓reduceIte]; exact σ.zero_cap_zero i h m hm
  sum_or_zero i h := by
    by_cases hin : i = n
    · subst hin; simp only [↓reduceIte]; exact σₙ.sum_or_zero i h
    · simp only [hin, ↓reduceIte]; exact σ.sum_or_zero i h

@[simp]
lemma updateStrategyProfile_prob_self {K : ℕ} (σ : StrategyProfile K) (n : Fin 3)
    (σₙ : StrategyProfile K) (h : History K) (m : Fin 3) :
    (updateStrategyProfile σ n σₙ).prob n h m = σₙ.prob n h m := by
  change (if n = n then σₙ.prob n h m else σ.prob n h m) = σₙ.prob n h m
  simp

@[simp]
lemma updateStrategyProfile_prob_of_ne {K : ℕ} (σ : StrategyProfile K) {i n : Fin 3}
    (hin : i ≠ n) (σₙ : StrategyProfile K) (h : History K) (m : Fin 3) :
    (updateStrategyProfile σ n σₙ).prob i h m = σ.prob i h m := by
  change (if i = n then σₙ.prob n h m else σ.prob i h m) = σ.prob i h m
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hin

private lemma one_step_stationaryPayoff_ge_of_singleState_update (G : GameParams)
    {x : StationaryProfile G.K} (hx : IsStationaryNE G x) (n : Fin 3)
    (si : {s : State G.K // IsInterior s}) {val : ℝ} (hval : val ∈ Set.Icc 0 1) :
    let y : {s : State G.K // IsInterior s} → ℝ :=
      fun u ↦ if u = si then val else x.coord n u
    have hy : ∀ u, y u ∈ Set.Icc 0 1 := fun u ↦ by
      dsimp [y]; split_ifs
      · exact hval
      · exact x.coord_mem_Icc n u
    ∑ s' : State G.K, transitionMatrix G (x.update n y hy) si.1 s' * stationaryPayoff G x n s' ≤
      stationaryPayoff G x n si.1 := by
  rw [isStationaryNE_def] at hx
  dsimp only
  let y : {s : State G.K // IsInterior s} → ℝ :=
    fun u ↦ if u = si then val else x.coord n u
  have hy : ∀ u, y u ∈ Set.Icc 0 1 := fun u ↦ by
    dsimp [y]; split_ifs
    · exact hval
    · exact x.coord_mem_Icc n u
  let x' := x.update n y hy
  let V := stationaryPayoff G x n
  let V' := stationaryPayoff G x' n
  let s := si.1
  let δ := (∑ s' : State G.K, transitionMatrix G x' s s' * V s') - V s
  let d : State G.K → ℝ := fun u ↦ if u = s then δ else 0
  have hlin : (1 - truncatedTransitionMatrix G x') *ᵥ (V' - V) = d := by
    ext u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply, d]
    by_cases hut : u ∈ terminalSet G.K
    · have hne : u ≠ s := fun h ↦ by
        have hu_eq : si.1 = u := h.symm
        exact not_mem_terminalSet_of_isInterior G.hK si.2 (hu_eq ▸ hut)
      rw [mem_terminalSet_iff] at hut
      rcases hut with ⟨m, rfl⟩
      by_cases hmn : m = n
      · subst hmn; simp [V', V, hne, stationaryPayoff_terminal_self]
      · simp [V', V, hne, stationaryPayoff_terminal_of_ne G _ hmn]
    · simp only [hut, ↓reduceIte]
      by_cases hus : u = s
      · subst hus
        have hV'step := step_eq_stationaryPayoff G x' n s
        simp only [↓reduceIte, δ]
        have hsum_diff :
            ∑ s' : State G.K, transitionMatrix G x' s s' * (V' s' - V s') =
              (∑ s' : State G.K, transitionMatrix G x' s s' * V' s') -
                (∑ s' : State G.K, transitionMatrix G x' s s' * V s') := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s' _ ↦ by ring
        linarith
      · simp only [hus, ↓reduceIte]
        have hV'step := step_eq_stationaryPayoff G x' n u
        have hrow_eq : ∀ s' : State G.K,
            transitionMatrix G x' u s' = transitionMatrix G x u s' := by
          intro s'
          by_cases hu_int : IsInterior u
          · have hne_si : (⟨u, hu_int⟩ : {w : State G.K // IsInterior w}) ≠ si :=
              fun h ↦ hus (congrArg Subtype.val h)
            have hc_eq : ∀ j : Fin 3, x'.coord j ⟨u, hu_int⟩ = x.coord j ⟨u, hu_int⟩ := by
              intro j
              rcases eq_or_ne j n with rfl | hjn
              · rw [x.coord_update_self]; simp [y, hne_si]
              · exact congrFun (x.coord_update_of_ne hjn y hy) ⟨u, hu_int⟩
            have h0 := hc_eq 0; have h1 := hc_eq 1; have h2 := hc_eq 2
            simp only [StationaryProfile.coord_zero, StationaryProfile.coord_one,
              StationaryProfile.coord_two] at h0 h1 h2
            simp_rw [transitionMatrix_interior_eq G _ hu_int s']
            rw [h0, h1, h2]
          · exact transitionMatrix_noninterior_eq_aux G x' x hu_int s'
        have hVstep := step_eq_stationaryPayoff G x n u
        have hsum_diff :
            ∑ s' : State G.K, transitionMatrix G x' u s' * (V' s' - V s') =
              (∑ s' : State G.K, transitionMatrix G x' u s' * V' s') -
                (∑ s' : State G.K, transitionMatrix G x u s' * V s') := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s' _ ↦ by rw [hrow_eq s']; ring
        linarith
  have hunit_tr := isUnit_one_sub_smul_transientMatrix G x' zero_le_one le_rfl
  rw [one_smul] at hunit_tr
  have hdet_tr := (Matrix.isUnit_iff_isUnit_det _).mp hunit_tr
  have hs_nt : s ∉ terminalSet G.K := not_mem_terminalSet_of_isInterior G.hK si.2
  have hnonterm_eq : ∀ w : NonterminalState G.K,
      ((1 - transientMatrix G x') *ᵥ (fun z : NonterminalState G.K ↦ (V' - V) z.1)) w =
        if w = ⟨s, hs_nt⟩ then δ else 0 := by
    intro w
    have hw := congrFun hlin w.1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hw ⊢
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply,
      w.2, ↓reduceIte, d, transientMatrix_apply] at hw ⊢
    rw [sum_state_split G.hK] at hw
    have hterm_zero :
        ∑ m : Fin 3, transitionMatrix G x' w.1 (terminalState G.K m) *
          (V' (terminalState G.K m) - V (terminalState G.K m)) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmn : m = n
      · subst hmn; simp [V', V, stationaryPayoff_terminal_self]
      · simp [V', V, stationaryPayoff_terminal_of_ne G x' hmn,
          stationaryPayoff_terminal_of_ne G x hmn]
    rw [hterm_zero, add_zero] at hw
    by_cases hws : w = ⟨s, hs_nt⟩
    · subst hws; simpa using hw
    · have hne : w.1 ≠ s := fun h ↦ hws (Subtype.ext h)
      simpa [hws, hne] using hw
  have hsol_nt : (fun z : NonterminalState G.K ↦ (V' - V) z.1) =
      (1 - transientMatrix G x')⁻¹ *ᵥ
        (fun w : NonterminalState G.K ↦ if w = ⟨s, hs_nt⟩ then δ else 0) := by
    have hvec : (1 - transientMatrix G x') *ᵥ (fun z : NonterminalState G.K ↦ (V' - V) z.1) =
        fun w : NonterminalState G.K ↦ if w = ⟨s, hs_nt⟩ then δ else 0 := funext hnonterm_eq
    rw [← hvec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_tr, one_mulVec]
  have hs_eval : V' s - V s =
      (1 - transientMatrix G x')⁻¹ ⟨s, hs_nt⟩ ⟨s, hs_nt⟩ * δ := by
    have hs := congrFun hsol_nt ⟨s, hs_nt⟩
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    exact hs
  have hdiag_ge : 1 ≤ (1 - transientMatrix G x')⁻¹ ⟨s, hs_nt⟩ ⟨s, hs_nt⟩ := by
    rw [one_sub_transientMatrix_inv_apply_eq_tsum,
      (transientMatrix_entry_summable G x' ⟨s, hs_nt⟩ ⟨s, hs_nt⟩).tsum_eq_zero_add]
    simp only [pow_zero, Matrix.one_apply_eq]
    have htail_nn : 0 ≤ ∑' t : ℕ, (transientMatrix G x' ^ (t + 1)) ⟨s, hs_nt⟩ ⟨s, hs_nt⟩ :=
      tsum_nonneg fun t ↦ by
        rw [← pow_nonterminal_eq]
        exact (isStochasticMatrix_transitionMatrix_pow G x' (t + 1)).nonneg s s
    linarith
  have hδ_le : δ ≤ 0 :=
    nonpos_of_mul_nonpos_right (hs_eval ▸ sub_nonpos.mpr (hx n s y hy))
      (lt_of_lt_of_le zero_lt_one hdiag_ge)
  exact sub_nonpos.mp hδ_le

private lemma historyFinset_zero_eq (K : ℕ) :
    historyFinset K 0 = Finset.univ.image fun s₀ : State K ↦ (⟨s₀, []⟩ : History K) := by
  ext h
  simp only [mem_historyFinset_iff, List.length_eq_zero_iff, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨fun hl ↦ ⟨h.init, by cases h; cases hl; rfl⟩, fun ⟨_, hs₀⟩ ↦ hs₀ ▸ rfl⟩

private lemma historyFinset_succ_eq (K : ℕ) (t : ℕ) :
    historyFinset K (t + 1) =
      (historyFinset K t ×ˢ (Finset.univ : Finset (State K))).image fun p ↦
        (⟨p.1.init, p.1.steps ++ [p.2]⟩ : History K) := by
  ext h
  simp only [mem_historyFinset_iff, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true, Prod.exists]
  constructor
  · intro hl
    have hne : h.steps ≠ [] := fun hnil ↦ by simp [hnil] at hl
    refine ⟨⟨h.init, h.steps.dropLast⟩, h.steps.getLast hne, by simp [hl], ?_⟩
    cases h; simp [List.dropLast_append_getLast hne]
  · rintro ⟨h₀, s', hh₀, rfl⟩; simp [hh₀]

/-- Equivalence between stationary Nash equilibrium (`IsStationaryNE`) and Nash equilibrium over
all admissible history-dependent strategies (`eq04031`, line 854): if $\mathbf{x}$ is a
stationary Nash equilibrium of $\Gamma_3(\mathbf{p}, K)$, then no player $n \in \{0, 1, 2\}$ can
strictly increase their infinite-horizon expected payoff from any initial state $\mathbf{s}_0 \in S$
by deviating to an arbitrary history-dependent strategy $\sigma_n$. -/
theorem isNashEquilibrium_allStrategies_of_isStationaryNE (G : GameParams)
    {x : StationaryProfile G.K} (hx : IsStationaryNE G x)
    (n : Fin 3) (s₀ : State G.K) (σₙ : StrategyProfile G.K) :
    expectedPayoff G (updateStrategyProfile x.toStrategyProfile n σₙ) n s₀ ≤
      stationaryPayoff G x n s₀ := by
  let σ' := updateStrategyProfile x.toStrategyProfile n σₙ
  let V := stationaryPayoff G x n
  have hV_nonneg : ∀ s : State G.K, 0 ≤ V s := fun s ↦ by
    dsimp only [V]; rw [stationaryPayoff_def]; exact expectedPayoff_nonneg G x.toStrategyProfile n s
  have hstep_le : ∀ h : History G.K,
      ∑ s' : State G.K, stepTransition G σ' h s' * V s' ≤ V h.lastState := by
    intro h
    by_cases hs : IsInterior h.lastState
    · let si : {s : State G.K // IsInterior s} := ⟨h.lastState, hs⟩
      have hval : σₙ.prob n h (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨σₙ.nonneg n h (n + 1), σₙ.prob_le_one n h (n + 1)⟩
      let y : {s : State G.K // IsInterior s} → ℝ :=
        fun u ↦ if u = si then σₙ.prob n h (n + 1) else x.coord n u
      have hy : ∀ u, y u ∈ Set.Icc 0 1 := fun u ↦ by
        dsimp [y]; split_ifs
        · exact hval
        · exact x.coord_mem_Icc n u
      have hagree : ∀ s' : State G.K,
          stepTransition G σ' h s' = transitionMatrix G (x.update n y hy) si.1 s' := by
        intro s'
        rw [transitionMatrix_apply, stepTransition_def, stepTransition_def]
        simp only [History.lastState_nil, si]
        have hact : h.lastState ∉ terminalSet G.K ∧ 0 < cap h.lastState n :=
          ⟨not_mem_terminalSet_of_isInterior G.hK hs,
            (isInterior_iff_forall_cap_pos h.lastState).mp hs n⟩
        have hsum_n : σₙ.prob n h (n + 1) + σₙ.prob n h (n + 2) = 1 := by
          have htot := σₙ.sum_eq_one n h hact.1 hact.2
          have h00 := σₙ.self_zero 0 h; have h11 := σₙ.self_zero 1 h; have h22 := σₙ.self_zero 2 h
          fin_cases n <;> simp only [Fin.sum_univ_three, Fin.isValue] at htot ⊢ <;>
            norm_num at htot ⊢ <;> linarith
        have hprob_eq : ∀ (i m : Fin 3),
            σ'.prob i h m = (x.update n y hy).toStrategyProfile.prob i ⟨h.lastState, []⟩ m := by
          intro i m
          have hs' : IsInterior (⟨h.lastState, []⟩ : History G.K).lastState := by simpa using hs
          rcases eq_or_ne i n with hin | hin
          · subst hin
            rw [updateStrategyProfile_prob_self,
              (x.update i y hy).toStrategyProfile_prob_interior G.hK i ⟨h.lastState, []⟩ hs' m]
            simp only [StationaryProfile.coord_update_self, y, si]
            have hii := σₙ.self_zero i h
            fin_cases i <;> fin_cases m <;> simp_all <;> linarith
          · rw [updateStrategyProfile_prob_of_ne _ hin,
              x.toStrategyProfile_prob_interior G.hK i h hs m,
              (x.update n y hy).toStrategyProfile_prob_interior G.hK i ⟨h.lastState, []⟩ hs' m,
              x.coord_update_of_ne hin]
            have hsub :
                (⟨h.lastState, hs⟩ : {s : State G.K // IsInterior s}) =
                  ⟨(⟨h.lastState, []⟩ : History G.K).lastState, hs'⟩ :=
              Subtype.ext (History.lastState_nil h.lastState).symm
            rw [hsub]
        simp_rw [hprob_eq]
      simp_rw [hagree]
      exact one_step_stationaryPayoff_ge_of_singleState_update G hx n si hval
    · have hagree : ∀ s' : State G.K,
          stepTransition G σ' h s' = transitionMatrix G x h.lastState s' := by
        intro s'
        rw [transitionMatrix_apply, stepTransition_def, stepTransition_def]
        simp only [History.lastState_nil]
        by_cases ht : h.lastState ∈ terminalSet G.K
        · simp [ht]
        · simp only [ht, ↓reduceIte]
          have hni' : ¬ IsInterior (⟨h.lastState, []⟩ : History G.K).lastState := by simpa using hs
          have ht' : (⟨h.lastState, []⟩ : History G.K).lastState ∉ terminalSet G.K := by
            simpa using ht
          have hprob_all : ∀ (i m : Fin 3),
              0 < cap h.lastState i ∧ 0 < cap h.lastState m →
              σ'.prob i h m =
                x.toStrategyProfile.prob i { init := h.lastState, steps := [] } m := by
            intro i m him
            have him1' : 0 < cap (⟨h.lastState, []⟩ : History G.K).lastState i := by
              simpa using him.1
            have him2' : 0 < cap (⟨h.lastState, []⟩ : History G.K).lastState m := by
              simpa using him.2
            rcases eq_or_ne i n with hin | hin
            · subst hin
              rw [updateStrategyProfile_prob_self]
              by_cases hmn : m = i
              · subst hmn; simp [σₙ.self_zero, x.toStrategyProfile.self_zero]
              · have hs_sum : h.lastState.1.1 + h.lastState.1.2.1 + h.lastState.1.2.2 = G.K :=
                  h.lastState.2
                have hK := G.hK
                have hstat1 : x.toStrategyProfile.prob i ⟨h.lastState, []⟩ m = 1 :=
                  x.toStrategyProfile_prob_boundary_active ⟨h.lastState, []⟩ ht' hni'
                    him1' him2' hmn
                rw [isInterior_def] at hs
                push Not at hs
                have hσ1 : σₙ.prob i h m = 1 := by
                  have htot := σₙ.sum_eq_one i h ht him.1
                  have hf0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
                  have hf1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
                  have hf2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
                  have hzero_other : ∀ k : Fin 3, k ≠ i → k ≠ m → σₙ.prob i h k = 0 := by
                    intro k hki hkm
                    apply σₙ.zero_cap_zero i h k
                    fin_cases i <;> fin_cases m <;> fin_cases k <;>
                      simp only [hf0, hf1, hf2, cap_zero, cap_one, cap_two] at him hs ⊢ <;> omega
                  have hii := σₙ.self_zero i h
                  fin_cases i <;> fin_cases m <;>
                    simp only [Fin.sum_univ_three, Fin.isValue] at htot ⊢ <;>
                    simp_all
                rw [hstat1, hσ1]
            · rw [updateStrategyProfile_prob_of_ne _ hin]
              by_cases hmn : m = i
              · subst hmn; simp [x.toStrategyProfile.self_zero]
              · have hp1 := x.toStrategyProfile_prob_boundary_active h ht hs him.1 him.2 hmn
                have hp2 := x.toStrategyProfile_prob_boundary_active
                  { init := h.lastState, steps := [] } ht' hni' him1' him2' hmn
                rw [hp1, hp2]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases him : 0 < cap h.lastState i ∧ 0 < cap h.lastState m
          · simp only [him, hprob_all i m him]
          · simp only [him]; rfl
      simp_rw [hagree]
      exact (step_eq_stationaryPayoff G x n h.lastState).ge
  have hind : ∀ t : ℕ,
      ∑ h ∈ historyFinset G.K t, historyProb G σ' s₀ t h * V h.lastState ≤ V s₀ := by
    intro t
    induction t with
    | zero =>
      rw [historyFinset_zero_eq, Finset.sum_image (fun a _ b _ hab ↦ by cases hab; rfl)]
      simp
    | succ t ih =>
      rw [historyFinset_succ_eq, Finset.sum_image (by
            rintro ⟨⟨i₁, l₁⟩, s₁⟩ _ ⟨⟨i₂, l₂⟩, s₂⟩ _ h
            injection h with hi hs; subst hi
            obtain ⟨rfl, htail⟩ := List.append_inj hs (by
              have hlen := congrArg List.length hs
              simp only [List.length_append, List.length_singleton,
                Nat.add_right_cancel_iff] at hlen
              exact hlen)
            cases htail; rfl),
        Finset.sum_product]
      simp_rw [History.lastState_append_singleton, historyProb_succ_append, mul_assoc,
        ← Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun h _ ↦
        mul_le_mul_of_nonneg_left (hstep_le h) (historyProb_nonneg G σ' s₀ t h)) ih
  rw [expectedPayoff_def]
  refine ciSup_le fun t ↦ ?_
  rw [winProbByTime_def]
  have hfilt_eq :
      ∑ h ∈ (historyFinset G.K t).filter
          (fun h : History G.K ↦ h.lastState = terminalState G.K n),
        historyProb G σ' s₀ t h =
      ∑ h ∈ (historyFinset G.K t).filter
          (fun h : History G.K ↦ h.lastState = terminalState G.K n),
        historyProb G σ' s₀ t h * V h.lastState := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [(Finset.mem_filter.mp hh).2]
    simp [V, stationaryPayoff_terminal_self]
  rw [hfilt_eq]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun h _ _ ↦ mul_nonneg (historyProb_nonneg G σ' s₀ t h) (hV_nonneg h.lastState))) (hind t)

/-- Full biconditional equivalence (`eq04031`, line 854): a stationary strategy profile $\mathbf{x}$
is a stationary Nash equilibrium of $\Gamma_3(\mathbf{p}, K)$ if and only if it is a Nash
equilibrium over all admissible history-dependent strategies. -/
theorem isStationaryNE_iff_isNashEquilibrium_allStrategies (G : GameParams)
    (x : StationaryProfile G.K) :
    IsStationaryNE G x ↔
      ∀ (n : Fin 3) (s₀ : State G.K) (σₙ : StrategyProfile G.K),
        expectedPayoff G (updateStrategyProfile x.toStrategyProfile n σₙ) n s₀ ≤
          stationaryPayoff G x n s₀ := by
  constructor
  · exact isNashEquilibrium_allStrategies_of_isStationaryNE G
  · intro hall
    rw [isStationaryNE_def]
    intro n s₀ y hy
    have hupd :
        (x.update n y hy).toStrategyProfile =
          updateStrategyProfile x.toStrategyProfile n (x.update n y hy).toStrategyProfile := by
      have hsp_ext : ∀ a b : StrategyProfile G.K, a.prob = b.prob → a = b := by
        rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl; rfl
      apply hsp_ext
      funext m h k
      by_cases hmn : m = n
      · subst hmn; simp [updateStrategyProfile_prob_self]
      · rw [updateStrategyProfile_prob_of_ne _ hmn]
        by_cases ht : h.lastState ∈ terminalSet G.K
        · rw [StrategyProfile.eq_zero_of_terminal _ m h ht k,
            StrategyProfile.eq_zero_of_terminal _ m h ht k]
        · by_cases hm : cap h.lastState m = 0
          · rw [StrategyProfile.eq_zero_of_cap_eq_zero _ m h hm k,
              StrategyProfile.eq_zero_of_cap_eq_zero _ m h hm k]
          · by_cases hs : IsInterior h.lastState
            · rw [StationaryProfile.toStrategyProfile_prob_interior _ G.hK m h hs k,
                StationaryProfile.toStrategyProfile_prob_interior _ G.hK m h hs k,
                x.coord_update_of_ne hmn]
            · by_cases hkm : k = m
              · subst hkm; rw [StrategyProfile.self_zero, StrategyProfile.self_zero]
              · by_cases hk : cap h.lastState k = 0
                · rw [StrategyProfile.zero_cap_zero _ m h k hk,
                    StrategyProfile.zero_cap_zero _ m h k hk]
                · rw [StationaryProfile.toStrategyProfile_prob_boundary_active _ h ht hs
                      (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hk) hkm,
                    StationaryProfile.toStrategyProfile_prob_boundary_active _ h ht hs
                      (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hk) hkm]
    rw [stationaryPayoff_def, hupd]
    exact hall n s₀ (x.update n y hy).toStrategyProfile

/-! ### Neumann Series Representation of Discounted Payoffs -/

private lemma isStochasticMatrix_pow_aux {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : ProbabilityTheory.IsStochasticMatrix Q) :
    ∀ t : ℕ, ProbabilityTheory.IsStochasticMatrix (Q ^ t)
  | 0 => by
    rw [pow_zero, ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
      fun i ↦ by simp [Matrix.one_apply]⟩
  | t + 1 => by
    rw [pow_succ, ProbabilityTheory.isStochasticMatrix_iff]
    have ih := isStochasticMatrix_pow_aux hQ t
    refine ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (ih.nonneg i k) (hQ.nonneg k j), fun i ↦ ?_⟩
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k : S, ∑ j : S, (Q ^ t) i k * Q k j
          = ∑ k : S, (Q ^ t) i k * ∑ j : S, Q k j := by
              refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : S, (Q ^ t) i k := by simp [hQ.row_sum]
      _ = 1 := ih.row_sum i

private lemma one_sub_mul_geom_sum {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) :
    ∀ N : ℕ, (1 - A) * (∑ t ∈ Finset.range N, A ^ t) = 1 - A ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum A N, sub_mul, one_mul, ← pow_succ']
    abel

/-- Neumann series representation of $\widetilde{Q}_n(\mathbf{s}_0, \mathbf{x})$ (Section 4.3):
for every $0 \le \gamma < 1$, the resolvent payoff `discountedPayoff G γ x n s₀` equals the
convergent infinite discounted expected turn-payoff series
$\sum_{t=0}^\infty \gamma^t (\widetilde{\Pi}(\mathbf{x})^t q_n)(\mathbf{s}_0)$. -/
theorem hasSum_discountedPayoff (G : GameParams) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : StationaryProfile G.K) (n : Fin 3) (s₀ : State G.K) :
    HasSum
      (fun t : ℕ ↦
        γ ^ t *
          ((discountedTransitionMatrix G x ^ t) *ᵥ discountedTurnPayoff G.K n) (some s₀))
      (discountedPayoff G γ x n s₀) := by
  let Q := discountedTransitionMatrix G x
  let r := discountedTurnPayoff G.K n
  have hQ : ProbabilityTheory.IsStochasticMatrix Q :=
    isStochasticMatrix_discountedTransitionMatrix G x
  have hM : IsUnit (1 - γ • Q) :=
    ProbabilityTheory.isUnit_one_sub_smul_of_isStochasticMatrix hQ hγ₀ hγ₁
  have hterm_nonneg : ∀ t : ℕ,
      0 ≤ γ ^ t * ((Q ^ t) *ᵥ r) (some s₀) := by
    intro t
    refine mul_nonneg (pow_nonneg hγ₀ t) ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ((isStochasticMatrix_pow_aux hQ t).nonneg _ u) ?_
    simp only [r, discountedTurnPayoff_apply]
    split_ifs <;> norm_num
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg]
  have hpartial : ∀ N : ℕ,
      (∑ t ∈ Finset.range N, γ ^ t * ((Q ^ t) *ᵥ r) (some s₀)) =
        discountedPayoff G γ x n s₀ -
          ((1 - γ • Q)⁻¹ *ᵥ ((γ • Q) ^ N *ᵥ r)) (some s₀) := by
    intro N
    have hinv_mul : (1 - γ • Q)⁻¹ * (1 - γ • Q) = 1 :=
      Matrix.nonsing_inv_mul (1 - γ • Q) (Matrix.isUnit_iff_isUnit_det _ |>.mp hM)
    have hmat :
        ∑ t ∈ Finset.range N, (γ • Q) ^ t =
          (1 - γ • Q)⁻¹ - (1 - γ • Q)⁻¹ * (γ • Q) ^ N := by
      calc
        ∑ t ∈ Finset.range N, (γ • Q) ^ t
            = ((1 - γ • Q)⁻¹ * (1 - γ • Q)) * ∑ t ∈ Finset.range N, (γ • Q) ^ t := by
                rw [hinv_mul, one_mul]
        _ = (1 - γ • Q)⁻¹ * ((1 - γ • Q) * ∑ t ∈ Finset.range N, (γ • Q) ^ t) := by
                rw [Matrix.mul_assoc]
        _ = (1 - γ • Q)⁻¹ * (1 - (γ • Q) ^ N) := by rw [one_sub_mul_geom_sum]
        _ = (1 - γ • Q)⁻¹ - (1 - γ • Q)⁻¹ * (γ • Q) ^ N := by rw [mul_sub, mul_one]
    have hvec := congrFun (congrArg (fun M ↦ M *ᵥ r) hmat) (some s₀)
    simp only [Matrix.sub_mulVec, Pi.sub_apply] at hvec
    rw [← Matrix.mulVec_mulVec] at hvec
    rw [discountedPayoff_def]
    refine Eq.trans ?_ hvec
    have hsum_mv : ∀ m : ℕ,
        ((∑ t ∈ Finset.range m, (γ • Q) ^ t) *ᵥ r) (some s₀) =
          ∑ t ∈ Finset.range m, ((γ • Q) ^ t *ᵥ r) (some s₀) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.add_mulVec, Pi.add_apply, ih]
    rw [hsum_mv N]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp_rw [hpartial]
  have hrem_zero :
      Tendsto (fun N : ℕ ↦ ((1 - γ • Q)⁻¹ *ᵥ ((γ • Q) ^ N *ᵥ r)) (some s₀))
        atTop (𝓝 0) := by
    let C : ℝ := ∑ u : DiscountedState G.K, |(1 - γ • Q)⁻¹ (some s₀) u|
    have hbound : ∀ N : ℕ,
        |((1 - γ • Q)⁻¹ *ᵥ ((γ • Q) ^ N *ᵥ r)) (some s₀)| ≤ C * γ ^ N := by
      intro N
      have hentry : ∀ u : DiscountedState G.K,
          |((γ • Q) ^ N *ᵥ r) u| ≤ γ ^ N := by
        intro u
        rw [smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (pow_nonneg hγ₀ N)]
        have hQt := isStochasticMatrix_pow_aux hQ N
        have hnonneg : 0 ≤ ((Q ^ N) *ᵥ r) u := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hQt.nonneg u v) ?_
          simp only [r, discountedTurnPayoff_apply]; split_ifs <;> norm_num
        have hle1 : ((Q ^ N) *ᵥ r) u ≤ 1 := by
          simp only [Matrix.mulVec, dotProduct]
          calc
            ∑ v : DiscountedState G.K, (Q ^ N) u v * r v
                ≤ ∑ v : DiscountedState G.K, (Q ^ N) u v * 1 := by
                    refine Finset.sum_le_sum fun v _ ↦
                      mul_le_mul_of_nonneg_left ?_ (hQt.nonneg u v)
                    simp only [r, discountedTurnPayoff_apply]; split_ifs <;> norm_num
            _ = 1 := by simp [hQt.row_sum u]
        rw [abs_of_nonneg hnonneg]
        nlinarith [pow_nonneg hγ₀ N]
      simp only [Matrix.mulVec, dotProduct]
      calc
        |∑ u : DiscountedState G.K, (1 - γ • Q)⁻¹ (some s₀) u * ((γ • Q) ^ N *ᵥ r) u|
            ≤ ∑ u : DiscountedState G.K,
                |(1 - γ • Q)⁻¹ (some s₀) u * ((γ • Q) ^ N *ᵥ r) u| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u : DiscountedState G.K, |(1 - γ • Q)⁻¹ (some s₀) u| * γ ^ N := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hentry u) (abs_nonneg _)
        _ = C * γ ^ N := (Finset.sum_mul _ _ _).symm
    have hupper : Tendsto (fun N : ℕ ↦ C * γ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul C
    have hlower : Tendsto (fun N : ℕ ↦ -(C * γ ^ N)) atTop (𝓝 0) := by
      simpa using hupper.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun N ↦ (abs_le.mp (hbound N)).1) (fun N ↦ (abs_le.mp (hbound N)).2)
  simpa using tendsto_const_nhds.sub hrem_zero

/-- Explicit `tsum` form of `hasSum_discountedPayoff`: for $0 \le \gamma < 1$,
$\widetilde{Q}_n(\mathbf{s}_0, \mathbf{x}) =
\sum_{t=0}^\infty \gamma^t (\widetilde{\Pi}(\mathbf{x})^t q_n)(\mathbf{s}_0)$. -/
theorem discountedPayoff_eq_tsum (G : GameParams) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : StationaryProfile G.K) (n : Fin 3) (s₀ : State G.K) :
    discountedPayoff G γ x n s₀ =
      ∑' t : ℕ,
        γ ^ t *
          ((discountedTransitionMatrix G x ^ t) *ᵥ discountedTurnPayoff G.K n) (some s₀) :=
  (hasSum_discountedPayoff G hγ₀ hγ₁ x n s₀).tsum_eq.symm

end Papers.arxiv_2406_07878
