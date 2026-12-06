module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.BellmanContinuity

/-!
# NCVaR Bellman Fixed-Point Optimality and Algorithm 1 Convergence (Theorem 2)

Formalization of Theorem 2 (`\label{thm:optcd}`, `\eqref{eq:vopti}`) and Algorithm 1 from
Section 4 of Xinyi Ni and Lifeng Lai, *Robust
Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk* (`arXiv:2405.01718v1`):

1. Existence, uniqueness, continuity, and perspective concavity of the bounded fixed point $V^*$ on
   $S \times (0, 1]$ for `normNCVaRBellmanOp` (`exists_fixedPoint_normNCVaRBellmanOp`,
   `unique_fixedPoint_normNCVaRBellmanOp`, `isNCVaRInitValue_fixedPoint_normNCVaRBellmanOp`,
   `concaveOn_mul_fixedPoint_normNCVaRBellmanOp`) and unit-budget `ncvarBellmanOp`
   (`exists_fixedPoint_ncvarBellmanOp_unit`).
2. Geometric convergence rate $O(\gamma^t)$ of Algorithm 1 value iteration
   (`abs_iterate_normNCVaRBellmanOp_sub_fixedPoint_le`,
   `tendsto_iterate_normNCVaRBellmanOp_fixedPoint`,
   `abs_dynamicNormNCVaRFinite_sub_fixedPoint_le`,
   `tendsto_dynamicNormNCVaRFinite_fixedPoint`,
   `abs_dynamicNCVaRFinite_const_one_sub_fixedPoint_le`,
   `tendsto_dynamicNCVaRFinite_const_one_fixedPoint`).
3. Greedy stationary augmented-state policies (`exists_greedyPolicy_normNCVaRBellmanOp`,
   `exists_greedyPolicy_ncvarBellmanOp`) and exact Theorem 2 equality
   `fixedPoint_eq_augDynamicNormNCVaROptVal` over `AugPolicy`.

## Source correspondence

* Section 4: Theorem 2 (`\label{thm:optcd}`, `\eqref{eq:vopti}`) and
  Algorithm 1.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

section FixedPointAndConvergence

private lemma abs_iterate_normNCVaRBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {γ D : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hκ : ∀ x a, 1 ≤ κ x a)
    {V₁ V₂ : S → ℝ → ℝ} (hV : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₁ x y - V₂ x y| ≤ D)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |((normNCVaRBellmanOp P C κ γ)^[t] V₁) x y -
      ((normNCVaRBellmanOp P C κ γ)^[t] V₂) x y| ≤ γ ^ t * D := by
  induction t generalizing x y with
  | zero => simpa using hV x y hy
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact abs_normNCVaRBellmanOp_sub_le P C κ hγ (mul_nonneg (pow_nonneg hγ t) hD)
      hy.1 (fun a ↦ hy.2.trans (hκ x a)) (fun x' y' hy' ↦ ih x' hy')

private lemma iterate_normNCVaRBellmanOp_fixedPoint {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hκ : ∀ x a, 1 ≤ κ x a) {V : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ V x y = V x y)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ((normNCVaRBellmanOp P C κ γ)^[t] V) x y = V x y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h0 := abs_normNCVaRBellmanOp_sub_le P C κ hγ le_rfl
      (V₁ := (normNCVaRBellmanOp P C κ γ)^[t] V) (V₂ := V)
      hy.1 (fun a ↦ hy.2.trans (hκ x a))
      (fun x' y' hy' ↦ by rw [ih x' hy', sub_self, abs_zero])
    rw [mul_zero] at h0; rw [eq_of_abs_sub_nonpos h0, hfp x y hy]

private lemma dist_add_pow_le_of_step_geometric {u : ℕ → ℝ} {γ B : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hstep : ∀ t, |u (t + 1) - u t| ≤ γ ^ t * B)
    (t d : ℕ) :
    |u (t + d) - u t| + γ ^ (t + d) * (B / (1 - γ)) ≤ γ ^ t * (B / (1 - γ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
    have htri : |u (t + (d + 1)) - u t| ≤ |u (t + d) - u t| + |u (t + d + 1) - u (t + d)| := by
      have hsub : u (t + (d + 1)) - u t = (u (t + d) - u t) + (u (t + d + 1) - u (t + d)) := by
        rw [← Nat.add_assoc]; ring
      rw [hsub]; exact abs_add_le _ _
    have hgeom : γ ^ (t + d) * B + γ ^ (t + (d + 1)) * (B / (1 - γ)) =
        γ ^ (t + d) * (B / (1 - γ)) := by
      rw [← Nat.add_assoc, pow_succ]
      calc γ ^ (t + d) * B + γ ^ (t + d) * γ * (B / (1 - γ))
          = γ ^ (t + d) * (B * (1 - γ) + γ * B) / (1 - γ) := by field_simp
        _ = γ ^ (t + d) * (B / (1 - γ)) := by ring
    linarith [hstep (t + d)]

private lemma abs_sub_limUnder_le_of_step_geometric {u : ℕ → ℝ} {γ B : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B)
    (hstep : ∀ t, |u (t + 1) - u t| ≤ γ ^ t * B) (t : ℕ) :
    |u t - limUnder atTop u| ≤ γ ^ t * (B / (1 - γ)) := by
  have hBM_nn : 0 ≤ B / (1 - γ) := div_nonneg hB (sub_pos.mpr hγ₁).le
  have hdist : ∀ k d, |u (k + d) - u k| ≤ γ ^ k * (B / (1 - γ)) := fun k d ↦ by
    linarith [dist_add_pow_le_of_step_geometric hγ₀ hγ₁ hstep k d,
      mul_nonneg (pow_nonneg hγ₀ (k + d)) hBM_nn]
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htend0 : Tendsto (fun k ↦ γ ^ k * (B / (1 - γ))) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (B / (1 - γ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 (ε / 2) (half_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_le : |u m - u N| ≤ γ ^ N * (B / (1 - γ)) := by
      simpa [Nat.add_sub_of_le hm] using hdist N (m - N)
    have hn_le : |u n - u N| ≤ γ ^ N * (B / (1 - γ)) := by
      simpa [Nat.add_sub_of_le hn] using hdist N (n - N)
    rw [Real.dist_eq]
    calc |u m - u n| = |(u m - u N) - (u n - u N)| := by ring_nf
      _ ≤ |u m - u N| + |u n - u N| := abs_sub _ _
      _ ≤ γ ^ N * (B / (1 - γ)) + γ ^ N * (B / (1 - γ)) := add_le_add hm_le hn_le
      _ < ε / 2 + ε / 2 := add_lt_add (hN N le_rfl) (hN N le_rfl)
      _ = ε := add_halves ε
  have htend_shift : Tendsto (fun d ↦ |u t - u (d + t)|) atTop (nhds |u t - limUnder atTop u|) :=
    (tendsto_const_nhds.sub (hcauchy.tendsto_limUnder.comp (tendsto_add_atTop_nat t))).abs
  refine le_of_tendsto htend_shift (Filter.Eventually.of_forall fun d ↦ ?_)
  rw [Nat.add_comm d t, abs_sub_comm]; exact hdist t d

/-- **Theorem 2 (`\label{thm:optcd}`, Existence of a Bounded Fixed Point of
`normNCVaRBellmanOp`)**: for $0 \le \gamma < 1$ and `IsDecisionDependentBudget κ Kmax`, there
exists a function $V^* : S \to \mathbb{R} \to \mathbb{R}$ uniformly bounded on $S \times (0, 1]$
satisfying $\mathrm{normNCVaRBellmanOp}\,P\,C\,\kappa\,\gamma\,V^*\,x\,y = V^*(x, y)$ for all
$x \in S$ and $y \in (0, 1]$ (with $V^*(x, y) = 0$ outside $(0, 1]$). -/
theorem exists_fixedPoint_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax) :
    ∃ Vstar : S → ℝ → ℝ,
      (∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ M) ∧
      (∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y) ∧
      (∀ x : S, ∀ y ∉ Set.Ioc (0 : ℝ) 1, Vstar x y = 0) := by
  classical
  set T : (S → ℝ → ℝ) → (S → ℝ → ℝ) := normNCVaRBellmanOp P C κ γ
  let V₀ : S → ℝ → ℝ := fun _ _ ↦ 0
  set B : ℝ := ∑ x : S, ∑ a : A, |C x a|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC_le_B : ∀ x a, |C x a| ≤ B := fun x a ↦
    (Finset.single_le_sum (f := fun a' : A ↦ |C x a'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun x' : S ↦ ∑ a' : A, |C x' a'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
  have hTV₀_le : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |T V₀ x y - V₀ x y| ≤ B := fun x y hy ↦ by
    have hact : (fun a : A ↦ normNCVaRBellmanActionVal P C κ γ V₀ x y a) = fun a ↦ C x a := by
      ext a; rw [normNCVaRBellmanActionVal_apply]
      have hne : (ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)).Nonempty :=
        (nonempty_ncvarXiSet_iff hy.1 (P x a).isProbDist_toProbDist).mpr
          (hy.2.trans (hκ.one_le x a))
      have himg : ((fun ξ : S → ℝ ↦
          ∑ x' : S, ξ x' * V₀ x' (y * ξ x' / κ x a) * (P x a x').toReal) ''
            ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) = {0} := by
        ext val
        simp only [V₀, mul_zero, zero_mul, Finset.sum_const_zero, Set.mem_image,
          Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; obtain ⟨ξ, hξ⟩ := hne; exact ⟨ξ, hξ, rfl⟩⟩
      rw [himg, csSup_singleton, mul_zero, add_zero]
    dsimp only [T, V₀]; rw [sub_zero, normNCVaRBellmanOp_apply, hact, abs_le]
    refine ⟨Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦
      by linarith [neg_le_abs (C x a), hC_le_B x a], ?_⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (Finset.inf'_le (fun a ↦ C x a) (Finset.mem_univ a₀)).trans
      ((le_abs_self (C x a₀)).trans (hC_le_B x a₀))
  have hstep : ∀ t : ℕ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |(T^[t + 1] V₀) x y - (T^[t] V₀) x y| ≤ γ ^ t * B := fun t x y hy ↦ by
    rw [Function.iterate_succ_apply]
    exact abs_iterate_normNCVaRBellmanOp_sub_le P C hγ₀ hB_nn hκ.one_le hTV₀_le t x hy
  let Vstar : S → ℝ → ℝ := fun x y ↦
    if y ∈ Set.Ioc (0 : ℝ) 1 then limUnder atTop (fun t ↦ (T^[t] V₀) x y) else 0
  have herr : ∀ t : ℕ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |(T^[t] V₀) x y - Vstar x y| ≤ γ ^ t * (B / (1 - γ)) := fun t x y hy ↦ by
    simp only [Vstar, hy, ↓reduceIte]
    exact abs_sub_limUnder_le_of_step_geometric (u := fun k ↦ (T^[k] V₀) x y) hγ₀ hγ₁ hB_nn
      (fun k ↦ hstep k x y hy) t
  have hBM_nn : 0 ≤ B / (1 - γ) := div_nonneg hB_nn (sub_pos.mpr hγ₁).le
  refine ⟨Vstar, ⟨B / (1 - γ), fun x y hy ↦ by simpa [V₀] using herr 0 x y hy⟩,
    fun x y hy ↦ ?_, fun x y hy ↦ by simp only [Vstar, hy, ↓reduceIte]⟩
  apply eq_of_abs_sub_nonpos
  have htend0 : Tendsto (fun t : ℕ ↦ 2 * (B / (1 - γ)) * γ ^ (t + 1)) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.const_mul (2 * (B / (1 - γ)))
  refine ge_of_tendsto htend0 (Filter.Eventually.of_forall fun t ↦ ?_)
  have h1 : |T Vstar x y - (T^[t + 1] V₀) x y| ≤ γ * (γ ^ t * (B / (1 - γ))) := by
    rw [Function.iterate_succ_apply', abs_sub_comm]
    exact abs_normNCVaRBellmanOp_sub_le P C κ hγ₀ (mul_nonneg (pow_nonneg hγ₀ t) hBM_nn)
      hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a)) (fun x' y' hy' ↦ herr t x' y' hy')
  calc |T Vstar x y - Vstar x y|
      = |(T Vstar x y - (T^[t + 1] V₀) x y) + ((T^[t + 1] V₀) x y - Vstar x y)| := by ring_nf
    _ ≤ |T Vstar x y - (T^[t + 1] V₀) x y| + |(T^[t + 1] V₀) x y - Vstar x y| := abs_add_le _ _
    _ ≤ γ * (γ ^ t * (B / (1 - γ))) + γ ^ (t + 1) * (B / (1 - γ)) :=
        add_le_add h1 (herr (t + 1) x y hy)
    _ = 2 * (B / (1 - γ)) * γ ^ (t + 1) := by rw [pow_succ']; ring

/-- **Theorem 2 (`\label{thm:optcd}`, Uniqueness of the Bounded Fixed Point of
`normNCVaRBellmanOp`)**: any two fixed points $V_1, V_2$ of `normNCVaRBellmanOp P C κ γ` on
$S \times (0, 1]$ with bounded difference coincide on $S \times (0, 1]$. -/
theorem unique_fixedPoint_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    {V₁ V₂ : S → ℝ → ℝ}
    (hfp₁ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ V₁ x y = V₁ x y)
    (hfp₂ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ V₂ x y = V₂ x y)
    (hbdd : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₁ x y - V₂ x y| ≤ M)
    {x : S} {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    V₁ x y = V₂ x y := by
  rcases hbdd with ⟨M, hM⟩; apply eq_of_abs_sub_nonpos
  have htend0 : Tendsto (fun t : ℕ ↦ γ ^ t * max M 0) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (max M 0)
  refine ge_of_tendsto htend0 (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [← iterate_normNCVaRBellmanOp_fixedPoint P C hγ₀ hκ.one_le hfp₁ t x hy,
    ← iterate_normNCVaRBellmanOp_fixedPoint P C hγ₀ hκ.one_le hfp₂ t x hy]
  exact abs_iterate_normNCVaRBellmanOp_sub_le P C hγ₀ (le_max_right M 0) hκ.one_le
    (fun x' y' hy' ↦ (hM x' y' hy').trans (le_max_left M 0)) t x hy

/-- **Algorithm 1 (`\label{alg:VI}`, Geometric Error Bound for Value Iteration)**: for any initial
$V_0$ and fixed point $V^*$ of `normNCVaRBellmanOp P C κ γ` on $S \times (0, 1]$ with
$|V_0(x, y) - V^*(x, y)| \le D$ on $S \times (0, 1]$, the $t$-step value-iteration iterate
satisfies $|(\mathbf{T}^t[V_0])(x, y) - V^*(x, y)| \le \gamma^t D$. -/
theorem abs_iterate_normNCVaRBellmanOp_sub_fixedPoint_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ D : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hκ : IsDecisionDependentBudget κ Kmax)
    {V₀ Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hV₀ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₀ x y - Vstar x y| ≤ D)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |((normNCVaRBellmanOp P C κ γ)^[t] V₀) x y - Vstar x y| ≤ γ ^ t * D := by
  rw [← iterate_normNCVaRBellmanOp_fixedPoint P C hγ hκ.one_le hfp t x hy]
  exact abs_iterate_normNCVaRBellmanOp_sub_le P C hγ hD hκ.one_le hV₀ t x hy

/-- **Algorithm 1 (`\label{alg:VI}`, Pointwise Convergence of Value Iteration to $V^*$)**: for
$0 \le \gamma < 1$, the value-iteration sequence `(normNCVaRBellmanOp P C κ γ)^[t] V₀` converges
to the unique bounded fixed point $V^*$ on $S \times (0, 1]$. -/
theorem tendsto_iterate_normNCVaRBellmanOp_fixedPoint {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ D : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hD : 0 ≤ D) (hκ : IsDecisionDependentBudget κ Kmax)
    {V₀ Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hV₀ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₀ x y - Vstar x y| ≤ D)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun t ↦ ((normNCVaRBellmanOp P C κ γ)^[t] V₀) x y) atTop (nhds (Vstar x y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have htend0 : Tendsto (fun t : ℕ ↦ γ ^ t * D) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const D
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 ε hε)
  refine ⟨N, fun t ht ↦ ?_⟩; rw [Real.dist_eq]
  exact (abs_iterate_normNCVaRBellmanOp_sub_fixedPoint_le P C hγ₀ hD hκ hfp hV₀ t x hy).trans_lt
    (hN t ht)

/-- When the budget is identically $1$, `normNCVaRBellmanOp` coincides with `ncvarBellmanOp`. -/
theorem normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) (γ : ℝ) :
    normNCVaRBellmanOp P C (fun _ _ ↦ 1) γ = ncvarBellmanOp P C (fun _ _ ↦ 1) γ := by
  ext V x y; rw [normNCVaRBellmanOp_apply, ncvarBellmanOp_apply]
  congr 1; ext a; rw [normNCVaRBellmanActionVal_apply, ncvarBellmanActionVal_apply]; simp [div_one]

/-- `dynamicNCVaRFinite P C κ γ t` equals the $t$-th iterate of `ncvarBellmanOp P C κ γ` applied to
the zero function. -/
theorem dynamicNCVaRFinite_eq_iterate_ncvarBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (t : ℕ) :
    dynamicNCVaRFinite P C κ γ t = ((ncvarBellmanOp P C κ γ)^[t] (fun _ _ ↦ 0)) := by
  induction t with
  | zero => ext x y; simp
  | succ t ih => ext x y; rw [dynamicNCVaRFinite_succ, Function.iterate_succ_apply', ih]

/-- **Existence of a Bounded Fixed Point of `ncvarBellmanOp` for Unit Budget $\kappa \equiv 1$** on
$S \times (0, 1]$. -/
theorem exists_fixedPoint_ncvarBellmanOp_unit {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ Vstar : S → ℝ → ℝ,
      (∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ M) ∧
      (∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        ncvarBellmanOp P C (fun _ _ ↦ 1) γ Vstar x y = Vstar x y) ∧
      (∀ x : S, ∀ y ∉ Set.Ioc (0 : ℝ) 1, Vstar x y = 0) := by
  have hκ1 : IsDecisionDependentBudget (fun (_ : S) (_ : A) ↦ (1 : ℝ)) 1 :=
    isDecisionDependentBudget_iff.mpr ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  simpa [normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp] using
    exists_fixedPoint_normNCVaRBellmanOp P C hγ₀ hγ₁ hκ1

/-- Geometric error bound for `dynamicNCVaRFinite` with unit budget $\kappa \equiv 1$ against the
fixed point $V^*$. -/
theorem abs_dynamicNCVaRFinite_const_one_sub_fixedPoint_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ncvarBellmanOp P C (fun _ _ ↦ 1) γ Vstar x y = Vstar x y)
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ D)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ t x y - Vstar x y| ≤ γ ^ t * D := by
  have hκ1 : IsDecisionDependentBudget (fun (_ : S) (_ : A) ↦ (1 : ℝ)) 1 :=
    isDecisionDependentBudget_iff.mpr ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  rw [dynamicNCVaRFinite_eq_iterate_ncvarBellmanOp,
    ← normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp]
  refine abs_iterate_normNCVaRBellmanOp_sub_fixedPoint_le P C hγ hD hκ1 ?_ ?_ t x hy
  · intro x' y' hy'; rw [normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp]; exact hfp x' y' hy'
  · intro x' y' hy'; simpa using hVstar x' y' hy'

/-- Pointwise convergence of `dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ t x y` to the fixed point
$V^*(x, y)$ as $t \to \infty$ for $0 \le \gamma < 1$. -/
theorem tendsto_dynamicNCVaRFinite_const_one_fixedPoint {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {γ D : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hD : 0 ≤ D) {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ncvarBellmanOp P C (fun _ _ ↦ 1) γ Vstar x y = Vstar x y)
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ D)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun t ↦ dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ t x y) atTop (nhds (Vstar x y)) := by
  have hκ1 : IsDecisionDependentBudget (fun (_ : S) (_ : A) ↦ (1 : ℝ)) 1 :=
    isDecisionDependentBudget_iff.mpr ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have heq : (fun t ↦ dynamicNCVaRFinite P C (fun _ _ ↦ 1) γ t x y) =
      fun t ↦ ((normNCVaRBellmanOp P C (fun _ _ ↦ 1) γ)^[t] (fun _ _ ↦ 0)) x y := by
    ext t; rw [dynamicNCVaRFinite_eq_iterate_ncvarBellmanOp,
      normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp]
  rw [heq]
  refine tendsto_iterate_normNCVaRBellmanOp_fixedPoint P C hγ₀ hγ₁ hD hκ1 ?_ ?_ x hy
  · intro x' y' hy'; rw [normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp]; exact hfp x' y' hy'
  · intro x' y' hy'; simpa using hVstar x' y' hy'

/-- **Existence of a Greedy Stationary Policy for `normNCVaRBellmanOp`**: for any value function
$V : S \to \mathbb{R} \to \mathbb{R}$ (in particular the optimal fixed point $V^*$), there exists
a stationary augmented-state policy $\pi^* : S \to \mathbb{R} \to A$ attaining the Bellman minimum
at every $(x, y)$. -/
theorem exists_greedyPolicy_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) :
    ∃ π : S → ℝ → A, ∀ x y,
      normNCVaRBellmanActionVal P C κ γ V x y (π x y) =
        normNCVaRBellmanOp P C κ γ V x y := by
  have hex : ∀ x y, ∃ a : A,
      normNCVaRBellmanActionVal P C κ γ V x y a = normNCVaRBellmanOp P C κ γ V x y := fun x y ↦ by
    rw [normNCVaRBellmanOp_apply]
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a' ↦ normNCVaRBellmanActionVal P C κ γ V x y a')
    exact ⟨a, ha.symm⟩
  choose π hπ using hex; exact ⟨π, hπ⟩

/-- **Existence of a Greedy Stationary Policy for `ncvarBellmanOp`**: for any value function
$V : S \to \mathbb{R} \to \mathbb{R}$, there exists a stationary augmented-state policy
$\pi^* : S \to \mathbb{R} \to A$ attaining `ncvarBellmanOp P C κ γ V x y` at every $(x, y)$. -/
theorem exists_greedyPolicy_ncvarBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) :
    ∃ π : S → ℝ → A, ∀ x y,
      ncvarBellmanActionVal P C κ γ V x y (π x y) =
        ncvarBellmanOp P C κ γ V x y := by
  have hex : ∀ x y, ∃ a : A,
      ncvarBellmanActionVal P C κ γ V x y a = ncvarBellmanOp P C κ γ V x y := fun x y ↦ by
    rw [ncvarBellmanOp_apply]
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a' ↦ ncvarBellmanActionVal P C κ γ V x y a')
    exact ⟨a, ha.symm⟩
  choose π hπ using hex; exact ⟨π, hπ⟩

end FixedPointAndConvergence

/-! ### 2. Fixed-Point Regularity, Exact Theorem 2 Equality, and Unit-Budget Comparison -/

section Theorem2AndPolicyComparison

universe u

/-- **Regularity of the Bellman Fixed Point (Assumption 2)**: any uniformly bounded fixed point
$V^*$ of `normNCVaRBellmanOp P C κ γ` on $S \times (0, 1]$ with $0 \le \gamma < 1$ and
`IsDecisionDependentBudget κ Kmax` satisfies `IsNCVaRInitValue 1 Vstar` (bounded, continuous on
$(0, 1]$, and perspective-concave on $[0, 1]$). -/
theorem isNCVaRInitValue_fixedPoint_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hbdd : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ M) :
    IsNCVaRInitValue 1 Vstar := by
  rcases hbdd with ⟨M, hM⟩
  let V₀ : S → ℝ → ℝ := fun _ _ ↦ 0
  let D : ℝ := max M 0
  have hD : 0 ≤ D := le_max_right M 0
  have hV₀_diff : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₀ x y - Vstar x y| ≤ D := fun x y hy ↦ by
    dsimp only [V₀]; rw [zero_sub, abs_neg]; exact (hM x y hy).trans (le_max_left M 0)
  refine isNCVaRInitValue_of_tendsto_uniform
    (V := fun t ↦ (normNCVaRBellmanOp P C κ γ)^[t] V₀) ?_ ⟨M, hM⟩ ?_
  · intro t
    exact isNCVaRInitValue_iterate_normNCVaRBellmanOp P C hγ₀ hκ (isNCVaRInitValue_zero 1) t
  · intro ε hε
    have htend0 : Tendsto (fun t : ℕ ↦ γ ^ t * D) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const D
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 ε hε)
    refine ⟨N, fun t ht x y hy ↦ ?_⟩
    exact (abs_iterate_normNCVaRBellmanOp_sub_fixedPoint_le P C hγ₀ hD hκ hfp hV₀_diff t x hy).trans
      (hN t ht).le

/-- Every uniformly bounded fixed point $V^*$ of `normNCVaRBellmanOp P C κ γ` on $S \times (0, 1]$
has concave perspective $y \mapsto \mathbf{1}_{y \ne 0} y V^*(x, y)$ on $[0, 1]$ for all $x \in S$.
-/
theorem concaveOn_mul_fixedPoint_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hbdd : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ M) (x : S) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun y ↦ if y = 0 then 0 else y * Vstar x y) :=
  (isNCVaRInitValue_fixedPoint_normNCVaRBellmanOp P C hγ₀ hγ₁ hκ hfp hbdd).concaveOn x

/-- `dynamicNormNCVaRFinite P C κ γ t` equals the $t$-th iterate of `normNCVaRBellmanOp P C κ γ`
applied to the zero function. -/
theorem dynamicNormNCVaRFinite_eq_iterate_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (t : ℕ) :
    dynamicNormNCVaRFinite P C κ γ t = ((normNCVaRBellmanOp P C κ γ)^[t] (fun _ _ ↦ 0)) := by
  induction t with
  | zero => ext x y; simp
  | succ t ih => ext x y; rw [dynamicNormNCVaRFinite_succ, Function.iterate_succ_apply', ih]

/-- Geometric error bound for `dynamicNormNCVaRFinite` against any bounded fixed point $V^*$ of
`normNCVaRBellmanOp`. -/
theorem abs_dynamicNormNCVaRFinite_sub_fixedPoint_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ D : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 ≤ D) (hκ : IsDecisionDependentBudget κ Kmax) {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ D)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |dynamicNormNCVaRFinite P C κ γ t x y - Vstar x y| ≤ γ ^ t * D := by
  rw [dynamicNormNCVaRFinite_eq_iterate_normNCVaRFinite_aux P C κ γ t]
  · exact abs_iterate_normNCVaRBellmanOp_sub_fixedPoint_le P C hγ hD hκ hfp
      (fun x' y' hy' ↦ by simpa using hVstar x' y' hy') t x hy
where
  dynamicNormNCVaRFinite_eq_iterate_normNCVaRFinite_aux
      (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (t : ℕ) :
      dynamicNormNCVaRFinite P C κ γ t = ((normNCVaRBellmanOp P C κ γ)^[t] (fun _ _ ↦ 0)) :=
    dynamicNormNCVaRFinite_eq_iterate_normNCVaRBellmanOp P C κ γ t

/-- Pointwise convergence of `dynamicNormNCVaRFinite P C κ γ t x y` to $V^*(x, y)$ as $t \to \infty$
for $0 \le \gamma < 1$. -/
theorem tendsto_dynamicNormNCVaRFinite_fixedPoint {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ D : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hD : 0 ≤ D) (hκ : IsDecisionDependentBudget κ Kmax)
    {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ D)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun t ↦ dynamicNormNCVaRFinite P C κ γ t x y) atTop (nhds (Vstar x y)) := by
  simp_rw [dynamicNormNCVaRFinite_eq_iterate_normNCVaRBellmanOp]
  exact tendsto_iterate_normNCVaRBellmanOp_fixedPoint P C hγ₀ hγ₁ hD hκ hfp
    (fun x' y' hy' ↦ by simpa using hVstar x' y' hy') x hy

private lemma abs_normNCVaRBellmanActionVal_zero_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (a : A) :
    |normNCVaRBellmanActionVal P C κ γ (fun _ _ ↦ 0) x y a| ≤ ∑ x' : S, ∑ a' : A, |C x' a'| := by
  rw [normNCVaRBellmanActionVal_apply]
  have hne : (ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)).Nonempty :=
    (nonempty_ncvarXiSet_iff hy.1 (P x a).isProbDist_toProbDist).mpr
      (hy.2.trans (hκ.one_le x a))
  have himg : ((fun ξ : S → ℝ ↦
      ∑ x' : S, ξ x' * (0 : ℝ) * (P x a x').toReal) ''
        ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) = {0} := by
    ext val
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; obtain ⟨ξ, hξ⟩ := hne; exact ⟨ξ, hξ, rfl⟩⟩
  rw [himg, csSup_singleton, mul_zero, add_zero]
  exact (Finset.single_le_sum (f := fun a' : A ↦ |C x a'|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun x' : S ↦ ∑ a' : A, |C x' a'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))

/-- Uniform bound on finite-horizon policy evaluation `augDynamicNormNCVaRFinite P C κ γ t π x y`
across all augmented-state policies $\pi : \mathrm{AugPolicy}\,S\,A$ and horizons $t \in \mathbb{N}$
when $0 \le \gamma < 1$. -/
theorem abs_augDynamicNormNCVaRFinite_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax) :
    ∀ (t : ℕ) (π : AugPolicy S A) (x : S) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
      |augDynamicNormNCVaRFinite P C κ γ t π x y| ≤
        (∑ x' : S, ∑ a' : A, |C x' a'|) / (1 - γ)
  | 0, _, _, _, _ => by
      simp only [augDynamicNormNCVaRFinite_zero, abs_zero]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (sub_pos.mpr hγ₁).le
  | t + 1, π, x, y, hy => by
      let B : ℝ := ∑ x' : S, ∑ a' : A, |C x' a'|
      let M : ℝ := B / (1 - γ)
      have hM_nn : 0 ≤ M := div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (sub_pos.mpr hγ₁).le
      rw [augDynamicNormNCVaRFinite_succ]
      have hdiff := abs_normNCVaRBellmanActionVal_sub_le
        (V₁ := augDynamicNormNCVaRFinite P C κ γ t (fun s ↦ π (s + 1))) (V₂ := fun _ _ ↦ 0)
        P C κ hγ₀ hM_nn hy.1 (hy.2.trans (hκ.one_le x (π 0 x y)))
        (fun x' y' hy' ↦ by
          rw [sub_zero]; exact abs_augDynamicNormNCVaRFinite_le P C hγ₀ hγ₁ hκ t _ x' hy')
      have h0 : |normNCVaRBellmanActionVal P C κ γ (fun _ _ ↦ 0) x y (π 0 x y)| ≤ B :=
        abs_normNCVaRBellmanActionVal_zero_le (γ := γ) P C hκ x hy (π 0 x y)
      have htri : |normNCVaRBellmanActionVal P C κ γ
            (augDynamicNormNCVaRFinite P C κ γ t (fun s ↦ π (s + 1))) x y (π 0 x y)| ≤
          |normNCVaRBellmanActionVal P C κ γ
            (augDynamicNormNCVaRFinite P C κ γ t (fun s ↦ π (s + 1))) x y (π 0 x y) -
            normNCVaRBellmanActionVal P C κ γ (fun _ _ ↦ 0) x y (π 0 x y)| +
            |normNCVaRBellmanActionVal P C κ γ (fun _ _ ↦ 0) x y (π 0 x y)| := by
        let A₁ := normNCVaRBellmanActionVal P C κ γ
          (augDynamicNormNCVaRFinite P C κ γ t (fun s ↦ π (s + 1))) x y (π 0 x y)
        let A₀ := normNCVaRBellmanActionVal P C κ γ (fun _ _ ↦ 0) x y (π 0 x y)
        calc |A₁| = |(A₁ - A₀) + A₀| := by ring_nf
          _ ≤ |A₁ - A₀| + |A₀| := abs_add_le _ _
      have h1γ : B + γ * M = M := by
        have hne : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
        dsimp only [M]; field_simp; ring
      change |normNCVaRBellmanActionVal P C κ γ
        (augDynamicNormNCVaRFinite P C κ γ t fun s ↦ π (s + 1)) x y (π 0 x y)| ≤ M
      linarith

private lemma abs_augDynamicNormNCVaRFinite_add_sub_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax) :
    ∀ (t d : ℕ) (π : AugPolicy S A) (x : S) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
      |augDynamicNormNCVaRFinite P C κ γ (t + d) π x y -
        augDynamicNormNCVaRFinite P C κ γ t π x y| ≤
        γ ^ t * ((∑ x' : S, ∑ a' : A, |C x' a'|) / (1 - γ))
  | 0, d, π, x, y, hy => by
      simpa using abs_augDynamicNormNCVaRFinite_le P C hγ₀ hγ₁ hκ d π x hy
  | t + 1, d, π, x, y, hy => by
      have hnn : 0 ≤ γ ^ t * ((∑ x' : S, ∑ a' : A, |C x' a'|) / (1 - γ)) :=
        mul_nonneg (pow_nonneg hγ₀ t) (div_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (sub_pos.mpr hγ₁).le)
      rw [show t + 1 + d = (t + d) + 1 by omega, augDynamicNormNCVaRFinite_succ,
        augDynamicNormNCVaRFinite_succ, pow_succ', mul_assoc]
      exact abs_normNCVaRBellmanActionVal_sub_le P C κ hγ₀ hnn hy.1
        (hy.2.trans (hκ.one_le x (π 0 x y)))
        (fun x' y' hy' ↦ abs_augDynamicNormNCVaRFinite_add_sub_le P C hγ₀ hγ₁ hκ t d _ x' hy')

/-- Geometric $O(\gamma^t)$ horizon truncation bound for `augDynamicNormNCVaRFinite` against
`augDynamicNormNCVaRInf`. -/
theorem abs_augDynamicNormNCVaRFinite_sub_lim_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    (t : ℕ) (π : AugPolicy S A) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |augDynamicNormNCVaRFinite P C κ γ t π x y - augDynamicNormNCVaRInf P C κ γ π x y| ≤
      γ ^ t * ((∑ x' : S, ∑ a' : A, |C x' a'|) / (1 - γ)) := by
  let M : ℝ := (∑ x' : S, ∑ a' : A, |C x' a'|) / (1 - γ)
  have hM_nn : 0 ≤ M := div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sub_pos.mpr hγ₁).le
  let u : ℕ → ℝ := fun n ↦ augDynamicNormNCVaRFinite P C κ γ n π x y
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htend0 : Tendsto (fun k : ℕ ↦ γ ^ k * M) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const M
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 (ε / 2) (half_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_le : |u m - u N| ≤ γ ^ N * M := by
      simpa [u, Nat.add_sub_of_le hm] using
        abs_augDynamicNormNCVaRFinite_add_sub_le P C hγ₀ hγ₁ hκ N (m - N) π x hy
    have hn_le : |u n - u N| ≤ γ ^ N * M := by
      simpa [u, Nat.add_sub_of_le hn] using
        abs_augDynamicNormNCVaRFinite_add_sub_le P C hγ₀ hγ₁ hκ N (n - N) π x hy
    rw [Real.dist_eq]
    calc |u m - u n| = |(u m - u N) - (u n - u N)| := by ring_nf
      _ ≤ |u m - u N| + |u n - u N| := abs_sub _ _
      _ ≤ γ ^ N * M + γ ^ N * M := add_le_add hm_le hn_le
      _ < ε / 2 + ε / 2 := add_lt_add (hN N le_rfl) (hN N le_rfl)
      _ = ε := add_halves ε
  rw [augDynamicNormNCVaRInf_apply]
  have htend_shift : Tendsto (fun d : ℕ ↦ |u t - u (d + t)|) atTop
      (nhds |u t - limUnder atTop u|) :=
    (tendsto_const_nhds.sub (hcauchy.tendsto_limUnder.comp (tendsto_add_atTop_nat t))).abs
  refine le_of_tendsto htend_shift (Filter.Eventually.of_forall fun d ↦ ?_)
  rw [Nat.add_comm d t, abs_sub_comm]
  exact abs_augDynamicNormNCVaRFinite_add_sub_le P C hγ₀ hγ₁ hκ t d π x hy

/-- Pointwise convergence of `augDynamicNormNCVaRFinite P C κ γ t π x y` to
`augDynamicNormNCVaRInf P C κ γ π x y` as $t \to \infty$ for $0 \le \gamma < 1$. -/
theorem tendsto_augDynamicNormNCVaRFinite {S A : Type*} [Fintype S] [Finite A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    (π : AugPolicy S A) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun t : ℕ ↦ augDynamicNormNCVaRFinite P C κ γ t π x y)
      atTop (nhds (augDynamicNormNCVaRInf P C κ γ π x y)) := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := (∑ x' : S, ∑ a' : A, |C x' a'|) / (1 - γ)
  have htend0 : Tendsto (fun t : ℕ ↦ γ ^ t * M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const M
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 ε hε)
  refine ⟨N, fun t ht ↦ ?_⟩; rw [Real.dist_eq]
  exact (abs_augDynamicNormNCVaRFinite_sub_lim_le P C hγ₀ hγ₁ hκ t π x hy).trans_lt (hN t ht)

/-- Finite-horizon optimality inequality: for every augmented-state policy $\pi$, horizon $t$,
state $x$, and confidence level $y \in (0, 1]$, `dynamicNormNCVaRFinite P C κ γ t x y` is at most
`augDynamicNormNCVaRFinite P C κ γ t π x y`. -/
theorem dynamicNormNCVaRFinite_le_augDynamicNormNCVaRFinite {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax) :
    ∀ (t : ℕ) (π : AugPolicy S A) (x : S) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
      dynamicNormNCVaRFinite P C κ γ t x y ≤ augDynamicNormNCVaRFinite P C κ γ t π x y
  | 0, _, _, _, _ => by simp
  | t + 1, π, x, y, hy => by
      rw [dynamicNormNCVaRFinite_succ, normNCVaRBellmanOp_apply, augDynamicNormNCVaRFinite_succ]
      refine (Finset.inf'_le (fun a ↦ normNCVaRBellmanActionVal P C κ γ
        (dynamicNormNCVaRFinite P C κ γ t) x y a) (Finset.mem_univ (π 0 x y))).trans ?_
      exact normNCVaRBellmanActionVal_mono P C κ hγ₀ hy.1 (hy.2.trans (hκ.one_le x (π 0 x y)))
        (fun x' y' hy' ↦
          dynamicNormNCVaRFinite_le_augDynamicNormNCVaRFinite P C hγ₀ hγ₁ hκ t _ x' hy')
        ⟨(∑ x' : S, ∑ a' : A, |C x' a'|) / (1 - γ), fun x' y' hy' ↦
          (le_abs_self _).trans (abs_augDynamicNormNCVaRFinite_le P C hγ₀ hγ₁ hκ t _ x' hy')⟩

/-- Geometric convergence of a stationary greedy augmented-state policy
`AugPolicy.ofStationary πstar` to the fixed point $V^*$. -/
theorem abs_augDynamicNormNCVaRFinite_ofStationary_sub_fixedPoint_le {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ D : ℝ}
    (hγ₀ : 0 ≤ γ) (hD : 0 ≤ D) (hκ : IsDecisionDependentBudget κ Kmax) {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ D)
    {πstar : S → ℝ → A}
    (hgreedy : ∀ x y, normNCVaRBellmanActionVal P C κ γ Vstar x y (πstar x y) =
      normNCVaRBellmanOp P C κ γ Vstar x y) :
    ∀ (t : ℕ) (x : S) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
      |augDynamicNormNCVaRFinite P C κ γ t (AugPolicy.ofStationary πstar) x y - Vstar x y| ≤
        γ ^ t * D
  | 0, x, y, hy => by simpa using hVstar x y hy
  | t + 1, x, y, hy => by
      have hshift : (fun s ↦ AugPolicy.ofStationary πstar (s + 1)) =
          AugPolicy.ofStationary πstar := by
        ext s x' y'; simp
      rw [augDynamicNormNCVaRFinite_succ, hshift, AugPolicy.ofStationary_apply,
        ← hfp x y hy, ← hgreedy x y, pow_succ', mul_assoc]
      exact abs_normNCVaRBellmanActionVal_sub_le P C κ hγ₀
        (mul_nonneg (pow_nonneg hγ₀ t) hD) hy.1 (hy.2.trans (hκ.one_le x (πstar x y)))
        (fun x' y' hy' ↦
          abs_augDynamicNormNCVaRFinite_ofStationary_sub_fixedPoint_le P C hγ₀ hD hκ hfp hVstar
            hgreedy t x' hy')

/-- Any greedy stationary policy `πstar` for the fixed point $V^*$ achieves
`augDynamicNormNCVaRInf P C κ γ (AugPolicy.ofStationary πstar) x y = Vstar x y`. -/
theorem augDynamicNormNCVaRInf_ofStationary_eq_fixedPoint {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hbdd : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ M)
    {πstar : S → ℝ → A}
    (hgreedy : ∀ x y, normNCVaRBellmanActionVal P C κ γ Vstar x y (πstar x y) =
      normNCVaRBellmanOp P C κ γ Vstar x y)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    augDynamicNormNCVaRInf P C κ γ (AugPolicy.ofStationary πstar) x y = Vstar x y := by
  rcases hbdd with ⟨M, hM⟩
  let D : ℝ := max M 0
  have hD : 0 ≤ D := le_max_right M 0
  have htend_V : Tendsto (fun t : ℕ ↦
      augDynamicNormNCVaRFinite P C κ γ t (AugPolicy.ofStationary πstar) x y)
      atTop (nhds (Vstar x y)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have htend0 : Tendsto (fun t : ℕ ↦ γ ^ t * D) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const D
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 ε hε)
    refine ⟨N, fun t ht ↦ ?_⟩; rw [Real.dist_eq]
    exact (abs_augDynamicNormNCVaRFinite_ofStationary_sub_fixedPoint_le P C hγ₀ hD hκ hfp
      (fun x' y' hy' ↦ (hM x' y' hy').trans (le_max_left M 0)) hgreedy t x hy).trans_lt
      (hN t ht)
  exact tendsto_nhds_unique
    (tendsto_augDynamicNormNCVaRFinite P C hγ₀ hγ₁ hκ (AugPolicy.ofStationary πstar) x hy)
    htend_V

/-- **Theorem 2 (`\label{thm:optcd}`, Minimum Attainment Over Augmented-State Policies)**: for
$0 \le \gamma < 1$, `IsDecisionDependentBudget κ Kmax`, and any bounded fixed point $V^*$ of
`normNCVaRBellmanOp P C κ γ`, $V^*(x, y)$ is the least element of the range of
`augDynamicNormNCVaRInf P C κ γ π x y` over all `π : AugPolicy S A`, attained by a stationary
augmented-state greedy policy. -/
theorem isLeast_augDynamicNormNCVaRInf_fixedPoint {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hbdd : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ M)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    IsLeast (Set.range fun π : AugPolicy S A ↦ augDynamicNormNCVaRInf P C κ γ π x y)
      (Vstar x y) := by
  obtain ⟨πstar, hgreedy⟩ := exists_greedyPolicy_normNCVaRBellmanOp P C κ γ Vstar
  refine ⟨⟨AugPolicy.ofStationary πstar,
      augDynamicNormNCVaRInf_ofStationary_eq_fixedPoint P C hγ₀ hγ₁ hκ hfp hbdd hgreedy x hy⟩,
    ?_⟩
  rintro _ ⟨π, rfl⟩
  rcases hbdd with ⟨M, hM⟩
  exact le_of_tendsto_of_tendsto'
    (tendsto_dynamicNormNCVaRFinite_fixedPoint P C hγ₀ hγ₁ (le_max_right M 0) hκ hfp
      (fun x' y' hy' ↦ (hM x' y' hy').trans (le_max_left M 0)) x hy)
    (tendsto_augDynamicNormNCVaRFinite P C hγ₀ hγ₁ hκ π x hy)
    fun t ↦ dynamicNormNCVaRFinite_le_augDynamicNormNCVaRFinite P C hγ₀ hγ₁ hκ t π x hy

/-- **Theorem 2 (`\label{thm:optcd}`, `\eqref{eq:vopti}`) Exact Value-Function Equality**:
the bounded fixed point $V^*(x, y)$ of `normNCVaRBellmanOp P C κ γ` equals the optimal
infinite-horizon nested value `augDynamicNormNCVaROptVal P C κ γ x y` for all
$(x, y) \in S \times (0, 1]$. -/
theorem fixedPoint_eq_augDynamicNormNCVaROptVal {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hκ : IsDecisionDependentBudget κ Kmax)
    {Vstar : S → ℝ → ℝ}
    (hfp : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, normNCVaRBellmanOp P C κ γ Vstar x y = Vstar x y)
    (hbdd : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |Vstar x y| ≤ M)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Vstar x y = augDynamicNormNCVaROptVal P C κ γ x y := by
  rw [augDynamicNormNCVaROptVal_apply]
  exact (isLeast_augDynamicNormNCVaRInf_fixedPoint P C hγ₀ hγ₁ hκ hfp hbdd x hy).csInf_eq.symm

end Theorem2AndPolicyComparison

end Papers.arxiv_2405_01718
