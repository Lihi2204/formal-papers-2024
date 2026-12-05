module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.InterpProperties

/-!
# Algorithm 2 Convergence, Mesh Approximation Error, and Section 5 Geometric Grid

Formalization of Algorithm 2 (`\label{alg:VI_lI}`: $\mathrm{NCVaR}$ Value Iteration with Linear
Interpolation), one-step mesh approximation bounds against $\mathbf{T}$, and the Section 5
geometric confidence-level grid from Xinyi Ni and Lifeng Lai, *Robust
Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk* (`arXiv:2405.01718v1`):

1. **Algorithm 2 fixed point, convergence, and greedy policy**:
   existence (`exists_fixedPoint_normInterpNCVaRBellmanOp`), uniqueness
   (`unique_fixedPoint_normInterpNCVaRBellmanOp`), geometric error decay $\gamma^t D$
   (`abs_iterate_normInterpNCVaRBellmanOp_sub_fixedPoint_le`), iterate convergence
   (`tendsto_iterate_normInterpNCVaRBellmanOp_fixedPoint`), and greedy policy extraction
   (`exists_greedyPolicy_normInterpNCVaRBellmanOp`) for state-dependent grids
   `G : ∀ x', SortedGrid (N x') 1`.
2. **One-step, fixed-point, and $t$-step interpolation error bounds**: explicit
   $O((\max_{x'} (G\,x').\mathrm{mesh}) / y)$ one-step bounds between $\mathbf{T}_{\mathcal{I}}[V]$
   and $\mathbf{T}[V]$ (`abs_interpNCVaRBellmanActionVal_sub_ncvarBellmanActionVal_le`,
   `abs_interpNCVaRBellmanOp_sub_ncvarBellmanOp_le`,
   `abs_normInterpNCVaRBellmanActionVal_sub_normNCVaRBellmanActionVal_le`,
   `abs_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le`), fixed-point comparison bounds
   (`abs_fixedPoint_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le` under $\gamma K_{\max} < 1$,
   and unconditional `abs_fixedPoint_normInterpNCVaRBellmanOp_sub_grid_le` /
   `abs_fixedPoint_normInterpNCVaRBellmanOp_sub_le_of_lt_one` for $\gamma < 1$), and combined
   $t$-step error bounds (`abs_iterate_normInterpNCVaRBellmanOp_sub_exact_fixedPoint_le`,
   `abs_iterate_normInterpNCVaRBellmanOp_sub_exact_fixedPoint_le_of_lt_one`).
3. **Section 5 geometric grid and joint Algorithm 2 witnesses**:
   the $21$-point geometric grid `section5GeometricGrid` with multiplicative stepping rule
   $y_{i+1} = \theta y_i$ (`section5GeometricGrid_step`), joint Section 5 witness
   (`exists_section5_algorithm2_witness`), and non-constant $N(x)$ witness
   (`exists_stateDependent_normInterpNCVaRBellmanOp_witness`).

## Source correspondence

* Section 4: Algorithm 2 (`\label{alg:VI_lI}`, `\eqref{eq:IEBO}`) with
  state-dependent confidence grids $Y(x)$ of size $N(x)$.
* Section 5: $21$-point geometric confidence grid $y_{i+1} = \theta y_i$.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

/-! ### 1. Algorithm 2 Fixed Point, Geometric Convergence, and Mesh Approximation Error -/

section Algorithm2ConvergenceAndError

private noncomputable def gridNodeDist {S : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x : S, SortedGrid (N x) 1) (V₁ V₂ : S → ℝ → ℝ) : ℝ :=
  ((Finset.univ : Finset (Σ x : S, Fin (N x + 1))).sup
    (fun p : Σ x : S, Fin (N x + 1) ↦
      (⟨|V₁ p.1 ((G p.1).pt p.2.succ) - V₂ p.1 ((G p.1).pt p.2.succ)|,
        abs_nonneg _⟩ : ℝ≥0))).1

private lemma gridNodeDist_nonneg {S : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x : S, SortedGrid (N x) 1) (V₁ V₂ : S → ℝ → ℝ) :
    0 ≤ gridNodeDist G V₁ V₂ :=
  ((Finset.univ : Finset (Σ x : S, Fin (N x + 1))).sup
    (fun p : Σ x : S, Fin (N x + 1) ↦
      (⟨|V₁ p.1 ((G p.1).pt p.2.succ) - V₂ p.1 ((G p.1).pt p.2.succ)|,
        abs_nonneg _⟩ : ℝ≥0))).2

private lemma le_gridNodeDist {S : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x : S, SortedGrid (N x) 1) (V₁ V₂ : S → ℝ → ℝ) (x' : S) (i : Fin (N x' + 1)) :
    |V₁ x' ((G x').pt i.succ) - V₂ x' ((G x').pt i.succ)| ≤ gridNodeDist G V₁ V₂ := by
  let f : (Σ x : S, Fin (N x + 1)) → ℝ≥0 := fun p ↦
    ⟨|V₁ p.1 ((G p.1).pt p.2.succ) - V₂ p.1 ((G p.1).pt p.2.succ)|, abs_nonneg _⟩
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ ⟨x', i⟩))

private lemma gridNodeDist_le {S : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x : S, SortedGrid (N x) 1) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hV : ∀ x' : S, ∀ i : Fin (N x' + 1),
      |V₁ x' ((G x').pt i.succ) - V₂ x' ((G x').pt i.succ)| ≤ D) :
    gridNodeDist G V₁ V₂ ≤ D := by
  let Dnn : ℝ≥0 := ⟨D, hD⟩
  let f : (Σ x : S, Fin (N x + 1)) → ℝ≥0 := fun p ↦
    ⟨|V₁ p.1 ((G p.1).pt p.2.succ) - V₂ p.1 ((G p.1).pt p.2.succ)|, abs_nonneg _⟩
  have hle : (Finset.univ : Finset (Σ x : S, Fin (N x + 1))).sup f ≤ Dnn :=
    Finset.sup_le fun p _ ↦ NNReal.coe_le_coe.mp (hV p.1 p.2)
  exact NNReal.coe_le_coe.mpr hle

private lemma abs_iterate_succ_normInterpNCVaRBellmanOp_sub_le {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] {N : S → ℕ} (G : ∀ x : S, SortedGrid (N x) 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ : ℝ} (hγ : 0 ≤ γ) (V₁ V₂ : S → ℝ → ℝ)
    (t : ℕ) :
    ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |(normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₁ x y -
        (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₂ x y| ≤
        γ ^ (t + 1) * gridNodeDist G V₁ V₂ := by
  induction t with
  | zero =>
    intro x y hy
    simp only [zero_add, Function.iterate_one, pow_one]
    exact abs_normInterpNCVaRBellmanOp_sub_le_of_grid G P C κ hγ
      (le_gridNodeDist G V₁ V₂) x hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a))
  | succ t ih =>
    intro x y hy
    have h1 : (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1 + 1] V₁ =
        normInterpNCVaRBellmanOp G P C κ γ
          ((normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₁) :=
      Function.iterate_succ_apply' (normInterpNCVaRBellmanOp G P C κ γ) (t + 1) V₁
    have h2 : (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1 + 1] V₂ =
        normInterpNCVaRBellmanOp G P C κ γ
          ((normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₂) :=
      Function.iterate_succ_apply' (normInterpNCVaRBellmanOp G P C κ γ) (t + 1) V₂
    rw [h1, h2, pow_succ', mul_assoc]
    exact abs_normInterpNCVaRBellmanOp_sub_le G P C κ hγ ih x hy.1
      (fun a ↦ hy.2.trans (hκ.one_le x a))

/-- **Existence of a fixed point for Algorithm 2 (`normInterpNCVaRBellmanOp`)** on
$S \times (0, 1]$ when $0 \le \gamma < 1$ and $\kappa$ satisfies `IsDecisionDependentBudget`, for
any family of state-dependent confidence grids `G : ∀ x, SortedGrid (N x) 1`. -/
theorem exists_fixedPoint_normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} (G : ∀ x : S, SortedGrid (N x) 1) (P : S → A → PMF S)
    (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ} (hκ : IsDecisionDependentBudget κ Kmax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ Vstar : S → ℝ → ℝ,
      ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        normInterpNCVaRBellmanOp G P C κ γ Vstar x y = Vstar x y := by
  let V₀ : S → ℝ → ℝ := fun _ _ ↦ 0
  let D₀ : ℝ := gridNodeDist G V₀ (normInterpNCVaRBellmanOp G P C κ γ V₀)
  have hstep : ∀ (x : S), ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ t : ℕ,
      dist ((normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀ x y)
        ((normInterpNCVaRBellmanOp G P C κ γ)^[t + 1 + 1] V₀ x y) ≤ (γ * D₀) * γ ^ t := by
    intro x y hy t
    have hiter : (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1 + 1] V₀ =
        (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1]
          (normInterpNCVaRBellmanOp G P C κ γ V₀) :=
      Function.iterate_succ_apply (normInterpNCVaRBellmanOp G P C κ γ) (t + 1) V₀
    rw [Real.dist_eq, hiter]
    have hbd := abs_iterate_succ_normInterpNCVaRBellmanOp_sub_le G P C hκ hγ₀ V₀
      (normInterpNCVaRBellmanOp G P C κ γ V₀) t x y hy
    rwa [pow_succ', mul_assoc, mul_comm (γ ^ t) D₀, ← mul_assoc] at hbd
  have hcauchy : ∀ (x : S), ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      CauchySeq (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀ x y) :=
    fun x y hy ↦ cauchySeq_of_le_geometric γ (γ * D₀) hγ₁ (hstep x y hy)
  let Vstar : S → ℝ → ℝ := fun x y ↦
    limUnder atTop (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀ x y)
  have htend : ∀ (x : S), ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀ x y)
        atTop (nhds (Vstar x y)) :=
    fun x y hy ↦ (hcauchy x y hy).tendsto_limUnder
  have hdist_lim : ∀ (t : ℕ) (x : S), ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |(normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀ x y - Vstar x y| ≤
        (γ * D₀) * γ ^ t / (1 - γ) := by
    intro t x y hy
    rw [← Real.dist_eq]
    exact dist_le_of_le_geometric_of_tendsto γ (γ * D₀) hγ₁ (hstep x y hy) (htend x y hy) t
  refine ⟨Vstar, fun x y hy ↦ ?_⟩
  have htend_T : Tendsto (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1 + 1] V₀ x y)
      atTop (nhds (normInterpNCVaRBellmanOp G P C κ γ Vstar x y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_)
      (by
        have hgeom : Tendsto (fun t : ℕ ↦ γ * ((γ * D₀) * γ ^ t / (1 - γ))) atTop
            (nhds (γ * ((γ * D₀) * 0 / (1 - γ)))) :=
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul (γ * D₀) |>.div_const
            (1 - γ)).const_mul γ
        simpa using hgeom)
    have hiter : (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1 + 1] V₀ =
        normInterpNCVaRBellmanOp G P C κ γ
          ((normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀) :=
      Function.iterate_succ_apply' (normInterpNCVaRBellmanOp G P C κ γ) (t + 1) V₀
    rw [Real.norm_eq_abs, hiter]
    exact abs_normInterpNCVaRBellmanOp_sub_le G P C κ hγ₀ (hdist_lim t) x hy.1
      (fun a ↦ hy.2.trans (hκ.one_le x a))
  have htend_shift : Tendsto (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1 + 1] V₀ x y)
      atTop (nhds (Vstar x y)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (htend x y hy)
  exact tendsto_nhds_unique htend_T htend_shift

/-- **Uniqueness of the fixed point for Algorithm 2 (`normInterpNCVaRBellmanOp`)** on
$S \times (0, 1]$ when $0 \le \gamma < 1$ and $\kappa$ satisfies `IsDecisionDependentBudget`. -/
theorem unique_fixedPoint_normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} (G : ∀ x : S, SortedGrid (N x) 1) (P : S → A → PMF S)
    (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ} (hκ : IsDecisionDependentBudget κ Kmax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {V₁ V₂ : S → ℝ → ℝ}
    (hV₁ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ V₁ x y = V₁ x y)
    (hV₂ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ V₂ x y = V₂ x y) :
    ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, V₁ x y = V₂ x y := by
  have hpoint : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |V₁ x y - V₂ x y| ≤ γ * gridNodeDist G V₁ V₂ := fun x y hy ↦ by
    rw [← hV₁ x y hy, ← hV₂ x y hy]
    exact abs_normInterpNCVaRBellmanOp_sub_le_of_grid G P C κ hγ₀
      (le_gridNodeDist G V₁ V₂) x hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a))
  have hgrid : gridNodeDist G V₁ V₂ ≤ γ * gridNodeDist G V₁ V₂ :=
    gridNodeDist_le G (mul_nonneg hγ₀ (gridNodeDist_nonneg G V₁ V₂)) fun x' i ↦
      hpoint x' ((G x').pt i.succ)
        ⟨(G x').pos_of_ne_zero (Fin.succ_ne_zero i), (G x').pt_le i.succ⟩
  have hD0 : gridNodeDist G V₁ V₂ = 0 := by
    by_contra hne
    have hpos : 0 < gridNodeDist G V₁ V₂ :=
      lt_of_le_of_ne (gridNodeDist_nonneg G V₁ V₂) (Ne.symm hne)
    have hlt : γ * gridNodeDist G V₁ V₂ < 1 * gridNodeDist G V₁ V₂ :=
      mul_lt_mul_of_pos_right hγ₁ hpos
    linarith
  intro x y hy
  have h0 : |V₁ x y - V₂ x y| ≤ 0 := by simpa [hD0] using hpoint x y hy
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **Geometric convergence bound $\gamma^t D$ for Algorithm 2 iterates
(`normInterpNCVaRBellmanOp`)**: if $V^*$ is a fixed point on $S \times (0, 1]$ and
$|V_0(x, y) - V^*(x, y)| \le D$ on $S \times (0, 1]$, then
$|(\mathbf{T}_{\mathcal{I}})^t[V_0](x, y) - V^*(x, y)| \le \gamma^t D$ for all $t \in \mathbb{N}$
and $(x, y) \in S \times (0, 1]$. -/
theorem abs_iterate_normInterpNCVaRBellmanOp_sub_fixedPoint_le {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] {N : S → ℕ} (G : ∀ x : S, SortedGrid (N x) 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {V₀ Vstar : S → ℝ → ℝ} {D : ℝ}
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ Vstar x y = Vstar x y)
    (hV₀ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₀ x y - Vstar x y| ≤ D)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - Vstar x y| ≤ γ ^ t * D := by
  induction t generalizing x y with
  | zero => simpa using hV₀ x y hy
  | succ t ih =>
    have hiter : (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀ =
        normInterpNCVaRBellmanOp G P C κ γ ((normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀) :=
      Function.iterate_succ_apply' (normInterpNCVaRBellmanOp G P C κ γ) t V₀
    rw [hiter, ← hVstar x y hy, pow_succ', mul_assoc]
    exact abs_normInterpNCVaRBellmanOp_sub_le G P C κ hγ₀ (fun x' y' hy' ↦ ih x' hy')
      x hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a))

/-- **Pointwise convergence of Algorithm 2 value-iteration iterates to the fixed point $V^*$** on
$S \times (0, 1]$ for any initial value function $V_0$ when $0 \le \gamma < 1$. -/
theorem tendsto_iterate_normInterpNCVaRBellmanOp_fixedPoint {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] {N : S → ℕ} (G : ∀ x : S, SortedGrid (N x) 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Vstar : S → ℝ → ℝ}
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ Vstar x y = Vstar x y)
    (V₀ : S → ℝ → ℝ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y)
      atTop (nhds (Vstar x y)) := by
  have hiter_star : ∀ (t : ℕ) (x' : S), ∀ y' ∈ Set.Ioc (0 : ℝ) 1,
      (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] Vstar x' y' = Vstar x' y' := by
    intro t
    induction t with
    | zero => intro x' y' hy'; exact hVstar x' y' hy'
    | succ t ih =>
      intro x' y' hy'
      rw [Function.iterate_succ_apply' (normInterpNCVaRBellmanOp G P C κ γ) (t + 1) Vstar]
      have hbd := abs_normInterpNCVaRBellmanOp_sub_le G P C κ hγ₀
        (V₁ := (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] Vstar) (V₂ := Vstar) (D := 0)
        (fun x'' y'' hy'' ↦ by rw [ih x'' y'' hy'', sub_self, abs_zero]) x' hy'.1
        (fun a ↦ hy'.2.trans (hκ.one_le x' a))
      rw [mul_zero] at hbd
      rw [sub_eq_zero.mp (abs_nonpos_iff.mp hbd), hVstar x' y' hy']
  have hsucc : Tendsto (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ γ)^[t + 1] V₀ x y)
      atTop (nhds (Vstar x y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_)
      (by
        have hlim : Tendsto (fun t : ℕ ↦ (γ * gridNodeDist G V₀ Vstar) * γ ^ t)
            atTop (nhds ((γ * gridNodeDist G V₀ Vstar) * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul (γ * gridNodeDist G V₀ Vstar)
        simpa using hlim)
    rw [Real.norm_eq_abs, ← hiter_star t x y hy]
    have hbd := abs_iterate_succ_normInterpNCVaRBellmanOp_sub_le G P C hκ hγ₀ V₀ Vstar t x y hy
    exact hbd.trans_eq (by rw [pow_succ']; ring)
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- **Greedy policy extraction for Algorithm 2 (`normInterpNCVaRBellmanOp`)**: given the fixed
point $V^*$, there exists a greedy action selection $\pi^* : S \to \mathbb{R} \to A$ attaining the
minimum in `normInterpNCVaRBellmanOp G P C κ γ Vstar x y` at every $(x, y) \in S \times (0, 1]$. -/
theorem exists_greedyPolicy_normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} (G : ∀ x : S, SortedGrid (N x) 1) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) {Vstar : S → ℝ → ℝ}
    (hVstar : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ Vstar x y = Vstar x y) :
    ∃ πstar : S → ℝ → A,
      ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        normInterpNCVaRBellmanActionVal G P C κ γ Vstar x y (πstar x y) = Vstar x y ∧
          ∀ a : A, Vstar x y ≤ normInterpNCVaRBellmanActionVal G P C κ γ Vstar x y a := by
  have hex : ∀ (x : S) (y : ℝ), ∃ a : A,
      normInterpNCVaRBellmanOp G P C κ γ Vstar x y =
        normInterpNCVaRBellmanActionVal G P C κ γ Vstar x y a := fun x y ↦ by
    rw [normInterpNCVaRBellmanOp_apply]
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a ↦ normInterpNCVaRBellmanActionVal G P C κ γ Vstar x y a)
    exact ⟨a, ha⟩
  choose πstar hπstar using hex
  refine ⟨πstar, fun x y hy ↦ ⟨?_, fun a ↦ ?_⟩⟩
  · rw [← hπstar x y, hVstar x y hy]
  · rw [← hVstar x y hy, normInterpNCVaRBellmanOp_apply]
    exact Finset.inf'_le (fun a' ↦ normInterpNCVaRBellmanActionVal G P C κ γ Vstar x y a')
      (Finset.mem_univ a)

/-- **One-step interpolation error bound between `interpNCVaRBellmanActionVal` and
`ncvarBellmanActionVal`**: if $0 \le \gamma$, $0 \le L$, $0 < y \le \kappa(x, a) \le B$, and the
perspective slice $u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is $L$-Lipschitz on $[0, B]$ for every
$x' \in S$, then
$|\mathrm{interpNCVaRBellmanActionVal}\,V - \mathrm{ncvarBellmanActionVal}\,V| \le
\frac{2 \gamma L \cdot \max_{x'} (G\,x').\mathrm{mesh}}{y}$. -/
theorem abs_interpNCVaRBellmanActionVal_sub_ncvarBellmanActionVal_le {S A : Type*} [Fintype S]
    [Nonempty S] {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) {γ L : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) {V : S → ℝ → ℝ}
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc 0 B, ∀ u₂ ∈ Set.Icc 0 B,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) (hκB : κ x a ≤ B) :
    |interpNCVaRBellmanActionVal G P C κ γ V x y a -
      ncvarBellmanActionVal P C κ γ V x y a| ≤
      2 * γ * L * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y := by
  let maxMesh : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh
  rw [interpNCVaRBellmanActionVal_apply, ncvarBellmanActionVal_apply,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ]
  have hrhs : 2 * γ * L * maxMesh / y = γ * (2 * L * maxMesh / y) := by ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  set p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  set s := ncvarXiSet y (κ x a) p
  have hs : s.Nonempty := (nonempty_ncvarXiSet_iff hy hp).mpr hyκ
  set f : (S → ℝ) → ℝ := fun ξ ↦
    ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x'
  set g : (S → ℝ) → ℝ := fun ξ ↦
    ∑ x' : S, ξ x' * V x' (y * ξ x') * p x'
  have hfg : ∀ ξ ∈ s, |f ξ - g ξ| ≤ 2 * L * maxMesh / y := fun ξ hξ ↦ by
    have hξ' := mem_ncvarXiSet_iff.mp hξ
    dsimp only [f, g]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ x' : S,
        |(ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x' -
          ξ x' * V x' (y * ξ x') * p x'| ≤ (2 * L * maxMesh / y) * p x' := fun x' ↦ by
      have hu : y * ξ x' ∈ Set.Icc 0 B :=
        ⟨mul_nonneg hy.le (hξ'.1 x').1,
          ((mul_le_mul_of_nonneg_left (hξ'.1 x').2 hy.le).trans_eq
            (mul_div_cancel₀ (κ x a) hy.ne')).trans hκB⟩
      have hpersp : ξ x' * V x' (y * ξ x') =
          (if y * ξ x' = 0 then 0 else (y * ξ x') * V x' (y * ξ x')) / y := by
        by_cases h0 : y * ξ x' = 0
        · have hξ0 : ξ x' = 0 := (mul_eq_zero.mp h0).resolve_left hy.ne'
          simp [hξ0]
        · simp only [h0, ↓reduceIte]
          rw [mul_assoc, mul_div_cancel_left₀ _ hy.ne']
      rw [hpersp, ← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos hy,
        abs_of_nonneg (hp.nonneg x')]
      have hmesh : (G x').mesh ≤ maxMesh :=
        Finset.le_sup' (fun x'' ↦ (G x'').mesh) (Finset.mem_univ x')
      have hslice := (abs_ncvarInterpSlice_sub_self_le (G x') hL (hLip x') hu).trans
        (mul_le_mul_of_nonneg_left hmesh (mul_nonneg zero_le_two hL))
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hslice hy.le)
        (hp.nonneg x')
    calc ∑ x' : S,
          |(ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x' -
            ξ x' * V x' (y * ξ x') * p x'|
        ≤ ∑ x' : S, (2 * L * maxMesh / y) * p x' := Finset.sum_le_sum fun x' _ ↦ hterm x'
      _ = (2 * L * maxMesh / y) * ∑ x' : S, p x' := by rw [← Finset.mul_sum]
      _ = 2 * L * maxMesh / y := by rw [hp.sum_eq_one, mul_one]
  have hbdd_f : BddAbove (f '' s) := bddAbove_interpNCVaRBellman_image G V y (κ x a) p
  obtain ⟨M_f, hM_f⟩ := hbdd_f
  have hbdd_g : BddAbove (g '' s) := by
    refine ⟨M_f + 2 * L * maxMesh / y, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have h1 : g ξ ≤ f ξ + 2 * L * maxMesh / y := by
      linarith [(abs_sub_le_iff.mp (hfg ξ hξ)).2]
    exact h1.trans (add_le_add (hM_f ⟨ξ, hξ, rfl⟩) le_rfl)
  exact abs_sSup_image_sub_le hs ⟨M_f, hM_f⟩ hbdd_g hfg

/-- **One-step interpolation error bound between $\mathbf{T}_{\mathcal{I}}[V]$
(`interpNCVaRBellmanOp`) and $\mathbf{T}[V]$ (`ncvarBellmanOp`)**: if $0 \le \gamma$, $0 \le L$,
$0 < y$, $\forall a, y \le \kappa(x, a) \le B$, and the perspective slice
$u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is $L$-Lipschitz on $[0, B]$ for every $x' \in S$, then
$|\mathbf{T}_{\mathcal{I}}[V](x, y) - \mathbf{T}[V](x, y)| \le
\frac{2 \gamma L \cdot \max_{x'} (G\,x').\mathrm{mesh}}{y}$. -/
theorem abs_interpNCVaRBellmanOp_sub_ncvarBellmanOp_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B)
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ L : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    {V : S → ℝ → ℝ}
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc 0 B, ∀ u₂ ∈ Set.Icc 0 B,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (x : S) {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) (hκB : ∀ a, κ x a ≤ B) :
    |interpNCVaRBellmanOp G P C κ γ V x y - ncvarBellmanOp P C κ γ V x y| ≤
      2 * γ * L * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y := by
  rw [interpNCVaRBellmanOp_apply, ncvarBellmanOp_apply]
  exact abs_finset_inf'_sub_le Finset.univ_nonempty fun a _ ↦
    abs_interpNCVaRBellmanActionVal_sub_ncvarBellmanActionVal_le G P C κ hγ hL hLip x hy a
      (hyκ a) (hκB a)

/-- **One-step interpolation error bound between `normInterpNCVaRBellmanActionVal` and
`normNCVaRBellmanActionVal`** on a state-dependent unit grid family
`G : ∀ x', SortedGrid (N x') 1`. -/
theorem abs_normInterpNCVaRBellmanActionVal_sub_normNCVaRBellmanActionVal_le {S A : Type*}
    [Fintype S] [Nonempty S] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ L : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    {V : S → ℝ → ℝ}
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) :
    |normInterpNCVaRBellmanActionVal G P C κ γ V x y a -
      normNCVaRBellmanActionVal P C κ γ V x y a| ≤
      2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y := by
  let maxMesh : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh
  have hmesh_nn : 0 ≤ maxMesh :=
    (G x).mesh_nonneg.trans (Finset.le_sup' (fun x' ↦ (G x').mesh) (Finset.mem_univ x))
  have hκ_pos : 0 < κ x a := hκ.pos x a
  rw [normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal,
    normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal]
  have hbd := abs_interpNCVaRBellmanActionVal_sub_ncvarBellmanActionVal_le G P C (fun _ _ ↦ 1)
    hγ hL hLip x (div_pos hy hκ_pos) a ((div_le_one hκ_pos).mpr hyκ) le_rfl
  refine hbd.trans ?_
  rw [div_div_eq_mul_div]
  have hnum : 2 * γ * L * maxMesh * κ x a ≤ 2 * γ * L * Kmax * maxMesh := by
    calc 2 * γ * L * maxMesh * κ x a
        = (2 * γ * L * maxMesh) * κ x a := by ring
      _ ≤ (2 * γ * L * maxMesh) * Kmax :=
          mul_le_mul_of_nonneg_left (hκ.le_max x a)
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hγ) hL) hmesh_nn)
      _ = 2 * γ * L * Kmax * maxMesh := by ring
  exact div_le_div_of_nonneg_right hnum hy.le

/-- **One-step interpolation error bound between `normInterpNCVaRBellmanOp` and
`normNCVaRBellmanOp`** on a state-dependent unit grid family `G : ∀ x', SortedGrid (N x') 1`:
under `IsDecisionDependentBudget κ Kmax` and $L$-Lipschitz perspective slices on $[0, 1]$,
$|\mathrm{normInterpNCVaRBellmanOp}\,V(x, y) - \mathrm{normNCVaRBellmanOp}\,V(x, y)| \le
\frac{2 \gamma L K_{\max} \cdot \max_{x'} (G\,x').\mathrm{mesh}}{y}$. -/
theorem abs_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ L : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    {V : S → ℝ → ℝ}
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (x : S) {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) :
    |normInterpNCVaRBellmanOp G P C κ γ V x y - normNCVaRBellmanOp P C κ γ V x y| ≤
      2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y := by
  rw [normInterpNCVaRBellmanOp_apply, normNCVaRBellmanOp_apply]
  exact abs_finset_inf'_sub_le Finset.univ_nonempty fun a _ ↦
    abs_normInterpNCVaRBellmanActionVal_sub_normNCVaRBellmanActionVal_le G P C hκ hγ hL hLip
      x hy a (hyκ a)

private lemma abs_normInterpNCVaRBellmanOp_sub_le_weighted_grid {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {W : ℝ}
    (hW0 : 0 ≤ W)
    (hV : ∀ x' : S, ∀ i : Fin (N x' + 1),
      (G x').pt i.succ * |V₁ x' ((G x').pt i.succ) - V₂ x' ((G x').pt i.succ)| ≤ W)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |normInterpNCVaRBellmanOp G P C κ γ V₁ x y -
      normInterpNCVaRBellmanOp G P C κ γ V₂ x y| ≤ γ * Kmax * W / y := by
  have hslice : ∀ (x' : S) (u : ℝ),
      |ncvarInterpSlice (G x') V₁ x' u - ncvarInterpSlice (G x') V₂ x' u| ≤ W := fun x' u ↦ by
    let f₁ : ℝ → ℝ := fun z ↦ if z = 0 then 0 else z * V₁ x' z
    let f₂ : ℝ → ℝ := fun z ↦ if z = 0 then 0 else z * V₂ x' z
    rw [ncvarInterpSlice_apply, ncvarInterpSlice_apply, ← piecewiseLinearInterp_sub]
    refine (abs_piecewiseLinearInterp_le_sup (G x') (f₁ - f₂) u).trans ?_
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    cases k using Fin.cases with
    | zero => simp [f₁, f₂, (G x').pt_zero, hW0]
    | succ i =>
      have hpos : 0 < (G x').pt i.succ := (G x').pos_of_ne_zero (Fin.succ_ne_zero i)
      dsimp only [Pi.sub_apply, f₁, f₂]
      simp only [hpos.ne', ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_of_pos hpos]
      exact hV x' i
  have hact : ∀ a : A,
      |normInterpNCVaRBellmanActionVal G P C κ γ V₁ x y a -
        normInterpNCVaRBellmanActionVal G P C κ γ V₂ x y a| ≤ γ * Kmax * W / y := fun a ↦ by
    have hκ_pos : 0 < κ x a := hκ.pos x a
    let z : ℝ := y / κ x a
    have hz_pos : 0 < z := div_pos hy.1 hκ_pos
    have hz_le : z ≤ 1 := (div_le_one hκ_pos).mpr (hy.2.trans (hκ.one_le x a))
    let p : S → ℝ := fun x' ↦ (P x a x').toReal
    have hp : IsProbDist p := (P x a).isProbDist_toProbDist
    rw [normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal,
      normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal,
      interpNCVaRBellmanActionVal_apply, interpNCVaRBellmanActionVal_apply,
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ,
      show γ * Kmax * W / y = γ * (Kmax * W / y) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hγ
    refine abs_sSup_image_sub_le ((nonempty_ncvarXiSet_iff hz_pos hp).mpr hz_le)
      (bddAbove_interpNCVaRBellman_image G V₁ z 1 p)
      (bddAbove_interpNCVaRBellman_image G V₂ z 1 p) fun ξ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x' : S,
          |(ncvarInterpSlice (G x') V₁ x' (z * ξ x') / z) * p x' -
            (ncvarInterpSlice (G x') V₂ x' (z * ξ x') / z) * p x'|
        ≤ ∑ x' : S, (Kmax * W / y) * p x' := by
          refine Finset.sum_le_sum fun x' _ ↦ ?_
          rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos hz_pos,
            abs_of_nonneg (hp.nonneg x')]
          have hdiv : |ncvarInterpSlice (G x') V₁ x' (z * ξ x') -
                ncvarInterpSlice (G x') V₂ x' (z * ξ x')| / z ≤ Kmax * W / y := by
            calc |ncvarInterpSlice (G x') V₁ x' (z * ξ x') -
                    ncvarInterpSlice (G x') V₂ x' (z * ξ x')| / z
                ≤ W / (y / κ x a) := div_le_div_of_nonneg_right (hslice x' _) hz_pos.le
              _ = κ x a * W / y := by rw [div_div_eq_mul_div, mul_comm W (κ x a)]
              _ ≤ Kmax * W / y := div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hκ.le_max x a) hW0) hy.1.le
          exact mul_le_mul_of_nonneg_right hdiv (hp.nonneg x')
      _ = (Kmax * W / y) * ∑ x' : S, p x' := by rw [← Finset.mul_sum]
      _ = Kmax * W / y := by rw [hp.sum_eq_one, mul_one]
  rw [normInterpNCVaRBellmanOp_apply, normInterpNCVaRBellmanOp_apply]
  exact abs_finset_inf'_sub_le Finset.univ_nonempty fun a _ ↦ hact a

/-- **Weighted fixed-point error bound between Algorithm 2 (`normInterpNCVaRBellmanOp`) and
exact `normNCVaRBellmanOp`** under $\gamma K_{\max} < 1$: if $V_{\mathcal{I}}$ is a fixed point
of `normInterpNCVaRBellmanOp`, $V^*$ is a fixed point of `normNCVaRBellmanOp`, and the perspective
slices of $V^*$ are $L$-Lipschitz on $[0, 1]$, then for every $(x, y) \in S \times (0, 1]$,
$$|V_{\mathcal{I}}(x, y) - V^*(x, y)| \le
\frac{2 \gamma L K_{\max} \cdot \max_{x'} (G\,x').\mathrm{mesh}}{(1 - \gamma K_{\max}) y}.$$ -/
theorem abs_fixedPoint_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {N : S → ℕ}
    (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    {κ : S → A → ℝ} {Kmax : ℝ} (hκ : IsDecisionDependentBudget κ Kmax)
    {γ L : ℝ} (hγ₀ : 0 ≤ γ) (hγK : γ * Kmax < 1) (hL : 0 ≤ L) {V_I V : S → ℝ → ℝ}
    (hV_I : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ V_I x y = V_I x y)
    (hV : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp P C κ γ V x y = V x y)
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |V_I x y - V x y| ≤ 2 * γ * L * Kmax *
      (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / ((1 - γ * Kmax) * y) := by
  let maxMesh : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh
  have hmesh_nn : 0 ≤ maxMesh :=
    (G x).mesh_nonneg.trans (Finset.le_sup' (fun x' ↦ (G x').mesh) (Finset.mem_univ x))
  let f : (Σ x' : S, Fin (N x' + 1)) → ℝ≥0 := fun p ↦
    ⟨(G p.1).pt p.2.succ * |V_I p.1 ((G p.1).pt p.2.succ) - V p.1 ((G p.1).pt p.2.succ)|,
      mul_nonneg ((G p.1).pos_of_ne_zero (Fin.succ_ne_zero p.2)).le (abs_nonneg _)⟩
  let W : ℝ := ((Finset.univ : Finset (Σ x' : S, Fin (N x' + 1))).sup f).1
  have hW0 : 0 ≤ W := ((Finset.univ : Finset (Σ x' : S, Fin (N x' + 1))).sup f).2
  have hW_le : ∀ (x' : S) (i : Fin (N x' + 1)),
      (G x').pt i.succ * |V_I x' ((G x').pt i.succ) - V x' ((G x').pt i.succ)| ≤ W :=
    fun x' i ↦ NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := f) (Finset.mem_univ (⟨x', i⟩ : Σ x'' : S, Fin (N x'' + 1))))
  have hstep : ∀ (x' : S) {y' : ℝ}, y' ∈ Set.Ioc (0 : ℝ) 1 →
      |V_I x' y' - V x' y'| ≤ γ * Kmax * W / y' + 2 * γ * L * Kmax * maxMesh / y' := by
    intro x' y' hy'
    have h1 := abs_normInterpNCVaRBellmanOp_sub_le_weighted_grid G P C hκ hγ₀ hW0 hW_le x' hy'
    have h2 := abs_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le G P C hκ hγ₀ hL hLip
      x' hy'.1 (fun a ↦ hy'.2.trans (hκ.one_le x' a))
    rw [hV_I x' y' hy'] at h1
    rw [hV x' y' hy'] at h2
    calc |V_I x' y' - V x' y'|
        ≤ |V_I x' y' - normInterpNCVaRBellmanOp G P C κ γ V x' y'| +
            |normInterpNCVaRBellmanOp G P C κ γ V x' y' - V x' y'| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            (V_I x' y' - normInterpNCVaRBellmanOp G P C κ γ V x' y')
            (normInterpNCVaRBellmanOp G P C κ γ V x' y' - V x' y')
      _ ≤ γ * Kmax * W / y' + 2 * γ * L * Kmax * maxMesh / y' := add_le_add h1 h2
  have hW_rec : W ≤ γ * Kmax * W + 2 * γ * L * Kmax * maxMesh := by
    let Bnn : ℝ≥0 := ⟨γ * Kmax * W + 2 * γ * L * Kmax * maxMesh, by
      obtain ⟨a₀⟩ := ‹Nonempty A›
      have hK0 : 0 ≤ Kmax := zero_le_one.trans ((hκ.one_le x a₀).trans (hκ.le_max x a₀))
      exact add_nonneg (mul_nonneg (mul_nonneg hγ₀ hK0) hW0)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hγ₀) hL) hK0) hmesh_nn)⟩
    have hsup_nn : (Finset.univ : Finset (Σ x' : S, Fin (N x' + 1))).sup f ≤ Bnn := by
      refine Finset.sup_le fun p _ ↦ ?_
      rw [← NNReal.coe_le_coe]
      change (G p.1).pt p.2.succ *
          |V_I p.1 ((G p.1).pt p.2.succ) - V p.1 ((G p.1).pt p.2.succ)| ≤
        γ * Kmax * W + 2 * γ * L * Kmax * maxMesh
      have hpos : 0 < (G p.1).pt p.2.succ := (G p.1).pos_of_ne_zero (Fin.succ_ne_zero p.2)
      have hpt := hstep p.1 ⟨hpos, (G p.1).pt_le p.2.succ⟩
      have hmul := mul_le_mul_of_nonneg_left hpt hpos.le
      rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne'] at hmul
      exact hmul
    exact NNReal.coe_le_coe.mpr hsup_nn
  have h1γK : 0 < 1 - γ * Kmax := sub_pos.mpr hγK
  have hW_bound : W ≤ 2 * γ * L * Kmax * maxMesh / (1 - γ * Kmax) := by
    rw [le_div_iff₀ h1γK]; linarith
  have hy_pt := hstep x hy
  calc |V_I x y - V x y|
      ≤ γ * Kmax * W / y + 2 * γ * L * Kmax * maxMesh / y := hy_pt
    _ ≤ γ * Kmax * (2 * γ * L * Kmax * maxMesh / (1 - γ * Kmax)) / y +
          2 * γ * L * Kmax * maxMesh / y := by
        obtain ⟨a₀⟩ := ‹Nonempty A›
        have hK0 : 0 ≤ Kmax := zero_le_one.trans ((hκ.one_le x a₀).trans (hκ.le_max x a₀))
        refine add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hW_bound (mul_nonneg hγ₀ hK0)) hy.1.le) le_rfl
    _ = 2 * γ * L * Kmax * maxMesh / ((1 - γ * Kmax) * y) := by
        have h1ne : 1 - γ * Kmax ≠ 0 := h1γK.ne'
        have hyne : y ≠ 0 := hy.1.ne'
        field_simp; ring

/-- **Unconditional grid-node fixed-point error bound between Algorithm 2 and exact
`normNCVaRBellmanOp`** for every $0 \le \gamma < 1$: at all positive grid nodes
$(G\,x).\mathrm{pt}(i+1)$,
$$|V_{\mathcal{I}}(x, (G\,x).\mathrm{pt}(i+1)) - V^*(x, (G\,x).\mathrm{pt}(i+1))| \le
\frac{2 \gamma L K_{\max} \cdot \max_{x'} (G\,x').\mathrm{mesh}}
{(1 - \gamma)\, \min_{x'} (G\,x').\mathrm{pt}(1)}.$$ -/
theorem abs_fixedPoint_normInterpNCVaRBellmanOp_sub_grid_le {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hL : 0 ≤ L) {V_I V : S → ℝ → ℝ}
    (hV_I : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ V_I x y = V_I x y)
    (hV : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp P C κ γ V x y = V x y)
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (x : S) (i : Fin (N x + 1)) :
    |V_I x ((G x).pt i.succ) - V x ((G x).pt i.succ)| ≤
      2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) /
        ((1 - γ) * Finset.univ.inf' Finset.univ_nonempty fun x' ↦ (G x').pt (Fin.succ 0)) := by
  let maxMesh : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh
  let minY₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x' ↦ (G x').pt (Fin.succ 0)
  let D : ℝ := gridNodeDist G V_I V
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hK0 : 0 ≤ Kmax := zero_le_one.trans ((hκ.one_le x a₀).trans (hκ.le_max x a₀))
  have hmesh_nn : 0 ≤ maxMesh :=
    (G x).mesh_nonneg.trans (Finset.le_sup' (fun x' ↦ (G x').mesh) (Finset.mem_univ x))
  have hy₁_pos : 0 < minY₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x' _ ↦
    (G x').pos_of_ne_zero (Fin.succ_ne_zero 0)
  have hnum0 : 0 ≤ 2 * γ * L * Kmax * maxMesh :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hγ₀) hL) hK0) hmesh_nn
  have hgrid : D ≤ γ * D + 2 * γ * L * Kmax * maxMesh / minY₁ := by
    refine gridNodeDist_le G (add_nonneg (mul_nonneg hγ₀ (gridNodeDist_nonneg G V_I V))
      (div_nonneg hnum0 hy₁_pos.le)) fun x' j ↦ ?_
    have hj_pos : 0 < (G x').pt j.succ := (G x').pos_of_ne_zero (Fin.succ_ne_zero j)
    have hj_mem : (G x').pt j.succ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hj_pos, (G x').pt_le j.succ⟩
    have h1 := abs_normInterpNCVaRBellmanOp_sub_le_of_grid G P C κ hγ₀
      (le_gridNodeDist G V_I V) x' hj_pos (fun a ↦ hj_mem.2.trans (hκ.one_le x' a))
    have h2 := abs_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le G P C hκ hγ₀ hL hLip
      x' hj_pos (fun a ↦ hj_mem.2.trans (hκ.one_le x' a))
    rw [hV_I x' _ hj_mem] at h1
    rw [hV x' _ hj_mem] at h2
    have htri : |V_I x' ((G x').pt j.succ) - V x' ((G x').pt j.succ)| ≤
        |V_I x' ((G x').pt j.succ) -
          normInterpNCVaRBellmanOp G P C κ γ V x' ((G x').pt j.succ)| +
          |normInterpNCVaRBellmanOp G P C κ γ V x' ((G x').pt j.succ) -
            V x' ((G x').pt j.succ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (V_I x' ((G x').pt j.succ) - normInterpNCVaRBellmanOp G P C κ γ V x' ((G x').pt j.succ))
        (normInterpNCVaRBellmanOp G P C κ γ V x' ((G x').pt j.succ) - V x' ((G x').pt j.succ))
    have hmin_le : minY₁ ≤ (G x').pt (Fin.succ 0) :=
      Finset.inf'_le (fun x'' ↦ (G x'').pt (Fin.succ 0)) (Finset.mem_univ x')
    have hmono : (G x').pt (Fin.succ 0) ≤ (G x').pt j.succ :=
      (G x').strictMono.monotone (Fin.le_def.mpr (Nat.succ_le_succ (Nat.zero_le _)))
    have hdiv_le : 2 * γ * L * Kmax * maxMesh / (G x').pt j.succ ≤
        2 * γ * L * Kmax * maxMesh / minY₁ :=
      div_le_div_of_nonneg_left hnum0 hy₁_pos (hmin_le.trans hmono)
    linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hD_le : D ≤ 2 * γ * L * Kmax * maxMesh / ((1 - γ) * minY₁) := by
    rw [le_div_iff₀ (mul_pos h1γ hy₁_pos)]
    have hmul : (1 - γ) * D ≤ 2 * γ * L * Kmax * maxMesh / minY₁ := by linarith
    calc D * ((1 - γ) * minY₁) = ((1 - γ) * D) * minY₁ := by ring
      _ ≤ (2 * γ * L * Kmax * maxMesh / minY₁) * minY₁ :=
          mul_le_mul_of_nonneg_right hmul hy₁_pos.le
      _ = 2 * γ * L * Kmax * maxMesh := div_mul_cancel₀ _ hy₁_pos.ne'
  exact (le_gridNodeDist G V_I V x i).trans hD_le

/-- **Unconditional fixed-point error bound between Algorithm 2 and exact
`normNCVaRBellmanOp`** on $S \times (0, 1]$ for every $0 \le \gamma < 1$:
$$|V_{\mathcal{I}}(x, y) - V^*(x, y)| \le
\gamma \frac{2 \gamma L K_{\max} \cdot \max_{x'} (G\,x').\mathrm{mesh}}
{(1 - \gamma)\, \min_{x'} (G\,x').\mathrm{pt}(1)} +
\frac{2 \gamma L K_{\max} \cdot \max_{x'} (G\,x').\mathrm{mesh}}{y}.$$ -/
theorem abs_fixedPoint_normInterpNCVaRBellmanOp_sub_le_of_lt_one {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hL : 0 ≤ L) {V_I V : S → ℝ → ℝ}
    (hV_I : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ V_I x y = V_I x y)
    (hV : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp P C κ γ V x y = V x y)
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |V_I x y - V x y| ≤
      γ * (2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) /
          ((1 - γ) * Finset.univ.inf' Finset.univ_nonempty fun x' ↦ (G x').pt (Fin.succ 0))) +
        2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y := by
  have h1 := abs_normInterpNCVaRBellmanOp_sub_le_of_grid G P C κ hγ₀
    (fun x' i ↦ abs_fixedPoint_normInterpNCVaRBellmanOp_sub_grid_le G P C hκ hγ₀ hγ₁ hL
      hV_I hV hLip x' i)
    x hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a))
  have h2 := abs_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le G P C hκ hγ₀ hL hLip
    x hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a))
  rw [hV_I x y hy] at h1
  rw [hV x y hy] at h2
  calc |V_I x y - V x y|
      ≤ |V_I x y - normInterpNCVaRBellmanOp G P C κ γ V x y| +
          |normInterpNCVaRBellmanOp G P C κ γ V x y - V x y| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (V_I x y - normInterpNCVaRBellmanOp G P C κ γ V x y)
          (normInterpNCVaRBellmanOp G P C κ γ V x y - V x y)
    _ ≤ γ * (2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) /
            ((1 - γ) * Finset.univ.inf' Finset.univ_nonempty fun x' ↦ (G x').pt (Fin.succ 0))) +
          2 * γ * L * Kmax *
            (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y :=
        add_le_add h1 h2

/-- **Total $t$-step Algorithm 2 error bound against exact `normNCVaRBellmanOp` fixed point
under $\gamma K_{\max} < 1$**: combining geometric contraction $\gamma^t D$ with the weighted
fixed-point approximation error. -/
theorem abs_iterate_normInterpNCVaRBellmanOp_sub_exact_fixedPoint_le {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1)
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) {γ L : ℝ} (hγ₀ : 0 ≤ γ) (hγK : γ * Kmax < 1)
    (hL : 0 ≤ L) {V₀ V_I V : S → ℝ → ℝ} {D : ℝ}
    (hV_I : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ V_I x y = V_I x y)
    (hV : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp P C κ γ V x y = V x y)
    (hV₀ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₀ x y - V_I x y| ≤ D)
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V x y| ≤
      γ ^ t * D + 2 * γ * L * Kmax *
        (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / ((1 - γ * Kmax) * y) := by
  have h1 := abs_iterate_normInterpNCVaRBellmanOp_sub_fixedPoint_le G P C hκ hγ₀ hV_I hV₀ t x hy
  have h2 := abs_fixedPoint_normInterpNCVaRBellmanOp_sub_normNCVaRBellmanOp_le G P C hκ hγ₀
    hγK hL hV_I hV hLip x hy
  calc |(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V x y|
      ≤ |(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V_I x y| + |V_I x y - V x y| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          ((normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V_I x y) (V_I x y - V x y)
    _ ≤ γ ^ t * D + 2 * γ * L * Kmax *
          (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / ((1 - γ * Kmax) * y) :=
        add_le_add h1 h2

/-- **Unconditional total $t$-step Algorithm 2 error bound against exact `normNCVaRBellmanOp`
fixed point** for every $0 \le \gamma < 1$. -/
theorem abs_iterate_normInterpNCVaRBellmanOp_sub_exact_fixedPoint_le_of_lt_one {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {N : S → ℕ}
    (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    {κ : S → A → ℝ} {Kmax : ℝ} (hκ : IsDecisionDependentBudget κ Kmax) {γ L : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hL : 0 ≤ L) {V₀ V_I V : S → ℝ → ℝ} {D : ℝ}
    (hV_I : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanOp G P C κ γ V_I x y = V_I x y)
    (hV : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp P C κ γ V x y = V x y)
    (hV₀ : ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V₀ x y - V_I x y| ≤ D)
    (hLip : ∀ x' : S, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |(if u₁ = 0 then 0 else u₁ * V x' u₁) - (if u₂ = 0 then 0 else u₂ * V x' u₂)| ≤
        L * |u₁ - u₂|)
    (t : ℕ) (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V x y| ≤
      γ ^ t * D +
        (γ * (2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) /
            ((1 - γ) * Finset.univ.inf' Finset.univ_nonempty fun x' ↦ (G x').pt (Fin.succ 0))) +
          2 * γ * L * Kmax *
            (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y) := by
  have h1 := abs_iterate_normInterpNCVaRBellmanOp_sub_fixedPoint_le G P C hκ hγ₀ hV_I hV₀ t x hy
  have h2 := abs_fixedPoint_normInterpNCVaRBellmanOp_sub_le_of_lt_one G P C hκ hγ₀ hγ₁ hL
    hV_I hV hLip x hy
  calc |(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V x y|
      ≤ |(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V_I x y| + |V_I x y - V x y| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          ((normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀ x y - V_I x y) (V_I x y - V x y)
    _ ≤ γ ^ t * D +
          (γ * (2 * γ * L * Kmax * (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) /
              ((1 - γ) *
                Finset.univ.inf' Finset.univ_nonempty fun x' ↦ (G x').pt (Fin.succ 0))) +
            2 * γ * L * Kmax *
              (Finset.univ.sup' Finset.univ_nonempty fun x' ↦ (G x').mesh) / y) :=
        add_le_add h1 h2

end Algorithm2ConvergenceAndError

/-! ### 2. Section 5 Geometric Grid and Joint Algorithm 2 Witness -/

section Section5GeometricGrid

/-- Section 5 geometric confidence-level sample grid on $[0, 1]$ with $y_0 = 0$ and $21$ positive
sample points $y_1 < y_2 < \dots < y_{21} = 1$ satisfying $y_{i+1} = \theta y_i$ for
$i = 1, \dots, 20$ with $\theta = (1 / y_1)^{1 / 20}$. -/
noncomputable def section5GeometricGrid {y₁ : ℝ} (hy₁ : 0 < y₁) (hy₁_lt : y₁ < 1) :
    SortedGrid 20 1 :=
  SortedGrid.geometric 20 hy₁ hy₁_lt

/-- Unfolding formula for `section5GeometricGrid`. -/
theorem section5GeometricGrid_def {y₁ : ℝ} (hy₁ : 0 < y₁) (hy₁_lt : y₁ < 1) :
    section5GeometricGrid hy₁ hy₁_lt = SortedGrid.geometric 20 hy₁ hy₁_lt := by
  rfl

/-- At index $0$, `section5GeometricGrid` evaluates to $0$. -/
@[simp, grind =]
theorem section5GeometricGrid_pt_zero {y₁ : ℝ} (hy₁ : 0 < y₁) (hy₁_lt : y₁ < 1) :
    (section5GeometricGrid hy₁ hy₁_lt).pt 0 = 0 := by
  rfl

/-- At the final node index $21$, `section5GeometricGrid` evaluates to $1$. -/
@[simp, grind =]
theorem section5GeometricGrid_pt_last {y₁ : ℝ} (hy₁ : 0 < y₁) (hy₁_lt : y₁ < 1) :
    (section5GeometricGrid hy₁ hy₁_lt).pt ⟨21, by decide⟩ = 1 :=
  (section5GeometricGrid hy₁ hy₁_lt).pt_last

/-- **Section 5 multiplicative stepping rule $y_{i+1} = \theta y_i$** across all $20$ steps between
the $21$ positive sample points of `section5GeometricGrid`, with ratio
$\theta = (1 / y_1)^{1 / 20}$. -/
theorem section5GeometricGrid_step {y₁ : ℝ} (hy₁ : 0 < y₁) (hy₁_lt : y₁ < 1) (k : Fin 20) :
    (section5GeometricGrid hy₁ hy₁_lt).pt ⟨k + 2, by omega⟩ =
      (1 / y₁) ^ (1 / (20 : ℝ)) * (section5GeometricGrid hy₁ hy₁_lt).pt ⟨k + 1, by omega⟩ :=
  SortedGrid.geometric_step (by decide) hy₁ hy₁_lt k

private noncomputable def section5WitnessPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fin.sum_univ_two, ← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)])

private noncomputable def section5WitnessV₀ : Fin 2 → ℝ → ℝ :=
  fun x y ↦ (if x = 0 then (1 : ℝ) else 2) - y

private lemma isNCVaRInitValue_section5WitnessV₀ :
    IsNCVaRInitValue 1 section5WitnessV₀ := by
  rw [isNCVaRInitValue_iff]
  refine ⟨⟨3, fun x y hy ↦ ?_⟩, fun _ ↦ (continuous_const.sub continuous_id).continuousOn,
    fun x ↦ ?_⟩
  · have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    by_cases hx : x = 0 <;> simp only [section5WitnessV₀, hx, ↓reduceIte] <;> rw [abs_le] <;>
      constructor <;> linarith
  · have heq : (fun y : ℝ ↦ if y = 0 then 0 else y * section5WitnessV₀ x y) =
        fun y : ℝ ↦ (if x = 0 then (1 : ℝ) else 2) * y - y ^ 2 := by
      ext y
      by_cases hy : y = 0
      · simp [hy]
      · dsimp only [section5WitnessV₀]; simp only [hy, ↓reduceIte]; ring
    rw [heq]
    refine ⟨convex_Icc 0 1, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set c : ℝ := if x = 0 then 1 else 2
    have hsq : 0 ≤ a * b * (y₁ - y₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (c * y₁ - y₁ ^ 2) + b * (c * y₂ - y₂ ^ 2) =
        c * (a * y₁ + b * y₂) - (a * y₁ + b * y₂) ^ 2 - a * b * (y₁ - y₂) ^ 2 := by
      linear_combination (a * y₁ ^ 2 + b * y₂ ^ 2) * hab
    linarith

/-- **Joint Section 5 and Algorithm 2 non-vacuity witness**: instantiates `section5GeometricGrid`
with $y_1 = 1 / 100$ at every state, a decision-dependent budget $\kappa : \mathrm{Fin}\,2 \to
\mathrm{Bool} \to \mathbb{R}$ satisfying `IsDecisionDependentBudget κ 2`, and an initial value
function $V_0$ satisfying Assumption 2 (`IsNCVaRInitValue 1 V₀`), and verifies that the one-step
Algorithm 2 update `normInterpNCVaRBellmanOp G P C κ (1 / 2) V₀` preserves perspective concavity
on $[0, 1]$ and converges to a unique fixed point $V^*$ on $\mathrm{Fin}\,2 \times (0, 1]$. -/
theorem exists_section5_algorithm2_witness :
    ∃ (G : Fin 2 → SortedGrid 20 1) (P : Fin 2 → Bool → PMF (Fin 2)) (C κ : Fin 2 → Bool → ℝ)
      (V₀ Vstar : Fin 2 → ℝ → ℝ),
      (∀ x : Fin 2, ∀ k : Fin 20,
        (G x).pt ⟨k + 2, by omega⟩ =
          ((1 : ℝ) / (1 / 100)) ^ (1 / (20 : ℝ)) * (G x).pt ⟨k + 1, by omega⟩) ∧
      IsDecisionDependentBudget κ 2 ∧
      IsNCVaRInitValue 1 V₀ ∧
      (∀ x : Fin 2, ConcaveOn ℝ (Set.Icc 0 1)
        (fun y ↦ if y = 0 then 0 else y * normInterpNCVaRBellmanOp G P C κ (1 / 2) V₀ x y)) ∧
      (∀ x : Fin 2, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        normInterpNCVaRBellmanOp G P C κ (1 / 2) Vstar x y = Vstar x y) ∧
      (∀ x : Fin 2, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        Tendsto (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ (1 / 2))^[t] V₀ x y)
          atTop (nhds (Vstar x y))) := by
  let G : Fin 2 → SortedGrid 20 1 :=
    fun _ ↦ section5GeometricGrid (y₁ := (1 / 100 : ℝ)) (by norm_num) (by norm_num)
  let P : Fin 2 → Bool → PMF (Fin 2) := fun _ _ ↦ section5WitnessPMF
  let C : Fin 2 → Bool → ℝ := fun _ a ↦ if a then 1 else 2
  obtain ⟨κ, hκ, _⟩ := exists_isDecisionDependentBudget_fin2_bool
  let V₀ : Fin 2 → ℝ → ℝ := section5WitnessV₀
  have hV₀ : IsNCVaRInitValue 1 V₀ := isNCVaRInitValue_section5WitnessV₀
  obtain ⟨Vstar, hVstar⟩ :=
    exists_fixedPoint_normInterpNCVaRBellmanOp G P C hκ (γ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨G, P, C, κ, V₀, Vstar,
    fun _ ↦ section5GeometricGrid_step (by norm_num) (by norm_num),
    hκ, hV₀,
    concaveOn_mul_normInterpNCVaRBellmanOp G P C hκ (by norm_num) hV₀.concaveOn,
    hVstar,
    fun x y hy ↦ tendsto_iterate_normInterpNCVaRBellmanOp_fixedPoint G P C hκ
      (by norm_num) (by norm_num) hVstar V₀ x hy⟩

/-- **State-dependent grid non-vacuity witness for Algorithm 2**: constructs a genuinely
state-dependent grid family `G : ∀ x : Fin 2, SortedGrid (N x) 1` with $N(0) = 1 \ne 2 = N(1)$,
a decision-dependent budget $\kappa : \mathrm{Fin}\,2 \to \mathrm{Bool} \to \mathbb{R}$ satisfying
`IsDecisionDependentBudget κ 2`, and an initial value function $V_0$ satisfying Assumption 2
(`IsNCVaRInitValue 1 V₀`), and verifies that `normInterpNCVaRBellmanOp G P C κ (1 / 2)` preserves
`IsNCVaRInitValue 1` and converges from $V_0$ to a unique fixed point $V^*$ on
$\mathrm{Fin}\,2 \times (0, 1]$. -/
theorem exists_stateDependent_normInterpNCVaRBellmanOp_witness :
    ∃ (N : Fin 2 → ℕ) (G : ∀ x : Fin 2, SortedGrid (N x) 1)
      (P : Fin 2 → Bool → PMF (Fin 2)) (C κ : Fin 2 → Bool → ℝ) (V₀ Vstar : Fin 2 → ℝ → ℝ),
      N 0 ≠ N 1 ∧
      IsDecisionDependentBudget κ 2 ∧
      IsNCVaRInitValue 1 V₀ ∧
      IsNCVaRInitValue 1 (normInterpNCVaRBellmanOp G P C κ (1 / 2) V₀) ∧
      (∀ x : Fin 2, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        normInterpNCVaRBellmanOp G P C κ (1 / 2) Vstar x y = Vstar x y) ∧
      (∀ x : Fin 2, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        Tendsto (fun t : ℕ ↦ (normInterpNCVaRBellmanOp G P C κ (1 / 2))^[t] V₀ x y)
          atTop (nhds (Vstar x y))) := by
  let N : Fin 2 → ℕ := fun x ↦ if x = 0 then 1 else 2
  let G : ∀ x : Fin 2, SortedGrid (N x) 1 := fun x ↦
    SortedGrid.geometric (N x) (y₁ := if x = 0 then (1 / 4 : ℝ) else (1 / 9 : ℝ))
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  let P : Fin 2 → Bool → PMF (Fin 2) := fun _ _ ↦ section5WitnessPMF
  let C : Fin 2 → Bool → ℝ := fun _ a ↦ if a then 1 else 2
  obtain ⟨κ, hκ, _⟩ := exists_isDecisionDependentBudget_fin2_bool
  let V₀ : Fin 2 → ℝ → ℝ := section5WitnessV₀
  have hV₀ : IsNCVaRInitValue 1 V₀ := isNCVaRInitValue_section5WitnessV₀
  obtain ⟨Vstar, hVstar⟩ :=
    exists_fixedPoint_normInterpNCVaRBellmanOp G P C hκ (γ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨N, G, P, C, κ, V₀, Vstar,
    by simp [N],
    hκ, hV₀,
    isNCVaRInitValue_normInterpNCVaRBellmanOp G P C (by norm_num) hκ hV₀,
    hVstar,
    fun x y hy ↦ tendsto_iterate_normInterpNCVaRBellmanOp_fixedPoint G P C hκ
      (by norm_num) (by norm_num) hVstar V₀ x hy⟩

end Section5GeometricGrid

end Papers.arxiv_2405_01718
