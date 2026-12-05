module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.FiniteNCVaR

/-!
# NCVaR Bellman Operators, Interpolated Bellman Operators, and Joint Witnesses

Exact and normalized-confidence $\mathrm{NCVaR}$ Bellman optimality operators
(`ncvarBellmanActionVal`, `ncvarBellmanOp`, `normNCVaRBellmanActionVal`, `normNCVaRBellmanOp`),
finite-horizon nested dynamic recursion (`dynamicNCVaRFinite`), initial value regularity
(`IsNCVaRInitValue`), piecewise-linear interpolated $\mathrm{NCVaR}$ Bellman operators
(`ncvarInterpSlice`, `interpNCVaRBellmanActionVal`, `interpNCVaRBellmanOp`,
`normInterpNCVaRBellmanActionVal`, `normInterpNCVaRBellmanOp`), and concrete joint non-vacuity
witnesses on `Fin 2 × Bool` from Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement
Learning with Conditional Value-at-Risk* (`arXiv:2405.01718v1`).

## Main declarations

* `ncvarBellmanActionVal`, `ncvarBellmanOp`,
  `normNCVaRBellmanActionVal`, `normNCVaRBellmanOp`,
  `dynamicNCVaRFinite`, `dynamicNormNCVaRFinite`,
  `AugPolicy`, `AugPolicy.ofStationary`,
  `augDynamicNormNCVaRFinite`, `augDynamicNormNCVaRInf`,
  `augDynamicNormNCVaROptVal`, `cvarHistDynamicFinite`,
  `cvarHistDynamicInf`.
* `IsNCVaRInitValue`, `ncvarInterpSlice`,
  `interpNCVaRBellmanActionVal`, `interpNCVaRBellmanOp`,
  `normInterpNCVaRBellmanActionVal`, `normInterpNCVaRBellmanOp`.
* `exists_isNCVaRInitValue_fin2`,
  `exists_not_isNCVaRInitValue_fin2`,
  `exists_ncvar_joint_witness_fin2_bool`.

## Source correspondence

* Section 4: Theorem 1 (`\label{thm:EVaRdec}`, `cvarHistDynamicFinite`),
  `\eqref{eq:EBO}` (`ncvarBellmanActionVal`, `ncvarBellmanOp`, `normNCVaRBellmanActionVal`,
  `normNCVaRBellmanOp`, `dynamicNCVaRFinite`, `dynamicNormNCVaRFinite`), Theorem 2
  (`\label{thm:optcd}`, `AugPolicy`, `augDynamicNormNCVaRFinite`, `augDynamicNormNCVaRInf`,
  `augDynamicNormNCVaROptVal`), Assumption `\label{asu:iniv}` (`IsNCVaRInitValue`), and
  `\eqref{eq:IEBO}` (`ncvarInterpSlice`, `interpNCVaRBellmanActionVal`, `interpNCVaRBellmanOp`,
  `normInterpNCVaRBellmanActionVal`, `normInterpNCVaRBellmanOp`).

## Formalization Notes

* In `\eqref{eq:EBO}` and `\eqref{eq:IEBO}`, the unnormalized next-step confidence level
  $y \xi(x')$ takes values in $[0, \kappa(x, a)] \subseteq [0, K_{\max}]$ rather than $(0, 1]$
  when $\kappa(x, a) > 1$. Accordingly, `IsNCVaRInitValue B V₀` is parameterized by an arbitrary
  right endpoint $B$ (supporting both $B = K_{\max}$ for unnormalized operators and $B = 1$ for
  the normalized confidence update $y' = y \xi(x') / \kappa(x, a)$ in `normNCVaRBellmanOp` and
  `normInterpNCVaRBellmanOp`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_01718

section NCVaRBellmanOperators

/-- State-action $\mathrm{NCVaR}$ Bellman evaluation at state $x$, confidence level $y$, and
action $a$:
$C(x, a) + \gamma \sup_{\xi \in \mathcal{U}_{\mathrm{NCVaR}}(y, \kappa(x, a), P(\cdot \mid x, a))}
\sum_{x'} \xi(x') V(x', y \xi(x')) P(x' \mid x, a)$. -/
noncomputable def ncvarBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) : ℝ :=
  C x a + γ * sSup ((fun ξ : S → ℝ ↦
    ∑ x' : S, ξ x' * V x' (y * ξ x') * (P x a x').toReal) ''
      ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal))

lemma ncvarBellmanActionVal_def {S A : Type*} [Fintype S] (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    ncvarBellmanActionVal P C κ γ V x y a = C x a + γ * sSup ((fun ξ : S → ℝ ↦
      ∑ x' : S, ξ x' * V x' (y * ξ x') * (P x a x').toReal) ''
        ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

@[simp, grind =] lemma ncvarBellmanActionVal_apply {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ)
    (x : S) (y : ℝ) (a : A) : ncvarBellmanActionVal P C κ γ V x y a =
      C x a + γ * sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (y * ξ x') * (P x a x').toReal) ''
        ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

/-- Exact $\mathrm{NCVaR}$ Bellman optimality operator $\mathbf{T}[V](x, y)$ taking the
minimum of `ncvarBellmanActionVal` over actions $a \in A$. -/
noncomputable def ncvarBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) : S → ℝ → ℝ :=
  fun x y ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ncvarBellmanActionVal P C κ γ V x y a)

lemma ncvarBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) :
    ncvarBellmanOp P C κ γ V = fun x y ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ ncvarBellmanActionVal P C κ γ V x y a) := by rfl

@[simp, grind =] lemma ncvarBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ)
    (x : S) (y : ℝ) : ncvarBellmanOp P C κ γ V x y = Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ ncvarBellmanActionVal P C κ γ V x y a) := by rfl

/-- Normalized-confidence state-action $\mathrm{NCVaR}$ Bellman evaluation updating the
next-state confidence level via $y' = y \xi(x') / \kappa(x, a)$. -/
noncomputable def normNCVaRBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) : ℝ :=
  C x a + γ * sSup ((fun ξ : S → ℝ ↦
    ∑ x' : S, ξ x' * V x' (y * ξ x' / κ x a) * (P x a x').toReal) ''
      ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal))

lemma normNCVaRBellmanActionVal_def {S A : Type*} [Fintype S] (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    normNCVaRBellmanActionVal P C κ γ V x y a = C x a + γ * sSup ((fun ξ : S → ℝ ↦
      ∑ x' : S, ξ x' * V x' (y * ξ x' / κ x a) * (P x a x').toReal) ''
        ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

@[simp, grind =] lemma normNCVaRBellmanActionVal_apply {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ)
    (x : S) (y : ℝ) (a : A) : normNCVaRBellmanActionVal P C κ γ V x y a =
      C x a + γ * sSup ((fun ξ : S → ℝ ↦
        ∑ x' : S, ξ x' * V x' (y * ξ x' / κ x a) * (P x a x').toReal) ''
          ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

/-- Normalized-confidence $\mathrm{NCVaR}$ Bellman optimality operator updating
$y' = y \xi(x') / \kappa(x, a)$. -/
noncomputable def normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) : S → ℝ → ℝ :=
  fun x y ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun a ↦ normNCVaRBellmanActionVal P C κ γ V x y a)

lemma normNCVaRBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) :
    normNCVaRBellmanOp P C κ γ V = fun x y ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ normNCVaRBellmanActionVal P C κ γ V x y a) := by rfl

@[simp, grind =] lemma normNCVaRBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (x : S) (y : ℝ) : normNCVaRBellmanOp P C κ γ V x y =
      Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ normNCVaRBellmanActionVal P C κ γ V x y a) := by rfl

/-- Recursive $T$-step nested $\mathrm{NCVaR}$ value function: $0$ at horizon $T = 0$, and
`ncvarBellmanOp P C κ γ (dynamicNCVaRFinite P C κ γ T)` at horizon $T + 1$. -/
noncomputable def dynamicNCVaRFinite {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) : ℕ → S → ℝ → ℝ
  | 0 => fun _ _ ↦ 0
  | T + 1 => ncvarBellmanOp P C κ γ (dynamicNCVaRFinite P C κ γ T)

@[simp, grind =] lemma dynamicNCVaRFinite_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (x : S) (y : ℝ) :
    dynamicNCVaRFinite P C κ γ 0 x y = 0 := by rfl

@[simp, grind =] lemma dynamicNCVaRFinite_succ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (T : ℕ) (x : S) (y : ℝ) :
    dynamicNCVaRFinite P C κ γ (T + 1) x y =
      ncvarBellmanOp P C κ γ (dynamicNCVaRFinite P C κ γ T) x y := by rfl

/-- Recursive $T$-step normalized-confidence $\mathrm{NCVaR}$ value function: $0$ at horizon
$T = 0$, and `normNCVaRBellmanOp P C κ γ (dynamicNormNCVaRFinite P C κ γ T)` at $T + 1$. -/
noncomputable def dynamicNormNCVaRFinite {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) : ℕ → S → ℝ → ℝ
  | 0 => fun _ _ ↦ 0
  | T + 1 => normNCVaRBellmanOp P C κ γ (dynamicNormNCVaRFinite P C κ γ T)

@[simp, grind =] lemma dynamicNormNCVaRFinite_zero {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (x : S) (y : ℝ) :
    dynamicNormNCVaRFinite P C κ γ 0 x y = 0 := by rfl

@[simp, grind =] lemma dynamicNormNCVaRFinite_succ {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (T : ℕ)
    (x : S) (y : ℝ) :
    dynamicNormNCVaRFinite P C κ γ (T + 1) x y =
      normNCVaRBellmanOp P C κ γ (dynamicNormNCVaRFinite P C κ γ T) x y := by rfl

/-- Augmented-state time-dependent deterministic policy $\pi : \mathbb{N} \to S \to \mathbb{R} \to
A$ acting on the state and normalized confidence level at each decision step (Theorem 2). -/
abbrev AugPolicy (S A : Type*) : Type _ := ℕ → S → ℝ → A

/-- Lift a stationary augmented-state policy $\pi : S \to \mathbb{R} \to A$ to a time-dependent
`AugPolicy S A`. -/
def AugPolicy.ofStationary {S A : Type*} (π : S → ℝ → A) : AugPolicy S A := fun _ ↦ π

@[simp, grind =] lemma AugPolicy.ofStationary_apply {S A : Type*} (π : S → ℝ → A) (t : ℕ)
    (x : S) (y : ℝ) : AugPolicy.ofStationary π t x y = π x y := by rfl

/-- Finite-horizon normalized-confidence $\mathrm{NCVaR}$ evaluation of an augmented-state policy
`π : AugPolicy S A` for horizon $T \in \mathbb{N}$. -/
noncomputable def augDynamicNormNCVaRFinite {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) :
    ℕ → AugPolicy S A → S → ℝ → ℝ
  | 0 => fun _ _ _ ↦ 0
  | T + 1 => fun π x y ↦
    normNCVaRBellmanActionVal P C κ γ
      (augDynamicNormNCVaRFinite P C κ γ T (fun t ↦ π (t + 1))) x y (π 0 x y)

@[simp, grind =] lemma augDynamicNormNCVaRFinite_zero {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (π : AugPolicy S A) (x : S) (y : ℝ) :
    augDynamicNormNCVaRFinite P C κ γ 0 π x y = 0 := by rfl

@[simp, grind =] lemma augDynamicNormNCVaRFinite_succ {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (T : ℕ)
    (π : AugPolicy S A) (x : S) (y : ℝ) :
    augDynamicNormNCVaRFinite P C κ γ (T + 1) π x y =
      normNCVaRBellmanActionVal P C κ γ
        (augDynamicNormNCVaRFinite P C κ γ T (fun t ↦ π (t + 1))) x y (π 0 x y) := by rfl

lemma augDynamicNormNCVaRFinite_succ_eq_sSup {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (T : ℕ)
    (π : AugPolicy S A) (x : S) (y : ℝ) :
    augDynamicNormNCVaRFinite P C κ γ (T + 1) π x y =
      C x (π 0 x y) + γ * sSup ((fun ξ : S → ℝ ↦
        ∑ x' : S, ξ x' * augDynamicNormNCVaRFinite P C κ γ T (fun t ↦ π (t + 1)) x'
          (y * ξ x' / κ x (π 0 x y)) * (P x (π 0 x y) x').toReal) ''
        ncvarXiSet y (κ x (π 0 x y)) (fun x' ↦ (P x (π 0 x y) x').toReal)) := by
  rw [augDynamicNormNCVaRFinite_succ, normNCVaRBellmanActionVal_apply]

/-- Infinite-horizon normalized-confidence $\mathrm{NCVaR}$ evaluation of an augmented-state
policy `π : AugPolicy S A` (`Theorem 2`). -/
noncomputable def augDynamicNormNCVaRInf {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (π : AugPolicy S A) (x : S) (y : ℝ) : ℝ :=
  limUnder atTop (fun T ↦ augDynamicNormNCVaRFinite P C κ γ T π x y)

lemma augDynamicNormNCVaRInf_def {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (π : AugPolicy S A) (x : S) (y : ℝ) :
    augDynamicNormNCVaRInf P C κ γ π x y =
      limUnder atTop (fun T ↦ augDynamicNormNCVaRFinite P C κ γ T π x y) := by rfl

@[simp, grind =] lemma augDynamicNormNCVaRInf_apply {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (π : AugPolicy S A) (x : S) (y : ℝ) :
    augDynamicNormNCVaRInf P C κ γ π x y =
      limUnder atTop (fun T ↦ augDynamicNormNCVaRFinite P C κ γ T π x y) := by rfl

/-- Optimal infinite-horizon normalized-confidence nested $\mathrm{NCVaR}$ value over
augmented-state policies `AugPolicy S A` (`Theorem 2`). -/
noncomputable def augDynamicNormNCVaROptVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (x : S) (y : ℝ) : ℝ :=
  sInf (Set.range fun π : AugPolicy S A ↦ augDynamicNormNCVaRInf P C κ γ π x y)

lemma augDynamicNormNCVaROptVal_def {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (x : S) (y : ℝ) :
    augDynamicNormNCVaROptVal P C κ γ x y =
      sInf (Set.range fun π : AugPolicy S A ↦ augDynamicNormNCVaRInf P C κ γ π x y) := by rfl

@[simp, grind =] lemma augDynamicNormNCVaROptVal_apply {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (x : S) (y : ℝ) :
    augDynamicNormNCVaROptVal P C κ γ x y =
      sInf (Set.range fun π : AugPolicy S A ↦ augDynamicNormNCVaRInf P C κ γ π x y) := by rfl

universe u

/-- Finite-horizon history-dependent nested $\mathrm{CVaR}$ dynamic recursion on
`MDP.HistoryPolicy S A` at unit budget $\kappa \equiv 1$ (multi-stage Theorem 1). -/
noncomputable def cvarHistDynamicFinite {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) (γ : ℝ) (π : MDP.HistoryPolicy S A) :
    ℕ → ∀ t : ℕ, MDP.History S A t → ℝ → ℝ
  | 0, _, _, _ => 0
  | k + 1, t, h, y =>
    sSup ((fun ξ : A × S → ℝ ↦
      ∑ ax : A × S, ξ ax *
        (C h.lastState ax.1 +
          γ * cvarHistDynamicFinite P C γ π k (t + 1) (h, ax.1, ax.2) (y * ξ ax)) *
        ((π t h ax.1).toReal * (P h.lastState ax.1 ax.2).toReal)) ''
      ncvarXiSet y 1 (fun ax : A × S ↦ (π t h ax.1).toReal * (P h.lastState ax.1 ax.2).toReal))

@[simp, grind =] lemma cvarHistDynamicFinite_zero {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) (γ : ℝ) (π : MDP.HistoryPolicy S A)
    (t : ℕ) (h : MDP.History S A t) (y : ℝ) :
    cvarHistDynamicFinite P C γ π 0 t h y = 0 := by rfl

@[simp, grind =] lemma cvarHistDynamicFinite_succ {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) (γ : ℝ) (π : MDP.HistoryPolicy S A)
    (k t : ℕ) (h : MDP.History S A t) (y : ℝ) :
    cvarHistDynamicFinite P C γ π (k + 1) t h y =
      sSup ((fun ξ : A × S → ℝ ↦
        ∑ ax : A × S, ξ ax *
          (C h.lastState ax.1 +
            γ * cvarHistDynamicFinite P C γ π k (t + 1) (h, ax.1, ax.2) (y * ξ ax)) *
          ((π t h ax.1).toReal * (P h.lastState ax.1 ax.2).toReal)) ''
        ncvarXiSet y 1 (fun ax : A × S ↦ (π t h ax.1).toReal * (P h.lastState ax.1 ax.2).toReal))
      := by rfl

/-- Infinite-horizon limit of `cvarHistDynamicFinite` from initial state $x_0$ and confidence
level $y$. -/
noncomputable def cvarHistDynamicInf {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) (γ : ℝ) (π : MDP.HistoryPolicy S A)
    (x₀ : S) (y : ℝ) : ℝ :=
  limUnder atTop (fun T ↦ cvarHistDynamicFinite P C γ π T 0 x₀ y)

lemma cvarHistDynamicInf_def {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) (γ : ℝ) (π : MDP.HistoryPolicy S A)
    (x₀ : S) (y : ℝ) :
    cvarHistDynamicInf P C γ π x₀ y =
      limUnder atTop (fun T ↦ cvarHistDynamicFinite P C γ π T 0 x₀ y) := by rfl

@[simp, grind =] lemma cvarHistDynamicInf_apply {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (C : S → A → ℝ) (γ : ℝ) (π : MDP.HistoryPolicy S A)
    (x₀ : S) (y : ℝ) :
    cvarHistDynamicInf P C γ π x₀ y =
      limUnder atTop (fun T ↦ cvarHistDynamicFinite P C γ π T 0 x₀ y) := by rfl

end NCVaRBellmanOperators

section InterpolatedNCVaR

/-- Initial value regularity predicate for $\mathrm{NCVaR}$ value iteration on confidence domain
$(0, B]$: $V_0$ is uniformly bounded on $S \times (0, B]$, continuous on $(0, B]$ for each state
$x \in S$, and the perspective function $y \mapsto \mathbf{1}_{y \ne 0} y V_0(x, y)$ is concave on
$[0, B]$ for each $x \in S$. -/
def IsNCVaRInitValue {S : Type*} (B : ℝ) (V₀ : S → ℝ → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) B, |V₀ x y| ≤ M) ∧
    (∀ x : S, ContinuousOn (V₀ x) (Set.Ioc 0 B)) ∧
    (∀ x : S, ConcaveOn ℝ (Set.Icc 0 B) (fun y ↦ if y = 0 then 0 else y * V₀ x y))

lemma isNCVaRInitValue_def {S : Type*} (B : ℝ) (V₀ : S → ℝ → ℝ) : IsNCVaRInitValue B V₀ =
    ((∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) B, |V₀ x y| ≤ M) ∧
      (∀ x : S, ContinuousOn (V₀ x) (Set.Ioc 0 B)) ∧
      (∀ x : S, ConcaveOn ℝ (Set.Icc 0 B) (fun y ↦ if y = 0 then 0 else y * V₀ x y))) := by rfl

@[simp, grind =] lemma isNCVaRInitValue_iff {S : Type*} {B : ℝ} {V₀ : S → ℝ → ℝ} :
    IsNCVaRInitValue B V₀ ↔
      (∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) B, |V₀ x y| ≤ M) ∧
        (∀ x : S, ContinuousOn (V₀ x) (Set.Ioc 0 B)) ∧
        (∀ x : S, ConcaveOn ℝ (Set.Icc 0 B) (fun y ↦ if y = 0 then 0 else y * V₀ x y)) := by rfl

/-- Uniform boundedness on $S \times (0, B]$ from `IsNCVaRInitValue`. -/
lemma IsNCVaRInitValue.bdd {S : Type*} {B : ℝ} {V₀ : S → ℝ → ℝ}
    (h : IsNCVaRInitValue B V₀) : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) B, |V₀ x y| ≤ M :=
  (isNCVaRInitValue_iff.mp h).1

/-- Statewise continuity on $(0, B]$ from `IsNCVaRInitValue`. -/
lemma IsNCVaRInitValue.continuousOn {S : Type*} {B : ℝ} {V₀ : S → ℝ → ℝ}
    (h : IsNCVaRInitValue B V₀) (x : S) : ContinuousOn (V₀ x) (Set.Ioc 0 B) :=
  (isNCVaRInitValue_iff.mp h).2.1 x

/-- Statewise perspective concavity on $[0, B]$ from `IsNCVaRInitValue`. -/
lemma IsNCVaRInitValue.concaveOn {S : Type*} {B : ℝ} {V₀ : S → ℝ → ℝ}
    (h : IsNCVaRInitValue B V₀) (x : S) :
    ConcaveOn ℝ (Set.Icc 0 B) (fun y ↦ if y = 0 then 0 else y * V₀ x y) :=
  (isNCVaRInitValue_iff.mp h).2.2 x

/-- Piecewise-linear interpolation $\mathcal{I}_x[V](u)$ of the perspective slice
$y \mapsto \mathbf{1}_{y \ne 0} y V(x, y)$ on a sorted grid `G : SortedGrid N B`. -/
noncomputable def ncvarInterpSlice {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (x : S) (u : ℝ) : ℝ :=
  piecewiseLinearInterp G (fun y ↦ if y = 0 then 0 else y * V x y) u

lemma ncvarInterpSlice_def {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B) (V : S → ℝ → ℝ)
    (x : S) (u : ℝ) : ncvarInterpSlice G V x u =
      piecewiseLinearInterp G (fun y ↦ if y = 0 then 0 else y * V x y) u := by rfl

@[simp, grind =] lemma ncvarInterpSlice_apply {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (x : S) (u : ℝ) : ncvarInterpSlice G V x u =
      piecewiseLinearInterp G (fun y ↦ if y = 0 then 0 else y * V x y) u := by rfl

/-- `ncvarInterpSlice G V x u` coincides with `piecewiseLinearInterp G (fun y ↦ y * V x y) u`. -/
lemma ncvarInterpSlice_eq_piecewiseLinearInterp_mul {S : Type*} {N : ℕ} {B : ℝ}
    (G : SortedGrid N B) (V : S → ℝ → ℝ) (x : S) (u : ℝ) :
    ncvarInterpSlice G V x u = piecewiseLinearInterp G (fun y ↦ y * V x y) u := by
  rw [ncvarInterpSlice_def]; congr 1; ext y; by_cases hy : y = 0 <;> simp [hy]

/-- Interpolated state-action $\mathrm{NCVaR}$ Bellman evaluation on a state-dependent grid family
`G`:
$C(x, a) + \gamma \sup_{\xi \in \mathcal{U}_{\mathrm{NCVaR}}(y, \kappa(x, a), P(\cdot \mid x, a))}
\sum_{x'} \frac{\mathcal{I}_{x'}[V](y \xi(x'))}{y} P(x' \mid x, a)$. -/
noncomputable def interpNCVaRBellmanActionVal {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) : ℝ :=
  C x a + γ * sSup ((fun ξ : S → ℝ ↦
    ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * (P x a x').toReal) ''
      ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal))

lemma interpNCVaRBellmanActionVal_def {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    interpNCVaRBellmanActionVal G P C κ γ V x y a = C x a + γ * sSup ((fun ξ : S → ℝ ↦
      ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * (P x a x').toReal) ''
        ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

@[simp, grind =] lemma interpNCVaRBellmanActionVal_apply {S A : Type*} [Fintype S] {N : S → ℕ}
    {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    interpNCVaRBellmanActionVal G P C κ γ V x y a = C x a + γ * sSup ((fun ξ : S → ℝ ↦
      ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * (P x a x').toReal) ''
        ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

/-- Interpolated $\mathrm{NCVaR}$ Bellman optimality operator $\mathbf{T}_{\mathcal{I}}[V](x, y)$
on a state-dependent grid family `G`. -/
noncomputable def interpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) : S → ℝ → ℝ :=
  fun x y ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun a ↦ interpNCVaRBellmanActionVal G P C κ γ V x y a)

lemma interpNCVaRBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) :
    interpNCVaRBellmanOp G P C κ γ V = fun x y ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ interpNCVaRBellmanActionVal G P C κ γ V x y a) := by rfl

@[simp, grind =] lemma interpNCVaRBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) :
    interpNCVaRBellmanOp G P C κ γ V x y = Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ interpNCVaRBellmanActionVal G P C κ γ V x y a) := by rfl

/-- Normalized-confidence interpolated state-action $\mathrm{NCVaR}$ Bellman evaluation on a
state-dependent grid family `G`, evaluating `ncvarInterpSlice (G x') V x'` at
$y \xi(x') / \kappa(x, a)$ with perspective factor $\kappa(x, a) / y$. -/
noncomputable def normInterpNCVaRBellmanActionVal {S A : Type*} [Fintype S]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) : ℝ :=
  C x a + γ * sSup ((fun ξ : S → ℝ ↦
    ∑ x' : S, ((κ x a / y) * ncvarInterpSlice (G x') V x' (y * ξ x' / κ x a)) *
      (P x a x').toReal) ''
      ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal))

lemma normInterpNCVaRBellmanActionVal_def {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    normInterpNCVaRBellmanActionVal G P C κ γ V x y a = C x a + γ * sSup ((fun ξ : S → ℝ ↦
      ∑ x' : S, ((κ x a / y) * ncvarInterpSlice (G x') V x' (y * ξ x' / κ x a)) *
        (P x a x').toReal) '' ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

@[simp, grind =] lemma normInterpNCVaRBellmanActionVal_apply {S A : Type*} [Fintype S]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    normInterpNCVaRBellmanActionVal G P C κ γ V x y a = C x a + γ * sSup ((fun ξ : S → ℝ ↦
      ∑ x' : S, ((κ x a / y) * ncvarInterpSlice (G x') V x' (y * ξ x' / κ x a)) *
        (P x a x').toReal) '' ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) := by rfl

/-- Normalized-confidence interpolated $\mathrm{NCVaR}$ Bellman optimality operator on a
state-dependent grid family `G`. -/
noncomputable def normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) : S → ℝ → ℝ :=
  fun x y ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun a ↦ normInterpNCVaRBellmanActionVal G P C κ γ V x y a)

lemma normInterpNCVaRBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) :
    normInterpNCVaRBellmanOp G P C κ γ V = fun x y ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ normInterpNCVaRBellmanActionVal G P C κ γ V x y a) := by rfl

@[simp, grind =] lemma normInterpNCVaRBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (y : ℝ) :
    normInterpNCVaRBellmanOp G P C κ γ V x y = Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ normInterpNCVaRBellmanActionVal G P C κ γ V x y a) := by rfl

end InterpolatedNCVaR

section NonVacuityWitnesses

private noncomputable def uniformFin2PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fin.sum_univ_two, ← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)])

@[simp]
private lemma uniformFin2PMF_apply (x : Fin 2) : uniformFin2PMF x = (2 : ℝ≥0∞)⁻¹ :=
  rfl

/-- Positive witness for `IsNCVaRInitValue` on `Fin 2`. -/
theorem exists_isNCVaRInitValue_fin2 :
    ∃ V₀ : Fin 2 → ℝ → ℝ, IsNCVaRInitValue 2 V₀ ∧ V₀ 0 1 ≠ V₀ 1 1 := by
  let V₀ : Fin 2 → ℝ → ℝ := fun x y ↦ (if x = 0 then (1 : ℝ) else 2) - y
  refine ⟨V₀, isNCVaRInitValue_iff.mpr ⟨⟨4, fun x y hy ↦ ?_⟩, fun _ ↦ ?_, fun x ↦ ?_⟩,
    by norm_num [V₀]⟩
  · have hy0 : 0 < y := hy.1
    have hy2 : y ≤ 2 := hy.2
    by_cases hx : x = 0 <;> simp only [V₀, hx, ↓reduceIte] <;> rw [abs_le] <;> constructor <;>
      linarith
  · exact (continuous_const.sub continuous_id).continuousOn
  · have heq : (fun y : ℝ ↦ if y = 0 then 0 else y * V₀ x y) =
        fun y : ℝ ↦ (if x = 0 then (1 : ℝ) else 2) * y - y ^ 2 := by
      ext y
      by_cases hy : y = 0
      · simp [hy]
      · dsimp only [V₀]; simp only [hy, ↓reduceIte]; ring
    rw [heq]
    refine ⟨convex_Icc 0 2, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set c : ℝ := if x = 0 then 1 else 2
    have hsq : 0 ≤ a * b * (y₁ - y₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (c * y₁ - y₁ ^ 2) + b * (c * y₂ - y₂ ^ 2) =
        c * (a * y₁ + b * y₂) - (a * y₁ + b * y₂) ^ 2 - a * b * (y₁ - y₂) ^ 2 := by
      linear_combination (a * y₁ ^ 2 + b * y₂ ^ 2) * hab
    linarith

/-- Negative witness for `IsNCVaRInitValue` on `Fin 2`. -/
theorem exists_not_isNCVaRInitValue_fin2 :
    ∃ V₀ : Fin 2 → ℝ → ℝ, ¬ IsNCVaRInitValue 2 V₀ := by
  let V₀ : Fin 2 → ℝ → ℝ := fun _ y ↦ y
  refine ⟨V₀, fun h ↦ ?_⟩
  have hconc := (h.concaveOn 0).2 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 2)
    (⟨by norm_num, by norm_num⟩ : (2 : ℝ) ∈ Set.Icc 0 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [V₀, smul_eq_mul] at hconc
  norm_num at hconc

/-- Joint non-vacuity witness on `Fin 2 × Bool` showing `IsDecisionDependentBudget`,
`IsNCVaRInitValue`, `ncvarXiSet.Nonempty`, and `finNCVaR` (with strict risk-sensitivity gap over
nominal expectation) are simultaneously inhabited. -/
theorem exists_ncvar_joint_witness_fin2_bool :
    ∃ (κ : Fin 2 → Bool → ℝ) (V₀ : Fin 2 → ℝ → ℝ) (P : Fin 2 → Bool → PMF (Fin 2))
      (p : Fin 2 × Bool → ℝ) (Z : Fin 2 × Bool → ℝ),
      IsDecisionDependentBudget κ 2 ∧
        IsNCVaRInitValue 2 V₀ ∧
        (∀ x a, (ncvarXiSet (1 / 2) (κ x a) (P x a).toProbDist).Nonempty) ∧
        IsProbDist p ∧
        (finNCVaRAmbiguitySet p (1 / 2) (Function.uncurry κ)).Nonempty ∧
        ∑ ω, p ω * Z ω < finNCVaR p (1 / 2) (Function.uncurry κ) Z := by
  obtain ⟨κ, hκ, _⟩ := exists_isDecisionDependentBudget_fin2_bool
  obtain ⟨V₀, hV₀, _⟩ := exists_isNCVaRInitValue_fin2
  let P : Fin 2 → Bool → PMF (Fin 2) := fun _ _ ↦ uniformFin2PMF
  let p : Fin 2 × Bool → ℝ := fun _ ↦ 1 / 4
  let Z : Fin 2 × Bool → ℝ := fun ω ↦ if ω.2 then 1 else 0
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
    norm_num [p]⟩
  have hxi : ∀ x a, (ncvarXiSet (1 / 2) (κ x a) (P x a).toProbDist).Nonempty := fun x a ↦
    (nonempty_ncvarXiSet_iff (by norm_num) (P x a).isProbDist_toProbDist).mpr
      ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hκ.one_le x a))
  have hne : (finNCVaRAmbiguitySet p (1 / 2) (Function.uncurry κ)).Nonempty := by
    refine (finNCVaRAmbiguitySet_nonempty_iff hp (by norm_num)
      fun ω ↦ (hκ.pos ω.1 ω.2).le).mpr ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
    have h0t := hκ.one_le 0 true; have h0f := hκ.one_le 0 false
    have h1t := hκ.one_le 1 true; have h1f := hκ.one_le 1 false
    norm_num [p]; linarith
  let q : Fin 2 × Bool → ℝ := fun ω ↦ if ω.2 then 1 / 2 else 0
  have hq : IsProbDist q := ⟨fun ω ↦ by rcases ω with ⟨_, b⟩; cases b <;> norm_num [q], by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
    norm_num [q]⟩
  have hq_mem : q ∈ finNCVaRAmbiguitySet p (1 / 2) (Function.uncurry κ) :=
    mem_finNCVaRAmbiguitySet_iff.mpr ⟨hq, fun ⟨x, b⟩ ↦ by
      have hxb := hκ.one_le x b
      cases b <;> simp only [Function.uncurry_apply_pair, p, q, ↓reduceIte, Bool.false_eq_true] <;>
        linarith⟩
  have hbdd : BddAbove
      ((fun r : Fin 2 × Bool → ℝ ↦ ∑ ω, r ω * Z ω) ''
        finNCVaRAmbiguitySet p (1 / 2) (Function.uncurry κ)) :=
    ⟨1, by
      rintro _ ⟨r, hr_mem, rfl⟩
      have hr := (mem_finNCVaRAmbiguitySet_iff.mp hr_mem).1
      calc ∑ ω : Fin 2 × Bool, r ω * Z ω
          ≤ ∑ ω : Fin 2 × Bool, r ω * 1 := Finset.sum_le_sum fun ⟨_, b⟩ _ ↦
            mul_le_mul_of_nonneg_left (by cases b <;> norm_num [Z]) (hr.nonneg _)
        _ = 1 := by simp [hr.sum_eq_one]⟩
  have hp_sum : ∑ ω : Fin 2 × Bool, p ω * Z ω = 1 / 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]; norm_num [p, Z]
  have hq_sum : ∑ ω : Fin 2 × Bool, q ω * Z ω = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]; norm_num [q, Z]
  have hlt : ∑ ω, p ω * Z ω < finNCVaR p (1 / 2) (Function.uncurry κ) Z := by
    rw [finNCVaR_apply]
    calc ∑ ω, p ω * Z ω = 1 / 2 := hp_sum
      _ < 1 := by norm_num
      _ = ∑ ω, q ω * Z ω := hq_sum.symm
      _ ≤ sSup ((fun r : Fin 2 × Bool → ℝ ↦ ∑ ω, r ω * Z ω) ''
            finNCVaRAmbiguitySet p (1 / 2) (Function.uncurry κ)) :=
          le_csSup hbdd ⟨q, hq_mem, rfl⟩
  exact ⟨κ, V₀, P, p, Z, hκ, hV₀, hxi, hp, hne, hlt⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_01718
