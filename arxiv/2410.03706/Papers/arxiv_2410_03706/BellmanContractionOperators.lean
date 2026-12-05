module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import Papers.arxiv_2410_03706.ContractionMappings
public import Papers.arxiv_2410_03706.MetricBanachSpaces
public import Papers.arxiv_2410_03706.MdpDefs

import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Refined Banach Contractions and Bellman Optimality Operators

Formalization of Sections 4.1–4.2 of Chapter 4 ("Bellman Operators and Convergence of RL
algorithms", `chapter3.tex`, lines 1–115,
compiled as Chapter 4 in `main.tex`) of David Krame Kadurha, *Topological Foundations of
Reinforcement Learning*, `arXiv:2410.03706v1`, under standard Lean axioms, built on
`Papers.arxiv_2410_03706.ContractionMappings`, `Papers.arxiv_2410_03706.MetricBanachSpaces`,
`Papers.arxiv_2410_03706.MdpDefs`, and canonical `Mathlib` / `PaperLib` carriers.

## Main declarations

- **Section 4.1 — Normed-space contractions & refined Banach contraction principle**:
  `IsNormContraction`, `IsNormContraction.contractingWith`, `isNormContraction_iff_contractingWith`,
  `IsNormContraction.isContractive`, `IsNormContraction.lipschitzWith`,
  `IsNormContraction.continuous`, `IsNormContraction.tendsto`,
  `IsNormContraction.existsUnique_fixedPt`, `IsNormContraction.fixedPoint`,
  `IsNormContraction.norm_iterate_sub_fixedPoint_le`,
  `IsNormContraction.tendsto_iterate_fixedPoint`.
- **Section 4.2 — Value-function Banach spaces & Bellman optimality operators**:
  `norm_pi_eq_sup'`, `norm_stateValue_eq_sup'`, `norm_actionValue_eq_sup'`, `abs_sup'_sub_sup'_le`,
  `norm_op_sub_le_of_mono_add_const`, `bellmanOptVOp`, `bellmanOptVFixedPoint`,
  `bellmanOptVFixedPoint_eq_optimalStateValueFn`, `monotone_iterate_bellmanOptVOp_of_le`,
  `not_monotone_iterate_bellmanOptVOp_unconditional`, `boundedBellmanOptVOp`,
  `isNormContraction_boundedBellmanOptVOp`, `boundedBellmanOptVFixedPoint`, `bellmanOptQOp`,
  `bellmanOptQFixedPoint`, `bellmanOptQFixedPoint_eq_optimalActionValueFn`,
  `MDP.isNormContraction_bellmanOptVOp`, `MDP.isNormContraction_bellmanOptQOp`.

## Source correspondence

- Section 4.1 (`chapter3.tex:3–30`, Def. 4.1.2, Prop. 4.1.3 `\label{thm:RefinedBCP}`):
  `IsNormContraction`, `IsNormContraction.isContractive`, `IsNormContraction.existsUnique_fixedPt`,
  `IsNormContraction.norm_iterate_sub_fixedPoint_le`,
  `IsNormContraction.apriori_norm_iterate_sub_fixedPoint_le`,
  `IsNormContraction.tendsto_iterate_fixedPoint`.
- Section 4.2 (`chapter3.tex:31–115`, Def. 4.2.1 `\label{equation : Bellman-Operator}`,
  Subsec. 4.2.2, Def. 4.2.3 `\label{equation : Bellman-Operator-for-Q}`):
  `bellmanOptVOp`, `isNormContraction_bellmanOptVOp`, `bellmanOptVOp_mono`, `bellmanOptVFixedPoint`,
  `boundedBellmanOptVOp`, `isNormContraction_boundedBellmanOptVOp`, `boundedBellmanOptVFixedPoint`,
  `monotone_iterate_bellmanOptVOp_of_le`, `not_monotone_iterate_bellmanOptVOp_unconditional`,
  `bellmanOptQOp`, `isNormContraction_bellmanOptQOp`, `bellmanOptQFixedPoint`.

## Formalization Notes

- **Section 4.2 (`chapter3.tex:101`)**: The bulleted text states unconditionally that the value
  iteration sequence $f_{n+1} = \mathcal{T}^* f_n$ is monotonically increasing from any starting
  point $f_0 \in \mathcal{V}$. In general this requires $f_0 \le \mathcal{T}^* f_0$
  (`monotone_iterate_bellmanOptVOp_of_le`); without it,
  `not_monotone_iterate_bellmanOptVOp_unconditional` gives an explicit two-state counterexample
  ($r = 0$, $\gamma = 1 / 2$, $f_0 \equiv 1$, yielding $\mathcal{T}^* f_0 \equiv 1 / 2 < 1$).
  See `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Section 4.1: Normed-Space Contractions and Refinement of the Banach Contraction Principle -/

section RefinedBanachContraction
variable {X : Type*} [NormedAddCommGroup X]

/-- A mapping $T : X \to X$ on a normed space is a $\gamma$-contraction if $\gamma \in [0, 1)$ and
$\|T x_1 - T x_2\| \le \gamma \|x_1 - x_2\|$ for all $x_1, x_2 \in X$. -/
def IsNormContraction (γ : ℝ) (T : X → X) : Prop :=
  0 ≤ γ ∧ γ < 1 ∧ ∀ x₁ x₂ : X, ‖T x₁ - T x₂‖ ≤ γ * ‖x₁ - x₂‖

lemma isNormContraction_def (γ : ℝ) (T : X → X) :
    IsNormContraction γ T = (0 ≤ γ ∧ γ < 1 ∧ ∀ x₁ x₂ : X, ‖T x₁ - T x₂‖ ≤ γ * ‖x₁ - x₂‖) := (rfl)

@[simp, grind =] lemma isNormContraction_iff {γ : ℝ} {T : X → X} :
    IsNormContraction γ T ↔ 0 ≤ γ ∧ γ < 1 ∧ ∀ x₁ x₂ : X, ‖T x₁ - T x₂‖ ≤ γ * ‖x₁ - x₂‖ := Iff.rfl

/-- The contraction factor $\gamma$ of a normed-space contraction is nonnegative. -/
lemma IsNormContraction.nonneg {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) : 0 ≤ γ := hT.1

/-- The contraction factor $\gamma$ of a normed-space contraction is strictly less than $1$. -/
lemma IsNormContraction.lt_one {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) : γ < 1 := hT.2.1

/-- Norm-difference bound $\|T x_1 - T x_2\| \le \gamma \|x_1 - x_2\|$ of a $\gamma$-contraction. -/
lemma IsNormContraction.norm_sub_le {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T)
    (x₁ x₂ : X) : ‖T x₁ - T x₂‖ ≤ γ * ‖x₁ - x₂‖ := hT.2.2 x₁ x₂

/-- Every normed-space $\gamma$-contraction satisfies `ContractingWith ⟨γ, hT.nonneg⟩ T`. -/
theorem IsNormContraction.contractingWith {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) :
    ContractingWith (⟨γ, hT.nonneg⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.mpr hT.lt_one, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  change dist (T x₁) (T x₂) ≤ γ * dist x₁ x₂
  simpa only [dist_eq_norm] using hT.norm_sub_le x₁ x₂

/-- Equivalence between `IsNormContraction γ T` and `ContractingWith ⟨γ, hγ⟩ T`. -/
theorem isNormContraction_iff_contractingWith {γ : ℝ} {T : X → X} :
    IsNormContraction γ T ↔ 0 ≤ γ ∧ ∃ hγ : 0 ≤ γ, ContractingWith (⟨γ, hγ⟩ : ℝ≥0) T := by
  refine ⟨fun hT ↦ ⟨hT.nonneg, hT.nonneg, hT.contractingWith⟩, ?_⟩
  rintro ⟨hγ₀, hγ, hK, hLip⟩
  refine ⟨hγ₀, Subtype.mk_lt_mk.mp hK, fun x₁ x₂ ↦ ?_⟩
  have hd : dist (T x₁) (T x₂) ≤ (⟨γ, hγ⟩ : ℝ≥0) * dist x₁ x₂ := hLip.dist_le_mul x₁ x₂
  simpa only [dist_eq_norm, NNReal.coe_mk] using hd

/-- Bridge to Chapter 2: every normed-space $\gamma$-contraction is contractive
(`IsContractive`). -/
theorem IsNormContraction.isContractive {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) :
    IsContractive T :=
  IsContractive.of_contractingWith hT.contractingWith

/-- Every normed-space $\gamma$-contraction is $\gamma$-Lipschitz. -/
theorem IsNormContraction.lipschitzWith {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) :
    LipschitzWith (⟨γ, hT.nonneg⟩ : ℝ≥0) T := hT.contractingWith.2

/-- Every normed-space $\gamma$-contraction is continuous. -/
theorem IsNormContraction.continuous {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) :
    Continuous T := hT.lipschitzWith.continuous

/-- Every normed-space $\gamma$-contraction preserves sequential convergence:
if $x_n \to x$, then $T x_n \to T x$. -/
theorem IsNormContraction.tendsto {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T)
    {x : ℕ → X} {xLim : X} (hx : Filter.Tendsto x Filter.atTop (𝓝 xLim)) :
    Filter.Tendsto (fun n ↦ T (x n)) Filter.atTop (𝓝 (T xLim)) :=
  (hT.continuous.tendsto xLim).comp hx

/-- Norm-convergence preservation: if $\|x_n - x\| \to 0$, then $\|T x_n - T x\| \to 0$. -/
theorem IsNormContraction.tendsto_norm_sub_zero {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T)
    {x : ℕ → X} {xLim : X} (hx : Filter.Tendsto (fun n ↦ ‖x n - xLim‖) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ ‖T (x n) - T xLim‖) Filter.atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (hT.tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hx))

variable [CompleteSpace X]

/-- Unique fixed point $x^* \in X$ of a normed-space $\gamma$-contraction $T$ on a Banach space. -/
def IsNormContraction.fixedPoint {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) : X :=
  hT.contractingWith.fixedPoint T

lemma IsNormContraction.fixedPoint_def {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) :
    hT.fixedPoint = hT.contractingWith.fixedPoint T := (rfl)

/-- The point `hT.fixedPoint` is a fixed point of $T$: $T x^* = x^*$. -/
theorem IsNormContraction.isFixedPt_fixedPoint {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) :
    T hT.fixedPoint = hT.fixedPoint := hT.contractingWith.fixedPoint_isFixedPt

/-- Any fixed point of $T$ coincides with `hT.fixedPoint`. -/
theorem IsNormContraction.eq_fixedPoint_of_isFixedPt {γ : ℝ} {T : X → X}
    (hT : IsNormContraction γ T) {x : X} (hx : T x = x) : x = hT.fixedPoint :=
  hT.contractingWith.fixedPoint_unique hx

/-- Refined Banach Contraction Principle on a Banach space (existence and uniqueness):
every $\gamma$-contraction $T : X \to X$ has a unique fixed point $x^* \in X$. -/
theorem IsNormContraction.existsUnique_fixedPt {γ : ℝ} {T : X → X} (hT : IsNormContraction γ T) :
    ∃! xStar : X, Function.IsFixedPt T xStar :=
  ⟨hT.fixedPoint, hT.isFixedPt_fixedPoint, fun _ hx ↦ hT.eq_fixedPoint_of_isFixedPt hx⟩

/-- One-step contraction of the Picard iterates $x_n = T^{[n]} x_0$ toward $x^*$:
$\|T^{[n+1]} x_0 - x^*\| \le \gamma \|T^{[n]} x_0 - x^*\|$. -/
theorem IsNormContraction.norm_iterate_succ_sub_fixedPoint_le {γ : ℝ} {T : X → X}
    (hT : IsNormContraction γ T) (x₀ : X) (n : ℕ) :
    ‖T^[n + 1] x₀ - hT.fixedPoint‖ ≤ γ * ‖T^[n] x₀ - hT.fixedPoint‖ := by
  calc
    ‖T^[n + 1] x₀ - hT.fixedPoint‖ = ‖T (T^[n] x₀) - T hT.fixedPoint‖ := by
      rw [Function.iterate_succ_apply', hT.isFixedPt_fixedPoint]
    _ ≤ γ * ‖T^[n] x₀ - hT.fixedPoint‖ := hT.norm_sub_le (T^[n] x₀) hT.fixedPoint

/-- Geometric convergence rate $\|T^{[n]} x_0 - x^*\| \le \gamma^n \|x_0 - x^*\|$. -/
theorem IsNormContraction.norm_iterate_sub_fixedPoint_le {γ : ℝ} {T : X → X}
    (hT : IsNormContraction γ T) (x₀ : X) (n : ℕ) :
    ‖T^[n] x₀ - hT.fixedPoint‖ ≤ γ ^ n * ‖x₀ - hT.fixedPoint‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖T^[n + 1] x₀ - hT.fixedPoint‖ ≤ γ * ‖T^[n] x₀ - hT.fixedPoint‖ :=
        hT.norm_iterate_succ_sub_fixedPoint_le x₀ n
      _ ≤ γ * (γ ^ n * ‖x₀ - hT.fixedPoint‖) := mul_le_mul_of_nonneg_left ih hT.nonneg
      _ = γ ^ (n + 1) * ‖x₀ - hT.fixedPoint‖ := by rw [pow_succ', mul_assoc]

/-- A priori geometric error bound
$\|T^{[n]} x_0 - x^*\| \le \frac{\gamma^n}{1 - \gamma} \|T x_0 - x_0\|$. -/
theorem IsNormContraction.apriori_norm_iterate_sub_fixedPoint_le {γ : ℝ} {T : X → X}
    (hT : IsNormContraction γ T) (x₀ : X) (n : ℕ) :
    ‖T^[n] x₀ - hT.fixedPoint‖ ≤ γ ^ n / (1 - γ) * ‖T x₀ - x₀‖ := by
  have h : dist (T^[n] x₀) hT.fixedPoint ≤ dist x₀ (T x₀) * γ ^ n / (1 - γ) :=
    hT.contractingWith.apriori_dist_iterate_fixedPoint_le x₀ n
  rw [dist_eq_norm, dist_comm x₀ (T x₀), dist_eq_norm] at h
  exact h.trans_eq (by ring)

/-- For every $x_0 \in X$, the iterates $x_n = T^{[n]} x_0$ converge to the unique fixed point
$x^*$. -/
theorem IsNormContraction.tendsto_iterate_fixedPoint {γ : ℝ} {T : X → X}
    (hT : IsNormContraction γ T) (x₀ : X) :
    Filter.Tendsto (fun n ↦ T^[n] x₀) Filter.atTop (𝓝 hT.fixedPoint) :=
  hT.contractingWith.tendsto_iterate_fixedPoint x₀

/-- For every $x_0 \in X$, the norm error $\|T^{[n]} x_0 - x^*\|$ converges to $0$. -/
theorem IsNormContraction.tendsto_norm_iterate_sub_fixedPoint {γ : ℝ} {T : X → X}
    (hT : IsNormContraction γ T) (x₀ : X) :
    Filter.Tendsto (fun n ↦ ‖T^[n] x₀ - hT.fixedPoint‖) Filter.atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (hT.tendsto_iterate_fixedPoint x₀)

end RefinedBanachContraction

/-! ### Section 4.2: Value-Function Banach Spaces and Bellman Optimality Operators -/

section ValueBanachSpaces

/-- On any finite nonempty domain $\alpha$, the canonical supremum norm on $\alpha \to \mathbb{R}$
equals $\max_{a \in \alpha} |f(a)|$. -/
theorem norm_pi_eq_sup' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ‖f‖ = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |f a|) := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun a ↦ ?_
    · obtain ⟨a₀⟩ := ‹Nonempty α›
      exact (abs_nonneg (f a₀)).trans (Finset.le_sup' (fun a ↦ |f a|) (Finset.mem_univ a₀))
    · simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun b ↦ |f b|) (Finset.mem_univ a)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm f a

/-- Supremum norm formula $\|v\|_\infty = \max_{s \in S} |v(s)|$ on $\mathcal{V} = (S \to
\mathbb{R})$. -/
theorem norm_stateValue_eq_sup' {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |v s|) := norm_pi_eq_sup' v

/-- Supremum norm formula $\|q\|_\infty = \max_{(s, a) \in S \times A} |q(s, a)|$ on
$\mathcal{Q} = (S \times A \to \mathbb{R})$. -/
theorem norm_actionValue_eq_sup' {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (q : S × A → ℝ) :
    ‖q‖ = Finset.univ.sup' Finset.univ_nonempty (fun sa : S × A ↦ |q sa|) := norm_pi_eq_sup' q

/-- One-sided finite maximum-difference bound $\max_a F(a) - \max_a G(a) \le \max_a (F(a) -
G(a))$. -/
theorem sup'_sub_sup'_le {α : Type*} [Fintype α] [Nonempty α] (F G : α → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty F - Finset.univ.sup' Finset.univ_nonempty G ≤
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ F a - G a) := by
  rw [sub_le_iff_le_add]
  refine Finset.sup'_le Finset.univ_nonempty F fun a ha ↦ ?_
  linarith [Finset.le_sup' (fun b ↦ F b - G b) ha, Finset.le_sup' G ha]

/-- Absolute finite maximum-difference inequality
$|\max_a F(a) - \max_a G(a)| \le \max_a |F(a) - G(a)|$. -/
theorem abs_sup'_sub_sup'_le {α : Type*} [Fintype α] [Nonempty α] (F G : α → ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty F - Finset.univ.sup' Finset.univ_nonempty G| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |F a - G a|) := by
  rw [abs_le]; constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add']
    refine (sup'_sub_sup'_le G F).trans (Finset.sup'_le Finset.univ_nonempty _ fun a ha ↦ ?_)
    calc
      G a - F a ≤ |G a - F a| := le_abs_self (G a - F a)
      _ = |F a - G a| := abs_sub_comm (G a) (F a)
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ |F b - G b|) :=
        Finset.le_sup' (fun b ↦ |F b - G b|) ha
  · refine (sup'_sub_sup'_le F G).trans (Finset.sup'_le Finset.univ_nonempty _ fun a ha ↦ ?_)
    exact (le_abs_self (F a - G a)).trans (Finset.le_sup' (fun b ↦ |F b - G b|) ha)

/-- General Blackwell contraction lemma on finite function spaces: any monotone operator $T$
satisfying $T(f + c \mathbf{1}) = T f + \gamma c \mathbf{1}$ with $\gamma \ge 0$ satisfies
$\|T u - T v\|_\infty \le \gamma \|u - v\|_\infty$. -/
theorem norm_op_sub_le_of_mono_add_const {α : Type*} [Fintype α] {T : (α → ℝ) → (α → ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hmono : Monotone T)
    (hshift : ∀ (f : α → ℝ) (c : ℝ), T (f + Function.const α c) = T f + Function.const α (γ * c))
    (u v : α → ℝ) : ‖T u - T v‖ ≤ γ * ‖u - v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (u - v)))).mpr fun x ↦ ?_
  have huv : u ≤ v + Function.const α ‖u - v‖ := fun x' ↦ by
    have hn : ‖(u - v) x'‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) x'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (u x' - v x')]
  have hvu : v ≤ u + Function.const α ‖u - v‖ := fun x' ↦ by
    have hn : ‖(u - v) x'‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) x'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (v x' - u x')]
  have hup := hmono huv x; have hlo := hmono hvu x
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

end ValueBanachSpaces

section BellmanOptVOperator
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Bellman optimality operator $\mathcal{T}^*_v : \mathcal{V} \to \mathcal{V}$ for state-value
functions: $(\mathcal{T}^*_v f)(s) = \max_{a \in A} [r(s, a) + \gamma \sum_{s' \in S}
P(s' \mid s, a) f(s')]$. -/
def bellmanOptVOp (γ : ℝ) (f : S → ℝ) : S → ℝ := ProbabilityTheory.optBellmanOp P r γ f

lemma bellmanOptVOp_def (γ : ℝ) (f : S → ℝ) :
    bellmanOptVOp P r γ f = ProbabilityTheory.optBellmanOp P r γ f := (rfl)

/-- Expression of `bellmanOptVOp` in terms of `ProbabilityTheory.bellmanActionVal`. -/
lemma bellmanOptVOp_apply_bellmanActionVal (γ : ℝ) (f : S → ℝ) (s : S) :
    bellmanOptVOp P r γ f s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ ProbabilityTheory.bellmanActionVal P r γ f s a) :=
  ProbabilityTheory.optBellmanOp_apply P r γ f s

/-- Pointwise evaluation formula for `bellmanOptVOp`. -/
@[simp, grind =] lemma bellmanOptVOp_apply (γ : ℝ) (f : S → ℝ) (s : S) :
    bellmanOptVOp P r γ f s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ r s a + γ * ∑ s' : S, (P s a s').toReal * f s') := by
  rw [bellmanOptVOp_apply_bellmanActionVal]; simp_rw [ProbabilityTheory.bellmanActionVal_def]

/-- Supremum-norm Lipschitz bound $\|\mathcal{T}^*_v u - \mathcal{T}^*_v v\|_\infty \le
\gamma \|u - v\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_bellmanOptVOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (u v : S → ℝ) :
    ‖bellmanOptVOp P r γ u - bellmanOptVOp P r γ v‖ ≤ γ * ‖u - v‖ :=
  ProbabilityTheory.norm_optBellmanOp_sub_le P r hγ₀ u v

/-- For $\gamma \in [0, 1)$, $\mathcal{T}^*_v$ is a $\gamma$-contraction on $S \to \mathbb{R}$. -/
theorem isNormContraction_bellmanOptVOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsNormContraction γ (bellmanOptVOp P r γ) := ⟨hγ₀, hγ₁, norm_bellmanOptVOp_sub_le P r hγ₀⟩

/-- For $\gamma \ge 0$, $\mathcal{T}^*_v$ is monotonic: $u \le v \implies \mathcal{T}^*_v u \le
\mathcal{T}^*_v v$. -/
theorem bellmanOptVOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (bellmanOptVOp P r γ) :=
  ProbabilityTheory.optBellmanOp_mono P r hγ₀

/-- Unique optimal state-value fixed point $v^* \in \mathcal{V}$ of $\mathcal{T}^*_v$ for
$\gamma \in [0, 1)$. -/
def bellmanOptVFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  ProbabilityTheory.optValue P r hγ₀ hγ₁

lemma bellmanOptVFixedPoint_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptVFixedPoint P r hγ₀ hγ₁ = ProbabilityTheory.optValue P r hγ₀ hγ₁ := (rfl)

/-- Identification of `bellmanOptVFixedPoint` with the Banach fixed point of
`isNormContraction_bellmanOptVOp`. -/
lemma bellmanOptVFixedPoint_eq_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptVFixedPoint P r hγ₀ hγ₁ =
      (isNormContraction_bellmanOptVOp P r hγ₀ hγ₁).fixedPoint :=
  (ProbabilityTheory.optValue_unique P r hγ₀ hγ₁
    (isNormContraction_bellmanOptVOp P r hγ₀ hγ₁).isFixedPt_fixedPoint).symm

/-- Bridge identifying `bellmanOptVFixedPoint` with `optimalStateValueFn`. -/
theorem bellmanOptVFixedPoint_eq_optimalStateValueFn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptVFixedPoint P r hγ₀ hγ₁ = optimalStateValueFn P r hγ₀ hγ₁ := by
  rw [bellmanOptVFixedPoint_def, optimalStateValueFn_def]

/-- Bellman optimality fixed-point equation $\mathcal{T}^*_v v^* = v^*$. -/
@[simp, grind =] theorem bellmanOptVOp_bellmanOptVFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptVOp P r γ (bellmanOptVFixedPoint P r hγ₀ hγ₁) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ :=
  ProbabilityTheory.optBellmanOp_optValue P r hγ₀ hγ₁

/-- Uniqueness of the fixed point $v^*$ of $\mathcal{T}^*_v$. -/
theorem bellmanOptVFixedPoint_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : bellmanOptVOp P r γ v = v) : v = bellmanOptVFixedPoint P r hγ₀ hγ₁ :=
  ProbabilityTheory.optValue_unique P r hγ₀ hγ₁ hv

/-- Geometric convergence rate $\|(\mathcal{T}^*_v)^{[n]} f_0 - v^*\|_\infty \le
\gamma^n \|f_0 - v^*\|_\infty$ of value iteration. -/
theorem norm_iterate_bellmanOptVOp_sub_fixedPoint_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f₀ : S → ℝ) (n : ℕ) :
    ‖(bellmanOptVOp P r γ)^[n] f₀ - bellmanOptVFixedPoint P r hγ₀ hγ₁‖ ≤
      γ ^ n * ‖f₀ - bellmanOptVFixedPoint P r hγ₀ hγ₁‖ := by
  rw [bellmanOptVFixedPoint_eq_fixedPoint]
  exact (isNormContraction_bellmanOptVOp P r hγ₀ hγ₁).norm_iterate_sub_fixedPoint_le f₀ n

/-- Value iteration $f_n = (\mathcal{T}^*_v)^{[n]} f_0$ converges to $v^*$ for every $f_0 \in
\mathcal{V}$. -/
theorem tendsto_iterate_bellmanOptVOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f₀ : S → ℝ) :
    Filter.Tendsto (fun n ↦ (bellmanOptVOp P r γ)^[n] f₀) Filter.atTop
      (𝓝 (bellmanOptVFixedPoint P r hγ₀ hγ₁)) := by
  rw [bellmanOptVFixedPoint_eq_fixedPoint]
  exact (isNormContraction_bellmanOptVOp P r hγ₀ hγ₁).tendsto_iterate_fixedPoint f₀

/-- When $f_0 \le \mathcal{T}^*_v f_0$, the sequence $n \mapsto (\mathcal{T}^*_v)^{[n]} f_0$ is
monotonically non-decreasing. -/
theorem monotone_iterate_bellmanOptVOp_of_le {γ : ℝ} (hγ₀ : 0 ≤ γ) {f₀ : S → ℝ}
    (hf₀ : f₀ ≤ bellmanOptVOp P r γ f₀) :
    Monotone (fun n ↦ (bellmanOptVOp P r γ)^[n] f₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simpa using hf₀
  | succ n ih =>
    rw [Function.iterate_succ_apply' (bellmanOptVOp P r γ) n f₀,
      Function.iterate_succ_apply' (bellmanOptVOp P r γ) (n + 1) f₀]
    exact bellmanOptVOp_mono P r hγ₀ ih

end BellmanOptVOperator

section NonMonotoneCounterexample

/-- Explicit counterexample to the unconditional monotonicity claim (`chapter3.tex:101`):
even for a two-state discounted MDP with zero rewards and $\gamma = 1 / 2$, initializing at
$f_0 \equiv 1$ yields $(\mathcal{T}^*_v)^1 f_0 \equiv 1 / 2 < 1 = (\mathcal{T}^*_v)^0 f_0$, so
$n \mapsto (\mathcal{T}^*_v)^{[n]} f_0$ is not monotonically increasing unless $f_0 \le
\mathcal{T}^*_v f_0$. -/
theorem not_monotone_iterate_bellmanOptVOp_unconditional :
    ∃ (M : MDP (Fin 2) (Fin 2)) (f₀ : Fin 2 → ℝ),
      ¬ Monotone (fun n ↦ (bellmanOptVOp M.P M.reward M.γ)^[n] f₀) := by
  let M : MDP (Fin 2) (Fin 2) :=
    { P := fun _ _ ↦ PMF.pure 0, rTrans := fun _ _ _ ↦ 0,
      γ := 1 / 2, γ_nonneg := by norm_num, γ_lt_one := by norm_num }
  have hr : ∀ s a : Fin 2, M.reward s a = 0 := fun s a ↦ by
    simpa [M] using M.reward_of_nextState_indep (fun _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ rfl) s a
  refine ⟨M, fun _ ↦ 1, fun hmono ↦ ?_⟩
  have h01 := hmono (Nat.zero_le 1) (0 : Fin 2)
  have h1 : (bellmanOptVOp M.P M.reward M.γ)^[1] (fun _ ↦ 1) (0 : Fin 2) = 1 / 2 := by
    rw [Function.iterate_one, bellmanOptVOp_apply]
    have hconst : (fun a : Fin 2 ↦ M.reward 0 a +
        M.γ * ∑ s' : Fin 2, (M.P 0 a s').toReal * 1) = fun _ ↦ 1 / 2 := by
      ext a
      rw [hr 0 a, Fin.sum_univ_two]
      simp [M, PMF.pure_apply]
    rw [hconst]
    exact Finset.sup'_const Finset.univ_nonempty (1 / 2 : ℝ)
  dsimp only at h01
  rw [Function.iterate_zero_apply, h1] at h01
  norm_num at h01

end NonMonotoneCounterexample

section BoundedRealFnBellmanOptV
variable {S A : Type*} (P : S → A → PMF S) (r : S → A → ℝ)

private lemma summable_pmf_toReal_mul (p : PMF S) (f : BoundedRealFn S) :
    Summable (fun s' : S ↦ (p s').toReal * f s') := by
  refine Summable.of_norm_bounded ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right ‖f‖)
    fun s' ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f s')
    ENNReal.toReal_nonneg

private lemma pmf_tsum_toReal_eq_one (p : PMF S) : ∑' s' : S, (p s').toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun s' ↦ p.apply_ne_top s', p.tsum_coe, ENNReal.toReal_one]

private lemma abs_tsum_pmf_toReal_mul_le (p : PMF S) (f : BoundedRealFn S) :
    |∑' s' : S, (p s').toReal * f s'| ≤ ‖f‖ := by
  have hs := summable_pmf_toReal_mul p f
  have hnorm : Summable (fun s' : S ↦ ‖(p s').toReal * f s'‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
      (ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right ‖f‖ |>.of_nonneg_of_le
        (fun _ ↦ by positivity) fun s' ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f s')
          ENNReal.toReal_nonneg
  calc
    |∑' s' : S, (p s').toReal * f s'| = ‖∑' s' : S, (p s').toReal * f s'‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' s' : S, ‖(p s').toReal * f s'‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' s' : S, (p s').toReal * ‖f‖ := by
        refine Summable.tsum_le_tsum (fun s' ↦ ?_) hnorm
          ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right ‖f‖)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f s')
          ENNReal.toReal_nonneg
    _ = (∑' s' : S, (p s').toReal) * ‖f‖ :=
        (ENNReal.summable_toReal p.tsum_coe_ne_top).tsum_mul_right ‖f‖
    _ = ‖f‖ := by rw [pmf_tsum_toReal_eq_one p, one_mul]

/-- Infinite-state action-value expression
$r(s, a) + \gamma \sum'_{s'} P(s' \mid s, a)\,f(s')$ on `BoundedRealFn S`. -/
def boundedBellmanActionVal (γ : ℝ) (f : BoundedRealFn S) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑' s' : S, (P s a s').toReal * f s'

lemma boundedBellmanActionVal_def (γ : ℝ) (f : BoundedRealFn S) (s : S) (a : A) :
    boundedBellmanActionVal P r γ f s a = r s a + γ * ∑' s' : S, (P s a s').toReal * f s' :=
  (rfl)

variable [Fintype A] [Nonempty A]

/-- Pointwise Bellman optimality evaluation over arbitrary (possibly infinite) state spaces `S`
on `BoundedRealFn S`. -/
def boundedBellmanOptVOpFun (γ : ℝ) (f : BoundedRealFn S) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ boundedBellmanActionVal P r γ f s a)

private lemma memℓp_boundedBellmanOptVOpFun (γ : ℝ)
    (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) (f : BoundedRealFn S) :
    Memℓp (boundedBellmanOptVOpFun P r γ f) ⊤ := by
  obtain ⟨R, hR⟩ := hbdd
  rw [memℓp_infty_real_iff]
  refine ⟨max R 0 + |γ| * ‖f‖, fun s ↦ ?_⟩
  rw [boundedBellmanOptVOpFun, abs_le]
  constructor
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    have ha₀ := Finset.le_sup' (fun a : A ↦ boundedBellmanActionVal P r γ f s a)
      (Finset.mem_univ a₀)
    rw [boundedBellmanActionVal_def] at ha₀
    have hr := (neg_le_abs (r s a₀)).trans (hR s a₀) |>.trans (le_max_left R 0)
    have hmul : |γ * ∑' s' : S, (P s a₀ s').toReal * f s'| ≤ |γ| * ‖f‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_tsum_pmf_toReal_mul_le (P s a₀) f) (abs_nonneg γ)
    linarith [(neg_le_abs _).trans hmul]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [boundedBellmanActionVal_def]
    have hr := (le_abs_self (r s a)).trans (hR s a) |>.trans (le_max_left R 0)
    have hmul : |γ * ∑' s' : S, (P s a s').toReal * f s'| ≤ |γ| * ‖f‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_tsum_pmf_toReal_mul_le (P s a) f) (abs_nonneg γ)
    linarith [(le_abs_self _).trans hmul]

/-- Bellman optimality operator $\mathcal{T}^*_v : \mathcal{V} \to \mathcal{V}$ on the Banach
space `BoundedRealFn S` (`lp (fun _ : S ↦ ℝ) ⊤`) for arbitrary (possibly infinite) state spaces `S`
and bounded reward functions (`chapter3.tex:34, 49–53`). -/
def boundedBellmanOptVOp (γ : ℝ) (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R)
    (f : BoundedRealFn S) : BoundedRealFn S :=
  ⟨boundedBellmanOptVOpFun P r γ f, memℓp_boundedBellmanOptVOpFun P r γ hbdd f⟩

@[simp, grind =] lemma boundedBellmanOptVOp_apply (γ : ℝ)
    (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) (f : BoundedRealFn S) (s : S) :
    boundedBellmanOptVOp P r γ hbdd f s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ r s a + γ * ∑' s' : S, (P s a s').toReal * f s') := (rfl)

/-- Supremum-norm contraction bound on `BoundedRealFn S` over arbitrary state spaces `S`:
$\|\mathcal{T}^*_v u - \mathcal{T}^*_v v\|_\infty \le \gamma \|u - v\|_\infty$. -/
theorem norm_boundedBellmanOptVOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) (u v : BoundedRealFn S) :
    ‖boundedBellmanOptVOp P r γ hbdd u - boundedBellmanOptVOp P r γ hbdd v‖ ≤ γ * ‖u - v‖ := by
  refine lp.norm_le_of_forall_le (mul_nonneg hγ₀ (norm_nonneg (u - v))) fun s ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, boundedBellmanOptVOp_apply,
    boundedBellmanOptVOp_apply]
  refine (abs_sup'_sub_sup'_le _ _).trans (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
  have hu := summable_pmf_toReal_mul (P s a) u
  have hv := summable_pmf_toReal_mul (P s a) v
  have hsub : (r s a + γ * ∑' s' : S, (P s a s').toReal * u s') -
      (r s a + γ * ∑' s' : S, (P s a s').toReal * v s') =
      γ * ∑' s' : S, (P s a s').toReal * (u - v) s' := by
    rw [show ∑' s' : S, (P s a s').toReal * (u - v) s' =
        ∑' s' : S, ((P s a s').toReal * u s' - (P s a s').toReal * v s') from by
      congr 1; ext s'; rw [lp.coeFn_sub, Pi.sub_apply, mul_sub]]
    rw [hu.tsum_sub hv]
    ring
  rw [hsub, abs_mul, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left (abs_tsum_pmf_toReal_mul_le (P s a) (u - v)) hγ₀

/-- On `BoundedRealFn S` over any (possibly infinite) state space `S`, the Bellman optimality
operator $\mathcal{T}^*_v$ is a $\gamma$-contraction for $\gamma \in [0, 1)$. -/
theorem isNormContraction_boundedBellmanOptVOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) :
    IsNormContraction γ (boundedBellmanOptVOp P r γ hbdd) :=
  ⟨hγ₀, hγ₁, norm_boundedBellmanOptVOp_sub_le P r hγ₀ hbdd⟩

/-- Unique optimal state-value fixed point $v^* \in \mathcal{V}$ in `BoundedRealFn S` over an
arbitrary (possibly infinite) state space `S`. -/
def boundedBellmanOptVFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) : BoundedRealFn S :=
  (isNormContraction_boundedBellmanOptVOp P r hγ₀ hγ₁ hbdd).fixedPoint

@[simp, grind =] theorem boundedBellmanOptVOp_boundedBellmanOptVFixedPoint {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) :
    boundedBellmanOptVOp P r γ hbdd (boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd) =
      boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd :=
  (isNormContraction_boundedBellmanOptVOp P r hγ₀ hγ₁ hbdd).isFixedPt_fixedPoint

/-- Uniqueness of the fixed point in `BoundedRealFn S` over arbitrary state spaces `S`. -/
theorem boundedBellmanOptVFixedPoint_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) {v : BoundedRealFn S}
    (hv : boundedBellmanOptVOp P r γ hbdd v = v) :
    v = boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd :=
  (isNormContraction_boundedBellmanOptVOp P r hγ₀ hγ₁ hbdd).eq_fixedPoint_of_isFixedPt hv

/-- Iterate convergence in `BoundedRealFn S` to `boundedBellmanOptVFixedPoint`. -/
theorem tendsto_iterate_boundedBellmanOptVOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) (f₀ : BoundedRealFn S) :
    Filter.Tendsto (fun n ↦ (boundedBellmanOptVOp P r γ hbdd)^[n] f₀) Filter.atTop
      (𝓝 (boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd)) :=
  (isNormContraction_boundedBellmanOptVOp P r hγ₀ hγ₁ hbdd).tendsto_iterate_fixedPoint f₀

/-- Compatibility on finite state spaces: the `BoundedRealFn S` fixed point agrees pointwise with
`bellmanOptVFixedPoint`. -/
theorem boundedBellmanOptVFixedPoint_eq_bellmanOptVFixedPoint [Fintype S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hbdd : ∃ R : ℝ, ∀ s a, |r s a| ≤ R) (s : S) :
    boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd s = bellmanOptVFixedPoint P r hγ₀ hγ₁ s := by
  have hfix : bellmanOptVOp P r γ (fun s' ↦ boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd s') =
      fun s' ↦ boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd s' := by
    ext s'
    have hpt := congr_arg (fun f : BoundedRealFn S ↦ f s')
      (boundedBellmanOptVOp_boundedBellmanOptVFixedPoint P r hγ₀ hγ₁ hbdd)
    rw [boundedBellmanOptVOp_apply] at hpt
    simpa [bellmanOptVOp_apply, tsum_fintype] using hpt
  exact congr_fun (bellmanOptVFixedPoint_unique P r hγ₀ hγ₁ hfix) s

end BoundedRealFnBellmanOptV

section BellmanOptQOperator
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Bellman optimality operator $\mathcal{T}^*_Q : \mathcal{Q} \to \mathcal{Q}$ for action-value
functions: $(\mathcal{T}^*_Q f)(s, a) = r(s, a) + \gamma \sum_{s' \in S} P(s' \mid s, a)
\max_{a' \in A} f(s', a')$. -/
def bellmanOptQOp (γ : ℝ) (f : S × A → ℝ) : S × A → ℝ :=
  ProbabilityTheory.optQBellmanOp P r γ f

lemma bellmanOptQOp_def (γ : ℝ) (f : S × A → ℝ) :
    bellmanOptQOp P r γ f = ProbabilityTheory.optQBellmanOp P r γ f := (rfl)

/-- Pointwise relation between `bellmanOptQOp` and `ProbabilityTheory.bellmanActionVal`. -/
lemma bellmanOptQOp_eq_bellmanActionVal (γ : ℝ) (f : S × A → ℝ) (s : S) (a : A) :
    bellmanOptQOp P r γ f (s, a) =
      ProbabilityTheory.bellmanActionVal P r γ
        (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ f (s', a'))) s a :=
  ProbabilityTheory.optQBellmanOp_apply P r γ f (s, a)

@[simp, grind =] lemma bellmanOptQOp_apply (γ : ℝ) (f : S × A → ℝ) (sa : S × A) :
    bellmanOptQOp P r γ f sa = r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ f (s', a')) := by
  rw [bellmanOptQOp_eq_bellmanActionVal, ProbabilityTheory.bellmanActionVal_def]

/-- For $\gamma \ge 0$, $\mathcal{T}^*_Q$ is monotonic: $u \le v \implies \mathcal{T}^*_Q u \le
\mathcal{T}^*_Q v$. -/
theorem bellmanOptQOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) : Monotone (bellmanOptQOp P r γ) :=
  ProbabilityTheory.optQBellmanOp_mono P r hγ₀

/-- Constant-shift equivariance $\mathcal{T}^*_Q(f + c\,\mathbf{1}_{S \times A}) =
\mathcal{T}^*_Q f + \gamma c\,\mathbf{1}_{S \times A}$. -/
theorem bellmanOptQOp_add_const (γ : ℝ) (f : S × A → ℝ) (c : ℝ) :
    bellmanOptQOp P r γ (f + Function.const (S × A) c) =
      bellmanOptQOp P r γ f + Function.const (S × A) (γ * c) :=
  ProbabilityTheory.optQBellmanOp_add_const P r γ f c

/-- Supremum-norm Lipschitz bound $\|\mathcal{T}^*_Q u - \mathcal{T}^*_Q v\|_\infty \le
\gamma \|u - v\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_bellmanOptQOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (u v : S × A → ℝ) :
    ‖bellmanOptQOp P r γ u - bellmanOptQOp P r γ v‖ ≤ γ * ‖u - v‖ :=
  ProbabilityTheory.norm_optQBellmanOp_sub_le P r hγ₀ u v

/-- For $\gamma \in [0, 1)$, $\mathcal{T}^*_Q$ is a $\gamma$-contraction on $S \times A \to
\mathbb{R}$. -/
theorem isNormContraction_bellmanOptQOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsNormContraction γ (bellmanOptQOp P r γ) := ⟨hγ₀, hγ₁, norm_bellmanOptQOp_sub_le P r hγ₀⟩

/-- Unique optimal action-value fixed point $q^* \in \mathcal{Q}$ of $\mathcal{T}^*_Q$ for
$\gamma \in [0, 1)$. -/
def bellmanOptQFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  ProbabilityTheory.optQValue P r hγ₀ hγ₁

lemma bellmanOptQFixedPoint_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptQFixedPoint P r hγ₀ hγ₁ = ProbabilityTheory.optQValue P r hγ₀ hγ₁ := (rfl)

/-- Identification of `bellmanOptQFixedPoint` with the Banach fixed point of
`isNormContraction_bellmanOptQOp`. -/
lemma bellmanOptQFixedPoint_eq_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptQFixedPoint P r hγ₀ hγ₁ =
      (isNormContraction_bellmanOptQOp P r hγ₀ hγ₁).fixedPoint :=
  (ProbabilityTheory.optQValue_unique P r hγ₀ hγ₁
    (isNormContraction_bellmanOptQOp P r hγ₀ hγ₁).isFixedPt_fixedPoint).symm

/-- Action-value Bellman optimality fixed-point equation $\mathcal{T}^*_Q q^* = q^*$. -/
@[simp, grind =] theorem bellmanOptQOp_bellmanOptQFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOptQOp P r γ (bellmanOptQFixedPoint P r hγ₀ hγ₁) =
      bellmanOptQFixedPoint P r hγ₀ hγ₁ :=
  ProbabilityTheory.optQBellmanOp_optQValue P r hγ₀ hγ₁

/-- Uniqueness of the fixed point $q^*$ of $\mathcal{T}^*_Q$. -/
theorem bellmanOptQFixedPoint_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {q : S × A → ℝ}
    (hq : bellmanOptQOp P r γ q = q) : q = bellmanOptQFixedPoint P r hγ₀ hγ₁ :=
  ProbabilityTheory.optQValue_unique P r hγ₀ hγ₁ hq

/-- Geometric convergence rate $\|(\mathcal{T}^*_Q)^{[n]} q_0 - q^*\|_\infty \le
\gamma^n \|q_0 - q^*\|_\infty$ of action-value iteration. -/
theorem norm_iterate_bellmanOptQOp_sub_fixedPoint_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (q₀ : S × A → ℝ) (n : ℕ) :
    ‖(bellmanOptQOp P r γ)^[n] q₀ - bellmanOptQFixedPoint P r hγ₀ hγ₁‖ ≤
      γ ^ n * ‖q₀ - bellmanOptQFixedPoint P r hγ₀ hγ₁‖ := by
  rw [bellmanOptQFixedPoint_eq_fixedPoint]
  exact (isNormContraction_bellmanOptQOp P r hγ₀ hγ₁).norm_iterate_sub_fixedPoint_le q₀ n

/-- Action-value iteration $q_n = (\mathcal{T}^*_Q)^{[n]} q_0$ converges to $q^*$ for every
$q_0 \in \mathcal{Q}$. -/
theorem tendsto_iterate_bellmanOptQOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (q₀ : S × A → ℝ) :
    Filter.Tendsto (fun n ↦ (bellmanOptQOp P r γ)^[n] q₀) Filter.atTop
      (𝓝 (bellmanOptQFixedPoint P r hγ₀ hγ₁)) :=
  ProbabilityTheory.tendsto_iterate_optQBellmanOp P r hγ₀ hγ₁ q₀

/-- State-action optimality duality: $q^*(s, a)$ equals `bellmanActionVal` of $v^*$. -/
theorem bellmanOptQFixedPoint_eq_bellmanActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) =
      ProbabilityTheory.bellmanActionVal P r γ (bellmanOptVFixedPoint P r hγ₀ hγ₁) s a :=
  ProbabilityTheory.optQValue_eq_bellmanActionVal P r hγ₀ hγ₁ (s, a)

/-- Explicit expansion $q^*(s, a) = r(s, a) + \gamma \sum_{s' \in S} P(s' \mid s, a) v^*(s')$. -/
theorem bellmanOptQFixedPoint_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) =
      r s a + γ * ∑ s' : S, (P s a s').toReal * bellmanOptVFixedPoint P r hγ₀ hγ₁ s' := by
  rw [bellmanOptQFixedPoint_eq_bellmanActionVal, ProbabilityTheory.bellmanActionVal_def]

/-- Taking the action maximum of $q^*(s, a)$ recovers $v^*(s)$: $\max_{a \in A} q^*(s, a) =
v^*(s)$. -/
theorem sup'_bellmanOptQFixedPoint_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : A ↦ bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a)) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ s :=
  ProbabilityTheory.sup'_optQValue_eq_optValue P r hγ₀ hγ₁ s

/-- Bridge identifying `bellmanOptQFixedPoint` at `(s, a)` with `optimalActionValueFn`. -/
theorem bellmanOptQFixedPoint_eq_optimalActionValueFn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) (a : A) :
    bellmanOptQFixedPoint P r hγ₀ hγ₁ (s, a) = optimalActionValueFn P r hγ₀ hγ₁ s a := by
  rw [bellmanOptQFixedPoint_eq_bellmanActionVal, optimalActionValueFn_def,
    bellmanOptVFixedPoint_eq_optimalStateValueFn]

end BellmanOptQOperator

section MDPBellmanOptimalityBridge
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)

/-- For any finite `MDP`, its state-value Bellman optimality operator is a `M.γ`-contraction. -/
theorem MDP.isNormContraction_bellmanOptVOp :
    IsNormContraction M.γ (bellmanOptVOp M.P M.reward M.γ) :=
  Papers.arxiv_2410_03706.isNormContraction_bellmanOptVOp M.P M.reward M.γ_nonneg M.γ_lt_one

/-- For any finite `MDP`, its action-value Bellman optimality operator is a `M.γ`-contraction. -/
theorem MDP.isNormContraction_bellmanOptQOp :
    IsNormContraction M.γ (bellmanOptQOp M.P M.reward M.γ) :=
  Papers.arxiv_2410_03706.isNormContraction_bellmanOptQOp M.P M.reward M.γ_nonneg M.γ_lt_one

/-- For any finite `MDP`, `bellmanOptVFixedPoint` agrees with `optimalStateValueFn`. -/
theorem MDP.bellmanOptVFixedPoint_eq_optimalStateValueFn :
    bellmanOptVFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one =
      optimalStateValueFn M.P M.reward M.γ_nonneg M.γ_lt_one :=
  Papers.arxiv_2410_03706.bellmanOptVFixedPoint_eq_optimalStateValueFn
    M.P M.reward M.γ_nonneg M.γ_lt_one

end MDPBellmanOptimalityBridge

end Papers.arxiv_2410_03706
end
end
