module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.ConsensusTBGConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.Gradient

/-!
# KKT Stationarity and Optimality Corollaries

Formalization of Corollaries 4.10 (`\label{c14}`, `pre9.4.tex:791-806`), 4.13 (`\label{c9}`,
`pre9.4.tex:922-938`), and 4.14 (`\label{C7}`, `pre9.4.tex:1025-1027`) of `arXiv:2409.03188`:
static KKT-to-optimality and local optimality implications (`rapKKT_implies_*`,
`consensusKKT_implies_*`), equilibrium-to-KKT neighborhood corollaries
(`rap_genSmooth_neighborhood_kkt_optimality`, `consensus_genSmooth_neighborhood_kkt_optimality`),
end-to-end IVP KKT/optimality theorems for MAS (4.11) under constant, generalized TBG, and
`[0, t_p)` TBG gains, an unconditional strongly convex uniqueness witness, and a non-convex
locally convex constrained KKT witness.
-/

public section

namespace Papers.arxiv_2409_03188

open Filter Matrix
open scoped Topology

section OptimalityCorollaries

private lemma hasDerivAt_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} {z₁ : E} (hdAt : DifferentiableAt ℝ g z₁) (z₂ : E) :
    HasDerivAt (g ∘ fun t : ℝ ↦ z₁ + t • (z₂ - z₁)) (inner ℝ (gradient g z₁) (z₂ - z₁)) 0 := by
  have hf := hdAt.hasGradientAt.hasFDerivAt
  have hlin : HasDerivAt (fun t : ℝ ↦ z₁ + t • (z₂ - z₁)) (z₂ - z₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z₂ - z₁)).const_add z₁
  have h0 : (fun t : ℝ ↦ z₁ + t • (z₂ - z₁)) 0 = z₁ := by simp
  rw [← h0] at hf
  simpa [h0, InnerProductSpace.toDual_apply_apply] using hf.comp_hasDerivAt 0 hlin

private lemma seg_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z₁ z₂ : E) {a b u v : ℝ} (huv : u + v = 1) : z₁ + (u * a + v * b) • (z₂ - z₁) =
      u • (z₁ + a • (z₂ - z₁)) + v • (z₁ + b • (z₂ - z₁)) := by
  calc z₁ + (u * a + v * b) • (z₂ - z₁)
      = (u + v) • z₁ + (u * a + v * b) • (z₂ - z₁) := by rw [huv, one_smul]
    _ = u • (z₁ + a • (z₂ - z₁)) + v • (z₁ + b • (z₂ - z₁)) := by module

private lemma convexOn_inner_gradient_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hc : ConvexOn ℝ Set.univ g) (hd : Differentiable ℝ g)
    (z₁ z₂ : E) : g z₁ + inner ℝ (gradient g z₁) (z₂ - z₁) ≤ g z₂ := by
  let γ : ℝ → E := fun t ↦ z₁ + t • (z₂ - z₁)
  have hγc : ConvexOn ℝ Set.univ (g ∘ γ) := ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ by
    change g (γ (u * a + v * b)) ≤ u * g (γ a) + v * g (γ b); dsimp only [γ]
    rw [seg_affine z₁ z₂ huv]; exact hc.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv⟩
  have hsl := hγc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one (hasDerivAt_segment (hd z₁) z₂)
  simp only [slope_def_field, Function.comp_apply, γ, zero_smul, add_zero, one_smul,
    add_sub_cancel, sub_zero, div_one] at hsl; linarith

private lemma convexOn_ball_inner_gradient_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {c : E} {r : ℝ} (hr : 0 < r)
    (hc : ConvexOn ℝ (Metric.ball c r) g) (hdAt : DifferentiableAt ℝ g c)
    {z : E} (hz : z ∈ Metric.ball c r) : g c + inner ℝ (gradient g c) (z - c) ≤ g z := by
  let γ : ℝ → E := fun t ↦ c + t • (z - c)
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball c r := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • c + t • z := by dsimp only [γ]; module
    rw [hcomb]
    exact (convex_ball c r) (Metric.mem_ball_self hr) hz (by linarith [ht.1, ht.2])
      (by linarith [ht.1, ht.2]) (by ring)
  have hγc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (g ∘ γ) :=
    ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv ↦ by
      change g (γ (u * a + v * b)) ≤ u * g (γ a) + v * g (γ b); dsimp only [γ]
      rw [seg_affine c z huv]; exact hc.2 (hmem a ha) (hmem b hb) hu hv huv⟩
  have hsl := hγc.le_slope_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one (hasDerivAt_segment hdAt z)
  simp only [slope_def_field, Function.comp_apply, γ, zero_smul, add_zero, one_smul,
    add_sub_cancel, sub_zero, div_one] at hsl; linarith

private lemma strictConvexOn_inner_gradient_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ}
    (hsc : StrictConvexOn ℝ Set.univ g) (hd : Differentiable ℝ g) {z₁ z₂ : E} (hne : z₁ ≠ z₂) :
    g z₁ + inner ℝ (gradient g z₁) (z₂ - z₁) < g z₂ := by
  let γ : ℝ → E := fun t ↦ z₁ + t • (z₂ - z₁)
  have hγ_inj : Function.Injective γ := fun a b hab ↦ by
    have h1 : (a - b) • (z₂ - z₁) = 0 := by simpa [γ, sub_smul] using sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne.symm))
  have hγsc : StrictConvexOn ℝ Set.univ (g ∘ γ) := ⟨convex_univ, fun a _ b _ hab u v hu hv huv ↦ by
    change g (γ (u * a + v * b)) < u * g (γ a) + v * g (γ b); dsimp only [γ]
    rw [seg_affine z₁ z₂ huv]
    exact hsc.2 (Set.mem_univ _) (Set.mem_univ _) (hγ_inj.ne hab) hu hv huv⟩
  have hsl := hγsc.lt_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one (hasDerivAt_segment (hd z₁) z₂)
  simp only [slope_def_field, Function.comp_apply, γ, zero_smul, add_zero, one_smul,
    add_sub_cancel, sub_zero, div_one] at hsl; linarith

variable {V : Type*} [Fintype V] {n : ℕ}

private lemma rapKKT_sum_inner_eq_zero {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {xStar x : V → AgentVec n} (hkkt : IsRAPKKT f q xStar) (hfeas : IsRAPFeasible q x) :
    ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0 := by
  rw [isRAPKKT_iff_grad_eq] at hkkt; rw [isRAPFeasible_iff] at hfeas
  rcases isEmpty_or_nonempty V with _ | ⟨⟨i0⟩⟩
  · simp
  · calc ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i)
        = ∑ i, inner ℝ (gradient (f i0) (xStar i0)) (x i - xStar i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hkkt.1 i i0]
      _ = inner ℝ (gradient (f i0) (xStar i0)) (∑ i, (x i - xStar i)) := (inner_sum _ _ _).symm
      _ = 0 := by rw [Finset.sum_sub_distrib, hfeas, hkkt.2.1, sub_self, inner_zero_right]

private lemma consensusKKT_sum_inner_eq_zero {f : V → AgentVec n → ℝ}
    {xStar x : V → AgentVec n} (hkkt : IsConsensusKKT f xStar) (hfeas : IsConsensusFeasible x) :
    ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0 := by
  rw [isConsensusKKT_iff] at hkkt; rw [isConsensusFeasible_iff] at hfeas
  have hfeasStar := isConsensusFeasible_iff.mp hkkt.1
  rcases isEmpty_or_nonempty V with _ | ⟨⟨i0⟩⟩
  · simp
  · calc ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i)
        = ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i0 - xStar i0) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hfeas i i0, hfeasStar i i0]
      _ = inner ℝ (∑ i, gradient (f i) (xStar i)) (x i0 - xStar i0) := (sum_inner _ _ _).symm
      _ = 0 := by rw [hkkt.2.1, inner_zero_left]

private lemma kkt_implies_optimal_strongConvex_gen {P : (V → AgentVec n) → Prop}
    {f : V → AgentVec n → ℝ} {l : ℝ} (hsc : ∀ i : V, IsStrongConvexGrad l (f i))
    {xStar : V → AgentVec n} (hfeasStar : P xStar)
    (horth : ∀ x, P x → ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0) :
    (P xStar ∧ ∀ x, P x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)) ∧
      ∀ x, P x → ∑ i, f i (x i) ≤ ∑ i, f i (xStar i) → x = xStar := by
  have hquad : ∀ x, P x →
      ∑ i, f i (xStar i) + (l / 2) * ∑ i, ‖x i - xStar i‖ ^ 2 ≤ ∑ i, f i (x i) := fun x hf ↦ by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hsc i).ineq (xStar i) (x i)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, horth x hf, add_zero] using hsum
  rcases isEmpty_or_nonempty V with _ | ⟨⟨i0⟩⟩
  · exact ⟨⟨hfeasStar, fun _ _ ↦ by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  · have hl := (hsc i0).pos
    refine ⟨⟨hfeasStar, fun x hf ↦ ?_⟩, fun x hf hle ↦ ?_⟩
    · linarith [hquad x hf, show 0 ≤ (l / 2) * ∑ i : V, ‖x i - xStar i‖ ^ 2 by positivity]
    · have := hquad x hf; have hsum0 : ∑ i : V, ‖x i - xStar i‖ ^ 2 ≤ 0 := by nlinarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖x i - xStar i‖).mp
        (le_antisymm hsum0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      funext i; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 i (by simp))))

private lemma kkt_implies_optimal_strictConvex_gen {P : (V → AgentVec n) → Prop}
    {f : V → AgentVec n → ℝ} (hsc : ∀ i : V, StrictConvexOn ℝ Set.univ (f i))
    (hd : ∀ i : V, Differentiable ℝ (f i)) {xStar : V → AgentVec n} (hfeasStar : P xStar)
    (horth : ∀ x, P x → ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0) :
    (P xStar ∧ ∀ x, P x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)) ∧
      ∀ x, P x → ∑ i, f i (x i) ≤ ∑ i, f i (xStar i) → x = xStar := by
  refine ⟨⟨hfeasStar, fun x hfeas ↦ ?_⟩, fun x hfeas hle ↦ ?_⟩
  · simpa only [Finset.sum_add_distrib, horth x hfeas, add_zero] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        convexOn_inner_gradient_le (hsc i).convexOn (hd i) (xStar i) (x i)
  · by_contra hne; obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
    have hlt := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) ↦
        convexOn_inner_gradient_le (hsc i).convexOn (hd i) (xStar i) (x i))
      ⟨i0, Finset.mem_univ i0, strictConvexOn_inner_gradient_lt (hsc i0) (hd i0) hi0.symm⟩
    simp only [Finset.sum_add_distrib, horth x hfeas, add_zero] at hlt; linarith

private lemma kkt_implies_optimal_convex_gen {P : (V → AgentVec n) → Prop} {f : V → AgentVec n → ℝ}
    (hc : ∀ i : V, ConvexOn ℝ Set.univ (f i)) (hd : ∀ i : V, Differentiable ℝ (f i))
    {xStar : V → AgentVec n} (hfeasStar : P xStar)
    (horth : ∀ x, P x → ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0) :
    P xStar ∧ ∀ x, P x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := ⟨hfeasStar, fun x hf ↦ by
  simpa only [Finset.sum_add_distrib, horth x hf, add_zero] using Finset.sum_le_sum
    fun i (_ : i ∈ Finset.univ) ↦ convexOn_inner_gradient_le (hc i) (hd i) (xStar i) (x i)⟩

private lemma kkt_implies_localOptimal_of_localConvex_gen {P : (V → AgentVec n) → Prop}
    {f : V → AgentVec n → ℝ} {xStar : V → AgentVec n}
    (hconv_loc : ∀ i : V, ∃ r > 0, ConvexOn ℝ (Metric.ball (xStar i) r) (f i))
    (hdAt : ∀ i : V, DifferentiableAt ℝ (f i) (xStar i)) (hfeasStar : P xStar)
    (horth : ∀ x, P x → ∑ i, inner ℝ (gradient (f i) (xStar i)) (x i - xStar i) = 0) :
    P xStar ∧ ∃ r > 0, ∀ x, P x → (∀ i, ‖x i - xStar i‖ < r) →
      ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := by
  choose ri hri_pos hri_conv using hconv_loc
  rcases isEmpty_or_nonempty V with _ | _
  · exact ⟨hfeasStar, 1, zero_lt_one, fun _ _ _ ↦ by simp⟩
  · refine ⟨hfeasStar, Finset.univ.inf' Finset.univ_nonempty ri,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hri_pos i, fun x hfeas hball ↦ ?_⟩
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      convexOn_ball_inner_gradient_le (hri_pos i) (hri_conv i) (hdAt i)
        (Metric.mem_ball.mpr (by
          rw [dist_eq_norm]
          exact lt_of_lt_of_le (hball i) (Finset.inf'_le ri (Finset.mem_univ i))))
    simpa only [Finset.sum_add_distrib, horth x hfeas, add_zero] using hsum

/-- Corollary 4.10(2) (`\label{c14}`, `pre9.4.tex:797-798`): under `l`-strong convexity, every
KKT point `xStar` of RAP (3.1) is the unique global optimal solution. -/
theorem rapKKT_implies_optimal_of_strongConvex {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {l : ℝ} (hsc : ∀ i : V, IsStrongConvexGrad l (f i)) {xStar : V → AgentVec n}
    (hkkt : IsRAPKKT f q xStar) : IsRAPOptimal f q xStar ∧
      ∀ x, IsRAPFeasible q x → ∑ i, f i (x i) ≤ ∑ i, f i (xStar i) → x = xStar := by
  rw [isRAPOptimal_iff]; exact kkt_implies_optimal_strongConvex_gen hsc
    (isRAPKKT_iff.mp hkkt).1 fun _ ↦ rapKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.10(4) (`\label{c14}`, `pre9.4.tex:803`): under convexity and differentiability,
every KKT point `xStar` of RAP (3.1) is a global optimal solution. -/
theorem rapKKT_implies_optimal_of_convex {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    (hc : ∀ i : V, ConvexOn ℝ Set.univ (f i)) (hd : ∀ i : V, Differentiable ℝ (f i))
    {xStar : V → AgentVec n} (hkkt : IsRAPKKT f q xStar) : IsRAPOptimal f q xStar :=
  isRAPOptimal_iff.mpr <| kkt_implies_optimal_convex_gen hc hd (isRAPKKT_iff.mp hkkt).1
    fun _ ↦ rapKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.10(3) (`\label{c14}`, `pre9.4.tex:800-801`): under strict convexity and
differentiability, every KKT point `xStar` of RAP (3.1) is the unique global optimal solution. -/
theorem rapKKT_implies_optimal_of_strictConvex {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    (hsc : ∀ i : V, StrictConvexOn ℝ Set.univ (f i)) (hd : ∀ i : V, Differentiable ℝ (f i))
    {xStar : V → AgentVec n} (hkkt : IsRAPKKT f q xStar) : IsRAPOptimal f q xStar ∧
      ∀ x, IsRAPFeasible q x → ∑ i, f i (x i) ≤ ∑ i, f i (xStar i) → x = xStar := by
  rw [isRAPOptimal_iff]; exact kkt_implies_optimal_strictConvex_gen hsc hd (isRAPKKT_iff.mp hkkt).1
    fun _ ↦ rapKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.10(5) (`\label{c14}`, `pre9.4.tex:805`, which states local optimality): if
`xStar` is a KKT point of RAP (3.1) and each `f i` is locally convex on a ball around `xStar i`,
then `xStar` is a local optimal solution (`IsRAPLocalOptimal f q xStar`). -/
theorem rapKKT_implies_localOptimal_of_localConvex {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {xStar : V → AgentVec n} (hkkt : IsRAPKKT f q xStar)
    (hconv_loc : ∀ i : V, ∃ r > 0, ConvexOn ℝ (Metric.ball (xStar i) r) (f i)) :
    IsRAPLocalOptimal f q xStar :=
  isRAPLocalOptimal_iff.mpr <| kkt_implies_localOptimal_of_localConvex_gen hconv_loc
    (isRAPKKT_iff.mp hkkt).2.2 (isRAPKKT_iff.mp hkkt).1 fun _ ↦ rapKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.13(2) (`\label{c9}`, `pre9.4.tex:928-929`): under `l`-strong convexity, every
KKT point `xStar` of the consensus optimization problem (3.2) is the unique global optimal
solution. -/
theorem consensusKKT_implies_optimal_of_strongConvex {f : V → AgentVec n → ℝ}
    {l : ℝ} (hsc : ∀ i : V, IsStrongConvexGrad l (f i)) {xStar : V → AgentVec n}
    (hkkt : IsConsensusKKT f xStar) : IsConsensusOptimal f xStar ∧
      ∀ x, IsConsensusFeasible x → ∑ i, f i (x i) ≤ ∑ i, f i (xStar i) → x = xStar := by
  rw [isConsensusOptimal_iff]; exact kkt_implies_optimal_strongConvex_gen hsc
    (isConsensusKKT_iff.mp hkkt).1 fun _ ↦ consensusKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.13(4) (`\label{c9}`, `pre9.4.tex:934-935`): under convexity and differentiability,
every KKT point `xStar` of the consensus optimization problem (3.2) is a global optimal solution. -/
theorem consensusKKT_implies_optimal_of_convex {f : V → AgentVec n → ℝ}
    (hc : ∀ i : V, ConvexOn ℝ Set.univ (f i)) (hd : ∀ i : V, Differentiable ℝ (f i))
    {xStar : V → AgentVec n} (hkkt : IsConsensusKKT f xStar) : IsConsensusOptimal f xStar :=
  isConsensusOptimal_iff.mpr <| kkt_implies_optimal_convex_gen hc hd
    (isConsensusKKT_iff.mp hkkt).1 fun _ ↦ consensusKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.13(3) (`\label{c9}`, `pre9.4.tex:931-932`): under strict convexity and
differentiability, every KKT point `xStar` of the consensus optimization problem (3.2) is the
unique global optimal solution. -/
theorem consensusKKT_implies_optimal_of_strictConvex {f : V → AgentVec n → ℝ}
    (hsc : ∀ i : V, StrictConvexOn ℝ Set.univ (f i)) (hd : ∀ i : V, Differentiable ℝ (f i))
    {xStar : V → AgentVec n} (hkkt : IsConsensusKKT f xStar) : IsConsensusOptimal f xStar ∧
      ∀ x, IsConsensusFeasible x → ∑ i, f i (x i) ≤ ∑ i, f i (xStar i) → x = xStar := by
  rw [isConsensusOptimal_iff]; exact kkt_implies_optimal_strictConvex_gen hsc hd
    (isConsensusKKT_iff.mp hkkt).1 fun _ ↦ consensusKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.13(5) (`\label{c9}`, `pre9.4.tex:937`, which omits the word `"local"`): if
`xStar` is a KKT point of the consensus optimization problem (3.2) and each `f i` is locally
convex on a ball around `xStar i`, then `xStar` is a local optimal solution
(`IsConsensusLocalOptimal f xStar`). -/
theorem consensusKKT_implies_localOptimal_of_localConvex {f : V → AgentVec n → ℝ}
    {xStar : V → AgentVec n} (hkkt : IsConsensusKKT f xStar)
    (hconv_loc : ∀ i : V, ∃ r > 0, ConvexOn ℝ (Metric.ball (xStar i) r) (f i)) :
    IsConsensusLocalOptimal f xStar :=
  isConsensusLocalOptimal_iff.mpr <| kkt_implies_localOptimal_of_localConvex_gen hconv_loc
    (isConsensusKKT_iff.mp hkkt).2.2 (isConsensusKKT_iff.mp hkkt).1
    fun _ ↦ consensusKKT_sum_inner_eq_zero hkkt

/-- Corollary 4.14 (RAP branch, `pre9.4.tex:1025-1027`): under generalized smoothness,
an equilibrium `(xStar, yStar, zStar, uStar)` of MAS (4.10) is a KKT point of RAP (3.1), hence
globally optimal when each `f i` is convex. -/
theorem rap_genSmooth_neighborhood_kkt_optimality [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A0 varrho : ℝ} (hA0 : A0 ≠ 0) (hvarrho : varrho ≠ 0) {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar)
    (hdAt : ∀ i : V, DifferentiableAt ℝ (f i) (xStar i)) : IsRAPKKT f q xStar ∧
      ((∀ i : V, ConvexOn ℝ Set.univ (f i)) → (∀ i : V, Differentiable ℝ (f i)) →
        IsRAPOptimal f q xStar) :=
  let hkkt := isRAPMASEquilibrium_to_kkt hL hA0 hvarrho heq hdAt
  ⟨hkkt, fun hc hd ↦ rapKKT_implies_optimal_of_convex hc hd hkkt⟩

/-- Corollary 4.14 (Consensus branch, `pre9.4.tex:1025-1027`): under generalized
smoothness, an equilibrium `(xStar, wStar)` of MAS (4.11) is a KKT point of the consensus
problem (3.2), hence globally optimal when each `f i` is convex. -/
theorem consensus_genSmooth_neighborhood_kkt_optimality [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A0 varrho : ℝ} (hA0 : A0 ≠ 0) (hvarrho : varrho ≠ 0)
    {xStar wStar : V → AgentVec n} (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar)
    (hdAt : ∀ i : V, DifferentiableAt ℝ (f i) (xStar i)) :
    IsConsensusKKT f xStar ∧
      ((∀ i : V, ConvexOn ℝ Set.univ (f i)) → (∀ i : V, Differentiable ℝ (f i)) →
        IsConsensusOptimal f xStar) :=
  let hkkt := (isConsensusMASEquilibrium_iff_kkt hL hA0 hvarrho xStar hdAt).mp ⟨wStar, heq⟩
  ⟨hkkt, fun hc hd ↦ consensusKKT_implies_optimal_of_convex hc hd hkkt⟩

end OptimalityCorollaries

section IVPKKTOptimality

variable {V : Type*} [Fintype V] {n : ℕ}

/-- KKT stationarity and global/local optimality properties of `xStar` for the consensus
optimization problem (3.2) under strong convexity, strict convexity, convexity, and local
convexity. -/
abbrev ConsensusKKTOptimality (f : V → AgentVec n → ℝ) (xStar : V → AgentVec n) : Prop :=
  IsConsensusKKT f xStar ∧
  (∀ l : ℝ, (∀ i : V, IsStrongConvexGrad l (f i)) → IsConsensusOptimal f xStar ∧
    ∀ x', IsConsensusFeasible x' → ∑ i, f i (x' i) ≤ ∑ i, f i (xStar i) → x' = xStar) ∧
  ((∀ i : V, StrictConvexOn ℝ Set.univ (f i)) → IsConsensusOptimal f xStar ∧
    ∀ x', IsConsensusFeasible x' → ∑ i, f i (x' i) ≤ ∑ i, f i (xStar i) → x' = xStar) ∧
  ((∀ i : V, ConvexOn ℝ Set.univ (f i)) → IsConsensusOptimal f xStar) ∧
  ((∀ i : V, ∃ r > 0, ConvexOn ℝ (Metric.ball (xStar i) r) (f i)) →
    IsConsensusLocalOptimal f xStar)

private lemma consensusKKT_optimality_bundle {f : V → AgentVec n → ℝ}
    (hd : ∀ i : V, Differentiable ℝ (f i)) {xStar : V → AgentVec n}
    (hkkt : IsConsensusKKT f xStar) : ConsensusKKTOptimality f xStar :=
  ⟨hkkt, fun _ hsc ↦ consensusKKT_implies_optimal_of_strongConvex hsc hkkt,
   fun hsc ↦ consensusKKT_implies_optimal_of_strictConvex hsc hd hkkt,
   fun hc ↦ consensusKKT_implies_optimal_of_convex hc hd hkkt,
   fun hconv ↦ consensusKKT_implies_localOptimal_of_localConvex hkkt hconv⟩

private lemma consensusKKT_of_consensus_gradZero {f : V → AgentVec n → ℝ}
    (hd : ∀ i : V, Differentiable ℝ (f i)) {xStar : V → AgentVec n}
    (hconsStar : IsConsensusFeasible xStar) (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0) :
    IsConsensusKKT f xStar :=
  isConsensusKKT_iff.mpr ⟨hconsStar, Finset.sum_eq_zero fun i _ ↦ hgradStar i,
    fun i ↦ (hd i).differentiableAt⟩

/-- End-to-end constant-gain IVP KKT and optimality theorem for `M`-smooth consensus optimization
under zero-mean subspace tangency. -/
theorem consensus_ivp_kkt_optimality_all [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {A0 varrho M lam2 rho beta tp eps : ℝ} (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0)
    (hvarrho : 0 < varrho) (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar wStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar)
    (hk : 0 < A0 / (rho + 3 * beta) -
      2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta)
    (htp : 0 < tp) (heps : 0 < eps)
    (htp_eps : Real.exp (-(A0 / (rho + 3 * beta) -
          2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) * tp) *
        consensusLyapunovEnergy rho beta (x0 - xStar) (w0 - wStar) ≤ (rho / 2) * eps ^ 2) :
    ∃ x w : ℝ → V → AgentVec n, (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w', (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' → ∀ t, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x xStar tp eps ∧ ConsensusKKTOptimality f xStar := by
  obtain ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, hopt⟩ := consensus_ivp_predefinedTime hL
    hA0 hA hvarrho hf hlam2 hlow hrho hbeta hgg1 hgg2 hgrad_sub x0 w0 hinit_mean heq hk htp heps
    htp_eps
  have hd := fun i ↦ (hf i).differentiable
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, hopt, consensusKKT_optimality_bundle hd
    ((isConsensusMASEquilibrium_iff_kkt hL hA0.ne' hvarrho.ne' xStar
      fun i ↦ (hd i).differentiableAt).mp ⟨wStar, heq⟩)⟩

/-- Unconditional global consensus IVP optimality theorem for `M`-smooth and `l`-strongly convex
costs under arbitrary initial conditions `(x0, w0)` (without zero-mean restrictions). -/
theorem consensus_stronglyConvex_ivp_unique_optimal [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {A0 varrho M l lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hsc : ∀ i : V, IsStrongConvexGrad l (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta)
    (hrho_dom : 0 < rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2)
    (hA_xi : beta * varrho / 2 ≤ rho * A0 * lam2) (hA_eta : varrho / 2 < A0)
    (x0 w0 : V → AgentVec n) {xStar wStar : V → AgentVec n}
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) :
    let k := 2 * min (varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2))
      (beta * (A0 - varrho / 2) * lam2) / (rho + 3 * beta)
    ∃ x w : ℝ → V → AgentVec n, (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w', (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' → ∀ t, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ Real.sqrt ((2 / rho) * Real.exp (-k * t) *
        consensusLyapunovEnergy rho beta (x0 - xStar) (w0 - wStar))) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      IsConsensusKKT f xStar ∧ IsConsensusOptimal f xStar ∧
      ∀ x', IsConsensusFeasible x' → ∑ i, f i (x' i) ≤ ∑ i, f i (xStar i) → x' = xStar := by
  intro k
  obtain ⟨x, w, hinit, htraj, huniq, hbound, htend, hdis⟩ :=
    consensus_stronglyConvex_ivp_exponential_convergence hL hA0 hA hvarrho hf hsc hlam2 hlow
      hrho hbeta hrho_dom hA_xi hA_eta x0 w0 heq
  have hkkt := (isConsensusMASEquilibrium_iff_kkt hL hA0.ne' hvarrho.ne' xStar
    fun i ↦ (hf i).differentiable.differentiableAt).mp ⟨wStar, heq⟩
  obtain ⟨hopt, huniq_opt⟩ := consensusKKT_implies_optimal_of_strongConvex hsc hkkt
  exact ⟨x, w, hinit, htraj, huniq, hbound, htend, hdis, hkkt, hopt, huniq_opt⟩

/-- End-to-end time-varying generalized TBG IVP KKT and optimality theorem for `M`-smooth
consensus optimization with gain `A(t) = α ∂_t μ(0, t) / μ(0, t)` satisfying `IsGenTBGBoundB`. -/
theorem consensus_genTBG_ivp_kkt_optimality [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alpha varrho M lam2 rho beta eps : ℝ}
    (htp : 0 < tp) (hB : IsGenTBGBoundB mu mu0Deriv tp) (halpha : 0 < alpha)
    (hA : ∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t)) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar) (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) (heps : 0 < eps)
    (htp_eps : genTBGEnvelope mu (alpha / (rho + 3 * beta) -
          2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) 1 tp 0 *
        consensusLyapunovEnergy rho beta (x0 - xStar) w0 ≤ (rho / 2) * eps ^ 2) :
    ∃ x w : ℝ → V → AgentVec n, (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w', (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' → ∀ t, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x xStar tp eps ∧ ConsensusKKTOptimality f xStar := by
  obtain ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, hopt⟩ := consensus_ivp_predefinedTime_genTBG
    hL htp hB halpha hA hvarrho hf hlam2 hlow hrho hbeta hgg1 hgg2 hgrad_sub x0 w0 hinit_mean
    hconsStar hgradStar hk heps htp_eps
  have hd := fun i ↦ (hf i).differentiable
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, hopt, consensusKKT_optimality_bundle hd
    (consensusKKT_of_consensus_gradZero hd hconsStar hgradStar)⟩

/-- End-to-end predefined-time `[0, t_p)` blowing-up TBG IVP KKT and optimality theorem for
`M`-smooth consensus optimization with gain `A(t) = α / (t_p - t)` around `(xStar, 0)`. -/
theorem consensusOnIco_tbg_ivp_kkt_optimality [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {tp alpha varrho M lam2 rho beta : ℝ} (htp : 0 < tp) (halpha : 0 < alpha)
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t)) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar) (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      (2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) * tp) :
    ∃ x w : ℝ → V → AgentVec n, (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
      (∀ x' w', (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
        ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ w' t = w t) ∧
      (∀ t ∈ Set.Ico 0 tp, ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) (𝓝[<] tp) (𝓝 0) ∧
      Tendsto (fun t ↦ ‖x t - xStar‖) (𝓝[<] tp) (𝓝 0) ∧ ConsensusKKTOptimality f xStar := by
  obtain ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, htend⟩ :=
    consensusOnIco_ivp_predefinedTime_tbg hL htp halpha hA hvarrho hf hlam2 hlow hrho hbeta hgg1
      hgg2 hgrad_sub x0 w0 hinit_mean hconsStar hgradStar hk
  have hd := fun i ↦ (hf i).differentiable
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, htend, consensusKKT_optimality_bundle hd
    (consensusKKT_of_consensus_gradZero hd hconsStar hgradStar)⟩

/-- End-to-end constant-gain IVP KKT and optimality theorem under locally Lipschitz gradients and
`(M, Mtilde)`-generalized smoothness with neighborhood convergence around `xStar`. -/
theorem consensus_genSmooth_ivp_kkt_optimality [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ} {A : ℝ → ℝ}
    {A0 varrho M Mtilde lam2 rho beta tp : ℝ} (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0)
    (hvarrho : 0 < varrho) (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar wStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) (htp : 0 < tp)
    (hk : 0 < A0 / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) :
    let k := A0 / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta
    let b := (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
      (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))
    let V0 := max (consensusLyapunovEnergy rho beta (x0 - xStar) (w0 - wStar)) 0
    ∃ x w : ℝ → V → AgentVec n, (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w', (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' → ∀ t, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      AchievesPredefinedTimeNeighborhoodConv x xStar tp
        (Real.sqrt ((2 / rho) * (b / k + V0 * Real.exp (-k * tp)))) ∧
      ConsensusKKTOptimality f xStar := by
  intro k b V0
  obtain ⟨x, w, hinit, htraj, huniq, hzeroMean, hconv⟩ :=
    consensus_genSmooth_ivp_achievesPredefinedTimeNeighborhoodConv hL hA0 hA hvarrho hf_loc hf
      hlam2 hlow hrho hbeta hgg1 hgg2 hgrad_sub x0 w0 hinit_mean heq htp hk
  have hd := fun i ↦ (hf_loc i).differentiable
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hconv, consensusKKT_optimality_bundle hd
    ((isConsensusMASEquilibrium_iff_kkt hL hA0.ne' hvarrho.ne' xStar
      fun i ↦ (hd i).differentiableAt).mp ⟨wStar, heq⟩)⟩

/-- End-to-end time-varying generalized TBG IVP KKT and optimality theorem under locally Lipschitz
gradients and `(M, Mtilde)`-generalized smoothness. -/
theorem consensus_genSmooth_genTBG_ivp_kkt_optimality [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ}
    {tp alpha varrho M Mtilde lam2 rho beta : ℝ} (htp : 0 < tp)
    (hB : IsGenTBGBoundB mu mu0Deriv tp) (halpha : 0 < alpha)
    (hA : ∀ t : ℝ, 0 ≤ t → A t = alpha * (mu0Deriv t / mu 0 t)) (hvarrho : 0 < varrho)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i)) (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar) (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) :
    let k := alpha / (rho + 3 * beta) -
      2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta
    let b := (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
      (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))
    let V0 := max (consensusLyapunovEnergy rho beta (x0 - xStar) w0) 0
    ∃ x w : ℝ → V → AgentVec n, (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w', (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' → ∀ t, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      AchievesPredefinedTimeNeighborhoodConv x xStar tp
        (Real.sqrt ((2 / rho) * (b / k + V0 * genTBGEnvelope mu k 1 tp 0))) ∧
      ConsensusKKTOptimality f xStar := by
  intro k b V0
  obtain ⟨x, w, hinit, htraj, huniq, hzeroMean, hconv⟩ :=
    consensus_genSmooth_ivp_achievesPredefinedTimeNeighborhoodConv_genTBG hL htp hB halpha hA
      hvarrho hf_loc hf hlam2 hlow hrho hbeta hgg1 hgg2 hgrad_sub x0 w0 hinit_mean hconsStar
      hgradStar hk
  have hd := fun i ↦ (hf_loc i).differentiable
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hconv, consensusKKT_optimality_bundle hd
    (consensusKKT_of_consensus_gradZero hd hconsStar hgradStar)⟩

/-- End-to-end predefined-time `[0, t_p)` blowing-up TBG IVP KKT and optimality theorem under
locally Lipschitz gradients and `(M, Mtilde)`-generalized smoothness. -/
theorem consensusOnIco_genSmooth_tbg_ivp_kkt_optimality [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {tp alpha varrho M Mtilde lam2 rho beta : ℝ}
    (htp : 0 < tp) (halpha : 0 < alpha) (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t))
    (hvarrho : 0 < varrho) (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hconsStar : IsConsensusFeasible xStar) (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hk : 0 < alpha / (rho + 3 * beta) -
      (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) * tp) :
    let k := alpha / (rho + 3 * beta) -
      (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) * tp
    let b := (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
      (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))
    let V0 := max (consensusLyapunovEnergy rho beta (x0 - xStar) w0) 0
    ∃ x w : ℝ → V → AgentVec n, (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectoryOnIco W f A varrho tp x w ∧
      (∀ x' w', (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectoryOnIco W f A varrho tp x' w' →
        ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ w' t = w t) ∧
      (∀ t ∈ Set.Ico 0 tp, ∑ i, (x t - xStar) i = 0) ∧
      (∀ t ∈ Set.Ico 0 tp,
        ‖x t - xStar‖ ≤ Real.sqrt ((2 / rho) * (b * tp / k + ((tp - t) / tp) ^ k * V0))) ∧
      (∀ eps > 0, ∀ᶠ t in 𝓝[<] tp,
        ‖x t - xStar‖ < Real.sqrt ((2 / rho) * (b * tp / k)) + eps) ∧
      ConsensusKKTOptimality f xStar := by
  intro k b V0
  obtain ⟨x, w, hinit, htraj, huniq, hzeroMean, hbound, hlim⟩ := consensusOnIco_genSmooth_ivp_tbg
    hL htp halpha hA hvarrho hf_loc hf hlam2 hlow hrho hbeta hgg1 hgg2 hgrad_sub x0 w0 hinit_mean
    hconsStar hgradStar hk
  have hd := fun i ↦ (hf_loc i).differentiable
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hbound, hlim, consensusKKT_optimality_bundle hd
    (consensusKKT_of_consensus_gradZero hd hconsStar hgradStar)⟩

end IVPKKTOptimality

section IVPKKTWitness

private def kktP2Laplacian : WeightedGraphLaplacian (Fin 2) where
  weight i j := if i = j then 0 else 1
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_diag i := by simp

private lemma kktP2Laplacian_connected : ConnectedLaplacianData kktP2Laplacian.matrix := by
  have hm : ∀ x : Fin 2 → ℝ, (kktP2Laplacian.matrix *ᵥ x) 0 = x 0 - x 1 ∧
      (kktP2Laplacian.matrix *ᵥ x) 1 = x 1 - x 0 := fun x ↦ by
    constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kktP2Laplacian] <;> ring
  have hs : kktP2Laplacian.matrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kktP2Laplacian]
  refine ⟨by decide, hs, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hs, fun x ↦ ?_⟩,
    fun x ↦ ?_, ⟨2, 4, by norm_num, by norm_num, fun x hx ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [star_trivial, dotProduct, Fin.sum_univ_two, (hm x).1, (hm x).2]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · exact ⟨fun h i j ↦ by
        have h0 : x 0 - x 1 = 0 := by simpa [(hm x).1] using congrFun h 0
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith,
      fun h ↦ by ext i; fin_cases i <;> simp [(hm x).1, (hm x).2, h 0 1]⟩
  · simp only [Fin.sum_univ_two, dotProduct, (hm x).1, (hm x).2] at hx ⊢; nlinarith
  · simp only [dotProduct, Fin.sum_univ_two, (hm x).1, (hm x).2]; nlinarith [sq_nonneg (x 0 + x 1)]

private lemma kktP2Laplacian_low (v : Fin 2 → AgentVec 1) (hsum : ∑ i, v i = 0) :
    2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply kktP2Laplacian v i) := by
  have hv1 : v 1 = -v 0 := eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_two] using hsum)
  simp only [Fin.sum_univ_two, graphLapApply_apply, kktP2Laplacian, ↓reduceIte, Fin.isValue,
    one_ne_zero, zero_ne_one, zero_smul, one_smul, sub_self, hv1, norm_neg, inner_sub_right,
    inner_add_right, inner_neg_left, inner_neg_right, neg_neg, sub_neg_eq_add,
    real_inner_self_eq_norm_sq]; linarith

private lemma halfNormSq_sub_grad_and_strongConvex (c : AgentVec 1) :
    (∀ z : AgentVec 1, gradient (fun y : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) z = z - c) ∧
    IsMSmooth 1 (fun y : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) ∧
    IsStrongConvexGrad 1 (fun y : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := by
  have hgrad : ∀ z : AgentVec 1,
      gradient (fun y : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) z = z - c := fun z ↦ by
    simpa [smul_smul] using ((TauCeti.hasGradientAt_norm_sq_sub c z).hasFDerivAt.const_mul
      (1 / 2 : ℝ)).hasGradientAt.gradient
  have hdiff : Differentiable ℝ (fun y : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := fun z ↦
    ((TauCeti.hasGradientAt_norm_sq_sub c z).hasFDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  refine ⟨hgrad, isMSmooth_iff.mpr ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, hdiff⟩,
    isStrongConvexGrad_iff.mpr ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, hdiff⟩⟩
  · rw [hgrad z₁, hgrad z₂, one_mul, show (z₁ - c) - (z₂ - c) = z₁ - z₂ by abel]
  · rw [hgrad z₁]; have hadd := norm_add_sq_real (z₁ - c) (z₂ - z₁)
    rw [show (z₁ - c) + (z₂ - z₁) = z₂ - c by abel] at hadd; linarith

/-- Non-degenerate witness for `consensus_stronglyConvex_ivp_unique_optimal` on `P₂` with
non-affine quadratic costs and `∑ i, (x 0 i - xStar i) ≠ 0`. -/
theorem consensus_stronglyConvex_ivp_unique_optimal_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ) (A : ℝ → ℝ)
      (varrho : ℝ) (x w : ℝ → Fin 2 → AgentVec 1) (xStar wStar : Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧ 0 < varrho ∧ (∀ t : ℝ, 0 ≤ t → A t = 10) ∧
      (∃ M l : ℝ, 0 < M ∧ 0 < l ∧ (∀ i : Fin 2, IsMSmooth M (f i)) ∧
        (∀ i : Fin 2, IsStrongConvexGrad l (f i))) ∧
      ∑ i : Fin 2, (x 0 i - xStar i) ≠ 0 ∧
      IsConsensusMASEquilibrium W f 10 varrho xStar wStar ∧
      IsConsensusMASTrajectory W f A varrho x w ∧ Tendsto x atTop (𝓝 xStar) ∧
      IsConsensusKKT f xStar ∧ IsConsensusOptimal f xStar ∧
      ∀ x', IsConsensusFeasible x' → ∑ i, f i (x' i) ≤ ∑ i, f i (xStar i) → x' = xStar := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let e0 : AgentVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let c : Fin 2 → AgentVec 1 := fun i ↦ if i = 0 then e0 else -e0
  let f : Fin 2 → AgentVec 1 → ℝ := fun i z ↦ (1 / 2 : ℝ) * ‖z - c i‖ ^ 2
  have hprop := fun i ↦ halfNormSq_sub_grad_and_strongConvex (c i)
  have hg : ∀ i z, gradient (f i) z = z - c i := fun i ↦ (hprop i).1
  let xStar : Fin 2 → AgentVec 1 := 0; let w0 := xStar; let x0 := fun _ : Fin 2 ↦ e0
  let wStar : Fin 2 → AgentVec 1 := fun i ↦ if i = 0 then (1 / 20 : ℝ) • e0 else -(1 / 20 : ℝ) • e0
  have heq : IsConsensusMASEquilibrium kktP2Laplacian f 10 1 xStar wStar := by
    rw [isConsensusMASEquilibrium_iff]
    have hLx : ∀ i, graphLapApply kktP2Laplacian xStar i = 0 := fun i ↦ by simp [xStar]
    have hLw : graphLapApply kktP2Laplacian wStar 0 = wStar 0 - wStar 1 ∧
        graphLapApply kktP2Laplacian wStar 1 = wStar 1 - wStar 0 := by
      constructor <;> simp [graphLapApply_apply, Fin.sum_univ_two, kktP2Laplacian]
    intro i; fin_cases i
    · refine ⟨?_, hLx 0⟩; rw [Fin.zero_eta, hg, hLx 0, hLw.1]
      simp only [xStar, wStar, c, Pi.zero_apply, zero_sub, sub_zero, h10, ↓reduceIte]; module
    · refine ⟨?_, hLx 1⟩; rw [Fin.mk_one, hg, hLx 1, hLw.2]
      simp only [xStar, wStar, c, Pi.zero_apply, zero_sub, sub_zero, h10, ↓reduceIte, neg_neg]
      module
  obtain ⟨x, w, hinit, htraj, _, _, htend, _, hkkt, hopt, huniq_opt⟩ :=
    consensus_stronglyConvex_ivp_unique_optimal kktP2Laplacian_connected (A := fun _ ↦ 10)
      (by norm_num) (fun _ _ ↦ rfl) zero_lt_one (fun i ↦ (hprop i).2.1) (fun i ↦ (hprop i).2.2)
      (by norm_num) kktP2Laplacian_low zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) x0 w0 heq
  have hsum_ne : ∑ i : Fin 2, (x 0 i - xStar i) ≠ 0 := by
    rw [hinit.1]; simp only [Fin.sum_univ_two, x0, xStar, Pi.zero_apply, sub_zero]; intro h0
    rw [← two_smul ℝ e0] at h0; have hnorm := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, he0, norm_zero] at hnorm; norm_num at hnorm
  exact ⟨kktP2Laplacian, f, fun _ ↦ 10, 1, x, w, xStar, wStar, kktP2Laplacian_connected,
    zero_lt_one, fun _ _ ↦ rfl,
    ⟨1, 1, zero_lt_one, zero_lt_one, fun i ↦ (hprop i).2.1, fun i ↦ (hprop i).2.2⟩,
    hsum_ne, heq, htraj, htend, hkkt, hopt, huniq_opt⟩

private noncomputable def kktVec1 (t : ℝ) : AgentVec 1 :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ t

private lemma kktVec1_apply (t : ℝ) (i : Fin 1) : kktVec1 t i = t := rfl

private lemma kktVec1_coord (x : AgentVec 1) : kktVec1 (x 0) = x := by
  ext i; fin_cases i; rfl

private lemma norm_kktVec1_sub (x y : AgentVec 1) : ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs (x 0 - y 0)

private lemma norm_kktVec1 (x : AgentVec 1) : ‖x‖ = |x 0| := by
  simpa using norm_kktVec1_sub x 0

private lemma inner_kktVec1 (x y : AgentVec 1) : inner ℝ x y = x 0 * y 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private noncomputable def kktProj0CLM : AgentVec 1 →L[ℝ] ℝ where
  toFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)

private lemma kktProj0CLM_apply (z : AgentVec 1) : kktProj0CLM z = z 0 := rfl

private lemma gradient_kktVec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (kktVec1 s)) (g' t) t) (x : AgentVec 1) :
    gradient f x = kktVec1 (g' (x 0)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hf (x 0)).hasFDerivAt.comp x kktProj0CLM.hasFDerivAt
  have hfun : (fun s : ℝ ↦ f (kktVec1 s)) ∘ kktProj0CLM = f := by
    ext z; exact congrArg f (kktVec1_coord z)
  have hlin : (ContinuousLinearMap.toSpanSingleton ℝ (g' (x 0))).comp kktProj0CLM =
      InnerProductSpace.toDual ℝ (AgentVec 1) (kktVec1 (g' (x 0))) := by
    ext z; simp [inner_kktVec1, kktProj0CLM_apply, kktVec1_apply, mul_comm]
  rwa [hfun, hlin] at hcomp

private lemma differentiable_kktVec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (kktVec1 s)) (g' t) t) :
    Differentiable ℝ f := fun x ↦ by
  have hcomp := (hf (x 0)).hasFDerivAt.comp x kktProj0CLM.hasFDerivAt
  have hfun : (fun s : ℝ ↦ f (kktVec1 s)) ∘ kktProj0CLM = f := by
    ext z; exact congrArg f (kktVec1_coord z)
  rw [hfun] at hcomp; exact hcomp.differentiableAt

private noncomputable def oscCost (a : ℝ) (x : AgentVec 1) : ℝ :=
  a * x 0 + (1 - Real.cos (x 0))

private lemma hasDerivAt_oscCost1D (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ oscCost a (kktVec1 s)) (a + Real.sin t) t := by
  have h := ((hasDerivAt_id t).const_mul a).add
    ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))
  convert h using 1
  · ext s; simp [oscCost, kktVec1_apply]
  · ring

private lemma oscCost_gradient (a : ℝ) (x : AgentVec 1) :
    gradient (oscCost a) x = kktVec1 (a + Real.sin (x 0)) :=
  gradient_kktVec1 (hasDerivAt_oscCost1D a) x

private lemma oscCost_isMSmooth (a : ℝ) : IsMSmooth 1 (oscCost a) := by
  refine isMSmooth_iff.mpr ⟨zero_lt_one, fun z₁ z₂ ↦ ?_,
    differentiable_kktVec1 (hasDerivAt_oscCost1D a)⟩
  rw [oscCost_gradient, oscCost_gradient, one_mul, norm_kktVec1, norm_kktVec1_sub]
  simp only [PiLp.sub_apply, kktVec1_apply, add_sub_add_left_eq_sub]
  exact Real.abs_sin_sub_sin_le (z₁ 0) (z₂ 0)

private lemma oscCost_not_convex (a : ℝ) : ¬ ConvexOn ℝ Set.univ (oscCost a) := by
  intro hc
  have hineq := hc.2 (Set.mem_univ (0 : AgentVec 1)) (Set.mem_univ (kktVec1 (2 * Real.pi)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (0 : AgentVec 1) + (1 / 2 : ℝ) • kktVec1 (2 * Real.pi) =
      kktVec1 Real.pi := by
    ext i; fin_cases i; simp [kktVec1_apply]
  rw [hmid] at hineq
  simp only [oscCost, PiLp.zero_apply, kktVec1_apply, Real.cos_zero, Real.cos_pi,
    Real.cos_two_pi, mul_zero, sub_self, add_zero, smul_eq_mul] at hineq
  linarith

private lemma oscCost_convexOn_ball (a : ℝ) :
    ConvexOn ℝ (Metric.ball (0 : AgentVec 1) 1) (oscCost a) := by
  let phi : ℝ → ℝ := fun s ↦ oscCost a (kktVec1 s)
  let D : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hd1D : ∀ s, HasDerivAt phi (a + Real.sin s) s := hasDerivAt_oscCost1D a
  have hdiff1D : Differentiable ℝ phi := fun s ↦ (hd1D s).differentiableAt
  have hmono : MonotoneOn (deriv phi) (interior D) := fun x hx y hy hxy ↦ by
    rw [(hd1D x).deriv, (hd1D y).deriv]
    exact add_le_add_right (Real.monotoneOn_sin (interior_subset hx) (interior_subset hy) hxy) a
  have hphi_conv : ConvexOn ℝ D phi :=
    hmono.convexOn_of_deriv (convex_Icc _ _) hdiff1D.continuous.continuousOn
      hdiff1D.differentiableOn
  refine ⟨convex_ball 0 1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hmemD : ∀ z ∈ Metric.ball (0 : AgentVec 1) 1, z 0 ∈ D := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_kktVec1] at hz
    have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have habs := abs_lt.mp hz
    exact ⟨by linarith, by linarith⟩
  have hineq := hphi_conv.2 (hmemD x hx) (hmemD y hy) hu hv huv
  simpa [phi, oscCost, kktVec1_apply, smul_eq_mul] using hineq

/-- Non-degenerate non-convex constrained witness for
`consensusKKT_implies_localOptimal_of_localConvex` and `rapKKT_implies_localOptimal_of_localConvex`
on `Fin 2`: each cost is `1`-smooth and fails global convexity on `Set.univ`, `xStar = 0` has
non-zero individual gradients (so it is not an unconstrained minimizer), yet `xStar` is a KKT
point and locally optimal for both consensus (3.2) and RAP (3.1) because each cost is convex on
`Metric.ball 0 1`. -/
theorem kkt_localConvex_nonconvex_witness :
    let f : Fin 2 → AgentVec 1 → ℝ := fun i x ↦
      (if i = 0 then x 0 else -(x 0)) + (1 - Real.cos (x 0))
    let g : Fin 2 → AgentVec 1 → ℝ := fun _ x ↦ x 0 + (1 - Real.cos (x 0))
    let q : Fin 2 → AgentVec 1 := fun _ ↦ 0
    let xStar : Fin 2 → AgentVec 1 := fun _ ↦ 0
    (∀ i, IsMSmooth 1 (f i)) ∧ (∀ i, IsMSmooth 1 (g i)) ∧
      (∀ i, ¬ ConvexOn ℝ Set.univ (f i)) ∧ (∀ i, ¬ ConvexOn ℝ Set.univ (g i)) ∧
      (∀ i, gradient (f i) (xStar i) ≠ 0) ∧ (∀ i, gradient (g i) (xStar i) ≠ 0) ∧
      IsConsensusKKT f xStar ∧ IsConsensusLocalOptimal f xStar ∧
      IsRAPKKT g q xStar ∧ IsRAPLocalOptimal g q xStar := by
  intro f g q xStar
  have hf0 : f 0 = oscCost 1 := funext fun x ↦ by simp [f, oscCost]
  have hf1 : f 1 = oscCost (-1) := funext fun x ↦ by simp [f, oscCost]
  have hg_eq : ∀ i, g i = oscCost 1 := fun _ ↦ funext fun x ↦ by simp [g, oscCost]
  have hgrad_f0 : gradient (f 0) (xStar 0) = kktVec1 1 := by
    rw [hf0, oscCost_gradient]; simp [xStar]
  have hgrad_f1 : gradient (f 1) (xStar 1) = kktVec1 (-1) := by
    rw [hf1, oscCost_gradient]; simp [xStar]
  have hgrad_g : ∀ i, gradient (g i) (xStar i) = kktVec1 1 := fun i ↦ by
    rw [hg_eq i, oscCost_gradient]; simp [xStar]
  have hne1 : kktVec1 1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : AgentVec 1 ↦ v 0) h
    simp [kktVec1_apply] at h0
  have hne_m1 : kktVec1 (-1) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : AgentVec 1 ↦ v 0) h
    simp [kktVec1_apply] at h0
  have hkkt_f : IsConsensusKKT f xStar := by
    rw [isConsensusKKT_iff]
    refine ⟨isConsensusFeasible_iff.mpr fun _ _ ↦ rfl, ?_, fun i ↦ ?_⟩
    · rw [Fin.sum_univ_two, hgrad_f0, hgrad_f1]
      ext k; simp [kktVec1_apply]
    · fin_cases i
      · exact (hf0 ▸ oscCost_isMSmooth 1).differentiable _
      · exact (hf1 ▸ oscCost_isMSmooth (-1)).differentiable _
  have hloc_f : IsConsensusLocalOptimal f xStar :=
    consensusKKT_implies_localOptimal_of_localConvex hkkt_f fun i ↦ ⟨1, zero_lt_one, by
      fin_cases i
      · exact hf0 ▸ oscCost_convexOn_ball 1
      · exact hf1 ▸ oscCost_convexOn_ball (-1)⟩
  have hkkt_g : IsRAPKKT g q xStar := by
    rw [isRAPKKT_iff]
    refine ⟨by simp [isRAPFeasible_iff, xStar, q],
      ⟨-kktVec1 1, fun i ↦ by rw [hgrad_g i, add_neg_cancel]⟩,
      fun i ↦ (hg_eq i ▸ oscCost_isMSmooth 1).differentiable _⟩
  have hloc_g : IsRAPLocalOptimal g q xStar :=
    rapKKT_implies_localOptimal_of_localConvex hkkt_g fun i ↦
      ⟨1, zero_lt_one, by rw [hg_eq i]; exact oscCost_convexOn_ball 1⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      hkkt_f, hloc_f, hkkt_g, hloc_g⟩
  · fin_cases i; exacts [hf0 ▸ oscCost_isMSmooth 1, hf1 ▸ oscCost_isMSmooth (-1)]
  · rw [hg_eq i]; exact oscCost_isMSmooth 1
  · fin_cases i; exacts [hf0 ▸ oscCost_not_convex 1, hf1 ▸ oscCost_not_convex (-1)]
  · rw [hg_eq i]; exact oscCost_not_convex 1
  · fin_cases i; exacts [hgrad_f0 ▸ hne1, hgrad_f1 ▸ hne_m1]
  · rw [hgrad_g i]; exact hne1

end IVPKKTWitness

end Papers.arxiv_2409_03188
