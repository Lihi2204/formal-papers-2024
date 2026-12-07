module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.HangingDoubleEdge
public import Papers.arxiv_2404_07881.MomentBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Combinatorial Negligibility and High-Probability Convergence

Formalizes Section 4.1 (`results-statement.tex:44-80`), Appendix A.2
(`app-omitted-proofs.tex:104-123`), and Appendix A.3 (`app-scalars.tex:59-79`) of Jones and
Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2404_07881

/-- Combinatorial exponent $|V(\alpha)| - 1 - |E(\alpha)| + |I(\alpha)|$ of a vector diagram
(`def:combinatorially-negligible`). -/
@[expose] def VectorDiagram.combExponent (α : VectorDiagram) : ℤ :=
  (α.numNonRoot : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ)

theorem VectorDiagram.combExponent_eq (α : VectorDiagram) :
    α.combExponent = (α.numNonRoot : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ) := rfl

/-- Combinatorial exponent $|V(\alpha)| - |E(\alpha)| + |I(\alpha)|$ of a scalar diagram
(`def:combinatorially-negligible-scalar`). -/
@[expose] def ScalarDiagram.combExponent (α : ScalarDiagram) : ℤ :=
  (α.numVerts : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ)

theorem ScalarDiagram.combExponent_eq (α : ScalarDiagram) :
    α.combExponent = (α.numVerts : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ) := rfl

/-- Coefficient sequence bounded by $O(n^{-m/2})$ (corresponding to $k = m/2$ with
$2k \in \mathbb{Z}$ in `def:combinatorially-negligible`). -/
@[expose] def CoeffDecayHalf (a : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |a n| ≤ C * (n : ℝ) ^ (-(m : ℝ) / 2)

/-- Coefficient sequence of exact order $\Theta(n^{-m/2})$. -/
@[expose] def CoeffThetaHalf (a : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ n : ℕ, 1 ≤ n →
    C₁ * (n : ℝ) ^ (-(m : ℝ) / 2) ≤ |a n| ∧ |a n| ≤ C₂ * (n : ℝ) ^ (-(m : ℝ) / 2)

/-- **Combinatorially negligible vector term** (`results-statement.tex`,
Definition `def:combinatorially-negligible`): $a_n Z_\alpha$ with $a_n = O(n^{-m/2})$ and
$|V(\alpha)| - 1 - |E(\alpha)| + |I(\alpha)| \le m - 1$ (which automatically includes $a_n = 0$). -/
@[expose] def IsCombNegTerm (a : ℕ → ℝ) (α : VectorDiagram) : Prop :=
  ∃ m : ℕ, CoeffDecayHalf a m ∧ α.combExponent ≤ (m : ℤ) - 1

/-- Vector term of **combinatorial order at most 1**: $a_n = O(n^{-m/2})$ and
$|V(\alpha)| - 1 - |E(\alpha)| + |I(\alpha)| \le m$. -/
@[expose] def IsCombOrderAtMostOneTerm (a : ℕ → ℝ) (α : VectorDiagram) : Prop :=
  ∃ m : ℕ, CoeffDecayHalf a m ∧ α.combExponent ≤ (m : ℤ)

/-- Vector term of **combinatorial order 1** (`def:combinatorially-negligible` (2)). -/
@[expose] def IsCombOrderOneTerm (a : ℕ → ℝ) (α : VectorDiagram) : Prop :=
  ∃ m : ℕ, CoeffThetaHalf a m ∧ α.combExponent = (m : ℤ)

/-- **Combinatorially negligible scalar term** (`app-scalars.tex`,
Definition `def:combinatorially-negligible-scalar`). -/
@[expose] def IsCombNegScalarTerm (a : ℕ → ℝ) (α : ScalarDiagram) : Prop :=
  ∃ m : ℕ, CoeffDecayHalf a m ∧ α.combExponent ≤ (m : ℤ) - 1

/-- Scalar term of combinatorial order at most 1. -/
@[expose] def IsCombOrderAtMostOneScalarTerm (a : ℕ → ℝ) (α : ScalarDiagram) : Prop :=
  ∃ m : ℕ, CoeffDecayHalf a m ∧ α.combExponent ≤ (m : ℤ)

/-- Scalar term of **combinatorial order 1** (`def:combinatorially-negligible-scalar`). -/
@[expose] def IsCombOrderOneScalarTerm (a : ℕ → ℝ) (α : ScalarDiagram) : Prop :=
  ∃ m : ℕ, CoeffThetaHalf a m ∧ α.combExponent = (m : ℤ)

theorem isCombNegTerm_zero (α : VectorDiagram) : IsCombNegTerm (fun _ ↦ 0) α := by
  refine ⟨Int.toNat (max 0 (α.combExponent + 1)), ⟨0, le_rfl, fun n _ ↦ by simp⟩, ?_⟩
  omega

theorem isCombNegScalarTerm_zero (α : ScalarDiagram) : IsCombNegScalarTerm (fun _ ↦ 0) α := by
  refine ⟨Int.toNat (max 0 (α.combExponent + 1)), ⟨0, le_rfl, fun n _ ↦ by simp⟩, ?_⟩
  omega

theorem IsCombNegTerm.to_orderAtMostOne {a : ℕ → ℝ} {α : VectorDiagram}
    (h : IsCombNegTerm a α) : IsCombOrderAtMostOneTerm a α :=
  let ⟨m, hd, hex⟩ := h; ⟨m, hd, by omega⟩

theorem IsCombNegScalarTerm.to_orderAtMostOne {a : ℕ → ℝ} {α : ScalarDiagram}
    (h : IsCombNegScalarTerm a α) : IsCombOrderAtMostOneScalarTerm a α :=
  let ⟨m, hd, hex⟩ := h; ⟨m, hd, by omega⟩

theorem coeffDecayHalf_const (c : ℝ) : CoeffDecayHalf (fun _ ↦ c) 0 :=
  ⟨|c|, abs_nonneg c, fun _ _ ↦ by simp⟩

theorem coeffDecayHalf_mul {a b : ℕ → ℝ} {m₁ m₂ : ℕ}
    (ha : CoeffDecayHalf a m₁) (hb : CoeffDecayHalf b m₂) :
    CoeffDecayHalf (fun n ↦ a n * b n) (m₁ + m₂) := by
  obtain ⟨C₁, hC₁, h1⟩ := ha
  obtain ⟨C₂, hC₂, h2⟩ := hb
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_mul]
  calc |a n| * |b n|
    _ ≤ (C₁ * (n : ℝ) ^ (-(m₁ : ℝ) / 2)) * (C₂ * (n : ℝ) ^ (-(m₂ : ℝ) / 2)) :=
        mul_le_mul (h1 n hn) (h2 n hn) (abs_nonneg _)
          (mul_nonneg hC₁ (Real.rpow_nonneg hn_pos.le _))
    _ = C₁ * C₂ * ((n : ℝ) ^ (-(m₁ : ℝ) / 2) * (n : ℝ) ^ (-(m₂ : ℝ) / 2)) := by ring
    _ = C₁ * C₂ * (n : ℝ) ^ (-((m₁ + m₂ : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 2; push_cast; ring

theorem coeffDecayHalf_neg {a : ℕ → ℝ} {m : ℕ} (ha : CoeffDecayHalf a m) :
    CoeffDecayHalf (fun n ↦ -a n) m := by
  obtain ⟨C, hC, h⟩ := ha
  exact ⟨C, hC, fun n hn ↦ by rw [abs_neg]; exact h n hn⟩

theorem coeffDecayHalf_const_mul {a : ℕ → ℝ} {m : ℕ} (c : ℝ) (ha : CoeffDecayHalf a m) :
    CoeffDecayHalf (fun n ↦ c * a n) m := by
  simpa using coeffDecayHalf_mul (coeffDecayHalf_const c) ha

theorem coeffDecayHalf_inv_n : CoeffDecayHalf (fun n ↦ ((n : ℝ)⁻¹)) 2 := by
  refine ⟨1, zero_le_one, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_of_pos (inv_pos.mpr hn_pos), one_mul]
  have : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
  rw [this, Real.rpow_neg_one]

/-- **Asymptotic equality $\eqinf$ for vector diagram expressions** (`results-statement.tex`,
Definition `def:asymptotic-equality`): $x - y$ is a finite linear combination of combinatorially
negligible vector diagram terms (for all $n > 0$ and symmetric $A$). -/
@[expose] def VectorDiagramEqInf (x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × VectorDiagram),
    (∀ t ∈ L, IsCombNegTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j = A j i) → ∀ i : Fin n,
      x n A i - y n A i = (L.map fun t ↦ t.1 n * t.2.evalVector A i).sum

/-- A vector diagram expression of combinatorial order at most 1 (finite linear combination of
order-at-most-1 terms). -/
@[expose] def IsOrderAtMostOneVectorExpr
    (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × VectorDiagram),
    (∀ t ∈ L, IsCombOrderAtMostOneTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j = A j i) → ∀ i : Fin n,
      x n A i = (L.map fun t ↦ t.1 n * t.2.evalVector A i).sum

/-- **Asymptotic equality $\eqinf$ for scalar diagram expressions** (`app-scalars.tex`,
Definition `def:combinatorially-negligible-scalar`). -/
@[expose] def ScalarDiagramEqInf (x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × ScalarDiagram),
    (∀ t ∈ L, IsCombNegScalarTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j = A j i) →
      x n A - y n A = (L.map fun t ↦ t.1 n * t.2.evalScalar A).sum

/-- A scalar diagram expression of combinatorial order at most 1. -/
@[expose] def IsOrderAtMostOneScalarExpr (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × ScalarDiagram),
    (∀ t ∈ L, IsCombOrderAtMostOneScalarTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j = A j i) →
      x n A = (L.map fun t ↦ t.1 n * t.2.evalScalar A).sum

theorem VectorDiagramEqInf.refl (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ) :
    VectorDiagramEqInf x x :=
  ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ _ _ _ ↦ by simp⟩

theorem VectorDiagramEqInf.symm {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (h : VectorDiagramEqInf x y) : VectorDiagramEqInf y x := by
  obtain ⟨L, hneg, heq⟩ := h
  refine ⟨L.map (fun t ↦ (fun n ↦ -t.1 n, t.2)), ?_, fun n hn A hA i ↦ ?_⟩
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    obtain ⟨m, hd, hex⟩ := hneg t' ht'
    exact ⟨m, coeffDecayHalf_neg hd, hex⟩
  · rw [show y n A i - x n A i = -(x n A i - y n A i) by ring, heq n hn A hA i, List.map_map]
    clear hneg heq
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, neg_mul]; linarith

theorem VectorDiagramEqInf.trans {x y z : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hxy : VectorDiagramEqInf x y) (hyz : VectorDiagramEqInf y z) : VectorDiagramEqInf x z := by
  obtain ⟨L₁, h1, heq1⟩ := hxy
  obtain ⟨L₂, h2, heq2⟩ := hyz
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (h1 t) (h2 t), fun n hn A hA i ↦ ?_⟩
  rw [List.map_append, List.sum_append, ← heq1 n hn A hA i, ← heq2 n hn A hA i]; ring

theorem VectorDiagramEqInf.add {x₁ y₁ x₂ y₂ : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (h₁ : VectorDiagramEqInf x₁ y₁) (h₂ : VectorDiagramEqInf x₂ y₂) :
    VectorDiagramEqInf (fun n A i ↦ x₁ n A i + x₂ n A i) (fun n A i ↦ y₁ n A i + y₂ n A i) := by
  obtain ⟨L₁, hn₁, heq₁⟩ := h₁
  obtain ⟨L₂, hn₂, heq₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (hn₁ t) (hn₂ t), fun n hn A hA i ↦ ?_⟩
  rw [List.map_append, List.sum_append, ← heq₁ n hn A hA i, ← heq₂ n hn A hA i]; ring

theorem VectorDiagramEqInf.const_mul (c : ℝ)
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ} (h : VectorDiagramEqInf x y) :
    VectorDiagramEqInf (fun n A i ↦ c * x n A i) (fun n A i ↦ c * y n A i) := by
  obtain ⟨L, hneg, heq⟩ := h
  refine ⟨L.map (fun t ↦ (fun n ↦ c * t.1 n, t.2)), ?_, fun n hn A hA i ↦ ?_⟩
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    obtain ⟨m, hd, hex⟩ := hneg t' ht'
    exact ⟨m, coeffDecayHalf_const_mul c hd, hex⟩
  · rw [← mul_sub, heq n hn A hA i, List.map_map]
    clear hneg heq
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [mul_add, ← ih]; ring

theorem ScalarDiagramEqInf.refl (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ) :
    ScalarDiagramEqInf x x :=
  ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ _ _ ↦ by simp⟩

theorem ScalarDiagramEqInf.symm {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (h : ScalarDiagramEqInf x y) : ScalarDiagramEqInf y x := by
  obtain ⟨L, hneg, heq⟩ := h
  refine ⟨L.map (fun t ↦ (fun n ↦ -t.1 n, t.2)), ?_, fun n hn A hA ↦ ?_⟩
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    obtain ⟨m, hd, hex⟩ := hneg t' ht'
    exact ⟨m, coeffDecayHalf_neg hd, hex⟩
  · rw [show y n A - x n A = -(x n A - y n A) by ring, heq n hn A hA, List.map_map]
    clear hneg heq
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, neg_mul]; linarith

theorem ScalarDiagramEqInf.trans {x y z : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hxy : ScalarDiagramEqInf x y) (hyz : ScalarDiagramEqInf y z) : ScalarDiagramEqInf x z := by
  obtain ⟨L₁, h1, heq1⟩ := hxy
  obtain ⟨L₂, h2, heq2⟩ := hyz
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (h1 t) (h2 t), fun n hn A hA ↦ ?_⟩
  rw [List.map_append, List.sum_append, ← heq1 n hn A hA, ← heq2 n hn A hA]; ring

theorem ScalarDiagramEqInf.add {x₁ y₁ x₂ y₂ : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (h₁ : ScalarDiagramEqInf x₁ y₁) (h₂ : ScalarDiagramEqInf x₂ y₂) :
    ScalarDiagramEqInf (fun n A ↦ x₁ n A + x₂ n A) (fun n A ↦ y₁ n A + y₂ n A) := by
  obtain ⟨L₁, hn₁, heq₁⟩ := h₁
  obtain ⟨L₂, hn₂, heq₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (hn₁ t) (hn₂ t), fun n hn A hA ↦ ?_⟩
  rw [List.map_append, List.sum_append, ← heq₁ n hn A hA, ← heq₂ n hn A hA]; ring

theorem ScalarDiagramEqInf.const_mul (c : ℝ)
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ} (h : ScalarDiagramEqInf x y) :
    ScalarDiagramEqInf (fun n A ↦ c * x n A) (fun n A ↦ c * y n A) := by
  obtain ⟨L, hneg, heq⟩ := h
  refine ⟨L.map (fun t ↦ (fun n ↦ c * t.1 n, t.2)), ?_, fun n hn A hA ↦ ?_⟩
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    obtain ⟨m, hd, hex⟩ := hneg t' ht'
    exact ⟨m, coeffDecayHalf_const_mul c hd, hex⟩
  · rw [← mul_sub, heq n hn A hA, List.map_map]
    clear hneg heq
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [mul_add, ← ih]; ring

/-! ### High-Probability Convergence (`lem:eqinf-almostsure`, `lem:almost-sure-scalar`) -/

private theorem fin_sum_get_eq_list_map_sum {α : Type*} (L : List α) (f : α → ℝ) :
    ∑ k : Fin L.length, f (L.get k) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    change (∑ j : Fin (l.length + 1), f ((a :: l).get j)) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

/-- Explicit per-$n$ tail bound for a single random variable $X$ whose even moments satisfy
$\mathbb{E}[X^{2p}] \le (D \cdot p^\gamma)^{2p} \cdot n^{-p}$. Because the constant depends only
on $(D, \gamma, c)$, it applies uniformly across all coordinates $i \in [n]$. -/
private theorem tail_of_even_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D γ : ℝ} (hD : 1 ≤ D) (hγ : 0 ≤ γ)
    {n : ℕ} (hn : 1 ≤ n) {X : Ω → ℝ}
    (hint : ∀ p : ℕ, Integrable (fun ω ↦ (X ω) ^ (2 * p)) P)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      ∫ ω, (X ω) ^ (2 * p) ∂P ≤ (D * (p : ℝ) ^ γ) ^ (2 * p) * (n : ℝ) ^ (-(p : ℝ)))
    (c : ℝ) :
    P.real { ω | (Real.log ((n : ℝ) + 2)) ^ (γ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |X ω| } ≤
      max 1 (((Nat.ceil (Real.exp (D * (2 : ℝ) ^ γ * Real.exp (max c 0 / 2))) + 1 : ℕ) : ℝ) ^
        max c 0) * (n : ℝ) ^ (-c) := by
  let c' : ℝ := max c 0
  let B : ℝ := D * (2 : ℝ) ^ γ * Real.exp (c' / 2)
  have hB_pos : 0 < B := by positivity
  let N₀ : ℕ := Nat.ceil (Real.exp B) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h8 := two_le_log_add_two_pow_eight hn
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have : (Real.log ((n : ℝ) + 2)) ^ 8 < 1 := pow_lt_one₀ hnn hlt (by norm_num)
    linarith
  by_cases hbig : N₀ ≤ n
  · let p : ℕ := Nat.ceil (Real.log ((n : ℝ) + 2))
    have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : Real.log ((n : ℝ) + 2) ≤ 0 := by simpa [p] using Nat.ceil_eq_zero.mp h0
      linarith)
    have hp_ge : Real.log ((n : ℝ) + 2) ≤ (p : ℝ) := Nat.le_ceil _
    have hp_le : (p : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
      have h1 : (p : ℝ) < Real.log ((n : ℝ) + 2) + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hlog_ge_B : B ≤ Real.log ((n : ℝ) + 2) := by
      have h1 : Real.exp B ≤ (n : ℝ) + 2 := by
        have h2 : Real.exp B ≤ (N₀ : ℝ) := by
          have := Nat.le_ceil (Real.exp B)
          have hN : (N₀ : ℝ) = (Nat.ceil (Real.exp B) : ℝ) + 1 := by simp [N₀]
          linarith
        have h3 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hbig
        linarith
      calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
        _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos B) h1
    let ε : ℝ := (Real.log ((n : ℝ) + 2)) ^ (γ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hmarkov : P.real { ω | ε < |X ω| } ≤ (∫ ω, (X ω) ^ (2 * p) ∂P) / ε ^ (2 * p) := by
      have hsub_set : { ω | ε < |X ω| } ⊆ { ω | ε ^ (2 * p) ≤ (X ω) ^ (2 * p) } := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hsq : (X ω) ^ (2 * p) = |X ω| ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
        rw [hsq]
        exact pow_le_pow_left₀ hε_pos.le hω.le (2 * p)
      have hle_m := measureReal_mono hsub_set (measure_ne_top P _)
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω ↦ show 0 ≤ (X ω) ^ (2 * p) by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p)
        (hint p) (ε ^ (2 * p))
      rw [le_div_iff₀ (pow_pos hε_pos (2 * p)), mul_comm]
      exact (mul_le_mul_of_nonneg_left hle_m (pow_nonneg hε_pos.le _)).trans hmk
    have hmom_p := hmom p hp1
    have hratio : ((D * (p : ℝ) ^ γ) ^ (2 * p) * (n : ℝ) ^ (-(p : ℝ))) / ε ^ (2 * p) ≤
        (Real.exp (-(c' / 2))) ^ (2 * p) := by
      have hε_pow : ε ^ (2 * p) =
          ((Real.log ((n : ℝ) + 2)) ^ (γ + 1)) ^ (2 * p) * (n : ℝ) ^ (-(p : ℝ)) := by
        dsimp only [ε]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hn_pos.le]
        congr 2; push_cast; ring
      rw [hε_pow, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hn_pos _).ne', ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (2 * p)
      have hpγ : (p : ℝ) ^ γ ≤ (2 : ℝ) ^ γ * (Real.log ((n : ℝ) + 2)) ^ γ := by
        rw [← Real.mul_rpow (by positivity) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) hp_le hγ
      have hlog_split : (Real.log ((n : ℝ) + 2)) ^ (γ + 1) =
          (Real.log ((n : ℝ) + 2)) ^ γ * Real.log ((n : ℝ) + 2) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _), hlog_split]
      have h1 : D * (p : ℝ) ^ γ ≤ (D * (2 : ℝ) ^ γ) * (Real.log ((n : ℝ) + 2)) ^ γ := by
        nlinarith [mul_le_mul_of_nonneg_left hpγ (by linarith : (0 : ℝ) ≤ D)]
      have h2 : D * (2 : ℝ) ^ γ ≤ Real.exp (-(c' / 2)) * Real.log ((n : ℝ) + 2) := by
        have hB' : D * (2 : ℝ) ^ γ * Real.exp (c' / 2) ≤ Real.log ((n : ℝ) + 2) := hlog_ge_B
        have h3 := mul_le_mul_of_nonneg_left hB' (Real.exp_pos (-(c' / 2))).le
        have hexp0 : Real.exp (-(c' / 2)) * Real.exp (c' / 2) = 1 := by
          rw [← Real.exp_add]; simp
        have h4 : Real.exp (-(c' / 2)) * (D * (2 : ℝ) ^ γ * Real.exp (c' / 2)) =
            D * (2 : ℝ) ^ γ := by
          calc Real.exp (-(c' / 2)) * (D * (2 : ℝ) ^ γ * Real.exp (c' / 2))
            _ = D * (2 : ℝ) ^ γ * (Real.exp (-(c' / 2)) * Real.exp (c' / 2)) := by ring
            _ = D * (2 : ℝ) ^ γ := by rw [hexp0, mul_one]
        linarith
      calc D * (p : ℝ) ^ γ
        _ ≤ (D * (2 : ℝ) ^ γ) * (Real.log ((n : ℝ) + 2)) ^ γ := h1
        _ ≤ (Real.exp (-(c' / 2)) * Real.log ((n : ℝ) + 2)) * (Real.log ((n : ℝ) + 2)) ^ γ :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith) _)
        _ = Real.exp (-(c' / 2)) * ((Real.log ((n : ℝ) + 2)) ^ γ * Real.log ((n : ℝ) + 2)) := by
            ring
    have hexp_le : (Real.exp (-(c' / 2))) ^ (2 * p) ≤ (n : ℝ) ^ (-c) := by
      rw [← Real.exp_nat_mul]
      have hlogn : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log hn_pos (by linarith)
      have hle_exp : ((2 * p : ℕ) : ℝ) * (-(c' / 2)) ≤ (-c) * Real.log (n : ℝ) := by
        have hc'1 : c ≤ c' := le_max_left c 0
        have hc'0 : 0 ≤ c' := le_max_right c 0
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
        push_cast; nlinarith
      calc Real.exp (((2 * p : ℕ) : ℝ) * (-(c' / 2)))
        _ ≤ Real.exp ((-c) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hle_exp
        _ = (n : ℝ) ^ (-c) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    calc P.real { ω | ε < |X ω| }
      _ ≤ (∫ ω, (X ω) ^ (2 * p) ∂P) / ε ^ (2 * p) := hmarkov
      _ ≤ ((D * (p : ℝ) ^ γ) ^ (2 * p) * (n : ℝ) ^ (-(p : ℝ))) / ε ^ (2 * p) :=
          div_le_div_of_nonneg_right hmom_p (pow_nonneg hε_pos.le _)
      _ ≤ (Real.exp (-(c' / 2))) ^ (2 * p) := hratio
      _ ≤ (n : ℝ) ^ (-c) := hexp_le
      _ ≤ max 1 ((N₀ : ℝ) ^ c') * (n : ℝ) ^ (-c) := by
          have := mul_le_mul_of_nonneg_right (le_max_left 1 ((N₀ : ℝ) ^ c'))
            (Real.rpow_nonneg hn_pos.le (-c))
          linarith
  · push Not at hbig
    have hprob1 : P.real { ω | (Real.log ((n : ℝ) + 2)) ^ (γ + 1) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) < |X ω| } ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have h1_le : (1 : ℝ) ≤ (N₀ : ℝ) ^ c' * (n : ℝ) ^ (-c) := by
      have hc'1 : c ≤ c' := le_max_left c 0
      have hc'0 : 0 ≤ c' := le_max_right c 0
      have hle_N : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hbig.le
      have hpow1 : (n : ℝ) ^ c ≤ (n : ℝ) ^ c' :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hc'1
      have hpow2 : (n : ℝ) ^ c' ≤ (N₀ : ℝ) ^ c' :=
        Real.rpow_le_rpow hn_pos.le hle_N hc'0
      have hmul := mul_le_mul_of_nonneg_right (hpow1.trans hpow2)
        (Real.rpow_nonneg hn_pos.le (-c))
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    calc P.real _ ≤ 1 := hprob1
      _ ≤ (N₀ : ℝ) ^ c' * (n : ℝ) ^ (-c) := h1_le
      _ ≤ max 1 ((N₀ : ℝ) ^ c') * (n : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hn_pos.le (-c))

private theorem single_combNegTerm_approxOTildeHalf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A) {a : ℕ → ℝ} {α : VectorDiagram}
    (hneg : IsCombNegTerm a α) :
    ApproxOTildeHalf P (fun n ω i ↦ a n * α.evalVector (A n ω) i) (fun _ _ _ ↦ 0) := by
  have : IsProbabilityMeasure P := (hA 1).1
  obtain ⟨m, ⟨C₀, hC₀, ha_bd⟩, hexp⟩ := hneg
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := (hA 1).2.1.2
  obtain ⟨B₂, hB₂_pos, hB₂⟩ := (hA 1).2.2.1.2
  let B : ℝ := max 1 (max B₁ B₂)
  let K := α.edgeWeight
  let V := α.numNonRoot + 1
  let γ : ℝ := (K : ℝ) / 2 + (V : ℝ)
  let D : ℝ := max 1 (max 1 C₀ * B ^ K * (2 * (K : ℝ)) ^ ((K : ℝ) / 2) *
      (2 : ℝ) ^ K * (2 * (V : ℝ)) ^ V)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hγ_nn : 0 ≤ γ := by positivity
  refine ⟨γ + 1, by positivity, ?_⟩
  have hcoord : ∀ c : ℝ, ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (i : Fin n),
      P.real ({ ω | |a n * α.evalVector (A n ω) i - 0| ≤
        (Real.log ((n : ℝ) + 2)) ^ (γ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) })ᶜ ≤
        L * (n : ℝ) ^ (-c) := by
    intro c
    let c' : ℝ := max c 0
    let N₀ : ℕ := Nat.ceil (Real.exp (D * (2 : ℝ) ^ γ * Real.exp (c' / 2))) + 1
    refine ⟨max 1 ((N₀ : ℝ) ^ c'), by positivity, fun n i ↦ ?_⟩
    have hn : 1 ≤ n := Fin.pos i
    have hAn := hA n
    have hcompl : ({ ω | |a n * α.evalVector (A n ω) i - 0| ≤
        (Real.log ((n : ℝ) + 2)) ^ (γ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) })ᶜ =
        { ω | (Real.log ((n : ℝ) + 2)) ^ (γ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) <
          |a n * α.evalVector (A n ω) i| } := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, not_le]
    rw [hcompl]
    refine tail_of_even_moment_bound hD1 hγ_nn hn (X := fun ω ↦ a n * α.evalVector (A n ω) i)
      ?_ ?_ c
    · intro p
      simp_rw [mul_pow]
      refine Integrable.const_mul ?_ _
      let Emb := { φ : Fin (α.numNonRoot + 1) ↪ Fin n // φ 0 = i }
      have hrew : ∀ ω, (α.evalVector (A n ω) i) ^ (2 * p) =
          ∑ Φ : Fin (2 * p) → Emb,
            ((∑ r : Fin (2 * p), α.edges1.map (Sym2.map (Φ r).1)).map
              (sym2Entry (A n ω))).prod *
            ((∑ r : Fin (2 * p), α.edges2.map (Sym2.map (Φ r).1)).map
              (fun e ↦ sym2Entry (A n ω) e ^ 2 - (n : ℝ)⁻¹)).prod := by
        intro ω
        simp only [VectorDiagram.evalVector_eq]
        have hcoe : (∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
            (α.edges1.map (fun e ↦ sym2Entry (A n ω) (e.map φ))).prod *
            (α.edges2.map (fun e ↦ sym2Entry (A n ω) (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
          ∑ φ : Emb,
            (α.edges1.map (fun e ↦ sym2Entry (A n ω) (e.map φ.1))).prod *
            (α.edges2.map (fun e ↦ sym2Entry (A n ω) (e.map φ.1) ^ 2 - (n : ℝ)⁻¹)).prod := by
          rw [← Finset.sum_coe_sort]
          exact Fintype.sum_equiv
            { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, (Finset.mem_filter.mp hφ).2⟩
              invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun _ ↦ rfl
        rw [hcoe]
        conv_lhs =>
          rw [← Finset.card_fin (2 * p),
            ← Finset.prod_const (s := (Finset.univ : Finset (Fin (2 * p))))]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun Φ _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        have hms_map : ∀ (f : Fin (2 * p) → Multiset (Sym2 (Fin n))) (g : Sym2 (Fin n) → ℝ),
            ((∑ r : Fin (2 * p), f r).map g).prod = ∏ r : Fin (2 * p), ((f r).map g).prod :=
          fun f g ↦ by
            have h : ∀ s : Finset (Fin (2 * p)),
                ((∑ r ∈ s, f r).map g).prod = ∏ r ∈ s, ((f r).map g).prod := fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add,
                  Multiset.prod_add, ih]
            exact h Finset.univ
        rw [hms_map, hms_map]
        congr 1
        · refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Multiset.map_map]; rfl
        · refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Multiset.map_map]; rfl
      simp_rw [hrew]
      exact integrable_finsetSum Finset.univ fun Φ _ ↦
        wigner_integrable_multiset_prod hn hAn _ _
    · intro p hp1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
      conv_lhs => arg 2; ext ω; rw [mul_pow]
      rw [integral_const_mul]
      have hpos_int : 0 ≤ ∫ ω, (α.evalVector (A n ω) i) ^ (2 * p) ∂P :=
        integral_nonneg fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
      have hbd := vectorDiagram_moment_bound hn hAn α (2 * p) i
      rw [abs_of_nonneg hpos_int] at hbd
      have ha_pow : (a n) ^ (2 * p) ≤ (max 1 C₀) ^ (2 * p) * (n : ℝ) ^ (-((m : ℝ) * (p : ℝ))) := by
        have h1 : (a n) ^ (2 * p) = |a n| ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
        rw [h1]
        have h2 : |a n| ≤ max 1 C₀ * (n : ℝ) ^ (-(m : ℝ) / 2) :=
          (ha_bd n hn).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀)
            (Real.rpow_nonneg hn_pos.le _))
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 (2 * p)
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(m : ℝ) / 2)),
          ← Real.rpow_mul hn_pos.le] at h3
        convert h3 using 3; push_cast; ring
      have hM_bd : wignerMomentBound μ μ₀ (2 * p * K) ≤
          B ^ (2 * p * K) * ((2 * (K : ℝ)) ^ ((K : ℝ) / 2)) ^ (2 * p) *
            ((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p) := by
        have hsub_le : wignerMomentBound μ μ₀ (2 * p * K) ≤
            B ^ (2 * p * K) * ((2 * p * K : ℕ) : ℝ) ^ (((2 * p * K : ℕ) : ℝ) / 2) := by
          dsimp only [wignerMomentBound_eq]
          refine max_le ?_ ?_
          · exact (hB₁ (2 * p * K)).2.trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hB₁_pos.le (le_trans (le_max_left B₁ B₂) (le_max_right 1 _)) _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          · exact (hB₂ (2 * p * K)).2.trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hB₂_pos.le (le_trans (le_max_right B₁ B₂) (le_max_right 1 _)) _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        refine hsub_le.trans (le_of_eq ?_)
        rcases eq_or_ne K 0 with hK0 | hK0
        · simp [hK0]
        · have hcast : ((2 * p * K : ℕ) : ℝ) = (2 * (K : ℝ)) * (p : ℝ) := by push_cast; ring
          have hexp_eq : (((2 * p * K : ℕ) : ℝ) / 2) = ((K : ℝ) / 2) * ((2 * p : ℕ) : ℝ) := by
            push_cast; ring
          rw [hexp_eq, hcast, Real.mul_rpow (by positivity) hp_pos.le,
            Real.rpow_mul (by positivity), Real.rpow_mul hp_pos.le,
            Real.rpow_natCast, Real.rpow_natCast]; ring
      have hpow_n : (n : ℝ) ^ (-((m : ℝ) * (p : ℝ))) *
          (n : ℝ) ^ (((2 * p : ℕ) : ℝ) / 2 *
            ((α.numNonRoot : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ))) ≤
          (n : ℝ) ^ (-(p : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) ?_
        have hexp_r : (α.numNonRoot : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ) ≤
            (m : ℝ) - 1 := by
          have : ((α.numNonRoot : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ)) ≤
              (m : ℤ) - 1 := hexp
          exact_mod_cast this
        push_cast; nlinarith
      have hcomb : max 1 C₀ ^ (2 * p) *
          (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
            ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V)) ≤ (D * (p : ℝ) ^ γ) ^ (2 * p) := by
        have hV_split : ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V) =
            ((2 * (V : ℝ)) ^ V) ^ (2 * p) * ((p : ℝ) ^ (V : ℝ)) ^ (2 * p) := by
          have hc : ((2 * p * V : ℕ) : ℝ) = (2 * (V : ℝ)) * (p : ℝ) := by push_cast; ring
          rw [hc, mul_pow, mul_comm (2 * p) V, Real.rpow_natCast]
          congr 1 <;> rw [pow_mul]
        have hB_pow : B ^ (2 * p * K) = (B ^ K) ^ (2 * p) := by rw [mul_comm (2 * p) K, pow_mul]
        have h2_pow : (2 : ℝ) ^ (2 * p * K) = ((2 : ℝ) ^ K) ^ (2 * p) := by
          rw [mul_comm (2 * p) K, pow_mul]
        have hγ_split : (p : ℝ) ^ γ = (p : ℝ) ^ ((K : ℝ) / 2) * (p : ℝ) ^ (V : ℝ) :=
          Real.rpow_add hp_pos _ _
        have hD_ge : max 1 C₀ * B ^ K * (2 * (K : ℝ)) ^ ((K : ℝ) / 2) *
            (2 : ℝ) ^ K * (2 * (V : ℝ)) ^ V ≤ D := le_max_right 1 _
        have hstep1 : max 1 C₀ ^ (2 * p) *
            (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
              ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V)) ≤
            max 1 C₀ ^ (2 * p) *
              ((B ^ (2 * p * K) * ((2 * (K : ℝ)) ^ ((K : ℝ) / 2)) ^ (2 * p) *
                ((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p)) *
                (2 : ℝ) ^ (2 * p * K) * ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_bd (by positivity))
              (by positivity))
            (by positivity)
        refine hstep1.trans ?_
        have heq_lhs : max 1 C₀ ^ (2 * p) *
            ((B ^ K) ^ (2 * p) * ((2 * (K : ℝ)) ^ ((K : ℝ) / 2)) ^ (2 * p) *
              ((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p) *
              ((2 : ℝ) ^ K) ^ (2 * p) *
              (((2 * (V : ℝ)) ^ V) ^ (2 * p) * ((p : ℝ) ^ (V : ℝ)) ^ (2 * p))) =
            (max 1 C₀ * B ^ K * (2 * (K : ℝ)) ^ ((K : ℝ) / 2) *
              (2 : ℝ) ^ K * (2 * (V : ℝ)) ^ V) ^ (2 * p) *
            (((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p) * ((p : ℝ) ^ (V : ℝ)) ^ (2 * p)) := by
          simp only [mul_pow]; ring
        rw [hV_split, hB_pow, h2_pow, hγ_split, heq_lhs]
        conv_rhs => rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD_ge (2 * p))
          (by positivity)
      calc (a n) ^ (2 * p) * ∫ ω, (α.evalVector (A n ω) i) ^ (2 * p) ∂P
        _ ≤ (max 1 C₀ ^ (2 * p) * (n : ℝ) ^ (-((m : ℝ) * (p : ℝ)))) *
            (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
              ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V) *
              (n : ℝ) ^ (((2 * p : ℕ) : ℝ) / 2 *
                ((α.numNonRoot : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ)))) :=
            mul_le_mul ha_pow hbd hpos_int (by positivity)
        _ = (max 1 C₀ ^ (2 * p) *
              (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
                ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V))) *
            ((n : ℝ) ^ (-((m : ℝ) * (p : ℝ))) *
              (n : ℝ) ^ (((2 * p : ℕ) : ℝ) / 2 *
                ((α.numNonRoot : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ)))) := by ring
        _ ≤ (D * (p : ℝ) ^ γ) ^ (2 * p) * (n : ℝ) ^ (-(p : ℝ)) :=
            mul_le_mul hcomb hpow_n (by positivity) (by positivity)
  have hinter := WithHighProb.iInter_fin hcoord
  refine hinter.mono fun n _ ω hω i ↦ ?_
  exact Set.mem_iInter.mp hω i

/-- **High-probability convergence for $\eqinf$ (vector diagrams)** (`results-statement.tex`,
Lemma `lem:eqinf-almostsure`): if $x \eqinf y$ then $\|x - y\|_\infty = \widetilde{O}(n^{-1/2})$
with high probability. -/
theorem vectorDiagramEqInf_approxOTildeHalf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A)
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hxy : VectorDiagramEqInf x y) :
    ApproxOTildeHalf P (fun n ω ↦ x n (A n ω)) (fun n ω ↦ y n (A n ω)) := by
  have : IsProbabilityMeasure P := (hA 1).1
  obtain ⟨L, hneg, heq⟩ := hxy
  have hsum := ApproxOTildeHalf.sum (Finset.univ : Finset (Fin L.length))
    (x := fun k n ω i ↦ (L.get k).1 n * (L.get k).2.evalVector (A n ω) i)
    (y := fun _ _ _ _ ↦ 0)
    (fun k _ ↦ single_combNegTerm_approxOTildeHalf hA (hneg (L.get k) (List.get_mem L k)))
  obtain ⟨C, hC, hwhp⟩ := hsum
  refine ⟨C, hC, hwhp.mono fun n hn ω hω i ↦ ?_⟩
  have hωi := hω i
  simp only [Finset.sum_const_zero, sub_zero] at hωi
  have hlist_sum := fin_sum_get_eq_list_map_sum L
    (fun t ↦ t.1 n * t.2.evalVector (A n ω) i)
  rw [heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω) i, ← hlist_sum]
  exact hωi

private theorem single_combNegScalarTerm_approxOTildeHalf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A) {a : ℕ → ℝ} {α : ScalarDiagram}
    (hneg : IsCombNegScalarTerm a α) :
    ScalarApproxOTildeHalf P (fun n ω ↦ a n * α.evalScalar (A n ω)) (fun _ _ ↦ 0) := by
  have : IsProbabilityMeasure P := (hA 1).1
  obtain ⟨m, ⟨C₀, hC₀, ha_bd⟩, hexp⟩ := hneg
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := (hA 1).2.1.2
  obtain ⟨B₂, hB₂_pos, hB₂⟩ := (hA 1).2.2.1.2
  let B : ℝ := max 1 (max B₁ B₂)
  let K := α.edgeWeight
  let V := α.numVerts
  let γ : ℝ := (K : ℝ) / 2 + (V : ℝ)
  let D : ℝ := max 1 (max 1 C₀ * B ^ K * (2 * (K : ℝ)) ^ ((K : ℝ) / 2) *
      (2 : ℝ) ^ K * (2 * (V : ℝ)) ^ V)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hγ_nn : 0 ≤ γ := by positivity
  refine ⟨γ + 1, by positivity, fun c ↦ ?_⟩
  let c' : ℝ := max c 0
  let N₀ : ℕ := Nat.ceil (Real.exp (D * (2 : ℝ) ^ γ * Real.exp (c' / 2))) + 1
  refine ⟨max 1 ((N₀ : ℝ) ^ c'), by positivity, fun n hn ↦ ?_⟩
  have hAn := hA n
  have hcompl : ({ ω | |a n * α.evalScalar (A n ω) - 0| ≤
      (Real.log ((n : ℝ) + 2)) ^ (γ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) })ᶜ =
      { ω | (Real.log ((n : ℝ) + 2)) ^ (γ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) <
        |a n * α.evalScalar (A n ω)| } := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, not_le]
  rw [hcompl]
  refine tail_of_even_moment_bound hD1 hγ_nn hn (X := fun ω ↦ a n * α.evalScalar (A n ω)) ?_ ?_ c
  · intro p
    simp_rw [mul_pow]
    refine Integrable.const_mul ?_ _
    let Emb := Fin α.numVerts ↪ Fin n
    have hrew : ∀ ω, (α.evalScalar (A n ω)) ^ (2 * p) =
        ∑ Φ : Fin (2 * p) → Emb,
          ((∑ r : Fin (2 * p), α.edges1.map (Sym2.map (Φ r))).map
            (sym2Entry (A n ω))).prod *
          ((∑ r : Fin (2 * p), α.edges2.map (Sym2.map (Φ r))).map
            (fun e ↦ sym2Entry (A n ω) e ^ 2 - (n : ℝ)⁻¹)).prod := by
      intro ω
      simp only [ScalarDiagram.evalScalar_eq]
      conv_lhs =>
        rw [← Finset.card_fin (2 * p),
          ← Finset.prod_const (s := (Finset.univ : Finset (Fin (2 * p))))]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun Φ _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      have hms_map : ∀ (f : Fin (2 * p) → Multiset (Sym2 (Fin n))) (g : Sym2 (Fin n) → ℝ),
          ((∑ r : Fin (2 * p), f r).map g).prod = ∏ r : Fin (2 * p), ((f r).map g).prod :=
        fun f g ↦ by
          have h : ∀ s : Finset (Fin (2 * p)),
              ((∑ r ∈ s, f r).map g).prod = ∏ r ∈ s, ((f r).map g).prod := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add,
                Multiset.prod_add, ih]
          exact h Finset.univ
      rw [hms_map, hms_map]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Multiset.map_map]; rfl
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Multiset.map_map]; rfl
    simp_rw [hrew]
    exact integrable_finsetSum Finset.univ fun Φ _ ↦
      wigner_integrable_multiset_prod hn hAn _ _
  · intro p hp1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    conv_lhs => arg 2; ext ω; rw [mul_pow]
    rw [integral_const_mul]
    have hpos_int : 0 ≤ ∫ ω, (α.evalScalar (A n ω)) ^ (2 * p) ∂P :=
      integral_nonneg fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
    have hbd := scalarDiagram_moment_bound hn hAn α (2 * p)
    rw [abs_of_nonneg hpos_int] at hbd
    have ha_pow : (a n) ^ (2 * p) ≤ (max 1 C₀) ^ (2 * p) * (n : ℝ) ^ (-((m : ℝ) * (p : ℝ))) := by
      have h1 : (a n) ^ (2 * p) = |a n| ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
      rw [h1]
      have h2 : |a n| ≤ max 1 C₀ * (n : ℝ) ^ (-(m : ℝ) / 2) :=
        (ha_bd n hn).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀)
          (Real.rpow_nonneg hn_pos.le _))
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 (2 * p)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(m : ℝ) / 2)),
        ← Real.rpow_mul hn_pos.le] at h3
      convert h3 using 3; push_cast; ring
    have hM_bd : wignerMomentBound μ μ₀ (2 * p * K) ≤
        B ^ (2 * p * K) * ((2 * (K : ℝ)) ^ ((K : ℝ) / 2)) ^ (2 * p) *
          ((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p) := by
      have hsub_le : wignerMomentBound μ μ₀ (2 * p * K) ≤
          B ^ (2 * p * K) * ((2 * p * K : ℕ) : ℝ) ^ (((2 * p * K : ℕ) : ℝ) / 2) := by
        dsimp only [wignerMomentBound_eq]
        refine max_le ?_ ?_
        · exact (hB₁ (2 * p * K)).2.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hB₁_pos.le (le_trans (le_max_left B₁ B₂) (le_max_right 1 _)) _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        · exact (hB₂ (2 * p * K)).2.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hB₂_pos.le (le_trans (le_max_right B₁ B₂) (le_max_right 1 _)) _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      refine hsub_le.trans (le_of_eq ?_)
      rcases eq_or_ne K 0 with hK0 | hK0
      · simp [hK0]
      · have hcast : ((2 * p * K : ℕ) : ℝ) = (2 * (K : ℝ)) * (p : ℝ) := by push_cast; ring
        have hexp_eq : (((2 * p * K : ℕ) : ℝ) / 2) = ((K : ℝ) / 2) * ((2 * p : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp_eq, hcast, Real.mul_rpow (by positivity) hp_pos.le,
          Real.rpow_mul (by positivity), Real.rpow_mul hp_pos.le,
          Real.rpow_natCast, Real.rpow_natCast]; ring
    have hpow_n : (n : ℝ) ^ (-((m : ℝ) * (p : ℝ))) *
        (n : ℝ) ^ (((2 * p : ℕ) : ℝ) / 2 *
          ((α.numVerts : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ))) ≤
        (n : ℝ) ^ (-(p : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) ?_
      have hexp_r : (α.numVerts : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ) ≤
          (m : ℝ) - 1 := by
        have : ((α.numVerts : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ)) ≤
            (m : ℤ) - 1 := hexp
        exact_mod_cast this
      push_cast; nlinarith
    have hcomb : max 1 C₀ ^ (2 * p) *
        (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
          ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V)) ≤ (D * (p : ℝ) ^ γ) ^ (2 * p) := by
      have hV_split : ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V) =
          ((2 * (V : ℝ)) ^ V) ^ (2 * p) * ((p : ℝ) ^ (V : ℝ)) ^ (2 * p) := by
        have hc : ((2 * p * V : ℕ) : ℝ) = (2 * (V : ℝ)) * (p : ℝ) := by push_cast; ring
        rw [hc, mul_pow, mul_comm (2 * p) V, Real.rpow_natCast]
        congr 1 <;> rw [pow_mul]
      have hB_pow : B ^ (2 * p * K) = (B ^ K) ^ (2 * p) := by rw [mul_comm (2 * p) K, pow_mul]
      have h2_pow : (2 : ℝ) ^ (2 * p * K) = ((2 : ℝ) ^ K) ^ (2 * p) := by
        rw [mul_comm (2 * p) K, pow_mul]
      have hγ_split : (p : ℝ) ^ γ = (p : ℝ) ^ ((K : ℝ) / 2) * (p : ℝ) ^ (V : ℝ) :=
        Real.rpow_add hp_pos _ _
      have hD_ge : max 1 C₀ * B ^ K * (2 * (K : ℝ)) ^ ((K : ℝ) / 2) *
          (2 : ℝ) ^ K * (2 * (V : ℝ)) ^ V ≤ D := le_max_right 1 _
      have hstep1 : max 1 C₀ ^ (2 * p) *
          (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
            ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V)) ≤
          max 1 C₀ ^ (2 * p) *
            ((B ^ (2 * p * K) * ((2 * (K : ℝ)) ^ ((K : ℝ) / 2)) ^ (2 * p) *
              ((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p)) *
              (2 : ℝ) ^ (2 * p * K) * ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_bd (by positivity))
            (by positivity))
          (by positivity)
      refine hstep1.trans ?_
      have heq_lhs : max 1 C₀ ^ (2 * p) *
          ((B ^ K) ^ (2 * p) * ((2 * (K : ℝ)) ^ ((K : ℝ) / 2)) ^ (2 * p) *
            ((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p) *
            ((2 : ℝ) ^ K) ^ (2 * p) *
            (((2 * (V : ℝ)) ^ V) ^ (2 * p) * ((p : ℝ) ^ (V : ℝ)) ^ (2 * p))) =
          (max 1 C₀ * B ^ K * (2 * (K : ℝ)) ^ ((K : ℝ) / 2) *
            (2 : ℝ) ^ K * (2 * (V : ℝ)) ^ V) ^ (2 * p) *
          (((p : ℝ) ^ ((K : ℝ) / 2)) ^ (2 * p) * ((p : ℝ) ^ (V : ℝ)) ^ (2 * p)) := by
        simp only [mul_pow]; ring
      rw [hV_split, hB_pow, h2_pow, hγ_split, heq_lhs]
      conv_rhs => rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD_ge (2 * p))
        (by positivity)
    calc (a n) ^ (2 * p) * ∫ ω, (α.evalScalar (A n ω)) ^ (2 * p) ∂P
      _ ≤ (max 1 C₀ ^ (2 * p) * (n : ℝ) ^ (-((m : ℝ) * (p : ℝ)))) *
          (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
            ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V) *
            (n : ℝ) ^ (((2 * p : ℕ) : ℝ) / 2 *
              ((α.numVerts : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ)))) :=
          mul_le_mul ha_pow hbd hpos_int (by positivity)
      _ = (max 1 C₀ ^ (2 * p) *
            (wignerMomentBound μ μ₀ (2 * p * K) * (2 : ℝ) ^ (2 * p * K) *
              ((2 * p * V : ℕ) : ℝ) ^ (2 * p * V))) *
          ((n : ℝ) ^ (-((m : ℝ) * (p : ℝ))) *
            (n : ℝ) ^ (((2 * p : ℕ) : ℝ) / 2 *
              ((α.numVerts : ℝ) - (α.edgeWeight : ℝ) + (α.isolatedSet.card : ℝ)))) := by ring
      _ ≤ (D * (p : ℝ) ^ γ) ^ (2 * p) * (n : ℝ) ^ (-(p : ℝ)) :=
          mul_le_mul hcomb hpow_n (by positivity) (by positivity)

/-- **High-probability convergence for $\eqinf$ (scalar diagrams)** (`app-scalars.tex`,
Lemma `lem:almost-sure-scalar`): if $x \eqinf y$ as scalar diagram expressions then
$|x - y| = \widetilde{O}(n^{-1/2})$ with high probability. -/
theorem scalarDiagramEqInf_approxOTildeHalf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A)
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hxy : ScalarDiagramEqInf x y) :
    ScalarApproxOTildeHalf P (fun n ω ↦ x n (A n ω)) (fun n ω ↦ y n (A n ω)) := by
  have : IsProbabilityMeasure P := (hA 1).1
  obtain ⟨L, hneg, heq⟩ := hxy
  have hsum := ScalarApproxOTildeHalf.sum (Finset.univ : Finset (Fin L.length))
    (x := fun k n ω ↦ (L.get k).1 n * (L.get k).2.evalScalar (A n ω))
    (y := fun _ _ _ ↦ 0)
    (fun k _ ↦ single_combNegScalarTerm_approxOTildeHalf hA (hneg (L.get k) (List.get_mem L k)))
  obtain ⟨C, hC, hwhp⟩ := hsum
  refine ⟨C, hC, hwhp.mono fun n hn ω hω ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Finset.sum_const_zero, sub_zero] at hω ⊢
  have hlist_sum := fin_sum_get_eq_list_map_sum L
    (fun t ↦ t.1 n * t.2.evalScalar (A n ω))
  rw [heq n hn (A n ω) ((hA n).2.2.2.2.2.1 ω), ← hlist_sum]
  exact hω

end Papers.arxiv_2404_07881
