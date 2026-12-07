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

public import Papers.arxiv_2404_07881.CavityDiagramsStep

/-!
# Cavity Diagrams: Asymptotic Equivalence (`fact:eqinf-cavity`) and $A_{ik}^2$ Replacement

Defines strong combinatorial negligibility for cavity diagrams, `CavityDiagramEqInf`, closure
under `claim:cavity-to-regular`, non-backtracking steps, and polynomials (`fact:eqinf-cavity`),
and the $A_{ik}^2 \simeq_\infty n^{-1}$ replacement (`eq:second-step-cavity`).
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators

/-! ### Section 4: Cavity Negligibility, `CavityDiagramEqInf`, and Closure (`fact:eqinf-cavity`) -/

/-- A cavity term `a(n) * Z_{α, i → j}` is strongly combinatorially negligible if either
`s(0, 1) ∉ α.allEdges` and `combExponentCav α ≤ m - 1`, or `combExponentCav α ≤ m - 2`.
This is the exact ideal closed under `claim:cavity-to-regular`, non-backtracking propagation, and
componentwise polynomials in order-$\le 1$ no-root-edge cavity expressions. -/
@[expose] def IsStrongNegCavityTerm (a : ℕ → ℝ) (α : CavityDiagram) : Prop :=
  ∃ m : ℕ, CoeffDecayHalf a m ∧
    ((s(0, 1) ∉ α.allEdges ∧ α.combExponentCav ≤ (m : ℤ) - 1) ∨
      α.combExponentCav ≤ (m : ℤ) - 2)

/-- A cavity term `a(n) * Z_{α, i → j}` has cavity order at most $1$ (`combExponentCav ≤ m`). -/
@[expose] def IsOrderAtMostOneCavityTerm (a : ℕ → ℝ) (α : CavityDiagram) : Prop :=
  ∃ m : ℕ, CoeffDecayHalf a m ∧ α.combExponentCav ≤ (m : ℤ)

/-- A cavity term of order at most $1$ with no edge between roots `0` and `1`. -/
@[expose] def IsNoEdgeOrderAtMostOneCavityTerm (a : ℕ → ℝ) (α : CavityDiagram) : Prop :=
  s(0, 1) ∉ α.allEdges ∧ IsOrderAtMostOneCavityTerm a α

/-- A cavity expression is a finite linear combination of order-$\le 1$ cavity diagrams. -/
@[expose] def IsOrderAtMostOneCavityExpr
    (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × CavityDiagram),
    (∀ t ∈ L, IsOrderAtMostOneCavityTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) →
      ∀ i j : Fin n, i ≠ j →
        x n A i j = (L.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum

/-- A cavity expression is a finite linear combination of order-$\le 1$ cavity diagrams with no
edge between roots `0` and `1`. -/
@[expose] def IsNoEdgeOrderAtMostOneCavityExpr
    (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × CavityDiagram),
    (∀ t ∈ L, IsNoEdgeOrderAtMostOneCavityTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) →
      ∀ i j : Fin n, i ≠ j →
        x n A i j = (L.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum

/-- **Cavity asymptotic equality** `x ≃_∞ y` (`results-statement.tex`, Section 3.4.2): on all
symmetric matrices $A$ and distinct $i \ne j$, $x_{i \to j} - y_{i \to j}$ is a finite sum of
strongly combinatorially negligible cavity diagrams. -/
@[expose] def CavityDiagramEqInf
    (x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × CavityDiagram),
    (∀ t ∈ L, IsStrongNegCavityTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) →
      ∀ i j : Fin n, i ≠ j →
        x n A i j - y n A i j = (L.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum

theorem IsStrongNegCavityTerm.to_toVectorDiagram {a : ℕ → ℝ} {α : CavityDiagram}
    (h : IsStrongNegCavityTerm a α) : IsCombNegTerm a α.toVectorDiagram := by
  obtain ⟨m, hdec, hcase⟩ := h
  refine ⟨m, hdec, ?_⟩
  rcases hcase with ⟨hno, hce⟩ | hce
  · exact (α.toVectorDiagram_combExponent_le_of_not_rootEdge hno).trans hce
  · exact (α.toVectorDiagram_combExponent_le).trans (by omega)

theorem CavityDiagramEqInf.refl
    (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) :
    CavityDiagramEqInf x x :=
  ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ _ _ _ _ ↦ by simp⟩

theorem CavityDiagramEqInf.symm
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (h : CavityDiagramEqInf x y) : CavityDiagramEqInf y x := by
  obtain ⟨L, hL, heq⟩ := h
  refine ⟨L.map fun t ↦ (fun n ↦ -t.1 n, t.2), fun t ht ↦ ?_, fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨m, hdec, hce⟩ := hL u hu
    exact ⟨m, coeffDecayHalf_neg hdec, hce⟩
  · have h1 := heq n hn A hA i j hij
    have hsum : ∀ L' : List ((ℕ → ℝ) × CavityDiagram),
        ((L'.map fun t ↦ (fun n ↦ -t.1 n, t.2)).map
          fun t ↦ t.1 n * t.2.evalCavity A i j).sum =
        -(L'.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum := fun L' ↦ by
      induction L' with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hsum L, ← h1]; ring

theorem CavityDiagramEqInf.trans
    {x y z : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (h1 : CavityDiagramEqInf x y) (h2 : CavityDiagramEqInf y z) :
    CavityDiagramEqInf x z := by
  obtain ⟨L₁, hL₁, heq₁⟩ := h1
  obtain ⟨L₂, hL₂, heq₂⟩ := h2
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (hL₁ t) (hL₂ t),
    fun n hn A hA i j hij ↦ ?_⟩
  rw [List.map_append, List.sum_append, ← heq₁ n hn A hA i j hij, ← heq₂ n hn A hA i j hij]; ring

theorem CavityDiagramEqInf.add
    {x₁ y₁ x₂ y₂ : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (h1 : CavityDiagramEqInf x₁ y₁) (h2 : CavityDiagramEqInf x₂ y₂) :
    CavityDiagramEqInf (fun n A i j ↦ x₁ n A i j + x₂ n A i j)
      (fun n A i j ↦ y₁ n A i j + y₂ n A i j) := by
  obtain ⟨L₁, hL₁, heq₁⟩ := h1
  obtain ⟨L₂, hL₂, heq₂⟩ := h2
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (hL₁ t) (hL₂ t),
    fun n hn A hA i j hij ↦ ?_⟩
  rw [List.map_append, List.sum_append, ← heq₁ n hn A hA i j hij, ← heq₂ n hn A hA i j hij]; ring

theorem CavityDiagramEqInf.const_mul (c : ℝ)
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (h : CavityDiagramEqInf x y) :
    CavityDiagramEqInf (fun n A i j ↦ c * x n A i j) (fun n A i j ↦ c * y n A i j) := by
  obtain ⟨L, hL, heq⟩ := h
  refine ⟨L.map fun t ↦ (fun n ↦ c * t.1 n, t.2), fun t ht ↦ ?_, fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨m, hdec, hce⟩ := hL u hu
    exact ⟨m, coeffDecayHalf_const_mul c hdec, hce⟩
  · have hsum : ∀ L' : List ((ℕ → ℝ) × CavityDiagram),
        ((L'.map fun t ↦ (fun n ↦ c * t.1 n, t.2)).map
          fun t ↦ t.1 n * t.2.evalCavity A i j).sum =
        c * (L'.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum := fun L' ↦ by
      induction L' with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hsum L, ← heq n hn A hA i j hij]; ring

/-- Conversion preserves `≃_∞`: if $x_{i \to j} \simeq_\infty y_{i \to j}$ as cavity expressions
(with $x_{i \to i} = y_{i \to i} = 0$), then $\sum_j A_{ij} x_{j \to i} \simeq_\infty
\sum_j A_{ij} y_{j \to i}$ as regular vector diagram expressions. -/
theorem CavityDiagramEqInf.toVectorDiagramEqInf
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hxy : CavityDiagramEqInf x y)
    (hx_diag : ∀ n A i, x n A i i = 0) (hy_diag : ∀ n A i, y n A i i = 0) :
    VectorDiagramEqInf
      (fun n A i ↦ ∑ j : Fin n, A i j * x n A j i)
      (fun n A i ↦ ∑ j : Fin n, A i j * y n A j i) := by
  obtain ⟨L, hL, heq⟩ := hxy
  refine ⟨L.map fun t ↦ (t.1, t.2.toVectorDiagram), fun t ht ↦ ?_, fun n hn A hA i ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact (hL u hu).to_toVectorDiagram
  · dsimp only
    rw [← Finset.sum_sub_distrib]
    have hmul_sum : ∀ (c : ℝ) (j : Fin n) (L' : List ((ℕ → ℝ) × CavityDiagram)),
        c * (L'.map fun t ↦ t.1 n * t.2.evalCavity A j i).sum =
        (L'.map fun t ↦ t.1 n * (c * t.2.evalCavity A j i)).sum := fun c j L' ↦ by
      induction L' with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    have hterm : ∀ j : Fin n, A i j * x n A j i - A i j * y n A j i =
        (L.map fun t ↦ t.1 n * (A i j * t.2.evalCavity A j i)).sum := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [hx_diag, hy_diag, mul_zero, sub_self, CavityDiagram.evalCavity_self]
        simp
      · rw [← mul_sub, heq n hn A hA j i hji]
        exact hmul_sum (A i j) j L
    simp_rw [hterm]
    have hcomm : ∀ L' : List ((ℕ → ℝ) × CavityDiagram),
        ∑ j : Fin n, (L'.map fun t ↦ t.1 n * (A i j * t.2.evalCavity A j i)).sum =
        (L'.map fun t ↦ t.1 n * t.2.toVectorDiagram.evalVector A i).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
          t.2.toVectorDiagram_evalVector hA i, ih]
    rw [List.map_map]
    exact hcomm L

/-- **Claim `fact:eqinf-cavity` (part 1)**: non-backtracking propagation preserves cavity `≃_∞`. -/
theorem CavityDiagramEqInf.nbStep
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hxy : CavityDiagramEqInf x y)
    (hx_diag : ∀ n A i, x n A i i = 0) (hy_diag : ∀ n A i, y n A i i = 0) :
    CavityDiagramEqInf
      (fun n A i j ↦ ∑ k ∈ Finset.univ.erase j, A i k * x n A k i)
      (fun n A i j ↦ ∑ k ∈ Finset.univ.erase j, A i k * y n A k i) := by
  classical
  obtain ⟨L, hL, heq⟩ := hxy
  let expandTerm (t : (ℕ → ℝ) × CavityDiagram) : List ((ℕ → ℝ) × CavityDiagram) :=
    (t.1, t.2.nbStepForward) ::
      (List.finRange t.2.numNonRoot).map (fun v ↦ (t.1, t.2.nbStepCollide v))
  refine ⟨L.flatMap expandTerm, fun u hu ↦ ?_, fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t, htL, hut⟩ := List.mem_flatMap.mp hu
    obtain ⟨m, hdec, hcase⟩ := hL t htL
    simp only [expandTerm, List.mem_cons, List.mem_map] at hut
    rcases hut with rfl | ⟨v, _, rfl⟩
    · refine ⟨m, hdec, Or.inl ⟨t.2.nbStepForward_not_rootEdge, ?_⟩⟩
      rcases hcase with ⟨hno, hce⟩ | hce
      · exact (t.2.nbStepForward_combExponentCav_le_of_not_rootEdge hno).trans hce
      · exact (t.2.nbStepForward_combExponentCav_le).trans (by omega)
    · refine ⟨m, hdec, Or.inr ?_⟩
      rcases hcase with ⟨hno, hce⟩ | hce
      · exact (t.2.nbStepCollide_combExponentCav_le_sub_one_of_not_rootEdge v hno).trans (by omega)
      · exact (t.2.nbStepCollide_combExponentCav_le v).trans hce
  · dsimp only
    rw [← Finset.sum_sub_distrib]
    have hmul_sum : ∀ (c : ℝ) (k : Fin n) (L' : List ((ℕ → ℝ) × CavityDiagram)),
        c * (L'.map fun t ↦ t.1 n * t.2.evalCavity A k i).sum =
        (L'.map fun t ↦ t.1 n * (c * t.2.evalCavity A k i)).sum := fun c k L' ↦ by
      induction L' with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    have hterm : ∀ k ∈ Finset.univ.erase j, A i k * x n A k i - A i k * y n A k i =
        (L.map fun t ↦ t.1 n * (A i k * t.2.evalCavity A k i)).sum := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [hx_diag, hy_diag, mul_zero, sub_self, CavityDiagram.evalCavity_self]
        simp
      · rw [← mul_sub, heq n hn A hA k i hki]
        exact hmul_sum (A i k) k L
    rw [Finset.sum_congr rfl hterm]
    have hcomm : ∀ L' : List ((ℕ → ℝ) × CavityDiagram),
        ∑ k ∈ Finset.univ.erase j, (L'.map fun t ↦ t.1 n * (A i k * t.2.evalCavity A k i)).sum =
        ((L'.flatMap expandTerm).map fun t ↦ t.1 n * t.2.evalCavity A i j).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
          List.flatMap_cons, List.map_append, List.sum_append, ih]
        congr 1
        rw [t.2.evalCavity_nbStep hA hij, mul_add]
        simp only [expandTerm, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        rw [Finset.mul_sum, Fin.sum_univ_def]
        rfl
    exact hcomm L

private noncomputable def cavityGlueTerms (t₁ t₂ : (ℕ → ℝ) × CavityDiagram) :
    List ((ℕ → ℝ) × CavityDiagram) :=
  (Finset.univ : Finset (Σ S : Finset (Fin t₂.2.numNonRoot), S ↪ Fin t₁.2.numNonRoot)).toList.map
    fun p ↦ (fun n ↦ t₁.1 n * t₂.1 n, CavityDiagram.glue t₁.2 t₂.2 p.1 p.2)

private lemma cavity_list_sum_mul_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (L₁ L₂ : List ((ℕ → ℝ) × CavityDiagram)) :
    (L₁.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum *
    (L₂.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum =
    ((L₁.flatMap fun t₁ ↦ L₂.flatMap (cavityGlueTerms t₁)).map
      fun t ↦ t.1 n * t.2.evalCavity A i j).sum := by
  classical
  induction L₁ with
  | nil => simp
  | cons t₁ tl₁ ih₁ =>
    simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
      List.sum_append, ih₁]
    congr 1
    clear ih₁
    induction L₂ with
    | nil => simp
    | cons t₂ tl₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add, List.flatMap_cons, List.map_append,
        List.sum_append, ih₂]
      congr 1
      have hpair : (t₁.1 n * t₁.2.evalCavity A i j) * (t₂.1 n * t₂.2.evalCavity A i j) =
          (t₁.1 n * t₂.1 n) * (t₁.2.evalCavity A i j * t₂.2.evalCavity A i j) := by ring
      rw [hpair, CavityDiagram.evalCavity_mul, Finset.mul_sum]
      dsimp only [cavityGlueTerms]
      rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl

/-- Product of two cavity expressions preserves `IsOrderAtMostOneCavityExpr`,
`IsNoEdgeOrderAtMostOneCavityExpr`, and `CavityDiagramEqInf` (`fact:eqinf-cavity` part 2). -/
theorem isOrderAtMostOneCavityExpr_mul
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsOrderAtMostOneCavityExpr x) (hy : IsOrderAtMostOneCavityExpr y) :
    IsOrderAtMostOneCavityExpr (fun n A i j ↦ x n A i j * y n A i j) := by
  classical
  obtain ⟨Lx, hLx, heqx⟩ := hx
  obtain ⟨Ly, hLy, heqy⟩ := hy
  refine ⟨Lx.flatMap (fun t₁ ↦ Ly.flatMap (cavityGlueTerms t₁)), fun u hu ↦ ?_,
    fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t₁, ht₁, hu₁⟩ := List.mem_flatMap.mp hu
    obtain ⟨t₂, ht₂, hu₂⟩ := List.mem_flatMap.mp hu₁
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu₂
    obtain ⟨m₁, hd₁, hc₁⟩ := hLx t₁ ht₁
    obtain ⟨m₂, hd₂, hc₂⟩ := hLy t₂ ht₂
    exact ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂,
      (CavityDiagram.combExponentCav_glue_le t₁.2 t₂.2 p.1 p.2).trans (by omega)⟩
  · dsimp only
    rw [heqx n hn A hA i j hij, heqy n hn A hA i j hij]
    exact cavity_list_sum_mul_eq A i j Lx Ly

theorem isNoEdgeOrderAtMostOneCavityExpr_mul
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsNoEdgeOrderAtMostOneCavityExpr x) (hy : IsNoEdgeOrderAtMostOneCavityExpr y) :
    IsNoEdgeOrderAtMostOneCavityExpr (fun n A i j ↦ x n A i j * y n A i j) := by
  classical
  obtain ⟨Lx, hLx, heqx⟩ := hx
  obtain ⟨Ly, hLy, heqy⟩ := hy
  refine ⟨Lx.flatMap (fun t₁ ↦ Ly.flatMap (cavityGlueTerms t₁)), fun u hu ↦ ?_,
    fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t₁, ht₁, hu₁⟩ := List.mem_flatMap.mp hu
    obtain ⟨t₂, ht₂, hu₂⟩ := List.mem_flatMap.mp hu₁
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu₂
    obtain ⟨hno₁, m₁, hd₁, hc₁⟩ := hLx t₁ ht₁
    obtain ⟨hno₂, m₂, hd₂, hc₂⟩ := hLy t₂ ht₂
    exact ⟨CavityDiagram.glue_not_rootEdge t₁.2 t₂.2 p.1 p.2 hno₁ hno₂,
      m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂,
      (CavityDiagram.combExponentCav_glue_le t₁.2 t₂.2 p.1 p.2).trans (by omega)⟩
  · dsimp only
    rw [heqx n hn A hA i j hij, heqy n hn A hA i j hij]
    exact cavity_list_sum_mul_eq A i j Lx Ly

theorem CavityDiagramEqInf.mul_right_noEdge
    {x y z : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hxy : CavityDiagramEqInf x y) (hz : IsNoEdgeOrderAtMostOneCavityExpr z) :
    CavityDiagramEqInf (fun n A i j ↦ x n A i j * z n A i j)
      (fun n A i j ↦ y n A i j * z n A i j) := by
  classical
  obtain ⟨L₁, hL₁, heq₁⟩ := hxy
  obtain ⟨L₂, hL₂, heq₂⟩ := hz
  refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (cavityGlueTerms t₁)), fun u hu ↦ ?_,
    fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t₁, ht₁, hu₁⟩ := List.mem_flatMap.mp hu
    obtain ⟨t₂, ht₂, hu₂⟩ := List.mem_flatMap.mp hu₁
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu₂
    obtain ⟨m₁, hd₁, hcase₁⟩ := hL₁ t₁ ht₁
    obtain ⟨hno₂, m₂, hd₂, hc₂⟩ := hL₂ t₂ ht₂
    refine ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, ?_⟩
    rcases hcase₁ with ⟨hno₁, hc₁⟩ | hc₁
    · left
      exact ⟨CavityDiagram.glue_not_rootEdge t₁.2 t₂.2 p.1 p.2 hno₁ hno₂,
        (CavityDiagram.combExponentCav_glue_le t₁.2 t₂.2 p.1 p.2).trans (by omega)⟩
    · right
      exact (CavityDiagram.combExponentCav_glue_le t₁.2 t₂.2 p.1 p.2).trans (by omega)
  · dsimp only
    rw [← sub_mul, heq₁ n hn A hA i j hij, heq₂ n hn A hA i j hij]
    exact cavity_list_sum_mul_eq A i j L₁ L₂

theorem isNoEdgeOrderAtMostOneCavityExpr_const (c : ℝ) :
    IsNoEdgeOrderAtMostOneCavityExpr (fun _ _ _ _ ↦ c) :=
  ⟨[(fun _ ↦ c, CavityDiagram.empty)], fun t ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
    refine ⟨by change s(0, 1) ∉ (0 : Multiset _); exact Multiset.notMem_zero _, 0,
      coeffDecayHalf_const c, by rw [CavityDiagram.combExponentCav_empty]; omega⟩,
    fun _ _ A _ i j hij ↦ by simp [CavityDiagram.evalCavity_empty A hij]⟩

theorem isNoEdgeOrderAtMostOneCavityExpr_add
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsNoEdgeOrderAtMostOneCavityExpr x) (hy : IsNoEdgeOrderAtMostOneCavityExpr y) :
    IsNoEdgeOrderAtMostOneCavityExpr (fun n A i j ↦ x n A i j + y n A i j) := by
  obtain ⟨Lx, hLx, heqx⟩ := hx
  obtain ⟨Ly, hLy, heqy⟩ := hy
  refine ⟨Lx ++ Ly, fun t ht ↦ (List.mem_append.mp ht).elim (hLx t) (hLy t),
    fun n hn A hA i j hij ↦ by
      dsimp only
      rw [List.map_append, List.sum_append, heqx n hn A hA i j hij, heqy n hn A hA i j hij]⟩

/-- **Claim `fact:eqinf-cavity` (part 2)**: componentwise polynomials preserve cavity `≃_∞` on
order-$\le 1$ no-root-edge cavity expressions. -/
theorem cavityDiagramEqInf_mvPolynomial {t : ℕ} (f : MvPolynomial (Fin t) ℝ)
    {x y : Fin t → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : ∀ s, IsNoEdgeOrderAtMostOneCavityExpr (x s))
    (hy : ∀ s, IsNoEdgeOrderAtMostOneCavityExpr (y s))
    (hxy : ∀ s, CavityDiagramEqInf (x s) (y s)) :
    IsNoEdgeOrderAtMostOneCavityExpr (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ x s n A i j) f) ∧
    IsNoEdgeOrderAtMostOneCavityExpr (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ y s n A i j) f) ∧
    CavityDiagramEqInf
      (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ x s n A i j) f)
      (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ y s n A i j) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact ⟨isNoEdgeOrderAtMostOneCavityExpr_const c,
      isNoEdgeOrderAtMostOneCavityExpr_const c, CavityDiagramEqInf.refl _⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨isNoEdgeOrderAtMostOneCavityExpr_add hp.1 hq.1,
      isNoEdgeOrderAtMostOneCavityExpr_add hp.2.1 hq.2.1, hp.2.2.add hq.2.2⟩
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨isNoEdgeOrderAtMostOneCavityExpr_mul hp.1 (hx s),
      isNoEdgeOrderAtMostOneCavityExpr_mul hp.2.1 (hy s), ?_⟩
    have h1 := hp.2.2.mul_right_noEdge (hx s)
    have h2 := (hxy s).mul_right_noEdge hp.2.1
    have h2' : CavityDiagramEqInf
        (fun n A i j ↦ MvPolynomial.aeval (fun r ↦ y r n A i j) p * x s n A i j)
        (fun n A i j ↦ MvPolynomial.aeval (fun r ↦ y r n A i j) p * y s n A i j) := by
      simpa [mul_comm] using h2
    exact h1.trans h2'

/-- Multiplying an order-$\le 1$ cavity expression by $A_{ij}^2$ produces a strongly negligible
cavity expression (used for degree $\ge 2$ Taylor remainder terms in `eq:approx1`). -/
theorem mul_Aij_sq_eqInf_zero
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsOrderAtMostOneCavityExpr x) :
    CavityDiagramEqInf (fun n A i j ↦ A i j * (A i j * x n A i j)) (fun _ _ _ _ ↦ 0) := by
  obtain ⟨L, hL, heq⟩ := hx
  refine ⟨L.map fun t ↦ (t.1, t.2.addRootEdge.addRootEdge), fun u hu ↦ ?_,
    fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t, htL, rfl⟩ := List.mem_map.mp hu
    obtain ⟨m, hdec, hce⟩ := hL t htL
    refine ⟨m, hdec, Or.inr ?_⟩
    rw [CavityDiagram.combExponentCav_addRootEdge, CavityDiagram.combExponentCav_addRootEdge]
    omega
  · dsimp only
    rw [sub_zero, heq n hn A hA i j hij]
    have hmul : ∀ L' : List ((ℕ → ℝ) × CavityDiagram),
        A i j * (A i j * (L'.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum) =
        ((L'.map fun t ↦ (t.1, t.2.addRootEdge.addRootEdge)).map
          fun t ↦ t.1 n * t.2.evalCavity A i j).sum := fun L' ↦ by
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih,
          CavityDiagram.evalCavity_addRootEdge _ hA]
        ring
    exact hmul L

/-! ### Section 5: Replacing $A_{ik}^2$ by $1/n$ (`eq:second-step-cavity`) -/

/-- Add an `edges2` edge between root `0` and a fresh non-root vertex
(for $\sum_k (A_{ik}^2 - n^{-1}) Z_{\alpha, k}$). -/
private def extendRootEdge2 (α : VectorDiagram) : VectorDiagram where
  numNonRoot := α.numNonRoot + 1
  edges1 := α.edges1.map (Sym2.map Fin.succ)
  edges2 := s(0, Fin.succ 0) ::ₘ α.edges2.map (Sym2.map Fin.succ)
  no_isolated_nonroot := fun v hv0 ↦ by
    refine Fin.cases (fun h ↦ absurd rfl h) (fun u _ ↦ ?_) v hv0
    by_cases hu0 : u = 0
    · subst hu0
      exact ⟨s(0, Fin.succ 0), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
        Sym2.mem_mk_right _ _⟩
    · obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu0
      refine ⟨e.map Fin.succ, ?_, Sym2.mem_map.mpr ⟨u, hmem, rfl⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
          (Multiset.mem_map_of_mem _ h2)))

/-- Add an `edges2` edge `s(0, v)` after swapping `0` and `v` (collision terms in
$\sum_k (A_{ik}^2 - n^{-1}) Z_{\alpha, k}$). -/
private def contractWithRootEdge2 (α : VectorDiagram) (v : Fin (α.numNonRoot + 1)) :
    VectorDiagram where
  numNonRoot := α.numNonRoot
  edges1 := α.edges1.map (Sym2.map (Equiv.swap (0 : Fin (α.numNonRoot + 1)) v))
  edges2 := s(0, v) ::ₘ α.edges2.map (Sym2.map (Equiv.swap (0 : Fin (α.numNonRoot + 1)) v))
  no_isolated_nonroot := fun w hw0 ↦ by
    by_cases hwv : w = v
    · subst hwv
      exact ⟨s(0, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
        Sym2.mem_mk_right _ _⟩
    · let u := Equiv.swap (0 : Fin (α.numNonRoot + 1)) v w
      have hu0 : u ≠ 0 := by
        intro h
        have h' : Equiv.swap (0 : Fin (α.numNonRoot + 1)) v w = 0 := h
        have := Equiv.swap_apply_self (0 : Fin (α.numNonRoot + 1)) v w
        rw [h', Equiv.swap_apply_left] at this; exact hwv this.symm
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu0
      refine ⟨e.map (Equiv.swap 0 v), ?_,
        Sym2.mem_map.mpr ⟨u, hmem, Equiv.swap_apply_self 0 v w⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
          (Multiset.mem_map_of_mem _ h2)))

private theorem sum_edge2_evalVector (α : VectorDiagram) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ u v, A u v = A v u) (i : Fin n) :
    ∑ k : Fin n, (A i k ^ 2 - (n : ℝ)⁻¹) * α.evalVector A k =
      (extendRootEdge2 α).evalVector A i +
        ∑ v : Fin (α.numNonRoot + 1), (contractWithRootEdge2 α v).evalVector A i := by
  classical
  -- Exact analogue of `VectorDiagram.matMul_evalVector` with factor `(A i k ^ 2 - n⁻¹)` in `edges2`
  have hL : ∑ k : Fin n, (A i k ^ 2 - (n : ℝ)⁻¹) * α.evalVector A k =
      ∑ f : Fin (α.numNonRoot + 1) ↪ Fin n,
        (A i (f 0) ^ 2 - (n : ℝ)⁻¹) *
          ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
           (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) := by
    simp only [VectorDiagram.evalVector_eq, Finset.mul_sum]
    have h1 : ∀ k : Fin n,
        ∑ f ∈ Finset.univ.filter (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0 = k),
          (A i k ^ 2 - (n : ℝ)⁻¹) *
            ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
             (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0 = k),
          (A i (f 0) ^ 2 - (n : ℝ)⁻¹) *
            ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
             (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) := fun k ↦
      Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0)
      (fun _ _ ↦ Finset.mem_univ _) _
  rw [hL]
  let S_out := Finset.univ.filter (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ ∀ v, f v ≠ i)
  let S_in := Finset.univ.filter (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ ∃ v, f v = i)
  have hpart : ∑ f : Fin (α.numNonRoot + 1) ↪ Fin n,
        (A i (f 0) ^ 2 - (n : ℝ)⁻¹) *
          ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
           (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod) =
      (∑ f ∈ S_out, (A i (f 0) ^ 2 - (n : ℝ)⁻¹) *
          ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
           (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod)) +
      (∑ f ∈ S_in, (A i (f 0) ^ 2 - (n : ℝ)⁻¹) *
          ((α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
           (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod)) := by
    have hdisj : Disjoint S_out S_in := by
      rw [Finset.disjoint_left]; intro f h1 h2
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp h2).2
      exact (Finset.mem_filter.mp h1).2 v hv
    have hunion : (Finset.univ : Finset (Fin (α.numNonRoot + 1) ↪ Fin n)) = S_out ∪ S_in := by
      ext f; simp only [S_out, S_in, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : ∃ v, f v = i
      · simp [h]
      · push Not at h; simp [h]
    rw [hunion, Finset.sum_union hdisj]
  rw [hpart]
  congr 1
  · dsimp only [VectorDiagram.evalVector_eq, extendRootEdge2]
    symm
    refine Finset.sum_bij (fun g _ ↦ (Fin.succEmb (α.numNonRoot + 1)).trans g) ?_ ?_ ?_ ?_
    · intro g hg
      have hg0 : g 0 = i := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
      have h1 : g v.succ = g 0 := by simpa [hg0] using hv
      exact Fin.succ_ne_zero v (g.injective h1)
    · intro g₁ hg₁ g₂ hg₂ hEq
      have h10 : g₁ 0 = i := (Finset.mem_filter.mp hg₁).2
      have h20 : g₂ 0 = i := (Finset.mem_filter.mp hg₂).2
      refine Function.Embedding.ext fun w ↦ Fin.cases (h10.trans h20.symm) (fun u ↦ ?_) w
      have h := congrArg (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f u) hEq
      simpa using h
    · intro f hf
      have hno : ∀ v, f v ≠ i := (Finset.mem_filter.mp hf).2
      let g : Fin (α.numNonRoot + 2) ↪ Fin n :=
        ⟨Fin.cases i f, fun x y ↦ by
          refine Fin.cases ?_ ?_ x
          · refine Fin.cases (fun _ ↦ rfl) (fun u hxy ↦ ?_) y
            dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
            exact absurd hxy.symm (hno u)
          · intro u
            refine Fin.cases (fun hxy ↦ ?_) (fun v hxy ↦ ?_) y
            · dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
              exact absurd hxy (hno u)
            · dsimp only [Fin.cases_succ] at hxy
              exact congrArg Fin.succ (f.injective hxy)⟩
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Function.Embedding.ext fun u ↦ rfl⟩
    · intro g hg
      have hg0 : g 0 = i := (Finset.mem_filter.mp hg).2
      have hm1 : (α.edges1.map (Sym2.map Fin.succ)).map (fun e ↦ sym2Entry A (e.map g)) =
          α.edges1.map (fun e ↦ sym2Entry A (e.map ((Fin.succEmb _).trans g))) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      have hm2 : (α.edges2.map (Sym2.map Fin.succ)).map
            (fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹) =
          α.edges2.map (fun e ↦ sym2Entry A (e.map ((Fin.succEmb _).trans g)) ^ 2 - (n : ℝ)⁻¹) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      rw [Multiset.map_cons, Multiset.prod_cons]
      change (Multiset.map (fun e ↦ sym2Entry A (Sym2.map g e))
          (Multiset.map (Sym2.map Fin.succ) α.edges1)).prod *
        ((sym2Entry A (Sym2.map g s(0, Fin.succ 0)) ^ 2 - (n : ℝ)⁻¹) *
          (Multiset.map (fun e ↦ sym2Entry A (Sym2.map g e) ^ 2 - (n : ℝ)⁻¹)
            (Multiset.map (Sym2.map Fin.succ) α.edges2)).prod) = _
      rw [Sym2.map_mk, hg0, sym2Entry_eq_of_symm hA, hm1, hm2]
      change _ = (A i (g (Fin.succ 0)) ^ 2 - (n : ℝ)⁻¹) * _
      ring
  · have hConRHS : ∑ v : Fin (α.numNonRoot + 1), (contractWithRootEdge2 α v).evalVector A i =
        ∑ p ∈ (Finset.univ : Finset (Fin (α.numNonRoot + 1))).sigma
          (fun _ ↦ Finset.univ.filter (fun g : Fin (α.numNonRoot + 1) ↪ Fin n ↦ g 0 = i)),
          ((α.edges1.map (Sym2.map (Equiv.swap 0 p.1))).map fun e ↦ sym2Entry A (e.map p.2)).prod *
          ((s(0, p.1) ::ₘ α.edges2.map (Sym2.map (Equiv.swap 0 p.1))).map
            fun e ↦ sym2Entry A (e.map p.2) ^ 2 - (n : ℝ)⁻¹).prod := by
      dsimp only [VectorDiagram.evalVector_eq, contractWithRootEdge2]
      exact Finset.sum_sigma' Finset.univ
        (fun _ : Fin (α.numNonRoot + 1) ↦ Finset.univ.filter
          (fun g : Fin (α.numNonRoot + 1) ↪ Fin n ↦ g 0 = i))
        (fun v g ↦
          ((α.edges1.map (Sym2.map (Equiv.swap 0 v))).map fun e ↦ sym2Entry A (e.map g)).prod *
          ((s(0, v) ::ₘ α.edges2.map (Sym2.map (Equiv.swap 0 v))).map
            fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹).prod)
    rw [hConRHS]
    symm
    refine Finset.sum_bij (fun p _ ↦ (Equiv.swap 0 p.1).toEmbedding.trans p.2) ?_ ?_ ?_ ?_
    · rintro ⟨v, g⟩ hp
      have hg0 : g 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, ?_⟩
      simp [hg0]
    · rintro ⟨v₁, g₁⟩ hp₁ ⟨v₂, g₂⟩ hp₂ hEq
      have h10 : g₁ 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
      have h20 : g₂ 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
      have hv : v₁ = v₂ := by
        have h1 := congrArg (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f v₁) hEq
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.swap_apply_right,
          h10] at h1
        have h2 := g₂.injective (h20.trans h1)
        have h3 := (Equiv.swap (0 : Fin (α.numNonRoot + 1)) v₂).injective
          (h2.symm.trans (Equiv.swap_apply_right 0 v₂).symm)
        exact h3
      subst hv
      have hg : g₁ = g₂ := by
        refine Function.Embedding.ext fun w ↦ ?_
        have h := congrArg (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦
          f (Equiv.swap 0 v₁ w)) hEq
        simpa using h
      subst hg; rfl
    · intro f hf
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hf).2
      let g : Fin (α.numNonRoot + 1) ↪ Fin n := (Equiv.swap 0 v).toEmbedding.trans f
      refine ⟨⟨v, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g, hv]⟩⟩, ?_⟩
      refine Function.Embedding.ext fun u ↦ ?_; simp [g]
    · rintro ⟨v, g⟩ hp
      have hg0 : g 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      have hm1 : (α.edges1.map (Sym2.map (Equiv.swap 0 v))).map (fun e ↦ sym2Entry A (e.map g)) =
          α.edges1.map (fun e ↦ sym2Entry A (e.map ((Equiv.swap 0 v).toEmbedding.trans g))) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      have hm2 : (α.edges2.map (Sym2.map (Equiv.swap 0 v))).map
            (fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹) =
          α.edges2.map (fun e ↦
            sym2Entry A (e.map ((Equiv.swap 0 v).toEmbedding.trans g)) ^ 2 - (n : ℝ)⁻¹) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => rfl
      rw [Multiset.map_cons, Multiset.prod_cons]
      change _ * ((sym2Entry A (Sym2.map g s(0, v)) ^ 2 - (n : ℝ)⁻¹) * _) = _
      rw [Sym2.map_mk, hg0, sym2Entry_eq_of_symm hA, hm1, hm2]
      have h0 : g v = ((Equiv.swap 0 v).toEmbedding.trans g) 0 := by simp
      change _ = (A i (((Equiv.swap 0 v).toEmbedding.trans g) 0) ^ 2 - (n : ℝ)⁻¹) * _
      rw [← h0]; ring

private theorem extendRootEdge2_combExponent_le (α : VectorDiagram) :
    (extendRootEdge2 α).combExponent ≤ α.combExponent - 1 := by
  classical
  dsimp only [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq, extendRootEdge2]
  let E : VectorDiagram :=
    { numNonRoot := α.numNonRoot + 1
      edges1 := α.edges1.map (Sym2.map Fin.succ)
      edges2 := s(0, Fin.succ 0) ::ₘ α.edges2.map (Sym2.map Fin.succ)
      no_isolated_nonroot := (extendRootEdge2 α).no_isolated_nonroot }
  have hmem_iso : ∀ {β : VectorDiagram} {v : Fin (β.numNonRoot + 1)},
      v ∈ β.isolatedSet ↔
        v ≠ 0 ∧ ∀ e ∈ β.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ β.allEdges.count e := by
    intro β v; simp [VectorDiagram.isolatedSet_eq]
  have hall : E.allEdges = s(0, Fin.succ 0) ::ₘ α.allEdges.map (Sym2.map Fin.succ) := by
    simp [VectorDiagram.allEdges_eq, E, Multiset.map_add, Multiset.add_cons]
  have hnot_in : s(0, Fin.succ 0) ∉ α.allEdges.map (Sym2.map Fin.succ) := by
    intro hm
    obtain ⟨e, _, heq⟩ := Multiset.mem_map.mp hm
    have h0mem : (0 : Fin (α.numNonRoot + 2)) ∈ e.map Fin.succ := heq ▸ Sym2.mem_mk_left _ _
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp h0mem
    exact Fin.succ_ne_zero u hu
  have h1_not : Fin.succ (0 : Fin (α.numNonRoot + 1)) ∉ E.isolatedSet := by
    intro h1
    have hwall := (hmem_iso.mp h1).2
    have hmem : s(0, Fin.succ 0) ∈ E.allEdges := by
      rw [hall]; exact Multiset.mem_cons_self _ _
    rcases hwall _ hmem (Sym2.mem_mk_right _ _) with hd | hc
    · rw [Sym2.mk_isDiag_iff] at hd; exact Fin.succ_ne_zero 0 hd.symm
    · rw [hall, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot_in] at hc; omega
  have hsub : E.isolatedSet ⊆ α.isolatedSet.image Fin.succ := by
    intro w hw
    have ⟨hw0, hwall⟩ := hmem_iso.mp hw
    let u := w.pred hw0
    have hu_succ : u.succ = w := Fin.succ_pred w hw0
    have hu0 : u ≠ 0 := fun h ↦
      h1_not (((hu_succ.symm.trans (congrArg Fin.succ h)) : w = Fin.succ 0) ▸ hw)
    refine Finset.mem_image.mpr ⟨u, hmem_iso.mpr ⟨hu0, fun e he hmem ↦ ?_⟩, hu_succ⟩
    have he' : e.map Fin.succ ∈ E.allEdges := by
      rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
    have hmem' : w ∈ e.map Fin.succ := Sym2.mem_map.mpr ⟨u, hmem, hu_succ⟩
    have hne : e.map Fin.succ ≠ s(0, Fin.succ 0) :=
      fun hEq ↦ hnot_in (hEq ▸ Multiset.mem_map_of_mem _ he)
    rcases hwall (e.map Fin.succ) he' hmem' with hd | hc
    · left
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
      exact Fin.succ_inj.mp hd
    · right
      rw [hall, Multiset.count_cons_of_ne hne,
        Multiset.count_map_eq_count' _ _ (Sym2.map.injective (Fin.succ_injective _))] at hc
      exact hc
  have hiso : E.isolatedSet.card ≤ α.isolatedSet.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  change ((α.numNonRoot + 1 : ℕ) : ℤ) -
      (((α.edges1.map (Sym2.map Fin.succ)).card +
        2 * (s(0, Fin.succ 0) ::ₘ α.edges2.map (Sym2.map Fin.succ)).card : ℕ) : ℤ) +
      (E.isolatedSet.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

private theorem contractWithRootEdge2_combExponent_le (α : VectorDiagram)
    (v : Fin (α.numNonRoot + 1)) :
    (contractWithRootEdge2 α v).combExponent ≤ α.combExponent - 1 := by
  classical
  dsimp only [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq, contractWithRootEdge2]
  let sw := Equiv.swap (0 : Fin (α.numNonRoot + 1)) v
  let C : VectorDiagram :=
    { numNonRoot := α.numNonRoot
      edges1 := α.edges1.map (Sym2.map sw)
      edges2 := s(0, v) ::ₘ α.edges2.map (Sym2.map sw)
      no_isolated_nonroot := (contractWithRootEdge2 α v).no_isolated_nonroot }
  have hmem_iso : ∀ {β : VectorDiagram} {w : Fin (β.numNonRoot + 1)},
      w ∈ β.isolatedSet ↔
        w ≠ 0 ∧ ∀ e ∈ β.allEdges, w ∈ e → e.IsDiag ∨ 2 ≤ β.allEdges.count e := by
    intro β w; simp [VectorDiagram.isolatedSet_eq]
  have hall : C.allEdges = s(0, v) ::ₘ α.allEdges.map (Sym2.map sw) := by
    simp [VectorDiagram.allEdges_eq, C, Multiset.map_add, Multiset.add_cons, sw]
  have hsub : C.isolatedSet ⊆ insert v (α.isolatedSet.image sw) := by
    intro w hw
    have ⟨hw0, hwall⟩ := hmem_iso.mp hw
    by_cases hwv : w = v
    · rw [hwv]; exact Finset.mem_insert_self v _
    · let u := sw w
      have hu0 : u ≠ 0 := by
        intro h
        have h' : sw w = 0 := h
        have := Equiv.swap_apply_self (0 : Fin (α.numNonRoot + 1)) v w
        rw [show Equiv.swap (0 : Fin (α.numNonRoot + 1)) v w = 0 from h',
          Equiv.swap_apply_left] at this
        exact hwv this.symm
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u,
        hmem_iso.mpr ⟨hu0, fun e he hmem ↦ ?_⟩, Equiv.swap_apply_self 0 v w⟩)
      have he' : e.map sw ∈ C.allEdges := by
        rw [hall]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he)
      have hmem' : w ∈ e.map sw := Sym2.mem_map.mpr ⟨u, hmem, Equiv.swap_apply_self 0 v w⟩
      have hne : e.map sw ≠ s(0, v) := fun hEq ↦ by
        rw [hEq, Sym2.mem_iff] at hmem'
        exact hmem'.elim hw0 hwv
      rcases hwall (e.map sw) he' hmem' with hd | hc
      · left
        induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
        exact sw.injective hd
      · right
        rw [hall, Multiset.count_cons_of_ne hne,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective sw.injective)] at hc
        exact hc
  have hiso : C.isolatedSet.card ≤ α.isolatedSet.card + 1 :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans
        (by linarith [Finset.card_image_le (f := sw) (s := α.isolatedSet)]))
  change (α.numNonRoot : ℤ) -
      (((α.edges1.map (Sym2.map sw)).card +
        2 * (s(0, v) ::ₘ α.edges2.map (Sym2.map sw)).card : ℕ) : ℤ) +
      (C.isolatedSet.card : ℤ) ≤ _
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

/-- For any order-$\le 1$ vector diagram expression $g$,
$\sum_{k=1}^n (A_{ik}^2 - n^{-1}) g_k(A) \simeq_\infty 0$. -/
theorem sum_A_sq_sub_inv_eqInf_zero
    {g : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hg : IsOrderAtMostOneVectorExpr g) :
    VectorDiagramEqInf
      (fun n A i ↦ ∑ k : Fin n, (A i k ^ 2 - (n : ℝ)⁻¹) * g n A k)
      (fun _ _ _ ↦ 0) := by
  classical
  obtain ⟨L, hL, heq⟩ := hg
  let expand (t : (ℕ → ℝ) × VectorDiagram) : List ((ℕ → ℝ) × VectorDiagram) :=
    (t.1, extendRootEdge2 t.2) ::
      (List.finRange (t.2.numNonRoot + 1)).map (fun v ↦ (t.1, contractWithRootEdge2 t.2 v))
  refine ⟨L.flatMap expand, fun u hu ↦ ?_, fun n hn A hA i ↦ ?_⟩
  · obtain ⟨t, htL, hut⟩ := List.mem_flatMap.mp hu
    obtain ⟨m, hdec, hce⟩ := hL t htL
    simp only [expand, List.mem_cons, List.mem_map] at hut
    rcases hut with rfl | ⟨v, _, rfl⟩
    · exact ⟨m, hdec, (extendRootEdge2_combExponent_le t.2).trans (by omega)⟩
    · exact ⟨m, hdec, (contractWithRootEdge2_combExponent_le t.2 v).trans (by omega)⟩
  · dsimp only
    simp only [sub_zero]
    have hmul_sum : ∀ (L' : List ((ℕ → ℝ) × VectorDiagram)) (c : ℝ) (k : Fin n),
        c * (L'.map fun t ↦ t.1 n * t.2.evalVector A k).sum =
          (L'.map fun t ↦ t.1 n * (c * t.2.evalVector A k)).sum := by
      intro L' c k
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    have hsub : ∑ k : Fin n, (A i k ^ 2 - (n : ℝ)⁻¹) * g n A k =
        ∑ k : Fin n,
          (L.map fun t ↦ t.1 n * ((A i k ^ 2 - (n : ℝ)⁻¹) * t.2.evalVector A k)).sum := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [heq n hn A hA k, hmul_sum]
    rw [hsub]
    have hcomm : ∀ L' : List ((ℕ → ℝ) × VectorDiagram),
        ∑ k : Fin n, (L'.map fun t ↦ t.1 n * ((A i k ^ 2 - (n : ℝ)⁻¹) * t.2.evalVector A k)).sum =
        ((L'.flatMap expand).map fun t ↦ t.1 n * t.2.evalVector A i).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
          List.flatMap_cons, List.map_append, List.sum_append, ih]
        congr 1
        rw [sum_edge2_evalVector t.2 hA i, mul_add]
        simp only [expand, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        rw [Finset.mul_sum, Fin.sum_univ_def]
        rfl
    exact hcomm L

/-- **Second step of `eq:approx2` (`eq:second-step-cavity`)**: for every order-$\le 1$ vector
diagram expression $g$,
$\sum_{k=1}^n A_{ik}^2 g_k(A) \simeq_\infty \frac{1}{n} \sum_{k=1}^n g_k(A)$. -/
theorem sum_A_sq_eqInf_avg
    {g : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hg : IsOrderAtMostOneVectorExpr g) :
    VectorDiagramEqInf
      (fun n A i ↦ ∑ k : Fin n, A i k ^ 2 * g n A k)
      (fun n A _ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, g n A k) := by
  have h := sum_A_sq_sub_inv_eqInf_zero hg
  obtain ⟨L, hL, heq⟩ := h
  refine ⟨L, hL, fun n hn A hA i ↦ ?_⟩
  dsimp only
  have h1 := heq n hn A hA i
  dsimp only at h1
  simp only [sub_zero] at h1
  rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end Papers.arxiv_2404_07881
