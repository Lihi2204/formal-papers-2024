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

public import Papers.arxiv_2404_07881.CavityDiagrams
public import Papers.arxiv_2404_07881.GeneralStateEvolution

/-!
# Cavity Calculus and BP–AMP Equivalence (`thm:bp-amp`)

This module develops:
1. Exact scaled polynomial Taylor expansions (`mvPolynomial_taylor_scaled`,
   `mvPolynomial_taylor_zero_order`).
2. Root swapping (`CavityDiagram.swapRoots`), the closed strong order-$\le 1$ cavity algebra
   (`IsStrongOrderOneCavityExpr`), diagonal negligibility (`mul_Aii_eqInf_zero`), and empirical
   averaging (`vectorDiagramEqInf_avg`, `isOrderAtMostOneScalarExpr_avg`).
3. Belief propagation with memory (`bpMsg`, `bpW`, `bpOutput`), Approximate Message Passing
   (`onsagerCoeff`, `ampW`, `ampOutput`), Lemmas `eq:approx1` and `eq:approx2`, and
   Theorem `thm:bp-amp` (`bp_amp_equivalence`).
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators
open MeasureTheory

/-! ### Section 1: Exact Scaled Polynomial Taylor Expansion -/

/-- Exact first-order Taylor expansion of a multivariate polynomial $f(u - a d)$ in a scalar
parameter $a$, with explicit degree-$\ge 2$ polynomial remainder. -/
theorem mvPolynomial_taylor_scaled {m : ℕ} (f : MvPolynomial (Fin m) ℝ) :
    ∃ R : List (ℕ × MvPolynomial (Fin m ⊕ Fin m) ℝ),
      ∀ (a : ℝ) (u d : Fin m → ℝ),
        MvPolynomial.aeval (fun s ↦ u s - a * d s) f =
          MvPolynomial.aeval u f -
            a * ∑ s : Fin m, d s * MvPolynomial.aeval u (MvPolynomial.pderiv s f) +
          a * (a * (R.map fun p ↦ a ^ p.1 * MvPolynomial.aeval (Sum.elim u d) p.2).sum) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨[], fun a u d ↦ ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨Rp, hRp⟩ := hp
    obtain ⟨Rq, hRq⟩ := hq
    refine ⟨Rp ++ Rq, fun a u d ↦ ?_⟩
    simp only [map_add, List.map_append, List.sum_append, mul_add, Finset.sum_add_distrib]
    rw [hRp a u d, hRq a u d]
    ring
  | mul_X p s hp =>
    obtain ⟨Rp, hRp⟩ := hp
    let linPoly : MvPolynomial (Fin m ⊕ Fin m) ℝ :=
      MvPolynomial.X (Sum.inr s) *
        ∑ r : Fin m, MvPolynomial.X (Sum.inr r) *
          MvPolynomial.rename Sum.inl (MvPolynomial.pderiv r p)
    let R' : List (ℕ × MvPolynomial (Fin m ⊕ Fin m) ℝ) :=
      (0, linPoly) ::
        (Rp.map fun t ↦ (t.1, MvPolynomial.X (Sum.inl s) * t.2)) ++
        (Rp.map fun t ↦ (t.1 + 1, -(MvPolynomial.X (Sum.inr s) * t.2)))
    refine ⟨R', fun a u d ↦ ?_⟩
    have hpd :
        ∑ r : Fin m, d r * MvPolynomial.aeval u (MvPolynomial.pderiv r (p * MvPolynomial.X s)) =
        d s * MvPolynomial.aeval u p +
          u s * ∑ r : Fin m, d r * MvPolynomial.aeval u (MvPolynomial.pderiv r p) := by
      have hterm : ∀ r : Fin m,
          d r * MvPolynomial.aeval u (MvPolynomial.pderiv r (p * MvPolynomial.X s)) =
            (if r = s then d s * MvPolynomial.aeval u p else 0) +
              u s * (d r * MvPolynomial.aeval u (MvPolynomial.pderiv r p)) := by
        intro r
        rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
          map_mul, MvPolynomial.aeval_X]
        by_cases hrs : r = s
        · subst hrs; simp [Pi.single_eq_same]; ring
        · simp [hrs]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hlin : MvPolynomial.aeval (Sum.elim u d) linPoly =
        d s * ∑ r : Fin m, d r * MvPolynomial.aeval u (MvPolynomial.pderiv r p) := by
      simp only [linPoly, map_mul, map_sum, MvPolynomial.aeval_X, Sum.elim_inr,
        MvPolynomial.aeval_rename]
      rfl
    have hmap1 : ∀ L : List (ℕ × MvPolynomial (Fin m ⊕ Fin m) ℝ),
        ((L.map fun t ↦ (t.1, MvPolynomial.X (Sum.inl s) * t.2)).map
          fun t ↦ a ^ t.1 * MvPolynomial.aeval (Sum.elim u d) t.2).sum =
        u s * (L.map fun t ↦ a ^ t.1 * MvPolynomial.aeval (Sum.elim u d) t.2).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, ih]
        ring
    have hmap2 : ∀ L : List (ℕ × MvPolynomial (Fin m ⊕ Fin m) ℝ),
        ((L.map fun t ↦ (t.1 + 1, -(MvPolynomial.X (Sum.inr s) * t.2))).map
          fun t ↦ a ^ t.1 * MvPolynomial.aeval (Sum.elim u d) t.2).sum =
        -(a * d s * (L.map fun t ↦ a ^ t.1 * MvPolynomial.aeval (Sum.elim u d) t.2).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, map_neg, map_mul, MvPolynomial.aeval_X,
          Sum.elim_inr, pow_succ, ih]
        ring
    simp only [map_mul, MvPolynomial.aeval_X, R', List.cons_append, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append, pow_zero, one_mul, hlin, hmap1, hmap2, hpd]
    rw [hRp a u d]
    ring

/-- Exact zeroth-order Taylor expansion $f(u - a d) = f(u) + a \cdot S(a, u, d)$. -/
theorem mvPolynomial_taylor_zero_order {m : ℕ} (f : MvPolynomial (Fin m) ℝ) :
    ∃ S : List (ℕ × MvPolynomial (Fin m ⊕ Fin m) ℝ),
      ∀ (a : ℝ) (u d : Fin m → ℝ),
        MvPolynomial.aeval (fun s ↦ u s - a * d s) f =
          MvPolynomial.aeval u f +
            a * (S.map fun p ↦ a ^ p.1 * MvPolynomial.aeval (Sum.elim u d) p.2).sum := by
  obtain ⟨R, hR⟩ := mvPolynomial_taylor_scaled f
  let linPoly : MvPolynomial (Fin m ⊕ Fin m) ℝ :=
    -(∑ s : Fin m, MvPolynomial.X (Sum.inr s) *
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv s f))
  refine ⟨(0, linPoly) :: R.map (fun p ↦ (p.1 + 1, p.2)), fun a u d ↦ ?_⟩
  have hlin : MvPolynomial.aeval (Sum.elim u d) linPoly =
      -(∑ s : Fin m, d s * MvPolynomial.aeval u (MvPolynomial.pderiv s f)) := by
    simp only [linPoly, map_neg, map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inr,
      MvPolynomial.aeval_rename]
    rfl
  have hshift : ∀ L : List (ℕ × MvPolynomial (Fin m ⊕ Fin m) ℝ),
      ((L.map fun p ↦ (p.1 + 1, p.2)).map
        fun p ↦ a ^ p.1 * MvPolynomial.aeval (Sum.elim u d) p.2).sum =
      a * (L.map fun p ↦ a ^ p.1 * MvPolynomial.aeval (Sum.elim u d) p.2).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t tl ih => simp only [List.map_cons, List.sum_cons, pow_succ, ih]; ring
  simp only [List.map_cons, List.sum_cons, pow_zero, one_mul, hlin, hshift]
  rw [hR a u d]
  ring

/-! ### Section 2: Root Swapping, Strong Order-$\le 1$ Cavity Algebra, and Diagonal Negligibility -/

private theorem fin_val_one_add_two (k : ℕ) : (1 : Fin (k + 2)).1 = 1 := by
  change 1 % (k + 2) = 1
  exact Nat.mod_eq_of_lt (by omega)

namespace CavityDiagram

/-- Swap the two roots `0` and `1` of a cavity diagram, corresponding to transposing
$i \leftrightarrow j$. -/
@[expose] def swapRoots (α : CavityDiagram) : CavityDiagram where
  numNonRoot := α.numNonRoot
  edges1 := α.edges1.map (Sym2.map (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1))
  edges2 := α.edges2.map (Sym2.map (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1))
  no_isolated_nonroot := fun v hv0 hv1 ↦ by
    obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot v hv0 hv1
    have hfix : Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1 v = v :=
      Equiv.swap_apply_of_ne_of_ne hv0 hv1
    refine ⟨e.map (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1), ?_,
      Sym2.mem_map.mpr ⟨v, hmem, hfix⟩⟩
    rcases Multiset.mem_add.mp he with h1 | h2
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))

theorem evalCavity_swapRoots (α : CavityDiagram) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    α.swapRoots.evalCavity A i j = α.evalCavity A j i := by
  classical
  dsimp only [evalCavity_eq, swapRoots]
  let sw : Equiv.Perm (Fin (α.numNonRoot + 2)) := Equiv.swap 0 1
  refine Finset.sum_bij (fun f _ ↦ sw.toEmbedding.trans f) ?_ ?_ ?_ ?_
  · intro f hf
    have ⟨hf0, hf1⟩ := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [sw, hf1]
    · simp [sw, hf0]
  · intro f₁ _ f₂ _ hEq
    refine Function.Embedding.ext fun w ↦ ?_
    have h := congrArg (fun g : Fin (α.numNonRoot + 2) ↪ Fin n ↦ g (sw w)) hEq
    simpa [sw] using h
  · intro g hg
    have ⟨hg0, hg1⟩ := (Finset.mem_filter.mp hg).2
    refine ⟨sw.toEmbedding.trans g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [sw, hg1], by simp [sw, hg0]⟩, ?_⟩
    refine Function.Embedding.ext fun w ↦ ?_
    simp [sw]
  · intro f _
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    · congr 1; refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => rfl
    · congr 1; refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => rfl

theorem swapRoots_not_rootEdge (α : CavityDiagram) (hno : s(0, 1) ∉ α.allEdges) :
    s(0, 1) ∉ α.swapRoots.allEdges := by
  intro hm
  dsimp only [allEdges_eq, swapRoots] at hm
  rw [← Multiset.map_add] at hm
  obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
  have he_eq : e = s(0, 1) := by
    apply Sym2.map.injective (Equiv.swap (0 : Fin (α.numNonRoot + 2)) 1).injective
    rw [heq, Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact Sym2.eq_swap
  exact hno (he_eq ▸ he)

theorem combExponentCav_swapRoots (α : CavityDiagram) :
    α.swapRoots.combExponentCav = α.combExponentCav := by
  classical
  let sw : Equiv.Perm (Fin (α.numNonRoot + 2)) := Equiv.swap 0 1
  dsimp only [combExponentCav_eq, edgeWeight_eq, swapRoots]
  let S : CavityDiagram :=
    { numNonRoot := α.numNonRoot
      edges1 := α.edges1.map (Sym2.map sw)
      edges2 := α.edges2.map (Sym2.map sw)
      no_isolated_nonroot := α.swapRoots.no_isolated_nonroot }
  have hall : S.allEdges = α.allEdges.map (Sym2.map sw) := by
    simp [allEdges_eq, S, Multiset.map_add]
  have hiso : S.isolatedSetCav = α.isolatedSetCav := by
    ext v
    simp only [mem_isolatedSetCav]
    refine and_congr_right fun hv0 ↦ and_congr_right fun hv1 ↦ ?_
    have hfix : sw v = v := Equiv.swap_apply_of_ne_of_ne hv0 hv1
    constructor
    · intro h e he hmem
      have he' : e.map sw ∈ S.allEdges := by rw [hall]; exact Multiset.mem_map_of_mem _ he
      have hmem' : v ∈ e.map sw := Sym2.mem_map.mpr ⟨v, hmem, hfix⟩
      rcases h (e.map sw) he' hmem' with hd | hc
      · left; induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢; exact sw.injective hd
      · right; rw [hall, Multiset.count_map_eq_count' _ _ (Sym2.map.injective sw.injective)] at hc
        exact hc
    · intro h e' he' hmem'
      rw [hall] at he'
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp he'
      have hmem : v ∈ e := by
        obtain ⟨u, hu, hu_eq⟩ := Sym2.mem_map.mp hmem'
        rwa [sw.injective (hu_eq.trans hfix.symm)] at hu
      rcases h e he hmem with hd | hc
      · left; induction e using Sym2.ind with | _ x y =>
        rw [Sym2.mk_isDiag_iff] at hd; subst hd; rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      · right; rw [hall, Multiset.count_map_eq_count' _ _ (Sym2.map.injective sw.injective)]
        exact hc
  change (α.numNonRoot : ℤ) -
      (((α.edges1.map (Sym2.map sw)).card + 2 * (α.edges2.map (Sym2.map sw)).card : ℕ) : ℤ) +
      (S.isolatedSetCav.card : ℤ) = _
  simp only [Multiset.card_map, hiso]

end CavityDiagram

/-- A cavity term `a(n) * Z_{α, i → j}` is strongly order-$\le 1$ if either `s(0, 1) ∉ α.allEdges`
and `combExponentCav α ≤ m`, or `combExponentCav α ≤ m - 1`. This is the exact subalgebra
containing `IsStrongNegCavityTerm` as an ideal and closed under `nbStep`, `toVectorDiagram`,
`ofVectorDiagram + pinNonRoot`, `swapRoots`, `addRootEdge`, and polynomials. -/
@[expose] def IsStrongOrderOneCavityTerm (a : ℕ → ℝ) (α : CavityDiagram) : Prop :=
  ∃ m : ℕ, CoeffDecayHalf a m ∧
    ((s(0, 1) ∉ α.allEdges ∧ α.combExponentCav ≤ (m : ℤ)) ∨
      α.combExponentCav ≤ (m : ℤ) - 1)

/-- A cavity expression represented as a finite linear combination of strongly order-$\le 1$
cavity diagrams. -/
@[expose] def IsStrongOrderOneCavityExpr
    (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) : Prop :=
  ∃ L : List ((ℕ → ℝ) × CavityDiagram),
    (∀ t ∈ L, IsStrongOrderOneCavityTerm t.1 t.2) ∧
    ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) →
      ∀ i j : Fin n, i ≠ j →
        x n A i j = (L.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum

theorem IsStrongNegCavityTerm.to_strongOrderOne {a : ℕ → ℝ} {α : CavityDiagram}
    (h : IsStrongNegCavityTerm a α) : IsStrongOrderOneCavityTerm a α := by
  obtain ⟨m, hdec, hcase⟩ := h
  refine ⟨m, hdec, ?_⟩
  rcases hcase with ⟨hno, hce⟩ | hce
  · exact Or.inl ⟨hno, by omega⟩
  · exact Or.inr (by omega)

theorem IsStrongOrderOneCavityTerm.to_orderAtMostOne {a : ℕ → ℝ} {α : CavityDiagram}
    (h : IsStrongOrderOneCavityTerm a α) : IsOrderAtMostOneCavityTerm a α := by
  obtain ⟨m, hdec, hcase⟩ := h
  exact ⟨m, hdec, hcase.elim (fun h1 ↦ h1.2) (fun h2 ↦ by omega)⟩

theorem IsStrongOrderOneCavityExpr.to_orderAtMostOne
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsStrongOrderOneCavityExpr x) : IsOrderAtMostOneCavityExpr x := by
  obtain ⟨L, hL, heq⟩ := hx
  exact ⟨L, fun t ht ↦ (hL t ht).to_orderAtMostOne, heq⟩

theorem IsStrongOrderOneCavityExpr.const (c : ℝ) :
    IsStrongOrderOneCavityExpr (fun _ _ _ _ ↦ c) :=
  ⟨[(fun _ ↦ c, CavityDiagram.empty)], fun t ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
    exact ⟨0, coeffDecayHalf_const c,
      Or.inl ⟨by change s(0, 1) ∉ (0 : Multiset _); exact Multiset.notMem_zero _,
        by rw [CavityDiagram.combExponentCav_empty]; omega⟩⟩,
    fun _ _ A _ i j hij ↦ by simp [CavityDiagram.evalCavity_empty A hij]⟩

theorem IsStrongOrderOneCavityExpr.add
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsStrongOrderOneCavityExpr x) (hy : IsStrongOrderOneCavityExpr y) :
    IsStrongOrderOneCavityExpr (fun n A i j ↦ x n A i j + y n A i j) := by
  obtain ⟨Lx, hLx, heqx⟩ := hx
  obtain ⟨Ly, hLy, heqy⟩ := hy
  refine ⟨Lx ++ Ly, fun t ht ↦ (List.mem_append.mp ht).elim (hLx t) (hLy t),
    fun n hn A hA i j hij ↦ by
      dsimp only
      rw [List.map_append, List.sum_append, heqx n hn A hA i j hij, heqy n hn A hA i j hij]⟩

theorem IsStrongOrderOneCavityExpr.mul
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsStrongOrderOneCavityExpr x) (hy : IsStrongOrderOneCavityExpr y) :
    IsStrongOrderOneCavityExpr (fun n A i j ↦ x n A i j * y n A i j) := by
  classical
  obtain ⟨Lx, hLx, heqx⟩ := hx
  obtain ⟨Ly, hLy, heqy⟩ := hy
  let glueTerms (t₁ t₂ : (ℕ → ℝ) × CavityDiagram) : List ((ℕ → ℝ) × CavityDiagram) :=
    (Finset.univ : Finset (Σ S : Finset (Fin t₂.2.numNonRoot), S ↪ Fin t₁.2.numNonRoot)).toList.map
      fun p ↦ (fun n ↦ t₁.1 n * t₂.1 n, CavityDiagram.glue t₁.2 t₂.2 p.1 p.2)
  refine ⟨Lx.flatMap (fun t₁ ↦ Ly.flatMap (glueTerms t₁)), fun u hu ↦ ?_,
    fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t₁, ht₁, hu₁⟩ := List.mem_flatMap.mp hu
    obtain ⟨t₂, ht₂, hu₂⟩ := List.mem_flatMap.mp hu₁
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu₂
    obtain ⟨m₁, hd₁, hc₁⟩ := hLx t₁ ht₁
    obtain ⟨m₂, hd₂, hc₂⟩ := hLy t₂ ht₂
    have hglue := CavityDiagram.combExponentCav_glue_le t₁.2 t₂.2 p.1 p.2
    refine ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, ?_⟩
    rcases hc₁ with ⟨hno₁, h1⟩ | h1 <;> rcases hc₂ with ⟨hno₂, h2⟩ | h2
    · exact Or.inl ⟨CavityDiagram.glue_not_rootEdge t₁.2 t₂.2 p.1 p.2 hno₁ hno₂,
        by push_cast; omega⟩
    · exact Or.inr (by push_cast; omega)
    · exact Or.inr (by push_cast; omega)
    · exact Or.inr (by push_cast; omega)
  · dsimp only
    rw [heqx n hn A hA i j hij, heqy n hn A hA i j hij]
    have hprod : ∀ (L₁ L₂ : List ((ℕ → ℝ) × CavityDiagram)),
        (L₁.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum *
        (L₂.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum =
        ((L₁.flatMap fun t₁ ↦ L₂.flatMap (glueTerms t₁)).map
          fun t ↦ t.1 n * t.2.evalCavity A i j).sum := by
      intro L₁ L₂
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
          dsimp only [glueTerms]
          rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
    exact hprod Lx Ly

theorem IsStrongOrderOneCavityExpr.mvPolynomial {t : ℕ} (f : MvPolynomial (Fin t) ℝ)
    {x : Fin t → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : ∀ s, IsStrongOrderOneCavityExpr (x s)) :
    IsStrongOrderOneCavityExpr (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ x s n A i j) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa using IsStrongOrderOneCavityExpr.const c
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p s hp => simpa [map_mul, MvPolynomial.aeval_X] using hp.mul (hx s)

theorem IsStrongOrderOneCavityExpr.of_eq_on_ne
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsStrongOrderOneCavityExpr x)
    (heq : ∀ n, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) →
      ∀ i j, i ≠ j → y n A i j = x n A i j) :
    IsStrongOrderOneCavityExpr y := by
  obtain ⟨L, hL, hxL⟩ := hx
  exact ⟨L, hL, fun n hn A hA i j hij ↦ (heq n hn A hA i j hij).trans (hxL n hn A hA i j hij)⟩

theorem IsStrongOrderOneCavityExpr.swapRoots
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsStrongOrderOneCavityExpr x) :
    IsStrongOrderOneCavityExpr (fun n A i j ↦ x n A j i) := by
  obtain ⟨L, hL, heq⟩ := hx
  refine ⟨L.map fun t ↦ (t.1, t.2.swapRoots), fun u hu ↦ ?_, fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t, htL, rfl⟩ := List.mem_map.mp hu
    obtain ⟨m, hdec, hcase⟩ := hL t htL
    refine ⟨m, hdec, ?_⟩
    rw [CavityDiagram.combExponentCav_swapRoots]
    rcases hcase with ⟨hno, hce⟩ | hce
    · exact Or.inl ⟨CavityDiagram.swapRoots_not_rootEdge t.2 hno, hce⟩
    · exact Or.inr hce
  · dsimp only
    rw [heq n hn A hA j i hij.symm, List.map_map]
    congr 1; refine List.map_congr_left fun t _ ↦ ?_
    simp [CavityDiagram.evalCavity_swapRoots]

theorem IsStrongOrderOneCavityExpr.nbStep
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsStrongOrderOneCavityExpr x) (hx_diag : ∀ n A i, x n A i i = 0) :
    IsStrongOrderOneCavityExpr
      (fun n A i j ↦ ∑ k ∈ Finset.univ.erase j, A i k * x n A k i) := by
  classical
  obtain ⟨L, hL, heq⟩ := hx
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
    have hmul_sum : ∀ (c : ℝ) (k : Fin n) (L' : List ((ℕ → ℝ) × CavityDiagram)),
        c * (L'.map fun t ↦ t.1 n * t.2.evalCavity A k i).sum =
        (L'.map fun t ↦ t.1 n * (c * t.2.evalCavity A k i)).sum := fun c k L' ↦ by
      induction L' with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    have hterm : ∀ k ∈ Finset.univ.erase j, A i k * x n A k i =
        (L.map fun t ↦ t.1 n * (A i k * t.2.evalCavity A k i)).sum := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [hx_diag, mul_zero, CavityDiagram.evalCavity_self]
        simp
      · rw [heq n hn A hA k i hki]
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

theorem IsStrongOrderOneCavityExpr.toVectorExpr
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsStrongOrderOneCavityExpr x) (hx_diag : ∀ n A i, x n A i i = 0) :
    IsOrderAtMostOneVectorExpr (fun n A i ↦ ∑ k : Fin n, A i k * x n A k i) := by
  obtain ⟨L, hL, heq⟩ := hx
  refine ⟨L.map fun t ↦ (t.1, t.2.toVectorDiagram), fun u hu ↦ ?_, fun n hn A hA i ↦ ?_⟩
  · obtain ⟨t, htL, rfl⟩ := List.mem_map.mp hu
    obtain ⟨m, hdec, hcase⟩ := hL t htL
    refine ⟨m, hdec, ?_⟩
    rcases hcase with ⟨hno, hce⟩ | hce
    · exact (t.2.toVectorDiagram_combExponent_le_of_not_rootEdge hno).trans hce
    · exact (t.2.toVectorDiagram_combExponent_le).trans (by omega)
  · dsimp only
    have hmul_sum : ∀ (c : ℝ) (k : Fin n) (L' : List ((ℕ → ℝ) × CavityDiagram)),
        c * (L'.map fun t ↦ t.1 n * t.2.evalCavity A k i).sum =
        (L'.map fun t ↦ t.1 n * (c * t.2.evalCavity A k i)).sum := fun c k L' ↦ by
      induction L' with
      | nil => simp
      | cons t tl ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    have hterm : ∀ k : Fin n, A i k * x n A k i =
        (L.map fun t ↦ t.1 n * (A i k * t.2.evalCavity A k i)).sum := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp only [hx_diag, mul_zero, CavityDiagram.evalCavity_self]
        simp
      · rw [heq n hn A hA k i hki]
        exact hmul_sum (A i k) k L
    simp_rw [hterm]
    have hcomm : ∀ L' : List ((ℕ → ℝ) × CavityDiagram),
        ∑ k : Fin n, (L'.map fun t ↦ t.1 n * (A i k * t.2.evalCavity A k i)).sum =
        (L'.map fun t ↦ t.1 n * t.2.toVectorDiagram.evalVector A i).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
          t.2.toVectorDiagram_evalVector hA i, ih]
    rw [List.map_map]
    exact hcomm L

theorem IsStrongOrderOneCavityExpr.ofVectorExpr
    {w : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hw : IsOrderAtMostOneVectorExpr w) :
    IsStrongOrderOneCavityExpr (fun n A i _ ↦ w n A i) := by
  classical
  obtain ⟨L, hL, heq⟩ := hw
  let liftTerm (t : (ℕ → ℝ) × VectorDiagram) : List ((ℕ → ℝ) × CavityDiagram) :=
    (t.1, CavityDiagram.ofVectorDiagram t.2) ::
      (List.finRange t.2.numNonRoot).map (fun v ↦ (t.1, CavityDiagram.pinNonRoot t.2 v))
  refine ⟨L.flatMap liftTerm, fun u hu ↦ ?_, fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t, htL, hut⟩ := List.mem_flatMap.mp hu
    obtain ⟨m, hdec, hce⟩ := hL t htL
    simp only [liftTerm, List.mem_cons, List.mem_map] at hut
    rcases hut with rfl | ⟨v, _, rfl⟩
    · exact ⟨m, hdec, Or.inl ⟨CavityDiagram.ofVectorDiagram_not_rootEdge t.2,
        by rw [CavityDiagram.ofVectorDiagram_combExponentCav]; exact hce⟩⟩
    · exact ⟨m, hdec, Or.inr ((CavityDiagram.pinNonRoot_combExponentCav_le t.2 v).trans (by omega))⟩
  · dsimp only
    rw [heq n hn A hA i]
    have hcomm : ∀ L' : List ((ℕ → ℝ) × VectorDiagram),
        (L'.map fun t ↦ t.1 n * t.2.evalVector A i).sum =
        ((L'.flatMap liftTerm).map fun t ↦ t.1 n * t.2.evalCavity A i j).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, ih]
        congr 1
        rw [CavityDiagram.evalVector_eq_ofVectorDiagram_add_pinNonRoot t.2 A hij, mul_add]
        simp only [liftTerm, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        rw [Finset.mul_sum, Fin.sum_univ_def]
        rfl
    exact hcomm L

theorem CavityDiagramEqInf.mul_right_strong
    {x y z : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hxy : CavityDiagramEqInf x y) (hz : IsStrongOrderOneCavityExpr z) :
    CavityDiagramEqInf (fun n A i j ↦ x n A i j * z n A i j)
      (fun n A i j ↦ y n A i j * z n A i j) := by
  classical
  obtain ⟨L₁, hL₁, heq₁⟩ := hxy
  obtain ⟨L₂, hL₂, heq₂⟩ := hz
  let glueTerms (t₁ t₂ : (ℕ → ℝ) × CavityDiagram) : List ((ℕ → ℝ) × CavityDiagram) :=
    (Finset.univ : Finset (Σ S : Finset (Fin t₂.2.numNonRoot), S ↪ Fin t₁.2.numNonRoot)).toList.map
      fun p ↦ (fun n ↦ t₁.1 n * t₂.1 n, CavityDiagram.glue t₁.2 t₂.2 p.1 p.2)
  refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (glueTerms t₁)), fun u hu ↦ ?_,
    fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t₁, ht₁, hu₁⟩ := List.mem_flatMap.mp hu
    obtain ⟨t₂, ht₂, hu₂⟩ := List.mem_flatMap.mp hu₁
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu₂
    obtain ⟨m₁, hd₁, hc₁⟩ := hL₁ t₁ ht₁
    obtain ⟨m₂, hd₂, hc₂⟩ := hL₂ t₂ ht₂
    have hglue := CavityDiagram.combExponentCav_glue_le t₁.2 t₂.2 p.1 p.2
    refine ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, ?_⟩
    rcases hc₁ with ⟨hno₁, h1⟩ | h1 <;> rcases hc₂ with ⟨hno₂, h2⟩ | h2
    · exact Or.inl ⟨CavityDiagram.glue_not_rootEdge t₁.2 t₂.2 p.1 p.2 hno₁ hno₂,
        by push_cast; omega⟩
    · exact Or.inr (by push_cast; omega)
    · exact Or.inr (by push_cast; omega)
    · exact Or.inr (by push_cast; omega)
  · dsimp only
    rw [← sub_mul, heq₁ n hn A hA i j hij, heq₂ n hn A hA i j hij]
    have hprod : ∀ (La Lb : List ((ℕ → ℝ) × CavityDiagram)),
        (La.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum *
        (Lb.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum =
        ((La.flatMap fun t₁ ↦ Lb.flatMap (glueTerms t₁)).map
          fun t ↦ t.1 n * t.2.evalCavity A i j).sum := by
      intro La Lb
      induction La with
      | nil => simp
      | cons t₁ tl₁ ih₁ =>
        simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
          List.sum_append, ih₁]
        congr 1
        clear ih₁
        induction Lb with
        | nil => simp
        | cons t₂ tl₂ ih₂ =>
          simp only [List.map_cons, List.sum_cons, mul_add, List.flatMap_cons, List.map_append,
            List.sum_append, ih₂]
          congr 1
          have hpair : (t₁.1 n * t₁.2.evalCavity A i j) * (t₂.1 n * t₂.2.evalCavity A i j) =
              (t₁.1 n * t₂.1 n) * (t₁.2.evalCavity A i j * t₂.2.evalCavity A i j) := by ring
          rw [hpair, CavityDiagram.evalCavity_mul, Finset.mul_sum]
          dsimp only [glueTerms]
          rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
    exact hprod L₁ L₂

theorem isOrderAtMostOneCavityExpr_const (c : ℝ) :
    IsOrderAtMostOneCavityExpr (fun _ _ _ _ ↦ c) :=
  (IsStrongOrderOneCavityExpr.const c).to_orderAtMostOne

theorem isOrderAtMostOneCavityExpr_add
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsOrderAtMostOneCavityExpr x) (hy : IsOrderAtMostOneCavityExpr y) :
    IsOrderAtMostOneCavityExpr (fun n A i j ↦ x n A i j + y n A i j) := by
  obtain ⟨Lx, hLx, heqx⟩ := hx
  obtain ⟨Ly, hLy, heqy⟩ := hy
  refine ⟨Lx ++ Ly, fun t ht ↦ (List.mem_append.mp ht).elim (hLx t) (hLy t),
    fun n hn A hA i j hij ↦ by
      dsimp only
      rw [List.map_append, List.sum_append, heqx n hn A hA i j hij, heqy n hn A hA i j hij]⟩

theorem isOrderAtMostOneCavityExpr_mvPolynomial {ι : Type*} (f : MvPolynomial ι ℝ)
    {x : ι → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : ∀ s, IsOrderAtMostOneCavityExpr (x s)) :
    IsOrderAtMostOneCavityExpr (fun n A i j ↦ MvPolynomial.aeval (fun s ↦ x s n A i j) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa using isOrderAtMostOneCavityExpr_const c
  | add p q hp hq => simpa [map_add] using isOrderAtMostOneCavityExpr_add hp hq
  | mul_X p s hp =>
    simpa [map_mul, MvPolynomial.aeval_X] using isOrderAtMostOneCavityExpr_mul hp (hx s)

theorem isOrderAtMostOneCavityExpr_mul_Aij
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsOrderAtMostOneCavityExpr x) :
    IsOrderAtMostOneCavityExpr (fun n A i j ↦ A i j * x n A i j) := by
  obtain ⟨L, hL, heq⟩ := hx
  refine ⟨L.map fun t ↦ (t.1, t.2.addRootEdge), fun u hu ↦ ?_, fun n hn A hA i j hij ↦ ?_⟩
  · obtain ⟨t, htL, rfl⟩ := List.mem_map.mp hu
    obtain ⟨m, hdec, hce⟩ := hL t htL
    exact ⟨m, hdec, by rw [CavityDiagram.combExponentCav_addRootEdge]; omega⟩
  · dsimp only
    rw [heq n hn A hA i j hij]
    have hmul : ∀ L' : List ((ℕ → ℝ) × CavityDiagram),
        A i j * (L'.map fun t ↦ t.1 n * t.2.evalCavity A i j).sum =
        ((L'.map fun t ↦ (t.1, t.2.addRootEdge)).map fun t ↦ t.1 n * t.2.evalCavity A i j).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih,
          CavityDiagram.evalCavity_addRootEdge _ hA]
        ring
    exact hmul L

theorem isOrderAtMostOneCavityExpr_mul_Aij_pow (k : ℕ)
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ}
    (hx : IsOrderAtMostOneCavityExpr x) :
    IsOrderAtMostOneCavityExpr (fun n A i j ↦ A i j ^ k * x n A i j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h1 := isOrderAtMostOneCavityExpr_mul_Aij ih
    have heq : (fun n A i j ↦ A i j * (A i j ^ k * x n A i j)) =
        fun n A i j ↦ A i j ^ (k + 1) * x n A i j := by
      funext n A i j; rw [pow_succ']; ring
    rwa [heq] at h1

theorem isOrderAtMostOneCavityExpr_list_sum
    {L : List (∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ)}
    (hL : ∀ x ∈ L, IsOrderAtMostOneCavityExpr x) :
    IsOrderAtMostOneCavityExpr (fun n A i j ↦ (L.map fun x ↦ x n A i j).sum) := by
  induction L with
  | nil => simpa using isOrderAtMostOneCavityExpr_const 0
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact isOrderAtMostOneCavityExpr_add (hL x List.mem_cons_self)
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))

/-- Adding a self-loop `s(0, 0)` at the root of a `VectorDiagram` drops `combExponent` by $1$,
so $A_{ii} g_i(A) \simeq_\infty 0$ for every order-$\le 1$ vector diagram expression $g$. -/
private def addRootSelfLoop (α : VectorDiagram) : VectorDiagram where
  numNonRoot := α.numNonRoot
  edges1 := s(0, 0) ::ₘ α.edges1
  edges2 := α.edges2
  no_isolated_nonroot := fun v hv0 ↦ by
    obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot v hv0
    refine ⟨e, ?_, hmem⟩
    rcases Multiset.mem_add.mp he with h1 | h2
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1))
    · exact Multiset.mem_add.mpr (Or.inr h2)

theorem mul_Aii_eqInf_zero
    {g : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hg : IsOrderAtMostOneVectorExpr g) :
    VectorDiagramEqInf (fun n A i ↦ A i i * g n A i) (fun _ _ _ ↦ 0) := by
  classical
  obtain ⟨L, hL, heq⟩ := hg
  refine ⟨L.map fun t ↦ (t.1, addRootSelfLoop t.2), fun u hu ↦ ?_, fun n hn A hA i ↦ ?_⟩
  · obtain ⟨t, htL, rfl⟩ := List.mem_map.mp hu
    obtain ⟨m, hdec, hce⟩ := hL t htL
    refine ⟨m, hdec, ?_⟩
    have hmem_iso : ∀ {β : VectorDiagram} {v : Fin (β.numNonRoot + 1)},
        v ∈ β.isolatedSet ↔
          v ≠ 0 ∧ ∀ e ∈ β.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ β.allEdges.count e := by
      intro β v; simp [VectorDiagram.isolatedSet_eq]
    have hall : (addRootSelfLoop t.2).allEdges = s(0, 0) ::ₘ t.2.allEdges := by
      dsimp only [VectorDiagram.allEdges_eq, addRootSelfLoop]
      exact Multiset.cons_add _ _ _
    have hiso : (addRootSelfLoop t.2).isolatedSet ⊆ t.2.isolatedSet := by
      intro (v : Fin (t.2.numNonRoot + 1)) hv
      have ⟨hv0, hwall⟩ := hmem_iso.mp hv
      have hv0' : v ≠ (0 : Fin (t.2.numNonRoot + 1)) := hv0
      refine hmem_iso.mpr ⟨hv0', fun e he hmem ↦ ?_⟩
      have hne : e ≠ s(0, 0) := fun hEq ↦ by
        rw [hEq, Sym2.mem_iff] at hmem; exact hmem.elim hv0' hv0'
      have he' : e ∈ (addRootSelfLoop t.2).allEdges := by
        rw [hall]; exact Multiset.mem_cons_of_mem he
      rcases hwall e he' hmem with hd | hc
      · exact Or.inl hd
      · right
        have hcnt : Multiset.count e (addRootSelfLoop t.2).allEdges =
            Multiset.count e t.2.allEdges := by
          rw [hall, Multiset.count_cons_of_ne hne]
        exact hcnt ▸ hc
    have hcard : (addRootSelfLoop t.2).isolatedSet.card ≤ t.2.isolatedSet.card :=
      Finset.card_le_card hiso
    have hedge : (addRootSelfLoop t.2).edgeWeight = t.2.edgeWeight + 1 := by
      simp [VectorDiagram.edgeWeight_eq, addRootSelfLoop]; omega
    have hnv : (addRootSelfLoop t.2).numNonRoot = t.2.numNonRoot := rfl
    dsimp only [VectorDiagram.combExponent_eq] at hce ⊢
    omega
  · dsimp only
    rw [sub_zero, heq n hn A hA i, List.map_map]
    have heval : ∀ (α : VectorDiagram),
        (addRootSelfLoop α).evalVector A i = A i i * α.evalVector A i := by
      intro α
      simp only [VectorDiagram.evalVector_eq, addRootSelfLoop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hf0 : f 0 = i := (Finset.mem_filter.mp hf).2
      rw [Multiset.map_cons, Multiset.prod_cons]
      change (sym2Entry A (Sym2.map f s(0, 0)) *
          (Multiset.map (fun e ↦ sym2Entry A (Sym2.map f e)) α.edges1).prod) *
        (Multiset.map (fun e ↦ sym2Entry A (Sym2.map f e) ^ 2 - (n : ℝ)⁻¹) α.edges2).prod = _
      rw [Sym2.map_mk, hf0, sym2Entry_eq_of_symm hA]
      ring
    have hmul : ∀ L' : List ((ℕ → ℝ) × VectorDiagram),
        A i i * (L'.map fun t ↦ t.1 n * t.2.evalVector A i).sum =
        (L'.map fun t ↦ t.1 n * (addRootSelfLoop t.2).evalVector A i).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons t tl ih =>
        simp only [List.map_cons, List.sum_cons, heval, mul_add, ih]
        ring
    exact hmul L

private def unrootForAvg (α : VectorDiagram) (h0 : ∃ e ∈ α.allEdges, 0 ∈ e) : ScalarDiagram where
  numVerts := α.numNonRoot + 1
  edges1 := α.edges1
  edges2 := α.edges2
  no_isolated := fun v ↦ if hv : v = 0 then hv ▸ h0 else α.no_isolated_nonroot v hv

private theorem avg_single_vectorDiagram_exists (a : ℕ → ℝ) (α : VectorDiagram) (m : ℕ) (δ : ℤ)
    (hdec : CoeffDecayHalf a m) (hce : α.combExponent ≤ (m : ℤ) + δ) :
    ∃ (b : ℕ → ℝ) (β : ScalarDiagram) (m' : ℕ),
      CoeffDecayHalf b m' ∧ β.combExponent ≤ (m' : ℤ) + δ ∧
      ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        (n : ℝ)⁻¹ * ∑ i : Fin n, a n * α.evalVector A i = b n * β.evalScalar A := by
  classical
  by_cases h0 : ∃ e ∈ α.allEdges, 0 ∈ e
  · refine ⟨fun n ↦ (n : ℝ)⁻¹ * a n, unrootForAvg α h0, m + 2,
      by simpa [Nat.add_comm] using coeffDecayHalf_mul coeffDecayHalf_inv_n hdec, ?_,
      fun n _ A ↦ ?_⟩
    · have hmem_v : ∀ v : Fin (α.numNonRoot + 1), v ∈ α.isolatedSet ↔
          v ≠ 0 ∧ ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e := fun v ↦ by
        simp [VectorDiagram.isolatedSet_eq]
      have hsub : (unrootForAvg α h0).isolatedSet ⊆
          insert (0 : Fin (α.numNonRoot + 1)) α.isolatedSet := by
        intro (v : Fin (α.numNonRoot + 1)) hv
        by_cases hv0 : v = (0 : Fin (α.numNonRoot + 1))
        · rw [hv0]; exact Finset.mem_insert_self (0 : Fin (α.numNonRoot + 1)) _
        · refine Finset.mem_insert_of_mem ?_
          have hv' : ∀ e ∈ α.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ α.allEdges.count e :=
            (Finset.mem_filter.mp hv).2
          exact (hmem_v v).mpr ⟨hv0, hv'⟩
      have hcard : (unrootForAvg α h0).isolatedSet.card ≤ α.isolatedSet.card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le _ α.isolatedSet)
      have hedge : (unrootForAvg α h0).edgeWeight = α.edgeWeight := rfl
      have hnv : (unrootForAvg α h0).numVerts = α.numNonRoot + 1 := rfl
      dsimp only [ScalarDiagram.combExponent_eq]
      dsimp only [VectorDiagram.combExponent_eq] at hce
      omega
    · rw [← Finset.mul_sum]
      have hsum : ∑ i : Fin n, α.evalVector A i = (unrootForAvg α h0).evalScalar A := by
        simp only [VectorDiagram.evalVector_eq, ScalarDiagram.evalScalar_eq, unrootForAvg]
        exact Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0)
          (fun _ _ ↦ Finset.mem_univ _) _
      rw [hsum]; ring
  · push Not at h0
    by_cases hm0 : α.numNonRoot = 0
    · have hall0 : α.allEdges = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        have hu : u = 0 := Fin.ext (by have := u.isLt; omega)
        exact h0 s(u, v) he (hu ▸ Sym2.mem_mk_left u v)
      have he1 : α.edges1 = 0 := (add_eq_zero.mp hall0).1
      have he2 : α.edges2 = 0 := (add_eq_zero.mp hall0).2
      have hce0 : α.combExponent = 0 := by
        have hiso0 : α.isolatedSet = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
          have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2.1
          exact hv0 (Fin.ext (by have := v.isLt; omega))
        simp [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq, hm0, he1, he2, hiso0]
      refine ⟨a, ScalarDiagram.empty, m, hdec, ?_, fun n hn A ↦ ?_⟩
      · have hempty : ScalarDiagram.empty.combExponent = 0 := by
          have hiso0 : ScalarDiagram.empty.isolatedSet = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun v _ ↦ Fin.elim0 v
          rw [ScalarDiagram.combExponent_eq, ScalarDiagram.edgeWeight_eq,
            ScalarDiagram.empty_edges1, ScalarDiagram.empty_edges2, Multiset.card_zero,
            hiso0, Finset.card_empty, ScalarDiagram.empty_numVerts]
          norm_num
        omega
      · have heval1 : ∀ i : Fin n, α.evalVector A i = 1 := fun i ↦ by
          simp only [VectorDiagram.evalVector_eq, he1, he2, Multiset.map_zero, Multiset.prod_zero,
            mul_one, Finset.sum_const, nsmul_eq_mul]
          have hcard1 :
              (Finset.univ.filter (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0 = i)).card = 1 := by
            refine Finset.card_eq_one.mpr ⟨⟨fun _ ↦ i, fun x y _ ↦
              Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩, ?_⟩
            ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hf; refine Function.Embedding.ext fun v ↦ ?_
              have hv : v = 0 := Fin.ext (by have := v.isLt; omega); rw [hv, hf]; rfl
            · rintro rfl; rfl
          exact_mod_cast hcard1
        have hsc1 : ScalarDiagram.empty.evalScalar A = 1 := ScalarDiagram.evalScalar_empty A
        simp_rw [heval1, mul_one, hsc1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
    · have hpos : 0 < α.numNonRoot := Nat.pos_of_ne_zero hm0
      let pfun : Fin (α.numNonRoot + 1) → Fin α.numNonRoot :=
        fun v ↦ if hv : v = 0 then ⟨0, hpos⟩ else v.pred hv
      have hp_succ : ∀ v : Fin α.numNonRoot, pfun v.succ = v := fun v ↦ by
        dsimp only [pfun]; rw [dite_eq_right (Fin.succ_ne_zero v), Fin.pred_succ]
      let β : ScalarDiagram :=
        { numVerts := α.numNonRoot
          edges1 := α.edges1.map (Sym2.map pfun)
          edges2 := α.edges2.map (Sym2.map pfun)
          no_isolated := fun v ↦ by
            obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot v.succ (Fin.succ_ne_zero v)
            refine ⟨e.map pfun, ?_, Sym2.mem_map.mpr ⟨v.succ, hmem, hp_succ v⟩⟩
            rcases Multiset.mem_add.mp he with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
            · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2)) }
      let coeff (n : ℕ) : ℝ :=
        if α.numNonRoot ≤ n then ((n - α.numNonRoot : ℕ) : ℝ) / (n : ℝ) * a n else 0
      refine ⟨coeff, β, m, ?_, ?_, fun n hn A ↦ ?_⟩
      · obtain ⟨C, hC0, hCb⟩ := hdec
        refine ⟨C, hC0, fun n hn ↦ ?_⟩
        dsimp only [coeff]
        split_ifs with hle
        · rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hratio : ((n - α.numNonRoot : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hn)]
            exact_mod_cast Nat.sub_le n α.numNonRoot
          calc ((n - α.numNonRoot : ℕ) : ℝ) / (n : ℝ) * |a n|
              ≤ 1 * |a n| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
            _ = |a n| := one_mul _
            _ ≤ C * (n : ℝ) ^ (-(m : ℝ) / 2) := hCb n hn
        · rw [abs_zero]
          exact mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      · have hall_β : β.allEdges = α.allEdges.map (Sym2.map pfun) := by
          simp [ScalarDiagram.allEdges_eq, VectorDiagram.allEdges_eq, β, Multiset.map_add]
        have hmap_back : ∀ e ∈ α.allEdges, (e.map pfun).map Fin.succ = e := by
          intro e he
          induction e using Sym2.ind with | _ x y =>
          have hx : x ≠ 0 := fun h ↦ h0 s(x, y) he (h ▸ Sym2.mem_mk_left x y)
          have hy : y ≠ 0 := fun h ↦ h0 s(x, y) he (h ▸ Sym2.mem_mk_right x y)
          simp only [Sym2.map_mk, pfun, dite_eq_right hx, dite_eq_right hy, Fin.succ_pred]
        have hsub : β.isolatedSet ⊆ α.isolatedSet.image pfun := by
          intro v hv
          have hv' : ∀ e ∈ β.allEdges, v ∈ e → e.IsDiag ∨ 2 ≤ β.allEdges.count e :=
            (Finset.mem_filter.mp hv).2
          refine Finset.mem_image.mpr ⟨v.succ, ?_, hp_succ v⟩
          simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Fin.succ_ne_zero v, fun e he hmem ↦ ?_⟩
          have he' : e.map pfun ∈ β.allEdges := by
            rw [hall_β]; exact Multiset.mem_map_of_mem _ he
          have hmem' : v ∈ e.map pfun := Sym2.mem_map.mpr ⟨v.succ, hmem, hp_succ v⟩
          rcases hv' (e.map pfun) he' hmem' with hd | hc
          · left
            induction e using Sym2.ind with | _ x y =>
            have hx : x ≠ 0 := fun h ↦ h0 s(x, y) he (h ▸ Sym2.mem_mk_left x y)
            have hy : y ≠ 0 := fun h ↦ h0 s(x, y) he (h ▸ Sym2.mem_mk_right x y)
            simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, pfun, dite_eq_right hx,
              dite_eq_right hy] at hd ⊢
            exact Fin.pred_inj.mp hd
          · right
            have hcount : Multiset.count (e.map pfun) β.allEdges = Multiset.count e α.allEdges := by
              rw [hall_β, Multiset.count_map]
              have hfilt : α.allEdges.filter (fun e' ↦ e.map pfun = e'.map pfun) =
                  α.allEdges.filter (fun e' ↦ e = e') := by
                refine Multiset.filter_congr fun e' he' ↦ ?_
                constructor
                · intro hEq
                  have := congrArg (Sym2.map Fin.succ) hEq
                  rwa [hmap_back e he, hmap_back e' he'] at this
                · intro hEq; rw [hEq]
              rw [hfilt, Multiset.count_eq_card_filter_eq]
            omega
        have hiso : β.isolatedSet.card ≤ α.isolatedSet.card :=
          (Finset.card_le_card hsub).trans Finset.card_image_le
        have hedge : β.edgeWeight = α.edgeWeight := by
          simp [ScalarDiagram.edgeWeight_eq, VectorDiagram.edgeWeight_eq, β]
        have hnv : β.numVerts = α.numNonRoot := rfl
        dsimp only [ScalarDiagram.combExponent_eq]
        dsimp only [VectorDiagram.combExponent_eq] at hce
        omega
      · rw [← Finset.mul_sum]
        have hsum_eq : ∑ i : Fin n, α.evalVector A i =
            (if α.numNonRoot ≤ n then ((n - α.numNonRoot : ℕ) : ℝ) else 0) * β.evalScalar A := by
          simp only [VectorDiagram.evalVector_eq, ScalarDiagram.evalScalar_eq]
          rw [Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0)
            (fun _ _ ↦ Finset.mem_univ _)]
          let proj : (Fin (α.numNonRoot + 1) ↪ Fin n) → (Fin α.numNonRoot ↪ Fin n) :=
            fun f ↦ (Fin.succEmb α.numNonRoot).trans f
          have hproj_apply : ∀ (f : Fin (α.numNonRoot + 1) ↪ Fin n) (v : Fin α.numNonRoot),
              proj f v = f v.succ := fun _ _ ↦ rfl
          have hterm_eq : ∀ f : Fin (α.numNonRoot + 1) ↪ Fin n,
              (α.edges1.map fun e ↦ sym2Entry A (e.map f)).prod *
                (α.edges2.map fun e ↦ sym2Entry A (e.map f) ^ 2 - (n : ℝ)⁻¹).prod =
              (β.edges1.map fun e ↦ sym2Entry A (e.map (proj f))).prod *
                (β.edges2.map fun e ↦ sym2Entry A (e.map (proj f)) ^ 2 - (n : ℝ)⁻¹).prod := by
            intro f
            dsimp only [β]; rw [Multiset.map_map, Multiset.map_map]
            congr 1
            · congr 1; refine Multiset.map_congr rfl fun e he ↦ ?_
              have he' : e ∈ α.allEdges := Multiset.mem_add.mpr (Or.inl he)
              induction e using Sym2.ind with | _ x y =>
              have hx : x ≠ 0 := fun h ↦ h0 s(x, y) he' (h ▸ Sym2.mem_mk_left x y)
              have hy : y ≠ 0 := fun h ↦ h0 s(x, y) he' (h ▸ Sym2.mem_mk_right x y)
              simp only [Function.comp, Sym2.map_mk, pfun, dite_eq_right hx, dite_eq_right hy,
                hproj_apply, Fin.succ_pred]
            · congr 1; refine Multiset.map_congr rfl fun e he ↦ ?_
              have he' : e ∈ α.allEdges := Multiset.mem_add.mpr (Or.inr he)
              induction e using Sym2.ind with | _ x y =>
              have hx : x ≠ 0 := fun h ↦ h0 s(x, y) he' (h ▸ Sym2.mem_mk_left x y)
              have hy : y ≠ 0 := fun h ↦ h0 s(x, y) he' (h ▸ Sym2.mem_mk_right x y)
              simp only [Function.comp, Sym2.map_mk, pfun, dite_eq_right hx, dite_eq_right hy,
                hproj_apply, Fin.succ_pred]
          simp_rw [hterm_eq]
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hfib : ∑ f ∈ Finset.univ.filter (fun f ↦ proj f = g),
                ((β.edges1.map fun e ↦ sym2Entry A (e.map (proj f))).prod *
                 (β.edges2.map fun e ↦ sym2Entry A (e.map (proj f)) ^ 2 - (n : ℝ)⁻¹).prod) =
              ∑ _f ∈ Finset.univ.filter (fun f ↦ proj f = g),
                ((β.edges1.map fun e ↦ sym2Entry A (e.map g)).prod *
                 (β.edges2.map fun e ↦ sym2Entry A (e.map g) ^ 2 - (n : ℝ)⁻¹).prod) :=
            Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
          rw [hfib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hle : α.numNonRoot ≤ n := by
            have hcard := Fintype.card_le_of_injective g g.injective
            simpa using hcard
          rw [ite_eq_left hle]
          have hcard_fib :
              (Finset.univ.filter fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ proj f = g).card =
                n - α.numNonRoot := by
            have hbij :
                (Finset.univ.filter fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ proj f = g).card =
                  (Finset.univ \ Finset.univ.image g).card := by
              refine Finset.card_bij (fun f _ ↦ f 0) ?_ ?_ ?_
              · intro f hf
                have hfg : proj f = g := (Finset.mem_filter.mp hf).2
                rw [Finset.mem_sdiff, Finset.mem_image]
                refine ⟨Finset.mem_univ _, ?_⟩
                rintro ⟨v, _, hv⟩
                have : f v.succ = f 0 := (congrArg (fun h ↦ h v) hfg).trans hv
                exact Fin.succ_ne_zero v (f.injective this)
              · intro f₁ hf₁ f₂ hf₂ h0eq
                have h1 : proj f₁ = g := (Finset.mem_filter.mp hf₁).2
                have h2 : proj f₂ = g := (Finset.mem_filter.mp hf₂).2
                refine Function.Embedding.ext fun v ↦ Fin.cases h0eq (fun u ↦ ?_) v
                exact (congrArg (fun h ↦ h u) h1).trans (congrArg (fun h ↦ h u) h2).symm
              · intro i hi
                rw [Finset.mem_sdiff, Finset.mem_image] at hi
                have hni : ∀ u : Fin α.numNonRoot, g u ≠ i :=
                  fun u hu ↦ hi.2 ⟨u, Finset.mem_univ u, hu⟩
                let ffun : Fin (α.numNonRoot + 1) → Fin n := Fin.cases i g
                have hfinj : Function.Injective ffun := by
                  intro x y
                  refine Fin.cases ?_ (fun ux ↦ ?_) x <;> refine Fin.cases ?_ (fun uy ↦ ?_) y <;>
                    intro hxy
                  · rfl
                  · dsimp only [ffun, Fin.cases_zero, Fin.cases_succ] at hxy
                    exact absurd hxy.symm (hni uy)
                  · dsimp only [ffun, Fin.cases_zero, Fin.cases_succ] at hxy
                    exact absurd hxy (hni ux)
                  · dsimp only [ffun, Fin.cases_succ] at hxy
                    exact congrArg Fin.succ (g.injective hxy)
                refine ⟨⟨ffun, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                refine Function.Embedding.ext fun u ↦ rfl
            rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast hcard_fib
        rw [hsum_eq]
        dsimp only [coeff]
        split_ifs <;> ring

/-- Averaging a combinatorially negligible vector diagram expression over coordinates $i \in [n]$
produces a combinatorially negligible scalar diagram expression. -/
theorem vectorDiagramEqInf_avg
    {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hxy : VectorDiagramEqInf x y) :
    ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x n A i)
      (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y n A i) := by
  classical
  obtain ⟨L, hL, heq⟩ := hxy
  have hsum_L : ∀ L' : List ((ℕ → ℝ) × VectorDiagram),
      (∀ t ∈ L', IsCombNegTerm t.1 t.2) →
      ∃ Ls : List ((ℕ → ℝ) × ScalarDiagram),
        (∀ u ∈ Ls, IsCombNegScalarTerm u.1 u.2) ∧
        ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
          (n : ℝ)⁻¹ * ∑ i : Fin n, (L'.map fun t ↦ t.1 n * t.2.evalVector A i).sum =
            (Ls.map fun u ↦ u.1 n * u.2.evalScalar A).sum := by
    intro L' hL'
    induction L' with
    | nil => exact ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ ↦ by simp⟩
    | cons t tl ih =>
      obtain ⟨m, hdec, hce⟩ := hL' t List.mem_cons_self
      obtain ⟨b, β, m', hb, hβ, heqb⟩ :=
        avg_single_vectorDiagram_exists t.1 t.2 m (-1) hdec (by omega)
      obtain ⟨Ls, hLs, heqLs⟩ := ih fun u hu ↦ hL' u (List.mem_cons_of_mem _ hu)
      refine ⟨(b, β) :: Ls, fun u hu ↦ ?_, fun n hn A ↦ ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hmem
        · exact ⟨m', hb, by dsimp only; omega⟩
        · exact hLs u hmem
      · simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add,
          heqb n hn A, heqLs n hn A]
  obtain ⟨Ls, hLs, heqs⟩ := hsum_L L hL
  refine ⟨Ls, hLs, fun n hn A hA ↦ ?_⟩
  dsimp only
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsub : ∑ i : Fin n, (x n A i - y n A i) =
      ∑ i : Fin n, (L.map fun t ↦ t.1 n * t.2.evalVector A i).sum :=
    Finset.sum_congr rfl fun i _ ↦ heq n hn A hA i
  rw [hsub, heqs n hn A]

/-- Empirical average of an order-$\le 1$ vector diagram expression is an order-$\le 1$ scalar
diagram expression. -/
theorem isOrderAtMostOneScalarExpr_avg
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : IsOrderAtMostOneVectorExpr x) :
    IsOrderAtMostOneScalarExpr (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x n A i) := by
  classical
  obtain ⟨L, hL, heq⟩ := hx
  have hsum_L : ∀ L' : List ((ℕ → ℝ) × VectorDiagram),
      (∀ t ∈ L', IsCombOrderAtMostOneTerm t.1 t.2) →
      ∃ Ls : List ((ℕ → ℝ) × ScalarDiagram),
        (∀ u ∈ Ls, IsCombOrderAtMostOneScalarTerm u.1 u.2) ∧
        ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
          (n : ℝ)⁻¹ * ∑ i : Fin n, (L'.map fun t ↦ t.1 n * t.2.evalVector A i).sum =
            (Ls.map fun u ↦ u.1 n * u.2.evalScalar A).sum := by
    intro L' hL'
    induction L' with
    | nil => exact ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ ↦ by simp⟩
    | cons t tl ih =>
      obtain ⟨m, hdec, hce⟩ := hL' t List.mem_cons_self
      obtain ⟨b, β, m', hb, hβ, heqb⟩ :=
        avg_single_vectorDiagram_exists t.1 t.2 m 0 hdec (by omega)
      obtain ⟨Ls, hLs, heqLs⟩ := ih fun u hu ↦ hL' u (List.mem_cons_of_mem _ hu)
      refine ⟨(b, β) :: Ls, fun u hu ↦ ?_, fun n hn A ↦ ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hmem
        · exact ⟨m', hb, by dsimp only; omega⟩
        · exact hLs u hmem
      · simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add,
          heqb n hn A, heqLs n hn A]
  obtain ⟨Ls, hLs, heqs⟩ := hsum_L L hL
  refine ⟨Ls, hLs, fun n hn A hA ↦ ?_⟩
  dsimp only
  rw [← heqs n hn A]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ heq n hn A hA i

end Papers.arxiv_2404_07881
