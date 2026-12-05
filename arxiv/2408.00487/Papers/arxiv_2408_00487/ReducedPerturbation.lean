module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed
Algebraic Structure", arXiv:2408.00487 (staged source dated 2024-08-01),
https://arxiv.org/abs/2408.00487v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2408_00487.Perturbation

/-!
# Reduced First-Order Perturbation Matrix and Kernel-Orthogonal Decomposition

This module formalizes the reduced $r \times r$ first-order perturbation matrix, Corollary 1, and
the kernel-orthogonal decomposition underlying the small-$\varepsilon$ positive definiteness
criterion in Section 2.1 (`\label{sec:perturbations}`, `sections/definitions.tex`) of Riccardo
Bonetto and Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic
Structure* (`arXiv:2408.00487`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `intraComponentEdges`, `interComponentEdges`: counts of edges of `H` inside a component of `G`
  and between two components of `G`.
* `reducedPerturbationMatrix`, `reducedPerturbationMatrix_apply`: the $r \times r$ reduced
  perturbation matrix indexed by `G.ConnectedComponent`.
* `card_orderedPairs_intraComponent`, `card_orderedPairs_interComponent`: ordered adjacent vertex
  pair counts for `H` within and between components of `G`.
* `reducedPerturbationMatrix_apply_eq_dotProduct`: Gram inner product formula
  $\hat{\mathbf{1}}_{\mathcal{G}_c} \cdot (A_{\mathcal{H}} \hat{\mathbf{1}}_{\mathcal{G}_d})$
  for the entries of `reducedPerturbationMatrix G H`.
* `isSymm_reducedPerturbationMatrix`, `isHermitian_reducedPerturbationMatrix`,
  `reducedPerturbationMatrix_dotProduct_mulVec`: symmetry, Hermitian property, and restricted
  quadratic-form identity on $\ker(L_{\mathcal{G}})$.
* `exists_ker_orth_decomp`: orthogonal decomposition of any `x : V → ℝ` into `x₀ ∈ ker(L_G)` and
  `xOrth ∈ (ker L_G)⊥`.
* `posDef_mixedMatrix_iff_reducedPerturbationMatrix_posDef`: positive definiteness of
  `mixedMatrix G H ε` for all sufficiently small `ε > 0` iff `reducedPerturbationMatrix G H` is
  positive definite (Corollary 1).

## Source correspondence

- `arXiv:2408.00487`, Section 2.1 (`\label{sec:perturbations}`, `sections/definitions.tex`):
  - Corollary 1 (`\label{cor:generic_pert}`, Eq. `\label{eq:matrix_first_order_perturbations}`):
    `reducedPerturbationMatrix`, `reducedPerturbationMatrix_apply_eq_dotProduct`,
    `reducedPerturbationMatrix_dotProduct_mulVec`,
    `posDef_mixedMatrix_iff_reducedPerturbationMatrix_posDef`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph

section Corollary1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number $\# \mathcal{E}_{\mathcal{H}}^{(\mathcal{G}_c)}$ of edges of `H` having both endpoints
in the connected component `c` of `G`. -/
def intraComponentEdges (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) : ℕ :=
  (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, G.connectedComponentMk v = c).card

/-- Unfolding identity for `intraComponentEdges`. -/
theorem intraComponentEdges_def (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) :
    intraComponentEdges G H c =
      (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, G.connectedComponentMk v = c).card := by
  rfl

/-- Number $\# \mathcal{E}_{\mathcal{H}}^{(\mathcal{G}_c, \mathcal{G}_d)}$ of edges of `H`
connecting a vertex in component `c` of `G` to a vertex in component `d` of `G`. -/
def interComponentEdges (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (c d : G.ConnectedComponent) : ℕ :=
  (H.edgeFinset.filter fun e ↦
    ∃ u v, e = s(u, v) ∧ G.connectedComponentMk u = c ∧ G.connectedComponentMk v = d).card

/-- Unfolding identity for `interComponentEdges`. -/
theorem interComponentEdges_def (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (c d : G.ConnectedComponent) :
    interComponentEdges G H c d =
      (H.edgeFinset.filter fun e ↦ ∃ u v,
        e = s(u, v) ∧ G.connectedComponentMk u = c ∧ G.connectedComponentMk v = d).card := by
  rfl

/-- Reduced $r \times r$ first-order perturbation matrix
`\label{eq:matrix_first_order_perturbations}` indexed by `G.ConnectedComponent` (Corollary 1). -/
noncomputable def reducedPerturbationMatrix (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] :
    Matrix G.ConnectedComponent G.ConnectedComponent ℝ :=
  Matrix.of fun c d ↦
    if c = d then
      (2 * (intraComponentEdges G H c : ℝ)) /
        (Fintype.card {v : V // G.connectedComponentMk v = c} : ℝ)
    else
      (interComponentEdges G H c d : ℝ) /
        Real.sqrt ((Fintype.card {v : V // G.connectedComponentMk v = c} : ℝ) *
          (Fintype.card {v : V // G.connectedComponentMk v = d} : ℝ))

/-- Entrywise formula for `reducedPerturbationMatrix`. -/
@[simp]
theorem reducedPerturbationMatrix_apply (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (c d : G.ConnectedComponent) :
    reducedPerturbationMatrix G H c d =
      if c = d then
        (2 * (intraComponentEdges G H c : ℝ)) /
          (Fintype.card {v : V // G.connectedComponentMk v = c} : ℝ)
      else
        (interComponentEdges G H c d : ℝ) /
          Real.sqrt ((Fintype.card {v : V // G.connectedComponentMk v = c} : ℝ) *
            (Fintype.card {v : V // G.connectedComponentMk v = d} : ℝ)) := by
  rfl

/-- Double-counting of ordered adjacent pairs of `H` within component `c` of `G`. -/
theorem card_orderedPairs_intraComponent (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        G.connectedComponentMk p.1 = c ∧ G.connectedComponentMk p.2 = c ∧ H.Adj p.1 p.2).card =
      2 * intraComponentEdges G H c := by
  let S := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    G.connectedComponentMk p.1 = c ∧ G.connectedComponentMk p.2 = c ∧ H.Adj p.1 p.2
  let E := H.edgeFinset.filter fun e ↦ ∀ v ∈ e, G.connectedComponentMk v = c
  have hmap : ∀ p ∈ S, s(p.1, p.2) ∈ E := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hc1, hc2, hadj⟩
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  rw [intraComponentEdges_def, Finset.card_eq_sum_card_fiberwise hmap]
  have hfiber : ∀ e ∈ E, (S.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, hcomp⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := mem_edgeFinset.mp heH
      have huv : u ≠ v := H.ne_of_adj hadj
      have hcu : G.connectedComponentMk u = c := hcomp u (Sym2.mem_mk_left u v)
      have hcv : G.connectedComponentMk v = c := hcomp v (Sym2.mem_mk_right u v)
      have heq : (S.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
        constructor
        · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hcu, hcv, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hcv, hcu, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_pair]
      intro hpair
      exact huv (Prod.ext_iff.mp hpair).1
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Counting of ordered adjacent pairs of `H` between distinct components `c ≠ d` of `G`. -/
theorem card_orderedPairs_interComponent (G H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] {c d : G.ConnectedComponent} (hcd : c ≠ d) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        G.connectedComponentMk p.1 = c ∧ G.connectedComponentMk p.2 = d ∧ H.Adj p.1 p.2).card =
      interComponentEdges G H c d := by
  let S := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    G.connectedComponentMk p.1 = c ∧ G.connectedComponentMk p.2 = d ∧ H.Adj p.1 p.2
  let E := H.edgeFinset.filter fun e ↦
    ∃ u v, e = s(u, v) ∧ G.connectedComponentMk u = c ∧ G.connectedComponentMk v = d
  have hmap : ∀ p ∈ S, s(p.1, p.2) ∈ E := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hc1, hc2, hadj⟩
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, p.1, p.2, rfl, hc1, hc2⟩
  rw [interComponentEdges_def, Finset.card_eq_sum_card_fiberwise hmap]
  have hfiber : ∀ e ∈ E, (S.filter fun p ↦ s(p.1, p.2) = e).card = 1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, u, v, rfl, hcu, hcv⟩
    have hadj : H.Adj u v := mem_edgeFinset.mp heH
    have heq : (S.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v)} := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
      constructor
      · rintro ⟨⟨hp1, hp2, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd (hp1.symm.trans hcv) hcd
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hcu, hcv, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
    rw [heq, Finset.card_singleton]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_one]

/-- Corollary 1 (`\label{cor:generic_pert}`, Eq. `\label{eq:matrix_first_order_perturbations}`):
the `(c, d)` entry of `reducedPerturbationMatrix G H` equals the Gram inner product
$\hat{\mathbf{1}}_{\mathcal{G}_c} \cdot (A_{\mathcal{H}} \hat{\mathbf{1}}_{\mathcal{G}_d})$. -/
theorem reducedPerturbationMatrix_apply_eq_dotProduct
    (G H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq G.ConnectedComponent]
    (c d : G.ConnectedComponent) :
    reducedPerturbationMatrix G H c d =
      normalizedComponentIndicator G c ⬝ᵥ
        (H.adjMatrix ℝ *ᵥ normalizedComponentIndicator G d) := by
  have hdot : componentIndicator G c ⬝ᵥ (H.adjMatrix ℝ *ᵥ componentIndicator G d) =
      (((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        G.connectedComponentMk p.1 = c ∧ G.connectedComponentMk p.2 = d ∧
          H.Adj p.1 p.2).card : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, componentIndicator_apply,
      adjMatrix_apply, Finset.card_filter, Finset.sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : G.connectedComponentMk i = c <;>
      by_cases h2 : G.connectedComponentMk j = d <;>
      by_cases h3 : H.Adj i j <;>
      simp [h1, h2, h3]
  rw [normalizedComponentIndicator_def, normalizedComponentIndicator_def,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hdot]
  set nc : ℝ := (Fintype.card {v : V // G.connectedComponentMk v = c} : ℝ)
  set nd : ℝ := (Fintype.card {v : V // G.connectedComponentMk v = d} : ℝ)
  have hnc_pos : 0 < nc := by
    dsimp [nc]
    exact_mod_cast card_connectedComponent_pos G c
  have hnd_pos : 0 < nd := by
    dsimp [nd]
    exact_mod_cast card_connectedComponent_pos G d
  simp only [reducedPerturbationMatrix_apply]
  by_cases hcd : c = d
  · subst hcd
    simp only [↓reduceIte, card_orderedPairs_intraComponent]
    have hsq : Real.sqrt nc ≠ 0 := (Real.sqrt_pos.mpr hnc_pos).ne'
    simp only [Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul]
    calc
      (2 * (intraComponentEdges G H c : ℝ)) / nc
          = (2 * (intraComponentEdges G H c : ℝ)) / (Real.sqrt nc * Real.sqrt nc) := by
            rw [Real.mul_self_sqrt hnc_pos.le]
      _ = (Real.sqrt nc)⁻¹ * ((Real.sqrt nc)⁻¹ * (2 * (intraComponentEdges G H c : ℝ))) := by
            field_simp [hsq]
  · simp only [hcd, ↓reduceIte, card_orderedPairs_interComponent G H hcd]
    have hsqc : Real.sqrt nc ≠ 0 := (Real.sqrt_pos.mpr hnc_pos).ne'
    have hsqd : Real.sqrt nd ≠ 0 := (Real.sqrt_pos.mpr hnd_pos).ne'
    rw [Real.sqrt_mul hnc_pos.le]
    dsimp [nc, nd]
    field_simp [hsqc, hsqd]

/-- `reducedPerturbationMatrix G H` is symmetric. -/
theorem isSymm_reducedPerturbationMatrix
    (G H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq G.ConnectedComponent] :
    (reducedPerturbationMatrix G H).IsSymm := by
  ext c d
  simp only [Matrix.transpose_apply, reducedPerturbationMatrix_apply_eq_dotProduct]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, H.isSymm_adjMatrix.eq, dotProduct_comm]

/-- `reducedPerturbationMatrix G H` is Hermitian over `ℝ`. -/
theorem isHermitian_reducedPerturbationMatrix
    (G H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq G.ConnectedComponent] :
    (reducedPerturbationMatrix G H).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact isSymm_reducedPerturbationMatrix G H

/-- Quadratic form of `reducedPerturbationMatrix G H` equals the quadratic form of `H.adjMatrix ℝ`
on the linear combination `∑ c, u c • normalizedComponentIndicator G c`. -/
theorem reducedPerturbationMatrix_dotProduct_mulVec
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] (u : G.ConnectedComponent → ℝ) :
    u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) =
      (∑ c, u c • normalizedComponentIndicator G c) ⬝ᵥ
        (H.adjMatrix ℝ *ᵥ ∑ c, u c • normalizedComponentIndicator G c) := by
  simp only [dotProduct, Matrix.mulVec, reducedPerturbationMatrix_apply_eq_dotProduct,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  trans ∑ x, ∑ i, ∑ c, ∑ d,
      u c * (normalizedComponentIndicator G c x *
        (H.adjMatrix ℝ x i * normalizedComponentIndicator G d i) * u d)
  · conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext d
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext x
      rw [Finset.sum_comm]
      arg 2; ext c
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring

/-- Orthogonal decomposition of any `x : V → ℝ` into `x₀ ∈ ker L_G` and `xOrth ∈ (ker L_G)⊥`. -/
theorem exists_ker_orth_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq G.ConnectedComponent] (x : V → ℝ) :
    let u : G.ConnectedComponent → ℝ := fun c ↦ normalizedComponentIndicator G c ⬝ᵥ x
    let x₀ : V → ℝ := ∑ c, u c • normalizedComponentIndicator G c
    let xOrth : V → ℝ := x - x₀
    G.lapMatrix ℝ *ᵥ x₀ = 0 ∧
      x₀ ⬝ᵥ xOrth = 0 ∧
      x ⬝ᵥ x = (u ⬝ᵥ u) + (xOrth ⬝ᵥ xOrth) ∧
      (∀ y : V → ℝ, G.lapMatrix ℝ *ᵥ y = 0 → y ⬝ᵥ xOrth = 0) := by
  intro u x₀ xOrth
  have hx₀_ker : G.lapMatrix ℝ *ᵥ x₀ = 0 := by
    simp [x₀, Matrix.mulVec_sum, Matrix.mulVec_smul,
      lapMatrix_mulVec_normalizedComponentIndicator]
  have hx₀_dot : ∀ c : G.ConnectedComponent, normalizedComponentIndicator G c ⬝ᵥ x₀ = u c := by
    intro c
    simp only [x₀, dotProduct_sum, dotProduct_smul, dotProduct_normalizedComponentIndicator,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, u]
  have hxOrth_dot : ∀ c : G.ConnectedComponent,
      normalizedComponentIndicator G c ⬝ᵥ xOrth = 0 := by
    intro c
    simp [xOrth, dotProduct_sub, hx₀_dot c, u]
  have hx₀xOrth : x₀ ⬝ᵥ xOrth = 0 := by
    simp [x₀, sum_dotProduct, smul_dotProduct, hxOrth_dot]
  have hx₀x₀ : x₀ ⬝ᵥ x₀ = u ⬝ᵥ u := by
    calc
      x₀ ⬝ᵥ x₀ = ∑ c, u c * (normalizedComponentIndicator G c ⬝ᵥ x₀) := by
        simp [x₀, sum_dotProduct, smul_dotProduct]
      _ = ∑ c, u c * u c := by simp [hx₀_dot]
      _ = u ⬝ᵥ u := rfl
  have hpyth : x ⬝ᵥ x = (u ⬝ᵥ u) + (xOrth ⬝ᵥ xOrth) := by
    have hx : x = x₀ + xOrth := (add_sub_cancel x₀ x).symm
    conv_lhs => rw [hx]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hx₀xOrth,
      dotProduct_comm xOrth x₀, hx₀xOrth, hx₀x₀]
    ring
  have horth_all : ∀ y : V → ℝ, G.lapMatrix ℝ *ᵥ y = 0 → y ⬝ᵥ xOrth = 0 := by
    intro y hy
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable] at hy
    have hy_expand : y = ∑ c : G.ConnectedComponent,
        (y ⬝ᵥ normalizedComponentIndicator G c) • normalizedComponentIndicator G c := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normalizedComponentIndicator_def,
        componentIndicator_apply, dotProduct, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (G.connectedComponentMk v)]
      · set m : ℝ :=
          (Fintype.card {w : V // G.connectedComponentMk w = G.connectedComponentMk v} : ℝ)
        have hpos : 0 < m := by
          dsimp [m]
          exact_mod_cast card_connectedComponent_pos G (G.connectedComponentMk v)
        have hsq : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsum : (∑ w : V, if G.connectedComponentMk w = G.connectedComponentMk v then
            y w * (Real.sqrt m)⁻¹ else 0) = y v * (Real.sqrt m)⁻¹ * m := by
          have hconst : ∀ w : V,
              (if G.connectedComponentMk w = G.connectedComponentMk v then
                y w * (Real.sqrt m)⁻¹ else 0) =
              (if G.connectedComponentMk w = G.connectedComponentMk v then (1 : ℝ) else 0) *
                (y v * (Real.sqrt m)⁻¹) := by
            intro w
            split_ifs with hw
            · rw [hy w v (ConnectedComponent.eq.mp hw), one_mul]
            · rw [zero_mul]
          simp_rw [hconst]
          rw [← Finset.sum_mul, Finset.sum_boole, ← Fintype.card_subtype]
          change m * (y v * (Real.sqrt m)⁻¹) = y v * (Real.sqrt m)⁻¹ * m
          ring
        simp only [↓reduceIte]
        rw [hsum]
        symm
        calc
          y v * (Real.sqrt m)⁻¹ * m * (Real.sqrt m)⁻¹
              = y v * (((Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹) * m) := by ring
          _ = y v * (((Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹) * (Real.sqrt m * Real.sqrt m)) := by
                rw [Real.mul_self_sqrt hpos.le]
          _ = y v := by field_simp [hsq]
      · intro c _ hc
        simp [Ne.symm hc]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hy_expand, sum_dotProduct]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [smul_dotProduct, hxOrth_dot c, smul_zero]
  exact ⟨hx₀_ker, hx₀xOrth, hpyth, horth_all⟩

private lemma two_mul_le_add_sq (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Corollary 1 (positive definiteness criterion): `mixedMatrix G H ε` is positive definite for
all sufficiently small `ε > 0` if and only if `reducedPerturbationMatrix G H` is positive
definite. -/
theorem posDef_mixedMatrix_iff_reducedPerturbationMatrix_posDef
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] :
    (∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → (mixedMatrix G H ε).PosDef) ↔
      (reducedPerturbationMatrix G H).PosDef := by
  constructor
  · rintro ⟨ε₀, hε₀, hpos⟩
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_reducedPerturbationMatrix G H)
      fun u hu ↦ ?_
    let x₀ : V → ℝ := ∑ c, u c • normalizedComponentIndicator G c
    have hx₀_ne : x₀ ≠ 0 := by
      intro hx0
      have hdot0 : x₀ ⬝ᵥ x₀ = 0 := by simp [hx0]
      have hx₀_dot : ∀ c : G.ConnectedComponent,
          normalizedComponentIndicator G c ⬝ᵥ x₀ = u c := by
        intro c
        simp only [x₀, dotProduct_sum, dotProduct_smul, dotProduct_normalizedComponentIndicator,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hdotu : x₀ ⬝ᵥ x₀ = u ⬝ᵥ u := by
        calc
          x₀ ⬝ᵥ x₀ = ∑ c, u c * (normalizedComponentIndicator G c ⬝ᵥ x₀) := by
            simp [x₀, sum_dotProduct, smul_dotProduct]
          _ = ∑ c, u c * u c := by simp [hx₀_dot]
          _ = u ⬝ᵥ u := rfl
      exact (dotProduct_self_pos hu).ne' (hdotu.symm.trans hdot0)
    have hx₀_ker : G.lapMatrix ℝ *ᵥ x₀ = 0 := by
      simp [x₀, Matrix.mulVec_sum, Matrix.mulVec_smul,
        lapMatrix_mulVec_normalizedComponentIndicator]
    have hε : 0 < ε₀ / 2 := half_pos hε₀
    have hM := (hpos (ε₀ / 2) hε (half_lt_self hε₀)).dotProduct_mulVec_pos hx₀_ne
    simp only [star_trivial, mixedMatrix_def, Matrix.add_mulVec, hx₀_ker, zero_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hM
    dsimp [x₀] at hM
    rw [← reducedPerturbationMatrix_dotProduct_mulVec G H u] at hM
    simpa [star_trivial] using pos_of_mul_pos_right hM hε.le
  · intro hK
    let hKh := isHermitian_reducedPerturbationMatrix G H
    by_cases hempty : IsEmpty G.ConnectedComponent
    · have hemptyV : IsEmpty V := ⟨fun v ↦ hempty.false (G.connectedComponentMk v)⟩
      refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_mixedMatrix G H ε) fun x hx ↦ ?_
      exact absurd (Subsingleton.elim x 0) hx
    · rw [not_isEmpty_iff] at hempty
      set κ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun c ↦ hKh.eigenvalues c
      have hκ : 0 < κ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
        fun c _ ↦ hK.eigenvalues_pos c
      have hKlower : ∀ u : G.ConnectedComponent → ℝ, κ * (u ⬝ᵥ u) ≤
          u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) := by
        intro u
        rw [dotProduct_self_eq_sum_eigenCoords hKh u, quadraticForm_eq_sum_eigenvalues hKh u,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ c)) (sq_nonneg _)
      obtain ⟨lamMin, W, hlamPos, _, hLlower, horth⟩ := exists_pos_eigenspace_lower_bound G
      set n : ℝ := (Fintype.card V : ℝ)
      refine ⟨lamMin / (2 * (n + 2 * n ^ 2 / κ + 1)), by positivity, fun ε hεpos hεlt ↦ ?_⟩
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_mixedMatrix G H ε) fun x hx ↦ ?_
      simp only [star_trivial]
      rcases exists_ker_orth_decomp G x with ⟨hx₀_ker, hx₀xOrth, hpyth, horth_all⟩
      set u : G.ConnectedComponent → ℝ := fun c ↦ normalizedComponentIndicator G c ⬝ᵥ x
      set x₀ : V → ℝ := ∑ c, u c • normalizedComponentIndicator G c
      set xOrth : V → ℝ := x - x₀
      have hx_eq : x = x₀ + xOrth := (add_sub_cancel x₀ x).symm
      have hxOrth_mem : xOrth ∈ W := horth xOrth horth_all
      have hLx : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = xOrth ⬝ᵥ (G.lapMatrix ℝ *ᵥ xOrth) := by
        conv_lhs => rw [hx_eq]
        rw [Matrix.mulVec_add, hx₀_ker, zero_add, add_dotProduct,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq,
          hx₀_ker, zero_dotProduct, zero_add]
      have hx₀K : x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ x₀) = u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) := by
        dsimp [x₀]
        exact (reducedPerturbationMatrix_dotProduct_mulVec G H u).symm
      have hAx : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) =
          u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) +
            2 * (x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)) + xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := by
        conv_lhs => rw [hx_eq]
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hx₀K, ← add_assoc]
        have hsym : xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ x₀) = x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, H.isSymm_adjMatrix.eq,
            dotProduct_comm]
        linarith
      have hx₀_norm : x₀ ⬝ᵥ x₀ = u ⬝ᵥ u := by
        have hx0_self : x ⬝ᵥ x = x₀ ⬝ᵥ x₀ + xOrth ⬝ᵥ xOrth := by
          conv_lhs => rw [hx_eq]
          rw [add_dotProduct, dotProduct_add, dotProduct_add, hx₀xOrth,
            dotProduct_comm xOrth x₀, hx₀xOrth]
          ring
        linarith
      have hcross : |x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)| ≤
          n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth) := by
        simpa [n, hx₀_norm] using abs_dotProduct_adjMatrix_mulVec_bilin_le H x₀ xOrth
      have hamgm : 2 * (n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth)) ≤
          (κ / 2) * (u ⬝ᵥ u) + (2 * n ^ 2 / κ) * (xOrth ⬝ᵥ xOrth) := by
        have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (u c)
        have hp0 : 0 ≤ xOrth ⬝ᵥ xOrth := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (xOrth v)
        have h1 : Real.sqrt (κ / 2) ^ 2 = κ / 2 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (u ⬝ᵥ u) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu0
        have h3 : Real.sqrt (2 * n ^ 2 / κ) ^ 2 = 2 * n ^ 2 / κ := Real.sq_sqrt (by positivity)
        have h4 : Real.sqrt (xOrth ⬝ᵥ xOrth) ^ 2 = xOrth ⬝ᵥ xOrth := Real.sq_sqrt hp0
        have hprod : Real.sqrt (κ / 2) * Real.sqrt (2 * n ^ 2 / κ) = n := by
          rw [← Real.sqrt_mul (by positivity)]
          have heq : (κ / 2) * (2 * n ^ 2 / κ) = n ^ 2 := by field_simp [hκ.ne']
          rw [heq, Real.sqrt_sq (Nat.cast_nonneg _)]
        have hsq := two_mul_le_add_sq (Real.sqrt (κ / 2) * Real.sqrt (u ⬝ᵥ u))
          (Real.sqrt (2 * n ^ 2 / κ) * Real.sqrt (xOrth ⬝ᵥ xOrth))
        rw [mul_pow, mul_pow, h1, h2, h3, h4] at hsq
        have hrew : (Real.sqrt (κ / 2) * Real.sqrt (u ⬝ᵥ u)) *
            (Real.sqrt (2 * n ^ 2 / κ) * Real.sqrt (xOrth ⬝ᵥ xOrth)) =
            n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth) := by
          calc
            (Real.sqrt (κ / 2) * Real.sqrt (u ⬝ᵥ u)) *
                (Real.sqrt (2 * n ^ 2 / κ) * Real.sqrt (xOrth ⬝ᵥ xOrth))
                = (Real.sqrt (κ / 2) * Real.sqrt (2 * n ^ 2 / κ)) *
                    Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth) := by ring
            _ = n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth) := by rw [hprod]
        rwa [hrew] at hsq
      have hquad_bound :
          (ε * κ / 2) * (u ⬝ᵥ u) + (lamMin - ε * (n + 2 * n ^ 2 / κ)) * (xOrth ⬝ᵥ xOrth) ≤
            x ⬝ᵥ (mixedMatrix G H ε *ᵥ x) := by
        have hM : x ⬝ᵥ (mixedMatrix G H ε *ᵥ x) =
            x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + ε * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)) := by
          rw [mixedMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
            dotProduct_smul, smul_eq_mul]
        have hL := hLlower xOrth hxOrth_mem
        have hK0 := hKlower u
        have hdiag := abs_dotProduct_adjMatrix_mulVec_le H xOrth
        have hc1 : -(n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth)) ≤
            x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := (abs_le.mp hcross).1
        have hd1 : -(n * (xOrth ⬝ᵥ xOrth)) ≤ xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) :=
          (abs_le.mp hdiag).1
        rw [hM, hLx, hAx]
        nlinarith
      have hε_small : ε * (n + 2 * n ^ 2 / κ) < lamMin / 2 := by
        have hlt1 : ε * (2 * (n + 2 * n ^ 2 / κ + 1)) < lamMin :=
          (lt_div_iff₀ (by positivity)).mp hεlt
        nlinarith
      have hxx_pos : 0 < (u ⬝ᵥ u) + (xOrth ⬝ᵥ xOrth) := hpyth ▸ dotProduct_self_pos hx
      have hu_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (u c)
      have hp_nonneg : 0 ≤ xOrth ⬝ᵥ xOrth := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (xOrth v)
      have hcoeff1 : 0 < ε * κ / 2 := by positivity
      have hcoeff2 : 0 < lamMin - ε * (n + 2 * n ^ 2 / κ) := by linarith
      by_cases hu0 : u ⬝ᵥ u = 0
      · have hp_pos : 0 < xOrth ⬝ᵥ xOrth := by linarith
        have hterm2 : 0 < (lamMin - ε * (n + 2 * n ^ 2 / κ)) * (xOrth ⬝ᵥ xOrth) :=
          mul_pos hcoeff2 hp_pos
        rw [hu0, mul_zero, zero_add] at hquad_bound
        linarith
      · have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne hu_nonneg (Ne.symm hu0)
        have hterm1 : 0 < (ε * κ / 2) * (u ⬝ᵥ u) := mul_pos hcoeff1 hu_pos
        have hterm2 : 0 ≤ (lamMin - ε * (n + 2 * n ^ 2 / κ)) * (xOrth ⬝ᵥ xOrth) :=
          mul_nonneg hcoeff2.le hp_nonneg
        linarith

end Corollary1

end Papers.arxiv_2408_00487
