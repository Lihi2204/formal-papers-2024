module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2402_00188.Defs

/-!
# Birooted Homomorphism Densities and Gluing Algebra

Formalizes the birooted homomorphism density algebra of `SBM(π, B)` from Section 4.1, Section 4.3,
and Appendix A of `arXiv:2402.00188v1`:

- `birootedDensity`: `K × K` matrix of homomorphism densities fixing two roots `(u, v)`.
- `unroot_birootedDensity` & `dotProduct_mulVec_birootedDensity`: unrooting equals `π ⬝ᵥ (M *ᵥ π)`.
- `birootedDensity_swap`: swapping roots transposes `birootedDensity`.
- `leftDegreeMatrix`, `rightDegreeMatrix`, `sbmTwoHopMatrix`, `isSymm_sbmTwoHopMatrix`:
  Tables 2–3 birooted building blocks (`L`, `R`, `Λ = B diag(π) B`).
- `glueBirooted` & `birootedDensity_glue`: birooted gluing corresponds to Hadamard product `⊙`.

## Source correspondence

- `060themethodSubgraphToSBM.tex:583-619`: birooted density,
  gluing, unrooting, Table 2.
- `060themethodSubgraphToSBM.tex:772-797`: `sbmTwoHopMatrix` (`Λ`).
- `110appendix_glyphs.tex:227-335`: detailed derivations of birooted gluing and unrooting.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_00188

open SimpleGraph
open scoped Matrix

/-! ### Birooted homomorphism densities, gluing, and two-hop matrices -/

section Birooted

/-- Birooted homomorphism density matrix `μ_{k,k'}(g; u, v)` of a graph `g` with distinct roots
`u, v` mapped to blocks `k, k'`. -/
def birootedDensity {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (u v : V) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k k' ↦
    ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ φ u = k ∧ φ v = k'),
      (∏ i ∈ (Finset.univ.erase u).erase v, π (φ i)) *
        ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e

/-- Definitional unfolding of `birootedDensity`. -/
theorem birootedDensity_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (u v : V) :
    birootedDensity π B hB g u v = Matrix.of fun k k' ↦
      ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ φ u = k ∧ φ v = k'),
        (∏ i ∈ (Finset.univ.erase u).erase v, π (φ i)) *
          ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e := (rfl)

/-- Entrywise evaluation of `birootedDensity`. -/
theorem birootedDensity_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (u v : V) (k k' : Fin K) :
    birootedDensity π B hB g u v k k' =
      ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ φ u = k ∧ φ v = k'),
        (∏ i ∈ (Finset.univ.erase u).erase v, π (φ i)) *
          ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e := (rfl)

/-- Unrooting both distinct roots `u ≠ v` via the bilinear form `∑ k k', π k * M k k' * π k'`
recovers `sbmHomDensity`. -/
theorem unroot_birootedDensity {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] {u v : V} (huv : u ≠ v) :
    ∑ k : Fin K, ∑ k' : Fin K, π k * birootedDensity π B hB g u v k k' * π k' =
      sbmHomDensity π B hB g := by
  rw [sbmHomDensity_def]
  simp_rw [birootedDensity_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  have hterm : ∀ k k' : Fin K, ∀ φ : V → Fin K,
      (if φ u = k ∧ φ v = k' then π k *
          ((∏ i ∈ (Finset.univ.erase u).erase v, π (φ i)) *
            ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e) * π k' else 0) =
        if φ u = k then (if φ v = k' then (∏ i : V, π (φ i)) *
          ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e else 0) else 0 := by
    intro k k' φ
    by_cases hu : φ u = k <;> by_cases hv : φ v = k'
    · simp only [hu, hv, and_self, ↓reduceIte]
      have huMem : u ∈ Finset.univ.erase v := by simp [huv]
      have herase : (Finset.univ.erase u).erase v = (Finset.univ.erase v).erase u := by
        ext x; simp [and_comm]
      calc π k * ((∏ i ∈ (Finset.univ.erase u).erase v, π (φ i)) *
              ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e) * π k'
          = (π (φ v) * (π (φ u) * ∏ i ∈ (Finset.univ.erase v).erase u, π (φ i))) *
              ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e := by
            rw [← hu, ← hv, herase]
            ring
        _ = (π (φ v) * ∏ i ∈ Finset.univ.erase v, π (φ i)) *
              ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e := by
            rw [Finset.mul_prod_erase (Finset.univ.erase v) (fun i ↦ π (φ i)) huMem]
        _ = (∏ i : V, π (φ i)) * ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e := by
            rw [Finset.mul_prod_erase Finset.univ (fun i ↦ π (φ i)) (Finset.mem_univ v)]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  simp_rw [hterm]
  trans ∑ k : Fin K, ∑ φ : V → Fin K, if φ u = k then
      (∏ i : V, π (φ i)) * ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e else 0
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hu : φ u = k <;> simp [hu]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    simp

/-- Matrix quadratic-form version of `unroot_birootedDensity`:
`π ⬝ᵥ (birootedDensity π B hB g u v *ᵥ π) = sbmHomDensity π B hB g`. -/
theorem dotProduct_mulVec_birootedDensity {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] {u v : V} (huv : u ≠ v) :
    π ⬝ᵥ (birootedDensity π B hB g u v *ᵥ π) = sbmHomDensity π B hB g := by
  rw [← unroot_birootedDensity π B hB g huv]
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Swapping the two roots transposes `birootedDensity`. -/
theorem birootedDensity_swap {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (u v : V) :
    (birootedDensity π B hB g u v)ᵀ = birootedDensity π B hB g v u := by
  ext k k'
  simp only [Matrix.transpose_apply, birootedDensity_apply]
  have herase : (Finset.univ.erase u).erase v = (Finset.univ.erase v).erase u := by
    ext x; simp [and_comm]
  refine Finset.sum_congr ?_ fun φ _ ↦ ?_
  · ext φ
    simp [and_comm]
  · rw [herase]

/-- Left-degree matrix `L_{ij} = d_i` (Table 2). -/
def leftDegreeMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i _ ↦ blockDegree π B i

/-- Definitional unfolding of `leftDegreeMatrix`. -/
theorem leftDegreeMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) :
    leftDegreeMatrix π B = Matrix.of fun i _ ↦ blockDegree π B i := (rfl)

/-- Entrywise evaluation of `leftDegreeMatrix`. -/
@[simp]
theorem leftDegreeMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin K) :
    leftDegreeMatrix π B i j = blockDegree π B i := (rfl)

/-- Right-degree matrix `R_{ij} = d_j` (Table 2). -/
def rightDegreeMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun _ j ↦ blockDegree π B j

/-- Definitional unfolding of `rightDegreeMatrix`. -/
theorem rightDegreeMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) :
    rightDegreeMatrix π B = Matrix.of fun _ j ↦ blockDegree π B j := (rfl)

/-- Entrywise evaluation of `rightDegreeMatrix`. -/
@[simp]
theorem rightDegreeMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin K) :
    rightDegreeMatrix π B i j = blockDegree π B j := (rfl)

/-- Two-hop connection probability matrix `Λ = B * diagonal π * B` (`Section 4.3`, Table 3). -/
def sbmTwoHopMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  B * Matrix.diagonal π * B

/-- Definitional unfolding of `sbmTwoHopMatrix`. -/
theorem sbmTwoHopMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) :
    sbmTwoHopMatrix π B = B * Matrix.diagonal π * B := (rfl)

/-- Entrywise evaluation of `sbmTwoHopMatrix`: `Λ_{ij} = ∑ k, B_{ik} π_k B_{kj}`. -/
@[simp]
theorem sbmTwoHopMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (i j : Fin K) :
    sbmTwoHopMatrix π B i j = ∑ k : Fin K, B i k * π k * B k j := by
  simp [sbmTwoHopMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply]

/-- When `B` is symmetric, `sbmTwoHopMatrix π B` is symmetric. -/
theorem isSymm_sbmTwoHopMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : (sbmTwoHopMatrix π B).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sbmTwoHopMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hB.apply j k, hB.apply k i]
  ring

private def biProjL {V₁ V₂ : Type*} (u₁ v₁ : V₁) {u₂ v₂ : V₂} :
    (Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂}) → Option V₁
  | Sum.inl false => some u₁
  | Sum.inl true => some v₁
  | Sum.inr (Sum.inl a) => some a.1
  | Sum.inr (Sum.inr _) => none

private def biProjR {V₁ V₂ : Type*} {u₁ v₁ : V₁} (u₂ v₂ : V₂) :
    (Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂}) → Option V₂
  | Sum.inl false => some u₂
  | Sum.inl true => some v₂
  | Sum.inr (Sum.inl _) => none
  | Sum.inr (Sum.inr c) => some c.1

private def glueBirootedAdj {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (u₁ v₁ : V₁)
    (g₂ : SimpleGraph V₂) (u₂ v₂ : V₂)
    (x y : Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂}) : Prop :=
  (match biProjL u₁ v₁ x, biProjL u₁ v₁ y with
    | some a, some b => g₁.Adj a b
    | _, _ => False) ∨
  (match biProjR u₂ v₂ x, biProjR u₂ v₂ y with
    | some c, some d => g₂.Adj c d
    | _, _ => False)

private lemma glueBirootedAdj_symm {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (u₁ v₁ : V₁)
    (g₂ : SimpleGraph V₂) (u₂ v₂ : V₂) :
    Std.Symm (glueBirootedAdj g₁ u₁ v₁ g₂ u₂ v₂) where
  symm x y h := by
    rcases h with h₁ | h₂
    · left; cases hx : biProjL u₁ v₁ x <;> cases hy : biProjL u₁ v₁ y <;> simp_all [g₁.adj_comm]
    · right; cases hx : biProjR u₂ v₂ x <;> cases hy : biProjR u₂ v₂ y <;> simp_all [g₂.adj_comm]

private lemma glueBirootedAdj_loopless {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (u₁ v₁ : V₁)
    (g₂ : SimpleGraph V₂) (u₂ v₂ : V₂) :
    Std.Irrefl (glueBirootedAdj g₁ u₁ v₁ g₂ u₂ v₂) where
  irrefl x h := by
    rcases h with h₁ | h₂
    · cases hx : biProjL u₁ v₁ x <;> simp_all
    · cases hx : biProjR u₂ v₂ x <;> simp_all

/-- Gluing two birooted graphs `(g₁; u₁, v₁)` and `(g₂; u₂, v₂)` at their respective roots,
realized on `Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂}` with left root
`Sum.inl false` and right root `Sum.inl true`. -/
def glueBirooted {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (u₁ v₁ : V₁)
    (g₂ : SimpleGraph V₂) (u₂ v₂ : V₂) :
    SimpleGraph (Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂}) where
  Adj := glueBirootedAdj g₁ u₁ v₁ g₂ u₂ v₂
  symm := glueBirootedAdj_symm g₁ u₁ v₁ g₂ u₂ v₂
  loopless := glueBirootedAdj_loopless g₁ u₁ v₁ g₂ u₂ v₂

private lemma glueBirooted_adj_eq {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (u₁ v₁ : V₁)
    (g₂ : SimpleGraph V₂) (u₂ v₂ : V₂)
    (x y : Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂}) :
    (glueBirooted g₁ u₁ v₁ g₂ u₂ v₂).Adj x y = glueBirootedAdj g₁ u₁ v₁ g₂ u₂ v₂ x y := rfl

/-- Decidable adjacency instance for `glueBirooted`. -/
instance instDecidableRelGlueBirootedAdj {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (u₁ v₁ : V₁)
    (g₂ : SimpleGraph V₂) (u₂ v₂ : V₂) [DecidableRel g₁.Adj] [DecidableRel g₂.Adj] :
    DecidableRel (glueBirooted g₁ u₁ v₁ g₂ u₂ v₂).Adj := fun x y ↦
  let p : Prop :=
    (match x, y with
      | Sum.inl false, Sum.inl false => g₁.Adj u₁ u₁
      | Sum.inl false, Sum.inl true => g₁.Adj u₁ v₁
      | Sum.inl false, Sum.inr (Sum.inl b) => g₁.Adj u₁ b.1
      | Sum.inl true, Sum.inl false => g₁.Adj v₁ u₁
      | Sum.inl true, Sum.inl true => g₁.Adj v₁ v₁
      | Sum.inl true, Sum.inr (Sum.inl b) => g₁.Adj v₁ b.1
      | Sum.inr (Sum.inl a), Sum.inl false => g₁.Adj a.1 u₁
      | Sum.inr (Sum.inl a), Sum.inl true => g₁.Adj a.1 v₁
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => g₁.Adj a.1 b.1
      | _, _ => False) ∨
    (match x, y with
      | Sum.inl false, Sum.inl false => g₂.Adj u₂ u₂
      | Sum.inl false, Sum.inl true => g₂.Adj u₂ v₂
      | Sum.inl false, Sum.inr (Sum.inr d) => g₂.Adj u₂ d.1
      | Sum.inl true, Sum.inl false => g₂.Adj v₂ u₂
      | Sum.inl true, Sum.inl true => g₂.Adj v₂ v₂
      | Sum.inl true, Sum.inr (Sum.inr d) => g₂.Adj v₂ d.1
      | Sum.inr (Sum.inr c), Sum.inl false => g₂.Adj c.1 u₂
      | Sum.inr (Sum.inr c), Sum.inl true => g₂.Adj c.1 v₂
      | Sum.inr (Sum.inr c), Sum.inr (Sum.inr d) => g₂.Adj c.1 d.1
      | _, _ => False)
  have hiff : p ↔ (glueBirooted g₁ u₁ v₁ g₂ u₂ v₂).Adj x y := by
    rcases x with (b₁ | a | c) <;> rcases y with (b₂ | b | d)
    · cases b₁ <;> cases b₂ <;> simp [p, glueBirooted_adj_eq, glueBirootedAdj, biProjL, biProjR]
    all_goals first
      | (cases b₁ <;> simp [p, glueBirooted_adj_eq, glueBirootedAdj, biProjL, biProjR])
      | (cases b₂ <;> simp [p, glueBirooted_adj_eq, glueBirootedAdj, biProjL, biProjR])
      | simp [p, glueBirooted_adj_eq, glueBirootedAdj, biProjL, biProjR]
  have hd : Decidable p := by
    dsimp only [p]
    rcases x with (b₁ | a | c) <;> rcases y with (b₂ | b | d)
    · cases b₁ <;> cases b₂ <;> infer_instance
    all_goals first
      | (cases b₁ <;> infer_instance)
      | (cases b₂ <;> infer_instance)
      | infer_instance
  match hd with
  | .isTrue hp => .isTrue (hiff.mp hp)
  | .isFalse hp => .isFalse (fun h ↦ hp (hiff.mpr h))

private def biGlueInL {V₁ V₂ : Type*} [DecidableEq V₁] (u₁ v₁ : V₁) (u₂ v₂ : V₂) (x : V₁) :
    Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂} :=
  if hxu : x = u₁ then Sum.inl false
  else if hxv : x = v₁ then Sum.inl true
  else Sum.inr (Sum.inl ⟨x, hxu, hxv⟩)

private def biGlueInR {V₁ V₂ : Type*} [DecidableEq V₂] (u₁ v₁ : V₁) (u₂ v₂ : V₂) (y : V₂) :
    Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂} :=
  if hyu : y = u₂ then Sum.inl false
  else if hyv : y = v₂ then Sum.inl true
  else Sum.inr (Sum.inr ⟨y, hyu, hyv⟩)

private lemma biGlueInL_injective {V₁ V₂ : Type*} [DecidableEq V₁] (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    Function.Injective (biGlueInL u₁ v₁ u₂ v₂) := by
  intro x y h
  by_cases hxu : x = u₁
  · by_cases hyu : y = u₁
    · exact hxu.trans hyu.symm
    · by_cases hyv : y = v₁
      · simp [biGlueInL, hxu, hyv] at h
        exact hxu.trans (h.symm.trans hyv.symm)
      · simp [biGlueInL, hxu, hyu, hyv] at h
  · by_cases hxv : x = v₁
    · by_cases hyu : y = u₁
      · simp [biGlueInL, hxv, hyu] at h
        exact hxv.trans (h.trans hyu.symm)
      · by_cases hyv : y = v₁
        · exact hxv.trans hyv.symm
        · by_cases huv : v₁ = u₁ <;> simp [biGlueInL, hxv, hyu, hyv, huv] at h
    · by_cases hyu : y = u₁
      · simp [biGlueInL, hxu, hxv, hyu] at h
      · by_cases hyv : y = v₁
        · by_cases huv : v₁ = u₁ <;> simp [biGlueInL, hxu, hxv, hyv, huv] at h
        · simpa [biGlueInL, hxu, hxv, hyu, hyv] using h

private lemma biGlueInR_injective {V₁ V₂ : Type*} [DecidableEq V₂] (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    Function.Injective (biGlueInR u₁ v₁ u₂ v₂) := by
  intro x y h
  by_cases hxu : x = u₂
  · by_cases hyu : y = u₂
    · exact hxu.trans hyu.symm
    · by_cases hyv : y = v₂
      · simp [biGlueInR, hxu, hyv] at h
        exact hxu.trans (h.symm.trans hyv.symm)
      · simp [biGlueInR, hxu, hyu, hyv] at h
  · by_cases hxv : x = v₂
    · by_cases hyu : y = u₂
      · simp [biGlueInR, hxv, hyu] at h
        exact hxv.trans (h.trans hyu.symm)
      · by_cases hyv : y = v₂
        · exact hxv.trans hyv.symm
        · by_cases huv : v₂ = u₂ <;> simp [biGlueInR, hxv, hyu, hyv, huv] at h
    · by_cases hyu : y = u₂
      · simp [biGlueInR, hxu, hxv, hyu] at h
      · by_cases hyv : y = v₂
        · by_cases huv : v₂ = u₂ <;> simp [biGlueInR, hxu, hxv, hyv, huv] at h
        · simpa [biGlueInR, hxu, hxv, hyu, hyv] using h

private lemma biProjL_eq_some_iff {V₁ V₂ : Type*} [DecidableEq V₁] {u₁ v₁ : V₁} (huv₁ : u₁ ≠ v₁)
    (u₂ v₂ : V₂) (x : Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂})
    (a : V₁) :
    biProjL u₁ v₁ x = some a ↔ biGlueInL u₁ v₁ u₂ v₂ a = x := by
  rcases x with (b | ⟨i, hi1, hi2⟩ | ⟨j, _, _⟩)
  · cases b
    · by_cases hau : a = u₁
      · simp [biProjL, biGlueInL, hau]
      · by_cases hav : a = v₁
        · subst hav
          simp [biProjL, biGlueInL, huv₁, huv₁.symm]
        · simp only [biProjL, biGlueInL, hau, hav, ↓reduceDIte, Option.some.injEq,
            reduceCtorEq, iff_false]
          exact Ne.symm hau
    · by_cases hau : a = u₁
      · simp only [biProjL, biGlueInL, hau, ↓reduceDIte, Option.some.injEq,
          Sum.inl.injEq, Bool.false_eq_true, iff_false]
        exact fun h ↦ absurd h.symm huv₁
      · by_cases hav : a = v₁
        · simp [biProjL, biGlueInL, hav, huv₁.symm]
        · simp only [biProjL, biGlueInL, hau, hav, ↓reduceDIte, Option.some.injEq,
            reduceCtorEq, iff_false]
          exact Ne.symm hav
  · by_cases hau : a = u₁
    · simp only [biProjL, biGlueInL, hau, ↓reduceDIte, Option.some.injEq, reduceCtorEq,
        iff_false]
      exact fun h ↦ absurd h hi1
    · by_cases hav : a = v₁
      · simp only [biProjL, biGlueInL, hav, huv₁.symm, ↓reduceDIte, Option.some.injEq,
          reduceCtorEq, iff_false]
        exact fun h ↦ absurd h hi2
      · simp [biProjL, biGlueInL, hau, hav, Subtype.ext_iff, eq_comm]
  · by_cases hau : a = u₁
    · simp [biProjL, biGlueInL, hau]
    · by_cases hav : a = v₁
      · simp [biProjL, biGlueInL, hav, huv₁.symm]
      · simp [biProjL, biGlueInL, hau, hav]

private lemma biProjR_eq_some_iff {V₁ V₂ : Type*} [DecidableEq V₂] (u₁ v₁ : V₁) {u₂ v₂ : V₂}
    (huv₂ : u₂ ≠ v₂) (x : Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂})
    (c : V₂) :
    biProjR u₂ v₂ x = some c ↔ biGlueInR u₁ v₁ u₂ v₂ c = x := by
  rcases x with (b | ⟨i, _, _⟩ | ⟨j, hj1, hj2⟩)
  · cases b
    · by_cases hcu : c = u₂
      · simp [biProjR, biGlueInR, hcu]
      · by_cases hcv : c = v₂
        · subst hcv
          simp [biProjR, biGlueInR, huv₂, huv₂.symm]
        · simp only [biProjR, biGlueInR, hcu, hcv, ↓reduceDIte, Option.some.injEq,
            reduceCtorEq, iff_false]
          exact Ne.symm hcu
    · by_cases hcu : c = u₂
      · simp only [biProjR, biGlueInR, hcu, ↓reduceDIte, Option.some.injEq,
          Sum.inl.injEq, Bool.false_eq_true, iff_false]
        exact fun h ↦ absurd h.symm huv₂
      · by_cases hcv : c = v₂
        · simp [biProjR, biGlueInR, hcv, huv₂.symm]
        · simp only [biProjR, biGlueInR, hcu, hcv, ↓reduceDIte, Option.some.injEq,
            reduceCtorEq, iff_false]
          exact Ne.symm hcv
  · by_cases hcu : c = u₂
    · simp [biProjR, biGlueInR, hcu]
    · by_cases hcv : c = v₂
      · simp [biProjR, biGlueInR, hcv, huv₂.symm]
      · simp [biProjR, biGlueInR, hcu, hcv]
  · by_cases hcu : c = u₂
    · simp only [biProjR, biGlueInR, hcu, ↓reduceDIte, Option.some.injEq, reduceCtorEq,
        iff_false]
      exact fun h ↦ absurd h hj1
    · by_cases hcv : c = v₂
      · simp only [biProjR, biGlueInR, hcv, huv₂.symm, ↓reduceDIte, Option.some.injEq,
          reduceCtorEq, iff_false]
        exact fun h ↦ absurd h hj2
      · simp [biProjR, biGlueInR, hcu, hcv, Subtype.ext_iff, eq_comm]

/-- Gluing two birooted graphs `(g₁; u₁, v₁)` and `(g₂; u₂, v₂)` without simultaneously having a
central edge between both pairs of roots corresponds to the Hadamard product `⊙` of their
`birootedDensity` matrices. -/
theorem birootedDensity_glue {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (g₁ : SimpleGraph V₁) (u₁ v₁ : V₁) (g₂ : SimpleGraph V₂) (u₂ v₂ : V₂)
    [DecidableRel g₁.Adj] [DecidableRel g₂.Adj] (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hnoDouble : ¬ (g₁.Adj u₁ v₁ ∧ g₂.Adj u₂ v₂)) :
    birootedDensity π B hB (glueBirooted g₁ u₁ v₁ g₂ u₂ v₂) (Sum.inl false) (Sum.inl true) =
      birootedDensity π B hB g₁ u₁ v₁ ⊙ birootedDensity π B hB g₂ u₂ v₂ := by
  classical
  ext k k'
  simp only [Matrix.hadamard_apply, birootedDensity_apply]
  rw [Finset.sum_subtype _ (p := fun φ : Bool ⊕ _ → Fin K ↦
        φ (Sum.inl false) = k ∧ φ (Sum.inl true) = k')
      (F := Subtype.fintype _) (fun _ ↦ by simp),
    Finset.sum_subtype _ (p := fun φ : V₁ → Fin K ↦ φ u₁ = k ∧ φ v₁ = k')
      (F := Subtype.fintype _) (fun _ ↦ by simp),
    Finset.sum_subtype _ (p := fun φ : V₂ → Fin K ↦ φ u₂ = k ∧ φ v₂ = k')
      (F := Subtype.fintype _) (fun _ ↦ by simp)]
  let Vglue := Bool ⊕ {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂}
  let eAssign : {φ : Vglue → Fin K // φ (Sum.inl false) = k ∧ φ (Sum.inl true) = k'} ≃
      {φ₁ : V₁ → Fin K // φ₁ u₁ = k ∧ φ₁ v₁ = k'} ×
        {φ₂ : V₂ → Fin K // φ₂ u₂ = k ∧ φ₂ v₂ = k'} :=
    { toFun := fun φ ↦
        (⟨fun x ↦ φ.1 (biGlueInL u₁ v₁ u₂ v₂ x),
          by simp [biGlueInL, huv₁.symm, φ.2.1, φ.2.2]⟩,
         ⟨fun y ↦ φ.1 (biGlueInR u₁ v₁ u₂ v₂ y),
          by simp [biGlueInR, huv₂.symm, φ.2.1, φ.2.2]⟩)
      invFun := fun p ↦ ⟨fun z ↦ match z with
          | Sum.inl false => k
          | Sum.inl true => k'
          | Sum.inr (Sum.inl a) => p.1.1 a.1
          | Sum.inr (Sum.inr c) => p.2.1 c.1, ⟨rfl, rfl⟩⟩
      left_inv := fun φ ↦ Subtype.ext (funext fun z ↦ by
        rcases z with (b | a | c)
        · cases b <;> [exact φ.2.1.symm; exact φ.2.2.symm]
        · simp [biGlueInL, a.2.1, a.2.2]
        · simp [biGlueInR, c.2.1, c.2.2])
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (funext fun x ↦ by
          by_cases hxu : x = u₁ <;> by_cases hxv : x = v₁
          · exact absurd (hxu.symm.trans hxv) huv₁
          · simp [biGlueInL, hxu, p.1.2.1]
          · simp [biGlueInL, hxv, huv₁.symm, p.1.2.2]
          · simp [biGlueInL, hxu, hxv]))
        (Subtype.ext (funext fun y ↦ by
          by_cases hyu : y = u₂ <;> by_cases hyv : y = v₂
          · exact absurd (hyu.symm.trans hyv) huv₂
          · simp [biGlueInR, hyu, p.2.2.1]
          · simp [biGlueInR, hyv, huv₂.symm, p.2.2.2]
          · simp [biGlueInR, hyu, hyv])) }
  rw [Fintype.sum_equiv eAssign _ (fun p ↦
    ((∏ i ∈ (Finset.univ.erase u₁).erase v₁, π (p.1.1 i)) *
        ∏ c ∈ g₁.edgeFinset, sym2EdgeWeight B hB p.1.1 c) *
      ((∏ j ∈ (Finset.univ.erase u₂).erase v₂, π (p.2.1 j)) *
        ∏ d ∈ g₂.edgeFinset, sym2EdgeWeight B hB p.2.1 d))]
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
  · intro φ
    have hV : (∏ i ∈ (Finset.univ.erase (Sum.inl false : Vglue)).erase (Sum.inl true),
        π (φ.1 i)) =
        (∏ i ∈ (Finset.univ.erase u₁).erase v₁, π ((eAssign φ).1.1 i)) *
          ∏ j ∈ (Finset.univ.erase u₂).erase v₂, π ((eAssign φ).2.1 j) := by
      have herase :
          (Finset.univ.erase (Sum.inl false : Vglue)).erase (Sum.inl true) =
            Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext z; rcases z with (b | y) <;> [cases b <;> simp; simp]
      rw [herase, Finset.prod_map]
      change (∏ x : {i : V₁ // i ≠ u₁ ∧ i ≠ v₁} ⊕ {j : V₂ // j ≠ u₂ ∧ j ≠ v₂},
          π (φ.1 (Sum.inr x))) = _
      rw [Fintype.prod_sum_type]
      congr 1
      · rw [Finset.prod_subtype ((Finset.univ.erase u₁).erase v₁)
          (p := fun i : V₁ ↦ i ≠ u₁ ∧ i ≠ v₁) (fun _ ↦ by simp [and_comm])
          (fun x ↦ π ((eAssign φ).1.1 x))]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp [eAssign, biGlueInL, a.2.1, a.2.2]
      · rw [Finset.prod_subtype ((Finset.univ.erase u₂).erase v₂)
          (p := fun j : V₂ ↦ j ≠ u₂ ∧ j ≠ v₂) (fun _ ↦ by simp [and_comm])
          (fun y ↦ π ((eAssign φ).2.1 y))]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        simp [eAssign, biGlueInR, c.2.1, c.2.2]
    let fL : Sym2 V₁ ↪ Sym2 Vglue :=
      ⟨Sym2.map (biGlueInL u₁ v₁ u₂ v₂), fun e₁ e₂ h ↦ by
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        change s(biGlueInL u₁ v₁ u₂ v₂ a₁, biGlueInL u₁ v₁ u₂ v₂ b₁) =
          s(biGlueInL u₁ v₁ u₂ v₂ a₂, biGlueInL u₁ v₁ u₂ v₂ b₂) at h
        rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [biGlueInL_injective u₁ v₁ u₂ v₂ h₁, biGlueInL_injective u₁ v₁ u₂ v₂ h₂]
        · rw [biGlueInL_injective u₁ v₁ u₂ v₂ h₁, biGlueInL_injective u₁ v₁ u₂ v₂ h₂,
            Sym2.eq_swap]⟩
    let fR : Sym2 V₂ ↪ Sym2 Vglue :=
      ⟨Sym2.map (biGlueInR u₁ v₁ u₂ v₂), fun e₁ e₂ h ↦ by
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        change s(biGlueInR u₁ v₁ u₂ v₂ a₁, biGlueInR u₁ v₁ u₂ v₂ b₁) =
          s(biGlueInR u₁ v₁ u₂ v₂ a₂, biGlueInR u₁ v₁ u₂ v₂ b₂) at h
        rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [biGlueInR_injective u₁ v₁ u₂ v₂ h₁, biGlueInR_injective u₁ v₁ u₂ v₂ h₂]
        · rw [biGlueInR_injective u₁ v₁ u₂ v₂ h₁, biGlueInR_injective u₁ v₁ u₂ v₂ h₂,
            Sym2.eq_swap]⟩
    have hEs : (glueBirooted g₁ u₁ v₁ g₂ u₂ v₂).edgeFinset =
        g₁.edgeFinset.map fL ∪ g₂.edgeFinset.map fR := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
          Finset.mem_map, fL, fR]
        rw [glueBirooted_adj_eq, glueBirootedAdj]
        constructor
        · rintro (h₁ | h₂)
          · cases hx : biProjL u₁ v₁ x with
            | none => simp [hx] at h₁
            | some a =>
              cases hy : biProjL u₁ v₁ y with
              | none => simp [hx, hy] at h₁
              | some b =>
                simp only [hx, hy] at h₁
                rw [biProjL_eq_some_iff huv₁ u₂ v₂] at hx hy
                left
                refine ⟨s(a, b), h₁, ?_⟩
                change s(biGlueInL u₁ v₁ u₂ v₂ a, biGlueInL u₁ v₁ u₂ v₂ b) = s(x, y)
                rw [hx, hy]
          · cases hx : biProjR u₂ v₂ x with
            | none => simp [hx] at h₂
            | some c =>
              cases hy : biProjR u₂ v₂ y with
              | none => simp [hx, hy] at h₂
              | some d =>
                simp only [hx, hy] at h₂
                rw [biProjR_eq_some_iff u₁ v₁ huv₂] at hx hy
                right
                refine ⟨s(c, d), h₂, ?_⟩
                change s(biGlueInR u₁ v₁ u₂ v₂ c, biGlueInR u₁ v₁ u₂ v₂ d) = s(x, y)
                rw [hx, hy]
        · rintro (⟨c, hc, hce⟩ | ⟨d, hd, hde⟩)
          · induction c using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeSet] at hc
              change s(biGlueInL u₁ v₁ u₂ v₂ a, biGlueInL u₁ v₁ u₂ v₂ b) = s(x, y) at hce
              left
              rcases Sym2.eq_iff.mp hce with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [← biProjL_eq_some_iff huv₁ u₂ v₂ x a] at ha
                rw [← biProjL_eq_some_iff huv₁ u₂ v₂ y b] at hb
                simp [ha, hb, hc]
              · rw [← biProjL_eq_some_iff huv₁ u₂ v₂ y a] at ha
                rw [← biProjL_eq_some_iff huv₁ u₂ v₂ x b] at hb
                simp [ha, hb, (g₁.adj_comm _ _).mp hc]
          · induction d using Sym2.ind with
            | _ c d =>
              rw [SimpleGraph.mem_edgeSet] at hd
              change s(biGlueInR u₁ v₁ u₂ v₂ c, biGlueInR u₁ v₁ u₂ v₂ d) = s(x, y) at hde
              right
              rcases Sym2.eq_iff.mp hde with ⟨hc, hd'⟩ | ⟨hc, hd'⟩
              · rw [← biProjR_eq_some_iff u₁ v₁ huv₂ x c] at hc
                rw [← biProjR_eq_some_iff u₁ v₁ huv₂ y d] at hd'
                simp [hc, hd', hd]
              · rw [← biProjR_eq_some_iff u₁ v₁ huv₂ y c] at hc
                rw [← biProjR_eq_some_iff u₁ v₁ huv₂ x d] at hd'
                simp [hc, hd', (g₂.adj_comm _ _).mp hd]
    have hDisj : Disjoint (g₁.edgeFinset.map fL) (g₂.edgeFinset.map fR) := by
      have hLR : ∀ x y, biGlueInL u₁ v₁ u₂ v₂ x = biGlueInR u₁ v₁ u₂ v₂ y →
          (x = u₁ ∧ y = u₂) ∨ (x = v₁ ∧ y = v₂) := by
        intro x y h
        by_cases hxu : x = u₁
        · by_cases hyu : y = u₂
          · exact Or.inl ⟨hxu, hyu⟩
          · by_cases hyv : y = v₂
            · simp [biGlueInL, biGlueInR, hxu, hyv, huv₂.symm] at h
            · simp [biGlueInL, biGlueInR, hxu, hyu, hyv] at h
        · by_cases hxv : x = v₁
          · by_cases hyu : y = u₂
            · simp [biGlueInL, biGlueInR, hxv, huv₁.symm, hyu] at h
            · by_cases hyv : y = v₂
              · exact Or.inr ⟨hxv, hyv⟩
              · simp [biGlueInL, biGlueInR, hxv, huv₁.symm, hyu, hyv] at h
          · by_cases hyu : y = u₂
            · simp [biGlueInL, biGlueInR, hxu, hxv, hyu] at h
            · by_cases hyv : y = v₂
              · simp [biGlueInL, biGlueInR, hxu, hxv, hyv, huv₂.symm] at h
              · simp [biGlueInL, biGlueInR, hxu, hxv, hyu, hyv] at h
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_map.mp h1 with ⟨c, hc, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨d, hd, hcd⟩
      induction c using Sym2.ind with
      | _ a₁ b₁ =>
        induction d using Sym2.ind with
        | _ a₂ b₂ =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hc hd
          change s(biGlueInR u₁ v₁ u₂ v₂ a₂, biGlueInR u₁ v₁ u₂ v₂ b₂) =
            s(biGlueInL u₁ v₁ u₂ v₂ a₁, biGlueInL u₁ v₁ u₂ v₂ b₁) at hcd
          rcases Sym2.eq_iff.mp hcd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · rcases hLR _ _ h₁.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hLR _ _ h₂.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact g₁.ne_of_adj hc (by subst ha; rfl)
            · subst ha hb; exact hnoDouble ⟨hc, hd⟩
            · subst ha hb; exact hnoDouble ⟨(g₁.adj_comm _ _).mp hc, (g₂.adj_comm _ _).mp hd⟩
            · exact g₁.ne_of_adj hc (by subst ha; rfl)
          · rcases hLR _ _ h₁.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hLR _ _ h₂.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact g₁.ne_of_adj hc (by subst ha; rfl)
            · subst ha hb; exact hnoDouble ⟨(g₁.adj_comm _ _).mp hc, hd⟩
            · subst ha hb; exact hnoDouble ⟨hc, (g₂.adj_comm _ _).mp hd⟩
            · exact g₁.ne_of_adj hc (by subst ha; rfl)
    have hE : (∏ e ∈ (glueBirooted g₁ u₁ v₁ g₂ u₂ v₂).edgeFinset, sym2EdgeWeight B hB φ.1 e) =
        (∏ c ∈ g₁.edgeFinset, sym2EdgeWeight B hB (eAssign φ).1.1 c) *
          ∏ d ∈ g₂.edgeFinset, sym2EdgeWeight B hB (eAssign φ).2.1 d := by
      rw [hEs, Finset.prod_union hDisj, Finset.prod_map, Finset.prod_map]
      change (∏ c ∈ g₁.edgeFinset,
            sym2EdgeWeight B hB φ.1 (Sym2.map (biGlueInL u₁ v₁ u₂ v₂) c)) *
          (∏ d ∈ g₂.edgeFinset,
            sym2EdgeWeight B hB φ.1 (Sym2.map (biGlueInR u₁ v₁ u₂ v₂) d)) = _
      simp only [sym2EdgeWeight_map]
      rfl
    rw [hV, hE]
    ring

end Birooted

end Papers.arxiv_2402_00188
