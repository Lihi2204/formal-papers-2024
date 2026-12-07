module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v2), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13381.MatVec

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tree Semi-Separable Sparse Lifted Linear Systems, Determinants, and Zero Fill-In

Formalizes Section 6.2 of Govindarajan and Chandrasekaran, *Tree semi-separable matrices: a
simultaneous generalization of sequentially and hierarchically semi-separable representations*
(`arXiv:2402.13381v2`), under standard Lean axioms: the node-grouped sparse lifted linear system
$\Xi \boldsymbol{\theta} = \boldsymbol{\beta}$, solution-set bijection, determinant and
invertibility equivalences, the adjacency-graph sparsity counterexample and unit-Hankel repair,
perfect-elimination zero fill-in, and concrete `[Nontrivial]` rational witnesses on
`SimpleGraph.pathGraph 3`.

## Main declarations

- **Sparse lifted system, determinant, errata repair, and zero fill-in**:
  `LiftedRow`, `LiftedCol`, `TSSGenerator.liftedAdjBlock`, `TSSGenerator.liftedMatrix`,
  `liftedRhs`, `TSSGenerator.liftVec`, `unliftVec`,
  `TSSGenerator.liftedMatrix_mulVec_eq_liftedRhs_iff`, `TSSGenerator.liftedSolutionEquiv`,
  `TSSGenerator.det_liftedMatrix`, `TSSGenerator.isUnit_liftedMatrix_iff`,
  `TSSGenerator.sigmaBlock_liftedMatrix_eq_zero_of_not_adj`,
  `TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff`,
  `TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff_adj`,
  `exists_tssGenerator_liftedMatrix_adj_block_eq_zero`,
  `schurStep_sigmaBlock_eq_zero_of_isPerfectElimination`,
  `mul_sigmaBlock_eq_zero_of_isAcyclic_isPerfectElimination`,
  `TSSGenerator.liftedMatrix_schurStep_eq_zero_of_isPerfectElimination`,
  `TSSGenerator.liftedMatrix_schurUpdate_eq_zero_of_isTree`,
  `pathGraphThreeDenseWitness_linearSystems_spec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v2`):
`\label{sec:linsys}`, and `main.tex` lines 1088–1097.

## Formalization Notes

Adjacency-graph biconditional (`main.tex` line 1096, `arXiv:2402.13381v2`): `main.tex:1096`
remarks that $\Xi\{i, j\} \ne 0 \iff (i, j) \in \mathbb{E}$. Simple graphs satisfy $(i, i)
\notin \mathbb{E}$ while $\Xi\{i, i\}$ contains identity state blocks and $\mathrm{D}^i$; even
for $i \ne j$, vanishing $\mathrm{Inp}$ and $\mathrm{Trans}$ operators on $(i, j) \in \mathbb{E}$
realize $\mathrm{T} = I$ with $\Xi\{j, i\} = 0$
(`exists_tssGenerator_liftedMatrix_adj_block_eq_zero`). We prove unconditional non-edge vanishing
(`TSSGenerator.sigmaBlock_liftedMatrix_eq_zero_of_not_adj`), exact characterization
(`TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff`), and the repaired `iff` when all unit Hankel
blocks $\mathrm{H}_d$ of $\mathrm{T}$ are nonzero
(`TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff_adj`).
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

/-! ## Section 4. Sparse Lifted Linear System, Determinant, Errata Repair, and Zero Fill-In -/

/-- Node-local row index type `m j ⊕ (Σ d : {d : G.Dart // d.snd = j}, σ d.1)` at vertex `j`. -/
abbrev LiftedRow {V : Type*} (G : SimpleGraph V) (m : V → Type*) (σ : G.Dart → Type*)
    (j : V) : Type _ := m j ⊕ (Σ d : {d : G.Dart // d.snd = j}, σ d.1)

/-- Node-local column index type `n j ⊕ (Σ d : {d : G.Dart // d.snd = j}, σ d.1)` at vertex `j`. -/
abbrev LiftedCol {V : Type*} (G : SimpleGraph V) (n : V → Type*) (σ : G.Dart → Type*)
    (j : V) : Type _ := n j ⊕ (Σ d : {d : G.Dart // d.snd = j}, σ d.1)

section LiftedVectors

variable {V R : Type*} {G : SimpleGraph V} {m n : V → Type*} {σ : G.Dart → Type*}

/-- Right-hand side vector $\boldsymbol{\beta}$ of the lifted sparse linear system. -/
def liftedRhs [Zero R] (b : (Σ j : V, m j) → R) : (Σ j : V, LiftedRow G m σ j) → R
  | ⟨j, Sum.inl r⟩ => b ⟨j, r⟩ | ⟨_, Sum.inr _⟩ => 0
theorem liftedRhs_def [Zero R] (b : (Σ j : V, m j) → R) :
    (liftedRhs b : (Σ j : V, LiftedRow G m σ j) → R) = fun
      | ⟨j, Sum.inl r⟩ => b ⟨j, r⟩ | ⟨_, Sum.inr _⟩ => 0 := rfl
@[simp, grind =] theorem liftedRhs_inl [Zero R] (b : (Σ j : V, m j) → R) (j : V) (r : m j) :
    (liftedRhs b : (Σ j : V, LiftedRow G m σ j) → R) ⟨j, Sum.inl r⟩ = b ⟨j, r⟩ := rfl
@[simp, grind =] theorem liftedRhs_inr [Zero R] (b : (Σ j : V, m j) → R) (j : V)
    (q : Σ d : {d : G.Dart // d.snd = j}, σ d.1) :
    (liftedRhs b : (Σ j : V, LiftedRow G m σ j) → R) ⟨j, Sum.inr q⟩ = 0 := rfl

/-- Project a lifted unknown vector $\boldsymbol{\theta}$ onto its node components `x`. -/
def unliftVec (θ : (Σ j : V, LiftedCol G n σ j) → R) : (Σ j : V, n j) → R :=
  fun ⟨j, c⟩ ↦ θ ⟨j, Sum.inl c⟩
theorem unliftVec_def (θ : (Σ j : V, LiftedCol G n σ j) → R) :
    unliftVec θ = fun ⟨j, c⟩ ↦ θ ⟨j, Sum.inl c⟩ := rfl
@[simp, grind =] theorem unliftVec_apply (θ : (Σ j : V, LiftedCol G n σ j) → R) (j : V) (c : n j) :
    unliftVec θ ⟨j, c⟩ = θ ⟨j, Sum.inl c⟩ := rfl

/-- Lift a node vector `x` to $\boldsymbol{\theta} = (x_j, (h_d)_{d.\mathrm{snd} = j})$ via
`S.stateVec hG x`. -/
noncomputable def TSSGenerator.liftVec [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) : (Σ j : V, LiftedCol G n σ j) → R
  | ⟨j, Sum.inl c⟩ => x ⟨j, c⟩ | ⟨_, Sum.inr ⟨d, a⟩⟩ => S.stateVec hG x d.1 a
theorem TSSGenerator.liftVec_def [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) : S.liftVec hG x = fun
      | ⟨j, Sum.inl c⟩ => x ⟨j, c⟩ | ⟨_, Sum.inr ⟨d, a⟩⟩ => S.stateVec hG x d.1 a := rfl
@[simp, grind =] theorem TSSGenerator.liftVec_inl [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) (j : V) (c : n j) : S.liftVec hG x ⟨j, Sum.inl c⟩ = x ⟨j, c⟩ := rfl
@[simp, grind =] theorem TSSGenerator.liftVec_inr [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) (j : V) (d : {d : G.Dart // d.snd = j}) (a : σ d.1) :
    S.liftVec hG x ⟨j, Sum.inr ⟨d, a⟩⟩ = S.stateVec hG x d.1 a := rfl
@[simp, grind =] theorem unliftVec_liftVec [Fintype V] [Semiring R] [∀ j, Fintype (n j)]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (x : (Σ j : V, n j) → R) : unliftVec (S.liftVec hG x) = x := by ext ⟨j, c⟩; rfl

end LiftedVectors

section LiftedMatrixAndSystem

variable {V R : Type*} {G : SimpleGraph V} {m n : V → Type*} {σ : G.Dart → Type*}

/-- Off-diagonal block $\Xi\{j, i\}$ of `S.liftedMatrix` along an edge `hadj : G.Adj i j`. -/
noncomputable def TSSGenerator.liftedAdjBlock [Ring R] (S : TSSGenerator G m n σ R)
    {j i : V} (hadj : G.Adj i j) : Matrix (LiftedRow G m σ j) (LiftedCol G n σ i) R := by
  classical
  let d₀ : {d : G.Dart // d.snd = j} := ⟨⟨(i, j), hadj⟩, rfl⟩
  exact of fun row col ↦ match row, col with
    | Sum.inl _, _ => 0
    | Sum.inr ⟨d_row, a⟩, Sum.inl c =>
      if hd : d_row = d₀ then -(S.inp ⟨(i, j), hadj⟩ (congrArg (fun x ↦ σ x.1) hd ▸ a) c) else 0
    | Sum.inr ⟨d_row, a⟩, Sum.inr ⟨d_in, b⟩ =>
      if hd : d_row = d₀ then
        if d_in.1 ≠ ⟨(j, i), hadj.symm⟩ then
          -(S.trans ⟨(i, j), hadj⟩ d_in.1 d_in.2 (congrArg (fun x ↦ σ x.1) hd ▸ a) b)
        else 0
      else 0
theorem TSSGenerator.liftedAdjBlock_def [Ring R] (S : TSSGenerator G m n σ R)
    {j i : V} (hadj : G.Adj i j) : S.liftedAdjBlock hadj = by
      classical
      let d₀ : {d : G.Dart // d.snd = j} := ⟨⟨(i, j), hadj⟩, rfl⟩
      exact of fun row col ↦ match row, col with
        | Sum.inl _, _ => 0
        | Sum.inr ⟨d_row, a⟩, Sum.inl c =>
          if hd : d_row = d₀ then -(S.inp ⟨(i, j), hadj⟩ (congrArg (fun x ↦ σ x.1) hd ▸ a) c)
          else 0
        | Sum.inr ⟨d_row, a⟩, Sum.inr ⟨d_in, b⟩ =>
          if hd : d_row = d₀ then
            if d_in.1 ≠ ⟨(j, i), hadj.symm⟩ then
              -(S.trans ⟨(i, j), hadj⟩ d_in.1 d_in.2 (congrArg (fun x ↦ σ x.1) hd ▸ a) b)
            else 0
          else 0 := rfl

/-- Sparse node-grouped lifted matrix $\Xi$ associated to a TSS generator `S`. -/
noncomputable def TSSGenerator.liftedMatrix [Ring R] (S : TSSGenerator G m n σ R) :
    Matrix (Σ j : V, LiftedRow G m σ j) (Σ i : V, LiftedCol G n σ i) R := by
  classical
  exact ofSigmaBlocks fun j i ↦
    if hji : j = i then hji ▸ of fun row col ↦ match row, col with
      | Sum.inl r, Sum.inl c => S.diag j r c | Sum.inl r, Sum.inr ⟨d, b⟩ => (d.2 ▸ S.out d.1) r b
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr ⟨d₁, a⟩, Sum.inr ⟨d₂, b⟩ => if hd : d₁ = d₂ then if hd ▸ a = b then 1 else 0 else 0
    else if hadj : G.Adj i j then S.liftedAdjBlock hadj else 0
theorem TSSGenerator.liftedMatrix_def [Ring R] (S : TSSGenerator G m n σ R) :
    S.liftedMatrix = by
      classical
      exact ofSigmaBlocks fun j i ↦
        if hji : j = i then hji ▸ of fun row col ↦ match row, col with
          | Sum.inl r, Sum.inl c => S.diag j r c
          | Sum.inl r, Sum.inr ⟨d, b⟩ => (d.2 ▸ S.out d.1) r b | Sum.inr _, Sum.inl _ => 0
          | Sum.inr ⟨d₁, a⟩, Sum.inr ⟨d₂, b⟩ =>
            if hd : d₁ = d₂ then if hd ▸ a = b then 1 else 0 else 0
        else if hadj : G.Adj i j then S.liftedAdjBlock hadj else 0 := rfl

/-- Diagonal block formula for `sigmaBlock S.liftedMatrix j j` as a `2 × 2` block matrix. -/
theorem TSSGenerator.sigmaBlock_liftedMatrix_self [DecidableEq V] [Ring R]
    [∀ d, DecidableEq (σ d)] (S : TSSGenerator G m n σ R) (j : V) :
    sigmaBlock S.liftedMatrix j j =
      Matrix.fromBlocks (S.diag j) (of fun r (q : Σ d : {d : G.Dart // d.snd = j}, σ d.1) ↦
        (q.1.2 ▸ S.out q.1.1) r q.2) 0 1 := by
  classical
  rw [S.liftedMatrix_def, sigmaBlock_ofSigmaBlocks]; simp only [↓reduceDIte]
  ext (r | ⟨d₁, a⟩) (c | ⟨d₂, b⟩) <;> try rfl
  simp only [of_apply, fromBlocks_apply₂₂, Matrix.one_apply]
  by_cases hd : d₁ = d₂
  · subst hd; by_cases hab : a = b <;> simp [hab]
  · simp [hd]

/-- Unconditional off-diagonal graph block-sparsity of `S.liftedMatrix`: if `j ≠ i` and
`¬ G.Adj j i`, then `sigmaBlock S.liftedMatrix j i = 0`. -/
theorem TSSGenerator.sigmaBlock_liftedMatrix_eq_zero_of_not_adj [Ring R]
    (S : TSSGenerator G m n σ R) {j i : V} (hne : j ≠ i) (hnadj : ¬ G.Adj j i) :
    sigmaBlock S.liftedMatrix j i = 0 := by
  classical
  have hnadj' : ¬ G.Adj i j := fun h ↦ hnadj h.symm
  rw [S.liftedMatrix_def, sigmaBlock_ofSigmaBlocks]; simp [hne, hnadj']

/-- Off-diagonal block formula for `sigmaBlock S.liftedMatrix j i` along an edge `hadj : G.Adj i j`.
-/
@[simp, grind =] theorem TSSGenerator.sigmaBlock_liftedMatrix_of_adj [Ring R]
    (S : TSSGenerator G m n σ R) {j i : V} (hadj : G.Adj i j) :
    sigmaBlock S.liftedMatrix j i = S.liftedAdjBlock hadj := by
  classical
  rw [S.liftedMatrix_def, sigmaBlock_ofSigmaBlocks]; simp [hadj.ne', hadj]

section LiftedEquivalence

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R]
  [∀ j, Fintype (n j)] [∀ d, Fintype (σ d)]

private lemma liftedMatrix_mulVec_inl (S : TSSGenerator G m n σ R)
    (θ : (Σ k : V, LiftedCol G n σ k) → R) (j : V) (r : m j) :
    (S.liftedMatrix *ᵥ θ) ⟨j, Sum.inl r⟩ =
      S.outputVec (fun d a ↦ θ ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩) (unliftVec θ) j r := by
  classical
  rw [mulVec_sigma_eq_sum_sigmaBlock, Finset.sum_apply, Fintype.sum_eq_single j]
  · rw [S.liftedMatrix_def, sigmaBlock_ofSigmaBlocks, S.outputVec_apply]
    simp only [↓reduceDIte, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, Fintype.sum_sigma,
      unliftVec_apply]; rw [add_comm]
    refine congrArg (· + ∑ c : n j, S.diag j r c * θ ⟨j, Sum.inl c⟩)
      (Finset.sum_congr rfl fun d _ ↦ ?_)
    rcases d with ⟨d, rfl⟩; rfl
  · intro i hij; by_cases hadj : G.Adj i j
    · rw [S.sigmaBlock_liftedMatrix_of_adj hadj, S.liftedAdjBlock_def]; simp [mulVec, dotProduct]
    · rw [S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj hij.symm (fun h ↦ hadj h.symm), zero_mulVec]
      rfl

private lemma sum_incoming_dart_eq {α : Type*} [AddCommMonoid α] (d : G.Dart)
    (F : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm} → α) :
    (∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm}, F d') =
      ∑ d' : {d' : G.Dart // d'.snd = d.fst},
        if hne : d'.1 ≠ d.symm then F ⟨d'.1, d'.2, hne⟩ else 0 := by
  symm; rw [← Finset.sum_filter_of_ne
    (p := fun d' : {d' : G.Dart // d'.snd = d.fst} ↦ d'.1 ≠ d.symm)
    fun _ _ h0 ↦ by_contra fun hne ↦ h0 (by simp [hne])]
  refine Finset.sum_bij (fun x hx ↦ ⟨x.1, x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun d' _ ↦ ⟨⟨d'.1, d'.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d'.2.2⟩,
      Subtype.ext rfl⟩) fun x hx ↦ ?_
  have hne := (Finset.mem_filter.mp hx).2; simp [hne]

private lemma liftedMatrix_mulVec_inr (S : TSSGenerator G m n σ R)
    (θ : (Σ k : V, LiftedCol G n σ k) → R) (d : G.Dart) (a : σ d) :
    let h : ∀ d' : G.Dart, σ d' → R := fun d' a' ↦ θ ⟨d'.snd, Sum.inr ⟨⟨d', rfl⟩, a'⟩⟩
    (S.liftedMatrix *ᵥ θ) ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩ =
      h d a - ((∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
        S.trans d d'.1 d'.2.1 *ᵥ h d'.1) + S.inp d *ᵥ fun c ↦ unliftVec θ ⟨d.fst, c⟩) a := by
  classical
  intro h; rw [mulVec_sigma_eq_sum_sigmaBlock, Finset.sum_apply]
  let g : V → R :=
    fun k ↦ (sigmaBlock S.liftedMatrix d.snd k *ᵥ fun col ↦ θ ⟨k, col⟩) (Sum.inr ⟨⟨d, rfl⟩, a⟩)
  have hsum : ∑ k : V, g k = g d.snd + g d.fst := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ d.snd),
      ← Finset.add_sum_erase (Finset.univ.erase d.snd) g
        (Finset.mem_erase.mpr ⟨d.fst_ne_snd, Finset.mem_univ _⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase d.snd).erase d.fst, g k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_fst : k ≠ d.fst := (Finset.mem_erase.mp hk).1
        have hk_snd : d.snd ≠ k := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        dsimp only [g]; by_cases hadj : G.Adj k d.snd
        · rw [S.sigmaBlock_liftedMatrix_of_adj hadj, S.liftedAdjBlock_def]
          have hne_d : (⟨d, rfl⟩ : {x : G.Dart // x.snd = d.snd}) ≠ ⟨⟨(k, d.snd), hadj⟩, rfl⟩ :=
            fun heq ↦ hk_fst.symm (congrArg (fun z : {x : G.Dart // _} ↦ z.1.fst) heq)
          simp [mulVec, dotProduct, hne_d]
        · rw [S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj hk_snd (fun h' ↦ hadj h'.symm),
            zero_mulVec]; rfl
    rw [hrest, add_zero]
  change ∑ k : V, g k = _; rw [hsum]
  have hself : g d.snd = h d a := by
    dsimp only [g]; rw [S.liftedMatrix_def, sigmaBlock_ofSigmaBlocks]
    simp only [↓reduceDIte, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, zero_add, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single ⟨d, rfl⟩ fun d₂ hd₂ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Ne.symm hd₂]]
    simp only [↓reduceDIte]; rw [Fintype.sum_eq_single a fun _ hb ↦ by simp [Ne.symm hb]]; simp [h]
  have hfst : g d.fst = -((∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
      S.trans d d'.1 d'.2.1 *ᵥ h d'.1) + S.inp d *ᵥ fun c ↦ unliftVec θ ⟨d.fst, c⟩) a := by
    dsimp only [g]; rw [S.sigmaBlock_liftedMatrix_of_adj d.adj, S.liftedAdjBlock_def]
    rcases d with ⟨⟨i, j⟩, hadj⟩; let d₀ : G.Dart := ⟨(i, j), hadj⟩
    have hsym_eq : (⟨(j, i), hadj.symm⟩ : G.Dart) = d₀.symm := rfl
    simp only [mulVec, dotProduct, of_apply, ↓reduceDIte, Fintype.sum_sum_type, Fintype.sum_sigma,
      neg_mul, Finset.sum_neg_distrib, Pi.add_apply, Finset.sum_apply, unliftVec_apply, hsym_eq]
    have htr_sum : (∑ x : {x : G.Dart // x.snd = i}, ∑ b : σ x.1,
        (if x.1 ≠ d₀.symm then -S.trans d₀ x.1 x.2 a b else 0) * θ ⟨i, Sum.inr ⟨x, b⟩⟩) =
        -(∑ d' : {d' : G.Dart // d'.snd = d₀.fst ∧ d' ≠ d₀.symm},
          ∑ b : σ d'.1, S.trans d₀ d'.1 d'.2.1 a b * h d'.1 b) := by
      rw [sum_incoming_dart_eq d₀ (fun d' ↦ ∑ b : σ d'.1, S.trans d₀ d'.1 d'.2.1 a b * h d'.1 b),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; rcases x with ⟨x, rfl⟩
      by_cases hne : x ≠ d₀.symm <;> simp [hne, h, neg_mul, Finset.sum_neg_distrib]
    rw [htr_sum, ← neg_add, add_comm]
  rw [hself, hfst, sub_eq_add_neg]

/-- **Sparse Lifted Linear System Equivalence**: on a finite tree `(G, hG)`,
`S.liftedMatrix *ᵥ θ = liftedRhs b` holds iff `θ = S.liftVec hG (unliftVec θ)` and
`S.toMatrix hG *ᵥ unliftVec θ = b`. -/
theorem TSSGenerator.liftedMatrix_mulVec_eq_liftedRhs_iff (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (b : (Σ j : V, m j) → R) {θ : (Σ k : V, LiftedCol G n σ k) → R} :
    S.liftedMatrix *ᵥ θ = liftedRhs b ↔
      θ = S.liftVec hG (unliftVec θ) ∧ S.toMatrix hG *ᵥ unliftVec θ = b := by
  let h : ∀ d : G.Dart, σ d → R := fun d a ↦ θ ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩
  refine ⟨fun hsys ↦ ?_, fun ⟨hθ, hx⟩ ↦ ?_⟩
  · have hstate : S.SatisfiesStateEq (unliftVec θ) h := by
      rw [satisfiesStateEq_iff]; intro d; ext a
      have hrow := congrFun hsys ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩
      rw [liftedMatrix_mulVec_inr, liftedRhs_inr, sub_eq_zero] at hrow; exact hrow
    have hh_eq : h = S.stateVec hG (unliftVec θ) := S.eq_stateVec_of_satisfiesStateEq hG hstate
    refine ⟨?_, ?_⟩
    · ext ⟨j, col⟩; rcases col with c | ⟨⟨d, rfl⟩, a⟩
      · rfl
      · exact congrFun (congrFun hh_eq d) a
    · ext ⟨j, r⟩; have hout := congrFun hsys ⟨j, Sum.inl r⟩
      rw [liftedMatrix_mulVec_inl, liftedRhs_inl] at hout
      change S.outputVec h (unliftVec θ) j r = b ⟨j, r⟩ at hout
      rwa [hh_eq, S.outputVec_stateVec_eq_mulVec hG (unliftVec θ) j r] at hout
  · have hh_eq : h = S.stateVec hG (unliftVec θ) := by
      funext d a; simpa [h] using congrFun hθ ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩
    ext ⟨j, row⟩; rcases row with r | ⟨⟨d, rfl⟩, a⟩
    · rw [liftedMatrix_mulVec_inl, liftedRhs_inl]
      change S.outputVec h (unliftVec θ) j r = b ⟨j, r⟩
      rw [hh_eq, S.outputVec_stateVec_eq_mulVec hG (unliftVec θ) j r, hx]
    · rw [liftedMatrix_mulVec_inr, liftedRhs_inr]
      change h d a - ((∑ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
        S.trans d d'.1 d'.2.1 *ᵥ h d'.1) + S.inp d *ᵥ fun c ↦ unliftVec θ ⟨d.fst, c⟩) a = 0
      rw [hh_eq, sub_eq_zero]
      exact congrFun (satisfiesStateEq_iff.mp (S.satisfiesStateEq_stateVec hG (unliftVec θ)) d) a

/-- Explicit equivalence between the solution set of `S.liftedMatrix *ᵥ θ = liftedRhs b` and the
solution set of `S.toMatrix hG *ᵥ x = b`. -/
noncomputable def TSSGenerator.liftedSolutionEquiv (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (b : (Σ j : V, m j) → R) :
    {θ // S.liftedMatrix *ᵥ θ = liftedRhs b} ≃ {x // S.toMatrix hG *ᵥ x = b} where
  toFun θ := ⟨unliftVec θ.1, ((S.liftedMatrix_mulVec_eq_liftedRhs_iff hG b).mp θ.2).2⟩
  invFun x := ⟨S.liftVec hG x.1, (S.liftedMatrix_mulVec_eq_liftedRhs_iff hG b).mpr
    ⟨by rw [unliftVec_liftVec], by rw [unliftVec_liftVec]; exact x.2⟩⟩
  left_inv θ := Subtype.ext ((S.liftedMatrix_mulVec_eq_liftedRhs_iff hG b).mp θ.2).1.symm
  right_inv x := Subtype.ext (unliftVec_liftVec S hG x.1)
@[simp, grind =] theorem TSSGenerator.liftedSolutionEquiv_apply (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (b : (Σ j : V, m j) → R) (θ : {θ // S.liftedMatrix *ᵥ θ = liftedRhs b}) :
    (S.liftedSolutionEquiv hG b θ).1 = unliftVec θ.1 := rfl
@[simp, grind =] theorem TSSGenerator.liftedSolutionEquiv_symm_apply (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (b : (Σ j : V, m j) → R) (x : {x // S.toMatrix hG *ᵥ x = b}) :
    ((S.liftedSolutionEquiv hG b).symm x).1 = S.liftVec hG x.1 := rfl

end LiftedEquivalence

section LiftedDeterminant

private def liftedSplitEquiv :
    (Σ j : V, LiftedCol G n σ j) ≃ (Σ j : V, n j) ⊕ (Σ d : G.Dart, σ d) where
  toFun | ⟨j, Sum.inl c⟩ => Sum.inl ⟨j, c⟩ | ⟨_, Sum.inr ⟨d, a⟩⟩ => Sum.inr ⟨d.1, a⟩
  invFun | Sum.inl ⟨j, c⟩ => ⟨j, Sum.inl c⟩ | Sum.inr ⟨d, a⟩ => ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩
  left_inv | ⟨_, Sum.inl _⟩ => rfl | ⟨_, Sum.inr ⟨⟨_, rfl⟩, _⟩⟩ => rfl
  right_inv | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl

private def stateTransMatrix [DecidableEq V] [Zero R] (S : TSSGenerator G n n σ R) :
    Matrix (Σ d : G.Dart, σ d) (Σ d' : G.Dart, σ d') R :=
  ofSigmaBlocks fun d d' ↦
    if hd : d'.snd = d.fst then if d' ≠ d.symm then S.trans d d' hd else 0 else 0

private lemma liftedMatrix_reindex_eq_fromBlocks [DecidableEq V] [Ring R]
    [∀ d, DecidableEq (σ d)] (S : TSSGenerator G n n σ R) :
    S.liftedMatrix.reindex (liftedSplitEquiv (G := G) (n := n) (σ := σ))
        (liftedSplitEquiv (G := G) (n := n) (σ := σ)) =
      Matrix.fromBlocks (ofSigmaBlocks fun j k ↦ if h : j = k then h ▸ S.diag j else 0)
        (of fun p q ↦ if h : q.1.snd = p.1 then (h ▸ S.out q.1) p.2 q.2 else 0)
        (-(of fun p q ↦ if h : p.1.fst = q.1 then S.inp p.1 p.2 (h ▸ q.2) else 0))
        (1 - stateTransMatrix S) := by
  classical
  ext (⟨j, r⟩ | ⟨d, a⟩) (⟨k, c⟩ | ⟨d', b⟩)
  · change S.liftedMatrix ⟨j, Sum.inl r⟩ ⟨k, Sum.inl c⟩ = _; rw [S.liftedMatrix_def]
    by_cases hjk : j = k
    · subst hjk; simp
    · by_cases hadj : G.Adj k j <;> simp [S.liftedAdjBlock_def, hjk, hadj]
  · change S.liftedMatrix ⟨j, Sum.inl r⟩ ⟨d'.snd, Sum.inr ⟨⟨d', rfl⟩, b⟩⟩ = _
    rw [S.liftedMatrix_def]; by_cases hjd : d'.snd = j
    · rcases d' with ⟨⟨u, v⟩, hadj⟩; dsimp only at hjd; subst hjd; simp
    · have hne : j ≠ d'.snd := Ne.symm hjd
      by_cases hadj : G.Adj d'.snd j <;> simp [S.liftedAdjBlock_def, hjd, hne, hadj]
  · change S.liftedMatrix ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩ ⟨k, Sum.inl c⟩ = _
    by_cases hdk : d.snd = k
    · subst hdk; have hfk : d.fst ≠ d.snd := d.fst_ne_snd
      rw [S.liftedMatrix_def]; simp [hfk]
    · by_cases hfk : d.fst = k
      · subst hfk
        have hblk := congrFun (congrFun (S.sigmaBlock_liftedMatrix_of_adj d.adj)
          (Sum.inr ⟨⟨d, rfl⟩, a⟩)) (Sum.inl c)
        rcases d with ⟨⟨u, v⟩, hadj⟩; simpa [S.liftedAdjBlock_def] using hblk
      · by_cases hadj : G.Adj k d.snd
        · have hne_d : (⟨d, rfl⟩ : {x : G.Dart // x.snd = d.snd}) ≠ ⟨⟨(k, d.snd), hadj⟩, rfl⟩ :=
            fun heq ↦ hfk (congrArg (fun z : {x : G.Dart // _} ↦ z.1.fst) heq)
          simpa [S.liftedAdjBlock_def, hfk, hne_d] using congrFun (congrFun
            (S.sigmaBlock_liftedMatrix_of_adj hadj) (Sum.inr ⟨⟨d, rfl⟩, a⟩)) (Sum.inl c)
        · simpa [hfk] using congrFun (congrFun (S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj hdk
            (fun h ↦ hadj h.symm)) (Sum.inr ⟨⟨d, rfl⟩, a⟩)) (Sum.inl c)
  · change S.liftedMatrix ⟨d.snd, Sum.inr ⟨⟨d, rfl⟩, a⟩⟩ ⟨d'.snd, Sum.inr ⟨⟨d', rfl⟩, b⟩⟩ =
      (1 : Matrix (Σ x : G.Dart, σ x) (Σ x : G.Dart, σ x) R) ⟨d, a⟩ ⟨d', b⟩ -
        stateTransMatrix S ⟨d, a⟩ ⟨d', b⟩
    by_cases hss : d.snd = d'.snd
    · have hnot_in : d'.snd ≠ d.fst := hss ▸ d.snd_ne_fst
      have hT0 : stateTransMatrix S ⟨d, a⟩ ⟨d', b⟩ = 0 := by simp [stateTransMatrix, hnot_in]
      rw [hT0, sub_zero, S.liftedMatrix_def]
      rcases d with ⟨⟨u, v⟩, hadj_d⟩; rcases d' with ⟨⟨u', v'⟩, hadj_d'⟩
      dsimp only at hss; subst hss; simp only [ofSigmaBlocks_apply, ↓reduceDIte, of_apply,
        Matrix.one_apply]
      by_cases hdd : (⟨(u, v), hadj_d⟩ : G.Dart) = ⟨(u', v), hadj_d'⟩
      · cases hdd; by_cases hab : a = b <;> simp [hab]
      · have hsub_ne : (⟨⟨(u, v), hadj_d⟩, rfl⟩ : {x : G.Dart // x.snd = v}) ≠
            ⟨⟨(u', v), hadj_d'⟩, rfl⟩ := fun h ↦ hdd (congrArg Subtype.val h)
        have hsig_ne : (⟨⟨(u, v), hadj_d⟩, a⟩ : Σ x : G.Dart, σ x) ≠ ⟨⟨(u', v), hadj_d'⟩, b⟩ :=
          fun h ↦ hdd (congrArg Sigma.fst h)
        simp [hsub_ne, hsig_ne]
    · have hone0 : (1 : Matrix (Σ x : G.Dart, σ x) (Σ x : G.Dart, σ x) R) ⟨d, a⟩ ⟨d', b⟩ = 0 :=
        Matrix.one_apply_ne fun h ↦ hss (congrArg (fun p : Σ x : G.Dart, σ x ↦ p.1.snd) h)
      rw [hone0, zero_sub]; by_cases hin : d'.snd = d.fst
      · have hadj : G.Adj d'.snd d.snd := hin.symm ▸ d.adj
        have hblk := congrFun (congrFun (S.sigmaBlock_liftedMatrix_of_adj hadj)
          (Sum.inr ⟨⟨d, rfl⟩, a⟩)) (Sum.inr ⟨⟨d', rfl⟩, b⟩)
        rcases d with ⟨⟨u, v⟩, hadj_d⟩; rcases d' with ⟨⟨u', v'⟩, hadj_d'⟩
        dsimp only at hin; subst hin; by_cases hu' : u' = v
        · subst hu'; simpa [stateTransMatrix, S.liftedAdjBlock_def] using hblk
        · have hne_sym : (⟨(u', v'), hadj_d'⟩ : G.Dart) ≠ ⟨(v, v'), hadj_d.symm⟩ :=
            fun h ↦ hu' (congrArg (fun z : G.Dart ↦ z.fst) h)
          simpa [stateTransMatrix, S.liftedAdjBlock_def, hu', hne_sym] using hblk
      · by_cases hadj : G.Adj d'.snd d.snd
        · have hne_d : (⟨d, rfl⟩ : {x : G.Dart // x.snd = d.snd}) ≠
              ⟨⟨(d'.snd, d.snd), hadj⟩, rfl⟩ :=
            fun heq ↦ hin (congrArg (fun z : {x : G.Dart // _} ↦ z.1.fst) heq).symm
          simpa [stateTransMatrix, S.liftedAdjBlock_def, hin, hne_d] using congrFun (congrFun
            (S.sigmaBlock_liftedMatrix_of_adj hadj) (Sum.inr ⟨⟨d, rfl⟩, a⟩))
            (Sum.inr ⟨⟨d', rfl⟩, b⟩)
        · simpa [stateTransMatrix, hin] using congrFun (congrFun
            (S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj hss (fun h ↦ hadj h.symm))
            (Sum.inr ⟨⟨d, rfl⟩, a⟩)) (Sum.inr ⟨⟨d', rfl⟩, b⟩)

private lemma det_one_sub_stateTransMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [CommRing R] [∀ d, Fintype (σ d)] [∀ d, DecidableEq (σ d)]
    (S : TSSGenerator G n n σ R) (hG : G.IsTree) : (1 - stateTransMatrix S).det = 1 := by
  let rGroup : (Σ d : G.Dart, σ d) → Fin (Fintype.card V + 1) :=
    fun p ↦ ⟨(unitHankelFinset G p.1).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have hlower : (1 - stateTransMatrix S).IsLowerBlockTriangularBy rGroup rGroup := by
    rw [isLowerBlockTriangularBy_iff]; rintro ⟨d, a⟩ ⟨d', b⟩ hlt
    have hne_p : (⟨d, a⟩ : Σ x : G.Dart, σ x) ≠ ⟨d', b⟩ := fun h ↦ by
      rw [h] at hlt; exact lt_irrefl _ hlt
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne_p, zero_sub, neg_eq_zero]
    by_cases hd : d'.snd = d.fst
    · by_cases hsym : d' = d.symm
      · simp [stateTransMatrix, hsym]
      · have hcard := card_unitHankelFinset_lt_of_incoming hG hd hsym
        have hlt' : (unitHankelFinset G d).card < (unitHankelFinset G d').card := hlt; omega
    · simp [stateTransMatrix, hd]
  rw [hlower.det_eq_prod]; refine Finset.prod_eq_one fun k _ ↦ ?_
  suffices hdiag : (1 - stateTransMatrix S).diagFiberBlock rGroup rGroup k = 1 by
    rw [hdiag, det_one]
  ext ⟨⟨d, a⟩, hk₁⟩ ⟨⟨d', b⟩, hk₂⟩; rw [diagFiberBlock_apply, Matrix.sub_apply]
  have hT0 : stateTransMatrix S ⟨d, a⟩ ⟨d', b⟩ = 0 := by
    by_cases hd : d'.snd = d.fst
    · by_cases hsym : d' = d.symm
      · simp [stateTransMatrix, hsym]
      · have hcard := card_unitHankelFinset_lt_of_incoming hG hd hsym
        have heq : (unitHankelFinset G d).card = (unitHankelFinset G d').card :=
          Fin.mk.inj (hk₁.trans hk₂.symm)
        omega
    · simp [stateTransMatrix, hd]
  rw [hT0, sub_zero]
  by_cases hp : (⟨d, a⟩ : Σ x : G.Dart, σ x) = ⟨d', b⟩ <;>
    simp [Matrix.one_apply, hp, Subtype.ext_iff]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [CommRing R]
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] [∀ d, Fintype (σ d)] [∀ d, DecidableEq (σ d)]

/-- **Determinant Equivalence**: for a square-block TSS generator `S` on a finite tree `(G, hG)`
over any commutative ring `R`, `S.liftedMatrix.det = (S.toMatrix hG).det`. -/
theorem TSSGenerator.det_liftedMatrix (S : TSSGenerator G n n σ R) (hG : G.IsTree) :
    S.liftedMatrix.det = (S.toMatrix hG).det := by
  let e := liftedSplitEquiv (G := G) (n := n) (σ := σ)
  let D_mat : Matrix (Σ j : V, n j) (Σ k : V, n k) R :=
    ofSigmaBlocks fun j k ↦ if h : j = k then h ▸ S.diag j else 0
  let O_mat : Matrix (Σ j : V, n j) (Σ d : G.Dart, σ d) R :=
    of fun p q ↦ if h : q.1.snd = p.1 then (h ▸ S.out q.1) p.2 q.2 else 0
  let B_mat : Matrix (Σ d : G.Dart, σ d) (Σ k : V, n k) R :=
    of fun p q ↦ if h : p.1.fst = q.1 then S.inp p.1 p.2 (h ▸ q.2) else 0
  have hre := liftedMatrix_reindex_eq_fromBlocks S
  have hdet_one := det_one_sub_stateTransMatrix S hG
  let _ : Invertible (1 - stateTransMatrix S) :=
    ((isUnit_iff_isUnit_det _).mpr (by rw [hdet_one]; exact isUnit_one)).invertible
  have hschur : D_mat - O_mat * ⅟(1 - stateTransMatrix S) * (-B_mat) = S.toMatrix hG := by
    refine Matrix.ext_of_mulVec_single fun col ↦ ?_
    let x : (Σ k : V, n k) → R := Pi.single col 1
    let y : (Σ d : G.Dart, σ d) → R := fun p ↦ S.stateVec hG x p.1 p.2
    have hsys : S.liftedMatrix *ᵥ S.liftVec hG x = liftedRhs (S.toMatrix hG *ᵥ x) :=
      (S.liftedMatrix_mulVec_eq_liftedRhs_iff hG (S.toMatrix hG *ᵥ x)).mpr
        ⟨by rw [unliftVec_liftVec], by rw [unliftVec_liftVec]⟩
    have hvec : S.liftVec hG x ∘ e.symm = Sum.elim x y := by ext (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
    have hrhs : liftedRhs (S.toMatrix hG *ᵥ x) ∘ e.symm = Sum.elim (S.toMatrix hG *ᵥ x) 0 := by
      ext (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
    have hmul_re : (S.liftedMatrix.reindex e e) *ᵥ Sum.elim x y =
        Sum.elim (S.toMatrix hG *ᵥ x) 0 := by
      rw [← hvec, ← hrhs]; ext u
      change ((S.liftedMatrix.submatrix e.symm e.symm) *ᵥ (S.liftVec hG x ∘ e.symm)) u = _
      simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
      rw [e.symm.sum_comp (fun v ↦ S.liftedMatrix (e.symm u) v * S.liftVec hG x v)]
      exact congrFun hsys (e.symm u)
    rw [hre, fromBlocks_mulVec] at hmul_re
    have htop : D_mat *ᵥ x + O_mat *ᵥ y = S.toMatrix hG *ᵥ x :=
      funext fun p ↦ congrFun hmul_re (Sum.inl p)
    have hbot : (1 - stateTransMatrix S) *ᵥ y = B_mat *ᵥ x := by
      ext p; have h0 := congrFun hmul_re (Sum.inr p)
      dsimp only [Sum.elim_inr, Function.comp_def] at h0
      rw [Pi.add_apply, Pi.zero_apply, neg_mulVec, Pi.neg_apply, neg_add_eq_zero] at h0
      exact h0.symm
    have hinvBx : ⅟(1 - stateTransMatrix S) *ᵥ (B_mat *ᵥ x) = y := by
      rw [← hbot, mulVec_mulVec, invOf_mul_self, one_mulVec]
    change (D_mat - O_mat * ⅟(1 - stateTransMatrix S) * (-B_mat)) *ᵥ x = S.toMatrix hG *ᵥ x
    rw [Matrix.mul_neg, sub_neg_eq_add, add_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, hinvBx, htop]
  rw [← det_reindex_self e S.liftedMatrix, hre, det_fromBlocks₂₂, hdet_one, one_mul, hschur]

/-- **Invertibility Equivalence**: `S.liftedMatrix` is a unit iff `S.toMatrix hG` is a unit. -/
theorem TSSGenerator.isUnit_liftedMatrix_iff (S : TSSGenerator G n n σ R) (hG : G.IsTree) :
    IsUnit S.liftedMatrix ↔ IsUnit (S.toMatrix hG) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, S.det_liftedMatrix hG]

end LiftedDeterminant

section SparsityAndErrata

/-- Exact characterization of active off-diagonal blocks `sigmaBlock S.liftedMatrix j i` (`j ≠ i`)
in terms of `S.inp` and `S.trans` on the dart `(i, j)`. -/
theorem TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff [Ring R]
    (S : TSSGenerator G m n σ R) {j i : V} (hne : j ≠ i) :
    sigmaBlock S.liftedMatrix j i ≠ 0 ↔
      ∃ hadj : G.Adj i j, S.inp ⟨(i, j), hadj⟩ ≠ 0 ∨
        ∃ d_in : {d : G.Dart // d.snd = i ∧ d ≠ ⟨(j, i), hadj.symm⟩},
          S.trans ⟨(i, j), hadj⟩ d_in.1 d_in.2.1 ≠ 0 := by
  classical
  refine ⟨fun hblk ↦ ?_, ?_⟩
  · have hadj : G.Adj i j := by_contra fun hnadj ↦
      hblk (S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj hne (fun h ↦ hnadj h.symm))
    refine ⟨hadj, by_contra fun hnor ↦ hblk ?_⟩
    push Not at hnor; obtain ⟨hinp0, htr0⟩ := hnor
    rw [S.sigmaBlock_liftedMatrix_of_adj hadj, S.liftedAdjBlock_def]
    ext (r | ⟨d_row, a⟩) (c | ⟨d_in, b⟩) <;> try rfl
    · dsimp only [of_apply]; split_ifs with hd
      · subst hd; simp [hinp0]
      · rfl
    · dsimp only [of_apply]; split_ifs with hd hsym
      · subst hd; simp [htr0 ⟨d_in.1, d_in.2, hsym⟩]
      · rfl
      · rfl
  · rintro ⟨hadj, hinp | ⟨d_in, htr⟩⟩ hblk0
    · refine hinp (ext fun a c ↦ ?_)
      have hentry := congrFun (congrFun hblk0 (Sum.inr ⟨⟨⟨(i, j), hadj⟩, rfl⟩, a⟩)) (Sum.inl c)
      rw [S.sigmaBlock_liftedMatrix_of_adj hadj, S.liftedAdjBlock_def] at hentry; simpa using hentry
    · refine htr (ext fun a b ↦ ?_)
      have hentry := congrFun (congrFun hblk0 (Sum.inr ⟨⟨⟨(i, j), hadj⟩, rfl⟩, a⟩))
        (Sum.inr ⟨⟨d_in.1, d_in.2.1⟩, b⟩)
      rw [S.sigmaBlock_liftedMatrix_of_adj hadj, S.liftedAdjBlock_def] at hentry
      simpa [d_in.2.2] using hentry

/-- **Repaired Adjacency-Graph Coincidence**: on a finite tree `(G, hG)` over any ring `R`, if
every unit Hankel block of `S.toMatrix hG` is nonzero, then for all `j ≠ i`,
`sigmaBlock S.liftedMatrix j i ≠ 0` iff `G.Adj j i`. -/
theorem TSSGenerator.sigmaBlock_liftedMatrix_ne_zero_iff_adj [Fintype V] [DecidableEq V] [Ring R]
    [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (hH : ∀ d : G.Dart, unitHankelBlock G (S.toMatrix hG) d ≠ 0) {j i : V} (hne : j ≠ i) :
    sigmaBlock S.liftedMatrix j i ≠ 0 ↔ G.Adj j i := by
  refine ⟨fun hblk ↦ by_contra fun hnadj ↦
      hblk (S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj hne hnadj), fun hadj ↦ ?_⟩
  rw [S.sigmaBlock_liftedMatrix_ne_zero_iff hne]; refine ⟨hadj.symm, by_contra fun hnor ↦ ?_⟩
  push Not at hnor; obtain ⟨hinp0, htr0⟩ := hnor; let d : G.Dart := ⟨(i, j), hadj.symm⟩
  have hY0 : S.unitHankelRight hG d = 0 := by
    ext a ⟨⟨v, hv⟩, c⟩; have hv_set : v ∈ (unitHankelFinset G d : Set V) := hv
    rw [coe_unitHankelFinset_eq_insert_iUnion hG d] at hv_set
    rcases Set.mem_insert_iff.mp hv_set with rfl | hmem
    · change S.walkInput (hG.uniquePath d.fst d.fst) d rfl a c = 0
      rw [hG.uniquePath_self, S.walkInput_nil, hinp0]; rfl
    · obtain ⟨d_in, hv_in⟩ := Set.mem_iUnion.mp hmem
      obtain ⟨_, hmul⟩ := S.trans_mul_unitHankelRight hG d_in.2.1 d_in.2.2
      rw [htr0 ⟨d_in.1, d_in.2.1, d_in.2.2⟩, Matrix.zero_mul] at hmul
      simpa using congrFun (congrFun hmul.symm a) ⟨⟨v, Finset.mem_coe.mp hv_in⟩, c⟩
  exact hH d (by rw [S.unitHankelBlock_toMatrix_eq_mul hG d, hY0, Matrix.mul_zero])

/-- **Source Discrepancy Counterexample (`main.tex` line 1096)**: on `SimpleGraph.pathGraph 2`
over `ℚ`
with `Fin 1` block sizes, there exists a TSS generator `S` realizing `S.toMatrix hG = 1` such that
`(SimpleGraph.pathGraph 2).Adj 0 1` holds while `sigmaBlock S.liftedMatrix 0 1 = 0`, and
`¬ (SimpleGraph.pathGraph 2).Adj 0 0` holds while `sigmaBlock S.liftedMatrix 0 0 ≠ 0`. -/
theorem exists_tssGenerator_liftedMatrix_adj_block_eq_zero :
    let hG : (SimpleGraph.pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph_add_one 1
    ∃ S : TSSGenerator (SimpleGraph.pathGraph 2) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)
        (fun _ ↦ Fin 1) ℚ,
      S.toMatrix hG = 1 ∧ IsUnit (S.toMatrix hG) ∧
      (SimpleGraph.pathGraph 2).Adj 0 1 ∧ sigmaBlock S.liftedMatrix 0 1 = 0 ∧
      ¬ (SimpleGraph.pathGraph 2).Adj 0 0 ∧ sigmaBlock S.liftedMatrix 0 0 ≠ 0 := by
  intro hG
  let S : TSSGenerator (SimpleGraph.pathGraph 2) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)
      (fun _ ↦ Fin 1) ℚ :=
    { diag := fun _ ↦ 1, inp := fun _ ↦ 0, trans := fun _ _ _ ↦ 0, out := fun _ ↦ 0 }
  have hmat : S.toMatrix hG = 1 := by
    ext ⟨u, r⟩ ⟨v, c⟩; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]
    by_cases huv : u = v
    · subst huv; simp [S]
    · have hne : (⟨u, 0⟩ : Σ _ : Fin 2, Fin 1) ≠ ⟨v, 0⟩ := fun h ↦ huv (congrArg Sigma.fst h)
      rw [Matrix.one_apply_ne hne, TSSGenerator.toMatrix_apply]
      generalize hG.uniquePath v u = p; cases p with
      | nil => exact (huv rfl).elim | cons _ _ => simp [S]
  refine ⟨S, hmat, hmat ▸ isUnit_one, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), ?_,
    by decide, ?_⟩
  · by_contra hne0
    obtain ⟨_, hinp | ⟨_, htr⟩⟩ :=
      (S.sigmaBlock_liftedMatrix_ne_zero_iff (by decide : (0 : Fin 2) ≠ 1)).mp hne0
    · exact hinp rfl
    · exact htr rfl
  · intro h00; have hentry := congrFun (congrFun h00 (Sum.inl 0)) (Sum.inl 0)
    rw [S.sigmaBlock_liftedMatrix_self 0] at hentry; simp [S] at hentry

end SparsityAndErrata

section ZeroFillIn

variable {V R : Type*} [Ring R] {G : SimpleGraph V} {ρ κ : V → Type*}

/-- **Chordal Perfect Elimination Zero Fill-In**: for any graph-block-sparse matrix `M` along `G`
and any perfect elimination ordering `σ : Fin n ≃ V`, eliminating pivot block `σ i` introduces no
fill-in at any non-adjacent later pair `(σ j, σ k)`. -/
theorem schurStep_sigmaBlock_eq_zero_of_isPerfectElimination {n : ℕ} {σ : Fin n ≃ V}
    (hσ : G.IsPerfectElimination σ) (M : Matrix (Σ u : V, ρ u) (Σ v : V, κ v) R)
    (hM : ∀ u v : V, u ≠ v → ¬ G.Adj u v → sigmaBlock M u v = 0)
    {i j k : Fin n} [Fintype (κ (σ i))] [Fintype (ρ (σ i))] (P : Matrix (κ (σ i)) (ρ (σ i)) R)
    (hij : i < j) (hik : i < k) (hjk : j ≠ k) (hnadj : ¬ G.Adj (σ j) (σ k)) :
    sigmaBlock M (σ j) (σ k) - sigmaBlock M (σ j) (σ i) * P * sigmaBlock M (σ i) (σ k) = 0 := by
  rw [hM (σ j) (σ k) (σ.injective.ne hjk) hnadj, zero_sub, neg_eq_zero]
  by_cases hadj_j : G.Adj (σ i) (σ j)
  · have hnadj_k : ¬ G.Adj (σ i) (σ k) := fun hadj_k ↦
      hnadj (SimpleGraph.isPerfectElimination_iff.mp hσ hij hik hjk hadj_j hadj_k)
    rw [hM (σ i) (σ k) (σ.injective.ne hik.ne) hnadj_k, Matrix.mul_zero]
  · rw [hM (σ j) (σ i) (σ.injective.ne hij.ne') (fun h ↦ hadj_j h.symm),
      Matrix.zero_mul, Matrix.zero_mul]

/-- **Acyclic Perfect Elimination Zero Off-Diagonal Update**: when `G` is acyclic, eliminating
pivot block `σ i` along `σ` gives `sigmaBlock M (σ j) (σ i) * P * sigmaBlock M (σ i) (σ k) = 0`
for all distinct later indices `j ≠ k` (`i < j`, `i < k`). -/
theorem mul_sigmaBlock_eq_zero_of_isAcyclic_isPerfectElimination {n : ℕ} (hG : G.IsAcyclic)
    {σ : Fin n ≃ V} (hσ : G.IsPerfectElimination σ)
    (M : Matrix (Σ u : V, ρ u) (Σ v : V, κ v) R)
    (hM : ∀ u v : V, u ≠ v → ¬ G.Adj u v → sigmaBlock M u v = 0)
    {i j k : Fin n} [Fintype (κ (σ i))] [Fintype (ρ (σ i))] (P : Matrix (κ (σ i)) (ρ (σ i)) R)
    (hij : i < j) (hik : i < k) (hjk : j ≠ k) :
    sigmaBlock M (σ j) (σ i) * P * sigmaBlock M (σ i) (σ k) = 0 := by
  by_cases hadj_j : G.Adj (σ i) (σ j)
  · have hnadj_k : ¬ G.Adj (σ i) (σ k) := fun hadj_k ↦
      hjk ((subsingleton_later_adj_of_isPerfectElimination hG hσ i) ⟨hij, hadj_j⟩ ⟨hik, hadj_k⟩)
    rw [hM (σ i) (σ k) (σ.injective.ne hik.ne) hnadj_k, Matrix.mul_zero]
  · rw [hM (σ j) (σ i) (σ.injective.ne hij.ne') (fun h ↦ hadj_j h.symm),
      Matrix.zero_mul, Matrix.zero_mul]

/-- Zero fill-in for a block Schur elimination step on `S.liftedMatrix` along any perfect
elimination ordering `σ` of `G`. -/
theorem TSSGenerator.liftedMatrix_schurStep_eq_zero_of_isPerfectElimination
    {m_idx n_idx : V → Type*} {σ_state : G.Dart → Type*}
    (S : TSSGenerator G m_idx n_idx σ_state R) {k_card : ℕ} {σ : Fin k_card ≃ V}
    (hσ : G.IsPerfectElimination σ) {i j k : Fin k_card}
    [Fintype (LiftedCol G n_idx σ_state (σ i))] [Fintype (LiftedRow G m_idx σ_state (σ i))]
    (P : Matrix (LiftedCol G n_idx σ_state (σ i)) (LiftedRow G m_idx σ_state (σ i)) R)
    (hij : i < j) (hik : i < k) (hjk : j ≠ k) (hnadj : ¬ G.Adj (σ j) (σ k)) :
    sigmaBlock S.liftedMatrix (σ j) (σ k) -
      sigmaBlock S.liftedMatrix (σ j) (σ i) * P * sigmaBlock S.liftedMatrix (σ i) (σ k) = 0 :=
  schurStep_sigmaBlock_eq_zero_of_isPerfectElimination hσ S.liftedMatrix
    (fun _ _ ↦ S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj) P hij hik hjk hnadj

/-- Zero off-diagonal Schur update on `S.liftedMatrix` along any perfect elimination ordering `σ`
of a tree `(G, hG)` for all distinct later indices `j ≠ k`. -/
theorem TSSGenerator.liftedMatrix_schurUpdate_eq_zero_of_isTree
    {m_idx n_idx : V → Type*} {σ_state : G.Dart → Type*}
    (S : TSSGenerator G m_idx n_idx σ_state R) (hG : G.IsTree) {k_card : ℕ} {σ : Fin k_card ≃ V}
    (hσ : G.IsPerfectElimination σ) {i j k : Fin k_card}
    [Fintype (LiftedCol G n_idx σ_state (σ i))] [Fintype (LiftedRow G m_idx σ_state (σ i))]
    (P : Matrix (LiftedCol G n_idx σ_state (σ i)) (LiftedRow G m_idx σ_state (σ i)) R)
    (hij : i < j) (hik : i < k) (hjk : j ≠ k) :
    sigmaBlock S.liftedMatrix (σ j) (σ i) * P * sigmaBlock S.liftedMatrix (σ i) (σ k) = 0 :=
  mul_sigmaBlock_eq_zero_of_isAcyclic_isPerfectElimination hG.isAcyclic hσ S.liftedMatrix
    (fun _ _ ↦ S.sigmaBlock_liftedMatrix_eq_zero_of_not_adj) P hij hik hjk

end ZeroFillIn

end LiftedMatrixAndSystem

/-! ## Section 5. Concrete `[Nontrivial]` Witnesses over `ℚ` on `SimpleGraph.pathGraph 3` -/

section Witnesses

/-- Complete `[Nontrivial]` witness over `ℚ` on `SimpleGraph.pathGraph 3` with `Fin 2` block sizes
exercising `SatisfiesStateEq` (positive and negative witnesses), `fastMulVec`, `liftedMatrix`,
`det_liftedMatrix` (singular `det = 0` on `pathGraphThreeDenseWitness` and nonsingular `det = 4`,
`IsUnit` on `1 + pathGraphThreeDenseWitness`), and `sigmaBlock_liftedMatrix_ne_zero_iff_adj`. -/
theorem pathGraphThreeDenseWitness_linearSystems_spec :
    let G := SimpleGraph.pathGraph 3
    let hG : G.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let S₁ := constructTSSGenerator hG pathGraphThreeDenseWitness
    let S₂ := constructTSSGenerator hG (1 + pathGraphThreeDenseWitness)
    let x₁ : (Σ _ : Fin 3, Fin 2) → ℚ := fun _ ↦ 1
    (∃ h, S₁.SatisfiesStateEq x₁ h) ∧ (∃ h, ¬ S₁.SatisfiesStateEq x₁ h) ∧
      (∀ i : Fin 3, S₁.fastMulVec hG 0 x₁ ⟨i, 0⟩ = 3 ∧ S₁.fastMulVec hG 0 x₁ ⟨i, 1⟩ = 0) ∧
      (∀ j i : Fin 3, j ≠ i → (sigmaBlock S₁.liftedMatrix j i ≠ 0 ↔ G.Adj j i)) ∧
      sigmaBlock S₁.liftedMatrix 0 2 = 0 ∧ sigmaBlock S₁.liftedMatrix 0 1 ≠ 0 ∧
      S₁.liftedMatrix.det = 0 ∧ S₂.liftedMatrix.det = 4 ∧ IsUnit S₂.liftedMatrix ∧
      (∀ j i : Fin 3, j ≠ i → (sigmaBlock S₂.liftedMatrix j i ≠ 0 ↔ G.Adj j i)) := by
  intro G hG S₁ S₂ x₁
  have hH₀ : ∀ d : G.Dart, unitHankelBlock G pathGraphThreeDenseWitness d ≠ 0 := fun d h0 ↦ by
    have hr := unitHankelBlock_rank_pathGraphThreeDenseWitness d; rw [h0, rank_zero] at hr; omega
  have hH₁ : ∀ d : G.Dart, unitHankelBlock G (S₁.toMatrix hG) d ≠ 0 := fun d ↦ by
    rw [constructTSSGenerator_toMatrix hG pathGraphThreeDenseWitness]; exact hH₀ d
  have hH₂ : ∀ d : G.Dart, unitHankelBlock G (S₂.toMatrix hG) d ≠ 0 := fun d ↦ by
    rw [constructTSSGenerator_toMatrix hG (1 + pathGraphThreeDenseWitness)]
    have heq : unitHankelBlock G (1 + pathGraphThreeDenseWitness) d =
        unitHankelBlock G pathGraphThreeDenseWitness d := by
      ext ⟨⟨i, hi⟩, r⟩ ⟨⟨j, hj⟩, c⟩
      have hij : (⟨i, r⟩ : Σ _ : Fin 3, Fin 2) ≠ ⟨j, c⟩ := fun h ↦ by
        have hij_eq : i = j := congrArg Sigma.fst h
        exact Finset.mem_compl.mp hi (hij_eq ▸ hj)
      simp [unitHankelBlock_apply, Matrix.one_apply_ne hij]
    rw [heq]; exact hH₀ d
  have hpos : ∃ h, S₁.SatisfiesStateEq x₁ h :=
    ⟨S₁.stateVec hG x₁, S₁.satisfiesStateEq_stateVec hG x₁⟩
  have hneg : ∃ h, ¬ S₁.SatisfiesStateEq x₁ h := by
    let d₀ : G.Dart := ⟨(0, 1), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
    have hcard_pos :
        0 < Fintype.card (Fin (unitHankelBlock G pathGraphThreeDenseWitness d₀).rank) := by
      rw [Fintype.card_fin, unitHankelBlock_rank_pathGraphThreeDenseWitness d₀]; omega
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    refine ⟨fun d a ↦ S₁.stateVec hG x₁ d a + 1, fun hh ↦ ?_⟩
    have heq : S₁.stateVec hG x₁ d₀ a₀ + 1 = S₁.stateVec hG x₁ d₀ a₀ :=
      congrFun (congrFun (S₁.eq_stateVec_of_satisfiesStateEq hG hh) d₀) a₀
    linarith
  have hfast : ∀ i : Fin 3, S₁.fastMulVec hG 0 x₁ ⟨i, 0⟩ = 3 ∧
      S₁.fastMulVec hG 0 x₁ ⟨i, 1⟩ = 0 := fun i ↦ by
    rw [S₁.fastMulVec_eq_mulVec hG 0 x₁, constructTSSGenerator_toMatrix]
    refine ⟨?_, ?_⟩
    · simp only [x₁, mulVec, dotProduct, pathGraphThreeDenseWitness_apply, mul_one,
        Fintype.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
    · simp [x₁, mulVec, dotProduct]
  have hiff₁ : ∀ j i : Fin 3, j ≠ i → (sigmaBlock S₁.liftedMatrix j i ≠ 0 ↔ G.Adj j i) :=
    fun _ _ hne ↦ S₁.sigmaBlock_liftedMatrix_ne_zero_iff_adj hG hH₁ hne
  have hiff₂ : ∀ j i : Fin 3, j ≠ i → (sigmaBlock S₂.liftedMatrix j i ≠ 0 ↔ G.Adj j i) :=
    fun _ _ hne ↦ S₂.sigmaBlock_liftedMatrix_ne_zero_iff_adj hG hH₂ hne
  have h02 : sigmaBlock S₁.liftedMatrix 0 2 = 0 :=
    S₁.sigmaBlock_liftedMatrix_eq_zero_of_not_adj (by decide) (by decide)
  have h01 : sigmaBlock S₁.liftedMatrix 0 1 ≠ 0 :=
    (hiff₁ 0 1 (by decide)).mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have hdet₁ : S₁.liftedMatrix.det = 0 := by
    rw [S₁.det_liftedMatrix hG, constructTSSGenerator_toMatrix]
    exact det_eq_zero_of_row_eq_zero ⟨0, 1⟩ fun _ ↦ by simp
  have hdet₂ : S₂.liftedMatrix.det = 4 := by
    rw [S₂.det_liftedMatrix hG, constructTSSGenerator_toMatrix]
    let u : Matrix (Σ _ : Fin 3, Fin 2) (Fin 1) ℚ := of fun p _ ↦ if p.2 = 0 then 1 else 0
    let v : Matrix (Fin 1) (Σ _ : Fin 3, Fin 2) ℚ := of fun _ q ↦ if q.2 = 0 then 1 else 0
    have huv : pathGraphThreeDenseWitness = u * v := by
      ext p q; simp only [pathGraphThreeDenseWitness_apply, Matrix.mul_apply, Fin.sum_univ_one,
        u, v, of_apply]
      by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0 <;> simp [hp, hq]
    have hvu : v * u = of fun _ _ ↦ 3 := by
      ext i j; fin_cases i; fin_cases j; simp [v, u, Matrix.mul_apply, Fintype.sum_sigma]
    rw [huv, det_one_add_mul_comm u v, hvu]
    simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.add_apply, Matrix.one_apply_eq,
      of_apply]; norm_num
  exact ⟨hpos, hneg, hfast, hiff₁, h02, h01, hdet₁, hdet₂,
    (isUnit_iff_isUnit_det _).mpr (by rw [hdet₂]; norm_num), hiff₂⟩

end Witnesses

end Papers.arxiv_2402_13381
