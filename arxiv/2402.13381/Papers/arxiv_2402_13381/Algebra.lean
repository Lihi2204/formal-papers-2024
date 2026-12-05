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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2402_13381.Construction

import PaperLib.LinearAlgebra.Matrix.Nullity
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Algebraic Closure of Tree Quasi-Separable Matrices and Tree-Sparse Inversion

This module formalizes the algebraic closure properties of tree quasi-separable (TQS, denoted
`TSS` in Lean identifiers) generators and TQS matrices under zero, addition, scalar multiplication,
negation, subtraction, transpose, matrix multiplication, matrix inversion, and inversion of
tree-sparse (block-tridiagonal / tree-adjacent) matrices, together with concrete `[Nontrivial]`
rational sharpness and fill-in witnesses on `SimpleGraph.pathGraph 3` (`arXiv:2402.13381v2`), under
standard Lean axioms.

## Main declarations

- **Generator-level algebra**:
  `TSSGenerator.zero`, `TSSGenerator.toMatrix_zero`,
  `IsTSSWithRankProfile.zero`, `TSSGenerator.add`,
  `TSSGenerator.toMatrix_add`, `TSSGenerator.rankProfile_add`,
  `IsTSSWithRankProfile.add`, `TSSGenerator.smul`,
  `TSSGenerator.toMatrix_smul`, `IsTSSWithRankProfile.smul`,
  `TSSGenerator.neg`, `TSSGenerator.toMatrix_neg`,
  `IsTSSWithRankProfile.neg`, `TSSGenerator.sub`,
  `TSSGenerator.toMatrix_sub`, `TSSGenerator.rankProfile_sub`,
  `IsTSSWithRankProfile.sub`, `TSSGenerator.transpose`,
  `TSSGenerator.toMatrix_transpose`, `TSSGenerator.rankProfile_transpose`,
  `IsTSSWithRankProfile.transpose`, `isTSSWithRankProfile_transpose_iff`.
- **Hankel rank bounds & field-level TQS / GIRS closure**:
  `hankelBlock_add_rank_le`, `unitHankelBlock_add_rank_le`, `HasGIRS.add`,
  `hankelBlock_mul_rank_le`, `unitHankelBlock_mul_rank_le`,
  `IsTSSWithRankProfile.mul`, `HasGIRS.mul`,
  `IsUnit.hankelBlock_inv_rank_eq`, `IsUnit.unitHankelBlock_inv_rank_eq`,
  `IsTSSWithRankProfile.inv`, `IsUnit.isTSSWithRankProfile_inv_iff`,
  `HasGIRS.inv`, `IsUnit.hasGIRS_inv_iff`.
- **Inversion of tree-sparse matrices**:
  `unitHankelBlock_rank_eq_of_sigmaBlock_eq_zero`,
  `isTSSWithRankProfile_of_sigmaBlock_eq_zero`,
  `IsUnit.unitHankelBlock_inv_rank_eq_of_sigmaBlock_eq_zero`,
  `IsUnit.isTSSWithRankProfile_inv_iff_of_sigmaBlock_eq_zero`,
  `IsUnit.isTSSWithRankProfile_inv_of_sigmaBlock_eq_zero`.
- **Concrete `[Nontrivial]` rational sharpness & fill-in witnesses on `SimpleGraph.pathGraph 3`**:
  `pathGraphThreeSharpLeft`, `pathGraphThreeSharpRight`,
  `pathGraphThreeSharp_add_mul_spec`, `pathGraphThreeTridiag`,
  `pathGraphThreeTridiagInv`, `pathGraphThreeTridiag_inv_spec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v2`):
- Section 4.3 (Propositions 4.6, 4.7, and 4.8): TQS closure under addition (Proposition 4.6),
  matrix multiplication (Proposition 4.7), and nonsingular matrix inversion (Proposition 4.8).
- Section 1 and Section 4.1 motivation: dense inverses of tree-sparse / block-tridiagonal matrices
  are TQS matrices whose rank profiles match the off-diagonal edge-block ranks.
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

/-! ## Section 1. Generator-Level TSS Algebra over Semirings and Rings -/

section GeneratorAlgebra

variable {V R : Type*} {G : SimpleGraph V} {m n : V → Type*} {σ σ₁ σ₂ : G.Dart → Type*}

/-- The zero TSS generator over `G` with empty dart state spaces `fun _ ↦ Fin 0`. -/
def TSSGenerator.zero (G : SimpleGraph V) (m n : V → Type*) (R : Type*) [Zero R] :
    TSSGenerator G m n (fun _ ↦ Fin 0) R :=
  { diag := fun _ ↦ 0, inp := fun _ ↦ 0, trans := fun _ _ _ ↦ 0, out := fun _ ↦ 0 }

theorem TSSGenerator.zero_def (G : SimpleGraph V) (m n : V → Type*) (R : Type*) [Zero R] :
    TSSGenerator.zero G m n R =
      { diag := fun _ ↦ 0, inp := fun _ ↦ 0, trans := fun _ _ _ ↦ 0, out := fun _ ↦ 0 } := rfl
@[simp, grind =] theorem TSSGenerator.zero_diag [Zero R] (k : V) :
    (TSSGenerator.zero G m n R).diag k = 0 := rfl
@[simp, grind =] theorem TSSGenerator.zero_inp [Zero R] (d : G.Dart) :
    (TSSGenerator.zero G m n R).inp d = 0 := rfl
@[simp, grind =] theorem TSSGenerator.zero_trans [Zero R] (d_out d_in : G.Dart)
    (h : d_in.snd = d_out.fst) : (TSSGenerator.zero G m n R).trans d_out d_in h = 0 := rfl
@[simp, grind =] theorem TSSGenerator.zero_out [Zero R] (d : G.Dart) :
    (TSSGenerator.zero G m n R).out d = 0 := rfl
/-- The rank profile of `TSSGenerator.zero` is identically `0`. -/
@[simp, grind =] theorem TSSGenerator.rankProfile_zero [Zero R] :
    (TSSGenerator.zero G m n R).rankProfile = 0 := by ext d; simp

private lemma TSSGenerator.evalWalk_zero [Semiring R] {j i : V} (p : G.Walk j i) :
    (TSSGenerator.zero G m n R).evalWalk p = 0 := by cases p <;> simp

/-- Evaluating `TSSGenerator.zero` on any tree `hG : G.IsTree` yields the zero matrix. -/
@[simp, grind =] theorem TSSGenerator.toMatrix_zero [Semiring R] (hG : G.IsTree) :
    (TSSGenerator.zero G m n R).toMatrix hG = 0 :=
  sigmaBlock_ext_iff.mpr fun i j ↦ by
    rw [TSSGenerator.sigmaBlock_toMatrix, sigmaBlock_zero, TSSGenerator.evalWalk_zero]

/-- The zero graph-partitioned matrix over any semiring is TSS with zero rank profile. -/
theorem IsTSSWithRankProfile.zero [Semiring R] (G : SimpleGraph V) (hG : G.IsTree)
    (m n : V → Type*) :
    IsTSSWithRankProfile G hG (0 : Matrix (Σ i : V, m i) (Σ j : V, n j) R) 0 :=
  isTSSWithRankProfile_iff.mpr ⟨TSSGenerator.zero G m n R, TSSGenerator.toMatrix_zero hG⟩

/-- Direct-sum addition of two TSS generators `S₁` and `S₂`, summing diagonal operators, stacking
input/output operators along `Sum`, and forming block-diagonal transition operators. -/
def TSSGenerator.add [AddZeroClass R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) : TSSGenerator G m n (fun d ↦ σ₁ d ⊕ σ₂ d) R where
  diag k := S₁.diag k + S₂.diag k
  inp d := fromRows (S₁.inp d) (S₂.inp d)
  trans d_out d_in h := fromBlocks (S₁.trans d_out d_in h) 0 0 (S₂.trans d_out d_in h)
  out d := fromCols (S₁.out d) (S₂.out d)

theorem TSSGenerator.add_def [AddZeroClass R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) : S₁.add S₂ =
      { diag := fun k ↦ S₁.diag k + S₂.diag k, inp := fun d ↦ fromRows (S₁.inp d) (S₂.inp d)
        trans := fun d_out d_in h ↦ fromBlocks (S₁.trans d_out d_in h) 0 0 (S₂.trans d_out d_in h)
        out := fun d ↦ fromCols (S₁.out d) (S₂.out d) } := rfl
@[simp, grind =] theorem TSSGenerator.add_diag [AddZeroClass R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (k : V) : (S₁.add S₂).diag k = S₁.diag k + S₂.diag k := rfl
@[simp, grind =] theorem TSSGenerator.add_inp [AddZeroClass R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (d : G.Dart) :
    (S₁.add S₂).inp d = fromRows (S₁.inp d) (S₂.inp d) := rfl
@[simp, grind =] theorem TSSGenerator.add_trans [AddZeroClass R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (d_out d_in : G.Dart) (h : d_in.snd = d_out.fst) :
    (S₁.add S₂).trans d_out d_in h =
      fromBlocks (S₁.trans d_out d_in h) 0 0 (S₂.trans d_out d_in h) := rfl
@[simp, grind =] theorem TSSGenerator.add_out [AddZeroClass R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (d : G.Dart) :
    (S₁.add S₂).out d = fromCols (S₁.out d) (S₂.out d) := rfl
/-- The rank profile of `S₁.add S₂` at dart `d` is `S₁.rankProfile d + S₂.rankProfile d`. -/
theorem TSSGenerator.rankProfile_add [AddZeroClass R] [∀ d, Fintype (σ₁ d)] [∀ d, Fintype (σ₂ d)]
    (S₁ : TSSGenerator G m n σ₁ R) (S₂ : TSSGenerator G m n σ₂ R) (d : G.Dart) :
    (S₁.add S₂).rankProfile d = S₁.rankProfile d + S₂.rankProfile d := by simp [Fintype.card_sum]

private lemma TSSGenerator.walkTransfer_add [Semiring R] [∀ d, Fintype (σ₁ d)]
    [∀ d, Fintype (σ₂ d)] (S₁ : TSSGenerator G m n σ₁ R) (S₂ : TSSGenerator G m n σ₂ R)
    {u i : V} (d : G.Dart) (hd : d.snd = u) (p : G.Walk u i) :
    (S₁.add S₂).walkTransfer d hd p =
      fromCols (S₁.walkTransfer d hd p) (S₂.walkTransfer d hd p) := by
  induction p generalizing d with
  | nil => cases hd; rfl
  | cons hadj q ih =>
    rw [TSSGenerator.walkTransfer_cons, TSSGenerator.walkTransfer_cons,
      TSSGenerator.walkTransfer_cons, ih, TSSGenerator.add_trans, fromCols_mul_fromBlocks]; simp

private lemma TSSGenerator.evalWalk_add [Semiring R] [∀ d, Fintype (σ₁ d)] [∀ d, Fintype (σ₂ d)]
    (S₁ : TSSGenerator G m n σ₁ R) (S₂ : TSSGenerator G m n σ₂ R) {j i : V} (p : G.Walk j i) :
    (S₁.add S₂).evalWalk p = S₁.evalWalk p + S₂.evalWalk p := by
  cases p with
  | nil => rfl
  | cons hadj q =>
    rw [TSSGenerator.evalWalk_cons, TSSGenerator.evalWalk_cons, TSSGenerator.evalWalk_cons,
      S₁.walkTransfer_add S₂, TSSGenerator.add_inp, fromCols_mul_fromRows]

/-- Over an arbitrary semiring `R` and any tree `hG : G.IsTree`, the direct-sum generator
`S₁.add S₂` realizes the matrix sum `S₁.toMatrix hG + S₂.toMatrix hG`. -/
@[simp, grind =] theorem TSSGenerator.toMatrix_add [Semiring R] [∀ d, Fintype (σ₁ d)]
    [∀ d, Fintype (σ₂ d)] (S₁ : TSSGenerator G m n σ₁ R) (S₂ : TSSGenerator G m n σ₂ R)
    (hG : G.IsTree) : (S₁.add S₂).toMatrix hG = S₁.toMatrix hG + S₂.toMatrix hG :=
  sigmaBlock_ext_iff.mpr fun i j ↦ by
    rw [TSSGenerator.sigmaBlock_toMatrix, sigmaBlock_add, TSSGenerator.sigmaBlock_toMatrix,
      TSSGenerator.sigmaBlock_toMatrix, S₁.evalWalk_add S₂]

/-- **TSS Addition Closure**: over an arbitrary semiring `R` and any tree `(G, hG)`, the sum of two
TSS matrices of rank profiles `ρ₁` and `ρ₂` is a TSS matrix of rank profile `d ↦ ρ₁ d + ρ₂ d`. -/
theorem IsTSSWithRankProfile.add [Semiring R] {hG : G.IsTree}
    {T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ₁ ρ₂ : G.Dart → ℕ}
    (hT₁ : IsTSSWithRankProfile G hG T₁ ρ₁) (hT₂ : IsTSSWithRankProfile G hG T₂ ρ₂) :
    IsTSSWithRankProfile G hG (T₁ + T₂) (fun d ↦ ρ₁ d + ρ₂ d) := by
  obtain ⟨S₁, rfl⟩ := isTSSWithRankProfile_iff.mp hT₁
  obtain ⟨S₂, rfl⟩ := isTSSWithRankProfile_iff.mp hT₂
  refine isTSSWithRankProfile_iff.mpr ⟨(S₁.add S₂).reindexState (fun _ ↦ finSumFinEquiv), ?_⟩
  rw [TSSGenerator.toMatrix_reindexState, TSSGenerator.toMatrix_add]

/-- Left scalar multiplication of a TSS generator `S` by `c : R`, scaling `diag` and `out` while
leaving `inp`, `trans`, and all dart state spaces `σ` unchanged. -/
def TSSGenerator.smul [SMul R R] (S : TSSGenerator G m n σ R) (c : R) :
    TSSGenerator G m n σ R :=
  { diag := fun k ↦ c • S.diag k, inp := S.inp, trans := S.trans, out := fun d ↦ c • S.out d }

theorem TSSGenerator.smul_def [SMul R R] (S : TSSGenerator G m n σ R) (c : R) :
    S.smul c =
      { diag := fun k ↦ c • S.diag k, inp := S.inp, trans := S.trans,
        out := fun d ↦ c • S.out d } := rfl
@[simp, grind =] theorem TSSGenerator.smul_diag [SMul R R] (S : TSSGenerator G m n σ R) (c : R)
    (k : V) : (S.smul c).diag k = c • S.diag k := rfl
@[simp, grind =] theorem TSSGenerator.smul_inp [SMul R R] (S : TSSGenerator G m n σ R) (c : R)
    (d : G.Dart) : (S.smul c).inp d = S.inp d := rfl
@[simp, grind =] theorem TSSGenerator.smul_trans [SMul R R] (S : TSSGenerator G m n σ R) (c : R)
    (d_out d_in : G.Dart) (h : d_in.snd = d_out.fst) :
    (S.smul c).trans d_out d_in h = S.trans d_out d_in h := rfl
@[simp, grind =] theorem TSSGenerator.smul_out [SMul R R] (S : TSSGenerator G m n σ R) (c : R)
    (d : G.Dart) : (S.smul c).out d = c • S.out d := rfl
/-- Scalar multiplication of a TSS generator preserves its rank profile. -/
theorem TSSGenerator.rankProfile_smul [SMul R R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (c : R) (d : G.Dart) :
    (S.smul c).rankProfile d = S.rankProfile d := rfl

private lemma TSSGenerator.walkTransfer_smul [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (c : R) {u i : V} (d : G.Dart) (hd : d.snd = u) (p : G.Walk u i) :
    (S.smul c).walkTransfer d hd p = c • S.walkTransfer d hd p := by
  induction p generalizing d with
  | nil => cases hd; rfl
  | cons hadj q ih =>
    rw [TSSGenerator.walkTransfer_cons, TSSGenerator.walkTransfer_cons, ih,
      TSSGenerator.smul_trans, Matrix.smul_mul]

private lemma TSSGenerator.evalWalk_smul [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (c : R) {j i : V} (p : G.Walk j i) :
    (S.smul c).evalWalk p = c • S.evalWalk p := by
  cases p with
  | nil => rfl
  | cons hadj q =>
    rw [TSSGenerator.evalWalk_cons, TSSGenerator.evalWalk_cons, S.walkTransfer_smul c,
      TSSGenerator.smul_inp, Matrix.smul_mul]

/-- Scaling a TSS generator `S` by `c : R` scales its realized matrix `S.toMatrix hG` by `c`. -/
@[simp, grind =] theorem TSSGenerator.toMatrix_smul [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (c : R) (hG : G.IsTree) :
    (S.smul c).toMatrix hG = c • S.toMatrix hG :=
  sigmaBlock_ext_iff.mpr fun i j ↦ by
    rw [TSSGenerator.sigmaBlock_toMatrix, sigmaBlock_smul, TSSGenerator.sigmaBlock_toMatrix,
      S.evalWalk_smul c]

/-- Left scalar multiplication preserves TSS representations and their rank profiles. -/
theorem IsTSSWithRankProfile.smul [Semiring R] {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ : G.Dart → ℕ}
    (hT : IsTSSWithRankProfile G hG T ρ) (c : R) : IsTSSWithRankProfile G hG (c • T) ρ := by
  obtain ⟨S, rfl⟩ := isTSSWithRankProfile_iff.mp hT
  exact isTSSWithRankProfile_iff.mpr ⟨S.smul c, S.toMatrix_smul c hG⟩

/-- Negation of a TSS generator `S`, negating `diag` and `out` while preserving `inp`, `trans`,
and the dart state spaces `σ`. -/
def TSSGenerator.neg [Neg R] (S : TSSGenerator G m n σ R) : TSSGenerator G m n σ R :=
  { diag := fun k ↦ -S.diag k, inp := S.inp, trans := S.trans, out := fun d ↦ -S.out d }

theorem TSSGenerator.neg_def [Neg R] (S : TSSGenerator G m n σ R) :
    S.neg = { diag := fun k ↦ -S.diag k, inp := S.inp, trans := S.trans,
              out := fun d ↦ -S.out d } := rfl
@[simp, grind =] theorem TSSGenerator.neg_diag [Neg R] (S : TSSGenerator G m n σ R) (k : V) :
    S.neg.diag k = -S.diag k := rfl
@[simp, grind =] theorem TSSGenerator.neg_inp [Neg R] (S : TSSGenerator G m n σ R) (d : G.Dart) :
    S.neg.inp d = S.inp d := rfl
@[simp, grind =] theorem TSSGenerator.neg_trans [Neg R] (S : TSSGenerator G m n σ R)
    (d_out d_in : G.Dart) (h : d_in.snd = d_out.fst) :
    S.neg.trans d_out d_in h = S.trans d_out d_in h := rfl
@[simp, grind =] theorem TSSGenerator.neg_out [Neg R] (S : TSSGenerator G m n σ R) (d : G.Dart) :
    S.neg.out d = -S.out d := rfl
/-- Negating a TSS generator preserves its rank profile. -/
theorem TSSGenerator.rankProfile_neg [Neg R] [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R)
    (d : G.Dart) : S.neg.rankProfile d = S.rankProfile d := rfl

private lemma TSSGenerator.walkTransfer_neg [Ring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) {u i : V} (d : G.Dart) (hd : d.snd = u) (p : G.Walk u i) :
    S.neg.walkTransfer d hd p = -S.walkTransfer d hd p := by
  induction p generalizing d with
  | nil => cases hd; rfl
  | cons hadj q ih =>
    rw [TSSGenerator.walkTransfer_cons, TSSGenerator.walkTransfer_cons, ih,
      TSSGenerator.neg_trans, Matrix.neg_mul]

private lemma TSSGenerator.evalWalk_neg [Ring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) {j i : V} (p : G.Walk j i) : S.neg.evalWalk p = -S.evalWalk p := by
  cases p with
  | nil => rfl
  | cons hadj q =>
    rw [TSSGenerator.evalWalk_cons, TSSGenerator.evalWalk_cons, S.walkTransfer_neg,
      TSSGenerator.neg_inp, Matrix.neg_mul]

/-- Over any ring `R`, `S.neg` realizes `-S.toMatrix hG`. -/
@[simp, grind =] theorem TSSGenerator.toMatrix_neg [Ring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (hG : G.IsTree) : S.neg.toMatrix hG = -S.toMatrix hG :=
  sigmaBlock_ext_iff.mpr fun i j ↦ by
    rw [TSSGenerator.sigmaBlock_toMatrix, sigmaBlock_neg, TSSGenerator.sigmaBlock_toMatrix,
      S.evalWalk_neg]

/-- Negation preserves TSS representations and their rank profiles over any ring. -/
theorem IsTSSWithRankProfile.neg [Ring R] {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ : G.Dart → ℕ}
    (hT : IsTSSWithRankProfile G hG T ρ) : IsTSSWithRankProfile G hG (-T) ρ := by
  obtain ⟨S, rfl⟩ := isTSSWithRankProfile_iff.mp hT
  exact isTSSWithRankProfile_iff.mpr ⟨S.neg, S.toMatrix_neg hG⟩

/-- Difference of two TSS generators `S₁` and `S₂` over a ring, subtracting diagonal operators and
negating the second output block in the direct-sum state space `fun d ↦ σ₁ d ⊕ σ₂ d`. -/
def TSSGenerator.sub [SubNegMonoid R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) : TSSGenerator G m n (fun d ↦ σ₁ d ⊕ σ₂ d) R where
  diag k := S₁.diag k - S₂.diag k
  inp d := fromRows (S₁.inp d) (S₂.inp d)
  trans d_out d_in h := fromBlocks (S₁.trans d_out d_in h) 0 0 (S₂.trans d_out d_in h)
  out d := fromCols (S₁.out d) (-S₂.out d)

theorem TSSGenerator.sub_def [SubNegMonoid R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) : S₁.sub S₂ =
      { diag := fun k ↦ S₁.diag k - S₂.diag k, inp := fun d ↦ fromRows (S₁.inp d) (S₂.inp d)
        trans := fun d_out d_in h ↦ fromBlocks (S₁.trans d_out d_in h) 0 0 (S₂.trans d_out d_in h)
        out := fun d ↦ fromCols (S₁.out d) (-S₂.out d) } := rfl
@[simp, grind =] theorem TSSGenerator.sub_diag [SubNegMonoid R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (k : V) : (S₁.sub S₂).diag k = S₁.diag k - S₂.diag k := rfl
@[simp, grind =] theorem TSSGenerator.sub_inp [SubNegMonoid R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (d : G.Dart) :
    (S₁.sub S₂).inp d = fromRows (S₁.inp d) (S₂.inp d) := rfl
@[simp, grind =] theorem TSSGenerator.sub_trans [SubNegMonoid R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (d_out d_in : G.Dart) (h : d_in.snd = d_out.fst) :
    (S₁.sub S₂).trans d_out d_in h =
      fromBlocks (S₁.trans d_out d_in h) 0 0 (S₂.trans d_out d_in h) := rfl
@[simp, grind =] theorem TSSGenerator.sub_out [SubNegMonoid R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) (d : G.Dart) :
    (S₁.sub S₂).out d = fromCols (S₁.out d) (-S₂.out d) := rfl
/-- `S₁.sub S₂` coincides with `S₁.add S₂.neg`. -/
theorem TSSGenerator.sub_eq_add_neg [SubNegMonoid R] (S₁ : TSSGenerator G m n σ₁ R)
    (S₂ : TSSGenerator G m n σ₂ R) : S₁.sub S₂ = S₁.add S₂.neg := by
  ext <;> simp [_root_.sub_eq_add_neg]
/-- The rank profile of `S₁.sub S₂` at dart `d` is `S₁.rankProfile d + S₂.rankProfile d`. -/
theorem TSSGenerator.rankProfile_sub [SubNegMonoid R] [∀ d, Fintype (σ₁ d)] [∀ d, Fintype (σ₂ d)]
    (S₁ : TSSGenerator G m n σ₁ R) (S₂ : TSSGenerator G m n σ₂ R) (d : G.Dart) :
    (S₁.sub S₂).rankProfile d = S₁.rankProfile d + S₂.rankProfile d := by simp [Fintype.card_sum]

/-- Over any ring `R`, `S₁.sub S₂` realizes `S₁.toMatrix hG - S₂.toMatrix hG`. -/
@[simp, grind =] theorem TSSGenerator.toMatrix_sub [Ring R] [∀ d, Fintype (σ₁ d)]
    [∀ d, Fintype (σ₂ d)] (S₁ : TSSGenerator G m n σ₁ R) (S₂ : TSSGenerator G m n σ₂ R)
    (hG : G.IsTree) : (S₁.sub S₂).toMatrix hG = S₁.toMatrix hG - S₂.toMatrix hG := by
  rw [S₁.sub_eq_add_neg S₂, TSSGenerator.toMatrix_add, TSSGenerator.toMatrix_neg,
    ← _root_.sub_eq_add_neg]

/-- Over any ring `R`, the difference of two TSS matrices of rank profiles `ρ₁` and `ρ₂` is a TSS
matrix of rank profile `d ↦ ρ₁ d + ρ₂ d`. -/
theorem IsTSSWithRankProfile.sub [Ring R] {hG : G.IsTree}
    {T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ₁ ρ₂ : G.Dart → ℕ}
    (hT₁ : IsTSSWithRankProfile G hG T₁ ρ₁) (hT₂ : IsTSSWithRankProfile G hG T₂ ρ₂) :
    IsTSSWithRankProfile G hG (T₁ - T₂) (fun d ↦ ρ₁ d + ρ₂ d) := by
  rw [_root_.sub_eq_add_neg]; exact hT₁.add hT₂.neg

/-- Transpose of a TSS generator `S`, reversing dart orientations via `SimpleGraph.Dart.symm` and
transposing `diag`, `inp`/`out`, and `trans`. -/
def TSSGenerator.transpose (S : TSSGenerator G m n σ R) :
    TSSGenerator G n m (fun d ↦ σ d.symm) R where
  diag k := (S.diag k)ᵀ
  inp d := (S.out d.symm)ᵀ
  trans d_out d_in h := (S.trans d_in.symm d_out.symm h.symm)ᵀ
  out d := (S.inp d.symm)ᵀ

theorem TSSGenerator.transpose_def (S : TSSGenerator G m n σ R) : S.transpose =
    { diag := fun k ↦ (S.diag k)ᵀ, inp := fun d ↦ (S.out d.symm)ᵀ
      trans := fun d_out d_in h ↦ (S.trans d_in.symm d_out.symm h.symm)ᵀ
      out := fun d ↦ (S.inp d.symm)ᵀ } := rfl
@[simp, grind =] theorem TSSGenerator.transpose_diag (S : TSSGenerator G m n σ R) (k : V) :
    S.transpose.diag k = (S.diag k)ᵀ := rfl
@[simp, grind =] theorem TSSGenerator.transpose_inp (S : TSSGenerator G m n σ R) (d : G.Dart) :
    S.transpose.inp d = (S.out d.symm)ᵀ := rfl
@[simp, grind =] theorem TSSGenerator.transpose_trans (S : TSSGenerator G m n σ R)
    (d_out d_in : G.Dart) (h : d_in.snd = d_out.fst) :
    S.transpose.trans d_out d_in h = (S.trans d_in.symm d_out.symm h.symm)ᵀ := rfl
@[simp, grind =] theorem TSSGenerator.transpose_out (S : TSSGenerator G m n σ R) (d : G.Dart) :
    S.transpose.out d = (S.inp d.symm)ᵀ := rfl
/-- The rank profile of `S.transpose` at dart `d` equals `S.rankProfile d.symm`. -/
theorem TSSGenerator.rankProfile_transpose [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R)
    (d : G.Dart) : S.transpose.rankProfile d = S.rankProfile d.symm := rfl

private lemma TSSGenerator.walkInput_transpose_reverse [CommSemiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) {u w i : V} (hadj : G.Adj u w) (q : G.Walk w i) :
    S.transpose.walkInput q.reverse ⟨(w, u), hadj.symm⟩ rfl =
      (S.walkTransfer ⟨(u, w), hadj⟩ rfl q)ᵀ := by
  induction q generalizing u with
  | nil => rfl
  | cons hadj₂ r ih =>
    rw [SimpleGraph.Walk.reverse_cons, S.transpose.walkInput_append_cons,
      S.transpose.dartPropagator_nil, ih hadj₂, TSSGenerator.walkTransfer_cons,
      Matrix.transpose_mul]; rfl

private lemma TSSGenerator.evalWalk_transpose_reverse [CommSemiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) {i j : V} (p : G.Walk i j) :
    S.transpose.evalWalk p.reverse = (S.evalWalk p)ᵀ := by
  cases p with
  | nil => rfl
  | cons hadj q =>
    rw [SimpleGraph.Walk.reverse_cons, S.transpose.evalWalk_append_cons,
      TSSGenerator.walkTransfer_nil, S.walkInput_transpose_reverse hadj q,
      TSSGenerator.evalWalk_cons, Matrix.transpose_mul]; rfl

/-- Over any commutative semiring `R` and tree `hG : G.IsTree`, `S.transpose` realizes the
transpose `(S.toMatrix hG)ᵀ`. -/
@[simp, grind =] theorem TSSGenerator.toMatrix_transpose [CommSemiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (hG : G.IsTree) : S.transpose.toMatrix hG = (S.toMatrix hG)ᵀ :=
  sigmaBlock_ext_iff.mpr fun i j ↦ by
    have hpath : hG.uniquePath j i = (hG.uniquePath i j).reverse :=
      (hG.uniquePath_eq_of_isPath (hG.uniquePath_isPath i j).reverse).symm
    rw [TSSGenerator.sigmaBlock_toMatrix, sigmaBlock_transpose, TSSGenerator.sigmaBlock_toMatrix,
      hpath, S.evalWalk_transpose_reverse]

/-- Transposing a TSS matrix over a commutative semiring reverses its rank profile along
`SimpleGraph.Dart.symm`. -/
theorem IsTSSWithRankProfile.transpose [CommSemiring R] {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ : G.Dart → ℕ}
    (hT : IsTSSWithRankProfile G hG T ρ) :
    IsTSSWithRankProfile G hG Tᵀ (ρ ∘ SimpleGraph.Dart.symm) := by
  obtain ⟨S, rfl⟩ := isTSSWithRankProfile_iff.mp hT
  exact isTSSWithRankProfile_iff.mpr ⟨S.transpose, S.toMatrix_transpose hG⟩

/-- Exact equivalence for TSS rank profiles under matrix transposition over a commutative
semiring. -/
theorem isTSSWithRankProfile_transpose_iff [CommSemiring R] {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ : G.Dart → ℕ} :
    IsTSSWithRankProfile G hG Tᵀ ρ ↔ IsTSSWithRankProfile G hG T (ρ ∘ SimpleGraph.Dart.symm) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simpa [Function.comp_def] using h.transpose

end GeneratorAlgebra

/-! ## Section 2. Hankel Block Rank Inequalities and Field-Level TSS / GIRS Closure -/

section UnitHankelSimp

variable {V R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m n : V → Type*}

@[simp, grind =] theorem unitHankelBlock_zero [Zero R] (d : G.Dart) :
    unitHankelBlock G (0 : Matrix (Σ i : V, m i) (Σ j : V, n j) R) d = 0 := by
  rw [unitHankelBlock_def, hankelBlock_zero]
@[simp, grind =] theorem unitHankelBlock_add [Add R]
    (T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (d : G.Dart) :
    unitHankelBlock G (T₁ + T₂) d = unitHankelBlock G T₁ d + unitHankelBlock G T₂ d := by
  rw [unitHankelBlock_def, unitHankelBlock_def, unitHankelBlock_def, hankelBlock_add]
@[simp, grind =] theorem unitHankelBlock_smul {S : Type*} [SMul S R] (c : S)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (d : G.Dart) :
    unitHankelBlock G (c • T) d = c • unitHankelBlock G T d := by
  rw [unitHankelBlock_def, unitHankelBlock_def, hankelBlock_smul]

end UnitHankelSimp

section AddAndMulHankel

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F] {G : SimpleGraph V}
  {m n p : V → Type*} [∀ j, Fintype (n j)]

/-- Subadditivity of Hankel block ranks under matrix addition over a field. -/
theorem hankelBlock_add_rank_le (T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (A : Finset V) :
    (hankelBlock (T₁ + T₂) A).rank ≤ (hankelBlock T₁ A).rank + (hankelBlock T₂ A).rank := by
  rw [hankelBlock_add]; exact rank_add_le _ _

/-- Subadditivity of unit Hankel block ranks under matrix addition over a field. -/
theorem unitHankelBlock_add_rank_le (G : SimpleGraph V)
    (T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) F) (d : G.Dart) :
    (unitHankelBlock G (T₁ + T₂) d).rank ≤
      (unitHankelBlock G T₁ d).rank + (unitHankelBlock G T₂ d).rank := by
  rw [unitHankelBlock_def, unitHankelBlock_def, unitHankelBlock_def]
  exact hankelBlock_add_rank_le T₁ T₂ (unitHankelFinset G d)

/-- Closure of `HasGIRS` under matrix addition, summing the GIRS constants. -/
theorem HasGIRS.add {T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) F} {c₁ c₂ : ℝ}
    (h₁ : HasGIRS G T₁ c₁) (h₂ : HasGIRS G T₂ c₂) : HasGIRS G (T₁ + T₂) (c₁ + c₂) := by
  rw [hasGIRS_iff] at h₁ h₂ ⊢; intro A
  calc ((hankelBlock (T₁ + T₂) A).rank : ℝ)
      ≤ ((hankelBlock T₁ A).rank : ℝ) + ((hankelBlock T₂ A).rank : ℝ) := by
          exact_mod_cast hankelBlock_add_rank_le T₁ T₂ A
    _ ≤ c₁ * (borderDartCount G (A : Set V) : ℝ) +
          c₂ * (borderDartCount G (A : Set V) : ℝ) := add_le_add (h₁ A) (h₂ A)
    _ = (c₁ + c₂) * (borderDartCount G (A : Set V) : ℝ) := by ring

private lemma rank_mul_le_right_of_field {α β γ : Type*} [Fintype β] [Fintype γ]
    (X : Matrix α β F) (Z : Matrix β γ F) : (X * Z).rank ≤ Z.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le X.mulVecLin (LinearMap.range Z.mulVecLin)

/-- **Hankel Block Product Rank Bound**: for conformable graph-partitioned matrices `T₁` and `T₂`
over a field, `(hankelBlock (T₁ * T₂) A).rank ≤ (hankelBlock T₁ A).rank + (hankelBlock T₂ A).rank`
for every vertex subset `A : Finset V`. -/
theorem hankelBlock_mul_rank_le [∀ k, Fintype (p k)]
    (T₁ : Matrix (Σ i : V, m i) (Σ j : V, n j) F)
    (T₂ : Matrix (Σ j : V, n j) (Σ k : V, p k) F) (A : Finset V) :
    (hankelBlock (T₁ * T₂) A).rank ≤ (hankelBlock T₁ A).rank + (hankelBlock T₂ A).rank := by
  rw [hankelBlock_mul, ← hankelBlock_def T₁ A, ← hankelBlock_def T₂ A]
  exact (rank_add_le _ _).trans
    (add_le_add (rank_mul_le_left _ _) (rank_mul_le_right_of_field _ _))

/-- Unit Hankel block rank inequality for products of graph-partitioned matrices over a field. -/
theorem unitHankelBlock_mul_rank_le [∀ k, Fintype (p k)] (G : SimpleGraph V)
    (T₁ : Matrix (Σ i : V, m i) (Σ j : V, n j) F)
    (T₂ : Matrix (Σ j : V, n j) (Σ k : V, p k) F) (d : G.Dart) :
    (unitHankelBlock G (T₁ * T₂) d).rank ≤
      (unitHankelBlock G T₁ d).rank + (unitHankelBlock G T₂ d).rank := by
  rw [unitHankelBlock_def, unitHankelBlock_def, unitHankelBlock_def]
  exact hankelBlock_mul_rank_le T₁ T₂ (unitHankelFinset G d)

/-- Closure of `HasGIRS` under matrix multiplication, summing the GIRS constants. -/
theorem HasGIRS.mul [∀ k, Fintype (p k)]
    {T₁ : Matrix (Σ i : V, m i) (Σ j : V, n j) F}
    {T₂ : Matrix (Σ j : V, n j) (Σ k : V, p k) F} {c₁ c₂ : ℝ}
    (h₁ : HasGIRS G T₁ c₁) (h₂ : HasGIRS G T₂ c₂) : HasGIRS G (T₁ * T₂) (c₁ + c₂) := by
  rw [hasGIRS_iff] at h₁ h₂ ⊢; intro A
  calc ((hankelBlock (T₁ * T₂) A).rank : ℝ)
      ≤ ((hankelBlock T₁ A).rank : ℝ) + ((hankelBlock T₂ A).rank : ℝ) := by
          exact_mod_cast hankelBlock_mul_rank_le T₁ T₂ A
    _ ≤ c₁ * (borderDartCount G (A : Set V) : ℝ) +
          c₂ * (borderDartCount G (A : Set V) : ℝ) := add_le_add (h₁ A) (h₂ A)
    _ = (c₁ + c₂) * (borderDartCount G (A : Set V) : ℝ) := by ring

end AddAndMulHankel

/-- **TSS Product Closure**: over a field `F` and a finite tree `(G, hG)`, the product of two
conformable TSS matrices `T₁` and `T₂` of rank profiles `ρ₁` and `ρ₂` is a TSS matrix of rank
profile `d ↦ ρ₁ d + ρ₂ d`. -/
theorem IsTSSWithRankProfile.mul {V F : Type*} [Fintype V] [Field F] {G : SimpleGraph V}
    {hG : G.IsTree} {m n p : V → Type*} [∀ j, Fintype (n j)] [∀ k, Finite (p k)]
    {T₁ : Matrix (Σ i : V, m i) (Σ j : V, n j) F}
    {T₂ : Matrix (Σ j : V, n j) (Σ k : V, p k) F} {ρ₁ ρ₂ : G.Dart → ℕ}
    (hT₁ : IsTSSWithRankProfile G hG T₁ ρ₁) (hT₂ : IsTSSWithRankProfile G hG T₂ ρ₂) :
    IsTSSWithRankProfile G hG (T₁ * T₂) (fun d ↦ ρ₁ d + ρ₂ d) := by
  classical
  have : ∀ k, Fintype (p k) := fun k ↦ Fintype.ofFinite (p k)
  rw [isTSSWithRankProfile_iff_forall_rank_le hG] at hT₁ hT₂ ⊢
  exact fun d ↦ (unitHankelBlock_mul_rank_le G T₁ T₂ d).trans (add_le_add (hT₁ d) (hT₂ d))

section InvAndTreeSparse

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F] {G : SimpleGraph V}
  {n : V → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- **Hankel Block Rank Invariance under Inversion**: for any invertible square graph-partitioned
matrix `T` over a field and any `A : Finset V`, `(hankelBlock T⁻¹ A).rank = (hankelBlock T A).rank`.
-/
theorem IsUnit.hankelBlock_inv_rank_eq {T : Matrix (Σ i : V, n i) (Σ j : V, n j) F}
    (hT : IsUnit T) (A : Finset V) : (hankelBlock T⁻¹ A).rank = (hankelBlock T A).rank := by
  rw [hankelBlock_def, hankelBlock_def, sigmaSubmatrix_def, sigmaSubmatrix_def]
  exact Matrix.IsUnit.rank_inv_sigmaSubmatrix_compl_eq hT A

/-- Unit Hankel block rank invariance under nonsingular matrix inversion over a field. -/
theorem IsUnit.unitHankelBlock_inv_rank_eq {T : Matrix (Σ i : V, n i) (Σ j : V, n j) F}
    (hT : IsUnit T) (G : SimpleGraph V) (d : G.Dart) :
    (unitHankelBlock G T⁻¹ d).rank = (unitHankelBlock G T d).rank := by
  rw [unitHankelBlock_def, unitHankelBlock_def]
  exact IsUnit.hankelBlock_inv_rank_eq hT (unitHankelFinset G d)

/-- **TSS Inverse Closure**: over a field `F` and a finite tree `(G, hG)`, the inverse `T⁻¹` of
any invertible TSS matrix `T` of rank profile `ρ` is also a TSS matrix of rank profile `ρ`. -/
theorem IsTSSWithRankProfile.inv {hG : G.IsTree}
    {T : Matrix (Σ i : V, n i) (Σ j : V, n j) F} {ρ : G.Dart → ℕ}
    (hTSS : IsTSSWithRankProfile G hG T ρ) (hT : IsUnit T) :
    IsTSSWithRankProfile G hG T⁻¹ ρ := by
  rw [isTSSWithRankProfile_iff_forall_rank_le hG] at hTSS ⊢
  intro d; rw [IsUnit.unitHankelBlock_inv_rank_eq hT]; exact hTSS d

/-- Exact equivalence of TSS rank profiles between an invertible matrix `T` and its inverse `T⁻¹`.
-/
theorem IsUnit.isTSSWithRankProfile_inv_iff {hG : G.IsTree}
    {T : Matrix (Σ i : V, n i) (Σ j : V, n j) F} (hT : IsUnit T) {ρ : G.Dart → ℕ} :
    IsTSSWithRankProfile G hG T⁻¹ ρ ↔ IsTSSWithRankProfile G hG T ρ := by
  simp only [isTSSWithRankProfile_iff_forall_rank_le hG, IsUnit.unitHankelBlock_inv_rank_eq hT]

/-- Exact equivalence of `HasGIRS` between an invertible matrix `T` and its inverse `T⁻¹`. -/
theorem IsUnit.hasGIRS_inv_iff {T : Matrix (Σ i : V, n i) (Σ j : V, n j) F}
    (hT : IsUnit T) {c : ℝ} : HasGIRS G T⁻¹ c ↔ HasGIRS G T c := by
  simp only [hasGIRS_iff, IsUnit.hankelBlock_inv_rank_eq hT]

/-- Closure of `HasGIRS` under nonsingular matrix inversion with the same constant `c`. -/
theorem HasGIRS.inv {T : Matrix (Σ i : V, n i) (Σ j : V, n j) F} {c : ℝ}
    (h : HasGIRS G T c) (hT : IsUnit T) : HasGIRS G T⁻¹ c :=
  (IsUnit.hasGIRS_inv_iff hT).mpr h

end InvAndTreeSparse

/-- **Unit Hankel Rank of a Tree-Sparse Matrix**: if a graph-partitioned matrix `A` over a finite
tree `(G, hG)` vanishes on all non-adjacent off-diagonal blocks (`i ≠ j → ¬ G.Adj i j →
sigmaBlock A i j = 0`), then for every dart `d`, `unitHankelBlock G A d` has exact rank equal to
`(sigmaBlock A d.snd d.fst).rank`. -/
theorem unitHankelBlock_rank_eq_of_sigmaBlock_eq_zero
    {V F : Type*} [Fintype V] [DecidableEq V] [Field F] {G : SimpleGraph V}
    {m n : V → Type*} [∀ j, Fintype (n j)] (hG : G.IsTree)
    {A : Matrix (Σ i : V, m i) (Σ j : V, n j) F}
    (hA : ∀ i j : V, i ≠ j → ¬ G.Adj i j → sigmaBlock A i j = 0) (d : G.Dart) :
    (unitHankelBlock G A d).rank = (sigmaBlock A d.snd d.fst).rank := by
  let i₀ : ((unitHankelFinset G d)ᶜ : Finset V) :=
    ⟨d.snd, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG d)⟩
  let j₀ : unitHankelFinset G d := ⟨d.fst, fst_mem_unitHankelFinset G d⟩
  have hzero : ∀ (i : ((unitHankelFinset G d)ᶜ : Finset V)) (j : unitHankelFinset G d),
      (i.1 ≠ d.snd ∨ j.1 ≠ d.fst) → sigmaBlock A i.1 j.1 = 0 := fun i j hij ↦ by
    refine hA i.1 j.1 (fun heq ↦ Finset.mem_compl.mp i.2 (heq ▸ j.2)) fun hadj ↦ ?_
    have hmem : (⟨(j.1, i.1), hadj.symm⟩ : G.Dart) ∈
        borderDartFinset G (unitHankelFinset G d : Set V) :=
      mem_borderDartFinset_iff.mpr
        (isBorderDart_iff.mpr ⟨j.2, Finset.mem_compl.mp i.2⟩)
    rw [borderDartFinset_unitHankelFinset hG d, Finset.mem_singleton] at hmem
    exact hij.elim (fun h ↦ h (congrArg (fun x : G.Dart ↦ x.snd) hmem))
      (fun h ↦ h (congrArg (fun x : G.Dart ↦ x.fst) hmem))
  refine le_antisymm ?_ ?_
  · obtain ⟨L₀, R₀, hB⟩ := (sigmaBlock A d.snd d.fst).exists_eq_mul_fin_rank
    refine (rank_le_iff_exists_eq_mul (unitHankelBlock G A d) _).mpr
      ⟨of fun p k ↦ if hp : p.1.1 = d.snd then L₀ (hp ▸ p.2) k else 0,
       of fun k q ↦ if hq : q.1.1 = d.fst then R₀ k (hq ▸ q.2) else 0, ?_⟩
    ext ⟨i, r⟩ ⟨j, c⟩; rw [unitHankelBlock_apply, Matrix.mul_apply]
    by_cases hi : i.1 = d.snd
    · have hi_eq : i = i₀ := Subtype.ext hi; subst hi_eq
      by_cases hj : j.1 = d.fst
      · have hj_eq : j = j₀ := Subtype.ext hj; subst hj_eq
        have hBrc := congrFun (congrFun hB r) c
        rw [sigmaBlock_apply, Matrix.mul_apply] at hBrc; simpa [i₀, j₀] using hBrc
      · simp only [of_apply, i₀, ↓reduceDIte, hj, mul_zero, Finset.sum_const_zero]
        exact (sigmaBlock_eq_zero_iff A d.snd j.1).mp (hzero i₀ j (Or.inr hj)) r c
    · simp only [of_apply, hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      exact (sigmaBlock_eq_zero_iff A i.1 j.1).mp (hzero i j (Or.inl hi)) r c
  · obtain ⟨L, R, hH⟩ := (unitHankelBlock G A d).exists_eq_mul_fin_rank
    refine (rank_le_iff_exists_eq_mul (sigmaBlock A d.snd d.fst) _).mpr
      ⟨of fun r k ↦ L ⟨i₀, r⟩ k, of fun k c ↦ R k ⟨j₀, c⟩, ?_⟩
    ext r c; have hHrc := congrFun (congrFun hH ⟨i₀, r⟩) ⟨j₀, c⟩
    rw [unitHankelBlock_apply, Matrix.mul_apply] at hHrc
    simpa [i₀, j₀, Matrix.mul_apply] using hHrc

/-- Every tree-sparse matrix `A` over a finite tree `(G, hG)` is a TSS matrix with minimal rank
profile `d ↦ (sigmaBlock A d.snd d.fst).rank`. -/
theorem isTSSWithRankProfile_of_sigmaBlock_eq_zero
    {V F : Type*} [Finite V] [Field F] {G : SimpleGraph V}
    {m n : V → Type*} [∀ j, Fintype (n j)] (hG : G.IsTree)
    {A : Matrix (Σ i : V, m i) (Σ j : V, n j) F}
    (hA : ∀ i j : V, i ≠ j → ¬ G.Adj i j → sigmaBlock A i j = 0) :
    IsTSSWithRankProfile G hG A (fun d ↦ (sigmaBlock A d.snd d.fst).rank) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isTSSWithRankProfile_iff_forall_rank_le hG]; intro d
  rw [unitHankelBlock_rank_eq_of_sigmaBlock_eq_zero hG hA d]

section SquareTreeSparse

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F] {G : SimpleGraph V}
  {n : V → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- **Unit Hankel Rank of the Inverse of a Tree-Sparse Matrix**: if `A` is invertible and
tree-sparse on `(G, hG)`, then every unit Hankel block of `A⁻¹` has rank equal to
`(sigmaBlock A d.snd d.fst).rank`. -/
theorem IsUnit.unitHankelBlock_inv_rank_eq_of_sigmaBlock_eq_zero (hG : G.IsTree)
    {A : Matrix (Σ i : V, n i) (Σ j : V, n j) F} (hunit : IsUnit A)
    (hA : ∀ i j : V, i ≠ j → ¬ G.Adj i j → sigmaBlock A i j = 0) (d : G.Dart) :
    (unitHankelBlock G A⁻¹ d).rank = (sigmaBlock A d.snd d.fst).rank :=
  (IsUnit.unitHankelBlock_inv_rank_eq hunit G d).trans
    (unitHankelBlock_rank_eq_of_sigmaBlock_eq_zero hG hA d)

/-- Exact characterization of valid TSS rank profiles for the inverse `A⁻¹` of an invertible
tree-sparse matrix `A` on `(G, hG)`. -/
theorem IsUnit.isTSSWithRankProfile_inv_iff_of_sigmaBlock_eq_zero (hG : G.IsTree)
    {A : Matrix (Σ i : V, n i) (Σ j : V, n j) F} (hunit : IsUnit A)
    (hA : ∀ i j : V, i ≠ j → ¬ G.Adj i j → sigmaBlock A i j = 0) {ρ : G.Dart → ℕ} :
    IsTSSWithRankProfile G hG A⁻¹ ρ ↔ ∀ d : G.Dart, (sigmaBlock A d.snd d.fst).rank ≤ ρ d := by
  simp only [isTSSWithRankProfile_iff_forall_rank_le hG,
    IsUnit.unitHankelBlock_inv_rank_eq_of_sigmaBlock_eq_zero hG hunit hA]

/-- **TSS Structure and Minimality for the Inverse of a Tree-Sparse Matrix**: if `A` is invertible
and tree-sparse on `(G, hG)`, then `A⁻¹` is a TSS matrix with rank profile
`d ↦ (sigmaBlock A d.snd d.fst).rank`, and every valid TSS rank profile `ρ'` for `A⁻¹` satisfies
`(sigmaBlock A d.snd d.fst).rank ≤ ρ' d` for all `d`. -/
theorem IsUnit.isTSSWithRankProfile_inv_of_sigmaBlock_eq_zero (hG : G.IsTree)
    {A : Matrix (Σ i : V, n i) (Σ j : V, n j) F} (hunit : IsUnit A)
    (hA : ∀ i j : V, i ≠ j → ¬ G.Adj i j → sigmaBlock A i j = 0) :
    IsTSSWithRankProfile G hG A⁻¹ (fun d ↦ (sigmaBlock A d.snd d.fst).rank) ∧
      ∀ ρ' : G.Dart → ℕ, IsTSSWithRankProfile G hG A⁻¹ ρ' →
        ∀ d : G.Dart, (sigmaBlock A d.snd d.fst).rank ≤ ρ' d :=
  ⟨(IsUnit.isTSSWithRankProfile_inv_iff_of_sigmaBlock_eq_zero hG hunit hA).mpr fun _ ↦ le_rfl,
    fun _ hρ' ↦ (IsUnit.isTSSWithRankProfile_inv_iff_of_sigmaBlock_eq_zero hG hunit hA).mp hρ'⟩

end SquareTreeSparse

/-! ## Section 3. Concrete `[Nontrivial]` Sharpness and Fill-In Witnesses on `pathGraph 3` -/

section Witnesses

private lemma rank_eq_one_of_ite {α β : Type*} [Fintype β] {P : α → Prop} {Q : β → Prop}
    [DecidablePred P] [DecidablePred Q] {s : ℚ} (hs : s ≠ 0) {i₀ : α} {j₀ : β}
    (hi : P i₀) (hj : Q j₀) : (of fun i j ↦ if P i ∧ Q j then s else 0).rank = 1 := by
  let M : Matrix α β ℚ := of fun i j ↦ if P i ∧ Q j then s else 0
  have hle : M.rank ≤ 1 := by
    refine (rank_le_iff_exists_eq_mul M 1).mpr
      ⟨of fun i _ ↦ if P i then s else 0, of fun _ j ↦ if Q j then 1 else 0, ?_⟩
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]
    by_cases hp : P i <;> by_cases hq : Q j <;> simp [M, hp, hq]
  have hpos : 1 ≤ M.rank := by
    by_contra hlt
    obtain ⟨L, R_mat, hLR⟩ := (rank_le_iff_exists_eq_mul M 0).mp (by omega)
    have hval : M i₀ j₀ = 0 := by simp [hLR]
    have hij : M i₀ j₀ = s := by simp [M, hi, hj]
    exact hs (hij.symm.trans hval)
  exact le_antisymm hle hpos

private lemma rank_chan_unitHankel {T : Matrix (Σ _ : Fin 3, Fin 2) (Σ _ : Fin 3, Fin 2) ℚ}
    (k : Fin 2) (hT : ∀ i j : Fin 3, i ≠ j →
      sigmaBlock T i j = of fun r c ↦ if r = k ∧ c = k then 1 else 0)
    (d : (SimpleGraph.pathGraph 3).Dart) :
    (unitHankelBlock (SimpleGraph.pathGraph 3) T d).rank = 1 := by
  let hG : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph_add_one 2
  have hH : unitHankelBlock (SimpleGraph.pathGraph 3) T d =
      of fun p q ↦ if p.2 = k ∧ q.2 = k then (1 : ℚ) else 0 := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simpa using congrFun (congrFun
      (hT i.1 j.1 fun heq ↦ Finset.mem_compl.mp i.2 (heq ▸ j.2)) r) c
  rw [hH]
  exact rank_eq_one_of_ite one_ne_zero
    (i₀ := ⟨⟨d.snd, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG d)⟩, k⟩)
    (j₀ := ⟨⟨d.fst, fst_mem_unitHankelFinset (SimpleGraph.pathGraph 3) d⟩, k⟩) rfl rfl

/-- First `[Nontrivial]` rational TSS sharpness witness on `SimpleGraph.pathGraph 3` (`Fin 2` block
sizes), with identity diagonal blocks and rank-`1` channel-`0` off-diagonal blocks. -/
def pathGraphThreeSharpLeft : Matrix (Σ _ : Fin 3, Fin 2) (Σ _ : Fin 3, Fin 2) ℚ :=
  ofSigmaBlocks fun i j ↦ if i = j then 1 else of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0

theorem pathGraphThreeSharpLeft_def : pathGraphThreeSharpLeft =
    ofSigmaBlocks fun i j : Fin 3 ↦ if i = j then (1 : Matrix (Fin 2) (Fin 2) ℚ)
      else of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then 1 else 0 := rfl
@[simp, grind =] theorem sigmaBlock_pathGraphThreeSharpLeft (i j : Fin 3) :
    sigmaBlock pathGraphThreeSharpLeft i j =
      if i = j then 1 else of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0 := by
  rw [pathGraphThreeSharpLeft_def, sigmaBlock_ofSigmaBlocks]

/-- Second `[Nontrivial]` rational TSS sharpness witness on `SimpleGraph.pathGraph 3` (`Fin 2`
block sizes), with identity diagonal blocks and rank-`1` channel-`1` off-diagonal blocks. -/
def pathGraphThreeSharpRight : Matrix (Σ _ : Fin 3, Fin 2) (Σ _ : Fin 3, Fin 2) ℚ :=
  ofSigmaBlocks fun i j ↦ if i = j then 1 else of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0

theorem pathGraphThreeSharpRight_def : pathGraphThreeSharpRight =
    ofSigmaBlocks fun i j : Fin 3 ↦ if i = j then (1 : Matrix (Fin 2) (Fin 2) ℚ)
      else of fun r c : Fin 2 ↦ if r = 1 ∧ c = 1 then 1 else 0 := rfl
@[simp, grind =] theorem sigmaBlock_pathGraphThreeSharpRight (i j : Fin 3) :
    sigmaBlock pathGraphThreeSharpRight i j =
      if i = j then 1 else of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0 := by
  rw [pathGraphThreeSharpRight_def, sigmaBlock_ofSigmaBlocks]

private lemma rank_two_of_offDiag_one {T : Matrix (Σ _ : Fin 3, Fin 2) (Σ _ : Fin 3, Fin 2) ℚ}
    (hT : ∀ i j : Fin 3, i ≠ j → sigmaBlock T i j = 1)
    (hbound : ∀ d, (unitHankelBlock (SimpleGraph.pathGraph 3) T d).rank ≤ 2)
    (d : (SimpleGraph.pathGraph 3).Dart) :
    (unitHankelBlock (SimpleGraph.pathGraph 3) T d).rank = 2 := by
  let hG : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph_add_one 2
  let i₀ : ((unitHankelFinset (SimpleGraph.pathGraph 3) d)ᶜ : Finset (Fin 3)) :=
    ⟨d.snd, Finset.mem_compl.mpr (snd_notMem_unitHankelFinset hG d)⟩
  let j₀ : unitHankelFinset (SimpleGraph.pathGraph 3) d :=
    ⟨d.fst, fst_mem_unitHankelFinset (SimpleGraph.pathGraph 3) d⟩
  obtain ⟨L, R_mat, hLR⟩ := (unitHankelBlock (SimpleGraph.pathGraph 3) T d).exists_eq_mul_fin_rank
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      (of fun r k ↦ L ⟨i₀, r⟩ k) * (of fun k c ↦ R_mat k ⟨j₀, c⟩) := by
    ext r c
    have hblk := congrFun (congrFun (hT d.snd d.fst
      ((SimpleGraph.pathGraph 3).ne_of_adj d.adj.symm)) r) c
    have hrc := congrFun (congrFun hLR ⟨i₀, r⟩) ⟨j₀, c⟩
    rw [unitHankelBlock_apply, Matrix.mul_apply] at hrc; rw [sigmaBlock_apply] at hblk
    exact hblk.symm.trans (by simpa [Matrix.mul_apply] using hrc)
  exact le_antisymm (hbound d)
    (by simpa using (rank_le_iff_exists_eq_mul (1 : Matrix (Fin 2) (Fin 2) ℚ) _).mpr ⟨_, _, hI⟩)

/-- **Sharpness of Additive Rank Profiles `ρ₁ + ρ₂` for TSS Sums and Products**: on
`SimpleGraph.pathGraph 3` over `ℚ` with `Fin 2` block sizes, `pathGraphThreeSharpLeft` and
`pathGraphThreeSharpRight` each have exact minimal TSS rank profile `1` on every dart, whereas both
their sum and their product achieve exact unit-Hankel rank `2` on every dart (so neither admits rank
profile `fun _ ↦ 1`). -/
theorem pathGraphThreeSharp_add_mul_spec :
    let G := SimpleGraph.pathGraph 3
    let hG : G.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let T₁ := pathGraphThreeSharpLeft; let T₂ := pathGraphThreeSharpRight
    (∀ d : G.Dart, (unitHankelBlock G T₁ d).rank = 1) ∧
      (∀ d : G.Dart, (unitHankelBlock G T₂ d).rank = 1) ∧
      IsTSSWithRankProfile G hG T₁ (fun _ ↦ 1) ∧ IsTSSWithRankProfile G hG T₂ (fun _ ↦ 1) ∧
      (∀ d : G.Dart, (unitHankelBlock G (T₁ + T₂) d).rank = 2) ∧
      (∀ d : G.Dart, (unitHankelBlock G (T₁ * T₂) d).rank = 2) ∧
      IsTSSWithRankProfile G hG (T₁ + T₂) (fun _ ↦ 2) ∧
      IsTSSWithRankProfile G hG (T₁ * T₂) (fun _ ↦ 2) ∧
      ¬ IsTSSWithRankProfile G hG (T₁ + T₂) (fun _ ↦ 1) ∧
      ¬ IsTSSWithRankProfile G hG (T₁ * T₂) (fun _ ↦ 1) := by
  intro G hG T₁ T₂
  have hr₁ : ∀ d : G.Dart, (unitHankelBlock G T₁ d).rank = 1 :=
    rank_chan_unitHankel 0 fun i j hne ↦ by simp [T₁, hne]
  have hr₂ : ∀ d : G.Dart, (unitHankelBlock G T₂ d).rank = 1 :=
    rank_chan_unitHankel 1 fun i j hne ↦ by simp [T₂, hne]
  have hTSS₁ := (isTSSWithRankProfile_iff_forall_rank_le hG T₁ (fun _ ↦ 1)).mpr fun d ↦ (hr₁ d).le
  have hTSS₂ := (isTSSWithRankProfile_iff_forall_rank_le hG T₂ (fun _ ↦ 1)).mpr fun d ↦ (hr₂ d).le
  have hoff_add : ∀ i j : Fin 3, i ≠ j → sigmaBlock (T₁ + T₂) i j = 1 := fun i j hne ↦ by
    rw [sigmaBlock_add, sigmaBlock_pathGraphThreeSharpLeft, sigmaBlock_pathGraphThreeSharpRight]
    ext r c; fin_cases r <;> fin_cases c <;> simp [hne]
  have hoff_mul : ∀ i j : Fin 3, i ≠ j → sigmaBlock (T₁ * T₂) i j = 1 := by
    intro i k hik; rw [sigmaBlock_mul]; fin_cases i <;> fin_cases k
    all_goals try exact (hik rfl).elim
    all_goals
      rw [Fin.sum_univ_three]
      simp only [T₁, T₂, sigmaBlock_pathGraphThreeSharpLeft, sigmaBlock_pathGraphThreeSharpRight]
      ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]
  have hr_add : ∀ d : G.Dart, (unitHankelBlock G (T₁ + T₂) d).rank = 2 :=
    rank_two_of_offDiag_one hoff_add fun d ↦ by
      have hle := unitHankelBlock_add_rank_le G T₁ T₂ d; rw [hr₁ d, hr₂ d] at hle; exact hle
  have hr_mul : ∀ d : G.Dart, (unitHankelBlock G (T₁ * T₂) d).rank = 2 :=
    rank_two_of_offDiag_one hoff_mul fun d ↦ by
      have hle := unitHankelBlock_mul_rank_le G T₁ T₂ d; rw [hr₁ d, hr₂ d] at hle; exact hle
  let d₀ : G.Dart := ⟨(0, 1), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
  refine ⟨hr₁, hr₂, hTSS₁, hTSS₂, hr_add, hr_mul, hTSS₁.add hTSS₂, hTSS₁.mul hTSS₂,
    fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hle := h1.unitHankelBlock_rank_le d₀; rw [hr_add d₀] at hle; omega
  · have hle := h1.unitHankelBlock_rank_le d₀; rw [hr_mul d₀] at hle; omega

/-- Explicit invertible block-tridiagonal (tree-sparse) matrix over `ℚ` on `SimpleGraph.pathGraph 3`
with `Fin 2` block sizes, placing unit lower-bidiagonal transitions in channel `0` and unit
upper-bidiagonal transitions in channel `1`. -/
def pathGraphThreeTridiag : Matrix (Σ _ : Fin 3, Fin 2) (Σ _ : Fin 3, Fin 2) ℚ :=
  ofSigmaBlocks fun i j ↦
    if i = j then 1 else if i.1 = j.1 + 1 then -of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
    else if j.1 = i.1 + 1 then -of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0 else 0

theorem pathGraphThreeTridiag_def : pathGraphThreeTridiag =
    ofSigmaBlocks fun i j : Fin 3 ↦ if i = j then (1 : Matrix (Fin 2) (Fin 2) ℚ)
      else if i.1 = j.1 + 1 then -of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then 1 else 0
      else if j.1 = i.1 + 1 then -of fun r c : Fin 2 ↦ if r = 1 ∧ c = 1 then 1 else 0 else 0 := rfl
@[simp, grind =] theorem sigmaBlock_pathGraphThreeTridiag (i j : Fin 3) :
    sigmaBlock pathGraphThreeTridiag i j =
      if i = j then 1 else if i.1 = j.1 + 1 then -of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
      else if j.1 = i.1 + 1 then -of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0 else 0 := by
  rw [pathGraphThreeTridiag_def, sigmaBlock_ofSigmaBlocks]

/-- Explicit dense inverse of `pathGraphThreeTridiag` over `ℚ` on `SimpleGraph.pathGraph 3`. -/
def pathGraphThreeTridiagInv : Matrix (Σ _ : Fin 3, Fin 2) (Σ _ : Fin 3, Fin 2) ℚ :=
  ofSigmaBlocks fun i j ↦
    if i = j then 1 else if j < i then of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
    else of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0

theorem pathGraphThreeTridiagInv_def : pathGraphThreeTridiagInv =
    ofSigmaBlocks fun i j : Fin 3 ↦ if i = j then (1 : Matrix (Fin 2) (Fin 2) ℚ)
      else if j < i then of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then 1 else 0
      else of fun r c : Fin 2 ↦ if r = 1 ∧ c = 1 then 1 else 0 := rfl
@[simp, grind =] theorem sigmaBlock_pathGraphThreeTridiagInv (i j : Fin 3) :
    sigmaBlock pathGraphThreeTridiagInv i j =
      if i = j then 1 else if j < i then of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
      else of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0 := by
  rw [pathGraphThreeTridiagInv_def, sigmaBlock_ofSigmaBlocks]

private lemma pathGraphThreeTridiag_mul_inv :
    pathGraphThreeTridiag * pathGraphThreeTridiagInv = 1 := by
  refine sigmaBlock_ext_iff.mpr fun i k ↦ ?_; rw [sigmaBlock_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;> (ext r c; fin_cases r <;> fin_cases c <;>
    simp [sigmaBlock_pathGraphThreeTridiag, sigmaBlock_pathGraphThreeTridiagInv, Matrix.mul_apply])

private lemma pathGraphThreeTridiagInv_mul :
    pathGraphThreeTridiagInv * pathGraphThreeTridiag = 1 := by
  refine sigmaBlock_ext_iff.mpr fun i k ↦ ?_; rw [sigmaBlock_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;> (ext r c; fin_cases r <;> fin_cases c <;>
    simp [sigmaBlock_pathGraphThreeTridiag, sigmaBlock_pathGraphThreeTridiagInv, Matrix.mul_apply])

/-- **Dense Inverse of an Invertible Block-Tridiagonal Matrix**: on `SimpleGraph.pathGraph 3` over
`ℚ` with `Fin 2` block sizes, `pathGraphThreeTridiag` is invertible and tree-sparse
(`sigmaBlock A 2 0 = 0`, `sigmaBlock A 0 2 = 0`), while its inverse `pathGraphThreeTridiag⁻¹` is
dense (`pathGraphThreeTridiag⁻¹ ⟨2, 0⟩ ⟨0, 0⟩ ≠ 0` and all nine blocks nonzero) and satisfies
`IsTSSWithRankProfile (pathGraph 3) hG pathGraphThreeTridiag⁻¹ (fun _ ↦ 1)` with exact minimal rank
profile `1` on every dart. -/
theorem pathGraphThreeTridiag_inv_spec :
    let G := SimpleGraph.pathGraph 3
    let hG : G.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let A := pathGraphThreeTridiag
    IsUnit A ∧ A⁻¹ = pathGraphThreeTridiagInv ∧
      (∀ i j : Fin 3, i ≠ j → ¬ G.Adj i j → sigmaBlock A i j = 0) ∧
      A⁻¹ ⟨2, 0⟩ ⟨0, 0⟩ ≠ 0 ∧ (∀ i j : Fin 3, sigmaBlock A⁻¹ i j ≠ 0) ∧
      (∀ d : G.Dart, (unitHankelBlock G A⁻¹ d).rank = 1) ∧
      IsTSSWithRankProfile G hG A⁻¹ (fun _ ↦ 1) ∧
      (∀ (ρ : G.Dart → ℕ) (d : G.Dart), ρ d = 0 → ¬ IsTSSWithRankProfile G hG A⁻¹ ρ) := by
  intro G hG A
  have hunit : IsUnit A :=
    ⟨⟨A, pathGraphThreeTridiagInv, pathGraphThreeTridiag_mul_inv, pathGraphThreeTridiagInv_mul⟩,
      rfl⟩
  have hinv : A⁻¹ = pathGraphThreeTridiagInv := inv_eq_right_inv pathGraphThreeTridiag_mul_inv
  have hsparse : ∀ i j : Fin 3, i ≠ j → ¬ G.Adj i j → sigmaBlock A i j = 0 := by
    intro i j hne hnadj; fin_cases i <;> fin_cases j
    all_goals try exact (hne rfl).elim
    all_goals try exact (hnadj (SimpleGraph.pathGraph_adj.mpr (by decide))).elim
    all_goals simp [A]
  have hadj_rank : ∀ d : G.Dart, (sigmaBlock A d.snd d.fst).rank = 1 := by
    intro d
    have hne : d.snd ≠ d.fst := G.ne_of_adj d.adj.symm
    rcases SimpleGraph.pathGraph_adj.mp d.adj with h1 | h2
    · have hblk : sigmaBlock A d.snd d.fst =
          of fun r c ↦ if r = 0 ∧ c = 0 then (-1 : ℚ) else 0 := by
        rw [sigmaBlock_pathGraphThreeTridiag]
        ext r c; fin_cases r <;> fin_cases c <;> simp [hne, h1.symm]
      rw [hblk]; exact rank_eq_one_of_ite (by norm_num) (i₀ := 0) (j₀ := 0) rfl rfl
    · have hnot1 : d.snd.1 ≠ d.fst.1 + 1 := by omega
      have hblk : sigmaBlock A d.snd d.fst =
          of fun r c ↦ if r = 1 ∧ c = 1 then (-1 : ℚ) else 0 := by
        rw [sigmaBlock_pathGraphThreeTridiag, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h2.symm).elim)]
        ext r c; fin_cases r <;> fin_cases c <;> simp
      rw [hblk]; exact rank_eq_one_of_ite (by norm_num) (i₀ := 1) (j₀ := 1) rfl rfl
  have hinv_rank : ∀ d : G.Dart, (unitHankelBlock G A⁻¹ d).rank = 1 := fun d ↦
    (IsUnit.unitHankelBlock_inv_rank_eq_of_sigmaBlock_eq_zero hG hunit hsparse d).trans
      (hadj_rank d)
  have hd_dense : A⁻¹ ⟨2, 0⟩ ⟨0, 0⟩ ≠ 0 := by
    rw [hinv, ← sigmaBlock_apply pathGraphThreeTridiagInv 2 0 0 0,
      sigmaBlock_pathGraphThreeTridiagInv]; norm_num
  have hall_ne : ∀ i j : Fin 3, sigmaBlock A⁻¹ i j ≠ 0 := by
    intro i j h0; rw [hinv, sigmaBlock_pathGraphThreeTridiagInv] at h0
    by_cases heq : i = j
    · have h := congrFun (congrFun h0 0) 0; simp [heq] at h
    · by_cases hlt : j < i
      · have h := congrFun (congrFun h0 0) 0; simp [heq, hlt] at h
      · have h := congrFun (congrFun h0 1) 1; simp [heq, hlt] at h
  have hTSS := (isTSSWithRankProfile_iff_forall_rank_le hG A⁻¹ (fun _ ↦ 1)).mpr fun d ↦
    (hinv_rank d).le
  refine ⟨hunit, hinv, hsparse, hd_dense, hall_ne, hinv_rank, hTSS, fun ρ d hd hρ ↦ ?_⟩
  have hle := hρ.unitHankelBlock_rank_le d; rw [hinv_rank d, hd] at hle; omega

end Witnesses

end Papers.arxiv_2402_13381
