module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_12264.LpNeuralProjection

import Mathlib.Analysis.Matrix.PosDef

/-!
# Kowalski's Multivariate Favard Theorem (`Hypothesis 4.1`)

Formalizes Kowalski's algebraic criterion for multivariate orthogonal polynomial sequences
(`Hypothesis 4.1`, lines 422–436 of `arXiv:2406.12264v5`) and proves the full
multivariate Favard theorem from the recurrence and positive-definiteness axioms alone:

1. **Block permutation and moment blocks**: `blockPerm` and `kowalskiMomentBlock`.
2. **Unweakened `KowalskiHypothesis`**: graded basis `pVec`, index bijection `idx`, three-term
   recurrence matrices `A, B, C` (`rank (A k) = rDim (k + 1)`), and positive definiteness of
   `kowalskiMomentBlock` for every sequence of left inverses `D k * A k = 1`.
3. **Favard functional `kowalskiFunctional` and block orthogonality**: constructs the linear
   functional `ℒ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ` on the basis `pSeq`, proves `0 < ℒ 1`,
   `ℒ (pVec j a * pVec k b) = 0` for `j ≠ k`, equality of the degree-`k` Gram matrix with
   `kowalskiMomentBlock`, and strict positivity `0 < ℒ (P ^ 2)` for all nonzero polynomials `P`.
4. **Orthogonality and orthonormalization**: deduces `IsOrthogonalPolySeq` under block
   diagonality (and unconditionally in dimension `d = 1`), and constructs a complete
   `ℒ`-orthonormal polynomial basis `pSeq'` via spectral diagonalization of each moment block.
-/

public section

open Matrix
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2406_12264

/-! ### 1. Block Permutation, Moment Blocks, and `KowalskiHypothesis` -/

section KowalskiDefinitions

/-- Block permutation operation `bp` mapping an `m × (d · n)` matrix `M` to a `(d · m) × n`
matrix by `(bp M) (i, a) b = M a (i, b)`. -/
def blockPerm {d m n : ℕ} (M : Matrix (Fin m) (Fin d × Fin n) ℝ) :
    Matrix (Fin d × Fin m) (Fin n) ℝ :=
  Matrix.of fun ia b ↦ M ia.2 (ia.1, b)

@[simp]
theorem blockPerm_apply {d m n : ℕ} (M : Matrix (Fin m) (Fin d × Fin n) ℝ)
    (i : Fin d) (a : Fin m) (b : Fin n) :
    blockPerm M (i, a) b = M a (i, b) := by
  simp [blockPerm]

/-- Kowalski's recursive moment block matrices `I_0` and `I_{j+1} = D_j * bp (I_j * C_{j+1}ᵀ)`. -/
noncomputable def kowalskiMomentBlock {d : ℕ} (rDim : ℕ → ℕ)
    (C : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ)
    (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ)
    (I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ) :
    ∀ k : ℕ, Matrix (Fin (rDim k)) (Fin (rDim k)) ℝ
  | 0 => I₀
  | j + 1 =>
    D j * blockPerm (kowalskiMomentBlock rDim C D I₀ j *
      ((C (j + 1))ᵀ : Matrix (Fin (rDim j)) (Fin d × Fin (rDim (j + 1))) ℝ))

@[simp]
theorem kowalskiMomentBlock_zero {d : ℕ} (rDim : ℕ → ℕ)
    (C : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ)
    (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ)
    (I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ) :
    kowalskiMomentBlock rDim C D I₀ 0 = I₀ := by
  simp [kowalskiMomentBlock]

@[simp]
theorem kowalskiMomentBlock_succ {d : ℕ} (rDim : ℕ → ℕ)
    (C : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ)
    (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ)
    (I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ) (j : ℕ) :
    kowalskiMomentBlock rDim C D I₀ (j + 1) =
      D j * blockPerm (kowalskiMomentBlock rDim C D I₀ j *
        ((C (j + 1))ᵀ : Matrix (Fin (rDim j)) (Fin d × Fin (rDim (j + 1))) ℝ)) := by
  simp [kowalskiMomentBlock]

/-- **Kowalski's Orthogonal Polynomial Criterion (`Hypothesis 4.1`)**:
a linearly independent spanning sequence `pSeq : ℕ → MvPolynomial (Fin d) ℝ` with `pSeq 0 = 1`
grouped by total degree into blocks `pVec k : Fin (rDim k) → MvPolynomial (Fin d) ℝ` (`rDim 0 = 1`)
satisfying the three-term recurrence with `rank (A k) = rDim (k + 1)`, positive-definite `I₀`, and
positive-definite `kowalskiMomentBlock` for every left-inverse sequence `D k * A k = 1`. -/
def KowalskiHypothesis {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ) : Prop :=
  ∃ (rDim : ℕ → ℕ)
    (pVec : ∀ k : ℕ, Fin (rDim k) → MvPolynomial (Fin d) ℝ)
    (idx : ∀ k : ℕ, Fin (rDim k) → ℕ)
    (A : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k + 1))) ℝ)
    (B : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim k)) ℝ)
    (C : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ)
    (I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ),
    rDim 0 = 1 ∧ pSeq 0 = 1 ∧
    (∀ k (a : Fin (rDim k)), (pVec k a).totalDegree = k) ∧
    (∀ k (a : Fin (rDim k)), pVec k a = pSeq (idx k a)) ∧
    Function.Injective (fun ka : Σ k : ℕ, Fin (rDim k) ↦ idx ka.1 ka.2) ∧
    Function.Surjective (fun ka : Σ k : ℕ, Fin (rDim k) ↦ idx ka.1 ka.2) ∧
    LinearIndependent ℝ pSeq ∧ Submodule.span ℝ (Set.range pSeq) = ⊤ ∧
    (∀ k : ℕ, Matrix.rank (A k) = rDim (k + 1)) ∧
    (∀ (k : ℕ) (i : Fin d) (a : Fin (rDim k)),
      (MvPolynomial.X i) * pVec k a =
        (∑ b : Fin (rDim (k + 1)), A k (i, a) b • pVec (k + 1) b) +
        (∑ b : Fin (rDim k), B k (i, a) b • pVec k b) +
        (if 0 < k then ∑ b : Fin (rDim (k - 1)), C k (i, a) b • pVec (k - 1) b else 0)) ∧
    I₀.PosDef ∧
    (∀ (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ),
      (∀ k : ℕ, D k * A k = 1) →
      ∀ j : ℕ, (kowalskiMomentBlock rDim C D I₀ j).PosDef)

theorem kowalskiHypothesis_iff {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ) :
    KowalskiHypothesis pSeq ↔
      ∃ (rDim : ℕ → ℕ)
        (pVec : ∀ k : ℕ, Fin (rDim k) → MvPolynomial (Fin d) ℝ)
        (idx : ∀ k : ℕ, Fin (rDim k) → ℕ)
        (A : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k + 1))) ℝ)
        (B : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim k)) ℝ)
        (C : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ)
        (I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ),
        rDim 0 = 1 ∧ pSeq 0 = 1 ∧
        (∀ k (a : Fin (rDim k)), (pVec k a).totalDegree = k) ∧
        (∀ k (a : Fin (rDim k)), pVec k a = pSeq (idx k a)) ∧
        Function.Injective (fun ka : Σ k : ℕ, Fin (rDim k) ↦ idx ka.1 ka.2) ∧
        Function.Surjective (fun ka : Σ k : ℕ, Fin (rDim k) ↦ idx ka.1 ka.2) ∧
        LinearIndependent ℝ pSeq ∧ Submodule.span ℝ (Set.range pSeq) = ⊤ ∧
        (∀ k : ℕ, Matrix.rank (A k) = rDim (k + 1)) ∧
        (∀ (k : ℕ) (i : Fin d) (a : Fin (rDim k)),
          (MvPolynomial.X i) * pVec k a =
            (∑ b : Fin (rDim (k + 1)), A k (i, a) b • pVec (k + 1) b) +
            (∑ b : Fin (rDim k), B k (i, a) b • pVec k b) +
            (if 0 < k then ∑ b : Fin (rDim (k - 1)), C k (i, a) b • pVec (k - 1) b else 0)) ∧
        I₀.PosDef ∧
        (∀ (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ),
          (∀ k : ℕ, D k * A k = 1) →
          ∀ j : ℕ, (kowalskiMomentBlock rDim C D I₀ j).PosDef) :=
  Iff.rfl

end KowalskiDefinitions

/-! ### 2. Full-Rank Left Inverse and Block Compatibility -/

section MatrixHelpers

/-- A matrix over `ℝ` with full column rank `M.rank = n` admits a left inverse `D * M = 1`. -/
theorem exists_left_inv_of_rank_eq {α : Type*} [Fintype α] {n : ℕ}
    (M : Matrix α (Fin n) ℝ) (hM : M.rank = n) :
    ∃ D : Matrix (Fin n) α ℝ, D * M = 1 := by
  classical
  have hsurj : M.vecMul.Surjective :=
    Matrix.vecMul_surjective_iff_rank_eq_card.mpr (hM.trans (Fintype.card_fin n).symm)
  choose d hd using fun i : Fin n ↦ hsurj ((1 : Matrix (Fin n) (Fin n) ℝ) i)
  refine ⟨Matrix.of d, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (hd i) j

/-- Compatibility `A_k * I_{k+1} = bp (I_k * C_{k+1}ᵀ)` implied by positive definiteness of
`kowalskiMomentBlock` across all left-inverse choices `D`. -/
theorem kowalski_block_compatibility {d : ℕ} (rDim : ℕ → ℕ)
    (A : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k + 1))) ℝ)
    (C : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ)
    (I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ)
    (hpos : ∀ (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ),
      (∀ k : ℕ, D k * A k = 1) →
      ∀ j : ℕ, (kowalskiMomentBlock rDim C D I₀ j).PosDef)
    (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ)
    (hD : ∀ k : ℕ, D k * A k = 1) (k : ℕ) :
    A k * kowalskiMomentBlock rDim C D I₀ (k + 1) =
      blockPerm (kowalskiMomentBlock rDim C D I₀ k *
        ((C (k + 1))ᵀ : Matrix (Fin (rDim k)) (Fin d × Fin (rDim (k + 1))) ℝ)) := by
  classical
  set M : Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k + 1))) ℝ :=
    blockPerm (kowalskiMomentBlock rDim C D I₀ k *
      ((C (k + 1))ᵀ : Matrix (Fin (rDim k)) (Fin d × Fin (rDim (k + 1))) ℝ))
  have hker : ∀ v : Fin d × Fin (rDim k) → ℝ, (A k).vecMul v = 0 → M.vecMul v = 0 := by
    intro v hv; ext s; rw [Pi.zero_apply]; by_contra hne
    let t : ℝ := -((D k * M) s s) / M.vecMul v s
    let pert : Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ :=
      D k + Matrix.of fun r x ↦ if r = s then t * v x else 0
    let D' : ∀ m : ℕ, Matrix (Fin (rDim (m + 1))) (Fin d × Fin (rDim m)) ℝ :=
      fun m ↦ if hmk : m = k then hmk ▸ pert else D m
    have hD' : ∀ m : ℕ, D' m * A m = 1 := by
      intro m; by_cases hmk : m = k
      · subst hmk; simp only [D', ↓reduceDIte, pert]; ext r j
        have hmul := congr_fun (congr_fun (hD m) r) j
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, add_mul,
          Finset.sum_add_distrib] at hmul ⊢
        rw [hmul]; split_ifs with hrs
        · have hvj : ∑ x : Fin d × Fin (rDim m), v x * A m x j = 0 := by
            simpa [Matrix.vecMul, dotProduct] using congr_fun hv j
          simp [mul_assoc, ← Finset.mul_sum, hvj]
        · simp
      · simp only [D', hmk, ↓reduceDIte]; exact hD m
    have hagree : ∀ m ≤ k,
        kowalskiMomentBlock rDim C D' I₀ m = kowalskiMomentBlock rDim C D I₀ m := by
      intro m hm; induction m with
      | zero => simp
      | succ m ihm =>
        have hmk : m ≠ k := by omega
        rw [kowalskiMomentBlock_succ, kowalskiMomentBlock_succ, ihm (by omega)]
        simp only [D', hmk, ↓reduceDIte]
    have hdiag : 0 < (pert * M) s s := by
      have hp : 0 < (kowalskiMomentBlock rDim C D' I₀ (k + 1)) s s := (hpos D' hD' (k + 1)).diag_pos
      rwa [kowalskiMomentBlock_succ, hagree k le_rfl, show D' k = pert by simp [D']] at hp
    have hzero : (pert * M) s s = 0 := by
      simp only [pert, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, ite_true, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      change (D k * M) s s + t * M.vecMul v s = 0; dsimp [t]; field_simp [hne]; ring
    linarith
  let P : Matrix (Fin d × Fin (rDim k)) (Fin d × Fin (rDim k)) ℝ := 1 - A k * D k
  have hPM : P * M = 0 := by
    ext i s
    have hrow : (A k).vecMul (P i) = 0 := by
      ext j
      have hPA : P * A k = 0 := by
        dsimp [P]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hD k, Matrix.mul_one,
          sub_self]
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (congr_fun hPA i) j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (hker _ hrow) s
  dsimp [P] at hPM
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_eq_zero] at hPM
  simpa [kowalskiMomentBlock_succ, M] using hPM.symm

end MatrixHelpers

/-! ### 3. Favard Linear Functional and Orthogonality Proofs -/

section KowalskiFavardProofs

private structure KowalskiData {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ) where
  rDim : ℕ → ℕ
  pVec : ∀ k : ℕ, Fin (rDim k) → MvPolynomial (Fin d) ℝ
  idx : ∀ k : ℕ, Fin (rDim k) → ℕ
  A : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k + 1))) ℝ
  B : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim k)) ℝ
  C : ∀ k : ℕ, Matrix (Fin d × Fin (rDim k)) (Fin (rDim (k - 1))) ℝ
  I₀ : Matrix (Fin (rDim 0)) (Fin (rDim 0)) ℝ
  rDim0 : rDim 0 = 1
  pSeq0 : pSeq 0 = 1
  deg : ∀ k (a : Fin (rDim k)), (pVec k a).totalDegree = k
  eq_pSeq : ∀ k (a : Fin (rDim k)), pVec k a = pSeq (idx k a)
  inj : Function.Injective (fun ka : Σ k : ℕ, Fin (rDim k) ↦ idx ka.1 ka.2)
  surj : Function.Surjective (fun ka : Σ k : ℕ, Fin (rDim k) ↦ idx ka.1 ka.2)
  li : LinearIndependent ℝ pSeq
  span : Submodule.span ℝ (Set.range pSeq) = ⊤
  rankA : ∀ k : ℕ, Matrix.rank (A k) = rDim (k + 1)
  recurrence : ∀ (k : ℕ) (i : Fin d) (a : Fin (rDim k)),
    (MvPolynomial.X i) * pVec k a =
      (∑ b : Fin (rDim (k + 1)), A k (i, a) b • pVec (k + 1) b) +
      (∑ b : Fin (rDim k), B k (i, a) b • pVec k b) +
      (if 0 < k then ∑ b : Fin (rDim (k - 1)), C k (i, a) b • pVec (k - 1) b else 0)
  I0_posDef : I₀.PosDef
  blocks_posDef : ∀ (D : ∀ k : ℕ, Matrix (Fin (rDim (k + 1))) (Fin d × Fin (rDim k)) ℝ),
    (∀ k : ℕ, D k * A k = 1) →
    ∀ j : ℕ, (kowalskiMomentBlock rDim C D I₀ j).PosDef

private noncomputable def kowalskiData {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (hKow : KowalskiHypothesis pSeq) : KowalskiData pSeq :=
  Classical.choice (by
    rcases hKow with ⟨rDim, pVec, idx, A, B, C, I₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12⟩
    exact ⟨⟨rDim, pVec, idx, A, B, C, I₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩)

private noncomputable def kowalskiBasis {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (w : KowalskiData pSeq) : Module.Basis ℕ ℝ (MvPolynomial (Fin d) ℝ) :=
  Module.Basis.mk w.li (le_of_eq w.span.symm)

private noncomputable def kowalskiFunctionalOfData {d : ℕ}
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (w : KowalskiData pSeq) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ :=
  (kowalskiBasis pSeq w).constr ℝ fun i : ℕ ↦
    if i = 0 then w.I₀ ⟨0, w.rDim0 ▸ Nat.zero_lt_one⟩ ⟨0, w.rDim0 ▸ Nat.zero_lt_one⟩ else 0

/-- The Favard linear functional `ℒ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ` induced by
`KowalskiHypothesis pSeq`, defined on the basis `pSeq` by `ℒ (pSeq 0) = I₀ 0 0` and
`ℒ (pSeq i) = 0` for `i ≠ 0`. -/
noncomputable def kowalskiFunctional {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (hKow : KowalskiHypothesis pSeq) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ :=
  kowalskiFunctionalOfData pSeq (kowalskiData pSeq hKow)

private lemma kowalskiFunctionalOfData_pSeq_zero {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (w : KowalskiData pSeq) :
    kowalskiFunctionalOfData pSeq w (pSeq 0) =
      w.I₀ ⟨0, w.rDim0 ▸ Nat.zero_lt_one⟩ ⟨0, w.rDim0 ▸ Nat.zero_lt_one⟩ := by
  have hb : kowalskiBasis pSeq w 0 = pSeq 0 := Module.Basis.mk_apply w.li _ 0
  simp [kowalskiFunctionalOfData, ← hb]

private lemma kowalskiFunctionalOfData_pSeq_ne_zero {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (w : KowalskiData pSeq) {i : ℕ} (hi : i ≠ 0) :
    kowalskiFunctionalOfData pSeq w (pSeq i) = 0 := by
  have hb : kowalskiBasis pSeq w i = pSeq i := Module.Basis.mk_apply w.li _ i
  simp [kowalskiFunctionalOfData, ← hb, hi]

private lemma idx_zero_eq_zero {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (w : KowalskiData pSeq) (a : Fin (w.rDim 0)) : w.idx 0 a = 0 := by
  obtain ⟨⟨k₀, a₀⟩, hk₀⟩ := w.surj 0
  dsimp only at hk₀
  have hdeg : k₀ = 0 := by
    have h1 := w.deg k₀ a₀
    rw [w.eq_pSeq, hk₀, w.pSeq0, MvPolynomial.totalDegree_one] at h1; exact h1.symm
  subst hdeg
  have hr : w.rDim 0 = 1 := w.rDim0
  rw [show a = a₀ from Fin.ext (by have := a.2; have := a₀.2; omega), hk₀]

private lemma idx_ne_zero_of_pos {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (w : KowalskiData pSeq) {k : ℕ} (hk : k ≠ 0) (a : Fin (w.rDim k)) : w.idx k a ≠ 0 := by
  intro h0
  have hdeg := w.deg k a
  rw [w.eq_pSeq, h0, w.pSeq0, MvPolynomial.totalDegree_one] at hdeg
  exact hk hdeg.symm

private lemma pVec_zero_eq_one {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (w : KowalskiData pSeq) (a : Fin (w.rDim 0)) : w.pVec 0 a = 1 := by
  rw [w.eq_pSeq, idx_zero_eq_zero w a, w.pSeq0]

private lemma kowalskiFunctionalOfData_pVec_ne_zero {d : ℕ} (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (w : KowalskiData pSeq) {k : ℕ} (hk : k ≠ 0) (a : Fin (w.rDim k)) :
    kowalskiFunctionalOfData pSeq w (w.pVec k a) = 0 := by
  rw [w.eq_pSeq]; exact kowalskiFunctionalOfData_pSeq_ne_zero pSeq w (idx_ne_zero_of_pos w hk a)

private lemma exists_left_inv_seq {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (w : KowalskiData pSeq) :
    ∃ D : ∀ k : ℕ, Matrix (Fin (w.rDim (k + 1))) (Fin d × Fin (w.rDim k)) ℝ,
      ∀ k : ℕ, D k * w.A k = 1 := by
  choose D hD using fun k : ℕ ↦ exists_left_inv_of_rank_eq (w.A k) (w.rankA k)
  exact ⟨D, hD⟩

private lemma pVec_succ_eq_of_leftInv {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (w : KowalskiData pSeq)
    (D : ∀ k : ℕ, Matrix (Fin (w.rDim (k + 1))) (Fin d × Fin (w.rDim k)) ℝ)
    (hD : ∀ k : ℕ, D k * w.A k = 1) (m : ℕ) (a : Fin (w.rDim (m + 1))) :
    w.pVec (m + 1) a =
      (∑ x : Fin d × Fin (w.rDim m), D m a x • (MvPolynomial.X x.1 * w.pVec m x.2)) -
      (∑ x : Fin d × Fin (w.rDim m),
        D m a x • ∑ e : Fin (w.rDim m), w.B m x e • w.pVec m e) -
      (if 0 < m then
        ∑ x : Fin d × Fin (w.rDim m),
          D m a x • ∑ e : Fin (w.rDim (m - 1)), w.C m x e • w.pVec (m - 1) e
      else 0) := by
  have hrec : ∀ x : Fin d × Fin (w.rDim m),
      (MvPolynomial.X x.1 * w.pVec m x.2) - (∑ e : Fin (w.rDim m), w.B m x e • w.pVec m e) -
        (if 0 < m then ∑ e : Fin (w.rDim (m - 1)), w.C m x e • w.pVec (m - 1) e else 0) =
        ∑ b : Fin (w.rDim (m + 1)), w.A m x b • w.pVec (m + 1) b := fun x ↦ by
    rw [w.recurrence m x.1 x.2]; abel
  have hsum :
      ∑ x : Fin d × Fin (w.rDim m), D m a x •
        ((MvPolynomial.X x.1 * w.pVec m x.2) -
          (∑ e : Fin (w.rDim m), w.B m x e • w.pVec m e) -
          (if 0 < m then ∑ e : Fin (w.rDim (m - 1)), w.C m x e • w.pVec (m - 1) e else 0)) =
      ∑ x : Fin d × Fin (w.rDim m), D m a x •
        ∑ b : Fin (w.rDim (m + 1)), w.A m x b • w.pVec (m + 1) b :=
    Finset.sum_congr rfl fun x _ ↦ congrArg (D m a x • ·) (hrec x)
  have hrhs :
      ∑ x : Fin d × Fin (w.rDim m), D m a x •
        ∑ b : Fin (w.rDim (m + 1)), w.A m x b • w.pVec (m + 1) b = w.pVec (m + 1) a := by
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    have hDA : ∀ b : Fin (w.rDim (m + 1)),
        (∑ x : Fin d × Fin (w.rDim m), D m a x * w.A m x b) =
          (1 : Matrix (Fin (w.rDim (m + 1))) (Fin (w.rDim (m + 1))) ℝ) a b := fun b ↦ by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun (hD m) a) b
    simp_rw [← Finset.sum_smul, hDA, Matrix.one_apply]; simp
  rw [← hrhs, ← hsum]; simp_rw [smul_sub, Finset.sum_sub_distrib]; split_ifs with hm <;> simp

private lemma kowalskiFunctionalOfData_pVec_succ_mul {d : ℕ}
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (w : KowalskiData pSeq)
    (D : ∀ k : ℕ, Matrix (Fin (w.rDim (k + 1))) (Fin d × Fin (w.rDim k)) ℝ)
    (hD : ∀ k : ℕ, D k * w.A k = 1) (m : ℕ) (a : Fin (w.rDim (m + 1)))
    (P : MvPolynomial (Fin d) ℝ)
    (hB : ∀ e : Fin (w.rDim m), kowalskiFunctionalOfData pSeq w (w.pVec m e * P) = 0)
    (hC : 0 < m → ∀ e : Fin (w.rDim (m - 1)),
      kowalskiFunctionalOfData pSeq w (w.pVec (m - 1) e * P) = 0) :
    kowalskiFunctionalOfData pSeq w (w.pVec (m + 1) a * P) =
      ∑ x : Fin d × Fin (w.rDim m),
        D m a x * kowalskiFunctionalOfData pSeq w (MvPolynomial.X x.1 * w.pVec m x.2 * P) := by
  rw [pVec_succ_eq_of_leftInv w D hD m a]
  simp only [sub_mul, Finset.sum_mul, smul_mul_assoc, map_sub, map_sum, map_smul, smul_eq_mul]
  have t2 : ∑ x : Fin d × Fin (w.rDim m), D m a x *
      ∑ e : Fin (w.rDim m), w.B m x e * kowalskiFunctionalOfData pSeq w (w.pVec m e * P) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [Finset.sum_eq_zero (fun e _ ↦ by rw [hB e, mul_zero]), mul_zero]
  have t3 : kowalskiFunctionalOfData pSeq w
      ((if 0 < m then ∑ x : Fin d × Fin (w.rDim m),
        D m a x • ∑ e : Fin (w.rDim (m - 1)), w.C m x e • w.pVec (m - 1) e else 0) * P) = 0 := by
    split_ifs with hm
    · simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [Finset.sum_eq_zero (fun e _ ↦ by rw [hC hm e, mul_zero]), mul_zero]
    · simp
  rw [t2, t3, sub_zero, sub_zero]

private lemma kowalskiFunctionalOfData_mul_X_pVec {d : ℕ}
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (w : KowalskiData pSeq)
    (m k : ℕ) (i : Fin d) (a : Fin (w.rDim m)) (b : Fin (w.rDim k)) :
    kowalskiFunctionalOfData pSeq w (MvPolynomial.X i * w.pVec m a * w.pVec k b) =
      (∑ e : Fin (w.rDim (k + 1)), w.A k (i, b) e *
        kowalskiFunctionalOfData pSeq w (w.pVec m a * w.pVec (k + 1) e)) +
      (∑ e : Fin (w.rDim k), w.B k (i, b) e *
        kowalskiFunctionalOfData pSeq w (w.pVec m a * w.pVec k e)) +
      (if 0 < k then ∑ e : Fin (w.rDim (k - 1)), w.C k (i, b) e *
        kowalskiFunctionalOfData pSeq w (w.pVec m a * w.pVec (k - 1) e) else 0) := by
  rw [show MvPolynomial.X i * w.pVec m a * w.pVec k b =
      w.pVec m a * (MvPolynomial.X i * w.pVec k b) by ring, w.recurrence k i b]
  simp only [mul_add, Finset.mul_sum, mul_smul_comm, map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  split_ifs with hk
  · simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  · simp

private lemma kowalskiFunctionalOfData_pVec_mul_eq_zero_of_lt {d : ℕ}
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (w : KowalskiData pSeq)
    (D : ∀ k : ℕ, Matrix (Fin (w.rDim (k + 1))) (Fin d × Fin (w.rDim k)) ℝ)
    (hD : ∀ k : ℕ, D k * w.A k = 1) :
    ∀ (j k : ℕ), j < k → ∀ (a : Fin (w.rDim j)) (b : Fin (w.rDim k)),
      kowalskiFunctionalOfData pSeq w (w.pVec j a * w.pVec k b) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro k hjk a b
    cases j with
    | zero =>
      rw [pVec_zero_eq_one, one_mul]
      exact kowalskiFunctionalOfData_pVec_ne_zero pSeq w (by omega) b
    | succ m =>
      rw [kowalskiFunctionalOfData_pVec_succ_mul pSeq w D hD m a (w.pVec k b)
        (fun e ↦ ih m (Nat.lt_succ_self m) k (by omega) e b)
        (fun _ e ↦ ih (m - 1) (by omega) k (by omega) e b)]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [kowalskiFunctionalOfData_mul_X_pVec]
      have hA : ∑ e : Fin (w.rDim (k + 1)), w.A k (x.1, b) e *
          kowalskiFunctionalOfData pSeq w (w.pVec m x.2 * w.pVec (k + 1) e) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          rw [ih m (Nat.lt_succ_self m) (k + 1) (by omega) x.2 e, mul_zero]
      have hB : ∑ e : Fin (w.rDim k), w.B k (x.1, b) e *
          kowalskiFunctionalOfData pSeq w (w.pVec m x.2 * w.pVec k e) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          rw [ih m (Nat.lt_succ_self m) k (by omega) x.2 e, mul_zero]
      have hC : (if 0 < k then ∑ e : Fin (w.rDim (k - 1)), w.C k (x.1, b) e *
          kowalskiFunctionalOfData pSeq w (w.pVec m x.2 * w.pVec (k - 1) e) else 0) = 0 := by
        split_ifs with hk
        · exact Finset.sum_eq_zero fun e _ ↦ by
            rw [ih m (Nat.lt_succ_self m) (k - 1) (by omega) x.2 e, mul_zero]
        · rfl
      rw [hA, hB, hC, add_zero, add_zero, mul_zero]

private lemma kowalskiFunctionalOfData_pVec_mul_eq_zero_of_ne {d : ℕ}
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (w : KowalskiData pSeq)
    (D : ∀ k : ℕ, Matrix (Fin (w.rDim (k + 1))) (Fin d × Fin (w.rDim k)) ℝ)
    (hD : ∀ k : ℕ, D k * w.A k = 1)
    {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) (a : Fin (w.rDim k₁)) (b : Fin (w.rDim k₂)) :
    kowalskiFunctionalOfData pSeq w (w.pVec k₁ a * w.pVec k₂ b) = 0 := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact kowalskiFunctionalOfData_pVec_mul_eq_zero_of_lt pSeq w D hD k₁ k₂ hlt a b
  · rw [mul_comm]
    exact kowalskiFunctionalOfData_pVec_mul_eq_zero_of_lt pSeq w D hD k₂ k₁ hgt b a

private lemma kowalskiFunctionalOfData_pVec_mul_same {d : ℕ}
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (w : KowalskiData pSeq)
    (D : ∀ k : ℕ, Matrix (Fin (w.rDim (k + 1))) (Fin d × Fin (w.rDim k)) ℝ)
    (hD : ∀ k : ℕ, D k * w.A k = 1) :
    ∀ (n : ℕ) (a b : Fin (w.rDim n)),
      kowalskiFunctionalOfData pSeq w (w.pVec n a * w.pVec n b) =
        kowalskiMomentBlock w.rDim w.C D w.I₀ n a b := by
  intro n
  induction n with
  | zero =>
    intro a b
    have hr : w.rDim 0 = 1 := w.rDim0
    have ha : a = ⟨0, w.rDim0 ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := a.2; omega)
    have hb : b = ⟨0, w.rDim0 ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := b.2; omega)
    subst ha hb
    rw [pVec_zero_eq_one, one_mul, ← w.pSeq0, kowalskiFunctionalOfData_pSeq_zero,
      kowalskiMomentBlock_zero]
  | succ m ihm =>
    intro a b
    rw [kowalskiFunctionalOfData_pVec_succ_mul pSeq w D hD m a (w.pVec (m + 1) b)
      (fun e ↦ kowalskiFunctionalOfData_pVec_mul_eq_zero_of_lt pSeq w D hD m (m + 1)
        (Nat.lt_succ_self m) e b)
      (fun _ e ↦ kowalskiFunctionalOfData_pVec_mul_eq_zero_of_lt pSeq w D hD (m - 1) (m + 1)
        (by omega) e b),
      kowalskiMomentBlock_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (D m a x * ·) ?_
    rw [kowalskiFunctionalOfData_mul_X_pVec]
    have hA : ∑ e : Fin (w.rDim (m + 2)), w.A (m + 1) (x.1, b) e *
        kowalskiFunctionalOfData pSeq w (w.pVec m x.2 * w.pVec (m + 2) e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        rw [kowalskiFunctionalOfData_pVec_mul_eq_zero_of_lt pSeq w D hD m (m + 2)
          (by omega) x.2 e, mul_zero]
    have hB : ∑ e : Fin (w.rDim (m + 1)), w.B (m + 1) (x.1, b) e *
        kowalskiFunctionalOfData pSeq w (w.pVec m x.2 * w.pVec (m + 1) e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        rw [kowalskiFunctionalOfData_pVec_mul_eq_zero_of_lt pSeq w D hD m (m + 1)
          (Nat.lt_succ_self m) x.2 e, mul_zero]
    rw [hA, hB, zero_add, zero_add]
    simp only [Nat.succ_pos, ↓reduceIte]
    rw [blockPerm, Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h_eq : kowalskiFunctionalOfData pSeq w (w.pVec m x.2 * w.pVec (m + 1 - 1) e) =
        kowalskiMomentBlock w.rDim w.C D w.I₀ m x.2 e := ihm x.2 e
    rw [h_eq]
    dsimp only [Matrix.transpose_apply]
    ring

/-- Positivity of `kowalskiFunctional` on `1`: `0 < ℒ 1`. -/
theorem kowalskiFunctional_one_pos {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) :
    0 < kowalskiFunctional pSeq hKow 1 := by
  let w := kowalskiData pSeq hKow
  change 0 < kowalskiFunctionalOfData pSeq w 1
  rw [← w.pSeq0, kowalskiFunctionalOfData_pSeq_zero]
  exact w.I0_posDef.diag_pos

/-- Positivity of `kowalskiFunctional` on `pSeq 0 ^ 2`: `0 < ℒ (pSeq 0 ^ 2)`. -/
theorem kowalskiFunctional_sq_one_pos {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) :
    0 < kowalskiFunctional pSeq hKow (pSeq 0 ^ 2) := by
  rw [(kowalskiData pSeq hKow).pSeq0, one_pow]
  exact kowalskiFunctional_one_pos hKow

/-- `pSeq 0 = 1` extracted from `KowalskiHypothesis pSeq`. -/
theorem kowalskiHypothesis_pSeq_zero {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) : pSeq 0 = 1 :=
  (kowalskiData pSeq hKow).pSeq0

/-- Linear independence of `pSeq` extracted from `KowalskiHypothesis pSeq`. -/
theorem kowalskiHypothesis_linearIndependent {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) : LinearIndependent ℝ pSeq :=
  (kowalskiData pSeq hKow).li

/-- Spanning property of `pSeq` extracted from `KowalskiHypothesis pSeq`. -/
theorem kowalskiHypothesis_span_eq_top {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) : Submodule.span ℝ (Set.range pSeq) = ⊤ :=
  (kowalskiData pSeq hKow).span

/-- Orthogonality against `pSeq 0`: `j ≠ 0 → ℒ (pSeq j * pSeq 0) = 0`. -/
theorem kowalskiFunctional_mul_zero_of_ne_zero {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) {j : ℕ} (hj : j ≠ 0) :
    kowalskiFunctional pSeq hKow (pSeq j * pSeq 0) = 0 := by
  let w := kowalskiData pSeq hKow
  change kowalskiFunctionalOfData pSeq w (pSeq j * pSeq 0) = 0
  rw [w.pSeq0, mul_one]
  exact kowalskiFunctionalOfData_pSeq_ne_zero pSeq w hj

/-- Vanishing on non-zeroth basis polynomials: `j ≠ 0 → ℒ (pSeq j) = 0`. -/
theorem kowalskiFunctional_pSeq_ne_zero {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) {j : ℕ} (hj : j ≠ 0) :
    kowalskiFunctional pSeq hKow (pSeq j) = 0 := by
  have hmul := kowalskiFunctional_mul_zero_of_ne_zero hKow hj
  rwa [kowalskiHypothesis_pSeq_zero hKow, mul_one] at hmul

/-- Any linear functional agreeing with `kowalskiFunctional pSeq hKow` at `1` and vanishing on
`pSeq j` for all `j ≠ 0` equals `kowalskiFunctional pSeq hKow`. -/
theorem kowalskiFunctional_eq_of_basis {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) (L' : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (h0 : L' 1 = kowalskiFunctional pSeq hKow 1)
    (hne : ∀ j : ℕ, j ≠ 0 → L' (pSeq j) = 0) :
    L' = kowalskiFunctional pSeq hKow := by
  let w := kowalskiData pSeq hKow
  refine (kowalskiBasis pSeq w).ext fun i ↦ ?_
  rw [kowalskiBasis, Module.Basis.mk_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rwa [w.pSeq0]
  · rw [hne i hi, kowalskiFunctional_pSeq_ne_zero hKow hi]

/-- **Kowalski Block Orthogonality**: polynomials in distinct degree blocks are orthogonal under
`kowalskiFunctional`: if `(pSeq i).totalDegree ≠ (pSeq j).totalDegree`, then
`ℒ (pSeq i * pSeq j) = 0`. -/
theorem kowalskiFunctional_block_orth {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) :
    ∀ i j : ℕ, (pSeq i).totalDegree ≠ (pSeq j).totalDegree →
      kowalskiFunctional pSeq hKow (pSeq i * pSeq j) = 0 := by
  let w := kowalskiData pSeq hKow
  obtain ⟨D, hD⟩ := exists_left_inv_seq w
  intro i j hij
  obtain ⟨⟨k₁, a₁⟩, rfl⟩ := w.surj i
  obtain ⟨⟨k₂, a₂⟩, rfl⟩ := w.surj j
  change kowalskiFunctionalOfData pSeq w (pSeq (w.idx k₁ a₁) * pSeq (w.idx k₂ a₂)) = 0
  rw [← w.eq_pSeq k₁ a₁, ← w.eq_pSeq k₂ a₂]
  have hk : k₁ ≠ k₂ := fun heq ↦ hij (by
    rw [← w.eq_pSeq k₁ a₁, ← w.eq_pSeq k₂ a₂, w.deg, w.deg, heq])
  exact kowalskiFunctionalOfData_pVec_mul_eq_zero_of_ne pSeq w D hD hk a₁ a₂

/-- **Kowalski Strict Positivity**: for every nonzero polynomial `P : MvPolynomial (Fin d) ℝ`,
`0 < kowalskiFunctional pSeq hKow (P ^ 2)`. -/
theorem kowalskiFunctional_sq_pos {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) {P : MvPolynomial (Fin d) ℝ} (hP : P ≠ 0) :
    0 < kowalskiFunctional pSeq hKow (P ^ 2) := by
  classical
  let w := kowalskiData pSeq hKow
  obtain ⟨D, hD⟩ := exists_left_inv_seq w
  let b : Module.Basis ℕ ℝ (MvPolynomial (Fin d) ℝ) := kowalskiBasis pSeq w
  let e : (Σ k : ℕ, Fin (w.rDim k)) ≃ ℕ :=
    Equiv.ofBijective (fun ka : Σ k : ℕ, Fin (w.rDim k) ↦ w.idx ka.1 ka.2) ⟨w.inj, w.surj⟩
  let c : ℕ →₀ ℝ := b.repr P
  let M : ℕ := c.support.sup fun i ↦ (e.symm i).1
  let α : ∀ k : ℕ, Fin (w.rDim k) → ℝ := fun k a ↦ c (w.idx k a)
  have hP_eq : P =
      ∑ k ∈ Finset.range (M + 1), ∑ a : Fin (w.rDim k), α k a • w.pVec k a := by
    have hrepr : P = ∑ i ∈ c.support, c i • pSeq i := by
      have h1 := (b.linearCombination_repr P).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by
        change c i • (kowalskiBasis pSeq w i) = c i • pSeq i
        rw [kowalskiBasis, Module.Basis.mk_apply])
    have hbij : ∑ i ∈ c.support, c i • pSeq i =
        ∑ ka ∈ c.support.map e.symm.toEmbedding, c (e ka) • pSeq (e ka) := by
      rw [Finset.sum_map]; simp
    have hsub : c.support.map e.symm.toEmbedding ⊆
        (Finset.range (M + 1)).sigma fun k ↦ Finset.univ := by
      intro ka hka; rcases Finset.mem_map.mp hka with ⟨i, hi, rfl⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (e.symm j).1) hi)),
          Finset.mem_univ _⟩
    rw [hrepr, hbij]
    refine (Finset.sum_subset hsub fun ka _ hka ↦ ?_).trans ?_
    · have hnot : e ka ∉ c.support := fun him ↦
        hka (Finset.mem_map.mpr ⟨e ka, him, e.symm_apply_apply ka⟩)
      rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
    · rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [α, e]
        rw [w.eq_pSeq]
        rfl
  let L := kowalskiFunctionalOfData pSeq w
  change 0 < L (P ^ 2)
  have hsq : L (P ^ 2) =
      ∑ k ∈ Finset.range (M + 1),
        star (α k) ⬝ᵥ (kowalskiMomentBlock w.rDim w.C D w.I₀ k *ᵥ α k) := by
    have hP_sq : P ^ 2 = ∑ k₁ ∈ Finset.range (M + 1), ∑ k₂ ∈ Finset.range (M + 1),
        (∑ a₁ : Fin (w.rDim k₁), α k₁ a₁ • w.pVec k₁ a₁) *
        (∑ a₂ : Fin (w.rDim k₂), α k₂ a₂ • w.pVec k₂ a₂) := by
      rw [sq, hP_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.mul_sum _ _ _
    rw [hP_sq, map_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [map_sum, Finset.sum_eq_single k₁]
    · rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      simp only [map_sum, map_smul, smul_eq_mul]
      dsimp only [L]
      simp_rw [kowalskiFunctionalOfData_pVec_mul_same pSeq w D hD]
      simp only [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by ring
    · intro k₂ _ hk21
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ by
        rw [kowalskiFunctionalOfData_pVec_mul_eq_zero_of_ne pSeq w D hD (Ne.symm hk21),
          mul_zero, mul_zero]
    · intro hk1; exact absurd hk₁ hk1
  rw [hsq]
  have hc_ne : c ≠ 0 := fun h0 ↦ hP (b.repr.injective (by simp [c, h0]))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
  obtain ⟨⟨k₀, a₀⟩, rfl⟩ := w.surj i₀
  have hk₀_mem : k₀ ∈ Finset.range (M + 1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    have hle := Finset.le_sup (f := fun i ↦ (e.symm i).1) hi₀
    have heq : (e.symm (w.idx k₀ a₀)).1 = k₀ := e.symm_apply_apply ⟨k₀, a₀⟩ ▸ rfl
    simpa [M, heq] using hle
  have hα₀ : α k₀ ≠ 0 := fun h0 ↦ (Finsupp.mem_support_iff.mp hi₀) (congr_fun h0 a₀)
  exact Finset.sum_pos' (fun k _ ↦ (w.blocks_posDef D hD k).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, hk₀_mem, (w.blocks_posDef D hD k₀).dotProduct_mulVec_pos hα₀⟩

end KowalskiFavardProofs

/-! ### 4. Block Diagonality, `d = 1` Specialization, and Orthonormalization -/

section Orthonormalization

/-- Block-diagonality predicate on `KowalskiHypothesis pSeq`: distinct polynomials of the same
total degree are orthogonal with respect to `kowalskiFunctional pSeq hKow`. -/
def KowalskiBlockDiag {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) : Prop :=
  ∀ i j : ℕ, i ≠ j → (pSeq i).totalDegree = (pSeq j).totalDegree →
    kowalskiFunctional pSeq hKow (pSeq i * pSeq j) = 0

theorem kowalskiBlockDiag_iff {d : ℕ} {pSeq : ℕ → MvPolynomial (Fin d) ℝ}
    (hKow : KowalskiHypothesis pSeq) :
    KowalskiBlockDiag hKow ↔
      ∀ i j : ℕ, i ≠ j → (pSeq i).totalDegree = (pSeq j).totalDegree →
        kowalskiFunctional pSeq hKow (pSeq i * pSeq j) = 0 :=
  Iff.rfl

/-- Under `KowalskiBlockDiag`, `pSeq` is an `IsOrthogonalPolySeq` for
`kowalskiFunctional pSeq hKow`. -/
theorem kowalskiFunctional_isOrthogonalPolySeq_of_blockDiag {d : ℕ}
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (hKow : KowalskiHypothesis pSeq)
    (hdiag : KowalskiBlockDiag hKow) :
    IsOrthogonalPolySeq (kowalskiFunctional pSeq hKow) pSeq := by
  rw [isOrthogonalPolySeq_iff]
  refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · by_cases hdeg : (pSeq i).totalDegree = (pSeq j).totalDegree
    · exact hdiag i j hij hdeg
    · exact kowalskiFunctional_block_orth hKow i j hdeg
  · exact (kowalskiFunctional_sq_pos hKow ((kowalskiData pSeq hKow).li.ne_zero k)).ne'

/-- In dimension `d = 1`, `rank (A k) = rDim (k + 1)` forces `rDim k ≤ 1` for all `k`, so
`KowalskiBlockDiag` holds automatically. -/
theorem kowalskiBlockDiag_of_dim_one {pSeq : ℕ → MvPolynomial (Fin 1) ℝ}
    (hKow : KowalskiHypothesis pSeq) : KowalskiBlockDiag hKow := by
  let w := kowalskiData pSeq hKow
  have hrDim_le : ∀ k : ℕ, w.rDim k ≤ 1 := by
    intro k; induction k with
    | zero => exact w.rDim0.le
    | succ m ihm =>
      have hrank : w.rDim (m + 1) ≤ Fintype.card (Fin 1 × Fin (w.rDim m)) := by
        rw [← w.rankA m]; exact Matrix.rank_le_card_height (w.A m)
      have hrank' : w.rDim (m + 1) ≤ w.rDim m := by
        simpa [Fintype.card_prod, Fintype.card_fin] using hrank
      exact hrank'.trans ihm
  intro i j hij hdeg
  obtain ⟨⟨k₁, a₁⟩, rfl⟩ := w.surj i
  obtain ⟨⟨k₂, a₂⟩, rfl⟩ := w.surj j
  have hk : k₁ = k₂ := by
    rw [← w.eq_pSeq k₁ a₁, ← w.eq_pSeq k₂ a₂, w.deg, w.deg] at hdeg; exact hdeg
  subst hk
  have ha1 : (a₁ : ℕ) = 0 := by have := a₁.isLt; have := hrDim_le k₁; omega
  have ha2 : (a₂ : ℕ) = 0 := by have := a₂.isLt; have := hrDim_le k₁; omega
  exact False.elim (hij (congrArg (w.idx k₁) (Fin.ext (ha1.trans ha2.symm))))

/-- In dimension `d = 1`, `pSeq` is unconditionally an `IsOrthogonalPolySeq` for
`kowalskiFunctional pSeq hKow`. -/
theorem kowalskiFunctional_isOrthogonalPolySeq_dimOne {pSeq : ℕ → MvPolynomial (Fin 1) ℝ}
    (hKow : KowalskiHypothesis pSeq) :
    IsOrthogonalPolySeq (kowalskiFunctional pSeq hKow) pSeq :=
  kowalskiFunctional_isOrthogonalPolySeq_of_blockDiag hKow (kowalskiBlockDiag_of_dim_one hKow)

/-- **Block Orthonormalization**: given `KowalskiHypothesis pSeq` in arbitrary dimension `d`,
diagonalizing each positive-definite moment block yields a complete polynomial basis `pSeq'`
that is orthonormal (hence `IsOrthogonalPolySeq`) with respect to `kowalskiFunctional pSeq hKow`. -/
theorem exists_orthonormalPolySeq_of_kowalski {d : ℕ}
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (hKow : KowalskiHypothesis pSeq) :
    ∃ pSeq' : ℕ → MvPolynomial (Fin d) ℝ,
      IsOrthogonalPolySeq (kowalskiFunctional pSeq hKow) pSeq' ∧
      Submodule.span ℝ (Set.range pSeq') = ⊤ ∧
      ∀ i j : ℕ, kowalskiFunctional pSeq hKow (pSeq' i * pSeq' j) = if i = j then 1 else 0 := by
  classical
  let w := kowalskiData pSeq hKow
  obtain ⟨D, hD⟩ := exists_left_inv_seq w
  let I_mat : ∀ k : ℕ, Matrix (Fin (w.rDim k)) (Fin (w.rDim k)) ℝ :=
    kowalskiMomentBlock w.rDim w.C D w.I₀
  have hPos : ∀ k : ℕ, (I_mat k).PosDef := w.blocks_posDef D hD
  let u : ∀ k : ℕ, OrthonormalBasis (Fin (w.rDim k)) ℝ (EuclideanSpace ℝ (Fin (w.rDim k))) :=
    fun k ↦ (hPos k).isHermitian.eigenvectorBasis
  let lam : ∀ k : ℕ, Fin (w.rDim k) → ℝ := fun k ↦ (hPos k).isHermitian.eigenvalues
  have hlam_pos : ∀ k (a : Fin (w.rDim k)), 0 < lam k a := fun k a ↦ (hPos k).eigenvalues_pos a
  let qVec : ∀ k : ℕ, Fin (w.rDim k) → MvPolynomial (Fin d) ℝ :=
    fun k a ↦ ∑ c : Fin (w.rDim k), ((Real.sqrt (lam k a))⁻¹ * (u k a).ofLp c) • w.pVec k c
  let e : (Σ k : ℕ, Fin (w.rDim k)) ≃ ℕ :=
    Equiv.ofBijective (fun ka : Σ k : ℕ, Fin (w.rDim k) ↦ w.idx ka.1 ka.2) ⟨w.inj, w.surj⟩
  let pSeq' : ℕ → MvPolynomial (Fin d) ℝ := fun i ↦ qVec (e.symm i).1 (e.symm i).2
  have hq_orth : ∀ k₁ k₂ (a : Fin (w.rDim k₁)) (b : Fin (w.rDim k₂)),
      kowalskiFunctional pSeq hKow (qVec k₁ a * qVec k₂ b) =
        if h : k₁ = k₂ then (if a = h ▸ b then 1 else 0) else 0 := by
    intro k₁ k₂ a b
    change kowalskiFunctionalOfData pSeq w (qVec k₁ a * qVec k₂ b) = _
    by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceDIte]
      have hmul : kowalskiFunctionalOfData pSeq w (qVec k₁ a * qVec k₁ b) =
          (Real.sqrt (lam k₁ a))⁻¹ * (Real.sqrt (lam k₁ b))⁻¹ *
            ((u k₁ a).ofLp ⬝ᵥ (I_mat k₁ *ᵥ (u k₁ b).ofLp)) := by
        dsimp [qVec]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
        simp only [map_sum, map_smul, smul_eq_mul,
          kowalskiFunctionalOfData_pVec_mul_same pSeq w D hD]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
        dsimp only [I_mat]
        ring
      have heig : I_mat k₁ *ᵥ (u k₁ b).ofLp = lam k₁ b • (u k₁ b).ofLp :=
        (hPos k₁).isHermitian.mulVec_eigenvectorBasis b
      have hdot : (u k₁ a).ofLp ⬝ᵥ (u k₁ b).ofLp = if a = b then 1 else 0 := by
        have hinner : ⟪u k₁ b, u k₁ a⟫ = (u k₁ a).ofLp ⬝ᵥ (u k₁ b).ofLp := by
          simp [EuclideanSpace.inner_eq_star_dotProduct]
        rw [← hinner, orthonormal_iff_ite.mp (u k₁).orthonormal]
        simp [eq_comm]
      rw [hmul, heig, dotProduct_smul, smul_eq_mul, hdot]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, mul_one]
        calc (Real.sqrt (lam k₁ a))⁻¹ * (Real.sqrt (lam k₁ a))⁻¹ * lam k₁ a
            = (Real.sqrt (lam k₁ a) * Real.sqrt (lam k₁ a))⁻¹ * lam k₁ a := by
                rw [mul_inv]
          _ = (lam k₁ a)⁻¹ * lam k₁ a := by rw [Real.mul_self_sqrt (hlam_pos k₁ a).le]
          _ = 1 := inv_mul_cancel₀ (hlam_pos k₁ a).ne'
      · simp [hab]
    · simp only [hk, ↓reduceDIte]; dsimp [qVec]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun c₁ _ ↦ Finset.sum_eq_zero fun c₂ _ ↦ by
        rw [kowalskiFunctionalOfData_pVec_mul_eq_zero_of_ne pSeq w D hD hk c₁ c₂, mul_zero,
          mul_zero]
  have hortho : ∀ i j : ℕ,
      kowalskiFunctional pSeq hKow (pSeq' i * pSeq' j) = if i = j then 1 else 0 := by
    intro i j; dsimp [pSeq']
    rw [hq_orth]
    rcases hsi : e.symm i with ⟨k₁, a₁⟩; rcases hsj : e.symm j with ⟨k₂, a₂⟩
    by_cases hij : i = j
    · subst hij
      have hst : k₁ = k₂ ∧ HEq a₁ a₂ := by
        have h12 : (⟨k₁, a₁⟩ : Σ k, Fin (w.rDim k)) = ⟨k₂, a₂⟩ := hsi.symm.trans hsj
        exact ⟨congrArg Sigma.fst h12, (Sigma.ext_iff.mp h12).2⟩
      rcases hst with ⟨rfl, ha⟩
      cases eq_of_heq ha
      simp
    · have hne : (⟨k₁, a₁⟩ : Σ k, Fin (w.rDim k)) ≠ ⟨k₂, a₂⟩ := by
        rw [← hsi, ← hsj]
        exact e.symm.injective.ne hij
      simp only [hij, ↓reduceIte]
      by_cases hk : k₁ = k₂
      · subst hk
        have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg (Sigma.mk k₁) h)
        simp [ha]
      · simp [hk]
  have horth : IsOrthogonalPolySeq (kowalskiFunctional pSeq hKow) pSeq' := by
    rw [isOrthogonalPolySeq_iff]
    exact ⟨fun i j hij ↦ by simp [hortho i j, hij],
      fun k ↦ by simp [sq, hortho k k]⟩
  have hspan : Submodule.span ℝ (Set.range pSeq') = ⊤ := by
    rw [eq_top_iff, ← w.span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨⟨k, c⟩, rfl⟩ := w.surj i
    rw [← w.eq_pSeq k c]
    have hsingle : EuclideanSpace.single c (1 : ℝ) =
        ∑ a : Fin (w.rDim k), ((u k a).ofLp c) • u k a := by
      refine ((u k).sum_repr' (EuclideanSpace.single c (1 : ℝ))).symm.trans
        (Finset.sum_congr rfl fun a _ ↦ ?_)
      congr 1
      simp [EuclideanSpace.inner_single_right]
    have hcoord : ∀ c' : Fin (w.rDim k),
        (∑ a : Fin (w.rDim k), (u k a).ofLp c * (u k a).ofLp c') =
          if c' = c then 1 else 0 := fun c' ↦ by
      have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin (w.rDim k)) ↦ v.ofLp c') hsingle
      simp only [EuclideanSpace.single, PiLp.single_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hpt
      exact hpt.symm
    have hpVec_eq : w.pVec k c =
        ∑ a : Fin (w.rDim k), (Real.sqrt (lam k a) * (u k a).ofLp c) • qVec k a := by
      dsimp [qVec]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hinner : ∀ c' : Fin (w.rDim k),
          (∑ a : Fin (w.rDim k),
            Real.sqrt (lam k a) * (u k a).ofLp c * ((Real.sqrt (lam k a))⁻¹ * (u k a).ofLp c')) =
            if c' = c then 1 else 0 := fun c' ↦ by
        rw [← hcoord c']
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hs_ne : Real.sqrt (lam k a) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos k a)).ne'
        rw [mul_assoc, mul_left_comm ((u k a).ofLp c), ← mul_assoc (Real.sqrt (lam k a)),
          mul_inv_cancel₀ hs_ne, one_mul]
      simp_rw [← Finset.sum_smul, hinner]; simp
    rw [hpVec_eq]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨e ⟨k, a⟩, by dsimp [pSeq']; rw [e.symm_apply_apply]⟩
  exact ⟨pSeq', horth, hspan, hortho⟩

end Orthonormalization

end Papers.arxiv_2406_12264
