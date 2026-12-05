module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2402_13090.Hankel

/-!
# Toeplitz-Like Permutation and Circulant Block-Toeplitz Embedding of Hankel Matrices

This module formalizes Section 3.1 (`\label{sec:dft}`, `main.tex`, lines 207–243) of Philipp
Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and memory-efficient
optimization for large-scale data-driven predictive control"* (`arXiv:2402.13090v1`), developing
the combined trajectory signal, block row-reversal Toeplitz-like permutation, and circulant
block-Toeplitz embedding of block Hankel-like matrices:

1. **Combined trajectory signal**: `combinedSignal` stacking state and input trajectories
   $w_k = [\tilde{x}_k^\top \;\; \tilde{u}_k^\top]^\top \in \mathbb{R}^{n+m}$ together with
   `combinedRowEquiv` and `submatrix_blockHankel_combinedSignal`, identifying the reindexed
   Hankel-like matrix $H_L(w_N)$ with the vertically stacked blocks
   `Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde)`.
2. **Row-reversal permutation and Toeplitz-like matrix**: `blockReversePerm` and
   `toeplitzLikeMatrix`, establishing symmetry, involutivity (`blockReversePerm_mul_self`), Hankel
   recovery (`blockReversePerm_mul_toeplitzLikeMatrix`), and explicit entrywise evaluation
   (`toeplitzLikeMatrix_apply_of_le`).
3. **Circulant block-Toeplitz embedding**: `shiftedSignal`, `circulantBlockToeplitz` (together with
   its channel-fiber identification `circulantBlockToeplitz_fiber_eq_transpose_circulant` via
   `Matrix.circulant`), `rowTruncMatrix`, and `colPadMatrix`, establishing the structural embedding
   $T = [I_{Ld} \;\; 0] \, C \, [I_{N-L+1} \;\; 0]^\top$
   (`toeplitzLikeMatrix_eq_trunc_circulant_pad`) and the full Hankel embedding
   (`blockHankel_eq_perm_trunc_circulant_pad`).

## Main declarations

- `Papers.«arxiv-2402.13090».combinedSignal`, `Papers.«arxiv-2402.13090».combinedRowEquiv`,
  `Papers.«arxiv-2402.13090».submatrix_blockHankel_combinedSignal`.
- `Papers.«arxiv-2402.13090».blockReversePerm`, `Papers.«arxiv-2402.13090».toeplitzLikeMatrix`,
  `Papers.«arxiv-2402.13090».blockReversePerm_transpose`,
  `Papers.«arxiv-2402.13090».blockReversePerm_mul_self`,
  `Papers.«arxiv-2402.13090».blockReversePerm_mul_toeplitzLikeMatrix`,
  `Papers.«arxiv-2402.13090».toeplitzLikeMatrix_apply_of_le`.
- `Papers.«arxiv-2402.13090».shiftedSignal`, `Papers.«arxiv-2402.13090».circulantBlockToeplitz`,
  `Papers.«arxiv-2402.13090».circulantBlockToeplitz_eq_shiftedSignal_sub`,
  `Papers.«arxiv-2402.13090».circulantBlockToeplitz_fiber_eq_transpose_circulant`,
  `Papers.«arxiv-2402.13090».rowTruncMatrix`, `Papers.«arxiv-2402.13090».colPadMatrix`,
  `Papers.«arxiv-2402.13090».toeplitzLikeMatrix_eq_trunc_circulant_pad`,
  `Papers.«arxiv-2402.13090».blockHankel_eq_perm_trunc_circulant_pad`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`), Section 3 (`\label{sec:dft}`):
- Combined signal $w_k$ (`main.tex:208–210`): `combinedSignal`, `combinedRowEquiv`,
  `submatrix_blockHankel_combinedSignal`.
- Row-reversal permutation and Toeplitz-like matrix $T$ (`\label{eq:perm}`, `main.tex:214–226`):
  `blockReversePerm`, `toeplitzLikeMatrix`, `blockReversePerm_transpose`,
  `blockReversePerm_mul_self`, `blockReversePerm_mul_toeplitzLikeMatrix`,
  `toeplitzLikeMatrix_apply_of_le`.
- Circulant block-Toeplitz embedding $C$ (`main.tex:226–243`): `shiftedSignal`,
  `circulantBlockToeplitz`, `circulantBlockToeplitz_fiber_eq_transpose_circulant`,
  `rowTruncMatrix`, `colPadMatrix`, `toeplitzLikeMatrix_eq_trunc_circulant_pad`,
  `blockHankel_eq_perm_trunc_circulant_pad`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Matrix

/-! ### 1. Combined state-input signal and stacked block Hankel matrix -/

section CombinedSignal

/-- Combined state-input signal $w_k = [\tilde{x}_k^\top \;\; \tilde{u}_k^\top]^\top$ in
$\mathbb{R}^{n+m}$ formed by concatenating $\tilde{x}_k \in \mathbb{R}^n$ and
$\tilde{u}_k \in \mathbb{R}^m$ at each time step $k \in \mathrm{Fin}\,N$. -/
def combinedSignal {N n m : ℕ} (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    Fin N → Fin (n + m) → ℝ :=
  fun k ↦ Fin.append (xTilde k) (uTilde k)

/-- Definitional characterization of `combinedSignal`. -/
theorem combinedSignal_def {N n m : ℕ} (xTilde : Fin N → Fin n → ℝ)
    (uTilde : Fin N → Fin m → ℝ) :
    combinedSignal xTilde uTilde = fun k ↦ Fin.append (xTilde k) (uTilde k) :=
  rfl

@[simp, grind =]
lemma combinedSignal_castAdd {N n m : ℕ} (xTilde : Fin N → Fin n → ℝ)
    (uTilde : Fin N → Fin m → ℝ) (k : Fin N) (r : Fin n) :
    combinedSignal xTilde uTilde k (Fin.castAdd m r) = xTilde k r :=
  Fin.append_left (xTilde k) (uTilde k) r

@[simp, grind =]
lemma combinedSignal_natAdd {N n m : ℕ} (xTilde : Fin N → Fin n → ℝ)
    (uTilde : Fin N → Fin m → ℝ) (k : Fin N) (s : Fin m) :
    combinedSignal xTilde uTilde k (Fin.natAdd n s) = uTilde k s :=
  Fin.append_right (xTilde k) (uTilde k) s

/-- Explicit row equivalence identifying stacked state-input block indices
$(\mathrm{Fin}\,L \times \mathrm{Fin}\,n) \oplus (\mathrm{Fin}\,L \times \mathrm{Fin}\,m)$
with $\mathrm{Fin}\,L \times \mathrm{Fin}\,(n + m)$. -/
def combinedRowEquiv (L n m : ℕ) : (Fin L × Fin n) ⊕ (Fin L × Fin m) ≃ Fin L × Fin (n + m) :=
  (Equiv.prodSumDistrib (Fin L) (Fin n) (Fin m)).symm.trans
    ((Equiv.refl (Fin L)).prodCongr finSumFinEquiv)

/-- Definitional characterization of `combinedRowEquiv`. -/
theorem combinedRowEquiv_def (L n m : ℕ) :
    combinedRowEquiv L n m =
      (Equiv.prodSumDistrib (Fin L) (Fin n) (Fin m)).symm.trans
        ((Equiv.refl (Fin L)).prodCongr finSumFinEquiv) :=
  rfl

@[simp, grind =]
lemma combinedRowEquiv_apply_inl (L n m : ℕ) (p : Fin L × Fin n) :
    combinedRowEquiv L n m (Sum.inl p) = (p.1, Fin.castAdd m p.2) :=
  rfl

@[simp, grind =]
lemma combinedRowEquiv_apply_inr (L n m : ℕ) (q : Fin L × Fin m) :
    combinedRowEquiv L n m (Sum.inr q) = (q.1, Fin.natAdd n q.2) :=
  rfl

@[simp, grind =]
lemma combinedRowEquiv_symm_castAdd (L n m : ℕ) (i : Fin L) (r : Fin n) :
    (combinedRowEquiv L n m).symm (i, Fin.castAdd m r) = Sum.inl (i, r) := by
  simp [combinedRowEquiv_def]

@[simp, grind =]
lemma combinedRowEquiv_symm_natAdd (L n m : ℕ) (i : Fin L) (s : Fin m) :
    (combinedRowEquiv L n m).symm (i, Fin.natAdd n s) = Sum.inr (i, s) := by
  simp [combinedRowEquiv_def]

/-- Reindexing the rows of $H_L(w_N)$ along `combinedRowEquiv` recovers the vertically stacked
block Hankel matrix $\begin{bmatrix} H_L(\tilde{x}_N) \\ H_L(\tilde{u}_N) \end{bmatrix}$. -/
theorem submatrix_blockHankel_combinedSignal {N L n m : ℕ}
    (xTilde : Fin N → Fin n → ℝ) (uTilde : Fin N → Fin m → ℝ) :
    (blockHankel L (combinedSignal xTilde uTilde)).submatrix (combinedRowEquiv L n m) id =
      Matrix.fromRows (blockHankel L xTilde) (blockHankel L uTilde) := by
  ext p j
  rcases p with ⟨i, r⟩ | ⟨i, s⟩
  · simp only [submatrix_apply, id_eq, combinedRowEquiv_apply_inl, fromRows_apply_inl,
      blockHankel_apply]
    split_ifs <;> simp
  · simp only [submatrix_apply, id_eq, combinedRowEquiv_apply_inr, fromRows_apply_inr,
      blockHankel_apply]
    split_ifs <;> simp

end CombinedSignal

/-! ### 2. Row-reversal permutation and Toeplitz-like matrix -/

section BlockReversePerm

/-- Block row-reversal permutation matrix on $\mathrm{Fin}\,L \times \mathrm{Fin}\,d$ reversing
the order of the $L$ blocks of size $d$ while preserving coordinates within each block. -/
def blockReversePerm (L d : ℕ) : Matrix (Fin L × Fin d) (Fin L × Fin d) ℝ :=
  Matrix.of fun (i, r) (k, s) ↦ if i.val + k.val + 1 = L ∧ r = s then 1 else 0

/-- Definitional characterization of `blockReversePerm`. -/
theorem blockReversePerm_def (L d : ℕ) :
    blockReversePerm L d =
      Matrix.of fun (i, r) (k, s) ↦ if i.val + k.val + 1 = L ∧ r = s then 1 else 0 :=
  rfl

@[simp, grind =]
lemma blockReversePerm_apply (L d : ℕ) (p q : Fin L × Fin d) :
    blockReversePerm L d p q = if p.1.val + q.1.val + 1 = L ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- Symmetry of the block row-reversal permutation matrix:
`(blockReversePerm L d)ᵀ = blockReversePerm L d`. -/
@[simp]
theorem blockReversePerm_transpose (L d : ℕ) :
    (blockReversePerm L d)ᵀ = blockReversePerm L d := by
  ext ⟨i, r⟩ ⟨k, s⟩
  simp only [transpose_apply, blockReversePerm_apply]
  refine if_congr ?_ rfl rfl
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩⟩

/-- Vector multiplication by `blockReversePerm L d` reverses the $L$ blocks of size $d$. -/
theorem blockReversePerm_mulVec {L d : ℕ} (v : Fin L × Fin d → ℝ) :
    blockReversePerm L d *ᵥ v =
      fun p ↦ v (⟨L - 1 - p.1.val, by have := p.1.isLt; omega⟩, p.2) := by
  ext ⟨i, r⟩
  have hi := i.isLt
  let i' : Fin L := ⟨L - 1 - i.val, by omega⟩
  have hi' : i'.val = L - 1 - i.val := rfl
  rw [mulVec, dotProduct, Fintype.sum_eq_single (i', r)]
  · simp [hi', show i.val + (L - 1 - i.val) + 1 = L by omega]; rfl
  · intro ⟨q1, q2⟩ hq
    have hne : ¬ (i.val + q1.val + 1 = L ∧ r = q2) := fun ⟨h1, h2⟩ ↦
      hq (Prod.ext (Fin.ext (show q1.val = i'.val by rw [hi']; omega)) h2.symm)
    simp [hne]

/-- Left multiplication by `blockReversePerm L d` reverses the block row index. -/
theorem blockReversePerm_mul_apply {L d : ℕ} {J : Type*}
    (M : Matrix (Fin L × Fin d) J ℝ) (i : Fin L) (r : Fin d) (j : J) :
    (blockReversePerm L d * M) (i, r) j =
      M (⟨L - 1 - i.val, by have := i.isLt; omega⟩, r) j :=
  congr_fun (blockReversePerm_mulVec (fun q ↦ M q j)) (i, r)

/-- Involutivity of the block row-reversal permutation matrix:
`blockReversePerm L d * blockReversePerm L d = 1`. -/
@[simp]
theorem blockReversePerm_mul_self (L d : ℕ) :
    blockReversePerm L d * blockReversePerm L d = 1 := by
  ext ⟨i, r⟩ ⟨k, s⟩
  have hi := i.isLt
  rw [blockReversePerm_mul_apply, blockReversePerm_apply, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  change L - 1 - i.val + k.val + 1 = L ∧ r = s ↔ (i, r) = (k, s)
  exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext (Fin.ext (show i.val = k.val by omega)) h2,
    fun h ↦ ⟨by have h1 := congrArg (fun p : Fin L × Fin d ↦ p.1.val) h; dsimp at h1; omega,
      congrArg Prod.snd h⟩⟩

/-- Toeplitz-like matrix $T = \Pi \, H_L(w_N)$ obtained by reversing the block rows of
`blockHankel L w`. -/
def toeplitzLikeMatrix {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → ℝ) :
    Matrix (Fin L × Fin d) (Fin (N - L + 1)) ℝ :=
  blockReversePerm L d * blockHankel L w

/-- Definitional characterization of `toeplitzLikeMatrix`. -/
theorem toeplitzLikeMatrix_def {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → ℝ) :
    toeplitzLikeMatrix L w = blockReversePerm L d * blockHankel L w :=
  rfl

@[simp, grind =]
lemma toeplitzLikeMatrix_apply {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → ℝ)
    (p : Fin L × Fin d) (j : Fin (N - L + 1)) :
    toeplitzLikeMatrix L w p j =
      blockHankel L w (⟨L - 1 - p.1.val, by have := p.1.isLt; omega⟩, p.2) j :=
  blockReversePerm_mul_apply (blockHankel L w) p.1 p.2 j

/-- Recovering the block Hankel matrix $H_L(w_N)$ from `toeplitzLikeMatrix L w` via left
multiplication by `blockReversePerm L d`. -/
theorem blockReversePerm_mul_toeplitzLikeMatrix {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → ℝ) :
    blockReversePerm L d * toeplitzLikeMatrix L w = blockHankel L w := by
  rw [toeplitzLikeMatrix_def, ← Matrix.mul_assoc, blockReversePerm_mul_self, Matrix.one_mul]

/-- Explicit entrywise formula for `toeplitzLikeMatrix L w` when $1 \le L \le N$: the `((i, r), j)`
entry equals $w_{L - 1 - i + j, r}$. -/
theorem toeplitzLikeMatrix_apply_of_le {N d L : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N)
    (w : Fin N → Fin d → ℝ) (i : Fin L) (r : Fin d) (j : Fin (N - L + 1)) :
    toeplitzLikeMatrix L w (i, r) j =
      w ⟨L - 1 - i.val + j.val,
        by have hi := i.isLt; have hj := j.isLt; have hLa := Nat.sub_add_cancel hL; omega⟩ r := by
  rw [toeplitzLikeMatrix_apply, blockHankel_apply_of_le hLN]

end BlockReversePerm

/-! ### 3. Circulant block-Toeplitz embedding, truncation, and padding -/

section CirculantEmbedding

/-- Cyclically shifted signal $p \mapsto w_{(L - 1) + p \bmod N}$ forming the first row (and
reversed first column) of the circulant block-Toeplitz matrix $C$. -/
def shiftedSignal {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    Fin N → Fin d → ℝ :=
  fun p ↦ w (Fin.ofNat N (L - 1) + p)

/-- Definitional characterization of `shiftedSignal`. -/
theorem shiftedSignal_def {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    shiftedSignal L w = fun p ↦ w (Fin.ofNat N (L - 1) + p) :=
  rfl

@[simp, grind =]
lemma shiftedSignal_apply {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ)
    (p : Fin N) (r : Fin d) :
    shiftedSignal L w p r = w (Fin.ofNat N (L - 1) + p) r :=
  rfl

/-- Circulant block-Toeplitz matrix $C \in \mathbb{R}^{(N \times d) \times N}$ embedding
`toeplitzLikeMatrix L w`, with entry $((i, r), j) \mapsto w_{(L - 1) - i + j \bmod N, r}$. -/
def circulantBlockToeplitz {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    Matrix (Fin N × Fin d) (Fin N) ℝ :=
  Matrix.of fun (i, r) j ↦ w (Fin.ofNat N (L - 1) - i + j) r

/-- Definitional characterization of `circulantBlockToeplitz`. -/
theorem circulantBlockToeplitz_def {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    circulantBlockToeplitz L w =
      Matrix.of fun (i, r) j ↦ w (Fin.ofNat N (L - 1) - i + j) r :=
  rfl

@[simp, grind =]
lemma circulantBlockToeplitz_apply {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ)
    (p : Fin N × Fin d) (j : Fin N) :
    circulantBlockToeplitz L w p j = w (Fin.ofNat N (L - 1) - p.1 + j) p.2 :=
  rfl

/-- Expressing entries of `circulantBlockToeplitz` in terms of `shiftedSignal` at difference index
`j - i` in `Fin N`. -/
theorem circulantBlockToeplitz_eq_shiftedSignal_sub {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) (i : Fin N) (r : Fin d) (j : Fin N) :
    circulantBlockToeplitz L w (i, r) j = shiftedSignal L w (j - i) r := by
  simp only [circulantBlockToeplitz_apply, shiftedSignal_apply]
  exact congrArg (fun k ↦ w k r) (by abel)

/-- Canonical bridge to `Matrix.circulant`: for each channel coordinate $r \in \mathrm{Fin}\,d$,
the $N \times N$ channel slice $i, j \mapsto C_{(i, r), j}$ of `circulantBlockToeplitz L w` equals
the transpose of `Matrix.circulant (fun p ↦ shiftedSignal L w p r)`. -/
theorem circulantBlockToeplitz_fiber_eq_transpose_circulant {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) (r : Fin d) :
    Matrix.of (fun i j : Fin N ↦ circulantBlockToeplitz L w (i, r) j) =
      (Matrix.circulant (fun p : Fin N ↦ shiftedSignal L w p r))ᵀ := by
  ext i j
  rw [of_apply, circulantBlockToeplitz_eq_shiftedSignal_sub, transpose_apply,
    Matrix.circulant_apply]

/-- Row-truncation matrix $[I_{Ld} \;\; 0]$ extracting the leading $L$ blocks of size $d$ from
$\mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/
def rowTruncMatrix (L N d : ℕ) : Matrix (Fin L × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun (i, r) (k, s) ↦ if i.val = k.val ∧ r = s then 1 else 0

/-- Definitional characterization of `rowTruncMatrix`. -/
theorem rowTruncMatrix_def (L N d : ℕ) :
    rowTruncMatrix L N d =
      Matrix.of fun (i, r) (k, s) ↦ if i.val = k.val ∧ r = s then 1 else 0 :=
  rfl

@[simp, grind =]
lemma rowTruncMatrix_apply (L N d : ℕ) (p : Fin L × Fin d) (q : Fin N × Fin d) :
    rowTruncMatrix L N d p q = if p.1.val = q.1.val ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- Left multiplication by `rowTruncMatrix L N d` restricts row blocks to indices `< L` when
$L \le N$. -/
theorem rowTruncMatrix_mul_apply {L N d : ℕ} {J : Type*} (hLN : L ≤ N)
    (M : Matrix (Fin N × Fin d) J ℝ) (i : Fin L) (r : Fin d) (j : J) :
    (rowTruncMatrix L N d * M) (i, r) j = M (⟨i.val, Nat.lt_of_lt_of_le i.isLt hLN⟩, r) j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨i.val, Nat.lt_of_lt_of_le i.isLt hLN⟩, r)]
  · simp
  · intro q hq
    have hne : ¬ (i.val = q.1.val ∧ r = q.2) := fun ⟨h1, h2⟩ ↦
      hq (Prod.ext (Fin.ext h1.symm) h2.symm)
    simp [hne]

/-- Vector multiplication by `rowTruncMatrix L N d` truncates to the leading $L$ blocks when
$L \le N$. -/
theorem rowTruncMatrix_mulVec {L N d : ℕ} (hLN : L ≤ N) (v : Fin N × Fin d → ℝ) :
    rowTruncMatrix L N d *ᵥ v =
      fun p ↦ v (⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt hLN⟩, p.2) := by
  ext ⟨i, r⟩
  rw [mulVec, dotProduct, Fintype.sum_eq_single (⟨i.val, Nat.lt_of_lt_of_le i.isLt hLN⟩, r)]
  · simp
  · intro q hq
    have hne : ¬ (i.val = q.1.val ∧ r = q.2) := fun ⟨h1, h2⟩ ↦
      hq (Prod.ext (Fin.ext h1.symm) h2.symm)
    simp [hne]

/-- Multiplying by `(rowTruncMatrix L N d)ᵀ` zero-pads a length-$Ld$ vector to length $Nd$. -/
theorem transpose_rowTruncMatrix_mulVec {L N d : ℕ} (y : Fin L × Fin d → ℝ) :
    (rowTruncMatrix L N d)ᵀ *ᵥ y =
      fun q ↦ if hq : q.1.val < L then y (⟨q.1.val, hq⟩, q.2) else 0 := by
  ext ⟨k, s⟩
  rw [mulVec, dotProduct]
  by_cases hk : k.val < L
  · rw [dite_eq_left hk, Fintype.sum_eq_single (⟨k.val, hk⟩, s)]
    · simp
    · intro p hp
      have hne : ¬ (p.1.val = k.val ∧ p.2 = s) := fun ⟨h1, h2⟩ ↦
        hp (Prod.ext (Fin.ext h1) h2)
      simp [hne]
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : p.1.val ≠ k.val := by have := p.1.isLt; omega
    simp [hne]

/-- Column zero-padding matrix $[I_{N-L+1} \;\; 0]^\top \in \mathbb{R}^{N \times (N - L + 1)}$
embedding $\mathbb{R}^{N - L + 1}$ into the leading coordinates of $\mathbb{R}^N$. -/
def colPadMatrix (L N : ℕ) : Matrix (Fin N) (Fin (N - L + 1)) ℝ :=
  Matrix.of fun k j ↦ if k.val = j.val then 1 else 0

/-- Definitional characterization of `colPadMatrix`. -/
theorem colPadMatrix_def (L N : ℕ) :
    colPadMatrix L N = Matrix.of fun k j ↦ if k.val = j.val then 1 else 0 :=
  rfl

@[simp, grind =]
lemma colPadMatrix_apply (L N : ℕ) (k : Fin N) (j : Fin (N - L + 1)) :
    colPadMatrix L N k j = if k.val = j.val then 1 else 0 :=
  rfl

/-- Right multiplication by `colPadMatrix L N` extracts the leading $N - L + 1$ columns when
$1 \le L \le N$. -/
theorem mul_colPadMatrix_apply {I : Type*} {L N : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N)
    (M : Matrix I (Fin N) ℝ) (x : I) (j : Fin (N - L + 1)) :
    (M * colPadMatrix L N) x j = M x ⟨j.val, by have := j.isLt; omega⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨j.val, by have := j.isLt; omega⟩]
  · simp
  · intro k hk
    have hne : k.val ≠ j.val := fun h ↦ hk (Fin.ext h)
    simp [hne]

/-- Vector multiplication by `colPadMatrix L N` zero-pads a vector in $\mathbb{R}^{N - L + 1}$ to
$\mathbb{R}^N$. -/
theorem colPadMatrix_mulVec {L N : ℕ} (z : Fin (N - L + 1) → ℝ) :
    colPadMatrix L N *ᵥ z = fun k ↦ if hk : k.val < N - L + 1 then z ⟨k.val, hk⟩ else 0 := by
  ext k
  rw [mulVec, dotProduct]
  by_cases hk : k.val < N - L + 1
  · rw [dite_eq_left hk, Fintype.sum_eq_single ⟨k.val, hk⟩]
    · simp
    · intro j hj
      have hne : k.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k.val ≠ j.val := by have := j.isLt; omega
    simp [hne]

/-- Vector multiplication by `(colPadMatrix L N)ᵀ` truncates a vector in $\mathbb{R}^N$ to its
leading $N - L + 1$ entries when $1 \le L \le N$. -/
theorem transpose_colPadMatrix_mulVec {L N : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N)
    (v : Fin N → ℝ) :
    (colPadMatrix L N)ᵀ *ᵥ v = fun j ↦ v ⟨j.val, by have := j.isLt; omega⟩ := by
  ext j
  rw [mulVec, dotProduct, Fintype.sum_eq_single ⟨j.val, by have := j.isLt; omega⟩]
  · simp
  · intro k hk
    have hne : k.val ≠ j.val := fun h ↦ hk (Fin.ext h)
    simp [hne]

private lemma fin_shifted_sub_add_eq {N L : ℕ} [NeZero N] (hL : 1 ≤ L) (hLN : L ≤ N)
    (i : Fin L) (j : Fin (N - L + 1)) :
    Fin.ofNat N (L - 1) - ⟨i.val, Nat.lt_of_lt_of_le i.isLt hLN⟩ +
        ⟨j.val, by have := j.isLt; omega⟩ =
      ⟨L - 1 - i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ := by
  have hi := i.isLt
  have hj := j.isLt
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add]
  apply Fin.ext
  change ((Fin.ofNat N (L - 1)).val + j.val) % N = ((L - 1 - i.val + j.val) + i.val) % N
  have hLval : (Fin.ofNat N (L - 1)).val = L - 1 := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hLval, show L - 1 - i.val + j.val + i.val = L - 1 + j.val by omega]

/-- Structural embedding of the Toeplitz-like matrix $T$ into the circulant block-Toeplitz
matrix $C$: $T = [I_{Ld} \;\; 0] \, C \, [I_{N-L+1} \;\; 0]^\top$ for $1 \le L \le N$. -/
theorem toeplitzLikeMatrix_eq_trunc_circulant_pad {N d L : ℕ} [NeZero N]
    (hL : 1 ≤ L) (hLN : L ≤ N) (w : Fin N → Fin d → ℝ) :
    toeplitzLikeMatrix L w =
      rowTruncMatrix L N d * circulantBlockToeplitz L w * colPadMatrix L N := by
  ext ⟨i, r⟩ j
  rw [toeplitzLikeMatrix_apply_of_le hL hLN, Matrix.mul_assoc,
    rowTruncMatrix_mul_apply hLN, mul_colPadMatrix_apply hL hLN,
    circulantBlockToeplitz_apply]
  dsimp
  exact congrArg (fun p ↦ w p r) (fin_shifted_sub_add_eq hL hLN i j).symm

/-- Full structural factorization of the block Hankel matrix $H_L(w_N)$ via row-reversal
permutation, row truncation, circulant block-Toeplitz embedding, and column zero-padding. -/
theorem blockHankel_eq_perm_trunc_circulant_pad {N d L : ℕ} [NeZero N]
    (hL : 1 ≤ L) (hLN : L ≤ N) (w : Fin N → Fin d → ℝ) :
    blockHankel L w =
      blockReversePerm L d * rowTruncMatrix L N d * circulantBlockToeplitz L w *
        colPadMatrix L N := by
  rw [← blockReversePerm_mul_toeplitzLikeMatrix L w,
    toeplitzLikeMatrix_eq_trunc_circulant_pad hL hLN w,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

end CirculantEmbedding

end Papers.arxiv_2402_13090
