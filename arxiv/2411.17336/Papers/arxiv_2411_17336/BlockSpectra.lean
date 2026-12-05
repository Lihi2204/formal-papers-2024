module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Block Matrix Characteristic Polynomials and Spectra for Swarmalator Jacobians

This module derives the exact characteristic polynomials and eigenvalue root multisets of the
structured Jacobian blocks appearing in the linear stability analysis of Anwar, Ghosh, and
O'Keeffe (`arXiv:2411.17336v1`, Section IV), building on the Adiga–Rakshith block determinant
identity `Matrix.IsSymm.charpoly_fromBlocks_smul_allOnes` from
`PaperLib.LinearAlgebra.TraceNorm.RegularBlock`:

1. **Uniform coupling matrices `uniformCouplingMatrix n a b`**: $n \times n$ real symmetric
   matrices with diagonal entries `a` and off-diagonal entries `b`, having constant row sum
   `a + (n - 1) * b` and characteristic polynomial
   $(X - (a + (n - 1) b)) (X - (a - b))^{n - 1}$ for $n > 0$.
2. **Pinned-state Jacobian blocks (`Mpinned`, `pinned_A0`, `pinned_A1`)**:
   - Spatial block $M_0$: eigenvalues $0$ (multiplicity $1$) and $-1$ (multiplicity $N - 1$).
   - $p$-dimensional phase block $M_1$: eigenvalues $-F$ (multiplicity $1$) and $-F - p K$
     (multiplicity $N - 1$).
3. **Two-cluster coupling matrices `twoClusterCouplingMatrix m a₁ a₂ b c`**: $(2m) \times (2m)$
   symmetric block matrices formed from two $m \times m$ uniform blocks coupled by off-diagonal
   all-ones blocks $c J_{m \times m}$, specialized to the $p$-dimensional split-pinned phase
   Jacobian block (`MSplitpinned`, Eqs. (13)–(15) and (28)) with eigenvalues $-F - p K$
   (multiplicity $m - 1$), $F - p K$ (multiplicity $m - 1$), and
   $\frac{1}{2}(-p K \pm \sqrt{4 F^2 + p^2 K^2})$ (each multiplicity $1$).

## Main declarations

- `Papers.arxiv_2411_17336.uniformCouplingMatrix`: $n \times n$ matrix with diagonal `a` and
  off-diagonal `b`.
- `Papers.arxiv_2411_17336.charpoly_uniformCouplingMatrix`: exact characteristic polynomial of
  `uniformCouplingMatrix n a b` for $n > 0$.
- `Papers.arxiv_2411_17336.pinnedSpatialBlock`, `pinnedPhaseBlock`: spatial and phase blocks
  of the pinned-state Jacobian (`Mpinned`).
- `Papers.arxiv_2411_17336.twoClusterCouplingMatrix`, `splitPinnedPhaseBlock`: two-cluster
  block matrices and the $p$-dimensional split-pinned phase Jacobian block (`MSplitpinned`).
- `Papers.arxiv_2411_17336.charpoly_splitPinnedPhaseBlock`: exact characteristic polynomial of
  the $p$-dimensional split-pinned phase block.

## Source correspondence

- `main-v2.tex` Section IV.A.1 (`Mpinned`, `pinned_A0`, `pinned_A1`, Eqs. (8)–(11), lines 347–385),
  Section IV.A.2 (`MSplitpinned`, Eqs. (13)–(15), lines 393–422), and Section IV.B.1–2
  (Eqs. (26) and (28), lines 501–527).

## Formalization Notes

None for the matrix families and spectra proved in this module; see `ErrataCounterexamples.lean`
for the typographical off-diagonal coefficient $K/N$ vs $2K/N$ in `pinned_A1` (`main-v2.tex:370`)
and Eq. (14) (`main-v2.tex:405`).
-/

public section

namespace Papers.arxiv_2411_17336

open Matrix Polynomial

/-! ### 1. Uniform coupling matrices $a I_n + b (J_n - I_n)$ -/

/-- Real $n \times n$ matrix with diagonal entries `a` and off-diagonal entries `b`. -/
def uniformCouplingMatrix (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then a else b

theorem uniformCouplingMatrix_apply (n : ℕ) (a b : ℝ) (i j : Fin n) :
    uniformCouplingMatrix n a b i j = if i = j then a else b := by
  unfold uniformCouplingMatrix
  rfl

theorem isSymm_uniformCouplingMatrix (n : ℕ) (a b : ℝ) :
    (uniformCouplingMatrix n a b).IsSymm := by
  ext i j
  simp only [transpose_apply, uniformCouplingMatrix_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · rfl

theorem hasConstRowSum_uniformCouplingMatrix {n : ℕ} (_hn : 0 < n) (a b : ℝ) :
    (uniformCouplingMatrix n a b).HasConstRowSum (a + ((n - 1 : ℕ) : ℝ) * b) := by
  rw [Matrix.hasConstRowSum_iff]
  intro i
  simp only [uniformCouplingMatrix_apply]
  have hsplit : (∑ j : Fin n, if i = j then a else b) =
      (∑ j ∈ ({i} : Finset (Fin n)), if i = j then a else b) +
        (∑ j ∈ (Finset.univ.erase i), if i = j then a else b) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then a else b) (Finset.mem_univ i),
      Finset.sum_singleton]
  rw [hsplit]
  have herase : (∑ j ∈ Finset.univ.erase i, if i = j then a else b) =
      ∑ _j ∈ Finset.univ.erase i, b := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1.symm]
  rw [herase]
  simp

/-- Characteristic polynomial of the $n \times n$ uniform coupling matrix ($n > 0$):
$\det(X I - (a I_n + b(J_n - I_n))) = (X - (a + (n-1)b))(X - (a - b))^{n-1}$. -/
theorem charpoly_uniformCouplingMatrix {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (uniformCouplingMatrix n a b).charpoly =
      (Polynomial.X - Polynomial.C (a + ((n - 1 : ℕ) : ℝ) * b)) *
        (Polynomial.X - Polynomial.C (a - b)) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero =>
    have hreind :
        Matrix.reindex (Equiv.equivPUnit (Fin 1)) (Equiv.equivPUnit (Fin 1))
          (uniformCouplingMatrix 1 a b) = Matrix.of fun _ _ : Unit ↦ a := by
      ext ⟨⟩ ⟨⟩
      simp [uniformCouplingMatrix_apply]
    have hdiag : (Matrix.of fun _ _ : Unit ↦ a) = Matrix.diagonal fun _ : Unit ↦ a := by
      ext ⟨⟩ ⟨⟩
      rfl
    rw [← Matrix.charpoly_reindex (Equiv.equivPUnit (Fin 1)), hreind, hdiag,
      Matrix.charpoly_diagonal]
    simp
  | succ m ih =>
    have hm_pos : 0 < m + 1 := Nat.succ_pos m
    let e : Fin (m + 1 + 1) ≃ Unit ⊕ Fin (m + 1) :=
      (finSuccEquiv (m + 1)).trans
        ((Equiv.optionEquivSumPUnit (Fin (m + 1))).trans (Equiv.sumComm _ _))
    have hreind :
        Matrix.reindex e e (uniformCouplingMatrix (m + 1 + 1) a b) =
          Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ a)
            (b • Matrix.allOnes Unit (Fin (m + 1)) ℝ)
            (b • Matrix.allOnes (Fin (m + 1)) Unit ℝ)
            (uniformCouplingMatrix (m + 1) a b) := by
      ext (u | i) (v | j)
      · cases u; cases v
        simp [e, uniformCouplingMatrix_apply]
      · cases u
        simp [e, uniformCouplingMatrix_apply, Matrix.allOnes_apply, (Fin.succ_ne_zero j).symm]
      · cases v
        simp [e, uniformCouplingMatrix_apply, Matrix.allOnes_apply, Fin.succ_ne_zero i]
      · simp [e, uniformCouplingMatrix_apply]
    have h1_symm : (Matrix.of fun _ _ : Unit ↦ a).IsSymm := by
      ext ⟨⟩ ⟨⟩; rfl
    have h1_row : (Matrix.of fun _ _ : Unit ↦ a).HasConstRowSum a := by
      rw [Matrix.hasConstRowSum_iff]
      intro ⟨⟩
      simp
    have h1_char : (Matrix.of fun _ _ : Unit ↦ a).charpoly =
        (Polynomial.X - Polynomial.C a) * 1 := by
      have hdiag : (Matrix.of fun _ _ : Unit ↦ a) = Matrix.diagonal fun _ : Unit ↦ a := by
        ext ⟨⟩ ⟨⟩; rfl
      rw [hdiag, Matrix.charpoly_diagonal]
      simp
    have hblock :=
      Matrix.IsSymm.charpoly_fromBlocks_smul_allOnes h1_symm
        (isSymm_uniformCouplingMatrix (m + 1) a b) h1_row
        (hasConstRowSum_uniformCouplingMatrix hm_pos a b) b b h1_char (ih hm_pos)
    rw [← Matrix.charpoly_reindex e, hreind, hblock]
    have hquad :
        (Polynomial.X - Polynomial.C a) *
            (Polynomial.X - Polynomial.C (a + ((m + 1 - 1 : ℕ) : ℝ) * b)) -
          Polynomial.C (b * b * (Fintype.card Unit : ℝ) * (Fintype.card (Fin (m + 1)) : ℝ)) =
        (Polynomial.X - Polynomial.C (a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b)) *
          (Polynomial.X - Polynomial.C (a - b)) := by
      have hsum :
          a + (a + ((m + 1 - 1 : ℕ) : ℝ) * b) =
            (a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b) + (a - b) := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
      have hprod :
          a * (a + ((m + 1 - 1 : ℕ) : ℝ) * b) -
              b * b * (Fintype.card Unit : ℝ) * (Fintype.card (Fin (m + 1)) : ℝ) =
            (a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b) * (a - b) := by
        simp only [Nat.add_sub_cancel, Fintype.card_unit, Fintype.card_fin, Nat.cast_one,
          Nat.cast_add]
        ring
      calc
        (Polynomial.X - Polynomial.C a) *
            (Polynomial.X - Polynomial.C (a + ((m + 1 - 1 : ℕ) : ℝ) * b)) -
          Polynomial.C (b * b * (Fintype.card Unit : ℝ) * (Fintype.card (Fin (m + 1)) : ℝ))
            = Polynomial.X ^ 2 -
                Polynomial.C (a + (a + ((m + 1 - 1 : ℕ) : ℝ) * b)) * Polynomial.X +
                Polynomial.C (a * (a + ((m + 1 - 1 : ℕ) : ℝ) * b) -
                  b * b * (Fintype.card Unit : ℝ) * (Fintype.card (Fin (m + 1)) : ℝ)) := by
              simp only [map_add, map_sub, map_mul]
              ring
        _ = Polynomial.X ^ 2 -
              Polynomial.C ((a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b) + (a - b)) * Polynomial.X +
              Polynomial.C ((a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b) * (a - b)) := by
            rw [hsum, hprod]
        _ = (Polynomial.X - Polynomial.C (a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b)) *
              (Polynomial.X - Polynomial.C (a - b)) := by
            simp only [map_add, map_sub, map_mul]
            ring
    rw [hquad]
    have hexp : (m + 1).succ - 1 = (m + 1 - 1) + 1 := by omega
    rw [hexp, pow_succ]
    change
      (Polynomial.X - Polynomial.C (a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b)) *
          (Polynomial.X - Polynomial.C (a - b)) * 1 *
        (Polynomial.X - Polynomial.C (a - b)) ^ (m + 1 - 1) =
      (Polynomial.X - Polynomial.C (a + ((m + 1 + 1 - 1 : ℕ) : ℝ) * b)) *
        ((Polynomial.X - Polynomial.C (a - b)) ^ (m + 1 - 1) *
          (Polynomial.X - Polynomial.C (a - b)))
    ring

/-- Root multiset of `uniformCouplingMatrix n a b` for $n > 0$: one copy of $a + (n - 1)b$ and
$n - 1$ copies of $a - b$. -/
theorem roots_charpoly_uniformCouplingMatrix {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (uniformCouplingMatrix n a b).charpoly.roots =
      (a + ((n - 1 : ℕ) : ℝ) * b) ::ₘ Multiset.replicate (n - 1) (a - b) := by
  have h1 : Polynomial.X - Polynomial.C (a + ((n - 1 : ℕ) : ℝ) * b) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X - Polynomial.C (a - b)) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [charpoly_uniformCouplingMatrix hn a b, Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.singleton_add, Multiset.nsmul_singleton]

/-! ### 2. Pinned-state spatial and phase Jacobian blocks (`Mpinned`, `pinned_A0`, `pinned_A1`) -/

/-- Spatial $N \times N$ Jacobian block $M_0$ at the pinned state (`pinned_A0`,
`main-v2.tex:359`). -/
noncomputable def pinnedSpatialBlock (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  uniformCouplingMatrix N (-(((N - 1 : ℕ) : ℝ) / (N : ℝ))) ((N : ℝ)⁻¹)

/-- Phase $N \times N$ Jacobian block $M_1$ at the pinned state in $p$ spatial dimensions
(`pinned_A1`, Eq. (10) for $p = 2$, `main-v2.tex:368`). -/
noncomputable def pinnedPhaseBlock (p N : ℕ) (K F : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  uniformCouplingMatrix N (-F - (p : ℝ) * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ)))
    ((p : ℝ) * K / (N : ℝ))

theorem pinnedSpatialBlock_apply (N : ℕ) (i j : Fin N) :
    pinnedSpatialBlock N i j =
      if i = j then -(((N - 1 : ℕ) : ℝ) / (N : ℝ)) else (N : ℝ)⁻¹ := by
  unfold pinnedSpatialBlock
  exact uniformCouplingMatrix_apply _ _ _ i j

theorem pinnedPhaseBlock_apply (p N : ℕ) (K F : ℝ) (i j : Fin N) :
    pinnedPhaseBlock p N K F i j =
      if i = j then -F - (p : ℝ) * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ))
      else (p : ℝ) * K / (N : ℝ) := by
  unfold pinnedPhaseBlock
  exact uniformCouplingMatrix_apply _ _ _ i j

/-- Characteristic polynomial of $M_0$ (`main-v2.tex:374`): $\det(X I - M_0) = X (X + 1)^{N - 1}$
for $N > 0$, giving eigenvalue $0$ with multiplicity $1$ and $-1$ with multiplicity $N - 1$. -/
theorem charpoly_pinnedSpatialBlock {N : ℕ} (hN : 0 < N) :
    (pinnedSpatialBlock N).charpoly =
      Polynomial.X * (Polynomial.X + 1) ^ (N - 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : -(((N - 1 : ℕ) : ℝ) / (N : ℝ)) + ((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹) = 0 := by
    field_simp [hN_ne]
    ring
  have h2 : -(((N - 1 : ℕ) : ℝ) / (N : ℝ)) - ((N : ℝ)⁻¹) = -1 := by
    rw [Nat.cast_pred hN]
    field_simp [hN_ne]
    ring
  unfold pinnedSpatialBlock
  rw [charpoly_uniformCouplingMatrix hN, h1, h2]
  simp only [map_zero, sub_zero, map_neg, map_one, sub_neg_eq_add]

/-- Characteristic polynomial of the $p$-dimensional pinned phase Jacobian block $M_1$
(`main-v2.tex:374, 507`): $\det(X I - M_1) = (X + F)(X + F + p K)^{N - 1}$ for $N > 0$. -/
theorem charpoly_pinnedPhaseBlock (p : ℕ) {N : ℕ} (hN : 0 < N) (K F : ℝ) :
    (pinnedPhaseBlock p N K F).charpoly =
      (Polynomial.X + Polynomial.C F) *
        (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (N - 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 :
      -F - (p : ℝ) * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) +
        ((N - 1 : ℕ) : ℝ) * ((p : ℝ) * K / (N : ℝ)) = -F := by
    field_simp [hN_ne]
    ring
  have h2 :
      -F - (p : ℝ) * K * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) - ((p : ℝ) * K / (N : ℝ)) =
        -(F + (p : ℝ) * K) := by
    rw [Nat.cast_pred hN]
    field_simp [hN_ne]
    ring
  unfold pinnedPhaseBlock
  rw [charpoly_uniformCouplingMatrix hN, h1, h2]
  simp only [map_neg, sub_neg_eq_add]

/-! ### 3. Two-cluster coupling matrices and split-pinned phase block (`MSplitpinned`) -/

/-- Symmetric $(2m) \times (2m)$ two-cluster coupling matrix formed from two $m \times m$ uniform
blocks with parameters `(a₁, b)` and `(a₂, b)` coupled by off-diagonal blocks `c • allOnes`. -/
noncomputable def twoClusterCouplingMatrix (m : ℕ) (a₁ a₂ b c : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (uniformCouplingMatrix m a₁ b)
    (c • Matrix.allOnes (Fin m) (Fin m) ℝ)
    (c • Matrix.allOnes (Fin m) (Fin m) ℝ)
    (uniformCouplingMatrix m a₂ b)

theorem twoClusterCouplingMatrix_def (m : ℕ) (a₁ a₂ b c : ℝ) :
    twoClusterCouplingMatrix m a₁ a₂ b c =
      Matrix.fromBlocks
        (uniformCouplingMatrix m a₁ b)
        (c • Matrix.allOnes (Fin m) (Fin m) ℝ)
        (c • Matrix.allOnes (Fin m) (Fin m) ℝ)
        (uniformCouplingMatrix m a₂ b) := by
  unfold twoClusterCouplingMatrix
  rfl

@[simp]
theorem twoClusterCouplingMatrix_apply_inl_inl (m : ℕ) (a₁ a₂ b c : ℝ) (i j : Fin m) :
    twoClusterCouplingMatrix m a₁ a₂ b c (Sum.inl i) (Sum.inl j) =
      if i = j then a₁ else b := by
  rw [twoClusterCouplingMatrix_def, Matrix.fromBlocks_apply₁₁, uniformCouplingMatrix_apply]

@[simp]
theorem twoClusterCouplingMatrix_apply_inl_inr (m : ℕ) (a₁ a₂ b c : ℝ) (i j : Fin m) :
    twoClusterCouplingMatrix m a₁ a₂ b c (Sum.inl i) (Sum.inr j) = c := by
  rw [twoClusterCouplingMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
    Matrix.allOnes_apply, smul_eq_mul, mul_one]

@[simp]
theorem twoClusterCouplingMatrix_apply_inr_inl (m : ℕ) (a₁ a₂ b c : ℝ) (i j : Fin m) :
    twoClusterCouplingMatrix m a₁ a₂ b c (Sum.inr i) (Sum.inl j) = c := by
  rw [twoClusterCouplingMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
    Matrix.allOnes_apply, smul_eq_mul, mul_one]

@[simp]
theorem twoClusterCouplingMatrix_apply_inr_inr (m : ℕ) (a₁ a₂ b c : ℝ) (i j : Fin m) :
    twoClusterCouplingMatrix m a₁ a₂ b c (Sum.inr i) (Sum.inr j) =
      if i = j then a₂ else b := by
  rw [twoClusterCouplingMatrix_def, Matrix.fromBlocks_apply₂₂, uniformCouplingMatrix_apply]

/-- Characteristic polynomial of `twoClusterCouplingMatrix m a₁ a₂ b c` for $m > 0$ via the
Adiga–Rakshith block determinant identity. -/
theorem charpoly_twoClusterCouplingMatrix {m : ℕ} (hm : 0 < m) (a₁ a₂ b c : ℝ) :
    (twoClusterCouplingMatrix m a₁ a₂ b c).charpoly =
      ((Polynomial.X - Polynomial.C (a₁ + ((m - 1 : ℕ) : ℝ) * b)) *
          (Polynomial.X - Polynomial.C (a₂ + ((m - 1 : ℕ) : ℝ) * b)) -
        Polynomial.C (c * c * (m : ℝ) * (m : ℝ))) *
      (Polynomial.X - Polynomial.C (a₁ - b)) ^ (m - 1) *
      (Polynomial.X - Polynomial.C (a₂ - b)) ^ (m - 1) := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  unfold twoClusterCouplingMatrix
  simpa [Fintype.card_fin] using
    Matrix.IsSymm.charpoly_fromBlocks_smul_allOnes
      (isSymm_uniformCouplingMatrix m a₁ b)
      (isSymm_uniformCouplingMatrix m a₂ b)
      (hasConstRowSum_uniformCouplingMatrix hm a₁ b)
      (hasConstRowSum_uniformCouplingMatrix hm a₂ b)
      c c
      (charpoly_uniformCouplingMatrix hm a₁ b)
      (charpoly_uniformCouplingMatrix hm a₂ b)

/-- Phase $(2m) \times (2m)$ Jacobian block $M_1$ at the equal-cluster split-pinned state in $p$
spatial dimensions (`MSplitpinned`, Eqs. (13)–(15) and (28), `main-v2.tex:402, 518`). -/
noncomputable def splitPinnedPhaseBlock (p m : ℕ) (K F : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let off : ℝ := (p : ℝ) * K / ((m + m : ℕ) : ℝ)
  let diagBase : ℝ := (p : ℝ) * K * (((m + m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
  twoClusterCouplingMatrix m (-F - diagBase) (F - diagBase) off off

theorem splitPinnedPhaseBlock_def (p m : ℕ) (K F : ℝ) :
    splitPinnedPhaseBlock p m K F =
      twoClusterCouplingMatrix m
        (-F - (p : ℝ) * K * (((m + m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)))
        (F - (p : ℝ) * K * (((m + m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)))
        ((p : ℝ) * K / ((m + m : ℕ) : ℝ))
        ((p : ℝ) * K / ((m + m : ℕ) : ℝ)) := by
  unfold splitPinnedPhaseBlock
  rfl

theorem splitPinnedPhaseBlock_apply_inl_inl (p m : ℕ) (K F : ℝ) (i j : Fin m) :
    splitPinnedPhaseBlock p m K F (Sum.inl i) (Sum.inl j) =
      if i = j then -F - (p : ℝ) * K * (((m + m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
      else (p : ℝ) * K / ((m + m : ℕ) : ℝ) := by
  rw [splitPinnedPhaseBlock_def, twoClusterCouplingMatrix_apply_inl_inl]

theorem splitPinnedPhaseBlock_apply_inl_inr (p m : ℕ) (K F : ℝ) (i j : Fin m) :
    splitPinnedPhaseBlock p m K F (Sum.inl i) (Sum.inr j) =
      (p : ℝ) * K / ((m + m : ℕ) : ℝ) := by
  rw [splitPinnedPhaseBlock_def, twoClusterCouplingMatrix_apply_inl_inr]

theorem splitPinnedPhaseBlock_apply_inr_inl (p m : ℕ) (K F : ℝ) (i j : Fin m) :
    splitPinnedPhaseBlock p m K F (Sum.inr i) (Sum.inl j) =
      (p : ℝ) * K / ((m + m : ℕ) : ℝ) := by
  rw [splitPinnedPhaseBlock_def, twoClusterCouplingMatrix_apply_inr_inl]

theorem splitPinnedPhaseBlock_apply_inr_inr (p m : ℕ) (K F : ℝ) (i j : Fin m) :
    splitPinnedPhaseBlock p m K F (Sum.inr i) (Sum.inr j) =
      if i = j then F - (p : ℝ) * K * (((m + m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
      else (p : ℝ) * K / ((m + m : ℕ) : ℝ) := by
  rw [splitPinnedPhaseBlock_def, twoClusterCouplingMatrix_apply_inr_inr]

/-- Exact characteristic polynomial of the $p$-dimensional equal-cluster split-pinned phase
Jacobian block (`main-v2.tex:416-422, 522-527`):
$\det(X I - M_1) = (X^2 + p K X - F^2)(X + F + p K)^{m - 1}(X - (F - p K))^{m - 1}$
for $m > 0$ ($N = 2m$). -/
theorem charpoly_splitPinnedPhaseBlock (p : ℕ) {m : ℕ} (hm : 0 < m) (K F : ℝ) :
    (splitPinnedPhaseBlock p m K F).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X - Polynomial.C (F ^ 2)) *
        (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (m - 1) *
        (Polynomial.X - Polynomial.C (F - (p : ℝ) * K)) ^ (m - 1) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold splitPinnedPhaseBlock
  dsimp only
  rw [charpoly_twoClusterCouplingMatrix hm]
  have hr1 :
      -F - (p : ℝ) * K * (((k + 1 + (k + 1) - 1 : ℕ) : ℝ) / ((k + 1 + (k + 1) : ℕ) : ℝ)) +
        ((k + 1 - 1 : ℕ) : ℝ) * ((p : ℝ) * K / ((k + 1 + (k + 1) : ℕ) : ℝ)) =
      -F - (p : ℝ) * K / 2 := by
    have hsub1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub1]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm_ne]
    ring
  have hr2 :
      F - (p : ℝ) * K * (((k + 1 + (k + 1) - 1 : ℕ) : ℝ) / ((k + 1 + (k + 1) : ℕ) : ℝ)) +
        ((k + 1 - 1 : ℕ) : ℝ) * ((p : ℝ) * K / ((k + 1 + (k + 1) : ℕ) : ℝ)) =
      F - (p : ℝ) * K / 2 := by
    have hsub1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub1]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm_ne]
    ring
  have hd1 :
      -F - (p : ℝ) * K * (((k + 1 + (k + 1) - 1 : ℕ) : ℝ) / ((k + 1 + (k + 1) : ℕ) : ℝ)) -
        ((p : ℝ) * K / ((k + 1 + (k + 1) : ℕ) : ℝ)) =
      -(F + (p : ℝ) * K) := by
    have hsub1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm_ne]
    ring
  have hd2 :
      F - (p : ℝ) * K * (((k + 1 + (k + 1) - 1 : ℕ) : ℝ) / ((k + 1 + (k + 1) : ℕ) : ℝ)) -
        ((p : ℝ) * K / ((k + 1 + (k + 1) : ℕ) : ℝ)) =
      F - (p : ℝ) * K := by
    have hsub1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm_ne]
    ring
  have hc :
      ((p : ℝ) * K / ((k + 1 + (k + 1) : ℕ) : ℝ)) *
          ((p : ℝ) * K / ((k + 1 + (k + 1) : ℕ) : ℝ)) *
        ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((p : ℝ) * K) ^ 2 / 4 := by
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hm_ne]
    ring
  rw [hr1, hr2, hd1, hd2, hc]
  have hsum : (-F - (p : ℝ) * K / 2) + (F - (p : ℝ) * K / 2) = -((p : ℝ) * K) := by ring
  have hprod :
      (-F - (p : ℝ) * K / 2) * (F - (p : ℝ) * K / 2) - ((p : ℝ) * K) ^ 2 / 4 = -(F ^ 2) := by
    ring
  have hquad :
      (Polynomial.X - Polynomial.C (-F - (p : ℝ) * K / 2)) *
          (Polynomial.X - Polynomial.C (F - (p : ℝ) * K / 2)) -
        Polynomial.C (((p : ℝ) * K) ^ 2 / 4) =
      Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X - Polynomial.C (F ^ 2) := by
    calc
      (Polynomial.X - Polynomial.C (-F - (p : ℝ) * K / 2)) *
          (Polynomial.X - Polynomial.C (F - (p : ℝ) * K / 2)) -
        Polynomial.C (((p : ℝ) * K) ^ 2 / 4)
          = Polynomial.X ^ 2 -
              Polynomial.C ((-F - (p : ℝ) * K / 2) + (F - (p : ℝ) * K / 2)) * Polynomial.X +
              Polynomial.C ((-F - (p : ℝ) * K / 2) * (F - (p : ℝ) * K / 2) -
                ((p : ℝ) * K) ^ 2 / 4) := by
            simp only [map_add, map_sub, map_mul]
            ring
      _ = Polynomial.X ^ 2 - Polynomial.C (-((p : ℝ) * K)) * Polynomial.X +
            Polynomial.C (-(F ^ 2)) := by rw [hsum, hprod]
      _ = Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) * K) * Polynomial.X - Polynomial.C (F ^ 2) := by
            simp only [map_neg]
            ring
  rw [hquad]
  simp only [map_neg, sub_neg_eq_add]

end Papers.arxiv_2411_17336

end
