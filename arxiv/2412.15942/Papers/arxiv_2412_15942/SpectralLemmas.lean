module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
"The multilayer garbage disposal game", arXiv:2412.15942 (v1),
https://arxiv.org/abs/2412.15942. Original paper copyright (c) 2024 Hsin-Lun Li,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedLaplacian

/-!
# Symmetric Matrix Eigenvalues, Generalized Laplacians, and Spectral Bounds

This module formalizes the spectral-theoretic preliminaries and auxiliary lemmas for Hsin-Lun Li,
"The multilayer garbage disposal game", arXiv:2412.15942v1 (Sections 1 and 3):

1. **Ascending eigenvalues of real symmetric matrices**: the `Fin n`-indexed ascending eigenvalue
   enumeration `symmEigenvalue` for `A : Matrix (Fin n) (Fin n) ℝ` satisfying `A.IsSymm`, together
   with monotonicity, positive-semidefinite nonnegativity, evaluations on `1` and `0`, symmetry
   closure under affine shifts and finite sums, and convergence of matrix powers `C ^ t` to the
   uniform averaging matrix `(1 / n) • J` under a simple dominant eigenvalue `1` and strict
   spectral gap.
2. **Graph Laplacians as generalized Laplacians**: verification on both general finite vertex types
   and `Fin n` that `G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ` is a generalized Laplacian of
   `G` (`SimpleGraph.IsGeneralizedLaplacian`).
3. **Affine-shift eigenvalue formulas**: exact formulas for the ascending eigenvalues of
   `c₁ • 1 - c₂ • A` when `0 ≤ c₂` (reversing indices via `Fin.rev`) and when `c₂ < 0`
   (preserving indices), together with scalar-multiple and `1 - c • A` specializations.
4. **Neighborhood-union upper bound on the largest Laplacian eigenvalue** (Das, 2003): upper bound
   in terms of `max_{|{i, j} ∈ E|} |N_i ∪ N_j|` both for `G.maxLapEigenvalue` on general finite
   graphs and for `symmEigenvalue (G.isSymm_lapMatrix ℝ) ⟨n - 1, ...⟩` on `SimpleGraph (Fin n)`,
   with corollary `≤ n`.
5. **Ground-state Perron–Frobenius theorem for generalized Laplacians** (Bıyıkoğlu–Leydold–Stadler,
   2007): algebraic simplicity, strict spectral gap, and existence of an entrywise strictly positive
   eigenvector for the smallest eigenvalue of a generalized Laplacian of a finite connected graph,
   specialized to `SimpleGraph (Fin n)` and zero-row-sum generalized Laplacians (`M *ᵥ 1 = 0`).
6. **Ascending Weyl inequalities for real symmetric matrices** (Horn–Johnson, 2012): upper and lower
   additive eigenvalue inequalities for `A + B` on `Matrix (Fin n) (Fin n) ℝ`, together with
   subadditivity of the largest ascending eigenvalue across finite sums indexed by `Fin m`.

## Main declarations

- **Symmetric ascending eigenvalues and power limit**: `symmEigenvalue`, `symmEigenvalue_def`,
  `symmEigenvalue_congr`, `symmEigenvalue_mono`, `symmEigenvalue_nonneg_of_posSemidef`,
  `symmEigenvalue_one`, `symmEigenvalue_zero`, `symmEigenvalue_smul_one`,
  `symmEigenvalue_smul_of_nonneg`, `symmEigenvalue_smul_of_nonpos`, `isSymm_smul_one_sub_smul`,
  `isSymm_one_sub_smul`, `isSymm_sum`, `tendsto_pow_const_of_symmEigenvalue_one`.
- **Combinatorial and generalized Laplacians**: `lapMatrix_eq_sub_and_isGeneralizedLaplacian`,
  `isGeneralizedLaplacian_lapMatrix_fin`.
- **Affine-shift eigenvalue formulas**: `symmEigenvalue_smul_one_sub_of_nonneg`,
  `symmEigenvalue_smul_one_sub_of_neg`, `symmEigenvalue_one_sub_smul_of_nonneg`.
- **Largest Laplacian eigenvalue bounds**: `maxLapEigenvalue_le_sup_card_neighborUnion`,
  `symmEigenvalue_last_lapMatrix_eq_maxLapEigenvalue`,
  `symmEigenvalue_last_lapMatrix_le_maxNeighborUnion`,
  `symmEigenvalue_last_lapMatrix_le_natCast`.
- **Perron–Frobenius for generalized Laplacians**: `perronFrobenius_generalizedLaplacian`,
  `perronFrobenius_generalizedLaplacian_fin`,
  `symmEigenvalue_zero_eq_zero_and_pos_of_mulVec_one_eq_zero`.
- **Ascending Weyl inequalities**: `symmEigenvalue_add_le`, `symmEigenvalue_add_ge`,
  `symmEigenvalue_last_sum_le`.

## Source correspondence

Corresponds to Hsin-Lun Li, "The multilayer garbage disposal game", arXiv:2412.15942v1 (`main.tex`):
- Section 1, lines 91–99 (generalized Laplacians, $\mathscr{L} = D_G - A_G$, and ascending
  eigenvalues $\lambda_k(A)$): `symmEigenvalue`, `symmEigenvalue_def`, `symmEigenvalue_congr`,
  `symmEigenvalue_mono`, `symmEigenvalue_nonneg_of_posSemidef`, `symmEigenvalue_one`,
  `symmEigenvalue_zero`, `symmEigenvalue_smul_one`, `symmEigenvalue_smul_of_nonneg`,
  `symmEigenvalue_smul_of_nonpos`, `isSymm_smul_one_sub_smul`, `isSymm_one_sub_smul`, `isSymm_sum`,
  `lapMatrix_eq_sub_and_isGeneralizedLaplacian`, `isGeneralizedLaplacian_lapMatrix_fin`.
- Section 3, `\label{lemma:eigenvalue}` (lines 119–139): `symmEigenvalue_smul_one_sub_of_nonneg`,
  `symmEigenvalue_smul_one_sub_of_neg`, `symmEigenvalue_one_sub_smul_of_nonneg`.
- Section 3, `\label{lemma:largest eigenvalue of a Laplacian}` (lines 141–147, Das 2003):
  `maxLapEigenvalue_le_sup_card_neighborUnion`,
  `symmEigenvalue_last_lapMatrix_eq_maxLapEigenvalue`,
  `symmEigenvalue_last_lapMatrix_le_maxNeighborUnion`,
  `symmEigenvalue_last_lapMatrix_le_natCast`.
- Section 3, `\label{Lemma:PF_for_Laplacians}` (lines 149–153, Bıyıkoğlu–Leydold–Stadler 2007):
  `perronFrobenius_generalizedLaplacian`, `perronFrobenius_generalizedLaplacian_fin`,
  `symmEigenvalue_zero_eq_zero_and_pos_of_mulVec_one_eq_zero`.
- Section 3, `\label{lemma:sublinear}` (lines 155–164, Horn–Johnson 2012):
  `symmEigenvalue_add_le`, `symmEigenvalue_add_ge`, `symmEigenvalue_last_sum_le`.
- Section 3, lines 238–245 (spectral diagonalization power limit
  $C^t \to \frac{1}{n}\mathbf{1}\mathbf{1}^T$): `tendsto_pow_const_of_symmEigenvalue_one`.

-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2412_15942

/-! ### 1. Ascending Eigenvalues of Real Symmetric Matrices and Spectral Power Limit -/

section SymmEigenvalue

/-- The `k`th ascending (smallest-to-largest) eigenvalue `λₖ(A)` of a real symmetric `n × n`
matrix `A : Matrix (Fin n) (Fin n) ℝ`, indexed by `k : Fin n`. -/
noncomputable def symmEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (k : Fin n) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm k)

/-- Definitional unfolding of `symmEigenvalue` in terms of `Matrix.IsHermitian.eigenvaluesInc`. -/
lemma symmEigenvalue_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (k : Fin n) :
    symmEigenvalue hA k =
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm k) := rfl

/-- `symmEigenvalue` depends only on the underlying matrix and index, independent of the symmetry
proof (and agrees across equal symmetric matrices). -/
theorem symmEigenvalue_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A = B) (hA : A.IsSymm) (hB : B.IsSymm) (k : Fin n) :
    symmEigenvalue hA k = symmEigenvalue hB k := by
  subst h
  rfl

/-- The ascending eigenvalue sequence `symmEigenvalue hA` of a real symmetric matrix is monotone
(nondecreasing). -/
theorem symmEigenvalue_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Monotone (symmEigenvalue hA) :=
  fun _ _ hij ↦
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc_mono (by simpa using hij)

/-- Every ascending eigenvalue of a positive semidefinite real symmetric matrix is nonnegative. -/
theorem symmEigenvalue_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hpsd : A.PosSemidef) (k : Fin n) :
    0 ≤ symmEigenvalue hA k := by
  rw [symmEigenvalue_def,
    Matrix.IsHermitian.eigenvaluesInc_congr rfl
      (Matrix.isHermitian_iff_isSymm.mpr hA) hpsd.isHermitian]
  exact hpsd.eigenvaluesInc_nonneg _

/-- Every ascending eigenvalue of the `n × n` identity matrix `1` equals `1`. -/
theorem symmEigenvalue_one {n : ℕ} (k : Fin n) :
    symmEigenvalue (Matrix.isSymm_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsSymm) k = 1 := by
  rw [symmEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_one]

/-- Every ascending eigenvalue of the `n × n` zero matrix `0` equals `0`. -/
theorem symmEigenvalue_zero {n : ℕ} (k : Fin n) :
    symmEigenvalue (Matrix.isSymm_zero : (0 : Matrix (Fin n) (Fin n) ℝ).IsSymm) k = 0 := by
  rw [symmEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_zero]

/-- Every ascending eigenvalue of `c • (1 : Matrix (Fin n) (Fin n) ℝ)` equals `c`. -/
theorem symmEigenvalue_smul_one {n : ℕ} (c : ℝ) (k : Fin n) :
    symmEigenvalue (Matrix.isSymm_one.smul c : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm) k =
      c := by
  rw [symmEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_smul_one_real]

/-- Scaling a real symmetric matrix `A` by a nonnegative scalar `0 ≤ c` scales its ascending
eigenvalues by `c` without reversing indices. -/
theorem symmEigenvalue_smul_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c) (k : Fin n) :
    symmEigenvalue (hA.smul c) k = c * symmEigenvalue hA k := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hCH : (c • A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.smul c)
  rw [symmEigenvalue_def, symmEigenvalue_def,
    hAH.eigenvaluesInc_smul_real_of_nonneg hc hCH]

/-- Scaling a real symmetric matrix `A` by a nonpositive scalar `c ≤ 0` scales its ascending
eigenvalues by `c` and reverses the index via `Fin.rev`. -/
theorem symmEigenvalue_smul_of_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {c : ℝ} (hc : c ≤ 0) (k : Fin n) :
    symmEigenvalue (hA.smul c) k = c * symmEigenvalue hA k.rev := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hCH : (c • A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.smul c)
  have hrev : (Fin.cast (Fintype.card_fin n).symm k).rev =
      Fin.cast (Fintype.card_fin n).symm k.rev :=
    Fin.ext (by simp)
  rw [symmEigenvalue_def, symmEigenvalue_def,
    hAH.eigenvaluesInc_smul_real_of_nonpos hc hCH, hrev]

/-- An affine difference `c₁ • 1 - c₂ • A` of the identity matrix and a real symmetric matrix `A`
is symmetric. -/
theorem isSymm_smul_one_sub_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (c₁ c₂ : ℝ) :
    (c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) - c₂ • A).IsSymm :=
  (Matrix.isSymm_one.smul c₁).sub (hA.smul c₂)

/-- Subtracting a real scalar multiple `c • A` of a symmetric matrix from the identity matrix `1`
preserves symmetry. -/
theorem isSymm_one_sub_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (c : ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - c • A).IsSymm :=
  Matrix.isSymm_one.sub (hA.smul c)

/-- Any finite sum of `n × n` real symmetric matrices is symmetric. -/
theorem isSymm_sum {α : Type*} {n : ℕ} (s : Finset α)
    (M : α → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ a ∈ s, (M a).IsSymm) :
    (∑ a ∈ s, M a).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hM a ha).eq

/-- If an `n × n` real symmetric matrix `C` (`0 < n`) fixes the all-ones vector (`C *ᵥ 1 = 1`),
has largest ascending eigenvalue `1`, and satisfies `|λₖ(C)| < 1` for every `k ≠ n - 1`, then
the matrix powers `C ^ t` converge as `t → ∞` to `(1 / n) • J`, where `J` is the all-ones
matrix. -/
theorem tendsto_pow_const_of_symmEigenvalue_one {n : ℕ} (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) (h1 : C *ᵥ 1 = 1)
    (hmax : symmEigenvalue hC ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hgap : ∀ k : Fin n, k ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ → |symmEigenvalue hC k| < 1) :
    Filter.Tendsto (fun t : ℕ ↦ C ^ t) Filter.atTop
      (nhds ((1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ))) := by
  have hCH : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
  have hn' : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  have hmax' : hCH.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hn' zero_lt_one⟩ = 1 := by
    have hidx : (⟨Fintype.card (Fin n) - 1, Nat.sub_lt hn' zero_lt_one⟩ :
        Fin (Fintype.card (Fin n))) =
        Fin.cast (Fintype.card_fin n).symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      Fin.ext (by simp)
    rw [hidx, ← symmEigenvalue_def]
    exact hmax
  have hgap' : ∀ k : Fin (Fintype.card (Fin n)),
      k ≠ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hn' zero_lt_one⟩ →
        |hCH.eigenvaluesInc k| < 1 := by
    intro k hk
    let k₀ : Fin n := Fin.cast (Fintype.card_fin n) k
    have hk_eq : k = Fin.cast (Fintype.card_fin n).symm k₀ := Fin.ext (by simp [k₀])
    have hk₀_ne : k₀ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := fun h ↦
      hk (Fin.ext (by
        have hval := congrArg Fin.val h
        simp only [k₀, Fin.val_cast, Fintype.card_fin] at hval ⊢
        exact hval))
    rw [hk_eq, ← symmEigenvalue_def]
    exact hgap k₀ hk₀_ne
  simpa only [Fintype.card_fin] using
    hCH.tendsto_pow_const_of_mulVec_one hn' h1 hmax' hgap'

end SymmEigenvalue

/-! ### 2. Combinatorial Laplacians as Generalized Laplacians -/

section GeneralizedLaplacianBridge

/-- For any finite simple graph `G`, its combinatorial Laplacian satisfies
`G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ` and is a generalized Laplacian of `G`. -/
theorem lapMatrix_eq_sub_and_isGeneralizedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ ∧
      G.IsGeneralizedLaplacian (G.lapMatrix ℝ) :=
  ⟨rfl, G.isGeneralizedLaplacian_lapMatrix⟩

/-- On `Fin n`, the combinatorial Laplacian `G.lapMatrix ℝ` equals `G.degMatrix ℝ - G.adjMatrix ℝ`
and is a generalized Laplacian of `G`. -/
theorem isGeneralizedLaplacian_lapMatrix_fin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ ∧
      G.IsGeneralizedLaplacian (G.lapMatrix ℝ) :=
  ⟨rfl, G.isGeneralizedLaplacian_lapMatrix⟩

end GeneralizedLaplacianBridge

/-! ### 3. Eigenvalues of Affine Shifts of Symmetric Matrices -/

section AffineShiftEigenvalues

/-- For a real symmetric `n × n` matrix `A`, any `c₁ : ℝ`, and `0 ≤ c₂`, the `k`th ascending
eigenvalue of `c₁ • 1 - c₂ • A` is `c₁ - c₂ * symmEigenvalue hA k.rev`. -/
theorem symmEigenvalue_smul_one_sub_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (k : Fin n) :
    symmEigenvalue (isSymm_smul_one_sub_smul hA c₁ c₂) k =
      c₁ - c₂ * symmEigenvalue hA k.rev := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hAff : (c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) - c₂ • A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_one_sub_smul hA c₁ c₂)
  have hrev : (Fin.cast (Fintype.card_fin n).symm k).rev =
      Fin.cast (Fintype.card_fin n).symm k.rev :=
    Fin.ext (by simp)
  rw [symmEigenvalue_def, symmEigenvalue_def,
    hAH.eigenvaluesInc_smul_one_sub_real_of_nonneg c₁ hc₂ hAff, hrev]

/-- For a real symmetric `n × n` matrix `A`, any `c₁ : ℝ`, and `c₂ < 0`, the `k`th ascending
eigenvalue of `c₁ • 1 - c₂ • A` is `c₁ - c₂ * symmEigenvalue hA k`. -/
theorem symmEigenvalue_smul_one_sub_of_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ < 0) (k : Fin n) :
    symmEigenvalue (isSymm_smul_one_sub_smul hA c₁ c₂) k =
      c₁ - c₂ * symmEigenvalue hA k := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hAff : (c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) - c₂ • A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_one_sub_smul hA c₁ c₂)
  rw [symmEigenvalue_def, symmEigenvalue_def,
    hAH.eigenvaluesInc_smul_one_sub_real_of_neg c₁ hc₂ hAff]

/-- Specialization of `symmEigenvalue_smul_one_sub_of_nonneg` to `1 - c • A` when `0 ≤ c`. -/
theorem symmEigenvalue_one_sub_smul_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c) (k : Fin n) :
    symmEigenvalue (isSymm_one_sub_smul hA c) k = 1 - c * symmEigenvalue hA k.rev := by
  have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - c • A =
      (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - c • A := by simp
  rw [symmEigenvalue_congr heq (isSymm_one_sub_smul hA c) (isSymm_smul_one_sub_smul hA 1 c) k,
    symmEigenvalue_smul_one_sub_of_nonneg hA 1 hc k]

end AffineShiftEigenvalues

/-! ### 4. Neighborhood-Union Upper Bound on the Largest Laplacian Eigenvalue -/

section LargestLaplacianEigenvalue

/-- **Das's neighborhood-union bound**: the largest eigenvalue `G.maxLapEigenvalue` of the
combinatorial Laplacian of a finite simple graph `G` is at most the maximum cardinality of
`N_G(i) ∪ N_G(j)` over all adjacent vertex pairs `G.Adj i j` (evaluating to `0` when `G` has no
edges). -/
theorem maxLapEigenvalue_le_sup_card_neighborUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxLapEigenvalue ≤
      (((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).sup fun p ↦
        (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card : ℕ) : ℝ) := by
  rw [← G.maxNeighborUnionCard_def]
  exact G.maxLapEigenvalue_le_maxNeighborUnionCard

/-- On `Fin n` with `0 < n`, the largest ascending eigenvalue
`symmEigenvalue (G.isSymm_lapMatrix ℝ) ⟨n - 1, ...⟩` coincides with `G.maxLapEigenvalue`. -/
theorem symmEigenvalue_last_lapMatrix_eq_maxLapEigenvalue {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    symmEigenvalue (G.isSymm_lapMatrix ℝ) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      G.maxLapEigenvalue := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [symmEigenvalue_def,
    Matrix.IsHermitian.eigenvaluesInc_congr rfl
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_lapMatrix ℝ)) (G.isHermitian_lapMatrix ℝ),
    Matrix.IsHermitian.eigenvaluesInc_def, ← G.ascLapEigenvalue_apply]
  have hidx : Fin.cast (Fintype.card_fin n).symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ :=
    Fin.ext (by simp)
  rw [hidx, G.ascLapEigenvalue_last_eq_maxLapEigenvalue]

/-- On `Fin n` with `0 < n`, the largest ascending eigenvalue of `G.lapMatrix ℝ` is bounded above
by `(G.maxNeighborUnionCard : ℝ)`. -/
theorem symmEigenvalue_last_lapMatrix_le_maxNeighborUnion {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    symmEigenvalue (G.isSymm_lapMatrix ℝ) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      (G.maxNeighborUnionCard : ℝ) := by
  rw [symmEigenvalue_last_lapMatrix_eq_maxLapEigenvalue hn G]
  exact G.maxLapEigenvalue_le_maxNeighborUnionCard

/-- On `Fin n` with `0 < n`, the largest ascending eigenvalue of `G.lapMatrix ℝ` is at most
`(n : ℝ)`. -/
theorem symmEigenvalue_last_lapMatrix_le_natCast {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    symmEigenvalue (G.isSymm_lapMatrix ℝ) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ (n : ℝ) := by
  refine (symmEigenvalue_last_lapMatrix_le_maxNeighborUnion hn G).trans ?_
  simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr G.maxNeighborUnionCard_le_card

end LargestLaplacianEigenvalue

/-! ### 5. Perron–Frobenius Theorem for Generalized Laplacians of Connected Graphs -/

section PerronFrobeniusGeneralizedLaplacian

/-- **Perron–Frobenius for generalized Laplacians**: if `M` is a generalized Laplacian of a finite
connected simple graph `G`, then the smallest ascending eigenvalue `λ₁` of `M` has algebraic
multiplicity `1` in `M.charpoly`, is strictly smaller than every other ascending eigenvalue of `M`,
and admits an eigenvector `v : V → ℝ` with all entries strictly positive (Bıyıkoğlu–Leydold–Stadler,
2007). -/
theorem perronFrobenius_generalizedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) :
    let lam₁ := hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩
    Polynomial.rootMultiplicity lam₁ M.charpoly = 1 ∧
      (∀ k : Fin (Fintype.card V),
        k ≠ ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ →
          lam₁ < hM.isHermitian.eigenvaluesInc k) ∧
      ∃ v : V → ℝ, (∀ x : V, 0 < v x) ∧ M *ᵥ v = lam₁ • v :=
  ⟨hG.rootMultiplicity_eigenvaluesInc_zero_eq_one hM,
    fun _ hk ↦ hG.eigenvaluesInc_zero_lt_of_ne hM hk,
    hG.exists_pos_eigenvector_eigenvaluesInc_zero hM⟩

/-- `Fin n` specialization of the Perron–Frobenius theorem for generalized Laplacians in terms of
`symmEigenvalue`: for a connected graph `G : SimpleGraph (Fin n)` and generalized Laplacian `M`,
the smallest ascending eigenvalue `symmEigenvalue hM.isSymm ⟨0, ...⟩` is algebraically simple,
strictly smaller than every other ascending eigenvalue, and admits an entrywise strictly positive
eigenvector. -/
theorem perronFrobenius_generalizedLaplacian_fin {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : G.IsGeneralizedLaplacian M) :
    let lam₁ := symmEigenvalue hM.isSymm ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty⟩
    Polynomial.rootMultiplicity lam₁ M.charpoly = 1 ∧
      (∀ k : Fin n,
        k ≠ ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty⟩ →
          lam₁ < symmEigenvalue hM.isSymm k) ∧
      ∃ v : Fin n → ℝ, (∀ x : Fin n, 0 < v x) ∧ M *ᵥ v = lam₁ • v := by
  obtain ⟨hmult, hgap, hv⟩ := perronFrobenius_generalizedLaplacian hG hM
  have h0_eq :
      symmEigenvalue hM.isSymm ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty⟩ =
        hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ := by
    rw [symmEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr rfl
        (Matrix.isHermitian_iff_isSymm.mpr hM.isSymm) hM.isHermitian]
    exact congrArg hM.isHermitian.eigenvaluesInc (Fin.ext (by simp))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h0_eq] using hmult
  · intro k hk
    rw [h0_eq, symmEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr rfl
        (Matrix.isHermitian_iff_isSymm.mpr hM.isSymm) hM.isHermitian]
    refine hgap (Fin.cast (Fintype.card_fin n).symm k) fun hc ↦ hk ?_
    exact Fin.ext (by simpa using congrArg Fin.val hc)
  · simpa only [h0_eq] using hv

/-- For a generalized Laplacian `M` of a connected graph `G : SimpleGraph (Fin n)` with zero row
sums (`M *ᵥ 1 = 0`), the smallest ascending eigenvalue equals `0` and all remaining ascending
eigenvalues are strictly positive. -/
theorem symmEigenvalue_zero_eq_zero_and_pos_of_mulVec_one_eq_zero {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : G.IsGeneralizedLaplacian M) (hone : M *ᵥ 1 = 0) :
    symmEigenvalue hM.isSymm ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty⟩ = 0 ∧
      ∀ k : Fin n, k ≠ ⟨0, Fin.pos_iff_nonempty.mpr hG.nonempty⟩ →
        0 < symmEigenvalue hM.isSymm k := by
  obtain ⟨h0, hpos⟩ := hG.eigenvaluesInc_zero_eq_zero_and_pos_of_mulVec_one_eq_zero hM hone
  refine ⟨?_, ?_⟩
  · rw [symmEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr rfl
        (Matrix.isHermitian_iff_isSymm.mpr hM.isSymm) hM.isHermitian]
    exact (congrArg hM.isHermitian.eigenvaluesInc (Fin.ext (by simp))).trans h0
  · intro k hk
    rw [symmEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_congr rfl
        (Matrix.isHermitian_iff_isSymm.mpr hM.isSymm) hM.isHermitian]
    refine hpos (Fin.cast (Fintype.card_fin n).symm k) fun hc ↦ hk ?_
    exact Fin.ext (by simpa using congrArg Fin.val hc)

end PerronFrobeniusGeneralizedLaplacian

/-! ### 6. Ascending Weyl Inequalities and Finite-Sum Subadditivity -/

section AscendingWeylSymm

/-- **Upper ascending Weyl inequality**: for `n × n` real symmetric matrices `A` and `B`,
`i : Fin n`, and `i.val + j < n`, `symmEigenvalue (hA.add hB) i` is at most
`symmEigenvalue hA ⟨i.val + j, hij⟩ + symmEigenvalue hB ⟨n - 1 - j, _⟩`. -/
theorem symmEigenvalue_add_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (i : Fin n) {j : ℕ} (hij : i.val + j < n) :
    symmEigenvalue (hA.add hB) i ≤
      symmEigenvalue hA ⟨i.val + j, hij⟩ +
        symmEigenvalue hB ⟨n - 1 - j, by omega⟩ := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hBH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hABH : (A + B).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
  let i' : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  have hij' : i'.val + j < Fintype.card (Fin n) := by
    simpa only [i', Fin.val_cast, Fintype.card_fin] using hij
  have hle := hAH.eigenvaluesInc_add_le hBH hABH i' hij'
  have h1 : Fin.cast (Fintype.card_fin n).symm ⟨i.val + j, hij⟩ = ⟨i'.val + j, hij'⟩ :=
    Fin.ext (by simp [i'])
  have h2 : Fin.cast (Fintype.card_fin n).symm ⟨n - 1 - j, by omega⟩ =
      ⟨Fintype.card (Fin n) - 1 - j, by omega⟩ :=
    Fin.ext (by simp)
  rw [symmEigenvalue_def, symmEigenvalue_def, symmEigenvalue_def, h1, h2]
  exact hle

/-- **Lower ascending Weyl inequality**: for `n × n` real symmetric matrices `A` and `B` and
`j ≤ i` in `Fin n`,
`symmEigenvalue hA ⟨i.val - j.val, _⟩ + symmEigenvalue hB j ≤ symmEigenvalue (hA.add hB) i`. -/
theorem symmEigenvalue_add_ge {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (i j : Fin n) (hji : j ≤ i) :
    symmEigenvalue hA ⟨i.val - j.val, by omega⟩ + symmEigenvalue hB j ≤
      symmEigenvalue (hA.add hB) i := by
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hBH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hABH : (A + B).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
  let i' : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  let j' : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm j
  have hji' : j' ≤ i' := by simpa only [Fin.le_def, i', j', Fin.val_cast] using hji
  have hge := hAH.le_eigenvaluesInc_add hBH hABH i' j' hji'
  have h1 : Fin.cast (Fintype.card_fin n).symm ⟨i.val - j.val, by omega⟩ =
      ⟨i'.val - j'.val, by have := i'.2; omega⟩ :=
    Fin.ext (by simp [i', j'])
  rw [symmEigenvalue_def, symmEigenvalue_def, symmEigenvalue_def, h1]
  exact hge

/-- **Finite-sum subadditivity of the largest ascending eigenvalue**: for `0 < n` and any family
`M : Fin m → Matrix (Fin n) (Fin n) ℝ` of real symmetric matrices, the largest ascending eigenvalue
of `∑ r : Fin m, M r` is at most the sum of the largest ascending eigenvalues of the summands. -/
theorem symmEigenvalue_last_sum_le {m n : ℕ} (hn : 0 < n)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ r, (M r).IsSymm) :
    symmEigenvalue (isSymm_sum Finset.univ M fun r _ ↦ hM r)
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      ∑ r : Fin m, symmEigenvalue (hM r) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  have hn' : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  let hMH : ∀ r, (M r).IsHermitian := fun r ↦ Matrix.isHermitian_iff_isSymm.mpr (hM r)
  have hSH : (∑ r : Fin m, M r).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_sum Finset.univ M fun r _ ↦ hM r)
  have hidx : Fin.cast (Fintype.card_fin n).symm ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hn' zero_lt_one⟩ :=
    Fin.ext (by simp)
  rw [symmEigenvalue_def, hidx]
  simp_rw [symmEigenvalue_def, hidx]
  exact Matrix.IsHermitian.eigenvaluesInc_last_fintype_sum_le M hMH hSH hn'

end AscendingWeylSymm

end Papers.arxiv_2412_15942
