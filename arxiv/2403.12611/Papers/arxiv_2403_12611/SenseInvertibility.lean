module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v1), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.FastDirectTwoGrid
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Necessary and Sufficient Conditions for SENSE Normal Matrix Invertibility

Formalization of Section 4.3 (`\label{sec:ana3}`) of Plonka and Riebe on invertibility of the
unregularized SENSE normal matrix $\sum_{j=0}^{N_c-1} (\mathbf{B}^{(j)})^* \mathbf{B}^{(j)}$:

1. **Theorem 4.5 (`\label{invert1}`, `\label{rankcon}`)**: the sparse $k$-space convolution matrix
   `senseSparseMatrix`, equivalence between invertibility of the normalized SENSE normal matrix and
   full column rank $N^2$ (`isUnit_senseNormalMatrix_iff_rank_senseSparseMatrix`), and necessary
   cardinality and support coverage conditions (`card_and_subModGrid2D_of_isUnit_senseNormalMatrix`
   and `card_and_support_of_isUnit_senseNormalMatrix`).
2. **Corollary 4.1 (`\label{rank4}`)**: the $N_c \times 4$ coset sensitivity matrix
   `senseTwoGridCosetMatrix` with the exact column ordering of `\ref{rank4}`, rank preservation
   `rank_senseTwoGridCosetMatrix_eq`, and sufficient full-rank-4 conditions for the every-second-row
   and every-second-column pattern $2\Lambda_{N/2}$
   (`isUnit_senseNormalMatrix_of_rank_alg4TwoGridMatrixG`,
   `isUnit_senseNormalMatrix_of_rank_senseTwoGridCosetMatrix`, and
   `isUnit_senseNormalMatrix_of_acs_union_twoGrid`).
3. **Joint non-vacuity witness**: `exists_senseInvertibility_witness`, exhibiting a strict
   subsampling set $\Lambda_P \subsetneq \Lambda_8$ containing $\Lambda_5 \cup 2\Lambda_4$
   together with trigonometric coil sensitivities satisfying all hypotheses and conclusions of
   Theorem 4.5 and Corollary 4.1 simultaneously.

## Main declarations

- `Papers.«arxiv-2403.12611».senseSparseMatrix`,
  `Papers.«arxiv-2403.12611».isUnit_senseNormalMatrix_iff_rank_senseSparseMatrix`,
  `Papers.«arxiv-2403.12611».card_and_subModGrid2D_of_isUnit_senseNormalMatrix`,
  `Papers.«arxiv-2403.12611».card_and_support_of_isUnit_senseNormalMatrix`.
- `Papers.«arxiv-2403.12611».senseTwoGridCosetMatrix`,
  `Papers.«arxiv-2403.12611».senseTwoGridCosetMatrix_cols`,
  `Papers.«arxiv-2403.12611».rank_senseTwoGridCosetMatrix_eq`,
  `Papers.«arxiv-2403.12611».isUnit_senseNormalMatrix_of_rank_alg4TwoGridMatrixG`,
  `Papers.«arxiv-2403.12611».isUnit_senseNormalMatrix_of_rank_senseTwoGridCosetMatrix`,
  `Papers.«arxiv-2403.12611».isUnit_senseNormalMatrix_of_acs_union_twoGrid`.
- `Papers.«arxiv-2403.12611».exists_senseInvertibility_witness`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 4.3 (`\label{sec:ana3}`): Theorem 4.5 (`\label{invert1}`,
  `\label{rankcon}`) and Corollary 4.1 (`\label{rank4}`).
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2403_12611

private lemma matrix_mulVec_injective_iff_rank_eq_card {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) : Function.Injective (A *ᵥ ·) ↔ Matrix.rank A = Fintype.card n := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h_rn
  change Matrix.rank A + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = Fintype.card n at h_rn
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

private lemma coilSumSq_pos_of_isUnit {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (s : Fin Nc → Grid2D N → ℂ)
    (hunit : IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s))) :
    ∀ n : Grid2D N, 0 < coilSumSq s n := by
  intro n
  by_contra hle
  have hle0 : coilSumSq s n ≤ 0 := le_of_not_gt hle
  let e : Grid2D N → ℂ := Pi.single n (1 : ℂ)
  have hzero : ∀ j : Fin Nc, senseCoilMatrix ΛP (normCoilSensitivity 0 s j) *ᵥ e = 0 := by
    intro j
    rw [senseCoilMatrix_mulVec]
    have hmul : normCoilSensitivity 0 s j * e = 0 := by
      funext k
      by_cases hk : k = n
      · subst hk; simp [e, normCoilSensitivity_of_le j hle0]
      · simp [e, hk]
    rw [hmul, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hker : senseNormalMatrix ΛP (normCoilSensitivity 0 s) *ᵥ e = 0 :=
    (senseNormalMatrix_mulVec_eq_zero_iff ΛP (normCoilSensitivity 0 s) e).mpr hzero
  have he0 : e = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (hker.trans (Matrix.mulVec_zero _).symm)
  have h1 := congrFun he0 n
  simp [e] at h1

/-! ### 1. Theorem 4.5 (`\label{invert1}`): Sparse Convolution Rank Characterization -/

section SparseConvolutionRank

/-- Sparse $k$-space convolution matrix `\ref{rankcon}` in Theorem 4.5: entries are
$N^2 c_{(\nu - n) \bmod \Lambda_N}^{(j)}$ indexed by $(j, \nu) \in \mathrm{Fin}\,N_c \times
\Lambda_P$ and $n \in \Lambda_N$. -/
def senseSparseMatrix (N : ℕ) [NeZero N] {Nc L : ℕ} (ΛP : Finset (Grid2D N))
    (c : Fin Nc → Grid2D L → ℂ) : Matrix (Fin Nc × ↥ΛP) (Grid2D N) ℂ :=
  Matrix.of fun p n ↦ ((N : ℂ) ^ 2) * zeroExtendCoeff N (c p.1) (subModGrid2D N p.2.1 n)

lemma senseSparseMatrix_def (N : ℕ) [NeZero N] {Nc L : ℕ} (ΛP : Finset (Grid2D N))
    (c : Fin Nc → Grid2D L → ℂ) :
    senseSparseMatrix N ΛP c = Matrix.of fun (p : Fin Nc × ↥ΛP) (n : Grid2D N) ↦
      ((N : ℂ) ^ 2) * zeroExtendCoeff N (c p.1) (subModGrid2D N p.2.1 n) := by rfl

@[simp, grind =] lemma senseSparseMatrix_apply (N : ℕ) [NeZero N] {Nc L : ℕ}
    (ΛP : Finset (Grid2D N)) (c : Fin Nc → Grid2D L → ℂ)
    (p : Fin Nc × ↥ΛP) (n : Grid2D N) :
    senseSparseMatrix N ΛP c p n =
      ((N : ℂ) ^ 2) * zeroExtendCoeff N (c p.1) (subModGrid2D N p.2.1 n) := by rfl

private lemma senseSparseMatrix_mulVec_centeredDFT2D {N Nc L : ℕ} [NeZero N] (hLN : L ≤ N)
    (ΛP : Finset (Grid2D N)) {c : Fin Nc → Grid2D L → ℂ} {s : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j)) (u : Grid2D N → ℂ)
    (j : Fin Nc) (ν : ↥ΛP) :
    (senseSparseMatrix N ΛP c *ᵥ (centeredDFT2D N *ᵥ u)) (j, ν) =
      ((N : ℂ) ^ 2) * (centeredDFT2D N *ᵥ (s j * u)) ν.1 := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [centeredDFT2D_mulVec_mul, hs j, centeredDFT2D_coilSensitivity hLN]
  simp only [Pi.smul_apply, smul_eq_mul, circConvGrid2D_apply, Matrix.mulVec, dotProduct,
    senseSparseMatrix_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hN2, one_mul]

/-- Theorem 4.5 (`\label{invert1}`): assuming $L \le N$, trigonometric coil sensitivities
$\mathbf{s}^{(j)} = \mathbf{W} \mathbf{c}^{(j)}$, and the SOS positivity condition
$\sum_j |s_\nu^{(j)}|^2 > 0$, the unregularized SENSE normal matrix is invertible if and only if
the sparse matrix `\ref{rankcon}` (`senseSparseMatrix N ΛP c`) has full column rank $N^2$. -/
theorem isUnit_senseNormalMatrix_iff_rank_senseSparseMatrix {N Nc L : ℕ} [NeZero N]
    (hLN : L ≤ N) {ΛP : Finset (Grid2D N)} {c : Fin Nc → Grid2D L → ℂ}
    {s : Fin Nc → Grid2D N → ℂ} (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hpos : ∀ ν : Grid2D N, 0 < coilSumSq s ν) :
    IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)) ↔
      Matrix.rank (senseSparseMatrix N ΛP c) = N ^ 2 := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  let d : Grid2D N → ℂ := fun ν ↦ (Real.sqrt (coilSumSq s ν) : ℂ)
  let dInv : Grid2D N → ℂ := fun ν ↦ (d ν)⁻¹
  have hd_ne : ∀ ν, d ν ≠ 0 := fun ν ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos ν)).ne'
  have hdInv_ne : ∀ ν, dInv ν ≠ 0 := fun ν ↦ inv_ne_zero (hd_ne ν)
  have hnorm_mul : ∀ (j : Fin Nc) (g : Grid2D N → ℂ),
      normCoilSensitivity 0 s j * g = s j * (dInv * g) := fun j g ↦ by
    funext ν
    simp only [Pi.mul_apply, normCoilSensitivity_of_lt j (hpos ν), d, dInv]
    ring
  have hker_iff : ∀ g : Grid2D N → ℂ,
      senseNormalMatrix ΛP (normCoilSensitivity 0 s) *ᵥ g = 0 ↔
        senseSparseMatrix N ΛP c *ᵥ (centeredDFT2D N *ᵥ (dInv * g)) = 0 := by
    intro g
    rw [senseNormalMatrix_mulVec_eq_zero_iff]
    simp_rw [senseCoilMatrix_mulVec, hnorm_mul]
    constructor
    · intro h
      funext ⟨j, ν⟩
      have hj := congrFun (h j) ν.1
      rw [Pi.zero_apply, samplingProj_mulVec_apply, ite_eq_left_iff.mpr fun hm ↦ (hm ν.2).elim]
        at hj
      rw [Pi.zero_apply, senseSparseMatrix_mulVec_centeredDFT2D hLN ΛP hs, hj, mul_zero]
    · intro h j
      funext ν
      rw [Pi.zero_apply, samplingProj_mulVec_apply]
      split_ifs with hν
      · have h0 := congrFun h (j, ⟨ν, hν⟩)
        rw [Pi.zero_apply, senseSparseMatrix_mulVec_centeredDFT2D hLN ΛP hs] at h0
        exact mul_left_cancel₀ hN2 (h0.trans (mul_zero _).symm)
      · rfl
  rw [← Matrix.mulVec_injective_iff_isUnit, ← card_grid2D N,
    ← matrix_mulVec_injective_iff_rank_eq_card]
  constructor
  · intro hinj u v huv
    dsimp only at huv
    have hsub : senseSparseMatrix N ΛP c *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let g : Grid2D N → ℂ := d * (centeredIDFT2D N *ᵥ (u - v))
    have hdg : dInv * g = centeredIDFT2D N *ᵥ (u - v) := by
      funext ν; simp only [Pi.mul_apply, g, dInv, inv_mul_cancel_left₀ (hd_ne ν)]
    have hft : centeredDFT2D N *ᵥ (dInv * g) = u - v := by
      rw [hdg, centeredDFT2D_mulVec_centeredIDFT2D]
    have hg0 : senseNormalMatrix ΛP (normCoilSensitivity 0 s) *ᵥ g = 0 := by
      rw [hker_iff, hft, hsub]
    have hg : g = 0 := hinj (hg0.trans (Matrix.mulVec_zero _).symm)
    have h0 : u - v = 0 := by rw [← hft, hg, mul_zero, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h0
  · intro hinj u v huv
    have hsub : senseNormalMatrix ΛP (normCoilSensitivity 0 s) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hker : senseSparseMatrix N ΛP c *ᵥ (centeredDFT2D N *ᵥ (dInv * (u - v))) = 0 :=
      (hker_iff (u - v)).mp hsub
    have hft : centeredDFT2D N *ᵥ (dInv * (u - v)) = 0 :=
      hinj (hker.trans (Matrix.mulVec_zero _).symm)
    have hdg : dInv * (u - v) = 0 := centeredDFT2D_mulVec_eq_zero_iff.mp hft
    apply sub_eq_zero.mp
    funext ν
    exact (mul_eq_zero.mp (congrFun hdg ν)).resolve_left (hdInv_ne ν)

/-- Odd-$L$-free necessary conditions in Theorem 4.5: invertibility of the unregularized SENSE
normal matrix implies $N^2 \le N_c |\Lambda_P|$ and
$\Lambda_N \subseteq \{\nu - r \bmod \Lambda_N : \nu \in \Lambda_P,\, r \in \Lambda_L\}$. -/
theorem card_and_subModGrid2D_of_isUnit_senseNormalMatrix {N Nc L : ℕ} [NeZero N]
    (hLN : L ≤ N) {ΛP : Finset (Grid2D N)} {c : Fin Nc → Grid2D L → ℂ}
    {s : Fin Nc → Grid2D N → ℂ} (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hunit : IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s))) :
    N ^ 2 ≤ Nc * ΛP.card ∧
      ∀ n : Grid2D N, ∃ ν ∈ ΛP, ∃ r : Grid2D L, n = subModGrid2D N ν r := by
  have hpos := coilSumSq_pos_of_isUnit ΛP s hunit
  have hrank := (isUnit_senseNormalMatrix_iff_rank_senseSparseMatrix hLN hs hpos).mp hunit
  have hcard : N ^ 2 ≤ Nc * ΛP.card := by
    calc N ^ 2 = Matrix.rank (senseSparseMatrix N ΛP c) := hrank.symm
      _ ≤ Fintype.card (Fin Nc × ↥ΛP) := Matrix.rank_le_card_height _
      _ = Nc * ΛP.card := by simp
  refine ⟨hcard, fun n ↦ ?_⟩
  have hinj : Function.Injective (senseSparseMatrix N ΛP c *ᵥ ·) :=
    (matrix_mulVec_injective_iff_rank_eq_card _).mpr (hrank.trans (card_grid2D N).symm)
  have hne : senseSparseMatrix N ΛP c *ᵥ Pi.single n (1 : ℂ) ≠ 0 := by
    intro h0
    have hsingle : (Pi.single n (1 : ℂ) : Grid2D N → ℂ) = 0 :=
      hinj (h0.trans (Matrix.mulVec_zero _).symm)
    have h1 := congrFun hsingle n
    simp at h1
  have hex : ∃ p : Fin Nc × ↥ΛP, (senseSparseMatrix N ΛP c *ᵥ Pi.single n (1 : ℂ)) p ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hne (funext hzero)
  rcases hex with ⟨⟨j, ⟨ν, hν⟩⟩, hp⟩
  have hcol : (senseSparseMatrix N ΛP c *ᵥ Pi.single n (1 : ℂ)) (j, ⟨ν, hν⟩) =
      ((N : ℂ) ^ 2) * zeroExtendCoeff N (c j) (subModGrid2D N ν n) := by
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      senseSparseMatrix_apply]
  rw [hcol] at hp
  have hzc : zeroExtendCoeff N (c j) (subModGrid2D N ν n) ≠ 0 := right_ne_zero_of_mul hp
  have hmem : (((subModGrid2D N ν n).1 : ℤ), ((subModGrid2D N ν n).2 : ℤ)) ∈
      centeredGrid2D L := by
    by_contra hnot; exact hzc (zeroExtendCoeff_of_notMem (c j) hnot)
  rw [mem_centeredGrid2D] at hmem
  let r₀ : Grid2D L := (⟨(subModGrid2D N ν n).1, hmem.1⟩, ⟨(subModGrid2D N ν n).2, hmem.2⟩)
  refine ⟨ν, hν, r₀, ?_⟩
  have hsub : subModGrid2D N ν r₀ = subModGrid2D N ν (subModGrid2D N ν n) := by
    rw [subModGrid2D_def, subModGrid2D_def]
  rw [hsub, subModGrid2D_self_cancel]

/-- Theorem 4.5 (`\label{invert1}`), support consequence for odd $L$: invertibility of the
unregularized SENSE normal matrix implies $N^2 \le N_c |\Lambda_P|$ and
$\Lambda_N \subseteq (\nu + \Lambda_L)_{\nu \in \Lambda_P}$ modulo $\Lambda_N$. -/
theorem card_and_support_of_isUnit_senseNormalMatrix {N Nc L : ℕ} [NeZero N]
    (hL : Odd L) (hLN : L ≤ N) {ΛP : Finset (Grid2D N)} {c : Fin Nc → Grid2D L → ℂ}
    {s : Fin Nc → Grid2D N → ℂ} (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hunit : IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s))) :
    N ^ 2 ≤ Nc * ΛP.card ∧
      ∀ n : Grid2D N, ∃ ν ∈ ΛP, ∃ r : Grid2D L, n = addShiftGrid2DEquiv N (r.1, r.2) ν := by
  rcases card_and_subModGrid2D_of_isUnit_senseNormalMatrix hLN hs hunit with ⟨hcard, hsub⟩
  refine ⟨hcard, fun n ↦ ?_⟩
  rcases hsub n with ⟨ν, hν, r₀, rfl⟩
  let r : Grid2D L :=
    (⟨-(r₀.1 : ℤ), neg_mem_centeredGrid1D_of_odd hL r₀.1.2⟩,
     ⟨-(r₀.2 : ℤ), neg_mem_centeredGrid1D_of_odd hL r₀.2.2⟩)
  refine ⟨ν, hν, r, ?_⟩
  rw [addShiftGrid2DEquiv_apply, subModGrid2D_def, toGrid2D_eq_iff]
  exact ⟨by dsimp only [r]; rw [sub_eq_add_neg], by dsimp only [r]; rw [sub_eq_add_neg]⟩

end SparseConvolutionRank

/-! ### 2. Corollary 4.1 (`\label{rank4}`): Coset Matrix Condition for $2\Lambda_{N/2}$ -/

section TwoGridCosetRank

/-- $N_c \times 4$ coset sensitivity matrix $\mathbf{G}_n$ in Corollary 4.1 (`\label{rank4}`) with
columns ordered as $(+N/4, +N/4), (+N/4, -N/4), (-N/4, +N/4), (-N/4, -N/4)$. -/
noncomputable def senseTwoGridCosetMatrix (N : ℕ) [NeZero N] {Nc : ℕ}
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) : Matrix (Fin Nc) (Fin 4) ℂ :=
  (alg4TwoGridMatrixG N s n).submatrix id Fin.rev

lemma senseTwoGridCosetMatrix_def (N : ℕ) [NeZero N] {Nc : ℕ}
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) :
    senseTwoGridCosetMatrix N s n = (alg4TwoGridMatrixG N s n).submatrix id Fin.rev := by rfl

@[simp, grind =] lemma senseTwoGridCosetMatrix_apply (N : ℕ) [NeZero N] {Nc : ℕ}
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) (j : Fin Nc) (t : Fin 4) :
    senseTwoGridCosetMatrix N s n j t = s j (alg4TwoGridCoset N n (Fin.rev t)) := by
  rw [senseTwoGridCosetMatrix_def, Matrix.submatrix_apply, id_eq, alg4TwoGridMatrixG_apply]

/-- Explicit column correspondence with `\ref{rank4}`: columns $0, 1, 2, 3$ of
`senseTwoGridCosetMatrix N s n` evaluate $s^{(j)}$ at
$n + (+N/4, +N/4), n + (+N/4, -N/4), n + (-N/4, +N/4), n + (-N/4, -N/4) \bmod \Lambda_N$. -/
theorem senseTwoGridCosetMatrix_cols (N : ℕ) [NeZero N] {Nc : ℕ}
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) (j : Fin Nc) :
    senseTwoGridCosetMatrix N s n j 0 =
        s j (toGrid2D N ((n.1 : ℤ) + (N / 4 : ℤ), (n.2 : ℤ) + (N / 4 : ℤ))) ∧
      senseTwoGridCosetMatrix N s n j 1 =
        s j (toGrid2D N ((n.1 : ℤ) + (N / 4 : ℤ), (n.2 : ℤ) - (N / 4 : ℤ))) ∧
      senseTwoGridCosetMatrix N s n j 2 =
        s j (toGrid2D N ((n.1 : ℤ) - (N / 4 : ℤ), (n.2 : ℤ) + (N / 4 : ℤ))) ∧
      senseTwoGridCosetMatrix N s n j 3 =
        s j (toGrid2D N ((n.1 : ℤ) - (N / 4 : ℤ), (n.2 : ℤ) - (N / 4 : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [senseTwoGridCosetMatrix_apply, alg4TwoGridCoset_def]
      congr 1; rw [toGrid2D_def]; congr 1 <;> congr 1 <;> norm_num [sub_eq_add_neg]

/-- Column permutation invariance of matrix rank for `senseTwoGridCosetMatrix`. -/
theorem rank_senseTwoGridCosetMatrix_eq (N : ℕ) [NeZero N] {Nc : ℕ}
    (s : Fin Nc → Grid2D N → ℂ) (n : Grid2D (N / 2)) :
    Matrix.rank (senseTwoGridCosetMatrix N s n) = Matrix.rank (alg4TwoGridMatrixG N s n) := by
  let eCol : Fin 4 ≃ Fin 4 := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  exact Matrix.rank_submatrix (alg4TwoGridMatrixG N s n) (Equiv.refl (Fin Nc)) eCol

/-- Corollary 4.1 (unnormalized version): if $4 \mid N$, `twoGridSubgrid N ⊆ ΛP`, and every
$N_c \times 4$ coset matrix `alg4TwoGridMatrixG N sTil n` has full column rank $4$, then
`senseNormalMatrix ΛP sTil` is invertible. -/
theorem isUnit_senseNormalMatrix_of_rank_alg4TwoGridMatrixG {N Nc : ℕ} [NeZero N]
    (hN4 : 4 ∣ N) {ΛP : Finset (Grid2D N)} (hsub : twoGridSubgrid N ⊆ ΛP)
    {sTil : Fin Nc → Grid2D N → ℂ}
    (hrank : ∀ n : Grid2D (N / 2), Matrix.rank (alg4TwoGridMatrixG N sTil n) = 4) :
    IsUnit (senseNormalMatrix ΛP sTil) := by
  have hunit_blk : ∀ n : Grid2D (N / 2), IsUnit (alg4TwoGridBlockMatrix N 0 sTil n) := by
    intro n
    let G := alg4TwoGridMatrixG N sTil n
    rw [alg4TwoGridBlockMatrix_zero_eq_conjTranspose_mul, ← Matrix.mulVec_injective_iff_isUnit]
    have hG_inj : Function.Injective (G *ᵥ ·) :=
      (matrix_mulVec_injective_iff_rank_eq_card G).mpr ((hrank n).trans (Fintype.card_fin 4).symm)
    intro u v huv
    have hdiff : (Gᴴ * G) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hG0 : G *ᵥ (u - v) = 0 := (Matrix.conjTranspose_mul_self_mulVec_eq_zero G (u - v)).mp hdiff
    exact sub_eq_zero.mp (hG_inj (hG0.trans (Matrix.mulVec_zero _).symm))
  have hreg : IsUnit (senseRegMatrix 0 (twoGridSubgrid N) sTil) :=
    (alg4TwoGridSolve_solves_riesig hN4 0 sTil (fun _ ↦ 0) hunit_blk).1
  rw [senseRegMatrix_zero] at hreg
  exact isUnit_senseNormalMatrix_of_subset hsub hreg

/-- Corollary 4.1 (`\label{rank4}`): if $4 \mid N$, `twoGridSubgrid N ⊆ ΛP`,
$\sum_j |s_\nu^{(j)}|^2 > 0$ for all $\nu \in \Lambda_N$, and each $N_c \times 4$ coset matrix
`senseTwoGridCosetMatrix N s n` has full rank $4$, then
`senseNormalMatrix ΛP (normCoilSensitivity 0 s)` is invertible. -/
theorem isUnit_senseNormalMatrix_of_rank_senseTwoGridCosetMatrix {N Nc : ℕ} [NeZero N]
    (hN4 : 4 ∣ N) {ΛP : Finset (Grid2D N)} (hsub : twoGridSubgrid N ⊆ ΛP)
    {s : Fin Nc → Grid2D N → ℂ} (hpos : ∀ ν : Grid2D N, 0 < coilSumSq s ν)
    (hrank : ∀ n : Grid2D (N / 2), Matrix.rank (senseTwoGridCosetMatrix N s n) = 4) :
    IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)) := by
  refine isUnit_senseNormalMatrix_of_rank_alg4TwoGridMatrixG hN4 hsub fun n ↦ ?_
  let dInv : Fin 4 → ℂ := fun t ↦ (Real.sqrt (coilSumSq s (alg4TwoGridCoset N n t)) : ℂ)⁻¹
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal dInv
  have hD_det : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (hpos (alg4TwoGridCoset N n t))).ne')
  have hG_eq : alg4TwoGridMatrixG N (normCoilSensitivity 0 s) n = alg4TwoGridMatrixG N s n * D := by
    ext j t
    rw [alg4TwoGridMatrixG_apply, Matrix.mul_diagonal, alg4TwoGridMatrixG_apply,
      normCoilSensitivity_of_lt j (hpos (alg4TwoGridCoset N n t))]
    dsimp only [dInv]; ring
  rw [hG_eq, Matrix.rank_mul_eq_left_of_isUnit_det D _ hD_det, ← rank_senseTwoGridCosetMatrix_eq]
  exact hrank n

/-- Corollary 4.1 (`\label{rank4}`), ACS-union specialization: if $4 \mid N$,
$\Lambda_{M+L-1} \cup 2\Lambda_{N/2} \subseteq \Lambda_P$, $\sum_j |s_\nu^{(j)}|^2 > 0$, and each
`senseTwoGridCosetMatrix N s n` has rank $4$, then `senseNormalMatrix ΛP (normCoilSensitivity 0 s)`
is invertible. -/
theorem isUnit_senseNormalMatrix_of_acs_union_twoGrid {N Nc M L : ℕ} [NeZero N]
    (hN4 : 4 ∣ N) {ΛP : Finset (Grid2D N)}
    (hsub : acsSubgrid N (M + L - 1) ∪ twoGridSubgrid N ⊆ ΛP)
    {s : Fin Nc → Grid2D N → ℂ} (hpos : ∀ ν : Grid2D N, 0 < coilSumSq s ν)
    (hrank : ∀ n : Grid2D (N / 2), Matrix.rank (senseTwoGridCosetMatrix N s n) = 4) :
    IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)) :=
  isUnit_senseNormalMatrix_of_rank_senseTwoGridCosetMatrix hN4
    (Finset.Subset.trans Finset.subset_union_right hsub) hpos hrank

end TwoGridCosetRank

/-! ### 3. Joint Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness for Theorem 4.5 and Corollary 4.1 on $N = 8$, $N_c = 4$, $M = 3$,
$L = 3$ ($M \ge L$, $2L < N$), with strict subsampling $\Lambda_P = 2\Lambda_4 \cup \Lambda_5
\subsetneq \Lambda_8$ and plane-wave trigonometric coil sensitivities at frequencies
$(0,0), (1,0), (0,1), (1,1)$. -/
theorem exists_senseInvertibility_witness :
    ∃ (ΛP : Finset (Grid2D 8)) (c : Fin 4 → Grid2D 3 → ℂ) (s : Fin 4 → Grid2D 8 → ℂ),
      (3 : ℕ) ≤ 3 ∧
      ΛP ≠ Finset.univ ∧
      acsSubgrid 8 (3 + 3 - 1) ⊆ ΛP ∧
      twoGridSubgrid 8 ⊆ ΛP ∧
      (∀ j : Fin 4, s j = coilSensitivity (N := 8) (c j)) ∧
      (∀ ν : Grid2D 8, 0 < coilSumSq s ν) ∧
      (∀ n : Grid2D (8 / 2), Matrix.rank (senseTwoGridCosetMatrix 8 s n) = 4) ∧
      IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)) ∧
      Matrix.rank (senseSparseMatrix 8 ΛP c) = 64 := by
  let ΛP : Finset (Grid2D 8) := twoGridSubgrid 8 ∪ acsSubgrid 8 5
  let x0 : Grid1D 3 := ⟨0, zero_mem_centeredGrid1D (by decide)⟩
  let x1 : Grid1D 3 := ⟨1, by rw [mem_centeredGrid1D]; omega⟩
  let freq : Fin 4 → Grid2D 3 := ![(x0, x0), (x1, x0), (x0, x1), (x1, x1)]
  let c : Fin 4 → Grid2D 3 → ℂ := fun j r ↦ if r = freq j then 1 else 0
  let s : Fin 4 → Grid2D 8 → ℂ := fun j ↦ coilSensitivity (N := 8) (c j)
  have hne : ΛP ≠ Finset.univ := by
    let p : Grid2D 8 :=
      (⟨-4, by rw [mem_centeredGrid1D]; omega⟩, ⟨3, by rw [mem_centeredGrid1D]; omega⟩)
    have hp : p ∉ ΛP := by
      simp only [ΛP, Finset.mem_union, mem_twoGridSubgrid, mem_acsSubgrid, mem_centeredGrid2D,
        mem_centeredGrid1D, p]
      omega
    intro h; exact hp (h ▸ Finset.mem_univ p)
  have hACS : acsSubgrid 8 (3 + 3 - 1) ⊆ ΛP := by
    rw [show 3 + 3 - 1 = 5 by decide]; exact Finset.subset_union_right
  have hTwo : twoGridSubgrid 8 ⊆ ΛP := Finset.subset_union_left
  have hs : ∀ j : Fin 4, s j = coilSensitivity (N := 8) (c j) := fun _ ↦ rfl
  have hs_eval : ∀ (j : Fin 4) (ν : Grid2D 8),
      s j ν = (dftOmega 8) ^ (-(((freq j).1 : ℤ) * (ν.1 : ℤ) + ((freq j).2 : ℤ) * (ν.2 : ℤ))) :=
    fun j ν ↦ by simp [s, c, coilSensitivity_apply]
  have hpos : ∀ ν : Grid2D 8, 0 < coilSumSq s ν := fun ν ↦ by
    have hnorm : ∀ j : Fin 4, ‖s j ν‖ = 1 := fun j ↦ by
      rw [hs_eval, norm_zpow, norm_dftOmega, one_zpow]
    simp [coilSumSq_def, hnorm]
  have hdft4 : (dftOmega 8) ^ (4 : ℤ) = -1 := by
    rw [dftOmega_def, ← Complex.exp_int_mul]
    have harg : (4 : ℤ) * (-2 * (Real.pi : ℂ) * Complex.I / ((8 : ℕ) : ℂ)) =
        -(Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hdftN4 : (dftOmega 8) ^ (-4 : ℤ) = -1 := by rw [zpow_neg, hdft4]; norm_num
  have hrank : ∀ n : Grid2D (8 / 2), Matrix.rank (senseTwoGridCosetMatrix 8 s n) = 4 := by
    intro n
    let G := alg4TwoGridMatrixG 8 s n
    have hG_gram : Gᴴ * G = (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext a b
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hterm : ∀ j : Fin 4,
          Gᴴ a j * G j b = (dftOmega 8) ^
            (((freq j).1 : ℤ) *
                (((alg4TwoGridCoset 8 n a).1 : ℤ) - ((alg4TwoGridCoset 8 n b).1 : ℤ)) +
              ((freq j).2 : ℤ) *
                (((alg4TwoGridCoset 8 n a).2 : ℤ) - ((alg4TwoGridCoset 8 n b).2 : ℤ))) :=
        fun j ↦ by
          simp only [G, Matrix.conjTranspose_apply, alg4TwoGridMatrixG_apply, hs_eval,
            star_dftOmega_zpow, ← zpow_add₀ (dftOmega_ne_zero 8)]
          congr 1; ring
      have ha := coe_alg4TwoGridCoset (N := 8) (by decide : 4 ∣ 8) n a
      have hb := coe_alg4TwoGridCoset (N := 8) (by decide : 4 ∣ 8) n b
      have h1 : ((alg4TwoGridCoset 8 n a).1 : ℤ) - ((alg4TwoGridCoset 8 n b).1 : ℤ) =
          ((2 * ((a.1 / 2 : ℕ) : ℤ) - 1) - (2 * ((b.1 / 2 : ℕ) : ℤ) - 1)) * 2 := by
        rw [ha.1, hb.1]; norm_num; ring
      have h2 : ((alg4TwoGridCoset 8 n a).2 : ℤ) - ((alg4TwoGridCoset 8 n b).2 : ℤ) =
          ((2 * ((a.1 % 2 : ℕ) : ℤ) - 1) - (2 * ((b.1 % 2 : ℕ) : ℤ) - 1)) * 2 := by
        rw [ha.2, hb.2]; norm_num; ring
      simp_rw [hterm, h1, h2, Fin.sum_univ_four]
      fin_cases a <;> fin_cases b <;>
        simp [freq, x0, x1, hdft4, hdftN4] <;> norm_num
    have h4_unit : IsUnit ((4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :=
      ⟨⟨(4 : ℂ) • 1, (4⁻¹ : ℂ) • 1, by simp [smul_smul], by simp [smul_smul]⟩, rfl⟩
    have h4_rank : (Gᴴ * G).rank = 4 := by
      rw [hG_gram, Matrix.rank_of_isUnit _ h4_unit, Fintype.card_fin]
    have hge : 4 ≤ G.rank := h4_rank.symm.trans_le (Matrix.rank_mul_le_right Gᴴ G)
    have hle : G.rank ≤ 4 := Matrix.rank_le_width G
    rw [rank_senseTwoGridCosetMatrix_eq]
    exact le_antisymm hle hge
  have hunit : IsUnit (senseNormalMatrix ΛP (normCoilSensitivity 0 s)) :=
    isUnit_senseNormalMatrix_of_rank_senseTwoGridCosetMatrix (by decide) hTwo hpos hrank
  have hsparse : Matrix.rank (senseSparseMatrix 8 ΛP c) = 64 := by
    have hr := (isUnit_senseNormalMatrix_iff_rank_senseSparseMatrix (by decide) hs hpos).mp hunit
    simpa using hr
  exact ⟨ΛP, c, s, le_rfl, hne, hACS, hTwo, hs, hpos, hrank, hunit, hsparse⟩

end NonVacuityWitness

end Papers.arxiv_2403_12611
