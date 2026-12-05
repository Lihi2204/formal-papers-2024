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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2403_12611.DiscreteModel

/-!
# MOCCA Calibration Matrices, Nullspace Theorem, and SENSE Normal Equations

Subsampling projection, periodic $k$-space data block matrices, MOCCA calibration matrices,
the fundamental nullspace relation $\mathbf{A}_N \mathbf{c} = \mathbf{0}$ (and ACS/cyclic
variants), and regularized SENSE operators:

1. **Subsampling projection and MOCCA matrices**: `samplingProj` ($\mathcal{P}$),
   `dataBlockMatrix` ($\mathbf{Y}_{M,L}$), `moccaMatrix` ($\mathbf{A}_M$),
   `cyclicMoccaMatrix` ($\mathbf{A}_{M,0}$), ACS projection invariance, and the fundamental
   annihilation theorems `moccaMatrix_full_mulVec_self_eq_zero`,
   `moccaMatrix_mulVec_self_eq_zero`, and `cyclicMoccaMatrix_mulVec_self_eq_zero`.
2. **SENSE forward and normal operators**: `senseCoilMatrix` ($\mathbf{B}^{(j)}$),
   `senseNormalMatrix` ($\sum_j (\mathbf{B}^{(j)})^* \mathbf{B}^{(j)}$),
   `senseRegMatrix` ($\beta \mathbf{I} + \sum_j (\mathbf{B}^{(j)})^* \mathbf{B}^{(j)}$), and
   `senseRHS` with Hermitian, positive semidefinite, and positive definite invertibility lemmas.

## Main declarations

- `Papers.«arxiv-2403.12611».samplingProj`,
  `Papers.«arxiv-2403.12611».dataBlockMatrix`,
  `Papers.«arxiv-2403.12611».dataBlockMatrix_centeredDFT2D_mulVec`,
  `Papers.«arxiv-2403.12611».moccaMatrix`,
  `Papers.«arxiv-2403.12611».cyclicMoccaMatrix`,
  `Papers.«arxiv-2403.12611».moccaMatrix_samplingProj_eq`,
  `Papers.«arxiv-2403.12611».moccaMatrix_full_mulVec_self_eq_zero`,
  `Papers.«arxiv-2403.12611».moccaMatrix_mulVec_self_eq_zero`,
  `Papers.«arxiv-2403.12611».cyclicMoccaMatrix_mulVec_self_eq_zero`.
- `Papers.«arxiv-2403.12611».senseCoilMatrix`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix`,
  `Papers.«arxiv-2403.12611».senseRegMatrix`,
  `Papers.«arxiv-2403.12611».senseRHS`,
  `Papers.«arxiv-2403.12611».posSemidef_senseNormalMatrix`,
  `Papers.«arxiv-2403.12611».posDef_senseRegMatrix`,
  `Papers.«arxiv-2403.12611».isUnit_senseRegMatrix`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 2.2: subsampling projection $\mathcal{P}$ and data block
  matrices $\mathbf{Y}_{M,L}^{(j)}$.
- `Parallel-MRItrig_new.tex` Section 3.1 (`\label{sec:Mocca}`), Theorem 3.1 (`\label{theoc}`),
  equations (`\label{gross}`), (`\label{lins}`), (`\label{AM}`), (`\label{riesig}`), and
  Remark 3.3 item 2: MOCCA matrix $\mathbf{A}_N$, ACS restriction $\mathbf{A}_M$, cyclic
  calibration matrix $\mathbf{A}_{M,0}$, and SENSE normal system.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2403_12611

private lemma diagonal_mulVec_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℂ) : Matrix.diagonal a *ᵥ b = a * b :=
  funext fun i ↦ Matrix.mulVec_diagonal a b i

/-! ### 1. Subsampling Projection, Data Blocks, and MOCCA Matrices -/

section MoccaMatrices

/-- Diagonal projection matrix $\mathcal{P}$ onto acquired $k$-space indices
$\Lambda_{\mathcal P}$. -/
def samplingProj {N : ℕ} (ΛP : Finset (Grid2D N)) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  Matrix.diagonal fun ν ↦ if ν ∈ ΛP then 1 else 0

lemma samplingProj_def {N : ℕ} (ΛP : Finset (Grid2D N)) :
    samplingProj ΛP = Matrix.diagonal fun ν ↦ if ν ∈ ΛP then 1 else 0 := by rfl

@[simp, grind =] lemma samplingProj_apply_diag {N : ℕ} (ΛP : Finset (Grid2D N)) (ν : Grid2D N) :
    samplingProj ΛP ν ν = if ν ∈ ΛP then 1 else 0 := by simp [samplingProj]

/-- The $k$-space subsampling projection matrix is self-adjoint. -/
@[simp, grind =] theorem conjTranspose_samplingProj {N : ℕ} (ΛP : Finset (Grid2D N)) :
    (samplingProj ΛP)ᴴ = samplingProj ΛP := by
  ext μ ν
  by_cases h : μ = ν
  · subst h; by_cases hm : μ ∈ ΛP <;> simp [samplingProj, hm]
  · simp [samplingProj, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- The $k$-space subsampling projection matrix is idempotent: $\mathcal{P}^2 = \mathcal{P}$. -/
@[simp, grind =] theorem samplingProj_mul_self {N : ℕ} (ΛP : Finset (Grid2D N)) :
    samplingProj ΛP * samplingProj ΛP = samplingProj ΛP := by
  rw [samplingProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext ν; by_cases h : ν ∈ ΛP <;> simp [h]

/-- Action of `samplingProj ΛP` on a $k$-space vector. -/
@[simp, grind =] theorem samplingProj_mulVec_apply {N : ℕ} (ΛP : Finset (Grid2D N))
    (y : Grid2D N → ℂ) (ν : Grid2D N) :
    (samplingProj ΛP *ᵥ y) ν = if ν ∈ ΛP then y ν else 0 := by
  rw [samplingProj_def, Matrix.mulVec_diagonal]; by_cases h : ν ∈ ΛP <;> simp [h]

lemma samplingProj_mulVec_idem {N : ℕ} (ΛP : Finset (Grid2D N)) (y : Grid2D N → ℂ) :
    samplingProj ΛP *ᵥ (samplingProj ΛP *ᵥ y) = samplingProj ΛP *ᵥ y := by
  rw [Matrix.mulVec_mulVec, samplingProj_mul_self]

/-- Full-grid sampling projection equals the identity matrix. -/
@[simp, grind =] theorem samplingProj_univ (N : ℕ) :
    samplingProj (Finset.univ : Finset (Grid2D N)) = 1 := by simp [samplingProj]

/-- Subsampling projection is contractive in the Euclidean $2$-norm. -/
theorem sum_norm_sq_samplingProj_mulVec_le {N : ℕ} (ΛP : Finset (Grid2D N))
    (y : Grid2D N → ℂ) :
    (∑ ν : Grid2D N, ‖(samplingProj ΛP *ᵥ y) ν‖ ^ 2) ≤ ∑ ν : Grid2D N, ‖y ν‖ ^ 2 := by
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [samplingProj_mulVec_apply]; by_cases h : ν ∈ ΛP <;> simp [h]

/-- Periodic $k$-space data block matrix $\mathbf{Y}_{M,L} = (y_{(\nu - r) \bmod \Lambda_N})$. -/
def dataBlockMatrix (N : ℕ) [NeZero N] (M L : ℕ) (y : Grid2D N → ℂ) :
    Matrix (Grid2D M) (Grid2D L) ℂ := Matrix.of fun ν r ↦ y (subModGrid2D N ν r)

lemma dataBlockMatrix_def (N : ℕ) [NeZero N] (M L : ℕ) (y : Grid2D N → ℂ) :
    dataBlockMatrix N M L y = Matrix.of fun ν r ↦ y (subModGrid2D N ν r) := by rfl

@[simp, grind =] lemma dataBlockMatrix_apply (N : ℕ) [NeZero N] (M L : ℕ) (y : Grid2D N → ℂ)
    (ν : Grid2D M) (r : Grid2D L) :
    dataBlockMatrix N M L y ν r = y (subModGrid2D N ν r) := by rfl

lemma dataBlockMatrix_mulVec_toGrid2D (N M L : ℕ) [NeZero N] (y : Grid2D N → ℂ)
    (v : Grid2D L → ℂ) (ν : Grid2D M) :
    (dataBlockMatrix N M L y *ᵥ v) ν =
      (dataBlockMatrix N N L y *ᵥ v) (toGrid2D N ((ν.1 : ℤ), (ν.2 : ℤ))) := by
  simp only [Matrix.mulVec, dotProduct, dataBlockMatrix_apply, subModGrid2D_toGrid2D_left]

/-- Factorization $\mathbf{Y}_{N,L} = \mathcal{F} \, \mathrm{diag}(u) \, \mathbf{W}$ for
$y = \mathcal{F} u$. -/
theorem dataBlockMatrix_centeredDFT2D_eq (N L : ℕ) [NeZero N] (u : Grid2D N → ℂ) :
    dataBlockMatrix N N L (centeredDFT2D N *ᵥ u) =
      centeredDFT2D N * Matrix.diagonal u * trigSynthesisMatrix N L := by
  ext ν r; rw [dataBlockMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.mul_diagonal, centeredDFT2D_apply, trigSynthesisMatrix_apply]
  have hmod :
      ((subModGrid2D N ν r).1 : ℤ) * (n.1 : ℤ) + ((subModGrid2D N ν r).2 : ℤ) * (n.2 : ℤ) ≡
        ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) +
          (-((r.1 : ℤ) * (n.1 : ℤ) + (r.2 : ℤ) * (n.2 : ℤ))) [ZMOD (N : ℤ)] := by
    convert ((coe_fst_subModGrid2D_modEq N ν r).mul_right (n.1 : ℤ)).add
      ((coe_snd_subModGrid2D_modEq N ν r).mul_right (n.2 : ℤ)) using 1; ring
  rw [dftOmega_zpow_eq_of_modEq hmod, zpow_add₀ (dftOmega_ne_zero N)]; ring

/-- Action of $\mathbf{Y}_{N,L}$ for $y = \mathcal{F} u$ on $v$ equals
$\mathcal{F}(u \circ \mathbf{W} v)$. -/
theorem dataBlockMatrix_centeredDFT2D_mulVec (N L : ℕ) [NeZero N]
    (u : Grid2D N → ℂ) (v : Grid2D L → ℂ) :
    dataBlockMatrix N N L (centeredDFT2D N *ᵥ u) *ᵥ v =
      centeredDFT2D N *ᵥ (u * coilSensitivity (N := N) v) := by
  rw [dataBlockMatrix_centeredDFT2D_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← coilSensitivity_def, diagonal_mulVec_eq_mul]

/-- Multi-coil MOCCA calibration matrix
$\mathbf{A}_M \in \mathbb{C}^{(N_c M^2) \times (N_c L^2)}$. -/
def moccaMatrix (N : ℕ) [NeZero N] {Nc : ℕ} (M L : ℕ) (y : Fin Nc → Grid2D N → ℂ) :
    Matrix (Fin Nc × Grid2D M) (Fin Nc × Grid2D L) ℂ :=
  Matrix.of fun p q ↦
    if q.1 = p.1 then -(∑ l ∈ Finset.univ.erase p.1, dataBlockMatrix N M L (y l) p.2 q.2)
    else dataBlockMatrix N M L (y p.1) p.2 q.2

lemma moccaMatrix_def (N : ℕ) [NeZero N] {Nc : ℕ} (M L : ℕ) (y : Fin Nc → Grid2D N → ℂ) :
    moccaMatrix N M L y = Matrix.of fun p q ↦
      if q.1 = p.1 then -(∑ l ∈ Finset.univ.erase p.1, dataBlockMatrix N M L (y l) p.2 q.2)
      else dataBlockMatrix N M L (y p.1) p.2 q.2 := by rfl

@[simp, grind =] lemma moccaMatrix_apply (N : ℕ) [NeZero N] {Nc : ℕ} (M L : ℕ)
    (y : Fin Nc → Grid2D N → ℂ) (p : Fin Nc × Grid2D M) (q : Fin Nc × Grid2D L) :
    moccaMatrix N M L y p q =
      if q.1 = p.1 then -(∑ l ∈ Finset.univ.erase p.1, dataBlockMatrix N M L (y l) p.2 q.2)
      else dataBlockMatrix N M L (y p.1) p.2 q.2 := by rfl

/-- Blockwise formula for `(moccaMatrix N M L y *ᵥ c) (j, ν)` in terms of pairwise cross-channel
differences $\mathbf{Y}_{M,L}^{(j)} c^{(\ell)} - \mathbf{Y}_{M,L}^{(\ell)} c^{(j)}$. -/
theorem moccaMatrix_mulVec_apply (N : ℕ) [NeZero N] {Nc : ℕ} (M L : ℕ)
    (y : Fin Nc → Grid2D N → ℂ) (c : Fin Nc × Grid2D L → ℂ) (j : Fin Nc) (ν : Grid2D M) :
    (moccaMatrix N M L y *ᵥ c) (j, ν) =
      ∑ l ∈ Finset.univ.erase j,
        ((dataBlockMatrix N M L (y j) *ᵥ fun r ↦ c (l, r)) ν -
          (dataBlockMatrix N M L (y l) *ᵥ fun r ↦ c (j, r)) ν) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag : (∑ r : Grid2D L, moccaMatrix N M L y (j, ν) (j, r) * c (j, r)) =
      -∑ l ∈ Finset.univ.erase j, (dataBlockMatrix N M L (y l) *ᵥ fun r ↦ c (j, r)) ν := by
    simp only [moccaMatrix_apply, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, neg_inj,
      Finset.sum_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_comm
  have hoff :
      (∑ l ∈ Finset.univ.erase j, ∑ r : Grid2D L, moccaMatrix N M L y (j, ν) (l, r) * c (l, r)) =
        ∑ l ∈ Finset.univ.erase j, (dataBlockMatrix N M L (y j) *ᵥ fun r ↦ c (l, r)) ν := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp [moccaMatrix_apply, Finset.ne_of_mem_erase hl, Matrix.mulVec, dotProduct]
  rw [hdiag, hoff, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- ACS invariance of `dataBlockMatrix N M L` under subsampling projection. -/
theorem dataBlockMatrix_samplingProj_eq {N M L : ℕ} [NeZero N]
    {ΛP : Finset (Grid2D N)} (hL : Odd L) (hMLN : M + L - 1 ≤ N)
    (hACS : acsSubgrid N (M + L - 1) ⊆ ΛP) (y : Grid2D N → ℂ) :
    dataBlockMatrix N M L (samplingProj ΛP *ᵥ y) = dataBlockMatrix N M L y := by
  ext ν r; simp [hACS (subModGrid2D_mem_acsSubgrid hL hMLN ν r)]

/-- ACS invariance of `moccaMatrix N M L` under subsampling projection. -/
theorem moccaMatrix_samplingProj_eq {N Nc M L : ℕ} [NeZero N]
    {ΛP : Finset (Grid2D N)} (hL : Odd L) (hMLN : M + L - 1 ≤ N)
    (hACS : acsSubgrid N (M + L - 1) ⊆ ΛP) (y : Fin Nc → Grid2D N → ℂ) :
    moccaMatrix N M L (fun j ↦ samplingProj ΛP *ᵥ y j) = moccaMatrix N M L y := by
  ext p q; simp only [moccaMatrix_apply, dataBlockMatrix_samplingProj_eq hL hMLN hACS]

/-- Cross-channel symmetry identity $\mathbf{Y}_{N,L}^{(j)} \mathbf{c}^{(\ell)} =
\mathbf{Y}_{N,L}^{(\ell)} \mathbf{c}^{(j)}$ under the discrete multi-coil forward model and
trigonometric coil sensitivities $\mathbf{s}^{(j)} = \mathbf{W} \mathbf{c}^{(j)}$. -/
theorem dataBlockMatrix_mulVec_comm {N Nc L : ℕ} [NeZero N]
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j)) (j l : Fin Nc) :
    dataBlockMatrix N N L (y j) *ᵥ c l = dataBlockMatrix N N L (y l) *ᵥ c j := by
  rw [hy j, hy l, kSpaceData_def, kSpaceData_def, dataBlockMatrix_centeredDFT2D_mulVec,
    dataBlockMatrix_centeredDFT2D_mulVec, hs j, hs l]
  congr 1; funext n; simp only [Pi.mul_apply]; ring

/-- Fundamental annihilation theorem for the full-grid MOCCA matrix: under
$\mathbf{s}^{(j)} = \mathbf{W} \mathbf{c}^{(j)}$ and
$\mathbf{y}^{(j)} = \mathcal{F}(\mathbf{m} \circ \mathbf{s}^{(j)})$, the stacked coefficient
vector $\mathbf{c}$ lies in the nullspace of $\mathbf{A}_N$ ($\mathbf{A}_N \mathbf{c} = 0$). -/
theorem moccaMatrix_full_mulVec_self_eq_zero {N Nc L : ℕ} [NeZero N]
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j)) :
    moccaMatrix N N L y *ᵥ Function.uncurry c = 0 := by
  funext ⟨j, ν⟩
  rw [moccaMatrix_mulVec_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  change (dataBlockMatrix N N L (y j) *ᵥ c l) ν - (dataBlockMatrix N N L (y l) *ᵥ c j) ν = 0
  rw [dataBlockMatrix_mulVec_comm hs hy j l, sub_self]

/-- Annihilation of the stacked coil parameter vector $\mathbf{c}$ by the ACS MOCCA matrix
$\mathbf{A}_M$: $\mathbf{A}_M \mathbf{c} = 0$ for every $M$. -/
theorem moccaMatrix_mulVec_self_eq_zero {N Nc M L : ℕ} [NeZero N]
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j)) :
    moccaMatrix N M L y *ᵥ Function.uncurry c = 0 := by
  funext ⟨j, ν⟩
  rw [moccaMatrix_mulVec_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  change (dataBlockMatrix N M L (y j) *ᵥ c l) ν - (dataBlockMatrix N M L (y l) *ᵥ c j) ν = 0
  rw [dataBlockMatrix_mulVec_toGrid2D (N := N) (M := M) (L := L) (y j) (c l) ν,
    dataBlockMatrix_mulVec_toGrid2D (N := N) (M := M) (L := L) (y l) (c j) ν,
    dataBlockMatrix_mulVec_comm hs hy j l, sub_self]

/-- Annihilation of $\mathbf{c}$ by $\mathbf{A}_M(\mathcal{P}\mathbf{y})$ directly from
subsampled $k$-space data whenever $\Lambda_{M+L-1} \subseteq \Lambda_{\mathcal P}$ and $L$ is
odd. -/
theorem moccaMatrix_samplingProj_mulVec_self_eq_zero {N Nc M L : ℕ} [NeZero N]
    {ΛP : Finset (Grid2D N)} (hL : Odd L) (hMLN : M + L - 1 ≤ N)
    (hACS : acsSubgrid N (M + L - 1) ⊆ ΛP)
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j)) :
    moccaMatrix N M L (fun j ↦ samplingProj ΛP *ᵥ y j) *ᵥ Function.uncurry c = 0 := by
  rw [moccaMatrix_samplingProj_eq hL hMLN hACS]
  exact moccaMatrix_mulVec_self_eq_zero hs hy

/-- Cyclic adjacent-pair calibration matrix $\mathbf{A}_{M,0}$ from Remark 3.3 item 2, pairing
channel $j$ with $(j + 1) \bmod N_c$. -/
def cyclicMoccaMatrix (N : ℕ) [NeZero N] {Nc : ℕ} (M L : ℕ) (y : Fin Nc → Grid2D N → ℂ) :
    Matrix (Fin Nc × Grid2D M) (Fin Nc × Grid2D L) ℂ :=
  Matrix.of fun p q ↦
    if q.1 = p.1 then -dataBlockMatrix N M L (y ⟨(p.1.1 + 1) % Nc, Nat.mod_lt _ p.1.pos⟩) p.2 q.2
    else if q.1 = ⟨(p.1.1 + 1) % Nc, Nat.mod_lt _ p.1.pos⟩ then
      dataBlockMatrix N M L (y p.1) p.2 q.2
    else 0

lemma cyclicMoccaMatrix_def (N : ℕ) [NeZero N] {Nc : ℕ} (M L : ℕ) (y : Fin Nc → Grid2D N → ℂ) :
    cyclicMoccaMatrix N M L y = Matrix.of fun p q ↦
      if q.1 = p.1 then
        -dataBlockMatrix N M L (y ⟨(p.1.1 + 1) % Nc, Nat.mod_lt _ p.1.pos⟩) p.2 q.2
      else if q.1 = ⟨(p.1.1 + 1) % Nc, Nat.mod_lt _ p.1.pos⟩ then
        dataBlockMatrix N M L (y p.1) p.2 q.2
      else 0 := by rfl

@[simp, grind =] lemma cyclicMoccaMatrix_apply (N : ℕ) [NeZero N] {Nc : ℕ} (M L : ℕ)
    (y : Fin Nc → Grid2D N → ℂ) (p : Fin Nc × Grid2D M) (q : Fin Nc × Grid2D L) :
    cyclicMoccaMatrix N M L y p q =
      if q.1 = p.1 then
        -dataBlockMatrix N M L (y ⟨(p.1.1 + 1) % Nc, Nat.mod_lt _ p.1.pos⟩) p.2 q.2
      else if q.1 = ⟨(p.1.1 + 1) % Nc, Nat.mod_lt _ p.1.pos⟩ then
        dataBlockMatrix N M L (y p.1) p.2 q.2
      else 0 := by rfl

/-- Annihilation of $\mathbf{c}$ by the cyclic calibration matrix $\mathbf{A}_{M,0}$
(Remark 3.3 item 2) for $N_c \ge 2$ coils. -/
theorem cyclicMoccaMatrix_mulVec_self_eq_zero {N Nc M L : ℕ} [NeZero N] (hNc : 2 ≤ Nc)
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j)) :
    cyclicMoccaMatrix N M L y *ᵥ Function.uncurry c = 0 := by
  funext ⟨j, ν⟩
  let jNext : Fin Nc := ⟨(j.1 + 1) % Nc, Nat.mod_lt _ j.pos⟩
  have h1 : jNext ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [jNext] at hv
    have hjlt : j.1 < Nc := j.2
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjlt) with hlt | heqN
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [← Nat.succ_eq_add_one, heqN, Nat.mod_self] at hv; omega
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair]
  have hsum : (∑ l : Fin Nc, ∑ r : Grid2D L,
      cyclicMoccaMatrix N M L y (j, ν) (l, r) * c l r) =
      -(dataBlockMatrix N M L (y jNext) *ᵥ c j) ν +
        (dataBlockMatrix N M L (y j) *ᵥ c jNext) ν := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hjNext_mem : jNext ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hjNext_mem]
    have hj_term : (∑ r : Grid2D L, cyclicMoccaMatrix N M L y (j, ν) (j, r) * c j r) =
        -(dataBlockMatrix N M L (y jNext) *ᵥ c j) ν := by
      simp [cyclicMoccaMatrix_apply, jNext, Matrix.mulVec, dotProduct]
    have hjNext_term : (∑ r : Grid2D L,
        cyclicMoccaMatrix N M L y (j, ν) (jNext, r) * c jNext r) =
        (dataBlockMatrix N M L (y j) *ᵥ c jNext) ν := by
      simp [cyclicMoccaMatrix_apply, h1, jNext, Matrix.mulVec, dotProduct]
    have hother : (∑ l ∈ (Finset.univ.erase j).erase jNext, ∑ r : Grid2D L,
        cyclicMoccaMatrix N M L y (j, ν) (l, r) * c l r) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      have hln : l ≠ jNext := Finset.ne_of_mem_erase hl
      simp [cyclicMoccaMatrix_apply, hlj, hln, jNext]
    rw [hj_term, hjNext_term, hother, add_zero]
  change (∑ l : Fin Nc, ∑ r : Grid2D L, cyclicMoccaMatrix N M L y (j, ν) (l, r) * c l r) = 0
  rw [hsum, dataBlockMatrix_mulVec_toGrid2D (N := N) (M := M) (L := L) (y jNext) (c j) ν,
    dataBlockMatrix_mulVec_toGrid2D (N := N) (M := M) (L := L) (y j) (c jNext) ν,
    dataBlockMatrix_mulVec_comm hs hy j jNext, neg_add_cancel]

end MoccaMatrices

/-! ### 2. SENSE Forward Operators and Regularized Normal Matrices -/

section SenseOperators

/-- Single-coil SENSE forward matrix
$\mathbf{B}^{(j)} = \mathcal{P} \mathcal{F} \mathrm{diag}(\tilde{s}^{(j)})$. -/
noncomputable def senseCoilMatrix {N : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Grid2D N → ℂ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  samplingProj ΛP * centeredDFT2D N * Matrix.diagonal sTil

lemma senseCoilMatrix_def {N : ℕ} (ΛP : Finset (Grid2D N)) (sTil : Grid2D N → ℂ) :
    senseCoilMatrix ΛP sTil = samplingProj ΛP * centeredDFT2D N * Matrix.diagonal sTil := by rfl

@[simp, grind =] lemma senseCoilMatrix_mulVec {N : ℕ} (ΛP : Finset (Grid2D N))
    (sTil m : Grid2D N → ℂ) :
    senseCoilMatrix ΛP sTil *ᵥ m = samplingProj ΛP *ᵥ (centeredDFT2D N *ᵥ (sTil * m)) := by
  rw [senseCoilMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    diagonal_mulVec_eq_mul]

lemma conjTranspose_senseCoilMatrix {N : ℕ} (ΛP : Finset (Grid2D N)) (sTil : Grid2D N → ℂ) :
    (senseCoilMatrix ΛP sTil)ᴴ =
      Matrix.diagonal (star sTil) * (centeredDFT2D N)ᴴ * samplingProj ΛP := by
  rw [senseCoilMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, conjTranspose_samplingProj, Matrix.mul_assoc]

/-- Adjoint action
$(\mathbf{B}^{(j)})^* y = N^2 \overline{\tilde{s}^{(j)}} \circ \mathcal{F}^{-1}(\mathcal{P} y)$. -/
theorem conjTranspose_senseCoilMatrix_mulVec {N : ℕ} [NeZero N] (ΛP : Finset (Grid2D N))
    (sTil y : Grid2D N → ℂ) :
    (senseCoilMatrix ΛP sTil)ᴴ *ᵥ y =
      ((N : ℂ) ^ 2) • (star sTil * (centeredIDFT2D N *ᵥ (samplingProj ΛP *ᵥ y))) := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hconj : (centeredDFT2D N)ᴴ = ((N : ℂ) ^ 2) • centeredIDFT2D N := by
    rw [centeredIDFT2D_eq_smul_conjTranspose, smul_smul, mul_inv_cancel₀ hN2, one_smul]
  rw [conjTranspose_senseCoilMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hconj,
    Matrix.smul_mulVec, Matrix.mulVec_smul, diagonal_mulVec_eq_mul]

/-- Unregularized SENSE normal matrix $\sum_{j=0}^{N_c-1} (\mathbf{B}^{(j)})^* \mathbf{B}^{(j)}$. -/
noncomputable def senseNormalMatrix {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  ∑ j : Fin Nc, (senseCoilMatrix ΛP (sTil j))ᴴ * senseCoilMatrix ΛP (sTil j)

lemma senseNormalMatrix_def {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : senseNormalMatrix ΛP sTil =
    ∑ j : Fin Nc, (senseCoilMatrix ΛP (sTil j))ᴴ * senseCoilMatrix ΛP (sTil j) := by rfl

lemma senseNormalMatrix_mulVec {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (m : Grid2D N → ℂ) :
    senseNormalMatrix ΛP sTil *ᵥ m =
      ∑ j : Fin Nc, (senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (senseCoilMatrix ΛP (sTil j) *ᵥ m) := by
  rw [senseNormalMatrix_def, Matrix.sum_mulVec]; simp only [← Matrix.mulVec_mulVec]

/-- Tikhonov-regularized SENSE normal matrix
$\beta \mathbf{I}_{N^2} + \sum_{j=0}^{N_c-1} (\mathbf{B}^{(j)})^* \mathbf{B}^{(j)}$. -/
noncomputable def senseRegMatrix {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  (β : ℂ) • 1 + senseNormalMatrix ΛP sTil

lemma senseRegMatrix_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) :
    senseRegMatrix β ΛP sTil = (β : ℂ) • 1 + senseNormalMatrix ΛP sTil := by rfl

@[simp, grind =] lemma senseRegMatrix_zero {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : senseRegMatrix 0 ΛP sTil = senseNormalMatrix ΛP sTil := by
  simp [senseRegMatrix]

/-- Right-hand side vector $\sum_{j=0}^{N_c-1} (\mathbf{B}^{(j)})^* \mathcal{P} y^{(j)}$. -/
noncomputable def senseRHS {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (yP : Fin Nc → Grid2D N → ℂ) : Grid2D N → ℂ :=
  ∑ j : Fin Nc, (senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (samplingProj ΛP *ᵥ yP j)

lemma senseRHS_def {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (yP : Fin Nc → Grid2D N → ℂ) : senseRHS ΛP sTil yP =
    ∑ j : Fin Nc, (senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (samplingProj ΛP *ᵥ yP j) := by rfl

/-- Inverse-DFT formula for `senseRHS`. -/
theorem senseRHS_eq_smul_sum_idft {N Nc : ℕ} [NeZero N] (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) :
    senseRHS ΛP sTil yP = ((N : ℂ) ^ 2) •
      ∑ j : Fin Nc, star (sTil j) * (centeredIDFT2D N *ᵥ (samplingProj ΛP *ᵥ yP j)) := by
  rw [senseRHS_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_senseCoilMatrix_mulVec, samplingProj_mulVec_idem]

/-- The unregularized SENSE normal matrix is positive semidefinite. -/
theorem posSemidef_senseNormalMatrix {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : (senseNormalMatrix ΛP sTil).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun j _ ↦
    Matrix.posSemidef_conjTranspose_mul_self (senseCoilMatrix ΛP (sTil j))

/-- The unregularized SENSE normal matrix is Hermitian. -/
theorem isHermitian_senseNormalMatrix {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : (senseNormalMatrix ΛP sTil).IsHermitian :=
  (posSemidef_senseNormalMatrix ΛP sTil).isHermitian

/-- Nullspace characterization of `senseNormalMatrix`. -/
theorem senseNormalMatrix_mulVec_eq_zero_iff {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (g : Grid2D N → ℂ) :
    senseNormalMatrix ΛP sTil *ᵥ g = 0 ↔
      ∀ j : Fin Nc, senseCoilMatrix ΛP (sTil j) *ᵥ g = 0 := by
  rw [← (posSemidef_senseNormalMatrix ΛP sTil).dotProduct_mulVec_zero_iff,
    senseNormalMatrix_mulVec, dotProduct_sum]
  have hterm : ∀ j : Fin Nc,
      star g ⬝ᵥ ((senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (senseCoilMatrix ΛP (sTil j) *ᵥ g)) =
        star (senseCoilMatrix ΛP (sTil j) *ᵥ g) ⬝ᵥ (senseCoilMatrix ΛP (sTil j) *ᵥ g) := fun j ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp_rw [hterm]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ dotProduct_star_self_nonneg _)]
  simp [dotProduct_star_self_eq_zero]

/-- Monotonicity of the Rayleigh quotient of `senseNormalMatrix` with respect to $\Lambda_P$. -/
theorem re_dotProduct_senseNormalMatrix_mono {N Nc : ℕ} {ΛP₁ ΛP₂ : Finset (Grid2D N)}
    (hsub : ΛP₁ ⊆ ΛP₂) (sTil : Fin Nc → Grid2D N → ℂ) (g : Grid2D N → ℂ) :
    RCLike.re (star g ⬝ᵥ (senseNormalMatrix ΛP₁ sTil *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ (senseNormalMatrix ΛP₂ sTil *ᵥ g)) := by
  have hterm : ∀ (ΛP : Finset (Grid2D N)) (j : Fin Nc),
      RCLike.re (star g ⬝ᵥ
        ((senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (senseCoilMatrix ΛP (sTil j) *ᵥ g))) =
        ∑ ν ∈ ΛP, ‖(centeredDFT2D N *ᵥ (sTil j * g)) ν‖ ^ 2 := fun ΛP j ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, dotProduct, map_sum,
      senseCoilMatrix_mulVec]
    have hitem : ∀ ν : Grid2D N,
        RCLike.re ((star (samplingProj ΛP *ᵥ (centeredDFT2D N *ᵥ (sTil j * g)))) ν *
          (samplingProj ΛP *ᵥ (centeredDFT2D N *ᵥ (sTil j * g))) ν) =
          if ν ∈ ΛP then ‖(centeredDFT2D N *ᵥ (sTil j * g)) ν‖ ^ 2 else 0 := fun ν ↦ by
      simp only [Pi.star_apply, samplingProj_mulVec_apply]
      by_cases hν : ν ∈ ΛP
      · simp only [hν, ↓reduceIte, RCLike.star_def, RCLike.conj_mul, ← map_pow]
        exact RCLike.ofReal_re _
      · simp [hν]
    simp_rw [hitem, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [senseNormalMatrix_mulVec, dotProduct_sum, map_sum, hterm]
  exact Finset.sum_le_sum fun j _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- Enlarging the acquired index set $\Lambda_P$ preserves invertibility of `senseNormalMatrix`. -/
theorem isUnit_senseNormalMatrix_of_subset {N Nc : ℕ} {ΛP₁ ΛP₂ : Finset (Grid2D N)}
    (hsub : ΛP₁ ⊆ ΛP₂) {sTil : Fin Nc → Grid2D N → ℂ}
    (hunit : IsUnit (senseNormalMatrix ΛP₁ sTil)) :
    IsUnit (senseNormalMatrix ΛP₂ sTil) := by
  rw [← Matrix.mulVec_injective_iff_isUnit] at hunit ⊢
  intro u v huv
  have hdiff : senseNormalMatrix ΛP₂ sTil *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hle : RCLike.re (star (u - v) ⬝ᵥ (senseNormalMatrix ΛP₁ sTil *ᵥ (u - v))) ≤ 0 := by
    have hle' := re_dotProduct_senseNormalMatrix_mono hsub sTil (u - v)
    simpa [hdiff] using hle'
  have hnonneg : (0 : ℂ) ≤ star (u - v) ⬝ᵥ (senseNormalMatrix ΛP₁ sTil *ᵥ (u - v)) :=
    (posSemidef_senseNormalMatrix ΛP₁ sTil).dotProduct_mulVec_nonneg (u - v)
  have hge : 0 ≤ RCLike.re (star (u - v) ⬝ᵥ (senseNormalMatrix ΛP₁ sTil *ᵥ (u - v))) :=
    (Complex.le_def.mp hnonneg).1
  have hzero : RCLike.re (star (u - v) ⬝ᵥ (senseNormalMatrix ΛP₁ sTil *ᵥ (u - v))) = 0 :=
    le_antisymm hle hge
  have him : RCLike.im (star (u - v) ⬝ᵥ (senseNormalMatrix ΛP₁ sTil *ᵥ (u - v))) = 0 :=
    (Complex.le_def.mp hnonneg).2.symm
  have hdot : star (u - v) ⬝ᵥ (senseNormalMatrix ΛP₁ sTil *ᵥ (u - v)) = 0 :=
    Complex.ext hzero him
  have hker := (posSemidef_senseNormalMatrix ΛP₁ sTil).dotProduct_mulVec_zero_iff.mp hdot
  exact sub_eq_zero.mp (hunit (hker.trans (Matrix.mulVec_zero _).symm))

/-- The regularized SENSE normal matrix is Hermitian for every real parameter $\beta$. -/
theorem isHermitian_senseRegMatrix {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) : (senseRegMatrix β ΛP sTil).IsHermitian := by
  rw [Matrix.IsHermitian, senseRegMatrix_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one,
    (isHermitian_senseNormalMatrix ΛP sTil).eq]

/-- For $\beta \ge 0$, the regularized SENSE normal matrix is positive semidefinite. -/
theorem posSemidef_senseRegMatrix {N Nc : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (ΛP : Finset (Grid2D N)) (sTil : Fin Nc → Grid2D N → ℂ) :
    (senseRegMatrix β ΛP sTil).PosSemidef :=
  ((Matrix.PosSemidef.one).smul (Complex.zero_le_real.mpr hβ)).add
    (posSemidef_senseNormalMatrix ΛP sTil)

/-- For $\beta > 0$, the regularized SENSE normal matrix is strictly positive definite. -/
theorem posDef_senseRegMatrix {N Nc : ℕ} {β : ℝ} (hβ : 0 < β)
    (ΛP : Finset (Grid2D N)) (sTil : Fin Nc → Grid2D N → ℂ) :
    (senseRegMatrix β ΛP sTil).PosDef :=
  ((Matrix.PosDef.one).smul (Complex.zero_lt_real.mpr hβ)).add_posSemidef
    (posSemidef_senseNormalMatrix ΛP sTil)

/-- For $\beta > 0$, the regularized SENSE normal matrix is invertible. -/
theorem isUnit_senseRegMatrix {N Nc : ℕ} {β : ℝ} (hβ : 0 < β)
    (ΛP : Finset (Grid2D N)) (sTil : Fin Nc → Grid2D N → ℂ) :
    IsUnit (senseRegMatrix β ΛP sTil) :=
  (posDef_senseRegMatrix hβ ΛP sTil).isUnit

end SenseOperators

end Papers.arxiv_2403_12611
