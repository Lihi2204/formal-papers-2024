module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.LSQR
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for SVE Characterization of GSVD and Generalized Golub–Kahan Bidiagonalization

This module defines the paper-level structures, weighted inner products, induced operators,
singular value expansion predicates, and constructive generalized Golub–Kahan bidiagonalization
(`gGKB`) recurrences for `arXiv:2404.00655v1`.

## Main declarations

* `Papers.«arxiv-2404.00655».sigmaA`, `Papers.«arxiv-2404.00655».sigmaL`,
  `Papers.«arxiv-2404.00655».factorCA`, `Papers.«arxiv-2404.00655».factorSL`,
  `Papers.«arxiv-2404.00655».gsvdCos`, `Papers.«arxiv-2404.00655».gsvdSin`,
  `Papers.«arxiv-2404.00655».gsvdVal`, `Papers.«arxiv-2404.00655».PaperGSVD`:
  block-partitioned GSVD factors, nontrivial generalized singular values, and GSVD bundle.
* `Papers.«arxiv-2404.00655».mInner`, `Papers.«arxiv-2404.00655».mNorm`,
  `Papers.«arxiv-2404.00655».rangeProj`, `Papers.«arxiv-2404.00655».kerProj`,
  `Papers.«arxiv-2404.00655».IsMOrthonormalCols`,
  `Papers.«arxiv-2404.00655».inducedOpAdjointVec`, `Papers.«arxiv-2404.00655».IsSVE`:
  weighted bilinear form and norm on $\mathcal{R}(M)$, orthogonal projectors, Hilbert-space
  adjoint of the induced operator $\mathcal{A}$, and singular value expansion predicate.
* `Papers.«arxiv-2404.00655».ggkbU`, `Papers.«arxiv-2404.00655».ggkbAlpha`,
  `Papers.«arxiv-2404.00655».ggkbV`, `Papers.«arxiv-2404.00655».ggkbBeta`,
  `Papers.«arxiv-2404.00655».ggkbUMat`, `Papers.«arxiv-2404.00655».ggkbVMat`,
  `Papers.«arxiv-2404.00655».ggkbBidiag`:
  constructive generalized Golub–Kahan bidiagonalization (`gGKB`) sequences and matrices.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Sections 1–4 (`\label{thm_gsvd}`, `\label{Amap}`, `\label{alg:gGKB}`).
-/

@[expose] public section

namespace Papers.arxiv_2404_00655

open scoped Matrix

/-! ### 1. Block-Partitioned GSVD Factors and Generalized Singular Values -/

/-- Upper-left `m × r` diagonal block $\Sigma_A = \mathrm{diag}(I_{q_1}, C_{q_2}, \mathbf{0})$
of the GSVD factor $C_A$. -/
def sigmaA (m r q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.gsvdSigmaB m r q₁ q₂ cMid

/-- Definitional expansion of `sigmaA`. -/
theorem sigmaA_def (m r q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) :
    sigmaA m r q₁ q₂ cMid = Matrix.gsvdSigmaB m r q₁ q₂ cMid := rfl

@[simp, grind =]
theorem sigmaA_apply (m r q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) (i : Fin m) (j : Fin r) :
    sigmaA m r q₁ q₂ cMid i j =
      if i.1 = j.1 ∧ i.1 < q₁ then 1
      else if h : q₁ ≤ i.1 ∧ i.1 = j.1 ∧ i.1 < q₁ + q₂ then cMid ⟨i.1 - q₁, by omega⟩
      else 0 := rfl

/-- Upper-left `p × r` block $\Sigma_L = \mathrm{diag}(\mathbf{0}, S_{q_2}, I_{q_3})$
of the GSVD factor $S_L$. -/
def sigmaL (p r q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) : Matrix (Fin p) (Fin r) ℝ :=
  Matrix.gsvdSigmaC p r q₁ q₂ sMid

/-- Definitional expansion of `sigmaL`. -/
theorem sigmaL_def (p r q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) :
    sigmaL p r q₁ q₂ sMid = Matrix.gsvdSigmaC p r q₁ q₂ sMid := rfl

@[simp, grind =]
theorem sigmaL_apply (p r q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) (i : Fin p) (j : Fin r) :
    sigmaL p r q₁ q₂ sMid i j =
      if h : q₁ ≤ j.1 ∧ j.1 < q₁ + q₂ ∧ i.1 + r = j.1 + p then sMid ⟨j.1 - q₁, by omega⟩
      else if q₁ + q₂ ≤ j.1 ∧ j.1 < r ∧ i.1 + r = j.1 + p then 1
      else 0 := rfl

/-- Full `m × n` GSVD factor $C_A = (\Sigma_A \ \mathbf{0})$. -/
def factorCA {m n r : ℕ} (hr : r ≤ n) (q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.padColsZero hr (sigmaA m r q₁ q₂ cMid)

/-- Definitional expansion of `factorCA`. -/
theorem factorCA_def {m n r : ℕ} (hr : r ≤ n) (q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) :
    factorCA hr q₁ q₂ cMid = Matrix.padColsZero hr (sigmaA m r q₁ q₂ cMid) := rfl

@[simp, grind =]
theorem factorCA_apply {m n r : ℕ} (hr : r ≤ n) (q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ)
    (i : Fin m) (j : Fin n) :
    factorCA hr q₁ q₂ cMid i j = if h : j.1 < r then sigmaA m r q₁ q₂ cMid i ⟨j.1, h⟩ else 0 :=
  Matrix.padColsZero_apply hr (sigmaA m r q₁ q₂ cMid) i j

/-- Full `p × n` GSVD factor $S_L = (\Sigma_L \ \mathbf{0})$. -/
def factorSL {p n r : ℕ} (hr : r ≤ n) (q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) :
    Matrix (Fin p) (Fin n) ℝ :=
  Matrix.padColsZero hr (sigmaL p r q₁ q₂ sMid)

/-- Definitional expansion of `factorSL`. -/
theorem factorSL_def {p n r : ℕ} (hr : r ≤ n) (q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) :
    factorSL hr q₁ q₂ sMid = Matrix.padColsZero hr (sigmaL p r q₁ q₂ sMid) := rfl

@[simp, grind =]
theorem factorSL_apply {p n r : ℕ} (hr : r ≤ n) (q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ)
    (i : Fin p) (j : Fin n) :
    factorSL hr q₁ q₂ sMid i j = if h : j.1 < r then sigmaL p r q₁ q₂ sMid i ⟨j.1, h⟩ else 0 :=
  Matrix.padColsZero_apply hr (sigmaL p r q₁ q₂ sMid) i j

/-- Full `r`-length cosine sequence $(c_1, \dots, c_r) = (1, \dots, 1, c_{q_1+1}, \dots,
c_{q_1+q_2}, 0, \dots, 0)$. -/
def gsvdCos (r q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) (i : Fin r) : ℝ :=
  if h₁ : i.1 < q₁ then 1
  else if h₂ : i.1 < q₁ + q₂ then cMid ⟨i.1 - q₁, by omega⟩
  else 0

/-- Definitional expansion of `gsvdCos`. -/
theorem gsvdCos_def (r q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) (i : Fin r) :
    gsvdCos r q₁ q₂ cMid i =
      if h₁ : i.1 < q₁ then 1
      else if h₂ : i.1 < q₁ + q₂ then cMid ⟨i.1 - q₁, by omega⟩
      else 0 := rfl

@[simp]
theorem gsvdCos_of_lt {r q₁ q₂ : ℕ} (cMid : Fin q₂ → ℝ) {i : Fin r} (hi : i.1 < q₁) :
    gsvdCos r q₁ q₂ cMid i = 1 := by
  rw [gsvdCos_def, dite_eq_left hi]

@[simp]
theorem gsvdCos_of_mid {r q₁ q₂ : ℕ} (cMid : Fin q₂ → ℝ) {i : Fin r}
    (hi₁ : q₁ ≤ i.1) (hi₂ : i.1 < q₁ + q₂) :
    gsvdCos r q₁ q₂ cMid i = cMid ⟨i.1 - q₁, by omega⟩ := by
  rw [gsvdCos_def, dite_eq_right (Nat.not_lt.mpr hi₁), dite_eq_left hi₂]

@[simp]
theorem gsvdCos_of_ge {r q₁ q₂ : ℕ} (cMid : Fin q₂ → ℝ) {i : Fin r} (hi : q₁ + q₂ ≤ i.1) :
    gsvdCos r q₁ q₂ cMid i = 0 := by
  rw [gsvdCos_def, dite_eq_right (by omega), dite_eq_right (Nat.not_lt.mpr hi)]

/-- Full `r`-length sine sequence $(s_1, \dots, s_r) = (0, \dots, 0, s_{q_1+1}, \dots,
s_{q_1+q_2}, 1, \dots, 1)$. -/
def gsvdSin (r q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) (i : Fin r) : ℝ :=
  if h₁ : i.1 < q₁ then 0
  else if h₂ : i.1 < q₁ + q₂ then sMid ⟨i.1 - q₁, by omega⟩
  else 1

/-- Definitional expansion of `gsvdSin`. -/
theorem gsvdSin_def (r q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) (i : Fin r) :
    gsvdSin r q₁ q₂ sMid i =
      if h₁ : i.1 < q₁ then 0
      else if h₂ : i.1 < q₁ + q₂ then sMid ⟨i.1 - q₁, by omega⟩
      else 1 := rfl

@[simp]
theorem gsvdSin_of_lt {r q₁ q₂ : ℕ} (sMid : Fin q₂ → ℝ) {i : Fin r} (hi : i.1 < q₁) :
    gsvdSin r q₁ q₂ sMid i = 0 := by
  rw [gsvdSin_def, dite_eq_left hi]

@[simp]
theorem gsvdSin_of_mid {r q₁ q₂ : ℕ} (sMid : Fin q₂ → ℝ) {i : Fin r}
    (hi₁ : q₁ ≤ i.1) (hi₂ : i.1 < q₁ + q₂) :
    gsvdSin r q₁ q₂ sMid i = sMid ⟨i.1 - q₁, by omega⟩ := by
  rw [gsvdSin_def, dite_eq_right (Nat.not_lt.mpr hi₁), dite_eq_left hi₂]

@[simp]
theorem gsvdSin_of_ge {r q₁ q₂ : ℕ} (sMid : Fin q₂ → ℝ) {i : Fin r} (hi : q₁ + q₂ ≤ i.1) :
    gsvdSin r q₁ q₂ sMid i = 1 := by
  rw [gsvdSin_def, dite_eq_right (by omega), dite_eq_right (Nat.not_lt.mpr hi)]

/-- Extended nonnegative real generalized singular value $\gamma_i = c_i / s_i \in [0, \infty]$
for $1 \le i \le r$. -/
noncomputable def gsvdVal (r q₁ q₂ : ℕ) (cMid sMid : Fin q₂ → ℝ) (i : Fin r) : ENNReal :=
  if i.1 < q₁ then ⊤
  else ENNReal.ofReal (gsvdCos r q₁ q₂ cMid i / gsvdSin r q₁ q₂ sMid i)

/-- Definitional expansion of `gsvdVal`. -/
theorem gsvdVal_def (r q₁ q₂ : ℕ) (cMid sMid : Fin q₂ → ℝ) (i : Fin r) :
    gsvdVal r q₁ q₂ cMid sMid i =
      if i.1 < q₁ then ⊤
      else ENNReal.ofReal (gsvdCos r q₁ q₂ cMid i / gsvdSin r q₁ q₂ sMid i) := rfl

/-- Generalized singular value decomposition of a real matrix pair `{A, L}` sharing `n` columns,
in the block-partitioned form $A = P_A C_A X^{-1}$, $L = P_L S_L X^{-1}$ of Theorem 1.1. -/
structure PaperGSVD {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) where
  /-- Dimension $q_1$ of the infinite generalized singular value block ($c_i = 1, s_i = 0$). -/
  q₁ : ℕ
  /-- Dimension $q_2$ of the strictly interior generalized singular value block
  ($0 < c_i, s_i < 1$). -/
  q₂ : ℕ
  /-- Dimension $q_3$ of the zero generalized singular value block ($c_i = 0, s_i = 1$). -/
  q₃ : ℕ
  /-- Rank identity $\mathrm{rank}((A^\top, L^\top)^\top) = q_1 + q_2 + q_3$. -/
  rank_eq : (Matrix.stackRows A L).rank = q₁ + q₂ + q₃
  /-- Total rank bound $r = q_1 + q_2 + q_3 \le n$. -/
  le_n : q₁ + q₂ + q₃ ≤ n
  /-- Row-dimension bound $q_1 + q_2 \le m$ for $\Sigma_A$. -/
  le_m : q₁ + q₂ ≤ m
  /-- Row-dimension bound $q_2 + q_3 \le p$ for $\Sigma_L$. -/
  le_p : q₂ + q₃ ≤ p
  /-- Interior cosine parameters $c_{q_1+1}, \dots, c_{q_1+q_2}$. -/
  cMid : Fin q₂ → ℝ
  /-- Interior sine parameters $s_{q_1+1}, \dots, s_{q_1+q_2}$. -/
  sMid : Fin q₂ → ℝ
  /-- Left orthogonal matrix $P_A \in O(m)$. -/
  P_A : Matrix (Fin m) (Fin m) ℝ
  /-- Left orthogonal matrix $P_L \in O(p)$. -/
  P_L : Matrix (Fin p) (Fin p) ℝ
  /-- Right invertible matrix $X \in \mathrm{GL}_n(\mathbb{R})$. -/
  X : Matrix (Fin n) (Fin n) ℝ
  /-- Orthogonality of $P_A$. -/
  P_A_mem_orth : P_A ∈ Matrix.orthogonalGroup (Fin m) ℝ
  /-- Orthogonality of $P_L$. -/
  P_L_mem_orth : P_L ∈ Matrix.orthogonalGroup (Fin p) ℝ
  /-- Invertibility of $X$. -/
  X_isUnit : IsUnit X
  /-- Strict unit-circle normalization $0 < c_i, s_i < 1$ and $c_i^2 + s_i^2 = 1$ on
  $C_{q_2}, S_{q_2}$. -/
  mid_spec : ∀ i : Fin q₂,
    0 < cMid i ∧ cMid i < 1 ∧ 0 < sMid i ∧ sMid i < 1 ∧ cMid i ^ 2 + sMid i ^ 2 = 1
  /-- Nonincreasing ordering $c_{q_1+1} \ge \dots \ge c_{q_1+q_2}$. -/
  cMid_anti : Antitone cMid
  /-- Nondecreasing ordering $s_{q_1+1} \le \dots \le s_{q_1+q_2}$. -/
  sMid_mono : Monotone sMid
  /-- Factorization $A = P_A C_A X^{-1}$. -/
  A_eq : A = P_A * factorCA le_n q₁ q₂ cMid * X⁻¹
  /-- Factorization $L = P_L S_L X^{-1}$. -/
  L_eq : L = P_L * factorSL le_n q₁ q₂ sMid * X⁻¹

/-- Total rank $r = q_1 + q_2 + q_3$ of a `PaperGSVD`. -/
def PaperGSVD.rank {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) : ℕ :=
  D.q₁ + D.q₂ + D.q₃

/-- Definitional expansion of `PaperGSVD.rank`. -/
theorem PaperGSVD.rank_def {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) :
    D.rank = D.q₁ + D.q₂ + D.q₃ := rfl

/-! ### 2. Weighted Inner Product, Range Projectors, Induced Operators, and SVE -/

/-- Weighted bilinear form $\langle v, w \rangle_M := v^\top M w$ on $\mathbb{R}^n$. -/
def mInner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) : ℝ :=
  dotProduct v (M *ᵥ w)

/-- Definitional expansion of `mInner`. -/
theorem mInner_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    mInner M v w = dotProduct v (M *ᵥ w) := rfl

@[simp, grind =]
theorem mInner_zero_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    mInner M 0 w = 0 := by
  simp [mInner_def]

@[simp, grind =]
theorem mInner_zero_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    mInner M v 0 = 0 := by
  simp [mInner_def]

@[simp, grind =]
theorem mInner_smul_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (v w : Fin n → ℝ) :
    mInner M (a • v) w = a * mInner M v w := by
  simp [mInner_def]

@[simp, grind =]
theorem mInner_smul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (v w : Fin n → ℝ) :
    mInner M v (a • w) = a * mInner M v w := by
  simp [mInner_def, Matrix.mulVec_smul]

/-- Weighted seminorm $\|v\|_M := \sqrt{v^\top M v}$ induced by $M$. -/
noncomputable def mNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (mInner M v v)

/-- Definitional expansion of `mNorm`. -/
theorem mNorm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    mNorm M v = Real.sqrt (mInner M v v) := rfl

theorem mNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    0 ≤ mNorm M v :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem mNorm_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    mNorm M 0 = 0 := by
  simp [mNorm_def]

/-- Orthogonal projector $\mathcal{P}_{\mathcal{R}(M)} = M M^\dag$ onto the range of a symmetric
matrix $M$. -/
noncomputable def rangeProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M * M.pinv

/-- Definitional expansion of `rangeProj`. -/
theorem rangeProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    rangeProj M = M * M.pinv := rfl

/-- Orthogonal projector $\mathcal{P}_{\mathcal{N}(M)} = I_n - M M^\dag$ onto the null space of a
symmetric matrix $M$. -/
noncomputable def kerProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - M * M.pinv

/-- Definitional expansion of `kerProj`. -/
theorem kerProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    kerProj M = 1 - M * M.pinv := rfl

/-- Predicate asserting that the columns of $W \in \mathbb{R}^{n \times r}$ lie in $\mathcal{R}(M)$
and are $M$-orthonormal ($W^\top M W = I_r$). -/
def IsMOrthonormalCols {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (∀ j : Fin r, (fun i ↦ W i j) ∈ LinearMap.range M.mulVecLin) ∧ Wᵀ * M * W = 1

/-- Definitional expansion of `IsMOrthonormalCols`. -/
theorem isMOrthonormalCols_def {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    IsMOrthonormalCols M W ↔
      (∀ j : Fin r, (fun i ↦ W i j) ∈ LinearMap.range M.mulVecLin) ∧ Wᵀ * M * W = 1 :=
  Iff.rfl

/-- Hilbert-space adjoint action $\mathcal{A}^* u = M^\dag A^\top G u \in \mathcal{R}(M)$ of the
induced operator $\mathcal{A} : (\mathcal{R}(M), \langle \cdot, \cdot \rangle_M) \to
(\mathbb{R}^m, \langle \cdot, \cdot \rangle_G)$, $v \mapsto A v$. -/
noncomputable def inducedOpAdjointVec {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) : Fin n → ℝ :=
  M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ u))

/-- Definitional expansion of `inducedOpAdjointVec`. -/
theorem inducedOpAdjointVec_def {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) :
    inducedOpAdjointVec M G A u = M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ u)) := rfl

/-- Singular value expansion (SVE) $\mathcal{A} \sim H \Sigma F^\top$ of the linear operator
$\mathcal{A} : (\mathcal{R}(M), \langle \cdot, \cdot \rangle_M) \to
(\mathbb{R}^m, \langle \cdot, \cdot \rangle_2)$, $v \mapsto A v$. -/
def IsSVE {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (σ : Fin r → ℝ) : Prop :=
  let sigmaMat : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then σ j else 0
  IsMOrthonormalCols M F ∧
    H ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
    (∀ i : Fin r, 0 ≤ σ i) ∧
    Antitone σ ∧
    (∀ v ∈ LinearMap.range M.mulVecLin, A *ᵥ v = (H * sigmaMat * Fᵀ * M) *ᵥ v) ∧
    (∀ u : Fin m → ℝ, inducedOpAdjointVec M 1 A u = (F * sigmaMatᵀ * Hᵀ) *ᵥ u)

/-- Definitional expansion of `IsSVE`. -/
theorem isSVE_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (F : Matrix (Fin n) (Fin r) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (σ : Fin r → ℝ) :
    IsSVE A M F H σ ↔
      let sigmaMat : Matrix (Fin m) (Fin r) ℝ :=
        Matrix.of fun i j ↦ if i.1 = j.1 then σ j else 0
      IsMOrthonormalCols M F ∧
        H ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
        (∀ i : Fin r, 0 ≤ σ i) ∧
        Antitone σ ∧
        (∀ v ∈ LinearMap.range M.mulVecLin, A *ᵥ v = (H * sigmaMat * Fᵀ * M) *ᵥ v) ∧
        (∀ u : Fin m → ℝ, inducedOpAdjointVec M 1 A u = (F * sigmaMatᵀ * Hᵀ) *ᵥ u) :=
  Iff.rfl

/-! ### 3. Constructive Generalized Golub–Kahan Bidiagonalization (`gGKB`) -/

/-- Recursive state `(u_{i+1}, α_{i+1}, v_{i+1}, β_{i+1})` of the generalized Golub–Kahan
bidiagonalization process (`Algorithm 1`). -/
noncomputable def ggkbState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) : ℕ → (Fin m → ℝ) × ℝ × (Fin n → ℝ) × ℝ
  | 0 =>
    let β₁ := mNorm G b
    let u₁ := if β₁ = 0 then 0 else β₁⁻¹ • b
    let s₁ := M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ u₁))
    let α₁ := mNorm M s₁
    let v₁ := if α₁ = 0 then 0 else α₁⁻¹ • s₁
    (u₁, α₁, v₁, β₁)
  | i + 1 =>
    let st := ggkbState A M G b i
    let uPrev := st.1
    let αPrev := st.2.1
    let vPrev := st.2.2.1
    let q := A *ᵥ vPrev - αPrev • uPrev
    let βNext := mNorm G q
    let uNext := if βNext = 0 then 0 else βNext⁻¹ • q
    let s := M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ uNext)) - βNext • vPrev
    let αNext := mNorm M s
    let vNext := if αNext = 0 then 0 else αNext⁻¹ • s
    (uNext, αNext, vNext, βNext)

/-- Left `G`-normalized vector $u_{i+1}$ at step `i` (0-indexed) of `gGKB`. -/
noncomputable def ggkbU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (i : ℕ) : Fin m → ℝ :=
  (ggkbState A M G b i).1

/-- Diagonal bidiagonal coefficient $\alpha_{i+1}$ at step `i` (0-indexed) of `gGKB`. -/
noncomputable def ggkbAlpha {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  (ggkbState A M G b i).2.1

/-- Right `M`-normalized vector $v_{i+1}$ at step `i` (0-indexed) of `gGKB`. -/
noncomputable def ggkbV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (i : ℕ) : Fin n → ℝ :=
  (ggkbState A M G b i).2.2.1

/-- Subdiagonal bidiagonal coefficient $\beta_{i+1}$ at step `i` (0-indexed) of `gGKB`. -/
noncomputable def ggkbBeta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  (ggkbState A M G b i).2.2.2

@[simp, grind =]
theorem ggkbBeta_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    ggkbBeta A M G b 0 = mNorm G b := rfl

@[simp, grind =]
theorem ggkbU_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    ggkbU A M G b 0 = if mNorm G b = 0 then 0 else (mNorm G b)⁻¹ • b := rfl

@[simp, grind =]
theorem ggkbAlpha_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    ggkbAlpha A M G b 0 = mNorm M (M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b 0))) := rfl

@[simp, grind =]
theorem ggkbV_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    ggkbV A M G b 0 =
      let s₁ := M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b 0))
      if mNorm M s₁ = 0 then 0 else (mNorm M s₁)⁻¹ • s₁ := rfl

@[simp, grind =]
theorem ggkbBeta_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    ggkbBeta A M G b (i + 1) =
      mNorm G (A *ᵥ ggkbV A M G b i - ggkbAlpha A M G b i • ggkbU A M G b i) := rfl

@[simp, grind =]
theorem ggkbU_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    ggkbU A M G b (i + 1) =
      let q := A *ᵥ ggkbV A M G b i - ggkbAlpha A M G b i • ggkbU A M G b i
      if ggkbBeta A M G b (i + 1) = 0 then 0 else (ggkbBeta A M G b (i + 1))⁻¹ • q := rfl

@[simp, grind =]
theorem ggkbAlpha_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    ggkbAlpha A M G b (i + 1) =
      mNorm M (M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b (i + 1))) -
        ggkbBeta A M G b (i + 1) • ggkbV A M G b i) := rfl

@[simp, grind =]
theorem ggkbV_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    ggkbV A M G b (i + 1) =
      let s := M.pinv *ᵥ (Aᵀ *ᵥ (G *ᵥ ggkbU A M G b (i + 1))) -
        ggkbBeta A M G b (i + 1) • ggkbV A M G b i
      if ggkbAlpha A M G b (i + 1) = 0 then 0 else (ggkbAlpha A M G b (i + 1))⁻¹ • s := rfl

/-- Matrix $U_k = (u_1, \dots, u_k) \in \mathbb{R}^{m \times k}$ of the first $k$ left `gGKB`
vectors. -/
noncomputable def ggkbUMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun r j ↦ ggkbU A M G b j.1 r

/-- Definitional expansion of `ggkbUMat`. -/
theorem ggkbUMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) :
    ggkbUMat A M G b k = Matrix.of fun r j ↦ ggkbU A M G b j.1 r := rfl

@[simp, grind =]
theorem ggkbUMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) (r : Fin m) (j : Fin k) :
    ggkbUMat A M G b k r j = ggkbU A M G b j.1 r := rfl

/-- Matrix $V_k = (v_1, \dots, v_k) \in \mathbb{R}^{n \times k}$ of the first $k$ right `gGKB`
vectors. -/
noncomputable def ggkbVMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun r j ↦ ggkbV A M G b j.1 r

/-- Definitional expansion of `ggkbVMat`. -/
theorem ggkbVMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) :
    ggkbVMat A M G b k = Matrix.of fun r j ↦ ggkbV A M G b j.1 r := rfl

@[simp, grind =]
theorem ggkbVMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) (r : Fin n) (j : Fin k) :
    ggkbVMat A M G b k r j = ggkbV A M G b j.1 r := rfl

/-- Rectangular lower bidiagonal matrix $B_k \in \mathbb{R}^{(k+1) \times k}$ generated by $k$
steps of `gGKB`. -/
noncomputable def ggkbBidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.lsqrBidiagMatrix (fun j : Fin k ↦ ggkbAlpha A M G b j.1)
    (fun j : Fin (k - 1) ↦ ggkbBeta A M G b (j.1 + 1)) (ggkbBeta A M G b k)

/-- Definitional expansion of `ggkbBidiag`. -/
theorem ggkbBidiag_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (k : ℕ) :
    ggkbBidiag A M G b k =
      Matrix.lsqrBidiagMatrix (fun j : Fin k ↦ ggkbAlpha A M G b j.1)
        (fun j : Fin (k - 1) ↦ ggkbBeta A M G b (j.1 + 1)) (ggkbBeta A M G b k) := rfl

end Papers.arxiv_2404_00655
