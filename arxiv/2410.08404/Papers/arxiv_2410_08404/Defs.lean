module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joyce Oliveira dos Santos, Francisco Márcio
   Barboza, "Noise Removal in One-Dimensional Signals using Iterative Shrinkage Total Variation
   Algorithm", arXiv:2410.08404, https://arxiv.org/abs/2410.08404. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Definitions for One-Dimensional Total Variation Denoising and Iterative Clipping

Formal definitions of the first-difference operator, discrete total variation, primal and dual
variational objectives, dual hyperrectangle constraints, and the iterative shrinkage/clipping
algorithm from `arXiv:2410.08404` (*"Noise Removal in One-Dimensional Signals using Iterative
Shrinkage Total Variation Algorithm"*).

## Main declarations

- `Papers.arxiv_2410_08404.firstDiffMatrix`: $(N - 1) \times N$ first-difference matrix $D$.
- `Papers.arxiv_2410_08404.diffOp`: continuous linear first-difference operator $D$ on
  `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2410_08404.diffAdjoint`: adjoint operator $D^{\mathsf{T}}$ with exact
  boundary and interior coordinate formulas matching `[-z(1), -diff(z), z(end)]`.
- `Papers.arxiv_2410_08404.discreteTV`: discrete total variation $\mathrm{TV}(x) = \|Dx\|_1$.
- `Papers.arxiv_2410_08404.tvDenoiseObj`: primal objective
  $J(x) = \|y - x\|_2^2 + \lambda \|Dx\|_1$.
- `Papers.arxiv_2410_08404.dualBox`: dual box constraint $[-\lambda/2, \lambda/2]^{N - 1}$.
- `Papers.arxiv_2410_08404.primalFromDual`: primal reconstruction $x = y - D^{\mathsf{T}} z$.
- `Papers.arxiv_2410_08404.dualHalfObj`, `Papers.arxiv_2410_08404.tvDualObj`: smooth dual
  objective $\frac{1}{2} \|y - D^{\mathsf{T}} z\|_2^2$ and concave Fenchel dual objective
  $\|y\|_2^2 - \|y - D^{\mathsf{T}} z\|_2^2$.
- `Papers.arxiv_2410_08404.clipTVStep`, `Papers.arxiv_2410_08404.clipTVIter`,
  `Papers.arxiv_2410_08404.algorithm1Iter`, `Papers.arxiv_2410_08404.clipTVObjSeq`: iterative
  clipping step, dual iterate sequence, Algorithm 1 specialization ($\alpha = 4$, $z_0 = 0$), and
  primal objective sequence $J(k)$.

## Source correspondence

Anchored to `templateArxiv.tex` (`arXiv:2410.08404`):

- `\label{Função Custo}` and `\label{FunçaoCustoSimplificad}` (§§2.2–2.3): `firstDiffMatrix`,
  `diffOp`, `discreteTV`, `tvDenoiseObj`.
- `\label{algoritmoRecorte}` (§3, Algorithm 1): `diffAdjoint`, `dualBox`, `primalFromDual`,
  `clipTVStep`, `clipTVIter`, `algorithm1Iter`, `clipTVObjSeq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2410_08404

/-! ### 1. First-difference matrix, continuous linear operator, and adjoint -/

section DifferenceOperator

/-- The $(N - 1) \times N$ first-difference matrix $D$ with entry $-1$ at $(i, i)$, $+1$ at
$(i, i + 1)$, and $0$ elsewhere. -/
noncomputable def firstDiffMatrix (N : ℕ) : Matrix (Fin (N - 1)) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else if j.val = i.val then -1 else 0

/-- Definitional formula for `firstDiffMatrix`. -/
theorem firstDiffMatrix_def (N : ℕ) :
    firstDiffMatrix N =
      Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else if j.val = i.val then -1 else 0 :=
  rfl

/-- Entrywise evaluation of `firstDiffMatrix`. -/
@[simp, grind =]
theorem firstDiffMatrix_apply (N : ℕ) (i : Fin (N - 1)) (j : Fin N) :
    firstDiffMatrix N i j =
      if j.val = i.val + 1 then 1 else if j.val = i.val then -1 else 0 :=
  rfl

/-- Continuous linear first-difference operator `diffOp N : ℝ^N →L[ℝ] ℝ^{N-1}` induced by
`firstDiffMatrix N`. -/
noncomputable def diffOp (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (firstDiffMatrix N))

/-- Definitional formula for `diffOp`. -/
theorem diffOp_def (N : ℕ) :
    diffOp N = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (firstDiffMatrix N)) :=
  rfl

/-- Coordinatewise evaluation of `diffOp N`: `(diffOp N x) i = x_{i + 1} - x_i`. -/
@[simp, grind =]
theorem diffOp_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin (N - 1)) :
    diffOp N x i =
      x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ := by
  rw [diffOp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  let j₀ : Fin N := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩
  let j₁ : Fin N := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  have hne : j₁ ≠ j₀ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [j₁, j₀] at hv
    omega
  have hterm : ∀ j : Fin N,
      firstDiffMatrix N i j * x.ofLp j =
        (if j = j₁ then x j₁ else 0) + (if j = j₀ then -x j₀ else 0) := by
    intro j
    rw [firstDiffMatrix_apply]
    by_cases h1 : j = j₁
    · subst h1
      simp [j₁, hne]
    · by_cases h0 : j = j₀
      · subst h0
        simp [j₀, h1]
      · have h1' : j.val ≠ i.val + 1 := fun hv ↦ h1 (Fin.ext hv)
        have h0' : j.val ≠ i.val := fun hv ↦ h0 (Fin.ext hv)
        simp [h1, h0, h1', h0']
  calc
    ∑ j : Fin N, firstDiffMatrix N i j * x.ofLp j
        = ∑ j : Fin N, ((if j = j₁ then x j₁ else 0) + (if j = j₀ then -x j₀ else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j : Fin N, if j = j₁ then x j₁ else 0) +
          (∑ j : Fin N, if j = j₀ then -x j₀ else 0) := Finset.sum_add_distrib
    _ = x j₁ - x j₀ := by
          simp [Finset.sum_ite_eq', sub_eq_add_neg]

/-- When `N ≤ 1`, the difference space `Fin (N - 1)` is empty and `diffOp N = 0`. -/
theorem diffOp_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1) : diffOp N = 0 := by
  ext x i
  exact absurd i.isLt (by omega)

/-- Hilbert-space adjoint `diffAdjoint N : ℝ^{N-1} →L[ℝ] ℝ^N` of `diffOp N`. -/
noncomputable def diffAdjoint (N : ℕ) :
    EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearMap.adjoint (diffOp N)

/-- Definitional formula for `diffAdjoint`. -/
theorem diffAdjoint_def (N : ℕ) :
    diffAdjoint N = ContinuousLinearMap.adjoint (diffOp N) :=
  rfl

/-- Adjoint inner-product identity `⟪diffOp N x, z⟫_ℝ = ⟪x, diffAdjoint N z⟫_ℝ`. -/
theorem inner_diffOp_eq_diffAdjoint (N : ℕ) (x : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    ⟪diffOp N x, z⟫_ℝ = ⟪x, diffAdjoint N z⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right (diffOp N) x z).symm

/-- When `N ≤ 1`, `diffAdjoint N = 0`. -/
theorem diffAdjoint_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1) : diffAdjoint N = 0 := by
  rw [diffAdjoint_def, diffOp_eq_zero_of_le_one hN, map_zero]

/-- General coordinate evaluation of `diffAdjoint N z` for all `N` and `j : Fin N`. -/
theorem diffAdjoint_apply (N : ℕ) (z : EuclideanSpace ℝ (Fin (N - 1))) (j : Fin N) :
    diffAdjoint N z j =
      (if hj0 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0) -
        (if hjN : j.val < N - 1 then z ⟨j.val, hjN⟩ else 0) := by
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.basisFun (Fin N) ℝ j
  have he : ∀ k : Fin N, e k = if k = j then (1 : ℝ) else 0 := fun k ↦ by
    rw [← EuclideanSpace.basisFun_inner (Fin N) ℝ e k]
    exact (EuclideanSpace.basisFun (Fin N) ℝ).inner_eq_ite k j
  rw [← EuclideanSpace.basisFun_inner (Fin N) ℝ (diffAdjoint N z) j,
    ← inner_diffOp_eq_diffAdjoint, PiLp.inner_apply]
  have hsplit : ∀ i : Fin (N - 1),
      ⟪diffOp N e i, z i⟫_ℝ =
        (if i.val + 1 = j.val then z i else 0) - (if i.val = j.val then z i else 0) := by
    intro i
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial, diffOp_apply, he, he]
    simp only [Fin.ext_iff]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hsplit i), Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin (N - 1), if i.val + 1 = j.val then z i else 0) =
      if hj0 : 0 < j.val then z ⟨j.val - 1, by omega⟩ else 0 := by
    split_ifs with hj0
    · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hj0]
      · intro i _ hi
        have hne : i.val + 1 ≠ j.val := by
          intro heq
          apply hi
          ext
          dsimp only
          omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.val + 1 ≠ j.val := by omega
      simp [hne]
  have h2 : (∑ i : Fin (N - 1), if i.val = j.val then z i else 0) =
      if hjN : j.val < N - 1 then z ⟨j.val, hjN⟩ else 0 := by
    split_ifs with hjN
    · rw [Finset.sum_eq_single ⟨j.val, hjN⟩]
      · simp
      · intro i _ hi
        have hne : i.val ≠ j.val := fun heq ↦ hi (Fin.ext heq)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.val ≠ j.val := by omega
      simp [hne]
  rw [h1, h2]

/-- Initial boundary coordinate of `diffAdjoint N z` for `2 ≤ N`: `(Dᵀ z)_0 = -z_0`, matching
`-z(1)` in Algorithm 1. -/
theorem diffAdjoint_apply_zero {N : ℕ} (hN : 2 ≤ N) (z : EuclideanSpace ℝ (Fin (N - 1))) :
    diffAdjoint N z ⟨0, by omega⟩ = -z ⟨0, by omega⟩ := by
  rw [diffAdjoint_apply]
  have hjN : (0 : ℕ) < N - 1 := by omega
  simp [hjN]

/-- Terminal boundary coordinate of `diffAdjoint N z` for `2 ≤ N`: `(Dᵀ z)_{N - 1} = z_{N - 2}`,
matching `z(end)` in Algorithm 1. -/
theorem diffAdjoint_apply_last {N : ℕ} (hN : 2 ≤ N) (z : EuclideanSpace ℝ (Fin (N - 1))) :
    diffAdjoint N z ⟨N - 1, by omega⟩ = z ⟨N - 2, by omega⟩ := by
  rw [diffAdjoint_apply]
  have hj0 : 0 < N - 1 := by omega
  simp [hj0, show (N - 1) - 1 = N - 2 by omega]

/-- Interior coordinates of `diffAdjoint N z` for `0 < j` and `j + 1 < N`:
`(Dᵀ z)_j = -(z_j - z_{j - 1})`, matching `-diff(z)` in Algorithm 1. -/
theorem diffAdjoint_apply_interior {N : ℕ} (z : EuclideanSpace ℝ (Fin (N - 1))) {j : ℕ}
    (hj0 : 0 < j) (hjN : j + 1 < N) :
    diffAdjoint N z ⟨j, by omega⟩ = -(z ⟨j, by omega⟩ - z ⟨j - 1, by omega⟩) := by
  rw [diffAdjoint_apply]
  have hjN' : j < N - 1 := by omega
  simp [hj0, hjN']

end DifferenceOperator

/-! ### 2. Discrete total variation, primal objective, dual box, and dual objectives -/

section ObjectivesAndDualBox

/-- Discrete one-dimensional total variation $\mathrm{TV}(x) = \|D x\|_1$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def discreteTV {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Optimization.weightedL1 1 (diffOp N x)

/-- Definitional formula for `discreteTV`. -/
theorem discreteTV_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    discreteTV x = Optimization.weightedL1 1 (diffOp N x) :=
  rfl

/-- Explicit coordinate sum formula `discreteTV x = ∑ i, |x_{i + 1} - x_i|`. -/
@[simp, grind =]
theorem discreteTV_eq_sum {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    discreteTV x =
      ∑ i : Fin (N - 1),
        |x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
          x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩| := by
  rw [discreteTV_def, Optimization.weightedL1_def, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diffOp_apply]

/-- Scalar product identification `lam * discreteTV x = Optimization.weightedL1 lam (diffOp N x)`.
-/
theorem mul_discreteTV_eq_weightedL1 {N : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    lam * discreteTV x = Optimization.weightedL1 lam (diffOp N x) := by
  rw [discreteTV_def, Optimization.weightedL1_def, Optimization.weightedL1_def, one_mul]

/-- Nonnegativity of `discreteTV`. -/
theorem discreteTV_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ discreteTV x :=
  Optimization.weightedL1_nonneg zero_le_one (diffOp N x)

/-- Primal 1D total variation denoising objective $J(x) = \|y - x\|_2^2 + \lambda \|D x\|_1$. -/
noncomputable def tvDenoiseObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖y - x‖ ^ 2 + lam * discreteTV x

/-- Definitional formula for `tvDenoiseObj`. -/
theorem tvDenoiseObj_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    tvDenoiseObj y lam x = ‖y - x‖ ^ 2 + lam * discreteTV x :=
  rfl

/-- Rewriting `tvDenoiseObj` via `Optimization.weightedL1`. -/
theorem tvDenoiseObj_eq_add_weightedL1 {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    tvDenoiseObj y lam x = ‖y - x‖ ^ 2 + Optimization.weightedL1 lam (diffOp N x) := by
  rw [tvDenoiseObj_def, mul_discreteTV_eq_weightedL1]

/-- Dual hyperrectangle `[-(lam / 2), lam / 2]^{N - 1}` in `EuclideanSpace ℝ (Fin (N - 1))`. -/
noncomputable def dualBox (N : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin (N - 1))) :=
  BoxProjection.extendedBox (fun _ ↦ ((-(lam / 2) : ℝ) : EReal))
    (fun _ ↦ ((lam / 2 : ℝ) : EReal))

/-- Definitional formula for `dualBox`. -/
theorem dualBox_def (N : ℕ) (lam : ℝ) :
    dualBox N lam =
      BoxProjection.extendedBox (fun _ ↦ ((-(lam / 2) : ℝ) : EReal))
        (fun _ ↦ ((lam / 2 : ℝ) : EReal)) :=
  rfl

/-- Coordinatewise interval membership characterization for `dualBox`. -/
@[simp, grind =]
theorem mem_dualBox_iff {N : ℕ} {lam : ℝ} {z : EuclideanSpace ℝ (Fin (N - 1))} :
    z ∈ dualBox N lam ↔ ∀ i : Fin (N - 1), -(lam / 2) ≤ z i ∧ z i ≤ lam / 2 := by
  rw [dualBox_def]
  simp only [BoxProjection.mem_extendedBox_iff, BoxProjection.mem_extendedScalarInterval_iff,
    EReal.coe_le_coe_iff]

/-- Absolute-value membership characterization for `dualBox`. -/
theorem mem_dualBox_iff_abs_le {N : ℕ} {lam : ℝ} {z : EuclideanSpace ℝ (Fin (N - 1))} :
    z ∈ dualBox N lam ↔ ∀ i : Fin (N - 1), |z i| ≤ lam / 2 := by
  simp [mem_dualBox_iff, abs_le]

/-- For `0 ≤ lam`, `0` belongs to `dualBox N lam`. -/
theorem zero_mem_dualBox {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    (0 : EuclideanSpace ℝ (Fin (N - 1))) ∈ dualBox N lam := by
  rw [mem_dualBox_iff]
  intro i
  simp only [PiLp.zero_apply]
  constructor <;> linarith

/-- Primal reconstruction map $z \mapsto y - D^{\mathsf{T}} z$. -/
noncomputable def primalFromDual {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) : EuclideanSpace ℝ (Fin N) :=
  y - diffAdjoint N z

/-- Definitional formula for `primalFromDual`. -/
theorem primalFromDual_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    primalFromDual y z = y - diffAdjoint N z :=
  rfl

/-- Primal reconstruction from `z = 0` recovers `y`. -/
@[simp, grind =]
theorem primalFromDual_zero {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    primalFromDual y 0 = y := by
  simp [primalFromDual_def]

/-- Smooth quadratic dual objective `dualHalfObj y z = (1 / 2) * ‖y - Dᵀ z‖^2` minimized by
projected gradient descent over `dualBox N lam`. -/
noncomputable def dualHalfObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) : ℝ :=
  (1 / 2 : ℝ) * ‖y - diffAdjoint N z‖ ^ 2

/-- Definitional formula for `dualHalfObj`. -/
theorem dualHalfObj_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    dualHalfObj y z = (1 / 2 : ℝ) * ‖y - diffAdjoint N z‖ ^ 2 :=
  rfl

/-- Concave Fenchel dual objective `tvDualObj y z = ‖y‖^2 - ‖y - Dᵀ z‖^2`. -/
noncomputable def tvDualObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) : ℝ :=
  ‖y‖ ^ 2 - ‖y - diffAdjoint N z‖ ^ 2

/-- Definitional formula for `tvDualObj`. -/
theorem tvDualObj_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    tvDualObj y z = ‖y‖ ^ 2 - ‖y - diffAdjoint N z‖ ^ 2 :=
  rfl

/-- Relationship between `tvDualObj` and `dualHalfObj`:
`tvDualObj y z = ‖y‖ ^ 2 - 2 * dualHalfObj y z`. -/
theorem tvDualObj_eq_norm_sq_sub_two_mul_dualHalfObj {N : ℕ} (y : EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    tvDualObj y z = ‖y‖ ^ 2 - 2 * dualHalfObj y z := by
  rw [tvDualObj_def, dualHalfObj_def]
  ring

end ObjectivesAndDualBox

/-! ### 3. Iterative clipping algorithm (Algorithm 1) -/

section Algorithm1

/-- One step of the iterative clipping dual algorithm with scaling parameter `alpha`:
computes `x = y - Dᵀ z`, takes a gradient step `z + alpha⁻¹ • D x`, and clips coordinatewise
onto `[-lam / 2, lam / 2]`. -/
noncomputable def clipTVStep {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z : EuclideanSpace ℝ (Fin (N - 1))) : EuclideanSpace ℝ (Fin (N - 1)) :=
  BoxProjection.extendedEuclideanBoxProj (fun _ ↦ ((-(lam / 2) : ℝ) : EReal))
    (fun _ ↦ ((lam / 2 : ℝ) : EReal)) (z + alpha⁻¹ • diffOp N (primalFromDual y z))

/-- Definitional formula for `clipTVStep`. -/
theorem clipTVStep_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z : EuclideanSpace ℝ (Fin (N - 1))) :
    clipTVStep y lam alpha z =
      BoxProjection.extendedEuclideanBoxProj (fun _ ↦ ((-(lam / 2) : ℝ) : EReal))
        (fun _ ↦ ((lam / 2 : ℝ) : EReal)) (z + alpha⁻¹ • diffOp N (primalFromDual y z)) :=
  rfl

/-- Coordinatewise clipping evaluation of `clipTVStep`. -/
@[simp, grind =]
theorem clipTVStep_apply {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z : EuclideanSpace ℝ (Fin (N - 1))) (i : Fin (N - 1)) :
    clipTVStep y lam alpha z i =
      max (min (z i + alpha⁻¹ * diffOp N (primalFromDual y z) i) (lam / 2)) (-(lam / 2)) := by
  rw [clipTVStep_def, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- For `0 ≤ lam`, `clipTVStep y lam alpha z` always lies in `dualBox N lam`. -/
theorem clipTVStep_mem {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam)
    (alpha : ℝ) (z : EuclideanSpace ℝ (Fin (N - 1))) :
    clipTVStep y lam alpha z ∈ dualBox N lam := by
  rw [clipTVStep_def, dualBox_def]
  exact BoxProjection.extendedEuclideanBoxProj_mem
    (fun _ ↦ ⟨EReal.coe_le_coe_iff.mpr (by linarith), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩) _

/-- Dual iterate sequence `z_k` generated by `clipTVStep` from initial dual point `z₀`. -/
noncomputable def clipTVIter {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) : ℕ → EuclideanSpace ℝ (Fin (N - 1))
  | 0 => z₀
  | k + 1 => clipTVStep y lam alpha (clipTVIter y lam alpha z₀ k)

/-- Stepwise definitional equation for `clipTVIter`. -/
theorem clipTVIter_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) (k : ℕ) :
    clipTVIter y lam alpha z₀ k =
      Nat.casesOn k z₀ (fun m ↦ clipTVStep y lam alpha (clipTVIter y lam alpha z₀ m)) := by
  cases k <;> rfl

/-- Initial iterate `clipTVIter y lam alpha z₀ 0 = z₀`. -/
@[simp, grind =]
theorem clipTVIter_zero {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) :
    clipTVIter y lam alpha z₀ 0 = z₀ :=
  rfl

/-- Successor step `clipTVIter y lam alpha z₀ (k + 1) = clipTVStep y lam alpha (clipTVIter ... k)`.
-/
@[simp, grind =]
theorem clipTVIter_succ {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) (k : ℕ) :
    clipTVIter y lam alpha z₀ (k + 1) =
      clipTVStep y lam alpha (clipTVIter y lam alpha z₀ k) :=
  rfl

/-- For `0 ≤ lam` and `1 ≤ k`, every iterate `clipTVIter y lam alpha z₀ k` belongs to
`dualBox N lam`. -/
theorem clipTVIter_mem {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam)
    (alpha : ℝ) (z₀ : EuclideanSpace ℝ (Fin (N - 1))) {k : ℕ} (hk : 1 ≤ k) :
    clipTVIter y lam alpha z₀ k ∈ dualBox N lam := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [clipTVIter_succ]
  exact clipTVStep_mem y hlam alpha _

/-- Algorithm 1 dual iterate sequence with `z₀ = 0` and `α = 4`. -/
noncomputable def algorithm1Iter {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin (N - 1)) :=
  clipTVIter y lam 4 0

/-- Definitional formula for `algorithm1Iter`. -/
theorem algorithm1Iter_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) :
    algorithm1Iter y lam = clipTVIter y lam 4 0 :=
  rfl

/-- Primal objective sequence `J(k)` along the dual iterates `clipTVIter`:
`clipTVObjSeq y lam alpha z₀ k = tvDenoiseObj y lam (primalFromDual y (clipTVIter ... k))`. -/
noncomputable def clipTVObjSeq {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) (k : ℕ) : ℝ :=
  tvDenoiseObj y lam (primalFromDual y (clipTVIter y lam alpha z₀ k))

/-- Definitional formula for `clipTVObjSeq`. -/
theorem clipTVObjSeq_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (lam alpha : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (N - 1))) (k : ℕ) :
    clipTVObjSeq y lam alpha z₀ k =
      tvDenoiseObj y lam (primalFromDual y (clipTVIter y lam alpha z₀ k)) :=
  rfl

end Algorithm1

end Papers.arxiv_2410_08404
