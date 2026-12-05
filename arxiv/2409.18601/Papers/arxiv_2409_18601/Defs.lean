module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyang Xie, Yuan Zhang, Sheng Zhong, Qun
   Li, "Privacy-Preserving Quantum Annealing for Quadratic Unconstrained Binary Optimization
   (QUBO) Problems", arXiv:2409.18601, https://arxiv.org/abs/2409.18601. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Privacy-Preserving Quantum Annealing for QUBO: Core Definitions

Core definitions and basic semantic API for the privacy-preserving QUBO solving scheme of
Moyang Xie, Yuan Zhang, Sheng Zhong, and Qun Li, *Privacy-Preserving Quantum Annealing for
Quadratic Unconstrained Binary Optimization (QUBO) Problems* (`arXiv:2409.18601`).

## Main definitions

- `quboObj`, `IsQuboMinimizer`, `quboMinVal`, `quboAccuracy`, `quboRelError`:
  The QUBO objective $y = x^T Q x$ over $x \in \{0, 1\}^n$ (`main.tex` §2, L116–122) and the
  accuracy and relative-error metrics (`main.tex` §5, L391–399).
- `matrixMaxAbs`, `normalizeMatrix`:
  Matrix normalization $Q^*[i,j] = Q[i,j] / ((1 + \varepsilon)\max(Q))$ (`main.tex` §3.1, Eq. 1).
- `radixDigit`, `signMatrix`, `digitMatrix`, `digitMatrices`, `reconstructTruncated`:
  Base-$r$ fractional digit decomposition $M_1, \dots, M_k$ and $k$-digit reconstruction
  (`main.tex` §3.1, Eq. 2).
- `permuteMatrix`, `sendMatrices`, `splitAndPermute`:
  Simultaneous row/column matrix permutation $M_m^\sigma[i,j] = M_m[\sigma_m(i), \sigma_m(j)]$
  and sending-order permutation (`main.tex` §3.1, Eq. 3; Appendix Algorithm 1).
- `recoverPermutedSolutions`, `recoverSolutions`, `weightedAverage`, `geometricWeights`,
  `bernoulliVecPMF`, `sampleCandidatesPMF`, `argminQubo`, `obtainFinalResultPMF`,
  `mainProtocolPMF`:
  Solution unpermutation, weighted averaging, independent Bernoulli vector sampling, and
  minimum-objective candidate selection (`main.tex` §3.2, Eqs. 4–9; Appendix Algorithms 2–3).
- `signAutomorphismGroup`, `signAutCount`, `signAlignmentSet`, `recoveryKeySet`,
  `applyRecoveryKey`:
  Automorphisms of the sign matrix and the candidate recovery-key space $S_k \times \Sigma$
  (`main.tex` §4.1, Theorem 4.1, L285–305).
-/

public section

namespace Papers.arxiv_2409_18601

open scoped BigOperators NNReal ENNReal

section Qubo

/-- Embed a binary coordinate `Bool` into `ℝ` as `0` (`false`) or `1` (`true`). -/
def bitToReal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp]
theorem bitToReal_true : bitToReal true = 1 := by
  rfl

@[simp]
theorem bitToReal_false : bitToReal false = 0 := by
  rfl

theorem bitToReal_nonneg (b : Bool) : 0 ≤ bitToReal b := by
  cases b <;> norm_num [bitToReal]

theorem bitToReal_le_one (b : Bool) : bitToReal b ≤ 1 := by
  cases b <;> norm_num [bitToReal]

theorem bitToReal_sq (b : Bool) : bitToReal b ^ 2 = bitToReal b := by
  cases b <;> norm_num [bitToReal]

theorem bitToReal_injective : Function.Injective bitToReal := by
  intro a b h
  cases a <;> cases b <;> simp [bitToReal] at h ⊢

/-- Real `{0, 1}`-valued vector corresponding to a binary vector `x : Fin n → Bool`. -/
def bitVec {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ bitToReal (x i)

@[simp]
theorem bitVec_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitVec x i = bitToReal (x i) := by
  rfl

theorem bitVec_injective {n : ℕ} : Function.Injective (@bitVec n) := by
  intro x y h
  funext i
  exact bitToReal_injective (congrFun h i)

/-- QUBO objective function $y = x^T Q x$ for $Q \in \mathbb{R}^{n \times n}$ and
$x \in \{0, 1\}^n$ (`main.tex` §2, L119–121). -/
def quboObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  dotProduct (bitVec x) (Q.mulVec (bitVec x))

/-- Express the QUBO objective as the bilinear dot product $x^T (Q x)$. -/
theorem quboObj_eq_dotProduct {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboObj Q x = dotProduct (bitVec x) (Q.mulVec (bitVec x)) := by
  rfl

/-- Expand the QUBO objective as a double sum over coordinates. -/
theorem quboObj_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboObj Q x = ∑ i : Fin n, ∑ j : Fin n, bitToReal (x i) * Q i j * bitToReal (x j) := by
  simp only [quboObj, dotProduct, Matrix.mulVec, bitVec_apply, Finset.mul_sum, mul_assoc]

@[simp]
theorem quboObj_zero_vec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quboObj Q (fun _ ↦ false) = 0 := by
  simp [quboObj_eq_sum]

@[simp]
theorem quboObj_zero_matrix {n : ℕ} (x : Fin n → Bool) :
    quboObj (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  simp [quboObj_eq_sum]

theorem quboObj_add {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboObj (Q₁ + Q₂) x = quboObj Q₁ x + quboObj Q₂ x := by
  simp only [quboObj_eq_sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem quboObj_sub {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboObj (Q₁ - Q₂) x = quboObj Q₁ x - quboObj Q₂ x := by
  simp only [quboObj_eq_sum, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem quboObj_smul {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboObj (c • Q) x = c * quboObj Q x := by
  simp only [quboObj_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem quboObj_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboObj (∑ m ∈ s, M m) x = ∑ m ∈ s, quboObj (M m) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, quboObj_add, ih, Finset.sum_insert ha]

/-- Predicate asserting that `x` globally minimizes the QUBO objective `quboObj Q` over
`{0, 1}^n` (`main.tex` §2, L119–121). -/
def IsQuboMinimizer {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, quboObj Q x ≤ quboObj Q y

/-- Characterization of global QUBO minimizers. -/
theorem isQuboMinimizer_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    IsQuboMinimizer Q x ↔ ∀ y : Fin n → Bool, quboObj Q x ≤ quboObj Q y := by
  rfl

/-- Global minimum value $\min_{x \in \{0, 1\}^n} x^T Q x$ of a QUBO instance. -/
noncomputable def quboMinVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Finset.univ.image (quboObj Q)).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)

theorem quboMinVal_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboMinVal Q ≤ quboObj Q x :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem exists_isQuboMinimizer {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x : Fin n → Bool, IsQuboMinimizer Q x ∧ quboObj Q x = quboMinVal Q := by
  have hmem : quboMinVal Q ∈ Finset.univ.image (quboObj Q) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨x, -, hx⟩
  refine ⟨x, fun y ↦ ?_, hx⟩
  rw [hx]
  exact quboMinVal_le Q y

theorem isQuboMinimizer_iff_eq_quboMinVal {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    IsQuboMinimizer Q x ↔ quboObj Q x = quboMinVal Q := by
  constructor
  · intro hmin
    rcases exists_isQuboMinimizer Q with ⟨y, -, hy⟩
    exact le_antisymm (hy ▸ hmin y) (quboMinVal_le Q x)
  · intro h y
    rw [h]
    exact quboMinVal_le Q y

/-- Accuracy metric $\mathrm{acc}(x) = (x^T Q x) / (\min_u u^T Q u)$ (`main.tex` §5, L393). -/
noncomputable def quboAccuracy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  quboObj Q x / quboMinVal Q

/-- Value of the QUBO accuracy metric as the ratio to `quboMinVal Q`. -/
theorem quboAccuracy_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboAccuracy Q x = quboObj Q x / quboMinVal Q := by
  rfl

/-- Relative error metric $\mathrm{err}(x) = |(x^T Q x - y^*) / y^*|$ (`main.tex` §5, L397). -/
noncomputable def quboRelError {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  |(quboObj Q x - quboMinVal Q) / quboMinVal Q|

/-- Value of the QUBO relative-error metric. -/
theorem quboRelError_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboRelError Q x = |(quboObj Q x - quboMinVal Q) / quboMinVal Q| := by
  rfl

end Qubo

section NormalizationAndDigits

/-- Maximum absolute value $\max_{i,j} |Q[i,j]|$ of a real $n \times n$ matrix
(`main.tex` §3.1, L192). Returns `0` when $n = 0$. -/
noncomputable def matrixMaxAbs {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n × Fin n)).Nonempty then
    Finset.univ.sup' h (fun p : Fin n × Fin n ↦ |Q p.1 p.2|)
  else 0

theorem abs_le_matrixMaxAbs {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |Q i j| ≤ matrixMaxAbs Q := by
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  rw [matrixMaxAbs, dite_eq_left hne]
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ |Q p.1 p.2|) (Finset.mem_univ (i, j))

theorem matrixMaxAbs_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixMaxAbs Q := by
  unfold matrixMaxAbs
  split_ifs with hne
  · rcases hne with ⟨p, hp⟩
    exact le_trans (abs_nonneg (Q p.1 p.2))
      (Finset.le_sup' (fun q : Fin n × Fin n ↦ |Q q.1 q.2|) hp)
  · exact le_rfl

theorem exists_abs_eq_matrixMaxAbs {n : ℕ} (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ i j : Fin n, |Q i j| = matrixMaxAbs Q := by
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  rw [matrixMaxAbs, dite_eq_left hne]
  rcases Finset.exists_mem_eq_sup' hne (fun p : Fin n × Fin n ↦ |Q p.1 p.2|) with ⟨p, -, hp⟩
  exact ⟨p.1, p.2, hp.symm⟩

theorem matrixMaxAbs_pos_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    0 < matrixMaxAbs Q ↔ Q ≠ 0 := by
  constructor
  · intro hpos hzero
    subst hzero
    unfold matrixMaxAbs at hpos
    split_ifs at hpos with hne
    · have hle : Finset.univ.sup' hne (fun p : Fin n × Fin n ↦ |(0 : Matrix _ _ ℝ) p.1 p.2|) ≤ 0 :=
        Finset.sup'_le hne _ fun p _ ↦ by simp
      linarith
    · exact lt_irrefl 0 hpos
  · intro hneQ
    have hex : ∃ i j : Fin n, Q i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hneQ (Matrix.ext h)
    rcases hex with ⟨i, j, hij⟩
    exact lt_of_lt_of_le (abs_pos.mpr hij) (abs_le_matrixMaxAbs Q i j)

theorem matrixMaxAbs_smul {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    matrixMaxAbs (c • Q) = |c| * matrixMaxAbs Q := by
  by_cases hn : 0 < n
  · apply le_antisymm
    · rcases exists_abs_eq_matrixMaxAbs hn (c • Q) with ⟨i, j, hij⟩
      rw [← hij, Matrix.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_matrixMaxAbs Q i j) (abs_nonneg c)
    · rcases exists_abs_eq_matrixMaxAbs hn Q with ⟨i, j, hij⟩
      rw [← hij, ← abs_mul]
      simpa [Matrix.smul_apply, smul_eq_mul] using abs_le_matrixMaxAbs (c • Q) i j
  · have hzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hzero
    simp [matrixMaxAbs]

/-- Step 1 of Algorithm 1: Matrix normalization $Q^*[i,j] = Q[i,j] / ((1 + \varepsilon)\max(Q))$
(`main.tex` §3.1, Eq. 1, L189–192; Algorithm 1, L497). -/
noncomputable def normalizeMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Q i j / ((1 + ε) * matrixMaxAbs Q)

theorem normalizeMatrix_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (i j : Fin n) :
    normalizeMatrix Q ε i j = Q i j / ((1 + ε) * matrixMaxAbs Q) := by
  rfl

/-- The `(m + 1)`-th base-`r` fractional digit of `|a|`, defined as
$\lfloor |a| \cdot r^{m+1} \rfloor \bmod r \in \{0, \dots, r - 1\}$ (`main.tex` §3.1, Eq. 2). -/
noncomputable def radixDigit (r : ℕ) (a : ℝ) (m : ℕ) : ℕ :=
  ⌊|a| * (r : ℝ) ^ (m + 1)⌋₊ % r

/-- Floor-and-remainder formula for `radixDigit`. -/
theorem radixDigit_eq (r : ℕ) (a : ℝ) (m : ℕ) :
    radixDigit r a m = ⌊|a| * (r : ℝ) ^ (m + 1)⌋₊ % r := by
  rfl

/-- `radixDigit` depends only on the absolute value `|a|`. -/
theorem radixDigit_abs (r : ℕ) (a : ℝ) (m : ℕ) :
    radixDigit r |a| m = radixDigit r a m := by
  simp [radixDigit]

theorem radixDigit_lt {r : ℕ} (hr : 0 < r) (a : ℝ) (m : ℕ) : radixDigit r a m < r :=
  Nat.mod_lt _ hr

/-- Entrywise sign matrix of a real matrix `M`, valued in Mathlib's `SignType` (`-1`, `0`, `1`). -/
noncomputable def signMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) SignType :=
  M.map SignType.sign

theorem signMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    signMatrix M i j = SignType.sign (M i j) := by
  rfl

/-- Step 2 of Algorithm 1: The `(m + 1)`-th signed base-`r` digit matrix $M_{m+1}$ extracted from
a normalized matrix $Q^*$ (`main.tex` §3.1, Eq. 2, L194–202; Algorithm 1, L499–501). -/
noncomputable def digitMatrix {n : ℕ} (QStar : Matrix (Fin n) (Fin n) ℝ) (r m : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (SignType.sign (QStar i j) : ℝ) * (radixDigit r (QStar i j) m : ℝ)

theorem digitMatrix_apply {n : ℕ} (QStar : Matrix (Fin n) (Fin n) ℝ) (r m : ℕ) (i j : Fin n) :
    digitMatrix QStar r m i j =
      (SignType.sign (QStar i j) : ℝ) * (radixDigit r (QStar i j) m : ℝ) := by
  rfl

/-- Tuple of the first `k` signed base-`r` digit matrices `(M_1, ..., M_k)`. -/
noncomputable def digitMatrices {n : ℕ} (QStar : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ) :
    Fin k → Matrix (Fin n) (Fin n) ℝ :=
  fun m ↦ digitMatrix QStar r m.val

theorem digitMatrices_apply {n : ℕ} (QStar : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ)
    (m : Fin k) (i j : Fin n) :
    digitMatrices QStar r k m i j = digitMatrix QStar r m.val i j := by
  rfl

/-- Reconstruct the $k$-digit radix-$r$ matrix $\sum_{m=1}^k r^{-m} M_m$ from `k` digit matrices
(`main.tex` §3, L170–174). -/
noncomputable def reconstructTruncated {n k : ℕ} (r : ℕ)
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ m : Fin k, (((r : ℝ) ^ (m.val + 1))⁻¹) • M m

theorem reconstructTruncated_apply {n k : ℕ} (r : ℕ)
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    reconstructTruncated r M i j = ∑ m : Fin k, M m i j / (r : ℝ) ^ (m.val + 1) := by
  simp only [reconstructTruncated, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

end NormalizationAndDigits

section PermutationsAndProtocol

/-- Step 3 of Algorithm 1: Simultaneous row and column permutation
$M^\sigma[i, j] = M[\sigma(i), \sigma(j)]$ (`main.tex` §3.1, Eq. 3, L204–212). -/
def permuteMatrix {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin n) (Fin n) α :=
  M.submatrix σ σ

@[simp]
theorem permuteMatrix_apply {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    permuteMatrix σ M i j = M (σ i) (σ j) := by
  rfl

@[simp]
theorem permuteMatrix_one {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) α) :
    permuteMatrix (1 : Equiv.Perm (Fin n)) M = M := by
  ext i j
  rfl

theorem permuteMatrix_permuteMatrix {n : ℕ} {α : Type*} (σ τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) α) :
    permuteMatrix τ (permuteMatrix σ M) = permuteMatrix (σ * τ) M := by
  ext i j
  rfl

@[simp]
theorem permuteMatrix_inv_self {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) α) :
    permuteMatrix σ⁻¹ (permuteMatrix σ M) = M := by
  rw [permuteMatrix_permuteMatrix, mul_inv_cancel, permuteMatrix_one]

@[simp]
theorem permuteMatrix_self_inv {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) α) :
    permuteMatrix σ (permuteMatrix σ⁻¹ M) = M := by
  rw [permuteMatrix_permuteMatrix, inv_mul_cancel, permuteMatrix_one]

theorem permuteMatrix_injective {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permuteMatrix (α := α) σ) :=
  Function.LeftInverse.injective (permuteMatrix_inv_self σ)

theorem signMatrix_permuteMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    signMatrix (permuteMatrix σ M) = permuteMatrix σ (signMatrix M) := by
  ext i j
  rfl

/-- Steps 3–4 of Algorithm 1: Permute each matrix $M_m$ by $\sigma_m$ and send the list in order
$\sigma'$ (`main.tex` §3.1, L204–215; Algorithm 1, L502–508). -/
def sendMatrices {n k : ℕ} {α : Type*} (σ' : Equiv.Perm (Fin k))
    (σ : Fin k → Equiv.Perm (Fin n)) (M : Fin k → Matrix (Fin n) (Fin n) α) :
    Fin k → Matrix (Fin n) (Fin n) α :=
  fun j ↦ permuteMatrix (σ (σ' j)) (M (σ' j))

theorem sendMatrices_apply {n k : ℕ} {α : Type*} (σ' : Equiv.Perm (Fin k))
    (σ : Fin k → Equiv.Perm (Fin n)) (M : Fin k → Matrix (Fin n) (Fin n) α) (j : Fin k) :
    sendMatrices σ' σ M j = permuteMatrix (σ (σ' j)) (M (σ' j)) := by
  rfl

/-- Algorithm 1 (`main.tex` Appendix, `alg1`, L479–511): normalize $Q$, decompose into `k` base-`r`
digit matrices, permute each by $\sigma_m$, and reorder by $\sigma'$. -/
noncomputable def splitAndPermute {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (r k : ℕ)
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n)) :
    Fin k → Matrix (Fin n) (Fin n) ℝ :=
  sendMatrices σ' σ (digitMatrices (normalizeMatrix Q ε) r k)

/-- Step 1a of Algorithm 2: Reorder server response vectors using $(\sigma')^{-1}$
(`main.tex` §3.2, Eq. 4, L228; Algorithm 2, L531). -/
def recoverPermutedSolutions {n k : ℕ} (σ' : Equiv.Perm (Fin k))
    (vSent : Fin k → Fin n → Bool) : Fin k → Fin n → Bool :=
  fun m ↦ vSent (σ'.symm m)

theorem recoverPermutedSolutions_apply {n k : ℕ} (σ' : Equiv.Perm (Fin k))
    (vSent : Fin k → Fin n → Bool) (m : Fin k) :
    recoverPermutedSolutions σ' vSent m = vSent (σ'.symm m) := by
  rfl

/-- Step 1b of Algorithm 2: Invert the row/column permutations $\sigma_m$ on each recovered binary
vector (`main.tex` §3.2, Eq. 5, L233; Algorithm 2, L534). -/
def recoverSolutions {n k : ℕ} (σ' : Equiv.Perm (Fin k))
    (σ : Fin k → Equiv.Perm (Fin n)) (vSent : Fin k → Fin n → Bool) : Fin k → Fin n → Bool :=
  fun m i ↦ recoverPermutedSolutions σ' vSent m ((σ m).symm i)

theorem recoverSolutions_apply {n k : ℕ} (σ' : Equiv.Perm (Fin k))
    (σ : Fin k → Equiv.Perm (Fin n)) (vSent : Fin k → Fin n → Bool) (m : Fin k) (i : Fin n) :
    recoverSolutions σ' σ vSent m i = vSent (σ'.symm m) ((σ m).symm i) := by
  rfl

/-- Express the `m`-th recovered binary vector as the inverse permutation of
`recoverPermutedSolutions σ' vSent m`. -/
theorem recoverSolutions_eq_comp {n k : ℕ} (σ' : Equiv.Perm (Fin k))
    (σ : Fin k → Equiv.Perm (Fin n)) (vSent : Fin k → Fin n → Bool) (m : Fin k) :
    recoverSolutions σ' σ vSent m = fun i ↦ recoverPermutedSolutions σ' vSent m ((σ m).symm i) := by
  rfl

/-- Step 2 of Algorithm 2: Weighted average $\tilde{x} = (\sum_m w[m] v_m) / (\sum_m w[m])$
(`main.tex` §3.2, Eq. 6, L241; Algorithm 2, L536). -/
noncomputable def weightedAverage {n k : ℕ} (w : Fin k → ℝ) (v : Fin k → Fin n → Bool) :
    Fin n → ℝ :=
  fun i ↦ (∑ m : Fin k, w m * bitToReal (v m i)) / (∑ m : Fin k, w m)

theorem weightedAverage_apply {n k : ℕ} (w : Fin k → ℝ) (v : Fin k → Fin n → Bool) (i : Fin n) :
    weightedAverage w v i = (∑ m : Fin k, w m * bitToReal (v m i)) / (∑ m : Fin k, w m) := by
  rfl

/-- Default geometric weight vector $w[m] = 1 / r^m$ for $m \in \{1, \dots, k\}$
(`main.tex` §3.2, Eq. 7, L249). -/
noncomputable def geometricWeights (r k : ℕ) : Fin k → ℝ :=
  fun m ↦ ((r : ℝ) ^ (m.val + 1))⁻¹

theorem geometricWeights_apply (r k : ℕ) (m : Fin k) :
    geometricWeights r k m = ((r : ℝ) ^ (m.val + 1))⁻¹ := by
  rfl

/-- Step 3a of Algorithm 2: Independent coordinate-wise Bernoulli distribution on `{0, 1}^n` with
$\Pr[X[i] = 1] = p[i]$ (`main.tex` §3.2, Eq. 8, L257). -/
noncomputable def bernoulliVecPMF {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i : Fin n, p i ∈ Set.Icc (0 : ℝ) 1) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi fun i ↦ Cslib.Probability.PMF.coin ⟨p i, hp i⟩

theorem bernoulliVecPMF_apply {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i : Fin n, p i ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    bernoulliVecPMF p hp x = ∏ i : Fin n, Cslib.Probability.PMF.coin ⟨p i, hp i⟩ (x i) :=
  Cslib.Probability.PMF.pi_apply _ x

/-- The `i`-th coordinate marginal of `bernoulliVecPMF p hp` is a Bernoulli coin with parameter
`p i`. -/
theorem bernoulliVecPMF_map_eval {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i : Fin n, p i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    (bernoulliVecPMF p hp).map (fun x ↦ x i) = Cslib.Probability.PMF.coin ⟨p i, hp i⟩ :=
  Cslib.Probability.PMF.pi_map_eval _ i

/-- Distribution of `t` i.i.d. candidate binary vectors sampled from `bernoulliVecPMF p hp`
(`main.tex` §3.2, L253–260; Algorithm 2, L537–539). -/
noncomputable def sampleCandidatesPMF {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i : Fin n, p i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) : PMF (Fin t → Fin n → Bool) :=
  Cslib.Probability.PMF.iid (bernoulliVecPMF p hp) t

/-- `sampleCandidatesPMF` is the `t`-fold i.i.d. product of `bernoulliVecPMF`. -/
theorem sampleCandidatesPMF_eq {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i : Fin n, p i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    sampleCandidatesPMF p hp t = Cslib.Probability.PMF.iid (bernoulliVecPMF p hp) t := by
  rfl

private noncomputable def argminQuboSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → Fin n → Bool) → Fin n → Bool
  | 0, s => s 0
  | m + 1, s =>
    let best := argminQuboSucc Q (fun i : Fin (m + 1) ↦ s i.castSucc)
    if quboObj Q (s (Fin.last (m + 1))) < quboObj Q best then
      s (Fin.last (m + 1))
    else
      best

private theorem argminQuboSucc_mem_range {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {m : ℕ} (s : Fin (m + 1) → Fin n → Bool), ∃ l : Fin (m + 1), argminQuboSucc Q s = s l
  | 0, _ => ⟨0, rfl⟩
  | m + 1, s => by
    simp only [argminQuboSucc]
    split_ifs
    · exact ⟨Fin.last (m + 1), rfl⟩
    · rcases argminQuboSucc_mem_range Q (fun i : Fin (m + 1) ↦ s i.castSucc) with ⟨l, hl⟩
      exact ⟨l.castSucc, hl⟩

private theorem quboObj_argminQuboSucc_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {m : ℕ} (s : Fin (m + 1) → Fin n → Bool) (l : Fin (m + 1)),
      quboObj Q (argminQuboSucc Q s) ≤ quboObj Q (s l)
  | 0, s, l => by
    have hl : l = 0 := Fin.eq_zero l
    subst hl
    exact le_rfl
  | m + 1, s, l => by
    simp only [argminQuboSucc]
    split_ifs with hlt
    · refine Fin.lastCases le_rfl (fun i ↦ ?_) l
      exact le_trans (le_of_lt hlt)
        (quboObj_argminQuboSucc_le Q (fun j : Fin (m + 1) ↦ s j.castSucc) i)
    · refine Fin.lastCases (not_lt.mp hlt) (fun i ↦ ?_) l
      exact quboObj_argminQuboSucc_le Q (fun j : Fin (m + 1) ↦ s j.castSucc) i

/-- Step 3b of Algorithm 2: Select the sampled candidate vector minimizing $x^T Q x$
(`main.tex` §3.2, Eq. 9, L263; Algorithm 2, L541). -/
noncomputable def argminQubo {n t : ℕ} (ht : 0 < t) (Q : Matrix (Fin n) (Fin n) ℝ)
    (samples : Fin t → Fin n → Bool) : Fin n → Bool :=
  argminQuboSucc Q (fun i : Fin ((t - 1) + 1) ↦ samples (i.cast (Nat.sub_add_cancel ht)))

theorem argminQubo_mem_range {n t : ℕ} (ht : 0 < t) (Q : Matrix (Fin n) (Fin n) ℝ)
    (samples : Fin t → Fin n → Bool) :
    ∃ l : Fin t, argminQubo ht Q samples = samples l := by
  rcases argminQuboSucc_mem_range Q
      (fun i : Fin ((t - 1) + 1) ↦ samples (i.cast (Nat.sub_add_cancel ht))) with ⟨l, hl⟩
  exact ⟨l.cast (Nat.sub_add_cancel ht), hl⟩

theorem quboObj_argminQubo_le {n t : ℕ} (ht : 0 < t) (Q : Matrix (Fin n) (Fin n) ℝ)
    (samples : Fin t → Fin n → Bool) (l : Fin t) :
    quboObj Q (argminQubo ht Q samples) ≤ quboObj Q (samples l) := by
  have h := quboObj_argminQuboSucc_le Q
    (fun i : Fin ((t - 1) + 1) ↦ samples (i.cast (Nat.sub_add_cancel ht)))
    (l.cast (Nat.sub_add_cancel ht).symm)
  simpa [argminQubo] using h

theorem quboObj_argminQubo_le_iff {n t : ℕ} (ht : 0 < t) (Q : Matrix (Fin n) (Fin n) ℝ)
    (samples : Fin t → Fin n → Bool) (θ : ℝ) :
    quboObj Q (argminQubo ht Q samples) ≤ θ ↔ ∃ l : Fin t, quboObj Q (samples l) ≤ θ := by
  constructor
  · intro h
    rcases argminQubo_mem_range ht Q samples with ⟨l, hl⟩
    exact ⟨l, hl ▸ h⟩
  · rintro ⟨l, hl⟩
    exact le_trans (quboObj_argminQubo_le ht Q samples l) hl

/-- Algorithm 2 (`main.tex` Appendix, `alg2`, L514–543): Output distribution of the client's
reconstruction phase given server responses `vSent`, weights `w`, permutations `σ`, `σ'`, and
sample count `t > 0`. -/
noncomputable def obtainFinalResultPMF {n k t : ℕ} (ht : 0 < t)
    (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin k → ℝ)
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n))
    (vSent : Fin k → Fin n → Bool)
    (havg : ∀ i : Fin n, weightedAverage w (recoverSolutions σ' σ vSent) i ∈ Set.Icc (0 : ℝ) 1) :
    PMF (Fin n → Bool) :=
  (sampleCandidatesPMF (weightedAverage w (recoverSolutions σ' σ vSent)) havg t).map
    (argminQubo ht Q)

/-- Pushforward characterization of `obtainFinalResultPMF`. -/
theorem obtainFinalResultPMF_eq {n k t : ℕ} (ht : 0 < t)
    (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin k → ℝ)
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n))
    (vSent : Fin k → Fin n → Bool)
    (havg : ∀ i : Fin n, weightedAverage w (recoverSolutions σ' σ vSent) i ∈ Set.Icc (0 : ℝ) 1) :
    obtainFinalResultPMF ht Q w σ' σ vSent havg =
      (sampleCandidatesPMF (weightedAverage w (recoverSolutions σ' σ vSent)) havg t).map
        (argminQubo ht Q) := by
  rfl

/-- Algorithm 3 (`main.tex` Appendix, `alg3`, L546–555): End-to-end protocol distribution given
model matrix `Q`, normalization slack `ε`, radix `r`, digit count `k`, sample count `t > 0`,
weight vector `w`, random keys `σ'`, `σ`, and a server solver `solveQubo`. -/
noncomputable def mainProtocolPMF {n k t : ℕ} (ht : 0 < t)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (r : ℕ) (w : Fin k → ℝ)
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n))
    (solveQubo : Matrix (Fin n) (Fin n) ℝ → Fin n → Bool)
    (havg : ∀ i : Fin n,
      weightedAverage w
        (recoverSolutions σ' σ (fun j ↦ solveQubo (splitAndPermute Q ε r k σ' σ j))) i ∈
        Set.Icc (0 : ℝ) 1) :
    PMF (Fin n → Bool) :=
  obtainFinalResultPMF ht Q w σ' σ
    (fun j ↦ solveQubo (splitAndPermute Q ε r k σ' σ j)) havg

end PermutationsAndProtocol

section SignAutomorphisms

/-- Automorphism group of a square matrix `S` under simultaneous row/column index permutation
$\sigma \mapsto S[\sigma(\cdot), \sigma(\cdot)]$ (`main.tex` §4.1, Theorem 4.1, L288). -/
def signAutomorphismGroup {n : ℕ} {α : Type*} (S : Matrix (Fin n) (Fin n) α) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ : Equiv.Perm (Fin n) | permuteMatrix σ S = S}
  one_mem' := permuteMatrix_one S
  mul_mem' {σ τ} hσ hτ := by
    change permuteMatrix (σ * τ) S = S
    rw [← permuteMatrix_permuteMatrix, hσ, hτ]
  inv_mem' {σ} hσ := by
    change permuteMatrix σ⁻¹ S = S
    calc
      permuteMatrix σ⁻¹ S = permuteMatrix σ⁻¹ (permuteMatrix σ S) := by rw [hσ]
      _ = S := permuteMatrix_inv_self σ S

theorem mem_signAutomorphismGroup_iff {n : ℕ} {α : Type*}
    (S : Matrix (Fin n) (Fin n) α) (σ : Equiv.Perm (Fin n)) :
    σ ∈ signAutomorphismGroup S ↔ permuteMatrix σ S = S := by
  rfl

/-- Number $\alpha$ of automorphisms of a matrix `S` under simultaneous row/column index
permutation (`main.tex` §4.1, Theorem 4.1, L288). -/
noncomputable def signAutCount {n : ℕ} {α : Type*} (S : Matrix (Fin n) (Fin n) α) : ℕ :=
  Nat.card (signAutomorphismGroup S)

/-- Characterization of `signAutCount` as the cardinality of `signAutomorphismGroup S`. -/
theorem signAutCount_eq_natCard {n : ℕ} {α : Type*} (S : Matrix (Fin n) (Fin n) α) :
    signAutCount S = Nat.card (signAutomorphismGroup S) := by
  rfl

/-- Characterization of `signAutCount` as a filtered `Finset.card` when `α` has decidable equality.
-/
theorem signAutCount_eq_filter_card {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Matrix (Fin n) (Fin n) α) :
    signAutCount S =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permuteMatrix σ S = S).card := by
  classical
  rw [signAutCount_eq_natCard, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Set $\Sigma$ of permutation tuples $(\sigma^*_1, \dots, \sigma^*_k) \in (S_n)^k$ aligning the
sign matrices of received matrices to a common sign matrix (`main.tex` §4.1, L292). -/
def signAlignmentSet {n k : ℕ} {α : Type*} [DecidableEq α]
    (SRecv : Fin k → Matrix (Fin n) (Fin n) α) : Finset (Fin k → Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ ↦
    ∀ m₁ m₂ : Fin k, permuteMatrix (τ m₁) (SRecv m₁) = permuteMatrix (τ m₂) (SRecv m₂)

theorem mem_signAlignmentSet_iff {n k : ℕ} {α : Type*} [DecidableEq α]
    (SRecv : Fin k → Matrix (Fin n) (Fin n) α) (τ : Fin k → Equiv.Perm (Fin n)) :
    τ ∈ signAlignmentSet SRecv ↔
      ∀ m₁ m₂ : Fin k, permuteMatrix (τ m₁) (SRecv m₁) = permuteMatrix (τ m₂) (SRecv m₂) := by
  simp [signAlignmentSet]

/-- Set $S_k \times \Sigma$ of candidate recovery keys $(\tau', \tau)$ combining a sending-order
permutation $\tau' \in S_k$ with a sign-aligning tuple $\tau \in \Sigma$ (`main.tex` §4.1,
L299–304). -/
def recoveryKeySet {n k : ℕ} {α : Type*} [DecidableEq α]
    (SRecv : Fin k → Matrix (Fin n) (Fin n) α) :
    Finset (Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))) :=
  Finset.univ ×ˢ signAlignmentSet SRecv

/-- Product representation of `recoveryKeySet`. -/
theorem recoveryKeySet_eq_product {n k : ℕ} {α : Type*} [DecidableEq α]
    (SRecv : Fin k → Matrix (Fin n) (Fin n) α) :
    recoveryKeySet SRecv = Finset.univ ×ˢ signAlignmentSet SRecv := by
  rfl

theorem mem_recoveryKeySet_iff {n k : ℕ} {α : Type*} [DecidableEq α]
    (SRecv : Fin k → Matrix (Fin n) (Fin n) α)
    (key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))) :
    key ∈ recoveryKeySet SRecv ↔ key.2 ∈ signAlignmentSet SRecv := by
  simp [recoveryKeySet]

/-- Apply a candidate recovery key `(τ', τ)` to a received tuple of matrices `R`, producing
the reconstructed ordered tuple of `k` matrices. -/
def applyRecoveryKey {n k : ℕ} {α : Type*} (R : Fin k → Matrix (Fin n) (Fin n) α)
    (key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))) :
    Fin k → Matrix (Fin n) (Fin n) α :=
  fun m ↦ permuteMatrix (key.2 (key.1.symm m)) (R (key.1.symm m))

theorem applyRecoveryKey_apply {n k : ℕ} {α : Type*} (R : Fin k → Matrix (Fin n) (Fin n) α)
    (key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))) (m : Fin k) :
    applyRecoveryKey R key m = permuteMatrix (key.2 (key.1.symm m)) (R (key.1.symm m)) := by
  rfl

end SignAutomorphisms

end Papers.arxiv_2409_18601
