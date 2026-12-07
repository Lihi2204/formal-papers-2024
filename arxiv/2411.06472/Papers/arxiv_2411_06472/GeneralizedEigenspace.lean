module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v3), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2411_06472.Model

import PaperLib.LinearAlgebra.Eigenspace.BaseChange
import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Zero-Eigenspace and Jordan Chains

Kernel characterization, geometric multiplicity $g_0(t) = t$, inductive generalized
right-eigenvector Jordan chains, echelon linear independence, zero-sum chain maximality, full
Jordan decomposition of the maximal generalized $0$-eigenspace, the explicit $n = 6, t = 2$
biorthonormal generalized eigenbasis, and the exceptional-$b$ counterexample, under standard Lean
axioms.

## Source correspondence (`arXiv:2411.06472v3`, `MKS_KIAS_2024_e3a_submit.tex`)

- Proposition 3.1 (`thm:g0`, `eq:g02`): `mem_ker_dynMat_iff`, `rightEigVecBasis`,
  `geometric_multiplicity_zero`.
- Proposition 3.2 (`thm:k0`, `eq:chain1b`, `eq:u1`, `eq:general_evec1`--`eq:general_evec2b`):
  `jordanStep`, `genRightEigVec`, `dynMat_mulVec_genRightEigVec_succ`,
  `linearIndependent_genRightEigVec`, `zeroSum_jordanChain_length_lt_jordanBlockSize`,
  `maxGenEigenspace_eq_genEigenspace_jordanIndex`,
  `jordanIndex_eq_maxGenEigenspaceIndex_of_finrank_eq`, `finrank_genEigenspace_zero_eq`.
- Remark 3.3 (`thm:remark3_1`): `genRightEigVec_ex6_12`, `genRightEigVec_ex6_22`,
  `ex6_leftJordanChain`, `ex6_biorthonormal`.
- Erratum (`thm:k0` omits $c_0(n, t, b) \ne 0$): `counterexample_prop_k0_exceptional_b`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06472

open Matrix BigOperators PaperLib

/-! ### Helper Identities for Matrix Powers and Generalized Eigenspaces -/

private lemma mulVecLin_pow_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (v : Fin n → ℂ) :
    (M.mulVecLin ^ k) v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]

private lemma mem_genEigenspace_zero_mulVecLin_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    (v : Fin n → ℂ) : v ∈ Module.End.genEigenspace M.mulVecLin 0 k ↔ (M ^ k) *ᵥ v = 0 := by
  rw [Module.End.genEigenspace_zero_nat, LinearMap.mem_ker, mulVecLin_pow_apply]

/-! ### Kernel Characterization and Geometric Multiplicity $g_0(t) = t$ -/

/-- Exact kernel characterization of $S^{(b)}(t, \delta J)$ for $n \ge 1$ and $\delta \ne 0$. -/
theorem mem_ker_dynMat_iff {n t : ℕ} (hn : 1 ≤ n) (b : ℂ) {δ : ℂ} (hδ : δ ≠ 0) (v : Fin n → ℂ) :
    v ∈ LinearMap.ker (dynMat n t b δ).mulVecLin ↔
      (∀ j : Fin n, t + 1 ≤ (j : ℕ) → v j = 0) ∧ vecSum v = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hv ↦ ?_, fun ⟨hvan, hsum⟩ ↦ ?_⟩
  · have hsum : vecSum v = 0 := by
      have hlast := congr_fun hv ⟨n - 1, by omega⟩
      rw [dynMat_mulVec, Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
        nilpotentToeplitz_mulVec_eq_zero_of_ge b v (by simp; omega), zero_add,
        Pi.zero_apply] at hlast
      exact (mul_eq_zero.mp hlast).resolve_left hδ
    have hshift : shiftMat n ^ (t + 1) *ᵥ v = 0 := by
      have h1 : Matrix.superdiagonalShiftInv n b *ᵥ (nilpotentToeplitz n t b *ᵥ v) = 0 := by
        rw [show nilpotentToeplitz n t b *ᵥ v = 0 by simpa [dynMat_mulVec, hsum] using hv,
          Matrix.mulVec_zero]
      rwa [nilpotentToeplitz_eq_mul_left, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, shiftMat_def,
        Matrix.superdiagonalShiftInv_mul_one_add_smul_superdiagonalShift, one_mul,
        ← shiftMat_def] at h1
    refine ⟨fun j hj ↦ ?_, hsum⟩
    have hi := congr_fun hshift ⟨(j : ℕ) - (t + 1), by omega⟩
    rw [shiftMat_pow_mulVec_apply, Pi.zero_apply] at hi
    simp only [show (j : ℕ) - (t + 1) + (t + 1) < n by omega, ↓reduceDIte] at hi
    convert hi using 2; ext; simp; omega
  · rw [dynMat_mulVec, hsum, mul_zero, zero_smul, add_zero, nilpotentToeplitz_eq_mul_left,
      ← Matrix.mulVec_mulVec]
    suffices h : shiftMat n ^ (t + 1) *ᵥ v = 0 by rw [h, Matrix.mulVec_zero]
    ext i; rw [shiftMat_pow_mulVec_apply, Pi.zero_apply]
    split_ifs with hi <;> [exact hvan ⟨(i : ℕ) + (t + 1), hi⟩ (by simp); rfl]

/-- Coordinate evaluation of $\mathbf{v}_0^{(\ell+1, 1)}(t) = \mathbf{e}_1 - \mathbf{e}_{\ell+2}$.
-/
theorem rightEigVecBase_apply (n t : ℕ) (ht : t + 1 ≤ n) (ℓ : Fin t) (i : Fin n) :
    rightEigVecBase n t ht ℓ i = (if i = ⟨0, by omega⟩ then (1 : ℂ) else 0) -
      (if i = ⟨(ℓ : ℕ) + 1, by omega⟩ then (1 : ℂ) else 0) := by simp [rightEigVecBase_def]

/-- Every initial zero-eigenvalue right-eigenvector is nonzero. -/
theorem rightEigVecBase_ne_zero {n t : ℕ} (ht : t + 1 ≤ n) (ℓ : Fin t) :
    rightEigVecBase n t ht ℓ ≠ 0 := fun h ↦ by
  have hval := congr_fun h ⟨(ℓ : ℕ) + 1, by omega⟩; simp [rightEigVecBase_apply] at hval

/-- Linear independence of the $t$ canonical zero-eigenvalue right-eigenvectors. -/
theorem rightEigVecBase_linearIndependent {n t : ℕ} (ht : t + 1 ≤ n) :
    LinearIndependent ℂ (rightEigVecBase n t ht) := by
  rw [Fintype.linearIndependent_iff]; intro c hc ℓ₀
  have hval := congr_fun hc ⟨(ℓ₀ : ℕ) + 1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single ℓ₀] at hval
  · simpa [rightEigVecBase_apply] using hval
  · intro ℓ _ hne
    have hneℓ : (⟨(ℓ₀ : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨(ℓ : ℕ) + 1, by omega⟩ := fun hEq ↦
      hne (Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega))
    simp [rightEigVecBase_apply, hneℓ]
  · intro hmem; exact absurd (Finset.mem_univ ℓ₀) hmem

/-- Every canonical right-eigenvector lies in the $0$-eigenspace of $S^{(b)}(t, \delta J)$. -/
theorem rightEigVecBase_mem_eigenspace_zero {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ) (ℓ : Fin t) :
    rightEigVecBase n t ht ℓ ∈ Module.End.eigenspace (dynMat n t b δ).mulVecLin 0 := by
  rw [Module.End.eigenspace_zero, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact dynMat_mulVec_rightEigVecBase ht b δ ℓ

/-- The span of the $t$ canonical right-eigenvectors equals the $0$-eigenspace of
$S^{(b)}(t, \delta J)$ whenever $\delta \ne 0$ and $t \le n - 2$. -/
theorem span_rightEigVecBase_eq_eigenspace_zero {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2)
    (b : ℂ) {δ : ℂ} (hδ : δ ≠ 0) :
    Submodule.span ℂ (Set.range (rightEigVecBase n t (by omega))) =
      Module.End.eigenspace (dynMat n t b δ).mulVecLin 0 := by
  have hle : Submodule.span ℂ (Set.range (rightEigVecBase n t (by omega))) ≤
      Module.End.eigenspace (dynMat n t b δ).mulVecLin 0 :=
    Submodule.span_le.mpr fun _ ⟨ℓ, hℓ⟩ ↦ hℓ ▸ rightEigVecBase_mem_eigenspace_zero (by omega) b δ ℓ
  refine le_antisymm hle fun v hv ↦ ?_
  have hker0 := Module.End.eigenspace_zero (dynMat n t b δ).mulVecLin
  have ⟨hvan, _⟩ := (mem_ker_dynMat_iff (by omega) b hδ v).mp (hker0 ▸ hv)
  let u : Fin n → ℂ :=
    ∑ ℓ : Fin t, (-v ⟨(ℓ : ℕ) + 1, by omega⟩) • rightEigVecBase n t (by omega) ℓ
  have hu_mem : u ∈ Submodule.span ℂ (Set.range (rightEigVecBase n t (by omega))) :=
    Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)
  have hpos : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → v i = u i := fun i hi0 ↦ by
    have hi0' : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hit : (i : ℕ) ≤ t
    · let ℓ₀ : Fin t := ⟨(i : ℕ) - 1, by omega⟩
      have hiEq : i = ⟨(ℓ₀ : ℕ) + 1, by omega⟩ := Fin.ext (by simp [ℓ₀]; omega)
      rw [Finset.sum_eq_single ℓ₀]
      · simp [rightEigVecBase_apply, hiEq]
      · intro ℓ _ hne; simp [rightEigVecBase_apply, hi0,
          show i ≠ ⟨(ℓ : ℕ) + 1, by omega⟩ from fun h ↦
            hne (Fin.ext (by have := congrArg Fin.val (hiEq.symm.trans h); simp at this; omega))]
      · intro hmem; exact absurd (Finset.mem_univ ℓ₀) hmem
    · rw [hvan i (by omega)]; refine (Finset.sum_eq_zero fun ℓ _ ↦ ?_).symm
      simp [rightEigVecBase_apply, hi0,
        show i ≠ ⟨(ℓ : ℕ) + 1, by omega⟩ from fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega]
  have hdiff : vecSum (v - u) = 0 := ((mem_ker_dynMat_iff (by omega) b hδ (v - u)).mp
    (hker0 ▸ Submodule.sub_mem _ hv (hle hu_mem))).2
  rw [vecSum_def, Finset.sum_eq_single ⟨0, by omega⟩] at hdiff
  · exact (funext fun i ↦ if hi0 : i = ⟨0, by omega⟩ then hi0 ▸ sub_eq_zero.mp hdiff
      else hpos i hi0) ▸ hu_mem
  · intro j _ hj; rw [Pi.sub_apply, hpos j hj, sub_self]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Canonical basis of the $0$-eigenspace of $S^{(b)}(t, \delta J)$ indexed by `Fin t`. -/
noncomputable def rightEigVecBasis {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2)
    (b : ℂ) {δ : ℂ} (hδ : δ ≠ 0) :
    Module.Basis (Fin t) ℂ (Module.End.eigenspace (dynMat n t b δ).mulVecLin 0) :=
  (Module.Basis.span (rightEigVecBase_linearIndependent (n := n) (t := t) (by omega))).map
    (LinearEquiv.ofEq _ _ (span_rightEigVecBase_eq_eigenspace_zero hn ht b hδ))

@[simp] theorem rightEigVecBasis_apply {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2)
    (b : ℂ) {δ : ℂ} (hδ : δ ≠ 0) (ℓ : Fin t) :
    (rightEigVecBasis hn ht b hδ ℓ : Fin n → ℂ) = rightEigVecBase n t (by omega) ℓ := by
  simp [rightEigVecBasis]

/-- Geometric multiplicity of $\lambda_0 = 0$: $\dim \ker S^{(b)}(t, \delta J) = t$. -/
theorem geometric_multiplicity_zero {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2)
    (b : ℂ) {δ : ℂ} (hδ : δ ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (dynMat n t b δ).mulVecLin 0) = t := by
  rw [Module.finrank_eq_card_basis (rightEigVecBasis hn ht b hδ), Fintype.card_fin]

/-! ### Inductive Generalized Right-Eigenvector Construction -/

/-- One Jordan-chain lift step $\mathbf{v} \mapsto -\alpha(\mathbf{u}_2)\mathbf{e}_1 + \mathbf{u}_2$
where $\mathbf{u}_2 = S^{-(t+1)} (I + b S)^{-1} \mathbf{v}$. -/
def jordanStep (n t : ℕ) (hn : 1 ≤ n) (b : ℂ) (v : Fin n → ℂ) : Fin n → ℂ :=
  let u2 := downShift n (t + 1) *ᵥ (Matrix.superdiagonalShiftInv n b *ᵥ v)
  (-vecSum u2) • stdBasisVec n ⟨0, hn⟩ + u2

/-- Definitional expansion of `jordanStep`. -/
theorem jordanStep_def (n t : ℕ) (hn : 1 ≤ n) (b : ℂ) (v : Fin n → ℂ) :
    jordanStep n t hn b v =
      (-vecSum (downShift n (t + 1) *ᵥ (Matrix.superdiagonalShiftInv n b *ᵥ v))) •
        stdBasisVec n ⟨0, hn⟩ + downShift n (t + 1) *ᵥ (Matrix.superdiagonalShiftInv n b *ᵥ v) :=
  rfl

@[simp] theorem vecSum_jordanStep (n t : ℕ) (hn : 1 ≤ n) (b : ℂ) (v : Fin n → ℂ) :
    vecSum (jordanStep n t hn b v) = 0 := by simp [jordanStep_def]

private lemma superdiagonalShiftInv_mulVec_eq_zero_of_gt {n : ℕ} (b : ℂ) (v : Fin n → ℂ)
    (r : ℕ) (hv : ∀ j : Fin n, r < (j : ℕ) → v j = 0) {i : Fin n} (hi : r < (i : ℕ)) :
    (Matrix.superdiagonalShiftInv n b *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.superdiagonalShiftInv_apply]
  split_ifs with hij <;> [rw [hv j (by omega), mul_zero]; rw [zero_mul]]

private lemma superdiagonalShiftInv_mulVec_lead {n : ℕ} (b : ℂ) (v : Fin n → ℂ)
    {r : ℕ} (hr : r < n) (hv : ∀ j : Fin n, r < (j : ℕ) → v j = 0) :
    (Matrix.superdiagonalShiftInv n b *ᵥ v) ⟨r, hr⟩ = v ⟨r, hr⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨r, hr⟩]
  · simp [Matrix.superdiagonalShiftInv_apply]
  · intro j _ hne; rw [Matrix.superdiagonalShiftInv_apply]
    split_ifs with hij
    · dsimp at hij; have hne' : (j : ℕ) ≠ r := fun h ↦ hne (Fin.ext h)
      rw [hv j (by omega), mul_zero]
    · rw [zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Applying $S^{t+1} + b S^{t+2}$ to `jordanStep` recovers any vector supported on the first
$n - (t + 1)$ coordinates. -/
theorem nilpotentToeplitz_mulVec_jordanStep {n t : ℕ} (hn : 1 ≤ n) (b : ℂ) (v : Fin n → ℂ)
    (hv : ∀ j : Fin n, n - (t + 1) ≤ (j : ℕ) → v j = 0) :
    nilpotentToeplitz n t b *ᵥ jordanStep n t hn b v = v := by
  have he0 : nilpotentToeplitz n t b *ᵥ stdBasisVec n ⟨0, hn⟩ = 0 := by
    rw [nilpotentToeplitz_eq_mul_left, ← Matrix.mulVec_mulVec]
    suffices h : shiftMat n ^ (t + 1) *ᵥ stdBasisVec n ⟨0, hn⟩ = 0 by rw [h, Matrix.mulVec_zero]
    ext i; rw [shiftMat_pow_mulVec_apply, Pi.zero_apply]
    split_ifs with hi <;> [simp [Fin.ext_iff]; rfl]
  have hinv_van : ∀ j : Fin n, n - (t + 1) ≤ (j : ℕ) →
      (Matrix.superdiagonalShiftInv n b *ᵥ v) j = 0 := fun j hj ↦ by
    by_cases h0 : n - (t + 1) = 0
    · simp [show v = 0 from funext fun k ↦ hv k (by omega)]
    · exact superdiagonalShiftInv_mulVec_eq_zero_of_gt b v (n - (t + 1) - 1)
        (fun k hk ↦ hv k (by omega)) (by omega)
  rw [jordanStep_def, Matrix.mulVec_add, Matrix.mulVec_smul, he0, smul_zero, zero_add,
    nilpotentToeplitz_eq_mul_left, ← Matrix.mulVec_mulVec,
    shiftMat_pow_mulVec_downShift (t + 1) _ hinv_van, Matrix.mulVec_mulVec, shiftMat_def,
    Matrix.one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv, Matrix.one_mulVec]

/-- Inductively constructed generalized right-eigenvector $\mathbf{v}_0^{(\ell+1, q+1)}(t)$. -/
def genRightEigVec (n t : ℕ) (ht : t + 1 ≤ n) (b : ℂ) (ℓ : Fin t) : ℕ → (Fin n → ℂ)
  | 0 => rightEigVecBase n t ht ℓ
  | q + 1 => jordanStep n t (by omega) b (genRightEigVec n t ht b ℓ q)

@[simp] theorem genRightEigVec_zero (n t : ℕ) (ht : t + 1 ≤ n) (b : ℂ) (ℓ : Fin t) :
    genRightEigVec n t ht b ℓ 0 = rightEigVecBase n t ht ℓ := rfl

@[simp] theorem genRightEigVec_succ (n t : ℕ) (ht : t + 1 ≤ n) (b : ℂ) (ℓ : Fin t) (q : ℕ) :
    genRightEigVec n t ht b ℓ (q + 1) =
      jordanStep n t (by omega) b (genRightEigVec n t ht b ℓ q) := rfl

@[simp] theorem vecSum_genRightEigVec (n t : ℕ) (ht : t + 1 ≤ n) (b : ℂ) (ℓ : Fin t) (q : ℕ) :
    vecSum (genRightEigVec n t ht b ℓ q) = 0 := by
  cases q with
  | zero => exact vecSum_rightEigVecBase n t ht ℓ
  | succ q => exact vecSum_jordanStep n t (by omega) b _

/-- Every entry of `genRightEigVec` beyond its pivot $q(t + 1) + (\ell + 1)$ vanishes. -/
theorem genRightEigVec_eq_zero_of_gt {n t : ℕ} (ht : t + 1 ≤ n) (b : ℂ) (ℓ : Fin t) (q : ℕ) :
    ∀ j : Fin n, q * (t + 1) + ((ℓ : ℕ) + 1) < (j : ℕ) → genRightEigVec n t ht b ℓ q j = 0 := by
  induction q with
  | zero =>
    intro j hj; simp [rightEigVecBase_apply,
      show j ≠ ⟨0, by omega⟩ from fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
      show j ≠ ⟨(ℓ : ℕ) + 1, by omega⟩ from fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega]
  | succ q ih =>
    intro j hj; have hstep : (q + 1) * (t + 1) = q * (t + 1) + (t + 1) := by ring
    rw [genRightEigVec_succ, jordanStep_def, Pi.add_apply, Pi.smul_apply, stdBasisVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
      smul_zero, zero_add, downShift_mulVec_apply]
    simp only [show t + 1 ≤ (j : ℕ) by omega, ↓reduceDIte]
    exact superdiagonalShiftInv_mulVec_eq_zero_of_gt b _ (q * (t + 1) + ((ℓ : ℕ) + 1)) ih
      (by simp; omega)

/-- The pivot entry of `genRightEigVec` at index $q(t + 1) + (\ell + 1)$ equals $-1$. -/
theorem genRightEigVec_lead {n t : ℕ} (ht : t + 1 ≤ n) (b : ℂ) (ℓ : Fin t) :
    ∀ {q : ℕ} (hq : q < jordanBlockSize n t ℓ),
      genRightEigVec n t ht b ℓ q
        ⟨q * (t + 1) + ((ℓ : ℕ) + 1), (mul_add_lt_iff_lt_jordanBlockSize ℓ q).mpr hq⟩ = -1 := by
  intro q; induction q with
  | zero => intro _; simp [rightEigVecBase_apply]
  | succ q ih =>
    intro hq; have hq' := Nat.lt_of_succ_lt hq
    have hlt_q := (mul_add_lt_iff_lt_jordanBlockSize ℓ q).mpr hq'
    have hstep : (q + 1) * (t + 1) = q * (t + 1) + (t + 1) := by ring
    rw [genRightEigVec_succ, jordanStep_def, Pi.add_apply, Pi.smul_apply, stdBasisVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ by have := congrArg Fin.val h; simp at this),
      smul_zero, zero_add, downShift_mulVec_apply]
    simp only [show t + 1 ≤ (q + 1) * (t + 1) + ((ℓ : ℕ) + 1) by omega, ↓reduceDIte]
    rw [show (⟨(q + 1) * (t + 1) + ((ℓ : ℕ) + 1) - (t + 1), by omega⟩ : Fin n) =
        ⟨q * (t + 1) + ((ℓ : ℕ) + 1), hlt_q⟩ from Fin.ext (by simp; omega),
      superdiagonalShiftInv_mulVec_lead b _ hlt_q (genRightEigVec_eq_zero_of_gt ht b ℓ q)]
    exact ih hq'

/-- Combined support and pivot-entry invariant for `genRightEigVec`. -/
theorem genRightEigVec_support_and_lead {n t : ℕ} (ht : t + 1 ≤ n) (b : ℂ) (ℓ : Fin t)
    {q : ℕ} (hq : q < jordanBlockSize n t ℓ) :
    (∀ j : Fin n, q * (t + 1) + ((ℓ : ℕ) + 1) < (j : ℕ) → genRightEigVec n t ht b ℓ q j = 0) ∧
      genRightEigVec n t ht b ℓ q
        ⟨q * (t + 1) + ((ℓ : ℕ) + 1), (mul_add_lt_iff_lt_jordanBlockSize ℓ q).mpr hq⟩ = -1 :=
  ⟨genRightEigVec_eq_zero_of_gt ht b ℓ q, genRightEigVec_lead ht b ℓ hq⟩

/-- Unperturbed Toeplitz Jordan-chain recurrence. -/
theorem nilpotentToeplitz_mulVec_genRightEigVec_succ {n t : ℕ} (ht : t + 1 ≤ n) (b : ℂ)
    (ℓ : Fin t) {q : ℕ} (hq : q + 1 < jordanBlockSize n t ℓ) :
    nilpotentToeplitz n t b *ᵥ genRightEigVec n t ht b ℓ (q + 1) = genRightEigVec n t ht b ℓ q := by
  have hlt := (mul_add_lt_iff_lt_jordanBlockSize ℓ (q + 1)).mpr hq
  have hstep : (q + 1) * (t + 1) = q * (t + 1) + (t + 1) := by ring
  rw [genRightEigVec_succ]
  exact nilpotentToeplitz_mulVec_jordanStep (by omega) b _ fun j hj ↦
    genRightEigVec_eq_zero_of_gt ht b ℓ q j (by omega)

/-- Full dynamical-system Jordan-chain recurrence for every $\delta \in \mathbb{C}$. -/
theorem dynMat_mulVec_genRightEigVec_succ {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ) (ℓ : Fin t)
    {q : ℕ} (hq : q + 1 < jordanBlockSize n t ℓ) :
    dynMat n t b δ *ᵥ genRightEigVec n t ht b ℓ (q + 1) = genRightEigVec n t ht b ℓ q := by
  rw [dynMat_mulVec, vecSum_genRightEigVec, mul_zero, zero_smul, add_zero]
  exact nilpotentToeplitz_mulVec_genRightEigVec_succ ht b ℓ hq

/-- Iterated action of $S^{(b)}(t, \delta J)^k$ along the $(\ell+1)$-th Jordan chain. -/
theorem dynMat_pow_mulVec_genRightEigVec {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ) (ℓ : Fin t) :
    ∀ {q k : ℕ}, q < jordanBlockSize n t ℓ → k ≤ q →
      (dynMat n t b δ ^ k) *ᵥ genRightEigVec n t ht b ℓ q = genRightEigVec n t ht b ℓ (q - k) := by
  intro q k; induction k generalizing q with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hq hk; cases q with
    | zero => omega
    | succ q =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, dynMat_mulVec_genRightEigVec_succ ht b δ ℓ hq,
        ih (Nat.lt_of_succ_lt hq) (Nat.le_of_succ_le_succ hk), Nat.succ_sub_succ_eq_sub]

/-- Applying $S^{(b)}(t, \delta J)^q$ lands on the nonzero base eigenvector. -/
theorem dynMat_pow_mulVec_genRightEigVec_self {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ) (ℓ : Fin t)
    {q : ℕ} (hq : q < jordanBlockSize n t ℓ) :
    (dynMat n t b δ ^ q) *ᵥ genRightEigVec n t ht b ℓ q = rightEigVecBase n t ht ℓ := by
  rw [dynMat_pow_mulVec_genRightEigVec ht b δ ℓ hq le_rfl, Nat.sub_self, genRightEigVec_zero]

/-- Applying $S^{(b)}(t, \delta J)^{q+1}$ annihilates $\mathbf{v}_0^{(\ell+1, q+1)}(t)$. -/
theorem dynMat_pow_mulVec_genRightEigVec_eq_zero {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ)
    (ℓ : Fin t) {q : ℕ} (hq : q < jordanBlockSize n t ℓ) :
    (dynMat n t b δ ^ (q + 1)) *ᵥ genRightEigVec n t ht b ℓ q = 0 := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, dynMat_pow_mulVec_genRightEigVec_self ht b δ ℓ hq,
    dynMat_mulVec_rightEigVecBase ht b δ ℓ]

/-! ### Linear Independence and Zero-Sum Jordan Chain Maximality -/

/-- All $a_0(t)$ generalized right-eigenvectors are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_genRightEigVec {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) (b : ℂ) :
    LinearIndependent ℂ (fun p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) ↦
      genRightEigVec n t (by omega) b p.1 p.2.1) := by
  classical
  let pivot : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) → ℕ :=
    fun p ↦ p.2.1 * (t + 1) + (p.1.1 + 1)
  have hpivot_inj : Function.Injective pivot := by
    rintro ⟨ℓ₁, q₁⟩ ⟨ℓ₂, q₂⟩ hEq; dsimp only [pivot] at hEq
    have hmod := congrArg (· % (t + 1)) hEq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.succ_lt_succ ℓ₁.2), Nat.mod_eq_of_lt (Nat.succ_lt_succ ℓ₂.2)] at hmod
    have hℓ : ℓ₁ = ℓ₂ := Fin.ext (by omega); subst hℓ
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t)
      (show (q₁ : ℕ) * (t + 1) = (q₂ : ℕ) * (t + 1) by omega))))
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne; push Not at hne
  let S := Finset.univ.filter fun p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) ↦ c p ≠ 0
  have hS : S.Nonempty := let ⟨p, hp⟩ := hne; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨p₀, hp₀S, hp₀max⟩ := Finset.exists_max_image S pivot hS
  have hp₀_lt : pivot p₀ < n := (mul_add_lt_iff_lt_jordanBlockSize p₀.1 p₀.2.1).mpr p₀.2.2
  have hval := congr_fun hc ⟨pivot p₀, hp₀_lt⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single p₀] at hval
  · rw [genRightEigVec_lead (by omega) b p₀.1 p₀.2.2] at hval
    exact (Finset.mem_filter.mp hp₀S).2 ((mul_eq_zero.mp hval).resolve_right (by norm_num))
  · intro p _ hne_p; by_cases hcp : c p = 0
    · rw [hcp, zero_mul]
    · have hlt := lt_of_le_of_ne (hp₀max p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcp⟩))
        (fun h ↦ hne_p (hpivot_inj h))
      rw [genRightEigVec_eq_zero_of_gt (by omega) b p.1 p.2.1 ⟨pivot p₀, hp₀_lt⟩ hlt, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ p₀) hmem

/-- Every entry of $(S^{t+1} + b S^{t+2})^d \mathbf{v}$ at index $i$ with $i + d(t + 1) \ge n$
vanishes. -/
theorem nilpotentToeplitz_pow_mulVec_eq_zero_of_ge {n t : ℕ} (b : ℂ) (d : ℕ) (v : Fin n → ℂ)
    {i : Fin n} (hi : n ≤ (i : ℕ) + d * (t + 1)) : (nilpotentToeplitz n t b ^ d *ᵥ v) i = 0 := by
  rw [nilpotentToeplitz_pow_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, shiftMat_pow_mulVec_apply]
  simp [show ¬ ((i : ℕ) + ((t + 1) * d + q) < n) by nlinarith]

/-- No vector satisfies
$(S^{t+1} + b S^{t+2})^{d_0^{(\ell)}(t)} \mathbf{v} = \mathbf{v}_0^{(\ell+1, 1)}(t)$. -/
theorem nilpotentToeplitz_pow_jordanBlockSize_ne_rightEigVecBase {n t : ℕ} (ht : t + 1 ≤ n)
    (b : ℂ) (ℓ : Fin t) (v : Fin n → ℂ) :
    nilpotentToeplitz n t b ^ jordanBlockSize n t ℓ *ᵥ v ≠ rightEigVecBase n t ht ℓ := fun hEq ↦ by
  have hnotlt := (mul_add_lt_iff_lt_jordanBlockSize ℓ (jordanBlockSize n t ℓ)).not.mpr (lt_irrefl _)
  have hval := congr_fun hEq ⟨(ℓ : ℕ) + 1, by omega⟩
  rw [nilpotentToeplitz_pow_mulVec_eq_zero_of_ge b (jordanBlockSize n t ℓ) v (by simp; omega)]
    at hval
  simp [rightEigVecBase_apply] at hval

/-- Unconditional maximality of zero-sum Jordan chains at length $d_0^{(\ell)}(t)$. -/
theorem zeroSum_jordanChain_length_lt_jordanBlockSize {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ)
    (ℓ : Fin t) (d : ℕ) (u : ℕ → Fin n → ℂ) (h0 : u 0 = rightEigVecBase n t ht ℓ)
    (hstep : ∀ k < d, dynMat n t b δ *ᵥ u (k + 1) = u k ∧ vecSum (u (k + 1)) = 0) :
    d < jordanBlockSize n t ℓ := by
  have hiter : ∀ k ≤ d, nilpotentToeplitz n t b ^ k *ᵥ u k = rightEigVecBase n t ht ℓ := by
    intro k; induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk; rcases hstep k (Nat.lt_of_succ_le hk) with ⟨hact, hsum⟩
      rw [dynMat_mulVec, hsum, mul_zero, zero_smul, add_zero] at hact
      rw [pow_succ, ← Matrix.mulVec_mulVec, hact]; exact ih (Nat.le_of_succ_le hk)
  by_contra hge; push Not at hge
  exact nilpotentToeplitz_pow_jordanBlockSize_ne_rightEigVecBase ht b ℓ _ (hiter _ hge)

/-! ### Full Jordan Structure of the Maximal Generalized $0$-Eigenspace -/

/-- Each `genRightEigVec` belongs to the $(q + 1)$-th generalized $0$-eigenspace. -/
theorem genRightEigVec_mem_genEigenspace {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ) (ℓ : Fin t)
    {q : ℕ} (hq : q < jordanBlockSize n t ℓ) :
    genRightEigVec n t ht b ℓ q ∈
      Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0 ((q + 1 : ℕ) : ℕ∞) :=
  (mem_genEigenspace_zero_mulVecLin_iff _ _ _).mpr
    (dynMat_pow_mulVec_genRightEigVec_eq_zero ht b δ ℓ hq)

/-- Each `genRightEigVec` belongs to the maximal generalized $0$-eigenspace. -/
theorem genRightEigVec_mem_maxGenEigenspace {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ) (ℓ : Fin t)
    {q : ℕ} (hq : q < jordanBlockSize n t ℓ) :
    genRightEigVec n t ht b ℓ q ∈ Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0 :=
  Module.End.genEigenspace_le_maximal _ 0 (q + 1) (genRightEigVec_mem_genEigenspace ht b δ ℓ hq)

section JordanStructure

variable {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) (b δ : ℂ)
include hn ht

/-- Whenever the maximal generalized $0$-eigenspace has dimension $a_0(t)$, it is spanned by the
constructed generalized right-eigenvectors. -/
theorem genRightEigVec_span_eq_maxGenEigenspace
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) :
    Submodule.span ℂ (Set.range fun p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) ↦
        genRightEigVec n t (by omega) b p.1 p.2.1) =
      Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0 := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨p, rfl⟩; exact genRightEigVec_mem_maxGenEigenspace (by omega) b δ p.1 p.2.2
  · rw [finrank_span_eq_card (linearIndependent_genRightEigVec hn ht b), Fintype.card_sigma, hdim]
    simp_rw [Fintype.card_fin]; exact sum_jordanBlockSize hn ht

/-- Basis of the maximal generalized $0$-eigenspace when its dimension equals $a_0(t)$. -/
noncomputable def genRightEigVec_basis_maxGenEigenspace
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) :
    Module.Basis (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) ℂ
      (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) :=
  (Module.Basis.span (linearIndependent_genRightEigVec hn ht b)).map
    (LinearEquiv.ofEq _ _ (genRightEigVec_span_eq_maxGenEigenspace hn ht b δ hdim))

@[simp] theorem genRightEigVec_basis_maxGenEigenspace_apply
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) (p : Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) :
    (genRightEigVec_basis_maxGenEigenspace hn ht b δ hdim p : Fin n → ℂ) =
      genRightEigVec n t (by omega) b p.1 p.2.1 := by simp [genRightEigVec_basis_maxGenEigenspace]

/-- When the maximal generalized $0$-eigenspace has dimension $a_0(t)$, it stabilizes by
step $k_0(t)$. -/
theorem maxGenEigenspace_eq_genEigenspace_jordanIndex
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) :
    Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0 =
      Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0 (jordanIndex n t) := by
  refine le_antisymm ?_ (Module.End.genEigenspace_le_maximal _ 0 _)
  rw [← genRightEigVec_span_eq_maxGenEigenspace hn ht b δ hdim, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  have hle : ((p.2.1 + 1 : ℕ) : ℕ∞) ≤ (jordanIndex n t : ℕ∞) := by
    exact_mod_cast (Nat.succ_le_of_lt p.2.2).trans (jordanBlockSize_le_jordanIndex n t p.1)
  exact (Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0).monotone hle
    (genRightEigVec_mem_genEigenspace (by omega) b δ p.1 p.2.2)

/-- For $1 \le t \le n - 2$ and $k < k_0(t)$, the $k$-th generalized $0$-eigenspace is strictly
smaller than the maximal generalized $0$-eigenspace. -/
theorem genEigenspace_lt_maxGenEigenspace_of_lt_jordanIndex (ht1 : 1 ≤ t) {k : ℕ}
    (hk : k < jordanIndex n t) :
    Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0 k <
      Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
  have hkℓ : k < jordanBlockSize n t ℓ := hℓ ▸ hk
  refine lt_of_le_of_ne (Module.End.genEigenspace_le_maximal _ 0 k) fun hEq ↦ ?_
  have hmem := hEq ▸ genRightEigVec_mem_maxGenEigenspace (by omega) b δ ℓ hkℓ
  rw [mem_genEigenspace_zero_mulVecLin_iff,
    dynMat_pow_mulVec_genRightEigVec_self (by omega) b δ ℓ hkℓ] at hmem
  exact rightEigVecBase_ne_zero (by omega) ℓ hmem

/-- Exact Jordan index identification when $1 \le t \le n - 2$ and the maximal generalized
$0$-eigenspace has dimension $a_0(t)$. -/
theorem jordanIndex_eq_maxGenEigenspaceIndex_of_finrank_eq (ht1 : 1 ≤ t)
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) :
    Module.End.maxGenEigenspaceIndex (dynMat n t b δ).mulVecLin 0 = jordanIndex n t := by
  have hle : Module.End.maxGenEigenspaceIndex (dynMat n t b δ).mulVecLin 0 ≤ jordanIndex n t := by
    rw [Module.End.maxGenEigenspaceIndex, Module.End.maxUnifEigenspaceIndex_le_iff]
    exact (maxGenEigenspace_eq_genEigenspace_jordanIndex hn ht b δ hdim).symm
  refine le_antisymm hle ?_; by_contra hlt; push Not at hlt
  exact (genEigenspace_lt_maxGenEigenspace_of_lt_jordanIndex hn ht b δ ht1 hlt).ne
    (Module.End.maxGenEigenspace_eq (dynMat n t b δ).mulVecLin 0).symm

/-- Exact spanning set for the $m$-th generalized $0$-eigenspace when the maximal generalized
$0$-eigenspace has dimension $a_0(t)$. -/
theorem genEigenspace_zero_eq_span_lt (m : ℕ)
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) :
    Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0 m =
      Submodule.span ℂ (Set.range fun p :
        {p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) // p.2.1 < m} ↦
          genRightEigVec n t (by omega) b p.1.1 p.1.2.1) := by
  classical
  let Idx := Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hv_max := Module.End.genEigenspace_le_maximal _ 0 m hv
    let B := genRightEigVec_basis_maxGenEigenspace hn ht b δ hdim
    let c : Idx → ℂ := fun p ↦ B.repr ⟨v, hv_max⟩ p
    have hv_exp : v = ∑ p : Idx, c p • genRightEigVec n t (by omega) b p.1 p.2.1 := by
      have hval := congrArg (Submodule.subtype _) (B.sum_repr ⟨v, hv_max⟩)
      rw [map_sum] at hval; simpa [c, B] using hval.symm
    have hkill := (mem_genEigenspace_zero_mulVecLin_iff _ m v).mp hv
    let S : Finset Idx := Finset.univ.filter fun p : Idx ↦ m ≤ p.2.1
    let shift : S → Idx := fun p ↦ ⟨p.1.1, ⟨p.1.2.1 - m, by omega⟩⟩
    have hshift_inj : Function.Injective shift := by
      rintro ⟨⟨ℓ₁, q₁⟩, h₁⟩ ⟨⟨ℓ₂, q₂⟩, h₂⟩ hEq
      have hm₁ : m ≤ q₁.1 := (Finset.mem_filter.mp h₁).2
      have hm₂ : m ≤ q₂.1 := (Finset.mem_filter.mp h₂).2
      have hℓ : ℓ₁ = ℓ₂ := congrArg Sigma.fst hEq; subst hℓ
      have hq : q₁.1 - m = q₂.1 - m := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp hEq).2)
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (show q₁.1 = q₂.1 by omega))))
    have hsumS : ∑ p : S,
        c p.1 • genRightEigVec n t (by omega) b (shift p).1 (shift p).2.1 = 0 := by
      rw [Finset.sum_coe_sort S (fun p ↦ c p • genRightEigVec n t (by omega) b p.1 (p.2.1 - m)),
        ← hkill, hv_exp, Matrix.mulVec_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Matrix.mulVec_smul]
      split_ifs with hm
      · rw [dynMat_pow_mulVec_genRightEigVec (by omega) b δ p.1 p.2.2 hm]
      · rw [show dynMat n t b δ ^ m = dynMat n t b δ ^ (m - (p.2.1 + 1)) *
            dynMat n t b δ ^ (p.2.1 + 1) by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          ← Matrix.mulVec_mulVec, dynMat_pow_mulVec_genRightEigVec_eq_zero (by omega) b δ p.1 p.2.2,
          Matrix.mulVec_zero, smul_zero]
    have hcoeff_zero : ∀ p : Idx, m ≤ p.2.1 → c p = 0 := fun p hm ↦
      Fintype.linearIndependent_iff.mp ((linearIndependent_genRightEigVec hn ht b).comp shift
        hshift_inj) (fun q ↦ c q.1) hsumS ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hm⟩⟩
    rw [hv_exp]; refine Submodule.sum_mem _ fun p _ ↦ ?_
    by_cases hlt : p.2.1 < m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, hlt⟩, rfl⟩)
    · rw [hcoeff_zero p (Nat.le_of_not_lt hlt), zero_smul]; exact Submodule.zero_mem _
  · rintro _ ⟨⟨p, hlt⟩, rfl⟩
    exact (Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0).monotone
      (show ((p.2.1 + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) by exact_mod_cast Nat.succ_le_of_lt hlt)
      (genRightEigVec_mem_genEigenspace (by omega) b δ p.1 p.2.2)

/-- Exact dimension of the $m$-th generalized $0$-eigenspace when the maximal generalized
$0$-eigenspace has dimension $a_0(t)$. -/
theorem finrank_genEigenspace_zero_eq (m : ℕ)
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) :
    Module.finrank ℂ (Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0 m) =
      ∑ ℓ : Fin t, min m (jordanBlockSize n t ℓ) := by
  classical
  rw [genEigenspace_zero_eq_span_lt hn ht b δ m hdim]
  let e : {p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) // p.2.1 < m} ≃
      (Σ ℓ : Fin t, Fin (min m (jordanBlockSize n t ℓ))) :=
    ⟨fun ⟨⟨ℓ, q⟩, hq⟩ ↦ ⟨ℓ, ⟨q.1, lt_min hq q.2⟩⟩, fun ⟨ℓ, k⟩ ↦ ⟨⟨ℓ,
      ⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩⟩, lt_of_lt_of_le k.2 (min_le_left _ _)⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  trans Fintype.card {p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) // p.2.1 < m}
  · exact finrank_span_eq_card ((linearIndependent_genRightEigVec hn ht b).comp
      (Subtype.val : {p : (Σ ℓ : Fin t, Fin (jordanBlockSize n t ℓ)) // p.2.1 < m} → _)
      Subtype.val_injective)
  · rw [Fintype.card_congr e, Fintype.card_sigma]; simp_rw [Fintype.card_fin]

/-- Exact dimension of $\ker(S^{(b)}(t, \delta J)^m)$ via `LinearMap.ker`. -/
theorem finrank_ker_dynMat_pow_eq (m : ℕ)
    (hdim : Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) =
      a0Formula n t) :
    Module.finrank ℂ (LinearMap.ker (dynMat n t b δ ^ m).mulVecLin) =
      ∑ ℓ : Fin t, min m (jordanBlockSize n t ℓ) := by
  have hker : LinearMap.ker (dynMat n t b δ ^ m).mulVecLin =
      Module.End.genEigenspace (dynMat n t b δ).mulVecLin 0 m := by
    ext v; rw [mem_genEigenspace_zero_mulVecLin_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [hker]; exact finrank_genEigenspace_zero_eq hn ht b δ m hdim

end JordanStructure

/-! ### Explicit $n = 6, t = 2$ Generalized Biorthonormal Eigenbasis -/

/-- Explicit right-eigenvector $\mathbf{v}_0^{(1, 1)}(2)$ for $n = 6, t = 2$. -/
def ex6Right11 : Fin 6 → ℂ := ![1, -1, 0, 0, 0, 0]

/-- Explicit right-eigenvector $\mathbf{v}_0^{(2, 1)}(2)$ for $n = 6, t = 2$. -/
def ex6Right21 : Fin 6 → ℂ := ![1, 0, -1, 0, 0, 0]

/-- Explicit generalized right-eigenvector $\mathbf{v}_0^{(1, 2)}(2)$ for $n = 6, t = 2$. -/
def ex6Right12 (b : ℂ) : Fin 6 → ℂ := ![-b, 0, 0, 1 + b, -1, 0]

/-- Explicit generalized right-eigenvector $\mathbf{v}_0^{(2, 2)}(2)$ for $n = 6, t = 2$. -/
def ex6Right22 (b : ℂ) : Fin 6 → ℂ := ![-b + b ^ 2, 0, 0, 1 - b ^ 2, b, -1]

/-- Ordered family of the four generalized right-eigenvectors for $n = 6, t = 2$. -/
def ex6RightVec (b : ℂ) : Fin 4 → (Fin 6 → ℂ)
  | ⟨0, _⟩ => ex6Right11 | ⟨1, _⟩ => ex6Right12 b | ⟨2, _⟩ => ex6Right21 | ⟨3, _⟩ => ex6Right22 b

/-- Generalized left-eigenvector $\mathbf{w}_0^{(1, 1)}(2)$ for $n = 6, t = 2$. -/
noncomputable def ex6Left11 (b : ℂ) : Fin 6 → ℂ :=
  star ![(1 + b) / (3 + 2 * b), -(2 + b) / (3 + 2 * b), (1 + b) / (3 + 2 * b),
    b * (1 + 2 * b) / (3 + 2 * b) ^ 2, -(2 * b * (1 + b)) / (3 + 2 * b) ^ 2,
    -(2 * b * (1 + b)) / (3 + 2 * b) ^ 2]

/-- Left-eigenvector $\mathbf{w}_0^{(1, 2)}(2)$ for $n = 6, t = 2$. -/
noncomputable def ex6Left12 (b : ℂ) : Fin 6 → ℂ :=
  star ![0, 0, 0, (1 + b) / (3 + 2 * b), -(2 - b ^ 2) / (3 + 2 * b),
    (1 - b - b ^ 2) / (3 + 2 * b)]

/-- Generalized left-eigenvector $\mathbf{w}_0^{(2, 1)}(2)$ for $n = 6, t = 2$. -/
noncomputable def ex6Left21 (b : ℂ) : Fin 6 → ℂ :=
  star ![1 / (3 + 2 * b), 1 / (3 + 2 * b), -(2 * (1 + b)) / (3 + 2 * b),
    4 * b / (3 + 2 * b) ^ 2, b * (1 + 2 * b) / (3 + 2 * b) ^ 2, b * (1 + 2 * b) / (3 + 2 * b) ^ 2]

/-- Left-eigenvector $\mathbf{w}_0^{(2, 2)}(2)$ for $n = 6, t = 2$. -/
noncomputable def ex6Left22 (b : ℂ) : Fin 6 → ℂ :=
  star ![0, 0, 0, 1 / (3 + 2 * b), (1 + b) / (3 + 2 * b), -(2 + b) / (3 + 2 * b)]

/-- Ordered family of the four generalized left-eigenvectors for $n = 6, t = 2$. -/
noncomputable def ex6LeftVec (b : ℂ) : Fin 4 → (Fin 6 → ℂ)
  | ⟨0, _⟩ => ex6Left11 b | ⟨1, _⟩ => ex6Left12 b | ⟨2, _⟩ => ex6Left21 b | ⟨3, _⟩ => ex6Left22 b

/-- Inductive base vectors at $n = 6, t = 2$ match `ex6Right11` and `ex6Right21`. -/
theorem genRightEigVec_ex6_base (b : ℂ) :
    genRightEigVec 6 2 (by omega) b ⟨0, by omega⟩ 0 = ex6Right11 ∧
      genRightEigVec 6 2 (by omega) b ⟨1, by omega⟩ 0 = ex6Right21 := by
  constructor <;>
    (ext i; fin_cases i <;> simp [genRightEigVec, rightEigVecBase_apply, ex6Right11, ex6Right21])

/-- Inductive generalized right-eigenvector $\mathbf{v}_0^{(1, 2)}(2)$ at $n = 6, t = 2$. -/
theorem genRightEigVec_ex6_12 (b : ℂ) :
    genRightEigVec 6 2 (by omega) b ⟨0, by omega⟩ 1 = ex6Right12 b := by
  ext i; fin_cases i <;> simp [genRightEigVec, jordanStep_def, Matrix.mulVec, Matrix.mul_apply,
    dotProduct, Fin.sum_univ_six, downShift_apply, Matrix.superdiagonalShiftInv_apply,
    rightEigVecBase_apply, vecSum_def, ex6Right12]

/-- Inductive generalized right-eigenvector $\mathbf{v}_0^{(2, 2)}(2)$ at $n = 6, t = 2$. -/
theorem genRightEigVec_ex6_22 (b : ℂ) :
    genRightEigVec 6 2 (by omega) b ⟨1, by omega⟩ 1 = ex6Right22 b := by
  ext i; fin_cases i <;> simp [genRightEigVec, jordanStep_def, Matrix.mulVec, Matrix.mul_apply,
    dotProduct, Fin.sum_univ_six, downShift_apply, Matrix.superdiagonalShiftInv_apply,
    rightEigVecBase_apply, vecSum_def, ex6Right22] <;> ring

/-- Every left-eigenvector conjugate in the $n = 6, t = 2$ example has zero coordinate sum. -/
theorem vecSum_star_ex6LeftVec {b : ℂ} (hb : 3 + 2 * b ≠ 0) (a : Fin 4) :
    vecSum (star (ex6LeftVec b a)) = 0 := by
  fin_cases a <;> simp only [ex6LeftVec, ex6Left11, ex6Left12, ex6Left21, ex6Left22, vecSum_def,
    Fin.sum_univ_six, Pi.star_apply, star_star, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> field

private lemma vecMul_dynMat_ex6 (b δ : ℂ) (w : Fin 6 → ℂ) (hsum : vecSum w = 0) :
    w ᵥ* dynMat 6 2 b δ = ![0, 0, 0, w 0, w 1 + b * w 0, w 2 + b * w 1] := by
  rw [dynMat_eq_nilpotentToeplitz_add, Matrix.vecMul_add, Matrix.vecMul_smul, vecMul_allOnesMat,
    hsum, zero_smul, smul_zero, add_zero]
  ext j; fin_cases j <;> simp [nilpotentToeplitz_def, Matrix.vecMul, dotProduct, Fin.sum_univ_six,
    shiftMat_pow_apply] <;> ring

/-- Left Jordan chain for the explicit $n = 6, t = 2$ generalized left-eigenvectors. -/
theorem ex6_leftJordanChain {b : ℂ} (hb : 3 + 2 * b ≠ 0) (δ : ℂ) :
    star (ex6Left12 b) ᵥ* dynMat 6 2 b δ = 0 ∧ star (ex6Left22 b) ᵥ* dynMat 6 2 b δ = 0 ∧
      star (ex6Left11 b) ᵥ* dynMat 6 2 b δ = star (ex6Left12 b) ∧
      star (ex6Left21 b) ᵥ* dynMat 6 2 b δ = star (ex6Left22 b) := by
  have hb' : 3 + b * 2 ≠ 0 := by simpa [mul_comm] using hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vecMul_dynMat_ex6 b δ _ (show vecSum (star (ex6Left12 b)) = 0 from
      vecSum_star_ex6LeftVec hb 1)]
    ext j; fin_cases j <;> simp [ex6Left12, Pi.star_apply]
  · rw [vecMul_dynMat_ex6 b δ _ (show vecSum (star (ex6Left22 b)) = 0 from
      vecSum_star_ex6LeftVec hb 3)]
    ext j; fin_cases j <;> simp [ex6Left22, Pi.star_apply]
  · rw [vecMul_dynMat_ex6 b δ _ (show vecSum (star (ex6Left11 b)) = 0 from
      vecSum_star_ex6LeftVec hb 0)]
    ext j; fin_cases j <;> simp [ex6Left11, ex6Left12, Pi.star_apply] <;> field
  · rw [vecMul_dynMat_ex6 b δ _ (show vecSum (star (ex6Left21 b)) = 0 from
      vecSum_star_ex6LeftVec hb 2)]
    ext j; fin_cases j <;> simp [ex6Left21, ex6Left22, Pi.star_apply] <;> field

/-- Exact $4 \times 4$ biorthonormality $\langle \mathbf{w}_a, \mathbf{v}_c \rangle = \delta_{a, c}$
for the $n = 6, t = 2$ generalized eigenbases whenever $3 + 2b \ne 0$. -/
theorem ex6_biorthonormal {b : ℂ} (hb : 3 + 2 * b ≠ 0) (a c : Fin 4) :
    dotProduct (star (ex6LeftVec b a)) (ex6RightVec b c) = if a = c then 1 else 0 := by
  have hb' : 3 + b * 2 ≠ 0 := by simpa [mul_comm] using hb
  fin_cases a <;> fin_cases c <;> simp only [ex6LeftVec, ex6RightVec, ex6Left11, ex6Left12,
    ex6Left21, ex6Left22, ex6Right11, ex6Right12, ex6Right21, ex6Right22, dotProduct,
    Fin.sum_univ_six, Pi.star_apply, star_star, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte] <;> field

/-! ### Counterexample at Exceptional $b$ where $c_0(n, t, b) = 0$ -/

/-- Explicit length-3 generalized eigenvector witness $(-7, 0, 5, 1)^{\mathsf{T}}$ at
$n = 4, t = 1, b = -2, \delta = 1$. -/
def counterexamplePropK0Vec : Fin 4 → ℂ := ![-7, 0, 5, 1]

private lemma dynMat_4_1_neg2_1_mulVec (v : Fin 4 → ℂ) :
    dynMat 4 1 (-2) 1 *ᵥ v = ![v 2 - 2 * v 3 + vecSum v, v 3 + vecSum v, vecSum v, vecSum v] := by
  ext i; fin_cases i <;> simp [dynMat_mulVec, nilpotentToeplitz_def, Matrix.add_mulVec,
    Matrix.neg_mulVec, Matrix.smul_mulVec, shiftMat_pow_mulVec_apply]; ring

/-- At $n = 4, t = 1, b = -2, \delta = 1$, `counterexamplePropK0Vec` gives a length-3 chain. -/
theorem counterexample_prop_k0_chain :
    (dynMat 4 1 (-2) 1 ^ 2) *ᵥ counterexamplePropK0Vec =
        rightEigVecBase 4 1 (by omega) ⟨0, by omega⟩ ∧
      (dynMat 4 1 (-2) 1 ^ 3) *ᵥ counterexamplePropK0Vec = 0 := by
  have h1 : dynMat 4 1 (-2) 1 *ᵥ counterexamplePropK0Vec = ![2, 0, -1, -1] := by
    rw [dynMat_4_1_neg2_1_mulVec]; ext i; fin_cases i <;>
      simp [counterexamplePropK0Vec, vecSum_def, Fin.sum_univ_four] <;> norm_num
  have h2' : dynMat 4 1 (-2) 1 *ᵥ (![2, 0, -1, -1] : Fin 4 → ℂ) =
      rightEigVecBase 4 1 (by omega) ⟨0, by omega⟩ := by
    rw [dynMat_4_1_neg2_1_mulVec]; ext i; fin_cases i <;>
      simp [rightEigVecBase_apply, vecSum_def, Fin.sum_univ_four] <;> norm_num
  have h2 : (dynMat 4 1 (-2) 1 ^ 2) *ᵥ counterexamplePropK0Vec =
      rightEigVecBase 4 1 (by omega) ⟨0, by omega⟩ := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h1, h2']
  exact ⟨h2, by rw [pow_succ', ← Matrix.mulVec_mulVec, h2, dynMat_mulVec_rightEigVecBase]⟩

/-- Counterexample at $n = 4, t = 1, b = -2, \delta = 1$: $k_0(1) = 2$, yet the generalized
$0$-eigenspace strictly grows from step $2$ to step $3$ and has true stabilization index $3$. -/
theorem counterexample_prop_k0_exceptional_b :
    jordanIndex 4 1 = 2 ∧
      Module.End.genEigenspace (dynMat 4 1 (-2) 1).mulVecLin 0 2 <
        Module.End.genEigenspace (dynMat 4 1 (-2) 1).mulVecLin 0 3 ∧
      Module.End.maxGenEigenspaceIndex (dynMat 4 1 (-2) 1).mulVecLin 0 = 3 := by
  set M := dynMat 4 1 (-2) 1
  have hk0 : jordanIndex 4 1 = 2 := by simp [jordanIndex_def, xi_def]
  have hlt23 : Module.End.genEigenspace M.mulVecLin 0 2 <
      Module.End.genEigenspace M.mulVecLin 0 3 := by
    refine lt_of_le_of_ne ((Module.End.genEigenspace M.mulVecLin 0).monotone (by norm_num))
      fun hEq ↦ ?_
    have hmem2 : counterexamplePropK0Vec ∈ Module.End.genEigenspace M.mulVecLin 0 ((2 : ℕ) : ℕ∞) :=
      hEq ▸ ((mem_genEigenspace_zero_mulVecLin_iff M 3 _).mpr counterexample_prop_k0_chain.2)
    rw [mem_genEigenspace_zero_mulVecLin_iff, counterexample_prop_k0_chain.1] at hmem2
    exact rightEigVecBase_ne_zero (by omega) ⟨0, by omega⟩ hmem2
  have hstab : Module.End.genEigenspace M.mulVecLin 0 ((3 + 1 : ℕ) : ℕ∞) =
      Module.End.genEigenspace M.mulVecLin 0 ((3 : ℕ) : ℕ∞) := by
    have hpow4 : ∀ v : Fin 4 → ℂ, (M ^ 4) *ᵥ v = (4 : ℂ) • ((M ^ 3) *ᵥ v) := fun v ↦ by
      rw [pow_succ' M 3, show M ^ 3 = M * (M * M) by rw [pow_succ', pow_two],
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [M, dynMat_4_1_neg2_1_mulVec]
      ext i; fin_cases i <;> simp [vecSum_def, Fin.sum_univ_four] <;> ring
    ext v; rw [mem_genEigenspace_zero_mulVecLin_iff, mem_genEigenspace_zero_mulVecLin_iff, hpow4 v]
    simp
  have hmax3 : Module.End.maxGenEigenspace M.mulVecLin 0 =
      Module.End.genEigenspace M.mulVecLin 0 3 :=
    Module.End.maxGenEigenspace_eq_of_genEigenspace_succ_eq hstab
  have hidx3 : Module.End.maxGenEigenspaceIndex M.mulVecLin 0 = 3 := by
    have hle : Module.End.maxGenEigenspaceIndex M.mulVecLin 0 ≤ 3 := by
      rw [Module.End.maxGenEigenspaceIndex, Module.End.maxUnifEigenspaceIndex_le_iff]
      exact hmax3.symm
    refine le_antisymm hle ?_; by_contra hlt; push Not at hlt
    exact not_le_of_gt hlt23 (by
      rw [← hmax3, Module.End.maxGenEigenspace_eq]
      exact (Module.End.genEigenspace M.mulVecLin 0).monotone
        (by exact_mod_cast Nat.lt_succ_iff.mp hlt))
  exact ⟨hk0, hlt23, hidx3⟩

end Papers.arxiv_2411_06472
