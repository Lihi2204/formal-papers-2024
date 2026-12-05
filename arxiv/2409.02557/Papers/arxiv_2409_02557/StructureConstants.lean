module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Abramov, "Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity",
arXiv:2409.02557, https://arxiv.org/abs/2409.02557. Original paper copyright (c) 2024 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2409_02557.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Structure Constants, Covariant 3-Tensors, SO(3) Action, and the 2D Algebra $\mathcal{L}_2$

Formalization of Section 3 (lines 454–506) of Viktor Abramov, *Ternary Associativity and
Ternary Lie Algebra at Cube Root of Unity* (`arXiv:2409.02557`,
`main.tex`).

## Main declarations

* `structureConst`, `conjStructureConst`, `conjStructureConst_eq_swap`,
  `structureConst_omega_symm`, `conjStructureConst_omega_symm`: structure constants $C^m_{ikl}$
  and conjugate structure constants $\tilde{C}^m_{ikl}$ with cyclic $\omega$-symmetries
  (`\label{structure constants}`, `\label{structure constants omega-symmetry}`).
* `CovariantTensor3`, `covariantTensor3Subspace`, `omegaEigTensor3Subspace`,
  `conjOmegaEigTensor3Subspace`, `isCompl_omegaEigTensor3_conjOmegaEigTensor3`: covariant
  3-tensors satisfying $T_{ijk} + T_{jki} + T_{kij} = 0$ and the direct-sum decomposition
  $\mathfrak{T}^3 = \mathfrak{T}^3_\omega \oplus \mathfrak{T}^3_{\overline{\omega}}$
  (`\label{tensors 1,3}`, `\label{decomposition}`).
* `so3Tensor3Action`, `so3Tensor3Lin`, `IsTracelessTensor3`, `tracelessOmegaEigTensor3Subspace`,
  `finrank_tracelessOmegaEigTensor3_eq_five`: linear action of $\mathrm{SO}(3)$ on
  $\mathfrak{T}^3(\mathbb{C}^3)$, invariance of the $\omega$- and $\overline{\omega}$-eigenspaces
  and traceless subspaces, and the 5-dimensionality of traceless $\omega$-eigenspace tensors
  (`\label{representation}`).
* `structureConst_basicIdentity`: 20-term quadratic identity satisfied by structure constants
  (`\label{identity for structure constants}`).
* `dim2_omegaSymm_implies_basicIdentity`, `L2Bracket`, `isTernaryOmegaLieAlgebra_L2`,
  `TernaryOmegaLieIso`, `nonempty_ternaryOmegaLieIso_L2`,
  `nonempty_ternaryOmegaLieIso_L2_of_antiDiag`, `L2DegBracket`,
  `exists_nontrivial_dim2_not_iso_L2`: automatic basic identity in dimension 2, construction of
  $\mathcal{L}_2$, sharp isomorphism criterion onto $\mathcal{L}_2$, and non-trivial rank-1
  2-dimensional counterexample not isomorphic to $\mathcal{L}_2$.
-/

@[expose] public section

namespace Papers.arxiv_2409_02557

open Complex Matrix

/-! ### 1. Structure Constants and Cyclic $\omega$-Symmetry -/

section StructureConstants

variable {n : ℕ} {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- Structure constants $C^m_{ikl}$ of a ternary bracket with respect to a basis `b`, defined by
`[b i, b k, b l] = ∑ m, structureConst b m i k l • b m` (`\label{structure constants}`). -/
noncomputable def structureConst (b : Module.Basis (Fin n) ℂ L) [TernaryBracket L]
    (m i k l : Fin n) : ℂ :=
  b.repr (bracket (b i) (b k) (b l)) m

/-- Conjugate structure constants $\tilde{C}^m_{ikl}$ defined by
`[b i, b k, b l]^* = [b l, b k, b i] = ∑ m, conjStructureConst b m i k l • b m`. -/
noncomputable def conjStructureConst (b : Module.Basis (Fin n) ℂ L) [TernaryBracket L]
    (m i k l : Fin n) : ℂ :=
  b.repr (bracket (b l) (b k) (b i)) m

theorem structureConst_def (b : Module.Basis (Fin n) ℂ L) [TernaryBracket L]
    (m i k l : Fin n) :
    structureConst b m i k l = b.repr (bracket (b i) (b k) (b l)) m := rfl

theorem conjStructureConst_def (b : Module.Basis (Fin n) ℂ L) [TernaryBracket L]
    (m i k l : Fin n) :
    conjStructureConst b m i k l = b.repr (bracket (b l) (b k) (b i)) m := rfl

/-- $\tilde{C}^m_{ikl} = C^m_{lki}$. -/
@[simp]
theorem conjStructureConst_eq_swap (b : Module.Basis (Fin n) ℂ L) [TernaryBracket L]
    (m i k l : Fin n) :
    conjStructureConst b m i k l = structureConst b m l k i := rfl

/-- Basis expansion `[b i, b k, b l] = ∑ m, structureConst b m i k l • b m`. -/
theorem bracket_eq_sum_structureConst (b : Module.Basis (Fin n) ℂ L) [TernaryBracket L]
    (i k l : Fin n) :
    bracket (b i) (b k) (b l) = ∑ m : Fin n, structureConst b m i k l • b m := by
  symm
  exact b.sum_repr (bracket (b i) (b k) (b l))

/-- Conjugate basis expansion `[b l, b k, b i] = ∑ m, conjStructureConst b m i k l • b m`. -/
theorem bracket_conj_eq_sum_conjStructureConst (b : Module.Basis (Fin n) ℂ L) [TernaryBracket L]
    (i k l : Fin n) :
    bracket (b l) (b k) (b i) = ∑ m : Fin n, conjStructureConst b m i k l • b m :=
  bracket_eq_sum_structureConst b l k i

/-- Cyclic $\omega$-symmetry of structure constants (`\label{structure constants omega-symmetry}`):
$C^m_{ikl} = \omega C^m_{kli} = \overline{\omega} C^m_{lik}$. -/
theorem structureConst_omega_symm {ω : ℂ} (hω : IsPrimitiveRoot ω 3) [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin n) ℂ L) (m i k l : Fin n) :
    structureConst b m i k l = ω * structureConst b m k l i ∧
      structureConst b m i k l = starRingEnd ℂ ω * structureConst b m l i k := by
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun v ↦ b.repr v m)
      (IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) (b i) (b k) (b l))
    simpa [structureConst_def, map_smul, Finsupp.smul_apply, smul_eq_mul] using h
  · have h := congrArg (fun v ↦ b.repr v m)
      (bracket_omega_symm_right (L := L) hω (b i) (b k) (b l))
    simpa [structureConst_def, map_smul, Finsupp.smul_apply, smul_eq_mul] using h

/-- Cyclic $\omega$-symmetry of conjugate structure constants:
$\tilde{C}^m_{ikl} = \overline{\omega} \tilde{C}^m_{kli} = \omega \tilde{C}^m_{lik}$. -/
theorem conjStructureConst_omega_symm {ω : ℂ} (hω : IsPrimitiveRoot ω 3) [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin n) ℂ L) (m i k l : Fin n) :
    conjStructureConst b m i k l = starRingEnd ℂ ω * conjStructureConst b m k l i ∧
      conjStructureConst b m i k l = ω * conjStructureConst b m l i k := by
  have h := structureConst_omega_symm hω b m l k i
  exact ⟨h.2, h.1⟩

end StructureConstants

/-! ### 2. Covariant 3-Tensor Subspaces and Direct-Sum Decomposition -/

/-- Complex covariant tensors of order 3 on an `n`-dimensional space. -/
abbrev CovariantTensor3 (n : ℕ) := Fin n → Fin n → Fin n → ℂ

/-- Subspace $\mathfrak{T}^3$ of covariant 3-tensors satisfying
$T_{ijk} + T_{jki} + T_{kij} = 0$ (`\label{tensors 1,3}`). -/
def covariantTensor3Subspace (n : ℕ) : Submodule ℂ (CovariantTensor3 n) where
  carrier := {T | ∀ i j k, T i j k + T j k i + T k i j = 0}
  add_mem' {S T} hS hT i j k := by
    simp only [Pi.add_apply]
    linear_combination hS i j k + hT i j k
  zero_mem' i j k := by simp
  smul_mem' c {T} hT i j k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hT i j k

/-- Subspace $\mathfrak{T}^3_\omega$ of covariant 3-tensors satisfying
$T_{ijk} = \omega T_{jki}$. -/
def omegaEigTensor3Subspace (ω : ℂ) (n : ℕ) : Submodule ℂ (CovariantTensor3 n) where
  carrier := {T | ∀ i j k, T i j k = ω * T j k i}
  add_mem' {S T} hS hT i j k := by
    simp only [Pi.add_apply]
    linear_combination hS i j k + hT i j k
  zero_mem' i j k := by simp
  smul_mem' c {T} hT i j k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hT i j k

/-- Subspace $\mathfrak{T}^3_{\overline{\omega}}$ of covariant 3-tensors satisfying
$T_{ijk} = \overline{\omega} T_{jki}$. -/
def conjOmegaEigTensor3Subspace (ω : ℂ) (n : ℕ) : Submodule ℂ (CovariantTensor3 n) :=
  omegaEigTensor3Subspace (starRingEnd ℂ ω) n

@[simp]
theorem mem_covariantTensor3Subspace_iff {n : ℕ} {T : CovariantTensor3 n} :
    T ∈ covariantTensor3Subspace n ↔ ∀ i j k, T i j k + T j k i + T k i j = 0 :=
  Iff.rfl

@[simp]
theorem mem_omegaEigTensor3Subspace_iff {ω : ℂ} {n : ℕ} {T : CovariantTensor3 n} :
    T ∈ omegaEigTensor3Subspace ω n ↔ ∀ i j k, T i j k = ω * T j k i :=
  Iff.rfl

@[simp]
theorem mem_conjOmegaEigTensor3Subspace_iff {ω : ℂ} {n : ℕ} {T : CovariantTensor3 n} :
    T ∈ conjOmegaEigTensor3Subspace ω n ↔ ∀ i j k, T i j k = starRingEnd ℂ ω * T j k i :=
  Iff.rfl

/-- Every $\omega$-eigenspace 3-tensor satisfies $T_{ijk} + T_{jki} + T_{kij} = 0$. -/
theorem omegaEigTensor3Subspace_le {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    omegaEigTensor3Subspace ω n ≤ covariantTensor3Subspace n := by
  intro T hT i j k
  have h1 := hT i j k
  have h2 := hT j k i
  have hsum : (ω ^ 2 + ω + 1) * T k i j = 0 := by
    rw [cubeRoot_sq_add_add_one hω, zero_mul]
  linear_combination h1 + (ω + 1) * h2 + hsum

/-- Every $\overline{\omega}$-eigenspace 3-tensor satisfies $T_{ijk} + T_{jki} + T_{kij} = 0$. -/
theorem conjOmegaEigTensor3Subspace_le {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    conjOmegaEigTensor3Subspace ω n ≤ covariantTensor3Subspace n :=
  omegaEigTensor3Subspace_le (isPrimitiveRoot_conj_of_three hω) n

/-- For each superscript `m`, `structureConst b m` lies in $\mathfrak{T}^3_\omega$. -/
theorem structureConst_mem_omegaEigTensor3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {n : ℕ} {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin n) ℂ L) (m : Fin n) :
    structureConst b m ∈ omegaEigTensor3Subspace ω n :=
  fun i j k ↦ (structureConst_omega_symm hω b m i j k).1

/-- For each superscript `m`, `structureConst b m` lies in $\mathfrak{T}^3$. -/
theorem structureConst_mem_covariantTensor3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {n : ℕ} {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin n) ℂ L) (m : Fin n) :
    structureConst b m ∈ covariantTensor3Subspace n :=
  omegaEigTensor3Subspace_le hω n (structureConst_mem_omegaEigTensor3 hω b m)

/-- For each superscript `m`, `conjStructureConst b m` lies in
$\mathfrak{T}^3_{\overline{\omega}}$. -/
theorem conjStructureConst_mem_conjOmegaEigTensor3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {n : ℕ} {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin n) ℂ L) (m : Fin n) :
    conjStructureConst b m ∈ conjOmegaEigTensor3Subspace ω n :=
  fun i j k ↦ (conjStructureConst_omega_symm hω b m i j k).1

/-- For each superscript `m`, `conjStructureConst b m` lies in $\mathfrak{T}^3$. -/
theorem conjStructureConst_mem_covariantTensor3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {n : ℕ} {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin n) ℂ L) (m : Fin n) :
    conjStructureConst b m ∈ covariantTensor3Subspace n :=
  conjOmegaEigTensor3Subspace_le hω n (conjStructureConst_mem_conjOmegaEigTensor3 hω b m)

/-- $\mathfrak{T}^3_\omega$ and $\mathfrak{T}^3_{\overline{\omega}}$ have trivial intersection. -/
theorem disjoint_omegaEigTensor3_conjOmegaEigTensor3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    Disjoint (omegaEigTensor3Subspace ω n) (conjOmegaEigTensor3Subspace ω n) := by
  rw [Submodule.disjoint_def]
  intro T hT1 hT2
  ext i j k
  have h1 := hT1 i j k
  have h2 := hT2 i j k
  have hdiff : (ω - starRingEnd ℂ ω) * T j k i = 0 := by
    rw [sub_mul, ← h1, ← h2, sub_self]
  have hne : ω - starRingEnd ℂ ω ≠ 0 := by
    intro heq
    have hsq : ω ^ 2 = ω := by
      rw [← cubeRoot_conj_eq_sq hω]
      linear_combination -heq
    have hmul : ω * (ω - 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hmul with rfl | h1'
    · exact hω.ne_zero (by decide) rfl
    · exact cubeRoot_ne_one hω (sub_eq_zero.mp h1')
  have hzero : T j k i = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
  rw [h1, hzero, mul_zero]
  rfl

/-- $\mathfrak{T}^3_\omega + \mathfrak{T}^3_{\overline{\omega}} = \mathfrak{T}^3$. -/
theorem sup_omegaEigTensor3_conjOmegaEigTensor3_eq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    omegaEigTensor3Subspace ω n ⊔ conjOmegaEigTensor3Subspace ω n = covariantTensor3Subspace n := by
  apply le_antisymm
  · exact sup_le (omegaEigTensor3Subspace_le hω n) (conjOmegaEigTensor3Subspace_le hω n)
  · intro T hT
    let T1 : CovariantTensor3 n :=
      fun i j k ↦ (1 / 3 : ℂ) * (T i j k + ω * T j k i + starRingEnd ℂ ω * T k i j)
    let T2 : CovariantTensor3 n :=
      fun i j k ↦ (1 / 3 : ℂ) * (T i j k + starRingEnd ℂ ω * T j k i + ω * T k i j)
    have h3 : ω ^ 3 = 1 := cubeRoot_pow_three hω
    have h4 : ω ^ 4 = ω := by
      calc
        ω ^ 4 = ω ^ 3 * ω := by ring
        _ = ω := by rw [h3, one_mul]
    have hT1 : T1 ∈ omegaEigTensor3Subspace ω n := by
      intro i j k
      dsimp only [T1]
      rw [cubeRoot_conj_eq_sq hω]
      ring_nf
      simp [h3]
    have hT2 : T2 ∈ conjOmegaEigTensor3Subspace ω n := by
      intro i j k
      dsimp only [T2]
      rw [cubeRoot_conj_eq_sq hω]
      ring_nf
      simp [h3, h4]
      ring
    have hsum : T1 + T2 = T := by
      ext i j k
      simp only [Pi.add_apply, T1, T2]
      have h1w : 1 + ω + starRingEnd ℂ ω = 0 := cubeRoot_one_add_add_conj hω
      have hcyc : T i j k + T j k i + T k i j = 0 := hT i j k
      calc
        (1 / 3 : ℂ) * (T i j k + ω * T j k i + starRingEnd ℂ ω * T k i j) +
            (1 / 3 : ℂ) * (T i j k + starRingEnd ℂ ω * T j k i + ω * T k i j)
          = (1 / 3 : ℂ) * (3 * T i j k - (T i j k + T j k i + T k i j) +
              (1 + ω + starRingEnd ℂ ω) * (T j k i + T k i j)) := by ring
        _ = (1 / 3 : ℂ) * (3 * T i j k - 0 + 0 * (T j k i + T k i j)) := by rw [hcyc, h1w]
        _ = T i j k := by ring
    rw [← hsum]
    exact Submodule.add_mem_sup hT1 hT2

/-- Direct-sum decomposition $\mathfrak{T}^3 = \mathfrak{T}^3_\omega \oplus
\mathfrak{T}^3_{\overline{\omega}}$ inside `covariantTensor3Subspace n`
(`\label{decomposition}`). -/
theorem isCompl_omegaEigTensor3_conjOmegaEigTensor3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    IsCompl
      (Submodule.comap (covariantTensor3Subspace n).subtype (omegaEigTensor3Subspace ω n))
      (Submodule.comap (covariantTensor3Subspace n).subtype (conjOmegaEigTensor3Subspace ω n)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro ⟨T, hT⟩ h1 h2
    ext1
    have hdisj := disjoint_omegaEigTensor3_conjOmegaEigTensor3 hω n
    rw [Submodule.disjoint_def] at hdisj
    exact hdisj T h1 h2
  · rw [codisjoint_iff, eq_top_iff]
    intro ⟨T, hT⟩ _
    have hmem : T ∈ omegaEigTensor3Subspace ω n ⊔ conjOmegaEigTensor3Subspace ω n := by
      rw [sup_omegaEigTensor3_conjOmegaEigTensor3_eq hω n]
      exact hT
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨T1, hT1, T2, hT2, rfl⟩
    have hT1' : T1 ∈ covariantTensor3Subspace n := omegaEigTensor3Subspace_le hω n hT1
    have hT2' : T2 ∈ covariantTensor3Subspace n := conjOmegaEigTensor3Subspace_le hω n hT2
    have heq : (⟨T1 + T2, hT⟩ : covariantTensor3Subspace n) = ⟨T1, hT1'⟩ + ⟨T2, hT2'⟩ := rfl
    rw [heq]
    exact Submodule.add_mem_sup hT1 hT2

/-! ### 3. $\mathrm{SO}(3)$ Representation on $\mathfrak{T}^3(\mathbb{C}^3)$ -/

/-- Linear action of $A \in \mathrm{SO}(3)$ on covariant 3-tensors in dimension 3:
`(A · T) p r s = ∑ i, ∑ j, ∑ k, A p i * A r j * A s k * T i j k` (`\label{representation}`). -/
def so3Tensor3Action (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : CovariantTensor3 3) :
    CovariantTensor3 3 :=
  fun p r s ↦
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (A.1 p i : ℂ) * (A.1 r j : ℂ) * (A.1 s k : ℂ) * T i j k

theorem so3Tensor3Action_def (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (T : CovariantTensor3 3) (p r s : Fin 3) :
    so3Tensor3Action A T p r s =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (A.1 p i : ℂ) * (A.1 r j : ℂ) * (A.1 s k : ℂ) * T i j k := rfl

/-- Identity element of $\mathrm{SO}(3)$ acts trivially on $\mathfrak{T}^3(\mathbb{C}^3)$. -/
theorem so3Tensor3Action_one (T : CovariantTensor3 3) :
    so3Tensor3Action 1 T = T := by
  ext p r s
  simp [so3Tensor3Action_def, Matrix.one_apply, apply_ite (fun x : ℝ ↦ (x : ℂ))]

/-- Multiplicativity `(A * B) · T = A · (B · T)` of the $\mathrm{SO}(3)$ action. -/
theorem so3Tensor3Action_mul (A B : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (T : CovariantTensor3 3) :
    so3Tensor3Action (A * B) T = so3Tensor3Action A (so3Tensor3Action B T) := by
  ext p r s
  simp only [so3Tensor3Action_def, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Additivity of `so3Tensor3Action A`. -/
theorem so3Tensor3Action_add (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S T : CovariantTensor3 3) :
    so3Tensor3Action A (S + T) = so3Tensor3Action A S + so3Tensor3Action A T := by
  ext p r s
  simp only [so3Tensor3Action_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `ℂ`-homogeneity of `so3Tensor3Action A`. -/
theorem so3Tensor3Action_smul (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℂ)
    (T : CovariantTensor3 3) :
    so3Tensor3Action A (c • T) = c • so3Tensor3Action A T := by
  ext p r s
  simp only [so3Tensor3Action_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- `so3Tensor3Action A` as a `ℂ`-linear endomorphism of `CovariantTensor3 3`. -/
def so3Tensor3Lin (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    CovariantTensor3 3 →ₗ[ℂ] CovariantTensor3 3 where
  toFun := so3Tensor3Action A
  map_add' := so3Tensor3Action_add A
  map_smul' := so3Tensor3Action_smul A

/-- Invariance of any cyclic-eigenvalue subspace `{T | ∀ i j k, T i j k = μ * T j k i}` under
`so3Tensor3Action A`. -/
theorem so3Tensor3Action_mem_omegaEigTensor3 (μ : ℂ)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : CovariantTensor3 3}
    (hT : T ∈ omegaEigTensor3Subspace μ 3) :
    so3Tensor3Action A T ∈ omegaEigTensor3Subspace μ 3 := by
  intro p r s
  simp only [so3Tensor3Action_def]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; arg 2; ext k
    rw [hT i j k]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Invariance of $\mathfrak{T}^3_{\overline{\omega}}$ under `so3Tensor3Action A`. -/
theorem so3Tensor3Action_mem_conjOmegaEigTensor3 (ω : ℂ)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : CovariantTensor3 3}
    (hT : T ∈ conjOmegaEigTensor3Subspace ω 3) :
    so3Tensor3Action A T ∈ conjOmegaEigTensor3Subspace ω 3 :=
  so3Tensor3Action_mem_omegaEigTensor3 (starRingEnd ℂ ω) A hT

/-- Invariance of $\mathfrak{T}^3$ under `so3Tensor3Action A`. -/
theorem so3Tensor3Action_mem_covariantTensor3
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : CovariantTensor3 3}
    (hT : T ∈ covariantTensor3Subspace 3) :
    so3Tensor3Action A T ∈ covariantTensor3Subspace 3 := by
  intro p r s
  simp only [so3Tensor3Action_def]
  have h1 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (A.1 r i : ℂ) * (A.1 s j : ℂ) * (A.1 p k : ℂ) * T i j k =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (A.1 p i : ℂ) * (A.1 r j : ℂ) * (A.1 s k : ℂ) * T j k i := by
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (A.1 s i : ℂ) * (A.1 p j : ℂ) * (A.1 r k : ℂ) * T i j k =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (A.1 p i : ℂ) * (A.1 r j : ℂ) * (A.1 s k : ℂ) * T k i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  have hijk : T i j k + T j k i + T k i j = 0 := hT i j k
  linear_combination ((A.1 p i : ℂ) * (A.1 r j : ℂ) * (A.1 s k : ℂ)) * hijk

/-- A covariant 3-tensor `T` is *traceless* if all three index contractions vanish:
`∑ i, T i i k = 0`, `∑ i, T i k i = 0`, and `∑ i, T k i i = 0`. -/
def IsTracelessTensor3 {n : ℕ} (T : CovariantTensor3 n) : Prop :=
  (∀ k : Fin n, ∑ i : Fin n, T i i k = 0) ∧
    (∀ k : Fin n, ∑ i : Fin n, T i k i = 0) ∧
    (∀ k : Fin n, ∑ i : Fin n, T k i i = 0)

theorem isTracelessTensor3_def {n : ℕ} (T : CovariantTensor3 n) :
    IsTracelessTensor3 T =
      ((∀ k : Fin n, ∑ i : Fin n, T i i k = 0) ∧
        (∀ k : Fin n, ∑ i : Fin n, T i k i = 0) ∧
        (∀ k : Fin n, ∑ i : Fin n, T k i i = 0)) := rfl

private lemma so3_col_dot (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    ∑ p : Fin 3, (A.1 p i : ℂ) * (A.1 p j : ℂ) = if i = j then 1 else 0 := by
  have horth : A.1ᵀ * A.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using A.prop.1.1
  have hentry : ∑ p : Fin 3, A.1 p i * A.1 p j = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun horth i) j
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hentry
  simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite (fun r : ℝ ↦ (r : ℂ))] using hcast

/-- The $\mathrm{SO}(3)$ action preserves tracelessness of covariant 3-tensors. -/
theorem so3Tensor3Action_isTraceless (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {T : CovariantTensor3 3} (hT : IsTracelessTensor3 T) :
    IsTracelessTensor3 (so3Tensor3Action A T) := by
  rcases hT with ⟨h1, h2, h3⟩
  refine ⟨fun s ↦ ?_, fun r ↦ ?_, fun p ↦ ?_⟩
  · simp only [so3Tensor3Action_def]
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (A.1 p i : ℂ) * (A.1 p j : ℂ) * (A.1 s k : ℂ) * T i j k
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (if i = j then (1 : ℂ) else 0) * ((A.1 s k : ℂ) * T i j k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfactor :
              (∑ p : Fin 3, (A.1 p i : ℂ) * (A.1 p j : ℂ) * (A.1 s k : ℂ) * T i j k) =
                (∑ p : Fin 3, (A.1 p i : ℂ) * (A.1 p j : ℂ)) * ((A.1 s k : ℂ) * T i j k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hfactor, so3_col_dot A i j]
      _ = 0 := by
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          simp only [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hrow : ∑ i : Fin 3, ∑ j : Fin 3,
              (if i = j then (A.1 s k : ℂ) * T i j k else 0) =
              (A.1 s k : ℂ) * ∑ i : Fin 3, T i i k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            fin_cases i <;> simp
          rw [hrow, h1 k, mul_zero]
  · simp only [so3Tensor3Action_def]
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (A.1 p i : ℂ) * (A.1 r j : ℂ) * (A.1 p k : ℂ) * T i j k
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (if i = k then (1 : ℂ) else 0) * ((A.1 r j : ℂ) * T i j k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfactor :
              (∑ p : Fin 3, (A.1 p i : ℂ) * (A.1 r j : ℂ) * (A.1 p k : ℂ) * T i j k) =
                (∑ p : Fin 3, (A.1 p i : ℂ) * (A.1 p k : ℂ)) * ((A.1 r j : ℂ) * T i j k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hfactor, so3_col_dot A i k]
      _ = 0 := by
          simp only [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hrow : ∑ i : Fin 3, ∑ k : Fin 3,
              (if i = k then (A.1 r j : ℂ) * T i j k else 0) =
              (A.1 r j : ℂ) * ∑ i : Fin 3, T i j i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            fin_cases i <;> simp
          rw [hrow, h2 j, mul_zero]
  · simp only [so3Tensor3Action_def]
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (A.1 p i : ℂ) * (A.1 q j : ℂ) * (A.1 q k : ℂ) * T i j k
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (if j = k then (1 : ℂ) else 0) * ((A.1 p i : ℂ) * T i j k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfactor :
              (∑ q : Fin 3, (A.1 p i : ℂ) * (A.1 q j : ℂ) * (A.1 q k : ℂ) * T i j k) =
                (∑ q : Fin 3, (A.1 q j : ℂ) * (A.1 q k : ℂ)) * ((A.1 p i : ℂ) * T i j k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          rw [hfactor, so3_col_dot A j k]
      _ = 0 := by
          simp only [ite_mul, one_mul, zero_mul]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hrow : ∑ j : Fin 3, ∑ k : Fin 3,
              (if j = k then (A.1 p i : ℂ) * T i j k else 0) =
              (A.1 p i : ℂ) * ∑ j : Fin 3, T i j j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            fin_cases j <;> simp
          rw [hrow, h3 i, mul_zero]

/-- Subspace of traceless covariant 3-tensors in $\mathfrak{T}^3_\omega(\mathbb{C}^3)$
(`\label{representation}`, line 490). -/
def tracelessOmegaEigTensor3Subspace (ω : ℂ) : Submodule ℂ (CovariantTensor3 3) where
  carrier := {T | T ∈ omegaEigTensor3Subspace ω 3 ∧ IsTracelessTensor3 T}
  add_mem' {S T} hS hT := by
    refine ⟨(omegaEigTensor3Subspace ω 3).add_mem hS.1 hT.1, ?_⟩
    rcases hS.2 with ⟨hS1, hS2, hS3⟩
    rcases hT.2 with ⟨hT1, hT2, hT3⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
      simp [Pi.add_apply, Finset.sum_add_distrib, hS1, hS2, hS3, hT1, hT2, hT3]
  zero_mem' := by
    refine ⟨(omegaEigTensor3Subspace ω 3).zero_mem, ?_⟩
    refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c {T} hT := by
    refine ⟨(omegaEigTensor3Subspace ω 3).smul_mem c hT.1, ?_⟩
    rcases hT.2 with ⟨hT1, hT2, hT3⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
      simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hT1, hT2, hT3]

theorem mem_tracelessOmegaEigTensor3Subspace_iff {ω : ℂ} {T : CovariantTensor3 3} :
    T ∈ tracelessOmegaEigTensor3Subspace ω ↔
      T ∈ omegaEigTensor3Subspace ω 3 ∧ IsTracelessTensor3 T :=
  Iff.rfl

/-- `tracelessOmegaEigTensor3Subspace ω` is an $\mathrm{SO}(3)$-invariant submodule. -/
theorem so3Tensor3Action_mem_tracelessOmegaEigTensor3 (ω : ℂ)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : CovariantTensor3 3}
    (hT : T ∈ tracelessOmegaEigTensor3Subspace ω) :
    so3Tensor3Action A T ∈ tracelessOmegaEigTensor3Subspace ω :=
  ⟨so3Tensor3Action_mem_omegaEigTensor3 ω A hT.1, so3Tensor3Action_isTraceless A hT.2⟩

/-- Explicit 5-parameter family of traceless $\omega$-eigenspace 3-tensors in $\mathbb{C}^3$. -/
def tracelessOmegaEigParam (ω : ℂ) (x : Fin 5 → ℂ) (i j k : Fin 3) : ℂ :=
  let a := x 0
  let b := x 1
  let c := x 2
  let u := x 3
  let v := x 4
  match i.val, j.val, k.val with
  | 0, 0, 0 => 0
  | 1, 1, 1 => 0
  | 2, 2, 2 => 0
  | 1, 1, 0 => a
  | 1, 0, 1 => ω ^ 2 * a
  | 0, 1, 1 => ω * a
  | 2, 2, 0 => -a
  | 2, 0, 2 => -(ω ^ 2 * a)
  | 0, 2, 2 => -(ω * a)
  | 0, 0, 1 => b
  | 0, 1, 0 => ω ^ 2 * b
  | 1, 0, 0 => ω * b
  | 2, 2, 1 => -b
  | 2, 1, 2 => -(ω ^ 2 * b)
  | 1, 2, 2 => -(ω * b)
  | 0, 0, 2 => c
  | 0, 2, 0 => ω ^ 2 * c
  | 2, 0, 0 => ω * c
  | 1, 1, 2 => -c
  | 1, 2, 1 => -(ω ^ 2 * c)
  | 2, 1, 1 => -(ω * c)
  | 0, 1, 2 => u
  | 1, 2, 0 => ω ^ 2 * u
  | 2, 0, 1 => ω * u
  | 0, 2, 1 => v
  | 2, 1, 0 => ω ^ 2 * v
  | 1, 0, 2 => ω * v
  | _, _, _ => 0

/-- Every tensor `tracelessOmegaEigParam ω x` lies in `tracelessOmegaEigTensor3Subspace ω`. -/
theorem tracelessOmegaEigParam_mem {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x : Fin 5 → ℂ) :
    tracelessOmegaEigParam ω x ∈ tracelessOmegaEigTensor3Subspace ω := by
  have h3 : ω ^ 3 = 1 := cubeRoot_pow_three hω
  refine ⟨fun i j k ↦ ?_, ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [tracelessOmegaEigParam] <;>
      ring_nf <;>
      simp only [h3, mul_one, one_mul]
  · fin_cases k <;> simp [Fin.sum_univ_three, tracelessOmegaEigParam]
  · fin_cases k <;> simp [Fin.sum_univ_three, tracelessOmegaEigParam]
  · fin_cases k <;> simp [Fin.sum_univ_three, tracelessOmegaEigParam]

/-- Additivity of `tracelessOmegaEigParam ω`. -/
theorem tracelessOmegaEigParam_add (ω : ℂ) (x y : Fin 5 → ℂ) :
    tracelessOmegaEigParam ω (x + y) =
      tracelessOmegaEigParam ω x + tracelessOmegaEigParam ω y := by
  ext i j k
  simp only [Pi.add_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [tracelessOmegaEigParam, Pi.add_apply] <;> ring

/-- `ℂ`-homogeneity of `tracelessOmegaEigParam ω`. -/
theorem tracelessOmegaEigParam_smul (ω r : ℂ) (x : Fin 5 → ℂ) :
    tracelessOmegaEigParam ω (r • x) = r • tracelessOmegaEigParam ω x := by
  ext i j k
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [tracelessOmegaEigParam, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Explicit `ℂ`-linear isomorphism `(Fin 5 → ℂ) ≃ₗ[ℂ] tracelessOmegaEigTensor3Subspace ω`
parameterizing traceless $\omega$-eigenspace 3-tensors by `(T 1 1 0, T 0 0 1, T 0 0 2, T 0 1 2,
T 0 2 1)`. -/
noncomputable def tracelessOmegaEigEquiv {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (Fin 5 → ℂ) ≃ₗ[ℂ] tracelessOmegaEigTensor3Subspace ω where
  toFun x := ⟨tracelessOmegaEigParam ω x, tracelessOmegaEigParam_mem hω x⟩
  map_add' x y := Subtype.ext (tracelessOmegaEigParam_add ω x y)
  map_smul' r x := Subtype.ext (tracelessOmegaEigParam_smul ω r x)
  invFun T := ![T.1 1 1 0, T.1 0 0 1, T.1 0 0 2, T.1 0 1 2, T.1 0 2 1]
  left_inv x := by
    ext idx
    fin_cases idx <;> simp [tracelessOmegaEigParam]
  right_inv T := by
    rcases T with ⟨T, hEig, hTr1, -, -⟩
    have h3 : ω ^ 3 = 1 := cubeRoot_pow_three hω
    have h1w : 1 - ω ≠ 0 := cubeRoot_sub_one_ne_zero hω
    have hdiag : ∀ i : Fin 3, T i i i = 0 := fun i ↦ by
      have hd : (1 - ω) * T i i i = 0 := by linear_combination hEig i i i
      exact (mul_eq_zero.mp hd).resolve_left h1w
    have hstep1 : ∀ i j k : Fin 3, T j k i = ω ^ 2 * T i j k := fun i j k ↦ by
      linear_combination -ω ^ 2 * hEig i j k - T j k i * h3
    have hstep2 : ∀ i j k : Fin 3, T k i j = ω * T i j k := fun i j k ↦ by
      linear_combination -ω * hEig i j k - ω ^ 2 * hEig j k i - T k i j * h3
    have ht0 : T 2 2 0 = -T 1 1 0 := by
      have hs := hTr1 0
      simp only [Fin.sum_univ_three, Fin.isValue, hdiag 0] at hs
      linear_combination hs
    have ht1 : T 2 2 1 = -T 0 0 1 := by
      have hs := hTr1 1
      simp only [Fin.sum_univ_three, Fin.isValue, hdiag 1] at hs
      linear_combination hs
    have ht2 : T 1 1 2 = -T 0 0 2 := by
      have hs := hTr1 2
      simp only [Fin.sum_univ_three, Fin.isValue, hdiag 2] at hs
      linear_combination hs
    have h101 : T 1 0 1 = ω ^ 2 * T 1 1 0 := hstep1 1 1 0
    have h011 : T 0 1 1 = ω * T 1 1 0 := hstep2 1 1 0
    have h202 : T 2 0 2 = -(ω ^ 2 * T 1 1 0) := by rw [hstep1 2 2 0, ht0]; ring
    have h022 : T 0 2 2 = -(ω * T 1 1 0) := by rw [hstep2 2 2 0, ht0]; ring
    have h010 : T 0 1 0 = ω ^ 2 * T 0 0 1 := hstep1 0 0 1
    have h100 : T 1 0 0 = ω * T 0 0 1 := hstep2 0 0 1
    have h212 : T 2 1 2 = -(ω ^ 2 * T 0 0 1) := by rw [hstep1 2 2 1, ht1]; ring
    have h122 : T 1 2 2 = -(ω * T 0 0 1) := by rw [hstep2 2 2 1, ht1]; ring
    have h020 : T 0 2 0 = ω ^ 2 * T 0 0 2 := hstep1 0 0 2
    have h200 : T 2 0 0 = ω * T 0 0 2 := hstep2 0 0 2
    have h121 : T 1 2 1 = -(ω ^ 2 * T 0 0 2) := by rw [hstep1 1 1 2, ht2]; ring
    have h211 : T 2 1 1 = -(ω * T 0 0 2) := by rw [hstep2 1 1 2, ht2]; ring
    have h120 : T 1 2 0 = ω ^ 2 * T 0 1 2 := hstep1 0 1 2
    have h201 : T 2 0 1 = ω * T 0 1 2 := hstep2 0 1 2
    have h210 : T 2 1 0 = ω ^ 2 * T 0 2 1 := hstep1 0 2 1
    have h102 : T 1 0 2 = ω * T 0 2 1 := hstep2 0 2 1
    ext i j k
    change tracelessOmegaEigParam ω ![T 1 1 0, T 0 0 1, T 0 0 2, T 0 1 2, T 0 2 1] i j k = T i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [tracelessOmegaEigParam, hdiag, ht0, ht1, ht2, h101, h011, h202, h022,
        h010, h100, h212, h122, h020, h200, h121, h211, h120, h201, h210, h102]

/-- The subspace of traceless tensors in $\mathfrak{T}^3_\omega(\mathbb{C}^3)$ has complex
dimension 5 (`\label{representation}`, line 490). -/
theorem finrank_tracelessOmegaEigTensor3_eq_five {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Module.finrank ℂ (tracelessOmegaEigTensor3Subspace ω) = 5 := by
  rw [← (tracelessOmegaEigEquiv hω).finrank_eq]
  exact Module.finrank_eq_of_rank_eq (rank_fun' (R := ℂ) (η := Fin 5))

/-! ### 4. Quadratic Basic Identity for Structure Constants -/

private lemma bracket_sum_left {ι : Type*} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (s : Finset ι) (c : ι → ℂ) (x : ι → L) (y z : L) :
    bracket (∑ m ∈ s, c m • x m) y z = ∑ m ∈ s, c m • bracket (x m) y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bracket_add_left, bracket_smul_left, ih]

private lemma bracket_sum_mid {ι : Type*} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (s : Finset ι) (x : L) (c : ι → ℂ)
    (y : ι → L) (z : L) :
    bracket x (∑ m ∈ s, c m • y m) z = ∑ m ∈ s, c m • bracket x (y m) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bracket_add_mid, bracket_smul_mid, ih]

private lemma bracket_sum_right {ι : Type*} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (s : Finset ι) (x y : L) (c : ι → ℂ) (z : ι → L) :
    bracket x y (∑ m ∈ s, c m • z m) = ∑ m ∈ s, c m • bracket x y (z m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bracket_add_right, bracket_smul_right, ih]

private lemma finsupp_sum_apply_eval {ι α : Type*} (s : Finset ι)
    (f : ι → α →₀ ℂ) (p : α) : (∑ m ∈ s, f m) p = ∑ m ∈ s, f m p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]

private lemma coord_double_bracket {n : ℕ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (b : Module.Basis (Fin n) ℂ L)
    (p x y z u v : Fin n) :
    b.repr (bracket (bracket (b x) (b y) (b z)) (b u) (b v)) p =
      ∑ m : Fin n, structureConst b m x y z * structureConst b p m u v := by
  rw [bracket_eq_sum_structureConst b x y z, bracket_sum_left, map_sum, finsupp_sum_apply_eval]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [structureConst_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The 20-term quadratic identity satisfied by the structure constants of a ternary
$\omega$-Lie algebra (`\label{identity for structure constants}`, lines 493–500). -/
theorem structureConst_basicIdentity {ω : ℂ} {n : ℕ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTernaryOmegaLieAlgebra ω L]
    (b : Module.Basis (Fin n) ℂ L) (p i k l r s : Fin n) :
    let term (x y z u v : Fin n) : ℂ :=
      ∑ m : Fin n,
        (structureConst b m x y z * structureConst b p m u v +
          structureConst b m x u y * structureConst b p m v z +
          structureConst b m x v u * structureConst b p m z y +
          structureConst b m x z v * structureConst b p m y u)
    term i k l r s + term k l r s i + term l r s i k + term r s i k l + term s i k l r = 0 := by
  intro term
  dsimp only [term]
  have h0 := congrArg (fun v ↦ b.repr v p)
    (IsTernaryOmegaLieAlgebra.basic_identity (ω := ω) (b i) (b k) (b l) (b r) (b s))
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, map_add, map_zero, Finsupp.coe_add,
    Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply, coord_double_bracket] at h0
  simp only [Finset.sum_add_distrib]
  exact h0

/-! ### 5. Dimension 2 Ternary $\omega$-Lie Algebras and $\mathcal{L}_2$ -/

private def dim2BasisVec (i : Fin 2) : Fin 2 → ℂ :=
  if i = 0 then ![1, 0] else ![0, 1]

private lemma dim2_vec_decomp (x : Fin 2 → ℂ) :
    x = x 0 • dim2BasisVec 0 + x 1 • dim2BasisVec 1 := by
  ext j
  fin_cases j <;> simp [dim2BasisVec]

private def omegaSymmConst2 (ω α₀ α₁ β₀ β₁ : ℂ) (m i k l : Fin 2) : ℂ :=
  let a := if m = 0 then α₀ else α₁
  let b := if m = 0 then β₀ else β₁
  if i = 0 then
    if k = 0 then (if l = 0 then 0 else ω * a)
    else (if l = 0 then a else ω ^ 2 * b)
  else
    if k = 0 then (if l = 0 then ω ^ 2 * a else b)
    else (if l = 0 then ω * b else 0)

private lemma omegaSymmConst2_basicIdentity {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (α₀ α₁ β₀ β₁ : ℂ) (p i k l r s : Fin 2) :
    let C := omegaSymmConst2 ω α₀ α₁ β₀ β₁
    let term (x y z u v : Fin 2) : ℂ :=
      ∑ m : Fin 2,
        (C m x y z * C p m u v + C m x u y * C p m v z +
          C m x v u * C p m z y + C m x z v * C p m y u)
    term i k l r s + term k l r s i + term l r s i k + term r s i k l + term s i k l r = 0 := by
  have h2 : ω ^ 2 = -ω - 1 := by linear_combination cubeRoot_sq_add_add_one hω
  dsimp only
  simp only [Fin.sum_univ_two]
  fin_cases p <;> fin_cases i <;> fin_cases k <;> fin_cases l <;> fin_cases r <;> fin_cases s <;>
    (simp only [omegaSymmConst2, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero,
      ↓reduceIte, h2]; ring)

private lemma basicIdentityExpr_add_1 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (a₁ a₂ b c d f : L) :
    basicIdentityExpr (a₁ + a₂) b c d f =
      basicIdentityExpr a₁ b c d f + basicIdentityExpr a₂ b c d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_add_left, bracket_add_mid,
    bracket_add_right]
  abel

private lemma basicIdentityExpr_smul_1 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (r : ℂ) (a b c d f : L) :
    basicIdentityExpr (r • a) b c d f = r • basicIdentityExpr a b c d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_smul_left, bracket_smul_mid,
    bracket_smul_right, smul_add]

private lemma basicIdentityExpr_add_2 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (a b₁ b₂ c d f : L) :
    basicIdentityExpr a (b₁ + b₂) c d f =
      basicIdentityExpr a b₁ c d f + basicIdentityExpr a b₂ c d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_add_left, bracket_add_mid,
    bracket_add_right]
  abel

private lemma basicIdentityExpr_smul_2 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (r : ℂ) (a b c d f : L) :
    basicIdentityExpr a (r • b) c d f = r • basicIdentityExpr a b c d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_smul_left, bracket_smul_mid,
    bracket_smul_right, smul_add]

private lemma basicIdentityExpr_add_3 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (a b c₁ c₂ d f : L) :
    basicIdentityExpr a b (c₁ + c₂) d f =
      basicIdentityExpr a b c₁ d f + basicIdentityExpr a b c₂ d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_add_left, bracket_add_mid,
    bracket_add_right]
  abel

private lemma basicIdentityExpr_smul_3 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (r : ℂ) (a b c d f : L) :
    basicIdentityExpr a b (r • c) d f = r • basicIdentityExpr a b c d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_smul_left, bracket_smul_mid,
    bracket_smul_right, smul_add]

private lemma basicIdentityExpr_add_4 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (a b c d₁ d₂ f : L) :
    basicIdentityExpr a b c (d₁ + d₂) f =
      basicIdentityExpr a b c d₁ f + basicIdentityExpr a b c d₂ f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_add_left, bracket_add_mid,
    bracket_add_right]
  abel

private lemma basicIdentityExpr_smul_4 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (r : ℂ) (a b c d f : L) :
    basicIdentityExpr a b c (r • d) f = r • basicIdentityExpr a b c d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_smul_left, bracket_smul_mid,
    bracket_smul_right, smul_add]

private lemma basicIdentityExpr_add_5 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (a b c d f₁ f₂ : L) :
    basicIdentityExpr a b c d (f₁ + f₂) =
      basicIdentityExpr a b c d f₁ + basicIdentityExpr a b c d f₂ := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_add_left, bracket_add_mid,
    bracket_add_right]
  abel

private lemma basicIdentityExpr_smul_5 {L : Type*} [AddCommGroup L] [Module ℂ L]
    [TernaryBracket L] [IsTrilinearBracket L] (r : ℂ) (a b c d f : L) :
    basicIdentityExpr a b c d (r • f) = r • basicIdentityExpr a b c d f := by
  simp only [basicIdentityExpr_def, cyclicFiveSum_def, bracket_smul_left, bracket_smul_mid,
    bracket_smul_right, smul_add]

/-- On the 2-dimensional space `Fin 2 → ℂ`, any `ℂ`-trilinear bracket satisfying cyclic
$\omega$-symmetry `[x, y, z] = ω • [y, z, x]` automatically satisfies the 20-term basic
identity (`\label{identity}`, line 502). -/
theorem dim2_omegaSymm_implies_basicIdentity {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (inst : TernaryBracket (Fin 2 → ℂ)) [IsTrilinearBracket (Fin 2 → ℂ)]
    (hsymm : ∀ x y z : Fin 2 → ℂ, inst.bracket x y z = ω • inst.bracket y z x)
    (a b c d f : Fin 2 → ℂ) :
    @basicIdentityExpr (Fin 2 → ℂ) _ inst a b c d f = 0 := by
  let e := dim2BasisVec
  let α₀ := inst.bracket (e 0) (e 1) (e 0) 0
  let α₁ := inst.bracket (e 0) (e 1) (e 0) 1
  let β₀ := inst.bracket (e 1) (e 0) (e 1) 0
  let β₁ := inst.bracket (e 1) (e 0) (e 1) 1
  have h1w : 1 - ω ≠ 0 := cubeRoot_sub_one_ne_zero hω
  have hdiag : ∀ idx : Fin 2, inst.bracket (e idx) (e idx) (e idx) = 0 := fun idx ↦ by
    have h0 := hsymm (e idx) (e idx) (e idx)
    have hd : (1 - ω) • inst.bracket (e idx) (e idx) (e idx) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h0
    exact (smul_eq_zero.mp hd).resolve_left h1w
  have hcoord : ∀ (m i k l : Fin 2),
      inst.bracket (e i) (e k) (e l) m = omegaSymmConst2 ω α₀ α₁ β₀ β₁ m i k l := by
    intro m i k l
    have h010 : inst.bracket (e 0) (e 1) (e 0) = ![α₀, α₁] := by
      ext j; fin_cases j <;> rfl
    have h101 : inst.bracket (e 1) (e 0) (e 1) = ![β₀, β₁] := by
      ext j; fin_cases j <;> rfl
    have h001 : inst.bracket (e 0) (e 0) (e 1) = ω • ![α₀, α₁] := by
      rw [hsymm (e 0) (e 0) (e 1), h010]
    have h100 : inst.bracket (e 1) (e 0) (e 0) = (ω ^ 2) • ![α₀, α₁] := by
      rw [hsymm (e 1) (e 0) (e 0), h001, smul_smul, ← sq]
    have h110 : inst.bracket (e 1) (e 1) (e 0) = ω • ![β₀, β₁] := by
      rw [hsymm (e 1) (e 1) (e 0), h101]
    have h011 : inst.bracket (e 0) (e 1) (e 1) = (ω ^ 2) • ![β₀, β₁] := by
      rw [hsymm (e 0) (e 1) (e 1), h110, smul_smul, ← sq]
    fin_cases i <;> fin_cases k <;> fin_cases l <;>
      simp only [hdiag 0, hdiag 1, h010, h101, h001, h100, h110, h011, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, omegaSymmConst2, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, ↓reduceIte] <;>
      fin_cases m <;> simp
  have hbasis : ∀ i k l r s : Fin 2,
      @basicIdentityExpr (Fin 2 → ℂ) _ inst (e i) (e k) (e l) (e r) (e s) = 0 := by
    intro i k l r s
    ext p
    have hdouble : ∀ x y z u v : Fin 2,
        inst.bracket (inst.bracket (e x) (e y) (e z)) (e u) (e v) p =
          ∑ m : Fin 2,
            omegaSymmConst2 ω α₀ α₁ β₀ β₁ m x y z * omegaSymmConst2 ω α₀ α₁ β₀ β₁ p m u v := by
      intro x y z u v
      have hvec : inst.bracket (e x) (e y) (e z) =
          omegaSymmConst2 ω α₀ α₁ β₀ β₁ 0 x y z • e 0 +
            omegaSymmConst2 ω α₀ α₁ β₀ β₁ 1 x y z • e 1 := by
        rw [dim2_vec_decomp (inst.bracket (e x) (e y) (e z)), hcoord 0, hcoord 1]
      rw [hvec, bracket_add_left, bracket_smul_left, bracket_smul_left]
      simp only [Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hcoord p 0 u v, hcoord p 1 u v]
    simp only [basicIdentityExpr_def, cyclicFiveSum_def, Pi.add_apply, Pi.zero_apply, hdouble]
    have h := omegaSymmConst2_basicIdentity hω α₀ α₁ β₀ β₁ p i k l r s
    dsimp only at h
    simp only [Finset.sum_add_distrib] at h
    exact h
  have hstep1 : ∀ k l r s : Fin 2,
      @basicIdentityExpr (Fin 2 → ℂ) _ inst a (e k) (e l) (e r) (e s) = 0 := by
    intro k l r s
    rw [dim2_vec_decomp a, basicIdentityExpr_add_1, basicIdentityExpr_smul_1,
      basicIdentityExpr_smul_1, hbasis 0, hbasis 1, smul_zero, smul_zero, add_zero]
  have hstep2 : ∀ l r s : Fin 2,
      @basicIdentityExpr (Fin 2 → ℂ) _ inst a b (e l) (e r) (e s) = 0 := by
    intro l r s
    rw [dim2_vec_decomp b, basicIdentityExpr_add_2, basicIdentityExpr_smul_2,
      basicIdentityExpr_smul_2, hstep1 0, hstep1 1, smul_zero, smul_zero, add_zero]
  have hstep3 : ∀ r s : Fin 2,
      @basicIdentityExpr (Fin 2 → ℂ) _ inst a b c (e r) (e s) = 0 := by
    intro r s
    rw [dim2_vec_decomp c, basicIdentityExpr_add_3, basicIdentityExpr_smul_3,
      basicIdentityExpr_smul_3, hstep2 0, hstep2 1, smul_zero, smul_zero, add_zero]
  have hstep4 : ∀ s : Fin 2,
      @basicIdentityExpr (Fin 2 → ℂ) _ inst a b c d (e s) = 0 := by
    intro s
    rw [dim2_vec_decomp d, basicIdentityExpr_add_4, basicIdentityExpr_smul_4,
      basicIdentityExpr_smul_4, hstep3 0, hstep3 1, smul_zero, smul_zero, add_zero]
  rw [dim2_vec_decomp f, basicIdentityExpr_add_5, basicIdentityExpr_smul_5,
    basicIdentityExpr_smul_5, hstep4 0, hstep4 1, smul_zero, smul_zero, add_zero]

/-- Canonical 2-dimensional ternary $\omega$-Lie algebra $\mathcal{L}_2$ on `Fin 2 → ℂ`,
generated by `[e₀, e₁, e₀] = e₁` and `[e₁, e₀, e₁] = e₀` (`\label{L2}`, line 504). -/
@[instance_reducible]
def L2Bracket (ω : ℂ) : TernaryBracket (Fin 2 → ℂ) where
  bracket x y z :=
    ![x 1 * y 0 * z 1 + ω * (x 1 * y 1 * z 0) + starRingEnd ℂ ω * (x 0 * y 1 * z 1),
      x 0 * y 1 * z 0 + ω * (x 0 * y 0 * z 1) + starRingEnd ℂ ω * (x 1 * y 0 * z 0)]

/-- `[e₀, e₁, e₀] = e₁` in $\mathcal{L}_2$. -/
theorem L2Bracket_e0_e1_e0 (ω : ℂ) :
    (L2Bracket ω).bracket ![1, 0] ![0, 1] ![1, 0] = ![0, 1] := by
  ext i
  fin_cases i <;> simp [TernaryBracket.bracket]

/-- `[e₁, e₀, e₁] = e₀` in $\mathcal{L}_2$. -/
theorem L2Bracket_e1_e0_e1 (ω : ℂ) :
    (L2Bracket ω).bracket ![0, 1] ![1, 0] ![0, 1] = ![1, 0] := by
  ext i
  fin_cases i <;> simp [TernaryBracket.bracket]

/-- `L2Bracket ω` makes `Fin 2 → ℂ` a ternary $\omega$-Lie algebra for any primitive cube root
of unity `ω`. -/
theorem isTernaryOmegaLieAlgebra_L2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (Fin 2 → ℂ) _ _ (L2Bracket ω) := by
  let _ : TernaryBracket (Fin 2 → ℂ) := L2Bracket ω
  have htril : IsTrilinearBracket (Fin 2 → ℂ) := {
    bracket_add_left := fun x₁ x₂ y z ↦ by
      ext i; fin_cases i <;>
        change (L2Bracket ω).bracket (x₁ + x₂) y z _ =
          (L2Bracket ω).bracket x₁ y z _ + (L2Bracket ω).bracket x₂ y z _ <;>
        simp [TernaryBracket.bracket] <;> ring
    bracket_smul_left := fun c x y z ↦ by
      ext i; fin_cases i <;>
        change (L2Bracket ω).bracket (c • x) y z _ = c * (L2Bracket ω).bracket x y z _ <;>
        simp [TernaryBracket.bracket] <;> ring
    bracket_add_mid := fun x y₁ y₂ z ↦ by
      ext i; fin_cases i <;>
        change (L2Bracket ω).bracket x (y₁ + y₂) z _ =
          (L2Bracket ω).bracket x y₁ z _ + (L2Bracket ω).bracket x y₂ z _ <;>
        simp [TernaryBracket.bracket] <;> ring
    bracket_smul_mid := fun c x y z ↦ by
      ext i; fin_cases i <;>
        change (L2Bracket ω).bracket x (c • y) z _ = c * (L2Bracket ω).bracket x y z _ <;>
        simp [TernaryBracket.bracket] <;> ring
    bracket_add_right := fun x y z₁ z₂ ↦ by
      ext i; fin_cases i <;>
        change (L2Bracket ω).bracket x y (z₁ + z₂) _ =
          (L2Bracket ω).bracket x y z₁ _ + (L2Bracket ω).bracket x y z₂ _ <;>
        simp [TernaryBracket.bracket] <;> ring
    bracket_smul_right := fun c x y z ↦ by
      ext i; fin_cases i <;>
        change (L2Bracket ω).bracket x y (c • z) _ = c * (L2Bracket ω).bracket x y z _ <;>
        simp [TernaryBracket.bracket] <;> ring
  }
  have hsymm : ∀ x y z : Fin 2 → ℂ,
      (L2Bracket ω).bracket x y z = ω • (L2Bracket ω).bracket y z x := by
    intro x y z
    ext i
    fin_cases i <;>
      simp only [TernaryBracket.bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        cubeRoot_conj_eq_sq hω]
    · ring_nf; simp [cubeRoot_pow_three hω]
    · ring_nf; simp [cubeRoot_pow_three hω]
  exact {
    toIsTrilinearBracket := htril
    omega_symm_left := hsymm
    basic_identity := dim2_omegaSymm_implies_basicIdentity hω (L2Bracket ω) hsymm
  }

/-- Isomorphism of complex ternary $\omega$-Lie algebras: a `ℂ`-linear equivalence preserving
the ternary bracket. -/
structure TernaryOmegaLieIso (L₁ L₂ : Type*) [AddCommGroup L₁] [Module ℂ L₁]
    [TernaryBracket L₁] [AddCommGroup L₂] [Module ℂ L₂] [TernaryBracket L₂]
    extends L₁ ≃ₗ[ℂ] L₂ where
  /-- Preservation of the ternary bracket. -/
  map_bracket' : ∀ x y z : L₁, toFun (bracket x y z) = bracket (toFun x) (toFun y) (toFun z)

instance {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℂ L₁] [TernaryBracket L₁]
    [AddCommGroup L₂] [Module ℂ L₂] [TernaryBracket L₂] :
    CoeFun (TernaryOmegaLieIso L₁ L₂) (fun _ ↦ L₁ → L₂) where
  coe φ := φ.toLinearEquiv

theorem TernaryOmegaLieIso.map_bracket {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℂ L₁]
    [TernaryBracket L₁] [AddCommGroup L₂] [Module ℂ L₂] [TernaryBracket L₂]
    (φ : TernaryOmegaLieIso L₁ L₂) (x y z : L₁) :
    φ (bracket x y z) = bracket (φ x) (φ y) (φ z) :=
  φ.map_bracket' x y z

private theorem exists_complex_sq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
    rw [h2, Complex.exp_log hz]

/-- Sharp classification theorem for 2-dimensional ternary $\omega$-Lie algebras (lines 502–506):
any 2-dimensional ternary $\omega$-Lie algebra with basis `b : Module.Basis (Fin 2) ℂ L`
satisfying the trace-zero condition $C^0_{010} = C^1_{101}$ and non-degeneracy condition
$C^1_{010} C^0_{101} - (C^0_{010})^2 \neq 0$ is isomorphic to $\mathcal{L}_2$. -/
theorem nonempty_ternaryOmegaLieIso_L2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (htrace : structureConst b 0 0 1 0 = structureConst b 1 1 0 1)
    (hnondeg : structureConst b 1 0 1 0 * structureConst b 0 1 0 1 -
      structureConst b 0 0 1 0 ^ 2 ≠ 0) :
    Nonempty (@TernaryOmegaLieIso L (Fin 2 → ℂ) _ _ _ _ _ (L2Bracket ω)) := by
  let _ : TernaryBracket (Fin 2 → ℂ) := L2Bracket ω
  have _ : IsTernaryOmegaLieAlgebra ω (Fin 2 → ℂ) := isTernaryOmegaLieAlgebra_L2 hω
  let α₀ := structureConst b 0 0 1 0
  let α₁ := structureConst b 1 0 1 0
  let β₀ := structureConst b 0 1 0 1
  let D := α₁ * β₀ - α₀ ^ 2
  have hD : D ≠ 0 := hnondeg
  have hquad : ∃ p q : ℂ, α₁ * p ^ 2 - 2 * α₀ * p * q + β₀ * q ^ 2 = 1 := by
    by_cases hα₁ : α₁ = 0
    · have hα₀ : α₀ ≠ 0 := by
        intro h0
        apply hD
        simp [D, hα₁, h0]
      refine ⟨(β₀ - 1) / (2 * α₀), 1, ?_⟩
      rw [hα₁]
      field_simp
      ring
    · obtain ⟨p, hp⟩ := exists_complex_sq α₁⁻¹
      refine ⟨p, 0, ?_⟩
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, hp]
      exact mul_inv_cancel₀ hα₁
  obtain ⟨p, q, hpq⟩ := hquad
  obtain ⟨Δ, hΔsq⟩ := exists_complex_sq D⁻¹
  have hΔ : Δ ≠ 0 := by
    intro h0
    have hinv : D⁻¹ = 0 := by rw [← hΔsq, h0]; ring
    exact inv_ne_zero hD hinv
  let r := Δ * (α₀ * p - β₀ * q)
  let s := Δ * (α₁ * p - α₀ * q)
  have hdet : p * s - q * r = Δ := by
    dsimp only [r, s]
    calc
      p * (Δ * (α₁ * p - α₀ * q)) - q * (Δ * (α₀ * p - β₀ * q))
        = Δ * (α₁ * p ^ 2 - 2 * α₀ * p * q + β₀ * q ^ 2) := by ring
      _ = Δ * 1 := by rw [hpq]
      _ = Δ := mul_one Δ
  let f₀ : L := p • b 0 + q • b 1
  let f₁ : L := r • b 0 + s • b 1
  have hb010 : bracket (b 0) (b 1) (b 0) = α₀ • b 0 + α₁ • b 1 := by
    rw [bracket_eq_sum_structureConst b 0 1 0, Fin.sum_univ_two]
  have hb101 : bracket (b 1) (b 0) (b 1) = β₀ • b 0 + α₀ • b 1 := by
    rw [bracket_eq_sum_structureConst b 1 0 1, Fin.sum_univ_two, ← htrace]
  have h1w : 1 - ω ≠ 0 := cubeRoot_sub_one_ne_zero hω
  have hb000 : bracket (b 0) (b 0) (b 0) = 0 := by
    have hd : (1 - ω) • bracket (b 0) (b 0) (b 0) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) (b 0) (b 0) (b 0)
    exact (smul_eq_zero.mp hd).resolve_left h1w
  have hb111 : bracket (b 1) (b 1) (b 1) = 0 := by
    have hd : (1 - ω) • bracket (b 1) (b 1) (b 1) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) (b 1) (b 1) (b 1)
    exact (smul_eq_zero.mp hd).resolve_left h1w
  have hb001 : bracket (b 0) (b 0) (b 1) = ω • bracket (b 0) (b 1) (b 0) :=
    IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) (b 0) (b 0) (b 1)
  have hb100 : bracket (b 1) (b 0) (b 0) = starRingEnd ℂ ω • bracket (b 0) (b 1) (b 0) :=
    bracket_omega_symm_right (L := L) hω (b 1) (b 0) (b 0)
  have hb110 : bracket (b 1) (b 1) (b 0) = ω • bracket (b 1) (b 0) (b 1) :=
    IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) (b 1) (b 1) (b 0)
  have hb011 : bracket (b 0) (b 1) (b 1) = starRingEnd ℂ ω • bracket (b 1) (b 0) (b 1) :=
    bracket_omega_symm_right (L := L) hω (b 0) (b 1) (b 1)
  have hwc : ω + starRingEnd ℂ ω = -1 := by
    linear_combination cubeRoot_one_add_add_conj hω
  have hgen : ∀ u v w z : ℂ,
      bracket (u • b 0 + v • b 1) (w • b 0 + z • b 1) (u • b 0 + v • b 1) =
        (u * z - v * w) • (u • bracket (b 0) (b 1) (b 0) - v • bracket (b 1) (b 0) (b 1)) := by
    intro u v w z
    simp only [bracket_add_left, bracket_add_mid, bracket_add_right,
      bracket_smul_left, bracket_smul_mid, bracket_smul_right,
      hb000, hb111, hb001, hb100, hb110, hb011, smul_zero, add_zero, zero_add]
    have hc1 :
        (u * (z * u) + v * (w * (u * ω)) + u * (w * (v * starRingEnd ℂ ω))) •
          bracket (b 0) (b 1) (b 0) =
          ((u * z - v * w) * u) • bracket (b 0) (b 1) (b 0) := by
      congr 1
      calc
        u * (z * u) + v * (w * (u * ω)) + u * (w * (v * starRingEnd ℂ ω))
          = u ^ 2 * z + u * v * w * (ω + starRingEnd ℂ ω) := by ring
        _ = u ^ 2 * z + u * v * w * (-1) := by rw [hwc]
        _ = (u * z - v * w) * u := by ring
    have hc2 :
        (v * (w * v) + u * (z * (v * starRingEnd ℂ ω)) + v * (z * (u * ω))) •
          bracket (b 1) (b 0) (b 1) =
          -((u * z - v * w) * v) • bracket (b 1) (b 0) (b 1) := by
      congr 1
      calc
        v * (w * v) + u * (z * (v * starRingEnd ℂ ω)) + v * (z * (u * ω))
          = v ^ 2 * w + u * v * z * (ω + starRingEnd ℂ ω) := by ring
        _ = v ^ 2 * w + u * v * z * (-1) := by rw [hwc]
        _ = -((u * z - v * w) * v) := by ring
    have hsplit :
        u • (w • v • starRingEnd ℂ ω • bracket (b 0) (b 1) (b 0) +
          z • (u • bracket (b 0) (b 1) (b 0) + v • ω • bracket (b 1) (b 0) (b 1))) +
        v • (w • (u • ω • bracket (b 0) (b 1) (b 0) + v • bracket (b 1) (b 0) (b 1)) +
          z • u • starRingEnd ℂ ω • bracket (b 1) (b 0) (b 1)) =
        (u * (z * u) + v * (w * (u * ω)) + u * (w * (v * starRingEnd ℂ ω))) •
          bracket (b 0) (b 1) (b 0) +
        (v * (w * v) + u * (z * (v * starRingEnd ℂ ω)) + v * (z * (u * ω))) •
          bracket (b 1) (b 0) (b 1) := by module
    rw [hsplit, hc1, hc2]
    module
  have hf010 : bracket f₀ f₁ f₀ = f₁ := by
    dsimp only [f₀, f₁]
    rw [hgen p q r s, hdet, hb010, hb101]
    simp only [smul_add, smul_sub, smul_smul, r, s]
    module
  have hf101 : bracket f₁ f₀ f₁ = f₀ := by
    dsimp only [f₀, f₁]
    rw [hgen r s p q]
    have hdet' : r * q - s * p = -Δ := by linear_combination -hdet
    have hDD : D⁻¹ * D = 1 := inv_mul_cancel₀ hD
    rw [hdet', hb010, hb101]
    have hc0 : -Δ * (Δ * (α₀ * p - β₀ * q) * α₀) - -Δ * (Δ * (α₁ * p - α₀ * q) * β₀) = p := by
      calc
        -Δ * (Δ * (α₀ * p - β₀ * q) * α₀) - -Δ * (Δ * (α₁ * p - α₀ * q) * β₀)
          = Δ ^ 2 * (α₁ * β₀ - α₀ ^ 2) * p := by ring
        _ = D⁻¹ * (α₁ * β₀ - α₀ ^ 2) * p := by rw [hΔsq]
        _ = p := by rw [hDD, one_mul]
    have hc1 : -Δ * (Δ * (α₀ * p - β₀ * q) * α₁) - -Δ * (Δ * (α₁ * p - α₀ * q) * α₀) = q := by
      calc
        -Δ * (Δ * (α₀ * p - β₀ * q) * α₁) - -Δ * (Δ * (α₁ * p - α₀ * q) * α₀)
          = Δ ^ 2 * (α₁ * β₀ - α₀ ^ 2) * q := by ring
        _ = D⁻¹ * (α₁ * β₀ - α₀ ^ 2) * q := by rw [hΔsq]
        _ = q := by rw [hDD, one_mul]
    simp only [smul_add, smul_sub, smul_smul, r, s]
    calc
      (-Δ * (Δ * (α₀ * p - β₀ * q) * α₀)) • b 0 +
          (-Δ * (Δ * (α₀ * p - β₀ * q) * α₁)) • b 1 -
        ((-Δ * (Δ * (α₁ * p - α₀ * q) * β₀)) • b 0 +
          (-Δ * (Δ * (α₁ * p - α₀ * q) * α₀)) • b 1)
        = (-Δ * (Δ * (α₀ * p - β₀ * q) * α₀) - -Δ * (Δ * (α₁ * p - α₀ * q) * β₀)) • b 0 +
          (-Δ * (Δ * (α₀ * p - β₀ * q) * α₁) - -Δ * (Δ * (α₁ * p - α₀ * q) * α₀)) • b 1 := by
          module
      _ = p • b 0 + q • b 1 := by rw [hc0, hc1]
  have hf000 : bracket f₀ f₀ f₀ = 0 := by
    have hd : (1 - ω) • bracket f₀ f₀ f₀ = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) f₀ f₀ f₀
    exact (smul_eq_zero.mp hd).resolve_left h1w
  have hf111 : bracket f₁ f₁ f₁ = 0 := by
    have hd : (1 - ω) • bracket f₁ f₁ f₁ = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) f₁ f₁ f₁
    exact (smul_eq_zero.mp hd).resolve_left h1w
  have hf001 : bracket f₀ f₀ f₁ = ω • f₁ := by
    rw [IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) f₀ f₀ f₁, hf010]
  have hf100 : bracket f₁ f₀ f₀ = starRingEnd ℂ ω • f₁ := by
    rw [bracket_omega_symm_right (L := L) hω f₁ f₀ f₀, hf010]
  have hf110 : bracket f₁ f₁ f₀ = ω • f₀ := by
    rw [IsTernaryOmegaLieAlgebra.omega_symm_left (ω := ω) f₁ f₁ f₀, hf101]
  have hf011 : bracket f₀ f₁ f₁ = starRingEnd ℂ ω • f₀ := by
    rw [bracket_omega_symm_right (L := L) hω f₀ f₁ f₁, hf101]
  let toFun : L → Fin 2 → ℂ := fun v ↦
    ![Δ⁻¹ * (s * b.repr v 0 - r * b.repr v 1), Δ⁻¹ * (-q * b.repr v 0 + p * b.repr v 1)]
  let invFun : (Fin 2 → ℂ) → L := fun y ↦ y 0 • f₀ + y 1 • f₁
  have hΔinv : Δ⁻¹ * Δ = 1 := inv_mul_cancel₀ hΔ
  let eEquiv : L ≃ₗ[ℂ] (Fin 2 → ℂ) := {
    toFun := toFun
    map_add' := fun u v ↦ by
      ext i
      fin_cases i <;> simp [toFun, map_add] <;> ring
    map_smul' := fun c v ↦ by
      ext i
      fin_cases i <;> simp [toFun, map_smul] <;> ring
    invFun := invFun
    left_inv := fun v ↦ by
      apply b.repr.injective
      ext i
      fin_cases i
      · simp only [invFun, toFun, f₀, f₁, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
          Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue, Finsupp.single_apply,
          one_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero]
        calc
          Δ⁻¹ * (s * b.repr v 0 - r * b.repr v 1) * p +
              Δ⁻¹ * (-q * b.repr v 0 + p * b.repr v 1) * r
            = (Δ⁻¹ * (p * s - q * r)) * b.repr v 0 := by ring
          _ = (Δ⁻¹ * Δ) * b.repr v 0 := by rw [hdet]
          _ = b.repr v 0 := by rw [hΔinv, one_mul]
      · simp only [invFun, toFun, f₀, f₁, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
          Matrix.cons_val_one, Fin.mk_one, Fin.isValue, Finsupp.single_apply,
          zero_ne_one, ↓reduceIte, mul_one, mul_zero, zero_add]
        calc
          Δ⁻¹ * (s * b.repr v 0 - r * b.repr v 1) * q +
              Δ⁻¹ * (-q * b.repr v 0 + p * b.repr v 1) * s
            = (Δ⁻¹ * (p * s - q * r)) * b.repr v 1 := by ring
          _ = (Δ⁻¹ * Δ) * b.repr v 1 := by rw [hdet]
          _ = b.repr v 1 := by rw [hΔinv, one_mul]
    right_inv := fun y ↦ by
      have hrepr0 : b.repr f₀ 0 = p ∧ b.repr f₀ 1 = q := by
        simp [f₀, map_add, map_smul]
      have hrepr1 : b.repr f₁ 0 = r ∧ b.repr f₁ 1 = s := by
        simp [f₁, map_add, map_smul]
      ext i
      fin_cases i
      · simp only [toFun, invFun, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrepr0.1, hrepr0.2, hrepr1.1, hrepr1.2,
          Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
        calc
          Δ⁻¹ * (s * (y 0 * p + y 1 * r) - r * (y 0 * q + y 1 * s))
            = (Δ⁻¹ * (p * s - q * r)) * y 0 := by ring
          _ = (Δ⁻¹ * Δ) * y 0 := by rw [hdet]
          _ = y 0 := by rw [hΔinv, one_mul]
      · simp only [toFun, invFun, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrepr0.1, hrepr0.2, hrepr1.1, hrepr1.2,
          Matrix.cons_val_one, Fin.mk_one, Fin.isValue]
        calc
          Δ⁻¹ * (-q * (y 0 * p + y 1 * r) + p * (y 0 * q + y 1 * s))
            = (Δ⁻¹ * (p * s - q * r)) * y 1 := by ring
          _ = (Δ⁻¹ * Δ) * y 1 := by rw [hdet]
          _ = y 1 := by rw [hΔinv, one_mul]
  }
  have hinv_bracket : ∀ u v w : Fin 2 → ℂ,
      bracket (invFun u) (invFun v) (invFun w) = invFun ((L2Bracket ω).bracket u v w) := by
    intro u v w
    change bracket (u 0 • f₀ + u 1 • f₁) (v 0 • f₀ + v 1 • f₁) (w 0 • f₀ + w 1 • f₁) =
      (u 1 * v 0 * w 1 + ω * (u 1 * v 1 * w 0) + starRingEnd ℂ ω * (u 0 * v 1 * w 1)) • f₀ +
      (u 0 * v 1 * w 0 + ω * (u 0 * v 0 * w 1) + starRingEnd ℂ ω * (u 1 * v 0 * w 0)) • f₁
    simp only [bracket_add_left, bracket_add_mid, bracket_add_right,
      bracket_smul_left, bracket_smul_mid, bracket_smul_right,
      hf000, hf111, hf010, hf001, hf100, hf101, hf110, hf011,
      smul_zero, add_zero, zero_add, smul_smul]
    module
  refine ⟨{
    toLinearEquiv := eEquiv
    map_bracket' := fun x y z ↦ by
      have hx : invFun (eEquiv x) = x := eEquiv.left_inv x
      have hy : invFun (eEquiv y) = y := eEquiv.left_inv y
      have hz : invFun (eEquiv z) = z := eEquiv.left_inv z
      have h := hinv_bracket (eEquiv x) (eEquiv y) (eEquiv z)
      rw [hx, hy, hz] at h
      exact (eEquiv.eq_symm_apply).mp h
  }⟩

/-- Corollary: any 2-dimensional ternary $\omega$-Lie algebra with basis `b` satisfying
`[b 0, b 1, b 0] = α • b 1` and `[b 1, b 0, b 1] = β • b 0` for `α ≠ 0` and `β ≠ 0` is
isomorphic to $\mathcal{L}_2$. -/
theorem nonempty_ternaryOmegaLieIso_L2_of_antiDiag {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {L : Type*} [AddCommGroup L] [Module ℂ L] [TernaryBracket L]
    [IsTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb010 : bracket (b 0) (b 1) (b 0) = α • b 1)
    (hb101 : bracket (b 1) (b 0) (b 1) = β • b 0) :
    Nonempty (@TernaryOmegaLieIso L (Fin 2 → ℂ) _ _ _ _ _ (L2Bracket ω)) := by
  have hc0 : structureConst b 0 0 1 0 = 0 := by
    simp [structureConst_def, hb010, map_smul]
  have hc1 : structureConst b 1 0 1 0 = α := by
    simp [structureConst_def, hb010, map_smul]
  have hd0 : structureConst b 0 1 0 1 = β := by
    simp [structureConst_def, hb101, map_smul]
  have hd1 : structureConst b 1 1 0 1 = 0 := by
    simp [structureConst_def, hb101, map_smul]
  refine nonempty_ternaryOmegaLieIso_L2 hω b (by rw [hc0, hd1]) ?_
  rw [hc1, hd0, hc0]
  simpa using mul_ne_zero hα hβ

/-- Degenerate rank-1 2-dimensional ternary $\omega$-Lie bracket on `Fin 2 → ℂ` with
`[e₀, e₁, e₀] = e₁` and `[e₁, e₀, e₁] = 0`. -/
@[instance_reducible]
def L2DegBracket (ω : ℂ) : TernaryBracket (Fin 2 → ℂ) where
  bracket x y z :=
    ![0, x 0 * y 1 * z 0 + ω * (x 0 * y 0 * z 1) + starRingEnd ℂ ω * (x 1 * y 0 * z 0)]

/-- `[e₀, e₁, e₀] = e₁` in `L2DegBracket ω`. -/
theorem L2DegBracket_e0_e1_e0 (ω : ℂ) :
    (L2DegBracket ω).bracket ![1, 0] ![0, 1] ![1, 0] = ![0, 1] := by
  ext i
  fin_cases i <;> simp [TernaryBracket.bracket]

/-- `[e₁, e₀, e₁] = 0` in `L2DegBracket ω`. -/
theorem L2DegBracket_e1_e0_e1 (ω : ℂ) :
    (L2DegBracket ω).bracket ![0, 1] ![1, 0] ![0, 1] = 0 := by
  ext i
  fin_cases i <;> simp [TernaryBracket.bracket]

/-- `L2DegBracket ω` makes `Fin 2 → ℂ` a ternary $\omega$-Lie algebra. -/
theorem isTernaryOmegaLieAlgebra_L2Deg {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (Fin 2 → ℂ) _ _ (L2DegBracket ω) := by
  let _ : TernaryBracket (Fin 2 → ℂ) := L2DegBracket ω
  have htril : IsTrilinearBracket (Fin 2 → ℂ) := {
    bracket_add_left := fun x₁ x₂ y z ↦ by
      ext i; fin_cases i <;>
        change (L2DegBracket ω).bracket (x₁ + x₂) y z _ =
          (L2DegBracket ω).bracket x₁ y z _ + (L2DegBracket ω).bracket x₂ y z _ <;>
        simp [TernaryBracket.bracket]; ring
    bracket_smul_left := fun c x y z ↦ by
      ext i; fin_cases i <;>
        change (L2DegBracket ω).bracket (c • x) y z _ = c * (L2DegBracket ω).bracket x y z _ <;>
        simp [TernaryBracket.bracket]; ring
    bracket_add_mid := fun x y₁ y₂ z ↦ by
      ext i; fin_cases i <;>
        change (L2DegBracket ω).bracket x (y₁ + y₂) z _ =
          (L2DegBracket ω).bracket x y₁ z _ + (L2DegBracket ω).bracket x y₂ z _ <;>
        simp [TernaryBracket.bracket]; ring
    bracket_smul_mid := fun c x y z ↦ by
      ext i; fin_cases i <;>
        change (L2DegBracket ω).bracket x (c • y) z _ = c * (L2DegBracket ω).bracket x y z _ <;>
        simp [TernaryBracket.bracket]; ring
    bracket_add_right := fun x y z₁ z₂ ↦ by
      ext i; fin_cases i <;>
        change (L2DegBracket ω).bracket x y (z₁ + z₂) _ =
          (L2DegBracket ω).bracket x y z₁ _ + (L2DegBracket ω).bracket x y z₂ _ <;>
        simp [TernaryBracket.bracket]; ring
    bracket_smul_right := fun c x y z ↦ by
      ext i; fin_cases i <;>
        change (L2DegBracket ω).bracket x y (c • z) _ = c * (L2DegBracket ω).bracket x y z _ <;>
        simp [TernaryBracket.bracket]; ring
  }
  have hsymm : ∀ x y z : Fin 2 → ℂ,
      (L2DegBracket ω).bracket x y z = ω • (L2DegBracket ω).bracket y z x := by
    intro x y z
    ext i
    fin_cases i <;>
      simp only [TernaryBracket.bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        cubeRoot_conj_eq_sq hω]
    · ring
    · ring_nf; simp [cubeRoot_pow_three hω]
  exact {
    toIsTrilinearBracket := htril
    omega_symm_left := hsymm
    basic_identity := dim2_omegaSymm_implies_basicIdentity hω (L2DegBracket ω) hsymm
  }

/-- Non-uniqueness counterexample (lines 502–506): `L2DegBracket ω` defines a non-trivial
2-dimensional ternary $\omega$-Lie algebra on `Fin 2 → ℂ` (with `[e₀, e₁, e₀] = e₁ ≠ 0`) that is
not isomorphic to $\mathcal{L}_2$ (`IsEmpty` of any `TernaryOmegaLieIso` to `L2Bracket ω`). -/
theorem exists_nontrivial_dim2_not_iso_L2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (Fin 2 → ℂ) _ _ (L2DegBracket ω) ∧
      (∃ x y z : Fin 2 → ℂ, (L2DegBracket ω).bracket x y z ≠ 0) ∧
      IsEmpty (@TernaryOmegaLieIso (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
        (L2DegBracket ω) _ _ (L2Bracket ω)) := by
  refine ⟨isTernaryOmegaLieAlgebra_L2Deg hω, ⟨![1, 0], ![0, 1], ![1, 0], ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · intro h0
    have h1 := congrFun h0 1
    simp [TernaryBracket.bracket] at h1
  · let e₀ : Fin 2 → ℂ := ![1, 0]
    let e₁ : Fin 2 → ℂ := ![0, 1]
    obtain ⟨u₀, hu₀⟩ := φ.surjective e₀
    obtain ⟨u₁, hu₁⟩ := φ.surjective e₁
    have hbr1 : (L2Bracket ω).bracket e₀ e₁ e₀ = e₁ := L2Bracket_e0_e1_e0 ω
    have hbr0 : (L2Bracket ω).bracket e₁ e₀ e₁ = e₀ := L2Bracket_e1_e0_e1 ω
    have hφ1 : φ ((L2DegBracket ω).bracket u₀ u₁ u₀) = e₁ := by
      have h := @TernaryOmegaLieIso.map_bracket' _ _ _ _ (L2DegBracket ω) _ _ (L2Bracket ω)
        φ u₀ u₁ u₀
      dsimp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe] at h
      rw [hu₀, hu₁, hbr1] at h
      exact h
    have hφ0 : φ ((L2DegBracket ω).bracket u₁ u₀ u₁) = e₀ := by
      have h := @TernaryOmegaLieIso.map_bracket' _ _ _ _ (L2DegBracket ω) _ _ (L2Bracket ω)
        φ u₁ u₀ u₁
      dsimp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe] at h
      rw [hu₀, hu₁, hbr0] at h
      exact h
    have hspan : ∀ v : Fin 2 → ℂ, v 0 = 0 → v = v 1 • e₁ := by
      intro v hv0
      ext i
      fin_cases i <;> simp [e₁, hv0]
    set c₁ : ℂ := ((L2DegBracket ω).bracket u₀ u₁ u₀) 1
    set c₂ : ℂ := ((L2DegBracket ω).bracket u₁ u₀ u₁) 1
    have hv1 : (L2DegBracket ω).bracket u₀ u₁ u₀ = c₁ • e₁ :=
      hspan _ (by simp [TernaryBracket.bracket])
    have hv0 : (L2DegBracket ω).bracket u₁ u₀ u₁ = c₂ • e₁ :=
      hspan _ (by simp [TernaryBracket.bracket])
    have heq1 : c₁ • φ e₁ = e₁ := by
      rw [← φ.map_smul, ← hv1, hφ1]
    have heq0 : c₂ • φ e₁ = e₀ := by
      rw [← φ.map_smul, ← hv0, hφ0]
    have hrel : c₂ • e₁ = c₁ • e₀ := by
      calc
        c₂ • e₁ = c₂ • (c₁ • φ e₁) := by rw [heq1]
        _ = c₁ • (c₂ • φ e₁) := by rw [smul_comm]
        _ = c₁ • e₀ := by rw [heq0]
    have hc1 : c₁ = 0 := by
      have h0 := congrFun hrel 0
      simpa [e₀, e₁] using h0.symm
    have he10 : e₁ = 0 := by
      rw [← heq1, hc1, zero_smul]
    have h10 := congrFun he10 1
    simp [e₁] at h10

end Papers.arxiv_2409_02557
