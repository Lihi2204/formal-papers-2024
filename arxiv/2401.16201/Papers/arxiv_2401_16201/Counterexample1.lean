module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junfeng Liu, "On Invariant subspace for
   hyponormal operators", arXiv:2401.16201, https://arxiv.org/abs/2401.16201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16201.Defs

/-!
# Error 1, Counterexample 1, and Note 1 (Refuting Case 1)

This module formalizes Section 2 (Error 1, Counterexample 1, and Note 1, `main.tex:147-570`) of
Junfeng Liu, *On Invariant subspace for hyponormal operators* (`arXiv:2401.16201`), refuting the
spectral-projection decomposition step in Case 1 of Theorem 3.8 of Mecheri (2022).

## Main declarations

* `Papers.arxiv_2401_16201.seqBasis0`, `Papers.arxiv_2401_16201.seqBasis1`,
  `Papers.arxiv_2401_16201.seqBasis2`: Standard orthonormal basis vectors in `SeqL2 = ℓ²(ℕ, ℂ)`.
* `Papers.arxiv_2401_16201.rankOneCoord0Op`: The bounded rank-one projection `N` on
  `DirectSumSeqL2 n = ℓ² ⊕ ⋯ ⊕ ℓ²` sending `(x₁₁, x₁₂, ..., xₙ₁, ...)` to `(x₁₁, 0, 0, ...)`.
* `Papers.arxiv_2401_16201.diagTwoCoord1Op`: The diagonal operator `T₁₁ = Tₙₙ` on `ℓ²` sending
  `(y₁, y₂, y₃, ...)` to `(0, 2 y₂, 0, ...)`.
* `Papers.arxiv_2401_16201.counterexample1Op`: The block-diagonal upper-triangular operator `T`
  on `DirectSumSeqL2 n` (`n ≥ 2`) with diagonal blocks `(T₁₁, 0, ..., 0, Tₙₙ)`.
* `Papers.arxiv_2401_16201.isStarNormal_rankOneCoord0Op`: Part (a), `N` is self-adjoint and
  normal.
* `Papers.arxiv_2401_16201.spectrum_rankOneCoord0Op`: Part (b), `σ(N) = {0, 1}`.
* `Papers.arxiv_2401_16201.isMHyponormal_diagTwoCoord1Op`: Part (c), `T₁₁` and `Tₙₙ` are normal,
  hyponormal, and `M`-hyponormal.
* `Papers.arxiv_2401_16201.spectrum_diagTwoCoord1Op`: Part (d), `σ(T₁₁) = σ(Tₙₙ) = {0, 2}`.
* `Papers.arxiv_2401_16201.commute_counterexample1Op_rankOneCoord0Op`: Part (e), `T` is a
  non-scalar upper-triangular block operator with `T * N = N * T`.
* `Papers.arxiv_2401_16201.counterexample1_borel_partition_not_subset` and
  `Papers.arxiv_2401_16201.rankOneSpectralProj_singleton_two_eq_zero`: Error 1 & Note 1, showing
  that for the Borel partition `{B₁, B₂} = {{0}, {2}}` of `σ(T₁₁)`, `B₂ ⊈ σ(N)` and the extended
  spectral projection `E({2})` of `N` vanishes (`E({2}) = 0`).

## Source correspondence

* `main.tex:147-551` (Error 1 and Counterexample 1, parts (a)–(e)).
* `main.tex:554-570` (Note 1 on Borel spectral measures on `ℂ`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_16201

open _root_.ContinuousLinearMap _root_.Submodule
open scoped InnerProductSpace

section BasisVectors

/-- First standard basis vector `e₀ = (1, 0, 0, ...)` in `SeqL2 = ℓ²(ℕ, ℂ)`. -/
@[expose] noncomputable def seqBasis0 : SeqL2 :=
  lp.single 2 0 (1 : ℂ)

/-- Unfolding lemma for `seqBasis0`. -/
theorem seqBasis0_def : seqBasis0 = lp.single 2 0 (1 : ℂ) :=
  rfl

@[simp]
theorem seqBasis0_apply_zero : seqBasis0 0 = 1 := by
  simp [seqBasis0_def]

theorem seqBasis0_apply_of_ne {k : ℕ} (hk : k ≠ 0) : seqBasis0 k = 0 := by
  simp [seqBasis0_def, hk]

/-- Second standard basis vector `e₁ = (0, 1, 0, ...)` in `SeqL2 = ℓ²(ℕ, ℂ)`. -/
@[expose] noncomputable def seqBasis1 : SeqL2 :=
  lp.single 2 1 (1 : ℂ)

/-- Unfolding lemma for `seqBasis1`. -/
theorem seqBasis1_def : seqBasis1 = lp.single 2 1 (1 : ℂ) :=
  rfl

theorem seqBasis1_apply_zero : seqBasis1 0 = 0 := by
  simp [seqBasis1_def]

@[simp]
theorem seqBasis1_apply_one : seqBasis1 1 = 1 := by
  simp [seqBasis1_def]

theorem seqBasis1_apply_of_ne {k : ℕ} (hk : k ≠ 1) : seqBasis1 k = 0 := by
  simp [seqBasis1_def, hk]

/-- Third standard basis vector `e₂ = (0, 0, 1, ...)` in `SeqL2 = ℓ²(ℕ, ℂ)`. -/
@[expose] noncomputable def seqBasis2 : SeqL2 :=
  lp.single 2 2 (1 : ℂ)

/-- Unfolding lemma for `seqBasis2`. -/
theorem seqBasis2_def : seqBasis2 = lp.single 2 2 (1 : ℂ) :=
  rfl

@[simp]
theorem seqBasis2_apply_two : seqBasis2 2 = 1 := by
  simp [seqBasis2_def]

theorem seqBasis2_apply_of_ne {k : ℕ} (hk : k ≠ 2) : seqBasis2 k = 0 := by
  simp [seqBasis2_def, hk]

@[simp]
theorem inner_seqBasis0_left (y : SeqL2) : ⟪seqBasis0, y⟫_ℂ = y 0 := by
  rw [seqBasis0, lp.inner_single_left]
  simp

@[simp]
theorem inner_seqBasis1_left (y : SeqL2) : ⟪seqBasis1, y⟫_ℂ = y 1 := by
  rw [seqBasis1, lp.inner_single_left]
  simp

@[simp]
theorem inner_seqBasis2_left (y : SeqL2) : ⟪seqBasis2, y⟫_ℂ = y 2 := by
  rw [seqBasis2, lp.inner_single_left]
  simp

theorem inner_seqBasis0_self : ⟪seqBasis0, seqBasis0⟫_ℂ = 1 := by
  simp [seqBasis0]

theorem inner_seqBasis1_self : ⟪seqBasis1, seqBasis1⟫_ℂ = 1 := by
  simp [seqBasis1]

theorem inner_seqBasis2_self : ⟪seqBasis2, seqBasis2⟫_ℂ = 1 := by
  simp [seqBasis2]

theorem inner_seqBasis0_seqBasis1 : ⟪seqBasis0, seqBasis1⟫_ℂ = 0 := by
  simp [seqBasis1]

theorem inner_seqBasis1_seqBasis0 : ⟪seqBasis1, seqBasis0⟫_ℂ = 0 := by
  simp [seqBasis0]

theorem inner_seqBasis1_seqBasis2 : ⟪seqBasis1, seqBasis2⟫_ℂ = 0 := by
  simp [seqBasis2]

theorem inner_seqBasis0_seqBasis2 : ⟪seqBasis0, seqBasis2⟫_ℂ = 0 := by
  simp [seqBasis2]

theorem seqBasis0_ne_zero : seqBasis0 ≠ 0 := by
  intro h0
  have := inner_seqBasis0_self
  simp [h0] at this

theorem seqBasis1_ne_zero : seqBasis1 ≠ 0 := by
  intro h0
  have := inner_seqBasis1_self
  simp [h0] at this

theorem seqBasis2_ne_zero : seqBasis2 ≠ 0 := by
  intro h0
  have := inner_seqBasis2_self
  simp [h0] at this

/-- Basis vector supported in summand `0`, sequence index `0` of `DirectSumSeqL2 n`. -/
@[expose] noncomputable def directSumBasis00 (n : ℕ) [NeZero n] : DirectSumSeqL2 n :=
  PiLp.single 2 0 seqBasis0

/-- Basis vector supported in summand `0`, sequence index `1` of `DirectSumSeqL2 n`. -/
@[expose] noncomputable def directSumBasis01 (n : ℕ) [NeZero n] : DirectSumSeqL2 n :=
  PiLp.single 2 0 seqBasis1

/-- Basis vector supported in summand `n - 1`, sequence index `1` of `DirectSumSeqL2 n`. -/
@[expose] noncomputable def directSumBasisLast1 (n : ℕ) (hn : 2 ≤ n) : DirectSumSeqL2 n :=
  PiLp.single 2 ⟨n - 1, by omega⟩ seqBasis1

private lemma inner_piLp_single_left {n : ℕ} (i : Fin n) (v : SeqL2) (x : DirectSumSeqL2 n) :
    ⟪PiLp.single 2 i v, x⟫_ℂ = ⟪v, x i⟫_ℂ := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

@[simp]
theorem inner_directSumBasis00_left (n : ℕ) [NeZero n] (x : DirectSumSeqL2 n) :
    ⟪directSumBasis00 n, x⟫_ℂ = (x 0) 0 := by
  rw [directSumBasis00, inner_piLp_single_left, inner_seqBasis0_left]

@[simp]
theorem inner_directSumBasis01_left (n : ℕ) [NeZero n] (x : DirectSumSeqL2 n) :
    ⟪directSumBasis01 n, x⟫_ℂ = (x 0) 1 := by
  rw [directSumBasis01, inner_piLp_single_left, inner_seqBasis1_left]

@[simp]
theorem inner_directSumBasisLast1_left (n : ℕ) (hn : 2 ≤ n) (x : DirectSumSeqL2 n) :
    ⟪directSumBasisLast1 n hn, x⟫_ℂ = (x ⟨n - 1, by omega⟩) 1 := by
  rw [directSumBasisLast1, inner_piLp_single_left, inner_seqBasis1_left]

theorem inner_directSumBasis00_self (n : ℕ) [NeZero n] :
    ⟪directSumBasis00 n, directSumBasis00 n⟫_ℂ = 1 := by
  rw [directSumBasis00, inner_piLp_single_left]
  simp only [PiLp.single_eq_same, inner_seqBasis0_self]

theorem inner_directSumBasis01_self (n : ℕ) [NeZero n] :
    ⟪directSumBasis01 n, directSumBasis01 n⟫_ℂ = 1 := by
  rw [directSumBasis01, inner_piLp_single_left]
  simp only [PiLp.single_eq_same, inner_seqBasis1_self]

theorem inner_directSumBasisLast1_self (n : ℕ) (hn : 2 ≤ n) :
    ⟪directSumBasisLast1 n hn, directSumBasisLast1 n hn⟫_ℂ = 1 := by
  rw [directSumBasisLast1, inner_piLp_single_left]
  simp only [PiLp.single_eq_same, inner_seqBasis1_self]

theorem inner_directSumBasis00_directSumBasis01 (n : ℕ) [NeZero n] :
    ⟪directSumBasis00 n, directSumBasis01 n⟫_ℂ = 0 := by
  rw [directSumBasis00, inner_piLp_single_left]
  simp only [directSumBasis01, PiLp.single_eq_same, inner_seqBasis0_seqBasis1]

theorem inner_directSumBasis01_directSumBasis00 (n : ℕ) [NeZero n] :
    ⟪directSumBasis01 n, directSumBasis00 n⟫_ℂ = 0 := by
  rw [directSumBasis01, inner_piLp_single_left]
  simp only [directSumBasis00, PiLp.single_eq_same, inner_seqBasis1_seqBasis0]

private lemma zero_ne_last_fin {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (0 : Fin n) ≠ ⟨n - 1, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem inner_directSumBasis00_directSumBasisLast1 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ⟪directSumBasis00 n, directSumBasisLast1 n hn⟫_ℂ = 0 := by
  have hne := (zero_ne_last_fin hn).symm
  rw [directSumBasis00, inner_piLp_single_left]
  simp [directSumBasisLast1, hne]

theorem inner_directSumBasisLast1_directSumBasis00 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ⟪directSumBasisLast1 n hn, directSumBasis00 n⟫_ℂ = 0 := by
  have hne := zero_ne_last_fin hn
  rw [directSumBasisLast1, inner_piLp_single_left]
  simp [directSumBasis00, hne]

theorem inner_directSumBasis01_directSumBasisLast1 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ⟪directSumBasis01 n, directSumBasisLast1 n hn⟫_ℂ = 0 := by
  have hne := (zero_ne_last_fin hn).symm
  rw [directSumBasis01, inner_piLp_single_left]
  simp [directSumBasisLast1, hne]

theorem inner_directSumBasisLast1_directSumBasis01 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ⟪directSumBasisLast1 n hn, directSumBasis01 n⟫_ℂ = 0 := by
  have hne := zero_ne_last_fin hn
  rw [directSumBasisLast1, inner_piLp_single_left]
  simp [directSumBasis01, hne]

theorem directSumBasis01_ne_zero (n : ℕ) [NeZero n] : directSumBasis01 n ≠ 0 := by
  intro h0
  have := inner_directSumBasis01_self n
  simp [h0] at this

end BasisVectors

section Counterexample1Operators

/-- The operator `N` on `DirectSumSeqL2 n` (`main.tex:168-216`) projecting onto the first
coordinate of the first `ℓ²` summand: `N x = (x₁₁, 0, 0, ...)`. -/
@[expose] noncomputable def rankOneCoord0Op (n : ℕ) [NeZero n] :
    DirectSumSeqL2 n →L[ℂ] DirectSumSeqL2 n :=
  rankOneOp (directSumBasis00 n) (directSumBasis00 n)

/-- Unfolding lemma for `rankOneCoord0Op`. -/
theorem rankOneCoord0Op_def (n : ℕ) [NeZero n] :
    rankOneCoord0Op n = rankOneOp (directSumBasis00 n) (directSumBasis00 n) :=
  rfl

/-- Pointwise evaluation of `rankOneCoord0Op` (`main.tex:193-216`). -/
@[simp, grind =]
theorem rankOneCoord0Op_apply (n : ℕ) [NeZero n] (x : DirectSumSeqL2 n) :
    rankOneCoord0Op n x = ((x 0) 0) • directSumBasis00 n := by
  simp [rankOneCoord0Op]

/-- The diagonal operator `T₁₁ = Tₙₙ` on `SeqL2` (`main.tex:180-189, 373-395`) mapping
`y = (y₁, y₂, y₃, ...)` to `(0, 2 y₂, 0, ...)`. -/
@[expose] noncomputable def diagTwoCoord1Op : SeqL2 →L[ℂ] SeqL2 :=
  (2 : ℂ) • rankOneOp seqBasis1 seqBasis1

/-- Unfolding lemma for `diagTwoCoord1Op`. -/
theorem diagTwoCoord1Op_def :
    diagTwoCoord1Op = (2 : ℂ) • rankOneOp seqBasis1 seqBasis1 :=
  rfl

/-- Pointwise evaluation of `diagTwoCoord1Op` (`main.tex:373-395`). -/
@[simp, grind =]
theorem diagTwoCoord1Op_apply (y : SeqL2) :
    diagTwoCoord1Op y = (2 * y 1) • seqBasis1 := by
  simp [diagTwoCoord1Op, smul_smul]

/-- The block-diagonal upper-triangular operator `T = diag(T₁₁, 0, ..., 0, Tₙₙ)` on
`DirectSumSeqL2 n` (`n ≥ 2`) from Counterexample 1 (`main.tex:431-466`). -/
@[expose] noncomputable def counterexample1Op (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    DirectSumSeqL2 n →L[ℂ] DirectSumSeqL2 n :=
  (2 : ℂ) • rankOneOp (directSumBasis01 n) (directSumBasis01 n) +
    (2 : ℂ) • rankOneOp (directSumBasisLast1 n hn) (directSumBasisLast1 n hn)

/-- Unfolding lemma for `counterexample1Op`. -/
theorem counterexample1Op_def (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    counterexample1Op n hn =
      (2 : ℂ) • rankOneOp (directSumBasis01 n) (directSumBasis01 n) +
        (2 : ℂ) • rankOneOp (directSumBasisLast1 n hn) (directSumBasisLast1 n hn) :=
  rfl

/-- Pointwise evaluation of `counterexample1Op` (`main.tex:431-466`). -/
@[simp, grind =]
theorem counterexample1Op_apply (n : ℕ) [NeZero n] (hn : 2 ≤ n) (x : DirectSumSeqL2 n) :
    counterexample1Op n hn x =
      (2 * (x 0) 1) • directSumBasis01 n +
        (2 * (x ⟨n - 1, by omega⟩) 1) • directSumBasisLast1 n hn := by
  simp [counterexample1Op, smul_smul]

end Counterexample1Operators

section PartsAToE

/-- Counterexample 1, Part (a) (`main.tex:217-244`): `N* = N`. -/
@[simp]
theorem adjoint_rankOneCoord0Op (n : ℕ) [NeZero n] :
    (rankOneCoord0Op n).adjoint = rankOneCoord0Op n :=
  adjoint_rankOneOp (directSumBasis00 n) (directSumBasis00 n)

/-- Counterexample 1, Part (a) (`main.tex:244`): `N` is self-adjoint. -/
theorem isSelfAdjoint_rankOneCoord0Op (n : ℕ) [NeZero n] :
    IsSelfAdjoint (rankOneCoord0Op n) :=
  adjoint_rankOneCoord0Op n

/-- Counterexample 1, Part (a) (`main.tex:245-295`): `N * N* = N* * N`, so `N` is normal. -/
theorem isStarNormal_rankOneCoord0Op (n : ℕ) [NeZero n] :
    IsStarNormal (rankOneCoord0Op n) :=
  (isSelfAdjoint_rankOneCoord0Op n).isStarNormal

/-- Counterexample 1, Part (b) (`main.tex:297-368`): `σ(N) = {0, 1}`. -/
theorem spectrum_rankOneCoord0Op (n : ℕ) [NeZero n] :
    spectrum ℂ (rankOneCoord0Op n) = {0, 1} := by
  simpa [rankOneCoord0Op] using
    spectrum_smul_rankOneOp_of_inner_eq_one
      (inner_directSumBasis00_self n)
      (inner_directSumBasis00_directSumBasis01 n)
      (directSumBasis01_ne_zero n)
      1

/-- Counterexample 1, Part (c) (`main.tex:396-423`): `T₁₁* = T₁₁`. -/
@[simp]
theorem adjoint_diagTwoCoord1Op : diagTwoCoord1Op.adjoint = diagTwoCoord1Op := by
  rw [diagTwoCoord1Op, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
    ContinuousLinearMap.star_eq_adjoint, adjoint_rankOneOp]
  norm_num

/-- Counterexample 1, Part (c) (`main.tex:423`): `T₁₁` is self-adjoint. -/
theorem isSelfAdjoint_diagTwoCoord1Op : IsSelfAdjoint diagTwoCoord1Op :=
  adjoint_diagTwoCoord1Op

/-- Counterexample 1, Part (c) (`main.tex:423-424`): `T₁₁` (and `Tₙₙ`) is normal. -/
theorem isStarNormal_diagTwoCoord1Op : IsStarNormal diagTwoCoord1Op :=
  isSelfAdjoint_diagTwoCoord1Op.isStarNormal

/-- Counterexample 1, Part (c) (`main.tex:424`): `T₁₁` (and `Tₙₙ`) is hyponormal. -/
theorem isHyponormal_diagTwoCoord1Op : diagTwoCoord1Op.IsHyponormal :=
  isHyponormal_of_isStarNormal isStarNormal_diagTwoCoord1Op

/-- Counterexample 1, Part (c) (`main.tex:424-425`): `T₁₁` and `Tₙₙ` are `M`-hyponormal. -/
theorem isMHyponormal_diagTwoCoord1Op : IsMHyponormal diagTwoCoord1Op :=
  isMHyponormal_of_isStarNormal isStarNormal_diagTwoCoord1Op

/-- Counterexample 1, Part (d) (`main.tex:427`): `σ(T₁₁) = σ(Tₙₙ) = {0, 2}`. -/
theorem spectrum_diagTwoCoord1Op : spectrum ℂ diagTwoCoord1Op = {0, 2} :=
  spectrum_smul_rankOneOp_of_inner_eq_one
    inner_seqBasis1_self
    inner_seqBasis1_seqBasis0
    seqBasis0_ne_zero
    2

/-- Counterexample 1, Part (e) (`main.tex:105-117, 431-466`): `T` is an upper triangular block
operator on `DirectSumSeqL2 n`. -/
theorem isUpperTriangularBlockOp_counterexample1Op (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    IsUpperTriangularBlockOp (counterexample1Op n hn) := by
  intro i j hji v
  have hne0 : i ≠ 0 := by
    intro hi0
    rw [hi0] at hji
    exact Nat.not_lt_zero j.val hji
  by_cases hilast : i = ⟨n - 1, by omega⟩
  · have hj_ne_last : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
      rw [← hilast]
      exact hji.ne'
    simp [counterexample1Op_apply, directSumBasis01, hne0, hj_ne_last]
  · simp [counterexample1Op_apply, directSumBasis01, directSumBasisLast1, hne0, hilast]

/-- Counterexample 1 (`main.tex:105-118`): the `(0, 0)` diagonal block of `T` equals `T₁₁`. -/
theorem counterexample1Op_block00 (n : ℕ) [NeZero n] (hn : 2 ≤ n) (v : SeqL2) :
    counterexample1Op n hn (PiLp.single 2 0 v) 0 = diagTwoCoord1Op v := by
  have h0last := zero_ne_last_fin hn
  simp [counterexample1Op_apply, directSumBasis01, directSumBasisLast1, h0last,
    diagTwoCoord1Op_apply]

/-- Counterexample 1 (`main.tex:105-118`): the `(n - 1, n - 1)` diagonal block of `T` equals
`Tₙₙ = T₁₁`. -/
theorem counterexample1Op_blockLast (n : ℕ) [NeZero n] (hn : 2 ≤ n) (v : SeqL2) :
    counterexample1Op n hn (PiLp.single 2 ⟨n - 1, by omega⟩ v) ⟨n - 1, by omega⟩ =
      diagTwoCoord1Op v := by
  have hlast0 := (zero_ne_last_fin hn).symm
  simp [counterexample1Op_apply, directSumBasis01, directSumBasisLast1, hlast0,
    diagTwoCoord1Op_apply]

/-- Counterexample 1 (`main.tex:103`): `T` is not a scalar multiple of the identity operator. -/
theorem not_isScalarOperator_counterexample1Op (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ (counterexample1Op n hn).IsScalarOperator := by
  rw [ContinuousLinearMap.isScalarOperator_iff]
  rintro ⟨α, hα⟩
  have h00 : counterexample1Op n hn (directSumBasis00 n) =
      (α • (1 : DirectSumSeqL2 n →L[ℂ] DirectSumSeqL2 n)) (directSumBasis00 n) := by
    rw [hα]
  have h01 : counterexample1Op n hn (directSumBasis01 n) =
      (α • (1 : DirectSumSeqL2 n →L[ℂ] DirectSumSeqL2 n)) (directSumBasis01 n) := by
    rw [hα]
  have h0last := zero_ne_last_fin hn
  have hα0 : α = 0 := by
    have hval := congrArg (fun x : DirectSumSeqL2 n ↦ (x 0) 0) h00
    simp [counterexample1Op_apply, directSumBasis00, directSumBasisLast1,
      seqBasis0, seqBasis1, h0last] at hval
    exact hval.symm
  have hval1 := congrArg (fun x : DirectSumSeqL2 n ↦ (x 0) 1) h01
  simp [counterexample1Op_apply, directSumBasis01, directSumBasisLast1, seqBasis1,
    h0last, hα0] at hval1

/-- Counterexample 1, Part (e) (`main.tex:467-541`): `T * N = 0 = N * T`, so `T` and `N`
commute. -/
theorem commute_counterexample1Op_rankOneCoord0Op (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Commute (counterexample1Op n hn) (rankOneCoord0Op n) := by
  have hTN : counterexample1Op n hn * rankOneCoord0Op n = 0 := by
    simp only [counterexample1Op_def, rankOneCoord0Op_def, add_mul, smul_mul_assoc,
      rankOneOp_mul_rankOneOp, inner_directSumBasis01_directSumBasis00,
      inner_directSumBasisLast1_directSumBasis00 n hn, zero_smul, smul_zero, add_zero]
  have hNT : rankOneCoord0Op n * counterexample1Op n hn = 0 := by
    simp only [counterexample1Op_def, rankOneCoord0Op_def, mul_add, mul_smul_comm,
      rankOneOp_mul_rankOneOp, inner_directSumBasis00_directSumBasis01,
      inner_directSumBasis00_directSumBasisLast1 n hn, zero_smul, smul_zero, add_zero]
  exact hTN.trans hNT.symm

end PartsAToE

section Error1AndNote1

/-- Error 1 (`main.tex:543-550`): For the Borel partition `B₁ = {0}`, `B₂ = {2}` of
`σ(T₁₁) = {0, 2}`, the piece `B₂ = {2}` is not a subset of `σ(N) = {0, 1}` and is disjoint from
`σ(N)`. -/
theorem counterexample1_borel_partition_not_subset (n : ℕ) [NeZero n] :
    ({0} : Set ℂ) ∪ {2} = spectrum ℂ diagTwoCoord1Op ∧
      Disjoint ({0} : Set ℂ) {2} ∧
      ¬ (({2} : Set ℂ) ⊆ spectrum ℂ (rankOneCoord0Op n)) ∧
      Disjoint ({2} : Set ℂ) (spectrum ℂ (rankOneCoord0Op n)) := by
  rw [spectrum_diagTwoCoord1Op, spectrum_rankOneCoord0Op]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    simp [or_comm]
  · simp
  · intro hsub
    have hmem : (2 : ℂ) ∈ ({0, 1} : Set ℂ) := hsub (Set.mem_singleton 2)
    simp at hmem
  · simp only [Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num

/-- Spectral projection measure `E(B)` on Borel subsets `B ⊆ ℂ` for the normal rank-one projection
`N` (`main.tex:554-564`): `E(B) = 1_B(1) • N + 1_B(0) • (I - N)`. -/
@[expose] noncomputable def rankOneSpectralProj (n : ℕ) [NeZero n] (B : Set ℂ) :
    DirectSumSeqL2 n →L[ℂ] DirectSumSeqL2 n :=
  B.indicator (fun _ ↦ (1 : ℂ)) 1 • rankOneCoord0Op n +
    B.indicator (fun _ ↦ (1 : ℂ)) 0 •
      ((1 : DirectSumSeqL2 n →L[ℂ] DirectSumSeqL2 n) - rankOneCoord0Op n)

/-- Unfolding lemma for `rankOneSpectralProj`. -/
theorem rankOneSpectralProj_def (n : ℕ) [NeZero n] (B : Set ℂ) :
    rankOneSpectralProj n B =
      B.indicator (fun _ ↦ (1 : ℂ)) 1 • rankOneCoord0Op n +
        B.indicator (fun _ ↦ (1 : ℂ)) 0 •
          ((1 : DirectSumSeqL2 n →L[ℂ] DirectSumSeqL2 n) - rankOneCoord0Op n) :=
  rfl

/-- `E(∅) = 0` (`main.tex:556`). -/
@[simp]
theorem rankOneSpectralProj_empty (n : ℕ) [NeZero n] :
    rankOneSpectralProj n ∅ = 0 := by
  simp [rankOneSpectralProj]

/-- `E(ℂ) = I` (`main.tex:557`). -/
@[simp]
theorem rankOneSpectralProj_univ (n : ℕ) [NeZero n] :
    rankOneSpectralProj n Set.univ = 1 := by
  simp [rankOneSpectralProj]

/-- `E(σ(N)) = I` (`main.tex:563`). -/
theorem rankOneSpectralProj_spectrum (n : ℕ) [NeZero n] :
    rankOneSpectralProj n (spectrum ℂ (rankOneCoord0Op n)) = 1 := by
  rw [spectrum_rankOneCoord0Op]
  simp [rankOneSpectralProj]

/-- `E(B) = E(B ∩ σ(N))` for every subset `B ⊆ ℂ` (`main.tex:564`). -/
theorem rankOneSpectralProj_eq_inter_spectrum (n : ℕ) [NeZero n] (B : Set ℂ) :
    rankOneSpectralProj n B = rankOneSpectralProj n (B ∩ spectrum ℂ (rankOneCoord0Op n)) := by
  rw [spectrum_rankOneCoord0Op]
  have h1 : (B ∩ ({0, 1} : Set ℂ)).indicator (fun _ ↦ (1 : ℂ)) 1 =
      B.indicator (fun _ ↦ (1 : ℂ)) 1 := by
    by_cases hmem : (1 : ℂ) ∈ B <;> simp [hmem]
  have h0 : (B ∩ ({0, 1} : Set ℂ)).indicator (fun _ ↦ (1 : ℂ)) 0 =
      B.indicator (fun _ ↦ (1 : ℂ)) 0 := by
    by_cases hmem : (0 : ℂ) ∈ B <;> simp [hmem]
  simp [rankOneSpectralProj, h1, h0]

/-- Spectral integral identity `(1 : ℂ) • E({1}) + (0 : ℂ) • E({0}) = N` (`main.tex:149, 559`). -/
theorem rankOneSpectralProj_integral (n : ℕ) [NeZero n] :
    (1 : ℂ) • rankOneSpectralProj n {1} + (0 : ℂ) • rankOneSpectralProj n {0} =
      rankOneCoord0Op n := by
  simp [rankOneSpectralProj]

/-- Note 1 (`main.tex:565-569`): For `B₂ = {2}`, `E({2}) = 0`, so `E({2})H = {0}` and
`T₁₁|_{E({2})H} = 0`, rendering `T₁₁ = T₁₁⁰ ⊕ T₁₁¹ = T₁₁⁰ ⊕ 0` trivial. -/
theorem rankOneSpectralProj_singleton_two_eq_zero (n : ℕ) [NeZero n] :
    rankOneSpectralProj n {2} = 0 := by
  simp [rankOneSpectralProj]

/-- Consequence of Note 1 (`main.tex:566`): the spectral subspace `E({2})H` is `{0}`. -/
theorem range_rankOneSpectralProj_singleton_two (n : ℕ) [NeZero n] :
    LinearMap.range (rankOneSpectralProj n {2}).toLinearMap = ⊥ := by
  rw [rankOneSpectralProj_singleton_two_eq_zero]
  simp

end Error1AndNote1

end Papers.arxiv_2401_16201
