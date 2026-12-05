module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.ReducedDensity
public import Papers.arxiv_2411_02473.MatrixBackground
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Purification of Density Matrices and Invariance of Multipartite Schmidt Decomposability

Formalizes Section 6 of `arXiv:2411.02473v5` inside `Papers.«arxiv-2411.02473»` under standard
Lean axioms:
1. Existence of a purification `ψ : α × R → ℂ` for any density matrix `ρ : Matrix α α ℂ` whenever
   `ρ.rank ≤ Fintype.card R` (in particular for `Fintype.card α ≤ Fintype.card R` and `R = α`).
2. Unitary and isometric equivalence of purifications (`thm:twopure`): any two
   purifications of `ρ` on the same ancilla space are related by `(I ⊗ U)` for `U ∈ U(R)`, and
   any two purifications on ancillas `R₁`, `R₂` with `Fintype.card R₁ ≤ Fintype.card R₂` are
   related by an isometry `V : Matrix R₂ R₁ ℂ` (`Vᴴ * V = 1`).
3. Invariance of Schmidt decomposability and Schmidt number across all purifications of a
   multipartite state `ρ`, yielding the uniform dichotomy that either every purification of `ρ` is
   Schmidt decomposable or none is.
4. Genuine domain witnesses: every purification of `mixedBellDiagDensity` is Schmidt decomposable
   (via an explicit GHZ purification), whereas every purification of `pureDensity wState` is not
   Schmidt decomposable.

## Main declarations

- `rank_eq_card_supportIdx`, `isNormalizedVec_of_isPurification`: support-rank formula and
  automatic normalization of purifications.
- `exists_isPurification_of_card_ge_rank`, `exists_isPurification_of_card_le`,
  `exists_isPurification_self`: existence of purifications.
- `ancillaUnitaryAct`, `ancillaIsoAct`, `ancillaUnitaryAct_eq_ancillaIsoAct`,
  `ancillaIsoAct_one`, `ancillaIsoAct_mul`, `ancillaIsoAct_conjTranspose_eq`,
  `isPurification_ancillaIsoAct`, `isPurification_ancillaUnitaryAct`: unitary and isometric
  ancilla actions preserving purifications (with `_def`/`_apply` API lemmas).
- `exists_unitaryGroup_eq_ancillaUnitaryAct_of_isPurification`,
  `exists_isometry_eq_ancillaIsoAct_of_isPurification`: equal- and unequal-dimension purification
  equivalence (`thm:twopure`).
- `purificationEquiv`, `purificationState`, `purificationState_symm`,
  `isNormalizedVec_purificationState_iff`, `hasSchmidtDecompOfRank_ancillaIsoAct`,
  `hasSchmidtDecompOfRank_ancillaIsoAct_iff`, `hasSchmidtDecompOfRank_ancillaUnitaryAct_iff`,
  `isSchmidtDecomposable_purificationState_iff_of_eq`, `schmidtNumber_purificationState_eq_of_eq`,
  `isSchmidtDecomposable_purificationState_iff`, `schmidtNumber_purificationState_eq`,
  `purification_isSchmidtDecomposable_dichotomy`: invariance of Schmidt decomposability and
  Schmidt number across purifications.
- `mixedBellDiagDensity`, `isDensityMatrix_mixedBellDiagDensity`, `ghzPurification`,
  `isPurification_ghzPurification`, `hasSchmidtDecompOfRank_purificationState_ghzPurification`,
  `isSchmidtDecomposable_of_isPurification_mixedBellDiagDensity`,
  `isDensityMatrix_pureDensity_wState`,
  `not_isSchmidtDecomposable_purificationState_of_not_isSchmidtDecomposable`,
  `not_isSchmidtDecomposable_of_isPurification_wState`: mixed-Bell and `|W⟩`-state purification
  witnesses.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): Section 6 (lines 682–717). The unequal-ancilla-dimension case
  of Lemma 3 (`\label{thm:twopure}`) is additionally stated in sharp isometric form `Vᴴ * V = 1`.
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix

/-! ### Private matrix, indicator, and Fin-cast helpers -/

private theorem unitary_mul_conjTranspose' {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.prop

private theorem conjTranspose_mul_unitary' {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop

private theorem transpose_conjTranspose_mul_self' {m n : Type*} [Fintype m]
    (A : Matrix m n ℂ) : (Aᴴ * A)ᵀ = Aᵀ * (Aᵀ)ᴴ := by
  ext j l; simp [Matrix.mul_apply, mul_comm]

private theorem partialTraceRight_pureDensity_eq_mul_conjTranspose {α R : Type*} [Fintype R]
    (ψ : α × R → ℂ) :
    Matrix.partialTraceRight (pureDensity ψ) =
      (Matrix.of fun a r ↦ ψ (a, r)) * (Matrix.of fun a r ↦ ψ (a, r))ᴴ := by
  ext a b; simp [Matrix.partialTraceRight_apply, Matrix.mul_apply]

private theorem eq_zero_of_mul_conjTranspose_eq_zero {α R : Type*} [Fintype R]
    {X : Matrix α R ℂ} (hX : X * Xᴴ = 0) : X = 0 := by
  ext a r
  have hdiag : ((X * Xᴴ) a a).re = 0 := by rw [hX]; simp
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ r' : R, Complex.normSq (X a r') = 0 := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj] using hdiag
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ Complex.normSq_nonneg _).mp hsum r
      (Finset.mem_univ r))

private theorem embedding_indicator_mul_conjTranspose {A B : Type*} [Fintype B]
    [DecidableEq A] [DecidableEq B] (ι : A ↪ B) :
    (Matrix.of fun a b ↦ if b = ι a then (1 : ℂ) else 0) *
      (Matrix.of fun a b ↦ if b = ι a then (1 : ℂ) else 0)ᴴ = 1 := by
  ext a₁ a₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (b : B) :
      (if b = ι a₁ then (1 : ℂ) else 0) * star (if b = ι a₂ then (1 : ℂ) else 0) =
        if b = ι a₁ then (if a₁ = a₂ then 1 else 0) else 0 := by
    by_cases h1 : b = ι a₁
    · by_cases h2 : b = ι a₂
      · have heq : a₁ = a₂ := ι.injective (h1.symm.trans h2)
        subst heq; simp [h1]
      · have hne : a₁ ≠ a₂ := fun heq ↦ h2 (heq ▸ h1)
        simp [h1, hne]
    · simp [h1]
  simp_rw [Matrix.conjTranspose_apply, Matrix.of_apply, hterm]
  simp

private theorem embedding_conjTranspose_mul_indicator {A B : Type*} [Fintype B]
    [DecidableEq A] [DecidableEq B] (ι : A ↪ B) :
    (Matrix.of fun b a ↦ if b = ι a then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun b a ↦ if b = ι a then (1 : ℂ) else 0) = 1 := by
  ext a₁ a₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (b : B) :
      star (if b = ι a₁ then (1 : ℂ) else 0) * (if b = ι a₂ then (1 : ℂ) else 0) =
        if b = ι a₁ then (if a₁ = a₂ then 1 else 0) else 0 := by
    by_cases h1 : b = ι a₁
    · by_cases h2 : b = ι a₂
      · have heq : a₁ = a₂ := ι.injective (h1.symm.trans h2)
        subst heq; simp [h1]
      · have hne : a₁ ≠ a₂ := fun heq ↦ h2 (heq ▸ h1)
        simp [h1, hne]
    · simp [h1]
  simp_rw [Matrix.conjTranspose_apply, Matrix.of_apply, hterm]
  simp

private theorem dotProduct_star_mulVec_mulVec_of_isometry {R₁ R₂ : Type*}
    [Fintype R₁] [DecidableEq R₁] [Fintype R₂] {V : Matrix R₂ R₁ ℂ} (hV : Vᴴ * V = 1)
    (x y : R₁ → ℂ) :
    dotProduct (star (V.mulVec x)) (V.mulVec y) = dotProduct (star x) y := by
  have hstep :
      dotProduct (star (V.mulVec x)) (V.mulVec y) =
        dotProduct (star x) ((Vᴴ * V).mulVec y) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁' _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring
  rw [hstep, hV, Matrix.one_mulVec]

/-! ### 1. Existence of purification for any density matrix -/

/-- The rank of a positive semidefinite matrix `ρ` equals the cardinality of its
positive-eigenvalue support index `Matrix.SupportIdx hρ`. -/
theorem rank_eq_card_supportIdx {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    ρ.rank = Fintype.card (Matrix.SupportIdx hρ) := by
  classical
  have hSρ_rank : (Matrix.supportState hρ).rank = Fintype.card (Matrix.SupportIdx hρ) := by
    rw [Matrix.supportState_eq_diagonal hρ, Matrix.rank_diagonal]
    simp [fun k : Matrix.SupportIdx hρ ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt k.2)]
  have hle1 : ρ.rank ≤ (Matrix.supportState hρ).rank := by
    conv_lhs => rw [← Matrix.supportIsometry_conj_supportState hρ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle2 : (Matrix.supportState hρ).rank ≤ ρ.rank := by
    rw [Matrix.supportState_def]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm (hle1.trans hSρ_rank.le) (hSρ_rank.symm.le.trans hle2)

/-- Every purification `ψ : α × R → ℂ` of a density matrix `ρ` is automatically normalized. -/
theorem isNormalizedVec_of_isPurification {α R : Type*} [Fintype α] [Fintype R]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) {ψ : α × R → ℂ}
    (hpur : IsPurification ρ ψ) : IsNormalizedVec ψ := by
  rw [isNormalizedVec_iff]
  have htr : (stateNormSq ψ : ℂ) = 1 := by
    rw [← trace_pureDensity, ← Matrix.trace_partialTraceRight (pureDensity ψ),
      (isPurification_iff _ _).mp hpur, hρ.trace]
  exact Complex.ofReal_injective (by simpa using htr)

/-- Existence of a purification `ψ : α × R → ℂ` of any density matrix `ρ` whenever the ancilla
dimension satisfies `ρ.rank ≤ Fintype.card R`. -/
theorem exists_isPurification_of_card_ge_rank {α R : Type*} [Fintype α] [Fintype R]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) (hrank : ρ.rank ≤ Fintype.card R) :
    ∃ ψ : α × R → ℂ, IsNormalizedVec ψ ∧ IsPurification ρ ψ := by
  classical
  have hpsd := hρ.posSemidef
  have hrcard : Fintype.card (Matrix.SupportIdx hpsd) ≤ Fintype.card R := by
    simpa [rank_eq_card_supportIdx hpsd] using hrank
  let ι : Matrix.SupportIdx hpsd ↪ R :=
    (Fintype.equivFin (Matrix.SupportIdx hpsd)).toEmbedding.trans
      ((Fin.castLEEmb hrcard).trans (Fintype.equivFin R).symm.toEmbedding)
  let Vρ := Matrix.supportIsometry hpsd
  let D : Matrix (Matrix.SupportIdx hpsd) (Matrix.SupportIdx hpsd) ℂ :=
    Matrix.diagonal fun k ↦ (Real.sqrt (hpsd.isHermitian.eigenvalues k.1) : ℂ)
  let E : Matrix (Matrix.SupportIdx hpsd) R ℂ := Matrix.of fun k r' ↦ if r' = ι k then 1 else 0
  let M : Matrix α R ℂ := Vρ * D * E
  let ψ : α × R → ℂ := fun p ↦ M p.1 p.2
  have hEE : E * Eᴴ = 1 := embedding_indicator_mul_conjTranspose ι
  have hDD : D * Dᴴ = Matrix.supportState hpsd := by
    rw [Matrix.supportState_eq_diagonal]
    have hDstar : Dᴴ = D := by
      ext k₁ k₂
      by_cases h : k₁ = k₂
      · subst h; simp [D]
      · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
    rw [hDstar, Matrix.diagonal_mul_diagonal]
    ext k₁ k₂
    by_cases h : k₁ = k₂
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt k₁.2)]
      norm_cast
    · simp [h]
  have hpur : IsPurification ρ ψ := by
    rw [isPurification_iff, partialTraceRight_pureDensity_eq_mul_conjTranspose]
    change M * Mᴴ = ρ
    calc M * Mᴴ
        = Vρ * D * (E * Eᴴ) * Dᴴ * Vρᴴ := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vρ * (D * Dᴴ) * Vρᴴ := by rw [hEE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hDD, Matrix.supportIsometry_conj_supportState hpsd]
  exact ⟨ψ, isNormalizedVec_of_isPurification hρ hpur, hpur⟩

/-- Existence of a purification `ψ : α × R → ℂ` whenever `Fintype.card α ≤ Fintype.card R`. -/
theorem exists_isPurification_of_card_le {α R : Type*} [Fintype α] [Fintype R]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) (hle : Fintype.card α ≤ Fintype.card R) :
    ∃ ψ : α × R → ℂ, IsNormalizedVec ψ ∧ IsPurification ρ ψ := by
  classical
  have hrank : ρ.rank ≤ Fintype.card R :=
    (rank_eq_card_supportIdx hρ.posSemidef).symm ▸ (Fintype.card_subtype_le _).trans hle
  exact exists_isPurification_of_card_ge_rank hρ hrank

/-- Existence of a purification `ψ : α × α → ℂ` on a matching copy of the system space `α`. -/
theorem exists_isPurification_self {α : Type*} [Fintype α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∃ ψ : α × α → ℂ, IsNormalizedVec ψ ∧ IsPurification ρ ψ :=
  exists_isPurification_of_card_le hρ le_rfl

/-! ### 2. Unitary and isometric equivalence of purifications (`thm:twopure`) -/

/-- Action of an ancilla unitary `U ∈ U(R)` on the ancilla subsystem `R` of `ψ : α × R → ℂ`,
corresponding to `(I ⊗ U) |ψ⟩`. -/
def ancillaUnitaryAct {α R : Type*} [Fintype R] [DecidableEq R] (U : Matrix.unitaryGroup R ℂ)
    (ψ : α × R → ℂ) : α × R → ℂ :=
  fun p ↦ ∑ r', (U : Matrix R R ℂ) p.2 r' * ψ (p.1, r')

/-- Definitional expansion of `ancillaUnitaryAct`. -/
theorem ancillaUnitaryAct_def {α R : Type*} [Fintype R] [DecidableEq R]
    (U : Matrix.unitaryGroup R ℂ) (ψ : α × R → ℂ) :
    ancillaUnitaryAct U ψ = fun p ↦ ∑ r', (U : Matrix R R ℂ) p.2 r' * ψ (p.1, r') := by rfl

/-- Entrywise evaluation of `ancillaUnitaryAct`. -/
@[simp, grind =]
theorem ancillaUnitaryAct_apply {α R : Type*} [Fintype R] [DecidableEq R]
    (U : Matrix.unitaryGroup R ℂ) (ψ : α × R → ℂ) (p : α × R) :
    ancillaUnitaryAct U ψ p = ∑ r', (U : Matrix R R ℂ) p.2 r' * ψ (p.1, r') := by rfl

/-- Action of a linear/isometric ancilla matrix `V : Matrix R₂ R₁ ℂ` on the ancilla subsystem of
`ψ : α × R₁ → ℂ`, corresponding to `(I ⊗ V) |ψ⟩`. -/
def ancillaIsoAct {α R₁ R₂ : Type*} [Fintype R₁] (V : Matrix R₂ R₁ ℂ)
    (ψ : α × R₁ → ℂ) : α × R₂ → ℂ :=
  fun p ↦ ∑ r₁, V p.2 r₁ * ψ (p.1, r₁)

/-- Definitional expansion of `ancillaIsoAct`. -/
theorem ancillaIsoAct_def {α R₁ R₂ : Type*} [Fintype R₁] (V : Matrix R₂ R₁ ℂ)
    (ψ : α × R₁ → ℂ) :
    ancillaIsoAct V ψ = fun p ↦ ∑ r₁, V p.2 r₁ * ψ (p.1, r₁) := by rfl

/-- Entrywise evaluation of `ancillaIsoAct`. -/
@[simp, grind =]
theorem ancillaIsoAct_apply {α R₁ R₂ : Type*} [Fintype R₁] (V : Matrix R₂ R₁ ℂ)
    (ψ : α × R₁ → ℂ) (p : α × R₂) :
    ancillaIsoAct V ψ p = ∑ r₁, V p.2 r₁ * ψ (p.1, r₁) := by rfl

/-- `ancillaUnitaryAct U` agrees with `ancillaIsoAct (U : Matrix R R ℂ)`. -/
theorem ancillaUnitaryAct_eq_ancillaIsoAct {α R : Type*} [Fintype R] [DecidableEq R]
    (U : Matrix.unitaryGroup R ℂ) (ψ : α × R → ℂ) :
    ancillaUnitaryAct U ψ = ancillaIsoAct (U : Matrix R R ℂ) ψ := by rfl

/-- Identity matrix acts trivially under `ancillaIsoAct`. -/
@[simp]
theorem ancillaIsoAct_one {α R : Type*} [Fintype R] [DecidableEq R] (ψ : α × R → ℂ) :
    ancillaIsoAct (1 : Matrix R R ℂ) ψ = ψ := by
  ext ⟨a, r⟩; simp [ancillaIsoAct_apply, Matrix.one_apply]

/-- Functoriality of `ancillaIsoAct` under matrix multiplication. -/
theorem ancillaIsoAct_mul {α R₁ R₂ R₃ : Type*} [Fintype R₁] [Fintype R₂]
    (W : Matrix R₃ R₂ ℂ) (V : Matrix R₂ R₁ ℂ) (ψ : α × R₁ → ℂ) :
    ancillaIsoAct (W * V) ψ = ancillaIsoAct W (ancillaIsoAct V ψ) := by
  ext ⟨a, r₃⟩
  simp only [ancillaIsoAct_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring

/-- Left cancellation of an isometric ancilla map `V` via `Vᴴ`: if `Vᴴ * V = 1` and
`ψ₂ = ancillaIsoAct V ψ₁`, then `ψ₁ = ancillaIsoAct Vᴴ ψ₂`. -/
theorem ancillaIsoAct_conjTranspose_eq {α R₁ R₂ : Type*} [Fintype R₁] [DecidableEq R₁]
    [Fintype R₂] {V : Matrix R₂ R₁ ℂ} (hV : Vᴴ * V = 1) {ψ₁ : α × R₁ → ℂ}
    {ψ₂ : α × R₂ → ℂ} (h : ψ₂ = ancillaIsoAct V ψ₁) :
    ψ₁ = ancillaIsoAct Vᴴ ψ₂ := by
  rw [h, ← ancillaIsoAct_mul, hV, ancillaIsoAct_one]

/-- Every isometric ancilla map `V` (`Vᴴ * V = 1`) preserves purifications of `ρ`. -/
theorem isPurification_ancillaIsoAct {α R₁ R₂ : Type*} [Fintype R₁] [DecidableEq R₁]
    [Fintype R₂] {ρ : Matrix α α ℂ} {V : Matrix R₂ R₁ ℂ} (hV : Vᴴ * V = 1)
    {ψ : α × R₁ → ℂ} (hpur : IsPurification ρ ψ) :
    IsPurification ρ (ancillaIsoAct V ψ) := by
  let M : Matrix α R₁ ℂ := Matrix.of fun a r₁ ↦ ψ (a, r₁)
  have hM : (Matrix.of fun a r₂ ↦ ancillaIsoAct V ψ (a, r₂)) = M * Vᵀ := by
    ext a r₂; simp [M, ancillaIsoAct_apply, Matrix.mul_apply, mul_comm]
  have hVT : Vᵀ * (Vᵀ)ᴴ = 1 := by
    rw [← transpose_conjTranspose_mul_self' V, hV, Matrix.transpose_one]
  rw [isPurification_iff, partialTraceRight_pureDensity_eq_mul_conjTranspose, hM,
    Matrix.conjTranspose_mul]
  calc M * Vᵀ * ((Vᵀ)ᴴ * Mᴴ)
      = M * (Vᵀ * (Vᵀ)ᴴ) * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = M * Mᴴ := by rw [hVT, Matrix.mul_one]
    _ = Matrix.partialTraceRight (pureDensity ψ) :=
        (partialTraceRight_pureDensity_eq_mul_conjTranspose ψ).symm
    _ = ρ := (isPurification_iff _ _).mp hpur

/-- Every ancilla unitary `U ∈ U(R)` preserves purifications of `ρ`. -/
theorem isPurification_ancillaUnitaryAct {α R : Type*} [Fintype R] [DecidableEq R]
    {ρ : Matrix α α ℂ} (U : Matrix.unitaryGroup R ℂ) {ψ : α × R → ℂ}
    (hpur : IsPurification ρ ψ) :
    IsPurification ρ (ancillaUnitaryAct U ψ) := by
  rw [ancillaUnitaryAct_eq_ancillaIsoAct]
  exact isPurification_ancillaIsoAct (conjTranspose_mul_unitary' U) hpur

private theorem exists_orthonormal_support_factor {α R : Type*} [Fintype α] [DecidableEq α]
    [Fintype R] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) {ψ : α × R → ℂ}
    (hpur : IsPurification ρ ψ) :
    ∃ W : Matrix (Matrix.SupportIdx hρ) R ℂ,
      W * Wᴴ = 1 ∧
      ∀ a r, ψ (a, r) = (Matrix.supportIsometry hρ *
        (Matrix.diagonal fun k : Matrix.SupportIdx hρ ↦
          (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ)) * W) a r := by
  let Vρ := Matrix.supportIsometry hρ
  let Dsqrt : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ)
  let M : Matrix α R ℂ := Matrix.of fun a r ↦ ψ (a, r)
  have hMM : M * Mᴴ = ρ :=
    (partialTraceRight_pureDensity_eq_mul_conjTranspose ψ).symm.trans
      ((isPurification_iff _ _).mp hpur)
  let P : Matrix α α ℂ := 1 - Vρ * Vρᴴ
  have hP_herm : Pᴴ = P := by simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hP_mul : P * M = 0 := by
    refine eq_zero_of_mul_conjTranspose_eq_zero ?_
    calc (P * M) * (P * M)ᴴ
        = P * (M * Mᴴ) * Pᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (P * ρ) * Pᴴ := by rw [hMM]
      _ = 0 := by rw [Matrix.one_sub_supportIsometry_mul_conjTranspose_mul hρ, Matrix.zero_mul]
  have hM_fac : M = Vρ * (Vρᴴ * M) :=
    sub_eq_zero.mp (by simpa [P, Matrix.sub_mul, Matrix.mul_assoc] using hP_mul)
  let lam : Matrix.SupportIdx hρ → ℝ := fun k ↦ hρ.isHermitian.eigenvalues k.1
  let Dinv : Matrix (Matrix.SupportIdx hρ) (Matrix.SupportIdx hρ) ℂ :=
    Matrix.diagonal fun k ↦ ((Real.sqrt (lam k))⁻¹ : ℂ)
  let W : Matrix (Matrix.SupportIdx hρ) R ℂ := Dinv * (Vρᴴ * M)
  have hDinv_conj : Dinvᴴ = Dinv := by
    ext k₁ k₂; by_cases h : k₁ = k₂ <;> simp [Dinv, Matrix.conjTranspose_apply, h, eq_comm]
  have hD_mul : Dsqrt * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext k₁ k₂
    by_cases h : k₁ = k₂
    · subst h
      have hsq : (Real.sqrt (lam k₁) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr k₁.2))
      simp only [lam, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [mul_inv_cancel₀ hsq]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hW : W * Wᴴ = 1 := by
    have hA : (Vρᴴ * M) * (Vρᴴ * M)ᴴ = Matrix.supportState hρ := by
      calc (Vρᴴ * M) * (Vρᴴ * M)ᴴ
          = Vρᴴ * (M * Mᴴ) * Vρ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = Vρᴴ * ρ * Vρ := by rw [hMM]
        _ = Matrix.supportState hρ := by rw [Matrix.supportState_def]
    calc W * Wᴴ
        = Dinv * ((Vρᴴ * M) * (Vρᴴ * M)ᴴ) * Dinvᴴ := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dinv * Matrix.supportState hρ * Dinv := by rw [hA, hDinv_conj]
      _ = Matrix.diagonal (fun k ↦ ((Real.sqrt (lam k))⁻¹ : ℂ) * (lam k : ℂ) *
            ((Real.sqrt (lam k))⁻¹ : ℂ)) := by
          rw [Matrix.supportState_eq_diagonal, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]; rfl
      _ = 1 := by
          ext k₁ k₂
          by_cases h : k₁ = k₂
          · subst h
            have hsq : (Real.sqrt (lam k₁) : ℂ) * (Real.sqrt (lam k₁) : ℂ) = (lam k₁ : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt k₁.2)]
            have hne : (Real.sqrt (lam k₁) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr k₁.2))
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            rw [← hsq]; field_simp [hne]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  refine ⟨W, hW, fun a r ↦ ?_⟩
  change M a r = (Vρ * Dsqrt * W) a r
  calc M a r
      = (Vρ * (Vρᴴ * M)) a r := by rw [← hM_fac]
    _ = (Vρ * (Dsqrt * Dinv) * (Vρᴴ * M)) a r := by rw [hD_mul, Matrix.mul_one]
    _ = (Vρ * Dsqrt * W) a r := by simp only [W, Matrix.mul_assoc]

/-- Equal-ancilla unitary equivalence of purifications (`thm:twopure`): if `ψ₁` and `ψ₂`
both purify `ρ` on the same ancilla space `R`, then `ψ₁ = (I ⊗ U) ψ₂` for some `U ∈ U(R)`. -/
theorem exists_unitaryGroup_eq_ancillaUnitaryAct_of_isPurification
    {α R : Type*} [Finite α] [Fintype R] [DecidableEq R]
    {ρ : Matrix α α ℂ} {ψ₁ ψ₂ : α × R → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) :
    ∃ U : Matrix.unitaryGroup R ℂ, ψ₁ = ancillaUnitaryAct U ψ₂ := by
  have : Fintype α := Fintype.ofFinite α
  classical
  have hρ : ρ.PosSemidef := by
    rw [← (isPurification_iff _ _).mp h₁]
    exact (posSemidef_pureDensity ψ₁).partialTraceRight
  obtain ⟨W₁, hW₁, hψ₁⟩ := exists_orthonormal_support_factor hρ h₁
  obtain ⟨W₂, hW₂, hψ₂⟩ := exists_orthonormal_support_factor hρ h₂
  let r₀ := Fintype.card (Matrix.SupportIdx hρ)
  let e : Fin r₀ ≃ Matrix.SupportIdx hρ := (Fintype.equivFin (Matrix.SupportIdx hρ)).symm
  let v₁ : Fin r₀ → R → ℂ := fun a r ↦ star (W₁ (e a) r)
  let v₂ : Fin r₀ → R → ℂ := fun a r ↦ star (W₂ (e a) r)
  have hv₁ : IsOrthonormalVecFamily v₁ := by
    rw [isOrthonormalVecFamily_iff]; intro a b
    simpa [v₁, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      e.apply_eq_iff_eq] using congr_fun₂ hW₁ (e a) (e b)
  have hv₂ : IsOrthonormalVecFamily v₂ := by
    rw [isOrthonormalVecFamily_iff]; intro a b
    simpa [v₂, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      e.apply_eq_iff_eq] using congr_fun₂ hW₂ (e a) (e b)
  obtain ⟨Q, hQ⟩ := exists_unitaryGroup_map_orthonormal hv₁ hv₂
  let Umat : Matrix R R ℂ := ((Q : Matrix R R ℂ)ᴴ)ᵀ
  have hUmem : Umat ∈ Matrix.unitaryGroup R ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    calc Umat * star Umat
        = ((Q : Matrix R R ℂ)ᴴ)ᵀ * (Q : Matrix R R ℂ)ᵀ := by
          congr 1; ext i j; simp [Umat]
      _ = ((Q : Matrix R R ℂ) * (Q : Matrix R R ℂ)ᴴ)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [unitary_mul_conjTranspose' Q, Matrix.transpose_one]
  refine ⟨⟨Umat, hUmem⟩, ?_⟩
  ext ⟨a, r⟩
  rw [hψ₁ a r, ancillaUnitaryAct_apply]
  have hW_map : ∀ k : Matrix.SupportIdx hρ, ∑ r' : R, Umat r r' * W₂ k r' = W₁ k r := by
    intro k
    simpa [Umat, v₁, v₂, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', e.apply_symm_apply] using
      congrArg star (congr_fun (hQ (e.symm k)) r)
  let VD := Matrix.supportIsometry hρ *
    Matrix.diagonal fun k ↦ (Real.sqrt (hρ.isHermitian.eigenvalues k.1) : ℂ)
  have hsum₂ : ∀ r' : R, ψ₂ (a, r') = ∑ k : Matrix.SupportIdx hρ, VD a k * W₂ k r' := by
    intro r'; rw [hψ₂ a r', Matrix.mul_apply]
  simp_rw [hsum₂, Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change VD a k * W₁ k r = ∑ r' : R, Umat r r' * (VD a k * W₂ k r')
  calc VD a k * W₁ k r
      = VD a k * ∑ r' : R, Umat r r' * W₂ k r' := by rw [hW_map k]
    _ = ∑ r' : R, Umat r r' * (VD a k * W₂ k r') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r' _ ↦ by ring

/-- Unequal-ancilla isometric equivalence of purifications (`thm:twopure`): if `ψ₁` on
`α × R₁` and `ψ₂` on `α × R₂` both purify `ρ` and `Fintype.card R₁ ≤ Fintype.card R₂`, then
there exists an isometry `V : Matrix R₂ R₁ ℂ` (`Vᴴ * V = 1`) with `ψ₂ = ancillaIsoAct V ψ₁`
(and hence `ψ₁ = ancillaIsoAct Vᴴ ψ₂`). -/
theorem exists_isometry_eq_ancillaIsoAct_of_isPurification
    {α R₁ R₂ : Type*} [Finite α] [Fintype R₁] [DecidableEq R₁] [Fintype R₂]
    {ρ : Matrix α α ℂ} {ψ₁ : α × R₁ → ℂ} {ψ₂ : α × R₂ → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂)
    (hle : Fintype.card R₁ ≤ Fintype.card R₂) :
    ∃ V : Matrix R₂ R₁ ℂ, Vᴴ * V = 1 ∧ ψ₂ = ancillaIsoAct V ψ₁ := by
  classical
  let ι : R₁ ↪ R₂ :=
    (Fintype.equivFin R₁).toEmbedding.trans
      ((Fin.castLEEmb hle).trans (Fintype.equivFin R₂).symm.toEmbedding)
  let J : Matrix R₂ R₁ ℂ := Matrix.of fun r₂ r₁ ↦ if r₂ = ι r₁ then 1 else 0
  have hJJ : Jᴴ * J = 1 := embedding_conjTranspose_mul_indicator ι
  obtain ⟨U, hU⟩ := exists_unitaryGroup_eq_ancillaUnitaryAct_of_isPurification
    h₂ (isPurification_ancillaIsoAct hJJ h₁)
  refine ⟨(U : Matrix R₂ R₂ ℂ) * J, ?_, ?_⟩
  · calc ((U : Matrix R₂ R₂ ℂ) * J)ᴴ * ((U : Matrix R₂ R₂ ℂ) * J)
        = Jᴴ * ((U : Matrix R₂ R₂ ℂ)ᴴ * (U : Matrix R₂ R₂ ℂ)) * J := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [conjTranspose_mul_unitary' U, Matrix.mul_one, hJJ]
  · rw [hU, ancillaUnitaryAct_eq_ancillaIsoAct, ← ancillaIsoAct_mul]

/-! ### 3. Invariant Schmidt decomposability of purifications -/

/-- Canonical equivalence splitting a purified `(n + 1)`-partite configuration on
`Fin.snoc (α := fun _ ↦ ℕ) d dR` into the `n`-partite configuration and `Fin dR`. -/
def purificationEquiv {n : ℕ} (d : Fin n → ℕ) (dR : ℕ) :
    (∀ k : Fin (n + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR k)) ≃
      (∀ j : Fin n, Fin (d j)) × Fin dR where
  toFun x :=
    (fun j ↦ Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j) (x j.castSucc),
     Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR d) (x (Fin.last n)))
  invFun p :=
    Fin.lastCases
      (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR d).symm p.2)
      (fun j ↦ Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j).symm (p.1 j))
  left_inv x := by
    funext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
  right_inv p := by
    ext j <;> simp

/-- Evaluation of the first projection of `purificationEquiv`. -/
@[simp, grind =]
theorem purificationEquiv_apply_fst {n : ℕ} (d : Fin n → ℕ) (dR : ℕ)
    (x : ∀ k : Fin (n + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR k)) (j : Fin n) :
    (purificationEquiv d dR x).1 j =
      Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j) (x j.castSucc) := by rfl

/-- Evaluation of the second projection of `purificationEquiv`. -/
@[simp, grind =]
theorem purificationEquiv_apply_snd {n : ℕ} (d : Fin n → ℕ) (dR : ℕ)
    (x : ∀ k : Fin (n + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR k)) :
    (purificationEquiv d dR x).2 =
      Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR d) (x (Fin.last n)) := by rfl

/-- Evaluation of `(purificationEquiv d dR).symm` on `j.castSucc`. -/
@[simp, grind =]
theorem purificationEquiv_symm_castSucc {n : ℕ} (d : Fin n → ℕ) (dR : ℕ)
    (p : (∀ j : Fin n, Fin (d j)) × Fin dR) (j : Fin n) :
    (purificationEquiv d dR).symm p j.castSucc =
      Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j).symm (p.1 j) := by
  simp [purificationEquiv]

/-- Evaluation of `(purificationEquiv d dR).symm` on `Fin.last n`. -/
@[simp, grind =]
theorem purificationEquiv_symm_last {n : ℕ} (d : Fin n → ℕ) (dR : ℕ)
    (p : (∀ j : Fin n, Fin (d j)) × Fin dR) :
    (purificationEquiv d dR).symm p (Fin.last n) =
      Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR d).symm p.2 := by
  simp [purificationEquiv]

/-- View an ancilla-coupled state `ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ` as an
`(n + 1)`-partite state on `Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR k)`. -/
def purificationState {n : ℕ} {d : Fin n → ℕ} {dR : ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ) :
    (∀ k : Fin (n + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR k)) → ℂ :=
  fun x ↦ ψ (purificationEquiv d dR x)

/-- Definitional expansion of `purificationState`. -/
theorem purificationState_def {n : ℕ} {d : Fin n → ℕ} {dR : ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ) :
    purificationState ψ = fun x ↦ ψ (purificationEquiv d dR x) := by rfl

/-- Entrywise evaluation of `purificationState`. -/
@[simp, grind =]
theorem purificationState_apply {n : ℕ} {d : Fin n → ℕ} {dR : ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ)
    (x : ∀ k : Fin (n + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR k)) :
    purificationState ψ x = ψ (purificationEquiv d dR x) := by rfl

/-- Evaluation of `purificationState` on `(purificationEquiv d dR).symm (y, r)`. -/
theorem purificationState_symm {n : ℕ} {d : Fin n → ℕ} {dR : ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ)
    (y : ∀ j : Fin n, Fin (d j)) (r : Fin dR) :
    purificationState ψ ((purificationEquiv d dR).symm (y, r)) = ψ (y, r) := by
  simp [purificationState_apply]

/-- `purificationState ψ` is normalized if and only if `ψ` is normalized. -/
theorem isNormalizedVec_purificationState_iff {n : ℕ} {d : Fin n → ℕ} {dR : ℕ}
    (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ) :
    IsNormalizedVec (purificationState ψ) ↔ IsNormalizedVec ψ := by
  simp only [isNormalizedVec_iff, stateNormSq_apply, purificationState_apply]
  rw [Equiv.sum_comp (purificationEquiv d dR) (fun p ↦ ‖ψ p‖ ^ 2)]

private theorem isOrthonormalVecFamily_finCast_iff {r m₁ m₂ : ℕ} (h : m₁ = m₂)
    (u : Fin r → Fin m₁ → ℂ) :
    IsOrthonormalVecFamily (fun l (i : Fin m₂) ↦ u l (Fin.cast h.symm i)) ↔
      IsOrthonormalVecFamily u := by
  subst h; rfl

private theorem isOrthonormalVecFamily_finCast_iff' {r m₁ m₂ : ℕ} (h : m₂ = m₁)
    (u : Fin r → Fin m₁ → ℂ) :
    IsOrthonormalVecFamily (fun l (i : Fin m₂) ↦ u l (Fin.cast h i)) ↔
      IsOrthonormalVecFamily u := by
  subst h; rfl

private theorem sum_fin_cast_val {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : ℕ → ℂ) :
    (∑ i : Fin m₂, f i.1) = ∑ i : Fin m₁, f i.1 := by
  subst h; rfl

private theorem prod_colFamily_conjTranspose_mul_self_prefix {n r : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} {dR : ℕ}
    (u : ∀ k : Fin (n + 1), Fin r → Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR k) → ℂ)
    (hu : ∀ k, IsOrthonormalVecFamily (u k)) :
    let P : Matrix (∀ j : Fin n, Fin (d j)) (Fin r) ℂ :=
      Matrix.of fun y l ↦ ∏ j : Fin n, u j.castSucc l
        (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j).symm (y j))
    Pᴴ * P = 1 := by
  intro P
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib, Matrix.one_apply]
  rw [← Fintype.prod_sum (fun (j : Fin n) (y : Fin (d j)) ↦
    star (u j.castSucc l₁ (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j).symm y)) *
      u j.castSucc l₂ (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j).symm y))]
  have hfac : ∀ j : Fin n,
      (∑ y : Fin (d j),
        star (u j.castSucc l₁ (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j).symm y)) *
          u j.castSucc l₂ (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j).symm y)) =
        if l₁ = l₂ then (1 : ℂ) else 0 := by
    intro j
    have hu' := (isOrthonormalVecFamily_finCast_iff
      (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR d j) (u j.castSucc)).mpr (hu j.castSucc)
    simpa [dotProduct] using (isOrthonormalVecFamily_iff _).mp hu' l₁ l₂
  simp_rw [hfac]
  by_cases hl : l₁ = l₂
  · simp [hl]
  · simp only [hl, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl

/-- Forward preservation of positive-coefficient Schmidt rank under any ancilla isometry
`V : Matrix (Fin dR₂) (Fin dR₁) ℂ` (`Vᴴ * V = 1`). -/
theorem hasSchmidtDecompOfRank_ancillaIsoAct {n dR₁ dR₂ r : ℕ} {d : Fin n → ℕ}
    {V : Matrix (Fin dR₂) (Fin dR₁) ℂ} (hV : Vᴴ * V = 1)
    {ψ₁ : (∀ j : Fin n, Fin (d j)) × Fin dR₁ → ℂ}
    {ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR₂ → ℂ}
    (hψ : ψ₂ = ancillaIsoAct V ψ₁)
    (hr : HasSchmidtDecompOfRank (purificationState ψ₁) r) :
    HasSchmidtDecompOfRank (purificationState ψ₂) r := by
  obtain ⟨lam, u, hlam, hu, hdecomp⟩ := (hasSchmidtDecompOfRank_iff _ _).mp hr
  let u₂ : ∀ k : Fin (n + 1), Fin r → Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR₂ k) → ℂ :=
    Fin.lastCases
      (fun l i₂ ↦
        V.mulVec (fun i₁ ↦ u (Fin.last n) l
          (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR₁ d).symm i₁))
          (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR₂ d) i₂))
      (fun j l i ↦ u j.castSucc l
        (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₁ d j).symm
          (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₂ d j) i)))
  refine (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam, u₂, hlam, fun k ↦ ?_, fun x ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · have hbase : IsOrthonormalVecFamily (fun l ↦ V.mulVec fun i₁ ↦ u (Fin.last n) l
          (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR₁ d).symm i₁)) := by
        rw [isOrthonormalVecFamily_iff]; intro a b
        rw [dotProduct_star_mulVec_mulVec_of_isometry hV]
        have hu_last := (isOrthonormalVecFamily_finCast_iff
          (Fin.snoc_last (α := fun _ ↦ ℕ) dR₁ d) (u (Fin.last n))).mpr (hu (Fin.last n))
        exact (isOrthonormalVecFamily_iff _).mp hu_last a b
      simpa [u₂, Fin.lastCases_last] using
        (isOrthonormalVecFamily_finCast_iff'
          (Fin.snoc_last (α := fun _ ↦ ℕ) dR₂ d) _).mpr hbase
    · have hu_j := (isOrthonormalVecFamily_finCast_iff
        (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₁ d j) (u j.castSucc)).mpr (hu j.castSucc)
      simpa [u₂, Fin.lastCases_castSucc] using
        (isOrthonormalVecFamily_finCast_iff'
          (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₂ d j) _).mpr hu_j
  · rw [purificationState_apply, hψ, ancillaIsoAct_apply]
    let y := (purificationEquiv d dR₂ x).1
    let r₂ := (purificationEquiv d dR₂ x).2
    have hψ₁ : ∀ r₁ : Fin dR₁,
        ψ₁ (y, r₁) = ∑ l : Fin r, (lam l : ℂ) *
          (∏ j : Fin n, u j.castSucc l
            (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₁ d j).symm (y j))) *
          u (Fin.last n) l (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR₁ d).symm r₁) := by
      intro r₁
      have hx := hdecomp ((purificationEquiv d dR₁).symm (y, r₁))
      rw [purificationState_symm] at hx
      rw [hx]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      simp [mul_assoc]
    change ∑ r₁ : Fin dR₁, V r₂ r₁ * ψ₁ (y, r₁) = _
    simp_rw [hψ₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    have hprod_eq :
        (∏ j : Fin n, u₂ j.castSucc l (x j.castSucc)) =
          ∏ j : Fin n, u j.castSucc l
            (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₁ d j).symm (y j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [u₂, y, Fin.lastCases_castSucc]
    have hlast_eq :
        u₂ (Fin.last n) l (x (Fin.last n)) =
          ∑ r₁ : Fin dR₁, V r₂ r₁ *
            u (Fin.last n) l (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR₁ d).symm r₁) := by
      simp [u₂, r₂, Fin.lastCases_last, Matrix.mulVec, dotProduct]
    rw [hprod_eq, hlast_eq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₁ _ ↦ by ring

/-- When `1 ≤ n`, isometric ancilla embeddings `V : Matrix (Fin dR₂) (Fin dR₁) ℂ` (`Vᴴ * V = 1`)
preserve `HasSchmidtDecompOfRank` in both directions. -/
theorem hasSchmidtDecompOfRank_ancillaIsoAct_iff {n dR₁ dR₂ r : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} {V : Matrix (Fin dR₂) (Fin dR₁) ℂ} (hV : Vᴴ * V = 1)
    {ψ₁ : (∀ j : Fin n, Fin (d j)) × Fin dR₁ → ℂ}
    {ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR₂ → ℂ}
    (hψ : ψ₂ = ancillaIsoAct V ψ₁) :
    HasSchmidtDecompOfRank (purificationState ψ₁) r ↔
      HasSchmidtDecompOfRank (purificationState ψ₂) r := by
  refine ⟨hasSchmidtDecompOfRank_ancillaIsoAct hV hψ, fun hr ↦ ?_⟩
  obtain ⟨lam, u, hlam, hu, hdecomp⟩ := (hasSchmidtDecompOfRank_iff _ _).mp hr
  let M₁ : Matrix (∀ j : Fin n, Fin (d j)) (Fin dR₁) ℂ := Matrix.of fun y r₁ ↦ ψ₁ (y, r₁)
  let M₂ : Matrix (∀ j : Fin n, Fin (d j)) (Fin dR₂) ℂ := Matrix.of fun y r₂ ↦ ψ₂ (y, r₂)
  have hM₂_eq : M₂ᵀ = V * M₁ᵀ := by
    ext r₂ y; simp [M₁, M₂, hψ, ancillaIsoAct_apply, Matrix.mul_apply]
  have hM₁_eq : M₁ᵀ = Vᴴ * M₂ᵀ := by
    rw [hM₂_eq, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hkill : (1 - V * Vᴴ) * M₂ᵀ = 0 := by
    rw [hM₂_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc V (Vᴴ) (V * M₁ᵀ),
      ← Matrix.mul_assoc Vᴴ V M₁ᵀ, hV, Matrix.one_mul, sub_self]
  let B : Matrix (Fin dR₂) (Fin r) ℂ :=
    Matrix.of fun r₂ l ↦
      u (Fin.last n) l (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR₂ d).symm r₂)
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun l ↦ (lam l : ℂ)
  let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun l ↦ (lam l : ℂ)⁻¹
  let P : Matrix (∀ j : Fin n, Fin (d j)) (Fin r) ℂ :=
    Matrix.of fun y l ↦ ∏ j : Fin n,
      u j.castSucc l (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₂ d j).symm (y j))
  have hBB : Bᴴ * B = 1 := by
    have hu_last := (isOrthonormalVecFamily_finCast_iff
      (Fin.snoc_last (α := fun _ ↦ ℕ) dR₂ d) (u (Fin.last n))).mpr (hu (Fin.last n))
    ext l₁ l₂
    simpa [B, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using
      (isOrthonormalVecFamily_iff _).mp hu_last l₁ l₂
  have hPPT : Pᵀ * (Pᵀ)ᴴ = 1 := by
    rw [← transpose_conjTranspose_mul_self' P,
      prod_colFamily_conjTranspose_mul_self_prefix hn u hu, Matrix.transpose_one]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext l₁ l₂
    by_cases h : l₁ = l₂
    · subst h; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam l₁)))]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hM₂_fac : M₂ᵀ = B * D * Pᵀ := by
    rw [Matrix.mul_assoc]
    ext r₂ y
    have hx := hdecomp ((purificationEquiv d dR₂).symm (y, r₂))
    rw [purificationState_symm] at hx
    change ψ₂ (y, r₂) = ∑ l : Fin r, B r₂ l * (D * Pᵀ) l y
    rw [hx]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    simp only [D, Matrix.diagonal_mul, Matrix.transpose_apply, P, B, Matrix.of_apply,
      purificationEquiv_symm_castSucc, purificationEquiv_symm_last]
    ring
  have hkillB : (1 - V * Vᴴ) * B = 0 := by
    calc (1 - V * Vᴴ) * B
        = (1 - V * Vᴴ) * B * (D * (Pᵀ * (Pᵀ)ᴴ) * Dinv) := by
          rw [hPPT, Matrix.mul_one, hDDinv, Matrix.mul_one]
      _ = ((1 - V * Vᴴ) * (B * D * Pᵀ)) * (Pᵀ)ᴴ * Dinv := by simp only [Matrix.mul_assoc]
      _ = ((1 - V * Vᴴ) * M₂ᵀ) * (Pᵀ)ᴴ * Dinv := by rw [← hM₂_fac]
      _ = 0 := by rw [hkill, Matrix.zero_mul, Matrix.zero_mul]
  have hVV_B : V * (Vᴴ * B) = B :=
    (sub_eq_zero.mp (by simpa [Matrix.sub_mul, Matrix.mul_assoc] using hkillB)).symm
  let B₁ : Matrix (Fin dR₁) (Fin r) ℂ := Vᴴ * B
  have hB₁_ortho : B₁ᴴ * B₁ = 1 := by
    calc B₁ᴴ * B₁
        = Bᴴ * (V * (Vᴴ * B)) := by
          simp only [B₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [hVV_B, hBB]
  let u₁ : ∀ k : Fin (n + 1), Fin r → Fin (Fin.snoc (α := fun _ ↦ ℕ) d dR₁ k) → ℂ :=
    Fin.lastCases
      (fun l i₁ ↦ B₁ (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) dR₁ d) i₁) l)
      (fun j l i ↦ u j.castSucc l
        (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₂ d j).symm
          (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₁ d j) i)))
  refine (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam, u₁, hlam, fun k ↦ ?_, fun x ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · have hB₁_fam : IsOrthonormalVecFamily (fun l r₁ ↦ B₁ r₁ l) := by
        rw [isOrthonormalVecFamily_iff]; intro a b
        simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congr_fun₂ hB₁_ortho a b
      simpa [u₁, Fin.lastCases_last] using
        (isOrthonormalVecFamily_finCast_iff'
          (Fin.snoc_last (α := fun _ ↦ ℕ) dR₁ d) (fun l r₁ ↦ B₁ r₁ l)).mpr hB₁_fam
    · have hu_j := (isOrthonormalVecFamily_finCast_iff
        (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₂ d j) (u j.castSucc)).mpr (hu j.castSucc)
      simpa [u₁, Fin.lastCases_castSucc] using
        (isOrthonormalVecFamily_finCast_iff'
          (Fin.snoc_castSucc (α := fun _ ↦ ℕ) dR₁ d j) _).mpr hu_j
  · rw [purificationState_apply]
    let y := (purificationEquiv d dR₁ x).1
    let r₁ := (purificationEquiv d dR₁ x).2
    have hM₁_fac : M₁ᵀ = B₁ * (D * Pᵀ) := by
      rw [hM₁_eq, hM₂_fac]; simp only [B₁, Matrix.mul_assoc]
    have hentry := congr_fun₂ hM₁_fac r₁ y
    change ψ₁ (y, r₁) = ∑ l : Fin r, B₁ r₁ l * (D * Pᵀ) l y at hentry
    change ψ₁ (y, r₁) = _
    rw [hentry]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    have hprod_eq : (∏ j : Fin n, u₁ j.castSucc l (x j.castSucc)) = P y l := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [u₁, y, Fin.lastCases_castSucc]
    have hlast_eq : u₁ (Fin.last n) l (x (Fin.last n)) = B₁ r₁ l := by
      simp [u₁, r₁, Fin.lastCases_last]
    rw [hprod_eq, hlast_eq]
    simp only [D, Matrix.diagonal_mul, Matrix.transpose_apply]
    ring

/-- Unitary equivalence on equal ancilla spaces preserves `HasSchmidtDecompOfRank` for all `n`. -/
theorem hasSchmidtDecompOfRank_ancillaUnitaryAct_iff {n dR r : ℕ} {d : Fin n → ℕ}
    (U : Matrix.unitaryGroup (Fin dR) ℂ)
    {ψ₁ ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ}
    (hψ : ψ₁ = ancillaUnitaryAct U ψ₂) :
    HasSchmidtDecompOfRank (purificationState ψ₁) r ↔
      HasSchmidtDecompOfRank (purificationState ψ₂) r := by
  have hU₁ : (U : Matrix (Fin dR) (Fin dR) ℂ)ᴴ * (U : Matrix (Fin dR) (Fin dR) ℂ) = 1 :=
    conjTranspose_mul_unitary' U
  have hU₂ : ((star U : Matrix.unitaryGroup (Fin dR) ℂ) : Matrix (Fin dR) (Fin dR) ℂ)ᴴ *
      ((star U : Matrix.unitaryGroup (Fin dR) ℂ) : Matrix (Fin dR) (Fin dR) ℂ) = 1 :=
    conjTranspose_mul_unitary' (star U)
  have hψ' : ψ₂ = ancillaIsoAct
      ((star U : Matrix.unitaryGroup (Fin dR) ℂ) : Matrix (Fin dR) (Fin dR) ℂ) ψ₁ :=
    ancillaIsoAct_conjTranspose_eq hU₁ (by simpa [ancillaUnitaryAct_eq_ancillaIsoAct] using hψ)
  exact ⟨hasSchmidtDecompOfRank_ancillaIsoAct hU₂ hψ',
    hasSchmidtDecompOfRank_ancillaIsoAct hU₁ (by
      simpa [ancillaUnitaryAct_eq_ancillaIsoAct] using hψ)⟩

private theorem schmidtNumber_eq_of_rank_iff {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    {φ₁ : (∀ k, Fin (d₁ k)) → ℂ} {φ₂ : (∀ k, Fin (d₂ k)) → ℂ}
    (hs₁ : IsSchmidtDecomposable φ₁)
    (hiff : ∀ r, HasSchmidtDecompOfRank φ₁ r ↔ HasSchmidtDecompOfRank φ₂ r) :
    schmidtNumber φ₁ = schmidtNumber φ₂ := by
  have hs₂ : IsSchmidtDecomposable φ₂ := by
    obtain ⟨r, hr⟩ := (isSchmidtDecomposable_iff _).mp hs₁
    exact (isSchmidtDecomposable_iff _).mpr ⟨r, (hiff r).mp hr⟩
  exact le_antisymm
    (schmidtNumber_le_of_hasSchmidtDecompOfRank
      ((hiff _).mpr (hasSchmidtDecompOfRank_schmidtNumber hs₂)))
    (schmidtNumber_le_of_hasSchmidtDecompOfRank
      ((hiff _).mp (hasSchmidtDecompOfRank_schmidtNumber hs₁)))

/-- Equal-ancilla invariance of Schmidt decomposability for purifications of `ρ`. -/
theorem isSchmidtDecomposable_purificationState_iff_of_eq {n dR : ℕ} {d : Fin n → ℕ}
    {ρ : Matrix (∀ j : Fin n, Fin (d j)) (∀ j : Fin n, Fin (d j)) ℂ}
    {ψ₁ ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) :
    IsSchmidtDecomposable (purificationState ψ₁) ↔
      IsSchmidtDecomposable (purificationState ψ₂) := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_eq_ancillaUnitaryAct_of_isPurification h₁ h₂
  simp only [isSchmidtDecomposable_iff]
  exact exists_congr fun r ↦ hasSchmidtDecompOfRank_ancillaUnitaryAct_iff U hU

/-- Equal-ancilla invariance of `schmidtNumber` for Schmidt-decomposable purifications of `ρ`. -/
theorem schmidtNumber_purificationState_eq_of_eq {n dR : ℕ} {d : Fin n → ℕ}
    {ρ : Matrix (∀ j : Fin n, Fin (d j)) (∀ j : Fin n, Fin (d j)) ℂ}
    {ψ₁ ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂)
    (hs₁ : IsSchmidtDecomposable (purificationState ψ₁)) :
    schmidtNumber (purificationState ψ₁) = schmidtNumber (purificationState ψ₂) := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_eq_ancillaUnitaryAct_of_isPurification h₁ h₂
  exact schmidtNumber_eq_of_rank_iff hs₁ fun r ↦ hasSchmidtDecompOfRank_ancillaUnitaryAct_iff U hU

private theorem isSchmidtDecomposable_zero_rank {n : ℕ} {d : Fin n → ℕ} :
    HasSchmidtDecompOfRank (0 : (∀ k : Fin n, Fin (d k)) → ℂ) 0 :=
  (hasSchmidtDecompOfRank_iff _ _).mpr
    ⟨Fin.elim0, fun _ ↦ Fin.elim0, fun l ↦ Fin.elim0 l,
      fun _ ↦ (isOrthonormalVecFamily_iff _).mpr (fun a ↦ Fin.elim0 a), fun _ ↦ by simp⟩

private theorem isSchmidtDecomposable_fin_one {d : Fin 1 → ℕ}
    (φ : (∀ k : Fin 1, Fin (d k)) → ℂ) : IsSchmidtDecomposable φ := by
  classical
  by_cases hz : φ = 0
  · rw [hz]; exact (isSchmidtDecomposable_iff _).mpr ⟨0, isSchmidtDecomposable_zero_rank⟩
  · exact (isSchmidtDecomposable_iff _).mpr ⟨1, hasSchmidtDecompOfRank_one_of_ne_zero hz⟩

private theorem isSchmidtDecomposable_purificationState_iff_of_le {n dR₁ dR₂ : ℕ}
    {d : Fin n → ℕ}
    {ρ : Matrix (∀ j : Fin n, Fin (d j)) (∀ j : Fin n, Fin (d j)) ℂ}
    {ψ₁ : (∀ j : Fin n, Fin (d j)) × Fin dR₁ → ℂ}
    {ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR₂ → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) (hle : dR₁ ≤ dR₂) :
    IsSchmidtDecomposable (purificationState ψ₁) ↔
      IsSchmidtDecomposable (purificationState ψ₂) := by
  obtain ⟨V, hV, hψ⟩ :=
    exists_isometry_eq_ancillaIsoAct_of_isPurification h₁ h₂ (by simpa using hle)
  by_cases hn : 1 ≤ n
  · simp only [isSchmidtDecomposable_iff]
    exact exists_congr fun r ↦ hasSchmidtDecompOfRank_ancillaIsoAct_iff hn hV hψ
  · have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨fun _ ↦ isSchmidtDecomposable_fin_one _, fun _ ↦ isSchmidtDecomposable_fin_one _⟩

/-- Invariance of multipartite Schmidt decomposability across all purifications of `ρ`, even for
arbitrary ancilla dimensions `dR₁` and `dR₂`. -/
theorem isSchmidtDecomposable_purificationState_iff {n dR₁ dR₂ : ℕ} {d : Fin n → ℕ}
    {ρ : Matrix (∀ j : Fin n, Fin (d j)) (∀ j : Fin n, Fin (d j)) ℂ}
    {ψ₁ : (∀ j : Fin n, Fin (d j)) × Fin dR₁ → ℂ}
    {ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR₂ → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) :
    IsSchmidtDecomposable (purificationState ψ₁) ↔
      IsSchmidtDecomposable (purificationState ψ₂) := by
  rcases le_total dR₁ dR₂ with hle | hle
  · exact isSchmidtDecomposable_purificationState_iff_of_le h₁ h₂ hle
  · exact (isSchmidtDecomposable_purificationState_iff_of_le h₂ h₁ hle).symm

private theorem schmidtNumber_purificationState_eq_of_le {n dR₁ dR₂ : ℕ} {d : Fin n → ℕ}
    {ρ : Matrix (∀ j : Fin n, Fin (d j)) (∀ j : Fin n, Fin (d j)) ℂ}
    {ψ₁ : (∀ j : Fin n, Fin (d j)) × Fin dR₁ → ℂ}
    {ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR₂ → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂) (hle : dR₁ ≤ dR₂)
    (hs₁ : IsSchmidtDecomposable (purificationState ψ₁)) :
    schmidtNumber (purificationState ψ₁) = schmidtNumber (purificationState ψ₂) := by
  classical
  obtain ⟨V, hV, hψ⟩ :=
    exists_isometry_eq_ancillaIsoAct_of_isPurification h₁ h₂ (by simpa using hle)
  by_cases hn : 1 ≤ n
  · exact schmidtNumber_eq_of_rank_iff hs₁ fun r ↦
      hasSchmidtDecompOfRank_ancillaIsoAct_iff hn hV hψ
  · have hn0 : n = 0 := by omega
    subst hn0
    have hψ₁ : ψ₁ = ancillaIsoAct Vᴴ ψ₂ := ancillaIsoAct_conjTranspose_eq hV hψ
    have hzero : purificationState ψ₁ = 0 ↔ purificationState ψ₂ = 0 := by
      constructor <;> intro hz
      · funext x
        have hpt : ∀ p, ψ₁ p = 0 := fun ⟨y, r₁⟩ ↦ by
          simpa using congrFun hz ((purificationEquiv d dR₁).symm (y, r₁))
        simp [purificationState_apply, hψ, ancillaIsoAct_apply, hpt]
      · funext x
        have hpt : ∀ p, ψ₂ p = 0 := fun ⟨y, r₂⟩ ↦ by
          simpa using congrFun hz ((purificationEquiv d dR₂).symm (y, r₂))
        simp [purificationState_apply, hψ₁, ancillaIsoAct_apply, hpt]
    by_cases hz₁ : purificationState ψ₁ = 0
    · have hz₂ : purificationState ψ₂ = 0 := hzero.mp hz₁
      rw [Nat.eq_zero_of_le_zero (schmidtNumber_le_of_hasSchmidtDecompOfRank
          (hz₁.symm ▸ isSchmidtDecomposable_zero_rank)),
        Nat.eq_zero_of_le_zero (schmidtNumber_le_of_hasSchmidtDecompOfRank
          (hz₂.symm ▸ isSchmidtDecomposable_zero_rank))]
    · rw [schmidtNumber_eq_one_of_ne_zero hz₁,
        schmidtNumber_eq_one_of_ne_zero (mt hzero.mpr hz₁)]

/-- Invariance of `schmidtNumber` across all Schmidt-decomposable purifications of `ρ` of
arbitrary ancilla dimension. -/
theorem schmidtNumber_purificationState_eq {n dR₁ dR₂ : ℕ} {d : Fin n → ℕ}
    {ρ : Matrix (∀ j : Fin n, Fin (d j)) (∀ j : Fin n, Fin (d j)) ℂ}
    {ψ₁ : (∀ j : Fin n, Fin (d j)) × Fin dR₁ → ℂ}
    {ψ₂ : (∀ j : Fin n, Fin (d j)) × Fin dR₂ → ℂ}
    (h₁ : IsPurification ρ ψ₁) (h₂ : IsPurification ρ ψ₂)
    (hs₁ : IsSchmidtDecomposable (purificationState ψ₁)) :
    schmidtNumber (purificationState ψ₁) = schmidtNumber (purificationState ψ₂) := by
  rcases le_total dR₁ dR₂ with hle | hle
  · exact schmidtNumber_purificationState_eq_of_le h₁ h₂ hle hs₁
  · have hs₂ : IsSchmidtDecomposable (purificationState ψ₂) :=
      (isSchmidtDecomposable_purificationState_iff h₁ h₂).mp hs₁
    exact (schmidtNumber_purificationState_eq_of_le h₂ h₁ hle hs₂).symm

/-- Uniform dichotomy for purifications (Section 6, Theorem): for any multipartite matrix `ρ`,
either every purification of `ρ` is Schmidt decomposable or no purification of `ρ` is Schmidt
decomposable. -/
theorem purification_isSchmidtDecomposable_dichotomy {n : ℕ} {d : Fin n → ℕ}
    (ρ : Matrix (∀ j : Fin n, Fin (d j)) (∀ j : Fin n, Fin (d j)) ℂ) :
    (∀ (dR : ℕ) (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ),
      IsPurification ρ ψ → IsSchmidtDecomposable (purificationState ψ)) ∨
    (∀ (dR : ℕ) (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ),
      IsPurification ρ ψ → ¬ IsSchmidtDecomposable (purificationState ψ)) := by
  classical
  by_cases hex : ∃ (dR : ℕ) (ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ),
      IsPurification ρ ψ ∧ IsSchmidtDecomposable (purificationState ψ)
  · left
    obtain ⟨dR₀, ψ₀, hpur₀, hsd₀⟩ := hex
    intro dR ψ hpur
    exact (isSchmidtDecomposable_purificationState_iff hpur₀ hpur).mp hsd₀
  · right
    push Not at hex
    exact hex

/-! ### 4. Genuine domain witnesses: mixed Bell diagonal state and `|W⟩` state -/

/-- Mixed two-qubit Bell-diagonal density matrix `(1 / 2) (|00⟩⟨00| + |11⟩⟨11|)`. -/
noncomputable def mixedBellDiagDensity :
    Matrix (∀ _ : Fin 2, Fin 2) (∀ _ : Fin 2, Fin 2) ℂ :=
  (2⁻¹ : ℝ) • (pureDensity (compKet (fun _ ↦ 0)) + pureDensity (compKet (fun _ ↦ 1)))

/-- Definitional expansion of `mixedBellDiagDensity`. -/
theorem mixedBellDiagDensity_def :
    mixedBellDiagDensity =
      (2⁻¹ : ℝ) • (pureDensity (compKet (fun _ ↦ 0)) + pureDensity (compKet (fun _ ↦ 1))) := by
  rfl

/-- Entrywise evaluation of `mixedBellDiagDensity`. -/
@[simp, grind =]
theorem mixedBellDiagDensity_apply (x y : ∀ _ : Fin 2, Fin 2) :
    mixedBellDiagDensity x y =
      ((2⁻¹ : ℝ) : ℂ) *
        (pureDensity (compKet (fun _ ↦ 0)) x y + pureDensity (compKet (fun _ ↦ 1)) x y) := by
  simp only [mixedBellDiagDensity_def, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul]

/-- `mixedBellDiagDensity` is a genuine quantum density matrix. -/
theorem isDensityMatrix_mixedBellDiagDensity : mixedBellDiagDensity.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, mixedBellDiagDensity_def]
  refine ⟨((posSemidef_pureDensity _).add (posSemidef_pureDensity _)).smul (by norm_num), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_add, trace_pureDensity, trace_pureDensity,
    (isNormalizedVec_iff _).mp (isNormalizedVec_compKet _),
    (isNormalizedVec_iff _).mp (isNormalizedVec_compKet _)]
  norm_num

/-- Explicit GHZ purification `(1 / √2) (|000⟩ + |111⟩)` of `mixedBellDiagDensity`. -/
noncomputable def ghzPurification : (∀ _ : Fin 2, Fin 2) × Fin 2 → ℂ :=
  fun p ↦ (Real.sqrt 2 : ℂ)⁻¹ *
    (if p.2 = 0 then compKet (fun _ ↦ 0) p.1 else compKet (fun _ ↦ 1) p.1)

/-- Definitional expansion of `ghzPurification`. -/
theorem ghzPurification_def :
    ghzPurification =
      fun p ↦ (Real.sqrt 2 : ℂ)⁻¹ *
        (if p.2 = 0 then compKet (fun _ ↦ 0) p.1 else compKet (fun _ ↦ 1) p.1) := by rfl

/-- Entrywise evaluation of `ghzPurification`. -/
@[simp, grind =]
theorem ghzPurification_apply (p : (∀ _ : Fin 2, Fin 2) × Fin 2) :
    ghzPurification p =
      (Real.sqrt 2 : ℂ)⁻¹ *
        (if p.2 = 0 then compKet (fun _ ↦ 0) p.1 else compKet (fun _ ↦ 1) p.1) := by rfl

private lemma inv_sqrt2_mul_star_inv_sqrt2 :
    (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by
  have hstar : star (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hstar, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `ghzPurification` purifies `mixedBellDiagDensity`. -/
theorem isPurification_ghzPurification :
    IsPurification mixedBellDiagDensity ghzPurification := by
  rw [isPurification_iff]
  ext x y
  simp only [Matrix.partialTraceRight_apply, pureDensity_apply, ghzPurification_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, mixedBellDiagDensity_apply, star_mul']
  have hfac :
      (Real.sqrt 2 : ℂ)⁻¹ * compKet (fun _ ↦ 0) x *
          (star (Real.sqrt 2 : ℂ)⁻¹ * star (compKet (fun _ ↦ 0) y)) +
        (Real.sqrt 2 : ℂ)⁻¹ * compKet (fun _ ↦ 1) x *
          (star (Real.sqrt 2 : ℂ)⁻¹ * star (compKet (fun _ ↦ 1) y)) =
        ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
          (compKet (fun _ ↦ 0) x * star (compKet (fun _ ↦ 0) y) +
            compKet (fun _ ↦ 1) x * star (compKet (fun _ ↦ 1) y)) := by ring
  rw [hfac, inv_sqrt2_mul_star_inv_sqrt2]

/-- `purificationState ghzPurification` admits a rank-2 multipartite Schmidt decomposition. -/
theorem hasSchmidtDecompOfRank_purificationState_ghzPurification :
    HasSchmidtDecompOfRank (purificationState ghzPurification) 2 := by
  let d : Fin 2 → ℕ := fun _ ↦ 2
  let lam : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
  let u : ∀ k : Fin 3, Fin 2 → Fin (Fin.snoc (α := fun _ ↦ ℕ) d 2 k) → ℂ :=
    fun k l i ↦ if (i : ℕ) = (l : ℕ) then 1 else 0
  have hsnoc : ∀ k : Fin 3, Fin.snoc (α := fun _ ↦ ℕ) d 2 k = 2 := by
    intro k; fin_cases k
    · exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) 2 d 0
    · exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) 2 d 1
    · exact Fin.snoc_last (α := fun _ ↦ ℕ) 2 d
  refine (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam, u, fun _ ↦ ?_, fun k ↦ ?_, fun x ↦ ?_⟩
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  · rw [isOrthonormalVecFamily_iff]; intro a b
    rw [dotProduct]
    simp only [Pi.star_apply, u]
    rw [sum_fin_cast_val (hsnoc k).symm
      (fun i ↦ star (if i = (a : ℕ) then (1 : ℂ) else 0) * (if i = (b : ℕ) then 1 else 0)),
      Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp
  · rw [purificationState_apply, ghzPurification_apply]
    simp only [Fin.sum_univ_two, Fin.isValue]
    have hval0 : ((x 0 : Fin (Fin.snoc (α := fun _ ↦ ℕ) d 2 0)) : ℕ) =
        ((purificationEquiv d 2 x).1 0 : ℕ) := by simp
    have hval1 : ((x 1 : Fin (Fin.snoc (α := fun _ ↦ ℕ) d 2 1)) : ℕ) =
        ((purificationEquiv d 2 x).1 1 : ℕ) := by simp
    have hval2 : ((x 2 : Fin (Fin.snoc (α := fun _ ↦ ℕ) d 2 2)) : ℕ) =
        ((purificationEquiv d 2 x).2 : ℕ) := by
      change ((x (Fin.last 2) : _) : ℕ) = _; simp
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [u, lam, hval0, hval1, hval2]
    generalize (purificationEquiv d 2 x).1 = p
    generalize (purificationEquiv d 2 x).2 = c
    have h0 : (p = fun _ ↦ 0) ↔ p 0 = 0 ∧ p 1 = 0 := by
      simp [funext_iff, Fin.forall_fin_two]
    have h1 : (p = fun _ ↦ 1) ↔ p 0 = 1 ∧ p 1 = 1 := by
      simp [funext_iff, Fin.forall_fin_two]
    generalize ha : p 0 = a; generalize hb : p 1 = b
    have hpa : p 0 = a := ha
    have hpb : p 1 = b := hb
    rw [hpa, hpb] at h0 h1
    simp only [compKet_apply, h0, h1]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Complex.ofReal_inv]

/-- Every purification of `mixedBellDiagDensity` is Schmidt decomposable. -/
theorem isSchmidtDecomposable_of_isPurification_mixedBellDiagDensity {dR : ℕ}
    {ψ : (∀ _ : Fin 2, Fin 2) × Fin dR → ℂ}
    (hpur : IsPurification mixedBellDiagDensity ψ) :
    IsSchmidtDecomposable (purificationState ψ) :=
  (isSchmidtDecomposable_purificationState_iff isPurification_ghzPurification hpur).mp
    ((isSchmidtDecomposable_iff _).mpr
      ⟨2, hasSchmidtDecompOfRank_purificationState_ghzPurification⟩)

/-- The pure `|W⟩`-state density matrix `pureDensity wState` is a density matrix. -/
theorem isDensityMatrix_pureDensity_wState : (pureDensity wState).IsDensityMatrix :=
  (isDensityMatrix_pureDensity_iff wState).mpr isNormalizedVec_wState

private theorem hasSchmidtDecompOfRank_of_fin_one_purification {n r : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} {φ : (∀ j : Fin n, Fin (d j)) → ℂ}
    (hr : HasSchmidtDecompOfRank (purificationState (fun p : _ × Fin 1 ↦ φ p.1)) r) :
    HasSchmidtDecompOfRank φ r := by
  obtain ⟨lam, u, hlam, hu, hdecomp⟩ := (hasSchmidtDecompOfRank_iff _ _).mp hr
  have hr_le : r ≤ 1 := card_le_of_isOrthonormalVecFamily
    ((isOrthonormalVecFamily_finCast_iff
      (Fin.snoc_last (α := fun _ ↦ ℕ) 1 d) (u (Fin.last n))).mpr (hu (Fin.last n)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le with rfl | rfl
  · refine (hasSchmidtDecompOfRank_iff _ _).mpr
      ⟨lam, fun _ l ↦ Fin.elim0 l, hlam,
        fun _ ↦ (isOrthonormalVecFamily_iff _).mpr (fun a ↦ Fin.elim0 a), fun y ↦ ?_⟩
    simpa [purificationState_symm] using hdecomp ((purificationEquiv d 1).symm (y, 0))
  · let c : ℂ := u (Fin.last n) 0 (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) 1 d).symm 0)
    have hc_norm : star c * c = 1 := by
      have hu_last := (isOrthonormalVecFamily_finCast_iff
        (Fin.snoc_last (α := fun _ ↦ ℕ) 1 d) (u (Fin.last n))).mpr (hu (Fin.last n))
      simpa [c, dotProduct] using (isOrthonormalVecFamily_iff _).mp hu_last 0 0
    let j₀ : Fin n := ⟨0, hn⟩
    let v : ∀ j : Fin n, Fin 1 → (Fin (d j) → ℂ) := fun j l i ↦
      (if j = j₀ then c else 1) *
        u j.castSucc l (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j).symm i)
    refine (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam, v, hlam, fun j ↦ ?_, fun y ↦ ?_⟩
    · rw [isOrthonormalVecFamily_iff]; intro a b
      cases Subsingleton.elim a 0; cases Subsingleton.elim b 0
      have hu_j := (isOrthonormalVecFamily_finCast_iff
        (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j) (u j.castSucc)).mpr (hu j.castSucc)
      have hdot := (isOrthonormalVecFamily_iff _).mp hu_j 0 0
      simp only [↓reduceIte] at hdot ⊢
      by_cases hj : j = j₀
      · subst hj
        simp only [v, ↓reduceIte, dotProduct, Pi.star_apply, star_mul']
        have hfac :
            (∑ i : Fin (d j₀), star c * star (u j₀.castSucc 0
                (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j₀).symm i)) *
                (c * u j₀.castSucc 0
                  (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j₀).symm i))) =
              (star c * c) * ∑ i : Fin (d j₀), star (u j₀.castSucc 0
                  (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j₀).symm i)) *
                u j₀.castSucc 0
                  (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j₀).symm i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfac, hc_norm, one_mul]
        exact hdot
      · simp only [v, hj, ↓reduceIte, one_mul, dotProduct]; exact hdot
    · have hx := hdecomp ((purificationEquiv d 1).symm (y, 0))
      rw [purificationState_symm] at hx
      rw [hx]
      simp only [Fin.sum_univ_one, Fin.prod_univ_castSucc, purificationEquiv_symm_castSucc,
        purificationEquiv_symm_last]
      have hprod_v :
          (∏ j : Fin n, v j 0 (y j)) =
            c * ∏ j : Fin n, u j.castSucc 0
              (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j).symm (y j)) := by
        simp only [v, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      change (lam 0 : ℂ) * ((∏ j : Fin n, u j.castSucc 0
          (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 d j).symm (y j))) * c) =
        (lam 0 : ℂ) * ∏ j : Fin n, v j 0 (y j)
      rw [hprod_v]; ring

/-- For `1 ≤ n`, if a multipartite state `φ` is not Schmidt decomposable, then NO purification of
`pureDensity φ` is Schmidt decomposable. -/
theorem not_isSchmidtDecomposable_purificationState_of_not_isSchmidtDecomposable
    {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} {φ : (∀ j : Fin n, Fin (d j)) → ℂ}
    (hnot : ¬ IsSchmidtDecomposable φ) {dR : ℕ}
    {ψ : (∀ j : Fin n, Fin (d j)) × Fin dR → ℂ}
    (hpur : IsPurification (pureDensity φ) ψ) :
    ¬ IsSchmidtDecomposable (purificationState ψ) := by
  let ψ₀ : (∀ j : Fin n, Fin (d j)) × Fin 1 → ℂ := fun p ↦ φ p.1
  have hpur₀ : IsPurification (pureDensity φ) ψ₀ := by
    rw [isPurification_iff]; ext a b; simp [ψ₀, Matrix.partialTraceRight_apply]
  intro hsd
  obtain ⟨r, hr⟩ := (isSchmidtDecomposable_iff _).mp
    ((isSchmidtDecomposable_purificationState_iff hpur hpur₀).mp hsd)
  exact hnot ((isSchmidtDecomposable_iff _).mpr
    ⟨r, hasSchmidtDecompOfRank_of_fin_one_purification hn hr⟩)

/-- Every purification of the pure `|W⟩`-state density matrix `pureDensity wState` is NOT Schmidt
decomposable. -/
theorem not_isSchmidtDecomposable_of_isPurification_wState {dR : ℕ}
    {ψ : (Fin 3 → Fin 2) × Fin dR → ℂ}
    (hpur : IsPurification (pureDensity wState) ψ) :
    ¬ IsSchmidtDecomposable (purificationState ψ) :=
  not_isSchmidtDecomposable_purificationState_of_not_isSchmidtDecomposable (by decide : 1 ≤ 3)
    not_isSchmidtDecomposable_wState hpur

end Papers.arxiv_2411_02473
