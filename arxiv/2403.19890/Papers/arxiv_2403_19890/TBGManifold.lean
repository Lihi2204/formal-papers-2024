module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2403_19890.Ferromagnetism
public import Papers.arxiv_2403_19890.TBGSystems

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hartree-Fock Ground State Manifold: Engine and Spinless Chiral TBG-2

This module develops the spectral decomposition of Hermitian idempotent matrices, the constant-block
Hartree-Fock ground-state characterization, the shared chiral TBG-2 translation-invariance and
Chern-sector decoupling engine, and Theorem 1 (`thm:tbg-2`) for spinless, valleyless chiral TBG-2.

## Main declarations

- `Papers.arxiv_2403_19890.exists_unitary_conj_diagonal_of_hermitian_idempotent`: spectral
  canonical form for Hermitian idempotent complex matrices.
- `Papers.arxiv_2403_19890.finHalfSumEquiv`, `Papers.arxiv_2403_19890.fromBlocks_mem_unitary`:
  block-splitting equivalence `Fin (2 * m) ≃ Fin m ⊕ Fin m` and unitary block-diagonal membership.
- `Papers.arxiv_2403_19890.block_diag_const_isHFGroundState_iff`: ground-state characterization
  for translation-invariant 1-RDMs with constant diagonal block.
- `Papers.arxiv_2403_19890.tbg_translation_invariant_and_chern_comm`,
  `Papers.arxiv_2403_19890.tbg_translation_invariant_and_chern_comm_of_nontrivial`:
  shared chiral TBG-2 translation-invariance and Chern-sector decoupling theorems.
- `Papers.arxiv_2403_19890.tbg2_spinless_ground_states`: Theorem 1 (`thm:tbg-2`).

## Source correspondence

Formalizes Section 5.1 (`thm:tbg-2`) and the common Section 5.1–5.2 reduction engine of
`arXiv:2403.19890v1`.
-/

public section

open QuantumInformation
open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2403_19890

local notation "sqNormC(" v ")" => ((‖v‖ ^ 2 : ℝ) : ℂ)

section LinearAlgebraHelpers

private lemma hermitian_idempotent_eigenvalues_zero_or_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hH : A.IsHermitian) (hI : A * A = A) (i : Fin n) :
    hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
  have h1 : A *ᵥ ⇑(hH.eigenvectorBasis i) = (hH.eigenvalues i : ℂ) • ⇑(hH.eigenvectorBasis i) := by
    simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
  have h2 : A *ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)) = A *ᵥ ⇑(hH.eigenvectorBasis i) := by
    rw [Matrix.mulVec_mulVec, hI]
  rw [h1, Matrix.mulVec_smul, h1, smul_smul] at h2
  have hne : (⇑(hH.eigenvectorBasis i) : Fin n → ℂ) ≠ 0 := fun h0 ↦ by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have hv0 : hH.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
    simp [hv0] at hnorm
  have hsc : ((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) - (hH.eigenvalues i : ℂ)) •
      (⇑(hH.eigenvectorBasis i) : Fin n → ℂ) = 0 := by
    rw [sub_smul, h2, sub_self]
  have hmul := (smul_eq_zero.mp hsc).resolve_right hne
  have hre : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by
    have := congrArg Complex.re hmul
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re] at this
    linarith
  rcases mul_eq_zero.mp hre with h0 | h1'
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1')

/-- Every `n × n` Hermitian idempotent matrix over `ℂ` is unitarily conjugate to a canonical
diagonal projection `diag(1, …, 1, 0, …, 0)` with `r = Tr(A) ≤ n` ones. -/
theorem exists_unitary_conj_diagonal_of_hermitian_idempotent {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hH : A.IsHermitian) (hI : A * A = A) :
    ∃ (r : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ), r ≤ n ∧ A.trace = (r : ℂ) ∧
      A = U.1 * Matrix.diagonal (fun i : Fin n ↦ if i.val < r then (1 : ℂ) else 0) * U.1ᴴ := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i ↦ hH.eigenvalues i = 1)
  have heig : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℂ) =
      fun i ↦ if i ∈ s then (1 : ℂ) else 0 := by
    ext i
    simp only [Function.comp_apply, s, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hermitian_idempotent_eigenvalues_zero_or_one hH hI i with h0 | h1
    · simp [h0]
    · simp [h1]
  let t : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < s.card)
  have ht_card : t.card = s.card := by
    have hsle : s.card ≤ n := by simpa using Finset.card_le_univ s
    let f : Fin s.card → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hsle⟩
    have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)
    have hbij : t = Finset.univ.image f := by
      ext i; simp only [t, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_image_of_injective Finset.univ hf]; simp
  obtain ⟨e₁⟩ := Fintype.truncEquivOfCardEq (by simp [ht_card] : Fintype.card ↥t = Fintype.card ↥s)
  obtain ⟨e₂⟩ := Fintype.truncEquivOfCardEq
    (by simp [ht_card] : Fintype.card ↥(tᶜ) = Fintype.card ↥(sᶜ))
  let σ : Fin n ≃ Fin n :=
    { toFun := fun i ↦ if hi : i ∈ t then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j ↦ if hj : j ∈ s then (e₁.symm ⟨j, hj⟩).1
        else (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ t
        · have hmem : (e₁ ⟨i, hi⟩).1 ∈ s := (e₁ ⟨i, hi⟩).2
          simp only [hi, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨i, hi⟩)
        · have hnot : (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ s :=
            Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp only [hi, ↓reduceDIte, hnot]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨i, Finset.mem_compl.mpr hi⟩)
      right_inv := fun j ↦ by
        by_cases hj : j ∈ s
        · have hmem : (e₁.symm ⟨j, hj⟩).1 ∈ t := (e₁.symm ⟨j, hj⟩).2
          simp only [hj, ↓reduceDIte, hmem]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨j, hj⟩)
        · have hnot : (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ t :=
            Finset.mem_compl.mp (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp only [hj, ↓reduceDIte, hnot]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩) }
  have hσ_mem (i : Fin n) : σ i ∈ s ↔ i.val < s.card := by
    by_cases hi : i ∈ t
    · have hi' : i.val < s.card := (Finset.mem_filter.mp hi).2
      simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte, hi', iff_true]; exact (e₁ ⟨i, hi⟩).2
    · have hi' : ¬ i.val < s.card := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte, hi', iff_false]
      exact Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
  let Pσ : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id σ
  have hPσ_mem : Pσ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    simpa [Pσ, Matrix.unitaryGroup] using
      (Matrix.submatrix_equiv_mem_unitary (A := (1 : Matrix (Fin n) (Fin n) ℂ))
        (e₁ := Equiv.refl (Fin n)) (e₂ := σ)).mpr (one_mem _)
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Pσ,
      Submonoid.mul_mem _ hH.eigenvectorUnitary.2 hPσ_mem⟩
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i : Fin n ↦ if i.val < s.card then (1 : ℂ) else 0)
  have hPσ_conj :
      Pσ * D * Pσᴴ = Matrix.diagonal (fun i : Fin n ↦ if i ∈ s then (1 : ℂ) else 0) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Pσ,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm j)]
    · rw [Finset.sum_eq_single (σ.symm j)]
      · simp only [σ.apply_symm_apply, ↓reduceIte, star_one, mul_one]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, one_mul, D, Matrix.diagonal_apply_eq]
          have hiff : (σ.symm i).val < s.card ↔ i ∈ s := by
            simpa [σ.apply_symm_apply] using (hσ_mem (σ.symm i)).symm
          simp [hiff]
        · simp [hij]
      · intro k _ hk; simp [D, Matrix.diagonal_apply_ne _ hk]
      · simp
    · intro k _ hk
      have hne : j ≠ σ k := fun h ↦ hk (by simp [h])
      simp [hne]
    · simp
  have hA_eq : A = U.1 * D * U.1ᴴ := by
    calc A = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
            hH.spectral_theorem
      _ = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * (Pσ * D * Pσᴴ) *
            (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [heig, hPσ_conj]
      _ = U.1 * D * U.1ᴴ := by simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr : A.trace = (s.card : ℂ) := by
    rw [hA_eq, Matrix.trace_mul_cycle,
      show U.1ᴴ * U.1 = 1 from by simpa [Matrix.star_eq_conjTranspose] using U.2.1,
      Matrix.one_mul, Matrix.trace_diagonal]
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    exact congrArg Nat.cast ht_card
  exact ⟨s.card, U, by simpa using Finset.card_le_univ s, htr, hA_eq⟩

/-- Equivalence `Fin (2 * m) ≃ Fin m ⊕ Fin m` splitting the first `m` and last `m` indices. -/
def finHalfSumEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m where
  toFun i := if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩
  invFun s := match s with
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr b => ⟨m + b.val, by omega⟩
  left_inv i := by
    dsimp only; split_ifs with h
    · ext; rfl
    · ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl a => simp [a.isLt]
    | inr b =>
      dsimp only
      have h : ¬ (m + b.val < m) := by omega
      simp [h]

lemma finHalfSumEquiv_apply (m : ℕ) (i : Fin (2 * m)) :
    finHalfSumEquiv m i =
      if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩ := by rfl

lemma finHalfSumEquiv_symm_inl (m : ℕ) (a : Fin m) :
    (finHalfSumEquiv m).symm (Sum.inl a) = ⟨a.val, by omega⟩ := by rfl

lemma finHalfSumEquiv_symm_inr (m : ℕ) (b : Fin m) :
    (finHalfSumEquiv m).symm (Sum.inr b) = ⟨m + b.val, by omega⟩ := by rfl

/-- Explicit `Fin 4 ≃ Fin 2 ⊕ Fin 2` specialization of `finHalfSumEquiv`. -/
def finHalfSumEquiv2 : Fin 4 ≃ Fin 2 ⊕ Fin 2 := finHalfSumEquiv 2

/-- Explicit `Fin 8 ≃ Fin 4 ⊕ Fin 4` specialization of `finHalfSumEquiv`. -/
def finHalfSumEquiv4 : Fin 8 ≃ Fin 4 ⊕ Fin 4 := finHalfSumEquiv 4

@[simp]
lemma finHalfSumEquiv2_0 : finHalfSumEquiv2 0 = Sum.inl 0 := by decide
@[simp]
lemma finHalfSumEquiv2_1 : finHalfSumEquiv2 1 = Sum.inl 1 := by decide
@[simp]
lemma finHalfSumEquiv2_2 : finHalfSumEquiv2 2 = Sum.inr 0 := by decide
@[simp]
lemma finHalfSumEquiv2_3 : finHalfSumEquiv2 3 = Sum.inr 1 := by decide
@[simp]
lemma finHalfSumEquiv2_symm_inl0 : finHalfSumEquiv2.symm (Sum.inl 0) = 0 := by decide
@[simp]
lemma finHalfSumEquiv2_symm_inl1 : finHalfSumEquiv2.symm (Sum.inl 1) = 1 := by decide
@[simp]
lemma finHalfSumEquiv2_symm_inr0 : finHalfSumEquiv2.symm (Sum.inr 0) = 2 := by decide
@[simp]
lemma finHalfSumEquiv2_symm_inr1 : finHalfSumEquiv2.symm (Sum.inr 1) = 3 := by decide

@[simp]
lemma finHalfSumEquiv4_0 : finHalfSumEquiv4 0 = Sum.inl 0 := by decide
@[simp]
lemma finHalfSumEquiv4_1 : finHalfSumEquiv4 1 = Sum.inl 1 := by decide
@[simp]
lemma finHalfSumEquiv4_2 : finHalfSumEquiv4 2 = Sum.inl 2 := by decide
@[simp]
lemma finHalfSumEquiv4_3 : finHalfSumEquiv4 3 = Sum.inl 3 := by decide
@[simp]
lemma finHalfSumEquiv4_4 : finHalfSumEquiv4 4 = Sum.inr 0 := by decide
@[simp]
lemma finHalfSumEquiv4_5 : finHalfSumEquiv4 5 = Sum.inr 1 := by decide
@[simp]
lemma finHalfSumEquiv4_6 : finHalfSumEquiv4 6 = Sum.inr 2 := by decide
@[simp]
lemma finHalfSumEquiv4_7 : finHalfSumEquiv4 7 = Sum.inr 3 := by decide

/-- Block-diagonal unitary matrices `diag(U₁, U₂)` belong to the unitary group on
`Fin m ⊕ Fin m`. -/
lemma fromBlocks_mem_unitary {m : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin m) ℂ) :
    Matrix.fromBlocks U₁.1 0 0 U₂.1 ∈ unitary (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1l : U₁.1ᴴ * U₁.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U₁.2.1
  have h1r : U₁.1 * U₁.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using U₁.2.2
  have h2l : U₂.1ᴴ * U₂.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U₂.2.1
  have h2r : U₂.1 * U₂.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using U₂.2.2
  simp [h1l, h1r, h2l, h2r, Matrix.fromBlocks_one]

/-- Necessary and sufficient ground-state criteria for a translation-invariant 1-RDM with constant
diagonal momentum block `P(k, k) = P₀`. -/
theorem block_diag_const_isHFGroundState_iff {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    {P₀ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ}
    (htrans : IsTranslationInvariant P) (hdiag : ∀ k, block P k k = P₀) :
    IsHFGroundState S V P ↔
      P₀.IsHermitian ∧ P₀ * P₀ = P₀ ∧ P₀.trace = (M : ℂ) ∧
        (∀ G : ℤ × ℤ, ∑ k : KGrid nkx nky,
          (S.formFactorGrid k (recipLift nkx nky G) * (P₀ - (1 / 2 : ℂ) • 1)).trace = 0) ∧
        (∀ (k : KGrid nkx nky) (q' : ℤ × ℤ),
          P₀ * S.formFactorGrid k q' = S.formFactorGrid k q' * P₀) := by
  have hP_entry (a b : ModeIndex M nkx nky) :
      P a b = if a.mom = b.mom then P₀ a.band b.band else 0 := by
    rcases a with ⟨ma, ka⟩; rcases b with ⟨mb, kb⟩
    by_cases hm : ka = kb
    · subst hm; simp only [↓reduceIte]
      simpa [block_apply] using congrFun (congrFun (hdiag ka) ma) mb
    · simp only [hm, ↓reduceIte]
      simpa [block_apply] using
        congrFun (congrFun ((isTranslationInvariant_iff P).mp htrans ka kb hm) ma) mb
  have hH_iff : P.IsHermitian ↔ P₀.IsHermitian := by
    refine ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩
    · ext m n
      have h := congrFun (congrFun hH.eq ⟨m, 0⟩) ⟨n, 0⟩
      simpa [Matrix.conjTranspose_apply, hP_entry] using h
    · ext a b; simp only [Matrix.conjTranspose_apply, hP_entry]
      split_ifs with h1 h2 h2
      · exact congrFun (congrFun hH.eq a.band) b.band
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
  have hI_iff : P * P = P ↔ P₀ * P₀ = P₀ := by
    have hmul (a b : ModeIndex M nkx nky) :
        (P * P) a b = if a.mom = b.mom then (P₀ * P₀) a.band b.band else 0 := by
      rw [Matrix.mul_apply]
      let e : ModeIndex M nkx nky ≃ Fin (2 * M) × KGrid nkx nky :=
        ⟨fun x ↦ (x.band, x.mom), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv e (fun j ↦ P a j * P j b)
        (fun p ↦ P a ⟨p.1, p.2⟩ * P ⟨p.1, p.2⟩ b) (fun _ ↦ rfl),
        Fintype.sum_prod_type_right, Finset.sum_eq_single a.mom]
      · by_cases hm : a.mom = b.mom
        · simp only [hm, ↓reduceIte, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [hP_entry, hm]
        · simp only [hm, ↓reduceIte]; exact Finset.sum_eq_zero fun r _ ↦ by simp [hP_entry, hm]
      · intro k _ hk; exact Finset.sum_eq_zero fun r _ ↦ by simp [hP_entry, Ne.symm hk]
      · simp
    refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
    · ext m n
      have h := congrFun (congrFun hI ⟨m, 0⟩) ⟨n, 0⟩
      simpa [hmul, hP_entry] using h
    · ext a b; rw [hmul, hP_entry, hI]
  have htr_iff : P.trace = ((M * nkx * nky : ℕ) : ℂ) ↔ P₀.trace = (M : ℂ) := by
    have hP_tr : P.trace = ((nkx * nky : ℕ) : ℂ) * P₀.trace := by
      let e : ModeIndex M nkx nky ≃ Fin (2 * M) × KGrid nkx nky :=
        ⟨fun x ↦ (x.band, x.mom), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      change ∑ x : ModeIndex M nkx nky, P x x = _
      rw [Fintype.sum_equiv e (fun x ↦ P x x) (fun p ↦ P ⟨p.1, p.2⟩ ⟨p.1, p.2⟩) (fun _ ↦ rfl),
        Fintype.sum_prod_type_right]
      have hblk (k : KGrid nkx nky) : ∑ m : Fin (2 * M), P ⟨m, k⟩ ⟨m, k⟩ = P₀.trace := by
        simp [Matrix.trace, Matrix.diag, hP_entry]
      simp_rw [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
        nsmul_eq_mul]
    have hne : ((nkx * nky : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne nkx) (NeZero.ne nky))
    rw [hP_tr]
    exact ⟨fun h ↦ mul_left_cancel₀ hne (by rw [h]; push_cast; ring),
      fun h ↦ by rw [h]; push_cast; ring⟩
  have hcomm_iff : (∀ q' : ℤ × ℤ, P * shiftedFormFactor S q' - shiftedFormFactor S q' * P = 0) ↔
      (∀ (k : KGrid nkx nky) (q' : ℤ × ℤ),
        P₀ * S.formFactorGrid k q' = S.formFactorGrid k q' * P₀) := by
    simp_rw [comm_shiftedFormFactor_iff_block]
    refine ⟨fun h k q' ↦ ?_, fun h q' k k' ↦ ?_⟩
    · have hk := h q' k k; rwa [hdiag k, hdiag (k + toKGrid nkx nky q'), sub_eq_zero] at hk
    · by_cases hk : k = k'
      · subst hk; rw [hdiag k, hdiag (k + toKGrid nkx nky q'), h k q', sub_self]
      · have hk' : k + toKGrid nkx nky q' ≠ k' + toKGrid nkx nky q' :=
          fun heq ↦ hk (add_right_cancel heq)
        rw [(isTranslationInvariant_iff P).mp htrans k k' hk,
          (isTranslationInvariant_iff P).mp htrans _ _ hk',
          Matrix.zero_mul, Matrix.mul_zero, sub_self]
  have hQ_iff : (∀ q' : ℤ × ℤ, (shiftedFormFactor S q' * shiftedOneRDM P).trace = 0) ↔
      (∀ G : ℤ × ℤ, ∑ k : KGrid nkx nky,
        (S.formFactorGrid k (recipLift nkx nky G) * (P₀ - (1 / 2 : ℂ) • 1)).trace = 0) := by
    simp_rw [trace_shiftedFormFactor_shiftedOneRDM_eq]
    have hQblk (k₁ k₂ : KGrid nkx nky) :
        block (shiftedOneRDM P) k₁ k₂ = if k₁ = k₂ then P₀ - (1 / 2 : ℂ) • 1 else 0 := by
      ext m n; by_cases hk : k₁ = k₂
      · subst hk; simp [shiftedOneRDM_def, block_apply, hP_entry, Matrix.one_apply]
      · simp [shiftedOneRDM_def, block_apply, hP_entry, hk]
    refine ⟨fun h G ↦ by simpa [toKGrid_recipLift, hQblk] using h (recipLift nkx nky G),
      fun h q' ↦ ?_⟩
    by_cases hq : toKGrid nkx nky q' = 0
    · obtain ⟨G, rfl⟩ := (isRecip_iff_exists_recipLift nkx nky q').mp
        ((isRecip_iff nkx nky q').mpr hq)
      simpa [toKGrid_recipLift, hQblk] using h G
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k + toKGrid nkx nky q' ≠ k := fun heq ↦ hq (by simpa using congrArg (· - k) heq)
      simp [hQblk, hne]
  rw [isHFGroundState_iff_trace_and_comm, hH_iff, hI_iff, htr_iff, hQ_iff, hcomm_iff]

end LinearAlgebraHelpers

section TBGSharedEngine

variable {M d nkx nky : ℕ} [NeZero nkx] [NeZero nky]

private lemma tbg_block_eq_zero_of_ne_ne_neg
    (Z : TBG2ZeroMode) (C : ContinuousBlochSystem M nkx nky d) (sign : Fin (2 * M) → Bool)
    (hpair : ∀ (k : KGrid nkx nky) (r : Torus2), C.pairProduct k k r = Matrix.diagonal fun m ↦
      if sign m then sqNormC(tbgBlochGrid Z nkx nky k r)
      else sqNormC(tbgBlochGrid Z nkx nky k (-r)))
    {V : CoulombPotential C.toFlatBandSystem}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState C.toFlatBandSystem V P)
    {k k' : KGrid nkx nky} (h1 : k ≠ k') (h2 : k ≠ -k') :
    block P k k' = 0 := by
  have hreal (r : Torus2) :
      block P k k' * C.pairProduct k' k' r - C.pairProduct k k r * block P k k' = 0 :=
    (C.comm_pairProduct_iff_comm_formFactorRecip k k' (block P k k')).mp
      (comm_formFactor_recip_of_isHFGroundState C.toFlatBandSystem V hP k k') r
  have hentry (r : Torus2) (m n : Fin (2 * M)) :
      block P k k' m n *
        ((if sign n then sqNormC(tbgBlochGrid Z nkx nky k' r)
          else sqNormC(tbgBlochGrid Z nkx nky k' (-r))) -
         (if sign m then sqNormC(tbgBlochGrid Z nkx nky k r)
          else sqNormC(tbgBlochGrid Z nkx nky k (-r)))) = 0 := by
    have h0 := congrFun (congrFun (hreal r) m) n
    rw [hpair k' r, hpair k r, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.zero_apply] at h0
    linear_combination h0
  have hsq_zero_iff (q : KGrid nkx nky) (r : Torus2) :
      sqNormC(tbgBlochGrid Z nkx nky q r) = 0 ↔ r = gridZeroPoint nkx nky q := by
    rw [Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero, tbgBlochGrid_zero_iff]
  have hsq_neg_zero_iff (q : KGrid nkx nky) (r : Torus2) :
      sqNormC(tbgBlochGrid Z nkx nky q (-r)) = 0 ↔ r = -gridZeroPoint nkx nky q := by
    rw [hsq_zero_iff, neg_eq_iff_eq_neg]
  ext m n
  let r_m : Torus2 := if sign m then gridZeroPoint nkx nky k else -gridZeroPoint nkx nky k
  have hkill : (if sign m then sqNormC(tbgBlochGrid Z nkx nky k r_m)
      else sqNormC(tbgBlochGrid Z nkx nky k (-r_m))) = 0 := by
    cases hm : sign m
    · simp only [Bool.false_eq_true, ↓reduceIte, r_m, hm, neg_neg, hsq_zero_iff]
    · simp only [↓reduceIte, r_m, hm, hsq_zero_iff]
  have hnz : (if sign n then sqNormC(tbgBlochGrid Z nkx nky k' r_m)
      else sqNormC(tbgBlochGrid Z nkx nky k' (-r_m))) ≠ 0 := by
    cases hm : sign m <;> cases hn : sign n
    · simp only [Bool.false_eq_true, ↓reduceIte, r_m, hm, neg_neg, ne_eq, hsq_zero_iff]
      exact fun h ↦ h1 (gridZeroPoint_injective nkx nky h)
    · simp only [Bool.false_eq_true, ↓reduceIte, r_m, hm, ne_eq, hsq_zero_iff]
      rw [← gridZeroPoint_neg nkx nky k]
      exact fun h ↦ h2 (neg_injective (by simpa using gridZeroPoint_injective nkx nky h))
    · simp only [Bool.false_eq_true, ↓reduceIte, r_m, hm, ne_eq, hsq_neg_zero_iff]
      rw [← gridZeroPoint_neg nkx nky k']
      exact fun h ↦ h2 (gridZeroPoint_injective nkx nky h)
    · simp only [↓reduceIte, r_m, hm, ne_eq, hsq_zero_iff]
      exact fun h ↦ h1 (gridZeroPoint_injective nkx nky h)
  have hmul := hentry r_m m n; rw [hkill, sub_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right hnz

/-- Shared chiral TBG-2 translation-invariance and Chern-sector decoupling theorem: for any
continuous Bloch system whose diagonal pair product `ρ_{k, k}(r)` is diagonal with entries
`‖u_k(r)‖²` on `sign = true` and `‖u_k(-r)‖²` on `sign = false`, every half-filled Hartree-Fock
ground state under `GridAssumption` and `∃ k₀, k₀ ≠ -k₀` is translation invariant and has
Chern-decoupled diagonal block at `k₀`. -/
theorem tbg_translation_invariant_and_chern_comm
    (Z : TBG2ZeroMode) (C : ContinuousBlochSystem M nkx nky d) (sign : Fin (2 * M) → Bool)
    (hpair : ∀ (k : KGrid nkx nky) (r : Torus2), C.pairProduct k k r = Matrix.diagonal fun m ↦
      if sign m then sqNormC(tbgBlochGrid Z nkx nky k r)
      else sqNormC(tbgBlochGrid Z nkx nky k (-r)))
    {V : CoulombPotential C.toFlatBandSystem}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState C.toFlatBandSystem V P)
    (hGrid : C.toFlatBandSystem.GridAssumption)
    (hk0 : ∃ k₀ : KGrid nkx nky, k₀ ≠ -k₀) :
    IsTranslationInvariant P ∧
      ∃ kstar : KGrid nkx nky, ∀ m n : Fin (2 * M),
        sign m ≠ sign n → block P kstar kstar m n = 0 := by
  have hreal (k k' : KGrid nkx nky) (r : Torus2) :
      block P k k' * C.pairProduct k' k' r - C.pairProduct k k r * block P k k' = 0 :=
    (C.comm_pairProduct_iff_comm_formFactorRecip k k' (block P k k')).mp
      (comm_formFactor_recip_of_isHFGroundState C.toFlatBandSystem V hP k k') r
  have hentry (k k' : KGrid nkx nky) (r : Torus2) (m n : Fin (2 * M)) :
      block P k k' m n *
        ((if sign n then sqNormC(tbgBlochGrid Z nkx nky k' r)
          else sqNormC(tbgBlochGrid Z nkx nky k' (-r))) -
         (if sign m then sqNormC(tbgBlochGrid Z nkx nky k r)
          else sqNormC(tbgBlochGrid Z nkx nky k (-r)))) = 0 := by
    have h0 := congrFun (congrFun (hreal k k' r) m) n
    rw [hpair k' r, hpair k r, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.zero_apply] at h0
    linear_combination h0
  have hsq_zero_iff (k : KGrid nkx nky) (r : Torus2) :
      sqNormC(tbgBlochGrid Z nkx nky k r) = 0 ↔ r = gridZeroPoint nkx nky k := by
    rw [Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero, tbgBlochGrid_zero_iff]
  have hsq_neg_zero_iff (k : KGrid nkx nky) (r : Torus2) :
      sqNormC(tbgBlochGrid Z nkx nky k (-r)) = 0 ↔ r = -gridZeroPoint nkx nky k := by
    rw [hsq_zero_iff, neg_eq_iff_eq_neg]
  obtain ⟨k₀, hk₀⟩ := hk0
  have htrans : IsTranslationInvariant P := by
    rw [isTranslationInvariant_iff]
    intro k k' hne
    by_cases hneg : k = -k'
    · subst hneg
      have h1 : -k' + k₀ ≠ k' + k₀ := fun h ↦ hne (add_right_cancel h)
      have h2 : -k' + k₀ ≠ -(k' + k₀) := fun h ↦ by
        have h2k : k₀ + k₀ = 0 := by
          calc k₀ + k₀ = (-k' + k₀) + (k' + k₀) := by abel
            _ = 0 := add_eq_zero_iff_eq_neg.mpr h
        exact hk₀ (add_eq_zero_iff_eq_neg.mp h2k)
      exact (block_eq_zero_iff_shift hP hGrid (-k') k' k₀).mp
        (tbg_block_eq_zero_of_ne_ne_neg Z C sign hpair hP h1 h2)
    · exact tbg_block_eq_zero_of_ne_ne_neg Z C sign hpair hP hne hneg
  refine ⟨htrans, k₀, fun m n hmn ↦ ?_⟩
  let r_m : Torus2 := if sign m then gridZeroPoint nkx nky k₀ else -gridZeroPoint nkx nky k₀
  have hkill : (if sign m then sqNormC(tbgBlochGrid Z nkx nky k₀ r_m)
      else sqNormC(tbgBlochGrid Z nkx nky k₀ (-r_m))) = 0 := by
    cases hm : sign m
    · simp only [Bool.false_eq_true, ↓reduceIte, r_m, hm, neg_neg, hsq_zero_iff]
    · simp only [↓reduceIte, r_m, hm, hsq_zero_iff]
  have hnz : (if sign n then sqNormC(tbgBlochGrid Z nkx nky k₀ r_m)
      else sqNormC(tbgBlochGrid Z nkx nky k₀ (-r_m))) ≠ 0 := by
    cases hm : sign m <;> cases hn : sign n
    · exact absurd (hm.trans hn.symm) hmn
    · simp only [Bool.false_eq_true, ↓reduceIte, r_m, hm, ne_eq, hsq_zero_iff]
      rw [← gridZeroPoint_neg nkx nky k₀]
      exact fun h ↦ hk₀ (gridZeroPoint_injective nkx nky h.symm)
    · simp only [Bool.false_eq_true, ↓reduceIte, r_m, hm, ne_eq, hsq_neg_zero_iff]
      rw [← gridZeroPoint_neg nkx nky k₀]
      exact fun h ↦ hk₀ (gridZeroPoint_injective nkx nky h)
    · exact absurd (hm.trans hn.symm) hmn
  have hmul := hentry k₀ k₀ r_m m n; rw [hkill, sub_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right hnz

/-- Shared chiral TBG-2 translation-invariance and Chern-sector decoupling theorem under the sharp
grid non-degeneracy condition `1 < nkx * nky` (`¬(nkx = 1 ∧ nky = 1)`): handles both grids with
`∃ k₀, k₀ ≠ -k₀` (via `tbg_translation_invariant_and_chern_comm`) and `2`-torsion grids (`2 × 1`,
`1 × 2`, `2 × 2`) where every `k = -k` (via `tbgSpinlessBloch_formFactor_offdiag_kill`). -/
theorem tbg_translation_invariant_and_chern_comm_of_nontrivial
    (Z : TBG2ZeroMode) (C : ContinuousBlochSystem M nkx nky d) (sign : Fin (2 * M) → Bool)
    (hpair : ∀ (k : KGrid nkx nky) (r : Torus2), C.pairProduct k k r = Matrix.diagonal fun m ↦
      if sign m then sqNormC(tbgBlochGrid Z nkx nky k r)
      else sqNormC(tbgBlochGrid Z nkx nky k (-r)))
    (hff : ∀ (k : KGrid nkx nky) (q' : ℤ × ℤ),
      C.toFlatBandSystem.formFactorGrid k q' = Matrix.diagonal fun m ↦
        if sign m then (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k q' 0 0
        else (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.formFactorGrid k q' 1 1)
    {V : CoulombPotential C.toFlatBandSystem}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState C.toFlatBandSystem V P)
    (hGrid : C.toFlatBandSystem.GridAssumption)
    (hnt : 1 < nkx * nky) :
    IsTranslationInvariant P ∧
      ∃ kstar : KGrid nkx nky, ∀ m n : Fin (2 * M),
        sign m ≠ sign n → block P kstar kstar m n = 0 := by
  by_cases hk0 : ∃ k₀ : KGrid nkx nky, k₀ ≠ -k₀
  · exact tbg_translation_invariant_and_chern_comm Z C sign hpair hP hGrid hk0
  · push Not at hk0
    have htrans : IsTranslationInvariant P := by
      rw [isTranslationInvariant_iff]
      intro k k' hne
      have hne_neg : k ≠ -k' := by simpa [← hk0 k'] using hne
      exact tbg_block_eq_zero_of_ne_ne_neg Z C sign hpair hP hne hne_neg
    have ⟨k₁, hk₁⟩ : ∃ k₁ : KGrid nkx nky, k₁ ≠ 0 := by
      have hx_or_hy : 1 < nkx ∨ 1 < nky := by
        by_contra h
        push Not at h
        have hmul : nkx * nky ≤ 1 * 1 := Nat.mul_le_mul h.1 h.2
        omega
      rcases hx_or_hy with hx | hy
      · refine ⟨((1 : ZMod nkx), 0), fun h ↦ ?_⟩
        have h1 : (1 : ZMod nkx) = 0 := congrArg Prod.fst h
        have hdvd := (ZMod.natCast_eq_zero_iff 1 nkx).mp (by simpa using h1)
        exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
      · refine ⟨(0, (1 : ZMod nky)), fun h ↦ ?_⟩
        have h1 : (1 : ZMod nky) = 0 := congrArg Prod.snd h
        have hdvd := (ZMod.natCast_eq_zero_iff 1 nky).mp (by simpa using h1)
        exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
    obtain ⟨hH, _, _, _, hcomm⟩ :=
      (isHFGroundState_iff_trace_and_comm C.toFlatBandSystem V P).mp hP
    have htf : ∀ m n : Fin (2 * M), sign m = true → sign n = false → block P 0 0 m n = 0 := by
      intro m n hm hn
      refine (tbgSpinlessBloch_formFactor_offdiag_kill Z nkx nky hk₁ (α := block P 0 0 m n)
        (β := block P k₁ k₁ m n) fun G ↦ ?_).1
      let q' : ℤ × ℤ := liftKGrid nkx nky k₁ + recipLift nkx nky G
      have hto : toKGrid nkx nky q' = k₁ := by
        simp [q', map_add, toKGrid_liftKGrid, toKGrid_recipLift]
      have hblk := sub_eq_zero.mp
        ((comm_shiftedFormFactor_iff_block C.toFlatBandSystem P q').mp (hcomm q') 0 0)
      rw [zero_add, hto, hff 0 q'] at hblk
      have hij := congrFun (congrFun hblk m) n
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, hm, hn] using hij
    refine ⟨htrans, 0, fun m n hmn ↦ ?_⟩
    cases hm : sign m <;> cases hn : sign n
    · exact absurd (hm.trans hn.symm) hmn
    · have hnm := htf n m hn hm
      rw [block_apply] at hnm ⊢
      have heq := congrFun (congrFun hH.eq ⟨m, 0⟩) ⟨n, 0⟩
      rw [Matrix.conjTranspose_apply] at heq
      rw [← heq, hnm, star_zero]
    · exact htf m n hm hn
    · exact absurd (hm.trans hn.symm) hmn

end TBGSharedEngine

section SpinlessTBG2

variable {nkx nky : ℕ} [NeZero nkx] [NeZero nky]

/-- Classification of spinless, valleyless chiral TBG-2 Hartree-Fock ground states at half-filling:
under the grid connectivity assumption and the sharp non-degenerate grid condition `1 < nkx * nky`
(`¬(nkx = 1 ∧ nky = 1)`), the Hartree-Fock ground states are precisely the two
translation-invariant ferromagnetic Slater determinants with constant diagonal block `diag(1, 0)` or
`diag(0, 1)`. -/
theorem tbg2_spinless_ground_states (Z : TBG2ZeroMode)
    (V : CoulombPotential (tbgSpinlessBloch Z nkx nky).toFlatBandSystem)
    (hGrid : (tbgSpinlessBloch Z nkx nky).toFlatBandSystem.GridAssumption)
    (hnt : 1 < nkx * nky)
    (P : Matrix (ModeIndex 1 nkx nky) (ModeIndex 1 nkx nky) ℂ) :
    IsHFGroundState (tbgSpinlessBloch Z nkx nky).toFlatBandSystem V P ↔
      IsTranslationInvariant P ∧
        ((∀ k : KGrid nkx nky, block P k k = Matrix.diagonal ![1, 0]) ∨
         (∀ k : KGrid nkx nky, block P k k = Matrix.diagonal ![0, 1])) := by
  let S := (tbgSpinlessBloch Z nkx nky).toFlatBandSystem
  have hpair : ∀ k r, (tbgSpinlessBloch Z nkx nky).pairProduct k k r = Matrix.diagonal fun m ↦
      if (![true, false] : Fin 2 → Bool) m then sqNormC(tbgBlochGrid Z nkx nky k r)
      else sqNormC(tbgBlochGrid Z nkx nky k (-r)) := by
    intro k r; rw [tbgSpinlessBloch_pairProduct]; congr 1; ext m; fin_cases m <;> rfl
  have hff_diag (k' : KGrid nkx nky) (q' : ℤ × ℤ) :
      S.formFactorGrid k' q' 0 1 = 0 ∧ S.formFactorGrid k' q' 1 0 = 0 :=
    ⟨tbgSpinlessBloch_formFactor_diag Z nkx nky k' q' 0 1 (by decide),
     tbgSpinlessBloch_formFactor_diag Z nkx nky k' q' 1 0 (by decide)⟩
  have hff (k' : KGrid nkx nky) (q' : ℤ × ℤ) :
      S.formFactorGrid k' q' = Matrix.diagonal fun m ↦
        if (![true, false] : Fin 2 → Bool) m then S.formFactorGrid k' q' 0 0
        else S.formFactorGrid k' q' 1 1 := by
    have ⟨h01, h10⟩ := hff_diag k' q'
    ext m n; fin_cases m <;> fin_cases n <;> simp [h01, h10]
  constructor
  · intro hP
    obtain ⟨htrans, kstar, hchern⟩ :=
      tbg_translation_invariant_and_chern_comm_of_nontrivial Z (tbgSpinlessBloch Z nkx nky)
        ![true, false] hpair hff hP hGrid hnt
    have h01_off : block P kstar kstar 0 1 = 0 := hchern 0 1 (by decide)
    have h10_off : block P kstar kstar 1 0 = 0 := hchern 1 0 (by decide)
    have hcomm_star (k' : KGrid nkx nky) (q' : ℤ × ℤ) :
        block P kstar kstar * S.formFactorGrid k' q' =
          S.formFactorGrid k' q' * block P kstar kstar := by
      have ⟨h01, h10⟩ := hff_diag k' q'
      ext m n; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases m <;> fin_cases n
      · simp [h01, h10, mul_comm]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        rw [h01, h01_off]; simp
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        rw [h10, h10_off]; simp
      · simp [h01, h10, mul_comm]
    have hconst : ∀ k : KGrid nkx nky, block P k k = block P kstar kstar :=
      block_diag_eq_of_comm_formFactor hP hGrid hcomm_star
    have hcond := (block_diag_const_isHFGroundState_iff S V htrans hconst).mp hP
    have h00 : block P kstar kstar 0 0 * block P kstar kstar 0 0 = block P kstar kstar 0 0 := by
      have h := congrFun (congrFun hcond.2.1 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, h01_off, h10_off] at h
      simpa using h
    have htr' : block P kstar kstar 0 0 + block P kstar kstar 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hcond.2.2.1
    have h01 : block P kstar kstar 0 0 = 0 ∨ block P kstar kstar 0 0 = 1 := by
      have hfac : block P kstar kstar 0 0 * (block P kstar kstar 0 0 - 1) = 0 := by
        linear_combination h00
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    refine ⟨htrans, ?_⟩
    rcases h01 with h0 | h1
    · right
      have h1val : block P kstar kstar 1 1 = 1 := by linear_combination htr' - h0
      intro k; rw [hconst k]; ext m n
      fin_cases m <;> fin_cases n
      · simpa using h0
      · simpa using h01_off
      · simpa using h10_off
      · simpa using h1val
    · left
      have h1val : block P kstar kstar 1 1 = 0 := by linear_combination htr' - h1
      intro k; rw [hconst k]; ext m n
      fin_cases m <;> fin_cases n
      · simpa using h1
      · simpa using h01_off
      · simpa using h10_off
      · simpa using h1val
  · rintro ⟨htrans, h10 | h01⟩
    · rw [block_diag_const_isHFGroundState_iff S V htrans h10]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext m n; fin_cases m <;> fin_cases n <;> simp
      · ext m n; fin_cases m <;> fin_cases n <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      · intro G
        have hQ : Matrix.diagonal (![1, 0] : Fin 2 → ℂ) - (1 / 2 : ℂ) • 1 =
            (1 / 2 : ℂ) • Matrix.diagonal (![1, -1] : Fin 2 → ℂ) := by
          ext m n; fin_cases m <;> fin_cases n <;> norm_num
        simp_rw [hQ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
        rw [tbgSpinlessBloch_sum_rule, mul_zero]
      · intro k q'; have ⟨hd1, hd2⟩ := hff_diag k q'
        ext m n; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases m <;> fin_cases n <;> simp [hd1, hd2]
    · rw [block_diag_const_isHFGroundState_iff S V htrans h01]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext m n; fin_cases m <;> fin_cases n <;> simp
      · ext m n; fin_cases m <;> fin_cases n <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      · intro G
        have hQ : Matrix.diagonal (![0, 1] : Fin 2 → ℂ) - (1 / 2 : ℂ) • 1 =
            (-(1 / 2 : ℂ)) • Matrix.diagonal (![1, -1] : Fin 2 → ℂ) := by
          ext m n; fin_cases m <;> fin_cases n <;> norm_num
        simp_rw [hQ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
        rw [tbgSpinlessBloch_sum_rule, mul_zero]
      · intro k q'; have ⟨hd1, hd2⟩ := hff_diag k q'
        ext m n; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases m <;> fin_cases n <;> simp [hd1, hd2]

end SpinlessTBG2

end Papers.arxiv_2403_19890
