module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.OscillatorApplications
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Orthogonal.Killing
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Schrödinger Lie Algebras (`arXiv:2407.05581v1` §4.5)

Formalizes Section 4.5 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581v1`
(`main.tex`, lines 656–664), proved under standard Lean axioms.

Following `[LLW]` (`main.tex`, line 656), the `(n + 1)`-dimensional Schrödinger Lie algebra is
`S_n = (sl₂(ℂ) ⊕ so_n(ℂ)) ⋉ H_n`, via the faithful embedding `(A, B) ↦ A ⊗ I_n + I₂ ⊗ B` into
`sp_{2n}(ℂ)`. At `n = 2`, `so₂(ℂ)` is `1`-dimensional abelian, so `S₂` is not perfect,
`sl₂(ℂ) ⊕ so₂(ℂ)` is not semisimple, and `S₂` admits nonzero symmetric biderivations. For
`n ≥ 1` with `n ≠ 2`, `S_n` is finite-dimensional, non-semisimple, and perfect with
`Z_{S_n}(sl₂(ℂ) ⊕ so_n(ℂ)) = ℂ z`, so every symmetric biderivation on `S_n` vanishes.

## Main declarations

- `schrodingerToSp`, `schrodingerToSp_injective`, `schrodingerDeriv`, `SchrodingerAlg`:
  faithful embedding `sl₂(R) × so_l(R) →ₗ⁅R⁆ sp_l(R)`, derivation action on `HeisenbergAlg l R`,
  and the Schrödinger Lie algebra `S_l = H_l ⋊ (sl₂ × so_l)`.
- `isSemisimple_sl2_prod_so`, `mem_center_schrodinger_iff`, `derivedSeries_schrodinger_eq_top`,
  `not_isSemisimple_schrodinger`, `maxTrivSubmodule_schrodinger_eq_center`: structural results
  on `SchrodingerAlg l ℂ` (`l` nonempty, `Fintype.card l ≠ 2`).
- `symmetric_biderivation_schrodinger_eq_zero`,
  `symmetric_biderivation_schrodinger_adjoint_eq_zero`: repaired §4.5 vanishing theorem (`n ≠ 2`).
- `schrodinger_fin_two_not_perfect`, `schrodinger_fin_two_symmetricBiderivation_ne_zero`,
  `schrodinger_fin_two_counterexample`: `n = 2` (`Fin 2`) counterexample.
- `oscillator_fin_one_witness`, `schrodinger_fin_three_witness`: rank-`1` and rank-`3`
  non-vacuity witnesses.
- `sl2_prod_sp_heisenbergDeriv_eq_snd`: degeneration of the literal `sp_{2n}` print (`main.tex`,
  line 658).

## Formalization notes

See `Papers/arxiv_2407_05581/README.md` (`## Formalization Notes`) for Section 4.5 notes on the
`main.tex:658` `sp_{2n}` misprint (where `so_n` of `[LLW]` is intended) and the `n = 2` exception.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule Matrix TauCeti

/-! ### Section 4.5: The Schrödinger Lie algebras -/

section SchrodingerEmbedding

private def sl2DiagH (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 2) R :=
  ⟨!![1, 0; 0, -1], by simp [Matrix.trace, Fin.sum_univ_two]⟩

private theorem so_diag_zero {l : Type*} [Fintype l] [DecidableEq l]
    (B : Orthogonal.so l ℂ) (i : l) : B.1 i i = 0 := by
  have h := congrFun (congrFun ((Orthogonal.mem_so l ℂ B.1).mp B.2) i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  have h2 : (2 : ℂ) * B.1 i i = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The faithful tensor-product embedding
`(A, B) ↦ A ⊗ I_l + I₂ ⊗ B` from `sl (Fin 2) R × so l R` into `sp l R`. -/
def schrodingerToSp (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R] :
    (SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) →ₗ⁅R⁆ Symplectic.sp l R where
  toFun p :=
    ⟨Matrix.fromBlocks
      (p.1.1 0 0 • (1 : Matrix l l R) + p.2.1) (p.1.1 0 1 • 1)
      (p.1.1 1 0 • 1) (p.1.1 1 1 • 1 + p.2.1), by
      rw [Matrix.mem_symplecticLieAlgebra_iff]
      have htr : p.1.1 0 0 + p.1.1 1 1 = 0 := by
        have h : Matrix.trace p.1.1 = 0 := p.1.2
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
        exact h
      have hso : p.2.1ᵀ = -p.2.1 := (Orthogonal.mem_so l R p.2.1).mp p.2.2
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simp [Matrix.one_apply, eq_comm]
      · simp [Matrix.one_apply, eq_comm]
      · have hji : p.2.1 j i = -p.2.1 i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hso i) j
        have h11 : p.1.1 1 1 = -p.1.1 0 0 := eq_neg_of_add_eq_zero_right htr
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hji, h11]
        by_cases hij : i = j
        · simp [hij]; ring
        · simp [hij, eq_comm]⟩
  map_add' p q := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> simp [add_smul] <;> ring
  map_smul' c p := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> simp [mul_smul] <;> ring
  map_lie' {p q} := by
    apply Subtype.ext
    change Matrix.fromBlocks _ _ _ _ =
      Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _ -
        Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    simp only [Matrix.fromBlocks_multiply]
    have hmul (A C : Matrix (Fin 2) (Fin 2) R) (a b : Fin 2) :
        (A * C) a b = A a 0 * C 0 b + A a 1 * C 1 b := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    ext (i | i) (j | j)
    · change ((p.1.1 * q.1.1 - q.1.1 * p.1.1) 0 0 • (1 : Matrix l l R) +
        (p.2.1 * q.2.1 - q.2.1 * p.2.1)) i j =
        (((p.1.1 0 0 • 1 + p.2.1) * (q.1.1 0 0 • 1 + q.2.1) +
          (p.1.1 0 1 • 1) * (q.1.1 1 0 • 1)) -
        ((q.1.1 0 0 • 1 + q.2.1) * (p.1.1 0 0 • 1 + p.2.1) +
          (q.1.1 0 1 • 1) * (p.1.1 1 0 • 1))) i j
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
      ring
    · change ((p.1.1 * q.1.1 - q.1.1 * p.1.1) 0 1 • (1 : Matrix l l R)) i j =
        (((p.1.1 0 0 • 1 + p.2.1) * (q.1.1 0 1 • 1) +
          (p.1.1 0 1 • 1) * (q.1.1 1 1 • 1 + q.2.1)) -
        ((q.1.1 0 0 • 1 + q.2.1) * (p.1.1 0 1 • 1) +
          (q.1.1 0 1 • 1) * (p.1.1 1 1 • 1 + p.2.1))) i j
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
      ring
    · change ((p.1.1 * q.1.1 - q.1.1 * p.1.1) 1 0 • (1 : Matrix l l R)) i j =
        (((p.1.1 1 0 • 1) * (q.1.1 0 0 • 1 + q.2.1) +
          (p.1.1 1 1 • 1 + p.2.1) * (q.1.1 1 0 • 1)) -
        ((q.1.1 1 0 • 1) * (p.1.1 0 0 • 1 + p.2.1) +
          (q.1.1 1 1 • 1 + q.2.1) * (p.1.1 1 0 • 1))) i j
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
      ring
    · change ((p.1.1 * q.1.1 - q.1.1 * p.1.1) 1 1 • (1 : Matrix l l R) +
        (p.2.1 * q.2.1 - q.2.1 * p.2.1)) i j =
        (((p.1.1 1 0 • 1) * (q.1.1 0 1 • 1) +
          (p.1.1 1 1 • 1 + p.2.1) * (q.1.1 1 1 • 1 + q.2.1)) -
        ((q.1.1 1 0 • 1) * (p.1.1 0 1 • 1) +
          (q.1.1 1 1 • 1 + q.2.1) * (p.1.1 1 1 • 1 + p.2.1))) i j
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
      ring

theorem schrodingerToSp_val {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) :
    (schrodingerToSp l R p).1 =
      Matrix.fromBlocks
        (p.1.1 0 0 • (1 : Matrix l l R) + p.2.1) (p.1.1 0 1 • 1)
        (p.1.1 1 0 • 1) (p.1.1 1 1 • 1 + p.2.1) := by rfl

@[simp, grind =]
theorem schrodingerToSp_apply_inl_inl {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (i j : l) :
    (schrodingerToSp l R p).1 (.inl i) (.inl j) =
      (if i = j then p.1.1 0 0 else 0) + p.2.1 i j := by
  simp [schrodingerToSp_val, Matrix.one_apply]

@[simp, grind =]
theorem schrodingerToSp_apply_inl_inr {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (i j : l) :
    (schrodingerToSp l R p).1 (.inl i) (.inr j) = if i = j then p.1.1 0 1 else 0 := by
  simp [schrodingerToSp_val, Matrix.one_apply]

@[simp, grind =]
theorem schrodingerToSp_apply_inr_inl {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (i j : l) :
    (schrodingerToSp l R p).1 (.inr i) (.inl j) = if i = j then p.1.1 1 0 else 0 := by
  simp [schrodingerToSp_val, Matrix.one_apply]

@[simp, grind =]
theorem schrodingerToSp_apply_inr_inr {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (i j : l) :
    (schrodingerToSp l R p).1 (.inr i) (.inr j) =
      (if i = j then p.1.1 1 1 else 0) + p.2.1 i j := by
  by_cases hij : i = j <;> simp [schrodingerToSp_val, hij]

/-- For nonempty `l`, the tensor-product embedding
`schrodingerToSp l ℂ : sl (Fin 2) ℂ × so l ℂ →ₗ⁅ℂ⁆ sp l ℂ` is injective. -/
theorem schrodingerToSp_injective {l : Type*} [Fintype l] [DecidableEq l] [Nonempty l] :
    Function.Injective (schrodingerToSp l ℂ) := by
  intro p q hpq
  obtain ⟨i₀⟩ := ‹Nonempty l›
  have hval : (schrodingerToSp l ℂ p).1 = (schrodingerToSp l ℂ q).1 := congrArg Subtype.val hpq
  have h00 : p.1.1 0 0 = q.1.1 0 0 := by
    simpa [so_diag_zero] using congrFun (congrFun hval (.inl i₀)) (.inl i₀)
  have h01 : p.1.1 0 1 = q.1.1 0 1 := by
    simpa using congrFun (congrFun hval (.inl i₀)) (.inr i₀)
  have h10 : p.1.1 1 0 = q.1.1 1 0 := by
    simpa using congrFun (congrFun hval (.inr i₀)) (.inl i₀)
  have h11 : p.1.1 1 1 = q.1.1 1 1 := by
    simpa [so_diag_zero] using congrFun (congrFun hval (.inr i₀)) (.inr i₀)
  have hA : p.1 = q.1 := by
    apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> assumption
  have hB : p.2 = q.2 := by
    apply Subtype.ext; ext i j
    have h := congrFun (congrFun hval (.inl i)) (.inl j)
    simp only [schrodingerToSp_apply_inl_inl, h00] at h
    exact add_left_cancel h
  exact Prod.ext hA hB

/-- The derivation action of `sl (Fin 2) R × so l R` on `HeisenbergAlg l R`, obtained by
composing `symplecticHeisenbergDeriv l R` with `schrodingerToSp l R`. -/
def schrodingerDeriv (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R] :
    (SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) →ₗ⁅R⁆
      LieDerivation R (HeisenbergAlg l R) (HeisenbergAlg l R) :=
  (symplecticHeisenbergDeriv l R).comp (schrodingerToSp l R)

theorem schrodingerDeriv_def (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R] :
    schrodingerDeriv l R = (symplecticHeisenbergDeriv l R).comp (schrodingerToSp l R) := by rfl

@[simp, grind =]
theorem schrodingerDeriv_apply {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (u : HeisenbergAlg l R) :
    schrodingerDeriv l R p u = ⟨(schrodingerToSp l R p).1 *ᵥ u.vec, 0⟩ := by
  simp [schrodingerDeriv]

theorem schrodingerDeriv_apply_vec_inl {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (u : HeisenbergAlg l R) (i : l) :
    (schrodingerDeriv l R p u).vec (.inl i) =
      p.1.1 0 0 * u.vec (.inl i) + (p.2.1 *ᵥ fun j ↦ u.vec (.inl j)) i +
        p.1.1 0 1 * u.vec (.inr i) := by
  simp only [schrodingerDeriv_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    schrodingerToSp_apply_inl_inl, schrodingerToSp_apply_inl_inr, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem schrodingerDeriv_apply_vec_inr {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (u : HeisenbergAlg l R) (i : l) :
    (schrodingerDeriv l R p u).vec (.inr i) =
      p.1.1 1 0 * u.vec (.inl i) +
        (p.1.1 1 1 * u.vec (.inr i) + (p.2.1 *ᵥ fun j ↦ u.vec (.inr j)) i) := by
  simp only [schrodingerDeriv_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    schrodingerToSp_apply_inr_inl, schrodingerToSp_apply_inr_inr, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem schrodingerDeriv_apply_cent {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (p : SpecialLinear.sl (Fin 2) R × Orthogonal.so l R) (u : HeisenbergAlg l R) :
    (schrodingerDeriv l R p u).cent = 0 := by
  simp

/-- The **Schrödinger Lie algebra**
`S_l = H_l ⋊ (sl₂(R) ⊕ so_l(R))` (`main.tex` §4.5, `[LLW]`). -/
abbrev SchrodingerAlg (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R] :=
  HeisenbergAlg l R ⋊⁅schrodingerDeriv l R⁆ (SpecialLinear.sl (Fin 2) R × Orthogonal.so l R)

instance instFiniteDimensionalSchrodingerAlg {l K : Type*} [Fintype l] [DecidableEq l]
    [Field K] : FiniteDimensional K (SchrodingerAlg l K) :=
  (SemiDirectSum.toProdl (schrodingerDeriv l K)).symm.finiteDimensional

end SchrodingerEmbedding

/-! ### Structural and Section 4.5 theorems on `SchrodingerAlg l ℂ` -/

section SchrodingerStructure

/-- When `Fintype.card l ≠ 2`, the Levi subalgebra `sl (Fin 2) ℂ × so l ℂ` is semisimple. -/
theorem isSemisimple_sl2_prod_so (l : Type*) [Fintype l] [DecidableEq l]
    (hl : Fintype.card l ≠ 2) :
    IsSemisimple ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) := by
  by_cases hle : Fintype.card l ≤ 1
  · have _instSub : Subsingleton l := Fintype.card_le_one_iff_subsingleton.mp hle
    have hso_sub : Subsingleton (Orthogonal.so l ℂ) := ⟨fun A B ↦ Subtype.ext <| by
      ext i j
      rw [Subsingleton.elim i j, so_diag_zero A j, so_diag_zero B j]⟩
    let e : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) :=
      { toFun := fun A ↦ (A, 0)
        invFun := Prod.fst
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp)
        map_lie' := fun {_ _} ↦ Prod.ext rfl (by simp) }
    have _instSl2K : IsKilling ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
      (hasTrivialRadical_iff_isKilling ℂ _).mp inferInstance
    exact isSemisimple_of_lieEquiv e
  · have h3 : 3 ≤ Fintype.card l := by omega
    have _instSo : HasTrivialRadical ℂ (Orthogonal.so l ℂ) := TauCeti.hasTrivialRadical_so ℂ h3
    have _instProd : HasTrivialRadical ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) :=
      hasTrivialRadical_prod ℂ _ _
    have _instKill : IsKilling ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) :=
      (hasTrivialRadical_iff_isKilling ℂ _).mp _instProd
    exact inferInstance

private theorem sl2DiagH_mulVec_eq_zero_imp {l : Type*} [Fintype l] [DecidableEq l]
    {v : l ⊕ l → ℂ} (hv : (schrodingerToSp l ℂ (sl2DiagH ℂ, 0)).1 *ᵥ v = 0) : v = 0 := by
  ext (i | i)
  · have h := schrodingerDeriv_apply_vec_inl (sl2DiagH ℂ, (0 : Orthogonal.so l ℂ)) ⟨v, 0⟩ i
    rw [schrodingerDeriv_apply] at h
    dsimp only at h
    rw [congrFun hv (.inl i)] at h
    simpa [sl2DiagH] using h.symm
  · have h := schrodingerDeriv_apply_vec_inr (sl2DiagH ℂ, (0 : Orthogonal.so l ℂ)) ⟨v, 0⟩ i
    rw [schrodingerDeriv_apply] at h
    dsimp only at h
    rw [congrFun hv (.inr i)] at h
    simpa [sl2DiagH, neg_eq_zero] using h.symm

private theorem sl2DiagH_deriv_ne_zero {l : Type*} [Fintype l] [DecidableEq l] (i : l) :
    ∃ A : SpecialLinear.sl (Fin 2) ℂ, ∃ u : HeisenbergAlg l ℂ,
      schrodingerDeriv l ℂ (A, 0) u ≠ 0 := by
  refine ⟨sl2DiagH ℂ, heisenbergVecL i, fun h0 ↦ ?_⟩
  have h := congrFun (congrArg HeisenbergAlg.vec h0) (.inl i)
  rw [schrodingerDeriv_apply_vec_inl] at h
  simp [sl2DiagH, Pi.single_apply] at h

/-- For any nonempty `l` (including `Fin 2`), an element of `SchrodingerAlg l ℂ` lies in the
center if and only if its vector component and `sl₂ × so_l` component both vanish (i.e. it lies
in `ℂ z`). -/
theorem mem_center_schrodinger_iff {l : Type*} [Fintype l] [DecidableEq l] [Nonempty l]
    (u : SchrodingerAlg l ℂ) :
    u ∈ center ℂ (SchrodingerAlg l ℂ) ↔ u.left.vec = 0 ∧ u.right = 0 := by
  constructor
  · intro hu
    have hH : ⁅(⟨0, (sl2DiagH ℂ, 0)⟩ : SchrodingerAlg l ℂ), u⁆ = 0 :=
      (mem_maxTrivSubmodule ℂ _ _ u).mp hu ⟨0, (sl2DiagH ℂ, 0)⟩
    have hvec : u.left.vec = 0 := sl2DiagH_mulVec_eq_zero_imp (by
      simpa using congrArg (fun z : SchrodingerAlg l ℂ ↦ z.left.vec) hH)
    have hmat : (schrodingerToSp l ℂ u.right).1 = 0 := by
      ext x y
      have hw : ⁅(⟨⟨Pi.single y 1, 0⟩, 0⟩ : SchrodingerAlg l ℂ), u⁆ = 0 :=
        (mem_maxTrivSubmodule ℂ _ _ u).mp hu ⟨⟨Pi.single y 1, 0⟩, 0⟩
      have hv := congrFun (congrArg (fun z : SchrodingerAlg l ℂ ↦ z.left.vec) hw) x
      simpa [hvec, Matrix.mulVec, dotProduct, Pi.single_apply] using hv
    have hright : u.right = 0 := schrodingerToSp_injective (Subtype.ext (by simpa using hmat))
    exact ⟨hvec, hright⟩
  · rintro ⟨hvec, hright⟩
    rw [mem_maxTrivSubmodule]
    intro y
    ext <;> simp [hvec, hright, Matrix.mulVec_zero]

/-- For nonempty `l` with `Fintype.card l ≠ 2`, the Schrödinger Lie algebra
`SchrodingerAlg l ℂ` is **perfect** (`main.tex` §4.5). -/
theorem derivedSeries_schrodinger_eq_top (l : Type*) [Fintype l] [DecidableEq l] [Nonempty l]
    (hl : Fintype.card l ≠ 2) :
    derivedSeries ℂ (SchrodingerAlg l ℂ) 1 = ⊤ := by
  let D1 : LieIdeal ℂ (SchrodingerAlg l ℂ) := derivedSeries ℂ (SchrodingerAlg l ℂ) 1
  have hbr_mem (a b : SchrodingerAlg l ℂ) : ⁅a, b⁆ ∈ D1 := by
    change ⁅a, b⁆ ∈ (derivedSeries ℂ (SchrodingerAlg l ℂ) 1 : Submodule ℂ _)
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  have hinr_mem (p : SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) :
      (⟨0, p⟩ : SchrodingerAlg l ℂ) ∈ D1 := by
    have _instS := isSemisimple_sl2_prod_so l hl
    have _instK : IsKilling ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) :=
      isKilling_of_isSemisimple
    have hmem : p ∈ (derivedSeries ℂ
        (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) 1 : Submodule ℂ _) := by
      rw [TauCeti.derivedSeries_one_eq_top_of_isKilling ℂ _]; trivial
    rw [coe_derivedSeries_one_eq] at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      simpa using hbr_mem ⟨0, a⟩ ⟨0, b⟩
    | zero => exact D1.zero_mem
    | add a b _ _ ha hb =>
      have heq : (⟨0, a + b⟩ : SchrodingerAlg l ℂ) = ⟨0, a⟩ + ⟨0, b⟩ :=
        SemiDirectSum.ext (by simp) rfl
      rw [heq]; exact D1.add_mem ha hb
    | smul c a _ ha =>
      have heq : (⟨0, c • a⟩ : SchrodingerAlg l ℂ) = c • ⟨0, a⟩ :=
        SemiDirectSum.ext (by simp) rfl
      rw [heq]; exact D1.smul_mem c ha
  have hZ_mem (c : ℂ) : (⟨⟨0, c⟩, 0⟩ : SchrodingerAlg l ℂ) ∈ D1 := by
    obtain ⟨i⟩ := ‹Nonempty l›
    have hbr : ⁅(⟨c • heisenbergVecL i, 0⟩ : SchrodingerAlg l ℂ),
        (⟨heisenbergVecR i, 0⟩ : SchrodingerAlg l ℂ)⁆ = ⟨⟨0, c⟩, 0⟩ := by
      ext <;> simp [Matrix.J, dotProduct, Matrix.mulVec, Pi.single_apply]
    exact hbr ▸ hbr_mem _ _
  have hvec_mem (v : l ⊕ l → ℂ) : (⟨⟨v, 0⟩, 0⟩ : SchrodingerAlg l ℂ) ∈ D1 := by
    have hvec_sum : (⟨v, 0⟩ : HeisenbergAlg l ℂ) =
        ∑ i : l, v (.inl i) • heisenbergVecL i + ∑ i : l, v (.inr i) • heisenbergVecR i := by
      ext x
      · rcases x with j | j <;> simp [Pi.single_apply]
      · simp
    have hdecomp : (⟨⟨v, 0⟩, 0⟩ : SchrodingerAlg l ℂ) =
        ∑ i : l, v (.inl i) • (⟨heisenbergVecL i, 0⟩ : SchrodingerAlg l ℂ) +
        ∑ i : l, v (.inr i) • (⟨heisenbergVecR i, 0⟩ : SchrodingerAlg l ℂ) := by
      rw [← SemiDirectSum.inl_eq_mk, hvec_sum, map_add, map_sum, map_sum]
      simp only [map_smul, SemiDirectSum.inl_eq_mk]
    rw [hdecomp]
    refine D1.add_mem (D1.sum_mem fun i _ ↦ D1.smul_mem _ ?_)
      (D1.sum_mem fun i _ ↦ D1.smul_mem _ ?_)
    · have hbr : ⁅(⟨0, (sl2DiagH ℂ, 0)⟩ : SchrodingerAlg l ℂ),
          (⟨heisenbergVecL i, 0⟩ : SchrodingerAlg l ℂ)⁆ = ⟨heisenbergVecL i, 0⟩ := by
        refine SemiDirectSum.ext (HeisenbergAlg.ext ?_ (by simp)) (by simp)
        ext (j | j)
        · simp [sl2DiagH, Pi.single_apply]
        · simp [sl2DiagH]
      exact hbr ▸ hbr_mem _ _
    · have hbr : ⁅(⟨0, (sl2DiagH ℂ, 0)⟩ : SchrodingerAlg l ℂ),
          (⟨-heisenbergVecR i, 0⟩ : SchrodingerAlg l ℂ)⁆ = ⟨heisenbergVecR i, 0⟩ := by
        refine SemiDirectSum.ext (HeisenbergAlg.ext ?_ (by simp)) (by simp)
        ext (j | j)
        · simp [Matrix.mulVec_neg, sl2DiagH]
        · by_cases hji : j = i <;> simp [Matrix.mulVec_neg, sl2DiagH, hji]
      exact hbr ▸ hbr_mem _ _
  rw [eq_top_iff]
  rintro ⟨⟨v, c⟩, p⟩ -
  have heq : (⟨⟨v, c⟩, p⟩ : SchrodingerAlg l ℂ) = ⟨⟨v, 0⟩, 0⟩ + ⟨⟨0, c⟩, 0⟩ + ⟨0, p⟩ := by
    ext <;> simp
  rw [heq]
  exact D1.add_mem (D1.add_mem (hvec_mem v) (hZ_mem c)) (hinr_mem p)

/-- The Schrödinger Lie algebra `SchrodingerAlg l ℂ` is **not semisimple**, since
`z = (⟨0, 1⟩, 0)` is a nonzero central element. -/
theorem not_isSemisimple_schrodinger (l : Type*) [Fintype l] [DecidableEq l] :
    ¬ IsSemisimple ℂ (SchrodingerAlg l ℂ) := by
  intro _instS
  have _instT : HasTrivialRadical ℂ (SchrodingerAlg l ℂ) := inferInstance
  let z₀ : SchrodingerAlg l ℂ := ⟨heisenbergZ, 0⟩
  have hz_cent : z₀ ∈ center ℂ (SchrodingerAlg l ℂ) := by
    rw [mem_maxTrivSubmodule]
    intro y
    ext <;> simp [z₀, Matrix.mulVec_zero]
  rw [center_eq_bot, LieSubmodule.mem_bot] at hz_cent
  have h0 := congrArg (fun u : SchrodingerAlg l ℂ ↦ u.left.cent) hz_cent
  simp [z₀] at h0

/-- In `SchrodingerAlg l ℂ` (`l` nonempty, `Fintype.card l ≠ 2`), the centralizer of the
semisimple subalgebra `sl₂(ℂ) ⊕ so_l(ℂ)` equals the center `ℂ z` (`main.tex` §4.5,
`Z_{S_n}(g₀) = ℂ z`). -/
theorem maxTrivSubmodule_schrodinger_eq_center (l : Type*) [Fintype l] [DecidableEq l]
    [Nonempty l] (hl : Fintype.card l ≠ 2) :
    let g₀ := (SemiDirectSum.inr (schrodingerDeriv l ℂ)).range
    maxTrivSubmodule ℂ g₀ (SchrodingerAlg l ℂ) = (center ℂ (SchrodingerAlg l ℂ)).restr g₀ := by
  intro g₀
  ext u
  rw [mem_maxTrivSubmodule]
  change (∀ y : g₀, ⁅(y : SchrodingerAlg l ℂ), u⁆ = 0) ↔ u ∈ center ℂ (SchrodingerAlg l ℂ)
  rw [mem_center_schrodinger_iff]
  constructor
  · intro hu
    have hact (p : SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) :
        ⁅(⟨0, p⟩ : SchrodingerAlg l ℂ), u⁆ = 0 := hu ⟨⟨0, p⟩, ⟨p, rfl⟩⟩
    have hvec : u.left.vec = 0 := sl2DiagH_mulVec_eq_zero_imp (by
      simpa using congrArg (fun z : SchrodingerAlg l ℂ ↦ z.left.vec) (hact (sl2DiagH ℂ, 0)))
    have hright : u.right = 0 := by
      have _instS := isSemisimple_sl2_prod_so l hl
      have _instT : HasTrivialRadical ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) :=
        inferInstance
      have hcent : u.right ∈ center ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) := by
        rw [mem_maxTrivSubmodule]
        intro p
        simpa using congrArg (fun z : SchrodingerAlg l ℂ ↦ z.right) (hact p)
      rwa [center_eq_bot, LieSubmodule.mem_bot] at hcent
    exact ⟨hvec, hright⟩
  · rintro ⟨hvec, hright⟩ ⟨_, ⟨p, rfl⟩⟩
    ext <;> simp [hvec, hright]

/-- Every symmetric biderivation from `SchrodingerAlg l ℂ` (`l` nonempty, `Fintype.card l ≠ 2`)
into any finite-dimensional module is trivial, via Theorem 4.5. -/
theorem symmetric_biderivation_schrodinger_eq_zero {l V : Type*}
    [Fintype l] [DecidableEq l] [Nonempty l] (hl : Fintype.card l ≠ 2)
    [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SchrodingerAlg l ℂ) V]
    [LieModule ℂ (SchrodingerAlg l ℂ) V] [FiniteDimensional ℂ V]
    {δ : SchrodingerAlg l ℂ →ₗ[ℂ] SchrodingerAlg l ℂ →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  let inr := SemiDirectSum.inr (schrodingerDeriv l ℂ)
  let g₀ : LieSubalgebra ℂ (SchrodingerAlg l ℂ) := inr.range
  let e : (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so l ℂ) ≃ₗ⁅ℂ⁆ g₀ :=
    LieHom.equivRangeOfInjective inr fun _ _ h ↦ congrArg SemiDirectSum.right h
  have _instProd := isSemisimple_sl2_prod_so l hl
  have _instG₀ : IsSemisimple ℂ g₀ := isSemisimple_of_lieEquiv e
  exact symmetric_biderivation_eq_zero_of_isPerfect_of_centralizer_eq_center
    (derivedSeries_schrodinger_eq_top l hl) g₀
    (maxTrivSubmodule_schrodinger_eq_center l hl) hδ

/-- **Repaired Section 4.5 Theorem**: for every nonempty `l` with `Fintype.card l ≠ 2`, all
symmetric biderivations of the Schrödinger Lie algebra `SchrodingerAlg l ℂ` are trivial. -/
theorem symmetric_biderivation_schrodinger_adjoint_eq_zero {l : Type*}
    [Fintype l] [DecidableEq l] [Nonempty l] (hl : Fintype.card l ≠ 2)
    {δ : SchrodingerAlg l ℂ →ₗ[ℂ] SchrodingerAlg l ℂ →ₗ[ℂ] SchrodingerAlg l ℂ}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 :=
  symmetric_biderivation_schrodinger_eq_zero hl hδ

end SchrodingerStructure

/-! ### Counterexample at `n = 2` (`Fin 2`, `S₂ = (sl₂(ℂ) ⊕ so₂(ℂ)) ⋉ H₂`) -/

section FinTwoCounterexample

private def so2Gen : Orthogonal.so (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by
    rw [Orthogonal.mem_so]; ext a b; fin_cases a <;> fin_cases b <;> simp⟩

private theorem so2_bracket_eq_zero (A B : Orthogonal.so (Fin 2) ℂ) : ⁅A, B⁆ = 0 := by
  have h10 (M : Orthogonal.so (Fin 2) ℂ) : M.1 1 0 = -M.1 0 1 := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun ((Orthogonal.mem_so (Fin 2) ℂ M.1).mp M.2) 0) 1
  apply Subtype.ext
  change A.1 * B.1 - B.1 * A.1 = 0
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, so_diag_zero, h10] <;> ring

/-- At `n = 2`, the Schrödinger Lie algebra `SchrodingerAlg (Fin 2) ℂ` is **not perfect**, because
every bracket has vanishing `so (Fin 2) ℂ` component. -/
theorem schrodinger_fin_two_not_perfect :
    derivedSeries ℂ (SchrodingerAlg (Fin 2) ℂ) 1 ≠ ⊤ := by
  intro htop
  have hmem : (⟨0, (0, so2Gen)⟩ : SchrodingerAlg (Fin 2) ℂ) ∈
      (derivedSeries ℂ (SchrodingerAlg (Fin 2) ℂ) 1 : Submodule ℂ _) := by
    rw [htop]; trivial
  rw [coe_derivedSeries_one_eq] at hmem
  have hzero : ∀ u ∈ Submodule.span ℂ
      {x : SchrodingerAlg (Fin 2) ℂ | ∃ a b : SchrodingerAlg (Fin 2) ℂ, ⁅a, b⁆ = x},
      u.right.2 = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨a, b, rfl⟩ := hx; exact so2_bracket_eq_zero a.right.2 b.right.2
    | zero => rfl
    | add x y _ _ hx hy => change x.right.2 + y.right.2 = 0; rw [hx, hy, add_zero]
    | smul c x _ hx => change c • x.right.2 = 0; rw [hx, smul_zero]
  have hso2 : so2Gen = 0 := hzero ⟨0, (0, so2Gen)⟩ hmem
  have h01 := congrFun (congrFun (congrArg Subtype.val hso2) 0) 1
  simp [so2Gen] at h01

/-- At `n = 2`, `SchrodingerAlg (Fin 2) ℂ` admits a **nonzero symmetric biderivation**
`δ(x, y) = x.right.2.1 0 1 * y.right.2.1 0 1 • ⟨heisenbergZ, 0⟩`. -/
theorem schrodinger_fin_two_symmetricBiderivation_ne_zero :
    ∃ δ : SchrodingerAlg (Fin 2) ℂ →ₗ[ℂ]
        SchrodingerAlg (Fin 2) ℂ →ₗ[ℂ] SchrodingerAlg (Fin 2) ℂ,
      IsSymmetricBiderivation δ ∧ δ ≠ 0 := by
  let φ : SchrodingerAlg (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ u.right.2.1 0 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let z₀ : SchrodingerAlg (Fin 2) ℂ := ⟨heisenbergZ, 0⟩
  let δ : SchrodingerAlg (Fin 2) ℂ →ₗ[ℂ]
      SchrodingerAlg (Fin 2) ℂ →ₗ[ℂ] SchrodingerAlg (Fin 2) ℂ :=
    { toFun := fun x ↦ (φ x • φ).smulRight z₀
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change (φ (x₁ + x₂) * φ y) • z₀ = (φ x₁ * φ y) • z₀ + (φ x₂ * φ y) • z₀
        rw [map_add, add_mul, add_smul]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change (φ (c • x) * φ y) • z₀ = c • ((φ x * φ y) • z₀)
        rw [map_smul, smul_eq_mul, mul_assoc, mul_smul] }
  have hφ_br (x y : SchrodingerAlg (Fin 2) ℂ) : φ ⁅x, y⁆ = 0 := by
    change ⁅x.right.2, y.right.2⁆.1 0 1 = 0
    rw [so2_bracket_eq_zero]; rfl
  have hz_cent (x : SchrodingerAlg (Fin 2) ℂ) : ⁅x, z₀⁆ = 0 :=
    (mem_maxTrivSubmodule ℂ _ _ z₀).mp ((mem_center_schrodinger_iff z₀).mpr ⟨by simp [z₀], rfl⟩) x
  refine ⟨δ, ?_, fun h0 ↦ ?_⟩
  · rw [isSymmetricBiderivation_iff, isBiderivation_iff]
    refine ⟨⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
    · change (φ ⁅x, y⁆ * φ z) • z₀ = ⁅x, (φ y * φ z) • z₀⁆ - ⁅y, (φ x * φ z) • z₀⁆
      rw [hφ_br, zero_mul, zero_smul, lie_smul, lie_smul, hz_cent, hz_cent, smul_zero, smul_zero,
        sub_self]
    · change (φ x * φ ⁅y, z⁆) • z₀ = ⁅y, (φ x * φ z) • z₀⁆ - ⁅z, (φ x * φ y) • z₀⁆
      rw [hφ_br, mul_zero, zero_smul, lie_smul, lie_smul, hz_cent, hz_cent, smul_zero, smul_zero,
        sub_self]
    · change (φ x * φ y) • z₀ = (φ y * φ x) • z₀
      rw [mul_comm]
  · let j : SchrodingerAlg (Fin 2) ℂ := ⟨0, (0, so2Gen)⟩
    have hφj : φ j = 1 := rfl
    have hc := congrArg (fun u : SchrodingerAlg (Fin 2) ℂ ↦ u.left.cent)
      (by rw [h0]; rfl : δ j j = 0)
    simp [δ, z₀, hφj] at hc

/-- **Counterexample at `n = 2`**: for the genuine `(2 + 1)`-dimensional Schrödinger Lie algebra
`SchrodingerAlg (Fin 2) ℂ = (sl₂(ℂ) ⊕ so₂(ℂ)) ⋉ H₂`, both `sl₂(ℂ)` and `so₂(ℂ)` act nontrivially
on `H₂`, yet `sl₂(ℂ) × so₂(ℂ)` is not semisimple, `S₂` is not perfect,
`Z_{S₂}(sl₂(ℂ) ⊕ so₂(ℂ)) ≠ Z(S₂)`, and `S₂` admits nonzero symmetric biderivations. -/
theorem schrodinger_fin_two_counterexample :
    FiniteDimensional ℂ (SchrodingerAlg (Fin 2) ℂ) ∧
      ¬ IsSemisimple ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so (Fin 2) ℂ) ∧
      derivedSeries ℂ (SchrodingerAlg (Fin 2) ℂ) 1 ≠ ⊤ ∧
      maxTrivSubmodule ℂ (SemiDirectSum.inr (schrodingerDeriv (Fin 2) ℂ)).range
          (SchrodingerAlg (Fin 2) ℂ) ≠
        (center ℂ (SchrodingerAlg (Fin 2) ℂ)).restr
          (SemiDirectSum.inr (schrodingerDeriv (Fin 2) ℂ)).range ∧
      (∃ δ : SchrodingerAlg (Fin 2) ℂ →ₗ[ℂ]
          SchrodingerAlg (Fin 2) ℂ →ₗ[ℂ] SchrodingerAlg (Fin 2) ℂ,
        IsSymmetricBiderivation δ ∧ δ ≠ 0) ∧
      (∃ A : SpecialLinear.sl (Fin 2) ℂ, ∃ u : HeisenbergAlg (Fin 2) ℂ,
        schrodingerDeriv (Fin 2) ℂ (A, 0) u ≠ 0) ∧
      (∃ B : Orthogonal.so (Fin 2) ℂ, ∃ u : HeisenbergAlg (Fin 2) ℂ,
        schrodingerDeriv (Fin 2) ℂ (0, B) u ≠ 0) := by
  refine ⟨inferInstance, ?_, schrodinger_fin_two_not_perfect, ?_,
    schrodinger_fin_two_symmetricBiderivation_ne_zero, sl2DiagH_deriv_ne_zero (0 : Fin 2), ?_⟩
  · intro _instS
    have _instT : HasTrivialRadical ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so (Fin 2) ℂ) :=
      inferInstance
    have hcent : ((0 : SpecialLinear.sl (Fin 2) ℂ), so2Gen) ∈
        center ℂ (SpecialLinear.sl (Fin 2) ℂ × Orthogonal.so (Fin 2) ℂ) := by
      rw [mem_maxTrivSubmodule]
      intro p
      exact Prod.ext (by simp) (so2_bracket_eq_zero p.2 so2Gen)
    rw [center_eq_bot, LieSubmodule.mem_bot] at hcent
    simpa [so2Gen] using congrFun (congrFun (congrArg (fun p ↦ p.2.1) hcent) 0) 1
  · intro heq
    let g₀ := (SemiDirectSum.inr (schrodingerDeriv (Fin 2) ℂ)).range
    let j : SchrodingerAlg (Fin 2) ℂ := ⟨0, (0, so2Gen)⟩
    have hj_triv : j ∈ maxTrivSubmodule ℂ g₀ (SchrodingerAlg (Fin 2) ℂ) := by
      rw [mem_maxTrivSubmodule]
      rintro ⟨_, ⟨p, rfl⟩⟩
      exact SemiDirectSum.ext (by simp [j])
        (Prod.ext (by simp [j]) (so2_bracket_eq_zero p.2 so2Gen))
    rw [heq] at hj_triv
    have hright : j.right = 0 := ((mem_center_schrodinger_iff j).mp hj_triv).2
    simpa [j, so2Gen] using congrFun (congrFun (congrArg (fun p ↦ p.2.1) hright) 0) 1
  · refine ⟨so2Gen, heisenbergVecL 1, fun h0 ↦ ?_⟩
    have h := congrFun (congrArg HeisenbergAlg.vec h0) (.inl 0)
    rw [schrodingerDeriv_apply_vec_inl] at h
    simp [so2Gen, Matrix.mulVec, dotProduct, Pi.single_apply] at h

end FinTwoCounterexample

/-! ### Concrete rank-`1` and rank-`3` non-vacuity witnesses -/

section ConcreteWitness

/-- Non-vacuity witness at `l = Fin 1` (`n = 1`): `SymplecticOscillator (Fin 1) ℂ` and the
genuine `6`-dimensional Schrödinger algebra `SchrodingerAlg (Fin 1) ℂ` (with nontrivial
`sl₂(ℂ)`-action on `H₁`) are finite-dimensional, perfect, non-semisimple Lie algebras in which
`⁅e₀, e₁⁆ = z ≠ 0` and all symmetric biderivations vanish. -/
theorem oscillator_fin_one_witness :
    ⁅(heisenbergVecL (0 : Fin 1) : HeisenbergAlg (Fin 1) ℂ),
        (heisenbergVecR 0 : HeisenbergAlg (Fin 1) ℂ)⁆ = heisenbergZ ∧
      (heisenbergZ : HeisenbergAlg (Fin 1) ℂ) ≠ 0 ∧
      FiniteDimensional ℂ (SymplecticOscillator (Fin 1) ℂ) ∧
      derivedSeries ℂ (SymplecticOscillator (Fin 1) ℂ) 1 = ⊤ ∧
      ¬ IsSemisimple ℂ (SymplecticOscillator (Fin 1) ℂ) ∧
      (∀ δ : SymplecticOscillator (Fin 1) ℂ →ₗ[ℂ]
          SymplecticOscillator (Fin 1) ℂ →ₗ[ℂ] SymplecticOscillator (Fin 1) ℂ,
        IsSymmetricBiderivation δ → δ = 0) ∧
      FiniteDimensional ℂ (SchrodingerAlg (Fin 1) ℂ) ∧
      (∃ A : SpecialLinear.sl (Fin 2) ℂ, ∃ u : HeisenbergAlg (Fin 1) ℂ,
        schrodingerDeriv (Fin 1) ℂ (A, 0) u ≠ 0) ∧
      derivedSeries ℂ (SchrodingerAlg (Fin 1) ℂ) 1 = ⊤ ∧
      ¬ IsSemisimple ℂ (SchrodingerAlg (Fin 1) ℂ) ∧
      (∀ δ : SchrodingerAlg (Fin 1) ℂ →ₗ[ℂ]
          SchrodingerAlg (Fin 1) ℂ →ₗ[ℂ] SchrodingerAlg (Fin 1) ℂ,
        IsSymmetricBiderivation δ → δ = 0) :=
  let hcard : Fintype.card (Fin 1) ≠ 2 := by decide
  ⟨bracket_heisenbergVecL_heisenbergVecR 0,
    heisenbergZ_ne_zero,
    inferInstance,
    derivedSeries_symplecticOscillator_eq_top (Fin 1),
    not_isSemisimple_symplecticOscillator (Fin 1),
    fun _ hδ ↦ symmetric_biderivation_symplecticOscillator_adjoint_eq_zero hδ,
    inferInstance,
    sl2DiagH_deriv_ne_zero (0 : Fin 1),
    derivedSeries_schrodinger_eq_top (Fin 1) hcard,
    not_isSemisimple_schrodinger (Fin 1),
    fun _ hδ ↦ symmetric_biderivation_schrodinger_adjoint_eq_zero hcard hδ⟩

/-- Non-vacuity witness at `l = Fin 3` (`n = 3`): the genuine `13`-dimensional Schrödinger Lie
algebra `SchrodingerAlg (Fin 3) ℂ = (sl₂(ℂ) ⊕ so₃(ℂ)) ⋉ H₃` is finite-dimensional, perfect,
non-semisimple, has nontrivial actions of both `sl₂(ℂ)` and `so₃(ℂ)` on `H₃`, satisfies
`⁅e_i, e_{3+i}⁆ = z ≠ 0`, and admits only trivial symmetric biderivations. -/
theorem schrodinger_fin_three_witness :
    (∀ i : Fin 3, ⁅(heisenbergVecL i : HeisenbergAlg (Fin 3) ℂ),
        (heisenbergVecR i : HeisenbergAlg (Fin 3) ℂ)⁆ = heisenbergZ) ∧
      (heisenbergZ : HeisenbergAlg (Fin 3) ℂ) ≠ 0 ∧
      (∃ A : SpecialLinear.sl (Fin 2) ℂ, ∃ u : HeisenbergAlg (Fin 3) ℂ,
        schrodingerDeriv (Fin 3) ℂ (A, 0) u ≠ 0) ∧
      (∃ B : Orthogonal.so (Fin 3) ℂ, ∃ u : HeisenbergAlg (Fin 3) ℂ,
        schrodingerDeriv (Fin 3) ℂ (0, B) u ≠ 0) ∧
      FiniteDimensional ℂ (SchrodingerAlg (Fin 3) ℂ) ∧
      derivedSeries ℂ (SchrodingerAlg (Fin 3) ℂ) 1 = ⊤ ∧
      ¬ IsSemisimple ℂ (SchrodingerAlg (Fin 3) ℂ) ∧
      (∀ δ : SchrodingerAlg (Fin 3) ℂ →ₗ[ℂ]
          SchrodingerAlg (Fin 3) ℂ →ₗ[ℂ] SchrodingerAlg (Fin 3) ℂ,
        IsSymmetricBiderivation δ → δ = 0) := by
  have hcard : Fintype.card (Fin 3) ≠ 2 := by decide
  refine ⟨fun i ↦ bracket_heisenbergVecL_heisenbergVecR i, heisenbergZ_ne_zero,
    sl2DiagH_deriv_ne_zero (0 : Fin 3), ?_, inferInstance,
    derivedSeries_schrodinger_eq_top (Fin 3) hcard, not_isSemisimple_schrodinger (Fin 3),
    fun _ hδ ↦ symmetric_biderivation_schrodinger_adjoint_eq_zero hcard hδ⟩
  let B : Orthogonal.so (Fin 3) ℂ :=
    ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], by
      rw [Orthogonal.mem_so]; ext a b; fin_cases a <;> fin_cases b <;> simp⟩
  refine ⟨B, heisenbergVecL 1, fun h0 ↦ ?_⟩
  have h := congrFun (congrArg HeisenbergAlg.vec h0) (.inl 0)
  rw [schrodingerDeriv_apply_vec_inl] at h
  simp [B, Matrix.mulVec, dotProduct, Pi.single_apply] at h

end ConcreteWitness

/-! ### Degeneration of the literal `main.tex:658` `sp_{2n}` misprint -/

section LiteralSpDegeneration

/-- **Degeneration of the literal `main.tex:658` `sp_{2n}` print**: any Lie algebra homomorphism
`ψ : (sl₂(ℂ) × sp l ℂ) →ₗ⁅ℂ⁆ LieDerivation ℂ (HeisenbergAlg l ℂ) (HeisenbergAlg l ℂ)`
agreeing with `symplecticHeisenbergDeriv l ℂ` on `(0, X)` and killing `z = ⟨0, 1⟩` must factor
through `LieHom.snd`, so `sl₂(ℂ)` acts identically trivially. -/
theorem sl2_prod_sp_heisenbergDeriv_eq_snd {l : Type*} [Fintype l] [DecidableEq l]
    (ψ : (SpecialLinear.sl (Fin 2) ℂ × Symplectic.sp l ℂ) →ₗ⁅ℂ⁆
      LieDerivation ℂ (HeisenbergAlg l ℂ) (HeisenbergAlg l ℂ))
    (hsp : ∀ X : Symplectic.sp l ℂ, ψ (0, X) = symplecticHeisenbergDeriv l ℂ X)
    (hz : ∀ A X, ψ (A, X) (⟨0, 1⟩ : HeisenbergAlg l ℂ) = 0) :
    ψ = (symplecticHeisenbergDeriv l ℂ).comp
      (LieHom.snd ℂ (SpecialLinear.sl (Fin 2) ℂ) (Symplectic.sp l ℂ)) := by
  let matOf (A : SpecialLinear.sl (Fin 2) ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ :=
    fun i j ↦ (ψ (A, 0) ⟨Pi.single j 1, 0⟩).vec i
  have hvec_eq (A : SpecialLinear.sl (Fin 2) ℂ) (v : l ⊕ l → ℂ) :
      (ψ (A, 0) ⟨v, 0⟩).vec = matOf A *ᵥ v := by
    have hu : (⟨v, 0⟩ : HeisenbergAlg l ℂ) =
        ∑ j : l ⊕ l, v j • (⟨Pi.single j 1, 0⟩ : HeisenbergAlg l ℂ) := by
      ext a
      · rcases a with y | y <;> simp [Pi.single_apply]
      · simp
    ext i
    conv_lhs => rw [hu, map_sum]
    simp only [map_smul, HeisenbergAlg.sum_vec, Finset.sum_apply, HeisenbergAlg.smul_vec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, matOf]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcomm_deriv (A : SpecialLinear.sl (Fin 2) ℂ) (X : Symplectic.sp l ℂ) :
      ⁅ψ (A, 0), ψ (0, X)⁆ = 0 := by
    rw [← ψ.map_lie, show ⁅(A, (0 : Symplectic.sp l ℂ)),
      ((0 : SpecialLinear.sl (Fin 2) ℂ), X)⁆ = 0 from Prod.ext (by simp) (by simp), map_zero]
  have hcomm_mat (A : SpecialLinear.sl (Fin 2) ℂ) (X : Matrix (l ⊕ l) (l ⊕ l) ℂ)
      (hX : X ∈ Symplectic.sp l ℂ) : Commute (matOf A) X := by
    let Xs : Symplectic.sp l ℂ := ⟨X, hX⟩
    have hc (u) : ψ (A, 0) (ψ (0, Xs) u) - ψ (0, Xs) (ψ (A, 0) u) = 0 := by
      rw [← LieDerivation.lie_apply, hcomm_deriv A Xs, LieDerivation.zero_apply]
    ext i j
    have hcj := congrArg (fun z : HeisenbergAlg l ℂ ↦ z.vec i) (hc ⟨Pi.single j 1, 0⟩)
    simp only [HeisenbergAlg.sub_vec, Pi.sub_apply, hsp Xs, symplecticHeisenbergDeriv_apply,
      hvec_eq A _, HeisenbergAlg.zero_vec, Pi.zero_apply, sub_eq_zero] at hcj
    change (matOf A * X) i j = (X * matOf A) i j
    have hmul (M N : Matrix (l ⊕ l) (l ⊕ l) ℂ) :
        (M * N) i j = (M *ᵥ (N *ᵥ Pi.single j 1)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul, hmul]; exact hcj
  have hcent_zero (A : SpecialLinear.sl (Fin 2) ℂ) (v : l ⊕ l → ℂ) :
      (ψ (A, 0) ⟨v, 0⟩).cent = 0 := by
    have hact (X : Symplectic.sp l ℂ) (w : l ⊕ l → ℂ) : (ψ (A, 0) ⟨X.1 *ᵥ w, 0⟩).cent = 0 := by
      have hc := congrArg HeisenbergAlg.cent
        (by rw [← LieDerivation.lie_apply, hcomm_deriv A X, LieDerivation.zero_apply] :
          ψ (A, 0) (ψ (0, X) ⟨w, 0⟩) - ψ (0, X) (ψ (A, 0) ⟨w, 0⟩) = 0)
      simpa [hsp X] using hc
    have hu : (⟨v, 0⟩ : HeisenbergAlg l ℂ) =
        ∑ i : l, v (.inl i) • (⟨Pi.single (.inl i) 1, 0⟩ : HeisenbergAlg l ℂ) +
        ∑ i : l, v (.inr i) • (⟨Pi.single (.inr i) 1, 0⟩ : HeisenbergAlg l ℂ) := by
      ext x
      · rcases x with j | j <;> simp [Pi.single_apply]
      · simp
    let H (i : l) : Symplectic.sp l ℂ :=
      ⟨Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1,
        Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i i⟩
    have hL (i : l) : (ψ (A, 0) ⟨Pi.single (.inl i) 1, 0⟩).cent = 0 := by
      have h := hact (H i) (Pi.single (.inl i) 1)
      rwa [show (H i).1 *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 from
        sp_diag_mulVec_single_inl i] at h
    have hR (i : l) : (ψ (A, 0) ⟨Pi.single (.inr i) 1, 0⟩).cent = 0 := by
      have h := hact (H i) (-Pi.single (.inr i) 1)
      rwa [show (H i).1 *ᵥ (-Pi.single (.inr i) 1) = Pi.single (.inr i) 1 from
        sp_diag_mulVec_single_inr i] at h
    rw [hu, map_add, map_sum, map_sum]; simp [map_smul, hL, hR]
  have hbr_zero (A B : SpecialLinear.sl (Fin 2) ℂ) : ψ (⁅A, B⁆, 0) = 0 := by
    have hder : ψ (⁅A, B⁆, 0) = ⁅ψ (A, 0), ψ (B, 0)⁆ := by
      rw [show (⁅A, B⁆, (0 : Symplectic.sp l ℂ)) =
        ⁅(A, (0 : Symplectic.sp l ℂ)), (B, 0)⁆ from Prod.ext rfl (by simp), ψ.map_lie]
    obtain ⟨cA, hcA⟩ := Matrix.mem_range_scalar_of_commute_sp (matOf A) (hcomm_mat A)
    obtain ⟨cB, hcB⟩ := Matrix.mem_range_scalar_of_commute_sp (matOf B) (hcomm_mat B)
    have hact_mat (C : SpecialLinear.sl (Fin 2) ℂ) (w : l ⊕ l → ℂ) :
        ψ (C, 0) ⟨w, 0⟩ = ⟨matOf C *ᵥ w, 0⟩ := by ext <;> simp [hvec_eq C, hcent_zero C]
    apply LieDerivation.ext; intro u
    have hu : u = ⟨u.vec, 0⟩ + u.cent • (⟨0, 1⟩ : HeisenbergAlg l ℂ) := by ext <;> simp
    rw [hu, map_add, map_smul, hz (⁅A, B⁆) 0, smul_zero, add_zero, hder,
      LieDerivation.lie_apply, hact_mat A, hact_mat B, hact_mat A, hact_mat B]
    ext
    · rw [HeisenbergAlg.sub_vec, LieDerivation.zero_apply, HeisenbergAlg.zero_vec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hcA, ← hcB]
      simp [Matrix.scalar_apply, mul_comm]
    · simp
  have hsl_zero (A : SpecialLinear.sl (Fin 2) ℂ) : ψ (A, 0) = 0 := by
    have _instSl2K : IsKilling ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
      (hasTrivialRadical_iff_isKilling ℂ _).mp inferInstance
    have hmem : A ∈ (derivedSeries ℂ (SpecialLinear.sl (Fin 2) ℂ) 1 : Submodule ℂ _) := by
      rw [TauCeti.derivedSeries_one_eq_top_of_isKilling ℂ _]; trivial
    rw [coe_derivedSeries_one_eq] at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx => obtain ⟨A₁, A₂, rfl⟩ := hx; exact hbr_zero A₁ A₂
    | zero => change ψ 0 = 0; simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      rw [show (x₁ + x₂, (0 : Symplectic.sp l ℂ)) = (x₁, 0) + (x₂, 0) from
        Prod.ext rfl (by simp), map_add, hx₁, hx₂, add_zero]
    | smul c x _ hx =>
      rw [show (c • x, (0 : Symplectic.sp l ℂ)) = c • (x, 0) from
        Prod.ext rfl (by simp), map_smul, hx, smul_zero]
  apply LieHom.ext; intro p
  rw [show p = (p.1, 0) + (0, p.2) from Prod.ext (by simp) (by simp),
    map_add, hsl_zero p.1, zero_add, hsp p.2]
  ext u <;> simp

end LiteralSpDegeneration

end Papers.arxiv_2407_05581
