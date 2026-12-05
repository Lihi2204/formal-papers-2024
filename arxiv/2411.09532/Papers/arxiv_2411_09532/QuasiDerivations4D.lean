module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09532.QuasiDerivationsLow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Characterizations of Derivations and Quasi-Derivations in Dimension 4

Formalization of Section 5 exact coordinate matrix characterizations for `Der(Z)` and `QDer(Z)`
across all 4-dimensional complex Zinbiel algebras `z4Zero ℂ` and `z4One ℂ`–`z4Twelve ℂ`, together
with Case-2 standard-axiom disproofs of the erroneous `QDer` and `Der` matrix tables in Theorem
5.3 (`main.tex` L1022–1325).

## Main results

- `mem_zinbielDer_z4Zero_iff`..`mem_zinbielQuasiDer_z4Twelve_iff`: exact `↔` matrix
  characterizations of `Der(Z)` and `QDer(Z)` for `z4Zero ℂ` and `z4One ℂ`–`z4Twelve ℂ`.
- `thm_5_3_qder_disproof`: Case-2 standard-axiom refutation of the `QDer` matrix tables for every
  non-abelian 4D class in Theorem 5.3 (and note that `z4Zero ℂ` has `QDer = ⊤` while omitted).
- `thm_5_3_der_disproof`: Case-2 standard-axiom refutation of all false `Der` matrix tables in
  Theorem 5.3 (`Z₄⁸(α ≠ 0)`, `Z₄⁹(α ≠ 0)`, `Z₄⁹(0)`, `Z₄¹⁰`, and `Z₄¹³`–`Z₄¹⁶`).

## Source correspondence

- `main.tex` (`arXiv:2411.09532`), Section 5 (L1022–1325):
  - Theorem 5.3: 4D `Der` (partially refuted) and `QDer` (all rows refuted).

## Formalization notes

See `Papers/arxiv_2411_09532/README.md` (`## Refuted Key Results`) for Case-2 refutations of
Theorem 5.3.
-/

public section

namespace Papers.arxiv_2411_09532

section Helpers

private noncomputable def bilinLinMap {n : ℕ} {R : Type*} [CommRing R]
    (Z₁ Z₂ : ZinbielAlgebra R (Fin n → R)) : algRing Z₁ →ₗ[R] algRing Z₂ where
  toFun x := LinearMap.toBilinAlg Z₂.prec x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem bilinLinMap_comp_symm {n : ℕ} {R : Type*} [CommRing R]
    (Z₁ Z₂ : ZinbielAlgebra R (Fin n → R)) (x : algRing Z₂) :
    bilinLinMap Z₁ Z₂ (bilinLinMap Z₂ Z₁ x) = x := rfl

private theorem bilinLinMap_mul {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (x y : algRing Z) :
    bilinLinMap Z (structZinbiel γ hγ) (x * y) =
      bilinLinMap Z (structZinbiel γ hγ) x * bilinLinMap Z (structZinbiel γ hγ) y := by
  ext k
  change (Z.prec x.val y.val) k = ((structZinbiel γ hγ).prec x.val y.val) k
  rw [hZ, structZinbiel_prec_apply, structBil_apply]

private theorem bilinLinMap_symm_mul {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (x y : algRing (structZinbiel γ hγ)) :
    bilinLinMap (structZinbiel γ hγ) Z (x * y) =
      bilinLinMap (structZinbiel γ hγ) Z x * bilinLinMap (structZinbiel γ hγ) Z y := by
  ext k
  change ((structZinbiel γ hγ).prec x.val y.val) k = (Z.prec x.val y.val) k
  rw [hZ, structZinbiel_prec_apply, structBil_apply]

private def conjEnd {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (g : B →ₗ[R] A)
    (d : Module.End R A) : Module.End R B :=
  (f.comp d).comp g

private theorem endMatrixEquiv_conj_eq {n : ℕ} {R : Type*} [CommRing R]
    (Z₁ Z₂ : ZinbielAlgebra R (Fin n → R)) (d : Module.End R (algRing Z₁)) :
    endMatrixEquiv Z₂ (conjEnd (bilinLinMap Z₁ Z₂) (bilinLinMap Z₂ Z₁) d) =
      endMatrixEquiv Z₁ d := by
  ext i j
  have hbasis : bilinLinMap Z₂ Z₁ (structBasis Z₂ j) = structBasis Z₁ j := by
    ext k
    change (structBasis Z₂ j).val k = (structBasis Z₁ j).val k
    simp [structBasis_val]
  rw [endMatrixEquiv_apply, endMatrixEquiv_apply]
  change (bilinLinMap Z₁ Z₂ (d (bilinLinMap Z₂ Z₁ (structBasis Z₂ j)))).val i =
    (d (structBasis Z₁ j)).val i
  rw [hbasis]
  rfl

private theorem mem_zinbielDer_of_prec {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (γ : Fin n → Fin n → Fin n → R)
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielDer Z ↔
      ∀ i j p : Fin n,
        ∑ k : Fin n,
          (endMatrixEquiv Z d k i * γ k j p + endMatrixEquiv Z d k j * γ i k p -
            γ i j k * endMatrixEquiv Z d p k) = 0 := by
  let Z' := structZinbiel γ hγ
  let f := bilinLinMap Z Z'
  let g := bilinLinMap Z' Z
  let d' := conjEnd f g d
  have hmem : d ∈ zinbielDer Z ↔ d' ∈ zinbielDer Z' := by
    simp only [mem_zinbielDer_iff]
    constructor
    · intro hd p q
      have h := congrArg (bilinLinMap Z (structZinbiel γ hγ))
        (hd (bilinLinMap (structZinbiel γ hγ) Z p) (bilinLinMap (structZinbiel γ hγ) Z q))
      rw [← bilinLinMap_symm_mul hγ hZ, map_add, bilinLinMap_mul hγ hZ,
        bilinLinMap_mul hγ hZ, bilinLinMap_comp_symm, bilinLinMap_comp_symm] at h
      simpa only [d', conjEnd, f, g, Z', LinearMap.comp_apply] using h
    · intro hd p q
      have h := congrArg (bilinLinMap (structZinbiel γ hγ) Z)
        (hd (bilinLinMap Z (structZinbiel γ hγ) p) (bilinLinMap Z (structZinbiel γ hγ) q))
      rw [← bilinLinMap_mul hγ hZ, map_add, bilinLinMap_symm_mul hγ hZ,
        bilinLinMap_symm_mul hγ hZ, bilinLinMap_comp_symm, bilinLinMap_comp_symm] at h
      simpa only [d', conjEnd, f, g, Z', LinearMap.comp_apply, bilinLinMap_comp_symm] using h
  rw [hmem, mem_zinbielDer_endMatrixEquiv_iff d', endMatrixEquiv_conj_eq Z Z' d]

private theorem mem_zinbielQuasiDer_of_prec {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (γ : Fin n → Fin n → Fin n → R)
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielQuasiDer Z ↔
      ∃ D' : Matrix (Fin n) (Fin n) R,
        ∀ i j p : Fin n,
          ∑ k : Fin n,
            (endMatrixEquiv Z d k i * γ k j p + endMatrixEquiv Z d k j * γ i k p -
              γ i j k * D' p k) = 0 := by
  let Z' := structZinbiel γ hγ
  let f := bilinLinMap Z Z'
  let g := bilinLinMap Z' Z
  let d' := conjEnd f g d
  have hmem : d ∈ zinbielQuasiDer Z ↔ d' ∈ zinbielQuasiDer Z' := by
    simp only [mem_zinbielQuasiDer_iff, isQuasiDeriv_iff]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨conjEnd f g h, fun p q ↦ ?_⟩
      have he := congrArg (bilinLinMap Z (structZinbiel γ hγ))
        (hh (bilinLinMap (structZinbiel γ hγ) Z p) (bilinLinMap (structZinbiel γ hγ) Z q))
      rw [map_add, bilinLinMap_mul hγ hZ, bilinLinMap_mul hγ hZ,
        ← bilinLinMap_symm_mul hγ hZ, bilinLinMap_comp_symm, bilinLinMap_comp_symm] at he
      simpa only [d', conjEnd, f, g, Z', LinearMap.comp_apply] using he
    · rintro ⟨h, hh⟩
      refine ⟨conjEnd g f h, fun p q ↦ ?_⟩
      have he := congrArg (bilinLinMap (structZinbiel γ hγ) Z)
        (hh (bilinLinMap Z (structZinbiel γ hγ) p) (bilinLinMap Z (structZinbiel γ hγ) q))
      rw [map_add, bilinLinMap_symm_mul hγ hZ, bilinLinMap_symm_mul hγ hZ,
        ← bilinLinMap_mul hγ hZ, bilinLinMap_comp_symm, bilinLinMap_comp_symm] at he
      simpa only [d', conjEnd, f, g, Z', LinearMap.comp_apply, bilinLinMap_comp_symm] using he
  rw [hmem, mem_zinbielQuasiDer_endMatrixEquiv_iff d', endMatrixEquiv_conj_eq Z Z' d]

private theorem sum_fin4_out3_sub {R : Type*} [CommRing R]
    (γ : Fin 4 → Fin 4 → Fin 4 → R) (h012 : ∀ i j k : Fin 4, k ≠ 3 → γ i j k = 0)
    (f g : Fin 4 → R) (i j : Fin 4) :
    (∑ k : Fin 4, (f k - γ i j k * g k)) = (∑ k : Fin 4, f k) - γ i j 3 * g 3 := by
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_four, h012 i j 0 (by decide), h012 i j 1 (by decide), h012 i j 2 (by decide)]
  ring

private theorem sum_fin4_out23_sub {R : Type*} [CommRing R]
    (γ : Fin 4 → Fin 4 → Fin 4 → R) (h01 : ∀ i j k : Fin 4, k ≠ 2 → k ≠ 3 → γ i j k = 0)
    (f g : Fin 4 → R) (i j : Fin 4) :
    (∑ k : Fin 4, (f k - γ i j k * g k)) =
      (∑ k : Fin 4, f k) - (γ i j 2 * g 2 + γ i j 3 * g 3) := by
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_four, h01 i j 0 (by decide) (by decide), h01 i j 1 (by decide) (by decide)]
  ring

private theorem mem_zinbielDer_fin4_out3_iff {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin 4 → R)) (γ : Fin 4 → Fin 4 → Fin 4 → R)
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    (h012 : ∀ i j k : Fin 4, k ≠ 3 → γ i j k = 0) (h00 : γ 0 0 3 = 1)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielDer Z ↔
      endMatrixEquiv Z d 0 3 = 0 ∧ endMatrixEquiv Z d 1 3 = 0 ∧
        endMatrixEquiv Z d 2 3 = 0 ∧
        ∀ i j : Fin 4,
          (∑ k : Fin 4,
            (endMatrixEquiv Z d k i * γ k j 3 + endMatrixEquiv Z d k j * γ i k 3)) -
            γ i j 3 * endMatrixEquiv Z d 3 3 = 0 := by
  rw [mem_zinbielDer_of_prec Z γ hγ hZ]
  simp_rw [sum_fin4_out3_sub γ h012]
  constructor
  · intro h
    have hp : ∀ p : Fin 4, p ≠ 3 → endMatrixEquiv Z d p 3 = 0 := fun p hp ↦ by
      have h0 := h 0 0 p
      simp only [h012 _ _ p hp, mul_zero, add_zero, Finset.sum_const_zero, h00, one_mul,
        zero_sub, neg_eq_zero] at h0
      exact h0
    exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), fun i j ↦ h i j 3⟩
  · rintro ⟨h03, h13, h23, h3⟩ i j p
    fin_cases p
    · simp [h012 _ _ 0 (by decide), h03]
    · simp [h012 _ _ 1 (by decide), h13]
    · simp [h012 _ _ 2 (by decide), h23]
    · exact h3 i j

private theorem mem_zinbielQuasiDer_fin4_out3_iff {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin 4 → R)) (γ : Fin 4 → Fin 4 → Fin 4 → R)
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    (h012 : ∀ i j k : Fin 4, k ≠ 3 → γ i j k = 0)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielQuasiDer Z ↔
      ∃ c : R, ∀ i j : Fin 4,
        (∑ k : Fin 4,
          (endMatrixEquiv Z d k i * γ k j 3 + endMatrixEquiv Z d k j * γ i k 3)) -
          γ i j 3 * c = 0 := by
  rw [mem_zinbielQuasiDer_of_prec Z γ hγ hZ]
  simp_rw [sum_fin4_out3_sub γ h012]
  constructor
  · rintro ⟨D', hD'⟩
    exact ⟨D' 3 3, fun i j ↦ hD' i j 3⟩
  · rintro ⟨c, hc⟩
    refine ⟨Matrix.single 3 3 c, fun i j p ↦ ?_⟩
    fin_cases p
    · simp [h012 _ _ 0 (by decide)]
    · simp [h012 _ _ 1 (by decide)]
    · simp [h012 _ _ 2 (by decide)]
    · simpa using hc i j

private theorem mem_zinbielDer_fin4_out23_iff {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin 4 → R)) (γ : Fin 4 → Fin 4 → Fin 4 → R)
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    (h01 : ∀ i j k : Fin 4, k ≠ 2 → k ≠ 3 → γ i j k = 0)
    (i₂ j₂ i₃ j₃ : Fin 4) (h22 : γ i₂ j₂ 2 = 1) (h23 : γ i₂ j₂ 3 = 0)
    (h32 : γ i₃ j₃ 2 = 0) (h33 : γ i₃ j₃ 3 = 1)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielDer Z ↔
      endMatrixEquiv Z d 0 2 = 0 ∧ endMatrixEquiv Z d 0 3 = 0 ∧
        endMatrixEquiv Z d 1 2 = 0 ∧ endMatrixEquiv Z d 1 3 = 0 ∧
        ∀ i j : Fin 4,
          (∑ k : Fin 4,
            (endMatrixEquiv Z d k i * γ k j 2 + endMatrixEquiv Z d k j * γ i k 2)) -
            (γ i j 2 * endMatrixEquiv Z d 2 2 + γ i j 3 * endMatrixEquiv Z d 2 3) = 0 ∧
          (∑ k : Fin 4,
            (endMatrixEquiv Z d k i * γ k j 3 + endMatrixEquiv Z d k j * γ i k 3)) -
            (γ i j 2 * endMatrixEquiv Z d 3 2 + γ i j 3 * endMatrixEquiv Z d 3 3) = 0 := by
  rw [mem_zinbielDer_of_prec Z γ hγ hZ]
  simp_rw [sum_fin4_out23_sub γ h01]
  constructor
  · intro h
    have h02 : endMatrixEquiv Z d 0 2 = 0 := by
      simpa [h01 _ _ 0 (by decide) (by decide), h22, h23] using h i₂ j₂ 0
    have h03 : endMatrixEquiv Z d 0 3 = 0 := by
      simpa [h01 _ _ 0 (by decide) (by decide), h32, h33] using h i₃ j₃ 0
    have h12 : endMatrixEquiv Z d 1 2 = 0 := by
      simpa [h01 _ _ 1 (by decide) (by decide), h22, h23] using h i₂ j₂ 1
    have h13 : endMatrixEquiv Z d 1 3 = 0 := by
      simpa [h01 _ _ 1 (by decide) (by decide), h32, h33] using h i₃ j₃ 1
    exact ⟨h02, h03, h12, h13, fun i j ↦ ⟨h i j 2, h i j 3⟩⟩
  · rintro ⟨h02, h03, h12, h13, h23M⟩ i j p
    fin_cases p
    · simp [h01 _ _ 0 (by decide) (by decide), h02, h03]
    · simp [h01 _ _ 1 (by decide) (by decide), h12, h13]
    · exact (h23M i j).1
    · exact (h23M i j).2

private theorem mem_zinbielQuasiDer_fin4_out23_iff {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin 4 → R)) (γ : Fin 4 → Fin 4 → Fin 4 → R)
    (hγ : IsZinbielOp (structBil γ)) (hZ : ∀ x y : Fin 4 → R, Z.prec x y = structBil γ x y)
    (h01 : ∀ i j k : Fin 4, k ≠ 2 → k ≠ 3 → γ i j k = 0)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielQuasiDer Z ↔
      ∃ a₂₂ a₂₃ a₃₂ a₃₃ : R, ∀ i j : Fin 4,
        (∑ k : Fin 4,
          (endMatrixEquiv Z d k i * γ k j 2 + endMatrixEquiv Z d k j * γ i k 2)) -
          (γ i j 2 * a₂₂ + γ i j 3 * a₂₃) = 0 ∧
        (∑ k : Fin 4,
          (endMatrixEquiv Z d k i * γ k j 3 + endMatrixEquiv Z d k j * γ i k 3)) -
          (γ i j 2 * a₃₂ + γ i j 3 * a₃₃) = 0 := by
  rw [mem_zinbielQuasiDer_of_prec Z γ hγ hZ]
  simp_rw [sum_fin4_out23_sub γ h01]
  constructor
  · rintro ⟨D', hD'⟩
    exact ⟨D' 2 2, D' 2 3, D' 3 2, D' 3 3, fun i j ↦ ⟨hD' i j 2, hD' i j 3⟩⟩
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, ha⟩
    let D' : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of fun p k ↦
        if p = 2 then (if k = 2 then a₂₂ else if k = 3 then a₂₃ else 0)
        else if p = 3 then (if k = 2 then a₃₂ else if k = 3 then a₃₃ else 0)
        else 0
    refine ⟨D', fun i j p ↦ ?_⟩
    fin_cases p
    · simp [D', h01 _ _ 0 (by decide) (by decide)]
    · simp [D', h01 _ _ 1 (by decide) (by decide)]
    · simpa [D'] using (ha i j).1
    · simpa [D'] using (ha i j).2

end Helpers

section ZeroAndFirstFive

/-- Exact characterization of `Der(Z₄⁰)`: every linear endomorphism is a derivation. -/
theorem mem_zinbielDer_z4Zero_iff (d : Module.End ℂ (algRing (z4Zero ℂ))) :
    d ∈ zinbielDer (z4Zero ℂ) ↔ True := by
  rw [mem_zinbielDer_of_prec (z4Zero ℂ) (z4ZeroStruct ℂ)
    (isZinbielOp_z4ZeroStruct ℂ) (z4Zero_prec_apply ℂ)]
  simp

/-- Exact characterization of `QDer(Z₄⁰)`: every linear endomorphism is a quasi-derivation. -/
theorem mem_zinbielQuasiDer_z4Zero_iff (d : Module.End ℂ (algRing (z4Zero ℂ))) :
    d ∈ zinbielQuasiDer (z4Zero ℂ) ↔ True := by
  rw [mem_zinbielQuasiDer_of_prec (z4Zero ℂ) (z4ZeroStruct ℂ)
    (isZinbielOp_z4ZeroStruct ℂ) (z4Zero_prec_apply ℂ)]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- Exact characterization of `Der(Z₄¹)`. -/
theorem mem_zinbielDer_z4One_iff (d : Module.End ℂ (algRing (z4One ℂ))) :
    d ∈ zinbielDer (z4One ℂ) ↔
      endMatrixEquiv (z4One ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4One ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4One ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4One ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4One ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4One ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4One ℂ) d 1 1 = 2 * endMatrixEquiv (z4One ℂ) d 0 0 ∧
        endMatrixEquiv (z4One ℂ) d 2 1 = 3 * endMatrixEquiv (z4One ℂ) d 1 0 ∧
        endMatrixEquiv (z4One ℂ) d 2 2 = 3 * endMatrixEquiv (z4One ℂ) d 0 0 ∧
        endMatrixEquiv (z4One ℂ) d 3 1 = 4 * endMatrixEquiv (z4One ℂ) d 2 0 ∧
        endMatrixEquiv (z4One ℂ) d 3 2 = 6 * endMatrixEquiv (z4One ℂ) d 1 0 ∧
        endMatrixEquiv (z4One ℂ) d 3 3 = 4 * endMatrixEquiv (z4One ℂ) d 0 0 := by
  rw [mem_zinbielDer_of_prec (z4One ℂ) (z4OneStruct ℂ)
    (isZinbielOp_z4OneStruct ℂ) (z4One_prec_apply ℂ)]
  constructor
  · intro h
    set M := endMatrixEquiv (z4One ℂ) d
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 3 1
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 3 2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 3 3
    have e021 : M 0 2 - M 1 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 2 1
    have e022 : M 1 2 - M 2 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 2 2
    have e011 : M 0 1 - M 1 2 = 0 := by simpa [Fin.sum_univ_four] using h 0 1 1
    have e001 : M 0 0 + M 0 0 - M 1 1 = 0 := by simpa [Fin.sum_univ_four] using h 0 0 1
    have e002 : M 1 0 * 2 + M 1 0 - M 2 1 = 0 := by simpa [Fin.sum_univ_four] using h 0 0 2
    have e012 : M 0 0 + M 1 1 - M 2 2 = 0 := by simpa [Fin.sum_univ_four] using h 0 1 2
    have e003 : M 2 0 * 3 + M 2 0 - M 3 1 = 0 := by simpa [Fin.sum_univ_four] using h 0 0 3
    have e013 : M 1 0 * 3 + M 2 1 - M 3 2 = 0 := by simpa [Fin.sum_univ_four] using h 0 1 3
    have e023 : M 0 0 + M 2 2 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 2 3
    have h12 : M 1 2 = 0 := by linear_combination e022 + h23
    have h11 : M 1 1 = 2 * M 0 0 := by linear_combination -e001
    have h21 : M 2 1 = 3 * M 1 0 := by linear_combination -e002
    have h22 : M 2 2 = 3 * M 0 0 := by linear_combination -e012 + h11
    exact ⟨by linear_combination e011 + h12, by linear_combination e021 + h13, h03, h12, h13,
      h23, h11, h21, h22, by linear_combination -e003, by linear_combination -e013 + h21,
      by linear_combination -e023 + h22⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23, h11, h21, h22, h31, h32, h33⟩ i j p
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, h01, h02, h03, h12, h13, h23, h11, h21, h22, h31, h32, h33]; all_goals ring

/-- Exact characterization of `QDer(Z₄¹)`. -/
theorem mem_zinbielQuasiDer_z4One_iff (d : Module.End ℂ (algRing (z4One ℂ))) :
    d ∈ zinbielQuasiDer (z4One ℂ) ↔
      endMatrixEquiv (z4One ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4One ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4One ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4One ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4One ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4One ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4One ℂ) d 2 1 = 3 * endMatrixEquiv (z4One ℂ) d 1 0 ∧
        endMatrixEquiv (z4One ℂ) d 2 2 =
          2 * endMatrixEquiv (z4One ℂ) d 1 1 - endMatrixEquiv (z4One ℂ) d 0 0 := by
  rw [mem_zinbielQuasiDer_of_prec (z4One ℂ) (z4OneStruct ℂ)
    (isZinbielOp_z4OneStruct ℂ) (z4One_prec_apply ℂ)]
  constructor
  · rintro ⟨D', h⟩
    set M := endMatrixEquiv (z4One ℂ) d
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 3 1
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 3 2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 3 3
    have e011 : M 0 1 - D' 1 2 = 0 := by simpa [Fin.sum_univ_four] using h 0 1 1
    have e101 : M 0 1 - 2 * D' 1 2 = 0 := by simpa [Fin.sum_univ_four] using h 1 0 1
    have e021 : M 0 2 - D' 1 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 2 1
    have e201 : M 0 2 - 3 * D' 1 3 = 0 := by simpa [Fin.sum_univ_four] using h 2 0 1
    have e022 : M 1 2 - D' 2 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 2 2
    have e202 : M 1 2 * 2 - 3 * D' 2 3 = 0 := by simpa [Fin.sum_univ_four] using h 2 0 2
    have e013 : M 1 0 * 3 + M 2 1 - D' 3 2 = 0 := by simpa [Fin.sum_univ_four] using h 0 1 3
    have e103 : M 1 0 * 3 + M 2 1 * 3 - 2 * D' 3 2 = 0 := by
      simpa [Fin.sum_univ_four] using h 1 0 3
    have e023 : M 0 0 + M 2 2 - D' 3 3 = 0 := by simpa [Fin.sum_univ_four] using h 0 2 3
    have e113 : M 1 1 * 3 + M 1 1 * 3 - 3 * D' 3 3 = 0 := by
      simpa [Fin.sum_univ_four] using h 1 1 3
    exact ⟨by linear_combination 2 * e011 - e101,
      by linear_combination (3 / 2 : ℂ) * e021 - (1 / 2 : ℂ) * e201, h03,
      by linear_combination 3 * e022 - e202, h13, h23, by linear_combination e103 - 2 * e013,
      by linear_combination e023 - (1 / 3 : ℂ) * e113⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23, h21, h22⟩
    set M := endMatrixEquiv (z4One ℂ) d
    let D' : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun p k ↦
      if p = 1 then (if k = 1 then 2 * M 0 0 else 0)
      else if p = 2 then (if k = 1 then 3 * M 1 0 else if k = 2 then M 0 0 + M 1 1 else 0)
      else if p = 3 then
        (if k = 1 then 4 * M 2 0 else if k = 2 then 6 * M 1 0 else if k = 3 then 2 * M 1 1 else 0)
      else 0
    refine ⟨D', fun i j p ↦ ?_⟩
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      simp [D', Fin.sum_univ_four, h01, h02, h03, h12, h13, h23, h21, h22]; all_goals ring

/-- Exact characterization of `Der(Z₄²)`. -/
theorem mem_zinbielDer_z4Two_iff (d : Module.End ℂ (algRing (z4Two ℂ))) :
    d ∈ zinbielDer (z4Two ℂ) ↔
      endMatrixEquiv (z4Two ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Two ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Two ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Two ℂ) d 2 1 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 1 1 = 2 * endMatrixEquiv (z4Two ℂ) d 0 0 ∧
        endMatrixEquiv (z4Two ℂ) d 2 2 = 2 * endMatrixEquiv (z4Two ℂ) d 0 0 ∧
        endMatrixEquiv (z4Two ℂ) d 3 2 =
          endMatrixEquiv (z4Two ℂ) d 1 0 + 3 * endMatrixEquiv (z4Two ℂ) d 2 0 ∧
        endMatrixEquiv (z4Two ℂ) d 3 3 = 3 * endMatrixEquiv (z4Two ℂ) d 0 0 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Two ℂ) (z4TwoStruct ℂ)
    (isZinbielOp_z4TwoStruct ℂ) (z4Two_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    0 0 0 1 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Two ℂ) d
    have h01 : M 0 1 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).1
    have h21 : M 2 1 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 3 0).2
    have e00 : M 0 0 + M 0 0 - M 2 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).1
    have e00' : M 1 0 + (M 2 0 * 2 + M 2 0) - M 3 2 = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 0).2
    have e01' : M 0 0 + M 1 1 + M 2 1 - M 3 3 = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).2
    have e20' : M 0 0 * 2 + M 2 2 * 2 - 2 * M 3 3 = 0 := by
      simpa [Fin.sum_univ_four] using (h 2 0).2
    have h22 : M 2 2 = 2 * M 0 0 := by linear_combination -e00
    have h33 : M 3 3 = 3 * M 0 0 := by linear_combination -(1 / 2 : ℂ) * e20' + h22
    exact ⟨h01, h02, h03, h12, h13, h21, h23, by linear_combination e01' - h21 + h33, h22,
      by linear_combination -e00', h33⟩
  · rintro ⟨h01, h02, h03, h12, h13, h21, h23, h11, h22, h32, h33⟩
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, h01, h02, h03, h12, h13, h21, h23, h11, h22, h32, h33]; all_goals ring)

/-- Exact characterization of `QDer(Z₄²)`. -/
theorem mem_zinbielQuasiDer_z4Two_iff (d : Module.End ℂ (algRing (z4Two ℂ))) :
    d ∈ zinbielQuasiDer (z4Two ℂ) ↔
      endMatrixEquiv (z4Two ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Two ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Two ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Two ℂ) d 2 1 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Two ℂ) d 2 2 = endMatrixEquiv (z4Two ℂ) d 1 1 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Two ℂ) (z4TwoStruct ℂ)
    (isZinbielOp_z4TwoStruct ℂ) (z4Two_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    set M := endMatrixEquiv (z4Two ℂ) d
    have h01 : M 0 1 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).1
    have h21 : M 2 1 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 3 0).2
    have e01 : a₂₃ = 0 := by simpa [Fin.sum_univ_four, h01] using (h 0 1).1
    have e02 : M 0 2 - a₂₃ = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).1
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).1
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four, h23] using (h 0 3).2
    have e01' : M 0 0 + M 1 1 - a₃₃ = 0 := by
      simpa [Fin.sum_univ_four, h21] using (h 0 1).2
    have e02' : M 0 0 + M 1 2 + M 2 2 - a₃₃ = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 2).2
    have e20' : M 0 0 * 2 + M 2 2 * 2 - 2 * a₃₃ = 0 := by
      simpa [Fin.sum_univ_four, h23] using (h 2 0).2
    exact ⟨h01, by linear_combination e02 + e01, h03,
      by linear_combination e02' - (1 / 2 : ℂ) * e20', h13, h21, h23,
      by linear_combination (1 / 2 : ℂ) * e20' - e01'⟩
  · rintro ⟨h01, h02, h03, h12, h13, h21, h23, h22⟩
    set M := endMatrixEquiv (z4Two ℂ) d
    refine ⟨2 * M 0 0, 0, M 1 0 + 3 * M 2 0, M 0 0 + M 1 1, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h12, h13, h21, h23, h22]; all_goals ring)

/-- Exact characterization of `Der(Z₄³)`. -/
theorem mem_zinbielDer_z4Three_iff (d : Module.End ℂ (algRing (z4Three ℂ))) :
    d ∈ zinbielDer (z4Three ℂ) ↔
      endMatrixEquiv (z4Three ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 1 3 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 2 1 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 1 1 = (3 / 2 : ℂ) * endMatrixEquiv (z4Three ℂ) d 0 0 ∧
        endMatrixEquiv (z4Three ℂ) d 2 2 = 2 * endMatrixEquiv (z4Three ℂ) d 0 0 ∧
        endMatrixEquiv (z4Three ℂ) d 3 2 = 3 * endMatrixEquiv (z4Three ℂ) d 2 0 ∧
        endMatrixEquiv (z4Three ℂ) d 3 3 = 3 * endMatrixEquiv (z4Three ℂ) d 0 0 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Three ℂ) (z4ThreeStruct ℂ)
    (isZinbielOp_z4ThreeStruct ℂ) (z4Three_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    0 0 0 2 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Three ℂ) d
    have h01 : M 0 1 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).1
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).2
    have e00 : M 0 0 + M 0 0 - M 2 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).1
    have e00' : M 2 0 * 2 + M 2 0 - M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have e01' : M 1 0 + M 2 1 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10' : M 1 0 + M 2 1 * 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e02' : M 0 0 + M 2 2 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).2
    have e11' : M 1 1 + M 1 1 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).2
    have h21 : M 2 1 = 0 := by linear_combination e10' - e01'
    have h22 : M 2 2 = 2 * M 0 0 := by linear_combination -e00
    have h33 : M 3 3 = 3 * M 0 0 := by linear_combination -e02' + h22
    exact ⟨h01, h02, h03, by linear_combination e01' - h21, h12, h13, h21, h23,
      by linear_combination (1 / 2 : ℂ) * e11' + (1 / 2 : ℂ) * h33, h22,
      by linear_combination -e00', h33⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13, h21, h23, h11, h22, h32, h33⟩
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_four,
        h01, h02, h03, h10, h12, h13, h21, h23, h11, h22, h32, h33]; all_goals ring)

/-- Exact characterization of `QDer(Z₄³)`. -/
theorem mem_zinbielQuasiDer_z4Three_iff (d : Module.End ℂ (algRing (z4Three ℂ))) :
    d ∈ zinbielQuasiDer (z4Three ℂ) ↔
      endMatrixEquiv (z4Three ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 1 3 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 2 1 = 0 ∧ endMatrixEquiv (z4Three ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Three ℂ) d 2 2 =
          2 * endMatrixEquiv (z4Three ℂ) d 1 1 - endMatrixEquiv (z4Three ℂ) d 0 0 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Three ℂ) (z4ThreeStruct ℂ)
    (isZinbielOp_z4ThreeStruct ℂ) (z4Three_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    set M := endMatrixEquiv (z4Three ℂ) d
    have h01 : M 0 1 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).1
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).1
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 3).2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).2
    have h12 : M 1 2 = 0 := by simpa [Fin.sum_univ_four, h01] using (h 1 2).2
    have e02 : M 0 2 - a₂₃ = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).1
    have e20 : M 0 2 - 2 * a₂₃ = 0 := by simpa [Fin.sum_univ_four] using (h 2 0).1
    have e01' : M 1 0 + M 2 1 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10' : M 1 0 + M 2 1 * 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e02' : M 0 0 + M 2 2 - a₃₃ = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).2
    have e11' : M 1 1 + M 1 1 - a₃₃ = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).2
    have h21 : M 2 1 = 0 := by linear_combination e10' - e01'
    exact ⟨h01, by linear_combination 2 * e02 - e20, h03, by linear_combination e01' - h21,
      h12, h13, h21, h23, by linear_combination e02' - e11'⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13, h21, h23, h22⟩
    set M := endMatrixEquiv (z4Three ℂ) d
    refine ⟨2 * M 0 0, 0, 3 * M 2 0, 2 * M 1 1, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h10, h12, h13, h21, h23, h22]; all_goals ring)

/-- Exact characterization of `Der(Z₄⁴)`. -/
theorem mem_zinbielDer_z4Four_iff (d : Module.End ℂ (algRing (z4Four ℂ))) :
    d ∈ zinbielDer (z4Four ℂ) ↔
      endMatrixEquiv (z4Four ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 2 0 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 2 1 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 3 2 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 2 2 =
          endMatrixEquiv (z4Four ℂ) d 0 0 + endMatrixEquiv (z4Four ℂ) d 1 1 ∧
        endMatrixEquiv (z4Four ℂ) d 3 3 =
          2 * endMatrixEquiv (z4Four ℂ) d 0 0 + endMatrixEquiv (z4Four ℂ) d 1 1 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Four ℂ) (z4FourStruct ℂ)
    (isZinbielOp_z4FourStruct ℂ) (z4Four_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    0 1 0 2 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Four ℂ) d
    have h01 : M 0 1 = 0 := by simpa [Fin.sum_univ_four] using (h 1 2).2
    have h20 : M 2 0 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).2
    have h32 : M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have h21 : M 2 1 = 0 := by simpa [Fin.sum_univ_four, h32] using (h 0 1).2
    have e01 : M 0 0 + M 1 1 - M 2 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).1
    have e02' : M 0 0 + M 2 2 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).2
    have h22 : M 2 2 = M 0 0 + M 1 1 := by linear_combination -e01
    exact ⟨h01, h02, h03, h12, h13, h20, h21, h23, h32, h22, by linear_combination -e02' + h22⟩
  · rintro ⟨h01, h02, h03, h12, h13, h20, h21, h23, h32, h22, h33⟩
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, h01, h02, h03, h12, h13, h20, h21, h23, h32, h22, h33]
    all_goals ring

/-- Exact characterization of `QDer(Z₄⁴)`. -/
theorem mem_zinbielQuasiDer_z4Four_iff (d : Module.End ℂ (algRing (z4Four ℂ))) :
    d ∈ zinbielQuasiDer (z4Four ℂ) ↔
      endMatrixEquiv (z4Four ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 2 0 = 0 ∧
        endMatrixEquiv (z4Four ℂ) d 2 1 = 0 ∧ endMatrixEquiv (z4Four ℂ) d 2 3 = 0 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Four ℂ) (z4FourStruct ℂ)
    (isZinbielOp_z4FourStruct ℂ) (z4Four_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    have e01' : endMatrixEquiv (z4Four ℂ) d 2 1 - a₃₂ = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10' : a₃₂ = 0 := by simpa using (h 1 0).2
    exact ⟨by simpa [Fin.sum_univ_four] using (h 1 2).2,
      by simpa [Fin.sum_univ_four] using (h 1 2).1,
      by simpa [Fin.sum_univ_four] using (h 1 3).1,
      by simpa [Fin.sum_univ_four] using (h 2 0).1,
      by simpa [Fin.sum_univ_four] using (h 0 3).1,
      by simpa [Fin.sum_univ_four] using (h 0 0).2,
      by linear_combination e01' + e10', by simpa [Fin.sum_univ_four] using (h 0 3).2⟩
  · rintro ⟨h01, h02, h03, h12, h13, h20, h21, h23⟩
    set M := endMatrixEquiv (z4Four ℂ) d
    refine ⟨M 0 0 + M 1 1, 0, 0, M 0 0 + M 2 2, fun i j ↦ ?_⟩
    constructor <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h12, h13, h20, h21, h23]
    ring

/-- Exact characterization of `Der(Z₄⁵)`. -/
theorem mem_zinbielDer_z4Five_iff (d : Module.End ℂ (algRing (z4Five ℂ))) :
    d ∈ zinbielDer (z4Five ℂ) ↔
      endMatrixEquiv (z4Five ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Five ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Five ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Five ℂ) d 2 0 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 1 1 = 2 * endMatrixEquiv (z4Five ℂ) d 0 0 ∧
        endMatrixEquiv (z4Five ℂ) d 2 1 = -2 * endMatrixEquiv (z4Five ℂ) d 1 0 ∧
        endMatrixEquiv (z4Five ℂ) d 2 2 = 3 * endMatrixEquiv (z4Five ℂ) d 0 0 ∧
        endMatrixEquiv (z4Five ℂ) d 3 2 = -endMatrixEquiv (z4Five ℂ) d 1 0 ∧
        endMatrixEquiv (z4Five ℂ) d 3 3 = 4 * endMatrixEquiv (z4Five ℂ) d 0 0 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Five ℂ) (z4FiveStruct ℂ)
    (isZinbielOp_z4FiveStruct ℂ) (z4Five_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    0 1 0 2 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Five ℂ) d
    have h01 : M 0 1 = 0 := by simpa [Fin.sum_univ_four, h12] using (h 1 2).2
    have h20 : M 2 0 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).2
    have e10' : M 1 0 + M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e01' : M 1 0 + M 2 1 - M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e01 : M 0 0 + M 1 1 - M 2 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).1
    have e02' : M 0 0 + M 2 2 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).2
    have e11' : M 1 1 + M 1 1 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).2
    have h32 : M 3 2 = -M 1 0 := by linear_combination e10'
    have h11 : M 1 1 = 2 * M 0 0 := by linear_combination -e01 - e02' + e11'
    exact ⟨h01, h02, h03, h12, h13, h20, h23, h11, by linear_combination e01' + h32,
      by linear_combination -e01 + h11, h32, by linear_combination -e11' + 2 * h11⟩
  · rintro ⟨h01, h02, h03, h12, h13, h20, h23, h11, h21, h22, h32, h33⟩
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, h01, h02, h03, h12, h13, h20, h23, h11, h21, h22, h32, h33]
    all_goals ring

/-- Exact characterization of `QDer(Z₄⁵)`. -/
theorem mem_zinbielQuasiDer_z4Five_iff (d : Module.End ℂ (algRing (z4Five ℂ))) :
    d ∈ zinbielQuasiDer (z4Five ℂ) ↔
      endMatrixEquiv (z4Five ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Five ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Five ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Five ℂ) d 2 0 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Five ℂ) d 2 1 = -2 * endMatrixEquiv (z4Five ℂ) d 1 0 ∧
        endMatrixEquiv (z4Five ℂ) d 2 2 =
          2 * endMatrixEquiv (z4Five ℂ) d 1 1 - endMatrixEquiv (z4Five ℂ) d 0 0 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Five ℂ) (z4FiveStruct ℂ)
    (isZinbielOp_z4FiveStruct ℂ) (z4Five_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    set M := endMatrixEquiv (z4Five ℂ) d
    have h12 : M 1 2 = 0 := by simpa [Fin.sum_univ_four] using (h 2 0).1
    have h01 : M 0 1 = 0 := by simpa [Fin.sum_univ_four, h12] using (h 1 2).2
    have h02 : M 0 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 2).1
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 3).1
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).1
    have h20 : M 2 0 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).2
    have e01' : M 1 0 + M 2 1 - a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10' : M 1 0 + a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e02' : M 0 0 + M 2 2 - a₃₃ = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).2
    have e11' : M 1 1 + M 1 1 - a₃₃ = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).2
    exact ⟨h01, h02, h03, h12, h13, h20, h23, by linear_combination e01' + e10',
      by linear_combination e02' - e11'⟩
  · rintro ⟨h01, h02, h03, h12, h13, h20, h23, h21, h22⟩
    set M := endMatrixEquiv (z4Five ℂ) d
    refine ⟨M 0 0 + M 1 1, 0, -M 1 0, 2 * M 1 1, fun i j ↦ ?_⟩
    constructor <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h12, h13, h20, h23, h21, h22]
    all_goals ring

end ZeroAndFirstFive

section SixToTwelve

/-- Exact characterization of `Der(Z₄⁶)`. -/
theorem mem_zinbielDer_z4Six_iff (d : Module.End ℂ (algRing (z4Six ℂ))) :
    d ∈ zinbielDer (z4Six ℂ) ↔
      endMatrixEquiv (z4Six ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Six ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Six ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Six ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Six ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Six ℂ) d 1 3 = 0 ∧
        endMatrixEquiv (z4Six ℂ) d 2 3 = 0 ∧ endMatrixEquiv (z4Six ℂ) d 3 2 = 0 ∧
        endMatrixEquiv (z4Six ℂ) d 1 1 = endMatrixEquiv (z4Six ℂ) d 0 0 ∧
        endMatrixEquiv (z4Six ℂ) d 2 2 = 2 * endMatrixEquiv (z4Six ℂ) d 0 0 ∧
        endMatrixEquiv (z4Six ℂ) d 3 3 = 2 * endMatrixEquiv (z4Six ℂ) d 0 0 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Six ℂ) (z4SixStruct ℂ)
    (isZinbielOp_z4SixStruct ℂ) (z4Six_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    0 1 0 0 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Six ℂ) d
    have h23 : M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).1
    have e00' : M 0 0 + M 0 0 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have e01 : M 0 0 + (-(M 1 0 * 2) + M 1 1) - M 2 2 = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).1
    have e01' : M 0 1 + M 1 0 - M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10 : -M 0 0 + (-M 1 1 + -(M 1 0 * 2)) + M 2 2 = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 0).1
    have e10' : M 0 1 + M 1 0 + M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e11' : M 1 1 + M 1 1 - (-(2 * M 3 2) + M 3 3) = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 1).2
    have h10 : M 1 0 = 0 := by linear_combination -(1 / 4 : ℂ) * (e01 + e10)
    have h01 : M 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * (e01' + e10') - h10
    have h32 : M 3 2 = 0 := by linear_combination -e01' + h01 + h10
    have h33 : M 3 3 = 2 * M 0 0 := by linear_combination -e00'
    have h11 : M 1 1 = M 0 0 := by
      linear_combination (1 / 2 : ℂ) * e11' - h32 + (1 / 2 : ℂ) * h33
    exact ⟨h01, h02, h03, h10, h12, h13, h23, h32, h11,
      by linear_combination -e01 - 2 * h10 + h11, h33⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13, h23, h32, h11, h22, h33⟩
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, h01, h02, h03, h10, h12, h13, h23, h32, h11, h22, h33]; all_goals ring)

/-- Exact characterization of `QDer(Z₄⁶)`. -/
theorem mem_zinbielQuasiDer_z4Six_iff (d : Module.End ℂ (algRing (z4Six ℂ))) :
    d ∈ zinbielQuasiDer (z4Six ℂ) ↔
      endMatrixEquiv (z4Six ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Six ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Six ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Six ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Six ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Six ℂ) d 1 3 = 0 ∧
        endMatrixEquiv (z4Six ℂ) d 1 1 = endMatrixEquiv (z4Six ℂ) d 0 0 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Six ℂ) (z4SixStruct ℂ)
    (isZinbielOp_z4SixStruct ℂ) (z4Six_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    set M := endMatrixEquiv (z4Six ℂ) d
    have h02 : M 0 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).2
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).2
    have h12 : M 1 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).1
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).1
    have e00' : M 0 0 + M 0 0 - a₃₃ = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have e01 : M 0 0 + (-(M 1 0 * 2) + M 1 1) - a₂₂ = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).1
    have e01' : M 0 1 + M 1 0 - a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10 : -M 0 0 + (-M 1 1 + -(M 1 0 * 2)) + a₂₂ = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 0).1
    have e10' : M 0 1 + M 1 0 + a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e11' : M 1 1 + M 1 1 - (-(2 * a₃₂) + a₃₃) = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 1).2
    have h10 : M 1 0 = 0 := by linear_combination -(1 / 4 : ℂ) * (e01 + e10)
    exact ⟨by linear_combination (1 / 2 : ℂ) * (e01' + e10') - h10, h02, h03, h10, h12, h13,
      by linear_combination (1 / 2 : ℂ) * (e11' - e00' - e10' + e01')⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13, h11⟩
    set M := endMatrixEquiv (z4Six ℂ) d
    refine ⟨2 * M 0 0, 0, 0, 2 * M 0 0, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h10, h12, h13, h11]; all_goals ring)

/-- Exact characterization of `Der(Z₄⁷)`. -/
theorem mem_zinbielDer_z4Seven_iff (d : Module.End ℂ (algRing (z4Seven ℂ))) :
    d ∈ zinbielDer (z4Seven ℂ) ↔
      endMatrixEquiv (z4Seven ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Seven ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Seven ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Seven ℂ) d 1 3 = 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 2 3 = 0 ∧ endMatrixEquiv (z4Seven ℂ) d 3 2 = 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 1 1 = endMatrixEquiv (z4Seven ℂ) d 0 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 2 2 = 2 * endMatrixEquiv (z4Seven ℂ) d 0 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 3 3 = 2 * endMatrixEquiv (z4Seven ℂ) d 0 0 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Seven ℂ) (z4SevenStruct ℂ)
    (isZinbielOp_z4SevenStruct ℂ) (z4Seven_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    0 1 1 0 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Seven ℂ) d
    have h10 : M 1 0 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).1
    have h32 : M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e01 : M 0 0 + (-M 1 0 + M 1 1) - M 2 2 = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).1
    have e10 : -M 1 0 - M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).1
    have e10' : M 0 0 + M 1 1 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e11 : M 0 1 + (-M 1 1 + -M 1 1) + M 2 2 = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 1).1
    have e11' : M 0 1 + M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).2
    have h01 : M 0 1 = 0 := by linear_combination e11' - h32
    have h11 : M 1 1 = M 0 0 := by linear_combination -e01 - e11 - h10 + h01
    exact ⟨h01, h02, h03, h10, h12, h13, by linear_combination -e10 - h10, h32, h11,
      by linear_combination -e01 - h10 + h11, by linear_combination -e10' + h11⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13, h23, h32, h11, h22, h33⟩
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, h01, h02, h03, h10, h12, h13, h23, h32, h11, h22, h33]; all_goals ring)

/-- Exact characterization of `QDer(Z₄⁷)`. -/
theorem mem_zinbielQuasiDer_z4Seven_iff (d : Module.End ℂ (algRing (z4Seven ℂ))) :
    d ∈ zinbielQuasiDer (z4Seven ℂ) ↔
      endMatrixEquiv (z4Seven ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Seven ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Seven ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Seven ℂ) d 1 3 = 0 ∧
        endMatrixEquiv (z4Seven ℂ) d 1 1 = endMatrixEquiv (z4Seven ℂ) d 0 0 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Seven ℂ) (z4SevenStruct ℂ)
    (isZinbielOp_z4SevenStruct ℂ) (z4Seven_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    set M := endMatrixEquiv (z4Seven ℂ) d
    have h02 : M 0 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 2).2
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 3).2
    have h12 : M 1 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).1
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).1
    have h10 : M 1 0 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).1
    have e01' : a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).2
    have e01 : M 0 0 + (-M 1 0 + M 1 1) - a₂₂ = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).1
    have e11 : M 0 1 + (-M 1 1 + -M 1 1) + a₂₂ = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 1).1
    have e11' : M 0 1 + a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).2
    have h01 : M 0 1 = 0 := by linear_combination e11' - e01'
    exact ⟨h01, h02, h03, h10, h12, h13, by linear_combination -e01 - e11 - h10 + h01⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13, h11⟩
    set M := endMatrixEquiv (z4Seven ℂ) d
    refine ⟨2 * M 0 0, 0, 0, 2 * M 0 0, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h10, h12, h13, h11]; all_goals ring)

/-- Exact characterization of `Der(Z₄⁸(α))` for arbitrary `α : ℂ`. -/
theorem mem_zinbielDer_z4Eight_iff (α : ℂ) (d : Module.End ℂ (algRing (z4Eight ℂ α))) :
    d ∈ zinbielDer (z4Eight ℂ α) ↔
      endMatrixEquiv (z4Eight ℂ α) d 0 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 0 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 1 3 = 0 ∧
        (α - 1) * endMatrixEquiv (z4Eight ℂ α) d 0 1 = 0 ∧
        (α - 1) * endMatrixEquiv (z4Eight ℂ α) d 1 0 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 1 =
          endMatrixEquiv (z4Eight ℂ α) d 0 0 + endMatrixEquiv (z4Eight ℂ α) d 0 1 -
            endMatrixEquiv (z4Eight ℂ α) d 1 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 2 2 =
          2 * endMatrixEquiv (z4Eight ℂ α) d 0 0 - endMatrixEquiv (z4Eight ℂ α) d 1 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 2 3 = endMatrixEquiv (z4Eight ℂ α) d 0 1 ∧
        endMatrixEquiv (z4Eight ℂ α) d 3 2 = endMatrixEquiv (z4Eight ℂ α) d 1 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 3 3 =
          2 * endMatrixEquiv (z4Eight ℂ α) d 0 0 + endMatrixEquiv (z4Eight ℂ α) d 0 1 -
            2 * endMatrixEquiv (z4Eight ℂ α) d 1 0 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Eight ℂ α) (z4EightStruct ℂ α)
    (isZinbielOp_z4EightStruct ℂ α) (z4Eight_prec_apply ℂ α)
    (fun _ _ _ h2 h3 ↦ by simp [h2, h3]) 0 0 0 1 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Eight ℂ α) d
    have e00 : M 0 0 + M 0 0 + -(M 1 0 * α) - M 2 2 = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 0).1
    have e00' : M 1 0 - M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have e01 : M 0 1 - M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).1
    have e01' : M 0 0 + (-M 1 0 + M 1 1) - M 3 3 = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10' : -M 1 0 + α * M 3 2 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e11 : -(M 0 1 * α) + M 2 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).1
    have e11' : M 0 1 + (-M 1 1 + -M 1 1) + M 3 3 = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 1).2
    have h32 : M 3 2 = M 1 0 := by linear_combination -e00'
    have h23 : M 2 3 = M 0 1 := by linear_combination -e01
    have hα10 : (α - 1) * M 1 0 = 0 := by linear_combination e10' - α * h32
    have h11 : M 1 1 = M 0 0 + M 0 1 - M 1 0 := by linear_combination -e01' - e11'
    exact ⟨h02, h03, h12, h13, by linear_combination -e11 + h23, hα10, h11,
      by linear_combination -e00 - hα10, h23, h32, by linear_combination -e01' + h11⟩
  · rintro ⟨h02, h03, h12, h13, hα01, hα10, h11, h22, h23, h32, h33⟩
    set M := endMatrixEquiv (z4Eight ℂ α) d
    have h01' : M 0 1 * α = M 0 1 := by linear_combination hα01
    have h10' : M 1 0 * α = M 1 0 := by linear_combination hα10
    have h10'' : α * M 1 0 = M 1 0 := by linear_combination hα10
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, add_mul, sub_mul, mul_add, mul_sub, h02, h03, h12, h13, h11, h22, h23,
      h32, h33, h01', h10', h10'']; all_goals ring)

/-- Exact characterization of `Der(Z₄⁸(α))` when `α ≠ 1`. -/
theorem mem_zinbielDer_z4Eight_ne_one_iff {α : ℂ} (hα : α ≠ 1)
    (d : Module.End ℂ (algRing (z4Eight ℂ α))) :
    d ∈ zinbielDer (z4Eight ℂ α) ↔
      endMatrixEquiv (z4Eight ℂ α) d 0 1 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 0 2 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 0 3 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 1 0 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 1 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 2 3 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 3 2 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 1 = endMatrixEquiv (z4Eight ℂ α) d 0 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 2 2 = 2 * endMatrixEquiv (z4Eight ℂ α) d 0 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 3 3 = 2 * endMatrixEquiv (z4Eight ℂ α) d 0 0 := by
  rw [mem_zinbielDer_z4Eight_iff]
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  exact ⟨fun ⟨h02, h03, h12, h13, hα01, hα10, h11, h22, h23, h32, h33⟩ ↦ by
    have h01 := (mul_eq_zero.mp hα01).resolve_left hα1
    have h10 := (mul_eq_zero.mp hα10).resolve_left hα1
    simp_all, fun ⟨h01, h02, h03, h10, h12, h13, h23, h32, h11, h22, h33⟩ ↦ by simp_all⟩

/-- Exact characterization of `Der(Z₄⁸(0))`. -/
theorem mem_zinbielDer_z4Eight_zero_iff (d : Module.End ℂ (algRing (z4Eight ℂ 0))) :
    d ∈ zinbielDer (z4Eight ℂ 0) ↔
      endMatrixEquiv (z4Eight ℂ 0) d 0 1 = 0 ∧ endMatrixEquiv (z4Eight ℂ 0) d 0 2 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 0 3 = 0 ∧ endMatrixEquiv (z4Eight ℂ 0) d 1 0 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ 0) d 1 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 2 3 = 0 ∧ endMatrixEquiv (z4Eight ℂ 0) d 3 2 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 1 1 = endMatrixEquiv (z4Eight ℂ 0) d 0 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 2 2 = 2 * endMatrixEquiv (z4Eight ℂ 0) d 0 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 3 3 = 2 * endMatrixEquiv (z4Eight ℂ 0) d 0 0 :=
  mem_zinbielDer_z4Eight_ne_one_iff (by norm_num) d

/-- Exact characterization of `Der(Z₄⁸(1))`. -/
theorem mem_zinbielDer_z4Eight_one_iff (d : Module.End ℂ (algRing (z4Eight ℂ 1))) :
    d ∈ zinbielDer (z4Eight ℂ 1) ↔
      endMatrixEquiv (z4Eight ℂ 1) d 0 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ 1) d 0 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ 1) d 1 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 1 1 =
          endMatrixEquiv (z4Eight ℂ 1) d 0 0 + endMatrixEquiv (z4Eight ℂ 1) d 0 1 -
            endMatrixEquiv (z4Eight ℂ 1) d 1 0 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 2 2 =
          2 * endMatrixEquiv (z4Eight ℂ 1) d 0 0 - endMatrixEquiv (z4Eight ℂ 1) d 1 0 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 2 3 = endMatrixEquiv (z4Eight ℂ 1) d 0 1 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 3 2 = endMatrixEquiv (z4Eight ℂ 1) d 1 0 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 3 3 =
          2 * endMatrixEquiv (z4Eight ℂ 1) d 0 0 + endMatrixEquiv (z4Eight ℂ 1) d 0 1 -
            2 * endMatrixEquiv (z4Eight ℂ 1) d 1 0 := by
  simpa using mem_zinbielDer_z4Eight_iff 1 d

/-- Exact characterization of `QDer(Z₄⁸(α))` for arbitrary `α : ℂ`. -/
theorem mem_zinbielQuasiDer_z4Eight_iff (α : ℂ) (d : Module.End ℂ (algRing (z4Eight ℂ α))) :
    d ∈ zinbielQuasiDer (z4Eight ℂ α) ↔
      endMatrixEquiv (z4Eight ℂ α) d 0 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 0 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 1 3 = 0 ∧
        (α - 1) * endMatrixEquiv (z4Eight ℂ α) d 0 1 = 0 ∧
        (α - 1) * endMatrixEquiv (z4Eight ℂ α) d 1 0 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 1 =
          endMatrixEquiv (z4Eight ℂ α) d 0 0 + endMatrixEquiv (z4Eight ℂ α) d 0 1 -
            endMatrixEquiv (z4Eight ℂ α) d 1 0 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Eight ℂ α) (z4EightStruct ℂ α)
    (isZinbielOp_z4EightStruct ℂ α) (z4Eight_prec_apply ℂ α) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    set M := endMatrixEquiv (z4Eight ℂ α) d
    have h02 : M 0 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).1
    have h03 : M 0 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).1
    have h12 : M 1 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 2).2
    have h13 : M 1 3 = 0 := by simpa [Fin.sum_univ_four] using (h 0 3).2
    have e00' : M 1 0 - a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 0 0).2
    have e01 : M 0 1 - a₂₃ = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).1
    have e01' : M 0 0 + (-M 1 0 + M 1 1) - a₃₃ = 0 := by
      simpa [Fin.sum_univ_four] using (h 0 1).2
    have e10' : -M 1 0 + α * a₃₂ = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    have e11 : -(M 0 1 * α) + a₂₃ = 0 := by simpa [Fin.sum_univ_four] using (h 1 1).1
    have e11' : M 0 1 + (-M 1 1 + -M 1 1) + a₃₃ = 0 := by
      simpa [Fin.sum_univ_four] using (h 1 1).2
    exact ⟨h02, h03, h12, h13, by linear_combination -e11 - e01,
      by linear_combination e10' + α * e00', by linear_combination -e01' - e11'⟩
  · rintro ⟨h02, h03, h12, h13, hα01, hα10, h11⟩
    set M := endMatrixEquiv (z4Eight ℂ α) d
    have h01' : M 0 1 * α = M 0 1 := by linear_combination hα01
    have h10' : M 1 0 * α = M 1 0 := by linear_combination hα10
    have h10'' : α * M 1 0 = M 1 0 := by linear_combination hα10
    refine ⟨2 * M 0 0 - M 1 0, M 0 1, M 1 0, 2 * M 0 0 + M 0 1 - 2 * M 1 0, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, add_mul, sub_mul,
      mul_add, mul_sub, h02, h03, h12, h13, h11, h01', h10', h10'']; all_goals ring)

/-- Exact characterization of `QDer(Z₄⁸(α))` when `α ≠ 1`. -/
theorem mem_zinbielQuasiDer_z4Eight_ne_one_iff {α : ℂ} (hα : α ≠ 1)
    (d : Module.End ℂ (algRing (z4Eight ℂ α))) :
    d ∈ zinbielQuasiDer (z4Eight ℂ α) ↔
      endMatrixEquiv (z4Eight ℂ α) d 0 1 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 0 2 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 0 3 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 1 0 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ α) d 1 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ α) d 1 1 = endMatrixEquiv (z4Eight ℂ α) d 0 0 := by
  rw [mem_zinbielQuasiDer_z4Eight_iff]
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  exact ⟨fun ⟨h02, h03, h12, h13, hα01, hα10, h11⟩ ↦ by
    have h01 := (mul_eq_zero.mp hα01).resolve_left hα1
    have h10 := (mul_eq_zero.mp hα10).resolve_left hα1
    simp_all, fun ⟨h01, h02, h03, h10, h12, h13, h11⟩ ↦ by simp_all⟩

/-- Exact characterization of `QDer(Z₄⁸(0))`. -/
theorem mem_zinbielQuasiDer_z4Eight_zero_iff (d : Module.End ℂ (algRing (z4Eight ℂ 0))) :
    d ∈ zinbielQuasiDer (z4Eight ℂ 0) ↔
      endMatrixEquiv (z4Eight ℂ 0) d 0 1 = 0 ∧ endMatrixEquiv (z4Eight ℂ 0) d 0 2 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 0 3 = 0 ∧ endMatrixEquiv (z4Eight ℂ 0) d 1 0 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ 0) d 1 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 0) d 1 1 = endMatrixEquiv (z4Eight ℂ 0) d 0 0 :=
  mem_zinbielQuasiDer_z4Eight_ne_one_iff (by norm_num) d

/-- Exact characterization of `QDer(Z₄⁸(1))`. -/
theorem mem_zinbielQuasiDer_z4Eight_one_iff (d : Module.End ℂ (algRing (z4Eight ℂ 1))) :
    d ∈ zinbielQuasiDer (z4Eight ℂ 1) ↔
      endMatrixEquiv (z4Eight ℂ 1) d 0 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ 1) d 0 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 1 2 = 0 ∧ endMatrixEquiv (z4Eight ℂ 1) d 1 3 = 0 ∧
        endMatrixEquiv (z4Eight ℂ 1) d 1 1 =
          endMatrixEquiv (z4Eight ℂ 1) d 0 0 + endMatrixEquiv (z4Eight ℂ 1) d 0 1 -
            endMatrixEquiv (z4Eight ℂ 1) d 1 0 := by
  simpa using mem_zinbielQuasiDer_z4Eight_iff 1 d

/-- Exact characterization of `Der(Z₄⁹(α))` for arbitrary `α : ℂ`. -/
theorem mem_zinbielDer_z4Nine_iff (α : ℂ) (d : Module.End ℂ (algRing (z4Nine ℂ α))) :
    d ∈ zinbielDer (z4Nine ℂ α) ↔
      endMatrixEquiv (z4Nine ℂ α) d 0 3 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 1 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 0 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 1 1 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 1 = -endMatrixEquiv (z4Nine ℂ α) d 1 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 0 = -endMatrixEquiv (z4Nine ℂ α) d 0 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 1 = -endMatrixEquiv (z4Nine ℂ α) d 1 2 ∧
        α * endMatrixEquiv (z4Nine ℂ α) d 0 2 = 0 ∧
        α * endMatrixEquiv (z4Nine ℂ α) d 1 2 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 3 3 = 2 * endMatrixEquiv (z4Nine ℂ α) d 2 2 := by
  rw [mem_zinbielDer_fin4_out3_iff (z4Nine ℂ α) (z4NineStruct ℂ α)
    (isZinbielOp_z4NineStruct ℂ α) (z4Nine_prec_apply ℂ α)
    (fun _ _ _ hk ↦ by simp [hk]) (by simp)]
  constructor
  · rintro ⟨h03, h13, h23, h⟩
    set M := endMatrixEquiv (z4Nine ℂ α) d
    have e00 := h 0 0; have e01 := h 0 1; have e10 := h 1 0; have e11 := h 1 1
    have e22 := h 2 2; have e02 := h 0 2; have e20 := h 2 0; have e12 := h 1 2; have e21 := h 2 1
    simp only [Fin.isValue, z4NineStruct_apply, ↓reduceIte, and_true, zero_ne_one, and_false,
      Fin.reduceEq, mul_ite, mul_one, mul_neg, mul_zero, true_and, false_and, Fin.sum_univ_four,
      one_ne_zero, neg_add_cancel, add_zero, and_self, one_mul, neg_mul, sub_neg_eq_add,
      add_neg_cancel, zero_add, zero_mul, sub_zero] at e00 e01 e10 e11 e22 e02 e20 e12 e21
    have h33 : M 3 3 = 2 * M 2 2 := by linear_combination -e22
    exact ⟨h03, h13, h23, by linear_combination (1 / 2 : ℂ) * e00 + (1 / 2 : ℂ) * h33,
      by linear_combination (1 / 2 : ℂ) * e11 + (1 / 2 : ℂ) * h33,
      by linear_combination (1 / 2 : ℂ) * (e01 + e10),
      by linear_combination (1 / 2 : ℂ) * (e02 + e20),
      by linear_combination (1 / 2 : ℂ) * (e12 + e21),
      by linear_combination (1 / 2 : ℂ) * (e21 - e12),
      by linear_combination (1 / 2 : ℂ) * (e02 - e20), h33⟩
  · rintro ⟨h03, h13, h23, h00, h11, h01, h20, h21, hα02, hα12, h33⟩
    set M := endMatrixEquiv (z4Nine ℂ α) d
    have h02' : M 0 2 * α = 0 := by rw [mul_comm]; exact hα02
    have h12' : M 1 2 * α = 0 := by rw [mul_comm]; exact hα12
    refine ⟨h03, h13, h23, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply, -mul_eq_zero,
      Fin.sum_univ_four, h03, h13, h23, h00, h11, h01, h20, h21, h02', h12', h33]
    all_goals ring

/-- Exact characterization of `Der(Z₄⁹(α))` when `α ≠ 0`. -/
theorem mem_zinbielDer_z4Nine_ne_zero_iff {α : ℂ} (hα : α ≠ 0)
    (d : Module.End ℂ (algRing (z4Nine ℂ α))) :
    d ∈ zinbielDer (z4Nine ℂ α) ↔
      endMatrixEquiv (z4Nine ℂ α) d 0 2 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 0 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 1 2 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 1 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 0 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 2 1 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 0 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 1 1 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 1 = -endMatrixEquiv (z4Nine ℂ α) d 1 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 3 3 = 2 * endMatrixEquiv (z4Nine ℂ α) d 2 2 := by
  rw [mem_zinbielDer_z4Nine_iff]
  exact ⟨fun ⟨h03, h13, h23, h00, h11, h01, h20, h21, hα02, hα12, h33⟩ ↦ by
    have h02 := (mul_eq_zero.mp hα02).resolve_left hα
    have h12 := (mul_eq_zero.mp hα12).resolve_left hα
    simp_all, fun ⟨h02, h03, h12, h13, h20, h21, h23, h00, h11, h01, h33⟩ ↦ by simp_all⟩

/-- Exact characterization of `Der(Z₄⁹(0))`. -/
theorem mem_zinbielDer_z4Nine_zero_iff (d : Module.End ℂ (algRing (z4Nine ℂ 0))) :
    d ∈ zinbielDer (z4Nine ℂ 0) ↔
      endMatrixEquiv (z4Nine ℂ 0) d 0 3 = 0 ∧ endMatrixEquiv (z4Nine ℂ 0) d 1 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 2 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 0 0 = endMatrixEquiv (z4Nine ℂ 0) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 1 1 = endMatrixEquiv (z4Nine ℂ 0) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 0 1 = -endMatrixEquiv (z4Nine ℂ 0) d 1 0 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 2 0 = -endMatrixEquiv (z4Nine ℂ 0) d 0 2 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 2 1 = -endMatrixEquiv (z4Nine ℂ 0) d 1 2 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 3 3 = 2 * endMatrixEquiv (z4Nine ℂ 0) d 2 2 := by
  simpa using mem_zinbielDer_z4Nine_iff 0 d

/-- Exact characterization of `QDer(Z₄⁹(α))` for arbitrary `α : ℂ`. -/
theorem mem_zinbielQuasiDer_z4Nine_iff (α : ℂ) (d : Module.End ℂ (algRing (z4Nine ℂ α))) :
    d ∈ zinbielQuasiDer (z4Nine ℂ α) ↔
      endMatrixEquiv (z4Nine ℂ α) d 0 3 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 1 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 0 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 1 1 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 1 = -endMatrixEquiv (z4Nine ℂ α) d 1 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 0 = -endMatrixEquiv (z4Nine ℂ α) d 0 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 1 = -endMatrixEquiv (z4Nine ℂ α) d 1 2 ∧
        α * endMatrixEquiv (z4Nine ℂ α) d 0 2 = 0 ∧
        α * endMatrixEquiv (z4Nine ℂ α) d 1 2 = 0 := by
  rw [mem_zinbielQuasiDer_fin4_out3_iff (z4Nine ℂ α) (z4NineStruct ℂ α)
    (isZinbielOp_z4NineStruct ℂ α) (z4Nine_prec_apply ℂ α) (fun _ _ _ hk ↦ by simp [hk])]
  constructor
  · rintro ⟨c, h⟩
    set M := endMatrixEquiv (z4Nine ℂ α) d
    have e03 := h 0 3; have e30 := h 3 0; have e13 := h 1 3; have e31 := h 3 1
    have e23 := h 2 3; have e00 := h 0 0; have e11 := h 1 1; have e22 := h 2 2
    have e01 := h 0 1; have e10 := h 1 0; have e02 := h 0 2; have e20 := h 2 0
    have e12 := h 1 2; have e21 := h 2 1
    simp only [Fin.isValue, z4NineStruct_apply, ↓reduceIte, Fin.reduceEq, and_false, mul_zero,
      true_and, zero_ne_one, false_and, mul_ite, mul_one, zero_add, Fin.sum_univ_four,
      one_ne_zero, add_zero, and_self, zero_mul, sub_zero, and_true, mul_neg, Finset.sum_ite_eq',
      Finset.mem_univ, neg_add_cancel, one_mul, add_neg_cancel, neg_mul, sub_neg_eq_add]
      at e03 e30 e13 e31 e23 e00 e11 e22 e01 e10 e02 e20 e12 e21
    exact ⟨by linear_combination (1 / 2 : ℂ) * (e03 + e30),
      by linear_combination (1 / 2 : ℂ) * (e13 + e31), e23,
      by linear_combination (1 / 2 : ℂ) * (e00 - e22),
      by linear_combination (1 / 2 : ℂ) * (e11 - e22),
      by linear_combination (1 / 2 : ℂ) * (e01 + e10),
      by linear_combination (1 / 2 : ℂ) * (e02 + e20),
      by linear_combination (1 / 2 : ℂ) * (e12 + e21),
      by linear_combination (1 / 2 : ℂ) * (e21 - e12),
      by linear_combination (1 / 2 : ℂ) * (e02 - e20)⟩
  · rintro ⟨h03, h13, h23, h00, h11, h01, h20, h21, hα02, hα12⟩
    set M := endMatrixEquiv (z4Nine ℂ α) d
    have h02' : M 0 2 * α = 0 := by rw [mul_comm]; exact hα02
    have h12' : M 1 2 * α = 0 := by rw [mul_comm]; exact hα12
    refine ⟨2 * M 2 2, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply, -mul_eq_zero,
      Fin.sum_univ_four, h03, h13, h23, h00, h11, h01, h20, h21, h02', h12']
    all_goals ring

/-- Exact characterization of `QDer(Z₄⁹(α))` when `α ≠ 0`. -/
theorem mem_zinbielQuasiDer_z4Nine_ne_zero_iff {α : ℂ} (hα : α ≠ 0)
    (d : Module.End ℂ (algRing (z4Nine ℂ α))) :
    d ∈ zinbielQuasiDer (z4Nine ℂ α) ↔
      endMatrixEquiv (z4Nine ℂ α) d 0 2 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 0 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 1 2 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 1 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 0 = 0 ∧ endMatrixEquiv (z4Nine ℂ α) d 2 1 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 2 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 0 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 1 1 = endMatrixEquiv (z4Nine ℂ α) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ α) d 0 1 = -endMatrixEquiv (z4Nine ℂ α) d 1 0 := by
  rw [mem_zinbielQuasiDer_z4Nine_iff]
  exact ⟨fun ⟨h03, h13, h23, h00, h11, h01, h20, h21, hα02, hα12⟩ ↦ by
    have h02 := (mul_eq_zero.mp hα02).resolve_left hα
    have h12 := (mul_eq_zero.mp hα12).resolve_left hα
    simp_all, fun ⟨h02, h03, h12, h13, h20, h21, h23, h00, h11, h01⟩ ↦ by simp_all⟩

/-- Exact characterization of `QDer(Z₄⁹(0))`. -/
theorem mem_zinbielQuasiDer_z4Nine_zero_iff (d : Module.End ℂ (algRing (z4Nine ℂ 0))) :
    d ∈ zinbielQuasiDer (z4Nine ℂ 0) ↔
      endMatrixEquiv (z4Nine ℂ 0) d 0 3 = 0 ∧ endMatrixEquiv (z4Nine ℂ 0) d 1 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 2 3 = 0 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 0 0 = endMatrixEquiv (z4Nine ℂ 0) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 1 1 = endMatrixEquiv (z4Nine ℂ 0) d 2 2 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 0 1 = -endMatrixEquiv (z4Nine ℂ 0) d 1 0 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 2 0 = -endMatrixEquiv (z4Nine ℂ 0) d 0 2 ∧
        endMatrixEquiv (z4Nine ℂ 0) d 2 1 = -endMatrixEquiv (z4Nine ℂ 0) d 1 2 := by
  simpa using mem_zinbielQuasiDer_z4Nine_iff 0 d

/-- Exact characterization of `Der(Z₄¹⁰)`. -/
theorem mem_zinbielDer_z4Ten_iff (d : Module.End ℂ (algRing (z4Ten ℂ))) :
    d ∈ zinbielDer (z4Ten ℂ) ↔
      endMatrixEquiv (z4Ten ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Ten ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Ten ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Ten ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 0 0 = endMatrixEquiv (z4Ten ℂ) d 2 2 ∧
        endMatrixEquiv (z4Ten ℂ) d 1 1 = endMatrixEquiv (z4Ten ℂ) d 2 2 ∧
        endMatrixEquiv (z4Ten ℂ) d 1 0 = 2 * endMatrixEquiv (z4Ten ℂ) d 2 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 2 1 = -2 * endMatrixEquiv (z4Ten ℂ) d 2 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 3 3 = 2 * endMatrixEquiv (z4Ten ℂ) d 2 2 := by
  rw [mem_zinbielDer_fin4_out3_iff (z4Ten ℂ) (z4TenStruct ℂ)
    (isZinbielOp_z4TenStruct ℂ) (z4Ten_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (by simp)]
  constructor
  · rintro ⟨h03, h13, h23, h⟩
    set M := endMatrixEquiv (z4Ten ℂ) d
    have e00 := h 0 0; have e01 := h 0 1; have e10 := h 1 0; have e11 := h 1 1
    have e02 := h 0 2; have e20 := h 2 0; have e12 := h 1 2; have e22 := h 2 2
    simp only [Fin.isValue, z4TenStruct_apply, ↓reduceIte, and_true, Fin.reduceEq, and_false,
      zero_ne_one, mul_ite, mul_one, mul_neg, mul_zero, true_and, false_and, Fin.sum_univ_four,
      one_ne_zero, add_zero, and_self, one_mul, zero_add, zero_mul, sub_zero, neg_mul,
      sub_neg_eq_add, add_self_eq_zero] at e00 e01 e10 e11 e02 e20 e12 e22
    have h02 : M 0 2 = 0 := e22
    have h12 : M 1 2 = 0 := by linear_combination e02 - e20
    have h01 : M 0 1 = 0 := by linear_combination e12 + h02 - h12
    have h33 : M 3 3 = 2 * M 1 1 := by linear_combination -e11 - h01
    have h00 : M 0 0 = M 1 1 := by linear_combination e01 - e10 - e11 - h01
    have h22 : M 2 2 = M 1 1 := by linear_combination e02 - h02 - h00 + h33
    have h10 : M 1 0 = 2 * M 2 0 := by linear_combination -e00 + 2 * h00 - h33
    exact ⟨h01, h02, h03, h12, h13, h23, by linear_combination h00 - h22,
      by linear_combination -h22, h10, by linear_combination e01 - h01 - h10,
      by linear_combination h33 - 2 * h22⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23, h00, h11, h10, h21, h33⟩
    refine ⟨h03, h13, h23, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_four,
        h01, h02, h03, h12, h13, h23, h00, h11, h10, h21, h33]; all_goals ring

/-- Exact characterization of `QDer(Z₄¹⁰)`. -/
theorem mem_zinbielQuasiDer_z4Ten_iff (d : Module.End ℂ (algRing (z4Ten ℂ))) :
    d ∈ zinbielQuasiDer (z4Ten ℂ) ↔
      endMatrixEquiv (z4Ten ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Ten ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Ten ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Ten ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 0 0 = endMatrixEquiv (z4Ten ℂ) d 2 2 ∧
        endMatrixEquiv (z4Ten ℂ) d 1 1 = endMatrixEquiv (z4Ten ℂ) d 2 2 ∧
        endMatrixEquiv (z4Ten ℂ) d 1 0 = 2 * endMatrixEquiv (z4Ten ℂ) d 2 0 ∧
        endMatrixEquiv (z4Ten ℂ) d 2 1 = -2 * endMatrixEquiv (z4Ten ℂ) d 2 0 := by
  rw [mem_zinbielQuasiDer_fin4_out3_iff (z4Ten ℂ) (z4TenStruct ℂ)
    (isZinbielOp_z4TenStruct ℂ) (z4Ten_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk])]
  constructor
  · rintro ⟨c, h⟩
    set M := endMatrixEquiv (z4Ten ℂ) d
    have e03 := h 0 3; have e13 := h 1 3; have e23 := h 2 3
    have e00 := h 0 0; have e01 := h 0 1; have e10 := h 1 0; have e11 := h 1 1
    have e02 := h 0 2; have e20 := h 2 0; have e12 := h 1 2; have e22 := h 2 2
    simp only [Fin.isValue, z4TenStruct_apply, ↓reduceIte, Fin.reduceEq, and_false, mul_zero,
      true_and, zero_ne_one, false_and, mul_ite, mul_one, zero_add, Fin.sum_univ_four,
      one_ne_zero, add_zero, and_self, zero_mul, sub_zero, and_true, mul_neg, Finset.sum_ite_eq',
      Finset.mem_univ, one_mul, neg_mul, sub_neg_eq_add, add_self_eq_zero]
      at e03 e13 e23 e00 e01 e10 e11 e02 e20 e12 e22
    have h03 : M 0 3 = 0 := e23
    have h02 : M 0 2 = 0 := e22
    have h12 : M 1 2 = 0 := by linear_combination e02 - e20
    have h01 : M 0 1 = 0 := by linear_combination e12 + h02 - h12
    have hc : c = 2 * M 1 1 := by linear_combination -e11 - h01
    have h00 : M 0 0 = M 1 1 := by linear_combination e01 - e10 - e11 - h01
    have h22 : M 2 2 = M 1 1 := by linear_combination e02 - h02 - h00 + hc
    have h10 : M 1 0 = 2 * M 2 0 := by linear_combination -e00 + 2 * h00 - hc
    exact ⟨h01, h02, h03, h12, by linear_combination e13 + h03, by linear_combination e03 - h03,
      by linear_combination h00 - h22, by linear_combination -h22, h10,
      by linear_combination e01 - h01 - h10⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23, h00, h11, h10, h21⟩
    set M := endMatrixEquiv (z4Ten ℂ) d
    refine ⟨2 * M 2 2, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h12, h13, h23, h00, h11, h10, h21]; all_goals ring

/-- Exact characterization of `Der(Z₄¹¹)`. -/
theorem mem_zinbielDer_z4Eleven_iff (d : Module.End ℂ (algRing (z4Eleven ℂ))) :
    d ∈ zinbielDer (z4Eleven ℂ) ↔
      endMatrixEquiv (z4Eleven ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 2 0 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 2 1 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 0 0 = endMatrixEquiv (z4Eleven ℂ) d 2 2 ∧
        endMatrixEquiv (z4Eleven ℂ) d 1 1 = endMatrixEquiv (z4Eleven ℂ) d 2 2 ∧
        endMatrixEquiv (z4Eleven ℂ) d 3 3 = 2 * endMatrixEquiv (z4Eleven ℂ) d 2 2 := by
  rw [mem_zinbielDer_fin4_out3_iff (z4Eleven ℂ) (z4ElevenStruct ℂ)
    (isZinbielOp_z4ElevenStruct ℂ) (z4Eleven_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (by simp)]
  constructor
  · rintro ⟨h03, h13, h23, h⟩
    set M := endMatrixEquiv (z4Eleven ℂ) d
    have e00 := h 0 0; have e01 := h 0 1; have e10 := h 1 0; have e22 := h 2 2
    have e02 := h 0 2; have e20 := h 2 0; have e12 := h 1 2; have e21 := h 2 1
    simp only [Fin.isValue, z4ElevenStruct_apply, ↓reduceIte, and_true, zero_ne_one, and_false,
      Fin.reduceEq, mul_ite, mul_one, mul_neg, mul_zero, true_and, false_and, Fin.sum_univ_four,
      one_ne_zero, neg_add_cancel, add_zero, and_self, one_mul, zero_add, neg_mul,
      sub_neg_eq_add, zero_mul, sub_zero] at e00 e01 e10 e22 e02 e20 e12 e21
    have h33 : M 3 3 = 2 * M 2 2 := by linear_combination -e22
    have h00 : M 0 0 = M 2 2 := by linear_combination (1 / 2 : ℂ) * e00 + (1 / 2 : ℂ) * h33
    have h12 : M 1 2 = 0 := by linear_combination (1 / 2 : ℂ) * (e02 - e20)
    have h02 : M 0 2 = 0 := by linear_combination (1 / 2 : ℂ) * (e21 - e12)
    exact ⟨by linear_combination (1 / 2 : ℂ) * (e01 + e10), h02, h03, h12, h13,
      by linear_combination e02 - h02 - h12, by linear_combination e21 - h02, h23, h00,
      by linear_combination (1 / 2 : ℂ) * (e01 - e10) - h00 + h33, h33⟩
  · rintro ⟨h01, h02, h03, h12, h13, h20, h21, h23, h00, h11, h33⟩
    refine ⟨h03, h13, h23, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_four,
        h01, h02, h03, h12, h13, h20, h21, h23, h00, h11, h33]; all_goals ring

/-- Exact characterization of `QDer(Z₄¹¹)`. -/
theorem mem_zinbielQuasiDer_z4Eleven_iff (d : Module.End ℂ (algRing (z4Eleven ℂ))) :
    d ∈ zinbielQuasiDer (z4Eleven ℂ) ↔
      endMatrixEquiv (z4Eleven ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 1 3 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 2 0 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 2 1 = 0 ∧ endMatrixEquiv (z4Eleven ℂ) d 2 3 = 0 ∧
        endMatrixEquiv (z4Eleven ℂ) d 0 0 = endMatrixEquiv (z4Eleven ℂ) d 2 2 ∧
        endMatrixEquiv (z4Eleven ℂ) d 1 1 = endMatrixEquiv (z4Eleven ℂ) d 2 2 := by
  rw [mem_zinbielQuasiDer_fin4_out3_iff (z4Eleven ℂ) (z4ElevenStruct ℂ)
    (isZinbielOp_z4ElevenStruct ℂ) (z4Eleven_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk])]
  constructor
  · rintro ⟨c, h⟩
    set M := endMatrixEquiv (z4Eleven ℂ) d
    have e03 := h 0 3; have e30 := h 3 0; have e23 := h 2 3; have e00 := h 0 0
    have e01 := h 0 1; have e10 := h 1 0; have e22 := h 2 2; have e02 := h 0 2
    have e20 := h 2 0; have e12 := h 1 2; have e21 := h 2 1
    simp only [Fin.isValue, z4ElevenStruct_apply, ↓reduceIte, Fin.reduceEq, and_false, mul_zero,
      true_and, zero_ne_one, false_and, mul_ite, mul_one, zero_add, Fin.sum_univ_four,
      one_ne_zero, add_zero, and_self, zero_mul, sub_zero, and_true, mul_neg, Finset.sum_ite_eq',
      Finset.mem_univ, neg_add_cancel, one_mul, neg_mul, sub_neg_eq_add]
      at e03 e30 e23 e00 e01 e10 e22 e02 e20 e12 e21
    have h03 : M 0 3 = 0 := by linear_combination (1 / 2 : ℂ) * (e03 + e30)
    have h00 : M 0 0 = M 2 2 := by linear_combination (1 / 2 : ℂ) * (e00 - e22)
    have h12 : M 1 2 = 0 := by linear_combination (1 / 2 : ℂ) * (e02 - e20)
    have h02 : M 0 2 = 0 := by linear_combination (1 / 2 : ℂ) * (e21 - e12)
    exact ⟨by linear_combination (1 / 2 : ℂ) * (e01 + e10), h02, h03, h12,
      by linear_combination e03 - h03, by linear_combination e02 - h02 - h12,
      by linear_combination e21 - h02, e23, h00,
      by linear_combination (1 / 2 : ℂ) * (e01 - e10) - h00 - e22⟩
  · rintro ⟨h01, h02, h03, h12, h13, h20, h21, h23, h00, h11⟩
    set M := endMatrixEquiv (z4Eleven ℂ) d
    refine ⟨2 * M 2 2, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h12, h13, h20, h21, h23, h00, h11]; all_goals ring

/-- Exact characterization of `Der(Z₄¹²)`. -/
theorem mem_zinbielDer_z4Twelve_iff (d : Module.End ℂ (algRing (z4Twelve ℂ))) :
    d ∈ zinbielDer (z4Twelve ℂ) ↔
      endMatrixEquiv (z4Twelve ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Twelve ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Twelve ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Twelve ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Twelve ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Twelve ℂ) d 1 3 = 0 ∧
        endMatrixEquiv (z4Twelve ℂ) d 2 3 = 0 ∧ endMatrixEquiv (z4Twelve ℂ) d 3 2 = 0 ∧
        endMatrixEquiv (z4Twelve ℂ) d 2 2 =
          endMatrixEquiv (z4Twelve ℂ) d 0 0 + endMatrixEquiv (z4Twelve ℂ) d 1 1 ∧
        endMatrixEquiv (z4Twelve ℂ) d 3 3 =
          endMatrixEquiv (z4Twelve ℂ) d 0 0 + endMatrixEquiv (z4Twelve ℂ) d 1 1 := by
  rw [mem_zinbielDer_fin4_out23_iff (z4Twelve ℂ) (z4TwelveStruct ℂ)
    (isZinbielOp_z4TwelveStruct ℂ) (z4Twelve_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])
    0 1 1 0 (by simp) (by simp) (by simp) (by simp)]
  constructor
  · rintro ⟨h02, h03, h12, h13, h⟩
    set M := endMatrixEquiv (z4Twelve ℂ) d
    have e01 : M 0 0 + M 1 1 - M 2 2 = 0 := by simpa [Fin.sum_univ_four] using (h 0 1).1
    have e10' : M 0 0 + M 1 1 - M 3 3 = 0 := by simpa [Fin.sum_univ_four] using (h 1 0).2
    exact ⟨by simpa [Fin.sum_univ_four] using (h 1 1).1, h02, h03,
      by simpa [Fin.sum_univ_four] using (h 0 0).1, h12, h13,
      by simpa [Fin.sum_univ_four] using (h 1 0).1,
      by simpa [Fin.sum_univ_four] using (h 0 1).2,
      by linear_combination -e01, by linear_combination -e10'⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13, h23, h32, h22, h33⟩
    refine ⟨h02, h03, h12, h13, fun i j ↦ ?_⟩
    constructor <;> (fin_cases i <;> fin_cases j <;> simp [-endMatrixEquiv_apply,
      Fin.sum_univ_four, h01, h02, h03, h10, h12, h13, h23, h32, h22, h33])

/-- Exact characterization of `QDer(Z₄¹²)`. -/
theorem mem_zinbielQuasiDer_z4Twelve_iff (d : Module.End ℂ (algRing (z4Twelve ℂ))) :
    d ∈ zinbielQuasiDer (z4Twelve ℂ) ↔
      endMatrixEquiv (z4Twelve ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z4Twelve ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z4Twelve ℂ) d 0 3 = 0 ∧ endMatrixEquiv (z4Twelve ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z4Twelve ℂ) d 1 2 = 0 ∧ endMatrixEquiv (z4Twelve ℂ) d 1 3 = 0 := by
  rw [mem_zinbielQuasiDer_fin4_out23_iff (z4Twelve ℂ) (z4TwelveStruct ℂ)
    (isZinbielOp_z4TwelveStruct ℂ) (z4Twelve_prec_apply ℂ) (fun _ _ _ h2 h3 ↦ by simp [h2, h3])]
  constructor
  · rintro ⟨a₂₂, a₂₃, a₃₂, a₃₃, h⟩
    exact ⟨by simpa [Fin.sum_univ_four] using (h 1 1).1,
      by simpa [Fin.sum_univ_four] using (h 1 2).2,
      by simpa [Fin.sum_univ_four] using (h 1 3).2,
      by simpa [Fin.sum_univ_four] using (h 0 0).1,
      by simpa [Fin.sum_univ_four] using (h 0 2).1,
      by simpa [Fin.sum_univ_four] using (h 0 3).1⟩
  · rintro ⟨h01, h02, h03, h10, h12, h13⟩
    set M := endMatrixEquiv (z4Twelve ℂ) d
    refine ⟨M 0 0 + M 1 1, 0, 0, M 0 0 + M 1 1, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h10, h12, h13]

end SixToTwelve

section Disproofs

private theorem not_forall_single33 {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    (hmem : (endMatrixEquiv Z).symm (Matrix.single 3 3 1) ∈ zinbielQuasiDer Z)
    {f : Module.End ℂ (algRing Z) → ℂ}
    (hf : f ((endMatrixEquiv Z).symm (Matrix.single 3 3 1)) = 0) :
    ¬ ∀ d ∈ zinbielQuasiDer Z, endMatrixEquiv Z d 3 3 = f d := fun h ↦ by
  have he := h _ hmem
  simp [hf] at he

/-- Refutation of all non-abelian `QDer` matrix descriptions in Theorem 5.3 (`Z₄¹`–`Z₄¹⁶`, since
`e₃` lies in the annihilator center so `E₃₃ ∈ QDer`), plus `QDer(Z₄⁰) = ⊤` (omitted from
Theorem 5.3). -/
theorem thm_5_3_qder_disproof :
    (∀ d : Module.End ℂ (algRing (z4Zero ℂ)), d ∈ zinbielQuasiDer (z4Zero ℂ)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4One ℂ),
      endMatrixEquiv (z4One ℂ) d 3 3 = 2 * endMatrixEquiv (z4One ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Two ℂ),
      endMatrixEquiv (z4Two ℂ) d 3 3 =
        endMatrixEquiv (z4Two ℂ) d 0 0 + endMatrixEquiv (z4Two ℂ) d 2 2)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Three ℂ),
      endMatrixEquiv (z4Three ℂ) d 3 3 = 2 * endMatrixEquiv (z4Three ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Four ℂ),
      endMatrixEquiv (z4Four ℂ) d 3 3 =
        endMatrixEquiv (z4Four ℂ) d 0 0 + endMatrixEquiv (z4Four ℂ) d 2 2)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Five ℂ),
      endMatrixEquiv (z4Five ℂ) d 3 3 = 2 * endMatrixEquiv (z4Five ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Six ℂ),
      endMatrixEquiv (z4Six ℂ) d 3 3 = 2 * endMatrixEquiv (z4Six ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Seven ℂ),
      endMatrixEquiv (z4Seven ℂ) d 3 3 = 2 * endMatrixEquiv (z4Seven ℂ) d 1 1)) ∧
    (∀ α : ℂ, α ≠ 0 → ¬ (∀ d ∈ zinbielQuasiDer (z4Eight ℂ α),
      endMatrixEquiv (z4Eight ℂ α) d 3 3 =
        endMatrixEquiv (z4Eight ℂ α) d 0 1 + endMatrixEquiv (z4Eight ℂ α) d 2 2 -
          endMatrixEquiv (z4Eight ℂ α) d 1 0)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Eight ℂ 0),
      endMatrixEquiv (z4Eight ℂ 0) d 3 3 = endMatrixEquiv (z4Eight ℂ 0) d 2 2)) ∧
    (∀ α : ℂ, α ≠ 0 → ¬ (∀ d ∈ zinbielQuasiDer (z4Nine ℂ α),
      endMatrixEquiv (z4Nine ℂ α) d 3 3 = 2 * endMatrixEquiv (z4Nine ℂ α) d 2 2)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Nine ℂ 0),
      endMatrixEquiv (z4Nine ℂ 0) d 3 3 = 2 * endMatrixEquiv (z4Nine ℂ 0) d 2 2)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Ten ℂ),
      endMatrixEquiv (z4Ten ℂ) d 3 3 = 2 * endMatrixEquiv (z4Ten ℂ) d 2 2)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Eleven ℂ),
      endMatrixEquiv (z4Eleven ℂ) d 3 3 = 2 * endMatrixEquiv (z4Eleven ℂ) d 2 2)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Twelve ℂ),
      endMatrixEquiv (z4Twelve ℂ) d 3 3 =
        endMatrixEquiv (z4Twelve ℂ) d 0 0 + endMatrixEquiv (z4Twelve ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Twelve ℂ),
      endMatrixEquiv (z4Twelve ℂ) d 3 3 = 2 * endMatrixEquiv (z4Twelve ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z4Twelve ℂ),
      endMatrixEquiv (z4Twelve ℂ) d 3 3 = 2 * endMatrixEquiv (z4Twelve ℂ) d 2 2)) := by
  refine ⟨fun d ↦ (mem_zinbielQuasiDer_z4Zero_iff d).mpr trivial,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4One_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Two_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Three_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Four_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Five_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Six_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Seven_iff]; simp) (by simp)
  · intro α _
    exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Eight_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Eight_zero_iff]; simp) (by simp)
  · intro α hα
    exact not_forall_single33
      (by rw [mem_zinbielQuasiDer_z4Nine_ne_zero_iff hα]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Nine_zero_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Ten_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Eleven_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Twelve_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Twelve_iff]; simp) (by simp)
  · exact not_forall_single33 (by rw [mem_zinbielQuasiDer_z4Twelve_iff]; simp) (by simp)

/-- Refutation of all false `Der` matrix tables in Theorem 5.3 (`Z₄⁸(α ≠ 0)`, `Z₄⁹(α ≠ 0)`,
`Z₄⁹(0)`, `Z₄¹⁰`, and `Z₄¹³`–`Z₄¹⁶`). -/
theorem thm_5_3_der_disproof :
    (∀ α : ℂ, α ≠ 1 →
      (endMatrixEquiv (z4Eight ℂ α)).symm
        (Matrix.single 0 1 1 + Matrix.single 1 1 1 + Matrix.single 2 3 1 + Matrix.single 3 3 1) ∉
          zinbielDer (z4Eight ℂ α)) ∧
    (∀ α : ℂ, α ≠ 0 → ¬ (∀ d ∈ zinbielDer (z4Eight ℂ α),
      endMatrixEquiv (z4Eight ℂ α) d 3 3 =
        endMatrixEquiv (z4Eight ℂ α) d 0 1 + endMatrixEquiv (z4Eight ℂ α) d 0 0 -
          2 * endMatrixEquiv (z4Eight ℂ α) d 1 0)) ∧
    (∀ α : ℂ, α ≠ 0 →
      (endMatrixEquiv (z4Nine ℂ α)).symm (Matrix.single 0 2 1 - Matrix.single 2 0 1) ∉
        zinbielDer (z4Nine ℂ α)) ∧
    (¬ (∀ d ∈ zinbielDer (z4Nine ℂ 0), endMatrixEquiv (z4Nine ℂ 0) d 0 2 = 0)) ∧
    (¬ (∀ d ∈ zinbielDer (z4Ten ℂ), endMatrixEquiv (z4Ten ℂ) d 2 0 = 0)) ∧
    ((endMatrixEquiv (z4Ten ℂ)).symm (-Matrix.single 1 0 1 + Matrix.single 2 1 1) ∉
      zinbielDer (z4Ten ℂ)) ∧
    ((endMatrixEquiv (z4Twelve ℂ)).symm (Matrix.single 0 1 1) ∉ zinbielDer (z4Twelve ℂ)) ∧
    (¬ (∀ d ∈ zinbielDer (z4Twelve ℂ),
      endMatrixEquiv (z4Twelve ℂ) d 3 3 = 2 * endMatrixEquiv (z4Twelve ℂ) d 1 1)) ∧
    ((endMatrixEquiv (z4Twelve ℂ)).symm (Matrix.single 0 1 1 + Matrix.single 3 2 1) ∉
      zinbielDer (z4Twelve ℂ)) ∧
    (¬ (∀ d ∈ zinbielDer (z4Twelve ℂ),
      endMatrixEquiv (z4Twelve ℂ) d 2 2 = 2 * endMatrixEquiv (z4Twelve ℂ) d 1 1)) ∧
    (∀ α : ℂ, α ≠ 1 →
      (endMatrixEquiv (z4Twelve ℂ)).symm
        (((1 - α) / 2) • Matrix.single 0 1 1 + Matrix.single 3 2 1) ∉
          zinbielDer (z4Twelve ℂ)) ∧
    ((endMatrixEquiv (z4Twelve ℂ)).symm (Matrix.single 1 0 1) ∉ zinbielDer (z4Twelve ℂ)) ∧
    (¬ (∀ d ∈ zinbielDer (z4Twelve ℂ), endMatrixEquiv (z4Twelve ℂ) d 2 0 = 0)) ∧
    (¬ (∀ d ∈ zinbielDer (z4Twelve ℂ),
      endMatrixEquiv (z4Twelve ℂ) d 3 3 = 2 * endMatrixEquiv (z4Twelve ℂ) d 2 2)) := by
  have hdiag12 : (endMatrixEquiv (z4Twelve ℂ)).symm (Matrix.diagonal ![1, 0, 1, 1]) ∈
      zinbielDer (z4Twelve ℂ) := by
    rw [mem_zinbielDer_z4Twelve_iff]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα hm; rw [mem_zinbielDer_z4Eight_ne_one_iff hα] at hm; simp at hm
  · intro α _ h
    have he := h ((endMatrixEquiv (z4Eight ℂ α)).symm (Matrix.diagonal ![1, 1, 2, 2]))
      (by rw [mem_zinbielDer_z4Eight_iff]; simp)
    simp at he
  · intro α hα hm; rw [mem_zinbielDer_z4Nine_ne_zero_iff hα] at hm; simp at hm
  · intro h
    have he := h ((endMatrixEquiv (z4Nine ℂ 0)).symm (Matrix.single 0 2 1 - Matrix.single 2 0 1))
      (by rw [mem_zinbielDer_z4Nine_zero_iff]; simp)
    simp at he
  · intro h
    have he := h ((endMatrixEquiv (z4Ten ℂ)).symm
      ((2 : ℂ) • Matrix.single 1 0 1 + Matrix.single 2 0 1 - (2 : ℂ) • Matrix.single 2 1 1))
      (by rw [mem_zinbielDer_z4Ten_iff]; simp)
    simp at he
  · intro hm; rw [mem_zinbielDer_z4Ten_iff] at hm; simp at hm
  · intro hm; rw [mem_zinbielDer_z4Twelve_iff] at hm; simp at hm
  · intro h; have he := h _ hdiag12; simp at he
  · intro hm; rw [mem_zinbielDer_z4Twelve_iff] at hm; simp at hm
  · intro h; have he := h _ hdiag12; simp at he
  · intro α _ hm; rw [mem_zinbielDer_z4Twelve_iff] at hm; simp at hm
  · intro hm; rw [mem_zinbielDer_z4Twelve_iff] at hm; simp at hm
  · intro h
    have he := h ((endMatrixEquiv (z4Twelve ℂ)).symm (Matrix.single 2 0 1))
      (by rw [mem_zinbielDer_z4Twelve_iff]; simp)
    simp at he
  · intro h; have he := h _ hdiag12; simp at he

end Disproofs

end Papers.arxiv_2411_09532
