module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Tóth, "On an estimate on Götzky's
   domain", arXiv:2403.00469, https://arxiv.org/abs/2403.00469. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Pell

/-!
# Hilbert Modular Groups and Götzky's Domain

This module formalizes the foundational objects from Section 1 of Dávid Tóth's
*On an estimate on Götzky's domain*:

* General Hilbert modular groups `hilbertModularGroup` in `Fin n → PSL(2, ℝ)`, their
  coordinatewise Möbius action on `Fin n → ℍ`, totally elliptic elements `IsTotallyElliptic`,
  and the two-variable height `pointHeight`, ratio `imRatio`, and norm-squared product
  `prodNormSq`.
* The real quadratic field model `QuadField d := QuadraticAlgebra ℚ (d : ℚ) 0`, its two real
  embeddings `quadEmb₁` and `quadEmb₂` (`quadEmbPair`), the integral basis generator `alphaInt`,
  the discriminant `discr_quadField`, and the fundamental unit `fundUnitReal` / `fundUnitInt`
  generating `(𝓞 (QuadField d))ˣ / {±1}` for squarefree `d > 1`, with explicit evaluations
  `fundUnitReal 5 = Real.goldenRatio` and `fundUnitReal 2 = 1 + √2`.
* The generator matrices `matS1`, `matSAlpha`, `matT`, `matU`, the translation subgroup
  `translationSubgroup`, the regions `gotzkyU`, `domainT`, `horocycleSlice`, `gotzkySSlice`,
  `gotzkyS`, and Götzky's domain `gotzkyF`, together with orbit-minimality and
  fundamental-domain theorems.
-/

public section

noncomputable section

open scoped MatrixGroups Pointwise
open UpperHalfPlane Matrix.SpecialLinearGroup NumberField MeasureTheory

namespace Papers.arxiv_2403_00469

private lemma sl2_ext_fin2 {R : Type*} [CommRing R] {A B : SL(2, R)}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> assumption

private lemma sl_mul_apply {R : Type*} [CommRing R] (A B : SL(2, R)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.1 * B.1) i j = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
private lemma sl_one_apply {R : Type*} [CommRing R] (i j : Fin 2) :
    (1 : SL(2, R)) i j = (1 : Matrix (Fin 2) (Fin 2) R) i j := rfl
private lemma sl_neg_apply {R : Type*} [CommRing R] (A : SL(2, R)) (i j : Fin 2) :
    (-A) i j = -A i j := rfl
private lemma sl_map_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : SL(2, R))
    (i j : Fin 2) : (Matrix.SpecialLinearGroup.map φ A) i j = φ (A i j) := rfl

/-! ### Section 1: General Hilbert modular groups -/

/-- Descent of `Matrix.SpecialLinearGroup.map φ` to projective special linear groups. -/
def pslMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : PSL(2, R) →* PSL(2, S) :=
  QuotientGroup.lift (Subgroup.center SL(2, R))
    ((QuotientGroup.mk' (Subgroup.center SL(2, S))).comp (Matrix.SpecialLinearGroup.map φ))
    fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      obtain ⟨r, hr, hsc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
      refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨φ r, by rw [← map_pow, hr, map_one], ?_⟩
      ext i j; simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ← hsc,
        Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite φ, map_zero]

@[simp, grind =] theorem pslMap_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : SL(2, R)) :
    pslMap φ (↑A : PSL(2, R)) = (↑(Matrix.SpecialLinearGroup.map φ A) : PSL(2, S)) :=
  QuotientGroup.lift_mk' _ _ A
@[simp] theorem pslMap_id {R : Type*} [CommRing R] :
    pslMap (RingHom.id R) = MonoidHom.id PSL(2, R) := by ext A; simp
@[simp] theorem pslMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) : (pslMap ψ).comp (pslMap φ) = pslMap (ψ.comp φ) := by
  ext A; simp only [MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.mk'_apply, pslMap_mk]
  congr 1

/-- Embedding of `PSL(2, 𝓞 K)` into `Fin n → PSL(2, ℝ)` induced by `n` real embeddings. -/
@[expose] def hilbertEmbed {K : Type*} [Field K] {n : ℕ}
    (emb : Fin n → (K →+* ℝ)) : PSL(2, 𝓞 K) →* (Fin n → PSL(2, ℝ)) :=
  MonoidHom.pi fun i ↦ pslMap ((emb i).comp (algebraMap (𝓞 K) K))
@[simp, grind =] theorem hilbertEmbed_apply {K : Type*} [Field K] {n : ℕ}
    (emb : Fin n → (K →+* ℝ)) (M : PSL(2, 𝓞 K)) (i : Fin n) :
    hilbertEmbed emb M i = pslMap ((emb i).comp (algebraMap (𝓞 K) K)) M := rfl

/-- The Hilbert modular group `Γ_K` associated with `n` ordered real embeddings of `K`. -/
@[expose] def hilbertModularGroup {K : Type*} [Field K] {n : ℕ}
    (emb : Fin n → (K →+* ℝ)) : Subgroup (Fin n → PSL(2, ℝ)) := (hilbertEmbed emb).range
theorem hilbertModularGroup_def {K : Type*} [Field K] {n : ℕ}
    (emb : Fin n → (K →+* ℝ)) : hilbertModularGroup emb = (hilbertEmbed emb).range := rfl
@[simp] theorem mem_hilbertModularGroup_iff {K : Type*} [Field K] {n : ℕ}
    (emb : Fin n → (K →+* ℝ)) (γ : Fin n → PSL(2, ℝ)) :
    γ ∈ hilbertModularGroup emb ↔ ∃ M : PSL(2, 𝓞 K), hilbertEmbed emb M = γ := MonoidHom.mem_range
theorem mem_hilbertModularGroup_iff_exists_SL {K : Type*} [Field K] {n : ℕ}
    (emb : Fin n → (K →+* ℝ)) (γ : Fin n → PSL(2, ℝ)) :
    γ ∈ hilbertModularGroup emb ↔
      ∃ A : SL(2, 𝓞 K), hilbertEmbed emb (↑A : PSL(2, 𝓞 K)) = γ := by
  rw [mem_hilbertModularGroup_iff]
  exact ⟨fun ⟨M, hM⟩ ↦ let ⟨A, hA⟩ := QuotientGroup.mk_surjective M; ⟨A, hA ▸ hM⟩,
    fun ⟨A, hA⟩ ↦ ⟨(↑A : PSL(2, 𝓞 K)), hA⟩⟩

@[simp] theorem pi_psl_smul_apply {n : ℕ} (g : Fin n → PSL(2, ℝ)) (z : Fin n → ℍ) (i : Fin n) :
    (g • z) i = g i • z i := rfl
theorem hilbertEmbed_mk_smul_apply {K : Type*} [Field K] {n : ℕ}
    (emb : Fin n → (K →+* ℝ)) (A : SL(2, 𝓞 K)) (z : Fin n → ℍ) (i : Fin n) :
    (hilbertEmbed emb (↑A : PSL(2, 𝓞 K)) • z) i =
      Matrix.SpecialLinearGroup.map ((emb i).comp (algebraMap (𝓞 K) K)) A • z i := by
  simp [UpperHalfPlane.pslMk_smul]
private theorem coe_sl2R_smul (A : SL(2, ℝ)) (τ : ℍ) :
    ((A • τ : ℍ) : ℂ) =
      ((A 0 0 : ℂ) * τ + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [Algebra.algebraMap_self]
theorem im_sl2R_smul (A : SL(2, ℝ)) (τ : ℍ) :
    (A • τ).im = τ.im / Complex.normSq ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ)) := by
  rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq]
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Algebra.algebraMap_self]
private theorem measurePreserving_pi_psl {n : ℕ} (g : Fin n → PSL(2, ℝ)) :
    MeasurePreserving (fun z : Fin n → ℍ ↦ g • z) volume volume :=
  MeasureTheory.volume_preserving_pi fun i ↦
    MeasureTheory.measurePreserving_smul (g i) (volume : Measure ℍ)

/-- An element of `Fin n → PSL(2, ℝ)` is totally elliptic if every coordinate is represented
by a matrix `A ∈ SL(2, ℝ)` with `|trace A| < 2`. -/
@[expose] def IsTotallyElliptic {n : ℕ} (γ : Fin n → PSL(2, ℝ)) : Prop :=
  ∀ i : Fin n, ∃ A : SL(2, ℝ), (↑A : PSL(2, ℝ)) = γ i ∧ |A.1.trace| < 2
theorem isTotallyElliptic_def {n : ℕ} (γ : Fin n → PSL(2, ℝ)) :
    IsTotallyElliptic γ ↔
      ∀ i : Fin n, ∃ A : SL(2, ℝ), (↑A : PSL(2, ℝ)) = γ i ∧ |A.1.trace| < 2 := Iff.rfl

private theorem sl2R_eq_or_eq_neg_of_mk_eq {A B : SL(2, ℝ)}
    (h : (↑A : PSL(2, ℝ)) = (↑B : PSL(2, ℝ))) : A = B ∨ A = -B := by
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp (QuotientGroup.eq.mp h)
    with h1 | h1
  · exact Or.inl (eq_of_inv_mul_eq_one h1)
  · right; have hB : B = -A := calc
      B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
      _ = A * (-1) := by rw [h1]
      _ = -A := by simp
    exact neg_eq_iff_eq_neg.mp hB.symm

theorem isTotallyElliptic_iff_forall_rep {n : ℕ} (γ : Fin n → PSL(2, ℝ)) :
    IsTotallyElliptic γ ↔
      ∀ i : Fin n, ∀ A : SL(2, ℝ), (↑A : PSL(2, ℝ)) = γ i → |A.1.trace| < 2 := by
  refine ⟨fun h i A hA ↦ ?_, fun h i ↦ let ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ i);
    ⟨A, hA, h i A hA⟩⟩
  obtain ⟨B, hB, htr⟩ := h i
  rcases sl2R_eq_or_eq_neg_of_mk_eq (hA.trans hB.symm) with rfl | rfl
  · exact htr
  · simpa [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg] using htr

theorem isTotallyElliptic_iff_isElliptic {n : ℕ} (γ : Fin n → PSL(2, ℝ)) :
    IsTotallyElliptic γ ↔
      ∀ i : Fin n, ∀ A : SL(2, ℝ), (↑A : PSL(2, ℝ)) = γ i →
        (Matrix.SpecialLinearGroup.toGL A).IsElliptic := by
  rw [isTotallyElliptic_iff_forall_rep]; refine forall₂_congr fun i A ↦ imp_congr_right fun _ ↦ ?_
  have hdisc : (Matrix.SpecialLinearGroup.toGL A).val.discr = A.1.trace ^ 2 - 4 := by
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    have hcoe : ((Matrix.SpecialLinearGroup.toGL A).val : Matrix (Fin 2) (Fin 2) ℝ) = A.1 := rfl
    rw [hcoe, ← Matrix.det_fin_two, A.det_coe, mul_one]
  rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, hdisc, sub_lt_zero,
    show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The height `y₁ y₂` of a point `z = (z₁, z₂) ∈ ℍ²`. -/
@[expose] def pointHeight (z : Fin 2 → ℍ) : ℝ := (z 0).im * (z 1).im
theorem pointHeight_def (z : Fin 2 → ℍ) : pointHeight z = (z 0).im * (z 1).im := rfl
theorem pointHeight_pos (z : Fin 2 → ℍ) : 0 < pointHeight z := mul_pos (z 0).im_pos (z 1).im_pos
/-- The imaginary-part ratio `y₂ / y₁` of a point `z = (z₁, z₂) ∈ ℍ²`. -/
@[expose] def imRatio (z : Fin 2 → ℍ) : ℝ := (z 1).im / (z 0).im
theorem imRatio_def (z : Fin 2 → ℍ) : imRatio z = (z 1).im / (z 0).im := rfl
theorem imRatio_pos (z : Fin 2 → ℍ) : 0 < imRatio z := div_pos (z 1).im_pos (z 0).im_pos
/-- The squared norm product `|z₁ z₂|²` of a point `z = (z₁, z₂) ∈ ℍ²`. -/
@[expose] def prodNormSq (z : Fin 2 → ℍ) : ℝ := ‖(z 0 : ℂ) * (z 1 : ℂ)‖ ^ 2
theorem prodNormSq_def (z : Fin 2 → ℍ) : prodNormSq z = ‖(z 0 : ℂ) * (z 1 : ℂ)‖ ^ 2 := rfl
theorem prodNormSq_eq_normSq_mul (z : Fin 2 → ℍ) :
    prodNormSq z = Complex.normSq (z 0 : ℂ) * Complex.normSq (z 1 : ℂ) := by
  rw [prodNormSq, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
theorem prodNormSq_eq_re_im (z : Fin 2 → ℍ) :
    prodNormSq z = (z 0).re ^ 2 * (z 1).re ^ 2 + (z 0).re ^ 2 * (z 1).im ^ 2 +
      (z 1).re ^ 2 * (z 0).im ^ 2 + (z 0).im ^ 2 * (z 1).im ^ 2 := by
  rw [prodNormSq_eq_normSq_mul, Complex.normSq_apply, Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, ← sq]; ring
theorem prodNormSq_pos (z : Fin 2 → ℍ) : 0 < prodNormSq z := by
  rw [prodNormSq_eq_normSq_mul]; exact mul_pos (z 0).normSq_pos (z 1).normSq_pos
theorem abs_mul_ge_one_iff_prodNormSq_ge_one (z : Fin 2 → ℍ) :
    1 ≤ ‖(z 0 : ℂ) * (z 1 : ℂ)‖ ↔ 1 ≤ prodNormSq z := by simp [prodNormSq]

/-! ### Section 2: Real quadratic fields `ℚ(√d)` -/

/-- The quadratic algebra `ℚ(√d)` modeling `ℚ[ω] / (ω² - d)`. -/
abbrev QuadField (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

theorem not_isSquare_of_squarefree_gt_one {d : ℤ} (hd : 1 < d) (hsf : Squarefree d) :
    ¬ IsSquare d := by
  rintro ⟨a, ha⟩; rcases Int.isUnit_iff.mp (hsf a ⟨1, by rw [ha, mul_one]⟩) with rfl | rfl <;> omega
private theorem not_isSquare_rat_of_squarefree_gt_one {d : ℤ} (hd : 1 < d) (hsf : Squarefree d) :
    ¬ IsSquare (d : ℚ) :=
  Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_gt_one hd hsf)
theorem not_isSquare_five_int : ¬ IsSquare (5 : ℤ) :=
  not_isSquare_of_squarefree_gt_one (by norm_num)
    (Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree)
theorem not_isSquare_two_int : ¬ IsSquare (2 : ℤ) := not_isSquare_of_squarefree_gt_one (by norm_num)
  (Int.squarefree_natCast.mpr (by decide : Nat.Prime 2).squarefree)
scoped instance instFactNotIsSquareFiveInt : Fact (¬ IsSquare (5 : ℤ)) := ⟨not_isSquare_five_int⟩
scoped instance instFactNotIsSquareTwoInt : Fact (¬ IsSquare (2 : ℤ)) := ⟨not_isSquare_two_int⟩

/-- The first real embedding `ℚ(√d) →+* ℝ`, mapping `ω ↦ √d`. -/
def quadEmb₁ (d : ℤ) (hd : 0 ≤ d) : QuadField d →+* ℝ :=
  (QuadraticAlgebra.lift ⟨√(d : ℝ), by
    simp [Rat.smul_def, Real.mul_self_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ (d : ℝ))]⟩ :
    QuadField d →ₐ[ℚ] ℝ).toRingHom
/-- The second (conjugate) real embedding `ℚ(√d) →+* ℝ`, mapping `ω ↦ -√d`. -/
def quadEmb₂ (d : ℤ) (hd : 0 ≤ d) : QuadField d →+* ℝ :=
  (QuadraticAlgebra.lift ⟨-√(d : ℝ), by
    simp [Rat.smul_def, Real.mul_self_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ (d : ℝ))]⟩ :
    QuadField d →ₐ[ℚ] ℝ).toRingHom

@[simp, grind =] theorem quadEmb₁_apply (d : ℤ) (hd : 0 ≤ d) (x : QuadField d) :
    quadEmb₁ d hd x = (x.re : ℝ) + (x.im : ℝ) * √(d : ℝ) := by
  simp [quadEmb₁, QuadraticAlgebra.lift_apply_apply, Rat.smul_def]
@[simp, grind =] theorem quadEmb₂_apply (d : ℤ) (hd : 0 ≤ d) (x : QuadField d) :
    quadEmb₂ d hd x = (x.re : ℝ) - (x.im : ℝ) * √(d : ℝ) := by
  simp [quadEmb₂, QuadraticAlgebra.lift_apply_apply, Rat.smul_def, sub_eq_add_neg]
theorem quadEmb₂_star (d : ℤ) (hd : 0 ≤ d) (x : QuadField d) :
    quadEmb₂ d hd (star x) = quadEmb₁ d hd x := by simp [sub_eq_add_neg]
theorem quadEmb₁_star (d : ℤ) (hd : 0 ≤ d) (x : QuadField d) :
    quadEmb₁ d hd (star x) = quadEmb₂ d hd x := by simp [sub_eq_add_neg]

theorem quadEmb₁_mul_quadEmb₂ (d : ℤ) (hd : 0 ≤ d) (x : QuadField d) :
    quadEmb₁ d hd x * quadEmb₂ d hd x = ((QuadraticAlgebra.norm x : ℚ) : ℝ) := by
  simp only [quadEmb₁_apply, quadEmb₂_apply, QuadraticAlgebra.norm_def, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_intCast, zero_mul, add_zero]
  calc ((x.re : ℝ) + (x.im : ℝ) * √(d : ℝ)) * ((x.re : ℝ) - (x.im : ℝ) * √(d : ℝ))
      = (x.re : ℝ) ^ 2 - (x.im : ℝ) ^ 2 * (√(d : ℝ) * √(d : ℝ)) := by ring
    _ = (x.re : ℝ) * (x.re : ℝ) - (d : ℝ) * (x.im : ℝ) * (x.im : ℝ) := by
          rw [Real.mul_self_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ (d : ℝ))]; ring
theorem quadEmb₁_add_quadEmb₂ (d : ℤ) (hd : 0 ≤ d) (x : QuadField d) :
    quadEmb₁ d hd x + quadEmb₂ d hd x = ((QuadraticAlgebra.trace x : ℚ) : ℝ) := by
  simp [QuadraticAlgebra.trace_def]; ring
theorem quadEmb₁_injective {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) :
    Function.Injective (quadEmb₁ d hd) := (quadEmb₁ d hd).injective
theorem quadEmb₂_injective {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) :
    Function.Injective (quadEmb₂ d hd) := (quadEmb₂ d hd).injective

/-- The ordered pair of real embeddings `(σ₁, σ₂)` of `ℚ(√d)`. -/
@[expose] def quadEmbPair (d : ℤ) (hd : 0 ≤ d) : Fin 2 → (QuadField d →+* ℝ) :=
  ![quadEmb₁ d hd, quadEmb₂ d hd]
@[simp] theorem quadEmbPair_zero (d : ℤ) (hd : 0 ≤ d) : quadEmbPair d hd 0 = quadEmb₁ d hd := rfl
@[simp] theorem quadEmbPair_one (d : ℤ) (hd : 0 ≤ d) : quadEmbPair d hd 1 = quadEmb₂ d hd := rfl

/-- The real value `α_d` equal to `(1 + √d)/2` when `d ≡ 1 (mod 4)` and `√d` otherwise. -/
@[expose] def alphaReal (d : ℤ) : ℝ := if d % 4 = 1 then (1 + √(d : ℝ)) / 2 else √(d : ℝ)
/-- The conjugate real value `α_d'`. -/
@[expose] def alphaConjReal (d : ℤ) : ℝ := if d % 4 = 1 then (1 - √(d : ℝ)) / 2 else -√(d : ℝ)
/-- The discriminant `d_K` as a real number: `d` if `d ≡ 1 (mod 4)` and `4d` otherwise. -/
@[expose] def fieldDiscrReal (d : ℤ) : ℝ := if d % 4 = 1 then (d : ℝ) else 4 * (d : ℝ)
theorem alphaReal_def (d : ℤ) :
    alphaReal d = if d % 4 = 1 then (1 + √(d : ℝ)) / 2 else √(d : ℝ) := rfl
theorem alphaConjReal_def (d : ℤ) :
    alphaConjReal d = if d % 4 = 1 then (1 - √(d : ℝ)) / 2 else -√(d : ℝ) := rfl
theorem fieldDiscrReal_def (d : ℤ) :
    fieldDiscrReal d = if d % 4 = 1 then (d : ℝ) else 4 * (d : ℝ) := rfl
@[simp] theorem alphaReal_five : alphaReal 5 = Real.goldenRatio := by
  simp [alphaReal, Real.goldenRatio]
@[simp] theorem alphaConjReal_five : alphaConjReal 5 = Real.goldenConj := by
  simp [alphaConjReal, Real.goldenConj]
@[simp] theorem alphaReal_two : alphaReal 2 = √2 := by simp [alphaReal]
@[simp] theorem alphaConjReal_two : alphaConjReal 2 = -√2 := by simp [alphaConjReal]

theorem alphaReal_sub_alphaConjReal {d : ℤ} (_hd : 0 ≤ d) :
    alphaReal d - alphaConjReal d = √(fieldDiscrReal d) := by
  by_cases hd4 : d % 4 = 1
  · simp [alphaReal, alphaConjReal, fieldDiscrReal, hd4]; ring
  · simp only [alphaReal, alphaConjReal, fieldDiscrReal, hd4, ↓reduceIte, sub_neg_eq_add, ← two_mul]
    rw [show (4 : ℝ) * (d : ℝ) = (2 : ℝ) ^ 2 * (d : ℝ) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
theorem fieldDiscrReal_ge_one {d : ℤ} (hd : 1 ≤ d) : 1 ≤ fieldDiscrReal d := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases hd4 : d % 4 = 1 <;> simp [fieldDiscrReal, hd4] <;> linarith

private theorem isIntegral_alpha_aux (d : ℤ) :
    IsIntegral ℤ (if d % 4 = 1 then (⟨1 / 2, 1 / 2⟩ : QuadField d) else ⟨0, 1⟩) := by
  by_cases hd4 : d % 4 = 1
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C (1 : ℤ) * Polynomial.X + Polynomial.C ((1 - d) / 4),
      (Polynomial.isMonicOfDegree_sub_add_two (R := ℤ) 1 ((1 - d) / 4)).monic, ?_⟩
    have h4 : (4 : ℚ) * (((1 - d) / 4 : ℤ) : ℚ) = 1 - (d : ℚ) := by
      exact_mod_cast (by omega : 4 * ((1 - d) / 4) = 1 - d)
    simp only [hd4, ↓reduceIte, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    ext <;> simp [sq] <;> linarith
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d (by norm_num), ?_⟩
    simp only [hd4, ↓reduceIte, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ext <;> simp [sq]

/-- The integral basis generator `α_d ∈ 𝓞 (ℚ(√d))`: `(1 + √d)/2` if `d ≡ 1 (mod 4)` and `√d`
otherwise. -/
@[expose] def alphaInt {d : ℤ} [Fact (¬ IsSquare d)] : 𝓞 (QuadField d) :=
  ⟨if d % 4 = 1 then ⟨1 / 2, 1 / 2⟩ else ⟨0, 1⟩, by exact isIntegral_alpha_aux d⟩
theorem coe_alphaInt {d : ℤ} [Fact (¬ IsSquare d)] :
    (alphaInt (d := d) : QuadField d) = if d % 4 = 1 then ⟨1 / 2, 1 / 2⟩ else ⟨0, 1⟩ := rfl
@[simp] theorem coe_alphaInt_re {d : ℤ} [Fact (¬ IsSquare d)] :
    (alphaInt (d := d) : QuadField d).re = if d % 4 = 1 then 1 / 2 else 0 := by
  rw [coe_alphaInt]; split_ifs <;> rfl
@[simp] theorem coe_alphaInt_im {d : ℤ} [Fact (¬ IsSquare d)] :
    (alphaInt (d := d) : QuadField d).im = if d % 4 = 1 then 1 / 2 else 1 := by
  rw [coe_alphaInt]; split_ifs <;> rfl
theorem algebraMap_alphaInt_re {d : ℤ} [Fact (¬ IsSquare d)] :
    (algebraMap (𝓞 (QuadField d)) (QuadField d) alphaInt).re =
      if d % 4 = 1 then 1 / 2 else 0 := coe_alphaInt_re
theorem algebraMap_alphaInt_im {d : ℤ} [Fact (¬ IsSquare d)] :
    (algebraMap (𝓞 (QuadField d)) (QuadField d) alphaInt).im =
      if d % 4 = 1 then 1 / 2 else 1 := coe_alphaInt_im
theorem quadEmb₁_alphaInt {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) :
    quadEmb₁ d hd (alphaInt (d := d) : QuadField d) = alphaReal d := by
  by_cases hd4 : d % 4 = 1 <;> simp [alphaReal, hd4]; ring
theorem quadEmb₂_alphaInt {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) :
    quadEmb₂ d hd (alphaInt (d := d) : QuadField d) = alphaConjReal d := by
  by_cases hd4 : d % 4 = 1 <;> simp [alphaConjReal, hd4]; ring

private lemma quadEmb₁_int_add_alphaInt {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) (n m : ℤ) :
    quadEmb₁ d hd (((n : 𝓞 (QuadField d)) + (m : 𝓞 (QuadField d)) * alphaInt :
      𝓞 (QuadField d)) : QuadField d) = n + m * alphaReal d := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
    ← RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
    quadEmb₁_alphaInt hd]
private lemma quadEmb₂_int_add_alphaInt {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) (n m : ℤ) :
    quadEmb₂ d hd (((n : 𝓞 (QuadField d)) + (m : 𝓞 (QuadField d)) * alphaInt :
      𝓞 (QuadField d)) : QuadField d) = n + m * alphaConjReal d := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
    ← RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
    quadEmb₂_alphaInt hd]

theorem mem_ringOfIntegers_iff_int_coords {d : ℤ} [Fact (¬ IsSquare d)]
    (hsf : Squarefree d) (ν : 𝓞 (QuadField d)) :
    ∃! p : ℤ × ℤ, ν = (p.1 : 𝓞 (QuadField d)) + (p.2 : 𝓞 (QuadField d)) * alphaInt := by
  have hex : ∃ p : ℤ × ℤ, ν = (p.1 : 𝓞 (QuadField d)) + (p.2 : 𝓞 (QuadField d)) * alphaInt := by
    by_cases hd4 : d % 4 = 1
    · refine ⟨((QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4 ν).re,
          (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4 ν).im), RingOfIntegers.coe_injective ?_⟩
      rw [← RingOfIntegers.coe_eq_algebraMap,
        ← (by simp : ((QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
          (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4 ν) : QuadField d) = (ν : QuadField d)),
        QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
      ext <;> simp [RingOfIntegers.coe_eq_algebraMap, hd4, div_eq_mul_inv]
    · refine ⟨((QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 ν).re,
          (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 ν).im), RingOfIntegers.coe_injective ?_⟩
      rw [← RingOfIntegers.coe_eq_algebraMap,
        ← (by simp : ((QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
          (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 ν) : QuadField d) = (ν : QuadField d)),
        QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
      ext <;> simp [RingOfIntegers.coe_eq_algebraMap, hd4]
  obtain ⟨p, hp⟩ := hex; refine ⟨p, hp, fun ⟨n, m⟩ hn ↦ ?_⟩
  have hdiff := congrArg (fun x : 𝓞 (QuadField d) ↦ (x : QuadField d)) (hp.symm.trans hn)
  by_cases hd4 : d % 4 = 1
  · have him : (p.2 : ℚ) * (1 / 2) = (m : ℚ) * (1 / 2) := by
      simpa [RingOfIntegers.coe_eq_algebraMap, hd4] using congrArg QuadraticAlgebra.im hdiff
    have hm : p.2 = m := by exact_mod_cast mul_right_cancel₀ (by norm_num) him
    have hre : (p.1 : ℚ) + (p.2 : ℚ) * (1 / 2) = (n : ℚ) + (m : ℚ) * (1 / 2) := by
      simpa [RingOfIntegers.coe_eq_algebraMap, hd4] using congrArg QuadraticAlgebra.re hdiff
    have hpq : (p.1 : ℚ) = n := by linarith [congrArg (Int.cast : ℤ → ℚ) hm]
    exact Prod.ext (by exact_mod_cast hpq.symm) hm.symm
  · have him : (p.2 : ℚ) = m := by
      simpa [RingOfIntegers.coe_eq_algebraMap, hd4] using congrArg QuadraticAlgebra.im hdiff
    have hre : (p.1 : ℚ) = n := by
      simpa [RingOfIntegers.coe_eq_algebraMap, hd4] using congrArg QuadraticAlgebra.re hdiff
    exact Prod.ext (by exact_mod_cast hre.symm) (by exact_mod_cast him.symm)

theorem existsUnique_int_coords_of_mem_ringOfIntegers {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) (ν : 𝓞 (QuadField d)) :
    ∃! p : ℤ × ℤ,
      quadEmb₁ d (by omega) (ν : QuadField d) = p.1 + p.2 * alphaReal d ∧
        quadEmb₂ d (by omega) (ν : QuadField d) = p.1 + p.2 * alphaConjReal d := by
  have hd0 : (0 : ℤ) ≤ d := by omega
  obtain ⟨⟨n, m⟩, hnm, _⟩ := mem_ringOfIntegers_iff_int_coords hsf ν
  have hnm1 : quadEmb₁ d hd0 (ν : QuadField d) = n + m * alphaReal d :=
    hnm ▸ quadEmb₁_int_add_alphaInt hd0 n m
  have hnm2 : quadEmb₂ d hd0 (ν : QuadField d) = n + m * alphaConjReal d :=
    hnm ▸ quadEmb₂_int_add_alphaInt hd0 n m
  refine ⟨(n, m), ⟨hnm1, hnm2⟩, fun ⟨a, b⟩ ⟨h1, h2⟩ ↦ ?_⟩
  have hdiff : ((m - b : ℤ) : ℝ) * √(fieldDiscrReal d) = 0 := by
    push_cast; linear_combination (hnm1.symm.trans h1) - (hnm2.symm.trans h2) -
      ((m : ℝ) - b) * alphaReal_sub_alphaConjReal hd0
  have hdisc := Real.sqrt_pos.mpr
    (lt_of_lt_of_le zero_lt_one (fieldDiscrReal_ge_one (d := d) (by omega)))
  have hm : m = b :=
    sub_eq_zero.mp (by exact_mod_cast (mul_eq_zero.mp hdiff).resolve_right hdisc.ne')
  have hn : n = a := by
    have hhm : (m : ℝ) = b := by exact_mod_cast hm
    exact_mod_cast (by linarith [hnm1.symm.trans h1, congrArg (· * alphaReal d) hhm] : (n : ℝ) = a)
  exact Prod.ext hn.symm hm.symm

theorem exists_ringOfIntegers_of_int_coords {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) (n m : ℤ) :
    ∃ ν : 𝓞 (QuadField d),
      quadEmb₁ d hd (ν : QuadField d) = n + m * alphaReal d ∧
        quadEmb₂ d hd (ν : QuadField d) = n + m * alphaConjReal d :=
  ⟨(n : 𝓞 (QuadField d)) + (m : 𝓞 (QuadField d)) * alphaInt,
    quadEmb₁_int_add_alphaInt hd n m, quadEmb₂_int_add_alphaInt hd n m⟩

theorem discr_quadField {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d) :
    NumberField.discr (QuadField d) = if d % 4 = 1 then d else 4 * d := by
  by_cases hd4 : d % 4 = 1
  · simp [hd4, QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4]
  · simp [hd4, QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4]
theorem discr_quadField_real {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d) :
    (NumberField.discr (QuadField d) : ℝ) = fieldDiscrReal d := by
  rw [discr_quadField hsf, fieldDiscrReal]; split_ifs <;> push_cast <;> rfl
theorem discr_quadField_five : NumberField.discr (QuadField 5) = 5 := by
  rw [discr_quadField (d := 5) (by
    simpa using Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree)]; norm_num
theorem discr_quadField_two : NumberField.discr (QuadField 2) = 8 := by
  rw [discr_quadField (d := 2) (by
    simpa using Int.squarefree_natCast.mpr (by decide : Nat.Prime 2).squarefree)]; norm_num

private theorem quadEmb₁_mul_quadEmb₂_eq_algebraNorm {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 0 ≤ d) (x : QuadField d) :
    quadEmb₁ d hd x * quadEmb₂ d hd x = (Algebra.norm ℚ x : ℝ) := by
  have h : Algebra.norm ℚ x = QuadraticAlgebra.norm x := by
    rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]; rfl
  rw [h, quadEmb₁_mul_quadEmb₂]

private theorem abs_quadEmb₁_mul_quadEmb₂_unit {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d)
    (u : (𝓞 (QuadField d))ˣ) :
    |quadEmb₁ d hd (u : QuadField d) * quadEmb₂ d hd (u : QuadField d)| = 1 := by
  have hnorm := NumberField.isUnit_iff_norm.mp u.isUnit
  rw [quadEmb₁_mul_quadEmb₂_eq_algebraNorm, ← NumberField.Units.coe_coe,
    ← NumberField.RingOfIntegers.coe_norm ℚ, ← Rat.cast_abs, hnorm, Rat.cast_one]

private theorem exists_pell_unit_gt_one {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) :
    ∃ u : (𝓞 (QuadField d))ˣ, 1 < quadEmb₁ d (by omega) (u : QuadField d) := by
  have hd0 : 0 < d := by omega
  obtain ⟨a, hax, hay⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd0
    (not_isSquare_of_squarefree_gt_one hd hsf)
  have hom_int : IsIntegral ℤ (QuadraticAlgebra.omega : QuadField d) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    ext <;> simp [sq]
  let om : 𝓞 (QuadField d) := ⟨QuadraticAlgebra.omega, hom_int⟩
  let u0 : 𝓞 (QuadField d) := (a.x : 𝓞 (QuadField d)) + (a.y : 𝓞 (QuadField d)) * om
  have hu0_coe : (u0 : QuadField d) = ⟨a.x, a.y⟩ := by
    have hom : (om : QuadField d) = QuadraticAlgebra.omega := rfl
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
      ← RingOfIntegers.coe_eq_algebraMap, hom]; ext <;> simp
  have hnorm : Algebra.norm ℚ (u0 : QuadField d) = 1 := by
    have heq : quadEmb₁ d hd0.le (u0 : QuadField d) * quadEmb₂ d hd0.le (u0 : QuadField d) = 1 := by
      rw [quadEmb₁_mul_quadEmb₂, hu0_coe, QuadraticAlgebra.norm_def]
      have hcast : ((a.x : ℚ) * a.x - (d : ℚ) * a.y * a.y) = 1 :=
        by exact_mod_cast (by simpa [sq, mul_assoc] using a.prop : a.x * a.x - d * a.y * a.y = 1)
      norm_cast; simp [hcast]
    rw [quadEmb₁_mul_quadEmb₂_eq_algebraNorm] at heq; exact_mod_cast heq
  have hisu : IsUnit u0 := by
    rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, hnorm, abs_one]
  refine ⟨hisu.unit, ?_⟩
  rw [← NumberField.Units.coe_coe, IsUnit.unit_spec hisu, quadEmb₁_apply, hu0_coe]
  change (1 : ℝ) < ((a.x : ℚ) : ℝ) + ((a.y : ℚ) : ℝ) * √(d : ℝ)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hxR : (1 : ℝ) < (a.x : ℝ) := by exact_mod_cast hax
  have hyR : (0 : ℝ) < (a.y : ℝ) := by exact_mod_cast hay
  push_cast; nlinarith [Real.sqrt_pos.mpr hdR]

private theorem int_pair_bounded_of_alpha_le (d : ℤ) (hd : 0 < d) (R₁ R₂ : ℝ) (n m : ℤ)
    (h1 : |(n : ℝ) + m * alphaReal d| ≤ R₁) (h2 : |(n : ℝ) + m * alphaConjReal d| ≤ R₂) :
    - (⌈R₁ + R₂ + (R₁ + R₂) * |alphaReal d|⌉ + 1) ≤ n ∧
      n ≤ ⌈R₁ + R₂ + (R₁ + R₂) * |alphaReal d|⌉ + 1 ∧
      - (⌈R₁ + R₂ + (R₁ + R₂) * |alphaReal d|⌉ + 1) ≤ m ∧
      m ≤ ⌈R₁ + R₂ + (R₁ + R₂) * |alphaReal d|⌉ + 1 := by
  let N : ℤ := ⌈R₁ + R₂ + (R₁ + R₂) * |alphaReal d|⌉ + 1
  have hdisc1 : 1 ≤ √(fieldDiscrReal d) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (fieldDiscrReal_ge_one (by omega))
  have hm_abs : |(m : ℝ)| ≤ R₁ + R₂ := calc
    |(m : ℝ)| = |(m : ℝ)| * 1 := (mul_one _).symm
    _ ≤ |(m : ℝ)| * √(fieldDiscrReal d) := mul_le_mul_of_nonneg_left hdisc1 (abs_nonneg _)
    _ = |(m : ℝ) * (alphaReal d - alphaConjReal d)| := by
        rw [alphaReal_sub_alphaConjReal hd.le, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = |((n : ℝ) + m * alphaReal d) - ((n : ℝ) + m * alphaConjReal d)| := by ring_nf
    _ ≤ |(n : ℝ) + m * alphaReal d| + |(n : ℝ) + m * alphaConjReal d| := abs_sub _ _
    _ ≤ R₁ + R₂ := add_le_add h1 h2
  have hn_abs : |(n : ℝ)| ≤ R₁ + (R₁ + R₂) * |alphaReal d| := calc
    |(n : ℝ)| = |((n : ℝ) + m * alphaReal d) - m * alphaReal d| := by ring_nf
    _ ≤ |(n : ℝ) + m * alphaReal d| + |m * alphaReal d| := abs_sub _ _
    _ = |(n : ℝ) + m * alphaReal d| + |(m : ℝ)| * |alphaReal d| := by rw [abs_mul]
    _ ≤ R₁ + (R₁ + R₂) * |alphaReal d| := by gcongr
  have hR2 : 0 ≤ R₂ := le_trans (abs_nonneg _) h2
  have hceil : R₁ + R₂ + (R₁ + R₂) * |alphaReal d| ≤ N :=
    (Int.le_ceil _).trans (by exact_mod_cast (by omega : ⌈R₁ + R₂ + (R₁ + R₂) * |alphaReal d|⌉ ≤ N))
  have hmR : |(m : ℝ)| ≤ (N : ℝ) := hm_abs.trans
    ((le_add_of_nonneg_right (mul_nonneg (le_trans (abs_nonneg _) hm_abs) (abs_nonneg _))).trans
      hceil)
  have hnR : |(n : ℝ)| ≤ (N : ℝ) :=
    hn_abs.trans ((by linarith : R₁ + (R₁ + R₂) * |alphaReal d| ≤ _).trans hceil)
  have hmZ : -N ≤ m ∧ m ≤ N := abs_le.mp (by exact_mod_cast hmR)
  have hnZ : -N ≤ n ∧ n ≤ N := abs_le.mp (by exact_mod_cast hnR)
  exact ⟨hnZ.1, hnZ.2, hmZ.1, hmZ.2⟩

private theorem finite_ringOfIntegers_of_emb_le {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) (B₁ B₂ : ℝ) :
    {ν : 𝓞 (QuadField d) |
      |quadEmb₁ d (by omega) (ν : QuadField d)| ≤ B₁ ∧
        |quadEmb₂ d (by omega) (ν : QuadField d)| ≤ B₂}.Finite := by
  let N : ℤ := ⌈B₁ + B₂ + (B₁ + B₂) * |alphaReal d|⌉ + 1
  refine ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).finite_toSet.image
    fun p ↦ (p.1 : 𝓞 (QuadField d)) + (p.2 : 𝓞 (QuadField d)) * alphaInt).subset ?_
  rintro ν ⟨h1, h2⟩
  obtain ⟨⟨n, m⟩, hnm, -⟩ := mem_ringOfIntegers_iff_int_coords hsf ν
  rw [hnm, quadEmb₁_int_add_alphaInt (by omega) n m] at h1
  rw [hnm, quadEmb₂_int_add_alphaInt (by omega) n m] at h2
  obtain ⟨hn1, hn2, hm1, hm2⟩ := int_pair_bounded_of_alpha_le d (by omega) B₁ B₂ n m h1 h2
  exact ⟨(n, m), Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hn1, hn2⟩, Finset.mem_Icc.mpr ⟨hm1, hm2⟩⟩), hnm.symm⟩

private theorem exists_min_unit_gt_one {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) :
    ∃ ε : (𝓞 (QuadField d))ˣ, 1 < quadEmb₁ d (by omega) (ε : QuadField d) ∧
      ∀ u : (𝓞 (QuadField d))ˣ, 1 < quadEmb₁ d (by omega) (u : QuadField d) →
        quadEmb₁ d (by omega) (ε : QuadField d) ≤ quadEmb₁ d (by omega) (u : QuadField d) := by
  have hd0 : (0 : ℤ) ≤ d := by omega
  obtain ⟨u₀, hu₀⟩ := exists_pell_unit_gt_one hd hsf
  let B := quadEmb₁ d hd0 (u₀ : QuadField d)
  let Tset : Set (𝓞 (QuadField d))ˣ :=
    {u | 1 < quadEmb₁ d hd0 (u : QuadField d) ∧ quadEmb₁ d hd0 (u : QuadField d) ≤ B}
  have hfin_u : Tset.Finite := by
    refine ((finite_ringOfIntegers_of_emb_le hd hsf B 1).preimage
      Units.val_injective.injOn).subset fun u ⟨hu1, huB⟩ ↦ ?_
    have hmul := abs_quadEmb₁_mul_quadEmb₂_unit hd0 u
    have hpos : 0 < quadEmb₁ d hd0 (u : QuadField d) := lt_trans zero_lt_one hu1
    rw [abs_mul, abs_of_pos hpos] at hmul
    exact ⟨by rw [abs_of_pos hpos]; exact huB,
      by rw [eq_inv_of_mul_eq_one_right hmul]; exact (inv_lt_one_of_one_lt₀ hu1).le⟩
  have hfinS := hfin_u.image (fun u : (𝓞 (QuadField d))ˣ ↦ quadEmb₁ d hd0 (u : QuadField d))
  obtain ⟨ε, ⟨hε1, _⟩, hεm⟩ := hfinS.mem_toFinset.mp
    (Finset.min'_mem _ ⟨B, hfinS.mem_toFinset.mpr ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩⟩)
  refine ⟨ε, hε1, fun u hu ↦ ?_⟩
  by_cases huB : quadEmb₁ d hd0 (u : QuadField d) ≤ B
  · exact le_trans (le_of_eq hεm) (Finset.min'_le _ _ (hfinS.mem_toFinset.mpr ⟨u, ⟨hu, huB⟩, rfl⟩))
  · exact le_trans (le_trans (le_of_eq hεm)
      (Finset.min'_le _ _ (hfinS.mem_toFinset.mpr ⟨u₀, ⟨hu₀, le_rfl⟩, rfl⟩))) (le_of_not_ge huB)

/-- The fundamental unit `ε_d > 1` in `(𝓞 (ℚ(√d)))ˣ` for squarefree `d > 1`. -/
def fundUnitInt {d : ℤ} [Fact (¬ IsSquare d)] (hd : 1 < d) (hsf : Squarefree d) :
    (𝓞 (QuadField d))ˣ := Classical.choose (exists_min_unit_gt_one hd hsf)

/-- The real value of the fundamental unit `ε_d > 1` for squarefree `d > 1`, and `1` otherwise. -/
def fundUnitReal (d : ℤ) : ℝ := by
  classical
  exact if h : 1 < d ∧ Squarefree d then
    let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_gt_one h.1 h.2⟩
    quadEmb₁ d (by omega) ((fundUnitInt h.1 h.2 : 𝓞 (QuadField d)) : QuadField d)
  else 1

theorem quadEmb₁_fundUnitInt {d : ℤ} [Fact (¬ IsSquare d)] (hd : 1 < d) (hsf : Squarefree d) :
    quadEmb₁ d (by omega) (fundUnitInt hd hsf : QuadField d) = fundUnitReal d := by
  classical
  have h : 1 < d ∧ Squarefree d := ⟨hd, hsf⟩
  simp [fundUnitReal, h, NumberField.Units.coe_coe]
theorem one_lt_fundUnitReal {d : ℤ} (hd : 1 < d) (hsf : Squarefree d) : 1 < fundUnitReal d := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_gt_one hd hsf⟩
  rw [← quadEmb₁_fundUnitInt hd hsf]
  exact (Classical.choose_spec (exists_min_unit_gt_one hd hsf)).1
theorem fundUnitReal_pos (d : ℤ) : 0 < fundUnitReal d := by
  by_cases h : 1 < d ∧ Squarefree d
  · exact lt_trans zero_lt_one (one_lt_fundUnitReal h.1 h.2)
  · classical simp [fundUnitReal, h]
theorem fundUnitReal_minimal {d : ℤ} [Fact (¬ IsSquare d)] (hd : 1 < d) (hsf : Squarefree d)
    {u : (𝓞 (QuadField d))ˣ} (hu : 1 < quadEmb₁ d (by omega) (u : QuadField d)) :
    fundUnitReal d ≤ quadEmb₁ d (by omega) (u : QuadField d) := by
  rw [← quadEmb₁_fundUnitInt hd hsf]
  exact (Classical.choose_spec (exists_min_unit_gt_one hd hsf)).2 u hu

theorem eq_fundUnitInt_of_minimal {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) {u : (𝓞 (QuadField d))ˣ}
    (hu1 : 1 < quadEmb₁ d (by omega) (u : QuadField d))
    (hmin : ∀ v : (𝓞 (QuadField d))ˣ, 1 < quadEmb₁ d (by omega) (v : QuadField d) →
      quadEmb₁ d (by omega) (u : QuadField d) ≤ quadEmb₁ d (by omega) (v : QuadField d)) :
    u = fundUnitInt hd hsf := by
  have hd0 : (0 : ℤ) ≤ d := by omega
  have hle₁ := hmin (fundUnitInt hd hsf)
    (by rw [quadEmb₁_fundUnitInt hd hsf]; exact one_lt_fundUnitReal hd hsf)
  have hle₂ : quadEmb₁ d hd0 (fundUnitInt hd hsf : QuadField d) ≤
      quadEmb₁ d hd0 (u : QuadField d) := by
    rw [quadEmb₁_fundUnitInt hd hsf]; exact fundUnitReal_minimal hd hsf hu1
  exact NumberField.Units.coe_injective (QuadField d)
    (quadEmb₁_injective hd0 (le_antisymm hle₁ hle₂))

private theorem rpow_int_mul_eq_exp {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (m : ℤ) :
    ε ^ m * r = Real.exp ((m : ℝ) * Real.log ε + Real.log r) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hε, mul_comm (Real.log ε) (m : ℝ)]
  conv_lhs => rw [← Real.exp_log hr]
  rw [← Real.exp_add]

theorem exists_eq_zpow_or_neg_zpow_fundUnitInt {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) (u : (𝓞 (QuadField d))ˣ) :
    ∃ k : ℤ, u = fundUnitInt hd hsf ^ k ∨ u = -(fundUnitInt hd hsf ^ k) := by
  have hd0 : (0 : ℤ) ≤ d := by omega
  let ε := fundUnitInt hd hsf
  have hε_gt : 1 < quadEmb₁ d hd0 (ε : QuadField d) := by
    rw [quadEmb₁_fundUnitInt hd hsf]; exact one_lt_fundUnitReal hd hsf
  have hε_pos := lt_trans zero_lt_one hε_gt
  have hu_ne : quadEmb₁ d hd0 (u : QuadField d) ≠ 0 := fun h0 ↦ by
    have hmul := abs_quadEmb₁_mul_quadEmb₂_unit hd0 u; simp [h0] at hmul
  suffices H : ∀ v : (𝓞 (QuadField d))ˣ, 0 < quadEmb₁ d hd0 (v : QuadField d) →
      ∃ k : ℤ, v = ε ^ k by
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · have hneg' : 0 < quadEmb₁ d hd0 ((-u : (𝓞 (QuadField d))ˣ) : QuadField d) := by
        rw [← NumberField.Units.coe_coe, Units.val_neg, RingOfIntegers.coe_eq_algebraMap, map_neg,
          ← RingOfIntegers.coe_eq_algebraMap, map_neg, NumberField.Units.coe_coe]; linarith
      obtain ⟨k, hk⟩ := H (-u) hneg'; exact ⟨k, Or.inr (by rw [← neg_neg u, hk])⟩
    · obtain ⟨k, hk⟩ := H u hpos; exact ⟨k, Or.inl hk⟩
  intro v hv_pos
  let k : ℤ := ⌊Real.log (quadEmb₁ d hd0 (v : QuadField d)) /
    Real.log (quadEmb₁ d hd0 (ε : QuadField d))⌋
  refine ⟨k, ?_⟩
  let w : (𝓞 (QuadField d))ˣ := v * ε ^ (-k)
  have hlogε := Real.log_pos hε_gt
  have hk_le := (le_div_iff₀ hlogε).mp (Int.floor_le
    (Real.log (quadEmb₁ d hd0 (v : QuadField d)) / Real.log (quadEmb₁ d hd0 (ε : QuadField d))))
  have hk_lt := (div_lt_iff₀ hlogε).mp (Int.lt_floor_add_one
    (Real.log (quadEmb₁ d hd0 (v : QuadField d)) / Real.log (quadEmb₁ d hd0 (ε : QuadField d))))
  have hw_emb : quadEmb₁ d hd0 (w : QuadField d) =
      (quadEmb₁ d hd0 (ε : QuadField d)) ^ (-k) * quadEmb₁ d hd0 (v : QuadField d) := by
    have hv : (w : QuadField d) = (ε : QuadField d) ^ (-k) * (v : QuadField d) := by
      change ((v * ε ^ (-k) : (𝓞 (QuadField d))ˣ) : QuadField d) = _
      rw [NumberField.Units.coe_mul, NumberField.Units.coe_zpow, mul_comm]
    rw [hv, map_mul, map_zpow₀]
  have hw_ge : 1 ≤ quadEmb₁ d hd0 (w : QuadField d) := by
    rw [hw_emb, rpow_int_mul_eq_exp hε_pos hv_pos (-k), ← Real.exp_zero, Real.exp_le_exp]
    push_cast; linarith
  have hw_lt : quadEmb₁ d hd0 (w : QuadField d) < quadEmb₁ d hd0 (ε : QuadField d) := by
    rw [hw_emb, rpow_int_mul_eq_exp hε_pos hv_pos (-k)]
    conv_rhs => rw [← Real.exp_log hε_pos]
    rw [Real.exp_lt_exp]; push_cast; linarith
  have hw_one : w = 1 := NumberField.Units.coe_injective (QuadField d) (quadEmb₁_injective hd0
    ((hw_ge.eq_or_lt.elim Eq.symm fun hgt ↦ absurd (hw_lt.trans_le (by
      rw [quadEmb₁_fundUnitInt hd hsf]; exact fundUnitReal_minimal hd hsf hgt))
      (lt_irrefl _)).trans (map_one _).symm))
  calc v = w * ε ^ k := by simp [w, mul_assoc]
    _ = ε ^ k := by rw [hw_one, one_mul]

private lemma quad_unit_int_coords {d : ℤ} [Fact (¬ IsSquare d)] (hd : 1 < d) (hsf : Squarefree d)
    (v : (𝓞 (QuadField d))ˣ) (hv1 : 1 < quadEmb₁ d (by omega) (v : QuadField d)) :
    ∃ n m : ℤ,
      quadEmb₁ d (by omega) (v : QuadField d) = n + m * alphaReal d ∧
        quadEmb₂ d (by omega) (v : QuadField d) = n + m * alphaConjReal d ∧
        1 < (n : ℝ) + m * alphaReal d ∧ |(n : ℝ) + m * alphaConjReal d| < 1 := by
  have hd0 : (0 : ℤ) ≤ d := by omega
  obtain ⟨⟨n, m⟩, hv_eq, -⟩ := mem_ringOfIntegers_iff_int_coords hsf (v : 𝓞 (QuadField d))
  have h1 : quadEmb₁ d hd0 (v : QuadField d) = n + m * alphaReal d := by
    rw [← NumberField.Units.coe_coe, hv_eq]; exact quadEmb₁_int_add_alphaInt hd0 n m
  have h2 : quadEmb₂ d hd0 (v : QuadField d) = n + m * alphaConjReal d := by
    rw [← NumberField.Units.coe_coe, hv_eq]; exact quadEmb₂_int_add_alphaInt hd0 n m
  have hmul := abs_quadEmb₁_mul_quadEmb₂_unit hd0 v
  rw [abs_mul, abs_of_pos (lt_trans zero_lt_one hv1)] at hmul
  have hlt1 : |quadEmb₂ d hd0 (v : QuadField d)| < 1 := by
    rw [eq_inv_of_mul_eq_one_right hmul]; exact inv_lt_one_of_one_lt₀ hv1
  exact ⟨n, m, h1, h2, h1 ▸ hv1, h2 ▸ hlt1⟩

private theorem norm_int_alpha_five : Algebra.norm ℤ (alphaInt (d := 5)) = -1 := by
  have h5 : (5 : ℤ) % 4 = 1 := by norm_num
  have hsf5 : Squarefree (5 : ℤ) := Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree
  have hα : alphaInt (d := 5) =
      (QuadraticAlgebra.ringOfIntegersEquivHalf hsf5 h5).symm QuadraticAlgebra.omega := by
    apply RingOfIntegers.coe_injective
    rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
    ext
    · dsimp; simp only [coe_alphaInt_re, h5, ↓reduceIte]; norm_num
    · dsimp; simp only [coe_alphaInt_im, h5, ↓reduceIte]
  rw [hα, QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm]; norm_num

private theorem fundUnitInt_five_spec :
    (fundUnitInt (d := 5) (by norm_num)
      (Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree) :
      𝓞 (QuadField 5)) = alphaInt (d := 5) := by
  have hsf5 : Squarefree (5 : ℤ) := Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree
  have hisu : IsUnit (alphaInt (d := 5)) := by
    rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int,
      norm_int_alpha_five]; norm_num
  have hu_val : (hisu.unit : 𝓞 (QuadField 5)) = alphaInt (d := 5) := IsUnit.unit_spec hisu
  have h1 : 1 < quadEmb₁ 5 (by norm_num) (hisu.unit : QuadField 5) := by
    rw [← NumberField.Units.coe_coe, hu_val, quadEmb₁_alphaInt, alphaReal_five]
    exact Real.one_lt_goldenRatio
  suffices H : ∀ v : (𝓞 (QuadField 5))ˣ, 1 < quadEmb₁ 5 (by norm_num) (v : QuadField 5) →
      quadEmb₁ 5 (by norm_num) (hisu.unit : QuadField 5) ≤
        quadEmb₁ 5 (by norm_num) (v : QuadField 5) from
    (congrArg Units.val (eq_fundUnitInt_of_minimal (d := 5) (by norm_num) hsf5 h1 H)).symm.trans
      hu_val
  intro v hv1
  obtain ⟨n, m, he1, _, hv1', hv2_abs⟩ := quad_unit_int_coords (by norm_num) hsf5 v hv1
  simp only [alphaReal_five, alphaConjReal_five] at he1 hv1' hv2_abs
  obtain ⟨hv2_gt, hv2_lt⟩ := abs_lt.mp hv2_abs; by_contra hlt; push Not at hlt
  have hv1_lt : (n : ℝ) + m * Real.goldenRatio < Real.goldenRatio := by
    have he2 : quadEmb₁ 5 (by norm_num) (hisu.unit : QuadField 5) = Real.goldenRatio := by
      rw [← NumberField.Units.coe_coe, hu_val, quadEmb₁_alphaInt, alphaReal_five]
    linarith
  have hdiff : (m : ℝ) * √5 = ((n : ℝ) + m * Real.goldenRatio) - ((n : ℝ) + m * Real.goldenConj) :=
    by rw [Real.goldenRatio, Real.goldenConj]; ring
  have hphi2 := Real.goldenRatio_lt_two
  have hsqrt5 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)
  have h2sqrt5 : 4 < 2 * √5 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hm1 : m = 1 := by
    have hge : (1 : ℤ) ≤ m :=
      Int.lt_iff_add_one_le.mp (by exact_mod_cast (by nlinarith : (0 : ℝ) < m))
    have hlt2 : m < 2 := by exact_mod_cast (by nlinarith : (m : ℝ) < 2)
    omega
  subst hm1; simp only [Int.cast_one, one_mul] at hv1' hv1_lt hv2_gt hv2_lt
  have hgr_sum : Real.goldenRatio + Real.goldenConj = 1 := by
    rw [Real.goldenRatio, Real.goldenConj]; ring
  have hn0 : n = 0 := by
    have h0 : (0 : ℤ) < 2 * n + 1 := by exact_mod_cast (by linarith : (0 : ℝ) < 2 * (n : ℝ) + 1)
    have h3 : (2 * n + 1 : ℤ) < 3 := by exact_mod_cast (by linarith : 2 * (n : ℝ) + 1 < 3)
    omega
  subst hn0; simp only [Int.cast_zero, zero_add] at hv1_lt; exact lt_irrefl _ hv1_lt

theorem fundUnitReal_five : fundUnitReal 5 = Real.goldenRatio := by
  have hsf5 : Squarefree (5 : ℤ) := Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree
  rw [← quadEmb₁_fundUnitInt (d := 5) (by norm_num) hsf5, ← NumberField.Units.coe_coe,
    fundUnitInt_five_spec, quadEmb₁_alphaInt, alphaReal_five]
theorem quadEmb₂_fundUnitInt_five :
    quadEmb₂ 5 (by norm_num) ((fundUnitInt (d := 5) (by norm_num)
      (Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree) :
      𝓞 (QuadField 5)) : QuadField 5) = Real.goldenConj := by
  rw [fundUnitInt_five_spec, quadEmb₂_alphaInt, alphaConjReal_five]

private theorem norm_int_one_add_alpha_two : Algebra.norm ℤ (1 + alphaInt (d := 2)) = -1 := by
  have h2 : (2 : ℤ) % 4 ≠ 1 := by norm_num
  have hsf2 : Squarefree (2 : ℤ) := Int.squarefree_natCast.mpr (by decide : Nat.Prime 2).squarefree
  have hre1 : (1 : QuadField 2).re = 1 := rfl
  have him1 : (1 : QuadField 2).im = 0 := rfl
  have hα : (1 + alphaInt (d := 2)) =
      (QuadraticAlgebra.ringOfIntegersEquiv hsf2 h2).symm ⟨1, 1⟩ := by
    apply RingOfIntegers.coe_injective
    rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe, RingOfIntegers.coe_eq_algebraMap,
      map_add, map_one, ← RingOfIntegers.coe_eq_algebraMap]
    ext <;> simp [coe_alphaInt_re, coe_alphaInt_im, hre1, him1]
  rw [hα, QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]; norm_num

private theorem fundUnitInt_two_spec :
    (fundUnitInt (d := 2) (by norm_num)
      (Int.squarefree_natCast.mpr (by decide : Nat.Prime 2).squarefree) :
      𝓞 (QuadField 2)) = 1 + alphaInt (d := 2) := by
  have hsf2 : Squarefree (2 : ℤ) := Int.squarefree_natCast.mpr (by decide : Nat.Prime 2).squarefree
  have hisu : IsUnit (1 + alphaInt (d := 2)) := by
    rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int,
      norm_int_one_add_alpha_two]; norm_num
  have hu_val : (hisu.unit : 𝓞 (QuadField 2)) = 1 + alphaInt (d := 2) := IsUnit.unit_spec hisu
  have h1re : (1 : QuadField 2).re = 1 := rfl
  have h1im : (1 : QuadField 2).im = 0 := rfl
  have he : quadEmb₁ 2 (by norm_num) (hisu.unit : QuadField 2) = 1 + √2 := by
    rw [← NumberField.Units.coe_coe, hu_val]; simp [RingOfIntegers.coe_eq_algebraMap, h1re, h1im]
  have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < quadEmb₁ 2 (by norm_num) (hisu.unit : QuadField 2) := by linarith
  suffices H : ∀ v : (𝓞 (QuadField 2))ˣ, 1 < quadEmb₁ 2 (by norm_num) (v : QuadField 2) →
      quadEmb₁ 2 (by norm_num) (hisu.unit : QuadField 2) ≤
        quadEmb₁ 2 (by norm_num) (v : QuadField 2) from
    (congrArg Units.val (eq_fundUnitInt_of_minimal (d := 2) (by norm_num) hsf2 h1 H)).symm.trans
      hu_val
  intro v hv1
  obtain ⟨n, m, he1, _, hv1', hv2_abs⟩ := quad_unit_int_coords (by norm_num) hsf2 v hv1
  simp only [alphaReal_two, alphaConjReal_two, mul_neg, ← sub_eq_add_neg] at he1 hv1' hv2_abs
  obtain ⟨hv2_gt, hv2_lt⟩ := abs_lt.mp hv2_abs; by_contra hlt; push Not at hlt
  have hv1_lt : (n : ℝ) + m * √2 < 1 + √2 := by rw [← he1, ← he]; exact hlt
  have hsqrt2_lt2 : √2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h4sqrt2 : 4 < 4 * √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm1 : m = 1 := by
    have hge : (1 : ℤ) ≤ m :=
      Int.lt_iff_add_one_le.mp (by exact_mod_cast (by nlinarith : (0 : ℝ) < m))
    have hlt2 : m < 2 := by exact_mod_cast (by nlinarith : (m : ℝ) < 2)
    omega
  subst hm1; simp only [Int.cast_one, one_mul] at hv1' hv1_lt hv2_gt hv2_lt
  have hn1 : n = 1 := by
    have h0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
    omega
  subst hn1; simp only [Int.cast_one] at hv1_lt; exact lt_irrefl _ hv1_lt

theorem fundUnitReal_two : fundUnitReal 2 = 1 + √2 := by
  have hsf2 : Squarefree (2 : ℤ) := Int.squarefree_natCast.mpr (by decide : Nat.Prime 2).squarefree
  have h1re : (1 : QuadField 2).re = 1 := rfl
  have h1im : (1 : QuadField 2).im = 0 := rfl
  rw [← quadEmb₁_fundUnitInt (d := 2) (by norm_num) hsf2, ← NumberField.Units.coe_coe,
    fundUnitInt_two_spec]; simp [RingOfIntegers.coe_eq_algebraMap, h1re, h1im]

/-! ### Section 3: Götzky's domain `F_d = U_d ∩ T ∩ S_d` -/

/-- The translation matrix `[[1, ν], [0, 1]] ∈ SL(2, 𝓞 (ℚ(√d)))`. -/
@[expose] def matTrans {d : ℤ} [Fact (¬ IsSquare d)] (ν : 𝓞 (QuadField d)) :
    SL(2, 𝓞 (QuadField d)) := ⟨!![1, ν; 0, 1], by simp [Matrix.det_fin_two]⟩
@[simp] theorem matTrans_apply_zero_zero {d : ℤ} [Fact (¬ IsSquare d)] (ν : 𝓞 (QuadField d)) :
    matTrans ν 0 0 = 1 := rfl
@[simp] theorem matTrans_apply_zero_one {d : ℤ} [Fact (¬ IsSquare d)] (ν : 𝓞 (QuadField d)) :
    matTrans ν 0 1 = ν := rfl
@[simp] theorem matTrans_apply_one_zero {d : ℤ} [Fact (¬ IsSquare d)] (ν : 𝓞 (QuadField d)) :
    matTrans ν 1 0 = 0 := rfl
@[simp] theorem matTrans_apply_one_one {d : ℤ} [Fact (¬ IsSquare d)] (ν : 𝓞 (QuadField d)) :
    matTrans ν 1 1 = 1 := rfl
@[simp] theorem matTrans_zero {d : ℤ} [Fact (¬ IsSquare d)] :
    matTrans (0 : 𝓞 (QuadField d)) = 1 := by apply sl2_ext_fin2 <;> simp [sl_one_apply, matTrans]
@[simp] theorem matTrans_add {d : ℤ} [Fact (¬ IsSquare d)] (ν₁ ν₂ : 𝓞 (QuadField d)) :
    matTrans (ν₁ + ν₂) = matTrans ν₁ * matTrans ν₂ := by
  apply sl2_ext_fin2 <;> (rw [sl_mul_apply]; simp [matTrans, add_comm])
@[simp] theorem matTrans_inv {d : ℤ} [Fact (¬ IsSquare d)] (ν : 𝓞 (QuadField d)) :
    (matTrans ν)⁻¹ = matTrans (-ν) :=
  inv_eq_of_mul_eq_one_right (by rw [← matTrans_add, add_neg_cancel, matTrans_zero])

/-- `S₁ = [[1, 1], [0, 1]] ∈ SL(2, 𝓞 (ℚ(√d)))`. -/
def matS1 (d : ℤ) [Fact (¬ IsSquare d)] : SL(2, 𝓞 (QuadField d)) := matTrans 1
/-- `S_{α_d} = [[1, α_d], [0, 1]] ∈ SL(2, 𝓞 (ℚ(√d)))`. -/
def matSAlpha (d : ℤ) [Fact (¬ IsSquare d)] : SL(2, 𝓞 (QuadField d)) := matTrans alphaInt
/-- `T = [[0, -1], [1, 0]] ∈ SL(2, 𝓞 (ℚ(√d)))`. -/
def matT (d : ℤ) [Fact (¬ IsSquare d)] : SL(2, 𝓞 (QuadField d)) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
/-- `U_d = [[ε_d, 0], [0, ε_d⁻¹]] ∈ SL(2, 𝓞 (ℚ(√d)))`. -/
def matU {d : ℤ} [Fact (¬ IsSquare d)] (hd : 1 < d) (hsf : Squarefree d) :
    SL(2, 𝓞 (QuadField d)) :=
  ⟨!![(fundUnitInt hd hsf : 𝓞 (QuadField d)), 0;
    0, (((fundUnitInt hd hsf)⁻¹ : (𝓞 (QuadField d))ˣ) : 𝓞 (QuadField d))],
    by simp [Matrix.det_fin_two]⟩

private def slTrans (x : ℝ) : SL(2, ℝ) := ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩
@[simp] private theorem slTrans_zero : slTrans 0 = 1 := by
  apply sl2_ext_fin2 <;> simp [sl_one_apply, slTrans]
@[simp] private theorem slTrans_add (x y : ℝ) : slTrans (x + y) = slTrans x * slTrans y := by
  apply sl2_ext_fin2 <;> (rw [sl_mul_apply]; simp [slTrans, add_comm])
@[simp] private theorem slTrans_zpow (x : ℝ) (k : ℤ) : slTrans x ^ k = slTrans ((k : ℝ) * x) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, ih, ← slTrans_add]; push_cast; ring_nf
  | pred k ih =>
      have hinv : (slTrans x)⁻¹ = slTrans (-x) :=
        inv_eq_of_mul_eq_one_right (by rw [← slTrans_add, add_neg_cancel, slTrans_zero])
      rw [zpow_sub, zpow_one, ih, hinv, ← slTrans_add]; push_cast; ring_nf

private def slMatT : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
private def slDiag (a : ℝ) (ha : a ≠ 0) : SL(2, ℝ) :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

@[simp] private theorem slDiag_zpow (a : ℝ) (ha : a ≠ 0) (k : ℤ) :
    slDiag a ha ^ k = slDiag (a ^ k) (zpow_ne_zero k ha) := by
  have hmul : ∀ b c (hb : b ≠ 0) (hc : c ≠ 0),
      slDiag b hb * slDiag c hc = slDiag (b * c) (mul_ne_zero hb hc) := fun b c hb hc ↦ by
    apply sl2_ext_fin2 <;> (rw [sl_mul_apply]; simp [slDiag, mul_comm c⁻¹ b⁻¹])
  have hinv : (slDiag a ha)⁻¹ = slDiag a⁻¹ (inv_ne_zero ha) := inv_eq_of_mul_eq_one_right
    (by rw [hmul]; apply sl2_ext_fin2 <;> simp [sl_one_apply, slDiag, mul_inv_cancel₀ ha])
  induction k using Int.induction_on with
  | zero => apply sl2_ext_fin2 <;> (rw [zpow_zero]; simp [sl_one_apply, slDiag])
  | succ k ih =>
      rw [zpow_add, zpow_one, ih, hmul]; apply sl2_ext_fin2 <;> simp [slDiag, zpow_add_one₀ ha]
  | pred k ih =>
      rw [zpow_sub, zpow_one, ih, hinv, hmul]
      apply sl2_ext_fin2 <;> simp [slDiag, zpow_sub_one₀ ha]

/-- The projective translation `S_{n + m α_d}` in `Fin 2 → PSL(2, ℝ)`. -/
def pslTransInt (d n m : ℤ) : Fin 2 → PSL(2, ℝ) :=
  ![(↑(slTrans ((n : ℝ) + m * alphaReal d)) : PSL(2, ℝ)),
    (↑(slTrans ((n : ℝ) + m * alphaConjReal d)) : PSL(2, ℝ))]
/-- The projective element `S₁` in `Fin 2 → PSL(2, ℝ)`. -/
def pslS1 (d : ℤ) : Fin 2 → PSL(2, ℝ) := pslTransInt d 1 0
/-- The projective element `S_{α_d}` in `Fin 2 → PSL(2, ℝ)`. -/
def pslSAlpha (d : ℤ) : Fin 2 → PSL(2, ℝ) := pslTransInt d 0 1
/-- The projective element `T = (S, S)` in `Fin 2 → PSL(2, ℝ)`. -/
def pslT : Fin 2 → PSL(2, ℝ) := fun _ ↦ (↑slMatT : PSL(2, ℝ))
/-- The projective element `U_d` in `Fin 2 → PSL(2, ℝ)`. -/
def pslU (d : ℤ) : Fin 2 → PSL(2, ℝ) :=
  ![(↑(slDiag (fundUnitReal d) (fundUnitReal_pos d).ne') : PSL(2, ℝ)),
    (↑(slDiag (fundUnitReal d)⁻¹ (inv_ne_zero (fundUnitReal_pos d).ne')) : PSL(2, ℝ))]

private lemma pslTransInt_zero_eq (d n m : ℤ) :
    pslTransInt d n m 0 = (↑(slTrans ((n : ℝ) + m * alphaReal d)) : PSL(2, ℝ)) := rfl
private lemma pslTransInt_one_eq (d n m : ℤ) :
    pslTransInt d n m 1 = (↑(slTrans ((n : ℝ) + m * alphaConjReal d)) : PSL(2, ℝ)) := rfl
private lemma pslT_eq (i : Fin 2) : pslT i = (↑slMatT : PSL(2, ℝ)) := rfl
private lemma pslU_zero_eq (d : ℤ) :
    pslU d 0 = (↑(slDiag (fundUnitReal d) (fundUnitReal_pos d).ne') : PSL(2, ℝ)) := rfl
private lemma pslU_one_eq (d : ℤ) : pslU d 1 =
    (↑(slDiag (fundUnitReal d)⁻¹ (inv_ne_zero (fundUnitReal_pos d).ne')) : PSL(2, ℝ)) := rfl
private lemma psl_mk_mul (A B : SL(2, ℝ)) :
    (↑(A * B) : PSL(2, ℝ)) = (↑A : PSL(2, ℝ)) * (↑B : PSL(2, ℝ)) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_mul A B
private lemma psl_mk_zpow (A : SL(2, ℝ)) (k : ℤ) : (↑(A ^ k) : PSL(2, ℝ)) = (↑A : PSL(2, ℝ)) ^ k :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_zpow A k
private lemma psl_mk_one : (↑(1 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_one

theorem pslTransInt_add (d n₁ m₁ n₂ m₂ : ℤ) :
    pslTransInt d (n₁ + n₂) (m₁ + m₂) = pslTransInt d n₁ m₁ * pslTransInt d n₂ m₂ := by
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [Pi.mul_apply, pslTransInt_zero_eq, pslTransInt_zero_eq, pslTransInt_zero_eq,
      ← psl_mk_mul, ← slTrans_add]; congr 2; push_cast; ring
  · rw [Pi.mul_apply, pslTransInt_one_eq, pslTransInt_one_eq, pslTransInt_one_eq,
      ← psl_mk_mul, ← slTrans_add]; congr 2; push_cast; ring
@[simp] theorem pslTransInt_zero (d : ℤ) : pslTransInt d 0 0 = 1 := by
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [Pi.one_apply, pslTransInt_zero_eq, show ((0 : ℤ) : ℝ) + (0 : ℤ) * alphaReal d = 0 by simp,
      slTrans_zero, psl_mk_one]
  · rw [Pi.one_apply, pslTransInt_one_eq, show ((0 : ℤ) : ℝ) + (0 : ℤ) * alphaConjReal d = 0 by
      simp, slTrans_zero, psl_mk_one]
@[simp] theorem pslTransInt_inv (d n m : ℤ) : (pslTransInt d n m)⁻¹ = pslTransInt d (-n) (-m) :=
  inv_eq_of_mul_eq_one_right
    (by rw [← pslTransInt_add, add_neg_cancel, add_neg_cancel, pslTransInt_zero])
theorem pslTransInt_eq_zpow (d n m : ℤ) : pslTransInt d n m = pslS1 d ^ n * pslSAlpha d ^ m := by
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, pslS1, pslSAlpha, pslTransInt_zero_eq,
      pslTransInt_zero_eq, pslTransInt_zero_eq, ← psl_mk_zpow, ← psl_mk_zpow, ← psl_mk_mul,
      slTrans_zpow, slTrans_zpow, ← slTrans_add]; congr 2; simp
  · rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, pslS1, pslSAlpha, pslTransInt_one_eq,
      pslTransInt_one_eq, pslTransInt_one_eq, ← psl_mk_zpow, ← psl_mk_zpow, ← psl_mk_mul,
      slTrans_zpow, slTrans_zpow, ← slTrans_add]; congr 2; simp

private lemma sl_map_trans_eq {R : Type*} [CommRing R] (φ : R →+* ℝ) (x : ℝ) (ν : R)
    (h : φ ν = x) :
    Matrix.SpecialLinearGroup.map φ ⟨!![1, ν; 0, 1], by simp [Matrix.det_fin_two]⟩ = slTrans x := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  change φ ((!![1, ν; 0, 1] : Matrix (Fin 2) (Fin 2) R) i j) = slTrans x i j
  fin_cases i <;> fin_cases j <;> simp [slTrans, h]

private lemma sl_map_diag_eq {R : Type*} [CommRing R] (φ : R →+* ℝ) (u : Rˣ) (a : ℝ)
    (ha : a ≠ 0) (hu : φ (u : R) = a) :
    Matrix.SpecialLinearGroup.map φ
      ⟨!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩ = slDiag a ha := by
  have huinv : φ ((u⁻¹ : Rˣ) : R) = a⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← hu, ← map_mul, Units.mul_inv, map_one])
  apply Matrix.SpecialLinearGroup.ext; intro i j
  change φ ((!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] : Matrix (Fin 2) (Fin 2) R) i j) = slDiag a ha i j
  fin_cases i <;> fin_cases j <;> simp [slDiag, hu, huinv]

theorem pslTransInt_eq_hilbertEmbed {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) (n m : ℤ) :
    pslTransInt d n m = hilbertEmbed (quadEmbPair d hd)
      (↑(matTrans ((n : 𝓞 (QuadField d)) + (m : 𝓞 (QuadField d)) * alphaInt)) :
        PSL(2, 𝓞 (QuadField d))) := by
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [pslTransInt_zero_eq, hilbertEmbed_apply, pslMap_mk, quadEmbPair_zero]
    congr 1; exact (sl_map_trans_eq _ _ _ (by
      rw [RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap,
        quadEmb₁_int_add_alphaInt hd n m])).symm
  · rw [pslTransInt_one_eq, hilbertEmbed_apply, pslMap_mk, quadEmbPair_one]
    congr 1; exact (sl_map_trans_eq _ _ _ (by
      rw [RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap,
        quadEmb₂_int_add_alphaInt hd n m])).symm

theorem pslT_eq_hilbertEmbed {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) :
    pslT = hilbertEmbed (quadEmbPair d hd) (↑(matT d) : PSL(2, 𝓞 (QuadField d))) := by
  ext i; rw [pslT_eq, hilbertEmbed_apply, pslMap_mk]
  congr 1; apply sl2_ext_fin2 <;> (rw [sl_map_apply]; simp [slMatT, matT])

theorem pslU_eq_hilbertEmbed {d : ℤ} [Fact (¬ IsSquare d)] (hd : 1 < d) (hsf : Squarefree d) :
    pslU d = hilbertEmbed (quadEmbPair d (by omega))
      (↑(matU hd hsf) : PSL(2, 𝓞 (QuadField d))) := by
  have hd0 : (0 : ℤ) ≤ d := by omega
  have h1 := quadEmb₁_fundUnitInt hd hsf
  have hprod := abs_quadEmb₁_mul_quadEmb₂_unit hd0 (fundUnitInt hd hsf)
  have hε_pos := fundUnitReal_pos d
  rw [h1, abs_mul, abs_of_pos hε_pos] at hprod
  have h2_abs : |quadEmb₂ d hd0 (fundUnitInt hd hsf : QuadField d)| = (fundUnitReal d)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [pslU_zero_eq, hilbertEmbed_apply, pslMap_mk, quadEmbPair_zero]
    congr 1; exact (sl_map_diag_eq _ (fundUnitInt hd hsf) _ _ h1).symm
  · rw [pslU_one_eq, hilbertEmbed_apply, pslMap_mk, quadEmbPair_one]
    rcases abs_eq (inv_pos.mpr hε_pos).le |>.mp h2_abs with h2 | h2
    · congr 1; exact (sl_map_diag_eq _ (fundUnitInt hd hsf) _ _ h2).symm
    · rw [← Matrix.ProjectiveSpecialLinearGroup.mk_neg,
        show -(slDiag (fundUnitReal d)⁻¹ (inv_ne_zero hε_pos.ne')) =
          slDiag (-(fundUnitReal d)⁻¹) (neg_ne_zero.mpr (inv_ne_zero hε_pos.ne')) by
          apply sl2_ext_fin2 <;> (rw [sl_neg_apply]; simp [slDiag])]
      congr 1; exact (sl_map_diag_eq _ (fundUnitInt hd hsf) _ _ h2).symm

theorem coe_pslTransInt_smul_zero (d n m : ℤ) (z : Fin 2 → ℍ) :
    ((pslTransInt d n m • z) 0 : ℂ) = (z 0 : ℂ) + ((n : ℝ) + m * alphaReal d : ℝ) := by
  rw [pi_psl_smul_apply, pslTransInt_zero_eq, UpperHalfPlane.pslMk_smul, coe_sl2R_smul]
  simp [slTrans]
theorem coe_pslTransInt_smul_one (d n m : ℤ) (z : Fin 2 → ℍ) :
    ((pslTransInt d n m • z) 1 : ℂ) = (z 1 : ℂ) + ((n : ℝ) + m * alphaConjReal d : ℝ) := by
  rw [pi_psl_smul_apply, pslTransInt_one_eq, UpperHalfPlane.pslMk_smul, coe_sl2R_smul]
  simp [slTrans]
theorem im_pslTransInt_smul (d n m : ℤ) (z : Fin 2 → ℍ) (i : Fin 2) :
    ((pslTransInt d n m • z) i).im = (z i).im := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [← UpperHalfPlane.coe_im, coe_pslTransInt_smul_zero]; simp
  · rw [← UpperHalfPlane.coe_im, coe_pslTransInt_smul_one]; simp
theorem re_pslTransInt_smul_zero (d n m : ℤ) (z : Fin 2 → ℍ) :
    ((pslTransInt d n m • z) 0).re = (z 0).re + (n : ℝ) + m * alphaReal d := by
  rw [← UpperHalfPlane.coe_re, coe_pslTransInt_smul_zero]; simp [add_assoc]
theorem re_pslTransInt_smul_one (d n m : ℤ) (z : Fin 2 → ℍ) :
    ((pslTransInt d n m • z) 1).re = (z 1).re + (n : ℝ) + m * alphaConjReal d := by
  rw [← UpperHalfPlane.coe_re, coe_pslTransInt_smul_one]; simp [add_assoc]
@[simp] theorem pointHeight_pslTransInt_smul (d n m : ℤ) (z : Fin 2 → ℍ) :
    pointHeight (pslTransInt d n m • z) = pointHeight z := by
  rw [pointHeight, pointHeight, im_pslTransInt_smul, im_pslTransInt_smul]
@[simp] theorem imRatio_pslTransInt_smul (d n m : ℤ) (z : Fin 2 → ℍ) :
    imRatio (pslTransInt d n m • z) = imRatio z := by
  rw [imRatio, imRatio, im_pslTransInt_smul, im_pslTransInt_smul]
@[simp] theorem pslT_mul_pslT : pslT * pslT = 1 := by
  ext i; have hsq : slMatT * slMatT = -1 := by
    apply sl2_ext_fin2 <;> (rw [sl_mul_apply, sl_neg_apply, sl_one_apply]; simp [slMatT])
  change pslT i * pslT i = 1
  rw [pslT_eq, ← psl_mk_mul, hsq, Matrix.ProjectiveSpecialLinearGroup.mk_neg, psl_mk_one]
theorem pslT_inv : pslT⁻¹ = pslT := inv_eq_of_mul_eq_one_right pslT_mul_pslT
theorem pslT_ne_one : pslT ≠ 1 := by
  intro h; let z₀ : Fin 2 → ℍ := fun _ ↦ ⟨2 * Complex.I, by simp⟩
  have hcoe := congrArg (fun w : ℍ ↦ (w : ℂ)) (by rw [h, one_smul] : (pslT • z₀) 0 = z₀ 0)
  rw [pi_psl_smul_apply, pslT_eq, UpperHalfPlane.pslMk_smul, coe_sl2R_smul] at hcoe
  have him := congrArg Complex.im hcoe
  simp [slMatT, z₀, Complex.div_im, Complex.normSq] at him; norm_num at him
theorem coe_pslT_smul (z : Fin 2 → ℍ) (i : Fin 2) :
    ((pslT • z) i : ℂ) = -1 / (z i : ℂ) := by
  rw [pi_psl_smul_apply, pslT_eq, UpperHalfPlane.pslMk_smul, coe_sl2R_smul]; simp [slMatT, neg_div]
@[simp] theorem prodNormSq_pslT_smul (z : Fin 2 → ℍ) :
    prodNormSq (pslT • z) = (prodNormSq z)⁻¹ := by
  rw [prodNormSq, prodNormSq, coe_pslT_smul, coe_pslT_smul]; simp [mul_pow, inv_pow, mul_comm]

private lemma coe_slDiag_smul (a : ℝ) (_ha : a ≠ 0) (τ : ℍ) :
    ((slDiag a _ha • τ : ℍ) : ℂ) = (a : ℂ) ^ 2 * (τ : ℂ) := by
  rw [coe_sl2R_smul]; simp [slDiag, div_eq_mul_inv]; ring

theorem coe_pslU_zpow_smul_zero (d : ℤ) (k : ℤ) (z : Fin 2 → ℍ) :
    (((pslU d ^ k) • z) 0 : ℂ) = (fundUnitReal d : ℂ) ^ (2 * k) * (z 0 : ℂ) := by
  have hk : (pslU d ^ k) 0 = (↑(slDiag (fundUnitReal d ^ k)
      (zpow_ne_zero k (fundUnitReal_pos d).ne')) : PSL(2, ℝ)) := by
    change (pslU d 0) ^ k = _; rw [pslU_zero_eq, ← psl_mk_zpow, slDiag_zpow]
  rw [pi_psl_smul_apply, hk, UpperHalfPlane.pslMk_smul, coe_slDiag_smul, Complex.ofReal_zpow,
    ← zpow_natCast, ← zpow_mul, show k * ((2 : ℕ) : ℤ) = 2 * k by ring]
theorem coe_pslU_zpow_smul_one (d : ℤ) (k : ℤ) (z : Fin 2 → ℍ) :
    (((pslU d ^ k) • z) 1 : ℂ) = (fundUnitReal d : ℂ) ^ (-(2 * k)) * (z 1 : ℂ) := by
  have hk : (pslU d ^ k) 1 = (↑(slDiag ((fundUnitReal d)⁻¹ ^ k)
      (zpow_ne_zero k (inv_ne_zero (fundUnitReal_pos d).ne'))) : PSL(2, ℝ)) := by
    change (pslU d 1) ^ k = _; rw [pslU_one_eq, ← psl_mk_zpow, slDiag_zpow]
  rw [pi_psl_smul_apply, hk, UpperHalfPlane.pslMk_smul, coe_slDiag_smul, Complex.ofReal_zpow,
    Complex.ofReal_inv, inv_zpow', ← zpow_natCast, ← zpow_mul,
    show (-k) * ((2 : ℕ) : ℤ) = -(2 * k) by ring]
theorem im_pslU_zpow_smul_zero (d : ℤ) (k : ℤ) (z : Fin 2 → ℍ) :
    (((pslU d ^ k) • z) 0).im = fundUnitReal d ^ (2 * k) * (z 0).im := by
  rw [← UpperHalfPlane.coe_im, coe_pslU_zpow_smul_zero, ← Complex.ofReal_zpow,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl
theorem im_pslU_zpow_smul_one (d : ℤ) (k : ℤ) (z : Fin 2 → ℍ) :
    (((pslU d ^ k) • z) 1).im = fundUnitReal d ^ (-(2 * k)) * (z 1).im := by
  rw [← UpperHalfPlane.coe_im, coe_pslU_zpow_smul_one, ← Complex.ofReal_zpow,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl
@[simp] theorem pointHeight_pslU_zpow_smul (d : ℤ) (k : ℤ) (z : Fin 2 → ℍ) :
    pointHeight ((pslU d ^ k) • z) = pointHeight z := by
  simp only [pointHeight, im_pslU_zpow_smul_zero, im_pslU_zpow_smul_one, zpow_neg]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (zpow_ne_zero _ (fundUnitReal_pos d).ne'), one_mul]
@[simp] theorem imRatio_pslU_zpow_smul (d : ℤ) (k : ℤ) (z : Fin 2 → ℍ) :
    imRatio ((pslU d ^ k) • z) = fundUnitReal d ^ (-(4 * k)) * imRatio z := by
  simp only [imRatio, im_pslU_zpow_smul_zero, im_pslU_zpow_smul_one]
  rw [div_eq_mul_inv, div_eq_mul_inv ((z 1).im), mul_inv, mul_assoc, mul_left_comm (z 1).im,
    ← mul_assoc, ← zpow_neg, ← zpow_add₀ (fundUnitReal_pos d).ne',
    show -(2 * k) + -(2 * k) = -(4 * k) by ring]

/-- The translation subgroup `N_d = ⟨S₁, S_{α_d}⟩ ≤ Fin 2 → PSL(2, ℝ)`. -/
@[expose] def translationSubgroup (d : ℤ) : Subgroup (Fin 2 → PSL(2, ℝ)) :=
  Subgroup.closure {pslS1 d, pslSAlpha d}
theorem translationSubgroup_def (d : ℤ) :
    translationSubgroup d = Subgroup.closure {pslS1 d, pslSAlpha d} := rfl

theorem pslTransInt_mem_translationSubgroup (d n m : ℤ) :
    pslTransInt d n m ∈ translationSubgroup d := by
  rw [pslTransInt_eq_zpow]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) n)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) m)

theorem mem_translationSubgroup_iff {d : ℤ} (γ : Fin 2 → PSL(2, ℝ)) :
    γ ∈ translationSubgroup d ↔ ∃ n m : ℤ, pslTransInt d n m = γ := by
  refine ⟨fun hγ ↦ Subgroup.closure_induction (p := fun γ _ ↦ ∃ n m : ℤ, pslTransInt d n m = γ)
    (fun x hx ↦ (by simpa using hx : x = pslS1 d ∨ x = pslSAlpha d).elim
      (fun h ↦ ⟨1, 0, h.symm⟩) (fun h ↦ ⟨0, 1, h.symm⟩))
    ⟨0, 0, pslTransInt_zero d⟩ (fun _ _ _ _ ⟨n₁, m₁, h1⟩ ⟨n₂, m₂, h2⟩ ↦
      ⟨n₁ + n₂, m₁ + m₂, h1 ▸ h2 ▸ pslTransInt_add d n₁ m₁ n₂ m₂⟩)
    (fun _ _ ⟨n, m, h⟩ ↦ ⟨-n, -m, h ▸ (pslTransInt_inv d n m).symm⟩) hγ,
    fun ⟨n, m, h⟩ ↦ h ▸ pslTransInt_mem_translationSubgroup d n m⟩

theorem mem_translationSubgroup_iff_ringOfIntegers {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) (γ : Fin 2 → PSL(2, ℝ)) :
    γ ∈ translationSubgroup d ↔
      ∃ ν : 𝓞 (QuadField d),
        hilbertEmbed (quadEmbPair d (by omega)) (↑(matTrans ν) : PSL(2, 𝓞 (QuadField d))) = γ := by
  rw [mem_translationSubgroup_iff]
  refine ⟨fun ⟨n, m, h⟩ ↦ ⟨(n : 𝓞 (QuadField d)) + (m : 𝓞 (QuadField d)) * alphaInt,
      h ▸ (pslTransInt_eq_hilbertEmbed (by omega) n m).symm⟩,
    fun ⟨ν, h⟩ ↦ let ⟨⟨n, m⟩, hnm, _⟩ := mem_ringOfIntegers_iff_int_coords hsf ν
      ⟨n, m, by rw [pslTransInt_eq_hilbertEmbed (by omega) n m, ← hnm, h]⟩⟩

theorem pslTransInt_injective {d : ℤ} (hd : 0 < d) :
    Function.Injective (fun p : ℤ × ℤ ↦ pslTransInt d p.1 p.2) := by
  rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ h
  have h0 : pslTransInt d n₁ m₁ 0 = pslTransInt d n₂ m₂ 0 := congrArg (· 0) h
  have h1 : pslTransInt d n₁ m₁ 1 = pslTransInt d n₂ m₂ 1 := congrArg (· 1) h
  rw [pslTransInt_zero_eq, pslTransInt_zero_eq] at h0
  rw [pslTransInt_one_eq, pslTransInt_one_eq] at h1
  have h0' : (n₁ : ℝ) + m₁ * alphaReal d = n₂ + m₂ * alphaReal d := by
    rcases sl2R_eq_or_eq_neg_of_mk_eq h0 with hs | hs
    · exact congrArg (fun M : SL(2, ℝ) ↦ M 0 1) hs
    · have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hs
      rw [sl_neg_apply] at h00; simp [slTrans] at h00; linarith
  have h1' : (n₁ : ℝ) + m₁ * alphaConjReal d = n₂ + m₂ * alphaConjReal d := by
    rcases sl2R_eq_or_eq_neg_of_mk_eq h1 with hs | hs
    · exact congrArg (fun M : SL(2, ℝ) ↦ M 0 1) hs
    · have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) hs
      rw [sl_neg_apply] at h00; simp [slTrans] at h00; linarith
  have hdiff : ((m₁ - m₂ : ℤ) : ℝ) * √(fieldDiscrReal d) = 0 := by
    have hsub := alphaReal_sub_alphaConjReal hd.le; push_cast
    linear_combination h0' - h1' - ((m₁ : ℝ) - m₂) * hsub
  have hdisc := Real.sqrt_pos.mpr
    (lt_of_lt_of_le zero_lt_one (fieldDiscrReal_ge_one (d := d) (by omega)))
  have hm : m₁ = m₂ :=
    sub_eq_zero.mp (by exact_mod_cast (mul_eq_zero.mp hdiff).resolve_right hdisc.ne')
  have hn : n₁ = n₂ := by
    have hhm : (m₁ : ℝ) = m₂ := by exact_mod_cast hm
    exact_mod_cast (by linarith [congrArg (· * alphaReal d) hhm] : (n₁ : ℝ) = n₂)
  exact Prod.ext hn hm

theorem translationSubgroup_le_hilbertModularGroup {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) :
    translationSubgroup d ≤ hilbertModularGroup (quadEmbPair d (by omega)) := by
  intro γ hγ; obtain ⟨ν, rfl⟩ := (mem_translationSubgroup_iff_ringOfIntegers hd hsf γ).mp hγ
  exact ⟨(↑(matTrans ν) : PSL(2, 𝓞 (QuadField d))), rfl⟩
theorem pslT_mem_hilbertModularGroup {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) :
    pslT ∈ hilbertModularGroup (quadEmbPair d hd) :=
  ⟨(↑(matT d) : PSL(2, 𝓞 (QuadField d))), (pslT_eq_hilbertEmbed hd).symm⟩
theorem pslU_mem_hilbertModularGroup {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) :
    pslU d ∈ hilbertModularGroup (quadEmbPair d (by omega)) :=
  ⟨(↑(matU hd hsf) : PSL(2, 𝓞 (QuadField d))), (pslU_eq_hilbertEmbed hd hsf).symm⟩

/-- The scaling strip `U(ε) = {z ∈ ℍ² : ε⁻² ≤ y₂ / y₁ < ε²}`. -/
@[expose] def domainU (ε : ℝ) : Set (Fin 2 → ℍ) :=
  {z | ε ^ (-2 : ℤ) ≤ imRatio z ∧ imRatio z < ε ^ (2 : ℤ)}
/-- Götzky's scaling domain `U_d = {z ∈ ℍ² : ε_d⁻² ≤ y₂ / y₁ < ε_d²}`. -/
@[expose] def gotzkyU (d : ℤ) : Set (Fin 2 → ℍ) := domainU (fundUnitReal d)
/-- The inversion domain `T = {z ∈ ℍ² : |z₁ z₂| ≥ 1}`. -/
@[expose] def domainT : Set (Fin 2 → ℍ) := {z | 1 ≤ ‖(z 0 : ℂ) * (z 1 : ℂ)‖}
/-- The horocycle slice `H_{s₁, s₂} = {z ∈ ℍ² : y₁ = s₁, y₂ = s₂}`. -/
@[expose] def horocycleSlice (s₁ s₂ : ℝ) : Set (Fin 2 → ℍ) := {z | (z 0).im = s₁ ∧ (z 1).im = s₂}
@[simp, grind =] theorem mem_domainU_iff (ε : ℝ) (z : Fin 2 → ℍ) :
    z ∈ domainU ε ↔ ε ^ (-2 : ℤ) ≤ imRatio z ∧ imRatio z < ε ^ (2 : ℤ) := Iff.rfl
@[simp] theorem mem_gotzkyU_iff (d : ℤ) (z : Fin 2 → ℍ) :
    z ∈ gotzkyU d ↔
      fundUnitReal d ^ (-2 : ℤ) ≤ imRatio z ∧ imRatio z < fundUnitReal d ^ (2 : ℤ) := Iff.rfl
@[simp, grind =] theorem mem_domainT_iff (z : Fin 2 → ℍ) :
    z ∈ domainT ↔ 1 ≤ ‖(z 0 : ℂ) * (z 1 : ℂ)‖ := Iff.rfl
theorem mem_domainT_iff_prodNormSq (z : Fin 2 → ℍ) : z ∈ domainT ↔ 1 ≤ prodNormSq z :=
  abs_mul_ge_one_iff_prodNormSq_ge_one z
@[simp, grind =] theorem mem_horocycleSlice_iff (s₁ s₂ : ℝ) (z : Fin 2 → ℍ) :
    z ∈ horocycleSlice s₁ s₂ ↔ (z 0).im = s₁ ∧ (z 1).im = s₂ := Iff.rfl

/-- Minimality of `|z₁ z₂|` on the `N_d`-orbit of `z`. -/
def IsTranslationMinimal (d : ℤ) (z : Fin 2 → ℍ) : Prop :=
  ∀ n m : ℤ,
    ‖(z 0 : ℂ) * (z 1 : ℂ)‖ ≤ ‖((pslTransInt d n m • z) 0 : ℂ) * ((pslTransInt d n m • z) 1 : ℂ)‖
theorem isTranslationMinimal_iff_prodNormSq (d : ℤ) (z : Fin 2 → ℍ) :
    IsTranslationMinimal d z ↔ ∀ n m : ℤ, prodNormSq z ≤ prodNormSq (pslTransInt d n m • z) := by
  refine forall₂_congr fun n m ↦ ?_
  rw [prodNormSq, prodNormSq]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

theorem isTranslationMinimal_iff_ringOfIntegers {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (hsf : Squarefree d) (z : Fin 2 → ℍ) :
    IsTranslationMinimal d z ↔
      ∀ ν : 𝓞 (QuadField d), ‖(z 0 : ℂ) * (z 1 : ℂ)‖ ≤
        ‖((z 0 : ℂ) + quadEmb₁ d (by omega) (ν : QuadField d)) *
          ((z 1 : ℂ) + quadEmb₂ d (by omega) (ν : QuadField d))‖ := by
  refine ⟨fun hz ν ↦ ?_, fun hz n m ↦ ?_⟩
  · obtain ⟨⟨n, m⟩, hnm, -⟩ := mem_ringOfIntegers_iff_int_coords hsf ν
    have hzn := hz n m
    rw [coe_pslTransInt_smul_zero, coe_pslTransInt_smul_one] at hzn
    rw [hnm, quadEmb₁_int_add_alphaInt (by omega) n m, quadEmb₂_int_add_alphaInt (by omega) n m]
    push_cast at hzn ⊢; exact hzn
  · obtain ⟨ν, h1, h2⟩ := exists_ringOfIntegers_of_int_coords (d := d) (by omega) n m
    have hzn := hz ν; rw [h1, h2] at hzn
    rw [coe_pslTransInt_smul_zero, coe_pslTransInt_smul_one]; push_cast at hzn ⊢; exact hzn

theorem isTranslationMinimal_iff_translationSubgroup (d : ℤ) (z : Fin 2 → ℍ) :
    IsTranslationMinimal d z ↔ ∀ g ∈ translationSubgroup d, prodNormSq z ≤ prodNormSq (g • z) := by
  rw [isTranslationMinimal_iff_prodNormSq]
  exact ⟨fun hz γ hγ ↦ by obtain ⟨n, m, rfl⟩ := (mem_translationSubgroup_iff γ).mp hγ; exact hz n m,
    fun hz n m ↦ hz _ (pslTransInt_mem_translationSubgroup d n m)⟩

/-- Any choice of one `|z₁ z₂|`-minimizer per `N_d`-orbit forms an orbit-minimal fundamental
domain `S` for `N_d`. -/
@[expose] def IsOrbitMinDomain (d : ℤ) (S : Set (Fin 2 → ℍ)) : Prop :=
  (∀ z ∈ S, IsTranslationMinimal d z) ∧ ∀ z : Fin 2 → ℍ, ∃! g : translationSubgroup d, g • z ∈ S
theorem isOrbitMinDomain_def (d : ℤ) (S : Set (Fin 2 → ℍ)) :
    IsOrbitMinDomain d S ↔ (∀ z ∈ S, IsTranslationMinimal d z) ∧
      ∀ z : Fin 2 → ℍ, ∃! g : translationSubgroup d, g • z ∈ S := Iff.rfl

/-- Canonical lexicographic tie-breaking selector for minimal-norm points in an `N_d`-orbit. -/
@[expose] def IsGotzkyOrbitMin (d : ℤ) (z : Fin 2 → ℍ) : Prop :=
  ∀ n m : ℤ, prodNormSq z ≤ prodNormSq (pslTransInt d n m • z) ∧
    (prodNormSq z = prodNormSq (pslTransInt d n m • z) →
      (z 0).re < ((pslTransInt d n m • z) 0).re ∨
        ((z 0).re = ((pslTransInt d n m • z) 0).re ∧
          (z 1).re ≤ ((pslTransInt d n m • z) 1).re))
theorem isGotzkyOrbitMin_def (d : ℤ) (z : Fin 2 → ℍ) :
    IsGotzkyOrbitMin d z ↔ ∀ n m : ℤ,
      prodNormSq z ≤ prodNormSq (pslTransInt d n m • z) ∧
        (prodNormSq z = prodNormSq (pslTransInt d n m • z) →
          (z 0).re < ((pslTransInt d n m • z) 0).re ∨
            ((z 0).re = ((pslTransInt d n m • z) 0).re ∧
              (z 1).re ≤ ((pslTransInt d n m • z) 1).re)) := Iff.rfl

/-- The slice `S_{s₁, s₂}^d = H_{s₁, s₂} ∩ {z | IsGotzkyOrbitMin d z}`. -/
def gotzkySSlice (d : ℤ) (s₁ s₂ : ℝ) : Set (Fin 2 → ℍ) :=
  horocycleSlice s₁ s₂ ∩ {z | IsGotzkyOrbitMin d z}
/-- The canonical translation fundamental domain `S_d = ⋃_{s₁, s₂ > 0} S_{s₁, s₂}^d`. -/
def gotzkyS (d : ℤ) : Set (Fin 2 → ℍ) :=
  ⋃ s₁ ∈ Set.Ioi (0 : ℝ), ⋃ s₂ ∈ Set.Ioi (0 : ℝ), gotzkySSlice d s₁ s₂
/-- Götzky's domain `F_d = U_d ∩ T ∩ S_d`. -/
@[expose] def gotzkyF (d : ℤ) : Set (Fin 2 → ℍ) := gotzkyU d ∩ domainT ∩ gotzkyS d
theorem gotzkyF_def (d : ℤ) : gotzkyF d = gotzkyU d ∩ domainT ∩ gotzkyS d := rfl

theorem gotzkyS_eq_setOf_isGotzkyOrbitMin (d : ℤ) : gotzkyS d = {z | IsGotzkyOrbitMin d z} := by
  ext z; simp only [gotzkyS, gotzkySSlice, Set.mem_iUnion, Set.mem_Ioi, Set.mem_inter_iff,
    mem_horocycleSlice_iff, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨_, _, _, _, _, hz⟩ ↦ hz,
    fun hz ↦ ⟨(z 0).im, (z 0).im_pos, (z 1).im, (z 1).im_pos, ⟨rfl, rfl⟩, hz⟩⟩
theorem gotzkyS_subset_isTranslationMinimal (d : ℤ) :
    ∀ z ∈ gotzkyS d, IsTranslationMinimal d z := by
  intro z hz; rw [gotzkyS_eq_setOf_isGotzkyOrbitMin] at hz
  rw [isTranslationMinimal_iff_prodNormSq]; exact fun n m ↦ (hz n m).1

private lemma measurable_coord_coe (i : Fin 2) : Measurable (fun z : Fin 2 → ℍ ↦ (z i : ℂ)) :=
  UpperHalfPlane.measurable_coe.comp (measurable_pi_apply i)
private lemma measurable_coord_re (i : Fin 2) : Measurable (fun z : Fin 2 → ℍ ↦ (z i).re) :=
  UpperHalfPlane.continuous_re.measurable.comp (measurable_pi_apply i)
private lemma measurable_coord_im (i : Fin 2) : Measurable (fun z : Fin 2 → ℍ ↦ (z i).im) :=
  UpperHalfPlane.continuous_im.measurable.comp (measurable_pi_apply i)
private lemma measurable_imRatio : Measurable imRatio :=
  (measurable_coord_im 1).div (measurable_coord_im 0)
private lemma measurable_prodNormSq : Measurable prodNormSq :=
  (((measurable_coord_coe 0).mul (measurable_coord_coe 1)).norm).pow_const 2
private lemma measurable_pi_psl_smul (g : Fin 2 → PSL(2, ℝ)) :
    Measurable (fun z : Fin 2 → ℍ ↦ g • z) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_const_smul (g i)).comp (measurable_pi_apply i)

theorem measurableSet_gotzkyU (d : ℤ) : MeasurableSet (gotzkyU d) :=
  (measurableSet_le measurable_const measurable_imRatio).inter
    (measurableSet_lt measurable_imRatio measurable_const)
theorem measurableSet_domainT : MeasurableSet domainT :=
  measurableSet_le measurable_const (((measurable_coord_coe 0).mul (measurable_coord_coe 1)).norm)
theorem measurableSet_gotzkyS (d : ℤ) : MeasurableSet (gotzkyS d) := by
  rw [gotzkyS_eq_setOf_isGotzkyOrbitMin]
  have heq : {z : Fin 2 → ℍ | IsGotzkyOrbitMin d z} = ⋂ (n : ℤ) (m : ℤ),
      {z | prodNormSq z ≤ prodNormSq (pslTransInt d n m • z)} ∩
        ({z | prodNormSq z < prodNormSq (pslTransInt d n m • z)} ∪
          {z | (z 0).re < ((pslTransInt d n m • z) 0).re} ∪
          ({z | (z 0).re = ((pslTransInt d n m • z) 0).re} ∩
            {z | (z 1).re ≤ ((pslTransInt d n m • z) 1).re})) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_union,
      IsGotzkyOrbitMin]
    refine forall₂_congr fun n m ↦ and_congr_right fun hle ↦ ⟨fun h ↦ ?_, ?_⟩
    · rcases hle.eq_or_lt with heq' | hlt
      · exact (h heq').elim (fun h0 ↦ Or.inl (Or.inr h0)) Or.inr
      · exact Or.inl (Or.inl hlt)
    · rintro ((hlt | h0) | ⟨h0, h1⟩) heq'
      · exact absurd (heq'.symm.trans_lt hlt) (lt_irrefl _)
      · exact Or.inl h0
      · exact Or.inr ⟨h0, h1⟩
  rw [heq]; refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ ?_
  have hs := measurable_pi_psl_smul (pslTransInt d n m)
  exact (measurableSet_le measurable_prodNormSq (measurable_prodNormSq.comp hs)).inter
    (((measurableSet_lt measurable_prodNormSq (measurable_prodNormSq.comp hs)).union
      (measurableSet_lt (measurable_coord_re 0) ((measurable_coord_re 0).comp hs))).union
      ((measurableSet_eq_fun (measurable_coord_re 0) ((measurable_coord_re 0).comp hs)).inter
        (measurableSet_le (measurable_coord_re 1) ((measurable_coord_re 1).comp hs))))
theorem measurableSet_gotzkyF (d : ℤ) : MeasurableSet (gotzkyF d) :=
  ((measurableSet_gotzkyU d).inter measurableSet_domainT).inter (measurableSet_gotzkyS d)

private theorem finite_sublevel_pslTransInt {d : ℤ} (hd : 0 < d) (z : Fin 2 → ℍ) (B : ℝ) :
    {p : ℤ × ℤ | prodNormSq (pslTransInt d p.1 p.2 • z) ≤ B}.Finite := by
  by_cases hB : B < 0
  · rw [show {p : ℤ × ℤ | prodNormSq (pslTransInt d p.1 p.2 • z) ≤ B} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        not_le.mpr (lt_of_lt_of_le hB (prodNormSq_pos _).le) hp]; exact Set.finite_empty
  let R₁ := |(z 0).re| + √B / (z 1).im; let R₂ := |(z 1).re| + √B / (z 0).im
  let N : ℤ := ⌈R₁ + R₂ + (R₁ + R₂) * |alphaReal d|⌉ + 1
  refine (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).finite_toSet.subset ?_
  rintro ⟨n, m⟩ hp; have hsq : prodNormSq (pslTransInt d n m • z) ≤ B := hp
  rw [prodNormSq_eq_re_im] at hsq; simp only [im_pslTransInt_smul] at hsq
  have hn0 := sq_nonneg ((pslTransInt d n m • z) 0).re
  have hn1 := sq_nonneg ((pslTransInt d n m • z) 1).re
  have hi0 := sq_nonneg (z 0).im; have hi1 := sq_nonneg (z 1).im
  have hre0_abs : |((pslTransInt d n m • z) 0).re| ≤ √B / (z 1).im := (le_div_iff₀ (z 1).im_pos).mpr
    (Real.le_sqrt_of_sq_le (by simpa [mul_pow, sq_abs] using (by nlinarith :
      ((pslTransInt d n m • z) 0).re ^ 2 * (z 1).im ^ 2 ≤ B)))
  have hre1_abs : |((pslTransInt d n m • z) 1).re| ≤ √B / (z 0).im := (le_div_iff₀ (z 0).im_pos).mpr
    (Real.le_sqrt_of_sq_le (by simpa [mul_pow, sq_abs] using (by nlinarith :
      ((pslTransInt d n m • z) 1).re ^ 2 * (z 0).im ^ 2 ≤ B)))
  have h1' : |(n : ℝ) + m * alphaReal d| ≤ R₁ := by
    rw [show (n : ℝ) + m * alphaReal d = ((pslTransInt d n m • z) 0).re - (z 0).re by
      rw [re_pslTransInt_smul_zero]; ring]; exact (abs_sub _ _).trans (by linarith)
  have h2' : |(n : ℝ) + m * alphaConjReal d| ≤ R₂ := by
    rw [show (n : ℝ) + m * alphaConjReal d = ((pslTransInt d n m • z) 1).re - (z 1).re by
      rw [re_pslTransInt_smul_one]; ring]; exact (abs_sub _ _).trans (by linarith)
  obtain ⟨hn1, hn2, hm1, hm2⟩ := int_pair_bounded_of_alpha_le d hd R₁ R₂ n m h1' h2'
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hn1, hn2⟩, Finset.mem_Icc.mpr ⟨hm1, hm2⟩⟩)

theorem existsUnique_mem_gotzkyS_orbit {d : ℤ} (hd : 0 < d) (z : Fin 2 → ℍ) :
    ∃! g : translationSubgroup d, g • z ∈ gotzkyS d := by
  classical
  have hex : ∃ g : translationSubgroup d, g • z ∈ gotzkyS d := by
    have hfinS := finite_sublevel_pslTransInt hd z (prodNormSq z)
    obtain ⟨pm, hpm_mem, hpm_min⟩ := Finset.exists_min_image hfinS.toFinset
      (fun p ↦ prodNormSq (pslTransInt d p.1 p.2 • z))
      ⟨(0, 0), hfinS.mem_toFinset.mpr (by simp)⟩
    let M := hfinS.toFinset.filter fun p ↦
      prodNormSq (pslTransInt d p.1 p.2 • z) = prodNormSq (pslTransInt d pm.1 pm.2 • z)
    obtain ⟨p0, hp0_mem, hp0_min⟩ := Finset.exists_min_image M
      (fun p ↦ ((pslTransInt d p.1 p.2 • z) 0).re) ⟨pm, Finset.mem_filter.mpr ⟨hpm_mem, rfl⟩⟩
    let M₁ := M.filter fun p ↦
      ((pslTransInt d p.1 p.2 • z) 0).re = ((pslTransInt d p0.1 p0.2 • z) 0).re
    obtain ⟨pStar, hpStar_mem, hpStar_min⟩ := Finset.exists_min_image M₁
      (fun p ↦ ((pslTransInt d p.1 p.2 • z) 1).re) ⟨p0, Finset.mem_filter.mpr ⟨hp0_mem, rfl⟩⟩
    obtain ⟨hpStar_M, hpStar_r0⟩ := Finset.mem_filter.mp hpStar_mem
    obtain ⟨hpStar_fin, hpStar_eqN⟩ := Finset.mem_filter.mp hpStar_M
    have hpStar_le_z := hfinS.mem_toFinset.mp hpStar_fin
    have hg : pslTransInt d pStar.1 pStar.2 • z ∈ gotzkyS d := by
      rw [gotzkyS_eq_setOf_isGotzkyOrbitMin]; intro a b
      have hshift : pslTransInt d a b • (pslTransInt d pStar.1 pStar.2 • z) =
          pslTransInt d (a + pStar.1) (b + pStar.2) • z := by rw [← mul_smul, ← pslTransInt_add]
      by_cases hmem : (a + pStar.1, b + pStar.2) ∈ hfinS.toFinset
      · have hle : prodNormSq (pslTransInt d pStar.1 pStar.2 • z) ≤
            prodNormSq (pslTransInt d a b • (pslTransInt d pStar.1 pStar.2 • z)) := by
          rw [hshift, hpStar_eqN]; exact hpm_min (a + pStar.1, b + pStar.2) hmem
        refine ⟨hle, fun heq ↦ ?_⟩
        have hM : (a + pStar.1, b + pStar.2) ∈ M :=
          Finset.mem_filter.mpr ⟨hmem, by rw [← hshift, ← heq, hpStar_eqN]⟩
        have hr0_le : ((pslTransInt d pStar.1 pStar.2 • z) 0).re ≤
            ((pslTransInt d a b • (pslTransInt d pStar.1 pStar.2 • z)) 0).re := by
          rw [hshift, hpStar_r0]; exact hp0_min (a + pStar.1, b + pStar.2) hM
        rcases hr0_le.eq_or_lt with hr0_eq | hr0_lt
        · right; refine ⟨hr0_eq, ?_⟩; rw [hshift]
          exact hpStar_min (a + pStar.1, b + pStar.2)
            (Finset.mem_filter.mpr ⟨hM, by rw [← hshift, ← hr0_eq, hpStar_r0]⟩)
        · exact Or.inl hr0_lt
      · have hlt : prodNormSq (pslTransInt d pStar.1 pStar.2 • z) <
            prodNormSq (pslTransInt d a b • (pslTransInt d pStar.1 pStar.2 • z)) := by
          rw [hshift]; refine lt_of_le_of_lt hpStar_le_z ?_
          by_contra hle'; push Not at hle'; exact hmem (hfinS.mem_toFinset.mpr hle')
        exact ⟨hlt.le, fun heq ↦ absurd (heq.symm.trans_lt hlt) (lt_irrefl _)⟩
    exact ⟨⟨pslTransInt d pStar.1 pStar.2, pslTransInt_mem_translationSubgroup d pStar.1 pStar.2⟩,
      hg⟩
  obtain ⟨g₀, hg₀⟩ := hex; refine ⟨g₀, hg₀, fun g₁ hg₁ ↦ ?_⟩
  obtain ⟨n₁, m₁, hn1⟩ := (mem_translationSubgroup_iff (g₁ : Fin 2 → PSL(2, ℝ))).mp g₁.2
  obtain ⟨n₀, m₀, hn0⟩ := (mem_translationSubgroup_iff (g₀ : Fin 2 → PSL(2, ℝ))).mp g₀.2
  have hsh : ∀ (a b c e : ℤ) (g g' : translationSubgroup d),
      pslTransInt d a b = (g : Fin 2 → PSL(2, ℝ)) → pslTransInt d c e = (g' : Fin 2 → PSL(2, ℝ)) →
      pslTransInt d (c - a) (e - b) • (g • z) = g' • z := fun a b c e g g' ha hc ↦ by
    change pslTransInt d (c - a) (e - b) • ((g : Fin 2 → PSL(2, ℝ)) • z) =
      (g' : Fin 2 → PSL(2, ℝ)) • z
    rw [← ha, ← hc, ← mul_smul, ← pslTransInt_add, sub_add_cancel, sub_add_cancel]
  have hshift10 := hsh n₁ m₁ n₀ m₀ g₁ g₀ hn1 hn0
  have h1 := (by simpa [gotzkyS_eq_setOf_isGotzkyOrbitMin] using hg₁ :
    IsGotzkyOrbitMin d (g₁ • z)) (n₀ - n₁) (m₀ - m₁)
  have h0 := (by simpa [gotzkyS_eq_setOf_isGotzkyOrbitMin] using hg₀ :
    IsGotzkyOrbitMin d (g₀ • z)) (n₁ - n₀) (m₁ - m₀)
  rw [hshift10] at h1; rw [hsh n₀ m₀ n₁ m₁ g₀ g₁ hn0 hn1] at h0
  have hN_eq := le_antisymm h1.1 h0.1; have hc1 := h1.2 hN_eq; have hc0 := h0.2 hN_eq.symm
  have hr0_eq : ((g₁ • z) 0).re = ((g₀ • z) 0).re := hc1.elim
    (fun hlt1 ↦ hc0.elim (fun hlt0 ↦ by linarith) fun ⟨heq0, _⟩ ↦ by linarith) fun ⟨heq1, _⟩ ↦ heq1
  have hr1_eq : ((g₁ • z) 1).re = ((g₀ • z) 1).re := hc1.elim
    (fun hlt1 ↦ absurd (hr0_eq ▸ hlt1) (lt_irrefl _)) fun ⟨_, hle1⟩ ↦ hc0.elim
      (fun hlt0 ↦ absurd (hr0_eq ▸ hlt0) (lt_irrefl _)) fun ⟨_, hle0⟩ ↦ le_antisymm hle1 hle0
  have hr0' : ((n₀ - n₁ : ℤ) : ℝ) + ((m₀ - m₁ : ℤ) : ℝ) * alphaReal d = 0 := by
    have h := congrArg (fun w : Fin 2 → ℍ ↦ (w 0).re) hshift10
    rw [re_pslTransInt_smul_zero, hr0_eq] at h; push_cast at h ⊢; linarith
  have hr1' : ((n₀ - n₁ : ℤ) : ℝ) + ((m₀ - m₁ : ℤ) : ℝ) * alphaConjReal d = 0 := by
    have h := congrArg (fun w : Fin 2 → ℍ ↦ (w 1).re) hshift10
    rw [re_pslTransInt_smul_one, hr1_eq] at h; push_cast at h ⊢; linarith
  have hdiff : ((m₀ - m₁ : ℤ) : ℝ) * √(fieldDiscrReal d) = 0 := by
    linear_combination hr0' - hr1' - ((m₀ - m₁ : ℤ) : ℝ) * alphaReal_sub_alphaConjReal hd.le
  have hdisc := Real.sqrt_pos.mpr
    (lt_of_lt_of_le zero_lt_one (fieldDiscrReal_ge_one (d := d) (by omega)))
  have hm : m₁ = m₀ :=
    (sub_eq_zero.mp (by exact_mod_cast (mul_eq_zero.mp hdiff).resolve_right hdisc.ne')).symm
  have hn : n₁ = n₀ :=
    (sub_eq_zero.mp (by exact_mod_cast (by simpa [hm] using hr0' : ((n₀ - n₁ : ℤ) : ℝ) = 0))).symm
  exact Subtype.ext (by rw [← hn1, ← hn0, hn, hm])

theorem isOrbitMinDomain_gotzkyS {d : ℤ} (hd : 0 < d) : IsOrbitMinDomain d (gotzkyS d) :=
  ⟨gotzkyS_subset_isTranslationMinimal d, existsUnique_mem_gotzkyS_orbit hd⟩
theorem isFundamentalDomain_gotzkyS {d : ℤ} (hd : 0 < d) :
    IsFundamentalDomain (translationSubgroup d) (gotzkyS d) volume :=
  IsFundamentalDomain.mk' (measurableSet_gotzkyS d).nullMeasurableSet
    (existsUnique_mem_gotzkyS_orbit hd)

private lemma zpow_strip_iff {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (k : ℤ) :
    (ε ^ (-2 : ℤ) ≤ ε ^ (-(4 * k)) * r ∧ ε ^ (-(4 * k)) * r < ε ^ (2 : ℤ)) ↔
      (-2 : ℝ) * Real.log ε ≤ -(4 * (k : ℝ)) * Real.log ε + Real.log r ∧
        -(4 * (k : ℝ)) * Real.log ε + Real.log r < 2 * Real.log ε := by
  rw [← mul_one (ε ^ (-2 : ℤ)), ← mul_one (ε ^ (2 : ℤ)), rpow_int_mul_eq_exp hε one_pos (-2),
    rpow_int_mul_eq_exp hε hr (-(4 * k)), rpow_int_mul_eq_exp hε one_pos 2, Real.log_one,
    add_zero, Real.exp_le_exp, Real.exp_lt_exp]
  push_cast; simp only [add_zero]

theorem isFundamentalDomain_gotzkyU {d : ℤ} (hd : 1 < d) (hsf : Squarefree d) :
    IsFundamentalDomain (Subgroup.zpowers (pslU d)) (gotzkyU d) volume := by
  refine IsFundamentalDomain.mk' (measurableSet_gotzkyU d).nullMeasurableSet fun z ↦ ?_
  let ε := fundUnitReal d; have hε := one_lt_fundUnitReal hd hsf
  have hε_pos := lt_trans zero_lt_one hε; have hL := Real.log_pos hε
  let r := imRatio z; have hr := imRatio_pos z; let k : ℤ := ⌊(Real.log r / Real.log ε + 2) / 4⌋
  have hfk : (k : ℝ) ≤ (Real.log r / Real.log ε + 2) / 4 := Int.floor_le _
  have hfk' : (Real.log r / Real.log ε + 2) / 4 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlog_ge : (-2 : ℝ) * Real.log ε ≤ -(4 * (k : ℝ)) * Real.log ε + Real.log r := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 4 * (k : ℝ) ≤ Real.log r / Real.log ε + 2)
      hL.le
    rw [add_mul, div_mul_cancel₀ _ hL.ne'] at h1; linarith
  have hlog_lt : -(4 * (k : ℝ)) * Real.log ε + Real.log r < 2 * Real.log ε := by
    have h1 := mul_lt_mul_of_pos_right
      (by linarith : Real.log r / Real.log ε + 2 < 4 * ((k : ℝ) + 1)) hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne'] at h1; linarith
  refine ⟨⟨pslU d ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, by
    change ((pslU d ^ k) • z) ∈ gotzkyU d; rw [mem_gotzkyU_iff, imRatio_pslU_zpow_smul]
    exact (zpow_strip_iff hε_pos hr k).mpr ⟨hlog_ge, hlog_lt⟩, fun ⟨g, hg⟩ hgz ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hgz' := (zpow_strip_iff hε_pos hr k').mp
    (by simpa [ε, r, mem_gotzkyU_iff, imRatio_pslU_zpow_smul] using hgz)
  have hk_eq : k' = k := by
    have h1 : -1 < k - k' := by exact_mod_cast (by nlinarith : -1 < (k : ℝ) - k')
    have h2 : k - k' < 1 := by exact_mod_cast (by nlinarith : (k : ℝ) - k' < 1)
    omega
  subst hk_eq; rfl

private theorem pslT_zpow_eq_one_or_self (k : ℤ) : pslT ^ k = 1 ∨ pslT ^ k = pslT := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [← two_mul, zpow_mul, zpow_two, pslT_mul_pslT, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_two, pslT_mul_pslT, one_zpow, one_mul, zpow_one]

private theorem volume_sphere_uhp (r : ℝ) : (volume : Measure ℍ) {τ : ℍ | ‖(τ : ℂ)‖ = r} = 0 := by
  rw [show {τ : ℍ | ‖(τ : ℂ)‖ = r} = UpperHalfPlane.coe ⁻¹' Metric.sphere (0 : ℂ) r by
    ext; simp, UpperHalfPlane.volume_def]
  refine MeasureTheory.withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.comap_apply UpperHalfPlane.coe UpperHalfPlane.coe_injective
    (fun s hs ↦ UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs) _
    (Metric.isClosed_sphere.measurableSet.preimage UpperHalfPlane.continuous_coe.measurable)]
  exact le_antisymm ((measure_mono (Set.image_preimage_subset _ _)).trans
    (Measure.addHaar_sphere (volume : Measure ℂ) 0 r).le) bot_le

private theorem volume_prodNormSq_eq_one :
    (volume : Measure (Fin 2 → ℍ)) {z : Fin 2 → ℍ | ‖(z 0 : ℂ) * (z 1 : ℂ)‖ = 1} = 0 := by
  let e : (Fin 2 → ℍ) ≃ᵐ ℍ × ℍ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℍ)
  let S : Set (ℍ × ℍ) := {p : ℍ × ℍ | ‖(p.1 : ℂ) * (p.2 : ℂ)‖ = 1}
  have hS_meas : MeasurableSet S := measurableSet_eq_fun ((UpperHalfPlane.measurable_coe.comp
    measurable_fst).mul (UpperHalfPlane.measurable_coe.comp measurable_snd)).norm measurable_const
  rw [← (by ext z; simp [e, S] : e ⁻¹' S = {z : Fin 2 → ℍ | ‖(z 0 : ℂ) * (z 1 : ℂ)‖ = 1}),
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℍ)).measure_preimage
      hS_meas.nullMeasurableSet]
  change (volume.prod volume) S = 0; rw [Measure.prod_apply hS_meas]
  have hfiber : ∀ τ₀ : ℍ, (volume : Measure ℍ) (Prod.mk τ₀ ⁻¹' S) = 0 := fun τ₀ ↦ by
    rw [show Prod.mk τ₀ ⁻¹' S = {τ₁ : ℍ | ‖(τ₁ : ℂ)‖ = ‖(τ₀ : ℂ)‖⁻¹} by
      ext τ₁; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, norm_mul]; rw [mul_comm]
      exact mul_eq_one_iff_eq_inv₀ (norm_ne_zero_iff.mpr τ₀.ne_zero)]
    exact volume_sphere_uhp _
  simp [hfiber]

theorem isFundamentalDomain_domainT :
    IsFundamentalDomain (Subgroup.zpowers pslT) domainT volume := by
  refine IsFundamentalDomain.mk'' measurableSet_domainT.nullMeasurableSet
    (Filter.Eventually.of_forall fun z ↦ ?_) ?_
    fun g ↦ (measurePreserving_pi_psl (g : Fin 2 → PSL(2, ℝ))).quasiMeasurePreserving
  · by_cases h : 1 ≤ ‖(z 0 : ℂ) * (z 1 : ℂ)‖
    · exact ⟨1, by simpa [one_smul] using h⟩
    · refine ⟨⟨pslT, Subgroup.mem_zpowers pslT⟩, ?_⟩
      change (pslT • z) ∈ domainT; rw [mem_domainT_iff_prodNormSq, prodNormSq_pslT_smul]
      exact (one_le_inv₀ (prodNormSq_pos z)).mpr (by simpa [prodNormSq] using (sq_lt_sq'
        (by linarith [norm_nonneg ((z 0 : ℂ) * (z 1 : ℂ))]) (lt_of_not_ge h)).le)
  · rintro ⟨g, hg⟩ hne; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hgp := (pslT_zpow_eq_one_or_self k).resolve_left fun h1 ↦ hne (Subtype.ext h1)
    change AEDisjoint volume ((pslT ^ k) • domainT) domainT; rw [hgp]
    refine measure_mono_null ?_ volume_prodNormSq_eq_one; rintro z ⟨hz1, hz2⟩
    have hz1' := Set.mem_smul_set_iff_inv_smul_mem.mp hz1
    rw [pslT_inv, mem_domainT_iff_prodNormSq, prodNormSq_pslT_smul,
      one_le_inv₀ (prodNormSq_pos z)] at hz1'
    have hsq := le_antisymm hz1' ((mem_domainT_iff_prodNormSq z).mp hz2)
    rw [prodNormSq, sq_eq_one_iff] at hsq
    exact hsq.resolve_right (by linarith [norm_nonneg ((z 0 : ℂ) * (z 1 : ℂ))])

end Papers.arxiv_2403_00469
