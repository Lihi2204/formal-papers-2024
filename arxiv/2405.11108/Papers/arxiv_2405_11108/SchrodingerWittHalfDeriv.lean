module

public import Papers.arxiv_2405_11108.SchrodingerWittDefs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# $\frac{1}{2}$-Derivations of Deformative Schrödinger-Witt Algebras $\mathcal{W}(a, b, s)$

Formalizes the classification of $\frac{1}{2}$-derivations of `SchrodingerWitt a b s`
(`main.tex:480-651`):

1. **Pullback to $\mathcal{W}(a, b)$**: `projWittAB` and `restrictWittAB`, showing that any
   homogeneous $\frac{1}{2}$-derivation of `SchrodingerWitt a b sHalf` of even degree `2 * j`
   restricts on `subalgebraHom a b sHalf` to a homogeneous $\frac{1}{2}$-derivation of
   `WittAB a b` of degree `j`.
2. **Case $b \neq -1$**:
   - Lemma `12even` (`homogeneous_even_halfDeriv_ne_neg_one`, `main.tex:499-540`).
   - Lemma `lemm10` (`homogeneous_odd_halfDeriv_ne_neg_one`, `main.tex:544-641`).
   - Corollaries (`main.tex:491-492`): `halfDeriv_trivial_of_ne_neg_one_half`,
     `halfDeriv_trivial_of_ne_neg_one` (arbitrary `s`),
     `eq_zero_of_isTransposedPoissonMul_of_ne_neg_one`, and
     `not_isTransposedPoissonAlgebra_of_ne_neg_one`.
3. **Case $b = -1$**:
   - Even and odd homogeneous classifications (`homogeneous_even_halfDeriv_neg_one`,
     `homogeneous_odd_halfDeriv_neg_one`).
   - Theorem `main2` (`halfDeriv_neg_one_half`, `halfDeriv_neg_one`, `main.tex:643-651`), and
     the characterization `exists_commMul_of_isHalfDerivation` showing every
     $\frac{1}{2}$-derivation of `SchrodingerWitt a (-1) s` is left multiplication in
     `SchrodingerWitt.commMul`.

## Main declarations

- `Papers.arxiv_2405_11108.projWittAB`, `Papers.arxiv_2405_11108.restrictWittAB`,
  `Papers.arxiv_2405_11108.isHomogeneousDeltaDerivation_restrictWittAB`.
- `Papers.arxiv_2405_11108.homogeneous_even_halfDeriv_ne_neg_one`,
  `Papers.arxiv_2405_11108.homogeneous_odd_halfDeriv_ne_neg_one`.
- `Papers.arxiv_2405_11108.halfDeriv_trivial_of_ne_neg_one_half`,
  `Papers.arxiv_2405_11108.halfDeriv_trivial_of_ne_neg_one`,
  `Papers.arxiv_2405_11108.eq_zero_of_isTransposedPoissonMul_of_ne_neg_one`,
  `Papers.arxiv_2405_11108.not_isTransposedPoissonAlgebra_of_ne_neg_one`.
- `Papers.arxiv_2405_11108.homogeneous_even_halfDeriv_neg_one`,
  `Papers.arxiv_2405_11108.homogeneous_odd_halfDeriv_neg_one`,
  `Papers.arxiv_2405_11108.halfDeriv_neg_one_half`,
  `Papers.arxiv_2405_11108.halfDeriv_neg_one`,
  `Papers.arxiv_2405_11108.exists_commMul_of_isHalfDerivation`,
  `Papers.arxiv_2405_11108.isHalfDerivation_iff_exists_commMul`.

## Source correspondence

From `main.tex`:
- Lemma `\label{12even}` (`main.tex:499-540`): `homogeneous_even_halfDeriv_ne_neg_one`.
- Lemma `\label{lemm10}` (`main.tex:544-641`): `homogeneous_odd_halfDeriv_ne_neg_one`.
- No nontrivial $\frac{1}{2}$-derivations for $b \neq -1$ (`main.tex:491-492`):
  `halfDeriv_trivial_of_ne_neg_one_half`, `halfDeriv_trivial_of_ne_neg_one`,
  `not_isTransposedPoissonAlgebra_of_ne_neg_one`.
- Theorem `\label{main2}` (`main.tex:643-651`): `halfDeriv_neg_one_half`, `halfDeriv_neg_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11108

open scoped DirectSum

section PullbackAndGradingHelpers

/-- Canonical linear projection `SchrodingerWitt a b s →ₗ[ℂ] WittAB a b` forgetting `yVal`. -/
@[expose] noncomputable def projWittAB {a b : ℂ}
    {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}} :
    SchrodingerWitt a b s →ₗ[ℂ] WittAB a b where
  toFun x := ⟨x.lVal, x.iVal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `projWittAB`. -/
theorem projWittAB_apply {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (x : SchrodingerWitt a b s) : projWittAB x = ⟨x.lVal, x.iVal⟩ := rfl

@[simp]
theorem projWittAB_lVal {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (x : SchrodingerWitt a b s) : (projWittAB x).lVal = x.lVal := rfl

@[simp]
theorem projWittAB_iVal {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (x : SchrodingerWitt a b s) : (projWittAB x).iVal = x.iVal := rfl

@[simp]
theorem projWittAB_L {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}} (m : ℤ) :
    projWittAB (SchrodingerWitt.L a b s m) = WittAB.L a b m := rfl

@[simp]
theorem projWittAB_I {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}} (m : ℤ) :
    projWittAB (SchrodingerWitt.I a b s m) = WittAB.I a b m := rfl

@[simp]
theorem projWittAB_Y {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}} (m : ℤ) :
    projWittAB (SchrodingerWitt.Y a b s m) = 0 := rfl

@[simp]
theorem projWittAB_subalgebraHom {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (x : WittAB a b) :
    projWittAB (SchrodingerWitt.subalgebraHom a b s x) = x := by
  cases x; rfl

/-- Restriction `projWittAB ∘ ψ ∘ subalgebraHom` of a linear endomorphism of `SchrodingerWitt a b s`
to `WittAB a b`. -/
@[expose] noncomputable def restrictWittAB {a b : ℂ}
    {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (ψ : SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s) :
    WittAB a b →ₗ[ℂ] WittAB a b :=
  projWittAB.comp (ψ.comp (SchrodingerWitt.subalgebraHom a b s).toLinearMap)

/-- Definitional unfolding of `restrictWittAB`. -/
theorem restrictWittAB_apply {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (ψ : SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s) (x : WittAB a b) :
    restrictWittAB ψ x = projWittAB (ψ (SchrodingerWitt.subalgebraHom a b s x)) := rfl

private lemma subalgebraHom_yVal {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (x : WittAB a b) : (SchrodingerWitt.subalgebraHom a b s x).yVal = 0 := rfl

private lemma subalgebraHom_mem_halfGrading {a b : ℂ} {d : ℤ} {x : WittAB a b}
    (hx : x ∈ WittAB.grading a b d) :
    SchrodingerWitt.subalgebraHom a b sHalf x ∈ SchrodingerWitt.halfGrading a b (2 * d) := by
  rw [WittAB.mem_grading_iff] at hx
  rw [SchrodingerWitt.mem_halfGrading_iff]
  intro k
  refine ⟨fun hk ↦ ?_, fun _ ↦ by simp [subalgebraHom_yVal]⟩
  exact hx k (fun h ↦ hk (by omega))

private lemma eq_of_mem_halfGrading_even {a b : ℂ} {m : ℤ} {x : SchrodingerWitt a b sHalf}
    (hx : x ∈ SchrodingerWitt.halfGrading a b (2 * m)) :
    x = x.lVal.coeff m • SchrodingerWitt.L a b sHalf m +
      x.iVal.coeff m • SchrodingerWitt.I a b sHalf m := by
  rw [SchrodingerWitt.mem_halfGrading_iff] at hx
  refine SchrodingerWitt.ext ?_ ?_ ?_ <;> apply AddMonoidAlgebra.coeff_inj.mp <;> ext k
  · by_cases hk : k = m
    · subst hk; simp
    · have hl := ((hx k).1 (by omega)).1
      simp [Ne.symm hk, hl]
  · by_cases hk : k = m
    · subst hk; simp
    · have hi := ((hx k).1 (by omega)).2
      simp [Ne.symm hk, hi]
  · have hy := (hx k).2 (by omega)
    simp [hy]

private lemma eq_of_mem_halfGrading_odd {a b : ℂ} {m : ℤ} {x : SchrodingerWitt a b sHalf}
    (hx : x ∈ SchrodingerWitt.halfGrading a b (2 * m + 1)) :
    x = x.yVal.coeff m • SchrodingerWitt.Y a b sHalf m := by
  rw [SchrodingerWitt.mem_halfGrading_iff] at hx
  refine SchrodingerWitt.ext ?_ ?_ ?_ <;> apply AddMonoidAlgebra.coeff_inj.mp <;> ext k
  · have hl := ((hx k).1 (by omega)).1
    simp [hl]
  · have hi := ((hx k).1 (by omega)).2
    simp [hi]
  · by_cases hk : k = m
    · subst hk; simp
    · have hy := (hx k).2 (by omega)
      simp [Ne.symm hk, hy]

/-- Any homogeneous `1/2`-derivation `ψ` of `SchrodingerWitt a b sHalf` of even degree `2 * j`
restricts via `restrictWittAB ψ` to a homogeneous `1/2`-derivation of `WittAB a b` of degree
`j`, and preserves the embedded subalgebra `subalgebraHom a b sHalf`. -/
theorem isHomogeneousDeltaDerivation_restrictWittAB {a b : ℂ} {j : ℤ}
    {ψ : SchrodingerWitt a b sHalf →ₗ[ℂ] SchrodingerWitt a b sHalf}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (SchrodingerWitt.halfGrading a b)
      ((2 : ℂ)⁻¹) (2 * j) ψ) :
    LieAlgebra.IsHomogeneousDeltaDerivation (WittAB.grading a b) ((2 : ℂ)⁻¹) j
        (restrictWittAB ψ) ∧
      ∀ x : WittAB a b,
        ψ (SchrodingerWitt.subalgebraHom a b sHalf x) =
          SchrodingerWitt.subalgebraHom a b sHalf (restrictWittAB ψ x) := by
  have hy0 : ∀ x : WittAB a b, (ψ (SchrodingerWitt.subalgebraHom a b sHalf x)).yVal = 0 := by
    let yMap : WittAB a b →ₗ[ℂ] AddMonoidAlgebra ℂ ℤ :=
      { toFun := fun x ↦ (ψ (SchrodingerWitt.subalgebraHom a b sHalf x)).yVal
        map_add' := fun u v ↦ by simp only [map_add, SchrodingerWitt.add_yVal]
        map_smul' := fun r u ↦ by
          simp only [map_smul, SchrodingerWitt.smul_yVal, RingHom.id_apply] }
    have hzero : yMap = 0 := by
      refine WittAB.linearMap_ext a b (fun m ↦ ?_) (fun m ↦ ?_)
      · change (ψ (SchrodingerWitt.L a b sHalf m)).yVal = 0
        have hm : ψ (SchrodingerWitt.L a b sHalf m) ∈
            SchrodingerWitt.halfGrading a b (2 * (j + m)) := by
          rw [show 2 * (j + m) = 2 * j + 2 * m by omega]
          exact hψ.map_mem (SchrodingerWitt.L_mem_halfGrading a b m)
        rw [eq_of_mem_halfGrading_even hm]
        simp
      · change (ψ (SchrodingerWitt.I a b sHalf m)).yVal = 0
        have hm : ψ (SchrodingerWitt.I a b sHalf m) ∈
            SchrodingerWitt.halfGrading a b (2 * (j + m)) := by
          rw [show 2 * (j + m) = 2 * j + 2 * m by omega]
          exact hψ.map_mem (SchrodingerWitt.I_mem_halfGrading a b m)
        rw [eq_of_mem_halfGrading_even hm]
        simp
    intro x
    exact DFunLike.congr_fun hzero x
  have hsub : ∀ x : WittAB a b,
      ψ (SchrodingerWitt.subalgebraHom a b sHalf x) =
        SchrodingerWitt.subalgebraHom a b sHalf (restrictWittAB ψ x) := fun x ↦ by
    apply SchrodingerWitt.ext
    · rfl
    · rfl
    · exact hy0 x
  refine ⟨⟨?_, ?_⟩, hsub⟩
  · change IsHalfDerivation (restrictWittAB ψ)
    rw [isHalfDerivation_iff two_ne_zero]
    intro x y
    have hhalf := (isHalfDerivation_iff two_ne_zero).mp hψ.1
    calc
      (2 : ℂ) • restrictWittAB ψ ⁅x, y⁆
          = projWittAB ((2 : ℂ) • ψ ⁅SchrodingerWitt.subalgebraHom a b sHalf x,
              SchrodingerWitt.subalgebraHom a b sHalf y⁆) := by
            rw [restrictWittAB_apply, LieHom.map_lie, map_smul]
      _ = projWittAB (⁅ψ (SchrodingerWitt.subalgebraHom a b sHalf x),
              SchrodingerWitt.subalgebraHom a b sHalf y⁆ +
            ⁅SchrodingerWitt.subalgebraHom a b sHalf x,
              ψ (SchrodingerWitt.subalgebraHom a b sHalf y)⁆) := by
            rw [hhalf]
      _ = projWittAB (SchrodingerWitt.subalgebraHom a b sHalf
              (⁅restrictWittAB ψ x, y⁆ + ⁅x, restrictWittAB ψ y⁆)) := by
            rw [hsub x, hsub y, ← LieHom.map_lie, ← LieHom.map_lie, ← map_add]
      _ = ⁅restrictWittAB ψ x, y⁆ + ⁅x, restrictWittAB ψ y⁆ :=
            projWittAB_subalgebraHom _
  · intro d x hx
    rw [WittAB.mem_grading_iff]
    intro k hk
    have hmem : ψ (SchrodingerWitt.subalgebraHom a b sHalf x) ∈
        SchrodingerWitt.halfGrading a b (2 * j + 2 * d) :=
      hψ.map_mem (subalgebraHom_mem_halfGrading hx)
    rw [SchrodingerWitt.mem_halfGrading_iff] at hmem
    exact (hmem k).1 (by omega)

end PullbackAndGradingHelpers

section EvenAndOddHelpers

private lemma even_y_diff_eq_zero {j : ℤ} {B : ℤ → ℂ}
    (hB : ∀ m n : ℤ, ((n : ℂ) - m - j) * B m + ((n : ℂ) - m + j) * B n = 0)
    (m : ℤ) : B m = 0 := by
  by_cases hj : j = 0
  · subst hj
    have h01 := hB 0 1
    have h02 := hB 0 2
    have h12 := hB 1 2
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero, add_zero] at h01 h02 h12
    have hB0 : B 0 = 0 := by
      have h4 : (4 : ℂ) * B 0 = 0 := by linear_combination 2 * h01 + h02 - 2 * h12
      exact (mul_eq_zero.mp h4).resolve_left (by norm_num : (4 : ℂ) ≠ 0)
    by_cases hm : m = 0
    · rw [hm, hB0]
    · have hm0 := hB 0 m
      simp only [Int.cast_zero, sub_zero, add_zero, hB0, mul_zero, zero_add] at hm0
      exact (mul_eq_zero.mp hm0).resolve_left (Int.cast_ne_zero.mpr hm)
  · have h0 := hB (-j) 0
    simp only [Int.cast_zero, Int.cast_neg, sub_neg_eq_add, zero_add] at h0
    have h2j : (2 * (j : ℂ)) * B 0 = 0 := by linear_combination h0
    have hB0 : B 0 = 0 :=
      (mul_eq_zero.mp h2j).resolve_left (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))
    have hne : ∀ k : ℤ, k ≠ -j → B k = 0 := fun k hk ↦ by
      have hk0 := hB k 0
      rw [hB0, mul_zero, add_zero, Int.cast_zero, zero_sub] at hk0
      have hkj : -((k : ℂ) + j) ≠ 0 := by
        intro hc
        apply hk
        exact Int.cast_injective
          (show (k : ℂ) = ((-j : ℤ) : ℂ) by rw [Int.cast_neg]; linear_combination -hc)
      exact (mul_eq_zero.mp (by linear_combination hk0 : -((k : ℂ) + j) * B k = 0)).resolve_left hkj
    by_cases hm : m = -j
    · subst hm
      have hjm := hB j (-j)
      have hjne : j ≠ -j := by omega
      rw [hne j hjne, mul_zero, zero_add] at hjm
      simp only [Int.cast_neg, sub_add_cancel] at hjm
      have hnj : -(j : ℂ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hj)
      exact (mul_eq_zero.mp (by linear_combination hjm : -(j : ℂ) * B (-j) = 0)).resolve_left hnj
    · exact hne m hm

private lemma even_y_coeff_rel {a b : ℂ} {j : ℤ}
    {ψ : SchrodingerWitt a b sHalf →ₗ[ℂ] SchrodingerWitt a b sHalf}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (SchrodingerWitt.halfGrading a b)
      ((2 : ℂ)⁻¹) (2 * j) ψ)
    {α : ℂ}
    (hI : ∀ k : ℤ, ψ (SchrodingerWitt.I a b sHalf k) = α • SchrodingerWitt.I a b sHalf (k + j))
    (m : ℤ) : (ψ (SchrodingerWitt.Y a b sHalf m)).yVal.coeff (m + j) = α := by
  let A : ℤ → ℂ := fun k ↦ (ψ (SchrodingerWitt.Y a b sHalf k)).yVal.coeff (k + j)
  have hY : ∀ k : ℤ,
      ψ (SchrodingerWitt.Y a b sHalf k) = A k • SchrodingerWitt.Y a b sHalf (k + j) :=
    fun k ↦ by
      have hk : ψ (SchrodingerWitt.Y a b sHalf k) ∈
          SchrodingerWitt.halfGrading a b (2 * (k + j) + 1) := by
        rw [show 2 * (k + j) + 1 = 2 * j + (2 * k + 1) by omega]
        exact hψ.map_mem (SchrodingerWitt.Y_mem_halfGrading a b k)
      exact eq_of_mem_halfGrading_odd hk
  have hhalf := (isHalfDerivation_iff two_ne_zero).mp hψ.1
  have hrel : ∀ p q : ℤ,
      ((q : ℂ) - p - j) * (A p - α) + ((q : ℂ) - p + j) * (A q - α) = 0 := fun p q ↦ by
    have h := congrArg (fun x : SchrodingerWitt a b sHalf ↦ x.iVal.coeff (p + q + j + 1))
      (hhalf (SchrodingerWitt.Y a b sHalf p) (SchrodingerWitt.Y a b sHalf q))
    rw [SchrodingerWitt.lie_Y_Y, twoShift_sHalf, map_smul, hI, hY p, hY q, smul_lie, lie_smul,
      SchrodingerWitt.lie_Y_Y, SchrodingerWitt.lie_Y_Y, twoShift_sHalf] at h
    have he1 : p + q + 1 + j = p + q + j + 1 := by omega
    have he2 : p + j + q + 1 = p + q + j + 1 := by omega
    have he3 : p + (q + j) + 1 = p + q + j + 1 := by omega
    simp only [he1, he2, he3, SchrodingerWitt.add_iVal, SchrodingerWitt.smul_iVal,
      SchrodingerWitt.I_iVal, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_single, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Int.cast_add] at h
    linear_combination -h
  exact sub_eq_zero.mp (even_y_diff_eq_zero hrel m)

private lemma isHalfDerivation_conj {L L' : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing L'] [LieAlgebra ℂ L'] (e : L ≃ₗ⁅ℂ⁆ L')
    {φ : L →ₗ[ℂ] L} (hφ : IsHalfDerivation φ) :
    IsHalfDerivation
      (e.toLinearEquiv.toLinearMap.comp (φ.comp e.symm.toLinearEquiv.toLinearMap)) := by
  rw [isHalfDerivation_iff two_ne_zero] at hφ ⊢
  intro x y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv]
  have he : e ((2 : ℂ) • φ ⁅e.symm x, e.symm y⁆) =
      e (⁅φ (e.symm x), e.symm y⁆ + ⁅e.symm x, φ (e.symm y)⁆) :=
    congrArg e (hφ (e.symm x) (e.symm y))
  rw [map_smul, map_add, e.map_lie, e.map_lie, e.apply_symm_apply, e.apply_symm_apply] at he
  rw [e.symm.map_lie]
  exact he

end EvenAndOddHelpers

section NeNegOne

/-- **Lemma `12even`** (`main.tex:499-540`): for `b ≠ -1`, any homogeneous `1/2`-derivation of
`SchrodingerWitt a b sHalf` of even degree `2 * j` vanishes if `j ≠ 0` and is a scalar multiple of
`LinearMap.id` if `j = 0`. -/
theorem homogeneous_even_halfDeriv_ne_neg_one {a b : ℂ} (hb : b ≠ -1) {j : ℤ}
    {ψ : SchrodingerWitt a b sHalf →ₗ[ℂ] SchrodingerWitt a b sHalf}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (SchrodingerWitt.halfGrading a b)
      ((2 : ℂ)⁻¹) (2 * j) ψ) :
    (j ≠ 0 → ψ = 0) ∧ (j = 0 → ∃ c : ℂ, ψ = c • LinearMap.id) := by
  obtain ⟨hres, hsub⟩ := isHomogeneousDeltaDerivation_restrictWittAB hψ
  have hwitt := WittAB.homogeneous_halfDeriv_ne_neg_one hb hres
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hres0 := hwitt.1 hj
    have hL : ∀ m : ℤ, ψ (SchrodingerWitt.L a b sHalf m) = 0 := fun m ↦ by
      rw [← SchrodingerWitt.subalgebraHom_L, hsub, hres0, LinearMap.zero_apply, map_zero]
    have hI : ∀ m : ℤ, ψ (SchrodingerWitt.I a b sHalf m) = 0 := fun m ↦ by
      rw [← SchrodingerWitt.subalgebraHom_I, hsub, hres0, LinearMap.zero_apply, map_zero]
    have hY : ∀ m : ℤ, ψ (SchrodingerWitt.Y a b sHalf m) = 0 := fun m ↦ by
      have hm : ψ (SchrodingerWitt.Y a b sHalf m) ∈
          SchrodingerWitt.halfGrading a b (2 * (m + j) + 1) := by
        rw [show 2 * (m + j) + 1 = 2 * j + (2 * m + 1) by omega]
        exact hψ.map_mem (SchrodingerWitt.Y_mem_halfGrading a b m)
      have hc := even_y_coeff_rel hψ (α := 0) (fun k ↦ by rw [hI k, zero_smul]) m
      rw [eq_of_mem_halfGrading_odd hm, hc, zero_smul]
    exact SchrodingerWitt.linearMap_ext a b sHalf hL hI (fun m ↦ by rw [hY m]; rfl)
  · subst hj
    obtain ⟨c, hc⟩ := hwitt.2 rfl
    have hL : ∀ m : ℤ, ψ (SchrodingerWitt.L a b sHalf m) = c • SchrodingerWitt.L a b sHalf m :=
      fun m ↦ by
        rw [← SchrodingerWitt.subalgebraHom_L, hsub, hc, LinearMap.smul_apply,
          LinearMap.id_apply, map_smul, SchrodingerWitt.subalgebraHom_L]
    have hI : ∀ m : ℤ, ψ (SchrodingerWitt.I a b sHalf m) = c • SchrodingerWitt.I a b sHalf m :=
      fun m ↦ by
        rw [← SchrodingerWitt.subalgebraHom_I, hsub, hc, LinearMap.smul_apply,
          LinearMap.id_apply, map_smul, SchrodingerWitt.subalgebraHom_I]
    have hY : ∀ m : ℤ, ψ (SchrodingerWitt.Y a b sHalf m) = c • SchrodingerWitt.Y a b sHalf m :=
      fun m ↦ by
        have hm : ψ (SchrodingerWitt.Y a b sHalf m) ∈
            SchrodingerWitt.halfGrading a b (2 * (m + 0) + 1) := by
          rw [show 2 * (m + 0) + 1 = 2 * 0 + (2 * m + 1) by omega]
          exact hψ.map_mem (SchrodingerWitt.Y_mem_halfGrading a b m)
        have hcY := even_y_coeff_rel hψ (α := c) (fun k ↦ by rw [hI k, add_zero]) m
        rw [eq_of_mem_halfGrading_odd hm, hcY, add_zero]
    exact ⟨c, SchrodingerWitt.linearMap_ext a b sHalf hL hI hY⟩

private lemma exists_mem_avoiding_three (p q : ℤ) :
    ∃ n ∈ ({0, 1, 2} : Finset ℤ), n ≠ p ∧ n ≠ q := by
  by_contra h
  push Not at h
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  omega

/-- **Lemma `lemm10`** (`main.tex:544-641`): for `b ≠ -1`, any homogeneous `1/2`-derivation of
`SchrodingerWitt a b sHalf` of odd degree `2 * j + 1` vanishes identically. -/
theorem homogeneous_odd_halfDeriv_ne_neg_one {a b : ℂ} (hb : b ≠ -1) {j : ℤ}
    {ψ : SchrodingerWitt a b sHalf →ₗ[ℂ] SchrodingerWitt a b sHalf}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (SchrodingerWitt.halfGrading a b)
      ((2 : ℂ)⁻¹) (2 * j + 1) ψ) :
    ψ = 0 := by
  let α : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.L a b sHalf m)).yVal.coeff (m + j)
  let β : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.I a b sHalf m)).yVal.coeff (m + j)
  let γ : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.Y a b sHalf m)).lVal.coeff (m + j + 1)
  let μ : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.Y a b sHalf m)).iVal.coeff (m + j + 1)
  have hL_eq : ∀ m : ℤ,
      ψ (SchrodingerWitt.L a b sHalf m) = α m • SchrodingerWitt.Y a b sHalf (m + j) := fun m ↦ by
    have hm : ψ (SchrodingerWitt.L a b sHalf m) ∈
        SchrodingerWitt.halfGrading a b (2 * (m + j) + 1) := by
      rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]
      exact hψ.map_mem (SchrodingerWitt.L_mem_halfGrading a b m)
    exact eq_of_mem_halfGrading_odd hm
  have hI_eq : ∀ m : ℤ,
      ψ (SchrodingerWitt.I a b sHalf m) = β m • SchrodingerWitt.Y a b sHalf (m + j) := fun m ↦ by
    have hm : ψ (SchrodingerWitt.I a b sHalf m) ∈
        SchrodingerWitt.halfGrading a b (2 * (m + j) + 1) := by
      rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]
      exact hψ.map_mem (SchrodingerWitt.I_mem_halfGrading a b m)
    exact eq_of_mem_halfGrading_odd hm
  have hY_eq : ∀ m : ℤ,
      ψ (SchrodingerWitt.Y a b sHalf m) =
        γ m • SchrodingerWitt.L a b sHalf (m + j + 1) +
          μ m • SchrodingerWitt.I a b sHalf (m + j + 1) := fun m ↦ by
    have hm : ψ (SchrodingerWitt.Y a b sHalf m) ∈
        SchrodingerWitt.halfGrading a b (2 * (m + j + 1)) := by
      rw [show 2 * (m + j + 1) = (2 * j + 1) + (2 * m + 1) by omega]
      exact hψ.map_mem (SchrodingerWitt.Y_mem_halfGrading a b m)
    exact eq_of_mem_halfGrading_even hm
  let φ : ℤ → (SchrodingerWitt a b sHalf →ₗ[ℂ] SchrodingerWitt a b sHalf) := fun n ↦
    ψ.comp (LieAlgebra.ad ℂ (SchrodingerWitt a b sHalf) (SchrodingerWitt.Y a b sHalf n)) -
      (LieAlgebra.ad ℂ (SchrodingerWitt a b sHalf) (SchrodingerWitt.Y a b sHalf n)).comp ψ
  have hφ_hom : ∀ n : ℤ,
      LieAlgebra.IsHomogeneousDeltaDerivation (SchrodingerWitt.halfGrading a b)
        ((2 : ℂ)⁻¹) (2 * (j + n + 1)) (φ n) := fun n ↦ by
    refine ⟨IsHalfDerivation.comm_ad two_ne_zero hψ.1 (SchrodingerWitt.Y a b sHalf n), ?_⟩
    intro d x hx
    simp only [φ, LinearMap.sub_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
    have hYx : ⁅SchrodingerWitt.Y a b sHalf n, x⁆ ∈
        SchrodingerWitt.halfGrading a b ((2 * n + 1) + d) := by
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem
        (SchrodingerWitt.Y_mem_halfGrading a b n) hx
    have h1 : ψ ⁅SchrodingerWitt.Y a b sHalf n, x⁆ ∈
        SchrodingerWitt.halfGrading a b (2 * (j + n + 1) + d) := by
      rw [show 2 * (j + n + 1) + d = (2 * j + 1) + ((2 * n + 1) + d) by omega]
      exact hψ.map_mem hYx
    have h2 : ⁅SchrodingerWitt.Y a b sHalf n, ψ x⁆ ∈
        SchrodingerWitt.halfGrading a b (2 * (j + n + 1) + d) := by
      rw [show 2 * (j + n + 1) + d = (2 * n + 1) + ((2 * j + 1) + d) by omega]
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem
        (SchrodingerWitt.Y_mem_halfGrading a b n) (hψ.map_mem hx)
    exact (SchrodingerWitt.halfGrading a b (2 * (j + n + 1) + d)).sub_mem h1 h2
  have hφ_scal : ∀ n : ℤ, ∃ c : ℂ, φ n = c • LinearMap.id ∧ (j + n + 1 ≠ 0 → c = 0) :=
    fun n ↦ by
      have hev := homogeneous_even_halfDeriv_ne_neg_one hb (hφ_hom n)
      by_cases h0 : j + n + 1 = 0
      · obtain ⟨c, hc⟩ := hev.2 h0
        exact ⟨c, hc, fun hne ↦ absurd h0 hne⟩
      · exact ⟨0, by rw [hev.1 h0, zero_smul], fun _ ↦ rfl⟩
  have hβ0 : ∀ m : ℤ, β m = 0 := fun m ↦ by
    obtain ⟨n, _, hn1, hn2⟩ := exists_mem_avoiding_three (-1 - j) (m + j)
    obtain ⟨c, hc, hcn0⟩ := hφ_scal n
    have hc0 : c = 0 := hcn0 (by omega)
    have hev := congrArg (fun x : SchrodingerWitt a b sHalf ↦ x.iVal.coeff (n + (m + j) + 1))
      (DFunLike.congr_fun hc (SchrodingerWitt.I a b sHalf m))
    simp only [φ, LinearMap.sub_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
      SchrodingerWitt.lie_Y_I, map_zero, zero_sub, hI_eq m, lie_smul,
      SchrodingerWitt.lie_Y_Y, twoShift_sHalf, hc0, zero_smul, LinearMap.zero_apply] at hev
    simp only [SchrodingerWitt.neg_iVal, SchrodingerWitt.smul_iVal, SchrodingerWitt.I_iVal,
      AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
      SchrodingerWitt.zero_iVal, AddMonoidAlgebra.coeff_zero, Finsupp.coe_neg, Finsupp.coe_smul,
      Finsupp.coe_zero, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, Int.cast_add] at hev
    have hne : ((m : ℂ) + j - n) ≠ 0 := fun hc' ↦ hn2 (by
      have hsub : ((m : ℂ) + j) = (n : ℂ) := by linear_combination hc'
      have hsub' : ((m + j : ℤ) : ℂ) = (n : ℂ) := by rw [Int.cast_add]; exact hsub
      exact (Int.cast_injective hsub').symm)
    have hmul0 : ((m : ℂ) + j - n) * β m = 0 := by linear_combination -hev
    exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hI0 : ∀ m : ℤ, ψ (SchrodingerWitt.I a b sHalf m) = 0 := fun m ↦ by
    rw [hI_eq m, hβ0 m, zero_smul]
  have hφ0 : ∀ n : ℤ, φ n = 0 := fun n ↦ by
    obtain ⟨c, hc, _⟩ := hφ_scal n
    have hev := congrArg (fun x : SchrodingerWitt a b sHalf ↦ x.iVal.coeff 0)
      (DFunLike.congr_fun hc (SchrodingerWitt.I a b sHalf 0))
    simp only [φ, LinearMap.sub_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
      SchrodingerWitt.lie_Y_I, map_zero, hI0, sub_self,
      SchrodingerWitt.zero_iVal, AddMonoidAlgebra.coeff_zero, LinearMap.smul_apply,
      LinearMap.id_apply, SchrodingerWitt.smul_iVal, SchrodingerWitt.I_iVal,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.coe_zero,
      Finsupp.coe_smul, Pi.zero_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hev
    rw [hc, ← hev, zero_smul]
  have hL_rel : ∀ m n : ℤ,
      (2 * (n : ℂ) + (b - 1) * m + a + 1) * γ (m + n) = 0 ∧
      (2 * (n : ℂ) + (b - 1) * m + a + 1) * μ (m + n) = 2 * ((n : ℂ) - m - j) * α m := by
    intro m n
    have h := DFunLike.congr_fun (hφ0 n) (SchrodingerWitt.L a b sHalf m)
    simp only [φ, LinearMap.sub_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
      SchrodingerWitt.lie_Y_L, map_neg, map_smul, hY_eq (n + m), hL_eq m,
      SchrodingerWitt.lie_Y_Y, twoShift_sHalf, LinearMap.zero_apply] at h
    have hs12 : (sHalf : ℂ) = (2 : ℂ)⁻¹ := rfl
    have he2 : n + (m + j) + 1 = m + n + j + 1 := by omega
    have he3 : n + m = m + n := by omega
    have hLcoeff := congrArg (fun x : SchrodingerWitt a b sHalf ↦ x.lVal.coeff (m + n + j + 1)) h
    have hIcoeff := congrArg (fun x : SchrodingerWitt a b sHalf ↦ x.iVal.coeff (m + n + j + 1)) h
    simp only [hs12, he3, SchrodingerWitt.sub_lVal, SchrodingerWitt.neg_lVal,
      SchrodingerWitt.smul_lVal, SchrodingerWitt.add_lVal, SchrodingerWitt.L_lVal,
      SchrodingerWitt.I_lVal, SchrodingerWitt.zero_lVal, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.coe_sub,
      Finsupp.coe_neg, Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_zero, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero] at hLcoeff
    simp only [hs12, he2, he3, SchrodingerWitt.sub_iVal, SchrodingerWitt.neg_iVal,
      SchrodingerWitt.smul_iVal, SchrodingerWitt.add_iVal, SchrodingerWitt.L_iVal,
      SchrodingerWitt.I_iVal, SchrodingerWitt.zero_iVal, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.coe_sub,
      Finsupp.coe_neg, Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_zero, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, mul_zero, zero_add, Int.cast_add] at hIcoeff
    refine ⟨?_, ?_⟩
    · linear_combination -2 * hLcoeff
    · linear_combination -2 * hIcoeff
  have hγ_mk : ∀ m k : ℤ, (2 * (k : ℂ) + (b - 3) * m + a + 1) * γ k = 0 := fun m k ↦ by
    have h := (hL_rel m (k - m)).1
    rw [show m + (k - m) = k by omega, Int.cast_sub] at h
    linear_combination h
  have hγ0 : ∀ k : ℤ, γ k = 0 := fun k ↦ by
    by_cases hb3 : b = 3
    · by_cases ha : 2 * (k : ℂ) + a + 1 = 0
      · have hγ_ne : ∀ n : ℤ, n ≠ k → γ n = 0 := fun n hnk ↦ by
          have hn := hγ_mk 0 n
          rw [Int.cast_zero, mul_zero, add_zero] at hn
          have hnz : 2 * (n : ℂ) + a + 1 ≠ 0 := by
            intro hc
            apply hnk
            have h2nk : (2 : ℂ) * ((n : ℂ) - k) = 0 := by linear_combination hc - ha
            have hnkC : (n : ℂ) = (k : ℂ) :=
              sub_eq_zero.mp ((mul_eq_zero.mp h2nk).resolve_left two_ne_zero)
            exact Int.cast_injective hnkC
          exact (mul_eq_zero.mp hn).resolve_left hnz
        obtain ⟨n, _, hnk, hnj⟩ := exists_mem_avoiding_three k (-j - 1)
        have hhalf := (isHalfDerivation_iff two_ne_zero).mp hψ.1
          (SchrodingerWitt.Y a b sHalf n) (SchrodingerWitt.Y a b sHalf k)
        rw [SchrodingerWitt.lie_Y_Y, map_smul, hI0, hY_eq n, hY_eq k, hγ_ne n hnk,
          zero_smul, zero_add, lie_add, smul_lie, lie_smul, lie_smul,
          SchrodingerWitt.lie_I_Y, SchrodingerWitt.lie_Y_I, SchrodingerWitt.lie_Y_L] at hhalf
        simp only [smul_zero, zero_add, add_zero] at hhalf
        have hc := congrArg (fun x : SchrodingerWitt a b sHalf ↦ x.yVal.coeff (n + k + j + 1))
          hhalf.symm
        have hs12 : (sHalf : ℂ) = (2 : ℂ)⁻¹ := rfl
        have heq : n + (k + j + 1) = n + k + j + 1 := by omega
        simp only [hs12, heq, SchrodingerWitt.smul_yVal, SchrodingerWitt.neg_yVal,
          SchrodingerWitt.Y_yVal, SchrodingerWitt.zero_yVal, AddMonoidAlgebra.coeff_smul,
          AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
          Finsupp.coe_smul, Finsupp.coe_neg, Finsupp.coe_zero, Pi.smul_apply, Pi.neg_apply,
          Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Int.cast_add,
          Int.cast_one] at hc
        have hmul1 : ((n : ℂ) + j + 1) * γ k = 0 := by
          have ha' : a = -1 - 2 * (k : ℂ) := by linear_combination ha
          rw [hb3, ha'] at hc
          linear_combination -hc
        have hnz : (n : ℂ) + j + 1 ≠ 0 := fun hc' ↦ hnj (by
          have hsub : (n : ℂ) = (-j - 1 : ℤ) := by
            rw [Int.cast_sub, Int.cast_neg, Int.cast_one]; linear_combination hc'
          exact Int.cast_injective hsub)
        exact (mul_eq_zero.mp hmul1).resolve_left hnz
      · have h0 := hγ_mk 0 k
        rw [Int.cast_zero, mul_zero, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha
    · have h0 := hγ_mk 0 k
      have h1 := hγ_mk 1 k
      rw [Int.cast_zero, mul_zero, add_zero] at h0
      rw [Int.cast_one, mul_one] at h1
      have hdiff : (b - 3) * γ k = 0 := by linear_combination h1 - h0
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hb3)
  have hμ_mk : ∀ m k : ℤ,
      (2 * (k : ℂ) + (b - 3) * m + a + 1) * μ k = 2 * ((k : ℂ) - 2 * m - j) * α m :=
    fun m k ↦ by
      have h := (hL_rel m (k - m)).2
      rw [show m + (k - m) = k by omega, Int.cast_sub] at h
      linear_combination h
  have hpoly : ∀ m k : ℤ,
      (2 * (k : ℂ) + a + 1) * ((k : ℂ) - 2 * m - j) * α m =
        (2 * (k : ℂ) + (b - 3) * m + a + 1) * ((k : ℂ) - j) * α 0 := fun m k ↦ by
    have hm := hμ_mk m k
    have h0 := hμ_mk 0 k
    simp only [Int.cast_zero, mul_zero, add_zero, sub_zero] at h0
    have h2 : (2 : ℂ) * ((2 * (k : ℂ) + a + 1) * ((k : ℂ) - 2 * m - j) * α m -
        (2 * (k : ℂ) + (b - 3) * m + a + 1) * ((k : ℂ) - j) * α 0) = 0 := by
      linear_combination -(2 * (k : ℂ) + a + 1) * hm +
        (2 * (k : ℂ) + (b - 3) * m + a + 1) * h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hα_const : ∀ m : ℤ, α m = α 0 := fun m ↦ by
    have p0 := hpoly m 0
    have p1 := hpoly m 1
    have p2 := hpoly m 2
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat] at p0 p1 p2
    have h4 : (4 : ℂ) * (α m - α 0) = 0 := by linear_combination p2 - 2 * p1 + p0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))
  have hα0 : α 0 = 0 := by
    have p0 := hpoly 1 0
    have p1 := hpoly 1 1
    rw [hα_const 1] at p0 p1
    simp only [Int.cast_zero, Int.cast_one] at p0 p1
    have hsub : (b + 1) * α 0 = 0 := by linear_combination p0 - p1
    have hb1 : b + 1 ≠ 0 := fun hc ↦ hb (eq_neg_of_add_eq_zero_left hc)
    exact (mul_eq_zero.mp hsub).resolve_left hb1
  have hα_all : ∀ m : ℤ, α m = 0 := fun m ↦ by rw [hα_const m, hα0]
  have hμ0 : ∀ k : ℤ, μ k = 0 := fun k ↦ by
    have hmk' : ∀ m u : ℤ, (2 * (u : ℂ) + (b - 3) * m + a + 1) * μ u = 0 := fun m u ↦ by
      rw [hμ_mk m u, hα_all m, mul_zero]
    by_cases hb3 : b = 3
    · by_cases ha : 2 * (k : ℂ) + a + 1 = 0
      · have hμ_ne : ∀ u : ℤ, u ≠ k → μ u = 0 := fun u huk ↦ by
          have hu := hmk' 0 u
          rw [Int.cast_zero, mul_zero, add_zero] at hu
          have hnz : 2 * (u : ℂ) + a + 1 ≠ 0 := by
            intro hc
            apply huk
            have h2uk : (2 : ℂ) * ((u : ℂ) - k) = 0 := by linear_combination hc - ha
            have hukC : (u : ℂ) = (k : ℂ) :=
              sub_eq_zero.mp ((mul_eq_zero.mp h2uk).resolve_left two_ne_zero)
            exact Int.cast_injective hukC
          exact (mul_eq_zero.mp hu).resolve_left hnz
        have hm_ex : ∃ m ∈ ({1, 2} : Finset ℤ), (k : ℂ) + j + 1 + 3 * (m : ℂ) + a ≠ 0 := by
          by_contra hc
          push Not at hc
          have hc1 := hc 1 (by simp)
          have hc2 := hc 2 (by simp)
          have h3 : (3 : ℂ) = 0 := by
            simp only [Int.cast_one, Int.cast_ofNat] at hc1 hc2
            linear_combination hc2 - hc1
          norm_num at h3
        obtain ⟨m, hm_mem, hmnz⟩ := hm_ex
        have hmkk : m + k ≠ k := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
          rcases hm_mem with rfl | rfl <;> omega
        have hhalf := (isHalfDerivation_iff two_ne_zero).mp hψ.1
          (SchrodingerWitt.L a b sHalf m) (SchrodingerWitt.Y a b sHalf k)
        rw [SchrodingerWitt.lie_L_Y, map_smul, hY_eq (m + k), hγ0 (m + k), hμ_ne (m + k) hmkk,
          zero_smul, zero_smul, zero_add, smul_zero, hL_eq m, hα_all m, zero_smul, zero_lie,
          zero_add, hY_eq k, hγ0 k, zero_smul, zero_add, lie_smul,
          SchrodingerWitt.lie_L_I] at hhalf
        have hci := congrArg (fun x : SchrodingerWitt a b sHalf ↦ x.iVal.coeff (m + k + j + 1))
          hhalf.symm
        have heq : m + (k + j + 1) = m + k + j + 1 := by omega
        simp only [heq, SchrodingerWitt.smul_iVal, SchrodingerWitt.I_iVal,
          SchrodingerWitt.zero_iVal, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
          AddMonoidAlgebra.coeff_zero, Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply,
          Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Int.cast_add,
          Int.cast_one] at hci
        rw [hb3] at hci
        have hmul0 : ((k : ℂ) + j + 1 + 3 * m + a) * μ k = 0 := by linear_combination hci
        exact (mul_eq_zero.mp hmul0).resolve_left hmnz
      · have h0 := hmk' 0 k
        rw [Int.cast_zero, mul_zero, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left ha
    · have h0 := hmk' 0 k
      have h1 := hmk' 1 k
      rw [Int.cast_zero, mul_zero, add_zero] at h0
      rw [Int.cast_one, mul_one] at h1
      have hdiff : (b - 3) * μ k = 0 := by linear_combination h1 - h0
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hb3)
  refine SchrodingerWitt.linearMap_ext a b sHalf
    (fun m ↦ by rw [hL_eq m, hα_all m, zero_smul]; rfl)
    hI0
    (fun m ↦ by rw [hY_eq m, hγ0 m, hμ0 m, zero_smul, zero_smul, add_zero]; rfl)

/-- For `b ≠ -1`, every `1/2`-derivation of `SchrodingerWitt a b sHalf` is trivial
(`main.tex:491-492`). -/
theorem halfDeriv_trivial_of_ne_neg_one_half {a b : ℂ} (hb : b ≠ -1)
    {φ : SchrodingerWitt a b sHalf →ₗ[ℂ] SchrodingerWitt a b sHalf}
    (hφ : IsHalfDerivation φ) : IsTrivialHalfDerivation φ := by
  have hp0 := (homogeneous_even_halfDeriv_ne_neg_one hb (j := 0)
    (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
      (SchrodingerWitt.halfGrading a b) hφ 0)).2 rfl
  obtain ⟨c, hc⟩ := hp0
  have hgp0 : ∀ d : ℤ, d ≠ 0 →
      LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a b) φ d = 0 := fun d hd ↦ by
    rcases Int.emod_two_eq_zero_or_one d with h2 | h2
    · have hj : d = 2 * (d / 2) := by omega
      have hne : d / 2 ≠ 0 := by omega
      rw [hj]
      exact (homogeneous_even_halfDeriv_ne_neg_one hb
        (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
          (SchrodingerWitt.halfGrading a b) hφ (2 * (d / 2)))).1 hne
    · have hj : d = 2 * (d / 2) + 1 := by omega
      rw [hj]
      exact homogeneous_odd_halfDeriv_ne_neg_one hb
        (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
          (SchrodingerWitt.halfGrading a b) hφ (2 * (d / 2) + 1))
  have hact : ∀ (m : ℤ) (x : SchrodingerWitt a b sHalf),
      x ∈ SchrodingerWitt.halfGrading a b m → φ x = c • x := fun m x hx ↦ by
    classical
    conv_lhs => rw [← DirectSum.sum_support_decompose (SchrodingerWitt.halfGrading a b) (φ x)]
    have hterm : ∀ k : ℤ, k ≠ m →
        (DirectSum.decompose (SchrodingerWitt.halfGrading a b) (φ x) k :
          SchrodingerWitt a b sHalf) = 0 := fun k hk ↦ by
      have hmem := LieAlgebra.gradeProj_of_mem (SchrodingerWitt.halfGrading a b) φ (k - m) hx
      rw [sub_add_cancel, hgp0 (k - m) (sub_ne_zero.mpr hk), LinearMap.zero_apply] at hmem
      exact hmem.symm
    have h0 : (DirectSum.decompose (SchrodingerWitt.halfGrading a b) (φ x) m :
        SchrodingerWitt a b sHalf) = c • x := by
      have hmem := LieAlgebra.gradeProj_of_mem (SchrodingerWitt.halfGrading a b) φ 0 hx
      rw [zero_add, hc] at hmem
      exact hmem.symm
    by_cases hm : m ∈ (DirectSum.decompose (SchrodingerWitt.halfGrading a b) (φ x)).support
    · rw [Finset.sum_eq_single m (fun k _ hk ↦ hterm k hk) (fun h ↦ absurd hm h), h0]
    · have hm0 : (DirectSum.decompose (SchrodingerWitt.halfGrading a b) (φ x) m :
          SchrodingerWitt a b sHalf) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hm]; rfl
      rw [Finset.sum_eq_zero (fun k hk ↦ hterm k (fun heq ↦ hm (heq ▸ hk))), ← h0, hm0]
  exact ⟨c, SchrodingerWitt.linearMap_ext a b sHalf
    (fun m ↦ hact (2 * m) _ (SchrodingerWitt.L_mem_halfGrading a b m))
    (fun m ↦ hact (2 * m) _ (SchrodingerWitt.I_mem_halfGrading a b m))
    (fun m ↦ hact (2 * m + 1) _ (SchrodingerWitt.Y_mem_halfGrading a b m))⟩

private lemma halfDeriv_trivial_of_ne_neg_one_zero {a b : ℂ} (hb : b ≠ -1)
    {φ : SchrodingerWitt (a + 1) b sZero →ₗ[ℂ] SchrodingerWitt (a + 1) b sZero}
    (hφ : IsHalfDerivation φ) : IsTrivialHalfDerivation φ := by
  let e := SchrodingerWitt.equivHalf a b
  let φ' : SchrodingerWitt a b sHalf →ₗ[ℂ] SchrodingerWitt a b sHalf :=
    e.toLinearEquiv.toLinearMap.comp (φ.comp e.symm.toLinearEquiv.toLinearMap)
  obtain ⟨c, hc⟩ := halfDeriv_trivial_of_ne_neg_one_half hb (isHalfDerivation_conj e hφ)
  refine ⟨c, LinearMap.ext fun x ↦ e.toLinearEquiv.injective ?_⟩
  have hcx := LinearMap.congr_fun hc (e x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv,
    e.symm_apply_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcx
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  exact hcx

/-- For `b ≠ -1` and arbitrary `s ∈ {0, 1/2}`, every `1/2`-derivation of
`SchrodingerWitt a b s` is trivial (`main.tex:491-492`). -/
theorem halfDeriv_trivial_of_ne_neg_one {a b : ℂ} (hb : b ≠ -1)
    (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    {φ : SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s}
    (hφ : IsHalfDerivation φ) : IsTrivialHalfDerivation φ := by
  rcases s with ⟨sval, rfl | rfl⟩
  · have haux : ∀ (a₁ : ℂ), (a - 1) + 1 = a₁ →
        ∀ φ₁ : SchrodingerWitt a₁ b sZero →ₗ[ℂ] SchrodingerWitt a₁ b sZero,
          IsHalfDerivation φ₁ → IsTrivialHalfDerivation φ₁ := by
      rintro a₁ rfl ψ hψ
      exact halfDeriv_trivial_of_ne_neg_one_zero hb hψ
    exact haux a (sub_add_cancel a 1) φ hφ
  · exact halfDeriv_trivial_of_ne_neg_one_half hb hφ

/-- For `b ≠ -1` and arbitrary `s ∈ {0, 1/2}`, every transposed Poisson multiplication on
`SchrodingerWitt a b s` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_ne_neg_one {a b : ℂ} (hb : b ≠ -1)
    (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    {mul : SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 := by
  have hbr : ∃ x y : SchrodingerWitt a b s, ⁅x, y⁆ ≠ 0 := by
    refine ⟨SchrodingerWitt.L a b s 0, SchrodingerWitt.L a b s 1, fun h0 ↦ ?_⟩
    have h1 : (⁅SchrodingerWitt.L a b s 0, SchrodingerWitt.L a b s 1⁆).lVal.coeff 1 = 1 := by
      simp
    rw [h0, SchrodingerWitt.zero_lVal, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h1
    exact zero_ne_one h1
  exact hmul.eq_zero_of_nonabelian_of_forall_isDeltaDerivation_eq_smul_id two_ne_zero hbr
    fun _ hφ ↦ halfDeriv_trivial_of_ne_neg_one hb s hφ

/-- For `b ≠ -1` and arbitrary `s ∈ {0, 1/2}`, `SchrodingerWitt a b s` admits no nontrivial
transposed Poisson algebra structure (`main.tex:491-492`). -/
theorem not_isTransposedPoissonAlgebra_of_ne_neg_one {a b : ℂ} (hb : b ≠ -1)
    (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    (mul : SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  LieAlgebra.not_isTransposedPoissonAlgebra_of_forall_isDeltaDerivation_eq_smul_id two_ne_zero
    (fun _ hφ ↦ halfDeriv_trivial_of_ne_neg_one hb s hφ) mul

end NeNegOne

section NegOne

/-- Even homogeneous part (`2 * j`) of **Theorem `main2`** (`main.tex:654-679`): for `b = -1`,
every homogeneous `1/2`-derivation of `SchrodingerWitt a (-1) sHalf` of even degree `2 * j` is
determined by two scalars `α, β : ℂ`. -/
theorem homogeneous_even_halfDeriv_neg_one {a : ℂ} {j : ℤ}
    {ψ : SchrodingerWitt a (-1) sHalf →ₗ[ℂ] SchrodingerWitt a (-1) sHalf}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (SchrodingerWitt.halfGrading a (-1))
      ((2 : ℂ)⁻¹) (2 * j) ψ) :
    let α := (ψ (SchrodingerWitt.L a (-1) sHalf 0)).lVal.coeff j
    let β := (ψ (SchrodingerWitt.L a (-1) sHalf 0)).iVal.coeff j
    ∀ m : ℤ,
      ψ (SchrodingerWitt.L a (-1) sHalf m) =
          α • SchrodingerWitt.L a (-1) sHalf (m + j) +
            β • SchrodingerWitt.I a (-1) sHalf (m + j) ∧
        ψ (SchrodingerWitt.I a (-1) sHalf m) = α • SchrodingerWitt.I a (-1) sHalf (m + j) ∧
        ψ (SchrodingerWitt.Y a (-1) sHalf m) = α • SchrodingerWitt.Y a (-1) sHalf (m + j) := by
  obtain ⟨hres, hsub⟩ := isHomogeneousDeltaDerivation_restrictWittAB hψ
  have hwitt := WittAB.homogeneous_halfDeriv_neg_one hres
  have hα_eq : (restrictWittAB ψ (WittAB.L a (-1) 0)).lVal.coeff j =
      (ψ (SchrodingerWitt.L a (-1) sHalf 0)).lVal.coeff j := rfl
  have hβ_eq : (restrictWittAB ψ (WittAB.L a (-1) 0)).iVal.coeff j =
      (ψ (SchrodingerWitt.L a (-1) sHalf 0)).iVal.coeff j := rfl
  rw [hα_eq, hβ_eq] at hwitt
  let α := (ψ (SchrodingerWitt.L a (-1) sHalf 0)).lVal.coeff j
  let β := (ψ (SchrodingerWitt.L a (-1) sHalf 0)).iVal.coeff j
  have hL : ∀ m : ℤ, ψ (SchrodingerWitt.L a (-1) sHalf m) =
      α • SchrodingerWitt.L a (-1) sHalf (m + j) +
        β • SchrodingerWitt.I a (-1) sHalf (m + j) := fun m ↦ by
    rw [← SchrodingerWitt.subalgebraHom_L, hsub, (hwitt m).1, map_add, map_smul, map_smul,
      SchrodingerWitt.subalgebraHom_L, SchrodingerWitt.subalgebraHom_I]
  have hI : ∀ m : ℤ, ψ (SchrodingerWitt.I a (-1) sHalf m) =
      α • SchrodingerWitt.I a (-1) sHalf (m + j) := fun m ↦ by
    rw [← SchrodingerWitt.subalgebraHom_I, hsub, (hwitt m).2, map_smul,
      SchrodingerWitt.subalgebraHom_I]
  have hY : ∀ m : ℤ, ψ (SchrodingerWitt.Y a (-1) sHalf m) =
      α • SchrodingerWitt.Y a (-1) sHalf (m + j) := fun m ↦ by
    have hm : ψ (SchrodingerWitt.Y a (-1) sHalf m) ∈
        SchrodingerWitt.halfGrading a (-1) (2 * (m + j) + 1) := by
      rw [show 2 * (m + j) + 1 = 2 * j + (2 * m + 1) by omega]
      exact hψ.map_mem (SchrodingerWitt.Y_mem_halfGrading a (-1) m)
    rw [eq_of_mem_halfGrading_odd hm, even_y_coeff_rel hψ hI m]
  exact fun m ↦ ⟨hL m, hI m, hY m⟩

/-- Odd homogeneous part (`2 * j + 1`) of **Theorem `main2`** (`main.tex:683-691, 693-699`):
for `b = -1`, every homogeneous `1/2`-derivation of `SchrodingerWitt a (-1) sHalf` of odd degree
`2 * j + 1` is determined by a single scalar `γ : ℂ`. -/
theorem homogeneous_odd_halfDeriv_neg_one {a : ℂ} {j : ℤ}
    {ψ : SchrodingerWitt a (-1) sHalf →ₗ[ℂ] SchrodingerWitt a (-1) sHalf}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (SchrodingerWitt.halfGrading a (-1))
      ((2 : ℂ)⁻¹) (2 * j + 1) ψ) :
    let γ := (ψ (SchrodingerWitt.L a (-1) sHalf 0)).yVal.coeff j
    ∀ m : ℤ,
      ψ (SchrodingerWitt.L a (-1) sHalf m) = γ • SchrodingerWitt.Y a (-1) sHalf (m + j) ∧
        ψ (SchrodingerWitt.I a (-1) sHalf m) = 0 ∧
        ψ (SchrodingerWitt.Y a (-1) sHalf m) = γ • SchrodingerWitt.I a (-1) sHalf (m + j + 1) := by
  let α : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.L a (-1) sHalf m)).yVal.coeff (m + j)
  let β : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.I a (-1) sHalf m)).yVal.coeff (m + j)
  let γ : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.Y a (-1) sHalf m)).lVal.coeff (m + j + 1)
  let μ : ℤ → ℂ := fun m ↦ (ψ (SchrodingerWitt.Y a (-1) sHalf m)).iVal.coeff (m + j + 1)
  have hL_eq : ∀ m : ℤ,
      ψ (SchrodingerWitt.L a (-1) sHalf m) = α m • SchrodingerWitt.Y a (-1) sHalf (m + j) :=
    fun m ↦ by
      have hm : ψ (SchrodingerWitt.L a (-1) sHalf m) ∈
          SchrodingerWitt.halfGrading a (-1) (2 * (m + j) + 1) := by
        rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]
        exact hψ.map_mem (SchrodingerWitt.L_mem_halfGrading a (-1) m)
      exact eq_of_mem_halfGrading_odd hm
  have hI_eq : ∀ m : ℤ,
      ψ (SchrodingerWitt.I a (-1) sHalf m) = β m • SchrodingerWitt.Y a (-1) sHalf (m + j) :=
    fun m ↦ by
      have hm : ψ (SchrodingerWitt.I a (-1) sHalf m) ∈
          SchrodingerWitt.halfGrading a (-1) (2 * (m + j) + 1) := by
        rw [show 2 * (m + j) + 1 = (2 * j + 1) + 2 * m by omega]
        exact hψ.map_mem (SchrodingerWitt.I_mem_halfGrading a (-1) m)
      exact eq_of_mem_halfGrading_odd hm
  have hY_eq : ∀ m : ℤ,
      ψ (SchrodingerWitt.Y a (-1) sHalf m) =
        γ m • SchrodingerWitt.L a (-1) sHalf (m + j + 1) +
          μ m • SchrodingerWitt.I a (-1) sHalf (m + j + 1) := fun m ↦ by
    have hm : ψ (SchrodingerWitt.Y a (-1) sHalf m) ∈
        SchrodingerWitt.halfGrading a (-1) (2 * (m + j + 1)) := by
      rw [show 2 * (m + j + 1) = (2 * j + 1) + (2 * m + 1) by omega]
      exact hψ.map_mem (SchrodingerWitt.Y_mem_halfGrading a (-1) m)
    exact eq_of_mem_halfGrading_even hm
  have hhalf := (isHalfDerivation_iff two_ne_zero).mp hψ.1
  have hs12 : (sHalf : ℂ) = (2 : ℂ)⁻¹ := rfl
  have h21 : ∀ m n : ℤ,
      (2 * ((n : ℂ) + j) + 1 - 2 * m + a) * α n -
        (2 * ((m : ℂ) + j) + 1 - 2 * n + a) * α m = 4 * ((n : ℂ) - m) * α (m + n) :=
    fun m n ↦ by
      have h := congrArg (fun x : SchrodingerWitt a (-1) sHalf ↦ x.yVal.coeff (m + n + j))
        (hhalf (SchrodingerWitt.L a (-1) sHalf m) (SchrodingerWitt.L a (-1) sHalf n))
      rw [SchrodingerWitt.lie_L_L, map_smul, hL_eq (m + n), hL_eq m, hL_eq n, smul_lie, lie_smul,
        SchrodingerWitt.lie_Y_L, SchrodingerWitt.lie_L_Y] at h
      have he1 : m + j + n = m + n + j := by omega
      have he2 : m + (n + j) = m + n + j := by omega
      simp only [hs12, he1, he2, SchrodingerWitt.add_yVal, SchrodingerWitt.neg_yVal,
        SchrodingerWitt.smul_yVal, SchrodingerWitt.Y_yVal, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
        Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Int.cast_add] at h
      linear_combination -2 * h
  have h22 : ∀ m n : ℤ,
      (2 * ((n : ℂ) + j) + 1 - 2 * m + a) * β n = 4 * ((n : ℂ) - m + a) * β (m + n) :=
    fun m n ↦ by
      have h := congrArg (fun x : SchrodingerWitt a (-1) sHalf ↦ x.yVal.coeff (m + n + j))
        (hhalf (SchrodingerWitt.L a (-1) sHalf m) (SchrodingerWitt.I a (-1) sHalf n))
      rw [SchrodingerWitt.lie_L_I, map_smul, hI_eq (m + n), hL_eq m, hI_eq n, smul_lie, lie_smul,
        SchrodingerWitt.lie_Y_I, SchrodingerWitt.lie_L_Y, smul_zero, zero_add] at h
      have he : m + (n + j) = m + n + j := by omega
      simp only [hs12, he, SchrodingerWitt.smul_yVal, SchrodingerWitt.Y_yVal,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.coe_smul,
        Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Int.cast_add] at h
      linear_combination -2 * h
  have hLY : ∀ m n : ℤ,
      ((n : ℂ) + j + 1 - m) * γ n = (2 * (n : ℂ) + 1 - 2 * m + a) * γ (m + n) ∧
      ((n : ℂ) - m - j) * α m + ((n : ℂ) + j + 1 - m + a) * μ n =
        (2 * (n : ℂ) + 1 - 2 * m + a) * μ (m + n) := fun m n ↦ by
    have h := hhalf (SchrodingerWitt.L a (-1) sHalf m) (SchrodingerWitt.Y a (-1) sHalf n)
    rw [SchrodingerWitt.lie_L_Y, map_smul, hY_eq (m + n), hL_eq m, hY_eq n, smul_lie, lie_add,
      lie_smul, lie_smul, SchrodingerWitt.lie_Y_Y, SchrodingerWitt.lie_L_L,
      SchrodingerWitt.lie_L_I, twoShift_sHalf] at h
    have he1 : m + j + n + 1 = m + n + j + 1 := by omega
    have he2 : m + (n + j + 1) = m + n + j + 1 := by omega
    have hl := congrArg (fun x : SchrodingerWitt a (-1) sHalf ↦ x.lVal.coeff (m + n + j + 1)) h
    have hi := congrArg (fun x : SchrodingerWitt a (-1) sHalf ↦ x.iVal.coeff (m + n + j + 1)) h
    simp only [hs12, he2, SchrodingerWitt.add_lVal, SchrodingerWitt.smul_lVal,
      SchrodingerWitt.L_lVal, SchrodingerWitt.I_lVal, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero,
      Int.cast_add, Int.cast_one] at hl
    simp only [hs12, he1, he2, SchrodingerWitt.add_iVal, SchrodingerWitt.smul_iVal,
      SchrodingerWitt.L_iVal, SchrodingerWitt.I_iVal, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_zero, zero_add,
      Int.cast_add, Int.cast_one] at hi
    exact ⟨by linear_combination -hl, by linear_combination -hi⟩
  have hβ0 : ∀ n : ℤ, β n = 0 := fun n ↦ by
    have hdiag : ∀ k : ℤ, (2 * (j : ℂ) + 1 - 2 * k - 3 * a) * β k = 0 := fun k ↦ by
      have hk := h22 0 k
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at hk
      linear_combination hk
    by_cases hnz : 2 * (j : ℂ) + 1 - 2 * n - 3 * a = 0
    · have hmn : ∀ m : ℤ, m ≠ 0 → β (m + n) = 0 := fun m hm ↦ by
        have hnz' : 2 * (j : ℂ) + 1 - 2 * ((m + n : ℤ) : ℂ) - 3 * a ≠ 0 := by
          rw [Int.cast_add]
          intro hc
          apply hm
          have h2m : (2 : ℂ) * (m : ℂ) = 0 := by linear_combination -(hc - hnz)
          exact Int.cast_injective
            (show (m : ℂ) = ((0 : ℤ) : ℂ) by
              rw [Int.cast_zero]
              exact (mul_eq_zero.mp h2m).resolve_left two_ne_zero)
        exact (mul_eq_zero.mp (hdiag (m + n))).resolve_left hnz'
      have h1 := h22 1 n
      have h2 := h22 2 n
      rw [hmn 1 (by omega), mul_zero] at h1
      rw [hmn 2 (by omega), mul_zero] at h2
      simp only [Int.cast_one, Int.cast_ofNat] at h1 h2
      have hdiff : (2 : ℂ) * β n = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp hdiff).resolve_left two_ne_zero
    · exact (mul_eq_zero.mp (hdiag n)).resolve_left hnz
  have hγ0 : ∀ n : ℤ, γ n = 0 := fun n ↦ by
    have hdiag : ∀ k : ℤ, ((k : ℂ) - j + a) * γ k = 0 := fun k ↦ by
      have hk := (hLY 0 k).1
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at hk
      linear_combination -hk
    by_cases hnz : (n : ℂ) - j + a = 0
    · have hmn : ∀ m : ℤ, m ≠ 0 → γ (m + n) = 0 := fun m hm ↦ by
        have hnz' : ((m + n : ℤ) : ℂ) - j + a ≠ 0 := by
          rw [Int.cast_add]
          intro hc
          apply hm
          exact Int.cast_eq_zero.mp (by linear_combination hc - hnz : (m : ℂ) = 0)
        exact (mul_eq_zero.mp (hdiag (m + n))).resolve_left hnz'
      have h1 := (hLY 1 n).1
      have h2 := (hLY 2 n).1
      rw [hmn 1 (by omega), mul_zero] at h1
      rw [hmn 2 (by omega), mul_zero] at h2
      simp only [Int.cast_one, Int.cast_ofNat] at h1 h2
      have hdiff : (1 : ℂ) * γ n = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp hdiff).resolve_left one_ne_zero
    · exact (mul_eq_zero.mp (hdiag n)).resolve_left hnz
  have hα_const : ∀ n : ℤ, α n = α 0 := fun n ↦ by
    have hdiag : ∀ k : ℤ, (2 * (j : ℂ) + 1 - 2 * k + a) * (α k - α 0) = 0 := fun k ↦ by
      have hk := h21 0 k
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at hk
      linear_combination hk
    by_cases hnz : 2 * (j : ℂ) + 1 - 2 * n + a = 0
    · have hk_ex : ∃ k ∈ ({1, 2, 3} : Finset ℤ), k ≠ n ∧ n ≠ 2 * k := by
        by_contra hc; push Not at hc
        have h1 := hc 1 (by simp); have h2 := hc 2 (by simp); have h3 := hc 3 (by simp)
        omega
      obtain ⟨k, hk_mem, hkn, hn2k⟩ := hk_ex
      have hα_ne : ∀ u : ℤ, u ≠ n → α u = α 0 := fun u hun ↦ by
        have hnz' : 2 * (j : ℂ) + 1 - 2 * (u : ℂ) + a ≠ 0 := by
          intro hc
          apply hun
          have h2un : (2 : ℂ) * ((u : ℂ) - n) = 0 := by linear_combination -(hc - hnz)
          exact Int.cast_injective
            (sub_eq_zero.mp ((mul_eq_zero.mp h2un).resolve_left two_ne_zero))
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiag u)).resolve_left hnz')
      have hrel := h21 k (n - k)
      rw [show k + (n - k) = n by omega, hα_ne k hkn, hα_ne (n - k) (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
        rcases hk_mem with rfl | rfl | rfl <;> omega)] at hrel
      have h4 : (4 * ((n - 2 * k : ℤ) : ℂ)) * (α n - α 0) = 0 := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hrel ⊢
        linear_combination -hrel
      have h4nz : (4 * ((n - 2 * k : ℤ) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (by omega))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4nz)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiag n)).resolve_left hnz)
  have hμ_const : ∀ n : ℤ, μ n = α 0 := fun n ↦ by
    have hdiag : ∀ k : ℤ, ((k : ℂ) - j) * (μ k - α 0) = 0 := fun k ↦ by
      have hk := (hLY 0 k).2
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at hk
      linear_combination -hk
    by_cases hnj : n = j
    · have h1 := (hLY 1 j).2
      have h2 := (hLY 2 j).2
      have hμ1 : μ (1 + j) = α 0 := sub_eq_zero.mp
        ((mul_eq_zero.mp (hdiag (1 + j))).resolve_left (by
          rw [Int.cast_add, Int.cast_one]
          intro hc
          exact absurd (by linear_combination hc : (1 : ℂ) = 0) one_ne_zero))
      have hμ2 : μ (2 + j) = α 0 := sub_eq_zero.mp
        ((mul_eq_zero.mp (hdiag (2 + j))).resolve_left (by
          rw [Int.cast_add, Int.cast_ofNat]
          intro hc
          exact absurd (by linear_combination hc : (2 : ℂ) = 0) two_ne_zero))
      rw [hα_const 1, hμ1] at h1
      rw [hα_const 2, hμ2] at h2
      simp only [Int.cast_one, Int.cast_ofNat] at h1 h2
      have hdiff : μ j - α 0 = 0 := by linear_combination h1 - h2
      rw [hnj]
      exact sub_eq_zero.mp hdiff
    · have hnz : (n : ℂ) - j ≠ 0 := fun hc ↦ hnj (Int.cast_injective (sub_eq_zero.mp hc))
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiag n)).resolve_left hnz)
  intro c m
  have hc_eq : α 0 = c := by
    dsimp [α, c]
    rw [zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hL_eq m, hα_const m, hc_eq]
  · rw [hI_eq m, hβ0 m, zero_smul]
  · rw [hY_eq m, hγ0 m, hμ_const m, zero_smul, zero_add, hc_eq]

private lemma decompose_half_coeff_eq {a b : ℂ} (x : SchrodingerWitt a b sHalf)
    (cMap : SchrodingerWitt a b sHalf →ₗ[ℂ] ℂ) (d : ℤ)
    (hc : ∀ k : ℤ, k ≠ d → ∀ y ∈ SchrodingerWitt.halfGrading a b k, cMap y = 0) :
    cMap (DirectSum.decompose (SchrodingerWitt.halfGrading a b) x d :
      SchrodingerWitt a b sHalf) = cMap x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose (SchrodingerWitt.halfGrading a b) x]
  rw [map_sum]
  by_cases hd : d ∈ (DirectSum.decompose (SchrodingerWitt.halfGrading a b) x).support
  · rw [Finset.sum_eq_single d (fun k _ hk ↦ hc k hk _ (DirectSum.decompose _ x k).2)
      (fun h ↦ absurd hd h)]
  · have hd0 : (DirectSum.decompose (SchrodingerWitt.halfGrading a b) x d :
        SchrodingerWitt a b sHalf) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp hd]; rfl
    rw [hd0, map_zero, eq_comm]
    exact Finset.sum_eq_zero fun k hk ↦ hc k (fun heq ↦ hd (heq ▸ hk)) _
      (DirectSum.decompose _ x k).2

private lemma gradeProj_coeff_eq {a : ℂ}
    (φ : SchrodingerWitt a (-1) sHalf →ₗ[ℂ] SchrodingerWitt a (-1) sHalf)
    (cMap : SchrodingerWitt a (-1) sHalf →ₗ[ℂ] ℂ) (d t : ℤ)
    {x : SchrodingerWitt a (-1) sHalf} (hx : x ∈ SchrodingerWitt.halfGrading a (-1) d)
    (hc : ∀ k : ℤ, k ≠ t + d → ∀ y ∈ SchrodingerWitt.halfGrading a (-1) k, cMap y = 0) :
    cMap (φ x) = cMap (LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ t x) := by
  rw [LieAlgebra.gradeProj_of_mem (SchrodingerWitt.halfGrading a (-1)) φ t hx]
  exact (decompose_half_coeff_eq (φ x) cMap (t + d) hc).symm

private noncomputable def lCoeff {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (k : ℤ) : SchrodingerWitt a b s →ₗ[ℂ] ℂ where
  toFun x := x.lVal.coeff k
  map_add' x y := by simp
  map_smul' r x := by simp

private noncomputable def iCoeff {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (k : ℤ) : SchrodingerWitt a b s →ₗ[ℂ] ℂ where
  toFun x := x.iVal.coeff k
  map_add' x y := by simp
  map_smul' r x := by simp

private noncomputable def yCoeff {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (k : ℤ) : SchrodingerWitt a b s →ₗ[ℂ] ℂ where
  toFun x := x.yVal.coeff k
  map_add' x y := by simp
  map_smul' r x := by simp

private lemma lCoeff_apply {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (k : ℤ) (x : SchrodingerWitt a b s) : lCoeff k x = x.lVal.coeff k := rfl

private lemma iCoeff_apply {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (k : ℤ) (x : SchrodingerWitt a b s) : iCoeff k x = x.iVal.coeff k := rfl

private lemma yCoeff_apply {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (k : ℤ) (x : SchrodingerWitt a b s) : yCoeff k x = x.yVal.coeff k := rfl

private lemma finsupp_sum_coeff_eq {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (cMap : ℤ → (SchrodingerWitt a b s →ₗ[ℂ] ℂ))
    (g : ℤ → SchrodingerWitt a b s) (d : ℤ)
    (hc : ∀ m k : ℤ, cMap k (g m) = if m = k then 1 else 0)
    (f : ℤ →₀ ℂ) (k : ℤ) :
    cMap k (f.sum fun t c ↦ c • g (d + t)) = f (k - d) := by
  rw [Finsupp.sum, map_sum]
  simp only [map_smul, smul_eq_mul, hc]
  by_cases hk : k - d ∈ f.support
  · rw [Finset.sum_eq_single (k - d)]
    · simp
    · intro t _ htk
      have hne : d + t ≠ k := fun heq ↦ htk (by omega)
      simp [hne]
    · intro hnot
      exact absurd hk hnot
  · rw [Finsupp.notMem_support_iff.mp hk, Finset.sum_eq_zero]
    intro t _
    have hne : d + t ≠ k := fun heq ↦ hk (by rwa [show k - d = t by omega])
    simp [hne]

private lemma finsupp_sum_coeff_zero {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    (cMap : ℤ → (SchrodingerWitt a b s →ₗ[ℂ] ℂ))
    (g : ℤ → SchrodingerWitt a b s) (d : ℤ)
    (hc : ∀ m k : ℤ, cMap k (g m) = 0)
    (f : ℤ →₀ ℂ) (k : ℤ) :
    cMap k (f.sum fun t c ↦ c • g (d + t)) = 0 := by
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [map_smul, hc, smul_zero]

/-- **Theorem `main2`** (`main.tex:643-651`): every `1/2`-derivation `φ` of
`SchrodingerWitt a (-1) sHalf` is given on the basis `{L_m, I_m, Y_{m+1/2}}` by three finitely
supported coefficient families `α, β, γ : ℤ →₀ ℂ`. -/
theorem halfDeriv_neg_one_half {a : ℂ}
    {φ : SchrodingerWitt a (-1) sHalf →ₗ[ℂ] SchrodingerWitt a (-1) sHalf}
    (hφ : IsHalfDerivation φ) :
    ∃ α β γ : ℤ →₀ ℂ, ∀ m : ℤ,
      φ (SchrodingerWitt.L a (-1) sHalf m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.L a (-1) sHalf (m + t)) +
            (β.sum fun t c ↦ c • SchrodingerWitt.I a (-1) sHalf (m + t)) +
            (γ.sum fun t c ↦ c • SchrodingerWitt.Y a (-1) sHalf (m + t)) ∧
        φ (SchrodingerWitt.I a (-1) sHalf m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.I a (-1) sHalf (m + t)) ∧
        φ (SchrodingerWitt.Y a (-1) sHalf m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.Y a (-1) sHalf (m + t)) +
            (γ.sum fun t c ↦ c • SchrodingerWitt.I a (-1) sHalf (m + t + 1)) := by
  let α : ℤ →₀ ℂ := (φ (SchrodingerWitt.L a (-1) sHalf 0)).lVal.coeff
  let β : ℤ →₀ ℂ := (φ (SchrodingerWitt.L a (-1) sHalf 0)).iVal.coeff
  let γ : ℤ →₀ ℂ := (φ (SchrodingerWitt.L a (-1) sHalf 0)).yVal.coeff
  have hl_van : ∀ t k : ℤ, k ≠ 2 * t → ∀ y ∈ SchrodingerWitt.halfGrading a (-1) k,
      lCoeff t y = 0 := fun t k hk y hy ↦ by
    rw [SchrodingerWitt.mem_halfGrading_iff] at hy
    exact ((hy t).1 hk.symm).1
  have hi_van : ∀ t k : ℤ, k ≠ 2 * t → ∀ y ∈ SchrodingerWitt.halfGrading a (-1) k,
      iCoeff t y = 0 := fun t k hk y hy ↦ by
    rw [SchrodingerWitt.mem_halfGrading_iff] at hy
    exact ((hy t).1 hk.symm).2
  have hy_van : ∀ t k : ℤ, k ≠ 2 * t + 1 → ∀ y ∈ SchrodingerWitt.halfGrading a (-1) k,
      yCoeff t y = 0 := fun t k hk y hy ↦ by
    rw [SchrodingerWitt.mem_halfGrading_iff] at hy
    exact (hy t).2 hk.symm
  have hlL : ∀ u k : ℤ, lCoeff k (SchrodingerWitt.L a (-1) sHalf u) = if u = k then 1 else 0 :=
    fun u k ↦ by simp [lCoeff_apply]
  have hlI : ∀ u k : ℤ, lCoeff k (SchrodingerWitt.I a (-1) sHalf u) = 0 := fun u k ↦ by
    simp [lCoeff_apply]
  have hlY : ∀ u k : ℤ, lCoeff k (SchrodingerWitt.Y a (-1) sHalf u) = 0 := fun u k ↦ by
    simp [lCoeff_apply]
  have hiL : ∀ u k : ℤ, iCoeff k (SchrodingerWitt.L a (-1) sHalf u) = 0 := fun u k ↦ by
    simp [iCoeff_apply]
  have hiI : ∀ u k : ℤ, iCoeff k (SchrodingerWitt.I a (-1) sHalf u) = if u = k then 1 else 0 :=
    fun u k ↦ by simp [iCoeff_apply]
  have hiY : ∀ u k : ℤ, iCoeff k (SchrodingerWitt.Y a (-1) sHalf u) = 0 := fun u k ↦ by
    simp [iCoeff_apply]
  have hyL : ∀ u k : ℤ, yCoeff k (SchrodingerWitt.L a (-1) sHalf u) = 0 := fun u k ↦ by
    simp [yCoeff_apply]
  have hyI : ∀ u k : ℤ, yCoeff k (SchrodingerWitt.I a (-1) sHalf u) = 0 := fun u k ↦ by
    simp [yCoeff_apply]
  have hyY : ∀ u k : ℤ, yCoeff k (SchrodingerWitt.Y a (-1) sHalf u) = if u = k then 1 else 0 :=
    fun u k ↦ by simp [yCoeff_apply]
  refine ⟨α, β, γ, fun m ↦ ?_⟩
  have hgp_even_coef : ∀ t : ℤ,
      (LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t)
        (SchrodingerWitt.L a (-1) sHalf 0)).lVal.coeff t = α t ∧
      (LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t)
        (SchrodingerWitt.L a (-1) sHalf 0)).iVal.coeff t = β t := fun t ↦ by
    rw [LieAlgebra.gradeProj_of_mem (SchrodingerWitt.halfGrading a (-1)) φ (2 * t)
      (SchrodingerWitt.L_mem_halfGrading a (-1) 0), mul_zero, add_zero]
    exact ⟨decompose_half_coeff_eq _ (lCoeff t) (2 * t) (fun k hk ↦ hl_van t k hk),
      decompose_half_coeff_eq _ (iCoeff t) (2 * t) (fun k hk ↦ hi_van t k hk)⟩
  have hgp_odd_coef : ∀ t : ℤ,
      (LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t + 1)
        (SchrodingerWitt.L a (-1) sHalf 0)).yVal.coeff t = γ t := fun t ↦ by
    rw [LieAlgebra.gradeProj_of_mem (SchrodingerWitt.halfGrading a (-1)) φ (2 * t + 1)
      (SchrodingerWitt.L_mem_halfGrading a (-1) 0), mul_zero, add_zero]
    exact decompose_half_coeff_eq _ (yCoeff t) (2 * t + 1) (fun k hk ↦ hy_van t k hk)
  have hgp_even : ∀ t : ℤ,
      LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t)
          (SchrodingerWitt.L a (-1) sHalf m) =
        α t • SchrodingerWitt.L a (-1) sHalf (m + t) +
          β t • SchrodingerWitt.I a (-1) sHalf (m + t) ∧
      LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t)
          (SchrodingerWitt.I a (-1) sHalf m) =
        α t • SchrodingerWitt.I a (-1) sHalf (m + t) ∧
      LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t)
          (SchrodingerWitt.Y a (-1) sHalf m) =
        α t • SchrodingerWitt.Y a (-1) sHalf (m + t) := fun t ↦ by
    have hhom := homogeneous_even_halfDeriv_neg_one
      (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
        (SchrodingerWitt.halfGrading a (-1)) hφ (2 * t)) m
    rwa [(hgp_even_coef t).1, (hgp_even_coef t).2] at hhom
  have hgp_odd : ∀ t : ℤ,
      LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t + 1)
          (SchrodingerWitt.L a (-1) sHalf m) =
        γ t • SchrodingerWitt.Y a (-1) sHalf (m + t) ∧
      LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t + 1)
          (SchrodingerWitt.I a (-1) sHalf m) = 0 ∧
      LieAlgebra.gradeProj (SchrodingerWitt.halfGrading a (-1)) φ (2 * t + 1)
          (SchrodingerWitt.Y a (-1) sHalf m) =
        γ t • SchrodingerWitt.I a (-1) sHalf (m + t + 1) := fun t ↦ by
    have hhom := homogeneous_odd_halfDeriv_neg_one
      (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
        (SchrodingerWitt.halfGrading a (-1)) hφ (2 * t + 1)) m
    rwa [hgp_odd_coef t] at hhom
  refine ⟨?_, ?_, ?_⟩
  · refine SchrodingerWitt.ext ?_ ?_ ?_ <;> apply AddMonoidAlgebra.coeff_inj.mp <;> ext k
    · simp only [← lCoeff_apply]
      rw [gradeProj_coeff_eq φ (lCoeff k) (2 * m) (2 * (k - m))
          (SchrodingerWitt.L_mem_halfGrading a (-1) m)
          (fun q hq ↦ hl_van k q (by omega)),
        (hgp_even (k - m)).1, map_add, map_add, map_add, map_smul, map_smul,
        hlL, hlI, ite_eq_left (by omega),
        finsupp_sum_coeff_eq lCoeff _ m hlL, finsupp_sum_coeff_zero lCoeff _ m hlI,
        finsupp_sum_coeff_zero lCoeff _ m hlY]
      simp
    · simp only [← iCoeff_apply]
      rw [gradeProj_coeff_eq φ (iCoeff k) (2 * m) (2 * (k - m))
          (SchrodingerWitt.L_mem_halfGrading a (-1) m)
          (fun q hq ↦ hi_van k q (by omega)),
        (hgp_even (k - m)).1, map_add, map_add, map_add, map_smul, map_smul,
        hiL, hiI, ite_eq_left (by omega),
        finsupp_sum_coeff_zero iCoeff _ m hiL, finsupp_sum_coeff_eq iCoeff _ m hiI,
        finsupp_sum_coeff_zero iCoeff _ m hiY]
      simp
    · simp only [← yCoeff_apply]
      rw [gradeProj_coeff_eq φ (yCoeff k) (2 * m) (2 * (k - m) + 1)
          (SchrodingerWitt.L_mem_halfGrading a (-1) m)
          (fun q hq ↦ hy_van k q (by omega)),
        (hgp_odd (k - m)).1, map_add, map_add, map_smul,
        hyY, ite_eq_left (by omega),
        finsupp_sum_coeff_zero yCoeff _ m hyL, finsupp_sum_coeff_zero yCoeff _ m hyI,
        finsupp_sum_coeff_eq yCoeff _ m hyY]
      simp
  · refine SchrodingerWitt.ext ?_ ?_ ?_ <;> apply AddMonoidAlgebra.coeff_inj.mp <;> ext k
    · simp only [← lCoeff_apply]
      rw [gradeProj_coeff_eq φ (lCoeff k) (2 * m) (2 * (k - m))
          (SchrodingerWitt.I_mem_halfGrading a (-1) m)
          (fun q hq ↦ hl_van k q (by omega)),
        (hgp_even (k - m)).2.1, map_smul, hlI, smul_zero,
        finsupp_sum_coeff_zero lCoeff _ m hlI]
    · simp only [← iCoeff_apply]
      rw [gradeProj_coeff_eq φ (iCoeff k) (2 * m) (2 * (k - m))
          (SchrodingerWitt.I_mem_halfGrading a (-1) m)
          (fun q hq ↦ hi_van k q (by omega)),
        (hgp_even (k - m)).2.1, map_smul, hiI, ite_eq_left (by omega),
        finsupp_sum_coeff_eq iCoeff _ m hiI]
      simp
    · simp only [← yCoeff_apply]
      rw [gradeProj_coeff_eq φ (yCoeff k) (2 * m) (2 * (k - m) + 1)
          (SchrodingerWitt.I_mem_halfGrading a (-1) m)
          (fun q hq ↦ hy_van k q (by omega)),
        (hgp_odd (k - m)).2.1, map_zero,
        finsupp_sum_coeff_zero yCoeff _ m hyI]
  · have hshift : (γ.sum fun t c ↦ c • SchrodingerWitt.I a (-1) sHalf (m + t + 1)) =
        γ.sum fun t c ↦ c • SchrodingerWitt.I a (-1) sHalf ((m + 1) + t) :=
      Finsupp.sum_congr fun t _ ↦ by rw [show m + t + 1 = (m + 1) + t by omega]
    refine SchrodingerWitt.ext ?_ ?_ ?_ <;> apply AddMonoidAlgebra.coeff_inj.mp <;> ext k
    · simp only [← lCoeff_apply]
      rw [gradeProj_coeff_eq φ (lCoeff k) (2 * m + 1) (2 * (k - m - 1) + 1)
          (SchrodingerWitt.Y_mem_halfGrading a (-1) m)
          (fun q hq ↦ hl_van k q (by omega)),
        (hgp_odd (k - m - 1)).2.2, map_add, map_smul, hlI, smul_zero, hshift,
        finsupp_sum_coeff_zero lCoeff _ m hlY,
        finsupp_sum_coeff_zero lCoeff _ (m + 1) hlI, add_zero]
    · simp only [← iCoeff_apply]
      rw [gradeProj_coeff_eq φ (iCoeff k) (2 * m + 1) (2 * (k - m - 1) + 1)
          (SchrodingerWitt.Y_mem_halfGrading a (-1) m)
          (fun q hq ↦ hi_van k q (by omega)),
        (hgp_odd (k - m - 1)).2.2, map_add, map_smul, hiI, ite_eq_left (by omega),
        finsupp_sum_coeff_zero iCoeff _ m hiY, hshift,
        finsupp_sum_coeff_eq iCoeff _ (m + 1) hiI, zero_add]
      simp [show k - (m + 1) = k - m - 1 by omega]
    · simp only [← yCoeff_apply]
      rw [gradeProj_coeff_eq φ (yCoeff k) (2 * m + 1) (2 * (k - m))
          (SchrodingerWitt.Y_mem_halfGrading a (-1) m)
          (fun q hq ↦ hy_van k q (by omega)),
        (hgp_even (k - m)).2.2, map_add, map_smul, hyY, ite_eq_left (by omega),
        finsupp_sum_coeff_eq yCoeff _ m hyY, hshift,
        finsupp_sum_coeff_zero yCoeff _ (m + 1) hyI, add_zero]
      simp

private lemma halfDeriv_neg_one_zero {a : ℂ}
    {φ : SchrodingerWitt (a + 1) (-1) sZero →ₗ[ℂ] SchrodingerWitt (a + 1) (-1) sZero}
    (hφ : IsHalfDerivation φ) :
    ∃ α β γ : ℤ →₀ ℂ, ∀ m : ℤ,
      φ (SchrodingerWitt.L (a + 1) (-1) sZero m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.L (a + 1) (-1) sZero (m + t)) +
            (β.sum fun t c ↦ c • SchrodingerWitt.I (a + 1) (-1) sZero (m + t)) +
            (γ.sum fun t c ↦ c • SchrodingerWitt.Y (a + 1) (-1) sZero (m + t)) ∧
        φ (SchrodingerWitt.I (a + 1) (-1) sZero m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.I (a + 1) (-1) sZero (m + t)) ∧
        φ (SchrodingerWitt.Y (a + 1) (-1) sZero m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.Y (a + 1) (-1) sZero (m + t)) +
            (γ.sum fun t c ↦ c • SchrodingerWitt.I (a + 1) (-1) sZero
              (m + t + twoShift sZero)) := by
  let e := SchrodingerWitt.equivHalf a (-1)
  let φ' : SchrodingerWitt a (-1) sHalf →ₗ[ℂ] SchrodingerWitt a (-1) sHalf :=
    e.toLinearEquiv.toLinearMap.comp (φ.comp e.symm.toLinearEquiv.toLinearMap)
  obtain ⟨α, β, γ, h⟩ := halfDeriv_neg_one_half (isHalfDerivation_conj e hφ)
  refine ⟨α, β.mapDomain (· - 1), γ, fun m ↦ ?_⟩
  have hsymm : ∀ y : SchrodingerWitt a (-1) sHalf, e.symm y = e.symm.toLinearEquiv y :=
    fun _ ↦ rfl
  have hsum_L : ∀ (f : ℤ →₀ ℂ) (k : ℤ),
      e.symm (f.sum fun t c ↦ c • SchrodingerWitt.L a (-1) sHalf (k + t)) =
        f.sum fun t c ↦ c • SchrodingerWitt.L (a + 1) (-1) sZero (k + t) := fun f k ↦ by
    rw [hsymm, map_finsuppSum]
    refine Finsupp.sum_congr fun t _ ↦ ?_
    rw [map_smul, LieEquiv.coe_toLinearEquiv, SchrodingerWitt.equivHalf_symm_L]
  have hsum_I : ∀ (f : ℤ →₀ ℂ) (k : ℤ),
      e.symm (f.sum fun t c ↦ c • SchrodingerWitt.I a (-1) sHalf (k + t)) =
        f.sum fun t c ↦ c • SchrodingerWitt.I (a + 1) (-1) sZero (k + t - 1) := fun f k ↦ by
    rw [hsymm, map_finsuppSum]
    refine Finsupp.sum_congr fun t _ ↦ ?_
    rw [map_smul, LieEquiv.coe_toLinearEquiv, SchrodingerWitt.equivHalf_symm_I]
  have hsum_Y : ∀ (f : ℤ →₀ ℂ) (k : ℤ),
      e.symm (f.sum fun t c ↦ c • SchrodingerWitt.Y a (-1) sHalf (k + t)) =
        f.sum fun t c ↦ c • SchrodingerWitt.Y (a + 1) (-1) sZero (k + t) := fun f k ↦ by
    rw [hsymm, map_finsuppSum]
    refine Finsupp.sum_congr fun t _ ↦ ?_
    rw [map_smul, LieEquiv.coe_toLinearEquiv, SchrodingerWitt.equivHalf_symm_Y]
  have hβ_shift :
      (β.mapDomain (· - 1)).sum (fun t c ↦ c • SchrodingerWitt.I (a + 1) (-1) sZero (m + t)) =
        β.sum fun t c ↦ c • SchrodingerWitt.I (a + 1) (-1) sZero (m + t - 1) := by
    rw [Finsupp.sum_mapDomain_index
      (h := fun t c ↦ c • SchrodingerWitt.I (a + 1) (-1) sZero (m + t))
      (fun _ ↦ zero_smul ℂ _) (fun _ c₁ c₂ ↦ add_smul c₁ c₂ _)]
    refine Finsupp.sum_congr fun t _ ↦ ?_
    rw [show m + (t - 1) = m + t - 1 by omega]
  have hγ_shift : ∀ f : ℤ →₀ ℂ,
      e.symm (f.sum fun t c ↦ c • SchrodingerWitt.I a (-1) sHalf (m + t + 1)) =
        f.sum fun t c ↦
          c • SchrodingerWitt.I (a + 1) (-1) sZero (m + t + twoShift sZero) :=
    fun f ↦ by
      rw [hsymm, map_finsuppSum]
      refine Finsupp.sum_congr fun t _ ↦ ?_
      rw [map_smul, LieEquiv.coe_toLinearEquiv, SchrodingerWitt.equivHalf_symm_I,
        twoShift_sZero, add_zero, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · have hm := congrArg e.symm (h m).1
    have hL0 : e.symm (φ' (SchrodingerWitt.L a (-1) sHalf m)) =
        φ (SchrodingerWitt.L (a + 1) (-1) sZero m) := by
      dsimp only [φ', e]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LieEquiv.coe_toLinearEquiv, LieEquiv.coe_toLinearEquiv, SchrodingerWitt.equivHalf_symm_L,
        LieEquiv.symm_apply_apply]
    rw [hL0, hsymm, map_add, map_add, ← hsymm, ← hsymm, ← hsymm, hsum_L, hsum_I, hsum_Y,
      ← hβ_shift] at hm
    exact hm
  · have hm := congrArg e.symm (h (m + 1)).2.1
    have hI0 : e.symm (φ' (SchrodingerWitt.I a (-1) sHalf (m + 1))) =
        φ (SchrodingerWitt.I (a + 1) (-1) sZero m) := by
      dsimp only [φ', e]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LieEquiv.coe_toLinearEquiv, LieEquiv.coe_toLinearEquiv, SchrodingerWitt.equivHalf_symm_I,
        add_sub_cancel_right, LieEquiv.symm_apply_apply]
    rw [hI0, hsum_I] at hm
    rw [hm]
    refine Finsupp.sum_congr fun t _ ↦ ?_
    rw [show m + 1 + t - 1 = m + t by omega]
  · have hm := congrArg e.symm (h m).2.2
    have hY0 : e.symm (φ' (SchrodingerWitt.Y a (-1) sHalf m)) =
        φ (SchrodingerWitt.Y (a + 1) (-1) sZero m) := by
      dsimp only [φ', e]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LieEquiv.coe_toLinearEquiv, LieEquiv.coe_toLinearEquiv, SchrodingerWitt.equivHalf_symm_Y,
        LieEquiv.symm_apply_apply]
    rw [hY0, hsymm, map_add, ← hsymm, ← hsymm, hsum_Y, hγ_shift] at hm
    exact hm

/-- **Theorem `main2`** for arbitrary `s ∈ {0, 1/2}` (`main.tex:643-651`): every `1/2`-derivation
`φ` of `SchrodingerWitt a (-1) s` is given on the basis by three finitely supported families
`α, β, γ : ℤ →₀ ℂ`. -/
theorem halfDeriv_neg_one {a : ℂ} (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹})
    {φ : SchrodingerWitt a (-1) s →ₗ[ℂ] SchrodingerWitt a (-1) s}
    (hφ : IsHalfDerivation φ) :
    ∃ α β γ : ℤ →₀ ℂ, ∀ m : ℤ,
      φ (SchrodingerWitt.L a (-1) s m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.L a (-1) s (m + t)) +
            (β.sum fun t c ↦ c • SchrodingerWitt.I a (-1) s (m + t)) +
            (γ.sum fun t c ↦ c • SchrodingerWitt.Y a (-1) s (m + t)) ∧
        φ (SchrodingerWitt.I a (-1) s m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.I a (-1) s (m + t)) ∧
        φ (SchrodingerWitt.Y a (-1) s m) =
          (α.sum fun t c ↦ c • SchrodingerWitt.Y a (-1) s (m + t)) +
            (γ.sum fun t c ↦ c • SchrodingerWitt.I a (-1) s (m + t + twoShift s)) := by
  rcases s with ⟨sval, rfl | rfl⟩
  · have haux : ∀ (a₁ : ℂ), (a - 1) + 1 = a₁ →
        ∀ φ₁ : SchrodingerWitt a₁ (-1) sZero →ₗ[ℂ] SchrodingerWitt a₁ (-1) sZero,
          IsHalfDerivation φ₁ →
          ∃ α β γ : ℤ →₀ ℂ, ∀ m : ℤ,
            φ₁ (SchrodingerWitt.L a₁ (-1) sZero m) =
                (α.sum fun t c ↦ c • SchrodingerWitt.L a₁ (-1) sZero (m + t)) +
                  (β.sum fun t c ↦ c • SchrodingerWitt.I a₁ (-1) sZero (m + t)) +
                  (γ.sum fun t c ↦ c • SchrodingerWitt.Y a₁ (-1) sZero (m + t)) ∧
              φ₁ (SchrodingerWitt.I a₁ (-1) sZero m) =
                (α.sum fun t c ↦ c • SchrodingerWitt.I a₁ (-1) sZero (m + t)) ∧
              φ₁ (SchrodingerWitt.Y a₁ (-1) sZero m) =
                (α.sum fun t c ↦ c • SchrodingerWitt.Y a₁ (-1) sZero (m + t)) +
                  (γ.sum fun t c ↦ c • SchrodingerWitt.I a₁ (-1) sZero
                    (m + t + twoShift sZero)) := by
      rintro a₁ rfl ψ hψ
      exact halfDeriv_neg_one_zero hψ
    exact haux a (sub_add_cancel a 1) φ hφ
  · have htwo : twoShift (⟨(2 : ℂ)⁻¹, Or.inr rfl⟩ : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) = 1 :=
      twoShift_sHalf
    rw [htwo]
    exact halfDeriv_neg_one_half hφ

/-- Every `1/2`-derivation `φ` of `SchrodingerWitt a (-1) s` equals left multiplication in
`SchrodingerWitt.commMul` by `φ (L a (-1) s 0)`. -/
theorem exists_commMul_of_isHalfDerivation {a : ℂ}
    {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    {φ : SchrodingerWitt a (-1) s →ₗ[ℂ] SchrodingerWitt a (-1) s}
    (hφ : IsHalfDerivation φ) :
    φ = SchrodingerWitt.commMul (φ (SchrodingerWitt.L a (-1) s 0)) := by
  obtain ⟨α, β, γ, h⟩ := halfDeriv_neg_one s hφ
  let w : SchrodingerWitt a (-1) s :=
    (α.sum fun t c ↦ c • SchrodingerWitt.L a (-1) s t) +
      (β.sum fun t c ↦ c • SchrodingerWitt.I a (-1) s t) +
      (γ.sum fun t c ↦ c • SchrodingerWitt.Y a (-1) s t)
  have hcomm_sum : ∀ (f : ℤ →₀ ℂ) (g₁ : ℤ → SchrodingerWitt a (-1) s)
      (g₂ : SchrodingerWitt a (-1) s),
      SchrodingerWitt.commMul (f.sum fun t c ↦ c • g₁ t) g₂ =
        f.sum fun t c ↦ c • SchrodingerWitt.commMul (g₁ t) g₂ := fun f g₁ g₂ ↦ by
    rw [Finsupp.sum, LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [LinearMap.map_smul₂]
  have hφw : φ = SchrodingerWitt.commMul w := by
    refine SchrodingerWitt.linearMap_ext a (-1) s (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_)
    · rw [(h m).1]
      dsimp only [w]
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomm_sum, hcomm_sum,
        hcomm_sum]
      congr 1
      · congr 1
        · refine Finsupp.sum_congr fun t _ ↦ ?_
          rw [SchrodingerWitt.commMul_L_L, add_comm t m]
        · refine Finsupp.sum_congr fun t _ ↦ ?_
          rw [SchrodingerWitt.commMul_I_L, add_comm t m]
      · refine Finsupp.sum_congr fun t _ ↦ ?_
        rw [SchrodingerWitt.commMul_Y_L, add_comm t m]
    · rw [(h m).2.1]
      dsimp only [w]
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomm_sum, hcomm_sum,
        hcomm_sum]
      have hII : (β.sum fun t c ↦
          c • SchrodingerWitt.commMul (SchrodingerWitt.I a (-1) s t)
            (SchrodingerWitt.I a (-1) s m)) = 0 := by
        rw [Finsupp.sum]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [SchrodingerWitt.commMul_I_I, smul_zero]
      have hYI : (γ.sum fun t c ↦
          c • SchrodingerWitt.commMul (SchrodingerWitt.Y a (-1) s t)
            (SchrodingerWitt.I a (-1) s m)) = 0 := by
        rw [Finsupp.sum]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [SchrodingerWitt.commMul_Y_I, smul_zero]
      rw [hII, hYI, add_zero, add_zero]
      refine Finsupp.sum_congr fun t _ ↦ ?_
      rw [SchrodingerWitt.commMul_L_I, add_comm t m]
    · rw [(h m).2.2]
      dsimp only [w]
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomm_sum, hcomm_sum,
        hcomm_sum]
      have hIY : (β.sum fun t c ↦
          c • SchrodingerWitt.commMul (SchrodingerWitt.I a (-1) s t)
            (SchrodingerWitt.Y a (-1) s m)) = 0 := by
        rw [Finsupp.sum]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [SchrodingerWitt.commMul_I_Y, smul_zero]
      rw [hIY, add_zero]
      congr 1
      · refine Finsupp.sum_congr fun t _ ↦ ?_
        rw [SchrodingerWitt.commMul_L_Y, add_comm t m]
      · refine Finsupp.sum_congr fun t _ ↦ ?_
        rw [SchrodingerWitt.commMul_Y_Y, add_comm t m]
  have hw0 : SchrodingerWitt.commMul w (SchrodingerWitt.L a (-1) s 0) = w := by
    apply SchrodingerWitt.ext <;>
    · simp only [SchrodingerWitt.commMul_apply, SchrodingerWitt.L_lVal, SchrodingerWitt.L_iVal,
        SchrodingerWitt.L_yVal, ← AddMonoidAlgebra.one_def, one_mul, mul_one, mul_zero,
        zero_mul, add_zero, zero_add]
  have hφ0 : φ (SchrodingerWitt.L a (-1) s 0) = w := by
    rw [hφw, hw0]
  rw [hφ0]
  exact hφw

/-- A `ℂ`-linear endomorphism of `SchrodingerWitt a (-1) s` is a `1/2`-derivation if and only if
it is left multiplication by some element in `SchrodingerWitt.commMul`. -/
theorem isHalfDerivation_iff_exists_commMul {a : ℂ}
    {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}
    {φ : SchrodingerWitt a (-1) s →ₗ[ℂ] SchrodingerWitt a (-1) s} :
    IsHalfDerivation φ ↔
      ∃ w : SchrodingerWitt a (-1) s, φ = SchrodingerWitt.commMul w :=
  ⟨fun hφ ↦ ⟨φ (SchrodingerWitt.L a (-1) s 0), exists_commMul_of_isHalfDerivation hφ⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ SchrodingerWitt.isHalfDerivation_commMul w⟩

end NegOne

end Papers.arxiv_2405_11108
