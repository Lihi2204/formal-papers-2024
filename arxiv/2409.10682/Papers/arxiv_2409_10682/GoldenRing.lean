module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Golden Ring `ℤ[φ]`, the Hecke-5 Semigroup, and Trilinear Period Families

Algebraic foundation for Kontorovich and Zhang, *On the Local–Global Conjecture for Combinatorial
Period Lengths of Closed Billiards on the Regular Pentagon* (`arXiv:2409.10682`): the ring `ℤ[φ]`,
its real embedding and modular reductions `ℤ[φ]/(q)`, the Hecke-5 triangle group `Γ` and semigroup
`Γ⁺` in `SL₂(ℤ[φ])`, congruence subgroups and `Γ⁺ (mod q) = Γ (mod q)`, the combinatorial period
functional `ℒ`, strict positivity on `Γ⁺`, and the trilinear residue-class families.

## Main declarations

* `GoldenInt`, `phiInt`, `GoldenMod`, `phiMod`, `GoldenSL`, `GoldenSLMod`: canonical carriers.
* `goldenToReal`, `goldenToReal_injective`: injective real embedding `ℤ[φ] →+* ℝ`.
* `redMod`, `redSL`, `redModOfDvd`, `redSLOfDvd`, `redSLOfDvd_comp_redSL`: modular reductions.
* `matA`, `matB`, `matC`, `matD`, `matS`, `heckeSemigroup`, `heckeGroup`: Hecke-5 generators.
* `heckeGroup_eq_closure_gens`, `heckeGroup_eq_closure_semigroup`, `slTranspose`: group structure.
* `principalCongruenceG`, `principalCongruenceGamma`, `gammaMod`, `gammaPlusMod`,
  `gammaPlusMod_eq_gammaMod`: congruence subgroups and equality of modular reductions.
* `orbitVec`, `combEll`, `combCong`, `IsAsymmetricElement`, `combPeriod`, `IsAdmissible`,
  `even_combPeriod`, `one_le_combEll_of_mem_heckeSemigroup`,
  `two_le_combPeriod_of_mem_heckeSemigroup`: combinatorial period functional and positivity.
* `trilinearMat`, `bottomRow_matB_matA_matB`, `combEll_trilinearMat`,
  `combCong_trilinearMat_modEq`, `trilinear_case1_repaired`, `erratum1_case1_discrepancy`,
  `trilinear_case2`, `trilinear_case3`, `trilinear_case4`, `trilinear_case5`: trilinear families.

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`): Introduction and Section `sec:billiards`
(label `0606`), Section `sec:strongApprox`, and Section `sec:pfMain` (labels `eq:trilinearProd`,
`eq:trilinear`, `1550`, and the five residue-class families).

## Formalization Notes

In Section `sec:pfMain` of `arXiv:2409.10682` (`Submit.tex`), the first residue-class family
(`m = 5m' + 3`, `n = 5n' + 1`, `k = 1`) prints `5(25 m' n' + 6 m' + 13 n') + 20`, whereas direct
expansion of `3mnk + 2mn + m + k + 1` gives `5(25 m' n' + 6 m' + 15 n') + 20` (witnessed at
`m' = 0, n' = 1` in `erratum1_case1_discrepancy` and repaired in `trilinear_case1_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

open scoped Matrix QuadraticAlgebra

/-! ### Section 1: The ring `ℤ[φ]`, modular reductions, and `SL₂` groups -/

/-- The ring of golden integers `ℤ[φ]`, realized as `QuadraticAlgebra ℤ 1 1` where `φ² = 1 + φ`. -/
abbrev GoldenInt := QuadraticAlgebra ℤ 1 1

/-- The golden ratio generator `φ = ⟨0, 1⟩` in `ℤ[φ]`. -/
abbrev phiInt : GoldenInt := QuadraticAlgebra.omega

/-- The defining quadratic relation `φ² = 1 + φ` in `ℤ[φ]`. -/
theorem phiInt_sq : phiInt ^ 2 = 1 + phiInt := by
  ext <;> simp [sq]

/-- The quotient ring `ℤ[φ] / (q)` realized as `QuadraticAlgebra (ZMod q) 1 1`. -/
abbrev GoldenMod (q : ℕ) := QuadraticAlgebra (ZMod q) 1 1

/-- The image of `φ` in `ℤ[φ] / (q)`. -/
abbrev phiMod (q : ℕ) : GoldenMod q := QuadraticAlgebra.omega

/-- The defining quadratic relation `φ² = 1 + φ` in `ℤ[φ] / (q)`. -/
theorem phiMod_sq (q : ℕ) : phiMod q ^ 2 = 1 + phiMod q := by
  ext <;> simp [sq]

/-- The ambient arithmetic group `G = SL₂(ℤ[φ])`. -/
abbrev GoldenSL := Matrix.SpecialLinearGroup (Fin 2) GoldenInt

/-- The congruence ambient group `SL₂(ℤ[φ] / (q))`. -/
abbrev GoldenSLMod (q : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (GoldenMod q)

/-- The canonical real embedding `ℤ[φ] →+* ℝ` sending `φ` to `Real.goldenRatio`. -/
noncomputable def goldenToReal : GoldenInt →+* ℝ :=
  (QuadraticAlgebra.lift
    ⟨Real.goldenRatio, by
      rw [← sq, Real.goldenRatio_sq, one_zsmul, one_zsmul, add_comm]⟩).toRingHom

@[simp]
theorem goldenToReal_mk (a b : ℤ) :
    goldenToReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.goldenRatio := by
  simp [goldenToReal, QuadraticAlgebra.lift_apply_apply]

/-- The real embedding sends `phiInt` to `Real.goldenRatio`. -/
theorem goldenToReal_phiInt : goldenToReal phiInt = Real.goldenRatio := by
  rw [show phiInt = ⟨0, 1⟩ from rfl, goldenToReal_mk]
  simp

/-- The real embedding `ℤ[φ] →+* ℝ` is injective, by the irrationality of `Real.goldenRatio`. -/
theorem goldenToReal_injective : Function.Injective goldenToReal := by
  intro z w h
  have h0 : ((z.re - w.re : ℤ) : ℝ) + ((z.im - w.im : ℤ) : ℝ) * Real.goldenRatio = 0 := by
    have hz : goldenToReal z = (z.re : ℝ) + (z.im : ℝ) * Real.goldenRatio := goldenToReal_mk _ _
    have hw : goldenToReal w = (w.re : ℝ) + (w.im : ℝ) * Real.goldenRatio := goldenToReal_mk _ _
    push_cast
    linarith
  have him : z.im = w.im := by
    by_contra hne
    have hsub : ((z.im : ℝ) - (w.im : ℝ)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hne
    have hrat : Real.goldenRatio = ((-(z.re - w.re : ℤ) : ℚ) / (z.im - w.im : ℤ) : ℚ) := by
      push_cast
      push_cast at h0
      exact eq_div_of_mul_eq hsub (by linarith)
    exact Real.goldenRatio_irrational.ne_rat _ hrat
  have hre : z.re = w.re := by
    rw [him, sub_self, Int.cast_zero, zero_mul, add_zero] at h0
    exact sub_eq_zero.mp (by exact_mod_cast h0)
  exact QuadraticAlgebra.ext hre him

/-- The reduction ring homomorphism `ℤ[φ] →+* ℤ[φ] / (q)` reducing both coordinates modulo `q`. -/
def redMod (q : ℕ) : GoldenInt →+* GoldenMod q where
  toFun z := ⟨(z.re : ZMod q), (z.im : ZMod q)⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] theorem redMod_re (q : ℕ) (z : GoldenInt) : (redMod q z).re = (z.re : ZMod q) := rfl
@[simp] theorem redMod_im (q : ℕ) (z : GoldenInt) : (redMod q z).im = (z.im : ZMod q) := rfl

/-- Reduction modulo `q` maps `phiInt` to `phiMod q`. -/
theorem redMod_phiInt (q : ℕ) : redMod q phiInt = phiMod q := by
  ext <;> simp

/-- Reduction modulo `q` on `ℤ[φ]` is surjective. -/
theorem redMod_surjective (q : ℕ) : Function.Surjective (redMod q) := fun z ↦ by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective z.re
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective z.im
  exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

/-- The reduction group homomorphism `SL₂(ℤ[φ]) →* SL₂(ℤ[φ] / (q))`. -/
def redSL (q : ℕ) : GoldenSL →* GoldenSLMod q :=
  Matrix.SpecialLinearGroup.map (redMod q)

@[simp]
theorem redSL_apply_entry (q : ℕ) (γ : GoldenSL) (i j : Fin 2) :
    (redSL q γ).1 i j = redMod q (γ.1 i j) := rfl

/-- The transition ring homomorphism `ℤ[φ] / (n) →+* ℤ[φ] / (m)` induced by `m ∣ n`. -/
def redModOfDvd {m n : ℕ} (h : m ∣ n) : GoldenMod n →+* GoldenMod m where
  toFun z := ⟨ZMod.castHom h (ZMod m) z.re, ZMod.castHom h (ZMod m) z.im⟩
  map_one' := by
    ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_mul' _ _ := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, map_add, map_mul]
  map_zero' := by
    ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' _ _ := by
    ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]

@[simp]
theorem redModOfDvd_re {m n : ℕ} (h : m ∣ n) (z : GoldenMod n) :
    (redModOfDvd h z).re = ZMod.castHom h (ZMod m) z.re := rfl

@[simp]
theorem redModOfDvd_im {m n : ℕ} (h : m ∣ n) (z : GoldenMod n) :
    (redModOfDvd h z).im = ZMod.castHom h (ZMod m) z.im := rfl

/-- Reducing modulo `n` and then along `m ∣ n` equals reducing directly modulo `m`. -/
theorem redModOfDvd_comp_redMod {m n : ℕ} (h : m ∣ n) :
    (redModOfDvd h).comp (redMod n) = redMod m := by
  ext z <;> exact map_intCast (ZMod.castHom h (ZMod m)) _

/-- Transition homomorphisms `ℤ[φ] / (n) →+* ℤ[φ] / (m) →+* ℤ[φ] / (k)` compose functorially. -/
theorem redModOfDvd_comp_redModOfDvd {k m n : ℕ} (h1 : k ∣ m) (h2 : m ∣ n) :
    (redModOfDvd h1).comp (redModOfDvd h2) = redModOfDvd (dvd_trans h1 h2) := by
  ext z
  · exact DFunLike.congr_fun (ZMod.castHom_comp h1 h2) z.re
  · exact DFunLike.congr_fun (ZMod.castHom_comp h1 h2) z.im

/-- The transition group homomorphism `SL₂(ℤ[φ] / (n)) →* SL₂(ℤ[φ] / (m))` induced by `m ∣ n`. -/
def redSLOfDvd {m n : ℕ} (h : m ∣ n) : GoldenSLMod n →* GoldenSLMod m :=
  Matrix.SpecialLinearGroup.map (redModOfDvd h)

@[simp]
theorem redSLOfDvd_apply_entry {m n : ℕ} (h : m ∣ n) (g : GoldenSLMod n) (i j : Fin 2) :
    (redSLOfDvd h g).1 i j = redModOfDvd h (g.1 i j) := rfl

/-- Reduction on `SL₂(ℤ[φ])` is compatible with divisibility transition maps. -/
theorem redSLOfDvd_comp_redSL {m n : ℕ} (h : m ∣ n) :
    (redSLOfDvd h).comp (redSL n) = redSL m :=
  MonoidHom.ext fun γ ↦ Matrix.SpecialLinearGroup.ext _ _ fun i j ↦
    DFunLike.congr_fun (redModOfDvd_comp_redMod h) (γ.1 i j)

/-- Transition homomorphisms on `SL₂(ℤ[φ] / (·))` compose functorially. -/
theorem redSLOfDvd_comp_redSLOfDvd {k m n : ℕ} (h1 : k ∣ m) (h2 : m ∣ n) :
    (redSLOfDvd h1).comp (redSLOfDvd h2) = redSLOfDvd (dvd_trans h1 h2) :=
  MonoidHom.ext fun g ↦ Matrix.SpecialLinearGroup.ext _ _ fun i j ↦
    DFunLike.congr_fun (redModOfDvd_comp_redModOfDvd h1 h2) (g.1 i j)

/-! ### Section 2: Hecke-5 generators, semigroup `Γ⁺`, group `Γ`, and transpose -/

/-- Upper triangular unipotent generator `A = [[1, φ], [0, 1]]` of the Hecke-5 group. -/
def matA : GoldenSL :=
  ⟨Matrix.of ![![1, phiInt], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Lower triangular unipotent generator `B = [[1, 0], [φ, 1]]` of the Hecke-5 semigroup. -/
def matB : GoldenSL :=
  ⟨Matrix.of ![![1, 0], ![phiInt, 1]], by simp [Matrix.det_fin_two]⟩

/-- Semigroup generator `C = [[φ, φ], [1, φ]]` of `Γ⁺`. -/
def matC : GoldenSL :=
  ⟨Matrix.of ![![phiInt, phiInt], ![1, phiInt]], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one]
    rw [← sq, phiInt_sq, add_sub_cancel_right]⟩

/-- Semigroup generator `D = [[φ, 1], [φ, φ]]` of `Γ⁺`. -/
def matD : GoldenSL :=
  ⟨Matrix.of ![![phiInt, 1], ![phiInt, phiInt]], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    rw [← sq, phiInt_sq, add_sub_cancel_right]⟩

/-- Elliptic involution generator `S = [[0, -1], [1, 0]]` of the Hecke-5 group. -/
def matS : GoldenSL :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩

@[simp] theorem matA_coe : (matA : Matrix (Fin 2) (Fin 2) GoldenInt) =
    Matrix.of ![![1, phiInt], ![0, 1]] := rfl
@[simp] theorem matB_coe : (matB : Matrix (Fin 2) (Fin 2) GoldenInt) =
    Matrix.of ![![1, 0], ![phiInt, 1]] := rfl
@[simp] theorem matC_coe : (matC : Matrix (Fin 2) (Fin 2) GoldenInt) =
    Matrix.of ![![phiInt, phiInt], ![1, phiInt]] := rfl
@[simp] theorem matD_coe : (matD : Matrix (Fin 2) (Fin 2) GoldenInt) =
    Matrix.of ![![phiInt, 1], ![phiInt, phiInt]] := rfl
@[simp] theorem matS_coe : (matS : Matrix (Fin 2) (Fin 2) GoldenInt) =
    Matrix.of ![![0, -1], ![1, 0]] := rfl

/-- Exact generator relation `S⁻¹ A⁻¹ S = B`. -/
theorem matS_inv_mul_matA_inv_mul_matS : matS⁻¹ * matA⁻¹ * matS = matB := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]

/-- Exact generator relation `A S A = C`. -/
theorem matA_mul_matS_mul_matA : matA * matS * matA = matC := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact generator relation `B S⁻¹ B = D`. -/
theorem matB_mul_matS_inv_mul_matB : matB * matS⁻¹ * matB = matD := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]

/-- Exact generator relation `A⁻¹ C A⁻¹ = S`. -/
theorem matA_inv_mul_matC_mul_matA_inv : matA⁻¹ * matC * matA⁻¹ = matS := by
  rw [← matA_mul_matS_mul_matA]
  group

/-- The Hecke-5 submonoid `Γ⁺ = ⟨A, B, C, D⟩⁺` inside `SL₂(ℤ[φ])`. -/
def heckeSemigroup : Submonoid GoldenSL :=
  Submonoid.closure {matA, matB, matC, matD}

/-- The `(2, 5, ∞)` Hecke triangle group `Γ = ⟨A, S⟩` inside `SL₂(ℤ[φ])`. -/
def heckeGroup : Subgroup GoldenSL :=
  Subgroup.closure {matA, matS}

/-- `A ∈ Γ⁺`. -/
theorem matA_mem_heckeSemigroup : matA ∈ heckeSemigroup := Submonoid.subset_closure (by simp)
/-- `B ∈ Γ⁺`. -/
theorem matB_mem_heckeSemigroup : matB ∈ heckeSemigroup := Submonoid.subset_closure (by simp)
/-- `C ∈ Γ⁺`. -/
theorem matC_mem_heckeSemigroup : matC ∈ heckeSemigroup := Submonoid.subset_closure (by simp)
/-- `D ∈ Γ⁺`. -/
theorem matD_mem_heckeSemigroup : matD ∈ heckeSemigroup := Submonoid.subset_closure (by simp)

/-- `A ∈ Γ`. -/
theorem matA_mem_heckeGroup : matA ∈ heckeGroup := Subgroup.subset_closure (by simp)
/-- `S ∈ Γ`. -/
theorem matS_mem_heckeGroup : matS ∈ heckeGroup := Subgroup.subset_closure (by simp)

/-- `B ∈ Γ`. -/
theorem matB_mem_heckeGroup : matB ∈ heckeGroup := by
  rw [← matS_inv_mul_matA_inv_mul_matS]
  exact mul_mem (mul_mem (inv_mem matS_mem_heckeGroup) (inv_mem matA_mem_heckeGroup))
    matS_mem_heckeGroup

/-- `C ∈ Γ`. -/
theorem matC_mem_heckeGroup : matC ∈ heckeGroup := by
  rw [← matA_mul_matS_mul_matA]
  exact mul_mem (mul_mem matA_mem_heckeGroup matS_mem_heckeGroup) matA_mem_heckeGroup

/-- `D ∈ Γ`. -/
theorem matD_mem_heckeGroup : matD ∈ heckeGroup := by
  rw [← matB_mul_matS_inv_mul_matB]
  exact mul_mem (mul_mem matB_mem_heckeGroup (inv_mem matS_mem_heckeGroup)) matB_mem_heckeGroup

/-- The Hecke-5 group `Γ = ⟨A, S⟩` coincides with the subgroup generated by `{A, B, C, D}`. -/
theorem heckeGroup_eq_closure_gens :
    heckeGroup = Subgroup.closure ({matA, matB, matC, matD} : Set GoldenSL) := by
  apply le_antisymm
  · rw [heckeGroup, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · rw [← matA_inv_mul_matC_mul_matA_inv]
      have hA : matA ∈ Subgroup.closure ({matA, matB, matC, matD} : Set GoldenSL) :=
        Subgroup.subset_closure (by simp)
      have hC : matC ∈ Subgroup.closure ({matA, matB, matC, matD} : Set GoldenSL) :=
        Subgroup.subset_closure (by simp)
      exact mul_mem (mul_mem (inv_mem hA) hC) (inv_mem hA)
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact matA_mem_heckeGroup
    · exact matB_mem_heckeGroup
    · exact matC_mem_heckeGroup
    · exact matD_mem_heckeGroup

/-- Every element of `Γ⁺` lies in `Γ`. -/
theorem mem_heckeGroup_of_mem_heckeSemigroup {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) :
    γ ∈ heckeGroup := by
  have hle : heckeSemigroup ≤ heckeGroup.toSubmonoid := by
    rw [heckeSemigroup, Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact matA_mem_heckeGroup
    · exact matB_mem_heckeGroup
    · exact matC_mem_heckeGroup
    · exact matD_mem_heckeGroup
  exact hle hγ

/-- The Hecke-5 group `Γ` is the subgroup generated by the semigroup `Γ⁺`. -/
theorem heckeGroup_eq_closure_semigroup :
    heckeGroup = Subgroup.closure (heckeSemigroup : Set GoldenSL) := by
  apply le_antisymm
  · rw [heckeGroup_eq_closure_gens]
    exact Subgroup.closure_mono Submonoid.subset_closure
  · rw [Subgroup.closure_le]
    exact fun _ hγ ↦ mem_heckeGroup_of_mem_heckeSemigroup hγ

/-- Matrix transposition on `SL₂(ℤ[φ])`. -/
def slTranspose (M : GoldenSL) : GoldenSL :=
  M.transpose

@[simp]
theorem slTranspose_coe (M : GoldenSL) :
    (slTranspose M : Matrix (Fin 2) (Fin 2) GoldenInt) = (M : Matrix (Fin 2) (Fin 2) GoldenInt)ᵀ :=
  rfl

@[simp]
theorem slTranspose_one : slTranspose 1 = 1 := by
  ext i j <;> simp [Matrix.one_apply, eq_comm]

/-- Transposition reverses multiplication in `SL₂(ℤ[φ])`. -/
theorem slTranspose_mul (M N : GoldenSL) :
    slTranspose (M * N) = slTranspose N * slTranspose M :=
  Subtype.ext (Matrix.transpose_mul M.1 N.1)

@[simp]
theorem slTranspose_inv (M : GoldenSL) : slTranspose M⁻¹ = (slTranspose M)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← slTranspose_mul, mul_inv_cancel, slTranspose_one])

@[simp]
theorem slTranspose_pow (M : GoldenSL) (n : ℕ) : slTranspose (M ^ n) = slTranspose M ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', slTranspose_mul, ih, pow_succ]

@[simp]
theorem slTranspose_slTranspose (M : GoldenSL) : slTranspose (slTranspose M) = M :=
  Matrix.SpecialLinearGroup.ext _ _ fun _ _ ↦ rfl

@[simp] theorem slTranspose_matA : slTranspose matA = matB := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp
@[simp] theorem slTranspose_matB : slTranspose matB = matA := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp
@[simp] theorem slTranspose_matC : slTranspose matC = matD := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp
@[simp] theorem slTranspose_matD : slTranspose matD = matC := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp
@[simp] theorem slTranspose_matS : slTranspose matS = matS⁻¹ := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- The Hecke-5 semigroup `Γ⁺` is closed under matrix transposition. -/
theorem slTranspose_mem_heckeSemigroup {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) :
    slTranspose γ ∈ heckeSemigroup := by
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · simpa using matB_mem_heckeSemigroup
    · simpa using matA_mem_heckeSemigroup
    · simpa using matD_mem_heckeSemigroup
    · simpa using matC_mem_heckeSemigroup
  | one => simp
  | mul x y _ _ ihx ihy => rw [slTranspose_mul]; exact mul_mem ihy ihx

/-- The Hecke-5 group `Γ` is closed under matrix transposition. -/
theorem slTranspose_mem_heckeGroup {γ : GoldenSL} (hγ : γ ∈ heckeGroup) :
    slTranspose γ ∈ heckeGroup := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · simpa using matB_mem_heckeGroup
    · simpa using inv_mem matS_mem_heckeGroup
  | one => simp
  | mul x y _ _ ihx ihy => rw [slTranspose_mul]; exact mul_mem ihy ihx
  | inv x _ ihx => rw [slTranspose_inv]; exact inv_mem ihx

/-! ### Section 3: Congruence subgroups and modular reductions -/

/-- The principal congruence subgroup `G(q) = ker (SL₂(ℤ[φ]) → SL₂(ℤ[φ] / (q)))`. -/
def principalCongruenceG (q : ℕ) : Subgroup GoldenSL :=
  (redSL q).ker

/-- The principal congruence subgroup `Γ(q) = Γ ∩ G(q)` of the Hecke-5 group. -/
def principalCongruenceGamma (q : ℕ) : Subgroup GoldenSL :=
  heckeGroup ⊓ principalCongruenceG q

/-- The modular reduction subgroup `Γ (mod q) ≤ SL₂(ℤ[φ] / (q))`. -/
def gammaMod (q : ℕ) : Subgroup (GoldenSLMod q) :=
  heckeGroup.map (redSL q)

/-- The modular reduction submonoid `Γ⁺ (mod q) ≤ SL₂(ℤ[φ] / (q))`. -/
def gammaPlusMod (q : ℕ) : Submonoid (GoldenSLMod q) :=
  heckeSemigroup.map (redSL q)

@[simp]
theorem mem_principalCongruenceG_iff (q : ℕ) (γ : GoldenSL) :
    γ ∈ principalCongruenceG q ↔ redSL q γ = 1 := Iff.rfl

@[simp]
theorem mem_principalCongruenceGamma_iff (q : ℕ) (γ : GoldenSL) :
    γ ∈ principalCongruenceGamma q ↔ γ ∈ heckeGroup ∧ redSL q γ = 1 := Iff.rfl

@[simp]
theorem mem_gammaMod_iff (q : ℕ) (g : GoldenSLMod q) :
    g ∈ gammaMod q ↔ ∃ γ ∈ heckeGroup, redSL q γ = g := Subgroup.mem_map

@[simp]
theorem mem_gammaPlusMod_iff (q : ℕ) (g : GoldenSLMod q) :
    g ∈ gammaPlusMod q ↔ ∃ γ ∈ heckeSemigroup, redSL q γ = g := Submonoid.mem_map

/-- For every modulus `q ≥ 1`, the modular reductions of `Γ⁺` and `Γ` coincide, since every
element of the finite group `SL₂(ℤ[φ] / (q))` has finite order. -/
theorem gammaPlusMod_eq_gammaMod {q : ℕ} (hq : 1 ≤ q) :
    (gammaPlusMod q : Set (GoldenSLMod q)) = (gammaMod q : Set (GoldenSLMod q)) := by
  have : NeZero q := ⟨by omega⟩
  have : Finite (GoldenMod q) :=
    Finite.of_equiv (ZMod q × ZMod q) (QuadraticAlgebra.equivProd 1 1).symm
  ext g
  simp only [SetLike.mem_coe, mem_gammaPlusMod_iff, mem_gammaMod_iff]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, mem_heckeGroup_of_mem_heckeSemigroup hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    rw [heckeGroup_eq_closure_semigroup] at hγ
    suffices redSL q γ ∈ gammaPlusMod q by simpa only [mem_gammaPlusMod_iff] using this
    induction hγ using Subgroup.closure_induction with
    | mem x hx => exact Submonoid.mem_map.mpr ⟨x, hx, rfl⟩
    | one => simp
    | mul x y _ _ ihx ihy => rw [map_mul]; exact mul_mem ihx ihy
    | inv x _ ihx =>
      rw [map_inv]
      have hpos : 0 < orderOf (redSL q x) := (isOfFinOrder_of_finite (redSL q x)).orderOf_pos
      have hinv : (redSL q x)⁻¹ = (redSL q x) ^ (orderOf (redSL q x) - 1) :=
        (eq_inv_of_mul_eq_one_right (by
          rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one])).symm
      rw [hinv]
      exact pow_mem ihx _

/-! ### Section 4: Combinatorial period functional, positivity on `Γ⁺`, and admissibility -/

/-- The orbit vector `γ · (0, 1)ᵀ` in `ℤ[φ]²` associated to `γ ∈ SL₂(ℤ[φ])`. -/
def orbitVec (γ : GoldenSL) : Fin 2 → GoldenInt :=
  γ.1 *ᵥ ![0, 1]

@[simp]
theorem orbitVec_zero (γ : GoldenSL) : orbitVec γ 0 = γ.1 0 1 := by
  simp [orbitVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem orbitVec_one (γ : GoldenSL) : orbitVec γ 1 = γ.1 1 1 := by
  simp [orbitVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The orbit vector of `slTranspose γ` is the bottom row of `γ`. -/
theorem orbitVec_slTranspose_eq_bottomRow (γ : GoldenSL) :
    orbitVec (slTranspose γ) 0 = γ.1 1 0 ∧ orbitVec (slTranspose γ) 1 = γ.1 1 1 := by
  simp

/-- The half-period linear functional `ℓ(γ) = a + b + c + d` for
`γ · (0, 1)ᵀ = (a + bφ, c + dφ)`. -/
def combEll (γ : GoldenSL) : ℤ :=
  (orbitVec γ 0).re + (orbitVec γ 0).im + (orbitVec γ 1).re + (orbitVec γ 1).im

/-- Unfolding identity for `combEll`. -/
theorem combEll_def (γ : GoldenSL) :
    combEll γ = (orbitVec γ 0).re + (orbitVec γ 0).im + (orbitVec γ 1).re + (orbitVec γ 1).im :=
  rfl

/-- The mod-5 asymmetry discriminant `(d - b) + 2(c - a)` for
`γ · (0, 1)ᵀ = (a + bφ, c + dφ)`. -/
def combCong (γ : GoldenSL) : ℤ :=
  ((orbitVec γ 1).im - (orbitVec γ 0).im) + 2 * ((orbitVec γ 1).re - (orbitVec γ 0).re)

/-- Unfolding identity for `combCong`. -/
theorem combCong_def (γ : GoldenSL) :
    combCong γ = ((orbitVec γ 1).im - (orbitVec γ 0).im) +
      2 * ((orbitVec γ 1).re - (orbitVec γ 0).re) :=
  rfl

/-- Asymmetry predicate for `γ ∈ SL₂(ℤ[φ])`: the associated pentagonal billiard trajectory is
asymmetric iff `5 ∣ combCong γ`. -/
def IsAsymmetricElement (γ : GoldenSL) : Prop :=
  (5 : ℤ) ∣ combCong γ

/-- Decidability of `IsAsymmetricElement`. -/
instance instDecidableIsAsymmetricElement (γ : GoldenSL) : Decidable (IsAsymmetricElement γ) :=
  Int.decidableDvd 5 (combCong γ)

/-- Characterization of `IsAsymmetricElement` as divisibility by `5`. -/
theorem isAsymmetricElement_iff (γ : GoldenSL) : IsAsymmetricElement γ ↔ (5 : ℤ) ∣ combCong γ :=
  Iff.rfl

/-- The combinatorial period functional `ℒ(γ)`: `2ℓ(γ)` when `γ` is asymmetric and `10ℓ(γ)`
otherwise. -/
def combPeriod (γ : GoldenSL) : ℤ :=
  if IsAsymmetricElement γ then 2 * combEll γ else 10 * combEll γ

/-- On asymmetric elements, `ℒ(γ) = 2ℓ(γ)`. -/
theorem combPeriod_of_isAsymmetric {γ : GoldenSL} (h : IsAsymmetricElement γ) :
    combPeriod γ = 2 * combEll γ := by
  simp [combPeriod, h]

/-- On symmetric elements, `ℒ(γ) = 10ℓ(γ)`. -/
theorem combPeriod_of_not_isAsymmetric {γ : GoldenSL} (h : ¬ IsAsymmetricElement γ) :
    combPeriod γ = 10 * combEll γ := by
  simp [combPeriod, h]

/-- An integer `n` is locally admissible if it lies in `ℒ(Γ⁺) (mod q)` for every `q ≥ 1`. -/
def IsAdmissible (n : ℤ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ γ ∈ heckeSemigroup, combPeriod γ ≡ n [ZMOD (q : ℤ)]

/-- Every combinatorial period value `ℒ(γ)` is even. -/
theorem even_combPeriod (γ : GoldenSL) : Even (combPeriod γ) := by
  by_cases h : IsAsymmetricElement γ
  · rw [combPeriod_of_isAsymmetric h]; exact ⟨combEll γ, by ring⟩
  · rw [combPeriod_of_not_isAsymmetric h]; exact ⟨5 * combEll γ, by ring⟩

/-- Coordinatewise nonnegativity in `ℤ[φ]`: `a + bφ` has `a ≥ 0` and `b ≥ 0`. -/
def IsNonnegGoldenInt (z : GoldenInt) : Prop :=
  0 ≤ z.re ∧ 0 ≤ z.im

/-- `0 ∈ ℤ[φ]` is coordinatewise nonnegative. -/
theorem isNonnegGoldenInt_zero : IsNonnegGoldenInt 0 := ⟨le_rfl, le_rfl⟩
/-- `1 ∈ ℤ[φ]` is coordinatewise nonnegative. -/
theorem isNonnegGoldenInt_one : IsNonnegGoldenInt 1 := ⟨zero_le_one, le_rfl⟩
/-- `φ ∈ ℤ[φ]` is coordinatewise nonnegative. -/
theorem isNonnegGoldenInt_phiInt : IsNonnegGoldenInt phiInt := ⟨le_rfl, zero_le_one⟩

/-- Coordinatewise nonnegativity in `ℤ[φ]` is closed under addition. -/
theorem isNonnegGoldenInt_add {z w : GoldenInt}
    (hz : IsNonnegGoldenInt z) (hw : IsNonnegGoldenInt w) : IsNonnegGoldenInt (z + w) :=
  ⟨add_nonneg hz.1 hw.1, add_nonneg hz.2 hw.2⟩

/-- Coordinatewise nonnegativity in `ℤ[φ]` is closed under multiplication. -/
theorem isNonnegGoldenInt_mul {z w : GoldenInt}
    (hz : IsNonnegGoldenInt z) (hw : IsNonnegGoldenInt w) : IsNonnegGoldenInt (z * w) := by
  rcases hz with ⟨hz1, hz2⟩
  rcases hw with ⟨hw1, hw2⟩
  refine ⟨?_, ?_⟩
  · change 0 ≤ z.re * w.re + 1 * z.im * w.im; positivity
  · change 0 ≤ z.re * w.im + z.im * w.re + 1 * z.im * w.im; positivity

/-- Every entry of every matrix in `Γ⁺` is coordinatewise nonnegative in `ℤ[φ]`. -/
theorem isNonnegGoldenInt_entry_of_mem_heckeSemigroup {γ : GoldenSL}
    (hγ : γ ∈ heckeSemigroup) (i j : Fin 2) : IsNonnegGoldenInt (γ.1 i j) := by
  induction hγ using Submonoid.closure_induction generalizing i j with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [isNonnegGoldenInt_zero, isNonnegGoldenInt_one, isNonnegGoldenInt_phiInt]
  | one =>
    fin_cases i <;> fin_cases j <;> simp [isNonnegGoldenInt_zero, isNonnegGoldenInt_one]
  | mul x y _ _ ihx ihy =>
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact isNonnegGoldenInt_add
      (isNonnegGoldenInt_mul (ihx i 0) (ihy 0 j))
      (isNonnegGoldenInt_mul (ihx i 1) (ihy 1 j))

/-- For every `γ ∈ Γ⁺`, the lower-right entry has coordinate sum at least `1`, since `det γ = 1`
forbids `γ_{1,1} = 0` when all entries are coordinatewise nonnegative. -/
theorem one_le_entry_one_one_sum_of_mem_heckeSemigroup {γ : GoldenSL}
    (hγ : γ ∈ heckeSemigroup) : 1 ≤ (γ.1 1 1).re + (γ.1 1 1).im := by
  have h11 := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 1 1
  by_contra hlt
  have hre0 : (γ.1 1 1).re = 0 := by linarith [h11.1, h11.2]
  have him0 : (γ.1 1 1).im = 0 := by linarith [h11.1, h11.2]
  have hzero : γ.1 1 1 = 0 := QuadraticAlgebra.ext hre0 him0
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two, γ.2]
  rw [hzero, mul_zero, zero_sub] at hdet
  have hprod := isNonnegGoldenInt_mul
    (isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 0 1)
    (isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 1 0)
  have hre : (-(γ.1 0 1 * γ.1 1 0)).re = (1 : GoldenInt).re := congrArg QuadraticAlgebra.re hdet
  simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at hre
  linarith [hprod.1]

/-- For every `γ ∈ Γ⁺`, the half-period linear functional satisfies `1 ≤ ℓ(γ)`. -/
theorem one_le_combEll_of_mem_heckeSemigroup {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) :
    1 ≤ combEll γ := by
  have h01 := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 0 1
  have h11 := one_le_entry_one_one_sum_of_mem_heckeSemigroup hγ
  rw [combEll_def, orbitVec_zero, orbitVec_one]
  linarith [h01.1, h01.2]

/-- For every `γ ∈ Γ⁺`, the combinatorial period satisfies `2 ≤ ℒ(γ)`. -/
theorem two_le_combPeriod_of_mem_heckeSemigroup {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) :
    2 ≤ combPeriod γ := by
  have hell := one_le_combEll_of_mem_heckeSemigroup hγ
  by_cases h : IsAsymmetricElement γ
  · rw [combPeriod_of_isAsymmetric h]; linarith
  · rw [combPeriod_of_not_isAsymmetric h]; linarith

/-! ### Section 5: Trilinear formula, five residue-class families, and Erratum 1 -/

/-- Explicit formula for positive powers `A^n = [[1, nφ], [0, 1]]`. -/
theorem matA_pow (n : ℕ) : (matA ^ n).1 = Matrix.of ![![1, ⟨0, (n : ℤ)⟩], ![0, 1]] := by
  induction n with
  | zero => ext i j <;> fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    ext i j <;> rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih] <;>
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Explicit formula for positive powers `B^m = [[1, 0], [mφ, 1]]`. -/
theorem matB_pow (m : ℕ) : (matB ^ m).1 = Matrix.of ![![1, 0], ![⟨0, (m : ℤ)⟩, 1]] := by
  have h : matB ^ m = slTranspose (matA ^ m) := by rw [slTranspose_pow, slTranspose_matA]
  rw [h, slTranspose_coe, matA_pow]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- The trilinear semigroup word `A^k B^n A^m ∈ Γ⁺`, equal to `(B^m A^n B^k)ᵀ`. -/
def trilinearMat (m n k : ℕ) : GoldenSL :=
  matA ^ k * matB ^ n * matA ^ m

/-- Every trilinear word `A^k B^n A^m` lies in `Γ⁺`. -/
theorem trilinearMat_mem_heckeSemigroup (m n k : ℕ) : trilinearMat m n k ∈ heckeSemigroup :=
  mul_mem (mul_mem (pow_mem matA_mem_heckeSemigroup k) (pow_mem matB_mem_heckeSemigroup n))
    (pow_mem matA_mem_heckeSemigroup m)

/-- Transposing `B^m A^n B^k` yields `trilinearMat m n k = A^k B^n A^m`. -/
theorem slTranspose_matB_matA_matB (m n k : ℕ) :
    slTranspose (matB ^ m * matA ^ n * matB ^ k) = trilinearMat m n k := by
  rw [trilinearMat, slTranspose_mul, slTranspose_mul, slTranspose_pow, slTranspose_pow,
    slTranspose_pow, slTranspose_matA, slTranspose_matB, mul_assoc]

/-- The bottom row of `B^m A^n B^k` equals `(mnk + (2mnk + m + k)φ, mn + 1 + mn φ)`. -/
theorem bottomRow_matB_matA_matB (m n k : ℕ) :
    (matB ^ m * matA ^ n * matB ^ k).1 1 0 =
        ⟨(m : ℤ) * n * k, 2 * (m : ℤ) * n * k + m + k⟩ ∧
      (matB ^ m * matA ^ n * matB ^ k).1 1 1 = ⟨(m : ℤ) * n + 1, (m : ℤ) * n⟩ := by
  constructor
  · simp only [Matrix.SpecialLinearGroup.coe_mul, matA_pow, matB_pow, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ext <;> simp; ring
  · simp only [Matrix.SpecialLinearGroup.coe_mul, matA_pow, matB_pow, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ext <;> simp

/-- The orbit vector of `trilinearMat m n k` equals the bottom row of `B^m A^n B^k`. -/
theorem orbitVec_trilinearMat (m n k : ℕ) :
    orbitVec (trilinearMat m n k) 0 = ⟨(m : ℤ) * n * k, 2 * (m : ℤ) * n * k + m + k⟩ ∧
      orbitVec (trilinearMat m n k) 1 = ⟨(m : ℤ) * n + 1, (m : ℤ) * n⟩ := by
  rw [← slTranspose_matB_matA_matB]
  simpa only [orbitVec_slTranspose_eq_bottomRow] using bottomRow_matB_matA_matB m n k

/-- The ternary cubic formula `ℓ(A^k B^n A^m) = 3mnk + 2mn + m + k + 1`. -/
theorem combEll_trilinearMat (m n k : ℕ) :
    combEll (trilinearMat m n k) = 3 * (m : ℤ) * n * k + 2 * (m : ℤ) * n + m + k + 1 := by
  rcases orbitVec_trilinearMat m n k with ⟨h0, h1⟩
  rw [combEll_def, h0, h1]
  simp only
  ring

/-- The asymmetry discriminant satisfies
`combCong (A^k B^n A^m) ≡ mnk + 3mn - m - k + 2 (mod 5)`. -/
theorem combCong_trilinearMat_modEq (m n k : ℕ) :
    combCong (trilinearMat m n k) ≡
      (m : ℤ) * n * k + 3 * (m : ℤ) * n - m - k + 2 [ZMOD 5] := by
  rcases orbitVec_trilinearMat m n k with ⟨h0, h1⟩
  rw [Int.modEq_iff_dvd, combCong_def, h0, h1]
  refine ⟨(m : ℤ) * n * k, ?_⟩
  simp only
  ring

private lemma isAsymmetric_trilinear_of_dvd {m n k : ℕ}
    (h : (5 : ℤ) ∣ (m : ℤ) * n * k + 3 * (m : ℤ) * n - m - k + 2) :
    IsAsymmetricElement (trilinearMat m n k) := by
  rw [isAsymmetricElement_iff, ← Int.modEq_zero_iff_dvd]
  exact (combCong_trilinearMat_modEq m n k).trans (Int.modEq_zero_iff_dvd.mpr h)

/-- First asymmetric residue-class family (`ℓ ≡ 0 mod 5`, with the repaired `n'` coefficient `15`):
for `m = 5m' + 3`, `n = 5n' + 1`, `k = 1`, `trilinearMat m n k` is asymmetric and has
`ℓ = 5(25 m' n' + 6 m' + 15 n') + 20`. -/
theorem trilinear_case1_repaired (m' n' : ℕ) :
    IsAsymmetricElement (trilinearMat (5 * m' + 3) (5 * n' + 1) 1) ∧
      combEll (trilinearMat (5 * m' + 3) (5 * n' + 1) 1) =
        5 * (25 * (m' : ℤ) * n' + 6 * m' + 15 * n') + 20 := by
  refine ⟨isAsymmetric_trilinear_of_dvd ⟨20 * (m' : ℤ) * n' + 3 * m' + 12 * n' + 2, ?_⟩, ?_⟩
  · push_cast; ring
  · rw [combEll_trilinearMat]; push_cast; ring

/-- Concrete counterexample for the first residue-class family typo in `Submit.tex`:
at `m' = 0, n' = 1` (`m = 3, n = 6, k = 1`), the true value `ℓ(3, 6, 1)` is `95`, which differs
from `5(25 · 0 · 1 + 6 · 0 + 13 · 1) + 20 = 85`. -/
theorem erratum1_case1_discrepancy :
    combEll (trilinearMat 3 6 1) = 95 ∧
      combEll (trilinearMat 3 6 1) ≠ 5 * (25 * (0 : ℤ) * 1 + 6 * 0 + 13 * 1) + 20 := by
  have hval : combEll (trilinearMat 3 6 1) = 95 := by rw [combEll_trilinearMat]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Second asymmetric residue-class family (`ℓ ≡ 1 mod 5`): for `m = 5m' + 4`, `n = 5n' + 3`,
`k = 1`, `trilinearMat m n k` is asymmetric and has `ℓ = 5(25 m' n' + 16 m' + 20 n') + 66`. -/
theorem trilinear_case2 (m' n' : ℕ) :
    IsAsymmetricElement (trilinearMat (5 * m' + 4) (5 * n' + 3) 1) ∧
      combEll (trilinearMat (5 * m' + 4) (5 * n' + 3) 1) =
        5 * (25 * (m' : ℤ) * n' + 16 * m' + 20 * n') + 66 := by
  refine ⟨isAsymmetric_trilinear_of_dvd ⟨20 * (m' : ℤ) * n' + 11 * m' + 16 * n' + 9, ?_⟩, ?_⟩
  · push_cast; ring
  · rw [combEll_trilinearMat]; push_cast; ring

/-- Third asymmetric residue-class family (`ℓ ≡ 2 mod 5`): for `m = 5m' + 1`, `n = 5n' + 2`,
`k = 3`, `trilinearMat m n k` is asymmetric and has `ℓ = 5(55 m' n' + 23 m' + 11 n') + 27`. -/
theorem trilinear_case3 (m' n' : ℕ) :
    IsAsymmetricElement (trilinearMat (5 * m' + 1) (5 * n' + 2) 3) ∧
      combEll (trilinearMat (5 * m' + 1) (5 * n' + 2) 3) =
        5 * (55 * (m' : ℤ) * n' + 23 * m' + 11 * n') + 27 := by
  refine ⟨isAsymmetric_trilinear_of_dvd ⟨30 * (m' : ℤ) * n' + 11 * m' + 6 * n' + 2, ?_⟩, ?_⟩
  · push_cast; ring
  · rw [combEll_trilinearMat]; push_cast; ring

/-- Fourth asymmetric residue-class family (`ℓ ≡ 3 mod 5`): for `m = 5m' + 1`, `n = 5n' + 3`,
`k = 0`, `trilinearMat m n k` is asymmetric and has `ℓ = 5(10 m' n' + 7 m' + 2 n') + 8`. -/
theorem trilinear_case4 (m' n' : ℕ) :
    IsAsymmetricElement (trilinearMat (5 * m' + 1) (5 * n' + 3) 0) ∧
      combEll (trilinearMat (5 * m' + 1) (5 * n' + 3) 0) =
        5 * (10 * (m' : ℤ) * n' + 7 * m' + 2 * n') + 8 := by
  refine ⟨isAsymmetric_trilinear_of_dvd ⟨15 * (m' : ℤ) * n' + 8 * m' + 3 * n' + 2, ?_⟩, ?_⟩
  · push_cast; ring
  · rw [combEll_trilinearMat]; push_cast; ring

/-- Fifth asymmetric residue-class family (`ℓ ≡ 4 mod 5`): for `m = 5m' + 2`, `n = 5n' + 2`,
`k = 1`, `trilinearMat m n k` is asymmetric and has `ℓ = 5(25 m' n' + 11 m' + 10 n') + 24`. -/
theorem trilinear_case5 (m' n' : ℕ) :
    IsAsymmetricElement (trilinearMat (5 * m' + 2) (5 * n' + 2) 1) ∧
      combEll (trilinearMat (5 * m' + 2) (5 * n' + 2) 1) =
        5 * (25 * (m' : ℤ) * n' + 11 * m' + 10 * n') + 24 := by
  refine ⟨isAsymmetric_trilinear_of_dvd ⟨20 * (m' : ℤ) * n' + 7 * m' + 8 * n' + 3, ?_⟩, ?_⟩
  · push_cast; ring
  · rw [combEll_trilinearMat]; push_cast; ring

end Papers.arxiv_2409_10682
