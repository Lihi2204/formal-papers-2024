module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Apruzzi, Sakura Schafer-Nameki,
   Alison Warman, "Non-Invertible Symmetries in 6d from Green-Schwarz Automorphisms",
   arXiv:2411.09674 (v1), https://arxiv.org/abs/2411.09674v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import PaperLib.AlgebraicTopology.CharacteristicClass.StiefelWhitney
public import PaperLib.AlgebraicTopology.Duality.PoincareDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2411_09674.CartanAndWeyl
public import Papers.arxiv_2411_09674.CollarAndFourier
public import TauCeti.Algebra.Homology.Monoidal.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Basic

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# 7d SymTFT, Wu Class Shift, $D_3^{(I)} / D_6^{(I)} / T_6$ Defect Algebra, and $S_3$ Action

Formalization of Sections 4.1–4.2.1 (with Figures `fig:GS2_GS3_SymTFT`, `fig:D3_D6`,
`fig:D3_T6`) and Appendix B.1 of Apruzzi, Schafer-Nameki, and Warman (`arXiv:2411.09674v1`):
7d $K_{\mathfrak{so}(8)}$ Chern–Simons EOMs and `eq:GS2C` repair; Wu class $v_4 = w_4 + w_2^2$
and $S^{(I,J)}$ spin shift; quadratic refinements of closed 6-manifold mod-2 intersection
pairings; and the $D_3^{(I)}$, $D_6^{(I)}$, $T_6$, $\overline{T}_6$ defect algebra and $S_3$
representation.
-/

public section

noncomputable section

open CategoryTheory Matrix TauCeti TauCeti.IntegralLattice AlgebraicTopology

namespace Papers.arxiv_2411_09674

/-! ## 1. 7d $K_{\mathfrak{so}(8)}$ Chern–Simons Theory, Holonomy, EOMs, and `eq:GS2C` Repair -/

section SevenDimCS

/-- The $D_4$ Cartan matrix $K_{\mathfrak{so}(8)}$ reindexed so the trivalent node is index `0`
and outer nodes `{S, C, V}` are `1, 2, 3` (eq. (4.6)). -/
@[expose] def so8CartanMatrixCenterZero : Matrix (Fin 4) (Fin 4) ℤ :=
  so8CartanMatrix.reindex (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1)

/-- Defining equation of `so8CartanMatrixCenterZero`. -/
theorem so8CartanMatrixCenterZero_def : so8CartanMatrixCenterZero =
    so8CartanMatrix.reindex (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1) := rfl

/-- Explicit matrix entries of `so8CartanMatrixCenterZero` matching eq. (4.6). -/
theorem so8CartanMatrixCenterZero_eq_matrix : so8CartanMatrixCenterZero =
    !![2, -1, -1, -1; -1, 2, 0, 0; -1, 0, 2, 0; -1, 0, 0, 2] := by
  rw [so8CartanMatrixCenterZero_def, so8CartanMatrix_eq_cartanMatrix_D]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Symmetry of `so8CartanMatrixCenterZero`. -/
theorem so8CartanMatrixCenterZero_isSymm : so8CartanMatrixCenterZero.IsSymm := by
  rw [so8CartanMatrixCenterZero_eq_matrix]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Every diagonal entry of `so8CartanMatrixCenterZero` is even (`2`). -/
theorem so8CartanMatrixCenterZero_diag_even :
    ∀ i : Fin 4, Even (so8CartanMatrixCenterZero i i) := fun i ↦ by
  rw [so8CartanMatrixCenterZero_eq_matrix]; fin_cases i <;> exact even_two

/-- Determinant of `so8CartanMatrixCenterZero` is `4`. -/
theorem so8CartanMatrixCenterZero_det : so8CartanMatrixCenterZero.det = 4 := by
  rw [so8CartanMatrixCenterZero_def, Matrix.det_reindex_self _ so8CartanMatrix,
    so8CartanMatrix_det]

private def swapZeroOneZ : (Fin 4 → ℤ) ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun v := v ∘ Equiv.swap (0 : Fin 4) 1; invFun v := v ∘ Equiv.swap (0 : Fin 4) 1
  left_inv v := (by ext i; simp); right_inv v := (by ext i; simp)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma swapZeroOneZ_mulVec (w : Fin 4 → ℤ) :
    swapZeroOneZ (so8CartanMatrixCenterZero *ᵥ w) = so8CartanMatrix *ᵥ swapZeroOneZ w := by
  ext i; simp only [swapZeroOneZ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, so8CartanMatrixCenterZero_def, Matrix.mulVec, dotProduct]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Equiv.sum_comp (Equiv.swap (0 : Fin 4) 1)
    fun j ↦ so8CartanMatrix i j * w (Equiv.swap (0 : Fin 4) 1 j))
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma swapZeroOneZ_self (v : Fin 4 → ℤ) : swapZeroOneZ (swapZeroOneZ v) = v := by
  ext i; simp [swapZeroOneZ]

private lemma swapZeroOneZ_mem_iff (v : Fin 4 → ℤ) :
    swapZeroOneZ v ∈ defectSubmodule so8CartanMatrix ↔
      v ∈ defectSubmodule so8CartanMatrixCenterZero := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨swapZeroOneZ w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨swapZeroOneZ w, ?_⟩⟩
  · rw [mulVecLin_apply] at hw ⊢
    rw [← swapZeroOneZ_self (so8CartanMatrixCenterZero *ᵥ swapZeroOneZ w),
      swapZeroOneZ_mulVec, swapZeroOneZ_self, hw, swapZeroOneZ_self]
  · rw [mulVecLin_apply, ← swapZeroOneZ_mulVec]; exact congrArg swapZeroOneZ hw

/-- Additive equivalence `MatrixDefectGroup so8CartanMatrixCenterZero ≃+
MatrixDefectGroup so8CartanMatrix` induced by swapping indices `0` and `1`. -/
def matrixDefectGroupCenterZeroEquiv :
    MatrixDefectGroup so8CartanMatrixCenterZero ≃+ MatrixDefectGroup so8CartanMatrix where
  toFun := Submodule.mapQ _ _ (swapZeroOneZ : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ))
    fun v hv ↦ Submodule.mem_comap.mpr ((swapZeroOneZ_mem_iff v).mpr hv)
  invFun := Submodule.mapQ _ _ (swapZeroOneZ : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ)) fun v hv ↦
    Submodule.mem_comap.mpr ((swapZeroOneZ_mem_iff _).mp (by dsimp; rwa [swapZeroOneZ_self]))
  left_inv x := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (swapZeroOneZ (swapZeroOneZ v)) = _; rw [swapZeroOneZ_self]
  right_inv x := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (swapZeroOneZ (swapZeroOneZ v)) = _; rw [swapZeroOneZ_self]
  map_add' := map_add _

private lemma matrixDefectGroupCenterZeroEquiv_mk (v : Fin 4 → ℤ) :
    matrixDefectGroupCenterZeroEquiv (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (swapZeroOneZ v) := rfl

private lemma rawBilin_centerZero (u v : Fin 4 → ℤ) :
    (fun i ↦ ((swapZeroOneZ u) i : ℚ)) ⬝ᵥ ((so8CartanMatrix.map (Int.castRingHom ℚ))⁻¹ *ᵥ
        fun i ↦ ((swapZeroOneZ v) i : ℚ)) = (fun i ↦ (u i : ℚ)) ⬝ᵥ
      ((so8CartanMatrixCenterZero.map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i ↦ (v i : ℚ)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let K₁ := (so8CartanMatrix.map (Int.castRingHom ℚ))⁻¹
  let K₀ := (so8CartanMatrixCenterZero.map (Int.castRingHom ℚ))⁻¹
  have hc : (K₁ *ᵥ fun i ↦ (v (σ i) : ℚ)) = fun i ↦ (K₀ *ᵥ fun j ↦ (v j : ℚ)) (σ i) := by
    ext i; rw [show K₀ = K₁.reindex σ σ by rw [← Matrix.inv_reindex]; rfl]
    simp only [Matrix.mulVec, dotProduct]
    exact (Equiv.sum_comp σ fun j ↦ K₁ i j * (v (σ j) : ℚ)).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.reindex_apply, σ])
  change (fun i ↦ (u (σ i) : ℚ)) ⬝ᵥ (K₁ *ᵥ fun i ↦ (v (σ i) : ℚ)) = _
  rw [hc]; exact Equiv.sum_comp σ fun i ↦ (u i : ℚ) * (K₀ *ᵥ fun j ↦ (v j : ℚ)) i

/-- `matrixDefectGroupCenterZeroEquiv` preserves `defectSpin`. -/
theorem defectSpin_matrixDefectGroupCenterZeroEquiv
    (x : MatrixDefectGroup so8CartanMatrixCenterZero) :
    defectSpin so8CartanMatrix_isSymm so8CartanMatrix_diag_even
        (by rw [so8CartanMatrix_det]; norm_num) (matrixDefectGroupCenterZeroEquiv x) =
      defectSpin so8CartanMatrixCenterZero_isSymm so8CartanMatrixCenterZero_diag_even
        (by rw [so8CartanMatrixCenterZero_det]; norm_num) x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [matrixDefectGroupCenterZeroEquiv_mk, defectSpin_mk, defectSpin_mk, rawBilin_centerZero]

/-- `matrixDefectGroupCenterZeroEquiv` preserves `defectBraiding`. -/
theorem defectBraiding_matrixDefectGroupCenterZeroEquiv
    (x y : MatrixDefectGroup so8CartanMatrixCenterZero) :
    defectBraiding so8CartanMatrix_isSymm (by rw [so8CartanMatrix_det]; norm_num)
        (matrixDefectGroupCenterZeroEquiv x) (matrixDefectGroupCenterZeroEquiv y) =
      defectBraiding so8CartanMatrixCenterZero_isSymm
        (by rw [so8CartanMatrixCenterZero_det]; norm_num) x y := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [matrixDefectGroupCenterZeroEquiv_mk, matrixDefectGroupCenterZeroEquiv_mk,
    defectBraiding_mk, defectBraiding_mk, rawBilin_centerZero]

/-- In `MatrixDefectGroup so8CartanMatrixCenterZero`, `[e₀] = 0`, `[e₁]+[e₂]+[e₃] = 0`, and
outer generators have spin `1/2` and mutual braiding `1/2` (eqs. (4.6)–(4.9)). -/
theorem so8CartanMatrixCenterZero_generators :
    (Submodule.Quotient.mk (Pi.single 0 1) : MatrixDefectGroup so8CartanMatrixCenterZero) = 0 ∧
    (Submodule.Quotient.mk (Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) :
      MatrixDefectGroup so8CartanMatrixCenterZero) = 0 ∧
    (∀ i ∈ ({1, 2, 3} : Finset (Fin 4)),
      defectSpin so8CartanMatrixCenterZero_isSymm so8CartanMatrixCenterZero_diag_even
        (by rw [so8CartanMatrixCenterZero_det]; norm_num)
        (Submodule.Quotient.mk (Pi.single i 1)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ∧
    (∀ i ∈ ({1, 2, 3} : Finset (Fin 4)), ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      defectBraiding so8CartanMatrixCenterZero_isSymm
        (by rw [so8CartanMatrixCenterZero_det]; norm_num)
        (Submodule.Quotient.mk (Pi.single i 1))
        (Submodule.Quotient.mk (Pi.single j 1)) =
        if i = j then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) := by
  have hKinv : (so8CartanMatrixCenterZero.map (Int.castRingHom ℚ))⁻¹ =
      !![2, 1, 1, 1; 1, 1, 1 / 2, 1 / 2; 1, 1 / 2, 1, 1 / 2; 1, 1 / 2, 1 / 2, 1] := by
    apply Matrix.inv_eq_right_inv; rw [so8CartanMatrixCenterZero_eq_matrix]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨by rw [Submodule.Quotient.mk_eq_zero]; exact ⟨![2, 1, 1, 1], by
      rw [so8CartanMatrixCenterZero_eq_matrix]; ext i; fin_cases i <;> decide⟩,
    by rw [Submodule.Quotient.mk_eq_zero]; exact ⟨![3, 2, 2, 2], by
      rw [so8CartanMatrixCenterZero_eq_matrix]; ext i; fin_cases i <;> decide⟩,
    fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [defectSpin_mk, hKinv]
    fin_cases i <;> simp at hi <;> simp [dotProduct, mulVec, Fin.sum_univ_four]
  · rw [defectBraiding_mk, hKinv]; fin_cases i <;> fin_cases j <;>
      simp at hi hj <;> simp [dotProduct, mulVec, Fin.sum_univ_four]

/-- Transporting generators along `matrixDefectGroupCenterZeroEquiv` and
`matrixDefectGroupSo8Equiv`: `[e₁] = 0`, `[e₀]+[e₂]+[e₃] = 0`, spin `1/2`, braiding `1/2`. -/
theorem matrixDefectGroupSo8Equiv_generators :
    matrixDefectGroupSo8Equiv (Submodule.Quotient.mk (Pi.single 1 1)) = 0 ∧
    matrixDefectGroupSo8Equiv
      (Submodule.Quotient.mk (Pi.single 0 1 + Pi.single 2 1 + Pi.single 3 1)) = 0 ∧
    (∀ i ∈ ({0, 2, 3} : Finset (Fin 4)),
      so8Spin (matrixDefectGroupSo8Equiv (Submodule.Quotient.mk (Pi.single i 1))) =
        ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ∧
    (∀ i ∈ ({0, 2, 3} : Finset (Fin 4)), ∀ j ∈ ({0, 2, 3} : Finset (Fin 4)),
      so8Braiding (matrixDefectGroupSo8Equiv (Submodule.Quotient.mk (Pi.single i 1)))
        (matrixDefectGroupSo8Equiv (Submodule.Quotient.mk (Pi.single j 1))) =
        if i = j then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  obtain ⟨h0, hsum, hsp, hbr⟩ := so8CartanMatrixCenterZero_generators
  have hswap (i : Fin 4) :
      matrixDefectGroupCenterZeroEquiv (Submodule.Quotient.mk (Pi.single i 1)) =
        Submodule.Quotient.mk (Pi.single (σ i) 1) := by
    rw [matrixDefectGroupCenterZeroEquiv_mk]; congr 1
    ext j; simp [swapZeroOneZ, Pi.single_apply, Equiv.swap_apply_eq_iff, σ]
  refine ⟨?_, ?_, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · have hs := hswap 0; rw [Equiv.swap_apply_left] at hs; rw [← hs, h0, map_zero, map_zero]
  · have hs : matrixDefectGroupCenterZeroEquiv (Submodule.Quotient.mk
        (Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1)) =
        Submodule.Quotient.mk (Pi.single 0 1 + Pi.single 2 1 + Pi.single 3 1) := by
      simp only [Submodule.Quotient.mk_add, map_add, hswap]; congr 1
    rw [← hs, hsum, map_zero, map_zero]
  · have hs := hswap (σ i); rw [Equiv.swap_apply_self] at hs
    rw [so8Spin_matrixDefectGroupSo8Equiv, ← hs, defectSpin_matrixDefectGroupCenterZeroEquiv]
    exact hsp _ (by fin_cases i <;> first | exact absurd hi (by decide) | decide)
  · have hsi := hswap (σ i); have hsj := hswap (σ j); rw [Equiv.swap_apply_self] at hsi hsj
    rw [so8Braiding_matrixDefectGroupSo8Equiv, ← hsi, ← hsj,
      defectBraiding_matrixDefectGroupCenterZeroEquiv,
      hbr _ (by fin_cases i <;> first | exact absurd hi (by decide) | decide)
        _ (by fin_cases j <;> first | exact absurd hj (by decide) | decide)]
    simp [σ.injective.eq_iff]

private def addCircleRatToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    { toFun := ((↑) : ℚ → ℝ), map_zero' := Rat.cast_zero, map_add' := Rat.cast_add }
    fun q ⟨k, hk⟩ ↦ ⟨k, by dsimp at hk ⊢; rw [zsmul_one] at hk ⊢; rw [← hk, Rat.cast_intCast]⟩

/-- Circle holonomy character `x ↦ exp(2π i x)` on `AddCircle (1 : ℚ)` (eqs. (4.1)–(4.2)). -/
def u1HolonomyPhase (x : AddCircle (1 : ℚ)) : ℂ :=
  ((AddCircle.toCircle (addCircleRatToReal x) : Circle) : ℂ)

/-- Explicit exponential evaluation of `u1HolonomyPhase` on a rational class `q`. -/
theorem u1HolonomyPhase_coe (q : ℚ) : u1HolonomyPhase (q : AddCircle (1 : ℚ)) =
    Complex.exp (2 * Real.pi * (q : ℝ) * Complex.I) := by
  rw [u1HolonomyPhase, addCircleRatToReal, QuotientAddGroup.map_mk, AddCircle.toCircle_apply_mk,
    Circle.coe_exp, div_one]; push_cast; rfl

/-- `u1HolonomyPhase 0 = 1`. -/
@[simp] theorem u1HolonomyPhase_zero : u1HolonomyPhase 0 = 1 := by
  simp [u1HolonomyPhase, map_zero, AddCircle.toCircle_zero]

/-- Multiplicativity of `u1HolonomyPhase`: `exp(2π i (x + y)) = exp(2π i x) exp(2π i y)`. -/
theorem u1HolonomyPhase_add (x y : AddCircle (1 : ℚ)) :
    u1HolonomyPhase (x + y) = u1HolonomyPhase x * u1HolonomyPhase y := by
  simp only [u1HolonomyPhase, map_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Inverse property `u1HolonomyPhase (-x) = (u1HolonomyPhase x)⁻¹`. -/
@[simp] theorem u1HolonomyPhase_neg (x : AddCircle (1 : ℚ)) :
    u1HolonomyPhase (-x) = (u1HolonomyPhase x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← u1HolonomyPhase_add, neg_add_cancel, u1HolonomyPhase_zero])

/-- `u1HolonomyPhase (1 / 2) = -1` (spin-$1/2$ phase factor, eq. (4.5)). -/
theorem u1HolonomyPhase_half : u1HolonomyPhase ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = -1 := by
  rw [u1HolonomyPhase_coe, show 2 * Real.pi * (((1 / 2 : ℚ) : ℝ) : ℂ) * Complex.I =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma half_add_half :
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) + ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
  rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]; exact ⟨1, by norm_num⟩

private lemma half_ne_zero : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]; rintro ⟨k, hk⟩; rw [zsmul_one] at hk
  have h2k : (2 * k : ℤ) = 1 := by
    exact_mod_cast show ((2 * k : ℤ) : ℚ) = 1 by push_cast; linarith
  omega

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

/-- Conversion $c_{3, U(1)} = \pi c_{3, \mathbb{Z}_2}$ (in units of $2\pi$, `1 ↦ 1/2`). -/
@[expose] def zmod2ToAddCircle : ZMod 2 →+ AddCircle (1 : ℚ) where
  toFun x := if x = 0 then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  map_zero' := rfl
  map_add' x y := by
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
      first | (simp; done) |
        (rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (1 : ZMod 2) + 1 = 0) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, half_add_half])

/-- `zmod2ToAddCircle 0 = 0`. -/
theorem zmod2ToAddCircle_zero : zmod2ToAddCircle 0 = 0 := rfl

/-- `zmod2ToAddCircle 1 = 1 / 2`. -/
@[simp] theorem zmod2ToAddCircle_one :
    zmod2ToAddCircle 1 = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := rfl

/-- `zmod2ToAddCircle` is injective. -/
theorem zmod2ToAddCircle_injective : Function.Injective zmod2ToAddCircle := fun x y h ↦ by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    first | rfl | exact absurd h half_ne_zero | exact absurd h.symm half_ne_zero

/-- Composing `zmod2ToAddCircle` with `u1HolonomyPhase` recovers `modTwoSign` (eq. (4.14)). -/
@[simp] theorem u1HolonomyPhase_zmod2ToAddCircle (x : ZMod 2) :
    u1HolonomyPhase (zmod2ToAddCircle x) = modTwoSign x := by
  rcases zmod2_cases x with rfl | rfl
  · simp [zmod2ToAddCircle_zero]
  · rw [zmod2ToAddCircle_one, u1HolonomyPhase_half, modTwoSign_one]

/-- `so8Braiding x y = so8Spin (x + y) - so8Spin x - so8Spin y` (eq. (4.2)). -/
theorem so8Braiding_eq_spin_sub (x y : So8DefectGroup) :
    so8Braiding x y = so8Spin (x + y) - so8Spin x - so8Spin y :=
  (so8DefectQuadModule.polar_eq_pairing' x y).symm

/-- Holonomy braiding $\langle x, y \rangle = \exp(-2\pi i (s(x+y)-s(x)-s(y)))$ (eq. (4.2)). -/
theorem u1HolonomyPhase_neg_so8Braiding (x y : So8DefectGroup) :
    u1HolonomyPhase (-(so8Spin (x + y) - so8Spin x - so8Spin y)) =
      u1HolonomyPhase (so8Braiding x y) := by
  rw [← so8Braiding_eq_spin_sub, u1HolonomyPhase_neg]
  have h2 : so8Braiding x y + so8Braiding x y = 0 := by
    let x' : so8DefectQuadModule := x; let y' : so8DefectQuadModule := y
    change so8DefectQuadModule.toFiniteBilinearModule.pairing x' y' +
      so8DefectQuadModule.toFiniteBilinearModule.pairing x' y' = 0
    rw [← map_add, show y' + y' = 0 from so8DefectGroup_add_self y, map_zero]
  exact inv_eq_of_mul_eq_one_left (by rw [← u1HolonomyPhase_add, h2, u1HolonomyPhase_zero])

/-- Distinct nontrivial defect classes braid with `-1` (eq. (4.5)). -/
theorem u1HolonomyPhase_so8Braiding_of_ne {I J : TrialityLabel} (hIJ : I ≠ J) :
    u1HolonomyPhase (so8Braiding (defectClass I) (defectClass J)) = -1 := by
  rw [so8Braiding_of_ne (defectClass_ne_zero I) (defectClass_ne_zero J)
    (defectClass_injective.ne hIJ), u1HolonomyPhase_half]

/-- Equal defect classes braid trivially with `+1` (eq. (4.9)). -/
theorem u1HolonomyPhase_so8Braiding_self (x : So8DefectGroup) :
    u1HolonomyPhase (so8Braiding x x) = 1 := by rw [so8Braiding_self, u1HolonomyPhase_zero]

/-- The four 7d $K_{\mathfrak{so}(8)}$ Chern–Simons equations of motion (eq. (4.10)). -/
@[expose] def csSo8EOM {A : Type*} [AddCommGroup A] (c1 cS cC cV : A) : Prop :=
  2 • c1 - cS - cC - cV = 0 ∧ 2 • cS - c1 = 0 ∧ 2 • cC - c1 = 0 ∧ 2 • cV - c1 = 0

/-- Defining equation of `csSo8EOM`. -/
theorem csSo8EOM_def {A : Type*} [AddCommGroup A] (c1 cS cC cV : A) : csSo8EOM c1 cS cC cV =
    (2 • c1 - cS - cC - cV = 0 ∧ 2 • cS - c1 = 0 ∧ 2 • cC - c1 = 0 ∧ 2 • cV - c1 = 0) := rfl

/-- On-shell equivalence (eqs. (4.11)–(4.12)) for `csSo8EOM c1 cS cC cV`. -/
theorem csSo8EOM_iff {A : Type*} [AddCommGroup A] (c1 cS cC cV : A) :
    csSo8EOM c1 cS cC cV ↔
      c1 = 0 ∧ 2 • cS = 0 ∧ 2 • cC = 0 ∧ 2 • cV = 0 ∧ cS + cC + cV = 0 := by
  rw [csSo8EOM_def]; constructor
  · rintro ⟨h1, hS, hC, hV⟩
    have hS' := sub_eq_zero.mp hS; have hC' := sub_eq_zero.mp hC; have hV' := sub_eq_zero.mp hV
    have hsum : cS + cC + cV = 2 • c1 := sub_eq_zero.mp
      (by rw [show cS + cC + cV - 2 • c1 = -(2 • c1 - cS - cC - cV) by abel, h1, neg_zero])
    have hc1 : c1 = 0 := by
      rw [show c1 = 2 • (2 • c1) - 3 • c1 by abel, ← hsum, nsmul_add, nsmul_add, hS', hC', hV',
        show (c1 + c1 + c1) - 3 • c1 = 0 by abel]
    subst hc1; exact ⟨rfl, hS', hC', hV', by simpa using hsum⟩
  · rintro ⟨rfl, hS, hC, hV, hsum⟩
    exact ⟨by rw [nsmul_zero, show 0 - cS - cC - cV = -(cS + cC + cV) by abel, hsum, neg_zero],
      by rwa [sub_zero], by rwa [sub_zero], by rwa [sub_zero]⟩

/-- On-shell relation $c_I = c_J + c_K$ and Dirichlet reduction (eqs. (4.12)–(4.13)). -/
theorem csSo8EOM_elimination {A : Type*} [AddCommGroup A] {c1 : A} {c : TrialityLabel → A}
    (h : csSo8EOM c1 (c .S) (c .C) (c .V)) {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) : c I = c J + c K := by
  obtain ⟨_, hS, hC, hV, hsum⟩ := (csSo8EOM_iff _ _ _ _).mp h
  have hneg (X : TrialityLabel) : -c X = c X :=
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_nsmul]; cases X <;> assumption)
  have hsum' : c I + c J + c K = 0 := by cases I <;> cases J <;> cases K <;>
    first | exact absurd rfl hIJ | exact absurd rfl hIK | exact absurd rfl hJK |
      (rw [← hsum]; first | done | abel)
  rw [show c I = c I + c J + c K - c J - c K by abel, hsum']; simp [sub_eq_add_neg, hneg]

/-- In `AddCircle (1 : ℚ)`, every solution of `csSo8EOM` lies in `Set.range zmod2ToAddCircle`
(`c_{U(1)} = \pi c_{\mathbb{Z}_2}`, eq. (4.14)). -/
theorem csSo8EOM_addCircle_mem_range_zmod2ToAddCircle
    {c1 cS cC cV : AddCircle (1 : ℚ)} (h : csSo8EOM c1 cS cC cV) :
    c1 = 0 ∧ cS ∈ Set.range zmod2ToAddCircle ∧ cC ∈ Set.range zmod2ToAddCircle ∧
      cV ∈ Set.range zmod2ToAddCircle := by
  obtain ⟨rfl, hS, hC, hV, _⟩ := (csSo8EOM_iff _ _ _ _).mp h
  have hmem (x : AddCircle (1 : ℚ)) (hx : (2 : ℕ) • x = 0) :
      x ∈ Set.range zmod2ToAddCircle := by
    induction x using QuotientAddGroup.induction_on with | _ q =>
      change ((2 : ℕ) • (q : AddCircle (1 : ℚ))) = 0 at hx
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hx
      obtain ⟨k, hk⟩ := hx; rw [zsmul_one, nsmul_eq_mul, Nat.cast_ofNat] at hk
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨0, ?_⟩; rw [zmod2ToAddCircle_zero, eq_comm, AddCircle.coe_eq_zero_iff]
        exact ⟨m, by rw [zsmul_one]; push_cast at hk ⊢; linarith⟩
      · refine ⟨1, ?_⟩; rw [zmod2ToAddCircle_one, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub,
          AddCircle.coe_eq_zero_iff]
        exact ⟨m, by rw [zsmul_one]; push_cast at hk ⊢; linarith⟩
  exact ⟨rfl, hmem cS hS, hmem cC hC, hmem cV hV⟩

/-- Left `Equiv.Perm TrialityLabel` action `(gsFieldTransform π c) I = c (π⁻¹ I)` (4.15–4.17). -/
@[expose] def gsFieldTransform {A : Type*} (π : Equiv.Perm TrialityLabel)
    (c : TrialityLabel → A) : TrialityLabel → A := fun I ↦ c (π⁻¹ I)

/-- Evaluation of `gsFieldTransform`. -/
@[simp] theorem gsFieldTransform_apply {A : Type*} (π : Equiv.Perm TrialityLabel)
    (c : TrialityLabel → A) (I : TrialityLabel) : gsFieldTransform π c I = c (π⁻¹ I) := rfl

/-- `gsFieldTransform` is a left group action. -/
theorem gsFieldTransform_mul {A : Type*} (π₁ π₂ : Equiv.Perm TrialityLabel)
    (c : TrialityLabel → A) :
    gsFieldTransform (π₁ * π₂) c = gsFieldTransform π₁ (gsFieldTransform π₂ c) := by
  ext I; simp [_root_.mul_inv_rev]

/-- Every GS permutation preserves `csSo8EOM`. -/
theorem gsFieldTransform_preserves_csSo8EOM {A : Type*} [AddCommGroup A]
    (π : Equiv.Perm TrialityLabel) {c1 : A} {c : TrialityLabel → A}
    (h : csSo8EOM c1 (c .S) (c .C) (c .V)) :
    csSo8EOM c1 (gsFieldTransform π c .S) (gsFieldTransform π c .C)
      (gsFieldTransform π c .V) := by
  rw [csSo8EOM_iff] at h ⊢; obtain ⟨rfl, hS, hC, hV, hsum⟩ := h
  have htwo (X : TrialityLabel) : 2 • c X = 0 := by cases X <;> assumption
  refine ⟨rfl, htwo _, htwo _, htwo _, ?_⟩
  have hp := (Equiv.sum_comp π⁻¹ c).trans (show ∑ X : TrialityLabel, c X = 0 by
    change c .S + (c .C + (c .V + 0)) = 0; rw [add_zero, ← add_assoc]; exact hsum)
  change c (π⁻¹ .S) + (c (π⁻¹ .C) + (c (π⁻¹ .V) + 0)) = 0 at hp
  rwa [add_zero, ← add_assoc] at hp

/-- Explicit $\mathrm{GS2}^{(V)}$ and $\mathrm{GS2}^{(S)}$ actions (eqs. (4.15a)–(4.15b))
together with the **sharp repair of `eq:GS2C`** (`main.tex` line 1308): $\mathrm{GS2}^{(C)}$
fixes $c_3^{(C)}$ and swaps $c_3^{(S)} \leftrightarrow c_3^{(V)}$. -/
theorem gsFieldTransform_gs2_actions {A : Type*} (c : TrialityLabel → A) :
    (gsFieldTransform (gs2Perm .V) c .S = c .C ∧ gsFieldTransform (gs2Perm .V) c .C = c .S ∧
      gsFieldTransform (gs2Perm .V) c .V = c .V) ∧
    (gsFieldTransform (gs2Perm .S) c .C = c .V ∧ gsFieldTransform (gs2Perm .S) c .V = c .C ∧
      gsFieldTransform (gs2Perm .S) c .S = c .S) ∧
    (gsFieldTransform (gs2Perm .C) c .S = c .V ∧ gsFieldTransform (gs2Perm .C) c .V = c .S ∧
      gsFieldTransform (gs2Perm .C) c .C = c .C) := by
  have hinv (I) : (gs2Perm I)⁻¹ = gs2Perm I := by ext X; cases I <;> cases X <;> rfl
  simp [gsFieldTransform_apply, hinv]

/-- Explicit $\mathrm{GS3}$ and $\overline{\mathrm{GS3}}$ actions (eqs. (4.16)–(4.17)). -/
theorem gsFieldTransform_gs3_actions {A : Type*} (c : TrialityLabel → A) :
    (gsFieldTransform gs3Perm c .C = c .V ∧ gsFieldTransform gs3Perm c .S = c .C ∧
      gsFieldTransform gs3Perm c .V = c .S) ∧
    (gsFieldTransform gs3BarPerm c .S = c .V ∧ gsFieldTransform gs3BarPerm c .C = c .S ∧
      gsFieldTransform gs3BarPerm c .V = c .C) := by
  have h1 : gs3Perm⁻¹ = gs3BarPerm := by ext x; rw [Equiv.Perm.inv_eq_iff_eq]; cases x <;> simp
  have h2 : gs3BarPerm⁻¹ = gs3Perm := by ext x; rw [Equiv.Perm.inv_eq_iff_eq]; cases x <;> simp
  simp [gsFieldTransform_apply, h1, h2]

end SevenDimCS

/-! ## 2. Wu Class $v_4$, $\mathbb{Z}_2$ DW Spin Shift, $S^{(I,J)}$, and `fig:GS2_GS3_SymTFT` -/

section WuAndSymTFTWeb

section WuClassFour

variable {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [GradedMonoid.GMul A]
  [SteenrodSquares A] [IsSteenrodAlgebra A]

/-- In any Steenrod algebra, $w_3(v) = v_3 + \mathrm{Sq}^1_2(v_2)$. -/
theorem wuStiefelWhitney_three_deg (v : ∀ m, A m) :
    SteenrodSquares.wuStiefelWhitney v 3 = v 3 + SteenrodSquares.sq 1 2 (v 2) := by
  rw [SteenrodSquares.wuStiefelWhitney_def, Fin.sum_univ_four]
  change SteenrodSquares.sq 0 3 (v 3) + SteenrodSquares.sq 1 2 (v 2) +
    SteenrodSquares.sq 2 1 (v 1) + SteenrodSquares.sq 3 0 (v 0) = _
  rw [IsSteenrodAlgebra.sq_zero 3 (v 3), IsSteenrodAlgebra.sq_one_of_two_le (by omega) (v 1),
    IsSteenrodAlgebra.sq_zero_of_one_le (by omega) (v 0)]
  change v 3 + SteenrodSquares.sq 1 2 (v 2) + (0 : A 3) + (0 : A 3) = _; rw [add_zero, add_zero]

/-- In any Steenrod algebra, $w_4(v) = v_4 + \mathrm{Sq}^1_3(v_3) + v_2 \cdot v_2$. -/
theorem wuStiefelWhitney_four_deg (v : ∀ m, A m) :
    SteenrodSquares.wuStiefelWhitney v 4 =
      v 4 + SteenrodSquares.sq 1 3 (v 3) + GradedMonoid.GMul.mul (v 2) (v 2) := by
  rw [SteenrodSquares.wuStiefelWhitney_def, Fin.sum_univ_five]
  change SteenrodSquares.sq 0 4 (v 4) + SteenrodSquares.sq 1 3 (v 3) +
    SteenrodSquares.sq 2 2 (v 2) + SteenrodSquares.sq 3 1 (v 1) +
    SteenrodSquares.sq 4 0 (v 0) = _
  rw [IsSteenrodAlgebra.sq_zero 4 (v 4), IsSteenrodAlgebra.sq_self 2 (v 2),
    IsSteenrodAlgebra.sq_one_of_two_le (by omega) (v 1),
    IsSteenrodAlgebra.sq_zero_of_one_le (by omega) (v 0)]
  change v 4 + SteenrodSquares.sq 1 3 (v 3) + GradedMonoid.GMul.mul (v 2) (v 2) +
    (0 : A 4) + (0 : A 4) = _; rw [add_zero, add_zero, add_assoc]

/-- On an orientable $\mathbb{Z}_2$ Steenrod algebra with $v_3 = 0$, $v_4 = w_4 + w_2^2$. -/
theorem wu_four_eq_w_four_add_w_two_sq [∀ n, Module (ZMod 2) (A n)] (v : ∀ m, A m)
    [hor : IsOrientableSW (SteenrodSquares.wuStiefelWhitney v)] (hv3 : v 3 = 0) :
    v 4 = SteenrodSquares.wuStiefelWhitney v 4 +
      GradedMonoid.GMul.mul (SteenrodSquares.wuStiefelWhitney v 2)
        (SteenrodSquares.wuStiefelWhitney v 2) := by
  have hv1 : v 1 = 0 := (SteenrodSquares.wuStiefelWhitney_one_deg v).symm.trans hor.w_one_eq_zero
  have hw2 : SteenrodSquares.wuStiefelWhitney v 2 = v 2 := by
    rw [SteenrodSquares.wuStiefelWhitney_two_deg, hv1,
      ← IsSteenrodAlgebra.sq_one_one (0 : A 1), map_zero, add_zero]
  have h2z (x : A 4) : x + x = 0 := by
    rw [← two_smul (ZMod 2) x]; simp [show (2 : ZMod 2) = 0 from rfl]
  rw [wuStiefelWhitney_four_deg, hv3, map_zero, add_zero, hw2, add_assoc, h2z, add_zero]

/-- On a spin graded $\mathbb{Z}_2$ Steenrod algebra ($w_1 = w_2 = 0$, $v_3 = 0$), $v_4 = w_4$. -/
theorem wu_four_eq_w_four_of_isSpinSW (v : ∀ m, A m)
    [hspin : IsSpinSW (SteenrodSquares.wuStiefelWhitney v)] (hv3 : v 3 = 0) :
    v 4 = SteenrodSquares.wuStiefelWhitney v 4 := by
  have hv1 : v 1 = 0 :=
    (SteenrodSquares.wuStiefelWhitney_one_deg v).symm.trans hspin.w_one_eq_zero
  have hv2 : v 2 = 0 := by
    have := hspin.w_two_eq_zero; rwa [SteenrodSquares.wuStiefelWhitney_two_deg, hv1,
      ← IsSteenrodAlgebra.sq_one_one (0 : A 1), map_zero, add_zero] at this
  rw [wuStiefelWhitney_four_deg, hv3, hv2, map_zero, add_zero,
    ← IsSteenrodAlgebra.sq_self 2 (0 : A 2), map_zero, add_zero]

end WuClassFour

/-- Untwisted 7d $\mathbb{Z}_2$ DW spin module with spins $(0, 0, 1/2)$ (eqs. (4.18)–(4.19)). -/
@[expose] def untwistedDwQuadModule : FiniteQuadraticModule :=
  FiniteQuadraticModule.kleinFour 0 0 ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
    (zsmul_zero _) (zsmul_zero _)
    (by rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]; exact ⟨1, by norm_num⟩)

/-- Wu-shifted 7d $\mathbb{Z}_2$ Dijkgraaf–Witten spin module $S^{(I,J)}$ with coupling
$(c_I + c_J) \cup v_4$ and spins $(1/2, 1/2, 1/2)$ (eqs. (4.20)–(4.21)). -/
@[expose] def wuShiftedDwQuadModule : FiniteQuadraticModule :=
  have h4 : (4 : ℤ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]; exact ⟨2, by norm_num⟩
  FiniteQuadraticModule.kleinFour ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) h4 h4
    (by rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]; exact ⟨1, by norm_num⟩)

/-- Defining equation of `untwistedDwQuadModule`. -/
theorem untwistedDwQuadModule_def (h1 : (4 : ℤ) • (0 : AddCircle (1 : ℚ)) = 0)
    (h2 : (2 : ℤ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0) :
    untwistedDwQuadModule =
      FiniteQuadraticModule.kleinFour 0 0 ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) h1 h1 h2 := rfl

/-- Defining equation of `wuShiftedDwQuadModule`. -/
theorem wuShiftedDwQuadModule_def (h1 : (4 : ℤ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0)
    (h2 : (2 : ℤ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0) :
    wuShiftedDwQuadModule = FiniteQuadraticModule.kleinFour ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) h1 h1 h2 := rfl

/-- Adding $(c_I + c_J) \cup v_4$ shifts spins `(0, 0, 1/2)` to `(1/2, 1/2, 1/2)` (4.21). -/
theorem wuShiftedDwQuadModule_spins :
    (untwistedDwQuadModule.quadratic (1, 0) = 0 ∧
      untwistedDwQuadModule.quadratic (0, 1) = 0 ∧
      untwistedDwQuadModule.quadratic (1, 1) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ∧
    (wuShiftedDwQuadModule.quadratic (1, 0) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
      wuShiftedDwQuadModule.quadratic (0, 1) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
      wuShiftedDwQuadModule.quadratic (1, 1) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ∧
    ∀ x : ZMod 2 × ZMod 2, wuShiftedDwQuadModule.quadratic x = untwistedDwQuadModule.quadratic x +
      if x.1 + x.2 = 0 then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  let U := untwistedDwQuadModule.quadratic; let W := wuShiftedDwQuadModule.quadratic
  let half : AddCircle (1 : ℚ) := (1 / 2 : ℚ)
  have hu10 : U (1, 0) = 0 := FiniteQuadraticModule.kleinFourMap_apply_one_zero ..
  have hu01 : U (0, 1) = 0 := FiniteQuadraticModule.kleinFourMap_apply_zero_one ..
  have hu11 : U (1, 1) = half :=
    (FiniteQuadraticModule.kleinFourMap_apply_one_one ..).trans (by rw [zero_add, zero_add])
  have hw10 : W (1, 0) = half := FiniteQuadraticModule.kleinFourMap_apply_one_zero ..
  have hw01 : W (0, 1) = half := FiniteQuadraticModule.kleinFourMap_apply_zero_one ..
  have hw11 : W (1, 1) = half :=
    (FiniteQuadraticModule.kleinFourMap_apply_one_one ..).trans (by rw [half_add_half, zero_add])
  refine ⟨⟨hu10, hu01, hu11⟩, ⟨hw10, hw01, hw11⟩, fun ⟨a, b⟩ ↦ ?_⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · change W 0 = U 0 + if (0 : ZMod 2) + 0 = 0 then 0 else half; simp
  · rw [hu01, hw01, ite_eq_right_iff.mpr (by decide), zero_add]
  · rw [hu10, hw10, ite_eq_right_iff.mpr (by decide), zero_add]
  · rw [hu11, hw11, ite_eq_left_iff.mpr (by decide), add_zero]

/-- Isometry `wuShiftedDwQuadModule ≃ so8DefectQuadModule` for $S^{(I,J)}$ (Sec. 4.1.2). -/
def dwWuShiftedEquivSo8 :
    FiniteQuadraticModule.Isometry wuShiftedDwQuadModule so8DefectQuadModule :=
  have h10 : so8DefectEquiv (1, 0) = vectorClass :=
    vectorClass_def ▸ zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_one_zero 4 _
  have h01 : so8DefectEquiv (0, 1) = spinorClass :=
    spinorClass_def ▸ zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_zero_one 4 _
  FiniteQuadraticModule.kleinFourIsometryOfGenerators wuShiftedDwQuadModule.quadratic
    so8DefectQuadModule.quadratic so8DefectEquiv
    (by change so8Spin (so8DefectEquiv (1, 0)) = _; rw [h10, so8Spin_vectorClass]
        exact wuShiftedDwQuadModule_spins.2.1.1.symm)
    (by change so8Spin (so8DefectEquiv (0, 1)) = _; rw [h01, so8Spin_spinorClass]
        exact wuShiftedDwQuadModule_spins.2.1.2.1.symm)
    (by change so8Spin (so8DefectEquiv ((1, 0) + (0, 1))) = _
        rw [map_add, h10, h01, vectorClass_add_spinorClass, so8Spin_cospinorClass]
        exact wuShiftedDwQuadModule_spins.2.1.2.2.symm)

/-- Without $v_4$, `untwistedDwQuadModule` is NOT isometric to `so8DefectQuadModule` (4.19). -/
theorem untwistedDw_not_isometry_so8 :
    ¬ Nonempty (FiniteQuadraticModule.Isometry untwistedDwQuadModule so8DefectQuadModule) := by
  rintro ⟨e⟩; let x : untwistedDwQuadModule := ((1, 0) : ZMod 2 × ZMod 2)
  have hq : so8Spin (e x) = 0 := (e.map_app' x).trans wuShiftedDwQuadModule_spins.1.1
  rcases so8DefectGroup_cases (e x) with h | h | h | h
  · exact one_ne_zero (congrArg Prod.fst (e.injective (h.trans (map_zero e).symm)))
  all_goals (rw [h] at hq; simp only [so8Spin_vectorClass, so8Spin_spinorClass,
    so8Spin_cospinorClass] at hq; exact absurd hq half_ne_zero)

section DWActionsCochains

/-- Singular degree-`p` $\mathbb{Z}_2$-cochain on `M₇`. -/
abbrev ModTwoCochain (M₇ : Type) [TopologicalSpace M₇] (p : ℕ) : Type :=
  ((TopCat.toSSet.obj (TopCat.of M₇)).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).X p ⟶
    ModuleCat.of (ZMod 2) (ZMod 2)

/-- Singular coboundary $\delta : C^p(M_7; \mathbb{Z}_2) \to C^{p+1}(M_7; \mathbb{Z}_2)$. -/
def modTwoCoboundary (M₇ : Type) [TopologicalSpace M₇] (p : ℕ)
    (φ : ModTwoCochain M₇ p) : ModTwoCochain M₇ (p + 1) :=
  ((TopCat.toSSet.obj (TopCat.of M₇)).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).d
    (p + 1) p ≫ φ

/-- Defining equation of `modTwoCoboundary`. -/
theorem modTwoCoboundary_def (M₇ : Type) [TopologicalSpace M₇] (p : ℕ) (φ : ModTwoCochain M₇ p) :
    modTwoCoboundary M₇ p φ = ((TopCat.toSSet.obj (TopCat.of M₇)).chainComplex
      (ModuleCat.of (ZMod 2) (ZMod 2))).d (p + 1) p ≫ φ := by rw [modTwoCoboundary]

/-- Singular cup product $\varphi \cup \psi$ along the Alexander–Whitney diagonal. -/
def modTwoCupCochain (M₇ : Type) [TopologicalSpace M₇] (p q n : ℕ) (h : p + q = n)
    (φ : ModTwoCochain M₇ p) (ψ : ModTwoCochain M₇ q) : ModTwoCochain M₇ n :=
  TauCeti.ChainComplex.cupCochain (ZMod 2)
    ((TopCat.of M₇).alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor _).inv)
    (MonoidalCategory.leftUnitor _).hom p q n h φ ψ

/-- Defining equation of `modTwoCupCochain`. -/
theorem modTwoCupCochain_def (M₇ : Type) [TopologicalSpace M₇] (p q n : ℕ) (h : p + q = n)
    (φ : ModTwoCochain M₇ p) (ψ : ModTwoCochain M₇ q) :
    modTwoCupCochain M₇ p q n h φ ψ = TauCeti.ChainComplex.cupCochain (ZMod 2)
      ((TopCat.of M₇).alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor _).inv)
      (MonoidalCategory.leftUnitor _).hom p q n h φ ψ := by rw [modTwoCupCochain]

/-- 7-cochain density $c_I \cup \delta c_J + (c_I + c_J) \cup v_4$ for $S^{(I,J)}$ (4.20). -/
def dwLagCochain (M₇ : Type) [TopologicalSpace M₇]
    (cI cJ : ModTwoCochain M₇ 3) (v4 : ModTwoCochain M₇ 4) : ModTwoCochain M₇ 7 :=
  modTwoCupCochain M₇ 3 4 7 rfl cI (modTwoCoboundary M₇ 3 cJ) +
    modTwoCupCochain M₇ 3 4 7 rfl (cI + cJ) v4

/-- Defining equation of `dwLagCochain`. -/
theorem dwLagCochain_def (M₇ : Type) [TopologicalSpace M₇]
    (cI cJ : ModTwoCochain M₇ 3) (v4 : ModTwoCochain M₇ 4) :
    dwLagCochain M₇ cI cJ v4 = modTwoCupCochain M₇ 3 4 7 rfl cI (modTwoCoboundary M₇ 3 cJ) +
      modTwoCupCochain M₇ 3 4 7 rfl (cI + cJ) v4 := by rw [dwLagCochain]

private lemma zmod2_neg_one_pow_zsmul {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    (p : ℕ) (x : X) : ((-1 : ℤ) ^ p) • x = x := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [hp.neg_one_pow, one_zsmul]
  · rw [hp.neg_one_pow, neg_one_zsmul, neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) x,
      show (2 : ZMod 2) = 0 from rfl, zero_smul]

private lemma zmod2_cochain_add_self (M₇ : Type) [TopologicalSpace M₇] (p : ℕ)
    (φ : ModTwoCochain M₇ p) : φ + φ = 0 := by
  rw [← two_smul (ZMod 2) φ]; change (0 : ZMod 2) • φ = 0; simp

/-- Mod-2 Leibniz rule $\delta(\varphi \cup \psi) = (\delta \varphi) \cup \psi +
\varphi \cup (\delta \psi)$ on singular $\mathbb{Z}_2$-cochains. -/
theorem modTwoCoboundary_cup (M₇ : Type) [TopologicalSpace M₇] (p q n : ℕ) (h : p + q = n)
    (φ : ModTwoCochain M₇ p) (ψ : ModTwoCochain M₇ q) :
    modTwoCoboundary M₇ n (modTwoCupCochain M₇ p q n h φ ψ) =
      modTwoCupCochain M₇ (p + 1) q (n + 1) (by omega) (modTwoCoboundary M₇ p φ) ψ +
        modTwoCupCochain M₇ p (q + 1) (n + 1) (by omega) φ (modTwoCoboundary M₇ q ψ) := by
  simp only [modTwoCoboundary_def, modTwoCupCochain_def]
  rw [TauCeti.ChainComplex.d_comp_cupCochain _ _ p q n h φ ψ]; congr 1
  exact zmod2_neg_one_pow_zsmul p _

/-- Cochain $\sigma$-identity (eq. (4.24)): adding $\delta(c_I \cup c_J)$ shifts $\delta$. -/
theorem dwLagCochain_add_d_cup (M₇ : Type) [TopologicalSpace M₇]
    (cI cJ : ModTwoCochain M₇ 3) (v4 : ModTwoCochain M₇ 4) :
    dwLagCochain M₇ cI cJ v4 + modTwoCoboundary M₇ 6 (modTwoCupCochain M₇ 3 3 6 rfl cI cJ) =
      modTwoCupCochain M₇ 4 3 7 rfl (modTwoCoboundary M₇ 3 cI) cJ +
        modTwoCupCochain M₇ 3 4 7 rfl (cJ + cI) v4 := by
  rw [dwLagCochain_def, modTwoCoboundary_cup M₇ 3 3 6 rfl cI cJ,
    show ∀ a b c : ModTwoCochain M₇ 7, a + b + (c + a) = (a + a) + c + b from fun _ _ _ ↦ by abel,
    zmod2_cochain_add_self, zero_add, add_comm cI cJ]

/-- Exact cochain $\tau$-identity (eq. (4.25)): $S^{(I,J)} + \pi \int (c_I \cup \delta c_I +
c_I \cup v_4) = S^{(I,K)}$ for $c_K = c_I + c_J$. -/
theorem dwLagCochain_add_tauShift (M₇ : Type) [TopologicalSpace M₇]
    (cI cJ : ModTwoCochain M₇ 3) (v4 : ModTwoCochain M₇ 4) :
    dwLagCochain M₇ cI cJ v4 + (modTwoCupCochain M₇ 3 4 7 rfl cI (modTwoCoboundary M₇ 3 cI) +
        modTwoCupCochain M₇ 3 4 7 rfl cI v4) =
      dwLagCochain M₇ cI (cI + cJ) v4 := by
  rw [dwLagCochain_def, dwLagCochain_def, show modTwoCoboundary M₇ 3 (cI + cJ) =
      modTwoCoboundary M₇ 3 cI + modTwoCoboundary M₇ 3 cJ by
    simp only [modTwoCoboundary_def, Preadditive.comp_add],
    show cI + (cI + cJ) = cJ by rw [← add_assoc, zmod2_cochain_add_self, zero_add]]
  simp only [modTwoCupCochain_def, map_add, LinearMap.add_apply]
  rw [show ∀ a b c d : ModTwoCochain M₇ 7, a + (b + c) + (d + b) = (b + b) + (d + a + c) from
    fun _ _ _ _ ↦ by abel, zmod2_cochain_add_self, zero_add]

/-- Commutativity of the singular cup product over $\mathbb{Z}_2$ (where $-1 = 1$). -/
theorem singularCup_zmod2_comm (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) p)
    (b : X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) q) :
    X.singularCup (ZMod 2) (MonoidalCategory.leftUnitor _).inv
        (MonoidalCategory.leftUnitor _).hom q p n (by omega) b a =
      X.singularCup (ZMod 2) (MonoidalCategory.leftUnitor _).inv
        (MonoidalCategory.leftUnitor _).hom p q n h a b := by
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  let U := MonoidalCategory.tensorUnit (ModuleCat.{0} (ZMod 2))
  have hμ : (BraidedCategory.braiding U M).hom ≫ (MonoidalCategory.leftUnitor M).hom =
      (MonoidalCategory.leftUnitor M).hom := by
    rw [braiding_tensorUnit_left, Category.assoc]
    change (MonoidalCategory.leftUnitor M).hom ≫
      (MonoidalCategory.rightUnitor U).inv ≫ (MonoidalCategory.leftUnitor U).hom = _
    rw [← MonoidalCategory.unitors_inv_equal, Iso.inv_hom_id, Category.comp_id]
  exact (X.singularCup_gradedComm_tensorUnit (ZMod 2) hμ h a b).trans
    (zmod2_neg_one_pow_zsmul (p * q) _)

end DWActionsCochains

/-- `fig:GS2_GS3_SymTFT` (`main.tex` L1320–1355): $\mathrm{GS3}$, $\mathrm{GS2}^{(V)}$, $\sigma$,
$\tau$ actions on `PolarizationPair`. -/
theorem fig_gs2_gs3_symtft_web :
    (gs3Perm • so8Minus = sc8Plus ∧ gs3Perm • sc8Plus = ss8Minus ∧
      gs3Perm • ss8Minus = so8Minus ∧ gs3Perm • so8Plus = sc8Minus ∧
      gs3Perm • sc8Minus = ss8Plus ∧ gs3Perm • ss8Plus = so8Plus) ∧
    (gs2Perm .V • so8Minus = so8Plus ∧ gs2Perm .V • so8Plus = so8Minus ∧
      gs2Perm .V • sc8Plus = ss8Plus ∧ gs2Perm .V • ss8Plus = sc8Plus ∧
      gs2Perm .V • ss8Minus = sc8Minus ∧ gs2Perm .V • sc8Minus = ss8Minus) ∧
    (sigmaOp so8Minus = sc8Minus ∧ sigmaOp sc8Minus = so8Minus ∧
      sigmaOp sc8Plus = ss8Plus ∧ sigmaOp ss8Plus = sc8Plus ∧
      sigmaOp ss8Minus = so8Plus ∧ sigmaOp so8Plus = ss8Minus) ∧
    (tauOp so8Minus = so8Plus ∧ tauOp so8Plus = so8Minus ∧
      tauOp sc8Minus = sc8Plus ∧ tauOp sc8Plus = sc8Minus ∧
      tauOp ss8Plus = ss8Minus ∧ tauOp ss8Minus = ss8Plus) := by decide

end WuAndSymTFTWeb

/-! ## 3. Quadratic Refinements and Closed 6-Manifold Mod-2 Intersection Pairing -/

section ModTwoBilinearAndQuadratic

/-- Any alternating bilinear form over $\mathbb{Z}_2$ is symmetric. -/
theorem bilin_isSymm_of_isAlt {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hBalt : ∀ x : V, B x x = 0) : B.IsSymm := ⟨fun x y ↦ by
  have h0 := hBalt (x + y)
  simp only [map_add, LinearMap.add_apply, hBalt, zero_add, add_zero] at h0
  rw [add_comm] at h0; rw [eq_neg_of_add_eq_zero_left h0, (by decide : ∀ z : ZMod 2, -z = z)]⟩

/-- Every alternating $\mathbb{Z}_2$-bilinear form on a finite space admits a quadratic form. -/
theorem exists_quadraticForm_of_isAlt {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (B : LinearMap.BilinForm (ZMod 2) V) (hBalt : ∀ x : V, B x x = 0) :
    ∃ q : QuadraticForm (ZMod 2) V, ∀ x y : V, QuadraticMap.polar q x y = B x y := by
  classical
  have hBsymm := bilin_isSymm_of_isAlt hBalt
  let b := Module.finBasis (ZMod 2) V; let n := Module.finrank (ZMod 2) V
  let qfun : V → ZMod 2 := fun x ↦
    ∑ i : Fin n, ∑ j : Fin n, if i < j then b.repr x i * b.repr x j * B (b i) (b j) else 0
  have hsmul (a : ZMod 2) (x : V) : qfun (a • x) = (a * a) • qfun x := by
    simp only [qfun, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hpol (x y : V) : qfun (x + y) - qfun x - qfun y = B x y := by
    have hBexp : B x y = ∑ i : Fin n, ∑ j : Fin n, b.repr x i * b.repr y j * B (b i) (b j) := by
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then
        b.repr x i * b.repr y j * B (b i) (b j) else 0) = ∑ i : Fin n, ∑ j : Fin n,
        if i < j then b.repr y i * b.repr x j * B (b i) (b j) else 0 :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with h <;> [rw [hBsymm.eq (b j) (b i)]; rfl]; ring)
    have h1 : qfun (x + y) - qfun x - qfun y = (∑ i : Fin n, ∑ j : Fin n, if i < j then
        b.repr x i * b.repr y j * B (b i) (b j) else 0) + ∑ i : Fin n, ∑ j : Fin n,
        if j < i then b.repr x i * b.repr y j * B (b i) (b j) else 0 := by
      rw [hswap]; simp only [qfun, map_add, Finsupp.coe_add, Pi.add_apply,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [h1, hBexp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rcases lt_trichotomy i j with hij | rfl | hji <;>
      [simp [hij, hij.not_gt]; simp [hBalt (b i)]; simp [hji, hji.not_gt]]
  exact ⟨⟨qfun, hsmul, ⟨B, fun x y ↦ by linear_combination hpol x y⟩⟩, hpol⟩

/-- Intersection pairing $\langle x \cup y, [M_6] \rangle$ on $H^3(M_6; \mathbb{Z}_2)$. -/
def modTwoIntersectionPairing (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆] :
    LinearMap.BilinForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3) :=
  (TopCat.of M₆).singularIntersectionPairing (ZMod 2) 3 3 6 (by decide)
    (TopologicalSpace.fundamentalClass (ZMod 2) 6 M₆)

/-- Defining equation of `modTwoIntersectionPairing`. -/
theorem modTwoIntersectionPairing_def (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆] :
    modTwoIntersectionPairing M₆ = (TopCat.of M₆).singularIntersectionPairing (ZMod 2) 3 3 6
      (by decide) (TopologicalSpace.fundamentalClass (ZMod 2) 6 M₆) := by
  rw [modTwoIntersectionPairing]

/-- Symmetry of the mod-2 intersection pairing on $H^3(M_6; \mathbb{Z}_2)$. -/
theorem modTwoIntersectionPairing_isSymm (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆] :
    (modTwoIntersectionPairing M₆).IsSymm := ⟨fun x y ↦ by
  simp only [modTwoIntersectionPairing_def, TopCat.singularIntersectionPairing_apply]
  rw [singularCup_zmod2_comm (TopCat.of M₆) (by decide) x y]⟩

/-- Nondegeneracy of `modTwoIntersectionPairing M₆` when $H^3(M_6; \mathbb{Z}_2)$ is finite. -/
theorem modTwoIntersectionPairing_nondegenerate (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    [Finite ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)] :
    (modTwoIntersectionPairing M₆).Nondegenerate := by
  let T := (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M₆))
  have : Finite T := Finite.of_equiv _
    (TopologicalSpace.poincareCapEquiv (ZMod 2) 6 M₆ (p := 3) (q := 3) (by decide)).toEquiv
  have : Module.Finite (ZMod 2) T := Module.Finite.of_finite
  rw [modTwoIntersectionPairing_def]
  exact (TopologicalSpace.IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing
    (ZMod 2) 6 M₆ (p := 3) (q := 3) (by decide)).nondegenerate

/-- On a closed $\mathbb{Z}_2$-PD 6-space with finite $H^3$ and alternating $B$, $q$ exists. -/
theorem exists_quadraticForm_modTwoIntersectionPairing (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    [Finite ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)]
    (hBalt : ∀ x, modTwoIntersectionPairing M₆ x x = 0) :
    ∃ q : QuadraticForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3),
      ∀ x y, QuadraticMap.polar q x y = modTwoIntersectionPairing M₆ x y :=
  exists_quadraticForm_of_isAlt (modTwoIntersectionPairing M₆) hBalt

end ModTwoBilinearAndQuadratic

/-! ## 4. Dimension-3 Defect Algebra $D_3^{(I)}(M_3)$ and Quantum Torus Relations -/

section D3Algebra

/-- Trivial dimension-3 defect $D_3^{(\mathrm{id})}(a) = 1$ (eqs. (4.26)–(4.28)). -/
@[expose] def d3IdOp {V : Type*} (_ : V) : Module.End ℂ (V → ℂ) := 1

/-- Shift operator $S(a) : Z \mapsto (c \mapsto Z(c + a))$. -/
def d3ShiftOp {V : Type*} [AddCommGroup V] (a : V) : Module.End ℂ (V → ℂ) where
  toFun Z c := Z (c + a); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `d3ShiftOp`. -/
@[simp] theorem d3ShiftOp_apply {V : Type*} [AddCommGroup V] (a : V) (Z : V → ℂ) (c : V) :
    d3ShiftOp a Z c = Z (c + a) := by rw [d3ShiftOp]; rfl

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma v_add_self (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]; change (0 : ZMod 2) • x = 0; simp

private lemma polar_add_eq (q : QuadraticForm (ZMod 2) V) {B : LinearMap.BilinForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (a b : V) :
    q (a + b) = q a + q b + B a b := by rw [QuadraticMap.map_add q a b, hq a b]

private lemma bilin_isSymm_of_polar (q : QuadraticForm (ZMod 2) V)
    {B : LinearMap.BilinForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y) :
    B.IsSymm := ⟨fun x y ↦ by rw [← hq x y, ← hq y x, QuadraticMap.polar_comm]⟩

private lemma bilin_self_zero_of_polar (q : QuadraticForm (ZMod 2) V)
    {B : LinearMap.BilinForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (x : V) : B x x = 0 :=
  (hq x x).symm.trans (by rw [QuadraticMap.polar_self, two_nsmul]; exact v_add_self (q x))

/-- Phase operator $M(a) : Z \mapsto (c \mapsto (-1)^{B(a,c)} Z(c))$. -/
def d3PhaseOp (B : LinearMap.BilinForm (ZMod 2) V) (a : V) : Module.End ℂ (V → ℂ) where
  toFun Z c := modTwoSign (B a c) * Z c
  map_add' _ _ := by ext c; simp [mul_add]
  map_smul' _ _ := by ext c; simp; ring

/-- Evaluation of `d3PhaseOp`. -/
@[simp] theorem d3PhaseOp_apply (B : LinearMap.BilinForm (ZMod 2) V) (a : V) (Z : V → ℂ)
    (c : V) : d3PhaseOp B a Z c = modTwoSign (B a c) * Z c := by rw [d3PhaseOp]; rfl

/-- Scalar quadratic phase operator $Q(a) : Z \mapsto (-1)^{q(a)} Z$. -/
@[expose] def d3QuadOp (q : QuadraticForm (ZMod 2) V) (a : V) : Module.End ℂ (V → ℂ) :=
  modTwoSign (q a) • 1

/-- Dimension-3 defect $D_3^{(I)}(a)$ on $(V \to \mathbb{C})$ (eqs. (4.26)–(4.32)). -/
def d3Op (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) :
    TrialityLabel → V → Module.End ℂ (V → ℂ)
  | .S, a => d3QuadOp q a * d3PhaseOp B a
  | .C, a => d3QuadOp q a * d3ShiftOp a
  | .V, a => d3PhaseOp B a * d3ShiftOp a

/-- Defining equation of `d3Op` on `.S`. -/
theorem d3Op_S_def (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) (a : V) :
    d3Op B q .S a = d3QuadOp q a * d3PhaseOp B a := by rw [d3Op]

/-- Defining equation of `d3Op` on `.C`. -/
theorem d3Op_C_def (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) (a : V) :
    d3Op B q .C a = d3QuadOp q a * d3ShiftOp a := by rw [d3Op]

/-- Defining equation of `d3Op` on `.V`. -/
theorem d3Op_V_def (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) (a : V) :
    d3Op B q .V a = d3PhaseOp B a * d3ShiftOp a := by rw [d3Op]

/-- Evaluation of `d3Op B q .S a` on `Z` at `c`. -/
@[simp] theorem d3Op_S_apply (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V)
    (a : V) (Z : V → ℂ) (c : V) : d3Op B q .S a Z c = modTwoSign (q a + B a c) * Z c := by
  rw [d3Op_S_def, mul_apply_eq_comp, d3QuadOp]; simp [modTwoSign_add, mul_assoc]

/-- Evaluation of `d3Op B q .C a` on `Z` at `c`. -/
@[simp] theorem d3Op_C_apply (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V)
    (a : V) (Z : V → ℂ) (c : V) : d3Op B q .C a Z c = modTwoSign (q a) * Z (c + a) := by
  rw [d3Op_C_def, mul_apply_eq_comp, d3QuadOp]; simp

/-- Evaluation of `d3Op B q .V a` on `Z` at `c`. -/
@[simp] theorem d3Op_V_apply (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V)
    (a : V) (Z : V → ℂ) (c : V) : d3Op B q .V a Z c = modTwoSign (B a c) * Z (c + a) := by
  rw [d3Op_V_def, mul_apply_eq_comp, d3PhaseOp_apply, d3ShiftOp_apply]

/-- On the trivial cycle `0 : V`, $D_3^{(I)}(0) = 1$. -/
@[simp] theorem d3Op_zero (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V)
    (I : TrialityLabel) : d3Op B q I 0 = 1 := by ext Z c; cases I <;> simp

/-- Order-2 self-fusion $D_3^{(I)}(a) D_3^{(I)}(a) = 1$ (eq. (4.29)). -/
@[simp] theorem d3Op_mul_self (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (I : TrialityLabel) (a : V) :
    d3Op B q I a * d3Op B q I a = 1 := by
  ext Z c; cases I <;> simp only [mul_apply_eq_comp, d3Op_S_apply, d3Op_C_apply, d3Op_V_apply,
      map_add, add_assoc, v_add_self, add_zero, one_apply_eq_self] <;>
    (try rw [bilin_self_zero_of_polar q hq a, add_zero]) <;>
    rw [← mul_assoc, modTwoSign_mul_self, one_mul]

/-- Pairwise fusion $D_3^{(I)}(a) D_3^{(J)}(a) = D_3^{(K)}(a)$ for distinct $I, J, K$ (4.30). -/
theorem d3Op_mul_of_ne (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) (a : V) :
    d3Op B q I a * d3Op B q J a = d3Op B q K a := by
  ext Z c; have hBa : B a a = 0 := bilin_self_zero_of_polar q hq a
  cases I <;> cases J <;> cases K <;> (try exact absurd rfl hIJ) <;>
    (try exact absurd rfl hIK) <;> (try exact absurd rfl hJK) <;>
    (simp only [mul_apply_eq_comp, d3Op_S_apply, d3Op_C_apply, d3Op_V_apply, map_add, hBa,
      add_zero, add_assoc, v_add_self, modTwoSign_add];
     rcases zmod2_cases (q a) with h1 | h1 <;> rcases zmod2_cases (B a c) with h2 | h2 <;>
       simp [h1, h2])

/-- Triple fusion $D_3^{(S)}(a) D_3^{(C)}(a) D_3^{(V)}(a) = 1$ (eq. (4.30)). -/
theorem d3Op_S_mul_C_mul_V (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (a : V) :
    d3Op B q .S a * d3Op B q .C a * d3Op B q .V a = 1 := by
  rw [d3Op_mul_of_ne B hq (by decide : TrialityLabel.S ≠ .C)
    (by decide : TrialityLabel.S ≠ .V) (by decide : TrialityLabel.C ≠ .V), d3Op_mul_self B hq]

/-- Braiding $D_3^{(I)}(a) D_3^{(J)}(b) = (-1)^{B(a,b)} D_3^{(J)}(b) D_3^{(I)}(a)$ (4.31). -/
theorem d3Op_comm_of_ne (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) {I J : TrialityLabel} (hIJ : I ≠ J)
    (a b : V) :
    d3Op B q I a * d3Op B q J b = modTwoSign (B a b) • (d3Op B q J b * d3Op B q I a) := by
  have hsymm := bilin_isSymm_of_polar q hq; ext Z c; cases I <;> cases J <;>
    (try exact absurd rfl hIJ) <;>
    (simp only [LinearMap.smul_apply, mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul, d3Op_S_apply,
      d3Op_C_apply, d3Op_V_apply, map_add, hsymm.eq b a, add_assoc, add_right_comm c a b,
      modTwoSign_add];
     rcases zmod2_cases (q a) with h1 | h1 <;> rcases zmod2_cases (q b) with h2 | h2 <;>
       rcases zmod2_cases (B a b) with h3 | h3 <;> simp [h1, h2, h3] <;> ring)

/-- Quantum torus fusion $D_3^{(I)}(a + b) = (-1)^{B(a,b)} D_3^{(I)}(a) D_3^{(I)}(b)$ (4.32). -/
theorem d3Op_add (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (I : TrialityLabel) (a b : V) :
    d3Op B q I (a + b) = modTwoSign (B a b) • (d3Op B q I a * d3Op B q I b) := by
  have hsymm := bilin_isSymm_of_polar q hq; ext Z c; cases I <;>
    simp only [d3Op_S_apply, d3Op_C_apply, d3Op_V_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      Pi.smul_apply, smul_eq_mul, polar_add_eq q hq a b, map_add, LinearMap.add_apply,
      hsymm.eq b a, modTwoSign_add, add_assoc] <;>
    [ring; ring; (rcases zmod2_cases (B a b) with h1 | h1 <;> simp [h1] <;> ring)]

/-- Equivalent quantum torus form $D_3^{(I)}(a) D_3^{(I)}(b) = (-1)^{B(a,b)} D_3^{(I)}(a + b)$. -/
theorem d3Op_mul_add_eq (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (I : TrialityLabel) (a b : V) :
    d3Op B q I a * d3Op B q I b = modTwoSign (B a b) • d3Op B q I (a + b) := by
  rw [d3Op_add B hq I a b, smul_smul, modTwoSign_mul_self, one_smul]

/-- Intermediate $D_3$ product identity $D_3^{(I)}(a) D_3^{(J)}(b) = D_3^{(J)}(a + b)
D_3^{(K)}(a)$ for every permutation $(I, J, K)$ of $(S, C, V)$ (eqs. (4.42)–(4.43)). -/
theorem d3Op_mul_relabel (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) (a b : V) :
    d3Op B q I a * d3Op B q J b = d3Op B q J (a + b) * d3Op B q K a := by
  rw [← d3Op_mul_of_ne B hq hJK hIJ.symm hIK.symm a, mul_assoc,
    d3Op_comm_of_ne B hq hJK.symm a b, Algebra.mul_smul_comm, ← mul_assoc (d3Op B q J a),
    ← Algebra.smul_mul_assoc, ← d3Op_add B hq J a b]

/-- Closed 6-manifold specialization of the $D_3^{(I)}(M_3)$ operator algebra (eqs. (4.29)–(4.32))
using `modTwoIntersectionPairing M₆`. -/
theorem d3Op_algebra_manifold6 (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    {q : QuadraticForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)}
    (hq : ∀ x y, QuadraticMap.polar q x y = modTwoIntersectionPairing M₆ x y) :
    let B := modTwoIntersectionPairing M₆
    (∀ I a, d3Op B q I a * d3Op B q I a = 1) ∧
    (∀ a, d3Op B q .S a * d3Op B q .C a * d3Op B q .V a = 1) ∧
    (∀ {I J} (_ : I ≠ J) a b,
      d3Op B q I a * d3Op B q J b = modTwoSign (B a b) • (d3Op B q J b * d3Op B q I a)) ∧
    (∀ I a b, d3Op B q I (a + b) = modTwoSign (B a b) • (d3Op B q I a * d3Op B q I b)) :=
  ⟨d3Op_mul_self _ hq, d3Op_S_mul_C_mul_V _ hq, (d3Op_comm_of_ne _ hq ·), d3Op_add _ hq⟩

end D3Algebra

/-! ## 5. Codimension-1 Defects $D_6^{(I)}, T_6, \overline{T}_6$, Fusions, and $S_3$ Action -/

section D6T6Algebra

/-- Unitary normalization $|V|^{-1/2}$ removing Euler counterterms in the $S_3$ rep. -/
def normFactor (V : Type*) [Fintype V] : ℂ := ((Real.sqrt (Fintype.card V : ℝ) : ℂ))⁻¹

/-- Defining equation of `normFactor`. -/
theorem normFactor_def (V : Type*) [Fintype V] :
    normFactor V = ((Real.sqrt (Fintype.card V : ℝ) : ℂ))⁻¹ := by rw [normFactor]

/-- `normFactor V ^ 2 * Fintype.card V = 1` whenever `Nonempty V`. -/
theorem normFactor_sq_mul_card {V : Type*} [Fintype V] [Nonempty V] :
    normFactor V ^ 2 * (Fintype.card V : ℂ) = 1 := by
  rw [normFactor_def, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

private lemma stackSptOp_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (c : V) :
    stackSptOp q Z c = Z c * modTwoSign (q c) := rfl

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Codimension-1 GS2 defect $D_6^{(I)} = N \sum_{a \in V} D_3^{(I)}(a)$ (eq. (4.33)). -/
def d6Op (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (q : QuadraticForm (ZMod 2) V)
    (I : TrialityLabel) : Module.End ℂ (V → ℂ) := N • ∑ a : V, d3Op B q I a

/-- Defining equation of `d6Op`. -/
theorem d6Op_def (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (q : QuadraticForm (ZMod 2) V)
    (I : TrialityLabel) : d6Op B N q I = N • ∑ a : V, d3Op B q I a := by rw [d6Op]

/-- Codimension-1 GS3 triality defect $T_6 = D_6^{(S)} \otimes D_6^{(C)}$ (eq. (4.38)). -/
def t6Op (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (q : QuadraticForm (ZMod 2) V) :
    Module.End ℂ (V → ℂ) := d6Op B N q .S * d6Op B N q .C

/-- Defining equation of `t6Op`. -/
theorem t6Op_def (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (q : QuadraticForm (ZMod 2) V) :
    t6Op B N q = d6Op B N q .S * d6Op B N q .C := by rw [t6Op]

/-- Inverse GS3 triality defect $\overline{T}_6 = D_6^{(C)} \otimes D_6^{(S)}$ (eq. (4.39)). -/
def t6BarOp (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (q : QuadraticForm (ZMod 2) V) :
    Module.End ℂ (V → ℂ) := d6Op B N q .C * d6Op B N q .S

/-- Defining equation of `t6BarOp`. -/
theorem t6BarOp_def (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (q : QuadraticForm (ZMod 2) V) :
    t6BarOp B N q = d6Op B N q .C * d6Op B N q .S := by rw [t6BarOp]

/-- Normalized GS2 defect without Euler counterterm factors. -/
def d6NormOp (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V)
    (I : TrialityLabel) : Module.End ℂ (V → ℂ) := d6Op B (normFactor V) q I

/-- Defining equation of `d6NormOp`. -/
theorem d6NormOp_def (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V)
    (I : TrialityLabel) : d6NormOp B q I = d6Op B (normFactor V) q I := by rw [d6NormOp]

/-- Normalized GS3 defect $T_6$ without Euler counterterm factors. -/
def t6NormOp (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) :
    Module.End ℂ (V → ℂ) := t6Op B (normFactor V) q

/-- Defining equation of `t6NormOp`. -/
theorem t6NormOp_def (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) :
    t6NormOp B q = t6Op B (normFactor V) q := by rw [t6NormOp]

/-- Normalized inverse GS3 defect $\overline{T}_6$ without Euler counterterm factors. -/
def t6BarNormOp (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) :
    Module.End ℂ (V → ℂ) := t6BarOp B (normFactor V) q

/-- Defining equation of `t6BarNormOp`. -/
theorem t6BarNormOp_def (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) :
    t6BarNormOp B q = t6BarOp B (normFactor V) q := by rw [t6BarNormOp]

private lemma gaugeOp_eq (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (Z : V → ℂ) (c : V) :
    gaugeOp B N Z c = N * ∑ x : V, Z x * modTwoSign (B x c) := rfl

private lemma twistedGaugeOp_eq (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (c : V) :
    twistedGaugeOp B N q Z c = N * ∑ x : V, Z x * modTwoSign (q x + B x c) := rfl

private lemma arfKervairePartition_eq (N : ℂ) (q : QuadraticForm (ZMod 2) V) :
    arfKervairePartition N q = N * ∑ x : V, modTwoSign (q x) := rfl

/-- Connection to `CollarAndFourier.gaugeOp`: `d6Op B N q .V Z = gaugeOp B N Z`. -/
theorem d6Op_V_apply (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (Z : V → ℂ) :
    d6Op B N q .V Z = gaugeOp B N Z := by
  ext c; simp only [d6Op_def, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, d3Op_V_apply, gaugeOp_eq]
  refine congrArg (N * ·) (Fintype.sum_equiv (Equiv.addLeft c) _ _ fun a ↦ ?_)
  dsimp; rw [map_add, LinearMap.add_apply, bilin_self_zero_of_polar q hq c, zero_add, mul_comm]

/-- `d6Op B N q .S Z = arfKervairePartition N q • stackSptOp q Z`. -/
theorem d6Op_S_apply (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (Z : V → ℂ) :
    d6Op B N q .S Z = arfKervairePartition N q • stackSptOp q Z := by
  ext c; simp only [d6Op_def, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, d3Op_S_apply, arfKervairePartition_eq, stackSptOp_eq,
    ← Finset.sum_mul]
  rw [show (∑ a : V, modTwoSign (q a + B a c)) =
      ∑ a : V, modTwoSign (q (a + c)) * modTwoSign (q c) from Finset.sum_congr rfl fun a _ ↦ by
    rw [← modTwoSign_add, polar_add_eq q hq a c]; congr 1; linear_combination -(v_add_self (q c)),
    ← Finset.sum_mul, Fintype.sum_equiv (Equiv.addRight c)
      (fun x ↦ modTwoSign (q (x + c))) (fun x ↦ modTwoSign (q x)) fun _ ↦ rfl]; ring

/-- `d6Op B N q .C Z = stackSptOp q (twistedGaugeOp B N q Z)`. -/
theorem d6Op_C_apply (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (Z : V → ℂ) :
    d6Op B N q .C Z = stackSptOp q (twistedGaugeOp B N q Z) := by
  have hsymm := bilin_isSymm_of_polar q hq; ext c
  simp only [d6Op_def, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, d3Op_C_apply, stackSptOp_eq, twistedGaugeOp_eq, mul_assoc N]
  congr 1; rw [Finset.sum_mul]; refine Fintype.sum_equiv (Equiv.addLeft c) _ _ fun a ↦ ?_
  have hqac : q a = q c + (q (c + a) + B (c + a) c) := by
    rw [polar_add_eq q hq c a, map_add, LinearMap.add_apply, bilin_self_zero_of_polar q hq c,
      zero_add, hsymm.eq a c]; linear_combination -(v_add_self (q c)) - (v_add_self (B c a))
  dsimp; rw [hqac, modTwoSign_add, modTwoSign_add]; ring

/-- `t6Op B N q Z = arfKervairePartition N q • twistedGaugeOp B N q Z`. -/
theorem t6Op_apply (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (Z : V → ℂ) :
    t6Op B N q Z = arfKervairePartition N q • twistedGaugeOp B N q Z := by
  rw [t6Op_def, mul_apply_eq_comp, d6Op_C_apply B N hq, d6Op_S_apply B N hq,
    stackSptOp_comp_stackSptOp]

/-- `t6BarOp B N q Z = arfKervairePartition N q • gaugeStackOp B N q Z`. -/
theorem t6BarOp_apply (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (Z : V → ℂ) :
    t6BarOp B N q Z = arfKervairePartition N q • gaugeStackOp B N q Z := by
  rw [t6BarOp_def, mul_apply_eq_comp, d6Op_S_apply B N hq, map_smul, d6Op_C_apply B N hq,
    twistedGaugeOp_eq_gaugeOp_stackSptOp, stackSptOp_comp_stackSptOp,
    gaugeStackOp_eq_stackSptOp_gaugeOp]

/-- Action of `d6Op I` on `d3Op I a`: they commute (eq. (4.34), `fig:D3_D6`). -/
theorem d3Op_mul_d6Op_self (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) (I : TrialityLabel) (a : V) :
    d3Op B q I a * d6Op B N q I = d6Op B N q I * d3Op B q I a := by
  have hsymm := bilin_isSymm_of_polar q hq
  simp only [d6Op_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by
    rw [d3Op_mul_add_eq B hq I a b, d3Op_mul_add_eq B hq I b a, add_comm b a, hsymm.eq b a])

/-- Action of `d6Op J` on `d3Op I a` (`I ≠ J`): `gs2Perm J I` (eq. (4.35), `fig:D3_D6`). -/
theorem d3Op_mul_d6Op_of_ne (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) {I J : TrialityLabel} (hIJ : I ≠ J)
    (a : V) :
    d3Op B q I a * d6Op B N q J = d6Op B N q J * d3Op B q (gs2Perm J I) a := by
  have hIK : I ≠ gs2Perm J I := by cases I <;> cases J <;> first | exact absurd rfl hIJ | decide
  have hJK : J ≠ gs2Perm J I := by cases I <;> cases J <;> first | exact absurd rfl hIJ | decide
  simp only [d6Op_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]; congr 1
  refine (Finset.sum_congr rfl fun b _ ↦ (d3Op_comm_of_ne B hq hIJ a b).trans ?_).trans
    (Fintype.sum_equiv (Equiv.addRight a)
      (fun b ↦ d3Op B q J (b + a) * d3Op B q (gs2Perm J I) a)
      (fun b ↦ d3Op B q J b * d3Op B q (gs2Perm J I) a) fun _ ↦ rfl)
  rw [← d3Op_mul_of_ne B hq hJK hIJ.symm hIK.symm a, ← mul_assoc, ← Algebra.smul_mul_assoc,
    (bilin_isSymm_of_polar q hq).eq a _, ← d3Op_add B hq J _ a]

private lemma d6Op_mul_d6Op_cyclic_aux (B : LinearMap.BilinForm (ZMod 2) V)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ)
    (I J K : TrialityLabel) (h : I ≠ J ∧ I ≠ K ∧ J ≠ K := by decide) :
    d6Op B N q I * d6Op B N q J = d6Op B N q J * d6Op B N q K := by
  obtain ⟨hIJ, hIK, hJK⟩ := h
  simp only [d6Op_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]; congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm))
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun b _ ↦ d3Op_mul_relabel B hq hIJ hIK hJK a b).trans
    (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ ↦ rfl)

/-- The three equivalent forms of $T_6 = D_6^{(S)} D_6^{(C)} = D_6^{(C)} D_6^{(V)} =
D_6^{(V)} D_6^{(S)}$ (eqs. (4.38), (4.40)). -/
theorem t6Op_three_forms (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) :
    t6Op B N q = d6Op B N q .S * d6Op B N q .C ∧
    t6Op B N q = d6Op B N q .C * d6Op B N q .V ∧
    t6Op B N q = d6Op B N q .V * d6Op B N q .S :=
  have h1 := d6Op_mul_d6Op_cyclic_aux B hq N .S .C .V
  have h2 := d6Op_mul_d6Op_cyclic_aux B hq N .C .V .S
  ⟨t6Op_def B N q, (t6Op_def B N q).trans h1, (t6Op_def B N q).trans (h1.trans h2)⟩

/-- The three equivalent forms of $\overline{T}_6 = D_6^{(C)} D_6^{(S)} = D_6^{(S)} D_6^{(V)} =
D_6^{(V)} D_6^{(C)}$ (eqs. (4.39), (4.41)). -/
theorem t6BarOp_three_forms (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) :
    t6BarOp B N q = d6Op B N q .C * d6Op B N q .S ∧
    t6BarOp B N q = d6Op B N q .S * d6Op B N q .V ∧
    t6BarOp B N q = d6Op B N q .V * d6Op B N q .C :=
  have h1 := d6Op_mul_d6Op_cyclic_aux B hq N .C .S .V
  have h2 := d6Op_mul_d6Op_cyclic_aux B hq N .S .V .C
  ⟨t6BarOp_def B N q, (t6BarOp_def B N q).trans h1, (t6BarOp_def B N q).trans (h1.trans h2)⟩

private lemma d3Op_mul_d6_pair (B : LinearMap.BilinForm (ZMod 2) V)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ)
    (I J K : TrialityLabel) (a : V) :
    d3Op B q I a * (d6Op B N q J * d6Op B N q K) =
      (d6Op B N q J * d6Op B N q K) * d3Op B q (gs2Perm K (gs2Perm J I)) a := by
  have hstep (X Y : TrialityLabel) :
      d3Op B q X a * d6Op B N q Y = d6Op B N q Y * d3Op B q (gs2Perm Y X) a :=
    (eq_or_ne X Y).elim (fun h ↦ h ▸ by rw [d3Op_mul_d6Op_self B hq]; congr 2; cases X <;> rfl)
      fun h ↦ d3Op_mul_d6Op_of_ne B hq N h a
  rw [← mul_assoc, hstep I J, mul_assoc, hstep _ K, ← mul_assoc]

/-- Action of $T_6$ on $D_3^{(I)}$: $D_3^{(I)}(a) T_6 = T_6 D_3^{(\mathrm{gs3Perm}(I))}(a)$
(eq. (4.44), `fig:D3_T6` left, Appendix B.1). -/
theorem d3Op_mul_t6Op (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) (I : TrialityLabel) (a : V) :
    d3Op B q I a * t6Op B N q = t6Op B N q * d3Op B q (gs3Perm I) a := by
  rw [t6Op_def, d3Op_mul_d6_pair B hq]; cases I <;> rfl

/-- Action of $\overline{T}_6$ on $D_3^{(I)}$ (eq. (4.45), `fig:D3_T6` right). -/
theorem d3Op_mul_t6BarOp (B : LinearMap.BilinForm (ZMod 2) V) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) (I : TrialityLabel) (a : V) :
    d3Op B q I a * t6BarOp B N q = t6BarOp B N q * d3Op B q (gs3BarPerm I) a := by
  rw [t6BarOp_def, d3Op_mul_d6_pair B hq]; cases I <;> rfl

/-- Fusion $D_6^{(I)} \otimes D_6^{(I)} = N^2 |V| \cdot 1$ (eqs. (4.36)–(4.37)). -/
theorem d6Op_mul_self {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.Nondegenerate)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (N : ℂ) (I : TrialityLabel) :
    d6Op B N q I * d6Op B N q I =
      (N ^ 2 * (Fintype.card V : ℂ)) • (1 : Module.End ℂ (V → ℂ)) := by
  classical
  simp only [d6Op_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← sq N]
  rw [Finset.sum_mul]; have hsymm := bilin_isSymm_of_polar q hq
  have h1 : (∑ a : V, d3Op B q I a * ∑ b : V, d3Op B q I b) =
      ∑ c : V, (∑ a : V, modTwoSign (B a c)) • d3Op B q I c :=
    (Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun b _ ↦ d3Op_mul_add_eq B hq I a b).trans
        (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun c ↦ by
          dsimp; rw [map_add, bilin_self_zero_of_polar q hq a, zero_add])).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ ↦ Finset.sum_smul.symm))
  rw [h1]; simp_rw [show ∀ c : V, ∑ a : V, modTwoSign (B a c) =
      if c = 0 then (Fintype.card V : ℂ) else 0 from fun c ↦ (Finset.sum_congr rfl fun a _ ↦
    by rw [hsymm.eq a c]).trans (sum_modTwoSign_bilin_eq_ite hB c),
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, d3Op_zero, smul_smul]

private lemma gaugingNorm6_sq_mul_card (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    [Fintype ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)] :
    (gaugingNorm6 (TopCat.of M₆) : ℂ) ^ 2 *
      (Fintype.card ((TopCat.of M₆).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3) : ℂ) =
      (eulerCounterterm6 (TopCat.of M₆) : ℂ)⁻¹ := by
  rw [← Nat.card_eq_fintype_card, ← modTwoCohCard_eq_natCard]
  exact_mod_cast gaugingNorm6_sq_mul_mid M₆

/-- Closed 6-manifold specialization of `d6Op_mul_self` producing $\chi^{-1}$ (eq. (4.37)). -/
theorem d6Op_mul_self_manifold6 (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    [Fintype ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)]
    {q : QuadraticForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)}
    (hq : ∀ x y, QuadraticMap.polar q x y = modTwoIntersectionPairing M₆ x y)
    (I : TrialityLabel) :
    d6Op (modTwoIntersectionPairing M₆) (gaugingNorm6 (TopCat.of M₆) : ℂ) q I *
        d6Op (modTwoIntersectionPairing M₆) (gaugingNorm6 (TopCat.of M₆) : ℂ) q I =
      (eulerCounterterm6 (TopCat.of M₆) : ℂ)⁻¹ • 1 := by
  rw [d6Op_mul_self (modTwoIntersectionPairing_nondegenerate M₆) hq, gaugingNorm6_sq_mul_card M₆]

/-- Normalized GS2 defects satisfy `d6NormOp B q I * d6NormOp B q I = 1`. -/
@[simp] theorem d6NormOp_mul_self {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.Nondegenerate)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (I : TrialityLabel) : d6NormOp B q I * d6NormOp B q I = 1 := by
  rw [d6NormOp_def, d6Op_mul_self hB hq, normFactor_sq_mul_card, one_smul]

/-- All four non-abelian GS2–GS3 fusion rules (eq. (4.46), Appendix B.1). -/
theorem d6Op_t6Op_fusions {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.Nondegenerate)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) :
    (∀ J : TrialityLabel, d6Op B N q J * t6Op B N q =
      (N ^ 2 * (Fintype.card V : ℂ)) • d6Op B N q (gs3BarPerm J)) ∧
    (∀ J : TrialityLabel, d6Op B N q J * t6BarOp B N q =
      (N ^ 2 * (Fintype.card V : ℂ)) • d6Op B N q (gs3Perm J)) ∧
    (∀ J : TrialityLabel, t6Op B N q * d6Op B N q J =
      (N ^ 2 * (Fintype.card V : ℂ)) • d6Op B N q (gs3Perm J)) ∧
    (∀ J : TrialityLabel, t6BarOp B N q * d6Op B N q J =
      (N ^ 2 * (Fintype.card V : ℂ)) • d6Op B N q (gs3BarPerm J)) := by
  obtain ⟨hT1, hT2, hT3⟩ := t6Op_three_forms B hq N
  obtain ⟨hB1, hB2, hB3⟩ := t6BarOp_three_forms B hq N; have hsq := d6Op_mul_self hB hq N
  refine ⟨fun J ↦ ?_, fun J ↦ ?_, fun J ↦ ?_, fun J ↦ ?_⟩
  · cases J <;> [rw [hT1]; rw [hT2]; rw [hT3]] <;> simp [← mul_assoc, hsq]
  · cases J <;> [rw [hB2]; rw [hB1]; rw [hB3]] <;> simp [← mul_assoc, hsq]
  · cases J <;> [rw [hT3]; rw [hT1]; rw [hT2]] <;> simp [mul_assoc, hsq]
  · cases J <;> [rw [hB1]; rw [hB3]; rw [hB2]] <;> simp [mul_assoc, hsq]

/-- All four GS3–GS3 fusion rules (eq. (4.47), Appendix B.1). -/
theorem t6Op_t6Op_fusions {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.Nondegenerate)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) :
    t6Op B N q * t6BarOp B N q = (N ^ 2 * (Fintype.card V : ℂ)) ^ 2 • 1 ∧
    t6BarOp B N q * t6Op B N q = (N ^ 2 * (Fintype.card V : ℂ)) ^ 2 • 1 ∧
    t6Op B N q * t6Op B N q = (N ^ 2 * (Fintype.card V : ℂ)) • t6BarOp B N q ∧
    t6BarOp B N q * t6BarOp B N q = (N ^ 2 * (Fintype.card V : ℂ)) • t6Op B N q := by
  obtain ⟨hT1, _, hT3⟩ := t6Op_three_forms B hq N
  obtain ⟨hB1, _, hB3⟩ := t6BarOp_three_forms B hq N; have hsq := d6Op_mul_self hB hq N
  refine ⟨by rw [hT1, hB1, mul_assoc, ← mul_assoc (d6Op B N q .C)]; simp [hsq, smul_smul, ← sq],
    by rw [hB1, hT1, mul_assoc, ← mul_assoc (d6Op B N q .S)]; simp [hsq, smul_smul, ← sq],
    by nth_rw 1 [hT3]; rw [hT1, mul_assoc, ← mul_assoc (d6Op B N q .S), hsq]; simp [← hB3],
    by nth_rw 1 [hB3]; rw [hB1, mul_assoc, ← mul_assoc (d6Op B N q .C), hsq]; simp [← hT3]⟩

/-- 6-manifold specialization of `d6Op_t6Op_fusions` and `t6Op_t6Op_fusions` (4.46)–(4.47). -/
theorem defect_fusions_manifold6 (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    [Fintype ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)]
    {q : QuadraticForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)}
    (hq : ∀ x y, QuadraticMap.polar q x y = modTwoIntersectionPairing M₆ x y) :
    let B := modTwoIntersectionPairing M₆
    let N : ℂ := (gaugingNorm6 (TopCat.of M₆) : ℂ)
    let χinv : ℂ := (eulerCounterterm6 (TopCat.of M₆) : ℂ)⁻¹
    (∀ J, d6Op B N q J * t6Op B N q = χinv • d6Op B N q (gs3BarPerm J)) ∧
    (∀ J, d6Op B N q J * t6BarOp B N q = χinv • d6Op B N q (gs3Perm J)) ∧
    (∀ J, t6Op B N q * d6Op B N q J = χinv • d6Op B N q (gs3Perm J)) ∧
    (∀ J, t6BarOp B N q * d6Op B N q J = χinv • d6Op B N q (gs3BarPerm J)) ∧
    t6Op B N q * t6BarOp B N q = χinv ^ 2 • 1 ∧ t6BarOp B N q * t6Op B N q = χinv ^ 2 • 1 ∧
    t6Op B N q * t6Op B N q = χinv • t6BarOp B N q ∧
    t6BarOp B N q * t6BarOp B N q = χinv • t6Op B N q := by
  have hB := modTwoIntersectionPairing_nondegenerate M₆
  have hD := d6Op_t6Op_fusions hB hq (gaugingNorm6 (TopCat.of M₆) : ℂ)
  have hT := t6Op_t6Op_fusions hB hq (gaugingNorm6 (TopCat.of M₆) : ℂ)
  simp only [gaugingNorm6_sq_mul_card M₆] at hD hT; exact ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, hT⟩

private inductive SymElem | id | t | tb | dS | dC | dV deriving DecidableEq

private def symElemOfPerm (π : Equiv.Perm TrialityLabel) : SymElem :=
  match π .V, π .S with
  | .V, .S => .id | .S, .C => .t | .C, .V => .tb
  | .V, .C => .dV | .C, .S => .dS | _, _ => .dC

private def permOfSymElem : SymElem → Equiv.Perm TrialityLabel
  | .id => 1 | .t => gs3BarPerm | .tb => gs3Perm
  | .dS => gs2Perm .S | .dC => gs2Perm .C | .dV => gs2Perm .V

private def mulSymElem : SymElem → SymElem → SymElem
  | .id, y => y | x, .id => x
  | .t, .t => .tb | .t, .tb => .id | .t, .dS => .dV | .t, .dC => .dS | .t, .dV => .dC
  | .tb, .t => .id | .tb, .tb => .t | .tb, .dS => .dC | .tb, .dC => .dV | .tb, .dV => .dS
  | .dS, .t => .dC | .dS, .tb => .dV | .dS, .dS => .id | .dS, .dC => .t | .dS, .dV => .tb
  | .dC, .t => .dV | .dC, .tb => .dS | .dC, .dS => .tb | .dC, .dC => .id | .dC, .dV => .t
  | .dV, .t => .dS | .dV, .tb => .dC | .dV, .dS => .t | .dV, .dC => .tb | .dV, .dV => .id

private def evalSymElem {M : Type*} [One M] (dS dC dV t tb : M) : SymElem → M
  | .id => 1 | .t => t | .tb => tb | .dS => dS | .dC => dC | .dV => dV

private lemma permOfSymElem_symElemOfPerm (π : Equiv.Perm TrialityLabel) :
    permOfSymElem (symElemOfPerm π) = π := by
  have hinj := π.injective; ext x; cases hV : π .V <;> cases hS : π .S <;> cases hC : π .C <;>
    cases x <;> first | exact absurd (hinj (hV.trans hS.symm)) (by decide) |
      exact absurd (hinj (hV.trans hC.symm)) (by decide) |
      exact absurd (hinj (hS.trans hC.symm)) (by decide) |
      simp [symElemOfPerm, permOfSymElem, hV, hS, hC]

private lemma symElemOfPerm_mul (x y : SymElem) :
    symElemOfPerm (permOfSymElem x * permOfSymElem y) = mulSymElem x y := by
  cases x <;> cases y <;> simp [symElemOfPerm, mulSymElem, permOfSymElem]

private lemma symElem_mul_monoid {M : Type*} [Monoid M] (dS dC dV t tb : M)
    (hSS : dS * dS = 1) (hCC : dC * dC = 1) (hVV : dV * dV = 1)
    (ht1 : t = dS * dC) (ht2 : t = dC * dV) (ht3 : t = dV * dS)
    (hb1 : tb = dC * dS) (hb2 : tb = dS * dV) (hb3 : tb = dV * dC) (x y : SymElem) :
    evalSymElem dS dC dV t tb (mulSymElem x y) =
      evalSymElem dS dC dV t tb x * evalSymElem dS dC dV t tb y := by
  cases x <;> cases y <;> dsimp only [mulSymElem, evalSymElem] <;> first
    | exact (one_mul _).symm | exact (mul_one _).symm | exact hSS.symm | exact hCC.symm
    | exact hVV.symm | exact ht1 | exact ht2 | exact ht3 | exact hb1 | exact hb2 | exact hb3
    | (rw [ht3, mul_assoc, hSS, mul_one]) | (rw [ht1, mul_assoc, hCC, mul_one])
    | (rw [ht2, mul_assoc, hVV, mul_one]) | (rw [hb1, mul_assoc, hSS, mul_one])
    | (rw [hb3, mul_assoc, hCC, mul_one]) | (rw [hb2, mul_assoc, hVV, mul_one])
    | (rw [ht1, ← mul_assoc, hSS, one_mul]) | (rw [ht2, ← mul_assoc, hCC, one_mul])
    | (rw [ht3, ← mul_assoc, hVV, one_mul]) | (rw [hb2, ← mul_assoc, hSS, one_mul])
    | (rw [hb1, ← mul_assoc, hCC, one_mul]) | (rw [hb3, ← mul_assoc, hVV, one_mul])
    | (nth_rw 1 [ht1]; rw [ht2, mul_assoc, ← mul_assoc dC, hCC, one_mul, hb2])
    | (nth_rw 1 [hb1]; rw [hb2, mul_assoc, ← mul_assoc dS, hSS, one_mul, ht2])
    | (rw [ht1, hb1, mul_assoc, ← mul_assoc dC, hCC, one_mul, hSS])
    | (rw [hb1, ht1, mul_assoc, ← mul_assoc dS, hSS, one_mul, hCC])

/-- Group homomorphism $S_3 = \mathrm{Perm}(\{S, C, V\}) \to^* \mathrm{End}_{\mathbb{C}}(V \to
\mathbb{C})$ realizing the normalized codimension-1 defects (eqs. (4.48)–(4.49)). -/
def symtftS3Hom (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.Nondegenerate)
    (q : QuadraticForm (ZMod 2) V) (hq : ∀ x y, QuadraticMap.polar q x y = B x y) :
    Equiv.Perm TrialityLabel →* Module.End ℂ (V → ℂ) where
  toFun π := evalSymElem (d6NormOp B q .S) (d6NormOp B q .C) (d6NormOp B q .V)
    (t6NormOp B q) (t6BarNormOp B q) (symElemOfPerm π)
  map_one' := rfl
  map_mul' π₁ π₂ := by
    have hD := d6NormOp_mul_self hB hq; obtain ⟨hT1, hT2, hT3⟩ := t6Op_three_forms B hq _
    obtain ⟨hB1, hB2, hB3⟩ := t6BarOp_three_forms B hq _
    conv_lhs => rw [← permOfSymElem_symElemOfPerm π₁, ← permOfSymElem_symElemOfPerm π₂]
    rw [symElemOfPerm_mul]; exact symElem_mul_monoid _ _ _ _ _ (hD .S) (hD .C) (hD .V)
      (t6NormOp_def B q ▸ hT1) (t6NormOp_def B q ▸ hT2) (t6NormOp_def B q ▸ hT3)
      (t6BarNormOp_def B q ▸ hB1) (t6BarNormOp_def B q ▸ hB2) (t6BarNormOp_def B q ▸ hB3) _ _

/-- `symtftS3Hom` dictionary (eq. (4.49)): $1 \mapsto 1$, $a \mapsto T_6$, $a^2 \mapsto$
$\overline{T}_6$, $b \mapsto D_6^{(S)}$, $a^2 b \mapsto D_6^{(C)}$, $a b \mapsto D_6^{(V)}$. -/
theorem symtftS3Hom_elements (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.Nondegenerate)
    (q : QuadraticForm (ZMod 2) V) (hq : ∀ x y, QuadraticMap.polar q x y = B x y) :
    symtftS3Hom B hB q hq 1 = 1 ∧ symtftS3Hom B hB q hq gs3BarPerm = t6NormOp B q ∧
    symtftS3Hom B hB q hq gs3Perm = t6BarNormOp B q ∧
    symtftS3Hom B hB q hq (gs2Perm .S) = d6NormOp B q .S ∧
    symtftS3Hom B hB q hq (gs2Perm .C) = d6NormOp B q .C ∧
    symtftS3Hom B hB q hq (gs2Perm .V) = d6NormOp B q .V := by
  rw [symtftS3Hom]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- $S_3$ relations $a^3 = 1$, $b^2 = 1$, $b a b = a^2$ for $T_6, D_6^{(S)}$ (eq. (4.48)). -/
theorem symtft_s3_presentation {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.Nondegenerate)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y) :
    t6NormOp B q ^ 3 = 1 ∧ d6NormOp B q .S ^ 2 = 1 ∧
      d6NormOp B q .S * t6NormOp B q * d6NormOp B q .S = t6BarNormOp B q := by
  have he := symtftS3Hom_elements B hB q hq; refine ⟨?_, ?_, ?_⟩
  · rw [← he.2.1, ← map_pow, show gs3BarPerm ^ 3 = 1 by ext x; cases x <;> rfl, map_one]
  · rw [← he.2.2.2.1, ← map_pow, show gs2Perm .S ^ 2 = 1 by ext x; cases x <;> rfl, map_one]
  · rw [← he.2.2.2.1, ← he.2.1, ← he.2.2.1, ← map_mul, ← map_mul]; congr 1; ext x; cases x <;> rfl

private lemma d3Op_mul_d6NormOp (B : LinearMap.BilinForm (ZMod 2) V)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (K I : TrialityLabel) (a : V) :
    d6NormOp B q K * d3Op B q I a = d3Op B q (gs2Perm K I) a * d6NormOp B q K := by
  rw [d6NormOp_def]; rcases eq_or_ne I K with rfl | hIK
  · simp [d3Op_mul_d6Op_self B hq]
  · have hKI : gs2Perm K I ≠ K := fun h ↦ hIK (by cases K <;> cases I <;> simp_all)
    conv_lhs => rw [← (by cases K <;> cases I <;> rfl : gs2Perm K (gs2Perm K I) = I)]
    exact (d3Op_mul_d6Op_of_ne B hq (normFactor V) hKI a).symm

/-- Equivariant conjugation `symtftS3Hom π * d3Op I a = d3Op (π I) a * symtftS3Hom π`. -/
theorem symtftS3Hom_mul_d3Op {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.Nondegenerate)
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (π : Equiv.Perm TrialityLabel) (I : TrialityLabel) (a : V) :
    symtftS3Hom B hB q hq π * d3Op B q I a = d3Op B q (π I) a * symtftS3Hom B hB q hq π := by
  have hval (e : SymElem) : symtftS3Hom B hB q hq (permOfSymElem e) = evalSymElem
      (d6NormOp B q .S) (d6NormOp B q .C) (d6NormOp B q .V) (t6NormOp B q) (t6BarNormOp B q) e :=
    by rw [symtftS3Hom]; cases e <;> rfl
  rw [← permOfSymElem_symElemOfPerm π, hval]; cases symElemOfPerm π
  · simp [permOfSymElem, evalSymElem]
  · rw [evalSymElem, t6NormOp_def, permOfSymElem]
    conv_lhs => rw [← (by cases I <;> rfl : gs3Perm (gs3BarPerm I) = I)]
    exact (d3Op_mul_t6Op B hq (normFactor V) (gs3BarPerm I) a).symm
  · rw [evalSymElem, t6BarNormOp_def, permOfSymElem]
    conv_lhs => rw [← (by cases I <;> rfl : gs3BarPerm (gs3Perm I) = I)]
    exact (d3Op_mul_t6BarOp B hq (normFactor V) (gs3Perm I) a).symm
  all_goals exact d3Op_mul_d6NormOp B hq _ I a

/-- Faithfulness of `symtftS3Hom` when $V$ is nontrivial ($H^3(M_6; \mathbb{Z}_2) \neq 0$). -/
theorem symtftS3Hom_injective [Nontrivial V] {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) :
    Function.Injective (symtftS3Hom B hB q hq) := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : V); let δ : V → ℂ := fun c ↦ if c = 0 then 1 else 0
  have hS_ne {J : TrialityLabel} (hJ : J ≠ .S) : d3Op B q .S a ≠ d3Op B q J a := fun h ↦ by
    have h0 := congrArg (fun f : Module.End ℂ (V → ℂ) ↦ f δ 0) h
    rcases zmod2_cases (q a) with hq | hq <;> cases J <;>
      first | exact absurd rfl hJ |
        simp [d3Op_S_apply, d3Op_C_apply, d3Op_V_apply, δ, ha, hq] at h0
  have hCV : d3Op B q .C a ≠ d3Op B q .V a := fun h ↦ ha (hB.1 a fun c ↦ by
    have hc := congrFun (congrArg (fun f : Module.End ℂ (V → ℂ) ↦ f (fun _ ↦ 1)) h)
    have h0 := hc 0; have hcc := hc c
    simp only [d3Op_C_apply, d3Op_V_apply, map_zero, modTwoSign_zero, mul_one] at h0 hcc
    rcases zmod2_cases (B a c) with h0' | h1' <;> [exact h0';
      exact absurd (hcc.symm.trans h0) (by rw [h1', modTwoSign_one]; norm_num)])
  have hd3_ne {I J : TrialityLabel} (hIJ : I ≠ J) : d3Op B q I a ≠ d3Op B q J a := by
    cases I <;> cases J <;> first | exact absurd rfl hIJ | exact hS_ne (by decide) |
      exact (hS_ne (by decide)).symm | exact hCV | exact hCV.symm
  intro π₁ π₂ hEq; ext I; by_contra hne; let f := symtftS3Hom B hB q hq
  have hc : d3Op B q (π₁ I) a * f π₁ = d3Op B q (π₂ I) a * f π₁ := by
    rw [← symtftS3Hom_mul_d3Op hB hq π₁ I a, hEq, symtftS3Hom_mul_d3Op hB hq π₂ I a, ← hEq]
  exact hd3_ne hne (by simpa [mul_assoc, ← map_mul] using congrArg (· * f π₁⁻¹) hc)

end D6T6Algebra

end Papers.arxiv_2411_09674
