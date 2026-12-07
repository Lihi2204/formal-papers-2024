module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.OperatorForm
public import Papers.arxiv_2409_00390.BialgebraExamples

/-!
# Low-Dimensional Coboundary Bialgebra and `LRYBE` Examples (Section 7)

Formalization of Examples 7.6, 7.7, 7.13, and 7.14 from Section 7 of E. Barreiro, S. Benayadi,
and C. Rizzo (`arXiv:2409.00390v2`, `main.tex` lines `1813–2006`)
under standard Lean axioms, together with a joint intended-domain non-vacuity theorem. For
Examples 7.2, 7.4, 7.9, 7.11, and 7.15 on `NonAssocNAL` (`r₂₆` and `r₁₅`), see
`Papers/arxiv_2409_00390/CoboundaryExamples.lean`.

## Main declarations

- **Examples 7.6 & 7.13 (`AssocFourAlg` & `HeisenbergNAL ℚ`, `r₁₄ = e₀ ⊗ₜ e₃ - e₃ ⊗ₜ e₀`)**:
  `assocFour_r14`, `coboundaryComul_assocFour_r14`, `isCoboundaryNABialgebra_assocFourComul`,
  `lrYBETensor_assocFour_r14`, `erratum_ex713_assocFour_r14_not_LRYBE`, `heisenbergNAL_r14`,
  `heisenbergNAL_r14_skew`, `erratum_ex713_heisenbergNAL_r14_not_LRYBE`.
- **Examples 7.7 & 7.14 (`NonAssocNAL`, `r₅₆`)**:
  `nonAssocNAL_r56_printed`, `erratum_ex77_r56_printed_factor_two`, `nonAssocNAL_r56`,
  `coboundaryComul_nonAssocNAL_r56`, `isCoboundaryNABialgebra_nonAssocSixComul`,
  `isLRYBESolution_nonAssocNAL_r56`.
- **Non-vacuity**: `joint_bialgebra_nonVacuity`.

## Formalization Notes

- **Example 7.7 (`main.tex:1817`)**: printed `r₅₆ = e₅ ⊗ e₆ - e₆ ⊗ e₅` yields
  `2 • nonAssocSixComul ≠ nonAssocSixComul`; rescaling by `(1/2 : ℚ)` repairs the identity.
- **Example 7.13 (`main.tex:2000`)**: `r₁₄ = e₁ ⊗ e₄ - e₄ ⊗ e₁` on the `4`-dimensional algebra of
  Example 6.6 gives `LR(r₁₄) = -3 (e₄ ⊗ e₄ ⊗ e₄) ≠ 0`, so `r₁₄` does not satisfy `LRYBE` (though
  it still yields a coboundary nearly associative bialgebra).
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

/-! ### 1. Shared tensor pairing helpers for coordinate computations -/

section Helpers

private lemma tmul_sub_skew {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (a b : A) :
    (a ⊗ₜ[R] b - b ⊗ₜ[R] a) + TensorProduct.comm R A A (a ⊗ₜ[R] b - b ⊗ₜ[R] a) = 0 := by
  simp only [map_sub, TensorProduct.comm_tmul]; abel

private def tripleDual {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (f g h : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (f ⊗ₜ[R] TensorProduct.dualDistrib R A A (g ⊗ₜ[R] h))

@[simp] private lemma tripleDual_tmul {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (f g h : Module.Dual R A) (x y z : A) :
    tripleDual f g h (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x * (g y * h z) := rfl

private lemma nonAssocNAL_mul_basis5 (x : NonAssocNAL) :
    x * NonAssocNAL.basis 5 = 0 ∧ NonAssocNAL.basis 5 * x = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]

private lemma nonAssocNAL_mul_basis4 (x : NonAssocNAL) :
    x * NonAssocNAL.basis 4 = x 0 • NonAssocNAL.basis 5 ∧
    NonAssocNAL.basis 4 * x = x 0 • NonAssocNAL.basis 5 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]

end Helpers

/-! ### 2. Examples 7.6 and 7.13: `r₁₄` on `AssocFourAlg` and `HeisenbergNAL ℚ` -/

section AssocFourR14

/-- Skew-symmetric tensor `r₁₄ = e₀ ⊗ₜ e₃ - e₃ ⊗ₜ e₀` on `AssocFourAlg` (`main.tex:1814`). -/
def assocFour_r14 : AssocFourAlg ⊗[ℚ] AssocFourAlg :=
  AssocFourAlg.basis 0 ⊗ₜ[ℚ] AssocFourAlg.basis 3 -
    AssocFourAlg.basis 3 ⊗ₜ[ℚ] AssocFourAlg.basis 0

theorem assocFour_r14_def :
    assocFour_r14 =
      AssocFourAlg.basis 0 ⊗ₜ[ℚ] AssocFourAlg.basis 3 -
        AssocFourAlg.basis 3 ⊗ₜ[ℚ] AssocFourAlg.basis 0 := by rfl

theorem assocFour_r14_skew :
    assocFour_r14 + TensorProduct.comm ℚ AssocFourAlg AssocFourAlg assocFour_r14 = 0 :=
  tmul_sub_skew _ _

private lemma assocFour_mul_basis0 (x : AssocFourAlg) :
    x * AssocFourAlg.basis 0 =
      -(x 1 • AssocFourAlg.basis 2) + (x 0 + x 1) • AssocFourAlg.basis 3 ∧
    AssocFourAlg.basis 0 * x =
      x 1 • AssocFourAlg.basis 2 + (x 0 + x 1) • AssocFourAlg.basis 3 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-AssocFourAlg.mul_apply, AssocFourAlg.mul_coords, AssocFourAlg.basis_apply]

private lemma assocFour_mul_basis3 (x : AssocFourAlg) :
    x * AssocFourAlg.basis 3 = 0 ∧ AssocFourAlg.basis 3 * x = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-AssocFourAlg.mul_apply, AssocFourAlg.mul_coords, AssocFourAlg.basis_apply]

private lemma assocFour_basis0_sq :
    AssocFourAlg.basis 0 * AssocFourAlg.basis 0 = AssocFourAlg.basis 3 := by
  funext i; fin_cases i <;>
    simp [-AssocFourAlg.mul_apply, AssocFourAlg.mul_coords, AssocFourAlg.basis_apply]

/-- **Example 7.6** (`main.tex:1813`): `coboundaryComul assocFour_r14 = assocFourComul`, so
`(AssocFourAlg, assocFourComul)` is a coboundary nearly associative bialgebra. -/
theorem coboundaryComul_assocFour_r14 : coboundaryComul assocFour_r14 = assocFourComul := by
  ext x
  rw [assocFour_r14_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
    coboundaryComul_tmul, (assocFour_mul_basis3 x).1, (assocFour_mul_basis3 x).2,
    (assocFour_mul_basis0 x).1, (assocFour_mul_basis0 x).2, assocFourComul_apply]
  simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, zero_sub, sub_neg_eq_add,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add, smul_smul]
  module

theorem isCoboundaryNABialgebra_assocFourComul :
    IsCoboundaryNABialgebra assocFourComul :=
  (isCoboundaryNABialgebra_iff _).mpr
    ⟨assocFour_r14, coboundaryComul_assocFour_r14.symm, isNearlyAssociativeBialgebra_assocFourComul⟩

/-- Explicit `LRYBE` evaluation for Example 7.13:
`lrYBETensor ℚ AssocFourAlg assocFour_r14 = (-3 : ℚ) • (e₃ ⊗ₜ (e₃ ⊗ₜ e₃))`. -/
theorem lrYBETensor_assocFour_r14 :
    lrYBETensor ℚ AssocFourAlg assocFour_r14 =
      (-3 : ℚ) •
        (AssocFourAlg.basis 3 ⊗ₜ[ℚ] (AssocFourAlg.basis 3 ⊗ₜ[ℚ] AssocFourAlg.basis 3)) := by
  have h03 := (assocFour_mul_basis3 (AssocFourAlg.basis 0)).1
  have h30 := (assocFour_mul_basis3 (AssocFourAlg.basis 0)).2
  have h33 := (assocFour_mul_basis3 (AssocFourAlg.basis 3)).1
  have h00 := assocFour_basis0_sq
  rw [lrYBETensor_def, assocFour_r14_def]
  simp only [map_sub, LinearMap.sub_apply, leg12Mul23_tmul, leg13Mul12_tmul, leg23Mul13_tmul,
    h03, h30, h33, h00, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, zero_sub,
    sub_neg_eq_add]
  module

/-- **Example 7.13 Erratum** (`main.tex:2000`): `assocFour_r14` does not solve the `LRYBE`
(`lrYBETensor ℚ AssocFourAlg assocFour_r14 = -3 • (e₃ ⊗ e₃ ⊗ e₃) ≠ 0`). -/
theorem erratum_ex713_assocFour_r14_not_LRYBE :
    ¬ IsLRYBESolution ℚ AssocFourAlg assocFour_r14 := by
  rw [isLRYBESolution_iff, lrYBETensor_assocFour_r14]
  intro h0
  have hv := congrArg
    (tripleDual (AssocFourAlg.coord 3) (AssocFourAlg.coord 3) (AssocFourAlg.coord 3)) h0
  simp only [map_smul, map_zero, tripleDual_tmul, AssocFourAlg.coord_apply,
    AssocFourAlg.basis_apply, ↓reduceIte, mul_one, smul_eq_mul] at hv
  norm_num at hv

private noncomputable def assocFourLinearEquiv : AssocFourAlg ≃ₗ[ℚ] HeisenbergNAL ℚ :=
  { assocFourEquivHeisenberg with map_smul' := assocFourEquivHeisenberg_smul }

private lemma assocFourLinearEquiv_mul (x y : AssocFourAlg) :
    assocFourLinearEquiv (x * y) = assocFourLinearEquiv x * assocFourLinearEquiv y :=
  map_mul assocFourEquivHeisenberg x y

/-- Transported tensor `r₁₄` on `HeisenbergNAL ℚ` via `assocFourEquivHeisenberg`. -/
noncomputable def heisenbergNAL_r14 : HeisenbergNAL ℚ ⊗[ℚ] HeisenbergNAL ℚ :=
  TensorProduct.map assocFourLinearEquiv.toLinearMap assocFourLinearEquiv.toLinearMap
    assocFour_r14

theorem heisenbergNAL_r14_skew :
    heisenbergNAL_r14 + TensorProduct.comm ℚ (HeisenbergNAL ℚ) (HeisenbergNAL ℚ)
      heisenbergNAL_r14 = 0 := by
  have heq : heisenbergNAL_r14 =
      assocFourEquivHeisenberg (AssocFourAlg.basis 0) ⊗ₜ[ℚ]
          assocFourEquivHeisenberg (AssocFourAlg.basis 3) -
        assocFourEquivHeisenberg (AssocFourAlg.basis 3) ⊗ₜ[ℚ]
          assocFourEquivHeisenberg (AssocFourAlg.basis 0) := by
    rw [heisenbergNAL_r14, assocFour_r14_def, map_sub, TensorProduct.map_tmul,
      TensorProduct.map_tmul]; rfl
  rw [heq]
  exact tmul_sub_skew _ _

private lemma heisenbergNAL_r14_tripleDual_ne_zero :
    lrYBETensor ℚ (HeisenbergNAL ℚ) heisenbergNAL_r14 ≠ 0 := by
  let φ := assocFourLinearEquiv.toLinearMap
  have hnat : ∀ s t : AssocFourAlg ⊗[ℚ] AssocFourAlg,
      leg12Mul23 ℚ (HeisenbergNAL ℚ) (TensorProduct.map φ φ s) (TensorProduct.map φ φ t) =
        TensorProduct.map φ (TensorProduct.map φ φ) (leg12Mul23 ℚ AssocFourAlg s t) ∧
      leg13Mul12 ℚ (HeisenbergNAL ℚ) (TensorProduct.map φ φ s) (TensorProduct.map φ φ t) =
        TensorProduct.map φ (TensorProduct.map φ φ) (leg13Mul12 ℚ AssocFourAlg s t) ∧
      leg23Mul13 ℚ (HeisenbergNAL ℚ) (TensorProduct.map φ φ s) (TensorProduct.map φ φ t) =
        TensorProduct.map φ (TensorProduct.map φ φ) (leg23Mul13 ℚ AssocFourAlg s t) := by
    intro s t
    refine ⟨?_, ?_, ?_⟩ <;> refine s.inductionOn (fun a b ↦ t.inductionOn
      (fun c d ↦ ?_) (fun u v hu hv ↦ by simp only [map_add, hu, hv]))
      (fun u v hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]) <;>
      simp only [TensorProduct.map_tmul, leg12Mul23_tmul, leg13Mul12_tmul, leg23Mul13_tmul,
        φ, LinearEquiv.coe_toLinearMap, assocFourLinearEquiv_mul]
  have hlr : lrYBETensor ℚ (HeisenbergNAL ℚ) heisenbergNAL_r14 =
      TensorProduct.map φ (TensorProduct.map φ φ) (lrYBETensor ℚ AssocFourAlg assocFour_r14) := by
    rw [lrYBETensor_def, lrYBETensor_def, map_sub, map_sub]
    have h := hnat assocFour_r14 assocFour_r14
    rw [heisenbergNAL_r14, h.1, h.2.1, h.2.2]
  intro h0
  rw [hlr, lrYBETensor_assocFour_r14, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul]
    at h0
  have h3 : (assocFourLinearEquiv (AssocFourAlg.basis 3)).2 = 1 := by
    change (assocFourEquivHeisenberg (AssocFourAlg.basis 3)).2 = 1
    rw [assocFourEquivHeisenberg_snd]; simp
  let p2 : Module.Dual ℚ (HeisenbergNAL ℚ) :=
    { toFun := fun p ↦ p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hp2 : p2 (φ (AssocFourAlg.basis 3)) = 1 := by
    change (assocFourLinearEquiv (AssocFourAlg.basis 3)).2 = 1
    exact h3
  have hv := congrArg (tripleDual p2 p2 p2) h0
  simp only [map_smul, map_zero, tripleDual_tmul, hp2, mul_one, smul_eq_mul] at hv
  norm_num at hv

/-- **Example 7.6 & 7.13 Erratum on `HeisenbergNAL ℚ`**: `coboundaryComul heisenbergNAL_r14`
forms a coboundary nearly associative bialgebra, yet `heisenbergNAL_r14` fails the `LRYBE`. -/
theorem erratum_ex713_heisenbergNAL_r14_not_LRYBE :
    IsCoboundaryNABialgebra (coboundaryComul heisenbergNAL_r14) ∧
      IsNearlyAssociativeBialgebra (coboundaryComul heisenbergNAL_r14) ∧
      ¬ IsLRYBESolution ℚ (HeisenbergNAL ℚ) heisenbergNAL_r14 := by
  let ψ := assocFourLinearEquiv
  let e : (AssocFourAlg ⊗[ℚ] AssocFourAlg) ≃ₗ[ℚ] (HeisenbergNAL ℚ ⊗[ℚ] HeisenbergNAL ℚ) :=
    TensorProduct.congr ψ ψ
  have hcob : ∀ x : AssocFourAlg,
      coboundaryComul heisenbergNAL_r14 (ψ x) = e (coboundaryComul assocFour_r14 x) := by
    intro x
    have hc : ∀ s : AssocFourAlg ⊗[ℚ] AssocFourAlg,
        coboundaryComul (e s) (ψ x) = e (coboundaryComul s x) := fun s ↦ s.inductionOn
      (fun a b ↦ by
        simp only [e, ψ, TensorProduct.congr_tmul, coboundaryComul_tmul, map_sub,
          ← assocFourLinearEquiv_mul])
      (fun u v hu hv ↦ by simp only [map_add, coboundaryComul_add, LinearMap.add_apply, hu, hv])
    exact hc assocFour_r14
  let Δ := coboundaryComul heisenbergNAL_r14
  have hcomp : Δ ∘ₗ ψ.toLinearMap = e.toLinearMap ∘ₗ assocFourComul := by
    ext x
    simp [Δ, hcob x, coboundaryComul_assocFour_r14]
  have hn4 : ∀ z : AssocFourAlg, (ψ (AssocFourAlg.basis 2) * ψ z = 0 ∧
      ψ z * ψ (AssocFourAlg.basis 2) = 0) ∧
      (ψ (AssocFourAlg.basis 3) * ψ z = 0 ∧ ψ z * ψ (AssocFourAlg.basis 3) = 0) := by
    intro z
    have h2 : ∀ y : AssocFourAlg, AssocFourAlg.basis 2 * y = 0 ∧ y * AssocFourAlg.basis 2 = 0 :=
      fun y ↦ ⟨by funext i; fin_cases i <;>
          simp [-AssocFourAlg.mul_apply, AssocFourAlg.mul_coords, AssocFourAlg.basis_apply],
        by funext i; fin_cases i <;>
          simp [-AssocFourAlg.mul_apply, AssocFourAlg.mul_coords, AssocFourAlg.basis_apply]⟩
    have h3 : ∀ y : AssocFourAlg, AssocFourAlg.basis 3 * y = 0 ∧ y * AssocFourAlg.basis 3 = 0 :=
      fun y ↦ ⟨(assocFour_mul_basis3 y).2, (assocFour_mul_basis3 y).1⟩
    simp only [ψ, ← assocFourLinearEquiv_mul, (h2 z).1, (h2 z).2, (h3 z).1, (h3 z).2,
      map_zero, and_self]
  have hΔ : ∀ w : HeisenbergNAL ℚ, ∃ a b : ℚ,
      Δ w = a • (ψ (AssocFourAlg.basis 3) ⊗ₜ[ℚ] ψ (AssocFourAlg.basis 3)) +
        b • (ψ (AssocFourAlg.basis 3) ⊗ₜ[ℚ] ψ (AssocFourAlg.basis 2) -
          ψ (AssocFourAlg.basis 2) ⊗ₜ[ℚ] ψ (AssocFourAlg.basis 3) +
          (2 : ℚ) • (ψ (AssocFourAlg.basis 3) ⊗ₜ[ℚ] ψ (AssocFourAlg.basis 3))) := by
    intro w
    obtain ⟨z, rfl⟩ := ψ.surjective w
    have hfx : Δ (ψ z) = e (assocFourComul z) := by
      simpa using LinearMap.congr_fun hcomp z
    refine ⟨(2 : ℚ) * z 0, z 1, ?_⟩
    rw [hfx, assocFourComul_apply]
    simp only [e, map_add, map_sub, map_smul, TensorProduct.congr_tmul, smul_smul, mul_comm (z 0)]
  have hnal : IsNALCoalgebra Δ := by
    have hψ2 : Δ (ψ (AssocFourAlg.basis 2)) = 0 := by
      have hfx : Δ (ψ (AssocFourAlg.basis 2)) = e (assocFourComul (AssocFourAlg.basis 2)) := by
        simpa using LinearMap.congr_fun hcomp (AssocFourAlg.basis 2)
      rw [hfx, assocFourComul_apply]; simp [AssocFourAlg.basis_apply]
    have hψ3 : Δ (ψ (AssocFourAlg.basis 3)) = 0 := by
      have hfx : Δ (ψ (AssocFourAlg.basis 3)) = e (assocFourComul (AssocFourAlg.basis 3)) := by
        simpa using LinearMap.congr_fun hcomp (AssocFourAlg.basis 3)
      rw [hfx, assocFourComul_apply]; simp [AssocFourAlg.basis_apply]
    have hl : Δ.lTensor (HeisenbergNAL ℚ) ∘ₗ Δ = 0 := by
      ext w; obtain ⟨a, b, hw⟩ := hΔ w; simp [hw, hψ2, hψ3]
    have hr : Δ.rTensor (HeisenbergNAL ℚ) ∘ₗ Δ = 0 := by
      ext w; obtain ⟨a, b, hw⟩ := hΔ w; simp [hw, hψ2, hψ3]
    exact (isNALCoalgebra_iff _).mpr ⟨by rw [isNearlyCoassociative_iff, hr, hl]; simp,
      by rw [isLCoalgebra_iff, hl]; simp⟩
  have hcompat : IsBialgebraCompat Δ := by
    rw [isBialgebraCompat_iff]; intro u v
    obtain ⟨zu, rfl⟩ := ψ.surjective u; obtain ⟨zv, rfl⟩ := ψ.surjective v
    have huv : Δ (ψ zu * ψ zv) = 0 := by
      rw [← assocFourLinearEquiv_mul]
      have hfx : Δ (ψ (zu * zv)) = e (assocFourComul (zu * zv)) := by
        simpa using LinearMap.congr_fun hcomp (zu * zv)
      have hz0 : (zu * zv) 0 = 0 := rfl; have hz1 : (zu * zv) 1 = 0 := rfl
      rw [hfx, assocFourComul_apply, hz0, hz1]; simp
    have hann (w z : AssocFourAlg) :
        (LinearMap.mulRight ℚ (ψ z)).lTensor (HeisenbergNAL ℚ) (Δ (ψ w)) = 0 ∧
        (LinearMap.mulLeft ℚ (ψ z)).rTensor (HeisenbergNAL ℚ) (Δ (ψ w)) = 0 ∧
        (LinearMap.mulRight ℚ (ψ z)).rTensor (HeisenbergNAL ℚ) (Δ (ψ w)) = 0 ∧
        (LinearMap.mulLeft ℚ (ψ z)).lTensor (HeisenbergNAL ℚ) (Δ (ψ w)) = 0 := by
      obtain ⟨a, b, hw⟩ := hΔ (ψ w)
      obtain ⟨⟨h2L, h2R⟩, ⟨h3L, h3R⟩⟩ := hn4 z
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hw, h2L, h2R, h3L, h3R]
    rcases hann zu zv with ⟨h1, h2, h3, h4⟩; rcases hann zv zu with ⟨g1, g2, g3, g4⟩
    simp only [huv, h1, h2, h3, h4, g1, g2, g3, g4, map_zero, add_zero, and_self]
  have hbi : IsNearlyAssociativeBialgebra Δ :=
    (isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat Δ).mpr ⟨hnal, hcompat⟩
  exact ⟨(isCoboundaryNABialgebra_coboundaryComul heisenbergNAL_r14).mpr hbi, hbi,
    fun hsol ↦ heisenbergNAL_r14_tripleDual_ne_zero ((isLRYBESolution_iff _ _ _).mp hsol)⟩

end AssocFourR14

/-! ### 3. Examples 7.7 and 7.14: `r₅₆` on `NonAssocNAL` (with printed factor-of-2 erratum) -/

section NonAssocR56

/-- Printed tensor `r₅₆ = e₄ ⊗ₜ e₅ - e₅ ⊗ₜ e₄` on `NonAssocNAL` (`main.tex:1818`). -/
def nonAssocNAL_r56_printed : NonAssocNAL ⊗[ℚ] NonAssocNAL :=
  NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 5 - NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 4

/-- Repaired tensor `r₅₆ = (1/2) • (e₄ ⊗ₜ e₅ - e₅ ⊗ₜ e₄)` on `NonAssocNAL` giving
`coboundaryComul nonAssocNAL_r56 = nonAssocSixComul`. -/
def nonAssocNAL_r56 : NonAssocNAL ⊗[ℚ] NonAssocNAL :=
  (1 / 2 : ℚ) • nonAssocNAL_r56_printed

theorem nonAssocNAL_r56_printed_def :
    nonAssocNAL_r56_printed =
      NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 5 -
        NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 4 := by rfl

theorem nonAssocNAL_r56_def :
    nonAssocNAL_r56 = (1 / 2 : ℚ) • nonAssocNAL_r56_printed := by rfl

theorem nonAssocNAL_r56_printed_skew :
    nonAssocNAL_r56_printed +
      TensorProduct.comm ℚ NonAssocNAL NonAssocNAL nonAssocNAL_r56_printed = 0 :=
  tmul_sub_skew _ _

theorem nonAssocNAL_r56_skew :
    nonAssocNAL_r56 + TensorProduct.comm ℚ NonAssocNAL NonAssocNAL nonAssocNAL_r56 = 0 := by
  rw [nonAssocNAL_r56_def, map_smul, ← smul_add, nonAssocNAL_r56_printed_skew, smul_zero]

theorem nonAssocNAL_r56_ne_zero : nonAssocNAL_r56 ≠ 0 := by
  intro h0
  have hv := congrArg (TensorProduct.dualDistrib ℚ NonAssocNAL NonAssocNAL
    (NonAssocNAL.coord 4 ⊗ₜ[ℚ] NonAssocNAL.coord 5)) h0
  simp only [nonAssocNAL_r56_def, nonAssocNAL_r56_printed_def, map_smul, map_sub, map_zero,
    TensorProduct.dualDistrib_apply, NonAssocNAL.coord_apply, NonAssocNAL.basis_apply,
    smul_eq_mul] at hv
  norm_num at hv

/-- **Example 7.7 Erratum** (`main.tex:1817`): printed `r₅₆ = e₅ ⊗ e₆ - e₆ ⊗ e₅` gives
`coboundaryComul nonAssocNAL_r56_printed = (2 : ℚ) • nonAssocSixComul ≠ nonAssocSixComul`. -/
theorem erratum_ex77_r56_printed_factor_two :
    coboundaryComul nonAssocNAL_r56_printed = (2 : ℚ) • nonAssocSixComul ∧
      coboundaryComul nonAssocNAL_r56_printed ≠ nonAssocSixComul := by
  have heq : coboundaryComul nonAssocNAL_r56_printed = (2 : ℚ) • nonAssocSixComul := by
    ext x
    rw [nonAssocNAL_r56_printed_def, coboundaryComul_sub, LinearMap.sub_apply,
      coboundaryComul_tmul, coboundaryComul_tmul, (nonAssocNAL_mul_basis5 x).1,
      (nonAssocNAL_mul_basis5 x).2, (nonAssocNAL_mul_basis4 x).1, (nonAssocNAL_mul_basis4 x).2,
      LinearMap.smul_apply, nonAssocSixComul_apply]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, zero_sub, sub_neg_eq_add,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
    module
  refine ⟨heq, fun hne ↦ ?_⟩
  have hv := congrArg (TensorProduct.dualDistrib ℚ NonAssocNAL NonAssocNAL
    (NonAssocNAL.coord 5 ⊗ₜ[ℚ] NonAssocNAL.coord 5))
    (LinearMap.congr_fun (heq.symm.trans hne) (NonAssocNAL.basis 0))
  simp [NonAssocNAL.basis_apply] at hv

/-- **Example 7.7 (repaired)**: `coboundaryComul nonAssocNAL_r56 = nonAssocSixComul`, hence
`(NonAssocNAL, nonAssocSixComul)` is a coboundary nearly associative bialgebra. -/
theorem coboundaryComul_nonAssocNAL_r56 :
    coboundaryComul nonAssocNAL_r56 = nonAssocSixComul := by
  rw [nonAssocNAL_r56_def, coboundaryComul_smul, erratum_ex77_r56_printed_factor_two.1,
    smul_smul]
  norm_num

theorem isCoboundaryNABialgebra_nonAssocSixComul :
    IsCoboundaryNABialgebra nonAssocSixComul :=
  (isCoboundaryNABialgebra_iff _).mpr
    ⟨nonAssocNAL_r56, coboundaryComul_nonAssocNAL_r56.symm,
      isNearlyAssociativeBialgebra_nonAssocSixComul⟩

/-- **Example 7.14** (`main.tex:2004`): both `nonAssocNAL_r56_printed` and `nonAssocNAL_r56` solve
the `LRYBE` on `NonAssocNAL` and induce coboundary nearly associative bialgebras. -/
theorem isLRYBESolution_nonAssocNAL_r56 :
    IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r56_printed ∧
      IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r56 ∧
      IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r56_printed) ∧
      IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r56) := by
  have hsol_p : IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r56_printed := by
    rw [isLRYBESolution_iff, lrYBETensor_def, nonAssocNAL_r56_printed_def]
    have h44 : NonAssocNAL.basis 4 * NonAssocNAL.basis 4 = 0 := by
      have h := (nonAssocNAL_mul_basis4 (NonAssocNAL.basis 4)).1
      rwa [show (NonAssocNAL.basis 4) 0 = 0 from by simp [NonAssocNAL.basis_apply], zero_smul] at h
    have h45 := (nonAssocNAL_mul_basis5 (NonAssocNAL.basis 4)).1
    have h54 := (nonAssocNAL_mul_basis5 (NonAssocNAL.basis 4)).2
    have h55 := (nonAssocNAL_mul_basis5 (NonAssocNAL.basis 5)).1
    simp only [map_sub, LinearMap.sub_apply, leg12Mul23_tmul, leg13Mul12_tmul, leg23Mul13_tmul,
      h44, h45, h54, h55, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_self]
  have hsol_r : IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r56 := by
    rw [isLRYBESolution_iff, lrYBETensor_def, nonAssocNAL_r56_def]
    have hlin : ∀ s : NonAssocNAL ⊗[ℚ] NonAssocNAL,
        lrYBETensor ℚ NonAssocNAL ((1 / 2 : ℚ) • s) = ((1 / 2 : ℚ) * (1 / 2 : ℚ)) •
          lrYBETensor ℚ NonAssocNAL s := fun s ↦ by
      simp only [lrYBETensor_def, map_smul, LinearMap.smul_apply, smul_sub, smul_smul]
    rw [← lrYBETensor_def, hlin, (isLRYBESolution_iff _ _ _).mp hsol_p, smul_zero]
  have hbi_p : IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r56_printed) := by
    rw [erratum_ex77_r56_printed_factor_two.1,
      isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat]
    have h5 : nonAssocSixComul (NonAssocNAL.basis 5) = 0 := by
      simp [nonAssocSixComul_apply, NonAssocNAL.basis_apply]
    refine ⟨(isNALCoalgebra_iff _).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [isNearlyCoassociative_iff]; ext x
      simp [h5]
    · rw [isLCoalgebra_iff]; ext x
      simp [h5]
    · rw [isBialgebraCompat_iff]; intro x y
      obtain ⟨c1, c2, c3, c4⟩ := (isBialgebraCompat_iff _).mp isBialgebraCompat_nonAssocSixComul x y
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [LinearMap.smul_apply, c1, smul_add, map_smul]
      · simp only [LinearMap.smul_apply, c2, smul_add, map_smul]
      · simp only [LinearMap.smul_apply, map_smul]
        rw [← smul_add, ← smul_add, c3]
      · simp only [LinearMap.smul_apply, map_smul]
        rw [← smul_add, map_smul, ← c4]
  have hbi_r : IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r56) := by
    rw [coboundaryComul_nonAssocNAL_r56]; exact isNearlyAssociativeBialgebra_nonAssocSixComul
  exact ⟨hsol_p, hsol_r, hbi_p, hbi_r⟩

end NonAssocR56

/-! ### 4. Joint intended-domain non-vacuity theorem -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness: on the genuine nonassociative, noncommutative
`NAL`-algebra `NonAssocNAL` and nonzero skew-symmetric `r := nonAssocNAL_r56`, all hypotheses
of the Section 7 characterization theorems (`Coboundary`, `OperatorForm`) hold simultaneously
with non-zero coboundary comultiplication `coboundaryComul r = nonAssocSixComul`. -/
theorem joint_bialgebra_nonVacuity :
    IsNALAlgebra NonAssocNAL ∧
      (∃ a b c : NonAssocNAL, a * b * c ≠ a * (b * c)) ∧
      (∃ a b : NonAssocNAL, a * b ≠ b * a) ∧
      nonAssocNAL_r56 ≠ 0 ∧
      nonAssocNAL_r56 + TensorProduct.comm ℚ NonAssocNAL NonAssocNAL nonAssocNAL_r56 = 0 ∧
      coboundaryComul nonAssocNAL_r56 ≠ 0 ∧
      IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r56 ∧
      IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r56) ∧
      IsCoboundaryNABialgebra (coboundaryComul nonAssocNAL_r56) ∧
      IsLRCoalgebra (coboundaryComul nonAssocNAL_r56) := by
  have hna : ∃ a b c : NonAssocNAL, a * b * c ≠ a * (b * c) := by
    refine ⟨NonAssocNAL.basis 0, NonAssocNAL.basis 1, NonAssocNAL.basis 1, fun h ↦ ?_⟩
    have h5 := congrFun h 5
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply] at h5
  have hnc : ∃ a b : NonAssocNAL, a * b ≠ b * a := by
    refine ⟨NonAssocNAL.basis 0, NonAssocNAL.basis 1, fun h ↦ ?_⟩
    have h2 := congrFun h 2
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply] at h2
  have hcob_ne : coboundaryComul nonAssocNAL_r56 ≠ 0 := by
    rw [coboundaryComul_nonAssocNAL_r56]; exact nonAssocSixComul_ne_zero
  have hsol := isLRYBESolution_nonAssocNAL_r56.2.1
  have hbi := isLRYBESolution_nonAssocNAL_r56.2.2.2
  have hcob_bi : IsCoboundaryNABialgebra (coboundaryComul nonAssocNAL_r56) :=
    (isCoboundaryNABialgebra_coboundaryComul nonAssocNAL_r56).mpr hbi
  have hlr : IsLRCoalgebra (coboundaryComul nonAssocNAL_r56) :=
    hsol.isLRCoalgebra_coboundaryComul nonAssocNAL_r56_skew
  exact ⟨inferInstance, hna, hnc, nonAssocNAL_r56_ne_zero, nonAssocNAL_r56_skew, hcob_ne,
    hsol, hbi, hcob_bi, hlr⟩

end NonVacuity

end Papers.arxiv_2409_00390

end
