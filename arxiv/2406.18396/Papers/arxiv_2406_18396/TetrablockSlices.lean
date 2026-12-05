module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18396.LieBallRetracts
public import Papers.arxiv_2406_18396.LiftingRetracts
public import Papers.arxiv_2406_18396.TetrablockIndicatrix

import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Sqrt

/-!
# Canonical Tetrablock Retract Slices and Second-Order Exclusion of Slope Subspaces

This module establishes the geometry of two-dimensional holomorphic retracts in $R_{III}(2)$,
the two canonical two-dimensional holomorphic retracts of the tetrablock $\mathbb{E}$ (the royal
variety $\mathcal{R} \cong \mathbb{D}^2$ and the diagonal symmetrized-bidisc slice
$N_1 = \{(s/2, s/2, p) : (s, p) \in \mathbb{G}_2\} \cong \mathbb{G}_2$), and the second-order
Schwarz rigidity obstruction ruling out holomorphic retractions with derivative
`tetrablockSlopeRetraction t` ($t \in [0, 1)$), from Section 4 of Gargi Ghosh and Włodzimierz
Zwonek, *"Holomorphic retracts in the Lie ball and the tetrablock"* (`arXiv:2406.18396v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18396.symmMatrixTwoBall_two_dim_retract_eq_automorphism_image`,
  `Papers.arxiv_2406_18396.symmMatrixTwoBall_two_dim_retract_biholomorphic_bidisc`.
* `Papers.arxiv_2406_18396.royalVarietyRetraction`,
  `Papers.arxiv_2406_18396.isHolomorphicRetraction_royalVarietyRetraction`,
  `Papers.arxiv_2406_18396.isHolomorphicRetract_royalVariety`,
  `Papers.arxiv_2406_18396.isComplexSubmanifold_royalVariety`,
  `Papers.arxiv_2406_18396.isBiholomorphicEquiv_royalVariety_bidisc`.
* `Papers.arxiv_2406_18396.tetrablockSymmetrizedSlice_subset_tetrablock`,
  `Papers.arxiv_2406_18396.add_fst_snd_mem_symmetrizedBidisc`,
  `Papers.arxiv_2406_18396.symmetrizedSliceRetraction`,
  `Papers.arxiv_2406_18396.isHolomorphicRetraction_symmetrizedSliceRetraction`,
  `Papers.arxiv_2406_18396.isHolomorphicRetract_tetrablockSymmetrizedSlice`,
  `Papers.arxiv_2406_18396.isComplexSubmanifold_tetrablockSymmetrizedSlice`,
  `Papers.arxiv_2406_18396.isBiholomorphicEquiv_tetrablockSymmetrizedSlice`.
* `Papers.arxiv_2406_18396.not_exists_retraction_fderiv_tetrablockSlopeRetraction`,
  `Papers.arxiv_2406_18396.not_exists_retract_tangentSpaceAt_tetrablockSlopeSubspace_lt_one`.

## Source correspondence

* `main.tex`: Subsection 4.1 (`lines 663–666`), Subsection 4.2
  (`lines 672–683`), and Subsection 4.4 (`lines 824–835`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2406_18396

/-! ### 1. Two-Dimensional Holomorphic Retracts in $R_{III}(2)$ (`main.tex:663`) -/

section SymmMatrixTwoBallRetracts

private lemma fin3_eq_slice {x y : Fin 3 → ℂ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- The diagonal slice `symmMatrixDiagSlice = {a ∈ R_III(2) | a 1 = 0}` is biholomorphic to the
open unit bidisc `ball (0 : Fin 2 → ℂ) 1`. -/
theorem isBiholomorphicOn_symmMatrixDiagSlice_bidisc :
    Complex.IsBiholomorphicOn (fun a : Fin 3 → ℂ ↦ ![a 0, a 2])
      symmMatrixDiagSlice (ball (0 : Fin 2 → ℂ) 1) := by
  let f : (Fin 3 → ℂ) → (Fin 2 → ℂ) := fun a ↦ ![a 0, a 2]
  let g : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun w ↦ ![w 0, 0, w 1]
  have hf_diff : Differentiable ℂ f :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiable_apply 0
      · exact differentiable_apply 2
  have hg_diff : Differentiable ℂ g :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiable_apply 0
      · exact differentiable_const 0
      · exact differentiable_apply 1
  have hf_maps : MapsTo f symmMatrixDiagSlice (ball (0 : Fin 2 → ℂ) 1) := fun a ha ↦ by
    obtain ⟨ha0, -, ha2⟩ := mem_symmMatrixDiagSlice_iff_norm_lt_one.mp ha
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i <;> assumption
  have hg_maps : MapsTo g (ball (0 : Fin 2 → ℂ) 1) symmMatrixDiagSlice := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    exact mem_symmMatrixDiagSlice_iff_norm_lt_one.mpr
      ⟨(norm_le_pi_norm w 0).trans_lt hw_lt, rfl, (norm_le_pi_norm w 1).trans_lt hw_lt⟩
  exact Complex.IsBiholomorphicOn.of_inv hf_diff.differentiableOn hg_diff.differentiableOn
    hf_maps hg_maps
    (fun a ha ↦ fin3_eq_slice rfl (mem_symmMatrixDiagSlice_iff.mp ha).2.symm rfl)
    (fun w _ ↦ by ext i; fin_cases i <;> rfl)

/-- **Two-dimensional holomorphic retracts of $R_{III}(2)$ (`main.tex:663`)**: every
two-dimensional holomorphic retract $N \subseteq R_{III}(2)$ is the image of `symmMatrixDiagSlice`
under a holomorphic automorphism of $R_{III}(2)$. -/
theorem symmMatrixTwoBall_two_dim_retract_eq_automorphism_image {N : Set (Fin 3 → ℂ)}
    (hN : IsHolomorphicRetract symmMatrixTwoBall N) (hN_sub : IsComplexSubmanifold 2 N) :
    ∃ Ψ : (Fin 3 → ℂ) → (Fin 3 → ℂ),
      Complex.IsBiholomorphicOn Ψ symmMatrixTwoBall symmMatrixTwoBall ∧
      Ψ '' symmMatrixDiagSlice = N := by
  let ψ := lieBallThreeToSymmMatrixCLE
  have hψ_bihol : Complex.IsBiholomorphicOn ψ (lieBall 3) symmMatrixTwoBall :=
    coe_lieBallThreeToSymmMatrixCLE ▸ isBiholomorphicOn_lieBallThreeToSymmMatrix
  have hψ_symm_bihol : Complex.IsBiholomorphicOn ψ.symm symmMatrixTwoBall (lieBall 3) :=
    Complex.IsBiholomorphicOn.of_inv ψ.symm.differentiable.differentiableOn
      ψ.differentiable.differentiableOn
      (fun a ha ↦ by
        rwa [← mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff,
          ← lieBallThreeToSymmMatrixCLE_apply, ψ.apply_symm_apply])
      (fun z hz ↦ mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff.mpr hz)
      (fun a _ ↦ ψ.apply_symm_apply a)
      (fun z _ ↦ ψ.symm_apply_apply z)
  let M : Set (EuclideanSpace ℂ (Fin 3)) := ψ.symm '' N
  have hM_ret : IsHolomorphicRetract (lieBall 3) M := hN.image_of_isBiholomorphicOn hψ_symm_bihol
  have hM_sub : IsComplexSubmanifold 2 M :=
    hN.isComplexSubmanifold_image_of_isBiholomorphicOn isOpen_symmMatrixTwoBall (isOpen_lieBall 3)
      (isConnected_lieBall 3) hψ_symm_bihol hN_sub
  obtain ⟨Φ, hΦ_bihol, hΦ_im⟩ := lieBall_three_two_dim_retract_eq_automorphism_image hM_ret hM_sub
  refine ⟨ψ ∘ Φ ∘ ψ.symm, (hψ_bihol.comp hΦ_bihol).comp hψ_symm_bihol, ?_⟩
  have hdiag : ψ.symm '' symmMatrixDiagSlice = lieBallTwoSlice := by
    rw [symmMatrixDiagSlice_def, ← image_lieBallThreeToSymmMatrix_twoSlice,
      ← coe_lieBallThreeToSymmMatrixCLE, ← image_comp]
    have hid : (ψ.symm : _ → _) ∘ (ψ : _ → _) = id := funext ψ.symm_apply_apply
    rw [hid, image_id]
  rw [image_comp, image_comp, hdiag, hΦ_im]
  dsimp [M]
  rw [← image_comp]
  have hid2 : (ψ : _ → _) ∘ (ψ.symm : _ → _) = id := funext ψ.apply_symm_apply
  rw [hid2, image_id]

/-- **Biholomorphism of two-dimensional retracts of $R_{III}(2)$ with $\mathbb{D}^2$
(`main.tex:663`)**: every two-dimensional holomorphic retract $N$ of $R_{III}(2)$ is biholomorphic
to `symmMatrixDiagSlice` and to the open unit bidisc `ball (0 : Fin 2 → ℂ) 1`. -/
theorem symmMatrixTwoBall_two_dim_retract_biholomorphic_bidisc {N : Set (Fin 3 → ℂ)}
    (hN : IsHolomorphicRetract symmMatrixTwoBall N) (hN_sub : IsComplexSubmanifold 2 N) :
    Complex.IsBiholomorphicEquiv N symmMatrixDiagSlice ∧
      Complex.IsBiholomorphicEquiv N (ball (0 : Fin 2 → ℂ) 1) := by
  obtain ⟨Ψ, hΨ, hΨ_im⟩ := symmMatrixTwoBall_two_dim_retract_eq_automorphism_image hN hN_sub
  obtain ⟨Ξ, hΞ, hleft, hright⟩ := hΨ.exists_symm
  obtain ⟨hΨ_diff, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hΨ
  obtain ⟨hΞ_diff, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hΞ
  have hdiag_sub : symmMatrixDiagSlice ⊆ symmMatrixTwoBall := fun _ h ↦ h.1
  have hbihol : Complex.IsBiholomorphicEquiv N symmMatrixDiagSlice :=
    (Complex.IsBiholomorphicOn.of_inv (hΞ_diff.mono hN.subset) (hΨ_diff.mono hdiag_sub)
      (by rintro _ hx; rw [← hΨ_im] at hx; rcases hx with ⟨s, hs, rfl⟩
          rwa [hleft (hdiag_sub hs)])
      (fun s hs ↦ hΨ_im ▸ mem_image_of_mem Ψ hs)
      (fun x hx ↦ hright (hN.subset hx))
      (fun s hs ↦ hleft (hdiag_sub hs))).isBiholomorphicEquiv
  exact ⟨hbihol, hbihol.trans isBiholomorphicOn_symmMatrixDiagSlice_bidisc.isBiholomorphicEquiv⟩

end SymmMatrixTwoBallRetracts

/-! ### 2. Canonical Two-Dimensional Retracts of $\mathbb{E}$ ($\mathcal{R}$ and $N_1$) -/

section CanonicalTetrablockSlices

/-- The canonical holomorphic retraction $(z_0, z_1, z_2) \mapsto (z_0, z_1, z_0 z_1)$ of
`tetrablock` onto `royalVariety` (`main.tex:831`). -/
def royalVarietyRetraction (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![z 0, z 1, z 0 * z 1]

/-- Definitional unfolding of `royalVarietyRetraction`. -/
lemma royalVarietyRetraction_def (z : Fin 3 → ℂ) :
    royalVarietyRetraction z = ![z 0, z 1, z 0 * z 1] := rfl

@[simp, grind =]
lemma royalVarietyRetraction_apply (z : Fin 3 → ℂ) :
    royalVarietyRetraction z = ![z 0, z 1, z 0 * z 1] := rfl

private lemma finrank_tetrablockPlaneSubspace_slice :
    Module.finrank ℂ tetrablockPlaneSubspace = 2 := by
  let e : (Fin 2 → ℂ) ≃ₗ[ℂ] tetrablockPlaneSubspace :=
    { toFun := fun c ↦ ⟨![c 0, c 1, 0], by simp⟩
      invFun := fun z ↦ ![z.1 0, z.1 1]
      map_add' := fun _ _ ↦ Subtype.ext (fin3_eq_slice (by simp) (by simp) (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (fin3_eq_slice (by simp) (by simp) (by simp))
      left_inv := fun c ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ Subtype.ext
        (fin3_eq_slice rfl rfl (mem_tetrablockPlaneSubspace_iff.mp z.2).symm) }
  exact e.finrank_eq.symm.trans (Module.finrank_fin_fun ℂ)

private lemma finrank_tetrablockSlopeSubspace_slice (t : ℝ) :
    Module.finrank ℂ (tetrablockSlopeSubspace t) = 2 := by
  let e : (Fin 2 → ℂ) ≃ₗ[ℂ] tetrablockSlopeSubspace t :=
    { toFun := fun c ↦ ⟨![c 0, (t : ℂ) * c 0, c 1], mem_tetrablockSlopeSubspace_iff.mpr rfl⟩
      invFun := fun z ↦ ![z.1 0, z.1 2]
      map_add' := fun _ _ ↦ Subtype.ext (fin3_eq_slice (by simp) (by simp [mul_add]) (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (fin3_eq_slice (by simp) (by simp; ring) (by simp))
      left_inv := fun c ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ Subtype.ext
        (fin3_eq_slice rfl (mem_tetrablockSlopeSubspace_iff.mp z.2).symm rfl) }
  exact e.finrank_eq.symm.trans (Module.finrank_fin_fun ℂ)

private lemma hasFDerivAt_royalVarietyRetraction_zero :
    HasFDerivAt royalVarietyRetraction tetrablockPlaneRetraction 0 := by
  let π₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0
  let π₁ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1
  have hpi : HasFDerivAt (fun z i ↦ royalVarietyRetraction z i)
      (ContinuousLinearMap.pi ![π₀, π₁, 0]) 0 := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · dsimp [royalVarietyRetraction]; exact π₀.hasFDerivAt
    · dsimp [royalVarietyRetraction]; exact π₁.hasFDerivAt
    · dsimp [royalVarietyRetraction]
      exact ((π₀.hasFDerivAt (x := (0 : Fin 3 → ℂ))).fun_mul
        (π₁.hasFDerivAt (x := (0 : Fin 3 → ℂ)))).congr_fderiv (by ext v; simp [π₀, π₁])
  exact hpi.congr_fderiv (by
    ext v i; fin_cases i <;> simp [tetrablockPlaneRetraction_apply, π₀, π₁])

/-- `royalVarietyRetraction` is a holomorphic retraction on `tetrablock` with image `royalVariety`
(`main.tex:831`). -/
theorem isHolomorphicRetraction_royalVarietyRetraction :
    IsHolomorphicRetraction tetrablock royalVarietyRetraction ∧
      royalVarietyRetraction '' tetrablock = royalVariety := by
  have hdiff : Differentiable ℂ royalVarietyRetraction :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiable_apply 0
      · exact differentiable_apply 1
      · exact (differentiable_apply 0).mul (differentiable_apply 1)
  have hmaps_R : MapsTo royalVarietyRetraction tetrablock royalVariety := fun x hx ↦ by
    obtain ⟨h0, h1, -⟩ := norm_lt_one_of_mem_tetrablock hx
    exact mem_royalVariety_iff.mpr ⟨h0, h1, rfl⟩
  refine ⟨⟨hdiff.differentiableOn, hmaps_R.mono_right royalVariety_subset_tetrablock,
    fun z _ ↦ fin3_eq_slice rfl rfl rfl⟩, Subset.antisymm hmaps_R.image_subset ?_⟩
  intro x hx
  exact ⟨x, royalVariety_subset_tetrablock hx,
    fin3_eq_slice rfl rfl (mem_royalVariety_iff.mp hx).2.2.symm⟩

/-- The royal variety $\mathcal{R}$ is a holomorphic retract of `tetrablock`. -/
theorem isHolomorphicRetract_royalVariety : IsHolomorphicRetract tetrablock royalVariety :=
  ⟨royalVarietyRetraction, isHolomorphicRetraction_royalVarietyRetraction.1,
    isHolomorphicRetraction_royalVarietyRetraction.2⟩

/-- The origin belongs to `royalVariety`. -/
theorem zero_mem_royalVariety : (0 : Fin 3 → ℂ) ∈ royalVariety := by
  rw [mem_royalVariety_iff]; simp

/-- The tangent space of `royalVariety` at $0$ is `tetrablockPlaneSubspace = ℂ² × {0}`. -/
theorem tangentSpaceAt_royalVariety_zero :
    tangentSpaceAt royalVariety 0 = tetrablockPlaneSubspace := by
  obtain ⟨hR, hR_im⟩ := isHolomorphicRetraction_royalVarietyRetraction
  have h0_im : (0 : Fin 3 → ℂ) ∈ royalVarietyRetraction '' tetrablock :=
    hR_im.symm ▸ zero_mem_royalVariety
  have hrng := hR.tangentSpaceAt_eq_range_fderiv isOpen_tetrablock h0_im
  rw [hR_im, hasFDerivAt_royalVarietyRetraction_zero.fderiv] at hrng
  rw [hrng]
  ext v
  rw [LinearMap.mem_range, mem_tetrablockPlaneSubspace_iff]
  refine ⟨?_, fun hv2 ↦ ⟨v, fin3_eq_slice (by simp) (by simp) (by simp [hv2])⟩⟩
  rintro ⟨x, rfl⟩
  simp

/-- `royalVariety` is a $2$-dimensional connected complex submanifold of `Fin 3 → ℂ`. -/
theorem isComplexSubmanifold_royalVariety : IsComplexSubmanifold 2 royalVariety := by
  obtain ⟨k, -, hsub⟩ :=
    isHolomorphicRetract_royalVariety.exists_isComplexSubmanifold isOpen_tetrablock
      isConnected_tetrablock
  have hk : k = 2 := by
    rw [← hsub.finrank_tangentSpaceAt zero_mem_royalVariety, tangentSpaceAt_royalVariety_zero,
      finrank_tetrablockPlaneSubspace_slice]
  exact hk ▸ hsub

/-- `royalVariety` is biholomorphic to the open unit bidisc `ball (0 : Fin 2 → ℂ) 1` via
`(x 0, x 1, x 2) ↦ (x 0, x 1)`. -/
theorem isBiholomorphicOn_royalVariety_bidisc :
    Complex.IsBiholomorphicOn (fun x : Fin 3 → ℂ ↦ ![x 0, x 1])
      royalVariety (ball (0 : Fin 2 → ℂ) 1) := by
  let f : (Fin 3 → ℂ) → (Fin 2 → ℂ) := fun x ↦ ![x 0, x 1]
  let g : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun w ↦ ![w 0, w 1, w 0 * w 1]
  have hf : Differentiable ℂ f :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiable_apply 0
      · exact differentiable_apply 1
  have hg : Differentiable ℂ g :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiable_apply 0
      · exact differentiable_apply 1
      · exact (differentiable_apply 0).mul (differentiable_apply 1)
  have hf_maps : MapsTo f royalVariety (ball (0 : Fin 2 → ℂ) 1) := fun x hx ↦ by
    obtain ⟨h0, h1, -⟩ := mem_royalVariety_iff.mp hx
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i <;> assumption
  have hg_maps : MapsTo g (ball (0 : Fin 2 → ℂ) 1) royalVariety := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    exact mem_royalVariety_iff.mpr
      ⟨(norm_le_pi_norm w 0).trans_lt hw_lt, (norm_le_pi_norm w 1).trans_lt hw_lt, rfl⟩
  exact Complex.IsBiholomorphicOn.of_inv hf.differentiableOn hg.differentiableOn hf_maps hg_maps
    (fun x hx ↦ fin3_eq_slice rfl rfl (mem_royalVariety_iff.mp hx).2.2.symm)
    (fun w _ ↦ by ext i; fin_cases i <;> rfl)

/-- `royalVariety` is biholomorphically equivalent to the open unit bidisc. -/
theorem isBiholomorphicEquiv_royalVariety_bidisc :
    Complex.IsBiholomorphicEquiv royalVariety (ball (0 : Fin 2 → ℂ) 1) :=
  isBiholomorphicOn_royalVariety_bidisc.isBiholomorphicEquiv

/-- The diagonal symmetrized-bidisc slice `tetrablockSymmetrizedSlice` is contained in
`tetrablock`. -/
theorem tetrablockSymmetrizedSlice_subset_tetrablock :
    tetrablockSymmetrizedSlice ⊆ tetrablock := by
  rintro x ⟨sp, hsp, rfl⟩
  rcases hsp with ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
  rw [Complex.symmetrizationMap_apply]
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
  have hz₁_sq : ‖z₁‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg z₁) |>.mpr hz₁_lt
  have hz₂_sq : ‖z₂‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg z₂) |>.mpr hz₂_lt
  let a : Fin 3 → ℂ := ![(z₁ + z₂) / 2, (z₁ - z₂) / 2, (z₁ + z₂) / 2]
  have hpar : 2 * ‖(z₁ + z₂) / 2‖ ^ 2 + 2 * ‖(z₁ - z₂) / 2‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im]
    norm_num; ring
  have hdet : ((z₁ + z₂) / 2) * ((z₁ + z₂) / 2) - ((z₁ - z₂) / 2) ^ 2 = z₁ * z₂ := by ring
  have ha_mem : a ∈ symmMatrixTwoBall := by
    rw [mem_symmMatrixTwoBall_iff_ineq]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hdet]
    have hsum_eq : ‖(z₁ + z₂) / 2‖ ^ 2 + 2 * ‖(z₁ - z₂) / 2‖ ^ 2 + ‖(z₁ + z₂) / 2‖ ^ 2 =
        ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by linarith
    rw [hsum_eq, norm_mul, mul_pow]
    refine ⟨by linarith, ?_⟩
    have hfac : 1 - (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) + ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 =
        (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hz₁_sq) (sub_pos.mpr hz₂_sq)
  rw [tetrablock_def]
  exact ⟨a, ha_mem, by rw [tetrablockMap_def]; exact fin3_eq_slice rfl rfl hdet⟩

private lemma norm_eigenvalue_lt_one_of_mem_symmMatrixTwoBall {a : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) {μ : ℂ} (hchar : (a 0 - μ) * (a 2 - μ) - (a 1) ^ 2 = 0) :
    ‖μ‖ < 1 := by
  have hcontr := Complex.mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one.mp
    (mem_symmMatrixTwoBall_iff.mp ha)
  classical
  let v : EuclideanSpace ℂ (Fin 2) :=
    if a 0 = μ ∧ a 1 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-a 1, a 0 - μ]
  have hv_ne : v ≠ 0 := by
    dsimp [v]; split_ifs with h
    · intro h0; exact one_ne_zero (congrArg (fun q : EuclideanSpace ℂ (Fin 2) ↦ q.ofLp 0) h0)
    · intro h0
      have hv0 : -a 1 = 0 := congrArg (fun q : EuclideanSpace ℂ (Fin 2) ↦ q.ofLp 0) h0
      have hv1 : a 0 - μ = 0 := congrArg (fun q : EuclideanSpace ℂ (Fin 2) ↦ q.ofLp 1) h0
      exact h ⟨sub_eq_zero.mp hv1, neg_eq_zero.mp hv0⟩
  have heig : (Complex.toMatrixTwo (symmMatrixEmbed a)).toEuclideanLin v = μ • v := by
    ext i
    rw [symmMatrixEmbed_def, Complex.toMatrixTwo_toMatrixTwo_symm]
    dsimp [v]
    split_ifs with h
    · obtain ⟨rfl, ha1⟩ := h
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha1]
    · fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination hchar
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : ℂ := ((‖v‖ : ℂ))⁻¹
  have hc_norm : ‖c‖ = ‖v‖⁻¹ := by
    dsimp [c]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
  let u : EuclideanSpace ℂ (Fin 2) := c • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, hc_norm, inv_mul_cancel₀ hv_pos.ne']
  have hlt := hcontr u hu_norm
  have hAu : (Complex.toMatrixTwo (symmMatrixEmbed a)).toEuclideanLin u = μ • u := by
    dsimp [u]; rw [map_smul, heig, smul_comm]
  rwa [hAu, norm_smul, hu_norm, mul_one] at hlt

/-- For every $x \in \mathbb{E}$, $(x_0 + x_1, x_2) \in \mathbb{G}_2$
(`Complex.symmetrizedBidisc`). -/
theorem add_fst_snd_mem_symmetrizedBidisc {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) :
    (x 0 + x 1, x 2) ∈ Complex.symmetrizedBidisc := by
  rw [tetrablock_def] at hx
  rcases hx with ⟨a, ha, rfl⟩
  rw [tetrablockMap_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  let s : ℂ := a 0 + a 2
  let p : ℂ := a 0 * a 2 - (a 1) ^ 2
  let w : ℂ := Complex.sqrt (s ^ 2 - 4 * p)
  have hw_sq : w ^ 2 = s ^ 2 - 4 * p := Complex.sq_sqrt _
  let z₁ : ℂ := (s + w) / 2
  let z₂ : ℂ := (s - w) / 2
  have hz₁_char : (a 0 - z₁) * (a 2 - z₁) - (a 1) ^ 2 = 0 := by
    dsimp [z₁, s, p]; linear_combination hw_sq / 4
  have hz₂_char : (a 0 - z₂) * (a 2 - z₂) - (a 1) ^ 2 = 0 := by
    dsimp [z₂, s, p]; linear_combination hw_sq / 4
  refine ⟨(z₁, z₂), ⟨mem_ball_zero_iff.mpr (norm_eigenvalue_lt_one_of_mem_symmMatrixTwoBall ha
      hz₁_char), mem_ball_zero_iff.mpr (norm_eigenvalue_lt_one_of_mem_symmMatrixTwoBall ha
      hz₂_char)⟩, ?_⟩
  rw [Complex.symmetrizationMap_apply]
  refine Prod.ext (by dsimp [z₁, z₂, s]; ring) ?_
  dsimp [z₁, z₂, s, p]
  linear_combination -hw_sq / 4

/-- Explicit membership characterization of `tetrablockSymmetrizedSlice`:
$x \in N_1 \iff x_0 = x_1 \wedge (2 x_0, x_2) \in \mathbb{G}_2$. -/
theorem mem_tetrablockSymmetrizedSlice_iff {x : Fin 3 → ℂ} :
    x ∈ tetrablockSymmetrizedSlice ↔ x 0 = x 1 ∧ (2 * x 0, x 2) ∈ Complex.symmetrizedBidisc := by
  rw [tetrablockSymmetrizedSlice_def, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨h01, hsp⟩ ↦ ⟨(2 * x 0, x 2), hsp,
    fin3_eq_slice (by dsimp; ring) (by dsimp; rw [← h01]; ring) rfl⟩⟩
  rintro ⟨⟨s, p⟩, hsp, rfl⟩
  dsimp
  exact ⟨rfl, by convert hsp using 2; ring⟩

/-- The canonical linear retraction
$R(z_0, z_1, z_2) = ((z_0 + z_1)/2, (z_0 + z_1)/2, z_2)$ onto `tetrablockSymmetrizedSlice`
(`main.tex:835`). -/
noncomputable def symmetrizedSliceRetraction : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ![(z 0 + z 1) / 2, (z 0 + z 1) / 2, z 2]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp; ring
        · simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp; ring
        · simp }

@[simp, grind =]
lemma symmetrizedSliceRetraction_apply (z : Fin 3 → ℂ) :
    symmetrizedSliceRetraction z = ![(z 0 + z 1) / 2, (z 0 + z 1) / 2, z 2] := rfl

/-- `symmetrizedSliceRetraction` is a holomorphic retraction on `tetrablock` with image
`tetrablockSymmetrizedSlice` (`main.tex:835`). -/
theorem isHolomorphicRetraction_symmetrizedSliceRetraction :
    IsHolomorphicRetraction tetrablock symmetrizedSliceRetraction ∧
      symmetrizedSliceRetraction '' tetrablock = tetrablockSymmetrizedSlice := by
  have hmaps_N : MapsTo symmetrizedSliceRetraction tetrablock tetrablockSymmetrizedSlice :=
    fun x hx ↦ ⟨(x 0 + x 1, x 2), add_fst_snd_mem_symmetrizedBidisc hx, rfl⟩
  refine ⟨⟨symmetrizedSliceRetraction.differentiable.differentiableOn,
    hmaps_N.mono_right tetrablockSymmetrizedSlice_subset_tetrablock,
    fun z _ ↦ fin3_eq_slice (by simp) (by simp) rfl⟩,
    Subset.antisymm hmaps_N.image_subset fun x hx ↦ ?_⟩
  obtain ⟨h01, -⟩ := mem_tetrablockSymmetrizedSlice_iff.mp hx
  exact ⟨x, tetrablockSymmetrizedSlice_subset_tetrablock hx,
    fin3_eq_slice (by simp [h01]) (by simp [h01]) rfl⟩

/-- `tetrablockSymmetrizedSlice` is a holomorphic retract of `tetrablock`. -/
theorem isHolomorphicRetract_tetrablockSymmetrizedSlice :
    IsHolomorphicRetract tetrablock tetrablockSymmetrizedSlice :=
  ⟨symmetrizedSliceRetraction, isHolomorphicRetraction_symmetrizedSliceRetraction.1,
    isHolomorphicRetraction_symmetrizedSliceRetraction.2⟩

/-- The origin belongs to `tetrablockSymmetrizedSlice`. -/
theorem zero_mem_tetrablockSymmetrizedSlice : (0 : Fin 3 → ℂ) ∈ tetrablockSymmetrizedSlice :=
  ⟨(0, 0), ⟨(0, 0), ⟨mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩,
    by simp [Complex.symmetrizationMap_apply]⟩, fin3_eq_slice (by simp) (by simp) rfl⟩

/-- The tangent space of `tetrablockSymmetrizedSlice` at $0$ is `tetrablockSlopeSubspace 1`. -/
theorem tangentSpaceAt_tetrablockSymmetrizedSlice_zero :
    tangentSpaceAt tetrablockSymmetrizedSlice 0 = tetrablockSlopeSubspace 1 := by
  obtain ⟨hR, hR_im⟩ := isHolomorphicRetraction_symmetrizedSliceRetraction
  have h0_im : (0 : Fin 3 → ℂ) ∈ symmetrizedSliceRetraction '' tetrablock :=
    hR_im.symm ▸ zero_mem_tetrablockSymmetrizedSlice
  have hrng := hR.tangentSpaceAt_eq_range_fderiv isOpen_tetrablock h0_im
  rw [hR_im, symmetrizedSliceRetraction.fderiv] at hrng
  rw [hrng]
  ext v
  rw [LinearMap.mem_range, mem_tetrablockSlopeSubspace_iff]
  simp only [Complex.ofReal_one, one_mul]
  refine ⟨?_, fun hv ↦ ⟨v, fin3_eq_slice (by simp [hv]) (by simp [hv]) rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact rfl

/-- `tetrablockSymmetrizedSlice` is a $2$-dimensional connected complex submanifold of
`Fin 3 → ℂ`. -/
theorem isComplexSubmanifold_tetrablockSymmetrizedSlice :
    IsComplexSubmanifold 2 tetrablockSymmetrizedSlice := by
  obtain ⟨k, -, hsub⟩ :=
    isHolomorphicRetract_tetrablockSymmetrizedSlice.exists_isComplexSubmanifold isOpen_tetrablock
      isConnected_tetrablock
  have hk : k = 2 := by
    rw [← hsub.finrank_tangentSpaceAt zero_mem_tetrablockSymmetrizedSlice,
      tangentSpaceAt_tetrablockSymmetrizedSlice_zero, finrank_tetrablockSlopeSubspace_slice]
  exact hk ▸ hsub

/-- `tetrablockSymmetrizedSlice` is biholomorphic to the symmetrized bidisc
`Complex.symmetrizedBidisc` via `(x 0, x 1, x 2) ↦ (x 0 + x 1, x 2)`. -/
theorem isBiholomorphicOn_tetrablockSymmetrizedSlice :
    Complex.IsBiholomorphicOn (fun x : Fin 3 → ℂ ↦ (x 0 + x 1, x 2))
      tetrablockSymmetrizedSlice Complex.symmetrizedBidisc := by
  let f : (Fin 3 → ℂ) → ℂ × ℂ := fun x ↦ (x 0 + x 1, x 2)
  let g : ℂ × ℂ → (Fin 3 → ℂ) := fun sp ↦ ![sp.1 / 2, sp.1 / 2, sp.2]
  have hf : Differentiable ℂ f :=
    ((differentiable_apply 0).add (differentiable_apply 1)).prodMk (differentiable_apply 2)
  have hg : Differentiable ℂ g :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i
      · dsimp [g]; simp_rw [div_eq_mul_inv]; exact differentiable_fst.mul_const (2 : ℂ)⁻¹
      · dsimp [g]; simp_rw [div_eq_mul_inv]; exact differentiable_fst.mul_const (2 : ℂ)⁻¹
      · exact differentiable_snd
  have hf_maps : MapsTo f tetrablockSymmetrizedSlice Complex.symmetrizedBidisc := fun x hx ↦
    add_fst_snd_mem_symmetrizedBidisc (tetrablockSymmetrizedSlice_subset_tetrablock hx)
  have hg_maps : MapsTo g Complex.symmetrizedBidisc tetrablockSymmetrizedSlice :=
    fun sp hsp ↦ ⟨sp, hsp, rfl⟩
  exact Complex.IsBiholomorphicOn.of_inv hf.differentiableOn hg.differentiableOn hf_maps hg_maps
    (fun x hx ↦ by
      obtain ⟨h01, -⟩ := mem_tetrablockSymmetrizedSlice_iff.mp hx
      exact fin3_eq_slice (by dsimp [f, g]; rw [h01]; ring) (by dsimp [f, g]; rw [h01]; ring) rfl)
    (fun ⟨s, p⟩ _ ↦ Prod.ext (by dsimp [f, g]; ring) rfl)

/-- `tetrablockSymmetrizedSlice` is biholomorphically equivalent to `Complex.symmetrizedBidisc`. -/
theorem isBiholomorphicEquiv_tetrablockSymmetrizedSlice :
    Complex.IsBiholomorphicEquiv tetrablockSymmetrizedSlice Complex.symmetrizedBidisc :=
  isBiholomorphicOn_tetrablockSymmetrizedSlice.isBiholomorphicEquiv

end CanonicalTetrablockSlices

/-! ### 3. Second-Order Exclusion of Slope Subspaces $V_t$ ($t \in [0, 1)$) -/

section ExcludeSlopeSubspaces

private lemma deriv_deriv_rat_quad_zero {a₁ a₂ c : ℂ} (hc : ‖c‖ ≤ 1) :
    iteratedDeriv 2 (fun ζ : ℂ ↦ (a₁ * ζ + a₂ * ζ ^ 2) / (1 - c * ζ)) 0 =
      2 * a₂ + 2 * a₁ * c := by
  let f : ℂ → ℂ := fun ζ ↦ (a₁ * ζ + a₂ * ζ ^ 2) / (1 - c * ζ)
  let f' : ℂ → ℂ := fun ζ ↦ (a₁ + 2 * a₂ * ζ - a₂ * c * ζ ^ 2) / (1 - c * ζ) ^ 2
  have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - c * ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have h1 : ‖c * ζ‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    rw [norm_mul] at h1; nlinarith [norm_nonneg c, norm_nonneg ζ]
  have hf_der : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt f (f' ζ) ζ := fun ζ hζ ↦ by
    have hnum : HasDerivAt (fun w : ℂ ↦ a₁ * w + a₂ * w ^ 2) (a₁ + 2 * a₂ * ζ) ζ := by
      convert (((hasDerivAt_id ζ).const_mul a₁).fun_add
        (((hasDerivAt_id ζ).pow 2).const_mul a₂)) using 1 <;> [rfl; (simp; ring)]
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul c).const_sub 1
    refine (hnum.fun_div hden (hden_ne ζ hζ)).congr_deriv ?_
    dsimp [f']
    congr 1
    ring
  have hev : deriv f =ᶠ[𝓝 (0 : ℂ)] f' :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun ζ hζ ↦ (hf_der ζ hζ).deriv
  have hf'_der0 : HasDerivAt f' (2 * a₂ + 2 * a₁ * c) 0 := by
    have hn : HasDerivAt (fun w : ℂ ↦ a₁ + 2 * a₂ * w - a₂ * c * w ^ 2) (2 * a₂) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul (2 * a₂)).const_add a₁
      have h2 := ((hasDerivAt_id (0 : ℂ)).pow 2).const_mul (a₂ * c)
      exact (h1.fun_sub h2).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).const_sub 1
    have hd : HasDerivAt (fun w : ℂ ↦ (1 - c * w) ^ 2) (-2 * c) 0 := by
      convert hd1.pow 2 using 1
      simp
    refine (hn.fun_div hd (by simp)).congr_deriv ?_
    simp; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hf'_der0.congr_of_eventuallyEq hev).deriv

private lemma iteratedDeriv_two_awyBaseGeodesic {β : ℂ} {r₁ r₂ : ℝ} (hβ : ‖β‖ ≤ 1)
    (hr₂_nn : 0 ≤ r₂) (hr₂_le : r₂ ≤ 1)
    (hcont : ContDiffAt ℂ 2 (awyBaseGeodesic β r₁ r₂) 0) :
    iteratedDeriv 2 (awyBaseGeodesic β r₁ r₂) 0 =
      ![2 * β ^ 2 * (r₁ : ℂ) * (r₂ : ℂ), 2 * β * (r₁ : ℂ) * (r₂ : ℂ),
        2 * β * (1 - (r₂ : ℂ) ^ 2)] := by
  have hc : ‖β * (r₂ : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂_nn]
    exact (mul_le_of_le_one_left hr₂_nn hβ).trans hr₂_le
  have hcoord : ∀ i : Fin 3,
      (iteratedDeriv 2 (awyBaseGeodesic β r₁ r₂) 0) i =
        iteratedDeriv 2 (fun ζ ↦ awyBaseGeodesic β r₁ r₂ ζ i) 0 := fun i ↦ by
    let π_i := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) i
    have hcomp := TauCeti.iteratedDeriv_two_comp (f := π_i) (γ := awyBaseGeodesic β r₁ r₂)
      (t := (0 : ℂ)) π_i.contDiff.contDiffAt hcont
    have hf2 : fderiv ℂ (fderiv ℂ π_i) (awyBaseGeodesic β r₁ r₂ 0) = 0 := by
      have hf1 : fderiv ℂ π_i = fun _ ↦ π_i := funext fun _ ↦ π_i.fderiv
      rw [hf1]; simp
    rw [hf2, π_i.fderiv] at hcomp
    simp only [zero_apply, zero_add] at hcomp
    exact hcomp.symm
  refine fin3_eq_slice ?_ ?_ ?_
  · rw [hcoord 0]
    have h0 : (fun ζ ↦ awyBaseGeodesic β r₁ r₂ ζ 0) =
        fun ζ ↦ ((β * (r₁ : ℂ)) * ζ + 0 * ζ ^ 2) / (1 - (β * (r₂ : ℂ)) * ζ) := by
      ext ζ; rw [awyBaseGeodesic_def]; simp [mul_assoc]
    rw [h0, deriv_deriv_rat_quad_zero hc]; simp; ring
  · rw [hcoord 1]
    have h1 : (fun ζ ↦ awyBaseGeodesic β r₁ r₂ ζ 1) =
        fun ζ ↦ ((r₁ : ℂ) * ζ + 0 * ζ ^ 2) / (1 - (β * (r₂ : ℂ)) * ζ) := by
      ext ζ; rw [awyBaseGeodesic_def]; simp [mul_assoc]
    rw [h1, deriv_deriv_rat_quad_zero hc]; simp; ring
  · rw [hcoord 2]
    have h2 : (fun ζ ↦ awyBaseGeodesic β r₁ r₂ ζ 2) =
        fun ζ ↦ (-(r₂ : ℂ) * ζ + β * ζ ^ 2) / (1 - (β * (r₂ : ℂ)) * ζ) := by
      ext ζ; rw [awyBaseGeodesic_def]; simp [mul_assoc]
    rw [h2, deriv_deriv_rat_quad_zero hc]; simp; ring

private def fourthRoot (m : Fin 4) : ℂ := Complex.I ^ (m : ℕ)

private lemma norm_fourthRoot (m : Fin 4) : ‖fourthRoot m‖ = 1 := by
  simp [fourthRoot]

private lemma fourthRoot_ne_zero (m : Fin 4) : fourthRoot m ≠ 0 :=
  norm_pos_iff.mp (norm_fourthRoot m ▸ zero_lt_one)

/-- **Second-Order Schwarz Obstruction (`main.tex:827–829`)**: there is no holomorphic retraction
$R_0$ on `tetrablock` fixing $0$ whose derivative at $0$ equals `tetrablockSlopeRetraction t`
($z \mapsto (z_0, t z_0, z_2)$) for any $t \in \mathbb{R}$. -/
theorem not_exists_retraction_fderiv_tetrablockSlopeRetraction (t : ℝ)
    {R₀ : (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hR₀ : IsHolomorphicRetraction tetrablock R₀) (hR₀_0 : R₀ 0 = 0)
    (hR₀_der : fderiv ℂ R₀ 0 = tetrablockSlopeRetraction t) :
    False := by
  have hR₀_cd : ContDiffAt ℂ 2 R₀ 0 :=
    (hR₀.1.contDiffOn_of_finiteDimensional isOpen_tetrablock).contDiffAt
      (isOpen_tetrablock.mem_nhds zero_mem_tetrablock)
  let B := fderiv ℂ (fderiv ℂ R₀) 0
  let e₀ : Fin 3 → ℂ := ![1, 0, 0]
  let e₁ : Fin 3 → ℂ := ![0, 1, 0]
  let e₂ : Fin 3 → ℂ := ![0, 0, 1]
  have hrel : ∀ {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < 1) (i j k : Fin 4),
      let r₂ : ℝ := 1 - r₁
      let w₀ := fourthRoot i
      let w₁ := fourthRoot j
      let β := fourthRoot k
      let v₁ : Fin 3 → ℂ :=
        (w₀ * β * (r₁ : ℂ)) • e₀ + (w₁ * (r₁ : ℂ)) • e₁ - (w₀ * w₁ * (r₂ : ℂ)) • e₂
      w₁ * (B v₁ v₁) 0 - β * (B v₁ v₁) 2 - 2 * (r₁ : ℂ) * w₀ * w₁ * β ^ 2 +
        2 * (t : ℂ) * (r₁ : ℂ) * w₀ ^ 2 * β ^ 3 = 0 := by
    intro r₁ hr₁_pos hr₁_lt i j k
    let r₂ : ℝ := 1 - r₁
    have hr₂_pos : 0 < r₂ := sub_pos.mpr hr₁_lt
    have hsum : r₁ + r₂ = 1 := add_sub_cancel r₁ 1
    let w₀ := fourthRoot i
    let w₁ := fourthRoot j
    let β := fourthRoot k
    have hw₀ : ‖w₀‖ = 1 := norm_fourthRoot i
    have hw₁ : ‖w₁‖ = 1 := norm_fourthRoot j
    have hβ : ‖β‖ = 1 := norm_fourthRoot k
    have hw₀_ne : w₀ ≠ 0 := fourthRoot_ne_zero i
    have hw₁_ne : w₁ ≠ 0 := fourthRoot_ne_zero j
    have hβ_ne : β ≠ 0 := fourthRoot_ne_zero k
    let S := tetrablockScaleAut hw₀_ne hw₁_ne
    have hS_mem : ∀ x, S x ∈ tetrablock ↔ x ∈ tetrablock :=
      fun _ ↦ tetrablockScaleAut_mem_tetrablock_iff hw₀ hw₁
    obtain ⟨hg₀_disc, -, hg₀_0, hg₀_der⟩ :=
      awyBaseGeodesic_spec hβ.le hr₁_pos.le hr₂_pos.le hsum
    let h : ℂ → Fin 3 → ℂ := (S : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) ∘ awyBaseGeodesic β r₁ r₂
    have hh_disc : Complex.IsHolomorphicDisc tetrablock h :=
      ⟨S.differentiable.differentiableOn.comp hg₀_disc.1 (mapsTo_univ _ _),
        fun ζ hζ ↦ (hS_mem _).mpr (hg₀_disc.2 hζ)⟩
    have hh_0 : h 0 = 0 := by dsimp [h]; rw [hg₀_0, map_zero]
    have hg₀_cd : ContDiffAt ℂ 2 (awyBaseGeodesic β r₁ r₂) 0 :=
      (hg₀_disc.1.contDiffOn_of_finiteDimensional isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hh_cd : ContDiffAt ℂ 2 h 0 :=
      S.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hg₀_cd
    let v₁ : Fin 3 → ℂ :=
      (w₀ * β * (r₁ : ℂ)) • e₀ + (w₁ * (r₁ : ℂ)) • e₁ - (w₀ * w₁ * (r₂ : ℂ)) • e₂
    have hh_der : deriv h 0 = v₁ := by
      have hg₀_at : HasDerivAt (awyBaseGeodesic β r₁ r₂)
          ![β * (r₁ : ℂ), (r₁ : ℂ), -(r₂ : ℂ)] 0 := by
        rw [← hg₀_der]
        exact (hg₀_disc.1.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have hh_at := S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hg₀_at
      rw [hh_at.deriv]
      exact fin3_eq_slice (by simp [S, v₁, e₀, e₁, e₂]; ring)
        (by simp [S, v₁, e₀, e₁, e₂]) (by simp [S, v₁, e₀, e₁, e₂])
    have hh_der2 : iteratedDeriv 2 h 0 =
        ![2 * w₀ * β ^ 2 * (r₁ : ℂ) * (r₂ : ℂ), 2 * w₁ * β * (r₁ : ℂ) * (r₂ : ℂ),
          2 * w₀ * w₁ * β * (1 - (r₂ : ℂ) ^ 2)] := by
      have hcomp := TauCeti.iteratedDeriv_two_comp
        (f := (S : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))) (γ := awyBaseGeodesic β r₁ r₂) (t := (0 : ℂ))
        S.toContinuousLinearMap.contDiff.contDiffAt hg₀_cd
      have hS2 : fderiv ℂ (fderiv ℂ (S : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)))
          (awyBaseGeodesic β r₁ r₂ 0) = 0 := by
        have hS1 : fderiv ℂ (S : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) =
            fun _ ↦ (S : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) :=
          funext fun _ ↦ S.toContinuousLinearMap.fderiv
        rw [hS1]; simp
      rw [hS2, S.toContinuousLinearMap.fderiv,
        iteratedDeriv_two_awyBaseGeodesic hβ.le hr₂_pos.le (by dsimp [r₂]; linarith) hg₀_cd]
        at hcomp
      exact hcomp.trans (fin3_eq_slice (by simp [S]; ring) (by simp [S]; ring)
        (by simp [S]; ring))
    let q : ℂ → Fin 3 → ℂ := R₀ ∘ h
    have hq_disc : Complex.IsHolomorphicDisc tetrablock q :=
      ⟨hR₀.1.comp hh_disc.1 hh_disc.2, hR₀.2.1.comp hh_disc.2⟩
    have hq_0 : q 0 = 0 := by dsimp [q]; rw [hh_0, hR₀_0]
    have hq_der : deriv q 0 = tetrablockSlopeRetraction t v₁ := by
      have hh_at : HasDerivAt h v₁ 0 := by
        rw [← hh_der]
        exact (hh_disc.1.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have hR₀_at : HasFDerivAt R₀ (tetrablockSlopeRetraction t) (h 0) := by
        rw [hh_0, ← hR₀_der]
        exact (hR₀.1.differentiableAt (isOpen_tetrablock.mem_nhds zero_mem_tetrablock)).hasFDerivAt
      exact (hR₀_at.comp_hasDerivAt 0 hh_at).deriv
    have hq_der2 : iteratedDeriv 2 q 0 =
        B v₁ v₁ + tetrablockSlopeRetraction t (iteratedDeriv 2 h 0) := by
      have hcomp := TauCeti.iteratedDeriv_two_comp (f := R₀) (γ := h) (t := (0 : ℂ))
        (by rwa [hh_0]) hh_cd
      simpa [q, hh_0, hh_der, hR₀_der, B] using hcomp
    let ω : ℂ := β / w₁
    have hω : ‖ω‖ = 1 := by dsimp [ω]; rw [norm_div, hβ, hw₁, div_one]
    let ψ : ℂ → ℂ := tetrablockLeftInv₁ ω ∘ q
    have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
      ((differentiableOn_tetrablockLeftInv₁_ball hω.le).mono tetrablock_subset_ball).comp
        hq_disc.1 hq_disc.2
    have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦
      mem_ball_zero_iff.mpr ((mem_tetrablock_iff_forall_unitCircle.mp (hq_disc.2 hζ)).2 ω hω)
    have hψ_0 : ψ 0 = 0 := by dsimp [ψ]; rw [hq_0]; simp
    let L_ω : (Fin 3 → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 -
        ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2
    have hF_der : HasFDerivAt (tetrablockLeftInv₁ ω) L_ω 0 := by
      rw [show tetrablockLeftInv₁ ω = fun x : Fin 3 → ℂ ↦ (x 0 - ω * x 2) * (1 - ω * x 1)⁻¹ by
        ext x; simp [tetrablockLeftInv₁_apply, div_eq_mul_inv]]
      have hn : HasFDerivAt (fun x : Fin 3 → ℂ ↦ x 0 - ω * x 2) L_ω 0 := L_ω.hasFDerivAt
      have hd : HasFDerivAt (fun x : Fin 3 → ℂ ↦ 1 - ω * x 1)
          (-(ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1)) 0 := by
        simpa using (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt
          (x := (0 : Fin 3 → ℂ))).const_mul ω).const_sub 1
      have hd_inv := (hasFDerivAt_inv' (by simp : (1 - ω * (0 : Fin 3 → ℂ) 1) ≠ 0)).comp 0 hd
      exact (hn.fun_mul hd_inv).congr_fderiv (by ext v; simp)
    have hsum_c : (r₁ : ℂ) + (r₂ : ℂ) = 1 := by exact_mod_cast hsum
    have hψ_der : HasDerivAt ψ (w₀ * β) 0 := by
      have hq_at : HasDerivAt q (tetrablockSlopeRetraction t v₁) 0 := by
        rw [← hq_der]
        exact (hq_disc.1.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have hcomp := (by rwa [hq_0] : HasFDerivAt (tetrablockLeftInv₁ ω) L_ω (q 0)).comp_hasDerivAt
        0 hq_at
      refine hcomp.congr_deriv ?_
      simp only [L_ω, v₁, e₀, e₁, e₂, tetrablockSlopeRetraction_apply, ω, sub_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one,
        mul_zero, add_zero, sub_zero, zero_sub]
      calc w₀ * β * (r₁ : ℂ) - β / w₁ * -(w₀ * w₁ * (r₂ : ℂ))
          = w₀ * β * ((r₁ : ℂ) + (r₂ : ℂ)) := by field_simp [hw₁_ne]; ring
        _ = w₀ * β := by rw [hsum_c, mul_one]
    let ψ₁ : ℂ → ℂ := fun ζ ↦ (w₀ * β)⁻¹ * ψ ζ
    have hwb_norm : ‖w₀ * β‖ = 1 := by rw [norm_mul, hw₀, hβ, mul_one]
    have hwb_ne : w₀ * β ≠ 0 := mul_ne_zero hw₀_ne hβ_ne
    have hψ₁_maps : MapsTo ψ₁ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff]
      dsimp [ψ₁]
      rw [norm_mul, norm_inv, hwb_norm, inv_one, one_mul]
      exact mem_ball_zero_iff.mp (hψ_maps hζ)
    have hψ₁_fderiv : fderiv ℂ ψ₁ 0 = ContinuousLinearMap.id ℂ ℂ := by
      have hd1 : HasDerivAt ψ₁ 1 0 :=
        (hψ_der.const_mul (w₀ * β)⁻¹).congr_deriv (inv_mul_cancel₀ hwb_ne)
      rw [hd1.hasFDerivAt.fderiv]
      ext
      simp
    have hψ₁_id : EqOn ψ₁ id (ball (0 : ℂ) 1) :=
      Complex.cartan_uniqueness_of_finiteDimensional isBounded_ball
        ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩ isOpen_ball
        (mem_ball_self zero_lt_one) (hψ_diff.const_mul _) hψ₁_maps (by simp [ψ₁, hψ_0]) hψ₁_fderiv
    have hq_ident : ∀ ζ ∈ ball (0 : ℂ) 1,
        L_ω (q ζ) = w₀ * β * ζ - w₀ * β * ω * (ζ * q ζ 1) := fun ζ hζ ↦ by
      have hψ_ζ : ψ ζ = w₀ * β * ζ := by
        have h := congrArg ((w₀ * β) * ·) (hψ₁_id hζ)
        dsimp [ψ₁] at h
        rwa [mul_inv_cancel_left₀ hwb_ne] at h
      have hden_ne : 1 - ω * q ζ 1 ≠ 0 := fun h0 ↦ by
        have hq1_lt : ‖q ζ 1‖ < 1 := (norm_le_pi_norm (q ζ) 1).trans_lt
          (mem_ball_zero_iff.mp (tetrablock_subset_ball (hq_disc.2 hζ)))
        have h1 : ‖ω * q ζ 1‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
        rw [norm_mul, hω, one_mul] at h1; linarith
      change (q ζ 0 - ω * q ζ 2) / (1 - ω * q ζ 1) = w₀ * β * ζ at hψ_ζ
      have hmul := (div_eq_iff hden_ne).mp hψ_ζ
      change q ζ 0 - ω * q ζ 2 = _
      linear_combination hmul
    have hq_cd : ContDiffAt ℂ 2 q 0 := (by rwa [hh_0] : ContDiffAt ℂ 2 R₀ (h 0)).comp 0 hh_cd
    have hlhs_der2 : iteratedDeriv 2 (L_ω ∘ q) 0 = L_ω (iteratedDeriv 2 q 0) := by
      have hcomp := TauCeti.iteratedDeriv_two_comp (f := L_ω) (γ := q) (t := (0 : ℂ))
        L_ω.contDiff.contDiffAt hq_cd
      have hL2 : fderiv ℂ (fderiv ℂ L_ω) (q 0) = 0 := by
        have hL1 : fderiv ℂ L_ω = fun _ ↦ L_ω := funext fun _ ↦ L_ω.fderiv
        rw [hL1]; simp
      rw [hL2, L_ω.fderiv] at hcomp
      simpa using hcomp
    let q₁ : ℂ → ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1) ∘ q
    have hq₁_diff : DifferentiableOn ℂ q₁ (ball (0 : ℂ) 1) :=
      (differentiable_apply 1).comp_differentiableOn hq_disc.1
    have hq₁_cd : ContDiffAt ℂ 2 q₁ 0 :=
      (hq₁_diff.contDiffOn_of_finiteDimensional isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hq₁_0 : q₁ 0 = 0 := by simp [q₁, hq_0]
    have hq₁_der0 : deriv q₁ 0 = (t : ℂ) * w₀ * β * (r₁ : ℂ) := by
      have hq_at : HasDerivAt q (tetrablockSlopeRetraction t v₁) 0 := by
        rw [← hq_der]
        exact (hq_disc.1.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt
        (x := q 0)).comp_hasDerivAt 0 hq_at
      rw [h1.deriv]
      simp [tetrablockSlopeRetraction_apply, v₁, e₀, e₁, e₂]
      ring
    have hrhs_der2 : iteratedDeriv 2 (fun ζ : ℂ ↦ w₀ * β * ζ - w₀ * β * ω * (ζ * q₁ ζ)) 0 =
        -2 * w₀ * β * ω * deriv q₁ 0 := by
      let g_rhs : ℂ → ℂ := fun ζ ↦ w₀ * β * ζ - w₀ * β * ω * (ζ * q₁ ζ)
      let g_rhs' : ℂ → ℂ := fun ζ ↦ w₀ * β - w₀ * β * ω * (q₁ ζ + ζ * deriv q₁ ζ)
      have hev1 : deriv g_rhs =ᶠ[𝓝 (0 : ℂ)] g_rhs' :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun ζ hζ ↦ by
          have hq₁_at : HasDerivAt q₁ (deriv q₁ ζ) ζ :=
            (hq₁_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
          have hm := (hasDerivAt_id ζ).fun_mul hq₁_at
          have hd := ((hasDerivAt_id ζ).const_mul (w₀ * β)).fun_sub
            (hm.const_mul (w₀ * β * ω))
          exact hd.deriv.trans (by simp [g_rhs'])
      have hq₁_at0 : HasDerivAt q₁ (deriv q₁ 0) 0 :=
        (hq₁_cd.differentiableAt (by norm_num)).hasDerivAt
      have hq₁'_diff0 : DifferentiableAt ℂ (deriv q₁) 0 := by
        have h := hq₁_cd.fderiv_right (m := 1) (by norm_num) |>.differentiableAt one_ne_zero
        have heq : deriv q₁ = fun z ↦ fderiv ℂ q₁ z 1 :=
          funext fun z ↦ (fderiv_apply_one_eq_deriv (f := q₁) (x := z)).symm
        rw [heq]
        exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt.comp 0 h)
      have hg'_at0 : HasDerivAt g_rhs' (-2 * w₀ * β * ω * deriv q₁ 0) 0 := by
        have hm := (hasDerivAt_id (0 : ℂ)).fun_mul hq₁'_diff0.hasDerivAt
        have hsum_d := hq₁_at0.fun_add hm
        have hsub_d := (hsum_d.const_mul (w₀ * β * ω)).const_sub (w₀ * β)
        exact hsub_d.congr_deriv (by simp; ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hg'_at0.congr_of_eventuallyEq hev1).deriv
    have hev_eq : (L_ω ∘ q) =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ w₀ * β * ζ - w₀ * β * ω * (ζ * q₁ ζ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hq_ident
    have h2eq : L_ω (iteratedDeriv 2 q 0) = -2 * w₀ * β * ω * deriv q₁ 0 := by
      rw [← hlhs_der2, hev_eq.iteratedDeriv_eq, hrhs_der2]
    rw [hq_der2, hh_der2, hq₁_der0] at h2eq
    have hw₁_mul := congrArg (w₁ * ·) h2eq
    simp only [L_ω, ω, tetrablockSlopeRetraction_apply, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw₁_mul
    have hr₂_c : (r₂ : ℂ) = 1 - (r₁ : ℂ) := by dsimp [r₂]; push_cast; rfl
    have hlin_id : w₁ * ((B v₁ v₁ 0 + 2 * w₀ * β ^ 2 * (r₁ : ℂ) * (r₂ : ℂ)) -
        β / w₁ * (B v₁ v₁ 2 + 2 * w₀ * w₁ * β * (1 - (r₂ : ℂ) ^ 2))) -
        w₁ * (-2 * w₀ * β * (β / w₁) * ((t : ℂ) * w₀ * β * (r₁ : ℂ))) =
        w₁ * (B v₁ v₁) 0 - β * (B v₁ v₁) 2 - 2 * (r₁ : ℂ) * w₀ * w₁ * β ^ 2 +
          2 * (t : ℂ) * (r₁ : ℂ) * w₀ ^ 2 * β ^ 3 := by
      rw [hr₂_c]
      field_simp [hw₁_ne]
      ring
    linear_combination hw₁_mul - hlin_id
  let c₂ : ℂ := (B e₀ e₁) 2 + (B e₁ e₀) 2
  have hsum_rel : ∀ {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < 1),
      -64 * (r₁ : ℂ) ^ 2 * c₂ - 128 * (r₁ : ℂ) = 0 := by
    intro r₁ hr₁_pos hr₁_lt
    let r₂ : ℝ := 1 - r₁
    let term (i j k : Fin 4) : ℂ :=
      let w₀ := fourthRoot i
      let w₁ := fourthRoot j
      let β := fourthRoot k
      let v₁ : Fin 3 → ℂ :=
        (w₀ * β * (r₁ : ℂ)) • e₀ + (w₁ * (r₁ : ℂ)) • e₁ - (w₀ * w₁ * (r₂ : ℂ)) • e₂
      conj w₀ * conj w₁ * (conj β) ^ 2 *
        (w₁ * (B v₁ v₁) 0 - β * (B v₁ v₁) 2 - 2 * (r₁ : ℂ) * w₀ * w₁ * β ^ 2 +
          2 * (t : ℂ) * (r₁ : ℂ) * w₀ ^ 2 * β ^ 3)
    have hterm_zero : ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, term i j k = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp [term]
      rw [hrel hr₁_pos hr₁_lt i j k, mul_zero]
    have hs11 : ∑ m : Fin 4, conj (fourthRoot m) * fourthRoot m = 4 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]; norm_num
    have hs22 : ∑ m : Fin 4, (conj (fourthRoot m)) ^ 2 * (fourthRoot m) ^ 2 = 4 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]; norm_num
    have hs10 : ∑ m : Fin 4, conj (fourthRoot m) = 0 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]
    have hs12 : ∑ m : Fin 4, conj (fourthRoot m) * (fourthRoot m) ^ 2 = 0 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]
    have hs13 : ∑ m : Fin 4, conj (fourthRoot m) * (fourthRoot m) ^ 3 = 0 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]
      linear_combination (1 - Complex.I ^ 2) * Complex.I_sq
    have hs20 : ∑ m : Fin 4, (conj (fourthRoot m)) ^ 2 = 0 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]
    have hs21 : ∑ m : Fin 4, (conj (fourthRoot m)) ^ 2 * fourthRoot m = 0 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]
    have hs23 : ∑ m : Fin 4, (conj (fourthRoot m)) ^ 2 * (fourthRoot m) ^ 3 = 0 := by
      rw [Fin.sum_univ_four]; simp [fourthRoot]
      linear_combination Complex.I * Complex.I_sq
    have htriple : ∀ (c : ℂ) (f₁ f₂ f₃ : Fin 4 → ℂ),
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, c * f₁ i * f₂ j * f₃ k) =
          c * (∑ i : Fin 4, f₁ i) * (∑ j : Fin 4, f₂ j) * (∑ k : Fin 4, f₃ k) := by
      intro c f₁ f₂ f₃
      have hk : ∀ i j, (∑ k : Fin 4, c * f₁ i * f₂ j * f₃ k) =
          (c * f₁ i * f₂ j) * (∑ k : Fin 4, f₃ k) := fun i j ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hk, ← Finset.sum_mul]
      have hj : ∀ i, (∑ j : Fin 4, c * f₁ i * f₂ j) =
          (c * f₁ i) * (∑ j : Fin 4, f₂ j) := fun i ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hj, ← Finset.sum_mul, ← Finset.mul_sum]
    have hexpand : ∀ i j k : Fin 4, term i j k =
        (r₁ : ℂ) ^ 2 * (B e₀ e₀ 0) * (conj (fourthRoot i) * (fourthRoot i) ^ 2) *
            (conj (fourthRoot j) * fourthRoot j) *
            ((conj (fourthRoot k)) ^ 2 * (fourthRoot k) ^ 2) +
          (r₁ : ℂ) ^ 2 * (B e₁ e₁ 0) * conj (fourthRoot i) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 3) * (conj (fourthRoot k)) ^ 2 +
          (r₂ : ℂ) ^ 2 * (B e₂ e₂ 0) * (conj (fourthRoot i) * (fourthRoot i) ^ 2) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 3) * (conj (fourthRoot k)) ^ 2 +
          (r₁ : ℂ) ^ 2 * (B e₀ e₁ 0 + B e₁ e₀ 0) * (conj (fourthRoot i) * fourthRoot i) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 2) *
            ((conj (fourthRoot k)) ^ 2 * fourthRoot k) -
          (r₁ : ℂ) * (r₂ : ℂ) * (B e₀ e₂ 0 + B e₂ e₀ 0) *
            (conj (fourthRoot i) * (fourthRoot i) ^ 2) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 2) *
            ((conj (fourthRoot k)) ^ 2 * fourthRoot k) -
          (r₁ : ℂ) * (r₂ : ℂ) * (B e₁ e₂ 0 + B e₂ e₁ 0) *
            (conj (fourthRoot i) * fourthRoot i) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 3) * (conj (fourthRoot k)) ^ 2 -
          (r₁ : ℂ) ^ 2 * (B e₀ e₀ 2) * (conj (fourthRoot i) * (fourthRoot i) ^ 2) *
            conj (fourthRoot j) * ((conj (fourthRoot k)) ^ 2 * (fourthRoot k) ^ 3) -
          (r₁ : ℂ) ^ 2 * (B e₁ e₁ 2) * conj (fourthRoot i) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 2) *
            ((conj (fourthRoot k)) ^ 2 * fourthRoot k) -
          (r₂ : ℂ) ^ 2 * (B e₂ e₂ 2) * (conj (fourthRoot i) * (fourthRoot i) ^ 2) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 2) *
            ((conj (fourthRoot k)) ^ 2 * fourthRoot k) -
          (r₁ : ℂ) ^ 2 * c₂ * (conj (fourthRoot i) * fourthRoot i) *
            (conj (fourthRoot j) * fourthRoot j) *
            ((conj (fourthRoot k)) ^ 2 * (fourthRoot k) ^ 2) +
          (r₁ : ℂ) * (r₂ : ℂ) * (B e₀ e₂ 2 + B e₂ e₀ 2) *
            (conj (fourthRoot i) * (fourthRoot i) ^ 2) *
            (conj (fourthRoot j) * fourthRoot j) *
            ((conj (fourthRoot k)) ^ 2 * (fourthRoot k) ^ 2) +
          (r₁ : ℂ) * (r₂ : ℂ) * (B e₁ e₂ 2 + B e₂ e₁ 2) *
            (conj (fourthRoot i) * fourthRoot i) *
            (conj (fourthRoot j) * (fourthRoot j) ^ 2) *
            ((conj (fourthRoot k)) ^ 2 * fourthRoot k) -
          2 * (r₁ : ℂ) * (conj (fourthRoot i) * fourthRoot i) *
            (conj (fourthRoot j) * fourthRoot j) *
            ((conj (fourthRoot k)) ^ 2 * (fourthRoot k) ^ 2) +
          2 * (t : ℂ) * (r₁ : ℂ) * (conj (fourthRoot i) * (fourthRoot i) ^ 2) *
            conj (fourthRoot j) * ((conj (fourthRoot k)) ^ 2 * (fourthRoot k) ^ 3) := by
      intro i j k
      dsimp only [term, c₂]
      simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hexpand] at hterm_zero
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, htriple, hs11, hs22, hs10, hs12,
      hs13, hs20, hs21, hs23] at hterm_zero
    linear_combination hterm_zero
  have h_half := hsum_rel (r₁ := 1 / 2) (by norm_num) (by norm_num)
  have h_quart := hsum_rel (r₁ := 1 / 4) (by norm_num) (by norm_num)
  push_cast at h_half h_quart
  have hc₂_eq1 : c₂ = -4 := by linear_combination -h_half / 16
  have hc₂_eq2 : c₂ = -8 := by linear_combination -h_quart / 4
  have h48 : (-4 : ℂ) = -8 := hc₂_eq1.symm.trans hc₂_eq2
  norm_num at h48

/-- **Exclusion of Slope Subspaces $V_t$ for $t \in [0, 1)$ (`main.tex:827–829`)**: no holomorphic
retract $M_0$ of `tetrablock` passing through $0$ has tangent space `tetrablockSlopeSubspace t` for
any $t \in [0, 1)$. -/
theorem not_exists_retract_tangentSpaceAt_tetrablockSlopeSubspace_lt_one {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {M₀ : Set (Fin 3 → ℂ)}
    (hM₀ : IsHolomorphicRetract tetrablock M₀) (h0 : (0 : Fin 3 → ℂ) ∈ M₀)
    (htan : tangentSpaceAt M₀ 0 = tetrablockSlopeSubspace t) :
    False := by
  obtain ⟨R₀, hR₀, hM₀_eq⟩ := hM₀
  have hR₀_0 : R₀ 0 = 0 := hR₀.image_eq_fixedPointsOn.2.2 (hM₀_eq.symm ▸ h0)
  obtain ⟨hlin_ret, hlin_im⟩ := hR₀.isLinearRetractionOn_fderiv_kobayashiIndicatrix
    isOpen_tetrablock (hM₀_eq.symm ▸ h0)
  rw [hM₀_eq, htan] at hlin_im
  have hder := eq_tetrablockSlopeRetraction_of_lt_one ht hlin_ret hlin_im
  exact not_exists_retraction_fderiv_tetrablockSlopeRetraction t hR₀ hR₀_0 hder

end ExcludeSlopeSubspaces

end Papers.arxiv_2406_18396
