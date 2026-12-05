module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Valerio d'Agostino, Sebastian
   Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, Patrizio
   Neff, "A constitutive condition for idealized isotropic Cauchy elasticity involving the
   logarithmic strain", arXiv:2409.01811, https://arxiv.org/abs/2409.01811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01811.ConstitutivePostulates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Logarithmic Strain Calculus and Equivalence of `CSP` with `TSTS-M⁺⁺`
Chain-rule and quadratic congruence identities linking `Q_{hyp(1)}`, `Q_{ela(1)}`, `Q_{hyp(2)}`, and
`Q_{ela(2)}` to `logCauchyAux`, unified Daleckii–Krein shear positivity, `CSP ↔ TSTS-M⁺⁺` for
isotropic Cauchy-elastic and hyperelastic materials, and a non-hyperelastic Cauchy-elastic witness.
## Main declarations (in `Papers.arxiv_2409_01811`)
`differentiableAt_logPK2Aux`, `fderiv_logPK2Aux_single`, `differentiableAt_logCauchyAux`,
`contDiffOn_logCauchyAux`, `fderiv_logCauchyAux_diag`, `fderiv_logCauchyAux_offDiag_sum_pk2`,
`fderiv_logCauchyAux_offDiag_sum`, `dotProduct_matrixQEla1_congruence`,
`posDef_symPart_matrixQEla1_iff`, `differentiableAt_logEnergyAux`, `fderiv_logEnergyAux_single`,
`fderiv_logCauchyAux_diag_hyperelastic`, `jacobianFromLog_mul_fderiv_logCauchyAux_hyperelastic`,
`fderiv_logCauchyAux_offDiag_hyperelastic`, `quadraticHyp1_congruence`, `posDef_matrixQHyp1_iff`,
`shear_coeff_eq_cauchy_diff`, `quadraticEla2_eq_cauchy_diff_sum`,
`posDef_matrixQEla2_iff_pair_order`, `shear_coeff_pos_of_posDef_symPart`,
`cauchyElastic_satisfiesCSP_iff_isTSTSMPlusPlus`, `cauchyElastic_satisfiesCSP_iff_logB`,
`cauchyElastic_isTSTSMPlus_of_satisfiesCSP`, `cauchyElastic_satisfiesBakerEricksen_of_satisfiesCSP`,
`cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus`,
`cauchyElastic_satisfiesCSP_spectralLift_iff_logB`,
`cauchyElastic_isTSTSMPlus_spectralLift_of_satisfiesCSP`,
`cauchyElastic_satisfiesBakerEricksen_spectralLift_of_satisfiesCSP`,
`hyperelastic_satisfiesCSP_iff_isTSTSMPlusPlus`,
`exists_nonHyperelastic_cauchyElastic_satisfiesCSP`,
`exists_nonHyperelastic_tensor_cauchyElastic_satisfiesCSP`
## Source correspondence
`Leblond.tex`, lines 550–646, 1748–2358, 2995–3561, 3768.
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2409_01811
open Filter Matrix NormedSpace
open scoped ContDiff Matrix InnerProductSpace Matrix.Norms.Frobenius Topology
private abbrev I₃ : Matrix (Fin 3) (Fin 3) ℝ := 1
private abbrev strainBox : Set (Fin 3 → ℝ) := {x | ∀ i, -1 / 2 < x i}
private def coordCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
private noncomputable def sumCLM : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ k : Fin 3, coordCLM k
private noncomputable def dStrainCLM (z : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Real.exp (2 * z i) • coordCLM i
private lemma qEla1_apply (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ) (lamSq : Fin 3 → ℝ)
    (i j : Fin 3) : matrixQEla1 s Ds lamSq i j = if i = j then Ds i i + (1 / lamSq i) * s i
      else Ds i j - (1 / 2 : ℝ) * ((1 / lamSq i) * s j + (1 / lamSq j) * s i) := rfl
private lemma qEla1_def (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ) (lamSq v : Fin 3 → ℝ) :
    quadraticEla1 s Ds lamSq v = (∑ i, (Ds i i + (1 / lamSq i) * s i) * (v i) ^ 2) + ∑ i,
      ∑ j ∈ Finset.univ.erase i, (Ds i j - (1 / 2 : ℝ) * ((1 / lamSq i) * s j +
        (1 / lamSq j) * s i)) * v i * v j := rfl
private lemma qEla2_def (s : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ) (lamSq : Fin 3 → ℝ)
    (w : Fin 3 → Fin 3 → ℝ) :
    quadraticEla2 s dd lamSq w = ∑ i, ∑ j ∈ Finset.univ.erase i,
      (dd i j + (1 / lamSq i) * s j + (1 / lamSq j) * s i) * (w i j) ^ 2 := rfl
private lemma mQEla2_def (s : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ) (lamSq : Fin 3 → ℝ) :
    matrixQEla2 s dd lamSq =
    let c (i j : Fin 3) := 2 * (dd i j + (1 / lamSq i) * s j + (1 / lamSq j) * s i)
    diagonal ![c 1 2, c 0 2, c 0 1] := rfl
private lemma isOpen_strainBox : IsOpen strainBox := (show strainBox = Set.pi Set.univ
  fun _ ↦ Set.Ioi (-1 / 2 : ℝ) by ext x; simp) ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
private lemma diffAt_of_c1 {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hf : ContDiffOn ℝ 1 f strainBox)
    (z : Fin 3 → ℝ) : DifferentiableAt ℝ f (strainFromLog z) := (hf.contDiffAt
  (isOpen_strainBox.mem_nhds (neg_half_lt_strainFromLog z))).differentiableAt one_ne_zero
private lemma hasFDerivAt_strain (z : Fin 3 → ℝ) : HasFDerivAt strainFromLog (dStrainCLM z) z := by
  rw [show strainFromLog = _ from funext strainFromLog_def, dStrainCLM, hasFDerivAt_pi]; intro i
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := (2 : ℝ) • coordCLM i
  rw [show (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (Real.exp (2 * x i) - 1)) =
    fun x ↦ (1 / 2 : ℝ) * (Real.exp (L x) - 1) by ext x; simp [L, coordCLM]]
  exact ((((Real.hasDerivAt_exp (L z)).comp_hasFDerivAt z L.hasFDerivAt).sub_const 1).const_mul
    (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [L, coordCLM]; ring)
private lemma dStrainCLM_single (z : Fin 3 → ℝ) (j : Fin 3) :
    dStrainCLM z (Pi.single j 1) = Real.exp (2 * z j) • Pi.single j 1 := by
  ext i; by_cases hij : i = j <;> simp [dStrainCLM, coordCLM, hij]
private lemma contDiff_strainFromLog {n : ℕ∞ω} : ContDiff ℝ n strainFromLog :=
  funext strainFromLog_def ▸ contDiff_pi.mpr fun i ↦ contDiff_const.mul ((Real.contDiff_exp.comp
    (contDiff_const.mul (coordCLM i).contDiff)).sub contDiff_const)
private lemma hasFDerivAt_expSub (z : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.exp (2 * x i - ∑ k, x k))
      (Real.exp (2 * z i - ∑ k, z k) • ((2 : ℝ) • coordCLM i - sumCLM)) z := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := (2 : ℝ) • coordCLM i - sumCLM
  have hL (x : Fin 3 → ℝ) : 2 * x i - ∑ k, x k = L x := by simp [L, sumCLM, coordCLM]
  simp_rw [hL]; exact (Real.hasDerivAt_exp (L z)).comp_hasFDerivAt z L.hasFDerivAt
private lemma jacLog_mul_expSub (z : Fin 3 → ℝ) (i : Fin 3) :
    jacobianFromLog z * Real.exp (2 * z i - ∑ k : Fin 3, z k) = Real.exp (2 * z i) := by
  rw [jacobianFromLog_def, ← Real.exp_add]; congr 1; ring
private noncomputable def toMatCLM : SymmFrobenius (Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap SymmFrobenius.toMatrix
private noncomputable def symPartCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] SymmFrobenius (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ SymmFrobenius.ofIsSymm (infinitesimalStrain M) (isSymm_infinitesimalStrain M)
      map_add' := fun _ _ ↦ SymmFrobenius.toMatrix_injective (by
        ext a b; simp [infinitesimalStrain_apply]; ring)
      map_smul' := fun _ _ ↦ SymmFrobenius.toMatrix_injective (by
        ext a b; simp [infinitesimalStrain_apply]; ring) }
private lemma symPartCLM_of_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    symPartCLM M = SymmFrobenius.ofIsSymm M hM :=
  SymmFrobenius.toMatrix_injective (by simp [symPartCLM, infinitesimalStrain_eq_self_of_isSymm hM])
private noncomputable def diagSymmCLM : (Fin 3 → ℝ) →L[ℝ] SymmFrobenius (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ SymmFrobenius.ofIsSymm (diagonal v) (isSymm_diagonal v)
      map_add' := fun _ _ ↦ SymmFrobenius.toMatrix_injective (by
        ext a b; by_cases hab : a = b <;> simp [hab])
      map_smul' := fun _ _ ↦ SymmFrobenius.toMatrix_injective (by
        ext a b; by_cases hab : a = b <;> simp [hab]) }
private lemma diagSymmCLM_mem {e : Fin 3 → ℝ} (he : ∀ i, -1 / 2 < e i) :
    diagSymmCLM e ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)) := by
  rw [mem_spectralDomain]; change spectrum ℝ (diagonal e) ⊆ _
  rw [spectrum_diagonal]; rintro x ⟨k, rfl⟩; exact he k
private noncomputable def diagEntryCLM (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
private lemma unitary_mul_tr {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ unitaryGroup (Fin 3) ℝ) :
    U * Uᵀ = 1 := by simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
  mem_unitaryGroup_iff.mp hU
private lemma unitary_tr_mul {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ unitaryGroup (Fin 3) ℝ) :
    Uᵀ * U = 1 := by simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
  mem_unitaryGroup_iff'.mp hU
private lemma isSymm_greenRate (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ((1 / 2 : ℝ) • (Aᵀ * B + Bᵀ * A)).IsSymm := by rw [Matrix.IsSymm, transpose_smul,
  transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]
/-- Differentiability of `logPK2Aux sBreve` at `z`. -/
theorem differentiableAt_logPK2Aux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) : DifferentiableAt ℝ (logPK2Aux sBreve) z :=
  funext (logPK2Aux_def sBreve) ▸ hs.comp z (hasFDerivAt_strain z).differentiableAt
/-- **Equation `\eqref{new_ident}`** (`Leblond.tex` L3291). -/
theorem fderiv_logPK2Aux_single {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) (i j : Fin 3) :
    fderiv ℝ (logPK2Aux sBreve) z (Pi.single j 1) i =
      fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i * Real.exp (2 * z j) := by
  rw [show logPK2Aux sBreve = sBreve ∘ strainFromLog from funext (logPK2Aux_def sBreve),
    (hs.hasFDerivAt.comp z (hasFDerivAt_strain z)).fderiv, ContinuousLinearMap.comp_apply,
    dStrainCLM_single, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
/-- Differentiability of `logCauchyAux sBreve` at `z`. -/
theorem differentiableAt_logCauchyAux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) :
    DifferentiableAt ℝ (logCauchyAux sBreve) z := by
  rw [differentiableAt_pi]; intro i; rw [show (fun x ↦ logCauchyAux sBreve x i) = fun x ↦
    Real.exp (2 * x i - ∑ k, x k) * logPK2Aux sBreve x i from funext fun x ↦ by
      rw [logCauchyAux_apply, logPK2Aux_apply]]
  exact (hasFDerivAt_expSub z i).differentiableAt.mul
    ((coordCLM i).differentiableAt.comp z (differentiableAt_logPK2Aux hs))
/-- `C¹` regularity of `logCauchyAux sBreve` on `ℝ³` from `C¹` regularity of `sBreve`. -/
theorem contDiffOn_logCauchyAux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i}) :
    ContDiffOn ℝ 1 (logCauchyAux sBreve) Set.univ := by
  have hpk2 : ContDiffOn ℝ 1 (logPK2Aux sBreve) Set.univ := funext (logPK2Aux_def sBreve) ▸
    hs.comp contDiff_strainFromLog.contDiffOn fun z _ ↦ neg_half_lt_strainFromLog z
  rw [contDiffOn_pi]; intro i; rw [show (fun z ↦ logCauchyAux sBreve z i) = fun z ↦
    Real.exp (2 * z i - ∑ k, z k) * logPK2Aux sBreve z i from funext fun z ↦ by
      rw [logCauchyAux_apply, logPK2Aux_apply]]
  exact (Real.contDiff_exp.comp ((contDiff_const.mul (coordCLM i).contDiff).sub
    (ContDiff.sum fun k _ ↦ (coordCLM k).contDiff))).contDiffOn.mul (contDiffOn_pi.mp hpk2 i)
private lemma fderiv_logCauchyAux_raw {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) (i j : Fin 3) :
    fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i = Real.exp (2 * z i - ∑ k, z k) *
      ((if i = j then 1 else -1) * logPK2Aux sBreve z i +
        fderiv ℝ (logPK2Aux sBreve) z (Pi.single j 1) i) := by
  have hsig : HasFDerivAt (fun x ↦ logCauchyAux sBreve x i) _ z := (coordCLM i).hasFDerivAt.comp z
    (differentiableAt_logCauchyAux hs).hasFDerivAt
  have hpk2 : HasFDerivAt (fun x ↦ logPK2Aux sBreve x i) _ z := (coordCLM i).hasFDerivAt.comp z
    (differentiableAt_logPK2Aux hs).hasFDerivAt
  rw [show (fun x ↦ logCauchyAux sBreve x i) = fun x ↦ Real.exp (2 * x i - ∑ k, x k) *
      logPK2Aux sBreve x i from funext fun x ↦ by rw [logCauchyAux_apply, logPK2Aux_apply]] at hsig
  have heq := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
    (hsig.unique ((hasFDerivAt_expSub z i).mul hpk2))
  dsimp only [coordCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at heq
  rw [heq]; simp only [add_apply, sub_apply, FunLike.coe_smul, FunLike.coe_sum, sumCLM, coordCLM,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
/-- Diagonal logarithmic Cauchy derivative identity (`Leblond.tex` L3134, L3344–3364). -/
theorem fderiv_logCauchyAux_diag {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) (i : Fin 3) :
    (jacobianFromLog z / Real.exp (4 * z i)) * fderiv ℝ (logCauchyAux sBreve) z (Pi.single i 1) i =
      fderiv ℝ sBreve (strainFromLog z) (Pi.single i 1) i +
        (1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) i := by
  rw [fderiv_logCauchyAux_raw hs i i, fderiv_logPK2Aux_single hs i i]
  simp only [↓reduceIte, one_mul, logPK2Aux_apply]; rw [div_mul_eq_mul_div, ← mul_assoc,
    jacLog_mul_expSub, show Real.exp (4 * z i) = Real.exp (2 * z i) * Real.exp (2 * z i) by
      rw [← Real.exp_add]; congr 1; ring]; field_simp [(Real.exp_pos (2 * z i)).ne']; ring
/-- **Equation `\eqref{New_new_ident}`** (`Leblond.tex` L3225). -/
theorem fderiv_logCauchyAux_offDiag_sum_pk2 {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) {i j : Fin 3} (hij : i ≠ j) :
    (jacobianFromLog z / (2 * Real.exp (2 * z i) * Real.exp (2 * z j))) *
        (fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i +
          fderiv ℝ (logCauchyAux sBreve) z (Pi.single i 1) j) = (1 / 2 : ℝ) *
      ((1 / Real.exp (2 * z j)) * fderiv ℝ (logPK2Aux sBreve) z (Pi.single j 1) i +
        (1 / Real.exp (2 * z i)) * fderiv ℝ (logPK2Aux sBreve) z (Pi.single i 1) j) - (1 / 2 : ℝ) *
      ((1 / Real.exp (2 * z i)) * logPK2Aux sBreve z j + (1 / Real.exp (2 * z j)) *
        logPK2Aux sBreve z i) := by
  rw [fderiv_logCauchyAux_raw hs i j, fderiv_logCauchyAux_raw hs j i]; simp only [hij, Ne.symm hij,
    ↓reduceIte]; rw [div_mul_eq_mul_div, mul_add, ← mul_assoc, ← mul_assoc, jacLog_mul_expSub,
      jacLog_mul_expSub]; field_simp [(Real.exp_pos (2 * z i)).ne', (Real.exp_pos (2 * z j)).ne']
  ring
/-- Off-diagonal logarithmic Cauchy derivative identity (`Leblond.tex` L3301–3340). -/
theorem fderiv_logCauchyAux_offDiag_sum {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) {i j : Fin 3} (hij : i ≠ j) :
    (jacobianFromLog z / (2 * Real.exp (2 * z i) * Real.exp (2 * z j))) *
        (fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i +
          fderiv ℝ (logCauchyAux sBreve) z (Pi.single i 1) j) = (1 / 2 : ℝ) *
      (fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i + fderiv ℝ sBreve (strainFromLog z)
        (Pi.single i 1) j) - (1 / 2 : ℝ) * ((1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) j +
          (1 / Real.exp (2 * z j)) * sBreve (strainFromLog z) i) := by
  rw [fderiv_logCauchyAux_offDiag_sum_pk2 hs hij, fderiv_logPK2Aux_single hs i j,
    fderiv_logPK2Aux_single hs j i]; simp only [logPK2Aux_apply]
  field_simp [(Real.exp_pos (2 * z i)).ne', (Real.exp_pos (2 * z j)).ne']
/-- **Quadratic congruence identity (`Leblond.tex` L3367)**. -/
theorem dotProduct_matrixQEla1_congruence {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) (v : Fin 3 → ℝ) :
    let Ds := Matrix.of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    let DsigmaHat := Matrix.of fun i j ↦ fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i
    let Q1 := matrixQEla1 (sBreve (strainFromLog z)) Ds (fun i ↦ Real.exp (2 * z i))
    let w : Fin 3 → ℝ := fun i ↦ v i / Real.exp (2 * z i)
    v ⬝ᵥ (Q1 *ᵥ v) = v ⬝ᵥ (infinitesimalStrain Q1 *ᵥ v) ∧ v ⬝ᵥ (infinitesimalStrain Q1 *ᵥ v) =
      jacobianFromLog z * (w ⬝ᵥ (infinitesimalStrain DsigmaHat *ᵥ w)) := by
  intro Ds DsigmaHat Q1 w; refine ⟨dotProduct_matrixQEla1_eq_symPart _ _ _ v, ?_⟩
  have hentry (i j : Fin 3) : infinitesimalStrain Q1 i j = (jacobianFromLog z /
      (Real.exp (2 * z i) * Real.exp (2 * z j))) * infinitesimalStrain DsigmaHat i j := by
    by_cases hij : i = j
    · subst hij; have hd := fderiv_logCauchyAux_diag hs i; rw [show Real.exp (4 * z i) =
        Real.exp (2 * z i) * Real.exp (2 * z i) by rw [← Real.exp_add]; congr 1; ring] at hd
      simp only [infinitesimalStrain_apply, Q1, qEla1_apply, Ds, DsigmaHat, Matrix.of_apply,
        ↓reduceIte]; linarith
    · have hoff := fderiv_logCauchyAux_offDiag_sum hs hij
      have hmul : (jacobianFromLog z / (Real.exp (2 * z i) * Real.exp (2 * z j))) *
          ((1 / 2 : ℝ) * (DsigmaHat i j + DsigmaHat j i)) = (jacobianFromLog z /
            (2 * Real.exp (2 * z i) * Real.exp (2 * z j))) * (DsigmaHat i j + DsigmaHat j i) := by
        ring
      simp only [infinitesimalStrain_apply, Q1, qEla1_apply, Ds, hij, Ne.symm hij, ↓reduceIte]
      rw [hmul]; simp only [DsigmaHat, Matrix.of_apply]; linarith
  simp only [dotProduct, mulVec, hentry, w, Fin.sum_univ_three]; ring
/-- **Equivalence `Leblond.tex` L3393**: positive definiteness of `sym Q_{ela(1)}`. -/
theorem posDef_symPart_matrixQEla1_iff {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hs : DifferentiableAt ℝ sBreve (strainFromLog z)) :
    let Ds := Matrix.of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    let DsigmaHat := Matrix.of fun i j ↦ fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i
    (infinitesimalStrain (matrixQEla1 (sBreve (strainFromLog z)) Ds
      (fun i ↦ Real.exp (2 * z i)))).PosDef ↔ (infinitesimalStrain DsigmaHat).PosDef := by
  intro Ds DsigmaHat; rw [posDef_iff_dotProduct_mulVec, posDef_iff_dotProduct_mulVec]
  simp only [star_trivial, isHermitian_iff_isSymm.mpr (isSymm_infinitesimalStrain _), true_and]
  have hJ := jacobianFromLog_pos z; refine ⟨fun hQ w hw ↦ ?_, fun hS v hv ↦ ?_⟩
  · let v : Fin 3 → ℝ := fun i ↦ Real.exp (2 * z i) * w i
    have hpos := hQ (show v ≠ 0 from fun h0 ↦ hw (funext fun i ↦
      (mul_eq_zero.mp (congrFun h0 i)).resolve_left (Real.exp_pos _).ne'))
    rw [(dotProduct_matrixQEla1_congruence hs v).2, show (fun i ↦ v i / Real.exp (2 * z i)) = w from
      funext fun i ↦ mul_div_cancel_left₀ (w i) (Real.exp_pos _).ne'] at hpos
    exact pos_of_mul_pos_right hpos hJ.le
  · rw [(dotProduct_matrixQEla1_congruence hs v).2]; exact mul_pos hJ (hS fun h0 ↦ hv (funext
      fun i ↦ (div_eq_zero_iff.mp (congrFun h0 i)).resolve_right (Real.exp_pos _).ne'))
/-- Differentiability of `logEnergyAux wBreve` at `z`. -/
theorem differentiableAt_logEnergyAux {wBreve : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hw : DifferentiableAt ℝ wBreve (strainFromLog z)) :
    DifferentiableAt ℝ (logEnergyAux wBreve) z :=
  funext (logEnergyAux_def wBreve) ▸ hw.comp z (hasFDerivAt_strain z).differentiableAt
/-- **Equation `\eqref{eqlambdaquadr01}`** (`Leblond.tex` L1790). -/
theorem fderiv_logEnergyAux_single {wBreve : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hw : DifferentiableAt ℝ wBreve (strainFromLog z)) (i : Fin 3) :
    let sBreve (e : Fin 3 → ℝ) (k : Fin 3) := fderiv ℝ wBreve e (Pi.single k 1)
    fderiv ℝ (logEnergyAux wBreve) z (Pi.single i 1) = Real.exp (2 * z i) *
      sBreve (strainFromLog z) i ∧ fderiv ℝ (logEnergyAux wBreve) z (Pi.single i 1) =
        jacobianFromLog z * logCauchyAux sBreve z i := by
  intro sBreve; have h1 : fderiv ℝ (logEnergyAux wBreve) z (Pi.single i 1) =
      Real.exp (2 * z i) * sBreve (strainFromLog z) i := by
    rw [show logEnergyAux wBreve = wBreve ∘ strainFromLog from funext (logEnergyAux_def wBreve),
      (hw.hasFDerivAt.comp z (hasFDerivAt_strain z)).fderiv, ContinuousLinearMap.comp_apply,
      dStrainCLM_single, map_smul, smul_eq_mul]
  exact ⟨h1, by rw [h1, jacobianFromLog_mul_logCauchyAux, logKirchhoffAux_apply]⟩
private lemma contDiffOn_grad_c2 {wBreve : (Fin 3 → ℝ) → ℝ} (hw : ContDiffOn ℝ 2 wBreve strainBox) :
    ContDiffOn ℝ 1 (fun e i ↦ fderiv ℝ wBreve e (Pi.single i 1)) strainBox :=
  contDiffOn_pi.mpr fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) :
    ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hw.fderiv_of_isOpen isOpen_strainBox (by decide : (1 : ℕ∞ω) + 1 ≤ 2))
private lemma isSymm_hess_wBreve {wBreve : (Fin 3 → ℝ) → ℝ} (hw : ContDiffOn ℝ 2 wBreve strainBox)
    (z : Fin 3 → ℝ) : (Matrix.of fun i j ↦ fderiv ℝ (fun e k ↦ fderiv ℝ wBreve e (Pi.single k 1))
      (strainFromLog z) (Pi.single j 1) i).IsSymm := by
  let sBreve (e : Fin 3 → ℝ) (k : Fin 3) := fderiv ℝ wBreve e (Pi.single k 1)
  have he := isOpen_strainBox.mem_nhds (neg_half_lt_strainFromLog z)
  have hsymm := (hw.contDiffAt he).isSymmSndFDerivAt (by simp)
  have hfd := ((hw.fderiv_of_isOpen isOpen_strainBox (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt
    he).differentiableAt one_ne_zero; have hs := diffAt_of_c1 (contDiffOn_grad_c2 hw) z
  have hentry (a b : Fin 3) : fderiv ℝ sBreve (strainFromLog z) (Pi.single b 1) a =
      fderiv ℝ (fderiv ℝ wBreve) (strainFromLog z) (Pi.single b 1) (Pi.single a 1) := by
    let ev : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single b 1)) (((coordCLM a).hasFDerivAt.comp
      _ hs.hasFDerivAt).unique (ev.hasFDerivAt.comp _ hfd.hasFDerivAt))
  ext i j; simp only [transpose_apply, Matrix.of_apply]
  exact (hentry j i).trans ((hsymm.eq (Pi.single i 1) (Pi.single j 1)).trans (hentry i j).symm)
/-- **Equations `\eqref{eqreffromearlier01}` & L1951–1971** (`Leblond.tex`). -/
theorem jacobianFromLog_mul_fderiv_logCauchyAux_hyperelastic {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ i, -1 / 2 < x i}) (z : Fin 3 → ℝ) (i j : Fin 3) :
    let sBreve (e : Fin 3 → ℝ) (k : Fin 3) := fderiv ℝ wBreve e (Pi.single k 1)
    jacobianFromLog z * fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i =
      fderiv ℝ (fun z' ↦ fderiv ℝ (logEnergyAux wBreve) z' (Pi.single i 1)) z (Pi.single j 1) -
        fderiv ℝ (logEnergyAux wBreve) z (Pi.single i 1) := by
  intro sBreve; have hw_diff (z' : Fin 3 → ℝ) : DifferentiableAt ℝ wBreve (strainFromLog z') :=
    (hw.contDiffAt (isOpen_strainBox.mem_nhds (neg_half_lt_strainFromLog z'))).differentiableAt
      (by norm_num); have hJ : HasFDerivAt jacobianFromLog (jacobianFromLog z • sumCLM) z := by
    rw [show jacobianFromLog = fun x ↦ Real.exp (sumCLM x) from funext fun x ↦ by
      rw [jacobianFromLog_def]; simp [sumCLM, coordCLM]]
    exact (Real.hasDerivAt_exp (sumCLM z)).comp_hasFDerivAt z sumCLM.hasFDerivAt
  have hsig : HasFDerivAt (fun z' ↦ logCauchyAux sBreve z' i) _ z := (coordCLM i).hasFDerivAt.comp z
    (differentiableAt_logCauchyAux (diffAt_of_c1 (contDiffOn_grad_c2 hw) z)).hasFDerivAt
  rw [show (fun z' ↦ fderiv ℝ (logEnergyAux wBreve) z' (Pi.single i 1)) = jacobianFromLog *
      fun z' ↦ logCauchyAux sBreve z' i from funext fun z' ↦ (fderiv_logEnergyAux_single
        (hw_diff z') i).2, (hJ.mul hsig).fderiv, (fderiv_logEnergyAux_single (hw_diff z) i).2]
  simp only [add_apply, FunLike.coe_smul, FunLike.coe_sum, sumCLM, coordCLM,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring
/-- **Equation `\eqref{eq:Q_1}`** (`Leblond.tex` L1928). -/
theorem fderiv_logCauchyAux_diag_hyperelastic {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ i, -1 / 2 < x i}) (z : Fin 3 → ℝ) (i : Fin 3) :
    let sBreve (e : Fin 3 → ℝ) (k : Fin 3) := fderiv ℝ wBreve e (Pi.single k 1)
    (jacobianFromLog z / Real.exp (4 * z i)) * fderiv ℝ (logCauchyAux sBreve) z (Pi.single i 1) i =
      fderiv ℝ sBreve (strainFromLog z) (Pi.single i 1) i +
        (1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) i :=
  fderiv_logCauchyAux_diag (diffAt_of_c1 (contDiffOn_grad_c2 hw) z) i
/-- **Equations `\eqref{eq3.57}` & `\eqref{eq:Q_2}`** (`Leblond.tex` L1940, L2001). -/
theorem fderiv_logCauchyAux_offDiag_hyperelastic {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ i, -1 / 2 < x i}) (z : Fin 3 → ℝ) {i j : Fin 3}
    (hij : i ≠ j) : let sBreve (e : Fin 3 → ℝ) (k : Fin 3) := fderiv ℝ wBreve e (Pi.single k 1)
    (jacobianFromLog z / (2 * Real.exp (2 * z i) * Real.exp (2 * z j))) *
        (fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i + fderiv ℝ (logCauchyAux sBreve) z
          (Pi.single i 1) j) = fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i - (1 / 2 : ℝ) *
        ((1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) j +
          (1 / Real.exp (2 * z j)) * sBreve (strainFromLog z) i) := by
  intro sBreve; have hji : fderiv ℝ sBreve (strainFromLog z) (Pi.single i 1) j =
      fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i := by
    simpa [Matrix.of_apply] using (isSymm_hess_wBreve hw z).apply i j
  rw [fderiv_logCauchyAux_offDiag_sum (diffAt_of_c1 (contDiffOn_grad_c2 hw) z) hij, hji]; ring
/-- **Hyperelastic quadratic congruence (`Leblond.tex` L2068)**. -/
theorem quadraticHyp1_congruence {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ i, -1 / 2 < x i}) (z v : Fin 3 → ℝ) :
    let sBreve (e : Fin 3 → ℝ) (k : Fin 3) := fderiv ℝ wBreve e (Pi.single k 1)
    let H := Matrix.of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    let DsigmaHat := Matrix.of fun i j ↦ fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i
    let w : Fin 3 → ℝ := fun i ↦ v i / Real.exp (2 * z i)
    quadraticHyp1 (sBreve (strainFromLog z)) H (fun i ↦ Real.exp (2 * z i)) v =
      jacobianFromLog z * (w ⬝ᵥ (infinitesimalStrain DsigmaHat *ᵥ w)) := by
  intro sBreve H DsigmaHat w; obtain ⟨h1, h2⟩ := dotProduct_matrixQEla1_congruence
    (diffAt_of_c1 (contDiffOn_grad_c2 hw) z) v
  rw [quadraticHyp1_eq_dotProduct_matrixQHyp1]; exact h1.trans h2
/-- **Equation `\eqref{eqleblond03}` (`Leblond.tex` L1752, L2090)**. -/
theorem posDef_matrixQHyp1_iff {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : ContDiffOn ℝ 2 wBreve {x | ∀ i, -1 / 2 < x i}) (z : Fin 3 → ℝ) :
    let sBreve (e : Fin 3 → ℝ) (k : Fin 3) := fderiv ℝ wBreve e (Pi.single k 1)
    let H := Matrix.of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    let DsigmaHat := Matrix.of fun i j ↦ fderiv ℝ (logCauchyAux sBreve) z (Pi.single j 1) i
    (matrixQHyp1 (sBreve (strainFromLog z)) H (fun i ↦ Real.exp (2 * z i))).PosDef ↔
      (infinitesimalStrain DsigmaHat).PosDef := by
  intro sBreve H DsigmaHat; rw [← infinitesimalStrain_eq_self_of_isSymm (isSymm_matrixQHyp1
    (isSymm_hess_wBreve hw z) _)]; exact posDef_symPart_matrixQEla1_iff
      (diffAt_of_c1 (contDiffOn_grad_c2 hw) z)
/-- **Equations `\eqref{eqQ2forsigma}` & `\eqref{eqlastone1}`** (`Leblond.tex` L2164, L3479). -/
theorem shear_coeff_eq_cauchy_diff {lam s : Fin 3 → ℝ} (hlam : ∀ k, 0 < lam k)
    {i j : Fin 3} (hij : lam i ≠ lam j) : let e := strainFromStretch lam
    let sigma : Fin 3 → ℝ := fun k ↦ ((lam k) ^ 2 / jacobianFromStretch lam) * s k
    (s i - s j) / (e i - e j) + (1 / (lam i) ^ 2) * s j + (1 / (lam j) ^ 2) * s i =
      jacobianFromStretch lam * ((sigma i - sigma j) / ((lam i) ^ 2 - (lam j) ^ 2)) *
        (1 / (lam i) ^ 2 + 1 / (lam j) ^ 2) := by
  intro e sigma; have hsq : (lam i) ^ 2 - (lam j) ^ 2 ≠ 0 := sq_sub_sq (lam i) (lam j) ▸
    mul_ne_zero (add_pos (hlam i) (hlam j)).ne' (sub_ne_zero.mpr hij)
  simp only [sigma]; rw [show e i - e j = (1 / 2 : ℝ) * ((lam i) ^ 2 - (lam j) ^ 2) by
    simp only [e, strainFromStretch_apply]; ring]
  field_simp [hsq, (hlam i).ne', (hlam j).ne', (jacobianFromStretch_pos hlam).ne']; ring
/-- Summed shear quadratic form identity (`\eqref{eqQ2forsigma}`, `\eqref{eqlastone1}`). -/
theorem quadraticEla2_eq_cauchy_diff_sum {lam s : Fin 3 → ℝ} (hlam : ∀ k, 0 < lam k)
    (hdist : Pairwise fun i j ↦ lam i ≠ lam j) (w : Fin 3 → Fin 3 → ℝ) :
    let sigma : Fin 3 → ℝ := fun k ↦ ((lam k) ^ 2 / jacobianFromStretch lam) * s k
    let e := strainFromStretch lam
    quadraticEla2 s (fun i j ↦ (s i - s j) / (e i - e j)) (fun i ↦ (lam i) ^ 2) w =
      jacobianFromStretch lam *
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ((sigma i - sigma j) / ((lam i) ^ 2 - (lam j) ^ 2)) *
        (1 / (lam i) ^ 2 + 1 / (lam j) ^ 2) * (w i j) ^ 2 := by
  intro sigma e; simp only [qEla2_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j hj ↦ ?_
  rw [shear_coeff_eq_cauchy_diff hlam (hdist (Finset.ne_of_mem_erase hj).symm)]; ring
/-- Positive definiteness of `matrixQEla2` for distinct stretches (`Leblond.tex` L2230, L3544). -/
theorem posDef_matrixQEla2_iff_pair_order {lam s : Fin 3 → ℝ} (hlam : ∀ k, 0 < lam k)
    (hdist : Pairwise fun i j ↦ lam i ≠ lam j) :
    let sigma : Fin 3 → ℝ := fun k ↦ ((lam k) ^ 2 / jacobianFromStretch lam) * s k
    let e := strainFromStretch lam
    (matrixQEla2 s (fun i j ↦ (s i - s j) / (e i - e j)) (fun i ↦ (lam i) ^ 2)).PosDef ↔
      ∀ i j : Fin 3, i ≠ j → 0 < (sigma i - sigma j) * (lam i - lam j) := by
  intro sigma e; let c (i j : Fin 3) := 2 * ((s i - s j) /
    (e i - e j) + (1 / (lam i) ^ 2) * s j + (1 / (lam j) ^ 2) * s i)
  have hpair {i j : Fin 3} (hij : i ≠ j) :
      0 < c i j ↔ 0 < (sigma i - sigma j) * (lam i - lam j) := by
    dsimp only [c, e]; rw [shear_coeff_eq_cauchy_diff hlam (hdist hij)]
    have hfac : 0 < 2 * jacobianFromStretch lam * (1 / (lam i) ^ 2 + 1 / (lam j) ^ 2) := by
      have := jacobianFromStretch_pos hlam; have := sq_pos_of_pos (hlam i)
      have := sq_pos_of_pos (hlam j); positivity
    let q := (sigma i - sigma j) / ((lam i) ^ 2 - (lam j) ^ 2)
    rw [show 2 * (jacobianFromStretch lam * q * (1 / (lam i) ^ 2 + 1 / (lam j) ^ 2)) =
        (2 * jacobianFromStretch lam * (1 / (lam i) ^ 2 + 1 / (lam j) ^ 2)) * q by ring,
      mul_pos_iff_of_pos_left hfac, show q = _ from rfl, div_pos_iff, ← mul_pos_iff, sq_sub_sq,
      show (sigma i - sigma j) * ((lam i + lam j) * (lam i - lam j)) =
        (lam i + lam j) * ((sigma i - sigma j) * (lam i - lam j)) by ring,
      mul_pos_iff_of_pos_left (add_pos (hlam i) (hlam j))]
  let d : Fin 3 → ℝ := ![c 1 2, c 0 2, c 0 1]
  rw [mQEla2_def]; change (diagonal d).PosDef ↔ _; rw [posDef_diagonal_iff, show (∀ k, 0 < d k) ↔
    0 < d 0 ∧ 0 < d 1 ∧ 0 < d 2 from ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by
      fin_cases k <;> assumption⟩]; change (0 < c 1 2 ∧ 0 < c 0 2 ∧ 0 < c 0 1) ↔ _
  rw [hpair (by decide : (1 : Fin 3) ≠ 2), hpair (by decide : (0 : Fin 3) ≠ 2),
    hpair (by decide : (0 : Fin 3) ≠ 1)]; refine ⟨fun ⟨h12, h02, h01⟩ i j hij ↦ ?_,
    fun h ↦ ⟨h 1 2 (by decide), h 0 2 (by decide), h 0 1 (by decide)⟩⟩
  have hsym (a b : Fin 3) : (sigma b - sigma a) * (lam b - lam a) =
      (sigma a - sigma b) * (lam a - lam b) := by ring
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
    not_true_eq_false] <;> linarith [hsym 0 1, hsym 0 2, hsym 1 2]
/-- **Unified Daleckii–Krein shear positivity (`Leblond.tex` Subsections 2.3.2 & 3.3.2)**. -/
theorem shear_coeff_pos_of_posDef_symPart {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i})
    (hpd : ∀ z' : Fin 3 → ℝ, (infinitesimalStrain
      (Matrix.of fun a b ↦ fderiv ℝ (logCauchyAux sBreve) z' (Pi.single b 1) a)).PosDef)
    (z : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    0 < spectralDividedDiff sBreve (strainFromLog z) i j +
      (1 / Real.exp (2 * z i)) * sBreve (strainFromLog z) j +
      (1 / Real.exp (2 * z j)) * sBreve (strainFromLog z) i := by
  by_cases hzij : z i = z j
  · let e := strainFromLog z; have heij : e i = e j := by simp [e, strainFromLog_apply, hzij]
    rw [spectralDividedDiff_of_eq sBreve heij]; let σ : Equiv.Perm (Fin 3) := Equiv.swap i j
    have he_swap : e ∘ ⇑σ = e := by
      ext k; simp only [Function.comp_apply, σ, Equiv.swap_apply_def]; split_ifs <;> simp_all
    let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun k ↦ coordCLM (σ k)
    have hL_single (a : Fin 3) : L (Pi.single a 1) = Pi.single (σ a) 1 := by
      ext k; by_cases hk : k = σ a
      · subst hk; simp [L, coordCLM, σ]
      · simp [L, coordCLM, σ, hk, show σ k ≠ a from fun h ↦ hk (by simp [σ, ← h])]
    have hcomm : L.comp (fderiv ℝ sBreve e) = (fderiv ℝ sBreve e).comp L := by
      have hev : (L ∘ sBreve) =ᶠ[𝓝 e] (sBreve ∘ L) := eventuallyEq_of_mem
        (isOpen_strainBox.mem_nhds (neg_half_lt_strainFromLog z)) fun y hy ↦ (hs_eq σ y hy).symm
      have hs_Le : HasFDerivAt sBreve (fderiv ℝ sBreve e) (L e) := by
        change HasFDerivAt sBreve (fderiv ℝ sBreve e) (e ∘ ⇑σ); rw [he_swap]
        exact (diffAt_of_c1 hs_c1 z).hasFDerivAt
      exact (hev.hasFDerivAt_iff.mp (L.hasFDerivAt.comp e
        (diffAt_of_c1 hs_c1 z).hasFDerivAt)).unique (hs_Le.comp e L.hasFDerivAt)
    have hDs (a : Fin 3) : fderiv ℝ sBreve e (Pi.single a 1) (σ i) =
        fderiv ℝ sBreve e (Pi.single (σ a) 1) i := by
      have h := congrFun (congrArg (fun M : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) ↦ M (Pi.single a 1))
        hcomm) i; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL_single]
          at h; simpa [L, coordCLM] using h
    let Ds := Matrix.of fun a b ↦ fderiv ℝ sBreve e (Pi.single b 1) a
    let Q1 := matrixQEla1 (sBreve e) Ds (fun k ↦ Real.exp (2 * z k))
    let v : Fin 3 → ℝ := Pi.single i 1 - Pi.single j 1
    have hpos := (posDef_iff_dotProduct_mulVec.mp ((posDef_symPart_matrixQEla1_iff
      (diffAt_of_c1 hs_c1 z)).mpr (hpd z))).2 (show v ≠ 0 from fun h0 ↦ by
        simpa [v, Pi.single_apply, hij] using congrFun h0 i)
    simp only [star_trivial] at hpos; rw [← dotProduct_matrixQEla1_eq_symPart, show v ⬝ᵥ (Q1 *ᵥ v) =
      Q1 i i - Q1 i j - Q1 j i + Q1 j j by simp only [v, dotProduct, mulVec, Pi.sub_apply,
        Pi.single_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one,
        one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring] at hpos
    simp only [Q1, qEla1_apply, Ds, Matrix.of_apply, hij, Ne.symm hij, ↓reduceIte, hzij,
      show fderiv ℝ sBreve e (Pi.single j 1) j = fderiv ℝ sBreve e (Pi.single i 1) i by
        simpa [σ] using hDs j, show fderiv ℝ sBreve e (Pi.single i 1) j =
          fderiv ℝ sBreve e (Pi.single j 1) i by simpa [σ] using hDs i] at hpos
    change 0 < fderiv ℝ sBreve e (Pi.single i 1) i - fderiv ℝ sBreve e (Pi.single j 1) i +
      (1 / Real.exp (2 * z i)) * sBreve e j + (1 / Real.exp (2 * z j)) * sBreve e i
    simp only [hzij]; linarith
  · have hBE := ((isTSTSMPlusPlus_spectralLiftSymm_iff (isPermEquivariantOn_logCauchyAux hs_eq)
      (contDiffOn_logCauchyAux hs_c1)).mpr ((isStronglyVectorMonotoneOn_univ_iff_posDef_symPart
        (fun z' ↦ differentiableAt_logCauchyAux (diffAt_of_c1 hs_c1 z'))).mpr hpd)
        ).satisfiesBakerEricksen (isPermEquivariantOn_logCauchyAux hs_eq)
    rw [satisfiesBakerEricksen_def] at hBE; let lam := stretchFromLog z
    have hlam := stretchFromLog_pos z; have hlam_ne : lam i ≠ lam j := fun heq ↦
      hzij (Real.exp_injective (by simpa only [lam, stretchFromLog_apply] using heq))
    have he_ne : strainFromLog z i ≠ strainFromLog z j := fun heq ↦ hzij (by
      simp only [strainFromLog_apply] at heq
      linarith [Real.exp_injective (show Real.exp (2 * z i) = Real.exp (2 * z j) by linarith)])
    have hexp_sq (k : Fin 3) : Real.exp (2 * z k) = (lam k) ^ 2 := by
      simp only [lam, stretchFromLog_apply, sq, ← Real.exp_add]; congr 1; ring
    rw [spectralDividedDiff_of_ne sBreve he_ne, strainFromLog_eq_strainFromStretch z, hexp_sq i,
      hexp_sq j, shear_coeff_eq_cauchy_diff hlam hlam_ne]
    dsimp only; rw [← logCauchyAux_log_eq hlam i, ← logCauchyAux_log_eq hlam j]
    have hbe_ij := hBE hlam hlam_ne; have hsum := add_pos (hlam i) (hlam j)
    refine mul_pos (mul_pos (jacobianFromStretch_pos hlam) ?_) (by
      have := sq_pos_of_pos (hlam i); have := sq_pos_of_pos (hlam j); positivity)
    rw [div_pos_iff, ← mul_pos_iff, sq_sub_sq]; nlinarith
private lemma green_decomp {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : 0 < G.det) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ), U ∈ unitaryGroup (Fin 3) ℝ ∧
      rightCauchyGreen G = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ ∧
      greenStVenant G = U * diagonal (strainFromLog z) * Uᵀ := by
  have hC_pd := posDef_rightCauchyGreen_of_isUnit (isUnit_iff_isUnit_det _ |>.mpr hG.ne'.isUnit)
  let hH := hC_pd.isHermitian; let U : Matrix (Fin 3) (Fin 3) ℝ := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℝ := hH.eigenvectorUnitary.prop
  let z : Fin 3 → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.log (hH.eigenvalues i)
  have hC : rightCauchyGreen G = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ := by
    rw [show (fun i ↦ Real.exp (2 * z i)) = hH.eigenvalues from funext fun i ↦ by
      simp only [z]; rw [show 2 * ((1 / 2 : ℝ) * Real.log (hH.eigenvalues i)) =
        Real.log (hH.eigenvalues i) by ring, Real.exp_log (hC_pd.eigenvalues_pos i)]]
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.spectral_theorem
  refine ⟨U, z, hU, hC, ?_⟩; rw [greenStVenant_def, ← rightCauchyGreen_def, hC]
  have h1U : I₃ = U * 1 * Uᵀ := by rw [Matrix.mul_one, unitary_mul_tr hU]
  have hsub : U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ - 1 =
      U * (diagonal (fun i ↦ Real.exp (2 * z i)) - 1) * Uᵀ := by
    nth_rw 1 [show (1 : Matrix (Fin 3) (Fin 3) ℝ) = I₃ from rfl, h1U]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j
  by_cases hij : i = j <;> simp [hij, strainFromLog_apply]
private lemma hasDerivAt_pk2_green {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve strainBox) {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F'₀ U : Matrix (Fin 3) (Fin 3) ℝ} {z : Fin 3 → ℝ} {t : ℝ} (hF : HasDerivAt F F'₀ t)
    (hU : U ∈ unitaryGroup (Fin 3) ℝ)
    (hE_t : greenStVenant (F t) = U * diagonal (strainFromLog z) * Uᵀ) :
    let E'₀ := (1 / 2 : ℝ) • (F'₀ᵀ * F t + (F t)ᵀ * F'₀); let E'tilde := Uᵀ * E'₀ * U
    let Ds := Matrix.of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    let S₂'tilde := Matrix.of fun i j ↦ if i = j then ∑ k : Fin 3, Ds i k * E'tilde k k
      else spectralDividedDiff sBreve (strainFromLog z) i j * E'tilde i j
    HasDerivAt (fun s ↦ spectralLift sBreve (greenStVenant (F s))) (U * S₂'tilde * Uᵀ) t := by
  intro E'₀ E'tilde Ds S₂'tilde; rw [show (fun s ↦ spectralLift sBreve (greenStVenant (F s))) =
    fun s ↦ toMatCLM (spectralLiftSymm sBreve (symPartCLM (greenStVenant (F s)))) from
      funext fun s ↦ by rw [symPartCLM_of_isSymm (isSymm_greenStVenant (F s))]; simp [toMatCLM]]
  have hEt : (symPartCLM (greenStVenant (F t))).toMatrix = U * diagonal (strainFromLog z) * Uᵀ := by
    rw [symPartCLM_of_isSymm (isSymm_greenStVenant (F t)), SymmFrobenius.toMatrix_ofIsSymm, hE_t]
  have hspec := hasFDerivAt_spectralLiftSymm isOpen_Ioi (convex_Ioi _) hs_eq hs_c1 hU hEt
    (neg_half_lt_strainFromLog z)
  refine (toMatCLM.hasFDerivAt.comp_hasDerivAt t (hspec.comp_hasDerivAt t
    (symPartCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_greenStVenant hF)))).congr_deriv ?_
  have hH_mat : (symPartCLM E'₀).toMatrix = E'₀ := by
    rw [symPartCLM_of_isSymm (isSymm_greenRate F'₀ (F t)), SymmFrobenius.toMatrix_ofIsSymm]
  have hmat := toMatrix_spectralLiftDerivCLM isOpen_Ioi hs_eq (neg_half_lt_strainFromLog z)
    (diffAt_of_c1 hs_c1 z) U (symPartCLM E'₀); dsimp only at hmat; rw [hH_mat] at hmat
  change (spectralLiftDerivCLM sBreve U (strainFromLog z) (symPartCLM E'₀)).toMatrix =
    U * S₂'tilde * Uᵀ; rw [hmat]; congr 2
  have hdiag : Matrix.diag E'tilde = ∑ k : Fin 3, E'tilde k k • Pi.single k 1 := by
    ext r; simp [Matrix.diag, Pi.single_apply]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.of_apply,
      spectralDividedDiff_self, zero_mul, add_zero, S₂'tilde, ↓reduceIte, Ds]
    nth_rw 1 [hdiag]; simp [map_sum, map_smul, mul_comm]
  · simp [hij, S₂'tilde, E'tilde]
private lemma qCauchyRate_dk_split {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ unitaryGroup (Fin 3) ℝ) (z : Fin 3 → ℝ)
    (Ds E'tilde : Matrix (Fin 3) (Fin 3) ℝ) (hE' : E'tilde.IsSymm) :
    let d := strainFromLog z; let s := sBreve d; let lamSq : Fin 3 → ℝ := fun i ↦ Real.exp (2 * z i)
    let S₂'tilde := Matrix.of fun i j ↦ if i = j then ∑ k : Fin 3, Ds i k * E'tilde k k
      else spectralDividedDiff sBreve d i j * E'tilde i j
    quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal s * Uᵀ)
        (U * S₂'tilde * Uᵀ) (U * E'tilde * Uᵀ) = quadraticEla1 s Ds lamSq (fun i ↦ E'tilde i i) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, (spectralDividedDiff sBreve d i j +
        (1 / lamSq i) * s j + (1 / lamSq j) * s i) * (E'tilde i j) ^ 2 := by
  intro d s lamSq S₂'tilde
  exact quadraticCauchyRate_cauchy_eq_split (s := s) hU (fun _ ↦ Real.exp_pos _) Ds
    (spectralDividedDiff sBreve d) E'tilde hE'
private lemma greenStVenant_spec_subset {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : 0 < G.det) :
    spectrum ℝ (greenStVenant G) ⊆ Set.Ioi (-1 / 2 : ℝ) := by
  obtain ⟨U, z, hU, _, hE⟩ := green_decomp hG
  rw [hE, show spectrum ℝ (U * diagonal (strainFromLog z) * Uᵀ) =
      spectrum ℝ (diagonal (strainFromLog z)) by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩)
        (a := diagonal (strainFromLog z)), _root_.spectrum_diagonal]
  rintro x ⟨i, rfl⟩; exact neg_half_lt_strainFromLog z i
/-- Spectral-lift specialization of `cauchyElastic_satisfiesCSP_iff_isTSTSMPlusPlus`
(`Leblond.tex` `\eqref{eqCPSdef}`, L3547–3559, L3768). -/
theorem cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i}) : SatisfiesCSP (spectralLift sBreve) ↔
      IsTSTSMPlusPlus (spectralLiftSymm (logCauchyAux sBreve)) := by
  rw [satisfiesCSP_def, isTSTSMPlusPlus_spectralLiftSymm_iff
    (isPermEquivariantOn_logCauchyAux hs_eq) (contDiffOn_logCauchyAux hs_c1),
    isStronglyVectorMonotoneOn_univ_iff_posDef_symPart
      (fun z ↦ differentiableAt_logCauchyAux (diffAt_of_c1 hs_c1 z))]
  refine ⟨fun hCSP z ↦ ?_, fun hpd F t hF_diff hdet hD_ne ↦ ?_⟩
  · refine (posDef_symPart_matrixQEla1_iff (diffAt_of_c1 hs_c1 z)).mp ?_
    let Ds := Matrix.of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    rw [posDef_iff_dotProduct_mulVec]; refine ⟨isHermitian_iff_isSymm.mpr
      (isSymm_infinitesimalStrain _), fun v hv ↦ ?_⟩; simp only [star_trivial]
    rw [← dotProduct_matrixQEla1_eq_symPart, ← quadraticEla1_eq_dotProduct_matrixQEla1]
    let F₀ := diagonal (stretchFromLog z); let u : Fin 3 → ℝ := fun i ↦ v i / Real.exp (2 * z i)
    let D₀ := diagonal u; have hF₀_pos : 0 < F₀.det := by
      rw [det_diagonal, ← jacobianFromStretch_def, jacobianFromStretch_stretchFromLog]
      exact jacobianFromLog_pos z
    have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ hv (funext fun i ↦ (div_eq_zero_iff.mp
      (show u i = 0 by simpa [D₀] using congrFun (congrFun h0 i) i)).resolve_right
        (Real.exp_pos _).ne')
    obtain ⟨F, hF0, hF_deriv, hD_eq, _, _⟩ :=
      exists_curve_with_strainRate_fin3 hF₀_pos (isSymm_diagonal u)
    have hd0 : 0 < (F 0).det := hF0 ▸ hF₀_pos; have hderiv0 : deriv F 0 = D₀ * F₀ := hF_deriv.deriv
    have hE0 : greenStVenant (F 0) = I₃ * diagonal (strainFromLog z) * I₃ᵀ := by
      rw [hF0, transpose_one, Matrix.one_mul, Matrix.mul_one, greenStVenant_def]; ext i j
      by_cases hij : i = j <;> simp [F₀, hij, stretchFromLog_apply, strainFromLog_apply,
        ← Real.exp_add, two_mul]
    have hpow := det_mul_inner_zarembaJaumannRate_cauchyFromPK2_eq hF_deriv
      (hasDerivAt_pk2_green hs_eq hs_c1 hF_deriv (Submonoid.one_mem _) hE0) hd0.ne'
    have hpos_q := mul_pos hd0 (hCSP F 0 hF_deriv.differentiableAt hd0 (by rwa [hderiv0, hD_eq]))
    dsimp only at hpos_q; rw [hderiv0, hpow] at hpos_q
    have hC0 : rightCauchyGreen (F 0) = I₃ * diagonal (fun i ↦ Real.exp (2 * z i)) * I₃ᵀ := by
      rw [hF0, rightCauchyGreen_def, transpose_one, Matrix.one_mul, Matrix.mul_one]; ext i j
      by_cases hij : i = j <;> simp [F₀, hij, ← Real.exp_add, two_mul]
    have hS₂0 := spectralLift_eq_orthogonal_conj hs_eq (Submonoid.one_mem _) hE0
      (neg_half_lt_strainFromLog z)
    have hE'0 : (1 / 2 : ℝ) • ((D₀ * F₀)ᵀ * F 0 + (F 0)ᵀ * (D₀ * F₀)) = I₃ * diagonal v * I₃ᵀ := by
      rw [greenStVenantRate_eq_transpose_mul_strainRate_mul (F 0) (D₀ * F₀) hd0.ne', hD_eq, hF0,
        transpose_one, Matrix.one_mul, Matrix.mul_one, diagonal_transpose, diagonal_mul_diagonal,
        diagonal_mul_diagonal]; congr 1; ext i; simp only [u, stretchFromLog_apply]
      field_simp [(Real.exp_pos _).ne']; rw [sq, ← Real.exp_add, ← two_mul, mul_comm]
    have hsplit := qCauchyRate_dk_split (sBreve := sBreve) (Submonoid.one_mem _) z Ds (diagonal v)
      (isSymm_diagonal v); dsimp only at hpos_q hsplit; rw [hC0, hS₂0, show I₃ᵀ *
        ((1 / 2 : ℝ) • ((D₀ * F₀)ᵀ * F 0 + (F 0)ᵀ * (D₀ * F₀))) * 1 = diagonal v by
          rw [hE'0]; simp, hE'0, hsplit, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
            by rw [diagonal_apply_ne v (Finset.ne_of_mem_erase hj).symm]; ring, add_zero] at hpos_q
    simpa [diagonal_apply] using hpos_q
  · obtain ⟨U, z, hU, hC_decomp, hE_decomp⟩ := green_decomp hdet
    have hF : HasDerivAt F (deriv F t) t := hF_diff.hasDerivAt
    have hS₂_t := spectralLift_eq_orthogonal_conj hs_eq hU hE_decomp (neg_half_lt_strainFromLog z)
    have hS₂_deriv := hasDerivAt_pk2_green hs_eq hs_c1 hF hU hE_decomp
    have hpow := det_mul_inner_zarembaJaumannRate_cauchyFromPK2_eq hF hS₂_deriv hdet.ne'
    let E'₀ := (1 / 2 : ℝ) • ((deriv F t)ᵀ * F t + (F t)ᵀ * deriv F t)
    have hE'₀_ne : E'₀ ≠ 0 := fun h0 ↦ hD_ne (by
      rw [← inv_transpose_mul_greenStVenantRate_mul_inv_eq_strainRate (F t) (deriv F t) hdet.ne']
      change (F t)⁻¹ᵀ * E'₀ * (F t)⁻¹ = 0; rw [h0]; simp)
    let E'tilde := Uᵀ * E'₀ * U; have hE'tilde_symm : E'tilde.IsSymm := by
      simpa only [E'tilde, transpose_transpose] using
        (isSymm_greenRate (deriv F t) (F t)).conjOrthogonal Uᵀ
    have hconj_E' : U * E'tilde * Uᵀ = E'₀ := by
      calc U * (Uᵀ * E'₀ * U) * Uᵀ = (U * Uᵀ) * E'₀ * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = E'₀ := by rw [unitary_mul_tr hU, Matrix.one_mul, Matrix.mul_one]
    let Ds := Matrix.of fun i j ↦ fderiv ℝ sBreve (strainFromLog z) (Pi.single j 1) i
    have hsplit := qCauchyRate_dk_split (sBreve := sBreve) hU z Ds E'tilde hE'tilde_symm
    dsimp only at hpow hsplit ⊢; rw [hconj_E'] at hsplit
    suffices hq_pos : 0 < quadraticCauchyRate (rightCauchyGreen (F t))
        (spectralLift sBreve (greenStVenant (F t)))
        (U * (Matrix.of fun i j ↦ if i = j then ∑ k : Fin 3, Ds i k * E'tilde k k
          else spectralDividedDiff sBreve (strainFromLog z) i j * E'tilde i j) * Uᵀ) E'₀ by
      rw [← hpow] at hq_pos; exact pos_of_mul_pos_right hq_pos hdet.le
    rw [hC_decomp, hS₂_t, hsplit]
    have hQ1_pd := (posDef_symPart_matrixQEla1_iff (diffAt_of_c1 hs_c1 z)).mpr (hpd z)
    let v : Fin 3 → ℝ := fun i ↦ E'tilde i i
    have hsc i j (hj : j ∈ Finset.univ.erase i) := shear_coeff_pos_of_posDef_symPart hs_eq hs_c1
      hpd z (Finset.ne_of_mem_erase hj).symm
    have hshear_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (hsc i j hj).le (sq_nonneg (E'tilde i j))
    by_cases hv : v = 0
    · have hq1_0 : quadraticEla1 (sBreve (strainFromLog z)) Ds
          (fun i ↦ Real.exp (2 * z i)) v = 0 := by simp [qEla1_def, hv]
      have hexists : ∃ i : Fin 3, ∃ j ∈ Finset.univ.erase i, E'tilde i j ≠ 0 := by
        by_contra hall; refine hE'₀_ne ?_
        have hEt0 : E'tilde = 0 := Matrix.ext fun i j ↦ by
          by_cases hij : i = j
          · subst hij; simpa using congrFun hv i
          · by_contra hne; exact hall ⟨i, j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩,
              by simpa using hne⟩
        simp [← hconj_E', hEt0]
      obtain ⟨i₀, j₀, hj₀, hne_ij⟩ := hexists
      have hin := Finset.sum_pos' (fun j hj ↦ mul_nonneg (hsc i₀ j hj).le (sq_nonneg _))
        ⟨j₀, hj₀, mul_pos (hsc i₀ j₀ hj₀) (sq_pos_of_ne_zero hne_ij)⟩
      linarith [Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hsc i j hj).le (sq_nonneg _)) ⟨i₀, Finset.mem_univ i₀, hin⟩]
    · have hq1_pos : 0 < quadraticEla1 (sBreve (strainFromLog z)) Ds
          (fun i ↦ Real.exp (2 * z i)) v := by
        rw [quadraticEla1_eq_dotProduct_matrixQEla1, dotProduct_matrixQEla1_eq_symPart]
        simpa only [star_trivial] using (posDef_iff_dotProduct_mulVec.mp hQ1_pd).2 hv
      linarith
/-- Spectral-lift specialization of `cauchyElastic_satisfiesCSP_iff_logB`. -/
theorem cauchyElastic_satisfiesCSP_spectralLift_iff_logB
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i}) : SatisfiesCSP (spectralLift sBreve) ↔
      IsTSTSMPlusPlus (fun LB ↦ spectralLiftSymm (logCauchyAux sBreve) ((1 / 2 : ℝ) • LB)) :=
  (cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus hs_eq hs_c1).trans
    isTSTSMPlusPlus_iff_logB
/-- Spectral-lift specialization of `cauchyElastic_isTSTSMPlus_of_satisfiesCSP`. -/
theorem cauchyElastic_isTSTSMPlus_spectralLift_of_satisfiesCSP
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i})
    (hCSP : SatisfiesCSP (spectralLift sBreve)) :
    IsTSTSMPlus (spectralLiftSymm (logCauchyAux sBreve)) :=
  ((cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus hs_eq hs_c1).mp hCSP).isTSTSMPlus
/-- Spectral-lift specialization of `cauchyElastic_satisfiesBakerEricksen_of_satisfiesCSP`. -/
theorem cauchyElastic_satisfiesBakerEricksen_spectralLift_of_satisfiesCSP
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs_eq : IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    (hs_c1 : ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i})
    (hCSP : SatisfiesCSP (spectralLift sBreve)) :
    SatisfiesBakerEricksen (fun lam ↦ logCauchyAux sBreve (fun k ↦ Real.log (lam k))) :=
  ((cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus hs_eq hs_c1).mp
    hCSP).satisfiesBakerEricksen (isPermEquivariantOn_logCauchyAux hs_eq)
/-- **Main Cauchy-Elastic Equivalence (`Leblond.tex` `\eqref{eqCPSdef}`, Sec 3, L3547–3559,
L3768)**: for any `SO(3)`-equivariant $C^1$ second Piola–Kirchhoff stress response `S₂` on
`E > (-1/2) I` (which in dimension `3` is automatically symmetric-valued on symmetric arguments by
`eq_spectralLift_of_isSpecialOrthogonalEquivariantOn`), `SatisfiesCSP S₂` holds iff the induced
logarithmic Cauchy stress `Σ̃ (logCauchyAux (eigDiag S₂))` satisfies `TSTS-M⁺⁺`. -/
theorem cauchyElastic_satisfiesCSP_iff_isTSTSMPlusPlus
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (-1 / 2 : ℝ)))
    (hS₂_c1 : ContDiffOn ℝ 1 (fun E : SymmFrobenius (Fin 3) ↦ S₂ E.toMatrix)
      (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)))) :
    SatisfiesCSP S₂ ↔
      IsTSTSMPlusPlus (spectralLiftSymm (logCauchyAux (eigDiag S₂))) := by
  have hs_eq : IsPermEquivariantOn (eigDiag S₂) (Set.Ioi (-1 / 2 : ℝ)) :=
    isPermEquivariantOn_eigDiag_of_specialOrthogonal hS₂_iso
  have hs_c1 : ContDiffOn ℝ 1 (eigDiag S₂) {x | ∀ i, -1 / 2 < x i} :=
    contDiffOn_pi.mpr fun i ↦ (diagEntryCLM i).contDiff.comp_contDiffOn
      (hS₂_c1.comp diagSymmCLM.contDiff.contDiffOn fun _ he ↦ diagSymmCLM_mem he)
  have hS₂_on {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : 0 < G.det) :
      S₂ (greenStVenant G) = spectralLift (eigDiag S₂) (greenStVenant G) :=
    eq_spectralLift_of_isSpecialOrthogonalEquivariantOn
      (by decide : 3 ≤ Fintype.card (Fin 3)) hS₂_iso
      (isSymm_greenStVenant G) (greenStVenant_spec_subset hG)
  have hCSP_iff : SatisfiesCSP S₂ ↔ SatisfiesCSP (spectralLift (eigDiag S₂)) := by
    rw [satisfiesCSP_def, satisfiesCSP_def]
    refine forall_congr' fun F ↦ forall_congr' fun t ↦ forall_congr' fun hF ↦
      forall_congr' fun hdet ↦ forall_congr' fun _ ↦ ?_
    have hev : (fun s ↦ cauchyFromPK2 (F s) (S₂ (greenStVenant (F s)))) =ᶠ[𝓝 t]
        fun s ↦ cauchyFromPK2 (F s) (spectralLift (eigDiag S₂) (greenStVenant (F s))) :=
      ((continuous_id.matrix_det.continuousAt.comp hF.continuousAt).eventually
        (isOpen_Ioi.mem_nhds hdet)).mono fun s hs ↦
          congrArg (cauchyFromPK2 (F s)) (hS₂_on hs)
    have hderiv : deriv (fun s ↦ cauchyFromPK2 (F s) (S₂ (greenStVenant (F s)))) t =
        deriv (fun s ↦ cauchyFromPK2 (F s)
          (spectralLift (eigDiag S₂) (greenStVenant (F s)))) t := hev.deriv_eq
    dsimp only
    rw [hS₂_on hdet, hderiv]
  exact hCSP_iff.trans (cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus hs_eq hs_c1)
/-- **Equation `\eqref{eqCPSdef}` in `log B` form** (`log B = 2 log V`) for general
`SO(3)`-equivariant $C^1$ PK2 stress `S₂`. -/
theorem cauchyElastic_satisfiesCSP_iff_logB
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (-1 / 2 : ℝ)))
    (hS₂_c1 : ContDiffOn ℝ 1 (fun E : SymmFrobenius (Fin 3) ↦ S₂ E.toMatrix)
      (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)))) :
    SatisfiesCSP S₂ ↔
      IsTSTSMPlusPlus
        (fun LB ↦ spectralLiftSymm (logCauchyAux (eigDiag S₂)) ((1 / 2 : ℝ) • LB)) :=
  (cauchyElastic_satisfiesCSP_iff_isTSTSMPlusPlus hS₂_iso hS₂_c1).trans isTSTSMPlusPlus_iff_logB
/-- **Equation `\eqref{eq5}`**: `CSP` implies `TSTS-M⁺` for general `SO(3)`-equivariant $C^1$
`S₂`. -/
theorem cauchyElastic_isTSTSMPlus_of_satisfiesCSP
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (-1 / 2 : ℝ)))
    (hS₂_c1 : ContDiffOn ℝ 1 (fun E : SymmFrobenius (Fin 3) ↦ S₂ E.toMatrix)
      (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))))
    (hCSP : SatisfiesCSP S₂) :
    IsTSTSMPlus (spectralLiftSymm (logCauchyAux (eigDiag S₂))) :=
  ((cauchyElastic_satisfiesCSP_iff_isTSTSMPlusPlus hS₂_iso hS₂_c1).mp hCSP).isTSTSMPlus
/-- `CSP` implies the Baker–Ericksen inequalities `BE⁺` for general `SO(3)`-equivariant $C^1$
`S₂`. -/
theorem cauchyElastic_satisfiesBakerEricksen_of_satisfiesCSP
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (-1 / 2 : ℝ)))
    (hS₂_c1 : ContDiffOn ℝ 1 (fun E : SymmFrobenius (Fin 3) ↦ S₂ E.toMatrix)
      (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))))
    (hCSP : SatisfiesCSP S₂) :
    SatisfiesBakerEricksen (fun lam ↦ logCauchyAux (eigDiag S₂) (fun k ↦ Real.log (lam k))) :=
  ((cauchyElastic_satisfiesCSP_iff_isTSTSMPlusPlus hS₂_iso hS₂_c1).mp
    hCSP).satisfiesBakerEricksen (isPermEquivariantOn_logCauchyAux
      (isPermEquivariantOn_eigDiag_of_specialOrthogonal hS₂_iso))
private lemma conj_perm_diag (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    (σ.permMatrix ℝ) * diagonal v * (σ.permMatrix ℝ)ᵀ = diagonal (v ∘ ⇑σ) := by
  ext a b; simp only [Matrix.mul_apply, transpose_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    diagonal_apply, (Equiv.injective σ).eq_iff, Function.comp_apply]
  by_cases hab : a = b <;> simp [hab]
/-- **Leblond's Hyperelastic Theorem (`Leblond.tex` `\eqref{eq4.1}`, `\eqref{eqmarco01}`)**. -/
theorem hyperelastic_satisfiesCSP_iff_isTSTSMPlusPlus {W : SymmFrobenius (Fin 3) → ℝ}
    (hW_inv : ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)),
        W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ) (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_c2 : ContDiffOn ℝ 2 W (spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)))) :
    SatisfiesCSP (fun E ↦ if hE : E.IsSymm then (gradient W (SymmFrobenius.ofIsSymm E hE)).toMatrix
        else 0) ↔ IsTSTSMPlusPlus (spectralLiftSymm
          (logCauchyAux (fun e i ↦ fderiv ℝ (energyOfStrainEigenvalues W) e (Pi.single i 1)))) := by
  let S := Set.Ioi (-1 / 2 : ℝ); let sBreve (e : Fin 3 → ℝ) (i : Fin 3) :=
    fderiv ℝ (energyOfStrainEigenvalues W) e (Pi.single i 1)
  let S₂_W (E : Matrix (Fin 3) (Fin 3) ℝ) :=
    if hE : E.IsSymm then (gradient W (SymmFrobenius.ofIsSymm E hE)).toMatrix else 0
  change SatisfiesCSP S₂_W ↔ IsTSTSMPlusPlus (spectralLiftSymm (logCauchyAux sBreve))
  have hW_diff A (hA : A ∈ spectralDomain (Fin 3) S) : DifferentiableAt ℝ W A :=
    (hW_c2.contDiffAt ((isOpen_spectralDomain isOpen_Ioi).mem_nhds hA)).differentiableAt (by simp)
  have hw_c2 : ContDiffOn ℝ 2 (energyOfStrainEigenvalues W) strainBox :=
    hW_c2.comp diagSymmCLM.contDiff.contDiffOn fun _ he ↦ diagSymmCLM_mem he
  have hs_eq : IsPermEquivariantOn sBreve S := fun σ d hd ↦ by
    have hQ_orth : σ.permMatrix ℝ ∈ orthogonalGroup (Fin 3) ℝ := by rw [mem_orthogonalGroup_iff,
      transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
    have h1 := pk2Stress_eq_spectralLift_partial isOpen_Ioi hW_inv hW_diff
      (isSymm_diagonal (d ∘ ⇑σ)) (Submonoid.one_mem _) (fun i ↦ hd (σ i))
      (by simp : diagonal (d ∘ ⇑σ) = 1 * diagonal (d ∘ ⇑σ) * 1ᵀ)
    have h2 := pk2Stress_eq_spectralLift_partial isOpen_Ioi hW_inv hW_diff
      (isSymm_diagonal (d ∘ ⇑σ)) hQ_orth hd (conj_perm_diag σ d).symm
    rw [← sum_rankOneOuter_eigenvectors_eq] at h1 h2; simp only [transpose_one, Matrix.one_mul,
      Matrix.mul_one] at h1; have hdiag := (h1.symm.trans h2).trans (conj_perm_diag σ (sBreve d))
    ext i; simpa [sBreve, Function.comp_def] using congrFun (congrFun hdiag i) i
  rw [← cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus hs_eq
    (contDiffOn_grad_c2 hw_c2)]
  have hS₂_on G (hG : 0 < G.det) :
      S₂_W (greenStVenant G) = spectralLift sBreve (greenStVenant G) := by
    obtain ⟨U, z, hU, _, hE⟩ := green_decomp hG; have hEs := isSymm_greenStVenant G
    simp only [S₂_W, hEs, ↓reduceDIte]; rw [pk2Stress_eq_spectralLift_partial isOpen_Ioi hW_inv
      hW_diff hEs hU (neg_half_lt_strainFromLog z) hE, ← sum_rankOneOuter_eigenvectors_eq,
      ← spectralLift_eq_orthogonal_conj hs_eq hU hE (neg_half_lt_strainFromLog z)]
  rw [satisfiesCSP_def, satisfiesCSP_def]; refine forall_congr' fun F ↦ forall_congr' fun t ↦
    forall_congr' fun hF ↦ forall_congr' fun hdet ↦ forall_congr' fun _ ↦ ?_
  have hev_σ : (fun s ↦ cauchyFromPK2 (F s) (S₂_W (greenStVenant (F s)))) =ᶠ[𝓝 t]
      fun s ↦ cauchyFromPK2 (F s) (spectralLift sBreve (greenStVenant (F s))) :=
    ((continuous_id.matrix_det.continuousAt.comp hF.continuousAt).eventually
      (isOpen_Ioi.mem_nhds hdet)).mono fun s hs ↦ congrArg (cauchyFromPK2 (F s)) (hS₂_on (F s) hs)
  have hderiv : deriv (fun s ↦ cauchyFromPK2 (F s) (S₂_W (greenStVenant (F s)))) t =
      deriv (fun s ↦ cauchyFromPK2 (F s) (spectralLift sBreve (greenStVenant (F s)))) t :=
    hev_σ.deriv_eq; dsimp only; rw [hS₂_on (F t) hdet, hderiv]
private noncomputable def nhLog (e : Fin 3 → ℝ) (k : Fin 3) : ℝ := 2⁻¹ * Real.log (1 + 2 * e k)
private noncomputable def nhSBreve (e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.exp ((∑ k, nhLog e k) - 2 * nhLog e i) * nhLog e i
/-- **Genuine Non-Hyperelastic Isotropic Cauchy-Elastic Witness (`Leblond.tex` L2331–2358)**. -/
theorem exists_nonHyperelastic_cauchyElastic_satisfiesCSP :
    ∃ sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ), IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)) ∧
      ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i} ∧ SatisfiesCSP (spectralLift sBreve) ∧
      ¬ ∃ wBreve : (Fin 3 → ℝ) → ℝ, (∀ e, (∀ i, -1 / 2 < e i) → DifferentiableAt ℝ wBreve e) ∧
        ∀ e, (∀ i, -1 / 2 < e i) → ∀ i, sBreve e i = fderiv ℝ wBreve e (Pi.single i 1) := by
  have hs_eq : IsPermEquivariantOn nhSBreve (Set.Ioi (-1 / 2 : ℝ)) := fun σ e _ ↦ by ext i; simp
    only [nhSBreve, show nhLog (e ∘ ⇑σ) = nhLog e ∘ ⇑σ from rfl, Function.comp_apply,
      Equiv.sum_comp σ (nhLog e)]
  have hlog_c1 : ContDiffOn ℝ 1 nhLog strainBox := contDiffOn_pi.mpr fun k e he ↦
    (contDiffAt_const.mul ((Real.contDiffAt_log.mpr (by simp [coordCLM]; linarith [he k])).comp e
      (contDiff_const.add (contDiff_const.mul (coordCLM k).contDiff)).contDiffAt)).contDiffWithinAt
  have hs_c1 : ContDiffOn ℝ 1 nhSBreve strainBox := contDiffOn_pi.mpr fun i ↦
    (Real.contDiff_exp.comp_contDiffOn ((ContDiffOn.sum fun k _ ↦ contDiffOn_pi.mp hlog_c1 k).sub
      (contDiffOn_const.mul (contDiffOn_pi.mp hlog_c1 i)))).mul (contDiffOn_pi.mp hlog_c1 i)
  have hinv (z : Fin 3 → ℝ) : nhLog (strainFromLog z) = z := funext fun k ↦ by
    simp only [nhLog, strainFromLog_apply]; rw [show 1 + 2 * ((1 / 2 : ℝ) *
      (Real.exp (2 * z k) - 1)) = Real.exp (2 * z k) by ring, Real.log_exp]; ring
  refine ⟨nhSBreve, hs_eq, hs_c1, ?_, ?_⟩
  · let idCLM := ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
    rw [cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus hs_eq hs_c1,
      show logCauchyAux nhSBreve = ⇑idCLM by
        ext z i; simp only [idCLM, logCauchyAux_apply, nhSBreve, hinv z,
          ContinuousLinearMap.coe_id', id_eq, ← mul_assoc, ← Real.exp_add]; rw [show
          (2 * z i - ∑ k, z k) + ((∑ k, z k) - 2 * z i) = 0 by ring, Real.exp_zero, one_mul],
      isTSTSMPlusPlus_spectralLiftSymm_iff (fun _ _ _ ↦ rfl) idCLM.contDiff.contDiffOn,
      isStronglyVectorMonotoneOn_iff]
    refine ⟨fun z _ ↦ idCLM.differentiableAt, fun z _ v hv ↦ ?_⟩; rw [idCLM.fderiv]
    obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv; exact Finset.sum_pos'
      (fun i _ ↦ mul_self_nonneg (v i)) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hvk⟩
  · rintro ⟨wBreve, hw_diff, hw_grad⟩
    let B : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) := ∑ i, (coordCLM i).smulRight (coordCLM i)
    let tauCLM : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ) := (Real.exp ∘ ⇑sumCLM) • ⇑B
    have hwhat (z : Fin 3 → ℝ) : HasFDerivAt (logEnergyAux wBreve) (tauCLM z) z :=
      (differentiableAt_logEnergyAux (hw_diff _ (neg_half_lt_strainFromLog z))).hasFDerivAt
        |>.congr_fderiv (by
          ext v; nth_rw 1 [show v = ∑ i, v i • Pi.single i 1 by ext k; simp [Pi.single_apply]]
          have htau : tauCLM z v = Real.exp (sumCLM z) * ∑ i, z i * v i := by
            simp [tauCLM, B, coordCLM]
          rw [htau, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]; have h1 :=
            (fderiv_logEnergyAux_single (hw_diff _ (neg_half_lt_strainFromLog z)) i).1
          dsimp only at h1; rw [h1, ← hw_grad _ (neg_half_lt_strainFromLog z) i]
          have hsz : ∑ k, z k = sumCLM z := by simp [sumCLM, coordCLM]
          simp only [nhSBreve, hinv z, hsz, ← mul_assoc, ← Real.exp_add]
          rw [show 2 * z i + (sumCLM z - 2 * z i) = sumCLM z by ring]; ring)
    have hc2 : ContDiff ℝ 2 (logEnergyAux wBreve) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
      refine ⟨fun z ↦ (hwhat z).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (logEnergyAux wBreve) = tauCLM from funext fun z ↦ (hwhat z).fderiv]
      exact (Real.contDiff_exp.comp sumCLM.contDiff).smul B.contDiff
    let z₀ : Fin 3 → ℝ := ![0, 1, -1]
    have hsymm01 : fderiv ℝ tauCLM z₀ (Pi.single 1 1) (Pi.single 0 1) =
        fderiv ℝ tauCLM z₀ (Pi.single 0 1) (Pi.single 1 1) := by
      simpa only [show fderiv ℝ (logEnergyAux wBreve) = tauCLM from funext fun z ↦ (hwhat z).fderiv]
        using ((hc2.contDiffAt (x := z₀)).isSymmSndFDerivAt (by simp)).eq
          (Pi.single 1 1) (Pi.single 0 1)
    rw [show tauCLM = (Real.exp ∘ ⇑sumCLM) • ⇑B from rfl, (((Real.hasDerivAt_exp
      (sumCLM z₀)).comp_hasFDerivAt z₀ sumCLM.hasFDerivAt).smul B.hasFDerivAt).fderiv] at hsymm01
    simp [B, sumCLM, coordCLM, z₀, Fin.sum_univ_three] at hsymm01
/-- **Tensor-potential non-hyperelasticity (`Leblond.tex` L2331–2358)**: the Cauchy-elastic
witness `S₂ = spectralLift sBreve` satisfying `CSP` derives from no differentiable strain energy
`W : SymmFrobenius (Fin 3) → ℝ` on `E > (-1/2) I`, even on deformations `0 < F.det`. -/
theorem exists_nonHyperelastic_tensor_cauchyElastic_satisfiesCSP :
    ∃ sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ), IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)) ∧
      ContDiffOn ℝ 1 sBreve {x | ∀ i, -1 / 2 < x i} ∧ SatisfiesCSP (spectralLift sBreve) ∧
      ¬ ∃ W : SymmFrobenius (Fin 3) → ℝ,
        (∀ E ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)), DifferentiableAt ℝ W E) ∧
        ∀ F : Matrix (Fin 3) (Fin 3) ℝ, 0 < F.det →
          (gradient W (SymmFrobenius.ofIsSymm (greenStVenant F)
            (isSymm_greenStVenant F))).toMatrix = spectralLift sBreve (greenStVenant F) := by
  obtain ⟨sBreve, hs_eq, hs_c1, hCSP, hno⟩ := exists_nonHyperelastic_cauchyElastic_satisfiesCSP
  refine ⟨sBreve, hs_eq, hs_c1, hCSP, ?_⟩
  rintro ⟨W, hW_diff, hW_grad⟩; apply hno; refine ⟨energyOfStrainEigenvalues W, ?_, ?_⟩
  · exact fun e he ↦ (hW_diff (diagSymmCLM e) (diagSymmCLM_mem he)).comp e
      diagSymmCLM.differentiableAt
  · intro e he i
    let F : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun k ↦ Real.sqrt (1 + 2 * e k)
    have hF : 0 < F.det := by
      rw [det_diagonal]; exact Finset.prod_pos fun k _ ↦ Real.sqrt_pos.mpr (by linarith [he k])
    have hEF : greenStVenant F = diagonal e := by
      rw [greenStVenant_def]; ext a b; by_cases hab : a = b
      · subst hab; simp [F, Real.mul_self_sqrt (by linarith [he a] : 0 ≤ 1 + 2 * e a)]
      · simp [F, hab]
    have hSymE : SymmFrobenius.ofIsSymm (greenStVenant F) (isSymm_greenStVenant F) =
        diagSymmCLM e := SymmFrobenius.toMatrix_injective (by simp [diagSymmCLM, hEF])
    have hsingle : diagSymmCLM (Pi.single i 1) = SymmFrobenius.symmSingle i i :=
      SymmFrobenius.toMatrix_injective (by
        ext a b; fin_cases a <;> fin_cases b <;> fin_cases i <;>
          simp [diagSymmCLM, SymmFrobenius.toMatrix_symmSingle_self])
    have hfd := ((hW_diff _ (diagSymmCLM_mem he)).hasFDerivAt.comp e diagSymmCLM.hasFDerivAt).fderiv
    change sBreve e i = fderiv ℝ (W ∘ ⇑diagSymmCLM) e (Pi.single i 1)
    rw [hfd, ContinuousLinearMap.comp_apply, hsingle, ← inner_gradient_left,
      SymmFrobenius.inner_symmSingle_self_right, ← hSymE, hW_grad F hF, hEF,
      spectralLift_diagonal hs_eq he, diagonal_apply_eq]
end Papers.arxiv_2409_01811
