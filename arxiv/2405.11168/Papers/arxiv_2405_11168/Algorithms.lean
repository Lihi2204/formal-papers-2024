module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11168.Collapse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applied-Stress Iteration, Displacement-Based Algorithm, and Convergence Criterion

Sections 2.5 and 2.6 of Finel (`arXiv:2405.11168`, up to `\eqref{eq:tolerance}`):

1. **Spatial average and grand elastic energy (`eq:Grand_Elast_energy`, `eq:equi_epsilon_bar`)**:
   `avgField`, `grandEnergy`, directional derivative with respect to `epsBar`, stationarity
   characterizations for unconstrained and symmetric strain variations, and stress-iteration
   reformulations.
2. **Voigt symmetric compliance inverse and applied-stress step**:
   `applySymmInv`, positive definiteness of `voigtMatrixOfTensor` via
   `hookeStoredEnergy_eq_voigt_quad`, exact left/right inversion on symmetric matrices,
   `appliedStressEpsStep_of_fluct`, `appliedStressEpsStep`, and `appliedStressEpsStep_fixed_iff`.
3. **Displacement-based iterative algorithm (`alg:dep`) and reality preservation**:
   `depFluctStrainT1Hat`, `depFluctStrainT2Hat`, `IsRealDispFourier`, real-space recovery under
   `scIFT`, inversion symmetry of `tetInvGreen` and `tetGreen`, `depUpdateFourier`, `DepState`,
   `depSchemeStep_fixedEps`, `depSchemeStep_appliedStress`, and fixed-point equivalences.
4. **$L_2$ residual norm, Parseval identities, and convergence tolerance (`eq:L2-norm`,
   `eq:tolerance`)**:
   `residualL2Norm`, `convergenceTolerance`, Fourier force and stress Parseval identities,
   zero-residual equilibrium characterization, and Frobenius norm entrywise formula.

## Main declarations

* `avgField`, `grandEnergy`, `totalEnergy_hasDerivAt_epsBar`, `grandEnergy_hasDerivAt_epsBar`,
  `grandEnergy_stationary_epsBar_iff`, `grandEnergy_stationary_symm_epsBar_iff`,
  `avgField_finalStress_eq`, `avgField_finalStress_eq_sigmaA_iff`,
  `avgField_finalStress_eq_sigmaA_iff_ref`.
* `applySymmInv`, `posDef_voigtMatrixOfTensor`, `applyMatrix_applySymmInv`,
  `applySymmInv_applyMatrix`, `appliedStressEpsStep_of_fluct`, `appliedStressEpsStep`,
  `appliedStressEpsStep_fixed_iff`.
* `depFluctStrainT1Hat`, `depFluctStrainT2Hat`, `IsRealDispFourier`, `depUpdateFourier`,
  `DepState`, `depSchemeStep_fixedEps`, `depSchemeStep_appliedStress`,
  `depUpdateFourier_preserves_isRealDispFourier`, `depUpdateFourier_dispDFT_eq`,
  `depUpdateFourier_dispDFT_eq_pol`, `depUpdateFourier_fixed_iff`,
  `depSchemeStep_appliedStress_fixed_iff`, `depSchemeStep_appliedStress_preserves`.
* `residualL2Norm`, `convergenceTolerance`, `residualL2Norm_eq_fourier_force`,
  `residualL2Norm_eq_fourier_stress`, `residualL2Norm_eq_zero_iff`,
  `frobenius_norm_matrix_eq_sqrt_sum_sq`, `convergenceTolerance_eq_zero_iff`.

## Source correspondence

* `main.tex` (`arXiv:2405.11168`):
  - Section 2.5 (lines 904–938), `\eqref{eq:Grand_Elast_energy}`–`\eqref{eq:equi_epsilon_bar}`.
  - Section 2.6 (lines 942–1028), Algorithm `\ref{alg:dep}`, `\eqref{eq:L2-norm}`,
    `\eqref{eq:tolerance}`.
-/

public section
namespace Papers.arxiv_2405_11168
open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Spatial Average and Grand Elastic Energy -/

section SpatialAverageAndGrandEnergy

/-- Spatial average $\langle f \rangle = \frac{1}{N} \sum_{\underline{r}} f(\underline{r})$ over
the periodic cell `Cell N`. -/
noncomputable def avgField {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (f : Cell N → E) : E := (cellCard N : ℝ)⁻¹ • ∑ r : Cell N, f r
theorem avgField_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (f : Cell N → E) : avgField f = (cellCard N : ℝ)⁻¹ • ∑ r : Cell N, f r := by rfl
@[simp, grind =] theorem avgField_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (f : Cell N → E) :
    avgField f = (cellCard N : ℝ)⁻¹ • ∑ r : Cell N, f r := by rfl
theorem avgField_zero {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] : avgField (N := N) (0 : Cell N → E) = 0 := by simp [avgField_apply]
theorem avgField_add {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (f g : Cell N → E) : avgField (f + g) = avgField f + avgField g := by
  simp [avgField_apply, Finset.sum_add_distrib, smul_add]
theorem avgField_sub {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (f g : Cell N → E) : avgField (f - g) = avgField f - avgField g := by
  simp [avgField_apply, Finset.sum_sub_distrib, smul_sub]
theorem avgField_smul {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (c : ℝ) (f : Cell N → E) : avgField (c • f) = c • avgField f := by
  simp only [avgField_apply, Pi.smul_apply, ← Finset.smul_sum, smul_comm _ c]
theorem avgField_const {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (c : E) : avgField (fun _ : Cell N ↦ c) = c := by
  have hcard : (cellCard N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cellCard_ne_zero N)
  rw [avgField_apply, Finset.sum_const, Finset.card_univ, fintype_card_cell N,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
theorem avgField_finalFluctStrain {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (u : Cell N → Fin 3 → ℝ) : avgField (finalFluctStrain u) = 0 := by
  rw [avgField_apply, sum_finalFluctStrain_eq_zero, smul_zero]
theorem avgField_finalStrain {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ) :
    avgField (finalStrain epsBar u) = epsBar := by
  rw [show finalStrain epsBar u = (fun _ ↦ epsBar) + finalFluctStrain u from
      funext fun r ↦ finalStrain_eq_add_finalFluctStrain epsBar u r,
    avgField_add, avgField_const, avgField_finalFluctStrain, add_zero]
theorem avgField_applyMatrix {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    avgField (fun r ↦ Elasticity.applyMatrix (lam r) A) =
      Elasticity.applyMatrix (avgField lam) A := by
  rw [avgField_apply, avgField_apply, Elasticity.applyMatrix_smul_left,
    Elasticity.applyMatrix_sum_left]

section GrandEnergy
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) (d : ℝ)
  (epsBar sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ)

/-- Grand elastic energy $E - N d^3 \sigma^a : \bar\epsilon$ under applied macro-stress
$\sigma^a$ (`eq:Grand_Elast_energy`). -/
noncomputable def grandEnergy : ℝ :=
  totalEnergy hN d epsBar lam eps0 u - (cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, epsBar⟫_ℝ
theorem grandEnergy_def : grandEnergy hN d epsBar sigmaA lam eps0 u =
    totalEnergy hN d epsBar lam eps0 u - (cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, epsBar⟫_ℝ := by rfl
@[simp, grind =] theorem grandEnergy_apply : grandEnergy hN d epsBar sigmaA lam eps0 u =
    totalEnergy hN d epsBar lam eps0 u - (cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, epsBar⟫_ℝ := by rfl

private lemma sum_strainSubgrid_split (fA fB : Cell N → ℝ) :
    (∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN .A), fA r) +
      (∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN .B), fB r) =
      ∑ r : Cell N, if inStrainSubgrid N hN .A r then fA r else fB r := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : inStrainSubgrid N hN .A r
  · have hnb : ¬ inStrainSubgrid N hN .B r := (not_inStrainSubgrid_B_iff N hN r).mpr hr
    simp only [hr, hnb, ↓reduceIte, add_zero]
  · have hb : inStrainSubgrid N hN .B r := (not_inStrainSubgrid_A_iff N hN r).mp hr
    simp only [hr, hb, ↓reduceIte, zero_add]

private lemma subgridEnergy_hasDerivAt_epsBar (hlam : ∀ r, Elasticity.HasMajorSymm (lam r))
    (k : DispSubgrid) (dEps : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ subgridEnergy hN d (epsBar + s • dEps) lam eps0 k u)
      (d ^ 3 * ∑ K : StrainSubgrid, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
        ⟪stressField lam eps0 (totalStrain epsBar K k u) r, dEps⟫_ℝ) 0 := by
  rw [show (fun s : ℝ ↦ subgridEnergy hN d (epsBar + s • dEps) lam eps0 k u) = fun s : ℝ ↦
      d ^ 3 * ∑ K : StrainSubgrid, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
        Elasticity.hookeStoredEnergy (lam r) ((totalStrain epsBar K k u r - eps0 r) + s • dEps)
      from funext fun s ↦ by
        simp only [subgridEnergy_apply, totalStrain_apply]
        congr 1; refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; abel]
  exact (HasDerivAt.fun_sum fun K _ ↦ HasDerivAt.fun_sum fun r _ ↦ by
    simpa only [stressField_apply] using Elasticity.hasDerivAt_hookeStoredEnergy (hlam r)
      (totalStrain epsBar K k u r - eps0 r) dEps).const_mul (d ^ 3)

/-- Directional derivative of `totalEnergy` with respect to the average strain `epsBar` along
`dEps`. -/
theorem totalEnergy_hasDerivAt_epsBar (hlam : ∀ r, Elasticity.HasMajorSymm (lam r))
    (dEps : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ totalEnergy hN d (epsBar + s • dEps) lam eps0 u)
      ((cellCard N : ℝ) * d ^ 3 * ⟪avgField (finalStress epsBar lam eps0 u), dEps⟫_ℝ) 0 := by
  have hcard : (cellCard N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cellCard_ne_zero N)
  have hd := ((subgridEnergy_hasDerivAt_epsBar hN d epsBar lam eps0 u hlam .one dEps).add
    (subgridEnergy_hasDerivAt_epsBar hN d epsBar lam eps0 u hlam .two dEps)).const_mul (1 / 2 : ℝ)
  have hsum_pair :
      (∑ K : StrainSubgrid, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
          ⟪stressField lam eps0 (totalStrain epsBar K .one u) r, dEps⟫_ℝ) +
        (∑ K : StrainSubgrid, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
          ⟪stressField lam eps0 (totalStrain epsBar K .two u) r, dEps⟫_ℝ) =
        ∑ r : Cell N, (⟪stressT1 epsBar lam eps0 u r, dEps⟫_ℝ +
          ⟪stressT2 epsBar lam eps0 u r, dEps⟫_ℝ) := by
    rw [show (Finset.univ : Finset StrainSubgrid) = {.A, .B} from rfl,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      show ∀ a b c d' : ℝ, (a + b) + (c + d') = (a + d') + (c + b) from fun _ _ _ _ ↦ by ring,
      sum_strainSubgrid_split, sum_strainSubgrid_split, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [stressT1_eq_subgrid epsBar lam eps0 hN u r, stressT2_eq_subgrid epsBar lam eps0 hN u r]
    split_ifs <;> rfl
  have hcollapse : (1 / 2 : ℝ) * (d ^ 3 * ∑ K, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
          ⟪stressField lam eps0 (totalStrain epsBar K .one u) r, dEps⟫_ℝ +
        d ^ 3 * ∑ K, ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
          ⟪stressField lam eps0 (totalStrain epsBar K .two u) r, dEps⟫_ℝ) =
        (cellCard N : ℝ) * d ^ 3 * ⟪avgField (finalStress epsBar lam eps0 u), dEps⟫_ℝ := by
    rw [← mul_add, mul_left_comm (1 / 2 : ℝ), hsum_pair, Finset.mul_sum, Finset.mul_sum,
      avgField_apply, frobenius_inner_smul_left, RCLike.conj_to_real, sum_inner,
      show (cellCard N : ℝ) * d ^ 3 * ((cellCard N : ℝ)⁻¹ *
        ∑ r : Cell N, ⟪finalStress epsBar lam eps0 u r, dEps⟫_ℝ) =
        d ^ 3 * ∑ r : Cell N, ⟪finalStress epsBar lam eps0 u r, dEps⟫_ℝ by
        rw [mul_assoc, mul_left_comm (d ^ 3), ← mul_assoc _ (cellCard N : ℝ)⁻¹,
          mul_inv_cancel₀ hcard, one_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [finalStress_apply, frobenius_inner_smul_left, RCLike.conj_to_real, inner_add_left]
  rw [hcollapse] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only [Pi.add_apply]; rw [totalEnergy_apply])

/-- Directional derivative of `grandEnergy` with respect to the average strain `epsBar` along
`dEps` (`eq:Grand_Elast_energy`, `eq:equi_epsilon_bar`). -/
theorem grandEnergy_hasDerivAt_epsBar (hlam : ∀ r, Elasticity.HasMajorSymm (lam r))
    (dEps : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ grandEnergy hN d (epsBar + s • dEps) sigmaA lam eps0 u)
      ((cellCard N : ℝ) * d ^ 3 * ⟪avgField (finalStress epsBar lam eps0 u) - sigmaA, dEps⟫_ℝ)
      0 := by
  have hlin (s : ℝ) : (cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, epsBar + s • dEps⟫_ℝ =
      (cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, epsBar⟫_ℝ +
        s * ((cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, dEps⟫_ℝ) := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_left_comm (sigmaA _ _),
      ← Finset.mul_sum]; ring
  have hlin_deriv :
      HasDerivAt (fun s : ℝ ↦ (cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, epsBar + s • dEps⟫_ℝ)
        ((cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, dEps⟫_ℝ) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) ((cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, epsBar⟫_ℝ)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const ((cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, dEps⟫_ℝ))
    rw [zero_add, one_mul] at h0
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Pi.add_apply, id_eq]; rw [hlin s])
  have hd := (totalEnergy_hasDerivAt_epsBar hN d epsBar lam eps0 u hlam dEps).sub hlin_deriv
  rw [show (cellCard N : ℝ) * d ^ 3 * ⟪avgField (finalStress epsBar lam eps0 u), dEps⟫_ℝ -
      (cellCard N : ℝ) * d ^ 3 * ⟪sigmaA, dEps⟫_ℝ =
      (cellCard N : ℝ) * d ^ 3 * ⟪avgField (finalStress epsBar lam eps0 u) - sigmaA, dEps⟫_ℝ by
    rw [inner_sub_left, mul_sub]] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only [Pi.sub_apply]; rw [grandEnergy_apply])

/-- Stationarity of `grandEnergy` with respect to arbitrary average-strain variations equals
macroscopic stress equilibrium `avgField (finalStress ...) = sigmaA` (`eq:equi_epsilon_bar`). -/
theorem grandEnergy_stationary_epsBar_iff (hd : d ≠ 0)
    (hlam : ∀ r, Elasticity.HasMajorSymm (lam r)) :
    (∀ dEps : Matrix (Fin 3) (Fin 3) ℝ,
        HasDerivAt (fun s : ℝ ↦ grandEnergy hN d (epsBar + s • dEps) sigmaA lam eps0 u) 0 0) ↔
      avgField (finalStress epsBar lam eps0 u) = sigmaA := by
  have hcoef : (cellCard N : ℝ) * d ^ 3 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (cellCard_ne_zero N)) (pow_ne_zero 3 hd)
  refine ⟨fun hstat ↦ ?_, fun heq dEps ↦ ?_⟩
  · let diff := avgField (finalStress epsBar lam eps0 u) - sigmaA
    have hL := (grandEnergy_hasDerivAt_epsBar hN d epsBar sigmaA lam eps0 u hlam diff).unique
      (hstat diff)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left hcoef))
  · simpa only [heq, sub_self, inner_zero_left, mul_zero] using
      grandEnergy_hasDerivAt_epsBar hN d epsBar sigmaA lam eps0 u hlam dEps

private lemma isSymm_avgField {E : Cell N → Matrix (Fin 3) (Fin 3) ℝ}
    (hE : ∀ r, (E r).IsSymm) : (avgField E).IsSymm := by
  rw [avgField_apply]; refine Matrix.IsSymm.smul ?_ _
  ext i j; simp only [Matrix.transpose_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ (hE r).apply i j

/-- Stationarity of `grandEnergy` with respect to symmetric average-strain variations equals
macroscopic stress equilibrium `avgField (finalStress ...) = sigmaA` (`eq:equi_epsilon_bar`). -/
theorem grandEnergy_stationary_symm_epsBar_iff (hd : d ≠ 0)
    (hlam : ∀ r, Elasticity.IsHookeTensor (lam r)) (hsigmaA : sigmaA.IsSymm) :
    (∀ dEps : Matrix (Fin 3) (Fin 3) ℝ, dEps.IsSymm →
        HasDerivAt (fun s : ℝ ↦ grandEnergy hN d (epsBar + s • dEps) sigmaA lam eps0 u) 0 0) ↔
      avgField (finalStress epsBar lam eps0 u) = sigmaA := by
  have hmaj : ∀ r, Elasticity.HasMajorSymm (lam r) :=
    fun r ↦ (Elasticity.isHookeTensor_iff.mp (hlam r)).2
  have hmin : ∀ r, Elasticity.HasMinorSymm (lam r) :=
    fun r ↦ (Elasticity.isHookeTensor_iff.mp (hlam r)).1
  have hcoef : (cellCard N : ℝ) * d ^ 3 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (cellCard_ne_zero N)) (pow_ne_zero 3 hd)
  refine ⟨fun hstat ↦ ?_, fun heq dEps _ ↦ ?_⟩
  · let diff := avgField (finalStress epsBar lam eps0 u) - sigmaA
    have hdiff_symm : diff.IsSymm := (isSymm_avgField fun r ↦ by
      rw [finalStress_eq_constitutive, stressField_apply]
      exact Elasticity.applyMatrix_isSymm (hmin r) _).sub hsigmaA
    have hL := (grandEnergy_hasDerivAt_epsBar hN d epsBar sigmaA lam eps0 u hmaj diff).unique
      (hstat diff hdiff_symm)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left hcoef))
  · simpa only [heq, sub_self, inner_zero_left, mul_zero] using
      grandEnergy_hasDerivAt_epsBar hN d epsBar sigmaA lam eps0 u hmaj dEps

end GrandEnergy

section StressAverageExpansions
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (epsBar sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (lam0 : Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ)

/-- Expansion of the spatially averaged stress field into average stiffness, fluctuating strain,
and eigenstrain contributions. -/
theorem avgField_finalStress_eq :
    avgField (finalStress epsBar lam eps0 u) = Elasticity.applyMatrix (avgField lam) epsBar +
      avgField (fun r ↦ Elasticity.applyMatrix (lam r) (finalFluctStrain u r)) -
      avgField (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r)) := by
  have hpt : finalStress epsBar lam eps0 u = (fun r ↦ Elasticity.applyMatrix (lam r) epsBar) +
      (fun r ↦ Elasticity.applyMatrix (lam r) (finalFluctStrain u r)) -
      (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r)) := by
    ext r i j
    rw [finalStress_eq_constitutive, stressField_apply, finalStrain_eq_add_finalFluctStrain,
      Elasticity.applyMatrix_sub_right, Elasticity.applyMatrix_add_right]; rfl
  rw [hpt, avgField_sub, avgField_add, avgField_applyMatrix]

/-- First reformulation of macroscopic stress equilibrium (`eq:equi_epsilon_bar`). -/
theorem avgField_finalStress_eq_sigmaA_iff :
    avgField (finalStress epsBar lam eps0 u) = sigmaA ↔
      Elasticity.applyMatrix (avgField lam) epsBar =
        sigmaA - avgField (fun r ↦ Elasticity.applyMatrix (lam r) (finalFluctStrain u r)) +
          avgField (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r)) := by
  rw [avgField_finalStress_eq]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- Reference-stiffness reformulation of macroscopic stress equilibrium for the applied-stress
iteration. -/
theorem avgField_finalStress_eq_sigmaA_iff_ref :
    avgField (finalStress epsBar lam eps0 u) = sigmaA ↔ Elasticity.applyMatrix lam0 epsBar =
      sigmaA + Elasticity.applyMatrix (lam0 - avgField lam) epsBar -
        avgField (fun r ↦ Elasticity.applyMatrix (lam r) (finalFluctStrain u r)) +
        avgField (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r)) := by
  rw [avgField_finalStress_eq_sigmaA_iff, Elasticity.applyMatrix_sub_left]
  refine ⟨fun h ↦ by rw [h]; abel, fun h ↦ ?_⟩
  have hsub := congrArg (fun x ↦ x -
    (Elasticity.applyMatrix lam0 epsBar - Elasticity.applyMatrix (avgField lam) epsBar)) h
  have hL : Elasticity.applyMatrix (avgField lam) epsBar = Elasticity.applyMatrix lam0 epsBar -
      (Elasticity.applyMatrix lam0 epsBar - Elasticity.applyMatrix (avgField lam) epsBar) := by
    abel
  rw [hL, hsub]; abel

end StressAverageExpansions
end SpatialAverageAndGrandEnergy

/-! ### 2. Voigt Symmetric Compliance Inverse and Applied-Stress Iteration -/

section VoigtComplianceAndAppliedStress

private lemma voigtMult_ne_zero (b : Fin 6) : Elasticity.voigtMult b ≠ 0 := by
  fin_cases b <;> norm_num

/-- Inverse action $(\lambda^0)^{-1} : S$ of a nondegenerate 3D Hooke tensor `lam0` on a symmetric
stress matrix `S`, constructed via the `6 × 6` Voigt matrix inverse. -/
noncomputable def applySymmInv (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.voigtToMatrix fun b ↦ (Elasticity.voigtMult b)⁻¹ *
    ((Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ Elasticity.voigtVec S) b
theorem applySymmInv_def (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    applySymmInv lam0 = fun S ↦ Elasticity.voigtToMatrix fun b ↦ (Elasticity.voigtMult b)⁻¹ *
      ((Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ Elasticity.voigtVec S) b := by rfl
@[simp, grind =] theorem applySymmInv_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) : applySymmInv lam0 S = Elasticity.voigtToMatrix fun b ↦
      (Elasticity.voigtMult b)⁻¹ *
        ((Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ Elasticity.voigtVec S) b := by rfl
theorem isSymm_applySymmInv (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (S : Matrix (Fin 3) (Fin 3) ℝ) : (applySymmInv lam0 S).IsSymm :=
  Elasticity.isSymm_voigtToMatrix _

/-- Positive definiteness of the `6 × 6` Voigt matrix `voigtMatrixOfTensor lam0` when `lam0` is a
Hooke tensor strictly positive definite on nonzero symmetric `3 × 3` matrices. -/
theorem posDef_voigtMatrixOfTensor {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.IsHookeTensor lam0) (hpos : ∀ E : Matrix (Fin 3) (Fin 3) ℝ,
      E.IsSymm → E ≠ 0 → 0 < ⟪E, Elasticity.applyMatrix lam0 E⟫_ℝ) :
    (Elasticity.voigtMatrixOfTensor lam0).PosDef := by
  have hsymM : (Elasticity.voigtMatrixOfTensor lam0).IsSymm :=
    Elasticity.voigtMatrixOfTensor_isSymm (Elasticity.isHookeTensor_iff.mp hlam0).2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymM)
    fun v hv ↦ ?_
  let E := Elasticity.voigtToMatrix fun b ↦ (Elasticity.voigtMult b)⁻¹ * v b
  have hE_symm : E.IsSymm := Elasticity.isSymm_voigtToMatrix _
  have hv_eq : ∀ b : Fin 6, Elasticity.voigtMult b * Elasticity.voigtVec E b = v b := fun b ↦ by
    dsimp only [E]; rw [Elasticity.voigtVec_voigtToMatrix, ← mul_assoc,
      mul_inv_cancel₀ (voigtMult_ne_zero b), one_mul]
  have hE_ne : E ≠ 0 := fun hE0 ↦ hv (funext fun b ↦ by
    rw [← hv_eq b, hE0, Elasticity.voigtVec_zero, Pi.zero_apply, mul_zero])
  have hquad := Elasticity.hookeStoredEnergy_eq_voigt_quad
    (Elasticity.isHookeTensor_iff.mp hlam0).1 hE_symm
  rw [Elasticity.hookeStoredEnergy_def, real_inner_comm] at hquad
  have hquad' : (1 / 2 : ℝ) * ⟪E, Elasticity.applyMatrix lam0 E⟫_ℝ =
      (1 / 2 : ℝ) * (star v ⬝ᵥ (Elasticity.voigtMatrixOfTensor lam0 *ᵥ v)) := by
    rw [hquad]; congr 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hv_eq a]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hv_eq b]; ring
  linarith [hpos E hE_symm hE_ne]

/-- Right inverse identity `applyMatrix lam0 (applySymmInv lam0 S) = S` on symmetric matrices. -/
theorem applyMatrix_applySymmInv {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0) (hdet : (Elasticity.voigtMatrixOfTensor lam0).det ≠ 0)
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    Elasticity.applyMatrix lam0 (applySymmInv lam0 S) = S := by
  have hLHS_symm : (Elasticity.applyMatrix lam0 (applySymmInv lam0 S)).IsSymm :=
    Elasticity.applyMatrix_isSymm hlam0 _
  have hvec : Elasticity.voigtVec (Elasticity.applyMatrix lam0 (applySymmInv lam0 S)) =
      Elasticity.voigtVec S := by
    ext a; rw [Elasticity.voigtVec_applyMatrix hlam0 (isSymm_applySymmInv lam0 S) a]
    have hv : (fun b ↦ Elasticity.voigtMult b * Elasticity.voigtVec (applySymmInv lam0 S) b) =
        (Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ Elasticity.voigtVec S := funext fun b ↦ by
      rw [applySymmInv_apply, Elasticity.voigtVec_voigtToMatrix, ← mul_assoc,
        mul_inv_cancel₀ (voigtMult_ne_zero b), one_mul]
    calc ∑ b : Fin 6, Elasticity.voigtMatrixOfTensor lam0 a b *
          (Elasticity.voigtMult b * Elasticity.voigtVec (applySymmInv lam0 S) b)
        = ∑ b : Fin 6, Elasticity.voigtMatrixOfTensor lam0 a b *
            ((Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ Elasticity.voigtVec S) b :=
          Finset.sum_congr rfl fun b _ ↦ congrArg _ (congrFun hv b)
      _ = ((Elasticity.voigtMatrixOfTensor lam0) *ᵥ
            ((Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ Elasticity.voigtVec S)) a := rfl
      _ = Elasticity.voigtVec S a := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec]
  rw [← Elasticity.voigtToMatrix_voigtVec hLHS_symm, hvec, Elasticity.voigtToMatrix_voigtVec hS]

/-- Left inverse identity `applySymmInv lam0 (applyMatrix lam0 E) = E` on symmetric matrices. -/
theorem applySymmInv_applyMatrix {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0) (hdet : (Elasticity.voigtMatrixOfTensor lam0).det ≠ 0)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    applySymmInv lam0 (Elasticity.applyMatrix lam0 E) = E := by
  have hvec : (Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ
      Elasticity.voigtVec (Elasticity.applyMatrix lam0 E) =
      fun b ↦ Elasticity.voigtMult b * Elasticity.voigtVec E b := by
    have hv : Elasticity.voigtVec (Elasticity.applyMatrix lam0 E) =
        Elasticity.voigtMatrixOfTensor lam0 *ᵥ
          fun b ↦ Elasticity.voigtMult b * Elasticity.voigtVec E b := funext fun a ↦ by
      rw [Elasticity.voigtVec_applyMatrix hlam0 hE a, Matrix.mulVec, dotProduct]
    rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  rw [applySymmInv_apply]
  have hfun : (fun b ↦ (Elasticity.voigtMult b)⁻¹ *
      ((Elasticity.voigtMatrixOfTensor lam0)⁻¹ *ᵥ
        Elasticity.voigtVec (Elasticity.applyMatrix lam0 E)) b) = Elasticity.voigtVec E := by
    ext b; rw [hvec, ← mul_assoc, inv_mul_cancel₀ (voigtMult_ne_zero b), one_mul]
  rw [hfun, Elasticity.voigtToMatrix_voigtVec hE]

/-- One applied-stress update step for $\bar\epsilon$ given any real fluctuating strain field
`deps`. -/
noncomputable def appliedStressEpsStep_of_fluct {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (deps eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  applySymmInv lam0 (sigmaA + Elasticity.applyMatrix (lam0 - avgField lam) epsBar -
    avgField (fun r ↦ Elasticity.applyMatrix (lam r) (deps r)) +
    avgField (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r)))
theorem appliedStressEpsStep_of_fluct_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (deps eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) :
    appliedStressEpsStep_of_fluct lam0 sigmaA epsBar lam deps eps0 =
      applySymmInv lam0 (sigmaA + Elasticity.applyMatrix (lam0 - avgField lam) epsBar -
        avgField (fun r ↦ Elasticity.applyMatrix (lam r) (deps r)) +
        avgField (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r))) := by rfl
@[simp, grind =] theorem appliedStressEpsStep_of_fluct_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (deps eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) :
    appliedStressEpsStep_of_fluct lam0 sigmaA epsBar lam deps eps0 =
      applySymmInv lam0 (sigmaA + Elasticity.applyMatrix (lam0 - avgField lam) epsBar -
        avgField (fun r ↦ Elasticity.applyMatrix (lam r) (deps r)) +
        avgField (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r))) := by rfl

/-- Applied-stress update step for $\bar\epsilon$ evaluated on a real displacement field `u`. -/
noncomputable def appliedStressEpsStep {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  appliedStressEpsStep_of_fluct lam0 sigmaA epsBar lam (finalFluctStrain u) eps0
theorem appliedStressEpsStep_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ) :
    appliedStressEpsStep lam0 sigmaA epsBar lam eps0 u =
      appliedStressEpsStep_of_fluct lam0 sigmaA epsBar lam (finalFluctStrain u) eps0 := by rfl
@[simp, grind =] theorem appliedStressEpsStep_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ) :
    appliedStressEpsStep lam0 sigmaA epsBar lam eps0 u =
      appliedStressEpsStep_of_fluct lam0 sigmaA epsBar lam (finalFluctStrain u) eps0 := by rfl

/-- Fixed points of the applied-stress macro-strain update `appliedStressEpsStep` are precisely
macroscopic stress equilibrium `avgField (finalStress ...) = sigmaA`. -/
theorem appliedStressEpsStep_fixed_iff {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (hdet : (Elasticity.voigtMatrixOfTensor lam0).det ≠ 0)
    {sigmaA epsBar : Matrix (Fin 3) (Fin 3) ℝ}
    {lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)}
    (hlam : ∀ r, Elasticity.HasMinorSymm (lam r)) (hsigmaA : sigmaA.IsSymm)
    (hepsBar : epsBar.IsSymm) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    (u : Cell N → Fin 3 → ℝ) :
    appliedStressEpsStep lam0 sigmaA epsBar lam eps0 u = epsBar ↔
      avgField (finalStress epsBar lam eps0 u) = sigmaA := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    sigmaA + Elasticity.applyMatrix (lam0 - avgField lam) epsBar -
      avgField (fun r ↦ Elasticity.applyMatrix (lam r) (finalFluctStrain u r)) +
      avgField (fun r ↦ Elasticity.applyMatrix (lam r) (eps0 r))
  have hR_symm : R.IsSymm := by
    have hdiff : (Elasticity.applyMatrix (lam0 - avgField lam) epsBar).IsSymm := by
      rw [Elasticity.applyMatrix_sub_left, ← avgField_applyMatrix]
      exact (Elasticity.applyMatrix_isSymm hlam0 epsBar).sub
        (isSymm_avgField fun r ↦ Elasticity.applyMatrix_isSymm (hlam r) epsBar)
    exact ((hsigmaA.add hdiff).sub
      (isSymm_avgField fun r ↦ Elasticity.applyMatrix_isSymm (hlam r) _)).add
      (isSymm_avgField fun r ↦ Elasticity.applyMatrix_isSymm (hlam r) _)
  rw [appliedStressEpsStep_apply, appliedStressEpsStep_of_fluct_apply,
    avgField_finalStress_eq_sigmaA_iff_ref]
  change applySymmInv lam0 R = epsBar ↔ Elasticity.applyMatrix lam0 epsBar = R
  refine ⟨fun hfix ↦ ?_, fun heq ↦ by rw [← heq, applySymmInv_applyMatrix hlam0 hdet hepsBar]⟩
  have hL := congrArg (Elasticity.applyMatrix lam0) hfix
  rwa [applyMatrix_applySymmInv hlam0 hdet hR_symm, eq_comm] at hL

end VoigtComplianceAndAppliedStress

/-! ### 3. Displacement-Based Algorithm (`alg:dep`) and Reality Preservation -/

section DisplacementAlgorithm
variable {N : Fin 3 → ℕ}

/-- Fourier-space $T1$ fluctuating strain $\underline{D}(\underline{q}) \otimes_s
\underline{u}(\underline{q})$ (`alg:dep` step 1). -/
noncomputable def depFluctStrainT1Hat (uHat : Cell N → Fin 3 → ℂ) (h : Cell N) :
    Matrix (Fin 3) (Fin 3) ℂ := symmProd (tetSymbol (qVec N h)) (uHat h)

theorem depFluctStrainT1Hat_def (uHat : Cell N → Fin 3 → ℂ) :
    depFluctStrainT1Hat uHat = fun h ↦ symmProd (tetSymbol (qVec N h)) (uHat h) := by rfl

@[simp, grind =] theorem depFluctStrainT1Hat_apply (uHat : Cell N → Fin 3 → ℂ) (h : Cell N) :
    depFluctStrainT1Hat uHat h = symmProd (tetSymbol (qVec N h)) (uHat h) := by rfl

/-- Fourier-space $T2$ fluctuating strain $-\overline{\underline{D}(\underline{q})} \otimes_s
\underline{u}(\underline{q})$ (`alg:dep` step 1). -/
noncomputable def depFluctStrainT2Hat (uHat : Cell N → Fin 3 → ℂ) (h : Cell N) :
    Matrix (Fin 3) (Fin 3) ℂ := symmProd (fun i ↦ -star (tetSymbol (qVec N h) i)) (uHat h)

theorem depFluctStrainT2Hat_def (uHat : Cell N → Fin 3 → ℂ) :
    depFluctStrainT2Hat uHat =
      fun h ↦ symmProd (fun i ↦ -star (tetSymbol (qVec N h) i)) (uHat h) := by rfl

@[simp, grind =] theorem depFluctStrainT2Hat_apply (uHat : Cell N → Fin 3 → ℂ) (h : Cell N) :
    depFluctStrainT2Hat uHat h =
      symmProd (fun i ↦ -star (tetSymbol (qVec N h) i)) (uHat h) := by rfl

/-- Conjugate symmetry characterizing displacement-grid Fourier transforms of real fields
$\underline{u} : \mathrm{Cell}\,N \to \mathbb{R}^3$. -/
def IsRealDispFourier (N : Fin 3 → ℕ) (uHat : Cell N → Fin 3 → ℂ) : Prop :=
  ∀ (h : Cell N) (i : Fin 3), star (uHat h i) = conjSign N h * uHat (-h) i

theorem isRealDispFourier_def (N : Fin 3 → ℕ) (uHat : Cell N → Fin 3 → ℂ) :
    IsRealDispFourier N uHat =
      ∀ (h : Cell N) (i : Fin 3), star (uHat h i) = conjSign N h * uHat (-h) i := by rfl

@[simp, grind =] theorem isRealDispFourier_iff (N : Fin 3 → ℕ) (uHat : Cell N → Fin 3 → ℂ) :
    IsRealDispFourier N uHat ↔
      ∀ (h : Cell N) (i : Fin 3), star (uHat h i) = conjSign N h * uHat (-h) i := Iff.rfl

section WithNeZero
variable [∀ i, NeZero (N i)]

theorem isRealDispFourier_dispDFT (u : Cell N → Fin 3 → ℝ) :
    IsRealDispFourier N (dispDFT (fun r i ↦ (u r i : ℂ))) := by
  rw [isRealDispFourier_iff]; intro h i
  rw [dispDFT_pi_apply, dispDFT_pi_apply]; exact star_dispDFT_ofReal (fun r ↦ u r i) h

private lemma dispChar_neg_left (h r : Cell N) :
    dispChar N (-h) r = conjSign N h * star (dispChar N h r) := by
  have hcell : cellAddChar N (-h) r = star (cellAddChar N h r) := by
    rw [star_cellAddChar, cellAddChar_neg_left, AddChar.neg_apply]
  have hphase : halfShiftPhase N (-h) = conjSign N h * star (halfShiftPhase N h) := by
    rw [← halfShiftPhase_mul_neg N h, mul_comm (halfShiftPhase N h), mul_assoc,
      halfShiftPhase_mul_star, mul_one]
  change halfShiftPhase N (-h) * cellAddChar N (-h) r =
    conjSign N h * star (halfShiftPhase N h * cellAddChar N h r)
  rw [hphase, hcell, star_mul']; ring

theorem isRealDispFourier_iff_dispIFT_real (uHat : Cell N → Fin 3 → ℂ) :
    IsRealDispFourier N uHat ↔ ∀ (r : Cell N) (i : Fin 3), (dispIFT uHat r i).im = 0 := by
  constructor
  · intro hu r i
    have hconj : star (dispIFT uHat r i) = dispIFT uHat r i := by
      simp only [dispIFT_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
      refine Fintype.sum_equiv (Equiv.neg (Cell N)) _ _ fun h ↦ ?_
      change star (dispChar N h r) * star (uHat h i) = dispChar N (-h) r * uHat (-h) i
      rw [hu h i, dispChar_neg_left]; ring
    exact Complex.conj_eq_iff_im.mp (by simpa only [← Complex.star_def] using hconj)
  · intro him
    let uReal : Cell N → Fin 3 → ℝ := fun r i ↦ (dispIFT uHat r i).re
    have hift : dispIFT uHat = fun r i ↦ (uReal r i : ℂ) := by
      ext r i; exact Complex.ext rfl (by simp only [Complex.ofReal_im, him r i])
    rw [← dispDFT_dispIFT uHat, hift]; exact isRealDispFourier_dispDFT uReal

theorem dispDFT_dispIFT_re_of_isRealDispFourier {uHat : Cell N → Fin 3 → ℂ}
    (hu : IsRealDispFourier N uHat) :
    dispDFT (fun r i ↦ ((dispIFT uHat r i).re : ℂ)) = uHat := by
  have him := (isRealDispFourier_iff_dispIFT_real uHat).mp hu
  have hift : (fun r i ↦ ((dispIFT uHat r i).re : ℂ)) = dispIFT uHat := by
    ext r i; exact Complex.ext rfl (by simp only [Complex.ofReal_im, him r i])
  rw [hift, dispDFT_dispIFT]

theorem scIFT_depFluctStrainT1Hat_of_isRealDispFourier {uHat : Cell N → Fin 3 → ℂ}
    (hu : IsRealDispFourier N uHat) (r : Cell N) : scIFT (depFluctStrainT1Hat uHat) r =
      (fluctStrainT1 (fun s i ↦ (dispIFT uHat s i).re) r).map Complex.ofReal := by
  let uReal : Cell N → Fin 3 → ℝ := fun s i ↦ (dispIFT uHat s i).re
  have hhat : depFluctStrainT1Hat uHat =
      scDFT (fun s ↦ (fluctStrainT1 uReal s).map Complex.ofReal) := funext fun h ↦ by
    rw [depFluctStrainT1Hat_apply, ← dispDFT_dispIFT_re_of_isRealDispFourier hu,
      ← scDFT_fluctStrainT1]
  rw [hhat, scIFT_scDFT]

theorem scIFT_depFluctStrainT2Hat_of_isRealDispFourier {uHat : Cell N → Fin 3 → ℂ}
    (hu : IsRealDispFourier N uHat) (r : Cell N) : scIFT (depFluctStrainT2Hat uHat) r =
      (fluctStrainT2 (fun s i ↦ (dispIFT uHat s i).re) r).map Complex.ofReal := by
  let uReal : Cell N → Fin 3 → ℝ := fun s i ↦ (dispIFT uHat s i).re
  have hhat : depFluctStrainT2Hat uHat =
      scDFT (fun s ↦ (fluctStrainT2 uReal s).map Complex.ofReal) := funext fun h ↦ by
    rw [depFluctStrainT2Hat_apply, ← dispDFT_dispIFT_re_of_isRealDispFourier hu,
      ← scDFT_fluctStrainT2]
  rw [hhat, scIFT_scDFT]

theorem tetInvGreen_qVec_neg (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (h : Cell N) :
    tetInvGreen lam0 (qVec N (-h)) = tetInvGreen lam0 (qVec N h) := by
  let s : ℝ := ∏ i : Fin 3, if h i = 0 then (1 : ℝ) else -1
  have hsC : (s : ℂ) = conjSign N h := by
    rw [conjSign_apply]; dsimp only [s]; push_cast
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hs2 : s ^ 2 = 1 := by
    dsimp only [s]; rw [sq, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> norm_num
  have hre : (fun j ↦ (tetSymbol (qVec N (-h)) j).re) =
      s • (fun j ↦ (tetSymbol (qVec N h) j).re) := funext fun j ↦ by
    rw [tetSymbol_qVec_neg, ← hsC, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.star_def, Complex.conj_re]
  have him : (fun j ↦ (tetSymbol (qVec N (-h)) j).im) =
      (-s) • (fun j ↦ (tetSymbol (qVec N h) j).im) := funext fun j ↦ by
    rw [tetSymbol_qVec_neg, ← hsC, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul,
      Complex.star_def, Complex.conj_im]; ring
  rw [tetInvGreen_def, tetInvGreen_def, hre, him, Elasticity.acousticTensor_smul_right,
    Elasticity.acousticTensor_smul_right, neg_sq, hs2, one_smul, one_smul]

theorem tetGreen_qVec_neg (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (h : Cell N) :
    tetGreen lam0 (qVec N (-h)) = tetGreen lam0 (qVec N h) := by
  have hz : tetSymbol (qVec N (-h)) = 0 ↔ tetSymbol (qVec N h) = 0 := by
    have hc : conjSign N h ≠ 0 := fun h0 ↦ by
      have hsq := conjSign_sq N h; rw [h0, mul_zero] at hsq; norm_num at hsq
    refine ⟨fun hneg ↦ funext fun j ↦ ?_, fun hpos ↦ funext fun j ↦ ?_⟩
    · have hj := congrFun hneg j
      rw [tetSymbol_qVec_neg, Pi.zero_apply, mul_eq_zero] at hj
      exact star_eq_zero.mp (hj.resolve_left hc)
    · rw [tetSymbol_qVec_neg, hpos, Pi.zero_apply, star_zero, mul_zero]
  rw [tetGreen_def, tetGreen_def, tetInvGreen_qVec_neg]
  by_cases hq : tetSymbol (qVec N h) = 0 <;> simp [hz, hq]

/-- One displacement update step in Fourier space (`alg:dep` steps 1–5). -/
noncomputable def depUpdateFourier (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (uHat : Cell N → Fin 3 → ℂ) (h : Cell N) :
    Fin 3 → ℂ :=
  let deps1 := fun r ↦ (scIFT (depFluctStrainT1Hat uHat) r).map Complex.re
  let deps2 := fun r ↦ (scIFT (depFluctStrainT2Hat uHat) r).map Complex.re
  let sig1Hat := scDFT fun r ↦
    (stressField lam eps0 (fun s ↦ epsBar + deps1 s) r).map Complex.ofReal
  let sig2Hat := scDFT fun r ↦
    (stressField lam eps0 (fun s ↦ epsBar + deps2 s) r).map Complex.ofReal
  uHat h - (tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
    (sig1Hat h *ᵥ star (tetSymbol (qVec N h)) - sig2Hat h *ᵥ tetSymbol (qVec N h))

theorem depUpdateFourier_def (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (uHat : Cell N → Fin 3 → ℂ) :
    depUpdateFourier lam0 epsBar lam eps0 uHat = fun h ↦
      let deps1 := fun r ↦ (scIFT (depFluctStrainT1Hat uHat) r).map Complex.re
      let deps2 := fun r ↦ (scIFT (depFluctStrainT2Hat uHat) r).map Complex.re
      let sig1Hat := scDFT fun r ↦
        (stressField lam eps0 (fun s ↦ epsBar + deps1 s) r).map Complex.ofReal
      let sig2Hat := scDFT fun r ↦
        (stressField lam eps0 (fun s ↦ epsBar + deps2 s) r).map Complex.ofReal
      uHat h - (tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
        (sig1Hat h *ᵥ star (tetSymbol (qVec N h)) - sig2Hat h *ᵥ tetSymbol (qVec N h)) := by rfl

theorem depUpdateFourier_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (uHat : Cell N → Fin 3 → ℂ) (h : Cell N) :
    depUpdateFourier lam0 epsBar lam eps0 uHat h =
      let deps1 := fun r ↦ (scIFT (depFluctStrainT1Hat uHat) r).map Complex.re
      let deps2 := fun r ↦ (scIFT (depFluctStrainT2Hat uHat) r).map Complex.re
      let sig1Hat := scDFT fun r ↦
        (stressField lam eps0 (fun s ↦ epsBar + deps1 s) r).map Complex.ofReal
      let sig2Hat := scDFT fun r ↦
        (stressField lam eps0 (fun s ↦ epsBar + deps2 s) r).map Complex.ofReal
      uHat h - (tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
        (sig1Hat h *ᵥ star (tetSymbol (qVec N h)) - sig2Hat h *ᵥ tetSymbol (qVec N h)) := by rfl

/-- State `(uHat, epsBar)` of Algorithm 1 (`alg:dep`). -/
abbrev DepState (N : Fin 3 → ℕ) := (Cell N → Fin 3 → ℂ) × Matrix (Fin 3) (Fin 3) ℝ

/-- One step of Algorithm 1 under fixed macroscopic strain `state.2`. -/
noncomputable def depSchemeStep_fixedEps (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : DepState N) : DepState N :=
  (depUpdateFourier lam0 state.2 lam eps0 state.1, state.2)

theorem depSchemeStep_fixedEps_def (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : DepState N) :
    depSchemeStep_fixedEps lam0 lam eps0 state =
      (depUpdateFourier lam0 state.2 lam eps0 state.1, state.2) := by rfl

@[simp, grind =] theorem depSchemeStep_fixedEps_apply
    (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : DepState N) :
    depSchemeStep_fixedEps lam0 lam eps0 state =
      (depUpdateFourier lam0 state.2 lam eps0 state.1, state.2) := by rfl

/-- One step of Algorithm 1 under applied macroscopic stress `sigmaA` (`alg:dep` steps 1–6). -/
noncomputable def depSchemeStep_appliedStress (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (sigmaA : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : DepState N) : DepState N :=
  let deps1 := fun r ↦ (scIFT (depFluctStrainT1Hat state.1) r).map Complex.re
  let deps2 := fun r ↦ (scIFT (depFluctStrainT2Hat state.1) r).map Complex.re
  let deps := fun r ↦ (1 / 2 : ℝ) • (deps1 r + deps2 r)
  (depUpdateFourier lam0 state.2 lam eps0 state.1,
    appliedStressEpsStep_of_fluct lam0 sigmaA state.2 lam deps eps0)

theorem depSchemeStep_appliedStress_def (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (sigmaA : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : DepState N) :
    depSchemeStep_appliedStress lam0 sigmaA lam eps0 state =
      let deps1 := fun r ↦ (scIFT (depFluctStrainT1Hat state.1) r).map Complex.re
      let deps2 := fun r ↦ (scIFT (depFluctStrainT2Hat state.1) r).map Complex.re
      let deps := fun r ↦ (1 / 2 : ℝ) • (deps1 r + deps2 r)
      (depUpdateFourier lam0 state.2 lam eps0 state.1,
        appliedStressEpsStep_of_fluct lam0 sigmaA state.2 lam deps eps0) := by rfl

theorem depSchemeStep_appliedStress_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (sigmaA : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (state : DepState N) :
    depSchemeStep_appliedStress lam0 sigmaA lam eps0 state =
      let deps1 := fun r ↦ (scIFT (depFluctStrainT1Hat state.1) r).map Complex.re
      let deps2 := fun r ↦ (scIFT (depFluctStrainT2Hat state.1) r).map Complex.re
      let deps := fun r ↦ (1 / 2 : ℝ) • (deps1 r + deps2 r)
      (depUpdateFourier lam0 state.2 lam eps0 state.1,
        appliedStressEpsStep_of_fluct lam0 sigmaA state.2 lam deps eps0) := by rfl

private lemma star_scDFT_ofReal_matrix (A : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N)
    (i j : Fin 3) :
    star (scDFT (fun r ↦ (A r).map Complex.ofReal) h i j) =
      scDFT (fun r ↦ (A r).map Complex.ofReal) (-h) i j := by
  rw [scDFT_matrix_apply, scDFT_matrix_apply]
  simpa only [Matrix.map_apply] using star_scDFT_ofReal (fun r ↦ A r i j) h

/-- `depUpdateFourier` preserves the real-displacement Fourier symmetry `IsRealDispFourier`. -/
theorem depUpdateFourier_preserves_isRealDispFourier
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {uHat : Cell N → Fin 3 → ℂ}
    (hu : IsRealDispFourier N uHat) :
    IsRealDispFourier N (depUpdateFourier lam0 epsBar lam eps0 uHat) := by
  rw [isRealDispFourier_iff]; intro h i
  let deps1 := fun r ↦ (scIFT (depFluctStrainT1Hat uHat) r).map Complex.re
  let deps2 := fun r ↦ (scIFT (depFluctStrainT2Hat uHat) r).map Complex.re
  let s1 := fun r ↦ stressField lam eps0 (fun s ↦ epsBar + deps1 s) r
  let s2 := fun r ↦ stressField lam eps0 (fun s ↦ epsBar + deps2 s) r
  let sig1Hat := scDFT fun r ↦ (s1 r).map Complex.ofReal
  let sig2Hat := scDFT fun r ↦ (s2 r).map Complex.ofReal
  have hD1 : ∀ j, tetSymbol (qVec N h) j = conjSign N h * star (tetSymbol (qVec N (-h)) j) :=
    fun j ↦ by rw [tetSymbol_qVec_neg, star_mul', star_conjSign, star_star, ← mul_assoc,
      conjSign_sq, one_mul]
  have hD2 : ∀ j, star (tetSymbol (qVec N h) j) = conjSign N h * tetSymbol (qVec N (-h)) j :=
    fun j ↦ by rw [tetSymbol_qVec_neg, ← mul_assoc, conjSign_sq, one_mul]
  have hs_conj (k : Fin 3) :
      star ((sig1Hat h *ᵥ star (tetSymbol (qVec N h)) -
          sig2Hat h *ᵥ tetSymbol (qVec N h)) k) =
        conjSign N h * (sig1Hat (-h) *ᵥ star (tetSymbol (qVec N (-h))) -
          sig2Hat (-h) *ᵥ tetSymbol (qVec N (-h))) k := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sub, star_sum,
      star_mul', star_star]
    have ht1 : ∑ j : Fin 3, star (sig1Hat h k j) * tetSymbol (qVec N h) j =
        conjSign N h * ∑ j : Fin 3, sig1Hat (-h) k j * star (tetSymbol (qVec N (-h)) j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change star (scDFT (fun r ↦ (s1 r).map Complex.ofReal) h k j) * tetSymbol (qVec N h) j = _
      rw [star_scDFT_ofReal_matrix s1 h k j, hD1 j]; ring
    have ht2 : ∑ j : Fin 3, star (sig2Hat h k j) * star (tetSymbol (qVec N h) j) =
        conjSign N h * ∑ j : Fin 3, sig2Hat (-h) k j * tetSymbol (qVec N (-h)) j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change star (scDFT (fun r ↦ (s2 r).map Complex.ofReal) h k j) *
        star (tetSymbol (qVec N h) j) = _
      rw [star_scDFT_ofReal_matrix s2 h k j, hD2 j]; ring
    rw [ht1, ht2, ← mul_sub]
  have hG_star : ∀ a b : Fin 3, star ((tetGreen lam0 (qVec N h)).map Complex.ofReal a b) =
      (tetGreen lam0 (qVec N (-h))).map Complex.ofReal a b := fun a b ↦ by
    rw [tetGreen_qVec_neg, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  change star (uHat h i - ((tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
      (sig1Hat h *ᵥ star (tetSymbol (qVec N h)) - sig2Hat h *ᵥ tetSymbol (qVec N h))) i) =
    conjSign N h * (uHat (-h) i - ((tetGreen lam0 (qVec N (-h))).map Complex.ofReal *ᵥ
      (sig1Hat (-h) *ᵥ star (tetSymbol (qVec N (-h))) -
        sig2Hat (-h) *ᵥ tetSymbol (qVec N (-h)))) i)
  rw [star_sub, hu h i, mul_sub]; congr 1
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', hG_star, hs_conj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem depUpdateFourier_zero (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (uHat : Cell N → Fin 3 → ℂ) :
    depUpdateFourier lam0 epsBar lam eps0 uHat 0 = uHat 0 := by
  rw [depUpdateFourier_apply, qVec_zero, tetGreen_zero]; simp

theorem depUpdateFourier_piMode (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (uHat : Cell N → Fin 3 → ℂ) :
    depUpdateFourier lam0 epsBar lam eps0 uHat (piMode N) = uHat (piMode N) := by
  rw [depUpdateFourier_apply, tetGreen_piMode lam0 hN]; simp

/-- Evaluates `depUpdateFourier` on `dispDFT` of a real displacement field `u`, connecting it
directly to `stressT1Hat` and `stressT2Hat`. -/
theorem depUpdateFourier_dispDFT_eq (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    depUpdateFourier lam0 epsBar lam eps0 (dispDFT (fun r i ↦ (u r i : ℂ))) h =
      dispDFT (fun r i ↦ (u r i : ℂ)) h -
        (tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
          (stressT1Hat epsBar lam eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
            stressT2Hat epsBar lam eps0 u h *ᵥ tetSymbol (qVec N h)) := by
  let uHat := dispDFT (fun r i ↦ (u r i : ℂ))
  have hre : (fun s i ↦ (dispIFT uHat s i).re) = u := by
    ext s i; dsimp only [uHat]; rw [dispIFT_dispDFT]; rfl
  have hd1 : (fun r ↦ (scIFT (depFluctStrainT1Hat uHat) r).map Complex.re) = fluctStrainT1 u := by
    ext r i j
    rw [scIFT_depFluctStrainT1Hat_of_isRealDispFourier (isRealDispFourier_dispDFT u) r, hre]; simp
  have hd2 : (fun r ↦ (scIFT (depFluctStrainT2Hat uHat) r).map Complex.re) = fluctStrainT2 u := by
    ext r i j
    rw [scIFT_depFluctStrainT2Hat_of_isRealDispFourier (isRealDispFourier_dispDFT u) r, hre]; simp
  have hfn1 : (fun s ↦ epsBar + (scIFT (depFluctStrainT1Hat uHat) s).map Complex.re) =
      totalStrainT1 epsBar u := funext fun s ↦ by rw [congrFun hd1 s, totalStrainT1_apply]
  have hfn2 : (fun s ↦ epsBar + (scIFT (depFluctStrainT2Hat uHat) s).map Complex.re) =
      totalStrainT2 epsBar u := funext fun s ↦ by rw [congrFun hd2 s, totalStrainT2_apply]
  have hs1 : (scDFT fun r ↦
      (stressField lam eps0 (totalStrainT1 epsBar u) r).map Complex.ofReal) h =
      stressT1Hat epsBar lam eps0 u h := by
    rw [stressT1Hat_apply]; congr 1; ext r i j; rw [stressT1_apply]
  have hs2 : (scDFT fun r ↦
      (stressField lam eps0 (totalStrainT2 epsBar u) r).map Complex.ofReal) h =
      stressT2Hat epsBar lam eps0 u h := by
    rw [stressT2Hat_apply]; congr 1; ext r i j; rw [stressT2_apply]
  change depUpdateFourier lam0 epsBar lam eps0 uHat h = _
  rw [depUpdateFourier_apply]; dsimp only; rw [hfn1, hfn2, hs1, hs2]

/-- Connects `depUpdateFourier` to the collapsed Lippmann–Schwinger polarization update
(`eq:basic_scheme_dep_1`, `eq:basic_scheme_dep_2`). -/
theorem depUpdateFourier_dispDFT_eq_pol (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {u : Cell N → Fin 3 → ℝ}
    (hu0 : dispDFT (fun r i ↦ (u r i : ℂ)) 0 = 0)
    (hupi : dispDFT (fun r i ↦ (u r i : ℂ)) (piMode N) = 0) (h : Cell N) :
    depUpdateFourier lam0 epsBar lam eps0 (dispDFT (fun r i ↦ (u r i : ℂ))) h =
      -(tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
        (polT1Hat epsBar lam lam0 eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
          polT2Hat epsBar lam lam0 eps0 u h *ᵥ tetSymbol (qVec N h)) := by
  rw [depUpdateFourier_dispDFT_eq,
    depPolarizationUpdate_eq_depStressUpdate hN epsBar lam eps0 hlam0 hellip hu0 hupi h]

private lemma tetInvGreen_mul_tetGreen_complex' {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0) :
    (tetInvGreen lam0 q).map Complex.ofReal * (tetGreen lam0 q).map Complex.ofReal = 1 := by
  have hreal : tetInvGreen lam0 q * tetGreen lam0 q = 1 := by
    rw [tetGreen_eq_inv lam0 hq,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_tetInvGreen_ne_zero hellip hq))]
  ext i j
  simpa only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Matrix.one_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ)) hreal

/-- Fixed points of `depUpdateFourier` on real-displacement Fourier states coincide with
real-space mechanical equilibrium `∀ r, totalForce ... = 0`. -/
theorem depUpdateFourier_fixed_iff (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {uHat : Cell N → Fin 3 → ℂ}
    (hu : IsRealDispFourier N uHat) :
    depUpdateFourier lam0 epsBar lam eps0 uHat = uHat ↔
      ∀ r, totalForce hN epsBar lam eps0 (fun s i ↦ (dispIFT uHat s i).re) r = 0 := by
  let uReal : Cell N → Fin 3 → ℝ := fun s i ↦ (dispIFT uHat s i).re
  have huHat_eq : uHat = dispDFT (fun r i ↦ (uReal r i : ℂ)) :=
    (dispDFT_dispIFT_re_of_isRealDispFourier hu).symm
  rw [totalForce_eq_zero_iff_collapsed_fourier]
  refine ⟨fun hfix h h0 ↦ ?_, fun hfor ↦ ext fun h i ↦ ?_⟩
  · by_cases hpi : h = piMode N
    · subst hpi; simp [tetSymbol_piMode N hN]
    · have hq : tetSymbol (qVec N h) ≠ 0 :=
        fun hz ↦ ((tetSymbol_qVec_eq_zero_iff N hN h).mp hz).elim h0 hpi
      have hgh := congrFun hfix h; rw [huHat_eq, depUpdateFourier_dispDFT_eq] at hgh
      have hmul0 : (tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
          (stressT1Hat epsBar lam eps0 uReal h *ᵥ star (tetSymbol (qVec N h)) -
            stressT2Hat epsBar lam eps0 uReal h *ᵥ tetSymbol (qVec N h)) = 0 :=
        sub_eq_self.mp hgh
      rw [← Matrix.one_mulVec (_ - _), ← tetInvGreen_mul_tetGreen_complex' hellip hq,
        ← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero]
  · have hfor_h : stressT1Hat epsBar lam eps0 uReal h *ᵥ star (tetSymbol (qVec N h)) -
        stressT2Hat epsBar lam eps0 uReal h *ᵥ tetSymbol (qVec N h) = 0 := by
      by_cases h0 : h = 0
      · subst h0; simp
      · exact hfor h h0
    rw [huHat_eq, depUpdateFourier_dispDFT_eq, hfor_h, Matrix.mulVec_zero, sub_zero]

/-- Fixed points of the applied-stress Algorithm 1 step `depSchemeStep_appliedStress` on
real-displacement Fourier states coincide with simultaneous mechanical equilibrium and
macroscopic applied-stress equilibrium (`alg:dep`). -/
theorem depSchemeStep_appliedStress_fixed_iff (hN : ∀ i, Even (N i))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (hdet : (Elasticity.voigtMatrixOfTensor lam0).det ≠ 0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (sigmaA : Matrix (Fin 3) (Fin 3) ℝ) (hsigmaA : sigmaA.IsSymm)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (hlam : ∀ r, Elasticity.HasMinorSymm (lam r))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {state : DepState N}
    (hu : IsRealDispFourier N state.1) (hepsBar : state.2.IsSymm) :
    depSchemeStep_appliedStress lam0 sigmaA lam eps0 state = state ↔
      (∀ r, totalForce hN state.2 lam eps0 (fun s i ↦ (dispIFT state.1 s i).re) r = 0) ∧
        avgField (finalStress state.2 lam eps0 (fun s i ↦ (dispIFT state.1 s i).re)) =
          sigmaA := by
  let uReal : Cell N → Fin 3 → ℝ := fun s i ↦ (dispIFT state.1 s i).re
  have hd1 : (fun r ↦ (scIFT (depFluctStrainT1Hat state.1) r).map Complex.re) =
      fluctStrainT1 uReal := by
    ext r i j; rw [scIFT_depFluctStrainT1Hat_of_isRealDispFourier hu r]; simp [uReal]
  have hd2 : (fun r ↦ (scIFT (depFluctStrainT2Hat state.1) r).map Complex.re) =
      fluctStrainT2 uReal := by
    ext r i j; rw [scIFT_depFluctStrainT2Hat_of_isRealDispFourier hu r]; simp [uReal]
  have hdeps : (fun r ↦ (1 / 2 : ℝ) •
      ((scIFT (depFluctStrainT1Hat state.1) r).map Complex.re +
        (scIFT (depFluctStrainT2Hat state.1) r).map Complex.re)) = finalFluctStrain uReal := by
    funext r; rw [congrFun hd1 r, congrFun hd2 r, finalFluctStrain_apply]
  have hstep : depSchemeStep_appliedStress lam0 sigmaA lam eps0 state =
      (depUpdateFourier lam0 state.2 lam eps0 state.1,
        appliedStressEpsStep lam0 sigmaA state.2 lam eps0 uReal) := by
    rw [depSchemeStep_appliedStress_apply]; dsimp only; rw [hdeps, appliedStressEpsStep_def]
  rw [hstep, Prod.ext_iff, depUpdateFourier_fixed_iff hN hellip state.2 lam eps0 hu,
    appliedStressEpsStep_fixed_iff hlam0 hdet hlam hsigmaA hepsBar eps0 uReal]

theorem depSchemeStep_appliedStress_preserves (hN : ∀ i, Even (N i))
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (sigmaA : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) {state : DepState N}
    (hu : IsRealDispFourier N state.1) (hu0 : state.1 0 = 0)
    (hupi : state.1 (piMode N) = 0) :
    let next := depSchemeStep_appliedStress lam0 sigmaA lam eps0 state
    IsRealDispFourier N next.1 ∧ next.1 0 = 0 ∧ next.1 (piMode N) = 0 ∧ next.2.IsSymm := by
  refine ⟨depUpdateFourier_preserves_isRealDispFourier lam0 state.2 lam eps0 hu, ?_, ?_, ?_⟩
  · simp [depSchemeStep_appliedStress_apply, depUpdateFourier_zero, hu0]
  · simp [depSchemeStep_appliedStress_apply, depUpdateFourier_piMode hN, hupi]
  · rw [depSchemeStep_appliedStress_apply]; exact isSymm_applySymmInv _ _

end WithNeZero
end DisplacementAlgorithm

/-! ### 4. $L_2$ Residual Norm, Parseval Identities, and Convergence Tolerance -/

section ConvergenceCriterion
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
  (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (u : Cell N → Fin 3 → ℝ)

/-- Discrete $L_2$ equilibrium residual norm (`eq:L2-norm`). -/
noncomputable def residualL2Norm : ℝ :=
  Real.sqrt ((cellCard N : ℝ)⁻¹ *
    ∑ r : Cell N, ∑ i : Fin 3, (totalForce hN epsBar lam eps0 u r i) ^ 2)

theorem residualL2Norm_def : residualL2Norm hN epsBar lam eps0 u =
    Real.sqrt ((cellCard N : ℝ)⁻¹ *
      ∑ r : Cell N, ∑ i : Fin 3, (totalForce hN epsBar lam eps0 u r i) ^ 2) := by rfl

@[simp, grind =] theorem residualL2Norm_apply : residualL2Norm hN epsBar lam eps0 u =
    Real.sqrt ((cellCard N : ℝ)⁻¹ *
      ∑ r : Cell N, ∑ i : Fin 3, (totalForce hN epsBar lam eps0 u r i) ^ 2) := by rfl

/-- Normalized convergence tolerance $\epsilon = L_2 / \|\langle \sigma \rangle\|_{\mathrm{F}}$
(`eq:tolerance`). -/
noncomputable def convergenceTolerance : ℝ :=
  residualL2Norm hN epsBar lam eps0 u / ‖avgField (finalStress epsBar lam eps0 u)‖

theorem convergenceTolerance_def : convergenceTolerance hN epsBar lam eps0 u =
    residualL2Norm hN epsBar lam eps0 u / ‖avgField (finalStress epsBar lam eps0 u)‖ := by rfl

@[simp, grind =] theorem convergenceTolerance_apply : convergenceTolerance hN epsBar lam eps0 u =
    residualL2Norm hN epsBar lam eps0 u / ‖avgField (finalStress epsBar lam eps0 u)‖ := by rfl

theorem residualL2Norm_nonneg : 0 ≤ residualL2Norm hN epsBar lam eps0 u := Real.sqrt_nonneg _

theorem convergenceTolerance_nonneg : 0 ≤ convergenceTolerance hN epsBar lam eps0 u :=
  div_nonneg (residualL2Norm_nonneg hN epsBar lam eps0 u) (norm_nonneg _)

/-- Parseval expression for `residualL2Norm` in terms of the Fourier-space force density
(`eq:L2-norm`). -/
theorem residualL2Norm_eq_fourier_force :
    residualL2Norm hN epsBar lam eps0 u = Real.sqrt (∑ h : Cell N, ∑ i : Fin 3,
      ‖dispDFT (fun r j ↦ (totalForce hN epsBar lam eps0 u r j : ℂ)) h i‖ ^ 2) := by
  rw [residualL2Norm_apply]; congr 1
  have hcomp (i : Fin 3) :
      ∑ h : Cell N, ‖dispDFT (fun r j ↦ (totalForce hN epsBar lam eps0 u r j : ℂ)) h i‖ ^ 2 =
        (cellCard N : ℝ)⁻¹ * ∑ r : Cell N, (totalForce hN epsBar lam eps0 u r i) ^ 2 := by
    have hpars := sum_norm_dispDFT_sq_eq (fun r ↦ (totalForce hN epsBar lam eps0 u r i : ℂ))
    simp_rw [dispDFT_pi_apply]; rw [hpars]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm (f := fun r i ↦ (totalForce hN epsBar lam eps0 u r i) ^ 2), Finset.mul_sum]
  symm; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ hcomp i

/-- Parseval expression for `residualL2Norm` in terms of the collapsed Fourier stress divergence
(`eq:L2-norm`). -/
theorem residualL2Norm_eq_fourier_stress :
    residualL2Norm hN epsBar lam eps0 u =
      Real.sqrt (∑ h : Cell N, ∑ i : Fin 3,
        ‖((1 / 2 : ℂ) • (stressT1Hat epsBar lam eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
          stressT2Hat epsBar lam eps0 u h *ᵥ tetSymbol (qVec N h))) i‖ ^ 2) := by
  rw [residualL2Norm_eq_fourier_force]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [congrFun (dispDFT_totalForce hN epsBar lam eps0 u h) i]

/-- The $L_2$ residual norm vanishes iff real-space mechanical equilibrium holds everywhere. -/
theorem residualL2Norm_eq_zero_iff :
    residualL2Norm hN epsBar lam eps0 u = 0 ↔ ∀ r, totalForce hN epsBar lam eps0 u r = 0 := by
  have hnn : 0 ≤ (cellCard N : ℝ)⁻¹ *
      ∑ r : Cell N, ∑ i : Fin 3, (totalForce hN epsBar lam eps0 u r i) ^ 2 := by positivity
  have hcard : (cellCard N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (cellCard_ne_zero N))
  rw [residualL2Norm_apply, Real.sqrt_eq_zero hnn, mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _]
  refine ⟨fun hsum r ↦ funext fun i ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ sq_nonneg _).mp (hsum r (Finset.mem_univ r)) i (Finset.mem_univ i)),
    fun heq r _ ↦ Finset.sum_eq_zero fun i _ ↦ by rw [heq r, Pi.zero_apply, sq, mul_zero]⟩

/-- Entrywise Frobenius norm formula `‖M‖ = √(∑ i j, (M i j) ^ 2)` on `Matrix (Fin 3) (Fin 3) ℝ`
(`eq:tolerance`). -/
theorem frobenius_norm_matrix_eq_sqrt_sum_sq (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖M‖ = Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg M), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

/-- Provided the average stress is nonzero, the convergence tolerance vanishes iff real-space
mechanical equilibrium holds everywhere (`eq:tolerance`). -/
theorem convergenceTolerance_eq_zero_iff (havg : avgField (finalStress epsBar lam eps0 u) ≠ 0) :
    convergenceTolerance hN epsBar lam eps0 u = 0 ↔
      ∀ r, totalForce hN epsBar lam eps0 u r = 0 := by
  have hnorm : ‖avgField (finalStress epsBar lam eps0 u)‖ ≠ 0 := norm_ne_zero_iff.mpr havg
  rw [convergenceTolerance_apply, div_eq_zero_iff, or_iff_left hnorm, residualL2Norm_eq_zero_iff]

end ConvergenceCriterion
end Papers.arxiv_2405_11168
