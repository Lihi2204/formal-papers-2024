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

public import Papers.arxiv_2405_11168.Equilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Collapse of the Two Subgrid Equilibrium Equations and Lippmann–Schwinger Formulation

Section 2.4 (`\ref{sec:collapse}`) of Finel (`arXiv:2405.11168`): real-space collapsed force
`totalForce` (`eq:Elast_energy`–`eq:full_dep`), collapsed $T1$/$T2$ fields & Fourier combination
(`scIFT_subgridCombine`), averaged fields (`finalStrain`, `finalStress`,
`finalStress_eq_constitutive`), collapsed Fourier equilibrium, and collapsed Lippmann–Schwinger
& basic-scheme equivalence (`collapsed_lippmannSchwinger_inv`,
`collapsed_lippmannSchwinger_direct_iff`, `tetGreen_apply_inv_cancel`,
`depPolarizationUpdate_eq_depStressUpdate`).
-/

public section
namespace Papers.arxiv_2405_11168
open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### 1. Real-Space Collapsed Force and Variational Equivalence -/
section RealSpaceCollapse
variable {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- Collapsed force $g(\underline{r}) = \frac{1}{2}(g^{(1)}(\underline{r}) +
g^{(2)}(\underline{r}))$ (`eq:Equilibrium_real`). -/
noncomputable def totalForce (u : Cell N → Fin 3 → ℝ) (r : Cell N) (i : Fin 3) : ℝ :=
  (1 / 2 : ℝ) *
    (subgridForce hN epsBar lam eps0 .one u r i + subgridForce hN epsBar lam eps0 .two u r i)
theorem totalForce_def (u) : totalForce hN epsBar lam eps0 u = fun r i ↦ (1 / 2 : ℝ) *
    (subgridForce hN epsBar lam eps0 .one u r i +
      subgridForce hN epsBar lam eps0 .two u r i) := by rfl
@[simp, grind =] theorem totalForce_apply (u) (r : Cell N) (i : Fin 3) :
    totalForce hN epsBar lam eps0 u r i = (1 / 2 : ℝ) * (subgridForce hN epsBar lam eps0 .one u r
      i + subgridForce hN epsBar lam eps0 .two u r i) := by rfl

/-- On displacement subgrid `k`, `totalForce` equals half of `subgridForce k`. -/
theorem totalForce_of_inDispSubgrid (k : DispSubgrid) (u) {r : Cell N}
    (hr : inDispSubgrid N hN k r) :
    totalForce hN epsBar lam eps0 u r = (1 / 2 : ℝ) • subgridForce hN epsBar lam eps0 k u r := by
  ext i; rw [totalForce_apply, Pi.smul_apply, smul_eq_mul]; cases k
  · rw [congrFun (subgridForce_notMem hN epsBar lam eps0 .two u
      ((not_inDispSubgrid_two_iff N hN r).mpr hr)) i, Pi.zero_apply, add_zero]
  · rw [congrFun (subgridForce_notMem hN epsBar lam eps0 .one u
      ((not_inDispSubgrid_one_iff N hN r).mpr hr)) i, Pi.zero_apply, zero_add]

/-- Directional derivative of `totalEnergy` along `v` (`eq:Elast_energy`,
`eq:Equilibrium_real`). -/
theorem totalEnergy_hasDerivAt [∀ i, NeZero (N i)] (d : ℝ)
    (hlam : ∀ r, Elasticity.IsHookeTensor (lam r)) (u v : Cell N → Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ totalEnergy hN d epsBar lam eps0 (u + s • v))
      (d ^ 3 * ∑ r : Cell N, ∑ i : Fin 3, totalForce hN epsBar lam eps0 u r i * v r i) 0 := by
  have hsub (k : DispSubgrid) : ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), ∑ i : Fin 3,
      subgridForce hN epsBar lam eps0 k u r i * v r i =
      ∑ r : Cell N, ∑ i : Fin 3, subgridForce hN epsBar lam eps0 k u r i * v r i := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr; · rfl
    · rw [subgridForce_notMem hN epsBar lam eps0 k u hr]; simp
  have hcomb := ((subgridEnergy_hasDerivAt hN epsBar lam eps0 d hlam .one u v).add
    (subgridEnergy_hasDerivAt hN epsBar lam eps0 d hlam .two u v)).const_mul (1 / 2 : ℝ)
  rw [hsub .one, hsub .two, show (1 / 2 : ℝ) * (d ^ 3 * ∑ r, ∑ i, subgridForce hN epsBar lam
      eps0 .one u r i * v r i + d ^ 3 * ∑ r, ∑ i, subgridForce hN epsBar lam eps0 .two u r i *
      v r i) = d ^ 3 * ∑ r, ∑ i, totalForce hN epsBar lam eps0 u r i * v r i by
    rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm (1 / 2 : ℝ), Finset.mul_sum]
    refine congrArg (d ^ 3 * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [totalForce_apply]; ring] at hcomb
  exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp only [Pi.add_apply, totalEnergy_apply])

/-- Equivalence between collapsed and subgrid real-space equilibria (`eq:Equilibrium_real`). -/
theorem totalForce_eq_zero_iff_subgridForce (u) :
    (∀ r, totalForce hN epsBar lam eps0 u r = 0) ↔
      (∀ r, inDispSubgrid N hN .one r → subgridForce hN epsBar lam eps0 .one u r = 0) ∧
        (∀ r, inDispSubgrid N hN .two r → subgridForce hN epsBar lam eps0 .two u r = 0) := by
  refine ⟨fun htot ↦ ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, fun ⟨h1, h2⟩ r ↦ ?_⟩
  · exact (smul_eq_zero.mp (totalForce_of_inDispSubgrid hN epsBar lam eps0 .one u hr ▸
      htot r)).resolve_left (by norm_num)
  · exact (smul_eq_zero.mp (totalForce_of_inDispSubgrid hN epsBar lam eps0 .two u hr ▸
      htot r)).resolve_left (by norm_num)
  · by_cases hr : inDispSubgrid N hN .one r
    · rw [totalForce_of_inDispSubgrid hN epsBar lam eps0 .one u hr, h1 r hr, smul_zero]
    · have hr2 := (not_inDispSubgrid_one_iff N hN r).mp hr
      rw [totalForce_of_inDispSubgrid hN epsBar lam eps0 .two u hr2, h2 r hr2, smul_zero]

/-- Combining two subgrid displacement fields splits `totalEnergy` (`eq:full_dep`). -/
theorem totalEnergy_combine [∀ i, NeZero (N i)] (d : ℝ) (u₁ u₂ : Cell N → Fin 3 → ℝ) :
    totalEnergy hN d epsBar lam eps0 (fun r ↦ if inDispSubgrid N hN .one r then u₁ r else u₂ r) =
      (1 / 2 : ℝ) * (subgridEnergy hN d epsBar lam eps0 .one u₁ +
        subgridEnergy hN d epsBar lam eps0 .two u₂) := by
  rw [totalEnergy_apply, subgridEnergy_depends_on_subgrid hN d epsBar lam eps0 .one
      (fun r hr ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hr hn),
    subgridEnergy_depends_on_subgrid hN d epsBar lam eps0 .two (fun r hr ↦
      ite_eq_right_iff.mpr fun h1 ↦ absurd hr ((not_inDispSubgrid_two_iff N hN r).mpr h1))]
end RealSpaceCollapse

/-! ### 2. Collapsed `T1`/`T2` Operators, Fourier Subgrid Combination, and Averaged Fields -/
section SubgridCombine
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
/-- Full-grid DFT of a subgrid-combined field splits as subgrid DFTs (`eq:X_T1_T2_Q`). -/
theorem scDFT_subgridCombine {E : Type*} [AddCommGroup E] [Module ℂ E]
    (xA xB : Cell N → E) (h : Cell N) :
    scDFT (fun r ↦ if inStrainSubgrid N hN .A r then xA r else xB r) h =
      strainSubgridDFT hN .A xA h + strainSubgridDFT hN .B xB h := by
  rw [show (fun r ↦ if inStrainSubgrid N hN .A r then xA r else xB r) =
      restrictStrain hN .A xA + restrictStrain hN .B xB by
    ext r; simp only [Pi.add_apply, restrictStrain_apply]; by_cases hr : inStrainSubgrid N hN .A r
    · simp only [hr, (not_inStrainSubgrid_B_iff N hN r).mpr hr, ↓reduceIte, add_zero]
    · simp only [hr, (not_inStrainSubgrid_A_iff N hN r).mp hr, ↓reduceIte, zero_add],
    scDFT_add, Pi.add_apply, strainSubgridDFT_def, strainSubgridDFT_def]
/-- Inverse DFT of `A + B` subgrid transforms recovers the piecewise field (`eq:InvFT_X`). -/
theorem scIFT_subgridCombine {E : Type*} [AddCommGroup E] [Module ℂ E]
    (xA xB : Cell N → E) (r : Cell N) :
    scIFT (strainSubgridDFT hN .A xA + strainSubgridDFT hN .B xB) r =
      if inStrainSubgrid N hN .A r then xA r else xB r := by
  rw [show strainSubgridDFT hN .A xA + strainSubgridDFT hN .B xB = scDFT (fun s ↦
    if inStrainSubgrid N hN .A s then xA s else xB s) from funext fun h ↦
      (scDFT_subgridCombine hN xA xB h).symm, scIFT_scDFT]
private lemma scDFT_map_eq_subgrid_sum {f gA gB : Cell N → Matrix (Fin 3) (Fin 3) ℝ}
    (hsub : ∀ r, f r = if inStrainSubgrid N hN .A r then gA r else gB r) (h : Cell N) :
    scDFT (fun r ↦ (f r).map Complex.ofReal) h =
      strainSubgridDFT hN .A (fun r ↦ (gA r).map Complex.ofReal) h +
        strainSubgridDFT hN .B (fun r ↦ (gB r).map Complex.ofReal) h := by
  rw [show (fun r ↦ (f r).map Complex.ofReal) = fun r ↦ if inStrainSubgrid N hN .A r then
    (gA r).map Complex.ofReal else (gB r).map Complex.ofReal from funext fun r ↦ by
      ext i j; rw [hsub r]; split_ifs <;> rfl, scDFT_subgridCombine]
end SubgridCombine

section FluctStrainT1T2
variable {N : Fin 3 → ℕ}
/-- Collapsed fluctuating strain $\delta\epsilon^{(T1)}(\underline{r})$ built from `tetOpA1`. -/
noncomputable def fluctStrainT1 (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (tetOpA1 (fun s ↦ u s j) i r + tetOpA1 (fun s ↦ u s i) j r)
theorem fluctStrainT1_def (u : Cell N → Fin 3 → ℝ) : fluctStrainT1 u = fun r ↦ Matrix.of fun i j ↦
    (1 / 2 : ℝ) * (tetOpA1 (fun s ↦ u s j) i r + tetOpA1 (fun s ↦ u s i) j r) := by rfl
@[simp, grind =] theorem fluctStrainT1_apply (u) (r : Cell N) (i j : Fin 3) :
    fluctStrainT1 u r i j =
      (1 / 2 : ℝ) * (tetOpA1 (fun s ↦ u s j) i r + tetOpA1 (fun s ↦ u s i) j r) := by rfl
/-- Collapsed fluctuating strain $\delta\epsilon^{(T2)}(\underline{r})$ built from
`-centralSymmTetOp`. -/
noncomputable def fluctStrainT2 (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (1 / 2 : ℝ) *
  (-centralSymmTetOp (fun s ↦ u s j) i r + -centralSymmTetOp (fun s ↦ u s i) j r)
theorem fluctStrainT2_def (u : Cell N → Fin 3 → ℝ) : fluctStrainT2 u = fun r ↦ Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      (-centralSymmTetOp (fun s ↦ u s j) i r + -centralSymmTetOp (fun s ↦ u s i) j r) := by rfl
@[simp, grind =] theorem fluctStrainT2_apply (u) (r : Cell N) (i j : Fin 3) :
    fluctStrainT2 u r i j = (1 / 2 : ℝ) *
      (-centralSymmTetOp (fun s ↦ u s j) i r + -centralSymmTetOp (fun s ↦ u s i) j r) := by rfl
private lemma fluctStrainT1_eq_A_one (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    fluctStrainT1 u r = fluctStrain .A .one u r := by ext i j; simp [fluctStrainT1_apply]
private lemma fluctStrainT2_eq_A_two (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    fluctStrainT2 u r = fluctStrain .A .two u r := by ext i j; simp [fluctStrainT2_apply]
theorem isSymm_fluctStrainT1 (u) (r : Cell N) : (fluctStrainT1 u r).IsSymm :=
  fluctStrainT1_eq_A_one u r ▸ isSymm_fluctStrain .A .one u r
theorem isSymm_fluctStrainT2 (u) (r : Cell N) : (fluctStrainT2 u r).IsSymm :=
  fluctStrainT2_eq_A_two u r ▸ isSymm_fluctStrain .A .two u r
theorem fluctStrainT1_add (u v) (r : Cell N) :
    fluctStrainT1 (u + v) r = fluctStrainT1 u r + fluctStrainT1 v r := by
  simp_rw [fluctStrainT1_eq_A_one]; exact fluctStrain_add .A .one u v r
theorem fluctStrainT1_smul (c : ℝ) (u) (r : Cell N) :
    fluctStrainT1 (c • u) r = c • fluctStrainT1 u r := by
  simp_rw [fluctStrainT1_eq_A_one]; exact fluctStrain_smul .A .one c u r
theorem fluctStrainT2_add (u v) (r : Cell N) :
    fluctStrainT2 (u + v) r = fluctStrainT2 u r + fluctStrainT2 v r := by
  simp_rw [fluctStrainT2_eq_A_two]; exact fluctStrain_add .A .two u v r
theorem fluctStrainT2_smul (c : ℝ) (u) (r : Cell N) :
    fluctStrainT2 (c • u) r = c • fluctStrainT2 u r := by
  simp_rw [fluctStrainT2_eq_A_two]; exact fluctStrain_smul .A .two c u r
theorem fluctStrainT1_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) : fluctStrainT1 u r =
    if inStrainSubgrid N hN .A r then fluctStrain .A .one u r else fluctStrain .B .two u r := by
  ext i j; split_ifs <;> simp [fluctStrainT1_apply]
theorem fluctStrainT2_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) : fluctStrainT2 u r =
    if inStrainSubgrid N hN .A r then fluctStrain .A .two u r else fluctStrain .B .one u r := by
  ext i j; split_ifs <;> simp [fluctStrainT2_apply]
/-- Collapsed Fourier fluctuating strain relation for `T1` (`eq:deps_dep_Q`). -/
theorem scDFT_fluctStrainT1 [∀ i, NeZero (N i)] (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    scDFT (fun r ↦ (fluctStrainT1 u r).map Complex.ofReal) h =
      symmProd (tetSymbol (qVec N h)) (dispDFT (fun r i ↦ (u r i : ℂ)) h) := by
  simp_rw [fluctStrainT1_eq_A_one]
  simpa only [tetSubSymbol_A_one] using scDFT_fluctStrain .A .one u h
/-- Collapsed Fourier fluctuating strain relation for `T2` (`eq:deps_dep_Q`). -/
theorem scDFT_fluctStrainT2 [∀ i, NeZero (N i)] (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    scDFT (fun r ↦ (fluctStrainT2 u r).map Complex.ofReal) h =
      symmProd (fun i ↦ -star (tetSymbol (qVec N h) i)) (dispDFT (fun r i ↦ (u r i : ℂ)) h) := by
  simp_rw [fluctStrainT2_eq_A_two]
  simpa only [tetSubSymbol_A_two] using scDFT_fluctStrain .A .two u h
theorem scDFT_fluctStrainT1_eq_subgrid_sum [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (u) (h : Cell N) : scDFT (fun r ↦ (fluctStrainT1 u r).map Complex.ofReal) h =
      strainSubgridDFT hN .A (fun r ↦ (fluctStrain .A .one u r).map Complex.ofReal) h +
        strainSubgridDFT hN .B (fun r ↦ (fluctStrain .B .two u r).map Complex.ofReal) h :=
  scDFT_map_eq_subgrid_sum hN (fluctStrainT1_eq_subgrid hN u) h
theorem scDFT_fluctStrainT2_eq_subgrid_sum [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (u) (h : Cell N) : scDFT (fun r ↦ (fluctStrainT2 u r).map Complex.ofReal) h =
      strainSubgridDFT hN .A (fun r ↦ (fluctStrain .A .two u r).map Complex.ofReal) h +
        strainSubgridDFT hN .B (fun r ↦ (fluctStrain .B .one u r).map Complex.ofReal) h :=
  scDFT_map_eq_subgrid_sum hN (fluctStrainT2_eq_subgrid hN u) h
private lemma sum_real_matrix_eq_zero_of_scDFT_zero [∀ i, NeZero (N i)]
    (A : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : scDFT (fun r ↦ (A r).map Complex.ofReal) 0 = 0) : ∑ r : Cell N, A r = 0 := by
  rw [scDFT_apply] at h0
  have hsumC : ∑ r : Cell N, (A r).map Complex.ofReal = 0 := by
    simpa only [cellAddChar_zero_left, AddChar.zero_apply, one_smul] using
      (smul_eq_zero.mp h0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (cellCard_ne_zero N)))
  ext i j; apply Complex.ofReal_injective; simpa only [Matrix.sum_apply, Matrix.map_apply,
    Complex.ofReal_sum, Matrix.zero_apply, Complex.ofReal_zero] using
    congrFun (congrFun hsumC i) j
theorem sum_fluctStrainT1_eq_zero [∀ i, NeZero (N i)] (u : Cell N → Fin 3 → ℝ) :
    ∑ r : Cell N, fluctStrainT1 u r = 0 := sum_real_matrix_eq_zero_of_scDFT_zero _
  (by rw [scDFT_fluctStrainT1, qVec_zero, tetSymbol_zero, symmProd_zero_left])
theorem sum_fluctStrainT2_eq_zero [∀ i, NeZero (N i)] (u : Cell N → Fin 3 → ℝ) :
    ∑ r : Cell N, fluctStrainT2 u r = 0 := sum_real_matrix_eq_zero_of_scDFT_zero _
  (by rw [scDFT_fluctStrainT2, qVec_zero, tetSymbol_zero]; ext i j; simp)
end FluctStrainT1T2

section TotalStrainStressPolT1T2
variable {N : Fin 3 → ℕ} (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
/-- Collapsed total strain $\epsilon^{(T1)}(\underline{r})$ (`eq:eps_T1_T2`). -/
noncomputable def totalStrainT1 (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    Matrix (Fin 3) (Fin 3) ℝ := epsBar + fluctStrainT1 u r
theorem totalStrainT1_def (u : Cell N → Fin 3 → ℝ) :
    totalStrainT1 epsBar u = fun r ↦ epsBar + fluctStrainT1 u r := by rfl
@[simp, grind =] theorem totalStrainT1_apply (u) (r : Cell N) :
    totalStrainT1 epsBar u r = epsBar + fluctStrainT1 u r := by rfl
/-- Collapsed total strain $\epsilon^{(T2)}(\underline{r})$ (`eq:eps_T1_T2`). -/
noncomputable def totalStrainT2 (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    Matrix (Fin 3) (Fin 3) ℝ := epsBar + fluctStrainT2 u r
theorem totalStrainT2_def (u : Cell N → Fin 3 → ℝ) :
    totalStrainT2 epsBar u = fun r ↦ epsBar + fluctStrainT2 u r := by rfl
@[simp, grind =] theorem totalStrainT2_apply (u) (r : Cell N) :
    totalStrainT2 epsBar u r = epsBar + fluctStrainT2 u r := by rfl
theorem totalStrainT1_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) :
    totalStrainT1 epsBar u r = if inStrainSubgrid N hN .A r
      then totalStrain epsBar .A .one u r else totalStrain epsBar .B .two u r := by
  rw [totalStrainT1_apply, fluctStrainT1_eq_subgrid hN u r]; split_ifs <;> simp
theorem totalStrainT2_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) :
    totalStrainT2 epsBar u r = if inStrainSubgrid N hN .A r
      then totalStrain epsBar .A .two u r else totalStrain epsBar .B .one u r := by
  rw [totalStrainT2_apply, fluctStrainT2_eq_subgrid hN u r]; split_ifs <;> simp

variable (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
/-- Collapsed real-space stress $\sigma^{(T1)}(\underline{r})$ (`eq:X_T1_T2_R`). -/
noncomputable def stressT1 (u : Cell N → Fin 3 → ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  stressField lam eps0 (totalStrainT1 epsBar u) r
theorem stressT1_def (u) :
    stressT1 epsBar lam eps0 u = fun r ↦ stressField lam eps0 (totalStrainT1 epsBar u) r := by rfl
@[simp, grind =] theorem stressT1_apply (u) (r : Cell N) :
    stressT1 epsBar lam eps0 u r = stressField lam eps0 (totalStrainT1 epsBar u) r := by rfl
/-- Collapsed real-space stress $\sigma^{(T2)}(\underline{r})$ (`eq:X_T1_T2_R`). -/
noncomputable def stressT2 (u : Cell N → Fin 3 → ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  stressField lam eps0 (totalStrainT2 epsBar u) r
theorem stressT2_def (u) :
    stressT2 epsBar lam eps0 u = fun r ↦ stressField lam eps0 (totalStrainT2 epsBar u) r := by rfl
@[simp, grind =] theorem stressT2_apply (u) (r : Cell N) :
    stressT2 epsBar lam eps0 u r = stressField lam eps0 (totalStrainT2 epsBar u) r := by rfl
theorem stressT1_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) :
    stressT1 epsBar lam eps0 u r = if inStrainSubgrid N hN .A r
      then stressField lam eps0 (totalStrain epsBar .A .one u) r
      else stressField lam eps0 (totalStrain epsBar .B .two u) r := by
  rw [stressT1_apply, stressField_apply, totalStrainT1_eq_subgrid epsBar hN]; split_ifs <;> simp
theorem stressT2_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) :
    stressT2 epsBar lam eps0 u r = if inStrainSubgrid N hN .A r
      then stressField lam eps0 (totalStrain epsBar .A .two u) r
      else stressField lam eps0 (totalStrain epsBar .B .one u) r := by
  rw [stressT2_apply, stressField_apply, totalStrainT2_eq_subgrid epsBar hN]; split_ifs <;> simp
/-- Collapsed real-space polarization $\tau^{(T1)}(\underline{r})$ (`eq:X_T1_T2_R`). -/
noncomputable def polT1 (u : Cell N → Fin 3 → ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  stressT1 epsBar lam eps0 u r - Elasticity.applyMatrix lam0 (totalStrainT1 epsBar u r)
theorem polT1_def (u) : polT1 epsBar lam lam0 eps0 u = fun r ↦
    stressT1 epsBar lam eps0 u r - Elasticity.applyMatrix lam0 (totalStrainT1 epsBar u r) :=
  by rfl
@[simp, grind =] theorem polT1_apply (u) (r : Cell N) : polT1 epsBar lam lam0 eps0 u r =
    stressT1 epsBar lam eps0 u r - Elasticity.applyMatrix lam0 (totalStrainT1 epsBar u r) :=
  by rfl
/-- Collapsed real-space polarization $\tau^{(T2)}(\underline{r})$ (`eq:X_T1_T2_R`). -/
noncomputable def polT2 (u : Cell N → Fin 3 → ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  stressT2 epsBar lam eps0 u r - Elasticity.applyMatrix lam0 (totalStrainT2 epsBar u r)
theorem polT2_def (u) : polT2 epsBar lam lam0 eps0 u = fun r ↦
    stressT2 epsBar lam eps0 u r - Elasticity.applyMatrix lam0 (totalStrainT2 epsBar u r) :=
  by rfl
@[simp, grind =] theorem polT2_apply (u) (r : Cell N) : polT2 epsBar lam lam0 eps0 u r =
    stressT2 epsBar lam eps0 u r - Elasticity.applyMatrix lam0 (totalStrainT2 epsBar u r) :=
  by rfl
theorem polT1_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) :
    polT1 epsBar lam lam0 eps0 u r = if inStrainSubgrid N hN .A r
      then polField epsBar lam lam0 eps0 .A .one u r
      else polField epsBar lam lam0 eps0 .B .two u r := by
  ext i j; rw [polT1_apply, stressT1_eq_subgrid epsBar lam eps0 hN,
    totalStrainT1_eq_subgrid epsBar hN]; split_ifs <;> simp [polField_apply]
theorem polT2_eq_subgrid (hN : ∀ i, Even (N i)) (u) (r : Cell N) :
    polT2 epsBar lam lam0 eps0 u r = if inStrainSubgrid N hN .A r
      then polField epsBar lam lam0 eps0 .A .two u r
      else polField epsBar lam lam0 eps0 .B .one u r := by
  ext i j; rw [polT2_apply, stressT2_eq_subgrid epsBar lam eps0 hN,
    totalStrainT2_eq_subgrid epsBar hN]; split_ifs <;> simp [polField_apply]

section FourierHats
variable [∀ i, NeZero (N i)]
/-- Full-grid Fourier transform $\sigma^{(T1)}(\underline{q})$ (`eq:sigma_T1_Q`). -/
noncomputable def stressT1Hat (u : Cell N → Fin 3 → ℝ) (h : Cell N) : Matrix (Fin 3) (Fin 3) ℂ :=
  scDFT (fun r ↦ (stressT1 epsBar lam eps0 u r).map Complex.ofReal) h
theorem stressT1Hat_def (u) : stressT1Hat epsBar lam eps0 u =
    scDFT (fun r ↦ (stressT1 epsBar lam eps0 u r).map Complex.ofReal) := by rfl
@[simp, grind =] theorem stressT1Hat_apply (u) (h : Cell N) : stressT1Hat epsBar lam eps0 u h =
    scDFT (fun r ↦ (stressT1 epsBar lam eps0 u r).map Complex.ofReal) h := by rfl
/-- Full-grid Fourier transform $\sigma^{(T2)}(\underline{q})$ (`eq:sigma_T2_Q`). -/
noncomputable def stressT2Hat (u : Cell N → Fin 3 → ℝ) (h : Cell N) : Matrix (Fin 3) (Fin 3) ℂ :=
  scDFT (fun r ↦ (stressT2 epsBar lam eps0 u r).map Complex.ofReal) h
theorem stressT2Hat_def (u) : stressT2Hat epsBar lam eps0 u =
    scDFT (fun r ↦ (stressT2 epsBar lam eps0 u r).map Complex.ofReal) := by rfl
@[simp, grind =] theorem stressT2Hat_apply (u) (h : Cell N) : stressT2Hat epsBar lam eps0 u h =
    scDFT (fun r ↦ (stressT2 epsBar lam eps0 u r).map Complex.ofReal) h := by rfl
/-- Full-grid Fourier transform $\tau^{(T1)}(\underline{q})$ (`eq:X_T1_T2_Q`). -/
noncomputable def polT1Hat (u : Cell N → Fin 3 → ℝ) (h : Cell N) : Matrix (Fin 3) (Fin 3) ℂ :=
  scDFT (fun r ↦ (polT1 epsBar lam lam0 eps0 u r).map Complex.ofReal) h
theorem polT1Hat_def (u) : polT1Hat epsBar lam lam0 eps0 u =
    scDFT (fun r ↦ (polT1 epsBar lam lam0 eps0 u r).map Complex.ofReal) := by rfl
@[simp, grind =] theorem polT1Hat_apply (u) (h : Cell N) : polT1Hat epsBar lam lam0 eps0 u h =
    scDFT (fun r ↦ (polT1 epsBar lam lam0 eps0 u r).map Complex.ofReal) h := by rfl
/-- Full-grid Fourier transform $\tau^{(T2)}(\underline{q})$ (`eq:X_T1_T2_Q`). -/
noncomputable def polT2Hat (u : Cell N → Fin 3 → ℝ) (h : Cell N) : Matrix (Fin 3) (Fin 3) ℂ :=
  scDFT (fun r ↦ (polT2 epsBar lam lam0 eps0 u r).map Complex.ofReal) h
theorem polT2Hat_def (u) : polT2Hat epsBar lam lam0 eps0 u =
    scDFT (fun r ↦ (polT2 epsBar lam lam0 eps0 u r).map Complex.ofReal) := by rfl
@[simp, grind =] theorem polT2Hat_apply (u) (h : Cell N) : polT2Hat epsBar lam lam0 eps0 u h =
    scDFT (fun r ↦ (polT2 epsBar lam lam0 eps0 u r).map Complex.ofReal) h := by rfl
/-- $\sigma^{(T1)}(\underline{q}) = \sigma^{(A1)}(\underline{q}) + \sigma^{(B2)}(\underline{q})$
(`eq:sigma_T1_Q`). -/
theorem stressT1Hat_eq_subgrid_sum (hN : ∀ i, Even (N i)) (u) (h : Cell N) :
    stressT1Hat epsBar lam eps0 u h = stressSubgridHat hN epsBar lam eps0 .A .one u h +
      stressSubgridHat hN epsBar lam eps0 .B .two u h := by
  rw [stressT1Hat_apply, scDFT_map_eq_subgrid_sum hN (stressT1_eq_subgrid epsBar lam eps0 hN u) h,
    stressSubgridHat_def, stressSubgridHat_def]
/-- $\sigma^{(T2)}(\underline{q}) = \sigma^{(A2)}(\underline{q}) + \sigma^{(B1)}(\underline{q})$
(`eq:sigma_T2_Q`). -/
theorem stressT2Hat_eq_subgrid_sum (hN : ∀ i, Even (N i)) (u) (h : Cell N) :
    stressT2Hat epsBar lam eps0 u h = stressSubgridHat hN epsBar lam eps0 .A .two u h +
      stressSubgridHat hN epsBar lam eps0 .B .one u h := by
  rw [stressT2Hat_apply, scDFT_map_eq_subgrid_sum hN (stressT2_eq_subgrid epsBar lam eps0 hN u) h,
    stressSubgridHat_def, stressSubgridHat_def]
theorem polT1Hat_eq_subgrid_sum (hN : ∀ i, Even (N i)) (u) (h : Cell N) :
    polT1Hat epsBar lam lam0 eps0 u h = polSubgridHat epsBar lam lam0 eps0 .A .one u hN h +
      polSubgridHat epsBar lam lam0 eps0 .B .two u hN h := by
  rw [polT1Hat_apply, scDFT_map_eq_subgrid_sum hN (polT1_eq_subgrid epsBar lam lam0 eps0 hN u) h,
    polSubgridHat_def, polSubgridHat_def]
theorem polT2Hat_eq_subgrid_sum (hN : ∀ i, Even (N i)) (u) (h : Cell N) :
    polT2Hat epsBar lam lam0 eps0 u h = polSubgridHat epsBar lam lam0 eps0 .A .two u hN h +
      polSubgridHat epsBar lam lam0 eps0 .B .one u hN h := by
  rw [polT2Hat_apply, scDFT_map_eq_subgrid_sum hN (polT2_eq_subgrid epsBar lam lam0 eps0 hN u) h,
    polSubgridHat_def, polSubgridHat_def]
private lemma scDFT_applyMatrixComplex (A : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N) :
    scDFT (fun r ↦ (Elasticity.applyMatrix lam0 (A r)).map Complex.ofReal) h =
      Elasticity.applyMatrixComplex lam0 (scDFT (fun r ↦ (A r).map Complex.ofReal) h) := by
  ext i j; rw [scDFT_matrix_apply, Elasticity.applyMatrixComplex_apply, scDFT_apply, smul_eq_mul]
  simp only [Matrix.map_apply, Elasticity.applyMatrix_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [scDFT_matrix_apply, scDFT_apply, smul_eq_mul, ← mul_assoc, Finset.mul_sum,
    Matrix.map_apply]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma scDFT_pol_eq (P S T : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    (hdef : ∀ r, P r = S r - Elasticity.applyMatrix lam0 (T r)) (h : Cell N) :
    scDFT (fun r ↦ (P r).map Complex.ofReal) h = scDFT (fun r ↦ (S r).map Complex.ofReal) h -
      Elasticity.applyMatrixComplex lam0 (scDFT (fun r ↦ (T r).map Complex.ofReal) h) := by
  rw [eq_sub_iff_add_eq, ← scDFT_applyMatrixComplex, ← Pi.add_apply, ← scDFT_add]
  congr 1; ext r i j; simp [hdef r]
/-- Fourier-space polarization decomposition for `T1` (`eq:pol_T1_T2_Q`). -/
theorem polT1Hat_eq (u) (h : Cell N) : polT1Hat epsBar lam lam0 eps0 u h =
    stressT1Hat epsBar lam eps0 u h - Elasticity.applyMatrixComplex lam0
      (scDFT (fun r ↦ (totalStrainT1 epsBar u r).map Complex.ofReal) h) :=
  scDFT_pol_eq lam0 _ _ _ (fun r ↦ polT1_apply epsBar lam lam0 eps0 u r) h
/-- Fourier-space polarization decomposition for `T2` (`eq:pol_T1_T2_Q`). -/
theorem polT2Hat_eq (u) (h : Cell N) : polT2Hat epsBar lam lam0 eps0 u h =
    stressT2Hat epsBar lam eps0 u h - Elasticity.applyMatrixComplex lam0
      (scDFT (fun r ↦ (totalStrainT2 epsBar u r).map Complex.ofReal) h) :=
  scDFT_pol_eq lam0 _ _ _ (fun r ↦ polT2_apply epsBar lam lam0 eps0 u r) h
end FourierHats
end TotalStrainStressPolT1T2

section FinalAveragedFields
variable {N : Fin 3 → ℕ} (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
/-- Final fluctuating strain $\frac{1}{2}(\delta\epsilon^{(T1)} + \delta\epsilon^{(T2)})$. -/
noncomputable def finalFluctStrain (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (fluctStrainT1 u r + fluctStrainT2 u r)
theorem finalFluctStrain_def (u : Cell N → Fin 3 → ℝ) : finalFluctStrain u =
    fun r ↦ (1 / 2 : ℝ) • (fluctStrainT1 u r + fluctStrainT2 u r) := by rfl
@[simp, grind =] theorem finalFluctStrain_apply (u) (r : Cell N) : finalFluctStrain u r =
    (1 / 2 : ℝ) • (fluctStrainT1 u r + fluctStrainT2 u r) := by rfl
/-- Final total strain $\frac{1}{2}(\epsilon^{(T1)} + \epsilon^{(T2)})$ (`eq:final_strain`). -/
noncomputable def finalStrain (u : Cell N → Fin 3 → ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (totalStrainT1 epsBar u r + totalStrainT2 epsBar u r)
theorem finalStrain_def (u : Cell N → Fin 3 → ℝ) : finalStrain epsBar u =
    fun r ↦ (1 / 2 : ℝ) • (totalStrainT1 epsBar u r + totalStrainT2 epsBar u r) := by rfl
@[simp, grind =] theorem finalStrain_apply (u) (r : Cell N) : finalStrain epsBar u r =
    (1 / 2 : ℝ) • (totalStrainT1 epsBar u r + totalStrainT2 epsBar u r) := by rfl
/-- Final stress $\frac{1}{2}(\sigma^{(T1)} + \sigma^{(T2)})$ (`eq:final_stress`). -/
noncomputable def finalStress (u : Cell N → Fin 3 → ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (stressT1 epsBar lam eps0 u r + stressT2 epsBar lam eps0 u r)
theorem finalStress_def (u) : finalStress epsBar lam eps0 u =
    fun r ↦ (1 / 2 : ℝ) • (stressT1 epsBar lam eps0 u r + stressT2 epsBar lam eps0 u r) := by rfl
@[simp, grind =] theorem finalStress_apply (u) (r : Cell N) : finalStress epsBar lam eps0 u r =
    (1 / 2 : ℝ) • (stressT1 epsBar lam eps0 u r + stressT2 epsBar lam eps0 u r) := by rfl
theorem finalStrain_eq_add_finalFluctStrain (u) (r : Cell N) :
    finalStrain epsBar u r = epsBar + finalFluctStrain u r := by
  ext i j; simp only [finalStrain_apply, finalFluctStrain_apply, totalStrainT1_apply,
    totalStrainT2_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
/-- Constitutive relation $\sigma = \lambda : (\epsilon - \epsilon^0)$ (`eq:sigma_epsilon`). -/
theorem finalStress_eq_constitutive (u) (r : Cell N) :
    finalStress epsBar lam eps0 u r = stressField lam eps0 (finalStrain epsBar u) r := by
  rw [finalStress_apply, stressT1_apply, stressT2_apply, stressField_apply, stressField_apply,
    stressField_apply, ← Elasticity.applyMatrix_add_right, ← Elasticity.applyMatrix_smul_right]
  congr 1; ext i j; simp only [finalStrain_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, smul_eq_mul]; ring
theorem sum_finalFluctStrain_eq_zero [∀ i, NeZero (N i)] (u : Cell N → Fin 3 → ℝ) :
    ∑ r : Cell N, finalFluctStrain u r = 0 := by
  simp_rw [finalFluctStrain_apply, ← Finset.smul_sum, Finset.sum_add_distrib,
    sum_fluctStrainT1_eq_zero, sum_fluctStrainT2_eq_zero, add_zero, smul_zero]
end FinalAveragedFields

/-! ### 3. Collapsed Fourier Equilibrium -/
section CollapsedFourierEquilibrium
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
  (epsBar : Matrix (Fin 3) (Fin 3) ℝ) (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- Exact Fourier transform of the collapsed force `totalForce` (`eq:der_E_dep_Q_ter`). -/
theorem dispDFT_totalForce (u) (h : Cell N) :
    dispDFT (fun r i ↦ (totalForce hN epsBar lam eps0 u r i : ℂ)) h = (1 / 2 : ℂ) •
      (stressT1Hat epsBar lam eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
        stressT2Hat epsBar lam eps0 u h *ᵥ tetSymbol (qVec N h)) := by
  rw [show (fun r i ↦ (totalForce hN epsBar lam eps0 u r i : ℂ)) = (1 / 2 : ℂ) • ((fun r i ↦
      (subgridForce hN epsBar lam eps0 .one u r i : ℂ)) + fun r i ↦ (subgridForce hN epsBar lam
        eps0 .two u r i : ℂ)) by ext r i; simp [totalForce_apply],
    dispDFT_smul, Pi.smul_apply, dispDFT_add, Pi.add_apply, dispDFT_subgridForce,
    dispDFT_subgridForce]; congr 1
  simp_rw [show (Finset.univ : Finset StrainSubgrid) = {.A, .B} from rfl,
    Finset.sum_pair (by decide : StrainSubgrid.A ≠ StrainSubgrid.B)]
  have hstar_neg : star (fun i ↦ -star (tetSymbol (qVec N h) i)) = -tetSymbol (qVec N h) := by
    ext i; simp
  simp only [tetSubSymbol_A_one, tetSubSymbol_B_one, tetSubSymbol_A_two, tetSubSymbol_B_two,
    hstar_neg, Matrix.mulVec_neg]
  rw [stressT1Hat_eq_subgrid_sum epsBar lam eps0 hN,
    stressT2Hat_eq_subgrid_sum epsBar lam eps0 hN, Matrix.add_mulVec, Matrix.add_mulVec]; abel

private lemma parseval_dispDFT (f g : Cell N → ℂ) :
    ∑ h : Cell N, star (dispDFT f h) * dispDFT g h =
      (cellCard N : ℂ)⁻¹ * ∑ r : Cell N, star (f r) * g r := by
  rw [show ∑ h, star (dispDFT f h) * dispDFT g h = ∑ h, ⟪scDFT f h, scDFT g h⟫_ℂ from
    Finset.sum_congr rfl fun h _ ↦ by rw [dispDFT_apply, dispDFT_apply, smul_eq_mul, smul_eq_mul,
      star_mul', star_star, RCLike.inner_apply', ← RCLike.star_def, mul_mul_mul_comm,
      halfShiftPhase_mul_star, one_mul], sum_inner_scDFT_eq]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply', RCLike.star_def])

/-- Fourier-space Parseval pairing for the directional derivative (`eq:der_E_dep_Q_ter`). -/
theorem totalEnergy_hasDerivAt_eq_fourier (d : ℝ) (u v : Cell N → Fin 3 → ℝ) :
    d ^ 3 * ∑ r : Cell N, ∑ i : Fin 3, totalForce hN epsBar lam eps0 u r i * v r i =
      (cellCard N : ℝ) * d ^ 3 / 2 * (∑ h : Cell N, ∑ i : Fin 3,
        (∑ j : Fin 3, star (stressT1Hat epsBar lam eps0 u h i j) * tetSymbol (qVec N h) j -
          ∑ j : Fin 3, star (stressT2Hat epsBar lam eps0 u h i j) *
            star (tetSymbol (qVec N h) j)) * dispDFT (fun r m ↦ (v r m : ℂ)) h i).re := by
  let fC : Cell N → Fin 3 → ℂ := fun r i ↦ (totalForce hN epsBar lam eps0 u r i : ℂ)
  let vC : Cell N → Fin 3 → ℂ := fun r m ↦ (v r m : ℂ)
  have hterm (h : Cell N) (i : Fin 3) :
      (∑ j, star (stressT1Hat epsBar lam eps0 u h i j) * tetSymbol (qVec N h) j -
        ∑ j, star (stressT2Hat epsBar lam eps0 u h i j) * star (tetSymbol (qVec N h) j)) *
        dispDFT vC h i = 2 * (star (dispDFT fC h i) * dispDFT vC h i) := by
    have hdft := congrFun (dispDFT_totalForce hN epsBar lam eps0 u h) i
    dsimp only [fC]; rw [hdft, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, star_mul',
      show star (1 / 2 : ℂ) = 1 / 2 by norm_num, star_sub]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Pi.star_apply, star_star]; ring
  have hparseval : ∑ h : Cell N, ∑ i : Fin 3, star (dispDFT fC h i) * dispDFT vC h i =
      (cellCard N : ℂ)⁻¹ * ∑ r : Cell N, ∑ i : Fin 3, star (fC r i) * vC r i := by
    rw [Finset.sum_comm]; simp_rw [dispDFT_pi_apply, parseval_dispDFT, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hcard : (cellCard N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cellCard_ne_zero N)
  have hre : (cellCard N : ℂ) * (d : ℂ) ^ 3 / 2 =
      (((cellCard N : ℝ) * d ^ 3 / 2 : ℝ) : ℂ) := by push_cast; rfl
  simpa only [Complex.ofReal_re, hre, Complex.re_ofReal_mul] using congrArg Complex.re (show
    ((d ^ 3 * ∑ r, ∑ i, totalForce hN epsBar lam eps0 u r i * v r i : ℝ) : ℂ) =
      (cellCard N : ℂ) * (d : ℂ) ^ 3 / 2 * ∑ h, ∑ i, (∑ j, star (stressT1Hat epsBar lam eps0 u
        h i j) * tetSymbol (qVec N h) j - ∑ j, star (stressT2Hat epsBar lam eps0 u h i j) *
          star (tetSymbol (qVec N h) j)) * dispDFT vC h i by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, show ((∑ r, ∑ i, totalForce hN epsBar lam eps0 u
      r i * v r i : ℝ) : ℂ) = ∑ r, ∑ i, star (fC r i) * vC r i by simp only [fC, vC,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]]
    simp_rw [hterm, ← Finset.mul_sum, hparseval]; field_simp [hcard])

/-- Equivalence between real-space and collapsed Fourier equilibria
(`eq:Equilibrium_Q_div_bis`). -/
theorem totalForce_eq_zero_iff_collapsed_fourier (u) :
    (∀ r, totalForce hN epsBar lam eps0 u r = 0) ↔
      (∀ h : Cell N, h ≠ 0 →
        stressT1Hat epsBar lam eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
          stressT2Hat epsBar lam eps0 u h *ᵥ tetSymbol (qVec N h) = 0) := by
  let gC : Cell N → Fin 3 → ℂ := fun r i ↦ (totalForce hN epsBar lam eps0 u r i : ℂ)
  refine ⟨fun hr h _ ↦ ?_, fun hF r ↦ ?_⟩
  · have hg0 : gC = 0 := funext fun r ↦ funext fun i ↦
      Complex.ofReal_eq_zero.mpr (congrFun (hr r) i)
    exact (smul_eq_zero.mp ((show dispDFT gC h = 0 by simp [hg0, dispDFT_apply]).symm.trans
      (dispDFT_totalForce hN epsBar lam eps0 u h)).symm).resolve_left (by norm_num)
  · have hF_all : dispDFT gC = 0 := funext fun h ↦ by
      change dispDFT (fun r i ↦ (totalForce hN epsBar lam eps0 u r i : ℂ)) h = 0
      rw [dispDFT_totalForce]; by_cases hh : h = 0; · subst hh; simp
      · rw [hF h hh, smul_zero]
    have hz : gC r = 0 := by rw [← dispIFT_dispDFT gC, hF_all]; ext j; simp [dispIFT_apply]
    exact funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun hz i)
end CollapsedFourierEquilibrium

/-! ### 4. Collapsed Lippmann–Schwinger Equations and Basic-Scheme Equivalence -/
section CollapsedLippmannSchwinger
variable {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]

/-- Constant fields drop out of the collapsed Fourier divergence contraction for all `h`. -/
theorem scDFT_const_mulVec_star_tetSymbol (A : Matrix (Fin 3) (Fin 3) ℂ) (h : Cell N) :
    scDFT (fun _ : Cell N ↦ A) h *ᵥ star (tetSymbol (qVec N h)) = 0 := by
  by_cases h0 : h = 0 <;> [subst h0; rw [scDFT_const]] <;> simp [*]
theorem scDFT_const_mulVec_tetSymbol (A : Matrix (Fin 3) (Fin 3) ℂ) (h : Cell N) :
    scDFT (fun _ : Cell N ↦ A) h *ᵥ tetSymbol (qVec N h) = 0 := by
  by_cases h0 : h = 0 <;> [subst h0; rw [scDFT_const]] <;> simp [*]

private lemma applyMatrixComplex_add (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (A B : Matrix (Fin 3) (Fin 3) ℂ) : Elasticity.applyMatrixComplex lam0 (A + B) =
      Elasticity.applyMatrixComplex lam0 A + Elasticity.applyMatrixComplex lam0 B := by
  ext i j; simp [Elasticity.applyMatrixComplex_apply, mul_add, Finset.sum_add_distrib]

private lemma applyMatrixComplex_symmProd_mulVec_helper
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (d uHat : Fin 3 → ℂ) (i : Fin 3) :
    (Elasticity.applyMatrixComplex lam0 (symmProd d uHat) *ᵥ star d) i = ∑ m : Fin 3,
      (∑ j : Fin 3, ∑ l : Fin 3, star (d j) * (lam0 i j m l : ℂ) * d l) * uHat m := by
  have hmin (j : Fin 3) : ∑ m, ∑ l, (lam0 i j m l : ℂ) * ((1 / 2 : ℂ) * (d m * uHat l)) *
      star (d j) = ∑ m, ∑ l, (lam0 i j m l : ℂ) * ((1 / 2 : ℂ) * (d l * uHat m)) * star (d j) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [(Elasticity.hasMinorSymm_iff.mp hlam0 i j m l).2])
  rw [Matrix.mulVec, dotProduct]; simp_rw [Pi.star_apply, Elasticity.applyMatrixComplex_apply,
    Finset.sum_mul, symmProd_apply, mul_add, add_mul, Finset.sum_add_distrib, hmin,
    ← Finset.sum_add_distrib]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma applyMatrixComplex_symmProd_collapsed
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (hlam0 : Elasticity.HasMinorSymm lam0)
    (q : Fin 3 → ℝ) (uHat : Fin 3 → ℂ) :
    Elasticity.applyMatrixComplex lam0 (symmProd (tetSymbol q) uHat) *ᵥ star (tetSymbol q) +
      Elasticity.applyMatrixComplex lam0
        (symmProd (fun i ↦ star (tetSymbol q i)) uHat) *ᵥ tetSymbol q =
      (tetInvGreen lam0 q).map Complex.ofReal *ᵥ uHat := by
  ext i
  have h2 := applyMatrixComplex_symmProd_mulVec_helper hlam0 (fun j ↦ star (tetSymbol q j)) uHat i
  rw [show star (fun j ↦ star (tetSymbol q j)) = tetSymbol q from by ext j; simp] at h2
  rw [Pi.add_apply, applyMatrixComplex_symmProd_mulVec_helper hlam0, h2, Matrix.mulVec,
    dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← add_mul]; congr 1
  rw [tetInvGreen_eq_subgrid_sum lam0 .one q i m, show (Finset.univ : Finset StrainSubgrid) =
    {.A, .B} from rfl, Finset.sum_pair (by decide)]
  simp only [tetSubSymbol_A_one, tetSubSymbol_B_one, star_neg, star_star, neg_mul, mul_neg,
    neg_neg]

private lemma map_ofReal_mul_eq_one {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A * B = 1) :
    A.map Complex.ofReal * B.map Complex.ofReal = 1 := by
  ext i j; simpa only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Matrix.one_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M i j : ℂ)) h
private lemma tetGreen_mul_tetInvGreen_complex {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0) :
    (tetGreen lam0 q).map Complex.ofReal * (tetInvGreen lam0 q).map Complex.ofReal = 1 :=
  map_ofReal_mul_eq_one (tetGreen_mul_tetInvGreen lam0 hq (det_tetInvGreen_ne_zero hellip hq))
private lemma tetInvGreen_mul_tetGreen_complex {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q : Fin 3 → ℝ} (hq : tetSymbol q ≠ 0) :
    (tetInvGreen lam0 q).map Complex.ofReal * (tetGreen lam0 q).map Complex.ofReal = 1 :=
  map_ofReal_mul_eq_one (by rw [tetGreen_eq_inv lam0 hq,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_tetInvGreen_ne_zero hellip hq))])

private lemma collapsed_stress_div_eq_pol_div_add (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)
    (hlam0 : Elasticity.HasMinorSymm lam0) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    stressT1Hat epsBar lam eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
        stressT2Hat epsBar lam eps0 u h *ᵥ tetSymbol (qVec N h) =
      (polT1Hat epsBar lam lam0 eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
          polT2Hat epsBar lam lam0 eps0 u h *ᵥ tetSymbol (qVec N h)) +
        (tetInvGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
          dispDFT (fun r i ↦ (u r i : ℂ)) h := by
  have ht (f g : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (hg : ∀ r, f r = epsBar + g r) :
      scDFT (fun r ↦ (f r).map Complex.ofReal) h = scDFT (fun _ ↦ epsBar.map Complex.ofReal) h +
        scDFT (fun r ↦ (g r).map Complex.ofReal) h := by
    rw [← Pi.add_apply, ← scDFT_add]; congr 1; ext r a b; simp [hg r]
  have hs1 : stressT1Hat epsBar lam eps0 u h = polT1Hat epsBar lam lam0 eps0 u h +
      Elasticity.applyMatrixComplex lam0 (scDFT (fun _ ↦ epsBar.map Complex.ofReal) h) +
      Elasticity.applyMatrixComplex lam0
        (symmProd (tetSymbol (qVec N h)) (dispDFT (fun r i ↦ (u r i : ℂ)) h)) := by
    rw [add_assoc, ← applyMatrixComplex_add, ← scDFT_fluctStrainT1,
      ← ht _ _ (totalStrainT1_apply epsBar u), polT1Hat_eq, sub_add_cancel]
  have hs2 : stressT2Hat epsBar lam eps0 u h = polT2Hat epsBar lam lam0 eps0 u h +
      Elasticity.applyMatrixComplex lam0 (scDFT (fun _ ↦ epsBar.map Complex.ofReal) h) +
      Elasticity.applyMatrixComplex lam0 (symmProd (fun i ↦ -star (tetSymbol (qVec N h) i))
        (dispDFT (fun r i ↦ (u r i : ℂ)) h)) := by
    rw [add_assoc, ← applyMatrixComplex_add, ← scDFT_fluctStrainT2,
      ← ht _ _ (totalStrainT2_apply epsBar u), polT2Hat_eq, sub_add_cancel]
  have hneg : Elasticity.applyMatrixComplex lam0 (symmProd (fun i ↦ -star (tetSymbol (qVec N h)
      i)) (dispDFT (fun r i ↦ (u r i : ℂ)) h)) = -Elasticity.applyMatrixComplex lam0
      (symmProd (fun i ↦ star (tetSymbol (qVec N h) i)) (dispDFT (fun r i ↦ (u r i : ℂ)) h)) := by
    ext i j; simp only [Matrix.neg_apply, Elasticity.applyMatrixComplex_apply, symmProd_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs1, hs2, hneg, ← sub_eq_add_neg, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.add_mulVec, ← scDFT_applyMatrixComplex, scDFT_const_mulVec_star_tetSymbol,
    scDFT_const_mulVec_tetSymbol, add_zero, add_zero, ← applyMatrixComplex_symmProd_collapsed
    hlam0]; abel

/-- Cancellation identity (`eq:basic_scheme_dep_2`). -/
theorem tetGreen_apply_inv_cancel {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (q : Fin 3 → ℝ) (uHat : Fin 3 → ℂ) (hu : tetSymbol q = 0 → uHat = 0) :
    (tetGreen lam0 q).map Complex.ofReal *ᵥ
        (Elasticity.applyMatrixComplex lam0 (symmProd (tetSymbol q) uHat) *ᵥ star (tetSymbol q) +
          Elasticity.applyMatrixComplex lam0
            (symmProd (fun i ↦ star (tetSymbol q i)) uHat) *ᵥ tetSymbol q) = uHat := by
  by_cases hq : tetSymbol q = 0
  · simp [hq, hu hq, tetGreen_def]
  · rw [applyMatrixComplex_symmProd_collapsed hlam0, Matrix.mulVec_mulVec,
      tetGreen_mul_tetInvGreen_complex hellip hq, Matrix.one_mulVec]

section WithFieldParams
variable (hN : ∀ i, Even (N i)) (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
  (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
  {lam0 : Elasticity.FourthOrderTensor (Fin 3)} (eps0 : Cell N → Matrix (Fin 3) (Fin 3) ℝ)

/-- Collapsed inverse Lippmann–Schwinger equation (`eq:Lippmann_Schwinger_u_inverse`). -/
theorem collapsed_lippmannSchwinger_inv (hlam0 : Elasticity.HasMinorSymm lam0)
    {u : Cell N → Fin 3 → ℝ} (heq : ∀ r, totalForce hN epsBar lam eps0 u r = 0) (h : Cell N) :
    (tetInvGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ dispDFT (fun r i ↦ (u r i : ℂ)) h =
      -(polT1Hat epsBar lam lam0 eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
        polT2Hat epsBar lam lam0 eps0 u h *ᵥ tetSymbol (qVec N h)) := by
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← collapsed_stress_div_eq_pol_div_add epsBar lam eps0 hlam0 u h]
  by_cases h0 : h = 0; · subst h0; simp
  · exact (totalForce_eq_zero_iff_collapsed_fourier hN epsBar lam eps0 u).mp heq h h0

/-- Equivalence between collapsed equilibrium and the direct Lippmann–Schwinger equation
(`eq:Lippmann_Schwinger_u_direct`). -/
theorem collapsed_lippmannSchwinger_direct_iff (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {u : Cell N → Fin 3 → ℝ} (hu0 : dispDFT (fun r i ↦ (u r i : ℂ)) 0 = 0)
    (hupi : dispDFT (fun r i ↦ (u r i : ℂ)) (piMode N) = 0) :
    (∀ r, totalForce hN epsBar lam eps0 u r = 0) ↔
      (∀ h : Cell N, dispDFT (fun r i ↦ (u r i : ℂ)) h =
        -(tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
          (polT1Hat epsBar lam lam0 eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
            polT2Hat epsBar lam lam0 eps0 u h *ᵥ tetSymbol (qVec N h))) := by
  refine ⟨fun heq h ↦ ?_, fun hls ↦ (totalForce_eq_zero_iff_collapsed_fourier _ _ _ _ _).mpr
      fun h h0 ↦ ?_⟩
  · by_cases h0 : h = 0; · subst h0; rw [hu0, qVec_zero, tetGreen_zero]; simp
    by_cases hpi : h = piMode N; · subst hpi; rw [hupi, tetGreen_piMode lam0 hN]; simp
    have hq : tetSymbol (qVec N h) ≠ 0 :=
      fun hz ↦ ((tetSymbol_qVec_eq_zero_iff N hN h).mp hz).elim h0 hpi
    rw [← Matrix.one_mulVec (dispDFT (fun r i ↦ (u r i : ℂ)) h),
      ← tetGreen_mul_tetInvGreen_complex hellip hq, ← Matrix.mulVec_mulVec,
      collapsed_lippmannSchwinger_inv hN epsBar lam eps0 hlam0 heq h,
      Matrix.mulVec_neg, Matrix.neg_mulVec]
  · by_cases hpi : h = piMode N; · subst hpi; simp [tetSymbol_piMode N hN]
    have hq : tetSymbol (qVec N h) ≠ 0 :=
      fun hz ↦ ((tetSymbol_qVec_eq_zero_iff N hN h).mp hz).elim h0 hpi
    rw [collapsed_stress_div_eq_pol_div_add epsBar lam eps0 hlam0 u h, hls h, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, tetInvGreen_mul_tetGreen_complex hellip hq,
      Matrix.one_mulVec, add_neg_cancel]

include hN in
/-- Equivalence between polarization-based and stress-based basic updates
(`eq:basic_scheme_dep_1`, `eq:basic_scheme_dep_2`). -/
theorem depPolarizationUpdate_eq_depStressUpdate (hlam0 : Elasticity.HasMinorSymm lam0)
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {u : Cell N → Fin 3 → ℝ} (hu0 : dispDFT (fun r i ↦ (u r i : ℂ)) 0 = 0)
    (hupi : dispDFT (fun r i ↦ (u r i : ℂ)) (piMode N) = 0) (h : Cell N) :
    -(tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
        (polT1Hat epsBar lam lam0 eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
          polT2Hat epsBar lam lam0 eps0 u h *ᵥ tetSymbol (qVec N h)) =
      dispDFT (fun r i ↦ (u r i : ℂ)) h -
        (tetGreen lam0 (qVec N h)).map Complex.ofReal *ᵥ
          (stressT1Hat epsBar lam eps0 u h *ᵥ star (tetSymbol (qVec N h)) -
            stressT2Hat epsBar lam eps0 u h *ᵥ tetSymbol (qVec N h)) := by
  have huq : tetSymbol (qVec N h) = 0 → dispDFT (fun r i ↦ (u r i : ℂ)) h = 0 := fun hz ↦ by
    rcases (tetSymbol_qVec_eq_zero_iff N hN h).mp hz with rfl | rfl <;> assumption
  have hdiv := collapsed_stress_div_eq_pol_div_add epsBar lam eps0 hlam0 u h
  rw [← applyMatrixComplex_symmProd_collapsed hlam0] at hdiv
  rw [eq_sub_of_add_eq hdiv.symm, Matrix.neg_mulVec, Matrix.mulVec_sub, neg_sub,
    tetGreen_apply_inv_cancel hlam0 hellip (qVec N h) _ huq]
end WithFieldParams
end CollapsedLippmannSchwinger
end Papers.arxiv_2405_11168
