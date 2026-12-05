module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2406_12855.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Core Symmetry and Shared Helpers for Spin Field Ansatz Solutions

This module formalizes the normal volume-element discrete symmetry $H \mapsto -H$, local planar
rotation solutions to the Killing spin field equation in Section 3 of Shou-Jyun Zou, *Moving frame
and spin field representations of submanifolds in flat space*, together with shared Clifford
calculus and bivector algebra lemmas used by the Type 1 and Type 2 spin field ansatz modules.

## Main declarations

- `normalVolumeElement`: the normal-space volume element $\hat{e}_4\hat{e}_5\cdots\hat{e}_9$,
  which anticommutes with normal generators, commutes with tangent generators, and maps any
  Killing spin field solution with extrinsic curvature $H$ to one with $-H$.
- `planeRotationSpin`, `normalPlaneRotationA`: local planar rotation spin fields
  $\cos(\theta/2) + \sin(\theta/2)\hat{e}_I\hat{e}_J$ and their flat normal gauge fields.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`
  Section 3 (intro), `arXiv:2406.12855v1`.

## Formalization notes

None in Section 3 (intro).
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

/-! ### Sum and Algebraic Helpers -/

private theorem sum_univ_congr {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {f g : ι → M} (h : ∀ i, f i = g i) : ∑ i : ι, f i = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ ↦ h i

private theorem sum_erase_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommMonoid M] (fn : ι → ι → M) :
    ∑ i : ι, ∑ j ∈ Finset.univ.erase i, fn i j = ∑ i : ι, ∑ j : ι, if j = i then 0 else fn i j :=
  sum_univ_congr fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else fn i j)
      (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

private theorem sum_split_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommMonoid M] (fn : ι → ι → M) :
    ∑ i : ι, ∑ j : ι, fn i j =
      ∑ i : ι, fn i i + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, fn i j := by
  rw [← Finset.sum_add_distrib]
  exact sum_univ_congr fun i ↦ by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]

theorem ansatzSumIteTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] {a b : ι} (hab : a ≠ b) (f g : ι → M) :
    (∑ x : ι, if x = a then f x else if x = b then g x else 0) = f a + g b := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
      (if x = a then f x else if x = b then g x else 0) = 0 := Finset.sum_eq_zero fun x hx ↦ by
    simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
  simp [hrest, hab.symm]

theorem ansatzSumPairAntidiagSmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [Module ℝ M] {i j : ι} (hij : i ≠ j) (g : ι → ι → M) :
    (∑ a : ι, ∑ b : ι,
      (if a = i ∧ b = j then (1 : ℝ) else if a = j ∧ b = i then -1 else 0) • g a b) =
    g i j - g j i := by
  have hinner : ∀ a : ι, (∑ b : ι,
      (if a = i ∧ b = j then (1 : ℝ) else if a = j ∧ b = i then -1 else 0) • g a b) =
      if a = i then g i j else if a = j then -g j i else 0 := fun a ↦ by
    by_cases h1 : a = i
    · subst h1; simp [hij]
    · by_cases h2 : a = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [hinner, ansatzSumIteTwo hij, sub_eq_add_neg]

private noncomputable def leftMulCLM (c : Cl19) :
    (Finset (Fin 10) → ℝ) →L[ℝ] (Finset (Fin 10) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ multivectorCoords (c * multivectorCoords.symm v)
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by simp [Algebra.mul_smul_comm] }

theorem ansatzDifferentiableClAtAdd {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    DifferentiableClAt (fun y ↦ ψ₁ y + ψ₂ y) x := by
  rw [differentiableClAt_iff] at h₁ h₂ ⊢; simpa [map_add] using h₁.add h₂

theorem ansatzDifferentiableClAtSmulConst {c : (Fin 4 → ℝ) → ℝ} (v : Cl19) {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c x) : DifferentiableClAt (fun y ↦ c y • v) x := by
  rw [differentiableClAt_iff]; simpa [map_smul] using hc.smul_const (multivectorCoords v)

theorem ansatzDifferentiableClAtAlgebraMap {c : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c x) : DifferentiableClAt (fun y ↦ algebraMap ℝ Cl19 (c y)) x := by
  have h : (fun y ↦ algebraMap ℝ Cl19 (c y)) = fun y ↦ c y • (1 : Cl19) := by
    ext y; rw [Algebra.algebraMap_eq_smul_one]
  rw [h]; exact ansatzDifferentiableClAtSmulConst (1 : Cl19) hc

private theorem differentiableClAt_const_mul (c : Cl19) {ψ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (hψ : DifferentiableClAt ψ x) : DifferentiableClAt (fun y ↦ c * ψ y) x := by
  rw [differentiableClAt_iff] at hψ ⊢
  have hcomp : (fun y ↦ multivectorCoords (c * ψ y)) =
      leftMulCLM c ∘ (fun y ↦ multivectorCoords (ψ y)) := by ext y; simp [leftMulCLM]
  rw [hcomp]; exact (leftMulCLM c).differentiableAt.comp x hψ

theorem ansatzDifferentiableClAtSum {ι : Type*} (s : Finset ι)
    {ψ : ι → (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ} (hψ : ∀ i ∈ s, DifferentiableClAt (ψ i) x) :
    DifferentiableClAt (fun y ↦ ∑ i ∈ s, ψ i y) x := by
  rw [differentiableClAt_iff]; simp only [map_sum]
  exact DifferentiableAt.fun_sum fun i hi ↦ (differentiableClAt_iff (ψ i) x).mp (hψ i hi)

private theorem partialCl_add (alpha : Fin 4) {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    partialCl alpha (fun y ↦ ψ₁ y + ψ₂ y) x = partialCl alpha ψ₁ x + partialCl alpha ψ₂ x := by
  rw [differentiableClAt_iff] at h₁ h₂
  rw [partialCl_def, partialCl_def, partialCl_def, ← map_add]; congr 1
  have hfun : (fun y ↦ multivectorCoords (ψ₁ y + ψ₂ y)) =
      (fun y ↦ multivectorCoords (ψ₁ y)) + (fun y ↦ multivectorCoords (ψ₂ y)) := by ext y; simp
  rw [hfun, fderiv_add h₁ h₂]; rfl

private theorem partialCl_smul_const (alpha : Fin 4) {c : (Fin 4 → ℝ) → ℝ} (v : Cl19)
    {x : Fin 4 → ℝ} (hc : DifferentiableAt ℝ c x) :
    partialCl alpha (fun y ↦ c y • v) x = fderiv ℝ c x (Pi.single alpha 1) • v := by
  rw [partialCl_def]
  have hfun : (fun y ↦ multivectorCoords (c y • v)) = fun y ↦ c y • multivectorCoords v := by
    ext y; simp
  rw [hfun, fderiv_smul_const hc, ContinuousLinearMap.smulRight_apply, map_smul,
    LinearEquiv.symm_apply_apply]

private theorem partialCl_algebraMap (alpha : Fin 4) {c : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c x) :
    partialCl alpha (fun y ↦ algebraMap ℝ Cl19 (c y)) x =
      algebraMap ℝ Cl19 (fderiv ℝ c x (Pi.single alpha 1)) := by
  have h : (fun y ↦ algebraMap ℝ Cl19 (c y)) = fun y ↦ c y • (1 : Cl19) := by
    ext y; rw [Algebra.algebraMap_eq_smul_one]
  rw [h, partialCl_smul_const alpha (1 : Cl19) hc, Algebra.algebraMap_eq_smul_one]

private theorem partialCl_const_mul (alpha : Fin 4) (c : Cl19) {ψ : (Fin 4 → ℝ) → Cl19}
    {x : Fin 4 → ℝ} (hψ : DifferentiableClAt ψ x) :
    partialCl alpha (fun y ↦ c * ψ y) x = c * partialCl alpha ψ x := by
  rw [differentiableClAt_iff] at hψ
  have hcomp : (fun y ↦ multivectorCoords (c * ψ y)) =
      leftMulCLM c ∘ (fun y ↦ multivectorCoords (ψ y)) := by ext y; simp [leftMulCLM]
  rw [partialCl_def, partialCl_def, hcomp, fderiv_comp x (leftMulCLM c).differentiableAt hψ,
    (leftMulCLM c).fderiv, ContinuousLinearMap.comp_apply]
  change multivectorCoords.symm (multivectorCoords (c * multivectorCoords.symm
      (fderiv ℝ (fun y ↦ multivectorCoords (ψ y)) x (Pi.single alpha 1)))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem partialCl_sum (alpha : Fin 4) {ι : Type*} (s : Finset ι)
    {ψ : ι → (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ} (hψ : ∀ i ∈ s, DifferentiableClAt (ψ i) x) :
    partialCl alpha (fun y ↦ ∑ i ∈ s, ψ i y) x = ∑ i ∈ s, partialCl alpha (ψ i) x := by
  rw [partialCl_def]
  simp only [map_sum, fderiv_fun_sum fun i hi ↦ (differentiableClAt_iff (ψ i) x).mp (hψ i hi),
    FunLike.coe_sum, Finset.sum_apply, partialCl_def]

theorem ansatzPartialClScalarAddSumSmul {ι : Type*} [Fintype ι]
    {f : (Fin 4 → ℝ) → ℝ} {g : (Fin 4 → ℝ) → ι → ℝ} (B : ι → Cl19) {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i, DifferentiableAt ℝ (fun y ↦ g y i) x)
    (alpha : Fin 4) :
    partialCl alpha (fun y ↦ algebraMap ℝ Cl19 (f y) + ∑ i, g y i • B i) x =
      algebraMap ℝ Cl19 (fderiv ℝ f x (Pi.single alpha 1)) +
        ∑ i, fderiv ℝ (fun y ↦ g y i) x (Pi.single alpha 1) • B i := by
  rw [partialCl_add alpha (ansatzDifferentiableClAtAlgebraMap hf)
      (ansatzDifferentiableClAtSum Finset.univ fun i _ ↦
        ansatzDifferentiableClAtSmulConst _ (hg i)),
    partialCl_algebraMap alpha hf,
    partialCl_sum alpha Finset.univ fun i _ ↦ ansatzDifferentiableClAtSmulConst _ (hg i)]
  congr 1; exact sum_univ_congr fun i ↦ partialCl_smul_const alpha _ (hg i)

theorem ansatzMultivectorCoordsOne : multivectorCoords (1 : Cl19) = Pi.single ∅ 1 := by
  rw [multivectorCoords_def]; dsimp only [LinearEquiv.trans_apply]
  let _ : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have h1 : (equivExterior minkowskiForm) (1 : Cl19) =
      (Pi.basisFun ℝ (Fin 10)).ExteriorAlgebra ∅ := by
    rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp
  rw [h1]; ext s; simp [Pi.single_apply, eq_comm]

theorem ansatzMultivectorCoordsEHatMulEHatOfLt {I J : Fin 10} (hIJ : I < J) :
    multivectorCoords (eHat I * eHat J) = Pi.single {I, J} 1 := by
  rw [multivectorCoords_def]; dsimp only [LinearEquiv.trans_apply]
  let _ : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have h1 : (equivExterior minkowskiForm) (eHat I * eHat J) =
      (Pi.basisFun ℝ (Fin 10)).ExteriorAlgebra {I, J} := by
    rw [TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 10)) hIJ,
      ← equivExterior_bivector (Q := minkowskiForm)]
    simp only [Pi.basisFun_apply]; rw [bivector_eq_ι_mul_ι_of_isOrtho (Q := minkowskiForm)
      (minkowskiForm_isOrtho_single hIJ.ne)]; simp [eHat_def]
  rw [h1]; ext s; simp [Pi.single_apply, eq_comm]

theorem ansatzMultivectorCoordsEHatQuadOfLt {I J K L : Fin 10}
    (hIJ : I < J) (hJK : J < K) (hKL : K < L) :
    multivectorCoords (eHat I * eHat J * eHat K * eHat L) = Pi.single {I, J, K, L} 1 := by
  rw [multivectorCoords_def]; dsimp only [LinearEquiv.trans_apply]
  let _ : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let l : List (Fin 10 → ℝ) := [Pi.single I 1, Pi.single J 1, Pi.single K 1, Pi.single L 1]
  have hl : l.Pairwise minkowskiForm.IsOrtho := by
    simp [l, minkowskiForm_isOrtho_single, hIJ.ne, hJK.ne, hKL.ne, (hIJ.trans hJK).ne,
      (hJK.trans hKL).ne, ((hIJ.trans hJK).trans hKL).ne]
  have hprod : (l.map (ι minkowskiForm)).prod = eHat I * eHat J * eHat K * eHat L := by
    simp [l, eHat_def, mul_assoc]
  have hsort : ({I, J, K, L} : Finset (Fin 10)).sort (· ≤ ·) = [I, J, K, L] := by
    have hperm : List.Perm (({I, J, K, L} : Finset (Fin 10)).sort (· ≤ ·)) [I, J, K, L] := by
      apply Multiset.coe_eq_coe.mp; rw [Finset.sort_eq]
      simp only [Finset.insert_val_of_notMem, hIJ.ne, hJK.ne, hKL.ne, (hIJ.trans hJK).ne,
        (hJK.trans hKL).ne, ((hIJ.trans hJK).trans hKL).ne, Finset.mem_insert,
        Finset.mem_singleton, or_self, not_false_eq_true]; rfl
    exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _)
      (by simp [List.pairwise_cons, hIJ.le, hJK.le, hKL.le, (hIJ.trans hJK).le,
        ((hIJ.trans hJK).trans hKL).le, (hJK.trans hKL).le])
  have h1 : (equivExterior minkowskiForm) (eHat I * eHat J * eHat K * eHat L) =
      (Pi.basisFun ℝ (Fin 10)).ExteriorAlgebra {I, J, K, L} := by
    rw [← hprod, equivExterior_prod_map_ι_of_pairwise_isOrtho (Q := minkowskiForm) hl,
      Module.Basis.exteriorAlgebra_eq_prod_map_sort, hsort]; simp [l]
  rw [h1]; ext s; simp [Pi.single_apply, eq_comm]

/-! ### Normal Volume-Element Symmetry (Section 3) -/

/-- The normal-space volume element $\hat{e}_4 \hat{e}_5 \hat{e}_6 \hat{e}_7 \hat{e}_8 \hat{e}_9$
in $Cl_{1,9}$. -/
noncomputable def normalVolumeElement : Cl19 :=
  eHat (normalIdx 0) * eHat (normalIdx 1) * eHat (normalIdx 2) *
    eHat (normalIdx 3) * eHat (normalIdx 4) * eHat (normalIdx 5)

/-- Defining formula for `normalVolumeElement`. -/
theorem normalVolumeElement_def :
    normalVolumeElement = eHat (normalIdx 0) * eHat (normalIdx 1) * eHat (normalIdx 2) *
        eHat (normalIdx 3) * eHat (normalIdx 4) * eHat (normalIdx 5) := by
  unfold normalVolumeElement; rfl

/-- `normalVolumeElement` commutes with every tangent Clifford generator $\hat{e}_\mu$. -/
theorem normalVolumeElement_mul_eHat_tangent (mu : Fin 4) :
    normalVolumeElement * eHat (tangentIdx mu) = eHat (tangentIdx mu) * normalVolumeElement := by
  have hswap : ∀ i : Fin 6,
      eHat (normalIdx i) * eHat (tangentIdx mu) = -(eHat (tangentIdx mu) * eHat (normalIdx i)) :=
    fun i ↦ eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx i mu)
  have hswap1 : ∀ (i : Fin 6) (b : Cl19),
      eHat (normalIdx i) * (eHat (tangentIdx mu) * b) =
        -(eHat (tangentIdx mu) * (eHat (normalIdx i) * b)) := fun i b ↦ by
    rw [← mul_assoc, hswap i, neg_mul, mul_assoc]
  rw [normalVolumeElement_def]; simp only [mul_assoc]
  simp only [hswap 5, hswap1 4, hswap1 3, hswap1 2, hswap1 1, hswap1 0, mul_neg, neg_neg]

/-- `normalVolumeElement` anticommutes with every normal Clifford generator $\hat{e}_i$. -/
theorem normalVolumeElement_mul_eHat_normal (i : Fin 6) :
    normalVolumeElement * eHat (normalIdx i) = -(eHat (normalIdx i) * normalVolumeElement) := by
  have hanti : ∀ a b : Fin 6, a ≠ b →
      eHat (normalIdx a) * eHat (normalIdx b) = -(eHat (normalIdx b) * eHat (normalIdx a)) :=
    fun a b hab ↦ eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hab)
  have hsq : ∀ a : Fin 6, eHat (normalIdx a) * eHat (normalIdx a) = 1 := fun a ↦ by
    rw [eHat_mul_self, eta_normalIdx, map_one]
  have hcomm : ∀ a b c : Fin 6, a ≠ b → a ≠ c →
      (eHat (normalIdx b) * eHat (normalIdx c)) * eHat (normalIdx a) =
        eHat (normalIdx a) * (eHat (normalIdx b) * eHat (normalIdx c)) := fun a b c hab hac ↦ by
    rw [mul_assoc, hanti c a hac.symm, mul_neg, ← mul_assoc, hanti b a hab.symm, neg_mul, neg_neg,
      mul_assoc]
  have hcomm_r : ∀ (a b c : Fin 6) (d : Cl19), a ≠ b → a ≠ c →
      (eHat (normalIdx b) * eHat (normalIdx c)) * (eHat (normalIdx a) * d) =
        eHat (normalIdx a) * ((eHat (normalIdx b) * eHat (normalIdx c)) * d) :=
    fun a b c d hab hac ↦ by rw [← mul_assoc, hcomm a b c hab hac, mul_assoc]
  have hflip1 : ∀ a b : Fin 6, a ≠ b →
      (eHat (normalIdx a) * eHat (normalIdx b)) * eHat (normalIdx a) =
        -(eHat (normalIdx a) * (eHat (normalIdx a) * eHat (normalIdx b))) := fun a b hab ↦ by
    rw [mul_assoc, hanti b a hab.symm, mul_neg, ← mul_assoc]
  have hflip1_r : ∀ (a b : Fin 6) (d : Cl19), a ≠ b →
      (eHat (normalIdx a) * eHat (normalIdx b)) * (eHat (normalIdx a) * d) =
        -(eHat (normalIdx a) * ((eHat (normalIdx a) * eHat (normalIdx b)) * d)) :=
    fun a b d hab ↦ by rw [← mul_assoc, hflip1 a b hab, neg_mul, mul_assoc]
  have hflip2 : ∀ a b : Fin 6, a ≠ b →
      (eHat (normalIdx a) * eHat (normalIdx b)) * eHat (normalIdx b) =
        -(eHat (normalIdx b) * (eHat (normalIdx a) * eHat (normalIdx b))) := fun a b hab ↦ by
    calc (eHat (normalIdx a) * eHat (normalIdx b)) * eHat (normalIdx b)
        = eHat (normalIdx a) * (eHat (normalIdx b) * eHat (normalIdx b)) := mul_assoc _ _ _
      _ = eHat (normalIdx a) := by rw [hsq b, mul_one]
      _ = (eHat (normalIdx b) * eHat (normalIdx b)) * eHat (normalIdx a) := by rw [hsq b, one_mul]
      _ = eHat (normalIdx b) * (eHat (normalIdx b) * eHat (normalIdx a)) := mul_assoc _ _ _
      _ = -(eHat (normalIdx b) * (eHat (normalIdx a) * eHat (normalIdx b))) := by
            rw [hanti b a hab.symm, mul_neg]
  have hflip2_r : ∀ (a b : Fin 6) (d : Cl19), a ≠ b →
      (eHat (normalIdx a) * eHat (normalIdx b)) * (eHat (normalIdx b) * d) =
        -(eHat (normalIdx b) * ((eHat (normalIdx a) * eHat (normalIdx b)) * d)) :=
    fun a b d hab ↦ by rw [← mul_assoc, hflip2 a b hab, neg_mul, mul_assoc]
  have hgroup : normalVolumeElement = (eHat (normalIdx 0) * eHat (normalIdx 1)) *
      ((eHat (normalIdx 2) * eHat (normalIdx 3)) * (eHat (normalIdx 4) * eHat (normalIdx 5))) := by
    rw [normalVolumeElement_def]; simp only [mul_assoc]
  have hcases : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  rw [hgroup, mul_assoc (eHat (normalIdx 0) * eHat (normalIdx 1)),
    mul_assoc (eHat (normalIdx 2) * eHat (normalIdx 3))]
  rcases hcases i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hcomm 0 4 5 (by decide) (by decide), hcomm_r 0 2 3 _ (by decide) (by decide),
      hflip1_r 0 1 _ (by decide)]
  · rw [hcomm 1 4 5 (by decide) (by decide), hcomm_r 1 2 3 _ (by decide) (by decide),
      hflip2_r 0 1 _ (by decide)]
  · rw [hcomm 2 4 5 (by decide) (by decide), hflip1_r 2 3 _ (by decide), mul_neg,
      hcomm_r 2 0 1 _ (by decide) (by decide)]
  · rw [hcomm 3 4 5 (by decide) (by decide), hflip2_r 2 3 _ (by decide), mul_neg,
      hcomm_r 3 0 1 _ (by decide) (by decide)]
  · rw [hflip1 4 5 (by decide), mul_neg, mul_neg,
      hcomm_r 4 2 3 _ (by decide) (by decide), hcomm_r 4 0 1 _ (by decide) (by decide)]
  · rw [hflip2 4 5 (by decide), mul_neg, mul_neg,
      hcomm_r 5 2 3 _ (by decide) (by decide), hcomm_r 5 0 1 _ (by decide) (by decide)]

/-- Conjugating `killingBivector` by `normalVolumeElement` flips the sign of $H$. -/
theorem normalVolumeElement_mul_killingBivector
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) :
    normalVolumeElement * killingBivector omega H A x alpha =
      killingBivector omega (-H) A x alpha * normalVolumeElement := by
  rw [killingBivector_def, killingBivector_def, mul_add, mul_add, add_mul, add_mul]; congr 1
  · congr 1
    · simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact sum_univ_congr fun nu ↦ sum_univ_congr fun sigma ↦ by
        rw [← mul_assoc, normalVolumeElement_mul_eHat_tangent, mul_assoc,
          normalVolumeElement_mul_eHat_tangent, ← mul_assoc]
    · simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact sum_univ_congr fun nu ↦ sum_univ_congr fun i ↦ by
        simp only [Pi.neg_apply, neg_smul]
        rw [← mul_assoc, normalVolumeElement_mul_eHat_tangent, mul_assoc,
          normalVolumeElement_mul_eHat_normal, mul_neg, smul_neg, ← mul_assoc]
  · simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1; exact sum_univ_congr fun i ↦ sum_univ_congr fun j ↦ by
      rw [← mul_assoc, normalVolumeElement_mul_eHat_normal, neg_mul, mul_assoc,
        normalVolumeElement_mul_eHat_normal, mul_neg, neg_neg, mul_assoc]

/-- Multiplying a Killing spin field solution on the left by `normalVolumeElement` yields a
solution with negated extrinsic curvature $-H$. -/
theorem normalVolumeElement_mul_solves_killingSpinEq
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hψ : SatisfiesKillingSpinEq U ψ omega H A) :
    SatisfiesKillingSpinEq U (fun x ↦ normalVolumeElement * ψ x) omega (-H) A := by
  rw [satisfiesKillingSpinEq_iff] at hψ ⊢
  refine ⟨fun x hx ↦ differentiableClAt_const_mul normalVolumeElement (hψ.1 x hx), ?_⟩
  intro x hx alpha
  rw [partialCl_const_mul alpha normalVolumeElement (hψ.1 x hx), hψ.2 x hx alpha, ← mul_assoc,
    normalVolumeElement_mul_killingBivector, mul_assoc]

/-! ### Plane Rotation Solutions (Section 3) -/

/-- Planar spin rotation $\exp(\frac{1}{2}\theta \hat{e}_I\hat{e}_J) =
\cos(\theta/2) + \sin(\theta/2)\hat{e}_I\hat{e}_J$ in a spacelike plane spanned by
$\hat{e}_I, \hat{e}_J$. -/
noncomputable def planeRotationSpin (I J : Fin 10) (θ : ℝ) : Cl19 :=
  algebraMap ℝ Cl19 (Real.cos (θ / 2)) + Real.sin (θ / 2) • (eHat I * eHat J)

/-- Defining formula for `planeRotationSpin`. -/
theorem planeRotationSpin_def (I J : Fin 10) (θ : ℝ) :
    planeRotationSpin I J θ =
      algebraMap ℝ Cl19 (Real.cos (θ / 2)) + Real.sin (θ / 2) • (eHat I * eHat J) := by
  unfold planeRotationSpin; rfl

theorem ansatzScalarSubMulScalarAdd (f : ℝ) (B : Cl19) :
    (algebraMap ℝ Cl19 f + -B) * (algebraMap ℝ Cl19 f + B) =
      algebraMap ℝ Cl19 (f ^ 2) - B * B := by
  simp only [add_mul, mul_add, Algebra.commutes, neg_mul, ← sq, sub_eq_add_neg, map_pow]
  abel

/-- Normalization $\tilde{\psi}\psi = 1$ for a planar rotation in an orthogonal spacelike plane
($I \neq J$, $\eta_{II} = \eta_{JJ} = 1$). -/
theorem reverse_planeRotationSpin_mul_self {I J : Fin 10} (hIJ : I ≠ J)
    (hI : eta I = 1) (hJ : eta J = 1) (θ : ℝ) :
    reverse (planeRotationSpin I J θ) * planeRotationSpin I J θ = 1 := by
  rw [planeRotationSpin_def, map_add, map_smul, reverse.commutes, reverse_eHat_mul_eHat_of_ne hIJ,
    smul_neg, ansatzScalarSubMulScalarAdd]
  have hsq : (eHat I * eHat J) * (eHat I * eHat J) = -1 := by
    rw [eHat_mul_eHat_sq_of_ne hIJ, hI, hJ, mul_one, map_one]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq, smul_neg, sub_neg_eq_add,
    Algebra.algebraMap_eq_smul_one, ← add_smul, ← sq, Real.cos_sq_add_sin_sq (θ / 2), one_smul]

/-- Normal bundle gauge field $A_\alpha{}^{ij}$ induced by a rotation angle $\theta(x)$ in the
$(\hat{e}_{i_0}, \hat{e}_{j_0})$ normal plane: $A_\alpha{}^{i_0 j_0} = \partial_\alpha \theta$,
$A_\alpha{}^{j_0 i_0} = -\partial_\alpha \theta$, and $0$ otherwise. -/
noncomputable def normalPlaneRotationA (i₀ j₀ : Fin 6) (θ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) : ℝ :=
  if i = i₀ ∧ j = j₀ then fderiv ℝ θ x (Pi.single alpha 1)
  else if i = j₀ ∧ j = i₀ then -(fderiv ℝ θ x (Pi.single alpha 1))
  else 0

/-- Defining formula for `normalPlaneRotationA`. -/
theorem normalPlaneRotationA_def (i₀ j₀ : Fin 6) (θ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) :
    normalPlaneRotationA i₀ j₀ θ x alpha i j =
      if i = i₀ ∧ j = j₀ then fderiv ℝ θ x (Pi.single alpha 1)
      else if i = j₀ ∧ j = i₀ then -(fderiv ℝ θ x (Pi.single alpha 1))
      else 0 := by
  unfold normalPlaneRotationA; rfl

/-- A normal-plane rotation $\psi(x) = \exp(\frac{1}{2}\theta(x)\hat{e}_{i_0}\hat{e}_{j_0})$
solves the Killing spin field equation with $\omega = 0$, $H = 0$, and
$A = \mathrm{normalPlaneRotationA}(i_0, j_0, \theta)$. -/
theorem normalPlaneRotation_solves_killingSpinEq {U : Set (Fin 4 → ℝ)}
    {i₀ j₀ : Fin 6} (hij : i₀ ≠ j₀) {θ : (Fin 4 → ℝ) → ℝ}
    (hθ : ∀ x ∈ U, DifferentiableAt ℝ θ x) :
    SatisfiesKillingSpinEq U (fun x ↦ planeRotationSpin (normalIdx i₀) (normalIdx j₀) (θ x))
      0 0 (normalPlaneRotationA i₀ j₀ θ) := by
  have hhalf : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ θ y / 2) x := fun x hx ↦ by
    simpa only [div_eq_mul_inv] using (hθ x hx).mul_const (2⁻¹ : ℝ)
  have hcos : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ Real.cos (θ y / 2)) x := fun x hx ↦
    Real.differentiable_cos.differentiableAt.comp x (hhalf x hx)
  have hsin : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ Real.sin (θ y / 2)) x := fun x hx ↦
    Real.differentiable_sin.differentiableAt.comp x (hhalf x hx)
  rw [satisfiesKillingSpinEq_iff]
  refine ⟨fun x hx ↦ ansatzDifferentiableClAtAdd (ansatzDifferentiableClAtAlgebraMap (hcos x hx))
    (ansatzDifferentiableClAtSmulConst _ (hsin x hx)), ?_⟩
  intro x hx alpha; let B : Cl19 := eHat (normalIdx i₀) * eHat (normalIdx j₀)
  have hIJ : normalIdx i₀ ≠ normalIdx j₀ := normalIdx_inj.ne.mpr hij
  have hBsq : B * B = -1 := by
    simp only [B]; rw [eHat_mul_eHat_sq_of_ne hIJ, eta_normalIdx, eta_normalIdx, mul_one, map_one]
  have hhalf_fd : HasFDerivAt (fun y ↦ θ y / 2) ((1 / 2 : ℝ) • fderiv ℝ θ x) x := by
    simpa only [div_eq_mul_inv, one_mul] using (hθ x hx).hasFDerivAt.mul_const (2⁻¹ : ℝ)
  have hcos_d : fderiv ℝ (fun y ↦ Real.cos (θ y / 2)) x (Pi.single alpha 1) =
      -(1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2)) := by
    have hc := (Real.hasDerivAt_cos (θ x / 2)).comp_hasFDerivAt x hhalf_fd
    change fderiv ℝ (Real.cos ∘ fun y ↦ θ y / 2) x (Pi.single alpha 1) = _
    rw [hc.fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hsin_d : fderiv ℝ (fun y ↦ Real.sin (θ y / 2)) x (Pi.single alpha 1) =
      1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2) := by
    have hs := (Real.hasDerivAt_sin (θ x / 2)).comp_hasFDerivAt x hhalf_fd
    change fderiv ℝ (Real.sin ∘ fun y ↦ θ y / 2) x (Pi.single alpha 1) = _
    rw [hs.fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hlhs : partialCl alpha (fun y ↦ planeRotationSpin (normalIdx i₀) (normalIdx j₀) (θ y)) x =
      algebraMap ℝ Cl19 (-(1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2))) +
        (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2)) • B := by
    simp only [planeRotationSpin_def]
    rw [partialCl_add alpha (ansatzDifferentiableClAtAlgebraMap (hcos x hx))
        (ansatzDifferentiableClAtSmulConst B (hsin x hx)),
      partialCl_algebraMap alpha (hcos x hx), partialCl_smul_const alpha B (hsin x hx),
      hcos_d, hsin_d]
  have hkb : killingBivector 0 0 (normalPlaneRotationA i₀ j₀ θ) x alpha =
      (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1)) • B := by
    rw [killingBivector_def]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero, zero_add]
    have hterm : ∀ i j : Fin 6,
        normalPlaneRotationA i₀ j₀ θ x alpha i j • (eHat (normalIdx i) * eHat (normalIdx j)) =
        (if i = i₀ ∧ j = j₀ then (1 : ℝ) else if i = j₀ ∧ j = i₀ then -1 else 0) •
          (fderiv ℝ θ x (Pi.single alpha 1) • (eHat (normalIdx i) * eHat (normalIdx j))) :=
      fun i j ↦ by simp only [normalPlaneRotationA_def]; split_ifs <;> simp [neg_smul]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j,
      ansatzSumPairAntidiagSmul hij]
    simp only [B, eHat_mul_eHat_of_ne hIJ.symm, smul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    congr 1; ring
  rw [hlhs, hkb, planeRotationSpin_def]
  calc algebraMap ℝ Cl19 (-(1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2))) +
        (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2)) • B
      = (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.sin (θ x / 2)) • (B * B) +
          (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1) * Real.cos (θ x / 2)) • B := by
        rw [hBsq, Algebra.algebraMap_eq_smul_one]; module
    _ = (1 / 2 * fderiv ℝ θ x (Pi.single alpha 1)) • B *
          (algebraMap ℝ Cl19 (Real.cos (θ x / 2)) + Real.sin (θ x / 2) • B) := by
        simp only [Algebra.algebraMap_eq_smul_one, mul_add, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_smul, mul_one]; rw [add_comm]; congr 1 <;> congr 1 <;> ring

/-- The normal curvature $F_{\alpha\beta}{}^{ij}$ of a normal-plane rotation vanishes identically
when $\theta$ is $C^2$. -/
theorem normalPlaneRotation_normalCurvature_eq_zero
    {i₀ j₀ : Fin 6} (hij : i₀ ≠ j₀) {θ : (Fin 4 → ℝ) → ℝ}
    (hθ : ∀ x, ContDiffAt ℝ 2 θ x) (x : Fin 4 → ℝ) (alpha beta : Fin 4) (i j : Fin 6) :
    normalCurvature (normalPlaneRotationA i₀ j₀ θ) x alpha beta i j = 0 := by
  rw [normalCurvature_def]
  have hsymm : fderiv ℝ (fun y ↦ fderiv ℝ θ y (Pi.single beta 1)) x (Pi.single alpha 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ θ y (Pi.single alpha 1)) x (Pi.single beta 1) := by
    have hs : IsSymmSndFDerivAt ℝ θ x := (hθ x).isSymmSndFDerivAt (by norm_num)
    have hd : DifferentiableAt ℝ (fderiv ℝ θ) x :=
      ((hθ x).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hpt : ∀ v : Fin 4 → ℝ,
        fderiv ℝ (fun y ↦ fderiv ℝ θ y v) x = (fderiv ℝ (fderiv ℝ θ) x).flip v := fun v ↦ by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
    rw [hpt, hpt]; exact hs.eq (Pi.single alpha 1) (Pi.single beta 1)
  have hderiv_eq :
      fderiv ℝ (fun y ↦ normalPlaneRotationA i₀ j₀ θ y beta i j) x (Pi.single alpha 1) =
        fderiv ℝ (fun y ↦ normalPlaneRotationA i₀ j₀ θ y alpha i j) x (Pi.single beta 1) := by
    simp only [normalPlaneRotationA_def]; split_ifs with h1 h2
    · exact hsymm
    · have hneg : ∀ w : Fin 4 → ℝ,
          (fun y ↦ -(fderiv ℝ θ y w)) = -(fun y ↦ fderiv ℝ θ y w) := fun _ ↦ rfl
      rw [hneg, hneg, fderiv_neg, fderiv_neg]
      simp only [FunLike.coe_neg, Pi.neg_apply, hsymm]
    · simp
  have hquad : ∑ k : Fin 6,
      (normalPlaneRotationA i₀ j₀ θ x alpha i k * normalPlaneRotationA i₀ j₀ θ x beta k j -
       normalPlaneRotationA i₀ j₀ θ x beta i k * normalPlaneRotationA i₀ j₀ θ x alpha k j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp only [normalPlaneRotationA_def]; split_ifs <;> simp_all [mul_comm]
  rw [hderiv_eq, hquad, sub_self, sub_zero]

/-! ### Shared Algebraic and Calculus Helpers for Ansatz Solutions -/

theorem ansatzIsOrthoSumSingleLeft {ι : Type*} [Fintype ι] (c : ι → ℝ) (idx : ι → Fin 10)
    (J : Fin 10) (h : ∀ i, idx i ≠ J) :
    minkowskiForm.IsOrtho (∑ i : ι, c i • Pi.single (idx i) 1) (Pi.single J 1) := by
  rw [QuadraticMap.isOrtho_def, minkowskiForm_apply, minkowskiForm_apply, minkowskiForm_apply,
    ← Finset.sum_add_distrib]
  refine sum_univ_congr fun I ↦ ?_
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hI : I = J
  · subst hI
    have h0 : ∑ i : ι, c i * (Pi.single (idx i) (1 : ℝ) : Fin 10 → ℝ) I = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [Pi.single_eq_of_ne (h i).symm, mul_zero]
    rw [h0]; ring
  · rw [Pi.single_eq_of_ne hI]; ring

theorem ansatzIsSpinFieldOfScalarAddIotaMulIota
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {f : (Fin 4 → ℝ) → ℝ} {a b : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    (hψ : ∀ x ∈ U, ψ x = algebraMap ℝ Cl19 (f x) + ι minkowskiForm (a x) * ι minkowskiForm (b x))
    (hortho : ∀ x ∈ U, minkowskiForm.IsOrtho (a x) (b x))
    (hnorm : ∀ x ∈ U, reverse (ψ x) * ψ x = 1) : IsSpinField U ψ := by
  rw [isSpinField_iff]; refine ⟨?_, hnorm, ?_⟩
  · intro x hx; rw [hψ x hx, Algebra.algebraMap_eq_smul_one]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ SetLike.GradedOne.one_mem)
      (ι_mul_ι_mem_evenOdd_zero (Q := minkowskiForm) (a x) (b x))
  · intro x hx I; rw [hψ x hx]
    set ax := a x; set bx := b x; set u : Fin 10 → ℝ := Pi.single I 1
    have hortho' : minkowskiForm.IsOrtho ax bx := hortho x hx
    set B : Cl19 := ι minkowskiForm ax * ι minkowskiForm bx
    have hrevB : reverse B = -B := by
      simp only [B, reverse.map_mul, reverse_ι]; exact ι_mul_ι_comm_of_isOrtho hortho'.symm
    have hcomm : ι minkowskiForm u * B - B * ι minkowskiForm u =
        ι minkowskiForm (QuadraticMap.polar minkowskiForm u ax • bx -
          QuadraticMap.polar minkowskiForm u bx • ax) := by
      simp only [B, map_sub, map_smul]; rw [← mul_assoc, ι_mul_ι_comm, sub_mul,
        Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul, mul_assoc, ι_mul_ι_comm,
        mul_sub, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, mul_assoc]; abel
    have hquad : B * ι minkowskiForm u * B =
        ι minkowskiForm ((QuadraticMap.polar minkowskiForm bx u * minkowskiForm ax) • bx +
          minkowskiForm bx • (QuadraticMap.polar minkowskiForm ax u • ax -
            minkowskiForm ax • u)) := by
      simp only [B, map_add, map_smul]
      calc ι minkowskiForm ax * ι minkowskiForm bx * ι minkowskiForm u *
              (ι minkowskiForm ax * ι minkowskiForm bx)
          = ι minkowskiForm ax * (ι minkowskiForm bx * ι minkowskiForm u) *
              ι minkowskiForm ax * ι minkowskiForm bx := by simp only [mul_assoc]
        _ = ι minkowskiForm ax * (algebraMap ℝ Cl19 (QuadraticMap.polar minkowskiForm bx u) -
              ι minkowskiForm u * ι minkowskiForm bx) *
              ι minkowskiForm ax * ι minkowskiForm bx := by rw [ι_mul_ι_comm]
        _ = QuadraticMap.polar minkowskiForm bx u •
              ((ι minkowskiForm ax * ι minkowskiForm ax) * ι minkowskiForm bx) +
              (ι minkowskiForm ax * ι minkowskiForm u * ι minkowskiForm ax) *
                (ι minkowskiForm bx * ι minkowskiForm bx) := by
            rw [mul_sub, sub_mul, sub_mul, Algebra.algebraMap_eq_smul_one,
              Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
              ← mul_assoc (ι minkowskiForm ax) (ι minkowskiForm u) (ι minkowskiForm bx),
              mul_assoc (ι minkowskiForm ax * ι minkowskiForm u) (ι minkowskiForm bx)
                (ι minkowskiForm ax),
              ι_mul_ι_comm_of_isOrtho hortho'.symm, mul_neg, neg_mul, sub_neg_eq_add,
              ← mul_assoc (ι minkowskiForm ax * ι minkowskiForm u) (ι minkowskiForm ax)
                (ι minkowskiForm bx),
              mul_assoc (ι minkowskiForm ax * ι minkowskiForm u * ι minkowskiForm ax)
                (ι minkowskiForm bx) (ι minkowskiForm bx),
              Algebra.smul_mul_assoc, mul_assoc]
        _ = (QuadraticMap.polar minkowskiForm bx u * minkowskiForm ax) • ι minkowskiForm bx +
              minkowskiForm bx • ι minkowskiForm (QuadraticMap.polar minkowskiForm ax u • ax -
                minkowskiForm ax • u) := by
            rw [ι_sq_scalar, ι_mul_ι_mul_ι, ι_sq_scalar]
            simp only [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, one_mul, mul_one, smul_smul, sub_eq_add_neg]
    have hexpand : reverse (algebraMap ℝ Cl19 (f x) + B) * eHat I *
        (algebraMap ℝ Cl19 (f x) + B) =
        (f x * f x) • ι minkowskiForm u + f x • (ι minkowskiForm u * B - B * ι minkowskiForm u) -
          B * ι minkowskiForm u * B := by
      rw [map_add, reverse.commutes, hrevB, eHat_def]
      simp only [add_mul, mul_add, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one, neg_mul, smul_add, smul_neg, smul_smul,
        sub_eq_add_neg, u]
      abel_nf
    rw [hexpand, hcomm, hquad]; exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
        (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))) (LinearMap.mem_range_self _ _)

theorem ansatzFderivDivSingle {g f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (alpha : Fin 4)
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) (hf_ne : f x ≠ 0) :
    fderiv ℝ (fun y ↦ g y / f y) x (Pi.single alpha 1) =
      (f x * fderiv ℝ g x (Pi.single alpha 1) - g x * fderiv ℝ f x (Pi.single alpha 1)) /
        (f x) ^ 2 := by
  have hd : HasFDerivAt (fun y ↦ g y / f y)
      (-(g x • ((f x) ^ 2)⁻¹ • fderiv ℝ f x) + (f x)⁻¹ • fderiv ℝ g x) x := by
    simpa [div_eq_mul_inv] using
      hg.hasFDerivAt.fun_mul ((hasDerivAt_inv hf_ne).comp_hasFDerivAt x hf.hasFDerivAt)
  rw [hd.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_neg, FunLike.coe_smul, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hf_ne]; ring

theorem ansatzFderivNormSumEqZero {ι : Type*} [Fintype ι] {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {f : (Fin 4 → ℝ) → ℝ} {g : (Fin 4 → ℝ) → ι → ℝ} {w : ι → ℝ}
    (hf : ∀ y ∈ U, DifferentiableAt ℝ f y)
    (hg : ∀ y ∈ U, ∀ i, DifferentiableAt ℝ (fun z ↦ g z i) y)
    (hnorm : ∀ y ∈ U, (f y) ^ 2 + ∑ i, w i * (g y i) ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha : Fin 4) :
    f x * fderiv ℝ f x (Pi.single alpha 1) +
      ∑ i, w i * g x i * fderiv ℝ (fun z ↦ g z i) x (Pi.single alpha 1) = 0 := by
  have hev : (fun y ↦ (f y) ^ 2 + ∑ i, w i * (g y i) ^ 2) =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy using hnorm y hy
  have hfd : fderiv ℝ (fun y ↦ (f y) ^ 2 + ∑ i, w i * (g y i) ^ 2) x (Pi.single alpha 1) = 0 := by
    simp [hev.fderiv_eq]
  have hsq_f : HasFDerivAt (fun y ↦ (f y) ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    have hfun : (fun y ↦ (f y) ^ 2) = f * f := by ext y; simp [sq]
    rw [hfun]; simpa [two_mul, add_smul] using (hf x hx).hasFDerivAt.mul (hf x hx).hasFDerivAt
  have hsq_g : ∀ i, HasFDerivAt (fun y ↦ w i * (g y i) ^ 2)
      ((2 * w i * g x i) • fderiv ℝ (fun z ↦ g z i) x) x := fun i ↦ by
    have hfun : (fun y ↦ w i * (g y i) ^ 2) = w i • ((fun z ↦ g z i) * fun z ↦ g z i) := by
      ext y; simp [sq]
    rw [hfun]; convert ((hg x hx i).hasFDerivAt.mul (hg x hx i).hasFDerivAt).const_smul (w i)
      using 1; ext v; simp [smul_eq_mul]; ring
  have htot : HasFDerivAt (fun y ↦ (f y) ^ 2 + ∑ i, w i * (g y i) ^ 2)
      ((2 * f x) • fderiv ℝ f x + ∑ i, (2 * w i * g x i) • fderiv ℝ (fun z ↦ g z i) x) x := by
    convert hsq_f.add (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hsq_g i) using 1; ext y; simp
  rw [htot.fderiv] at hfd
  simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hfd
  have h2 : 2 * (f x * fderiv ℝ f x (Pi.single alpha 1) +
      ∑ i, w i * g x i * fderiv ℝ (fun z ↦ g z i) x (Pi.single alpha 1)) = 0 := by
    rw [mul_add, Finset.mul_sum, ← hfd]; congr 1
    · ring
    · exact sum_univ_congr fun i ↦ by ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem antisymm_sum_eq_diag_of_symm {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (v : ι → Cl19) (hanti : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) :
    ∑ i : ι, ∑ j : ι, (a i * a j) • (v i * v j) = ∑ i : ι, (a i * a i) • (v i * v i) := by
  classical
  rw [sum_split_diag (fun i j ↦ (a i * a j) • (v i * v j)), add_eq_left]
  have hzero : (2 : ℝ) • ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (a i * a j) • (v i * v j) = 0 := by
    rw [two_smul, sum_erase_eq_ite (fun i j ↦ (a i * a j) • (v i * v j))]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, hanti j i hij, smul_neg, mul_comm (a j) (a i),
        add_neg_cancel]
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

theorem ansatzBivectorMulBivector {ι : Type*} [Fintype ι]
    {u : Cl19} {v : ι → Cl19} {w : ι → ℝ}
    (hu_sq : u * u = 1) (huv : ∀ i, v i * u = -(u * v i))
    (hv_sq : ∀ i, v i * v i = algebraMap ℝ Cl19 (w i))
    (hv_anti : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) (c d : ι → ℝ) :
    (∑ i : ι, c i • (u * v i)) * (∑ j : ι, d j • (u * v j)) =
      -algebraMap ℝ Cl19 (∑ i : ι, w i * c i * d i) -
        (1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, (c i * d j - c j * d i) • (v i * v j) := by
  classical
  have hprod : ∀ i j : ι, (u * v i) * (u * v j) = -(v i * v j) := fun i j ↦ by
    rw [← mul_assoc (u * v i), mul_assoc u, huv i, mul_neg, ← mul_assoc u, hu_sq, one_mul, neg_mul]
  have hsplit : ∑ i : ι, ∑ j : ι, (c i * d j) • (v i * v j) =
      algebraMap ℝ Cl19 (∑ i : ι, w i * c i * d i) +
        (1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, (c i * d j - c j * d i) • (v i * v j) := by
    have hoff : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (c i * d j) • (v i * v j) =
        (1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, (c i * d j - c j * d i) • (v i * v j) := by
      have h2 : ∑ i : ι, ∑ j : ι, (c i * d j - c j * d i) • (v i * v j) =
          (2 : ℝ) • ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (c i * d j) • (v i * v j) := by
        have hdiag0 : ∀ fn : ι → ι → Cl19, (∀ i, fn i i = 0) →
            ∑ i : ι, ∑ j : ι, fn i j = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, fn i j := fun fn hf ↦
          sum_univ_congr fun i ↦ by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hf i, zero_add]
        rw [hdiag0 (fun i j ↦ (c i * d j - c j * d i) • (v i * v j))
          (fun i ↦ by rw [sub_self, zero_smul])]
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [two_smul, sub_eq_add_neg,
          sum_erase_eq_ite (fun i j ↦ (c i * d j) • (v i * v j)),
          sum_erase_eq_ite (fun i j ↦ (c j * d i) • (v i * v j))]
        congr 1; conv_lhs => arg 1; rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]; refine sum_univ_congr fun j ↦ ?_
        rw [← Finset.sum_neg_distrib]; refine sum_univ_congr fun i ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, Ne.symm hij, ↓reduceIte, hv_anti i j hij, smul_neg, neg_neg]
      rw [h2, smul_smul]; norm_num
    rw [sum_split_diag (fun i j ↦ (c i * d j) • (v i * v j)), hoff]; congr 1
    simp only [hv_sq, Algebra.algebraMap_eq_smul_one, Finset.sum_smul, smul_smul]
    exact sum_univ_congr fun i ↦ by congr 1; ring
  have hsum_neg : (∑ i : ι, c i • (u * v i)) * (∑ j : ι, d j • (u * v j)) =
      -(∑ i : ι, ∑ j : ι, (c i * d j) • (v i * v j)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      hprod, smul_neg]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine sum_univ_congr fun j ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]; refine sum_univ_congr fun i ↦ ?_
    rw [smul_neg, smul_smul, mul_comm]
  rw [hsum_neg, hsplit, neg_add, sub_eq_add_neg]

theorem ansatzKillingRhsEq {ι : Type*} [Fintype ι]
    {u : Cl19} {v : ι → Cl19} {w : ι → ℝ}
    (hu_sq : u * u = 1) (huv : ∀ i, v i * u = -(u * v i))
    (hv_sq : ∀ i, v i * v i = algebraMap ℝ Cl19 (w i))
    (hv_anti : ∀ i j, i ≠ j → v i * v j = -(v j * v i))
    {f df : ℝ} {g dg H : ι → ℝ} (hf_ne : f ≠ 0) (hnorm : f ^ 2 + ∑ i, w i * (g i) ^ 2 = 1)
    (hH : ∀ i, H i = 2 * (f * dg i - g i * df))
    (hnorm_d : f * df + ∑ i, w i * g i * dg i = 0) :
    (((1 / 4 : ℝ) • ∑ i : ι, ∑ j : ι, ((1 / f) * (H i * g j - H j * g i)) • (v i * v j)) +
      ((1 / 2 : ℝ) • ∑ i : ι, H i • (u * v i))) *
      (algebraMap ℝ Cl19 f + ∑ i : ι, g i • (u * v i)) =
    algebraMap ℝ Cl19 df + ∑ i : ι, dg i • (u * v i) := by
  classical
  have hH_dot_g : ∑ i : ι, w i * H i * g i = -(2 * df) := by
    have hstep : ∑ i : ι, w i * H i * g i =
        ∑ i : ι, (2 * f * (w i * g i * dg i) - 2 * df * (w i * (g i) ^ 2)) :=
      sum_univ_congr fun i ↦ by rw [hH i]; ring
    rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ i : ι, w i * (g i) ^ 2 = 1 - f ^ 2 by linarith,
      show ∑ i : ι, w i * g i * dg i = -(f * df) by linarith]; ring
  have hcomm_u : ∀ a b : ι, v a * v b * u = u * (v a * v b) := fun a b ↦ by
    rw [mul_assoc, huv b, mul_neg, ← mul_assoc, huv a, neg_mul, neg_neg, mul_assoc]
  set E : ι → Cl19 := fun i ↦ u * v i
  set Ω₁ := (1 / 4 : ℝ) • ∑ i : ι, ∑ j : ι, ((1 / f) * (H i * g j - H j * g i)) • (v i * v j)
  set Ω₂ := (1 / 2 : ℝ) • ∑ i : ι, H i • E i; set B := ∑ i : ι, g i • E i
  have hΩ₁_split : Ω₁ = ((1 / (2 * f)) • ∑ i : ι, ∑ j : ι, (H i * g j) • (v i * v j)) -
        ((1 / (2 * f)) * ∑ i : ι, w i * H i * g i) • (1 : Cl19) := by
    have h1 : ∑ i : ι, ∑ j : ι, ((1 / f) * (H i * g j - H j * g i)) • (v i * v j) =
        (2 / f) • ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (H i * g j) • (v i * v j) := by
      have hdiag : ∑ i : ι, ∑ j : ι, ((1 / f) * (H i * g j - H j * g i)) • (v i * v j) =
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ((1 / f) * (H i * g j - H j * g i)) • (v i * v j) :=
        sum_univ_congr fun i ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp
      have hpull : ∀ fn : ι → ι → Cl19, ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (1 / f) • fn i j =
            (1 / f) • ∑ i : ι, ∑ j ∈ Finset.univ.erase i, fn i j := fun fn ↦ by
        rw [Finset.smul_sum]; exact sum_univ_congr fun i ↦ (Finset.smul_sum).symm
      rw [hdiag]; simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
      have hpull1 : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ((1 / f) * (H i * g j)) • (v i * v j) =
          (1 / f) • ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (H i * g j) • (v i * v j) := by
        rw [← hpull]
        exact sum_univ_congr fun i ↦ Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      have hpull2 : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ((1 / f) * (H j * g i)) • (v i * v j) =
          (1 / f) • ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (H j * g i) • (v i * v j) := by
        rw [← hpull]
        exact sum_univ_congr fun i ↦ Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      rw [hpull1, hpull2]
      have hswap : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (H j * g i) • (v i * v j) =
          -(∑ i : ι, ∑ j ∈ Finset.univ.erase i, (H i * g j) • (v i * v j)) := by
        rw [sum_erase_eq_ite (fun i j ↦ (H j * g i) • (v i * v j)),
          sum_erase_eq_ite (fun i j ↦ (H i * g j) • (v i * v j))]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]; refine sum_univ_congr fun i ↦ ?_
        rw [← Finset.sum_neg_distrib]; refine sum_univ_congr fun j ↦ ?_
        by_cases hij : j = i
        · subst hij; simp
        · simp only [hij, Ne.symm hij, ↓reduceIte, hv_anti j i hij, smul_neg]
      rw [hswap, smul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; congr 1; ring
    have h2 : ∑ i : ι, ∑ j : ι, (H i * g j) • (v i * v j) =
        (∑ i : ι, w i * H i * g i) • (1 : Cl19) +
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (H i * g j) • (v i * v j) := by
      rw [sum_split_diag (fun i j ↦ (H i * g j) • (v i * v j))]; congr 1
      simp only [hv_sq, Algebra.algebraMap_eq_smul_one, Finset.sum_smul, smul_smul]
      exact sum_univ_congr fun i ↦ by congr 1; ring
    rw [show Ω₁ = (1 / 4 : ℝ) • ∑ i : ι, ∑ j : ι,
        ((1 / f) * (H i * g j - H j * g i)) • (v i * v j) from rfl, h1, h2, smul_add, smul_smul,
      show (1 / 4 : ℝ) * (2 / f) = 1 / (2 * f) by ring, smul_smul, sub_eq_add_neg, add_assoc]
    simp [mul_assoc]
  have hΩ₁_B : Ω₁ * B = ((1 / (2 * f)) * (1 - f ^ 2)) • ∑ i : ι, H i • E i +
        (df / f) • ∑ i : ι, g i • E i := by
    rw [hΩ₁_split, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul]
    have htriple : (∑ i : ι, ∑ j : ι, (H i * g j) • (v i * v j)) * (∑ k : ι, g k • E k) =
        (1 - f ^ 2) • ∑ i : ι, H i • E i := by
      have hexp : (∑ i : ι, ∑ j : ι, (H i * g j) • (v i * v j)) * (∑ k : ι, g k • E k) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, (H i * g j * g k) • (v i * v j * E k) := by
        rw [Finset.sum_mul]; refine sum_univ_congr fun i ↦ ?_
        rw [Finset.sum_mul]; refine sum_univ_congr fun j ↦ ?_
        rw [Finset.mul_sum]; refine sum_univ_congr fun k ↦ ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      have hdiag_in : ∀ i : ι, ∑ j : ι, ∑ k : ι, (H i * g j * g k) • (v i * v j * E k) =
          ((1 - f ^ 2) * H i) • E i := fun i ↦ by
        have hfactor : ∑ j : ι, ∑ k : ι, (H i * g j * g k) • (v i * v j * E k) =
            H i • (E i * ∑ j : ι, ∑ k : ι, (g j * g k) • (v j * v k)) := by
          simp only [Finset.mul_sum, Finset.smul_sum, Algebra.mul_smul_comm, E]
          refine sum_univ_congr fun j ↦ sum_univ_congr fun k ↦ ?_
          rw [smul_smul]; congr 1
          · ring
          · rw [← mul_assoc (v i * v j) u, hcomm_u i j, mul_assoc u (v i * v j),
              mul_assoc (v i) (v j) (v k), ← mul_assoc u (v i) (v j * v k)]
        rw [hfactor, antisymm_sum_eq_diag_of_symm g v hv_anti]
        simp only [hv_sq, Algebra.algebraMap_eq_smul_one, smul_smul]
        have hsum_g : ∑ j : ι, (g j * g j * w j) • (1 : Cl19) = (1 - f ^ 2) • (1 : Cl19) := by
          rw [← Finset.sum_smul]; congr 1
          have h0 : ∑ j : ι, g j * g j * w j = ∑ j : ι, w j * (g j) ^ 2 :=
            sum_univ_congr fun j ↦ by ring
          rw [h0]; linarith
        rw [hsum_g, Algebra.mul_smul_comm, mul_one, smul_smul]; congr 1; ring
      rw [hexp]; simp only [hdiag_in, Finset.smul_sum, smul_smul]
    rw [htriple, hH_dot_g, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 1; congr 1; ring
  have hΩ₂_B : Ω₂ * B = algebraMap ℝ Cl19 df - Ω₁ * algebraMap ℝ Cl19 f := by
    rw [Algebra.smul_mul_assoc, ansatzBivectorMulBivector hu_sq huv hv_sq hv_anti]
    have h1 : (1 / 2 : ℝ) • -algebraMap ℝ Cl19 (∑ i : ι, w i * H i * g i) =
        algebraMap ℝ Cl19 df := by
      rw [hH_dot_g, map_neg, neg_neg, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_smul]; congr 1; ring
    have h2 : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι,
        (H i * g j - H j * g i) • (v i * v j)) = Ω₁ * algebraMap ℝ Cl19 f := by
      simp only [Ω₁, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, smul_smul,
        Finset.smul_sum]
      exact sum_univ_congr fun i ↦ sum_univ_congr fun j ↦ by
        congr 1; field_simp [hf_ne]; ring
    rw [smul_sub, h1, h2]
  have hΩ₂_f : Ω₂ * algebraMap ℝ Cl19 f = ((1 / 2 : ℝ) * f) • ∑ i : ι, H i • E i := by
    simp only [Ω₂, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, smul_smul,
      mul_comm]
  rw [add_mul, mul_add, mul_add, hΩ₁_B, hΩ₂_B, hΩ₂_f]
  have hrearr : Ω₁ * algebraMap ℝ Cl19 f +
      (((1 / (2 * f)) * (1 - f ^ 2)) • ∑ i : ι, H i • E i + (df / f) • ∑ i : ι, g i • E i) +
      (((1 / 2 : ℝ) * f) • ∑ i : ι, H i • E i +
        (algebraMap ℝ Cl19 df - Ω₁ * algebraMap ℝ Cl19 f)) =
      algebraMap ℝ Cl19 df +
        (((1 / (2 * f)) * (1 - f ^ 2) + (1 / 2 : ℝ) * f) • ∑ i : ι, H i • E i +
          (df / f) • ∑ i : ι, g i • E i) := by rw [add_smul]; abel
  rw [hrearr]; congr 1
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
  refine sum_univ_congr fun i ↦ ?_; congr 1; rw [hH i]; field_simp [hf_ne]; ring

end

end Papers.arxiv_2406_12855
