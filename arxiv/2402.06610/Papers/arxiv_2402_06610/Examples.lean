module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.EquivariantSection
public import Papers.arxiv_2402_06610.GenericCurves
public import Papers.arxiv_2402_06610.MainAlgorithms
public import Papers.arxiv_2402_06610.MatrixCompletion
public import Papers.arxiv_2402_06610.MuBasis
public import Papers.arxiv_2402_06610.SylvesterBezout
public import Papers.arxiv_2402_06610.SylvesterMatrix

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples

Concrete, non-vacuous verifications over `ℚ` in dimension `n = 3` of the worked examples in Hong
and Kogan (`arXiv:2402.06610v2`), including:

- Section 2 generic curve and moving frames (`exCurve1`, `exFrameF`, `exFrameG`).
- Sections 3–4 matrix completions (`exM1`, `exM2`, `exM3`), Bézout vectors (`exBez1`, `exBez2`,
  `exBez3`), `μ`-bases (`exMuV`, `exMuB1`), and Quillen–Suslin duality separations (`exQS`).
- Remark `eq-deg-mc` section evaluation, equivariantized non-minimal completion map (`exDropNMap`),
  and strict matrix-degree drop (`exDropN` vs. `exDropNtilde`).
- Section 3.3 discontinuity family (`exDiscVec`) and matrix-label verification for Example 39
  (`ex-disc`).
- Section 5 end-to-end worked algorithm trace (`exAlgCurve`, `exAlgVec`, `exAlgMbar`, `exAlgF`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`, lines 266–437, `\label{ex-mc}`,
`\label{ex-disc}`, `\label{ex-bez}`, `\label{ex-mub}`, `\label{ex-mmc}`, `\label{ex-qs}`,
`\label{eq-deg-mc}`, and `ex_{EAMFM,EMCM,ES,ES1,ES2,MMC}.tex`). See `AppendixExamples.lean` for
the four worked examples in the Appendix (`ex-A`, `ex-period`, `ex-sharp-flat`, `ex-Aa`).
-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section Helpers

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma affineSubspace_eq_top_of_fin3 {S : AffineSubspace ℚ (Fin 3 → ℚ)}
    {p₀ p₁ p₂ p₃ : Fin 3 → ℚ} (h₀ : p₀ ∈ S) (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) (h₃ : p₃ ∈ S)
    {M : Matrix (Fin 3) (Fin 3) ℚ} (hrow₀ : M.row 0 = p₁ -ᵥ p₀)
    (hrow₁ : M.row 1 = p₂ -ᵥ p₀) (hrow₂ : M.row 2 = p₃ -ᵥ p₀) (hdet : M.det ≠ 0) : S = ⊤ := by
  have hmem : ∀ i : Fin 3, M.row i ∈ S.direction := forall_fin3
    (hrow₀ ▸ AffineSubspace.vsub_mem_direction h₁ h₀)
    (hrow₁ ▸ AffineSubspace.vsub_mem_direction h₂ h₀)
    (hrow₂ ▸ AffineSubspace.vsub_mem_direction h₃ h₀)
  have hdir : S.direction = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    let c : Fin 3 → ℚ := Mᵀ⁻¹ *ᵥ x
    have hmul : Mᵀ *ᵥ c = x := by dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ
      (by rw [Matrix.det_transpose]; exact IsUnit.mk0 M.det hdet), Matrix.one_mulVec]
    have hx : x = ∑ i : Fin 3, c i • M.row i := by
      ext j; have hj := congrFun hmul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, Matrix.row_apply, smul_eq_mul] at hj ⊢
      rw [← hj]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hx]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (hmem i)
  exact eq_top_iff.mpr fun x _ ↦ by simpa using
    (AffineSubspace.vadd_mem_iff_mem_direction (x -ᵥ p₀) h₀).mpr (by rw [hdir]; trivial)

private lemma vecDeg_fin3 (v : Fin 3 → ℚ[X]) :
    vecDeg v = max (v 0).natDegree (max (v 1).natDegree (v 2).natDegree) := by
  rw [vecDeg_def]; refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (max_le
    (Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ 0))
    (max_le (Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ 2))))
  fin_cases i <;> [exact le_max_left _ _; exact le_max_of_le_right (le_max_left _ _);
    exact le_max_of_le_right (le_max_right _ _)]

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma matDeg_fin3_eq (M : Matrix (Fin 3) (Fin 3) ℚ[X]) : matDeg M =
    max (M 0 0).natDegree (max (M 1 0).natDegree (M 2 0).natDegree) +
    max (M 0 1).natDegree (max (M 1 1).natDegree (M 2 1).natDegree) +
    max (M 0 2).natDegree (max (M 1 2).natDegree (M 2 2).natDegree) := by
  rw [matDeg_def, Fin.sum_univ_three, vecDeg_fin3, vecDeg_fin3, vecDeg_fin3]

private lemma vecDot_fin3 (a b : Fin 3 → ℚ[X]) : vecDot a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 :=
  by rw [vecDot_def, Fin.sum_univ_three, add_assoc]

private lemma outerProd_explicit3 (u00 u01 u02 u10 u11 u12 : ℚ[X]) :
    outerProd (n := 3) ![![u00, u01, u02], ![u10, u11, u12]] =
      ![u01 * u12 - u11 * u02, -(u00 * u12 - u10 * u02), u00 * u11 - u10 * u01] := by
  refine funext fun i ↦ ?_
  fin_cases i <;> rw [outerProd_apply, Matrix.det_fin_two] <;> simp [Fin.succAbove]

private lemma invTranspose_eq_of_entries3 {Q M : Matrix (Fin 3) (Fin 3) ℚ[X]} (hdet : Q.det = 1)
    (h : ∀ i j : Fin 3, Q 0 i * M 0 j + Q 1 i * M 1 j + Q 2 i * M 2 j = if i = j then 1 else 0) :
    invTranspose Q = M := by
  have hL : invTranspose Q * Qᵀ = 1 := by rw [invTranspose_def, ← Matrix.transpose_mul,
    Matrix.mul_adjugate, hdet, one_smul, Matrix.transpose_one]
  have hmul : Qᵀ * M = 1 := Matrix.ext fun i j ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, add_assoc] using h i j
  rw [← Matrix.mul_one (invTranspose Q), ← hmul, ← Matrix.mul_assoc, hL, Matrix.one_mul]

private lemma mulVec_row_of_coeffs {v : Fin 3 → ℚ[X]} {c : Fin 3 → ℚ}
    (hc : ∑ i : Fin 3, c i • v i = 0) {row : Fin 3 → ℚ} {k : ℕ}
    (hk : ∀ i : Fin 3, row i = (v i).coeff k) : (∑ i : Fin 3, row i * c i) = 0 := by
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff k) hc
  rw [finsetSum_coeff, coeff_zero] at hcoeff; rw [← hcoeff]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hk i, smul_eq_C_mul, coeff_C_mul, mul_comm]

private lemma linearIndependent_fin3_of_coeffs (v : Fin 3 → ℚ[X]) (k₀ k₁ k₂ : ℕ)
    {M : Matrix (Fin 3) (Fin 3) ℚ} (h0 : ∀ i : Fin 3, M 0 i = (v i).coeff k₀)
    (h1 : ∀ i : Fin 3, M 1 i = (v i).coeff k₁) (h2 : ∀ i : Fin 3, M 2 i = (v i).coeff k₂)
    (hdet : M.det ≠ 0) : LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : M *ᵥ c = 0 := funext (forall_fin3
    (mulVec_row_of_coeffs hc h0) (mulVec_row_of_coeffs hc h1) (mulVec_row_of_coeffs hc h2))
  exact congrFun (show c = 0 by rw [← Matrix.one_mulVec c,
    ← Matrix.nonsing_inv_mul M (IsUnit.mk0 M.det hdet), ← Matrix.mulVec_mulVec, hmul,
    Matrix.mulVec_zero])

private lemma isRightPivot_coeffMat4 (v : Fin 3 → ℚ[X]) (j : Fin 5) (w : Fin 3 → ℚ)
    (hr : ∀ m : Fin 5, j < m →
      w 0 * (v 0).coeff m.1 + w 1 * (v 1).coeff m.1 + w 2 * (v 2).coeff m.1 = 0)
    (hne : w 0 * (v 0).coeff j.1 + w 1 * (v 1).coeff j.1 + w 2 * (v 2).coeff j.1 ≠ 0) :
    IsRightPivot (coeffMat v 4) j := by
  rw [isRightPivot_iff]; intro hmem
  let φ : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f ↦ w 0 * f 0 + w 1 * f 1 + w 2 * f 2
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : Submodule.span ℚ { f | ∃ m : Fin 5, j < m ∧ f = fun i ↦ coeffMat v 4 i m } ≤
      LinearMap.ker φ := Submodule.span_le.mpr fun _ ⟨m, hm, hfm⟩ ↦ hfm ▸ by
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk,
      coeffMat_apply] using hr m hm
  exact hne (by simpa only [φ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
    coeffMat_apply] using hker hmem)

private lemma isRightPivot_coeffMat_of_eq {n : ℕ} {v : Fin n → ℚ[X]} {d₁ d₂ : ℕ}
    (hd : d₁ = d₂) {j : ℕ} (hj : j < d₂ + 1) (h : IsRightPivot (coeffMat v d₂) ⟨j, hj⟩) :
    IsRightPivot (coeffMat v d₁) ⟨j, hd ▸ hj⟩ := by subst hd; exact h

private lemma rightPivotIdx_fin3_eq (v : RegularPolyVec ℚ 3) {d : ℕ} (hd : vecDeg v.1 = d)
    {p₀ p₁ p₂ : ℕ} (h01 : p₀ < p₁) (h12 : p₁ < p₂) (h2d : p₂ ≤ d)
    (hp₀ : IsRightPivot (coeffMat v.1 d) ⟨p₀, by omega⟩)
    (hp₁ : IsRightPivot (coeffMat v.1 d) ⟨p₁, by omega⟩)
    (hp₂ : IsRightPivot (coeffMat v.1 d) ⟨p₂, by omega⟩) :
    (rightPivotIdx v 0).1 = p₀ ∧ (rightPivotIdx v 1).1 = p₁ ∧ (rightPivotIdx v 2).1 = p₂ := by
  let q : Fin 3 → Fin (vecDeg v.1 + 1) := ![⟨p₀, by omega⟩, ⟨p₁, by omega⟩, ⟨p₂, by omega⟩]
  have hmem : ∀ r : Fin 3, q r ∈ rightPivotSet (coeffMat v.1 (vecDeg v.1)) := forall_fin3
    ((mem_rightPivotSet_iff _ _).mpr (isRightPivot_coeffMat_of_eq hd (by omega) hp₀))
    ((mem_rightPivotSet_iff _ _).mpr (isRightPivot_coeffMat_of_eq hd (by omega) hp₁))
    ((mem_rightPivotSet_iff _ _).mpr (isRightPivot_coeffMat_of_eq hd (by omega) hp₂))
  have hmono : StrictMono q := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact Fin.lt_def.mpr (by dsimp [q]; omega)
  have huniq : q = rightPivotIdx v := by
    rw [rightPivotIdx_def]
    exact Finset.orderEmbOfFin_unique (rightPivotSet_card_of_regular v) hmem hmono
  exact ⟨congrArg Fin.val (congrFun huniq.symm 0), congrArg Fin.val (congrFun huniq.symm 1),
    congrArg Fin.val (congrFun huniq.symm 2)⟩

private lemma rightmostNonPivotIdx_eq_of_fin3 (v : RegularPolyVec ℚ 3) {d k : ℕ}
    (hd : vecDeg v.1 = d) (hk : k < d + 1) (hne : ∀ r : Fin 3, (rightPivotIdx v r).1 ≠ k)
    (hgt : ∀ m : ℕ, k < m → m ≤ d → ∃ r : Fin 3, (rightPivotIdx v r).1 = m) :
    rightmostNonPivotIdx v = k := by
  let S := rightPivotSet (coeffMat v.1 (vecDeg v.1))
  have him_eq : Finset.univ.image (rightPivotIdx v) = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun r _ ↦
      (mem_rightPivotSet_iff _ _).mpr (rightPivotIdx_mem v r))
    (by rw [Finset.card_image_of_injective _ (rightPivotIdx_strictMono v).injective,
      Finset.card_univ, Fintype.card_fin, rightPivotSet_card_of_regular v])
  let kfin : Fin (vecDeg v.1 + 1) := ⟨k, by omega⟩
  have hk_not : kfin ∉ S := fun h ↦ by
    rw [← him_eq, Finset.mem_image] at h; obtain ⟨r, _, hr⟩ := h
    exact hne r (congrArg Fin.val hr)
  refine le_antisymm ?_ (by
    rw [rightmostNonPivotIdx_def]; exact Fin.le_def.mp (Finset.le_max' _ kfin
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ kfin, hk_not⟩)))
  by_contra hlt; push Not at hlt
  let maxFin := (Finset.univ \ S).max' (nonPivotFinset_nonempty v)
  obtain ⟨r, hr⟩ := hgt maxFin.1 (by simpa [rightmostNonPivotIdx_def] using hlt)
    (by have := maxFin.2; omega)
  exact (Finset.mem_sdiff.mp (Finset.max'_mem (Finset.univ \ S) (nonPivotFinset_nonempty v))).2
    (him_eq.subset (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Fin.ext hr⟩))

private lemma sectionSL_fin3_of_pivots (v : RegularPolyVec ℚ 3) (V L : Matrix (Fin 3) (Fin 3) ℚ)
    {p₀ p₁ p₂ : ℕ} (detV : ℚ) (hp : (rightPivotIdx v 0).1 = p₀ ∧
      (rightPivotIdx v 1).1 = p₁ ∧ (rightPivotIdx v 2).1 = p₂)
    (hcoeff : ∀ i j : Fin 3, (v.1 i).coeff (![p₀, p₁, p₂] j) = V i j) (hdet : V.det = detV)
    (hL0 : ∀ i : Fin 3, L i 0 = V i 0) (hL1 : ∀ i : Fin 3, L i 1 = V i 1)
    (hL2 : ∀ i : Fin 3, L i 2 = V i 2 / detV) : (sectionSL v).1 = L := by
  have hV : rightmostSubmatrix v = V := Matrix.ext fun i j ↦ by
    rw [rightmostSubmatrix_apply, show (rightPivotIdx v j).1 = ![p₀, p₁, p₂] j by
      fin_cases j <;> [exact hp.1; exact hp.2.1; exact hp.2.2], hcoeff i j]
  refine Matrix.ext fun i j ↦ ?_; rw [sectionSL_apply, hV, hdet]
  fin_cases j <;> simp [hL0 i, hL1 i, hL2 i]

private lemma canonMap_slActReg_eq_of_slActVec {n : ℕ}
    {ρ : RegularPolyVec ℚ n → Matrix.SpecialLinearGroup (Fin n) ℚ}
    {v : RegularPolyVec ℚ n} {w : Fin n → ℚ[X]}
    (hw : slActVec (ρ v) w = v.1) : (canonMap slActReg ρ v).1 = w := by
  rw [canonMap_apply, slActReg_coe, ← hw, isGroupAction_slActVec.inv_mul_cancel]

private lemma canonMap_lsActReg_eq_of_slActVec {n : ℕ}
    {ρ : RegularPolyVec ℚ n → Matrix.SpecialLinearGroup (Fin n) ℚ × Multiplicative ℚ}
    {v : RegularPolyVec ℚ n} {w : Fin n → ℚ[X]}
    (hw : slActVec (ρ v).1 w = shiftActVec (ρ v).2⁻¹ v.1) : (canonMap lsActReg ρ v).1 = w := by
  have hls : lsActVec (ρ v) w = v.1 := by
    rw [lsActVec_apply, slActVec_shiftActVec_comm, hw, ← isGroupAction_shiftActVec.mul,
      mul_inv_cancel, isGroupAction_shiftActVec.one]
  rw [canonMap_apply, lsActReg_coe, ← hls, isGroupAction_lsActVec.inv_mul_cancel]

private lemma sectionShiftVal_fin3 (v : RegularPolyVec ℚ 3) {d k : ℕ} {r₀ : Fin 3}
    (hd : vecDeg v.1 = d) (hk : rightmostNonPivotIdx v = k) (hr₀ : 3 - (d - k) = r₀.1)
    {w : Fin 3 → ℚ[X]} (hw : (canonMap slActReg sectionSL v).1 = w) :
    sectionShiftVal v = (w r₀).coeff k / (((k + 1 : ℕ) : ℚ) * (w r₀).coeff (k + 1)) := by
  rw [sectionShiftVal_def, show (⟨3 - (vecDeg v.1 - rightmostNonPivotIdx v),
    pivotJumpRow_lt v⟩ : Fin 3) = r₀ from Fin.ext (by dsimp only; rw [hd, hk, hr₀]), hw, hk]

private lemma coeff_poly4 (a₄ a₃ a₂ a₁ a₀ : ℚ) (m : ℕ) :
    (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).coeff m =
      match m with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | _ + 5 => 0 := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases m with _ | _ | _ | _ | _ | m <;> norm_num

private lemma poly4_natDegree_le (a₄ a₃ a₂ a₁ a₀ : ℚ) :
    (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro n hn; rw [coeff_poly4]
  rcases n with _ | _ | _ | _ | _ | n <;> first | omega | rfl

private lemma shiftPoly_poly4_eq (s a₄ a₃ a₂ a₁ a₀ : ℚ) :
    shiftPoly s (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) =
      C a₄ * X ^ 4 + C (4 * a₄ * s + a₃) * X ^ 3 + C (6 * a₄ * s ^ 2 + 3 * a₃ * s + a₂) * X ^ 2 +
      C (4 * a₄ * s ^ 3 + 3 * a₃ * s ^ 2 + 2 * a₂ * s + a₁) * X +
      C (a₄ * s ^ 4 + a₃ * s ^ 3 + a₂ * s ^ 2 + a₁ * s + a₀) := by
  simp only [shiftPoly_apply, add_comp, mul_comp, C_comp, pow_comp, X_comp, C_add, C_mul, C_pow,
    map_ofNat]; ring

private lemma poly4_ext {a₄ a₃ a₂ a₁ a₀ b₄ b₃ b₂ b₁ b₀ : ℚ} (h4 : a₄ = b₄) (h3 : a₃ = b₃)
    (h2 : a₂ = b₂) (h1 : a₁ = b₁) (h0 : a₀ = b₀) :
    C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      C b₄ * X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ := by
  subst h4 h3 h2 h1 h0; rfl

private lemma lincomb3_poly4 (c₀ c₁ c₂ : ℚ)
    (a₀₄ a₀₃ a₀₂ a₀₁ a₀₀ a₁₄ a₁₃ a₁₂ a₁₁ a₁₀ a₂₄ a₂₃ a₂₂ a₂₁ a₂₀ : ℚ) :
    C c₀ * (C a₀₄ * X ^ 4 + C a₀₃ * X ^ 3 + C a₀₂ * X ^ 2 + C a₀₁ * X + C a₀₀) +
    C c₁ * (C a₁₄ * X ^ 4 + C a₁₃ * X ^ 3 + C a₁₂ * X ^ 2 + C a₁₁ * X + C a₁₀) +
    C c₂ * (C a₂₄ * X ^ 4 + C a₂₃ * X ^ 3 + C a₂₂ * X ^ 2 + C a₂₁ * X + C a₂₀) =
      C (c₀ * a₀₄ + c₁ * a₁₄ + c₂ * a₂₄) * X ^ 4 + C (c₀ * a₀₃ + c₁ * a₁₃ + c₂ * a₂₃) * X ^ 3 +
      C (c₀ * a₀₂ + c₁ * a₁₂ + c₂ * a₂₂) * X ^ 2 + C (c₀ * a₀₁ + c₁ * a₁₁ + c₂ * a₂₁) * X +
      C (c₀ * a₀₀ + c₁ * a₁₀ + c₂ * a₂₀) := by simp only [C_add, C_mul]; ring

private lemma deriv_poly5 (a₅ a₄ a₃ a₂ a₁ : ℚ) :
    (C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X).derivative =
      C (5 * a₅) * X ^ 4 + C (4 * a₄) * X ^ 3 + C (3 * a₃) * X ^ 2 + C (2 * a₂) * X + C a₁ := by
  simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_X, Nat.cast_ofNat,
    C_mul, map_ofNat]; ring

private lemma lin_mul_lin (a b c d : ℚ) : (C a * X + C b) * (C c * X + C d) =
    C (a * c) * X ^ 2 + C (a * d + b * c) * X + C (b * d) := by simp only [C_add, C_mul]; ring

private lemma lincomb2_lin (a b c d e f : ℚ) : C a * (C b * X + C c) + C d * (C e * X + C f) =
    C (a * b + d * e) * X + C (a * c + d * f) := by simp only [C_add, C_mul]; ring

private lemma shiftPoly_lin (s a b : ℚ) :
    shiftPoly s (C a * X + C b) = C a * X + C (a * s + b) := by
  simp only [shiftPoly_apply, add_comp, mul_comp, C_comp, X_comp, C_add, C_mul]; ring

private lemma pivots_134 (v : RegularPolyVec ℚ 3) (hdeg : vecDeg v.1 = 4) (w1 w3 w4 : Fin 3 → ℚ)
    (h12 : w1 0 * (v.1 0).coeff 2 + w1 1 * (v.1 1).coeff 2 + w1 2 * (v.1 2).coeff 2 = 0)
    (h13 : w1 0 * (v.1 0).coeff 3 + w1 1 * (v.1 1).coeff 3 + w1 2 * (v.1 2).coeff 3 = 0)
    (h14 : w1 0 * (v.1 0).coeff 4 + w1 1 * (v.1 1).coeff 4 + w1 2 * (v.1 2).coeff 4 = 0)
    (h1ne : w1 0 * (v.1 0).coeff 1 + w1 1 * (v.1 1).coeff 1 + w1 2 * (v.1 2).coeff 1 ≠ 0)
    (h34 : w3 0 * (v.1 0).coeff 4 + w3 1 * (v.1 1).coeff 4 + w3 2 * (v.1 2).coeff 4 = 0)
    (h3ne : w3 0 * (v.1 0).coeff 3 + w3 1 * (v.1 1).coeff 3 + w3 2 * (v.1 2).coeff 3 ≠ 0)
    (h4ne : w4 0 * (v.1 0).coeff 4 + w4 1 * (v.1 1).coeff 4 + w4 2 * (v.1 2).coeff 4 ≠ 0) :
    ((rightPivotIdx v 0).1 = 1 ∧ (rightPivotIdx v 1).1 = 3 ∧ (rightPivotIdx v 2).1 = 4) ∧
      rightmostNonPivotIdx v = 2 := by
  have hp : (rightPivotIdx v 0).1 = 1 ∧ (rightPivotIdx v 1).1 = 3 ∧
      (rightPivotIdx v 2).1 = 4 := by
    refine rightPivotIdx_fin3_eq v hdeg (by decide) (by decide) (by decide)
      (isRightPivot_coeffMat4 v.1 1 w1 (fun m hm ↦ ?_) (by simpa using h1ne))
      (isRightPivot_coeffMat4 v.1 3 w3 (fun m hm ↦ ?_) (by simpa using h3ne))
      (isRightPivot_coeffMat4 v.1 4 w4 (fun m hm ↦ absurd (Fin.lt_def.mp hm)
        (by have := m.2; dsimp; omega)) (by simpa using h4ne))
    · rcases (by have := Fin.lt_def.mp hm; have := m.2; dsimp at *; omega :
        m.1 = 2 ∨ m.1 = 3 ∨ m.1 = 4) with hm2 | hm3 | hm4 <;>
        [rw [hm2]; rw [hm3]; rw [hm4]] <;> assumption
    · rw [show m.1 = 4 by have := Fin.lt_def.mp hm; have := m.2; dsimp at *; omega]; exact h34
  exact ⟨hp, rightmostNonPivotIdx_eq_of_fin3 v hdeg (by decide)
    (forall_fin3 (hp.1.symm ▸ by decide) (hp.2.1.symm ▸ by decide) (hp.2.2.symm ▸ by decide))
    fun m _ hm4 ↦ by rcases (by omega : m = 3 ∨ m = 4) with rfl | rfl <;>
      [exact ⟨1, hp.2.1⟩; exact ⟨2, hp.2.2⟩]⟩

private lemma pivots_234 (v : RegularPolyVec ℚ 3) (hdeg : vecDeg v.1 = 4)
    (h04 : (v.1 0).coeff 4 = 1) (h14 : (v.1 1).coeff 4 = 0) (h24 : (v.1 2).coeff 4 = 0)
    (h13 : (v.1 1).coeff 3 = 1) (h23 : (v.1 2).coeff 3 = 0) (h22 : (v.1 2).coeff 2 ≠ 0) :
    ((rightPivotIdx v 0).1 = 2 ∧ (rightPivotIdx v 1).1 = 3 ∧ (rightPivotIdx v 2).1 = 4) ∧
      rightmostNonPivotIdx v = 1 := by
  have hp : (rightPivotIdx v 0).1 = 2 ∧ (rightPivotIdx v 1).1 = 3 ∧
      (rightPivotIdx v 2).1 = 4 := by
    refine rightPivotIdx_fin3_eq v hdeg (by decide) (by decide) (by decide)
      (isRightPivot_coeffMat4 v.1 2 ![0, 0, 1] (fun m hm ↦ ?_) (by simpa using h22))
      (isRightPivot_coeffMat4 v.1 3 ![0, 1, 0] (fun m hm ↦ ?_) (by simp [h13]))
      (isRightPivot_coeffMat4 v.1 4 ![1, 0, 0] (fun m hm ↦
        absurd (Fin.lt_def.mp hm) (by have := m.2; dsimp; omega)) (by simp [h04]))
    · rcases (by have := Fin.lt_def.mp hm; have := m.2; dsimp at *; omega :
        m.1 = 3 ∨ m.1 = 4) with hm3 | hm4 <;> [rw [hm3]; rw [hm4]] <;> simp [h23, h24]
    · rw [show m.1 = 4 by have := Fin.lt_def.mp hm; have := m.2; dsimp at *; omega]; simp [h14]
  exact ⟨hp, rightmostNonPivotIdx_eq_of_fin3 v hdeg (by decide)
    (forall_fin3 (hp.1.symm ▸ by decide) (hp.2.1.symm ▸ by decide) (hp.2.2.symm ▸ by decide))
    fun m _ hm4 ↦ by rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl <;>
      [exact ⟨0, hp.1⟩; exact ⟨1, hp.2.1⟩; exact ⟨2, hp.2.2⟩]⟩

end Helpers

section Section2GenericCurveAndMovingFrames

/-- Concrete generic curve `c(t) = [t, t^2, t^4 + 1]ᵀ` in `ℚ[t]^3` (`arXiv-2024-07-11.tex`). -/
def exCurve1 : Fin 3 → ℚ[X] := ![X, X ^ 2, X ^ 4 + 1]

theorem exCurve1_def : exCurve1 = ![X, X ^ 2, X ^ 4 + 1] := by unfold exCurve1; rfl

lemma vecDeg_exCurve1 : vecDeg exCurve1 = 4 := by
  rw [vecDeg_fin3, exCurve1_def]; dsimp; rw [natDegree_X, natDegree_X_pow,
    show (X ^ 4 + 1 : ℚ[X]).natDegree = 4 by compute_degree!]; norm_num

/-- Standing non-vacuity witness: `exCurve1` satisfies `IsGenericCurve` over `ℚ` in dimension
`3` (`arXiv-2024-07-11.tex`). -/
theorem exCurve1_isGenericCurve : IsGenericCurve exCurve1 := by
  rw [isGenericCurve_def]; refine ⟨?_, ?_, ?_⟩
  · intro t ht; have h0 := congrFun ht 0
    rw [vecEvalAlg_apply, vecDeriv_apply, exCurve1_def] at h0
    change Polynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) t (X : ℚ[X]).derivative = 0 at h0
    rw [Polynomial.derivative_X, Polynomial.eval₂_one] at h0; exact one_ne_zero h0
  · intro S hS; let M : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 1, 1], ![-1, 1, 1], ![2, 4, 16]]
    refine affineSubspace_eq_top_of_fin3 (hS 0) (hS 1) (hS (-1)) (hS 2) (M := M)
      (funext (forall_fin3 ?_ ?_ ?_)) (funext (forall_fin3 ?_ ?_ ?_))
      (funext (forall_fin3 ?_ ?_ ?_)) (by rw [Matrix.det_fin_three]; simp [M]; norm_num) <;>
      (rw [exCurve1_def]; dsimp [M, Matrix.row, vsub_eq_sub]; norm_num)
  · rw [vecDeg_exCurve1]; decide

/-- Non-vacuous witness of `GenericCurve ℚ 3`. -/
def exGenericCurve : GenericCurve ℚ 3 := ⟨exCurve1, exCurve1_isGenericCurve⟩

theorem exGenericCurve_def : exGenericCurve = ⟨exCurve1, exCurve1_isGenericCurve⟩ := by
  unfold exGenericCurve; rfl

/-- Minimal-degree moving frame `F` of `exCurve1` (`arXiv-2024-07-11.tex`). -/
def exFrameF : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  ![![1, 0, 0], ![2 * X, 2, 0], ![4 * X ^ 3, 0, C (1 / 2)]]

theorem exFrameF_def : exFrameF = ![![1, 0, 0], ![2 * X, 2, 0], ![4 * X ^ 3, 0, C (1 / 2)]] := by
  unfold exFrameF; rfl

/-- Non-minimal moving frame `G` of `exCurve1` (`arXiv-2024-07-11.tex`). -/
def exFrameG : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  ![![1, 0, 0], ![2 * X, 2, 0], ![4 * X ^ 3, X ^ 2023, C (1 / 2)]]

theorem exFrameG_def :
    exFrameG = ![![1, 0, 0], ![2 * X, 2, 0], ![4 * X ^ 3, X ^ 2023, C (1 / 2)]] := by
  unfold exFrameG; rfl

private lemma vecDeriv_exCurve1 : vecDeriv exCurve1 = ![1, 2 * X, 4 * X ^ 3] := by
  refine funext (forall_fin3 ?_ ?_ ?_) <;> rw [vecDeriv_apply, exCurve1_def]
  · change (X : ℚ[X]).derivative = 1; exact derivative_X
  · change (X ^ 2 : ℚ[X]).derivative = 2 * X; rw [derivative_X_pow, C_eq_natCast]; norm_num
  · rw [vec3_2, derivative_add, derivative_X_pow, derivative_one, C_eq_natCast]; norm_num

private lemma exFrame_two_mul_half : (2 : ℚ[X]) * C (2⁻¹ : ℚ) = 1 := by
  rw [← map_ofNat C 2, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]

theorem matDeg_exFrameF : matDeg exFrameF = 3 := by rw [matDeg_fin3_eq, exFrameF_def]; simp

theorem exFrameF_isMovingFrame : IsMovingFrame exCurve1 exFrameF :=
  (isMovingFrame_def _ _).mpr ⟨fun i ↦ by fin_cases i <;>
    (rw [exFrameF_def, vecDeriv_exCurve1]; rfl),
    by rw [Matrix.det_fin_three, exFrameF_def]; simp [exFrame_two_mul_half]⟩

theorem exFrameF_isMinDegMovingFrame : IsMinDegMovingFrame exCurve1 exFrameF := by
  rw [isMinDegMovingFrame_def]; refine ⟨exFrameF_isMovingFrame, fun G hG ↦ ?_⟩
  have hcol0 : vecDeg (fun i ↦ G i 0) = 3 := by rw [show (fun i ↦ G i 0) = vecDeriv exCurve1
    from funext ((isMovingFrame_def _ _).mp hG).1, vecDeriv_exCurve1, vecDeg_fin3]; simp
  rw [matDeg_exFrameF]; exact le_trans hcol0.symm.le (vecDeg_col_le_matDeg G 0)

theorem exFrameG_isMovingFrame : IsMovingFrame exCurve1 exFrameG :=
  (isMovingFrame_def _ _).mpr ⟨fun i ↦ by fin_cases i <;>
    (rw [exFrameG_def, vecDeriv_exCurve1]; rfl),
    by rw [Matrix.det_fin_three, exFrameG_def]; simp [exFrame_two_mul_half]⟩

theorem matDeg_exFrameG : matDeg exFrameG = 2026 := by rw [matDeg_fin3_eq, exFrameG_def]; simp

theorem exFrameG_not_isMinDegMovingFrame : ¬ IsMinDegMovingFrame exCurve1 exFrameG := fun h ↦ by
  have hle := ((isMinDegMovingFrame_def _ _).mp h).2 exFrameF exFrameF_isMovingFrame
  rw [matDeg_exFrameG, matDeg_exFrameF] at hle; omega

end Section2GenericCurveAndMovingFrames

section Sections34MatrixCompletionAndQuillenSuslin

/-- Example vector `v = [t^6 + 1, t^3, t]ᵀ` (`\label{ex-mc}`, `\label{ex-bez}`, `\label{ex-mub}`,
`\label{ex-mmc}`, `\label{ex-qs}`). -/
def exVecMC : Fin 3 → ℚ[X] := ![X ^ 6 + 1, X ^ 3, X]

theorem exVecMC_def : exVecMC = ![X ^ 6 + 1, X ^ 3, X] := by unfold exVecMC; rfl

lemma vecDeg_exVecMC : vecDeg exVecMC = 6 := by rw [vecDeg_fin3, exVecMC_def]; simp

/-- Normalized minimal Bézout vector `b₁ = [1, -t^3, 0]ᵀ` of `exVecMC` (`\label{ex-bez}`). -/
def exBez1 : Fin 3 → ℚ[X] := ![1, -X ^ 3, 0]

theorem exBez1_def : exBez1 = ![1, -X ^ 3, 0] := by unfold exBez1; rfl

/-- Normalized minimal Bézout vector `b₂ = [1, -t^3 - 1, t^2]ᵀ` (`\label{ex-bez}`). -/
def exBez2 : Fin 3 → ℚ[X] := ![1, -X ^ 3 - 1, X ^ 2]

theorem exBez2_def : exBez2 = ![1, -X ^ 3 - 1, X ^ 2] := by unfold exBez2; rfl

/-- Non-minimal normalized Bézout vector `b₃ = [1 + t, -t^3 - t^4, -1]ᵀ` (`\label{ex-bez}`). -/
def exBez3 : Fin 3 → ℚ[X] := ![1 + X, -X ^ 3 - X ^ 4, -1]

theorem exBez3_def : exBez3 = ![1 + X, -X ^ 3 - X ^ 4, -1] := by unfold exBez3; rfl

theorem vecDeg_exBez1 : vecDeg exBez1 = 3 := by rw [vecDeg_fin3, exBez1_def]; simp

theorem vecDeg_exBez2 : vecDeg exBez2 = 3 := by
  rw [vecDeg_fin3, exBez2_def]; simp [show (-X ^ 3 - 1 : ℚ[X]).natDegree = 3 by compute_degree!]

theorem vecDeg_exBez3 : vecDeg exBez3 = 4 := by
  rw [vecDeg_fin3, exBez3_def]
  simp [show (-X ^ 3 - X ^ 4 : ℚ[X]).natDegree = 4 by compute_degree!]

private lemma exVecMC_dot_exBez1 : vecDot exVecMC exBez1 = C (1 : ℚ) := by
  rw [vecDot_fin3, exVecMC_def, exBez1_def, C_1]; simp only [vec3_0, vec3_1, vec3_2]; ring

theorem exVecMC_vecGcd : vecGcd exVecMC = 1 :=
  (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero exVecMC_dot_exBez1).1

theorem exBez1_isNormalizedBezout : IsNormalizedBezoutVector exVecMC exBez1 := by
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one exVecMC_vecGcd, exVecMC_dot_exBez1, C_1]

theorem exBez2_isNormalizedBezout : IsNormalizedBezoutVector exVecMC exBez2 := by
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one exVecMC_vecGcd, vecDot_fin3, exVecMC_def,
    exBez2_def]; simp only [vec3_0, vec3_1, vec3_2]; ring

theorem exBez3_isNormalizedBezout : IsNormalizedBezoutVector exVecMC exBez3 := by
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one exVecMC_vecGcd, vecDot_fin3, exVecMC_def,
    exBez3_def]; simp only [vec3_0, vec3_1, vec3_2]; ring

theorem minBezoutDeg_exVecMC : minBezoutDeg exVecMC = 3 := by
  refine le_antisymm
    ((minBezoutDeg_le exBez1_isNormalizedBezout.isBezoutVector).trans_eq vecDeg_exBez1) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb_norm, _, hb_deg⟩ := exists_isMinDegBezoutVector_vecDeg_eq exVecMC
  have hdeg : vecDeg b ≤ 2 := by omega
  have hb1 : (b 1).natDegree ≤ 2 := (natDegree_le_vecDeg b 1).trans hdeg
  have hb2 : (b 2).natDegree ≤ 2 := (natDegree_le_vecDeg b 2).trans hdeg
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one exVecMC_vecGcd, vecDot_fin3,
    exVecMC_def] at hb_norm
  change (X ^ 6 + 1) * b 0 + X ^ 3 * b 1 + X * b 2 = 1 at hb_norm
  by_cases h0 : b 0 = 0
  · have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hb_norm
    rw [h0, mul_zero, zero_add, Polynomial.X_dvd_iff.mp (dvd_add (dvd_mul_of_dvd_left
      (dvd_pow_self _ (by decide)) _) (dvd_mul_right _ _)), Polynomial.coeff_one,
      ite_eq_left rfl] at hc
    exact zero_ne_one hc
  · let k := 6 + (b 0).natDegree
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff k) hb_norm
    have h0c : ((X ^ 6 + 1) * b 0).coeff k = (b 0).leadingCoeff := by
      rw [add_mul, one_mul, coeff_add, mul_comm (X ^ 6 : ℚ[X]), Polynomial.coeff_mul_X_pow',
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), show k - 6 = (b 0).natDegree by
          omega, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (b 0).natDegree < k),
        add_zero]; rfl
    rw [coeff_add, coeff_add, h0c, Polynomial.coeff_eq_zero_of_natDegree_lt
        (Polynomial.natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (Polynomial.natDegree_mul_le.trans_lt (by rw [natDegree_X]; omega)),
      add_zero, add_zero, Polynomial.coeff_one, ite_eq_right (by omega)] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc

theorem exBez1_isMinDegBezout : IsMinDegBezoutVector exVecMC exBez1 :=
  (isMinDegBezoutVector_def _ _).mpr ⟨exBez1_isNormalizedBezout.isBezoutVector, fun _ hb' ↦
    vecDeg_exBez1.trans_le (minBezoutDeg_exVecMC.symm.trans_le (minBezoutDeg_le hb'))⟩

theorem exBez2_isMinDegBezout : IsMinDegBezoutVector exVecMC exBez2 :=
  (isMinDegBezoutVector_def _ _).mpr ⟨exBez2_isNormalizedBezout.isBezoutVector, fun _ hb' ↦
    vecDeg_exBez2.trans_le (minBezoutDeg_exVecMC.symm.trans_le (minBezoutDeg_le hb'))⟩

theorem exBez3_not_isMinDegBezout : ¬ IsMinDegBezoutVector exVecMC exBez3 := fun h ↦ by
  have hdeg := h.vecDeg_eq_minBezoutDeg; rw [vecDeg_exBez3, minBezoutDeg_exVecMC] at hdeg; omega

/-- Normalized `μ`-basis `[u₁, u₂]` of `exVecMC` (`\label{ex-mub}`). -/
def exMuV : Fin 2 → Fin 3 → ℚ[X] := ![![0, -1, X ^ 2], ![X, -X ^ 4, -1]]

theorem exMuV_def : exMuV = ![![0, -1, X ^ 2], ![X, -X ^ 4, -1]] := by unfold exMuV; rfl

theorem exMuV_isNormalizedMuBasis : IsNormalizedMuBasis exVecMC exMuV := by
  rw [isNormalizedMuBasis_def]; refine ⟨by decide, exVecMC_vecGcd, ?_, ?_⟩
  · rw [Fin.sum_univ_two, exMuV_def, vecDeg_exVecMC, vecDeg_fin3, vecDeg_fin3]; simp
  · rw [exMuV_def, exVecMC_def, outerProd_explicit3]
    refine funext (forall_fin3 ?_ ?_ ?_) <;> (simp only [vec3_0, vec3_1, vec3_2]; ring)

/-- Normalized `μ`-basis of `exBez1` (`\label{ex-mmc}`). -/
def exMuB1 : Fin 2 → Fin 3 → ℚ[X] := ![![0, 0, -1], ![X ^ 3, 1, 0]]

theorem exMuB1_def : exMuB1 = ![![0, 0, -1], ![X ^ 3, 1, 0]] := by unfold exMuB1; rfl

lemma exBez1_vecGcd : vecGcd exBez1 = 1 :=
  (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero exVecMC_dot_exBez1).2

theorem exMuB1_isNormalizedMuBasis : IsNormalizedMuBasis exBez1 exMuB1 := by
  rw [isNormalizedMuBasis_def]; refine ⟨by decide, exBez1_vecGcd, ?_, ?_⟩
  · rw [Fin.sum_univ_two, exMuB1_def, vecDeg_exBez1, vecDeg_fin3, vecDeg_fin3]; simp
  · rw [exMuB1_def, exBez1_def, outerProd_explicit3]
    refine funext (forall_fin3 ?_ ?_ ?_) <;> simp

/-- Matrix completion `M₁` of `exVecMC` (`\label{ex-mc}`, `\label{ex-mmc}`). -/
def exM1 : Matrix (Fin 3) (Fin 3) ℚ[X] := ![![X ^ 6 + 1, 0, X ^ 3], ![X ^ 3, 0, 1], ![X, -1, 0]]

theorem exM1_def : exM1 = ![![X ^ 6 + 1, 0, X ^ 3], ![X ^ 3, 0, 1], ![X, -1, 0]] := by
  unfold exM1; rfl

/-- Matrix completion `M₂` of `exVecMC` (`\label{ex-mc}`, `\label{ex-mmc}`). -/
def exM2 : Matrix (Fin 3) (Fin 3) ℚ[X] := ![![X ^ 6 + 1, 1, -X ^ 2], ![X ^ 3, 1, 0], ![X, X, 1]]

theorem exM2_def : exM2 = ![![X ^ 6 + 1, 1, -X ^ 2], ![X ^ 3, 1, 0], ![X, X, 1]] := by
  unfold exM2; rfl

/-- Non-minimal matrix completion `M₃` of `exVecMC` (`\label{ex-mc}`). -/
def exM3 : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  ![![X ^ 6 + 1, 1, X ^ 3], ![X ^ 3, 0, 1], ![X, X - 1, 0]]

theorem exM3_def : exM3 = ![![X ^ 6 + 1, 1, X ^ 3], ![X ^ 3, 0, 1], ![X, X - 1, 0]] := by
  unfold exM3; rfl

lemma exM1_eq_adjoinCol : exM1 = adjoinCol exVecMC exMuB1 := Matrix.ext fun i j ↦ by
  rw [exM1_def, adjoinCol_def, exVecMC_def, exMuB1_def]; fin_cases i <;> fin_cases j <;> rfl

theorem exM1_isMinDegMatrixCompletion : IsMinDegMatrixCompletion exVecMC exM1 := exM1_eq_adjoinCol
  ▸ (thm_mc exVecMC_vecGcd exBez1_isNormalizedBezout exMuB1_isNormalizedMuBasis).2.2
    exBez1_isMinDegBezout

theorem matDeg_exM1 : matDeg exM1 = 9 := by rw [exM1_eq_adjoinCol, (thm_mc exVecMC_vecGcd
  exBez1_isNormalizedBezout exMuB1_isNormalizedMuBasis).2.1, vecDeg_exVecMC, vecDeg_exBez1]

theorem exM2_isMatrixCompletion : IsMatrixCompletion exVecMC exM2 :=
  (isMatrixCompletion_def exVecMC exM2).mpr ⟨fun i ↦ by fin_cases i <;>
    (rw [exM2_def, exVecMC_def]; rfl), by rw [Matrix.det_fin_three, exM2_def]; simp; ring⟩

theorem matDeg_exM2 : matDeg exM2 = 9 := by rw [matDeg_fin3_eq, exM2_def]; simp

theorem exM2_isMinDegMatrixCompletion : IsMinDegMatrixCompletion exVecMC exM2 := by
  rw [cor_mmc exM2_isMatrixCompletion, matDeg_exM2, vecDeg_exVecMC, minBezoutDeg_exVecMC]

theorem exM3_isMatrixCompletion : IsMatrixCompletion exVecMC exM3 :=
  (isMatrixCompletion_def exVecMC exM3).mpr ⟨fun i ↦ by fin_cases i <;>
    (rw [exM3_def, exVecMC_def]; rfl), by rw [Matrix.det_fin_three, exM3_def]; simp; ring⟩

theorem matDeg_exM3 : matDeg exM3 = 10 := by
  rw [matDeg_fin3_eq, exM3_def]; simp [show (X - 1 : ℚ[X]).natDegree = 1 by compute_degree!]

theorem exM3_not_isMinDegMatrixCompletion : ¬ IsMinDegMatrixCompletion exVecMC exM3 := by
  rw [cor_mmc exM3_isMatrixCompletion, matDeg_exM3, vecDeg_exVecMC, minBezoutDeg_exVecMC]; omega

/-- Column-wise optimal Quillen–Suslin matrix `Q = [b₁, u₁, u₂]` of `exVecMC`
(`\label{ex-qs}`). -/
def exQS : Matrix (Fin 3) (Fin 3) ℚ[X] := adjoinCol exBez1 exMuV

theorem exQS_def : exQS = adjoinCol exBez1 exMuV := by unfold exQS; rfl

theorem exQS_isQuillenSuslinMatrix : IsQuillenSuslinMatrix exVecMC exQS :=
  exQS_def ▸ isQuillenSuslinMatrix_adjoinCol exVecMC_vecGcd exBez1_isNormalizedBezout
    exMuV_isNormalizedMuBasis

private lemma exQS_eq : exQS = ![![1, 0, X], ![-X ^ 3, -1, -X ^ 4], ![0, X ^ 2, -1]] := by
  refine Matrix.ext fun i j ↦ ?_
  rw [exQS_def, adjoinCol_def, exBez1_def, exMuV_def]; fin_cases i <;> fin_cases j <;> simp

theorem invTranspose_exQS_eq : invTranspose exQS =
    ![![X ^ 6 + 1, -X ^ 3, -X ^ 5], ![X ^ 3, -1, -X ^ 2], ![X, 0, -1]] := by
  refine invTranspose_eq_of_entries3
    ((isQuillenSuslinMatrix_def exVecMC exQS).mp exQS_isQuillenSuslinMatrix).1 fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> (rw [exQS_eq]; simp) <;> ring

theorem invTranspose_exQS_isMatrixCompletion : IsMatrixCompletion exVecMC (invTranspose exQS) :=
  exQS_isQuillenSuslinMatrix.isMatrixCompletion_invTranspose

theorem matDeg_invTranspose_exQS : matDeg (invTranspose exQS) = 14 := by
  rw [matDeg_fin3_eq, invTranspose_exQS_eq]; simp

theorem invTranspose_exQS_not_isMinDegMatrixCompletion :
    ¬ IsMinDegMatrixCompletion exVecMC (invTranspose exQS) := by
  rw [cor_mmc invTranspose_exQS_isMatrixCompletion, matDeg_invTranspose_exQS, vecDeg_exVecMC,
    minBezoutDeg_exVecMC]; omega

theorem invTranspose_exM1_eq :
    invTranspose exM1 = ![![1, X, -X ^ 3], ![-X ^ 3, -X ^ 4, X ^ 6 + 1], ![0, -1, 0]] := by
  have hmc := ((isMinDegMatrixCompletion_def exVecMC exM1).mp exM1_isMinDegMatrixCompletion).1
  refine invTranspose_eq_of_entries3 ((isMatrixCompletion_def exVecMC exM1).mp hmc).2 fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> (rw [exM1_def]; simp) <;> ring

theorem invTranspose_exM1_isQuillenSuslinMatrix :
    IsQuillenSuslinMatrix exVecMC (invTranspose exM1) :=
  ((isMinDegMatrixCompletion_def exVecMC exM1).mp
    exM1_isMinDegMatrixCompletion).1.isQuillenSuslinMatrix_invTranspose

theorem exQS_col_deg_strictly_better_than_invTranspose_exM1 :
    vecDeg (fun i ↦ exQS i 1) < vecDeg (fun i ↦ invTranspose exM1 i 1) ∧
    vecDeg (fun i ↦ exQS i 2) < vecDeg (fun i ↦ invTranspose exM1 i 2) := by
  rw [show vecDeg (fun i ↦ exQS i 1) = 2 by rw [vecDeg_fin3, exQS_eq]; simp,
    show vecDeg (fun i ↦ invTranspose exM1 i 1) = 4 by
      rw [vecDeg_fin3, invTranspose_exM1_eq]; simp,
    show vecDeg (fun i ↦ exQS i 2) = 4 by rw [vecDeg_fin3, exQS_eq]; simp,
    show vecDeg (fun i ↦ invTranspose exM1 i 2) = 6 by
      rw [vecDeg_fin3, invTranspose_exM1_eq]; simp]; omega

end Sections34MatrixCompletionAndQuillenSuslin

section RemarkEqDegMC

/-- Vector `v = [t^3, t, 1]ᵀ` from Remark `\label{eq-deg-mc}` (`arXiv-2024-07-11.tex`). -/
def exDropVec : Fin 3 → ℚ[X] := ![X ^ 3, X, 1]

theorem exDropVec_def : exDropVec = ![X ^ 3, X, 1] := by unfold exDropVec; rfl

theorem exDropVec_isRegular : IsRegularPolyVec exDropVec := by
  rw [isRegularPolyVec_def]; refine ⟨?_, ?_, ?_⟩
  · have hdot : vecDot exDropVec ![0, 0, 1] = C (1 : ℚ) := by
      rw [vecDot_fin3, exDropVec_def, C_1]; simp
    exact (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero hdot).1
  · refine linearIndependent_fin3_of_coeffs exDropVec 3 1 0 (M := 1) ?_ ?_ ?_ (by simp) <;>
      refine forall_fin3 ?_ ?_ ?_ <;> (rw [exDropVec_def]; simp [coeff_X, coeff_one])
  · rw [vecDeg_fin3, exDropVec_def]; simp

/-- Non-minimal matrix completion `N(v)` before equivariantization (`\label{eq-deg-mc}`). -/
def exDropN : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  ![![X ^ 3, X ^ 2, -1], ![X, 1, 0], ![1, 0, -X ^ 3]]

theorem exDropN_def : exDropN = ![![X ^ 3, X ^ 2, -1], ![X, 1, 0], ![1, 0, -X ^ 3]] := by
  unfold exDropN; rfl

/-- Lower-degree equivariantized completion `Ñ(v)` (`\label{eq-deg-mc}`). -/
def exDropNtilde : Matrix (Fin 3) (Fin 3) ℚ[X] := ![![X ^ 3, -1, 0], ![X, 0, -1], ![1, -1, X ^ 2]]

theorem exDropNtilde_def : exDropNtilde = ![![X ^ 3, -1, 0], ![X, 0, -1], ![1, -1, X ^ 2]] := by
  unfold exDropNtilde; rfl

theorem exDropN_isMatrixCompletion : IsMatrixCompletion exDropVec exDropN :=
  (isMatrixCompletion_def exDropVec exDropN).mpr ⟨fun i ↦ by fin_cases i <;>
    (rw [exDropN_def, exDropVec_def]; rfl), by rw [Matrix.det_fin_three, exDropN_def]; simp; ring⟩

theorem exDropNtilde_isMatrixCompletion : IsMatrixCompletion exDropVec exDropNtilde :=
  (isMatrixCompletion_def exDropVec exDropNtilde).mpr ⟨fun i ↦ by fin_cases i <;>
    (rw [exDropNtilde_def, exDropVec_def]; rfl),
    by rw [Matrix.det_fin_three, exDropNtilde_def]; simp; ring⟩

theorem matDeg_exDropN : matDeg exDropN = 8 := by rw [matDeg_fin3_eq, exDropN_def]; simp

theorem matDeg_exDropNtilde : matDeg exDropNtilde = 5 := by
  rw [matDeg_fin3_eq, exDropNtilde_def]; simp

theorem matDeg_exDropNtilde_lt_exDropN : matDeg exDropNtilde < matDeg exDropN := by
  rw [matDeg_exDropNtilde, matDeg_exDropN]; omega

private lemma isRightPivot_coeffMat_gen {d : ℕ} (v : Fin 3 → ℚ[X]) (j : Fin (d + 1))
    (w : Fin 3 → ℚ)
    (hr : ∀ m : Fin (d + 1), j < m →
      w 0 * (v 0).coeff m.1 + w 1 * (v 1).coeff m.1 + w 2 * (v 2).coeff m.1 = 0)
    (hne : w 0 * (v 0).coeff j.1 + w 1 * (v 1).coeff j.1 + w 2 * (v 2).coeff j.1 ≠ 0) :
    IsRightPivot (coeffMat v d) j := by
  rw [isRightPivot_iff]; intro hmem
  let φ : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f ↦ w 0 * f 0 + w 1 * f 1 + w 2 * f 2
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : Submodule.span ℚ { f | ∃ m : Fin (d + 1), j < m ∧ f = fun i ↦ coeffMat v d i m } ≤
      LinearMap.ker φ := Submodule.span_le.mpr fun _ ⟨m, hm, hfm⟩ ↦ hfm ▸ by
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk,
      coeffMat_apply] using hr m hm
  exact hne (by simpa only [φ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
    coeffMat_apply] using hker hmem)

/-- Regular polynomial vector `exDropReg : RegularPolyVec ℚ 3` (`\label{eq-deg-mc}`). -/
def exDropReg : RegularPolyVec ℚ 3 := ⟨exDropVec, exDropVec_isRegular⟩

theorem exDropReg_def : exDropReg = ⟨exDropVec, exDropVec_isRegular⟩ := by
  unfold exDropReg; rfl

private lemma exDropReg_coe : exDropReg.1 = exDropVec := by rw [exDropReg_def]

private lemma vecDeg_exDropVec : vecDeg exDropVec = 3 := by
  rw [vecDeg_fin3, exDropVec_def]; dsimp
  rw [show (X ^ 3 : ℚ[X]).natDegree = 3 by compute_degree!, natDegree_X, natDegree_one]; norm_num

private lemma pivots_exDropReg :
    ((rightPivotIdx exDropReg 0).1 = 0 ∧ (rightPivotIdx exDropReg 1).1 = 1 ∧
      (rightPivotIdx exDropReg 2).1 = 3) ∧ rightmostNonPivotIdx exDropReg = 2 := by
  have hp : (rightPivotIdx exDropReg 0).1 = 0 ∧ (rightPivotIdx exDropReg 1).1 = 1 ∧
      (rightPivotIdx exDropReg 2).1 = 3 := by
    refine rightPivotIdx_fin3_eq exDropReg vecDeg_exDropVec (by decide) (by decide) (by decide)
      (isRightPivot_coeffMat_gen exDropReg.1 0 ![0, 0, 1] (fun m hm ↦ ?_) ?_)
      (isRightPivot_coeffMat_gen exDropReg.1 1 ![0, 1, 0] (fun m hm ↦ ?_) ?_)
      (isRightPivot_coeffMat_gen exDropReg.1 3 ![1, 0, 0] (fun m hm ↦
        absurd (Fin.lt_def.mp hm) (by have := m.2; dsimp; omega)) ?_)
    · rcases (by have := Fin.lt_def.mp hm; have := m.2; dsimp at *; omega :
        m.1 = 1 ∨ m.1 = 2 ∨ m.1 = 3) with hm1 | hm2 | hm3 <;>
        [rw [hm1]; rw [hm2]; rw [hm3]] <;>
        (rw [exDropReg_coe, exDropVec_def]; simp [coeff_X, coeff_one])
    · rw [exDropReg_coe, exDropVec_def]; simp
    · rcases (by have := Fin.lt_def.mp hm; have := m.2; dsimp at *; omega :
        m.1 = 2 ∨ m.1 = 3) with hm2 | hm3 <;> [rw [hm2]; rw [hm3]] <;>
        (rw [exDropReg_coe, exDropVec_def]; simp [coeff_X, coeff_one])
    · rw [exDropReg_coe, exDropVec_def]; simp
    · rw [exDropReg_coe, exDropVec_def]; simp
  exact ⟨hp, rightmostNonPivotIdx_eq_of_fin3 exDropReg vecDeg_exDropVec (by decide)
    (forall_fin3 (hp.1.symm ▸ by decide) (hp.2.1.symm ▸ by decide) (hp.2.2.symm ▸ by decide))
    fun m _ hm3 ↦ by rw [show m = 3 by omega]; exact ⟨2, hp.2.2⟩⟩

/-- Canonical `SL₃(ℚ)` matrix `L` for `exDropVec` (`\label{eq-deg-mc}`). -/
def exDropL : Matrix.SpecialLinearGroup (Fin 3) ℚ :=
  let M : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]]
  ⟨M, by rw [Matrix.det_fin_three]; simp [M]⟩

theorem exDropL_def :
    exDropL.1 = ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]] := by unfold exDropL; rfl

theorem sectionSL_exDropReg : sectionSL exDropReg = exDropL := by
  obtain ⟨hp, _⟩ := pivots_exDropReg
  let V : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  refine Subtype.ext ?_
  rw [exDropL_def]
  refine sectionSL_fin3_of_pivots exDropReg V _ (-1) hp ?_
    (by rw [Matrix.det_fin_three]; simp [V]) (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl) (forall_fin3 (by simp [V]) (by simp [V]) (by simp [V]))
  intro i j
  rw [exDropReg_coe, exDropVec_def]
  fin_cases i <;> fin_cases j <;> simp [V, coeff_X, coeff_one]

/-- Canonicalized vector `L⁻¹ · exDropVec = [1, t, -t^3]ᵀ` (`\label{eq-deg-mc}`). -/
def exDropVbar : Fin 3 → ℚ[X] := ![1, X, -X ^ 3]

theorem exDropVbar_def : exDropVbar = ![1, X, -X ^ 3] := by unfold exDropVbar; rfl

private lemma canonMap_sl_exDropReg :
    (canonMap slActReg sectionSL exDropReg).1 = exDropVbar := by
  refine canonMap_slActReg_eq_of_slActVec (funext (forall_fin3 ?_ ?_ ?_)) <;>
    · rw [slActVec_apply, Fin.sum_univ_three, sectionSL_exDropReg, exDropL_def, exDropVbar_def,
        exDropReg_coe, exDropVec_def]
      simp [vec3_2]

theorem sectionShiftVal_exDropReg : sectionShiftVal exDropReg = 0 := by
  obtain ⟨_, hk⟩ := pivots_exDropReg
  rw [sectionShiftVal_fin3 exDropReg vecDeg_exDropVec hk (r₀ := 2) rfl canonMap_sl_exDropReg,
    exDropVbar_def]
  simp [coeff_X_pow]

theorem sectionProd_exDropReg : sectionProd exDropReg = (exDropL, 1) := by
  have hs : sectionShift exDropReg = 1 := by
    rw [sectionShift_def, sectionShiftVal_exDropReg, ofAdd_zero]
  have hcan : canonMap shiftActReg sectionShift exDropReg = exDropReg := by
    rw [canonMap_apply, hs, inv_one, isGroupAction_shiftActReg.one]
  rw [sectionProd_def, hcan, sectionSL_exDropReg, hs]

theorem canonMap_sectionProd_exDropReg :
    (canonMap lsActReg sectionProd exDropReg).1 = exDropVbar := by
  rw [canonMap_apply, lsActReg_coe, sectionProd_exDropReg, Prod.inv_mk, inv_one, lsActVec_apply,
    isGroupAction_shiftActVec.one, ← slActReg_coe, ← sectionSL_exDropReg,
    ← canonMap_apply slActReg sectionSL exDropReg, canonMap_sl_exDropReg]

/-- Matrix completion `N(L⁻¹ · v)` for `exDropVbar` such that `L · N(L⁻¹ · v) = Ñ(v)`
(`\label{eq-deg-mc}`). -/
def exDropNbar : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  ![![1, -1, X ^ 2], ![X, 0, -1], ![-X ^ 3, 1, 0]]

theorem exDropNbar_def :
    exDropNbar = ![![1, -1, X ^ 2], ![X, 0, -1], ![-X ^ 3, 1, 0]] := by unfold exDropNbar; rfl

theorem exDropNbar_isMatrixCompletion : IsMatrixCompletion exDropVbar exDropNbar :=
  (isMatrixCompletion_def exDropVbar exDropNbar).mpr ⟨fun i ↦ by fin_cases i <;>
    (rw [exDropNbar_def, exDropVbar_def]; rfl),
    by rw [Matrix.det_fin_three, exDropNbar_def]; simp; ring⟩

theorem lsActMat_exDropNbar_eq_exDropNtilde :
    lsActMat (sectionProd exDropReg) exDropNbar = exDropNtilde := by
  rw [sectionProd_exDropReg, lsActMat_apply, isGroupAction_shiftActMat.one]
  refine Matrix.ext fun i j ↦ ?_
  rw [slActMat_apply, Fin.sum_univ_three, exDropL_def, exDropNbar_def, exDropNtilde_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Non-minimal matrix-completion map `𝒩` realizing `(exDropVec ↦ exDropN)` and
`(exDropVbar ↦ exDropNbar)` while falling back to `algMMC` elsewhere (`\label{eq-deg-mc}`). -/
def exDropNMap (v : RegularPolyVec ℚ 3) : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  @ite _ (v.1 = exDropVec) (Classical.propDecidable _) exDropN
    (@ite _ (v.1 = exDropVbar) (Classical.propDecidable _) exDropNbar (algMMC v))

theorem exDropNMap_def (v : RegularPolyVec ℚ 3) :
    exDropNMap v = @ite _ (v.1 = exDropVec) (Classical.propDecidable _) exDropN
      (@ite _ (v.1 = exDropVbar) (Classical.propDecidable _) exDropNbar (algMMC v)) := by
  unfold exDropNMap; rfl

private lemma exDropVbar_ne_exDropVec : exDropVbar ≠ exDropVec := by
  intro heq
  have h0 := congrArg (fun f : Fin 3 → ℚ[X] ↦ (f 0).coeff 0) heq
  rw [exDropVbar_def, exDropVec_def] at h0
  simp at h0

theorem exDropNMap_isMatrixCompletionMap : IsMatrixCompletionMap exDropNMap := by
  rw [isMatrixCompletionMap_def]
  intro v
  rw [exDropNMap_def]
  split_ifs with h1 h2
  · rw [h1]; exact exDropN_isMatrixCompletion
  · rw [h2]; exact exDropNbar_isMatrixCompletion
  · exact algMMC_isMatrixCompletion v

theorem exDropNMap_not_isMinDegMatrixCompletionMap :
    ¬ IsMinDegMatrixCompletionMap exDropNMap := by
  intro hmin
  have h1 := ((isMinDegMatrixCompletion_def exDropVec (exDropNMap exDropReg)).mp
    ((isMinDegMatrixCompletionMap_def exDropNMap).mp hmin exDropReg)).2
    exDropNtilde exDropNtilde_isMatrixCompletion
  have h2 : exDropNMap exDropReg = exDropN := by
    rw [exDropNMap_def, exDropReg_coe, ite_eq_left rfl]
  rw [h2, matDeg_exDropN, matDeg_exDropNtilde] at h1
  omega

theorem equivariantize_exDropNMap_exDropReg :
    equivariantize lsActReg lsActMat sectionProd exDropNMap exDropReg = exDropNtilde := by
  rw [equivariantize_apply, exDropNMap_def, canonMap_sectionProd_exDropReg,
    ite_eq_right exDropVbar_ne_exDropVec, ite_eq_left rfl, lsActMat_exDropNbar_eq_exDropNtilde]

theorem matDeg_equivariantize_exDropNMap_lt :
    matDeg (equivariantize lsActReg lsActMat sectionProd exDropNMap exDropReg) <
      matDeg (exDropNMap exDropReg) := by
  rw [equivariantize_exDropNMap_exDropReg, exDropNMap_def, exDropReg_coe, ite_eq_left rfl]
  exact matDeg_exDropNtilde_lt_exDropN

end RemarkEqDegMC

section Section33DiscontinuityExample

/-- One-parameter family `v_c = [t^4 + 5, t^3 + 7, c t^2 + t + 4]ᵀ` (`\label{ex-disc}`). -/
def exDiscVec (c : ℚ) : Fin 3 → ℚ[X] := ![X ^ 4 + 5, X ^ 3 + 7, C c * X ^ 2 + X + 4]

theorem exDiscVec_def (c : ℚ) :
    exDiscVec c = ![X ^ 4 + 5, X ^ 3 + 7, C c * X ^ 2 + X + 4] := by unfold exDiscVec; rfl

private lemma exDiscVec_poly4 (c : ℚ) :
    exDiscVec c 0 = C 1 * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 5 ∧
    exDiscVec c 1 = C 0 * X ^ 4 + C 1 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 7 ∧
    exDiscVec c 2 = C 0 * X ^ 4 + C 0 * X ^ 3 + C c * X ^ 2 + C 1 * X + C 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [exDiscVec_def, vec3_0]; rw [exDiscVec_def, vec3_1];
    rw [exDiscVec_def, vec3_2]] <;> simp [map_ofNat]

private lemma vecDeg_exDiscVec (c : ℚ) : vecDeg (exDiscVec c) = 4 := by
  obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 c
  have h4 : (exDiscVec c 0).natDegree = 4 := by rw [exDiscVec_def, vec3_0]; compute_degree!
  exact le_antisymm (vecDeg_le_iff.mpr (forall_fin3 (h0 ▸ poly4_natDegree_le _ _ _ _ _)
    (h1 ▸ poly4_natDegree_le _ _ _ _ _) (h2 ▸ poly4_natDegree_le _ _ _ _ _)))
    (h4 ▸ natDegree_le_vecDeg (exDiscVec c) 0)

theorem exDiscVec_isRegular (c : ℚ) : IsRegularPolyVec (exDiscVec c) := by
  rw [isRegularPolyVec_def]; refine ⟨?_, ?_, ?_⟩
  · have hdot : vecDot (exDiscVec c) ![49 * X ^ 2 + 35 * X + 25,
        -49 * X ^ 3 - 35 * X ^ 2 - 25 * X + 343, 0] = C (2526 : ℚ) := by
      rw [vecDot_fin3, exDiscVec_def]; simp only [vec3_0, vec3_1, vec3_2, map_ofNat]; ring
    exact (vecGcd_eq_one_of_vecDot_eq_C (by norm_num) hdot).1
  · obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 c
    refine linearIndependent_fin3_of_coeffs (exDiscVec c) 4 3 1 (M := 1) ?_ ?_ ?_ (by simp) <;>
      exact forall_fin3 (by rw [h0, coeff_poly4]; simp)
        (by rw [h1, coeff_poly4]; simp) (by rw [h2, coeff_poly4]; simp)
  · rw [vecDeg_exDiscVec]; omega

/-- Parametric regular polynomial vector `exDiscReg c : RegularPolyVec ℚ 3`. -/
def exDiscReg (c : ℚ) : RegularPolyVec ℚ 3 := ⟨exDiscVec c, exDiscVec_isRegular c⟩

theorem exDiscReg_def (c : ℚ) : exDiscReg c = ⟨exDiscVec c, exDiscVec_isRegular c⟩ := by
  unfold exDiscReg; rfl

private lemma exDiscReg_coe (c : ℚ) : (exDiscReg c).1 = exDiscVec c := by rw [exDiscReg_def]

private lemma pivots_exDiscReg_ne_zero {c : ℚ} (hc : c ≠ 0) :
    ((rightPivotIdx (exDiscReg c) 0).1 = 2 ∧ (rightPivotIdx (exDiscReg c) 1).1 = 3 ∧
      (rightPivotIdx (exDiscReg c) 2).1 = 4) ∧ rightmostNonPivotIdx (exDiscReg c) = 1 := by
  obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 c
  exact pivots_234 (exDiscReg c) (vecDeg_exDiscVec c)
    (by rw [exDiscReg_coe, h0, coeff_poly4]) (by rw [exDiscReg_coe, h1, coeff_poly4])
    (by rw [exDiscReg_coe, h2, coeff_poly4]) (by rw [exDiscReg_coe, h1, coeff_poly4])
    (by rw [exDiscReg_coe, h2, coeff_poly4]) (by rw [exDiscReg_coe, h2, coeff_poly4]; exact hc)

theorem sectionSL_exDiscReg_ne_zero {c : ℚ} (hc : c ≠ 0) :
    (sectionSL (exDiscReg c)).1 = ![![0, 0, -1 / c], ![0, 1, 0], ![c, 0, 0]] := by
  obtain ⟨hp, _⟩ := pivots_exDiscReg_ne_zero hc; obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 c
  let V : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![0, 1, 0], ![c, 0, 0]]
  refine sectionSL_fin3_of_pivots (exDiscReg c) V _ (-c) hp
    (by refine forall_fin3 ?_ ?_ ?_ <;> [rw [exDiscReg_coe, h0]; rw [exDiscReg_coe, h1];
        rw [exDiscReg_coe, h2]] <;> refine forall_fin3 ?_ ?_ ?_ <;> (rw [coeff_poly4]; simp [V]))
    (by rw [Matrix.det_fin_three]; simp [V]) (forall_fin3 rfl rfl rfl) (forall_fin3 rfl rfl rfl)
    (forall_fin3 (by change -1 / c = 1 / -c; ring) (by simp [V]) (by simp [V]))

theorem sectionShiftVal_exDiscReg_ne_zero {c : ℚ} (hc : c ≠ 0) :
    sectionShiftVal (exDiscReg c) = 1 / (2 * c) := by
  obtain ⟨_, hk⟩ := pivots_exDiscReg_ne_zero hc; obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 c
  let w0 : ℚ[X] := C 0 * X ^ 4 + C 0 * X ^ 3 + C 1 * X ^ 2 + C (1 / c) * X + C (4 / c)
  let w1 : ℚ[X] := C 0 * X ^ 4 + C 1 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 7
  let w2 : ℚ[X] := C (-c) * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C (-5 * c)
  have hw_sl : slActVec (sectionSL (exDiscReg c)) ![w0, w1, w2] = (exDiscReg c).1 := by
    refine funext (forall_fin3 ?_ ?_ ?_) <;>
      · rw [slActVec_apply, Fin.sum_univ_three, sectionSL_exDiscReg_ne_zero hc, exDiscReg_coe]
        simp only [vec3_0, vec3_1, vec3_2, w0, w1, w2]; rw [lincomb3_poly4]
        (first | rw [h0] | rw [h1] | rw [h2])
        refine poly4_ext ?_ ?_ ?_ ?_ ?_ <;> (field_simp; ring)
  rw [sectionShiftVal_fin3 (exDiscReg c) (vecDeg_exDiscVec c) hk (r₀ := 0) rfl
    (canonMap_slActReg_eq_of_slActVec hw_sl)]; simp [w0]; ring

theorem sectionProd_exDiscReg_ne_zero {c : ℚ} (hc : c ≠ 0) :
    ((sectionProd (exDiscReg c)).1).1 =
      ![![3 / (2 * c ^ 2), -2 / c, -1 / c], ![-3 / (2 * c), 1, 0], ![c, 0, 0]] := by
  let u := canonMap shiftActReg sectionShift (exDiscReg c)
  have hs : Multiplicative.toAdd (sectionShift (exDiscReg c))⁻¹ = -1 / (2 * c) := by
    rw [toAdd_inv, toAdd_sectionShift, sectionShiftVal_exDiscReg_ne_zero hc]; ring
  obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 c
  obtain ⟨hu0, hu1, hu2⟩ :
      u.1 0 = C 1 * X ^ 4 + C (-2 / c) * X ^ 3 + C (3 / (2 * c ^ 2)) * X ^ 2 +
        C (-1 / (2 * c ^ 3)) * X + C (1 / (16 * c ^ 4) + 5) ∧
      u.1 1 = C 0 * X ^ 4 + C 1 * X ^ 3 + C (-3 / (2 * c)) * X ^ 2 +
        C (3 / (4 * c ^ 2)) * X + C (-1 / (8 * c ^ 3) + 7) ∧
      u.1 2 = C 0 * X ^ 4 + C 0 * X ^ 3 + C c * X ^ 2 + C 0 * X +
        C (c * (-1 / (2 * c)) ^ 2 + (-1 / (2 * c)) + 4) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · dsimp only [u]; rw [canonMap_apply, shiftActReg_coe, shiftActVec_apply, hs, exDiscReg_coe]
        (first | rw [h0] | rw [h1] | rw [h2])
        rw [shiftPoly_poly4_eq]; refine poly4_ext ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  have hdeg_u : vecDeg (canonMap shiftActReg sectionShift (exDiscReg c)).1 = 4 := by
    rw [canonMap_apply, shiftActReg_coe, vecDeg_shiftActVec, exDiscReg_coe, vecDeg_exDiscVec]
  have hp := (pivots_234 u hdeg_u (by rw [hu0, coeff_poly4]) (by rw [hu1, coeff_poly4])
    (by rw [hu2, coeff_poly4]) (by rw [hu1, coeff_poly4]) (by rw [hu2, coeff_poly4])
    (by rw [hu2, coeff_poly4]; exact hc)).1
  let V : Matrix (Fin 3) (Fin 3) ℚ :=
    ![![3 / (2 * c ^ 2), -2 / c, 1], ![-3 / (2 * c), 1, 0], ![c, 0, 0]]
  rw [sectionProd_def]; refine sectionSL_fin3_of_pivots u V _ (-c) hp
    (by dsimp only [u]; refine forall_fin3 ?_ ?_ ?_ <;> [rw [hu0]; rw [hu1]; rw [hu2]] <;>
        refine forall_fin3 ?_ ?_ ?_ <;> (rw [coeff_poly4]; simp [V]))
    (by rw [Matrix.det_fin_three]; simp [V]) (forall_fin3 rfl rfl rfl) (forall_fin3 rfl rfl rfl)
    (forall_fin3 (by change -1 / c = 1 / -c; ring) (by simp [V]) (by simp [V]))

/-- Matrix-label verification for Example 39 (`\label{ex-disc}`, `arXiv-2024-07-11.tex`): for
`c ≠ 0`, the paper prints `(sectionProd (exDiscReg c)).1` under the label `ρ₁(v_c)`, whereas the
actual `sectionSL (exDiscReg c)` has `(0, 0)` entry `0 ≠ 3 / (2 * c ^ 2)`. -/
theorem ex_disc_erratum_sectionSL_ne {c : ℚ} (hc : c ≠ 0) : (sectionSL (exDiscReg c)).1 ≠
    ![![3 / (2 * c ^ 2), -2 / c, -1 / c], ![-3 / (2 * c), 1, 0], ![c, 0, 0]] := by
  intro heq; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) heq
  rw [sectionSL_exDiscReg_ne_zero hc] at h00
  exact (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)))
    (show (0 : ℚ) = 3 / (2 * c ^ 2) from h00).symm

private lemma pivots_exDiscReg_zero :
    ((rightPivotIdx (exDiscReg 0) 0).1 = 1 ∧ (rightPivotIdx (exDiscReg 0) 1).1 = 3 ∧
      (rightPivotIdx (exDiscReg 0) 2).1 = 4) ∧ rightmostNonPivotIdx (exDiscReg 0) = 2 := by
  obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 0
  refine pivots_134 (exDiscReg 0) (vecDeg_exDiscVec 0) ![0, 0, 1] ![0, 1, 0] ![1, 0, 0]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [exDiscReg_coe, h0, h1, h2]; simp only [vec3_0, vec3_1, vec3_2, coeff_poly4]; norm_num)

theorem sectionSL_exDiscReg_zero :
    (sectionSL (exDiscReg 0)).1 = ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]] := by
  obtain ⟨hp, _⟩ := pivots_exDiscReg_zero; obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 0
  let V : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  refine sectionSL_fin3_of_pivots (exDiscReg 0) V _ (-1) hp
    (by refine forall_fin3 ?_ ?_ ?_ <;> [rw [exDiscReg_coe, h0]; rw [exDiscReg_coe, h1];
        rw [exDiscReg_coe, h2]] <;> refine forall_fin3 ?_ ?_ ?_ <;> (rw [coeff_poly4]; simp [V]))
    (by rw [Matrix.det_fin_three]; simp [V]) (forall_fin3 rfl rfl rfl) (forall_fin3 rfl rfl rfl)
    (forall_fin3 (by simp [V]) (by simp [V]) (by simp [V]))

theorem sectionShiftVal_exDiscReg_zero : sectionShiftVal (exDiscReg 0) = 0 := by
  obtain ⟨_, hk⟩ := pivots_exDiscReg_zero; obtain ⟨h0, h1, h2⟩ := exDiscVec_poly4 0
  let w0 : ℚ[X] := C 0 * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 4
  let w1 : ℚ[X] := C 0 * X ^ 4 + C 1 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 7
  let w2 : ℚ[X] := C (-1) * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C (-5)
  have hw_sl : slActVec (sectionSL (exDiscReg 0)) ![w0, w1, w2] = (exDiscReg 0).1 := by
    refine funext (forall_fin3 ?_ ?_ ?_) <;>
      · rw [slActVec_apply, Fin.sum_univ_three, sectionSL_exDiscReg_zero, exDiscReg_coe]
        simp only [vec3_0, vec3_1, vec3_2, w0, w1, w2]; rw [lincomb3_poly4]
        (first | rw [h0] | rw [h1] | rw [h2]); refine poly4_ext ?_ ?_ ?_ ?_ ?_ <;> norm_num
  rw [sectionShiftVal_fin3 (exDiscReg 0) (vecDeg_exDiscVec 0) hk (r₀ := 1) rfl
    (canonMap_slActReg_eq_of_slActVec hw_sl)]; simp only [vec3_1, w1, coeff_poly4]; norm_num

theorem sectionProd_exDiscReg_zero :
    ((sectionProd (exDiscReg 0)).1).1 = ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]] := by
  rw [sectionProd_def, show canonMap shiftActReg sectionShift (exDiscReg 0) = exDiscReg 0 by
    rw [canonMap_apply, sectionShift_def, sectionShiftVal_exDiscReg_zero, ofAdd_zero, inv_one,
      isGroupAction_shiftActReg.one], sectionSL_exDiscReg_zero]

end Section33DiscontinuityExample

section Section5AlgorithmTrace

/-- Section 5 curve `c(t)` (`ex_EAMFM`, `ex_EMCM`). -/
def exAlgCurve : Fin 3 → ℚ[X] :=
  ![C (1 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + C (2 / 3) * X ^ 3 + X,
    C (2 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + X ^ 3 + 2 * X,
    C (3 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + C (4 / 3) * X ^ 3 + C (5 / 2) * X ^ 2 + 3 * X]

theorem exAlgCurve_def :
    exAlgCurve = ![C (1 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + C (2 / 3) * X ^ 3 + X,
      C (2 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + X ^ 3 + 2 * X,
      C (3 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + C (4 / 3) * X ^ 3 + C (5 / 2) * X ^ 2 + 3 * X] := by
  unfold exAlgCurve; rfl

/-- Section 5 derivative vector `v(t) = c'(t)` (`ex_ES2`). -/
def exAlgVec : Fin 3 → ℚ[X] :=
  ![X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1, 2 * X ^ 4 + X ^ 3 + 3 * X ^ 2 + 2,
    3 * X ^ 4 + X ^ 3 + 4 * X ^ 2 + 5 * X + 3]

theorem exAlgVec_def : exAlgVec = ![X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1,
    2 * X ^ 4 + X ^ 3 + 3 * X ^ 2 + 2, 3 * X ^ 4 + X ^ 3 + 4 * X ^ 2 + 5 * X + 3] := by
  unfold exAlgVec; rfl

private lemma exAlgVec_poly4 :
    exAlgVec 0 = C 1 * X ^ 4 + C 1 * X ^ 3 + C 2 * X ^ 2 + C 0 * X + C 1 ∧
    exAlgVec 1 = C 2 * X ^ 4 + C 1 * X ^ 3 + C 3 * X ^ 2 + C 0 * X + C 2 ∧
    exAlgVec 2 = C 3 * X ^ 4 + C 1 * X ^ 3 + C 4 * X ^ 2 + C 5 * X + C 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [exAlgVec_def, vec3_0]; rw [exAlgVec_def, vec3_1];
    rw [exAlgVec_def, vec3_2]] <;> simp [map_ofNat]

private lemma vecDeg_exAlgVec : vecDeg exAlgVec = 4 := by
  obtain ⟨h0, h1, h2⟩ := exAlgVec_poly4
  have h4 : (exAlgVec 0).natDegree = 4 := by rw [exAlgVec_def, vec3_0]; compute_degree!
  exact le_antisymm (vecDeg_le_iff.mpr (forall_fin3 (h0 ▸ poly4_natDegree_le _ _ _ _ _)
    (h1 ▸ poly4_natDegree_le _ _ _ _ _) (h2 ▸ poly4_natDegree_le _ _ _ _ _)))
    (h4 ▸ natDegree_le_vecDeg exAlgVec 0)

theorem vecDeriv_exAlgCurve : vecDeriv exAlgCurve = exAlgVec := by
  rw [exAlgCurve_def, exAlgVec_def]; refine funext (forall_fin3 ?_ ?_ ?_) <;> rw [vecDeriv_apply]
  · rw [vec3_0, vec3_0, show C (1 / 5 : ℚ) * X ^ 5 + C (1 / 4) * X ^ 4 + C (2 / 3) * X ^ 3 + X =
      C (1 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + C (2 / 3) * X ^ 3 + C 0 * X ^ 2 + C 1 * X by simp,
      deriv_poly5]; norm_num; simp [map_ofNat]
  · rw [vec3_1, vec3_1, show C (2 / 5 : ℚ) * X ^ 5 + C (1 / 4) * X ^ 4 + X ^ 3 + 2 * X =
      C (2 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + C 1 * X ^ 3 + C 0 * X ^ 2 + C 2 * X by
      simp [map_ofNat], deriv_poly5]; norm_num; simp [map_ofNat]
  · rw [vec3_2, vec3_2, show C (3 / 5 : ℚ) * X ^ 5 + C (1 / 4) * X ^ 4 + C (4 / 3) * X ^ 3 +
      C (5 / 2) * X ^ 2 + 3 * X = C (3 / 5) * X ^ 5 + C (1 / 4) * X ^ 4 + C (4 / 3) * X ^ 3 +
      C (5 / 2) * X ^ 2 + C 3 * X by simp [map_ofNat], deriv_poly5]; norm_num; simp [map_ofNat]

private lemma exAlgVec_vecGcd : vecGcd exAlgVec = 1 := by
  let p : ℚ[X] := X ^ 3 + X ^ 2 + 2 * X
  have h25 : (C (2 / 5 : ℚ) : ℚ[X]) = 2 * C (1 / 5) := by
    rw [show (2 / 5 : ℚ) = 2 * (1 / 5) by norm_num, C_mul, map_ofNat]
  have hdot : vecDot exAlgVec ![1 - C (1 / 5) * p, C (2 / 5) * p, -C (1 / 5) * p] = C 1 := by
    rw [show vecDot exAlgVec ![1 - C (1 / 5) * p, C (2 / 5) * p, -C (1 / 5) * p] =
        exAlgVec 0 + C (1 / 5) * p * (-exAlgVec 0 + 2 * exAlgVec 1 - exAlgVec 2) by
        rw [vecDot_fin3]; simp only [vec3_0, vec3_1, vec3_2, h25]; ring,
      show -exAlgVec 0 + 2 * exAlgVec 1 - exAlgVec 2 = -(C 5 * X) by
        rw [exAlgVec_def]; simp only [vec3_0, vec3_1, vec3_2, map_ofNat]; ring,
      show C (1 / 5 : ℚ) * p * -(C 5 * X) = -(C (1 / 5) * C 5) * (p * X) by ring,
      ← C_mul, show (1 / 5 : ℚ) * 5 = 1 by norm_num, C_1, exAlgVec_def]; dsimp [p]; ring
  exact (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero hdot).1

theorem exAlgCurve_isGenericCurve : IsGenericCurve exAlgCurve := by
  rw [isGenericCurve_def]; refine ⟨?_, ?_, ?_⟩
  · rw [vecDeriv_exAlgCurve]
    exact (vecGcd_eq_one_iff_vecEvalAlg_ne_zero exAlgVec).mp exAlgVec_vecGcd
  · intro S hS; let M : Matrix (Fin 3) (Fin 3) ℚ := ![![127 / 60, 73 / 20, 461 / 60],
      ![-97 / 60, -63 / 20, -131 / 60], ![266 / 15, 144 / 5, 748 / 15]]
    refine affineSubspace_eq_top_of_fin3 (hS 0) (hS 1) (hS (-1)) (hS 2) (M := M)
      (funext (forall_fin3 ?_ ?_ ?_)) (funext (forall_fin3 ?_ ?_ ?_))
      (funext (forall_fin3 ?_ ?_ ?_)) (by rw [Matrix.det_fin_three]; simp [M]; norm_num) <;>
      (rw [exAlgCurve_def]; dsimp [M, Matrix.row, vsub_eq_sub]; norm_num)
  · have h5 : (exAlgCurve 0).natDegree = 5 := by rw [exAlgCurve_def, vec3_0]; compute_degree!
    have hle := natDegree_le_vecDeg exAlgCurve 0; omega

theorem exAlgVec_isRegular : IsRegularPolyVec exAlgVec :=
  vecDeriv_exAlgCurve ▸ lem_tv exAlgCurve_isGenericCurve

/-- Regular polynomial vector `exAlgReg : RegularPolyVec ℚ 3` (`ex_ES2`). -/
def exAlgReg : RegularPolyVec ℚ 3 := ⟨exAlgVec, exAlgVec_isRegular⟩

theorem exAlgReg_def : exAlgReg = ⟨exAlgVec, exAlgVec_isRegular⟩ := by unfold exAlgReg; rfl

private lemma exAlgReg_coe : exAlgReg.1 = exAlgVec := by rw [exAlgReg_def]

private lemma pivots_exAlgReg :
    ((rightPivotIdx exAlgReg 0).1 = 1 ∧ (rightPivotIdx exAlgReg 1).1 = 3 ∧
      (rightPivotIdx exAlgReg 2).1 = 4) ∧ rightmostNonPivotIdx exAlgReg = 2 := by
  obtain ⟨h0, h1, h2⟩ := exAlgVec_poly4
  refine pivots_134 exAlgReg vecDeg_exAlgVec ![1, -2, 1] ![2, -1, 0] ![1, 0, 0]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [exAlgReg_coe, h0, h1, h2]; simp only [vec3_0, vec3_1, vec3_2, coeff_poly4]; norm_num)

theorem sectionSL_exAlgReg :
    (sectionSL exAlgReg).1 = ![![0, 1, 1 / 5], ![0, 1, 2 / 5], ![5, 1, 3 / 5]] := by
  obtain ⟨hp, _⟩ := pivots_exAlgReg; obtain ⟨h0, h1, h2⟩ := exAlgVec_poly4
  let V : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 1, 1], ![0, 1, 2], ![5, 1, 3]]
  refine sectionSL_fin3_of_pivots exAlgReg V _ 5 hp
    (by refine forall_fin3 ?_ ?_ ?_ <;> [rw [exAlgReg_coe, h0]; rw [exAlgReg_coe, h1];
        rw [exAlgReg_coe, h2]] <;> refine forall_fin3 ?_ ?_ ?_ <;> (rw [coeff_poly4]; simp [V]))
    (by rw [Matrix.det_fin_three]; simp [V]; norm_num) (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl) (forall_fin3 (by simp [V]) (by simp [V]) (by simp [V]))

theorem canonMap_sl_exAlgReg : (canonMap slActReg sectionSL exAlgReg).1 =
    ![X, X ^ 3 + X ^ 2, 5 * X ^ 4 + 5 * X ^ 2 + 5] := by
  obtain ⟨h0, h1, h2⟩ := exAlgVec_poly4
  let w0 : ℚ[X] := C 0 * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 0
  let w1 : ℚ[X] := C 0 * X ^ 4 + C 1 * X ^ 3 + C 1 * X ^ 2 + C 0 * X + C 0
  let w2 : ℚ[X] := C 5 * X ^ 4 + C 0 * X ^ 3 + C 5 * X ^ 2 + C 0 * X + C 5
  rw [show ![X, X ^ 3 + X ^ 2, 5 * X ^ 4 + 5 * X ^ 2 + 5] = ![w0, w1, w2] from
    funext (forall_fin3 (by simp [w0]) (by simp [w1]) (by simp [w2, map_ofNat]))]
  refine canonMap_slActReg_eq_of_slActVec (funext (forall_fin3 ?_ ?_ ?_)) <;>
    · rw [slActVec_apply, Fin.sum_univ_three, sectionSL_exAlgReg, exAlgReg_coe]
      simp only [vec3_0, vec3_1, vec3_2, w0, w1, w2]; rw [lincomb3_poly4]
      (first | rw [h0] | rw [h1] | rw [h2]); refine poly4_ext ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem sectionShiftVal_exAlgReg : sectionShiftVal exAlgReg = 1 / 3 := by
  obtain ⟨_, hk⟩ := pivots_exAlgReg
  rw [sectionShiftVal_fin3 exAlgReg vecDeg_exAlgVec hk (r₀ := 1) rfl canonMap_sl_exAlgReg]
  simp only [vec3_1, coeff_add, coeff_X_pow]; norm_num

private lemma shift_exAlgReg_eq :
    (canonMap shiftActReg sectionShift exAlgReg).1 0 =
      C 1 * X ^ 4 + C (-1 / 3) * X ^ 3 + C (5 / 3) * X ^ 2 + C (-31 / 27) * X + C (97 / 81) ∧
    (canonMap shiftActReg sectionShift exAlgReg).1 1 =
      C 2 * X ^ 4 + C (-5 / 3) * X ^ 3 + C (10 / 3) * X ^ 2 + C (-53 / 27) * X + C (188 / 81) ∧
    (canonMap shiftActReg sectionShift exAlgReg).1 2 =
      C 3 * X ^ 4 + C (-3) * X ^ 3 + C 5 * X ^ 2 + C (20 / 9) * X + C (16 / 9) := by
  have hs : Multiplicative.toAdd (sectionShift exAlgReg)⁻¹ = -1 / 3 := by
    rw [toAdd_inv, toAdd_sectionShift, sectionShiftVal_exAlgReg]; norm_num
  obtain ⟨h0, h1, h2⟩ := exAlgVec_poly4
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [canonMap_apply, shiftActReg_coe, shiftActVec_apply, hs, exAlgReg_coe]
      (first | rw [h0] | rw [h1] | rw [h2]); rw [shiftPoly_poly4_eq]
      refine poly4_ext ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem sectionProd_exAlgReg : ((sectionProd exAlgReg).1).1 =
    ![![-31 / 27, -1 / 3, 1 / 5], ![-53 / 27, -5 / 3, 2 / 5], ![20 / 9, -3, 3 / 5]] := by
  let u := canonMap shiftActReg sectionShift exAlgReg
  obtain ⟨hu0, hu1, hu2⟩ := shift_exAlgReg_eq
  have hdeg_u : vecDeg (canonMap shiftActReg sectionShift exAlgReg).1 = 4 := by
    rw [canonMap_apply, shiftActReg_coe, vecDeg_shiftActVec, exAlgReg_coe, vecDeg_exAlgVec]
  have hp : (rightPivotIdx u 0).1 = 1 ∧ (rightPivotIdx u 1).1 = 3 ∧
      (rightPivotIdx u 2).1 = 4 := by
    refine (pivots_134 u hdeg_u ![1, -2, 1] ![2, -1, 0] ![1, 0, 0] ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 <;>
      (rw [hu0, hu1, hu2]; simp only [vec3_0, vec3_1, vec3_2, coeff_poly4]; norm_num)
  let V : Matrix (Fin 3) (Fin 3) ℚ :=
    ![![-31 / 27, -1 / 3, 1], ![-53 / 27, -5 / 3, 2], ![20 / 9, -3, 3]]
  rw [sectionProd_def]; refine sectionSL_fin3_of_pivots u V _ 5 hp
    (by dsimp only [u]; refine forall_fin3 ?_ ?_ ?_ <;> [rw [hu0]; rw [hu1]; rw [hu2]] <;>
        refine forall_fin3 ?_ ?_ ?_ <;> (rw [coeff_poly4]; simp [V]))
    (by rw [Matrix.det_fin_three]; simp [V]; norm_num) (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl) (forall_fin3 (by simp [V]) (by simp [V]) (by simp [V]))

/-- Canonical form `vbar = π(exAlgVec)` (`ex_ES`, `ex_ES1`, `ex_EMCM`). -/
def exAlgVbar : Fin 3 → ℚ[X] :=
  ![X - C (1 / 3), X ^ 3 - C (1 / 27), C 5 * X ^ 4 + C (25 / 3) * X ^ 2 + C (325 / 81)]

theorem exAlgVbar_def : exAlgVbar =
    ![X - C (1 / 3), X ^ 3 - C (1 / 27), C 5 * X ^ 4 + C (25 / 3) * X ^ 2 + C (325 / 81)] := by
  unfold exAlgVbar; rfl

private lemma exAlgVbar_poly4 :
    exAlgVbar 0 = C 0 * X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C (-1 / 3) ∧
    exAlgVbar 1 = C 0 * X ^ 4 + C 1 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C (-1 / 27) ∧
    exAlgVbar 2 = C 5 * X ^ 4 + C 0 * X ^ 3 + C (25 / 3) * X ^ 2 + C 0 * X + C (325 / 81) := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [exAlgVbar_def, vec3_0]; rw [exAlgVbar_def, vec3_1];
    rw [exAlgVbar_def, vec3_2]] <;>
    simp only [C_0, zero_mul, zero_add, add_zero, C_1, one_mul, ← C_neg, neg_div, sub_eq_add_neg]

theorem canonMap_sectionProd_exAlgReg :
    (canonMap lsActReg sectionProd exAlgReg).1 = exAlgVbar := by
  obtain ⟨hv0, hv1, hv2⟩ := exAlgVbar_poly4; obtain ⟨hu0, hu1, hu2⟩ := shift_exAlgReg_eq
  have hshift : ∀ i, shiftActVec (sectionProd exAlgReg).2⁻¹ exAlgReg.1 i =
      (canonMap shiftActReg sectionShift exAlgReg).1 i := fun i ↦ by
    rw [sectionProd_def, canonMap_apply, shiftActReg_coe, exAlgReg_coe]
  refine canonMap_lsActReg_eq_of_slActVec (funext (forall_fin3 ?_ ?_ ?_)) <;>
    · rw [slActVec_apply, Fin.sum_univ_three, sectionProd_exAlgReg, hshift, hv0, hv1, hv2,
        lincomb3_poly4]; (first | rw [hu0] | rw [hu1] | rw [hu2])
      refine poly4_ext ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- Minimal Bézout vector of `exAlgVbar` (`ex_MMC`). -/
def exAlgBez : Fin 3 → ℚ[X] := ![-C (16 / 27) - C (5 / 3) * X, -X, C (1 / 5)]

theorem exAlgBez_def : exAlgBez = ![-C (16 / 27) - C (5 / 3) * X, -X, C (1 / 5)] := by
  unfold exAlgBez; rfl

private lemma exAlgVbar_dot_exAlgBez : vecDot exAlgVbar exAlgBez = C (1 : ℚ) := by
  have ht0 : (X - C (1 / 3 : ℚ)) * (-C (16 / 27) - C (5 / 3) * X) =
      C (-5 / 3) * X ^ 2 + C (-1 / 27) * X + C (16 / 81) := by
    rw [show (X - C (1 / 3 : ℚ) : ℚ[X]) = C 1 * X + C (-1 / 3) by
        simp only [C_1, one_mul, sub_eq_add_neg, ← C_neg, neg_div],
      show (-C (16 / 27 : ℚ) - C (5 / 3) * X : ℚ[X]) = C (-5 / 3) * X + C (-16 / 27) by
        simp only [sub_eq_add_neg, ← C_neg, neg_div, ← neg_mul]; ring, lin_mul_lin]; norm_num
  have ht2 : (C 5 * X ^ 4 + C (25 / 3) * X ^ 2 + C (325 / 81)) * C (1 / 5 : ℚ) =
      X ^ 4 + C (5 / 3) * X ^ 2 + C (65 / 81) := by
    simp only [add_mul, mul_right_comm _ (X ^ _) (C _), ← C_mul]; norm_num
  rw [vecDot_fin3, exAlgVbar_def, exAlgBez_def]; simp only [vec3_0, vec3_1, vec3_2]; rw [ht0, ht2]
  rw [show (C (-5 / 3 : ℚ) * X ^ 2 + C (-1 / 27) * X + C (16 / 81)) + (X ^ 3 - C (1 / 27)) * -X +
      (X ^ 4 + C (5 / 3) * X ^ 2 + C (65 / 81)) = C (16 / 81) + C (65 / 81) by
    simp only [sub_eq_add_neg, neg_div, C_neg]; ring, ← C_add]; norm_num

theorem exAlgVbar_vecGcd : vecGcd exAlgVbar = 1 :=
  (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero exAlgVbar_dot_exAlgBez).1

theorem exAlgBez_isNormalizedBezout : IsNormalizedBezoutVector exAlgVbar exAlgBez :=
  (isNormalizedBezoutVector_of_vecGcd_eq_one exAlgVbar_vecGcd).mpr
    (exAlgVbar_dot_exAlgBez.trans C_1)

private lemma vecDeg_exAlgBez : vecDeg exAlgBez = 1 := by
  have h0 : (-C (16 / 27) - C (5 / 3) * X : ℚ[X]).natDegree = 1 := by compute_degree!
  rw [vecDeg_fin3, exAlgBez_def, vec3_0, vec3_1, vec3_2, h0, natDegree_neg, natDegree_X,
    natDegree_C]; simp

theorem minBezoutDeg_exAlgVbar : minBezoutDeg exAlgVbar = 1 := by
  refine le_antisymm
    ((minBezoutDeg_le exAlgBez_isNormalizedBezout.isBezoutVector).trans_eq vecDeg_exAlgBez) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb_norm, _, hb_deg⟩ := exists_isMinDegBezoutVector_vecDeg_eq exAlgVbar
  have hdeg0 : vecDeg b = 0 := by omega
  have hbc (i : Fin 3) : b i = C ((b i).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((natDegree_le_vecDeg b i).trans hdeg0.le))
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one exAlgVbar_vecGcd, vecDot_fin3,
    exAlgVbar_def, hbc 0, hbc 1, hbc 2] at hb_norm
  simp only [vec3_0, vec3_1, vec3_2] at hb_norm
  have hc (m : ℕ) := congrArg (fun p : ℚ[X] ↦ p.coeff m) hb_norm
  have hc4 := hc 4; have hc3 := hc 3; have hc1 := hc 1; have hc0 := hc 0
  simp only [coeff_add, coeff_sub, coeff_mul_C, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    coeff_one] at hc4 hc3 hc1 hc0
  norm_num at hc4 hc3 hc1; rw [hc4, hc3, hc1] at hc0; norm_num at hc0

theorem exAlgBez_isMinDegBezout : IsMinDegBezoutVector exAlgVbar exAlgBez :=
  (isMinDegBezoutVector_def _ _).mpr ⟨exAlgBez_isNormalizedBezout.isBezoutVector, fun _ hb' ↦
    vecDeg_exAlgBez.trans_le (minBezoutDeg_exAlgVbar.symm.trans_le (minBezoutDeg_le hb'))⟩

/-- Normalized `μ`-basis of `exAlgBez` (`ex_MMC`). -/
def exAlgMuB : Fin 2 → Fin 3 → ℚ[X] :=
  ![![C (27 / 80), -C (9 / 16), 1], ![-X, C (5 / 3) * X + C (16 / 27), 0]]

theorem exAlgMuB_def : exAlgMuB =
    ![![C (27 / 80), -C (9 / 16), 1], ![-X, C (5 / 3) * X + C (16 / 27), 0]] := by
  unfold exAlgMuB; rfl

theorem exAlgMuB_isNormalizedMuBasis : IsNormalizedMuBasis exAlgBez exAlgMuB := by
  have hgcd_b : vecGcd exAlgBez = 1 :=
    (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero exAlgVbar_dot_exAlgBez).2
  rw [isNormalizedMuBasis_def]; refine ⟨by decide, hgcd_b, ?_, ?_⟩
  · have h11 : (C (5 / 3) * X + C (16 / 27) : ℚ[X]).natDegree = 1 := by compute_degree!
    rw [Fin.sum_univ_two, exAlgMuB_def, vecDeg_exAlgBez]; dsimp
    rw [vecDeg_fin3, vecDeg_fin3]; simp [h11]
  · rw [exAlgMuB_def, exAlgBez_def, outerProd_explicit3]
    refine funext (forall_fin3 ?_ ?_ ?_) <;> simp only [vec3_0, vec3_1, vec3_2] <;>
      [ring; ring; (rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul,
        show (27 / 80 : ℚ) * (5 / 3) = 9 / 16 by norm_num,
        show (27 / 80 : ℚ) * (16 / 27) = 1 / 5 by norm_num]; ring)]

/-- Minimal-degree matrix completion `Mbar` of `exAlgVbar` (`ex_MMC`, `ex_EMCM`). -/
def exAlgMbar : Matrix (Fin 3) (Fin 3) ℚ[X] := adjoinCol exAlgVbar exAlgMuB

theorem exAlgMbar_def : exAlgMbar = adjoinCol exAlgVbar exAlgMuB := by unfold exAlgMbar; rfl

theorem exAlgMbar_eq : exAlgMbar =
    ![![X - C (1 / 3), C (27 / 80), -X],
      ![X ^ 3 - C (1 / 27), -C (9 / 16), C (5 / 3) * X + C (16 / 27)],
      ![C 5 * X ^ 4 + C (25 / 3) * X ^ 2 + C (325 / 81), 1, 0]] := by
  refine Matrix.ext fun i j ↦ ?_; rw [exAlgMbar_def, adjoinCol_def, exAlgVbar_def, exAlgMuB_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Intermediate unnormalized `μ`-basis `[u₁, u₂']` before determinant scaling (`ex_MMC`). -/
def exAlgMuB_raw : Fin 2 → Fin 3 → ℚ[X] :=
  ![![C (27 / 80), -C (9 / 16), 1], ![-C (3 / 5) * X, X + C (16 / 45), 0]]

theorem exAlgMuB_raw_def : exAlgMuB_raw =
    ![![C (27 / 80), -C (9 / 16), 1], ![-C (3 / 5) * X, X + C (16 / 45), 0]] := by
  unfold exAlgMuB_raw; rfl

/-- Intermediate matrix completion `M'` before last-column determinant scaling (`ex_MMC`). -/
def exAlgMbar_raw : Matrix (Fin 3) (Fin 3) ℚ[X] := adjoinCol exAlgVbar exAlgMuB_raw

theorem exAlgMbar_raw_def : exAlgMbar_raw = adjoinCol exAlgVbar exAlgMuB_raw := by
  unfold exAlgMbar_raw; rfl

theorem det_exAlgMbar_raw : exAlgMbar_raw.det = C (3 / 5) := by
  rw [exAlgMbar_raw_def, det_adjoinCol_eq_vecDot_outerProd, exAlgMuB_raw_def, outerProd_explicit3]
  have hout : outerProd (n := 3)
      ![![C (27 / 80), -C (9 / 16), 1], ![-C (3 / 5) * X, X + C (16 / 45), 0]] =
      (3 / 5 : ℚ) • exAlgBez := by
    rw [outerProd_explicit3, exAlgBez_def]
    refine funext (forall_fin3 ?_ ?_ ?_) <;>
      simp only [Pi.smul_apply, Polynomial.smul_eq_C_mul, vec3_0, vec3_1, vec3_2]
    · have h0a : C (3 / 5 : ℚ) * C (16 / 27) = C (16 / 45) := by rw [← C_mul]; norm_num
      have h0b : C (3 / 5 : ℚ) * C (5 / 3) = C 1 := by rw [← C_mul]; norm_num
      calc -C (9 / 16 : ℚ) * 0 - (X + C (16 / 45)) * 1
          = -(C 1) * X - C (16 / 45) := by rw [C_1]; ring
        _ = -(C (3 / 5) * C (5 / 3)) * X - C (3 / 5) * C (16 / 27) := by rw [h0a, h0b]
        _ = C (3 / 5) * (-C (16 / 27) - C (5 / 3) * X) := by ring
    · ring
    · have h1 : C (27 / 80 : ℚ) * C (16 / 45) = C (3 / 5) * C (1 / 5) := by
        rw [← C_mul, ← C_mul]; norm_num
      have h2 : (-C (3 / 5 : ℚ) * X) * (-C (9 / 16)) = C (27 / 80) * X := by
        calc (-C (3 / 5 : ℚ) * X) * (-C (9 / 16))
            = (C (3 / 5) * C (9 / 16)) * X := by ring
          _ = C (27 / 80) * X := by rw [← C_mul]; norm_num
      rw [mul_add, h1, h2]; ring
  rw [show ![-C (9 / 16) * 0 - (X + C (16 / 45)) * 1,
      -(C (27 / 80) * 0 - -C (3 / 5) * X * 1),
      C (27 / 80) * (X + C (16 / 45)) - -C (3 / 5) * X * -C (9 / 16)] =
      (3 / 5 : ℚ) • exAlgBez by rw [← hout, outerProd_explicit3]]
  rw [vecDot_smul_right, exAlgVbar_dot_exAlgBez, C_1, mul_one]

theorem scaleLastCol_exAlgMbar_raw : scaleLastCol exAlgMbar_raw (3 / 5)⁻¹ = exAlgMbar := by
  refine Matrix.ext fun i j ↦ ?_
  rw [scaleLastCol_apply, exAlgMbar_raw_def, exAlgMbar_def, adjoinCol_def, adjoinCol_def,
    exAlgMuB_raw_def, exAlgMuB_def]
  fin_cases i <;> fin_cases j <;> try (simp; done)
  · suffices C (5 / 3 : ℚ) * (C (3 / 5) * X) = X by simpa using this
    rw [← mul_assoc, ← C_mul, show (5 / 3 : ℚ) * (3 / 5) = 1 by norm_num, C_1, one_mul]
  · suffices C (5 / 3 : ℚ) * (X + C (16 / 45)) = C (5 / 3) * X + C (16 / 27) by simpa using this
    rw [mul_add, ← C_mul, show (5 / 3 : ℚ) * (16 / 45) = 16 / 27 by norm_num]

private lemma vecDeg_exAlgVbar : vecDeg exAlgVbar = 4 := by
  rw [vecDeg_fin3, exAlgVbar_def, vec3_0, vec3_1, vec3_2,
    show (X - C (1 / 3) : ℚ[X]).natDegree = 1 by compute_degree!,
    show (X ^ 3 - C (1 / 27) : ℚ[X]).natDegree = 3 by compute_degree!,
    show (C 5 * X ^ 4 + C (25 / 3) * X ^ 2 + C (325 / 81) : ℚ[X]).natDegree = 4 by
      compute_degree!]; norm_num

theorem matDeg_exAlgMbar : matDeg exAlgMbar = 5 := by
  rw [exAlgMbar_def, (thm_mc exAlgVbar_vecGcd exAlgBez_isNormalizedBezout
    exAlgMuB_isNormalizedMuBasis).2.1, vecDeg_exAlgVbar, vecDeg_exAlgBez]

theorem exAlgMbar_isMinDegMatrixCompletion : IsMinDegMatrixCompletion exAlgVbar exAlgMbar :=
  exAlgMbar_def ▸ (thm_mc exAlgVbar_vecGcd exAlgBez_isNormalizedBezout
    exAlgMuB_isNormalizedMuBasis).2.2 exAlgBez_isMinDegBezout

/-- Equi-affine minimal-degree moving frame `F` of `exAlgCurve` (`ex_EAMFM`). -/
def exAlgF : Matrix (Fin 3) (Fin 3) ℚ[X] := lsActMat (sectionProd exAlgReg) exAlgMbar

theorem exAlgF_def : exAlgF = lsActMat (sectionProd exAlgReg) exAlgMbar := by unfold exAlgF; rfl

theorem exAlgF_eq : exAlgF =
    ![![X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1, 0, C (16 / 27) * X],
      ![2 * X ^ 4 + X ^ 3 + 3 * X ^ 2 + 2, C (27 / 40), -C (22 / 27) * X - C (34 / 27)],
      ![3 * X ^ 4 + X ^ 3 + 4 * X ^ 2 + 5 * X + 3, C (243 / 80),
        -C (65 / 9) * X - C (113 / 27)]] := by
  have hcol0 : (fun i ↦ exAlgF i 0) = exAlgVec := by
    rw [exAlgF_def, lsActMat_col, show (fun i ↦ exAlgMbar i 0) = exAlgVbar from
        funext fun i ↦ by rw [exAlgMbar_eq]; fin_cases i <;> rfl,
      ← canonMap_sectionProd_exAlgReg, canonMap_apply, lsActReg_coe,
      isGroupAction_lsActVec.mul_inv_cancel, exAlgReg_coe]
  have hs : Multiplicative.toAdd (sectionProd exAlgReg).2 = 1 / 3 := by
    rw [sectionProd_def, toAdd_sectionShift, sectionShiftVal_exAlgReg]
  refine Matrix.ext fun i j ↦ ?_; fin_cases j
  · exact (congrFun hcol0 i).trans (by rw [exAlgVec_def]; fin_cases i <;> rfl)
  all_goals rw [exAlgF_def, ← Prod.mk.eta (p := sectionProd exAlgReg), lsActMat_apply,
    slActMat_apply, Fin.sum_univ_three, sectionProd_exAlgReg, shiftActMat_apply,
    shiftActMat_apply, shiftActMat_apply, hs, exAlgMbar_eq]
  · fin_cases i <;>
      · dsimp; simp only [vec3_1, shiftPoly_apply, C_comp, one_comp, mul_one, mul_neg, ← C_neg,
          ← C_mul, ← C_add]; norm_num
  · have hs0 : shiftPoly (1 / 3 : ℚ) (-X) = C (-1) * X + C (-1 / 3) := by
      rw [show (-X : ℚ[X]) = C (-1) * X + C 0 by simp, shiftPoly_lin]; norm_num
    have hs1 : shiftPoly (1 / 3 : ℚ) (C (5 / 3) * X + C (16 / 27)) =
        C (5 / 3) * X + C (31 / 27) := by rw [shiftPoly_lin]; norm_num
    have hs2 : shiftPoly (1 / 3 : ℚ) 0 = 0 := by simp [shiftPoly_apply]
    fin_cases i
    · dsimp; rw [vec3_2, hs0, hs1, hs2, mul_zero, add_zero, lincomb2_lin]; norm_num
    · dsimp; rw [vec3_2, hs0, hs1, hs2, mul_zero, add_zero, lincomb2_lin]
      simp only [sub_eq_add_neg, ← C_neg, neg_div]; norm_num
    · dsimp; simp only [vec3_0, vec3_1, vec3_2, sub_eq_add_neg, ← C_neg]
      rw [hs0, hs1, hs2, mul_zero, add_zero, lincomb2_lin]; norm_num

theorem matDeg_exAlgF : matDeg exAlgF = 5 := by rw [exAlgF_def, cor_deg_inv, matDeg_exAlgMbar]

theorem exAlgF_isMinDegMovingFrame : IsMinDegMovingFrame exAlgCurve exAlgF := by
  rw [isMinDegMovingFrame_iff_isMinDegMatrixCompletion, vecDeriv_exAlgCurve]
  have hinv : (lsActReg (sectionProd exAlgReg)⁻¹ exAlgReg).1 = exAlgVbar := by
    rw [← canonMap_apply lsActReg sectionProd exAlgReg, canonMap_sectionProd_exAlgReg]
  have hcomp : IsMatrixCompletion exAlgVec exAlgF := by
    rw [exAlgF_def, ← exAlgReg_coe]; exact isMatrixCompletion_lsActMat _ (hinv ▸
      ((isMinDegMatrixCompletion_def _ _).mp exAlgMbar_isMinDegMatrixCompletion).1)
  have heq : exAlgVec = lsActVec (sectionProd exAlgReg) exAlgVbar := by
    rw [← hinv, lsActReg_coe, isGroupAction_lsActVec.mul_inv_cancel, exAlgReg_coe]
  rw [cor_mmc hcomp, matDeg_exAlgF, vecDeg_exAlgVec, heq,
    minBezoutDeg_lsActVec (sectionProd exAlgReg) exAlgVbar_vecGcd, minBezoutDeg_exAlgVbar]

end Section5AlgorithmTrace

end

end Papers.arxiv_2402_06610
