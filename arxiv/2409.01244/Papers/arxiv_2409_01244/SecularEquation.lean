module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Bakrani, Narcicegi Kiran, Deniz
   Eroglu, Tiago Pereira, "Cycle-Star Motifs: Network Response to Link Modifications",
   arXiv:2409.01244 (v1), https://arxiv.org/abs/2409.01244, DOI:
   https://doi.org/10.1007/s00332-024-10034-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01244.TridiagonalToeplitz
public import Papers.arxiv_2409_01244.UnmodifiedSpectrum

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.Topology.Instances.Matrix

/-! # Secular Equations, Angular Reduction & Reduced Characteristic Polynomial Perturbation
Schur factorizations (`P_1`, `P_2`, `p(θ)`), `L_1 - λ I` units, quadratic `P_1`, §5.4 perturbation
(`arXiv:2409.01244v1`, §§5.2.1, 5.2.2, 5.3.1 Lemma 20, §5.4), under standard Lean axioms.
Main declarations: `secularP2_*`, `det_cycleBlockL1_sub_*`, `pTheta*`, `hasDerivAt_pTheta_even`,
`deriv_pTheta_*`, `isUnit_cycleBlockL1_sub_smul_one_iff`, `secularMatrixM1_eq_starBorderMatrix`,
`cutsetMatrix_mul_inv_cycleBlockL1_mul_modMatrix`, `secularP1_eq_mul_quad`, `evenCyclePoly*`,
`mem_spectrumComplex_modifiedLaplacian_iff_secularP1_*`, `reducedCharpoly*`, `*reducedCharpoly*`,
`splits_and_unique_roots_of_sign_changes`, `unmodRoots*`, `card_unmodRoots`, `exists_pos_*`,
`exists_isRoot_Ioo_of_mul_eval_neg`, `unique_root_lt_or_gt_of_eval_mul`.
Source correspondence: §§5.2.1–5.4 (`main.tex` 873–1290). Source notes: None. -/
@[expose] public section
namespace Papers.arxiv_2409_01244
open Finset Matrix Polynomial Real
open scoped Topology
/-! ### 1. Schur Factorization of `secularP2` and `cycleBlockL1` (Eqs. 5.8, 5.9, 5.17) -/
section SchurP2
private def finSplitZero {n : ℕ} (hn : 1 ≤ n) : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))
private lemma finSplitZero_inl {n : ℕ} (hn : 1 ≤ n) (i : Fin 1) :
    finSplitZero hn (.inl i) = ⟨0, by omega⟩ := by fin_cases i; ext; simp [finSplitZero]
private lemma finSplitZero_inr {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    finSplitZero hn (.inr i) = ⟨i.1 + 1, by omega⟩ := by ext; simp [finSplitZero, add_comm]
private def endCol (n : ℕ) : Matrix (Fin (n - 1)) (Fin 1) ℝ := of fun i _ ↦ if i.1 = 0 ∨ i.1 =
  n - 2 then (-1 : ℝ) else 0
private lemma row_ends_mul_endCol {n : ℕ} (hn : 3 ≤ n) (R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (i : Fin (n - 1)) : (R * endCol n) i 0 = -(R i ⟨0, by omega⟩ + R i ⟨n - 2, by omega⟩) := by
  let f : Fin (n - 1) := ⟨0, by omega⟩; let l : Fin (n - 1) := ⟨n - 2, by omega⟩
  rw [Matrix.mul_apply, sum_eq_add f l (by simp [f, l, Fin.ext_iff]; omega)]
  exacts [by simp [endCol, f, l]; ring,
    fun k _ hk ↦ by simp [f, l, Fin.ext_iff] at hk; simp [endCol, hk.1, hk.2], by simp, by simp]
private lemma block_split_cycleBlockL1 {n : ℕ} (hn : 3 ≤ n) (wVec : Fin n → ℝ) (delta lam c : ℝ)
    (hQ' : IsUnit (tridiagQ (n - 1) lam)) :
    (cycleBlockL1 n delta - lam • 1 - c • cutsetMatrix n wVec).submatrix
        (finSplitZero (by omega : 1 ≤ n)) (finSplitZero (by omega : 1 ≤ n)) =
      fromBlocks (of fun _ _ : Fin 1 ↦ 2 - lam + delta - c * wVec ⟨0, by omega⟩)
        (of fun _ (j : Fin (n - 1)) ↦ (endCol n)ᵀ 0 j - c * wVec ⟨j.1 + 1, by omega⟩)
        (endCol n) (-tridiagQ (n - 1) lam) ∧ IsUnit (-tridiagQ (n - 1) lam) ∧
    (-tridiagQ (n - 1) lam)⁻¹ = -(tridiagQ (n - 1) lam)⁻¹ ∧
    (of fun _ _ : Fin 1 ↦ 2 - lam + delta - c * wVec ⟨0, by omega⟩) -
      (of fun _ (j : Fin (n - 1)) ↦ (endCol n)ᵀ 0 j - c * wVec ⟨j.1 + 1, by omega⟩) *
        (-tridiagQ (n - 1) lam)⁻¹ * endCol n =
      of fun _ _ : Fin 1 ↦ xiFn n delta lam - c * psiFn wVec lam := by
  let e := finSplitZero (by omega : 1 ≤ n); set Q := tridiagQ (n - 1) lam
  have hDinv : (-Q)⁻¹ = -Q⁻¹ := inv_eq_right_inv ((neg_mul_neg Q Q⁻¹).trans (mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp hQ')))
  let B : Matrix (Fin 1) (Fin (n - 1)) ℝ := of fun _ j ↦ (endCol n)ᵀ 0 j - c * wVec ⟨j.1 + 1, by
    omega⟩
  refine ⟨?_, hQ'.neg, hDinv, ?_⟩
  · ext (i | i) (j | j)
    · have h0 := cycleLaplacian_sub_smul_one_zero_zero hn lam
      simp [finSplitZero_inl, cycleBlockL1_def] at h0 ⊢; linarith
    · simpa [e, finSplitZero_inl, finSplitZero_inr, cycleBlockL1_def, endCol, B, one_apply_ne (by
        simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩)] using congrArg
        (· - c * wVec ⟨j.1 + 1, by omega⟩) (cycleLaplacian_sub_smul_one_zero_succ hn lam j)
    · simpa [e, finSplitZero_inr, finSplitZero_inl, cycleBlockL1_def, Nat.succ_ne_zero, endCol,
        one_apply_ne (by simp [Fin.ext_iff] : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)]
        using cycleLaplacian_sub_smul_one_succ_zero hn lam i
    · simpa [e, finSplitZero_inr, cycleBlockL1_def, Nat.succ_ne_zero, Q] using
        cycleLaplacian_sub_smul_one_succ_apply hn lam i j
  · ext a b; obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b
    let f : Fin (n - 1) := ⟨0, by omega⟩; let l : Fin (n - 1) := ⟨n - 2, by omega⟩
    rw [hDinv, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.add_apply, Matrix.mul_assoc,
      Matrix.mul_apply, of_apply, of_apply, show (∑ i, B 0 i * (Q⁻¹ * endCol n) i 0) = ∑ i,
      ((if i = f ∨ i = l then Q⁻¹ i f + Q⁻¹ i l else 0) + c * (wVec ⟨i.1 + 1, by omega⟩ * (Q⁻¹ i f
      + Q⁻¹ i l))) from sum_congr rfl fun i _ ↦ by
      dsimp only [B]; rw [row_ends_mul_endCol hn _ i, of_apply, transpose_apply, endCol, of_apply]
      have hif : (i.1 = 0 ∨ i.1 = n - 2) ↔ (i = f ∨ i = l) := by simp [f, l, Fin.ext_iff]
      by_cases h : i = f ∨ i = l <;> [simp [h, hif.mpr h]; simp [h, mt hif.mp h]] <;> ring]
    rw [sum_add_distrib, ← mul_sum, sum_eq_add f l (by simp [f, l, Fin.ext_iff]; omega)]
    exacts [by
        simp only [true_or, or_true, ↓reduceIte, xiFn_def, psiFn_def, show 2 ≤ n by omega,
          ↓reduceDIte, f, l, Q]; ring,
      fun i _ hi ↦ by simp [hi.1, hi.2], by simp, by simp]
private lemma det_cycleBlockL1_sub_smul_cutset {n : ℕ} (hn : 3 ≤ n) (wVec : Fin n → ℝ)
    (delta lam c : ℝ) (hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l) :
    (cycleBlockL1 n delta - lam • 1 - c • cutsetMatrix n wVec).det = (-1 : ℝ) ^ (n - 1) *
      (tridiagQ (n - 1) lam).det * (xiFn n delta lam - c * psiFn wVec lam) := by
  obtain ⟨hsub, hDu, -, hE⟩ := block_split_cycleBlockL1 hn wVec delta lam c
    ((isUnit_tridiagQ_pred_iff hn lam).mpr hQ)
  rw [← det_submatrix_equiv_self (finSplitZero (by omega : 1 ≤ n)), hsub,
    det_fromBlocks_of_isUnit_bottomRight _ _ _ _ hDu, hE, det_neg, Fintype.card_fin, det_fin_one,
    of_apply]
/-- Schur factorization of `secularP2` away from roots of `tridiagQ (n - 1) lam`. -/
theorem secularP2_eq_det_tridiagQ_mul {n : ℕ} (hn : 3 ≤ n) (wVec : Fin n → ℝ) (m : ℕ)
    (delta0 delta lam : ℝ) (hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l) :
    secularP2 n m wVec delta0 delta lam = (-1 : ℝ) ^ (n - 1) * (tridiagQ (n - 1) lam).det * (xiFn
      n delta lam - yFn m (cutsetSum wVec) delta0 delta lam * psiFn wVec lam) :=
  det_cycleBlockL1_sub_smul_cutset hn wVec delta lam _ hQ
/-- Schur factorization of `cycleBlockL1 n delta - lam • 1` away from roots of `tridiagQ`. -/
theorem det_cycleBlockL1_sub_smul_one_of_isUnit_tridiagQ {n : ℕ} (hn : 3 ≤ n) (delta lam : ℝ)
    (hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l) : (cycleBlockL1 n delta - lam • 1).det =
      (-1 : ℝ) ^ (n - 1) * (tridiagQ (n - 1) lam).det * xiFn n delta lam := by
  simpa using det_cycleBlockL1_sub_smul_cutset hn 0 delta lam 0 hQ
/-- Hyperbolic closed form of `secularP2` on `unitCutset n` in the regime `4 < lam`. -/
theorem secularP2_unitCutset_of_four_lt {n : ℕ} (hn : 3 ≤ n) (m : ℕ) (delta0 delta : ℝ) {lam : ℝ}
    (h4 : 4 < lam) : secularP2 n m (unitCutset n) delta0 delta lam = (-1 : ℝ) ^ (n - 1) *
      (Real.sinh ((n : ℝ) * thetaHyp lam) / Real.sinh (thetaHyp lam)) * ((2 * Real.sinh (thetaHyp
      lam) / Real.sinh ((n : ℝ) * thetaHyp lam)) * ((-1 : ℝ) ^ n - Real.cosh ((n : ℝ) * thetaHyp
      lam)) + delta - yFn m 1 delta0 delta lam) := by
  rw [secularP2_eq_det_tridiagQ_mul hn (unitCutset n) m delta0 delta lam fun l _ hl ↦
      ((alpha_lt_four (by omega) (by omega : l < n)).trans h4).ne', det_tridiagQ_of_four_lt _ h4,
    show ((n - 1 + 1 : ℕ) : ℝ) = n from mod_cast Nat.sub_add_cancel (by omega), xiFn_of_four_lt
      hn delta h4, cutsetSum_unitCutset (by omega), psiFn_unitCutset (by omega)]; ring
/-- Closed form of `secularP2` on `unitCutset n` at `lam = 4` for even cycle size `n`. -/
theorem secularP2_unitCutset_four_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (m : ℕ)
    (delta0 delta : ℝ) : secularP2 n m (unitCutset n) delta0 delta 4 =
      4 * (n : ℝ) * (((m : ℝ) - 3) * delta - delta0) / (13 - 4 * (m : ℝ)) := by
  have hodd : Odd (n - 1) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  have h13 : (13 : ℝ) - 4 * m ≠ 0 := by exact_mod_cast (by omega : (13 : ℤ) - 4 * m ≠ 0)
  rw [secularP2_eq_det_tridiagQ_mul hn (unitCutset n) m delta0 delta 4 fun l _ hl ↦ (alpha_lt_four
    (by omega) (by omega : l < n)).ne', det_tridiagQ_four, show ((n - 1 : ℕ) : ℝ) + 1 = n by
    rw [Nat.cast_sub (by omega)]; ring, hodd.neg_one_pow, xiFn_four hn, heven.neg_one_pow,
    cutsetSum_unitCutset (by omega), psiFn_unitCutset (by omega), yFn_def, starQuad_def, show (4 :
    ℝ) ^ 2 - ((m : ℝ) + 1) * 4 + 1 = 13 - 4 * (m : ℝ) by ring, sub_self, mul_zero, add_zero]
  field_simp [h13]; ring
end SchurP2
/-! ### 2. Angular Secular Function `p(θ)`, Eq. (5.15), Lemma 16 & Lemma 20 -/
section AngularSecular
/-- Angular secular function `p(θ) = P_2(2 (1 - cos θ))` on the oscillatory interval. -/
noncomputable def pTheta (n m : ℕ) (wVec : Fin n → ℝ) (delta0 delta θ : ℝ) : ℝ := secularP2 n m
  wVec delta0 delta (2 * (1 - Real.cos θ))
lemma pTheta_def (n m : ℕ) (wVec : Fin n → ℝ) (delta0 delta θ : ℝ) :
    pTheta n m wVec delta0 delta θ = secularP2 n m wVec delta0 delta (2 * (1 - Real.cos θ)) := rfl
private noncomputable def pThetaTrigRHS (n m : ℕ) (wVec : Fin n → ℝ) (delta0 delta θ : ℝ) : ℝ :=
  2 * (cos ((n : ℝ) * θ) - 1) + delta * (sin ((n : ℝ) * θ) / sin θ) - sin ((n : ℝ) * θ / 2) *
    ((2 * yFn m (cutsetSum wVec) delta0 delta (2 * (1 - cos θ)) / sin θ) * ∑ i : Fin n, wVec i *
      cos (((n : ℝ) / 2 - (i.1 : ℝ)) * θ))
private lemma cos_odd_mul_pi (k : ℕ) : cos (((2 * k + 1 : ℕ) : ℝ) * π) = -1 := by
  rw [cos_nat_mul_pi, pow_add, pow_mul]; norm_num
private lemma two_mul_one_sub_cos_bounds {θ : ℝ} (h0 : 0 < θ) (hpi : θ < π) :
    0 < 2 * (1 - cos θ) ∧ 2 * (1 - cos θ) < 4 ∧ thetaTrig (2 * (1 - cos θ)) = θ := by
  have h1 := cos_zero ▸ strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
  have h2 := cos_pi ▸ strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨pi_pos.le, le_rfl⟩ hpi
  rw [thetaTrig_eq_arccos, show 1 - 2 * (1 - cos θ) / 2 = cos θ by ring]
  exact ⟨by linarith, by linarith, arccos_cos h0.le hpi.le⟩
private lemma eventually_ne_cycle_nodes {n : ℕ} (hn : 3 ≤ n) {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθpi : θ₀ < π) : ∀ᶠ θ in 𝓝[≠] θ₀, 0 < θ ∧ θ < π ∧ ∀ l, 1 ≤ l → l ≤ n - 1 → 2 * (1 - cos θ)
      ≠ alpha n l := by
  let F : Finset ℝ := (Icc 1 (n - 1)).image fun l : ℕ ↦ (l : ℝ) * π / n
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hθ0, hθpi⟩), nhdsWithin_le_nhds
      ((F.erase θ₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)), self_mem_nhdsWithin]
    with θ hIoo hF hne; obtain ⟨h0, h4, hθ_eq⟩ := two_mul_one_sub_cos_bounds hIoo.1 hIoo.2
  refine ⟨hIoo.1, hIoo.2, fun l hl1 hl2 heq ↦ hF (mem_erase.mpr ⟨hne, mem_image.mpr
    ⟨l, mem_Icc.mpr ⟨hl1, hl2⟩, (hθ_eq.symm.trans ((lam_eq_alpha_iff_thetaTrig_eq h0.le h4.le
      (by omega) (by omega)).mp heq)).symm⟩⟩)⟩
private lemma pTheta_eq_trig_ne {n m : ℕ} (hn : 3 ≤ n) (wVec : Fin n → ℝ) (delta0 delta : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hxpi : x < π) (hxne : ∀ l, 1 ≤ l → l ≤ n - 1 → 2 * (1 - cos x) ≠ alpha n l) :
    pTheta n m wVec delta0 delta x = pThetaTrigRHS n m wVec delta0 delta x := by
  obtain ⟨h0, h4, hθ_eq⟩ := two_mul_one_sub_cos_bounds hx0 hxpi
  have hch : cos ((n : ℝ) * x / 2) ≠ 0 := by
    simpa [hθ_eq] using cos_mul_thetaTrig_div_two_ne_zero h0 h4 (fun l hl1 hl2 _ ↦ hxne l hl1 hl2)
  have hcd : cos ((n : ℝ) * x) - 1 = -2 * sin ((n : ℝ) * x / 2) ^ 2 := by
    have h := (by ring : 2 * ((n : ℝ) * x / 2) = (n : ℝ) * x) ▸ cos_two_mul ((n : ℝ) * x / 2)
    nlinarith [sin_sq_add_cos_sq ((n : ℝ) * x / 2)]
  have hs : sin ((n : ℝ) * x) = 2 * sin ((n : ℝ) * x / 2) * cos ((n : ℝ) * x / 2) := by
    simpa [show 2 * ((n : ℝ) * x / 2) = (n : ℝ) * x by ring] using sin_two_mul ((n : ℝ) * x / 2)
  rw [pTheta_def, secularP2_eq_det_tridiagQ_mul hn wVec m delta0 delta _ hxne,
    det_tridiagQ_of_lt_four (n - 1) h0 h4, xiFn_of_lt_four hn delta h0 h4 hxne,
    psiFn_of_lt_four hn wVec h0 h4 hxne, hθ_eq, show ((n - 1 + 1 : ℕ) : ℝ) = n from
      mod_cast Nat.sub_add_cancel (by omega), ← mul_div_assoc, ← mul_assoc, ← mul_pow,
    show ((-1 : ℝ) * (-1 : ℝ)) ^ (n - 1) = 1 by norm_num, one_mul, tan_eq_sin_div_cos,
    pThetaTrigRHS, hcd, hs]; field_simp [(sin_pos_of_pos_of_lt_pi hx0 hxpi).ne', hch]; ring
private lemma differentiableAt_pThetaPsiTerm {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π)
    (hlam : 2 * (1 - cos θ) ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} :
      Set ℝ)) : DifferentiableAt ℝ (fun x ↦ (2 * yFn m (cutsetSum wVec) delta0 delta (2 * (1 -
      cos x)) / sin x) * ∑ i : Fin n, wVec i * cos (((n : ℝ) / 2 - (i.1 : ℝ)) * x)) θ :=
  ((((differentiableAt_const 2).mul ((funext fun x ↦ yFn_def m (cutsetSum wVec) delta0 delta
    (2 * (1 - cos x))) ▸ ((by fun_prop : DifferentiableAt ℝ (fun x ↦ delta - delta0 * (2 *
    (1 - cos x))) θ).div (by rw [funext (starQuad_def m (cutsetSum wVec))]; fun_prop)
    ((starQuad_ne_zero_iff hm hw).mpr hlam)))).div differentiableAt_sin
    (sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne').mul (by fun_prop))
/-- Trigonometric closed form of `pTheta` across `(0, π)` away from `{β⁻_{m, w}, β⁺_{m, w}}`. -/
theorem pTheta_eq_trig {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hlam : 2 * (1 - Real.cos θ) ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} :
      Set ℝ)) : pTheta n m wVec delta0 delta θ = 2 * (Real.cos ((n : ℝ) * θ) - 1) +
      delta * (Real.sin ((n : ℝ) * θ) / Real.sin θ) - 2 * yFn m (cutsetSum wVec) delta0 delta
        (2 * (1 - Real.cos θ)) * (Real.sin ((n : ℝ) * θ / 2) / Real.sin θ) *
          ∑ i : Fin n, wVec i * Real.cos (((n : ℝ) / 2 - (i.1 : ℝ)) * θ) := by
  suffices pTheta n m wVec delta0 delta θ = pThetaTrigRHS n m wVec delta0 delta θ by
    rw [this]; dsimp [pThetaTrigRHS]; ring
  exact tendsto_nhds_unique_of_eventuallyEq (((contDiffAt_secularP2 hm hw delta0 delta
    hlam).continuousAt).comp (g := secularP2 n m wVec delta0 delta) (f := fun x ↦ 2 * (1 - cos
    x)) (by fun_prop)).continuousWithinAt (((by fun_prop : ContinuousAt (fun x ↦ 2 * (cos
    ((n : ℝ) * x) - 1)) θ).add (continuousAt_const.mul ((by fun_prop : ContinuousAt (fun x ↦ sin
    ((n : ℝ) * x)) θ).div continuous_sin.continuousAt (sin_pos_of_pos_of_lt_pi hθ0
    hθpi).ne'))).sub ((by fun_prop : ContinuousAt (fun x ↦ sin ((n : ℝ) * x / 2)) θ).mul
    (differentiableAt_pThetaPsiTerm hm hw delta0 delta hθ0 hθpi hlam).continuousAt)
    ).continuousWithinAt (by
      filter_upwards [eventually_ne_cycle_nodes hn hθ0 hθpi] with x ⟨hx0, hxpi, hxne⟩
      exact pTheta_eq_trig_ne hn wVec delta0 delta hx0 hxpi hxne)
/-- Vanishing of the angular secular function at `θ = 0` when `cutsetSum wVec > 0`. -/
theorem pTheta_zero {n m : ℕ} (hn : 3 ≤ n) {wVec : Fin n → ℝ} (hw : 0 < cutsetSum wVec)
    (delta0 delta : ℝ) : pTheta n m wVec delta0 delta 0 = 0 := by
  rw [pTheta_def, cos_zero, sub_self, mul_zero]; change (cycleBlockL1 n delta - (0 : ℝ) • 1 -
    yFn m (cutsetSum wVec) delta0 delta 0 • cutsetMatrix n wVec).det = 0
  rw [← exists_mulVec_eq_zero_iff]; refine ⟨1, fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩), ?_⟩
  rw [zero_smul, sub_zero, cycleBlockL1_def, sub_mulVec, add_mulVec, show cycleLaplacian n *ᵥ 1 = 0
    from SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ (SimpleGraph.cycleGraph n), zero_add,
    smul_mulVec]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    yFn_def, starQuad_def, show (modDiag n delta *ᵥ 1) i = if i.1 = 0 then delta else 0 by simp
    [mulVec, dotProduct, modDiag_apply], show (cutsetMatrix n wVec *ᵥ 1) i = if i.1 = 0 then
    cutsetSum wVec else 0 by simp [mulVec, dotProduct, cutsetSum_def]]
  split_ifs <;> simp [div_mul_cancel₀ _ hw.ne']
private lemma node_angle_props {n l : ℕ} (hn : 3 ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1) :
    let θ₀ := (l : ℝ) * π / n; 0 < θ₀ ∧ θ₀ < π ∧ (n : ℝ) * θ₀ = (l : ℝ) * π ∧
      2 * (1 - cos θ₀) = alpha n l := have hp : (0 : ℝ) < n := by positivity
  have hln : (l : ℝ) < n := Nat.cast_lt.mpr (by omega); ⟨by positivity, (div_lt_iff₀ hp).mpr (by
    nlinarith [pi_pos]), mul_div_cancel₀ _ hp.ne', (alpha_def n l).symm⟩
/-- Vanishing of `pTheta` at even cycle nodes `l π / n` for `0 ≤ l ≤ n - 1`. -/
theorem pTheta_even {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) (hl : l ≤ n - 1) (he : Even l)
    (halpha : alpha n l ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    pTheta n m wVec delta0 delta ((l : ℝ) * Real.pi / (n : ℝ)) = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl_pos
  · simpa using pTheta_zero hn (lt_of_le_of_ne hw fun hw0 ↦ (starQuad_ne_zero_iff hm hw).mpr halpha
      (by simp [starQuad_def, alpha_zero, ← hw0])) delta0 delta (m := m)
  · obtain ⟨hθ0, hθpi, hnθ, hlam_eq⟩ := node_angle_props hn hl_pos hl; obtain ⟨k, rfl⟩ := he
    rw [pTheta_eq_trig hn hm hw delta0 delta hθ0 hθpi (hlam_eq ▸ halpha), hnθ,
      show ((k + k : ℕ) : ℝ) * π = k * (2 * π) by push_cast; ring, cos_nat_mul_two_pi,
      show (k : ℝ) * (2 * π) / 2 = k * π by ring, sin_nat_mul_pi,
      show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]; ring
/-- Evaluation of `pTheta` at odd cycle nodes `l π / n` for `1 ≤ l ≤ n - 1`. -/
theorem pTheta_odd {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1) (ho : Odd l)
    (halpha : alpha n l ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    pTheta n m wVec delta0 delta ((l : ℝ) * Real.pi / (n : ℝ)) = -4 - (2 * yFn m (cutsetSum wVec)
      delta0 delta (alpha n l) / Real.sin ((l : ℝ) * Real.pi / (n : ℝ))) *
        ∑ i : Fin n, wVec i * Real.sin ((i.1 : ℝ) * (l : ℝ) * Real.pi / (n : ℝ)) := by
  obtain ⟨hθ0, hθpi, hnθ, hlam_eq⟩ := node_angle_props hn hl1 hl2; obtain ⟨k, rfl⟩ := ho
  set θ₀ := ((2 * k + 1 : ℕ) : ℝ) * π / n; set u := ((2 * k + 1 : ℕ) : ℝ) * π / 2
  have hcos_u : cos u = 0 := by simp [u, show ((2 * k + 1 : ℕ) : ℝ) * π / 2 = k * π + π / 2 by
    push_cast; ring, cos_add, sin_nat_mul_pi]
  have hsum : sin u * (∑ i : Fin n, wVec i * cos (((n : ℝ) / 2 - i.1) * θ₀)) = ∑ i : Fin n,
      wVec i * sin ((i.1 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * π / n) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [show ((n : ℝ) / 2 - i.1) * θ₀ = u - (i.1 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * π / n by
      dsimp [u, θ₀]; linear_combination (1 / 2 : ℝ) * hnθ, cos_sub, hcos_u, zero_mul, zero_add]
    linear_combination wVec i * sin ((i.1 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * π / n) *
      (by linarith [sin_sq_add_cos_sq u, sq_eq_zero_iff.mpr hcos_u] : sin u ^ 2 = 1)
  rw [pTheta_eq_trig hn hm hw delta0 delta hθ0 hθpi (hlam_eq ▸ halpha), hnθ, hlam_eq,
    cos_odd_mul_pi, sin_nat_mul_pi, zero_div, mul_zero, add_zero]; linear_combination -(2 * yFn m
    (cutsetSum wVec) delta0 delta (alpha n (2 * k + 1)) / sin θ₀) * hsum
/-- Exact `HasDerivAt` formula for `pTheta` at even cycle nodes `l π / n` (`1 ≤ l ≤ n - 1`). -/
theorem hasDerivAt_pTheta_even {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1) (he : Even l)
    (halpha : alpha n l ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    HasDerivAt (pTheta n m wVec delta0 delta) (((n : ℝ) / Real.sin ((l : ℝ) * Real.pi / (n : ℝ))) *
      (delta - yFn m (cutsetSum wVec) delta0 delta (alpha n l) * ∑ i : Fin n, wVec i * Real.cos
        ((i.1 : ℝ) * (l : ℝ) * Real.pi / (n : ℝ)))) ((l : ℝ) * Real.pi / (n : ℝ)) := by
  set θ₀ := (l : ℝ) * π / n; obtain ⟨hθ0, hθpi, hnθ, hlam_eq⟩ := node_angle_props hn hl1 hl2
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [(isOpen_Ioo.inter ((((Set.finite_singleton _).insert
      _).isClosed.isOpen_compl).preimage (by fun_prop : Continuous fun x ↦ 2 * (1 - cos x)))
      ).mem_nhds ⟨⟨hθ0, hθpi⟩, hlam_eq ▸ halpha⟩] with x ⟨⟨hx0, hxpi⟩, hxlam⟩
    change pTheta n m wVec delta0 delta x = 2 * (cos ((n : ℝ) * x) - 1) + sin ((n : ℝ) * x) *
      (delta / sin x) - sin ((n : ℝ) * x / 2) * ((2 * yFn m (cutsetSum wVec) delta0 delta (2 * (1
      - cos x)) / sin x) * ∑ i : Fin n, wVec i * cos (((n : ℝ) / 2 - (i.1 : ℝ)) * x))
    rw [pTheta_eq_trig hn hm hw delta0 delta hx0 hxpi hxlam]; ring)
  obtain ⟨k, rfl⟩ := he; have hnθ2 : (n : ℝ) * θ₀ = k * (2 * π) := by rw [hnθ]; push_cast; ring
  have hsn : sin ((n : ℝ) * θ₀) = 0 := hnθ ▸ sin_nat_mul_pi _
  have hsh : sin ((n : ℝ) * θ₀ / 2) = 0 := by
    rw [hnθ2, show (k : ℝ) * (2 * π) / 2 = k * π by ring]; exact sin_nat_mul_pi k
  have hcos_sum : cos (k * π) * (∑ i : Fin n, wVec i * cos (((n : ℝ) / 2 - i.1) * θ₀)) =
      ∑ i : Fin n, wVec i * cos ((i.1 : ℝ) * ((k + k : ℕ) : ℝ) * π / n) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [show ((n : ℝ) / 2 - i.1) * θ₀ = k * π - (i.1 : ℝ) * ((k + k : ℕ) : ℝ) * π / n by
      dsimp [θ₀]; linear_combination (1 / 2 : ℝ) * hnθ2, cos_sub, sin_nat_mul_pi, zero_mul,
      add_zero]; linear_combination wVec i * cos ((i.1 : ℝ) * ((k + k : ℕ) : ℝ) * π / n) *
      (by rw [cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]; norm_num : cos (k * π) ^ 2 = 1)
  have hd2 := (by simpa [hnθ2, cos_nat_mul_two_pi] using ((hasDerivAt_id θ₀).const_mul (n : ℝ)).sin
    : HasDerivAt (fun x ↦ sin ((n : ℝ) * x)) n θ₀).mul (((differentiableAt_const delta).div
      differentiableAt_sin (sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne').hasDerivAt)
  have hd3 := (by
      convert (((hasDerivAt_id' θ₀).const_mul (n : ℝ)).div_const 2).sin using 1
      rw [hnθ2, show (k : ℝ) * (2 * π) / 2 = k * π by ring, mul_one] :
      HasDerivAt (fun x ↦ sin ((n : ℝ) * x / 2)) (cos (k * π) * ((n : ℝ) / 2)) θ₀).mul
    (differentiableAt_pThetaPsiTerm hm hw delta0 delta hθ0 hθpi (hlam_eq ▸ halpha)).hasDerivAt
  rw [hsn, zero_mul, add_zero] at hd2; rw [hsh, zero_mul, add_zero] at hd3
  convert (((by simpa [hsn] using (((hasDerivAt_id θ₀).const_mul (n : ℝ)).cos.sub_const
    1).const_mul 2 : HasDerivAt (fun x ↦ 2 * (cos ((n : ℝ) * x) - 1)) 0 θ₀).add hd2).sub hd3)
    using 1; simp only [Pi.div_apply]; rw [hlam_eq, ← hcos_sum, show k + k = 2 * k by omega]; ring
/-- Derivative of `pTheta` at even cycle nodes `l π / n` (`1 ≤ l ≤ n - 1`). -/
theorem deriv_pTheta_even {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1) (he : Even l)
    (halpha : alpha n l ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    deriv (pTheta n m wVec delta0 delta) ((l : ℝ) * Real.pi / (n : ℝ)) = ((n : ℝ) / Real.sin
      ((l : ℝ) * Real.pi / (n : ℝ))) * (delta - yFn m (cutsetSum wVec) delta0 delta (alpha n l) *
        ∑ i : Fin n, wVec i * Real.cos ((i.1 : ℝ) * (l : ℝ) * Real.pi / (n : ℝ))) :=
  (hasDerivAt_pTheta_even hn hm hw delta0 delta hl1 hl2 he halpha).deriv
/-- Chain-rule relation between `deriv pTheta` at `l π / n` and `deriv secularP2` at `alpha n l`. -/
theorem deriv_pTheta_eq_mul_deriv_secularP2 {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (delta0 delta : ℝ) (l : ℕ)
    (halpha : alpha n l ∉ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) :
    deriv (pTheta n m wVec delta0 delta) ((l : ℝ) * Real.pi / (n : ℝ)) = deriv (secularP2 n m wVec
      delta0 delta) (alpha n l) * (2 * Real.sin ((l : ℝ) * Real.pi / (n : ℝ))) := by
  let θ₀ := (l : ℝ) * π / n; have hd : HasDerivAt (secularP2 n m wVec delta0 delta) (deriv
    (secularP2 n m wVec delta0 delta) (alpha n l)) (2 * (1 - cos θ₀)) := (alpha_def n l).symm ▸
    ((contDiffAt_secularP2 hm hw delta0 delta halpha).differentiableAt (by simp)).hasDerivAt
  exact (hd.comp θ₀ (by
    simpa using ((hasDerivAt_const θ₀ (1 : ℝ)).sub (hasDerivAt_cos θ₀)).const_mul 2)).deriv
private lemma unitCutset_node_ok {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (hl : l ≤ n - 1)
    (hbeta : alpha n l ≠ betaMinus m 1) : cutsetSum (unitCutset n) = 1 ∧ 0 ≤ cutsetSum
      (unitCutset n) ∧ alpha n l ∉ ({betaMinus m (cutsetSum (unitCutset n)),
        betaPlus m (cutsetSum (unitCutset n))} : Set ℝ) := by
  have hw1 := cutsetSum_unitCutset (by omega : 1 ≤ n); refine ⟨hw1, by rw [hw1]; positivity, ?_⟩
  rw [hw1]; rintro (h | h); exacts [hbeta h, ((alpha_lt_four (by omega) (by omega : l < n)).trans
    (four_lt_betaPlus hm zero_lt_one)).ne h]
private lemma sum_unitCutset_mul {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    ∑ i : Fin n, unitCutset n i * g i = g ⟨0, hn⟩ := by
  rw [sum_eq_single ⟨0, hn⟩]
  exacts [by simp, fun i _ hi ↦ by simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)], by simp]
/-- Angular secular function `p(θ)` for `unitCutset n` across `(0, π)` away from `{β⁻, β⁺}`. -/
theorem pTheta_unitCutset_eq {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (delta0 delta : ℝ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hlam : 2 * (1 - Real.cos θ) ∉ ({betaMinus m 1, betaPlus m 1}
      : Set ℝ)) : pTheta n m (unitCutset n) delta0 delta θ = 2 * (Real.cos ((n : ℝ) * θ) - 1) +
      (delta - yFn m 1 delta0 delta (2 * (1 - Real.cos θ))) * (Real.sin ((n : ℝ) * θ) / Real.sin θ)
    := by
  have hw1 := cutsetSum_unitCutset (by omega : 1 ≤ n)
  rw [pTheta_eq_trig hn hm (by rw [hw1]; positivity) delta0 delta hθ0 hθpi (by rwa [hw1]), hw1,
    sum_unitCutset_mul (by omega), Nat.cast_zero, sub_zero, show ((n : ℝ) / 2) * θ = (n : ℝ) * θ
    / 2 by ring, show sin ((n : ℝ) * θ) = 2 * sin ((n : ℝ) * θ / 2) * cos ((n : ℝ) * θ / 2) by
    simpa [show 2 * ((n : ℝ) * θ / 2) = (n : ℝ) * θ by ring] using sin_two_mul ((n : ℝ) * θ / 2)]
  ring
/-- Vanishing of `pTheta` on `unitCutset n` at even nodes `l π / n` (`0 ≤ l ≤ n - 1`). -/
theorem pTheta_unitCutset_even {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (delta0 delta : ℝ)
    (hl : l ≤ n - 1) (he : Even l) (hbeta : alpha n l ≠ betaMinus m 1) :
    pTheta n m (unitCutset n) delta0 delta ((l : ℝ) * Real.pi / (n : ℝ)) = 0 :=
  let ⟨_, hw0, ha⟩ := unitCutset_node_ok hn hm hl hbeta; pTheta_even hn hm hw0 delta0 delta hl he ha
/-- Constant value `-4` of `pTheta` on `unitCutset n` at odd nodes `l π / n` (`1 ≤ l ≤ n - 1`). -/
theorem pTheta_unitCutset_odd {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (delta0 delta : ℝ)
    (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1) (ho : Odd l) (hbeta : alpha n l ≠ betaMinus m 1) :
    pTheta n m (unitCutset n) delta0 delta ((l : ℝ) * Real.pi / (n : ℝ)) = -4 := by
  have ⟨hw1, hw0, ha⟩ := unitCutset_node_ok hn hm hl2 hbeta
  rw [pTheta_odd hn hm hw0 delta0 delta hl1 hl2 ho ha, hw1, sum_unitCutset_mul (by omega)]; simp
/-- First form of `deriv pTheta` on `unitCutset n` at even nodes `l π / n` (`1 ≤ l ≤ n - 1`). -/
theorem deriv_pTheta_unitCutset_even {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (delta0 delta : ℝ)
    (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1) (he : Even l) (hbeta : alpha n l ≠ betaMinus m 1) :
    deriv (pTheta n m (unitCutset n) delta0 delta) ((l : ℝ) * Real.pi / (n : ℝ)) = ((n : ℝ) /
      Real.sin ((l : ℝ) * Real.pi / (n : ℝ))) * (delta - yFn m 1 delta0 delta (alpha n l)) := by
  have ⟨hw1, hw0, ha⟩ := unitCutset_node_ok hn hm hl2 hbeta
  rw [deriv_pTheta_even hn hm hw0 delta0 delta hl1 hl2 he ha, hw1, sum_unitCutset_mul (by omega),
    Nat.cast_zero, zero_mul, zero_mul, zero_div, cos_zero, mul_one]
/-- Rational factored form of `deriv pTheta` on `unitCutset n` at even nodes `l π / n`. -/
theorem deriv_pTheta_unitCutset_even_rat {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (delta0 delta : ℝ)
    (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1) (he : Even l) (hbeta : alpha n l ≠ betaMinus m 1) :
    deriv (pTheta n m (unitCutset n) delta0 delta) ((l : ℝ) * Real.pi / (n : ℝ)) =
      (-(n : ℝ) * alpha n l / Real.sin ((l : ℝ) * Real.pi / (n : ℝ))) * (((m : ℝ) - alpha n l) *
        delta + delta - delta0) / ((alpha n l) ^ 2 - ((m : ℝ) + 1) * alpha n l + 1) := by
  set q := (alpha n l) ^ 2 - ((m : ℝ) + 1) * alpha n l + 1
  obtain ⟨hw1, hw0, ha⟩ := unitCutset_node_ok hn hm hl2 hbeta
  have hq : q ≠ 0 := by simpa [q, hw1, starQuad_def] using (starQuad_ne_zero_iff hm hw0).mpr ha
  rw [deriv_pTheta_unitCutset_even hn hm delta0 delta hl1 hl2 he hbeta, yFn_def, show starQuad m 1
    (alpha n l) = q from rfl]; field_simp [hq, (sin_pos_of_pos_of_lt_pi (node_angle_props hn hl1
      hl2).1 (node_angle_props hn hl1 hl2).2.1).ne']; dsimp [q]; ring
end AngularSecular
/-! ### 3. Section 5.2.2 Analysis of `P_1`: Lemmas 17 & 18 -/
section AnalysisP1
private lemma alpha_even_inj {n : ℕ} (hn : 1 ≤ n) {a b : ℕ} (ha : 2 * a ≤ n) (hb : b ≤ n)
    (heq : alpha n (2 * a) = alpha n b) : 2 * a = b :=
  (alpha_strictMonoOn (by omega : n ≠ 0)).injOn (by simp; omega) (by simp; omega) heq
/-- Determinant of `cycleBlockL1 n delta - alpha n l • 1` at interior nodes `1 ≤ l ≤ n - 1`. -/
theorem det_cycleBlockL1_sub_alpha {n l : ℕ} (hn : 3 ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ n - 1)
    (delta : ℝ) : (cycleBlockL1 n delta - alpha n l • 1).det = 2 * (Real.cos ((l : ℝ) * Real.pi)
      - 1) := by
  set θ₀ := (l : ℝ) * π / n; obtain ⟨hθ0, hθpi, hnθ, hlam_eq⟩ := node_angle_props hn hl1 hl2
  let f : ℝ → ℝ := fun θ ↦ (cycleBlockL1 n delta - (2 * (1 - cos θ)) • 1).det
  let g : ℝ → ℝ := fun θ ↦ 2 * (cos ((n : ℝ) * θ) - 1) + delta * (sin ((n : ℝ) * θ) / sin θ)
  have hcr : ContinuousAt g θ₀ := (by fun_prop : ContinuousAt (fun θ ↦ 2 * (cos ((n : ℝ) * θ) -
    1)) θ₀).add (continuousAt_const.mul ((by fun_prop : ContinuousAt (fun θ ↦ sin ((n : ℝ) * θ))
      θ₀).div continuous_sin.continuousAt (sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'))
  have hev : f =ᶠ[𝓝[≠] θ₀] g := by
    filter_upwards [eventually_ne_cycle_nodes hn hθ0 hθpi] with θ ⟨hx0, hxpi, hxne⟩
    have hp : pTheta n 4 (0 : Fin n → ℝ) 0 delta θ = f θ := by
      change (cycleBlockL1 n delta - (2 * (1 - cos θ)) • 1 - _ • cutsetMatrix n 0).det = _
      rw [show cutsetMatrix n (0 : Fin n → ℝ) = 0 by ext; simp, smul_zero, sub_zero]
    rw [← hp]; simpa [pThetaTrigRHS, g] using pTheta_eq_trig_ne hn (0 : Fin n → ℝ) (m := 4) 0
      delta hx0 hxpi hxne
  have hlim := tendsto_nhds_unique_of_eventuallyEq ((continuous_matrix fun _ _ ↦ by
    simp only [Matrix.sub_apply, Matrix.smul_apply]; fun_prop).matrix_det.continuousAt
    ).continuousWithinAt hcr.continuousWithinAt hev
  dsimp only [f, g] at hlim; rwa [hlam_eq, hnθ, sin_nat_mul_pi, zero_div, mul_zero, add_zero] at
    hlim
/-- Invertibility criterion for `cycleBlockL1 n delta - lam • 1`. -/
theorem isUnit_cycleBlockL1_sub_smul_one_iff {n : ℕ} (hn : 3 ≤ n) (delta lam : ℝ) :
    IsUnit (cycleBlockL1 n delta - lam • 1) ↔ (∀ l, 1 < l → l ≤ n - 1 → Even l → lam ≠ alpha n l)
      ∧ (IsUnit (tridiagQ (n - 1) lam) → xiFn n delta lam ≠ 0) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; by_cases hQ : IsUnit (tridiagQ (n - 1) lam)
  · have hall := (isUnit_tridiagQ_pred_iff hn lam).mp hQ
    rw [det_cycleBlockL1_sub_smul_one_of_isUnit_tridiagQ hn delta lam hall]
    exact ⟨fun h ↦ ⟨fun l _ hl2 _ ↦ hall l (by omega) hl2, fun _ ↦ right_ne_zero_of_mul h⟩,
      fun ⟨_, hxi⟩ ↦ mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (isUnit_iff_ne_zero.mp
        ((isUnit_iff_isUnit_det _).mp hQ))) (hxi hQ)⟩
  · obtain ⟨l₀, hl₀⟩ := not_forall.mp (mt (isUnit_tridiagQ_pred_iff hn lam).mpr hQ); push Not at hl₀
    obtain ⟨hl₀1, hl₀2, rfl⟩ := hl₀; rw [det_cycleBlockL1_sub_alpha hn hl₀1 hl₀2 delta]
    rcases Nat.even_or_odd l₀ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show ((k + k : ℕ) : ℝ) * π = k * (2 * π) by push_cast; ring, cos_nat_mul_two_pi,
        sub_self, mul_zero]; exact ⟨fun h ↦ (h rfl).elim, fun ⟨hall, _⟩ ↦ (hall _ (by omega) hl₀2
        ⟨k, rfl⟩ rfl).elim⟩
    · rw [cos_odd_mul_pi]; refine ⟨fun _ ↦ ⟨fun l hl1 hl2 ⟨j, hj⟩ heq ↦ ?_, fun hu ↦ (hQ
        hu).elim⟩, fun _ ↦ by norm_num⟩; have := alpha_even_inj (by omega) (by omega : 2 * j ≤ n)
        (by omega) (show alpha n (2 * j) = alpha n (2 * k + 1) by
          rw [show 2 * j = l by omega]; exact heq.symm); omega
/-- Rank-one hub-row formula for `cutsetMatrix m wVec * (cycleBlockL1 - lam • 1)⁻¹ * modMatrix`. -/
theorem cutsetMatrix_mul_inv_cycleBlockL1_mul_modMatrix {n m : ℕ} (hn : 3 ≤ n)
    (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) {lam : ℝ} (hQ : IsUnit (tridiagQ (n - 1) lam))
    (hxi : xiFn n (modSum deltaVec) lam ≠ 0) : cutsetMatrix m wVec * (cycleBlockL1 n (modSum
      deltaVec) - lam • 1)⁻¹ * modMatrix n deltaVec = of fun i j ↦ if i.1 = 0 then (psiFn wVec lam /
        xiFn n (modSum deltaVec) lam) * deltaVec j else 0 := by
  set δ := modSum deltaVec; let e := finSplitZero (by omega : 1 ≤ n)
  obtain ⟨hsubm, hDu, hDinv, hE⟩ := block_split_cycleBlockL1 hn 0 δ lam 0 hQ
  simp only [zero_smul, sub_zero, zero_mul, Pi.zero_apply] at hsubm hE
  obtain ⟨hFu, hFinv⟩ := inv_fromBlocks_of_isUnit_bottomRight _ _ _ _ hDu ((isUnit_iff_isUnit_det
    _).mpr (by rw [hE, det_fin_one]; exact isUnit_iff_ne_zero.mpr hxi))
  have hEinv : ((of fun _ _ : Fin 1 ↦ 2 - lam + δ) - (of fun _ (j : Fin (n - 1)) ↦ (endCol n)ᵀ
      0 j) * (-tridiagQ (n - 1) lam)⁻¹ * endCol n)⁻¹ = of fun _ _ : Fin 1 ↦ (xiFn n δ lam)⁻¹ :=
    inv_eq_right_inv <| by
      rw [hE]; ext a b; obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b
      simp [Matrix.mul_apply, mul_inv_cancel₀ hxi]
  have hLinv : (cycleBlockL1 n δ - lam • 1)⁻¹ = (fromBlocks (of fun _ _ : Fin 1 ↦ 2 - lam + δ)
      (of fun _ (j : Fin (n - 1)) ↦ (endCol n)ᵀ 0 j) (endCol n) (-tridiagQ (n - 1) lam))⁻¹.submatrix
      e.symm e.symm := inv_eq_right_inv <| by rw [show cycleBlockL1 n δ - lam • 1 = (fromBlocks (of
    fun _ _ : Fin 1 ↦ 2 - lam + δ) (of fun _ (j : Fin (n - 1)) ↦ (endCol n)ᵀ 0 j) (endCol n)
    (-tridiagQ (n - 1) lam)).submatrix e.symm e.symm by rw [← hsubm]; ext x y; simp [e],
    submatrix_mul_equiv, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hFu), submatrix_one_equiv]
  have hsum_w : ∑ p : Fin n, wVec p * (cycleBlockL1 n δ - lam • 1)⁻¹ p ⟨0, by omega⟩ = psiFn wVec
      lam / xiFn n δ lam := by
    rw [show (⟨0, by omega⟩ : Fin n) = e (.inl 0) from (finSplitZero_inl _ 0).symm,
      ← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_one, show (cycleBlockL1 n δ - lam •
      1)⁻¹ (e (.inl 0)) (e (.inl 0)) = (xiFn n δ lam)⁻¹ by
      rw [hLinv, submatrix_apply, e.symm_apply_apply, hFinv, fromBlocks_apply₁₁, hEinv]; simp]
    simp_rw [show ∀ i : Fin (n - 1), (cycleBlockL1 n δ - lam • 1)⁻¹ (e (.inr i)) (e (.inl 0)) =
        -(((tridiagQ (n - 1) lam)⁻¹ i ⟨0, by omega⟩ + (tridiagQ (n - 1) lam)⁻¹ i ⟨n - 2, by
        omega⟩) * (xiFn n δ lam)⁻¹) from fun i ↦ by
      rw [hLinv, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply, hFinv, fromBlocks_apply₂₁,
        hEinv, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, hDinv, Matrix.neg_mul,
        Matrix.neg_apply, row_ends_mul_endCol hn _ i]; simp,
      show e (.inl 0) = ⟨0, by omega⟩ from finSplitZero_inl _ 0, show ∀ i, e (.inr i) = ⟨i.1 + 1,
      by omega⟩ from fun i ↦ finSplitZero_inr _ i, psiFn_def, dite_eq_left_of_eq_true (eq_true
      (by omega : 2 ≤ n)), div_eq_mul_inv, sub_mul]
    congr 1; rw [sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  ext r j; rw [Matrix.mul_assoc, Matrix.mul_apply]; dsimp only [of_apply]; by_cases hr : r.1 = 0
  · simp only [cutsetMatrix_apply, hr, ↓reduceIte]; rw [show (∑ p : Fin n, wVec p * ((cycleBlockL1
      n δ - lam • 1)⁻¹ * modMatrix n deltaVec) p j) = (∑ p : Fin n, wVec p * (cycleBlockL1 n δ -
      lam • 1)⁻¹ p ⟨0, by omega⟩) * deltaVec j from by
        rw [sum_mul]; refine sum_congr rfl fun p _ ↦ ?_
        rw [mul_assoc, Matrix.mul_apply, sum_eq_single ⟨0, by omega⟩]
        exacts [by simp, fun q _ hq ↦ by simp [show q.1 ≠ 0 from fun h0 ↦ hq (Fin.ext h0)],
          by simp], hsum_w]
  · simp [cutsetMatrix_apply, hr]
/-- Representation of `secularMatrixM1` as a `starBorderMatrix` when `tridiagQ` is invertible. -/
theorem secularMatrixM1_eq_starBorderMatrix {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m)
    (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) {lam : ℝ} (hQ : IsUnit (tridiagQ (n - 1) lam))
    (hxi : xiFn n (modSum deltaVec) lam ≠ 0) : secularMatrixM1 n m wVec deltaVec lam =
      starBorderMatrix m (fun j l ↦ (if j.1 = 0 then cutsetSum wVec - 1 else 0) - deltaVec j *
        psiFn wVec l / xiFn n (modSum deltaVec) l) lam := by
  change starBlockL2 m (cutsetSum wVec) - lam • 1 - cutsetMatrix m wVec * (cycleBlockL1 n (modSum
    deltaVec) - lam • 1)⁻¹ * modMatrix n deltaVec = _
  rw [starBlockL2_sub_smul_one_eq_starBorderMatrix hm,
    cutsetMatrix_mul_inv_cycleBlockL1_mul_modMatrix hn wVec deltaVec hQ hxi]
  ext i j; by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · obtain rfl : i = j := Fin.ext (hi.trans hj.symm); simp [starBorderMatrix_apply, hi]; ring
  exacts [by simp [starBorderMatrix_apply, hi, hj]; ring,
    by simp [starBorderMatrix_apply, hi, hj], by simp [starBorderMatrix_apply, hi, hj]]
/-- Explicit determinant of `secularMatrixM1` (`secularP1`) via `starBorderMatrix`. -/
theorem secularP1_eq_mul_quad {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) (wVec : Fin n → ℝ) (deltaVec :
    Fin m → ℝ) {lam : ℝ} (hQ : IsUnit (tridiagQ (n - 1) lam)) (hxi : xiFn n (modSum deltaVec) lam ≠
      0) : secularP1 n m wVec deltaVec lam = (1 - lam) ^ (m - 2) * (lam ^ 2 - ((m : ℝ) + cutsetSum
      wVec - deltaVec ⟨0, by omega⟩ * psiFn wVec lam / xiFn n (modSum deltaVec) lam) * lam +
      cutsetSum wVec - modSum deltaVec * psiFn wVec lam / xiFn n (modSum deltaVec) lam) := by
  change (secularMatrixM1 n m wVec deltaVec lam).det = _; rw [secularMatrixM1_eq_starBorderMatrix
    hn (by omega) wVec deltaVec hQ hxi, det_starBorderMatrix hm, sum_sub_distrib, sum_eq_single
    ⟨0, by omega⟩ (fun i _ hi ↦ ite_eq_right_iff.mpr fun h0 ↦ (hi (Fin.ext h0)).elim) fun h ↦
    (h (mem_univ _)).elim]; simp only [↓reduceIte, div_eq_mul_inv, ← sum_mul, ← modSum_def]; ring
/-- Quadratic `P_1` secular equation characterizing eigenvalues `lam ≠ 1` of `modifiedLaplacian`. -/
theorem mem_spectrumComplex_modifiedLaplacian_iff_secularP1_quad {n m : ℕ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) {lam : ℝ} (hlam1 : lam ≠ 1)
    (hQ : IsUnit (tridiagQ (n - 1) lam)) (hxi : xiFn n (modSum deltaVec) lam ≠ 0) :
    (lam : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec deltaVec) ↔ lam ^ 2 - ((m : ℝ) +
      cutsetSum wVec - deltaVec ⟨0, by omega⟩ * psiFn wVec lam / xiFn n (modSum deltaVec) lam) *
        lam + cutsetSum wVec - modSum deltaVec * psiFn wVec lam / xiFn n (modSum deltaVec) lam = 0
    := by
  have hL1 : IsUnit (cycleBlockL1 n (modSum deltaVec) - lam • 1) :=
    (isUnit_cycleBlockL1_sub_smul_one_iff hn (modSum deltaVec) lam).mpr ⟨fun l _ hl2 _ ↦
      (isUnit_tridiagQ_pred_iff hn lam).mp hQ l (by omega) hl2, fun _ ↦ hxi⟩
  rw [← not_iff_not, ofReal_notMem_spectrumComplex_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, det_modifiedLaplacian_sub_eq_mul_secularP1 hL1, secularP1_eq_mul_quad hn
    (by omega) wVec deltaVec hQ hxi, mul_ne_zero_iff, mul_ne_zero_iff]; exact ⟨fun ⟨_, _, h⟩ ↦ h,
    fun h ↦ ⟨isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hL1), pow_ne_zero _
      (sub_ne_zero.mpr hlam1.symm), h⟩⟩
/-- Radical fixed-point form of the `P_1` secular equation for eigenvalues `lam ≠ 1`. -/
theorem mem_spectrumComplex_modifiedLaplacian_iff_secularP1_sqrt {n m : ℕ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) {lam : ℝ} (hlam1 : lam ≠ 1)
    (hQ : IsUnit (tridiagQ (n - 1) lam)) (hxi : xiFn n (modSum deltaVec) lam ≠ 0) :
    let w := cutsetSum wVec; let disc := ((m : ℝ) + w) ^ 2 - 4 * w + 4 * (modSum deltaVec -
      deltaVec ⟨0, by omega⟩ * lam) * psiFn wVec lam / xiFn n (modSum deltaVec) lam
    (lam : ℂ) ∈ spectrumComplex (modifiedLaplacian n m wVec deltaVec) ↔ 0 ≤ disc ∧ (lam =
      (((m : ℝ) + w) - Real.sqrt disc) / 2 ∨ lam = (((m : ℝ) + w) + Real.sqrt disc) / 2) := by
  intro w disc; rw [mem_spectrumComplex_modifiedLaplacian_iff_secularP1_quad hn hm wVec deltaVec
    hlam1 hQ hxi]; set S := (m : ℝ) + w
  have hid : (2 * lam - S) ^ 2 - disc = 4 * (lam ^ 2 - (S - deltaVec ⟨0, by omega⟩ * psiFn wVec
      lam / xiFn n (modSum deltaVec) lam) * lam + w - modSum deltaVec * psiFn wVec lam / xiFn n
      (modSum deltaVec) lam) := by dsimp [disc, S, w]; field_simp [hxi]; ring
  refine ⟨fun h0 ↦ ?_, fun ⟨hdisc, hroot⟩ ↦ ?_⟩
  · have hsq : (2 * lam - S) ^ 2 = disc := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (sq_sqrt (hsq ▸ sq_nonneg _)).symm) with h | h
    exacts [⟨hsq ▸ sq_nonneg _, .inr (by linarith)⟩, ⟨hsq ▸ sq_nonneg _, .inl (by linarith)⟩]
  · linarith [(by rcases hroot with h1 | h2 <;> [rw [h1]; rw [h2]] <;> ring : (2 * lam - S) ^ 2 =
      sqrt disc ^ 2).trans (sq_sqrt hdisc)]
end AnalysisP1
/-! ### 4. Reduced Characteristic Polynomial Factorization & Local Real-Root Perturbation -/
section ReducedCharpoly
/-- Monic polynomial of persistent even-index cycle roots `∏_{k=0}^{⌊(n-1)/2⌋} (X - α_{2k})`. -/
noncomputable def evenCyclePoly (n : ℕ) : ℝ[X] := ∏ k ∈ range ((n - 1) / 2 + 1), (X - C (alpha n
  (2 * k)))
lemma evenCyclePoly_def (n : ℕ) : evenCyclePoly n = ∏ k ∈ range ((n - 1) / 2 + 1), (X - C
  (alpha n (2 * k))) := rfl
theorem monic_evenCyclePoly (n : ℕ) : (evenCyclePoly n).Monic := monic_prod_of_monic _ _ fun _ _ ↦
  monic_X_sub_C _
@[simp] theorem natDegree_evenCyclePoly (n : ℕ) : (evenCyclePoly n).natDegree = (n - 1) / 2 + 1 :=
  by rw [evenCyclePoly_def, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
theorem eval_evenCyclePoly (n : ℕ) (x : ℝ) : (evenCyclePoly n).eval x = ∏ k ∈ range ((n - 1) / 2 +
    1), (x - alpha n (2 * k)) := by simp [evenCyclePoly_def, eval_prod]
theorem isRoot_evenCyclePoly_iff (n : ℕ) (x : ℝ) : (evenCyclePoly n).IsRoot x ↔ ∃ k ≤ (n - 1) / 2,
    x = alpha n (2 * k) := by simp [IsRoot.def, eval_evenCyclePoly, prod_eq_zero_iff, sub_eq_zero]
private lemma monic_denomPoly (n m : ℕ) : ((X - 1 : ℝ[X]) ^ (m - 2) * evenCyclePoly n).Monic :=
  (show (X - 1 : ℝ[X]) = X - C 1 by simp) ▸ ((monic_X_sub_C 1).pow _).mul (monic_evenCyclePoly n)
/-- Reduced characteristic polynomial dividing out `(X - 1)^{m - 2}` and `evenCyclePoly n`. -/
noncomputable def reducedCharpoly (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) : ℝ[X] :=
  (modifiedLaplacian n m wVec deltaVec).charpoly / ((X - 1) ^ (m - 2) * evenCyclePoly n)
lemma reducedCharpoly_def (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) : reducedCharpoly n m
    wVec deltaVec = (modifiedLaplacian n m wVec deltaVec).charpoly / ((X - 1) ^ (m - 2) *
      evenCyclePoly n) := rfl
private lemma exists_quot_X_sub_one_pow {n m : ℕ} (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (d : Fin m → ℝ) : ∃ R : ℝ[X], (modifiedLaplacian n m wVec d).charpoly
      = (X - 1) ^ (m - 2) * R ∧ ∀ lam ∉ ({betaMinus m (cutsetSum wVec),
        betaPlus m (cutsetSum wVec)} : Set ℝ), R.eval lam = (-1 : ℝ) ^ n * starQuad m (cutsetSum
        wVec) lam * secularP2 n m wVec (d ⟨0, by omega⟩) (modSum d) lam := by
  let M := modifiedLaplacian n m wVec d; set w := cutsetSum wVec
  obtain ⟨R, hMR⟩ : (X - 1 : ℝ[X]) ^ (m - 2) ∣ M.charpoly := (show (X - 1 : ℝ[X]) = X - C 1 by
    simp) ▸ (le_rootMultiplicity_iff M.charpoly_monic.ne_zero).mp
    (le_rootMultiplicity_one_modifiedLaplacian hm wVec d)
  have haway (x : ℝ) (hx : x ∉ ({betaMinus m w, betaPlus m w} : Set ℝ)) (hx1 : x ≠ 1) : R.eval x =
      (-1 : ℝ) ^ n * starQuad m w x * secularP2 n m wVec (d ⟨0, by omega⟩) (modSum d) x := by
    have hdet1 : (M - x • 1).det = (-1 : ℝ) ^ (n + m) * M.charpoly.eval x := by
      rw [show M - x • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) = -(scalar _ x - M) by
        ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp [scalar_apply, sub_eq_add_neg,
          add_comm]; simp [hij]], det_neg, eval_charpoly]; simp [Fintype.card_sum]
    rw [hMR, eval_mul, eval_pow, eval_sub, eval_X, eval_one, show (-1 : ℝ) ^ (n + m) = (-1 : ℝ) ^ n
        * (-1 : ℝ) ^ (m - 2) by
        rw [← pow_add, show n + m = n + (m - 2) + 2 by omega, pow_add, pow_add]; norm_num,
      mul_assoc, det_modifiedLaplacian_sub_eq_mul_secularP2 hm hw d hx,
      show 1 - x = (-1 : ℝ) * (x - 1) by ring, mul_pow] at hdet1
    have hc := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
      (pow_ne_zero _ (sub_ne_zero.mpr hx1))) (show (-1 : ℝ) ^ (m - 2) * (x - 1) ^ (m - 2) *
        (starQuad m w x * secularP2 n m wVec (d ⟨0, by omega⟩) (modSum d) x) = (-1 : ℝ) ^ (m - 2)
        * (x - 1) ^ (m - 2) * ((-1 : ℝ) ^ n * R.eval x) by linear_combination hdet1)
    linear_combination -((-1 : ℝ) ^ n * hc) - R.eval x * (by rw [← mul_pow]; norm_num : (-1 : ℝ) ^ n
      * (-1 : ℝ) ^ n = 1)
  refine ⟨R, hMR, fun lam hlam ↦ ?_⟩; rcases ne_or_eq lam 1 with h1 | rfl; · exact haway lam hlam h1
  refine tendsto_nhds_unique_of_eventuallyEq (R.continuous.continuousAt.continuousWithinAt
    (s := ({1} : Set ℝ)ᶜ)) ((((by rw [funext (starQuad_def m w)]; fun_prop : ContinuousAt
      (fun x ↦ (-1 : ℝ) ^ n * starQuad m w x) 1).mul (contDiffAt_secularP2 hm hw (d ⟨0, by omega⟩)
      (modSum d) hlam).continuousAt).continuousWithinAt (s := ({1} : Set ℝ)ᶜ))) (by
    filter_upwards [nhdsWithin_le_nhds ((((Set.finite_singleton (betaPlus m w)).insert
      (betaMinus m w)).isClosed.isOpen_compl).mem_nhds hlam), self_mem_nhdsWithin] with x hx hx1
    exact haway x hx (Set.mem_compl_singleton_iff.mp hx1))
/-- Exact polynomial factorization of `(modifiedLaplacian n m wVec deltaVec).charpoly`. -/
theorem charpoly_modifiedLaplacian_eq_mul_reducedCharpoly {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : 0 < cutsetSum wVec) (deltaVec : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) : (modifiedLaplacian n m wVec
      deltaVec).charpoly = (X - 1) ^ (m - 2) * evenCyclePoly n * reducedCharpoly n m wVec deltaVec
    := by
  obtain ⟨R, hMR, hReval⟩ := exists_quot_X_sub_one_pow hm hw.le deltaVec
  have hdiv : evenCyclePoly n ∣ R := Finset.prod_dvd_of_coprime (fun k₁ hk₁ k₂ hk₂ hne ↦ by
    rw [mem_coe, mem_range] at hk₁ hk₂; exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr
      fun heq ↦ hne (by have := alpha_even_inj (by omega) (by omega : 2 * k₁ ≤ n) (by omega) heq
                        omega)).isUnit) fun k hk ↦ dvd_iff_isRoot.mpr (by
    rw [mem_range] at hk; have hnot : alpha n (2 * k) ∉ ({betaMinus m (cutsetSum wVec),
        betaPlus m (cutsetSum wVec)} : Set ℝ) := by
      rintro (hb1 | hb2)
      exacts [hbeta (2 * k) (by omega) hb1.symm,
        ((alpha_lt_four (by omega) (by omega : 2 * k < n)).trans (four_lt_betaPlus hm hw)).ne hb2]
    have hp0 := pTheta_even hn hm hw.le (deltaVec ⟨0, by omega⟩) (modSum deltaVec) (l := 2 * k) (by
      omega) (even_two_mul k) hnot
    rw [pTheta_def, ← alpha_def] at hp0; rw [IsRoot.def, hReval _ hnot, hp0, mul_zero])
  obtain ⟨Q, rfl⟩ := hdiv; rw [reducedCharpoly_def, hMR, ← mul_assoc, ← divByMonic_eq_div _
    (monic_denomPoly n m), mul_divByMonic_cancel_left _ (monic_denomPoly n m)]
/-- Monicity of `reducedCharpoly`. -/
theorem monic_reducedCharpoly {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ} (hw : 0 <
    cutsetSum wVec) (deltaVec : Fin m → ℝ) (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n
      l) : (reducedCharpoly n m wVec deltaVec).Monic := (monic_denomPoly n m).of_mul_monic_left
  ((charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn hm hw deltaVec hbeta) ▸
    (modifiedLaplacian n m wVec deltaVec).charpoly_monic)
/-- Exact degree `n / 2 + 2` of `reducedCharpoly`. -/
theorem natDegree_reducedCharpoly {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 < cutsetSum wVec) (deltaVec : Fin m → ℝ) (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec)
      ≠ alpha n l) : (reducedCharpoly n m wVec deltaVec).natDegree = n / 2 + 2 := by
  have hr := monic_reducedCharpoly hn hm hw deltaVec hbeta; have h1 : (X - (1 : ℝ[X])).Monic ∧
    (X - (1 : ℝ[X])).natDegree = 1 := (show (X - (1 : ℝ[X])) = X - C 1 by simp) ▸
    ⟨monic_X_sub_C 1, natDegree_X_sub_C 1⟩
  have hdeg := charpoly_natDegree_eq_dim (modifiedLaplacian n m wVec deltaVec)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn hm hw deltaVec hbeta, natDegree_mul
    (monic_denomPoly n m).ne_zero hr.ne_zero, natDegree_mul (h1.1.pow _).ne_zero
    (monic_evenCyclePoly n).ne_zero, h1.1.natDegree_pow, h1.2, mul_one,
    natDegree_evenCyclePoly] at hdeg; omega
/-- Evaluation identity relating `evenCyclePoly * reducedCharpoly` to `starQuad * secularP2`. -/
theorem eval_reducedCharpoly_mul_evenCyclePoly {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : 0 < cutsetSum wVec) (deltaVec : Fin m → ℝ) (hbeta : ∀ l ≤ n,
      betaMinus m (cutsetSum wVec) ≠ alpha n l) {lam : ℝ} (hlam : lam ∉ ({betaMinus m (cutsetSum
        wVec), betaPlus m (cutsetSum wVec)} : Set ℝ)) : (evenCyclePoly n).eval lam *
      (reducedCharpoly n m wVec deltaVec).eval lam = (-1 : ℝ) ^ n * starQuad m (cutsetSum wVec)
      lam * secularP2 n m wVec (deltaVec ⟨0, by omega⟩) (modSum deltaVec) lam := by
  obtain ⟨R, hMR, hReval⟩ := exists_quot_X_sub_one_pow hm hw.le deltaVec
  have hfac := charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn hm hw deltaVec hbeta
  rw [hMR, mul_assoc] at hfac; have hR_eq : R = evenCyclePoly n * reducedCharpoly n m wVec deltaVec
    := mul_left_cancel₀ (pow_ne_zero (m - 2) (by rw [← C_1]; exact X_sub_C_ne_zero 1)) hfac
  rw [← eval_mul, ← hR_eq, hReval lam hlam]
private lemma continuousAt_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s,
      f i y) x := Finset.cons_induction (by simpa using continuousAt_const) (fun a _ _ ih hfa ↦ by
  simp_rw [sum_cons]; exact (hfa a (mem_cons_self _ _)).add (ih fun i hi ↦ hfa i (mem_cons_of_mem
    hi))) s hf
/-- Boundary limit evaluation of `evenCyclePoly * reducedCharpoly` at `lam ∈ {β⁻, β⁺}`. -/
theorem eval_reducedCharpoly_at_beta {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 < cutsetSum wVec) (deltaVec : Fin m → ℝ) (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec)
      ≠ alpha n l) {lam : ℝ} (hlam : lam ∈ ({betaMinus m (cutsetSum wVec), betaPlus m (cutsetSum
        wVec)} : Set ℝ)) (hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l) : (evenCyclePoly n).eval
      lam * (reducedCharpoly n m wVec deltaVec).eval lam = (tridiagQ (n - 1) lam).det * (modSum
        deltaVec - deltaVec ⟨0, by omega⟩ * lam) * psiFn wVec lam := by
  set w := cutsetSum wVec; set δ₀ := deltaVec ⟨0, by omega⟩; set δ := modSum deltaVec
  have hQc : Continuous fun x : ℝ ↦ tridiagQ (n - 1) x := continuous_matrix fun _ _ ↦ by
    simp only [tridiagQ_apply]; split_ifs <;> fun_prop
  have hR : ∀ i j : Fin (n - 1), ContinuousAt (fun x ↦ (tridiagQ (n - 1) x)⁻¹ i j) lam :=
    hQc.continuousAt.matrix_inv_apply (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
      ((isUnit_tridiagQ_pred_iff hn lam).mpr hQ)))
  let rhs : ℝ → ℝ := fun x ↦ -(tridiagQ (n - 1) x).det * (starQuad m w x * xiFn n δ x - (δ - δ₀ *
    x) * psiFn wVec x)
  have hc_rhs : ContinuousAt rhs lam := hQc.matrix_det.continuousAt.neg.mul (((by
    rw [funext (starQuad_def m w)]; fun_prop : ContinuousAt (starQuad m w) lam).mul (by
      rw [funext (xiFn_def n δ)]; simp only [show 2 ≤ n by omega, ↓reduceDIte]
      exact (by fun_prop : ContinuousAt (fun x ↦ 2 - x + δ) lam).add ((((hR _ _).add
        (hR _ _)).add (hR _ _)).add (hR _ _)))).sub ((by fun_prop : ContinuousAt (fun x ↦ δ - δ₀ *
        x) lam).mul (by
          rw [funext (psiFn_def wVec)]; simp only [show 2 ≤ n by omega, ↓reduceDIte]
          exact continuousAt_const.sub (continuousAt_sum univ _ fun i _ ↦ continuousAt_const.mul
            ((hR _ _).add (hR _ _))))))
  have hev : (fun x ↦ (evenCyclePoly n).eval x * (reducedCharpoly n m wVec deltaVec).eval x) =ᶠ[
      𝓝[≠] lam] rhs := by
    filter_upwards [nhdsWithin_le_nhds ((({betaMinus m w, betaPlus m w} : Finset ℝ).erase lam ∪
      (Icc 1 (n - 1)).image (alpha n)).finite_toSet.isClosed.isOpen_compl.mem_nhds (by
      rw [Set.mem_compl_iff, mem_coe, mem_union, mem_erase, mem_image]
      rintro (⟨hne, _⟩ | ⟨l, hl, e⟩); exacts [hne rfl, hQ l (mem_Icc.mp hl).1 (mem_Icc.mp hl).2
        e.symm])), self_mem_nhdsWithin] with x hxB hxne
    have hx_not : x ∉ ({betaMinus m w, betaPlus m w} : Set ℝ) := fun hxb ↦
      hxB (mem_coe.mpr (mem_union_left _ (mem_erase.mpr ⟨hxne, by simpa using hxb⟩)))
    have hx_ne : ∀ l, 1 ≤ l → l ≤ n - 1 → x ≠ alpha n l := fun l hl1 hl2 e ↦
      hxB (mem_coe.mpr (mem_union_right _ (mem_image.mpr ⟨l, mem_Icc.mpr ⟨hl1, hl2⟩, e.symm⟩)))
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) = -1 := by
      rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
    have hq := (starQuad_ne_zero_iff hm hw.le).mpr hx_not
    rw [eval_reducedCharpoly_mul_evenCyclePoly hn hm hw deltaVec hbeta hx_not,
      secularP2_eq_det_tridiagQ_mul hn wVec m δ₀ δ x hx_ne, yFn_def]
    dsimp only [rhs, w] at hq ⊢; field_simp [hq]; linear_combination (tridiagQ (n - 1) x).det *
      (starQuad m (cutsetSum wVec) x * xiFn n δ x - (δ - δ₀ * x) * psiFn wVec x) * hpow
  have hlim := tendsto_nhds_unique_of_eventuallyEq ((evenCyclePoly n).continuous.mul
    (reducedCharpoly n m wVec deltaVec).continuous).continuousAt.continuousWithinAt
    hc_rhs.continuousWithinAt hev; dsimp only [rhs] at hlim
  change (evenCyclePoly n).eval lam * (reducedCharpoly n m wVec deltaVec).eval lam = _ at hlim
  rw [(starQuad_eq_zero_iff hm hw.le).mpr hlam] at hlim; linarith
/-- Explicit factored form of `reducedCharpoly` at `deltaVec = 0`. -/
theorem reducedCharpoly_zero {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) : reducedCharpoly n m wVec 0 = (X - C (betaMinus m (cutsetSum wVec)))
      * (X - C (betaPlus m (cutsetSum wVec))) * (∏ k ∈ Icc 1 ((n - 1) / 2), (X - C (alpha n
      (2 * k)))) * (if Even n then X - 4 else 1) := by
  let f : ℕ → ℝ[X] := fun j ↦ X - C (alpha n (2 * j))
  have hbij {p : ℕ} (hp : p = n / 2) : ∏ j ∈ Ico (p + 1) n, f j = ∏ k ∈ Icc 1 ((n - 1) / 2),
      f k := prod_nbij' (fun j ↦ n - j) (fun k ↦ n - k) (fun j hj ↦ mem_Icc.mpr (by
    rw [mem_Ico] at hj; omega)) (fun k hk ↦ mem_Ico.mpr (by rw [mem_Icc] at hk; omega))
    (fun j hj ↦ by rw [mem_Ico] at hj; omega) (fun k hk ↦ by rw [mem_Icc] at hk; omega)
    fun j hj ↦ by rw [mem_Ico] at hj; exact congrArg (X - C ·) (by
      rw [alpha_def, alpha_def, show ((2 * (n - j) : ℕ) : ℝ) * π / n = 2 * π - ((2 * j : ℕ) : ℝ)
        * π / n by rw [Nat.mul_sub, Nat.cast_sub (by omega : 2 * j ≤ 2 * n)]; push_cast; field_simp
          [(by positivity : (n : ℝ) ≠ 0)], cos_two_pi_sub])
  have hcyc : (cycleLaplacian n).charpoly = evenCyclePoly n * (∏ k ∈ Icc 1 ((n - 1) / 2), f k) * (if
      Even n then X - 4 else 1) := by
    rw [show (cycleLaplacian n).charpoly = ∏ j ∈ range n, f j by
        rw [charpoly_cycleLaplacian hn, ← Fin.prod_univ_eq_prod_range]
        exact prod_congr rfl fun j _ ↦ by
          dsimp only [f]; congr 2; rw [alpha_def]; push_cast; ring_nf,
      ← prod_range_mul_prod_Ico f (show (n - 1) / 2 + 1 ≤ n by omega), ← evenCyclePoly_def]
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q, hq⟩).elim, show Ico ((n - 1) / 2 + 1) n =
        insert q (Ico (q + 1) n) by ext j; simp only [mem_Ico, mem_insert]; omega, prod_insert
        (by simp), show f q = X - 4 by dsimp only [f]; rw [show 2 * q = n by omega,
          alpha_self (by omega), map_ofNat], hbij (by omega)]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (Nat.not_even_iff_odd.mpr ⟨q, hq⟩ hc).elim, mul_one,
        show (n - 1) / 2 = q by omega, hbij (by omega), show (n - 1) / 2 = q by omega]
  rw [reducedCharpoly_def, modifiedLaplacian_zero, charpoly_unmodifiedLaplacian, hcyc,
    charpoly_starBlockL2_factored hm hw, show evenCyclePoly n * (∏ k ∈ Icc 1 ((n - 1) / 2), f k) *
      (if Even n then X - 4 else 1) * ((X - 1) ^ (m - 2) * (X - C (betaMinus m (cutsetSum wVec))) *
      (X - C (betaPlus m (cutsetSum wVec)))) = ((X - 1) ^ (m - 2) * evenCyclePoly n) * ((X - C
      (betaMinus m (cutsetSum wVec))) * (X - C (betaPlus m (cutsetSum wVec))) * (∏ k ∈ Icc 1
      ((n - 1) / 2), f k) * (if Even n then X - 4 else 1)) by ring, ← divByMonic_eq_div _
      (monic_denomPoly n m), mul_divByMonic_cancel_left _ (monic_denomPoly n m)]
private lemma continuous_coeff_charpoly_modifiedLaplacian (n m : ℕ) (wVec : Fin n → ℝ) (j : ℕ) :
    Continuous (fun d : Fin m → ℝ ↦ ((modifiedLaplacian n m wVec d).charpoly).coeff j) := by
  have hM : Continuous (fun d : Fin m → ℝ ↦ modifiedLaplacian n m wVec d) := continuous_matrix (by
    rintro (i | i) (k | k) <;> simp only [modifiedLaplacian_eq_fromBlocks, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.neg_apply, modDiag_apply, modMatrix_apply]
    · split_ifs
      · exact continuous_const.add (continuous_iff_continuousAt.mpr fun _ ↦ by
          rw [show (modSum : (Fin m → ℝ) → ℝ) = fun d ↦ ∑ i, d i from funext modSum_def]
          exact continuousAt_sum univ _ fun r _ ↦ (continuous_apply r).continuousAt)
      exacts [continuous_const, continuous_const]
    · split_ifs; exacts [(continuous_apply k).neg, continuous_const]
    exacts [continuous_const, continuous_const])
  by_cases hj : j ≤ Fintype.card (Fin n ⊕ Fin m)
  · rw [show (fun d : Fin m → ℝ ↦ ((modifiedLaplacian n m wVec d).charpoly).coeff j) = fun d ↦
        (-1 : ℝ) ^ (Fintype.card (Fin n ⊕ Fin m) - j) * ∑ s ∈ (univ : Finset (Fin n ⊕
          Fin m)).powersetCard (Fintype.card (Fin n ⊕ Fin m) - j), ((modifiedLaplacian n m wVec
          d).submatrix Subtype.val Subtype.val).det by
        ext d; have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (Fintype.card (Fin n ⊕ Fin m) - j))
          (Matrix.charpolyRev_eq_reflect (modifiedLaplacian n m wVec d))
        rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj,
          Matrix.coeff_charpolyRev] at hc; exact hc.symm]
    exact continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_const.mul
      (continuousAt_sum _ _ fun s _ ↦ (hM.matrix_submatrix _ _).matrix_det.continuousAt)
  · rw [show (fun d : Fin m → ℝ ↦ ((modifiedLaplacian n m wVec d).charpoly).coeff j) = fun _ ↦ 0 by
      ext d; exact coeff_eq_zero_of_natDegree_lt ((charpoly_natDegree_eq_dim _).trans_lt
        (Nat.lt_of_not_ge hj))]; exact continuous_const
/-- Continuity of `(reducedCharpoly n m wVec deltaVec).eval x` in `deltaVec : Fin m → ℝ`. -/
theorem continuous_eval_reducedCharpoly (n m : ℕ) (wVec : Fin n → ℝ) (x : ℝ) :
    Continuous (fun deltaVec : Fin m → ℝ ↦ (reducedCharpoly n m wVec deltaVec).eval x) := by
  let q := (X - 1) ^ (m - 2) * evenCyclePoly n; let N := Fintype.card (Fin n ⊕ Fin m) + 1
  rw [show (fun d : Fin m → ℝ ↦ (reducedCharpoly n m wVec d).eval x) = fun d ↦ ∑ j ∈ range N,
      ((modifiedLaplacian n m wVec d).charpoly).coeff j * (X ^ j /ₘ q).eval x from funext fun d ↦
    by
      let P := (modifiedLaplacian n m wVec d).charpoly
      have hP : P = ∑ j ∈ range N, P.coeff j • (X ^ j : ℝ[X]) := by
        simpa [smul_eq_C_mul] using
          P.as_sum_range_C_mul_X_pow' (by rw [charpoly_natDegree_eq_dim]; omega)
      rw [reducedCharpoly_def, show (X - 1) ^ (m - 2) * evenCyclePoly n = q from rfl,
        ← divByMonic_eq_div P (monic_denomPoly n m), show P /ₘ q = divByMonicHom q P from rfl]
      conv_lhs =>
        rw [hP, map_sum]; rw [show ∀ y : ℝ[X], y.eval x = evalRingHom x y from fun _ ↦ rfl, map_sum]
      exact sum_congr rfl fun j _ ↦ by
        rw [LinearMap.map_smul, coe_evalRingHom, eval_smul, smul_eq_mul]; rfl]
  exact continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_sum _ _ fun j _ ↦
    ((continuous_coeff_charpoly_modifiedLaplacian n m wVec j).mul continuous_const).continuousAt
/-- Intermediate value root existence on `(a, b)` when `P.eval a * P.eval b < 0`. -/
theorem exists_isRoot_Ioo_of_mul_eval_neg {P : ℝ[X]} {a b : ℝ} (hab : a < b) (hmul : P.eval a *
    P.eval b < 0) : ∃ r ∈ Set.Ioo a b, P.IsRoot r := (mul_neg_iff.mp hmul).elim
  (fun ⟨ha, hb⟩ ↦ intermediate_value_Ioo' hab.le P.continuous.continuousOn ⟨hb, ha⟩)
  (fun ⟨ha, hb⟩ ↦ intermediate_value_Ioo hab.le P.continuous.continuousOn ⟨ha, hb⟩)
private lemma Ioo_root_of_pos_neg {P : ℝ[X]} {a b ca cb : ℝ} (hab : a < b) (h1 : 0 < P.eval a * ca)
    (h2 : P.eval b * cb < 0) (h0 : 0 < ca * cb) : ∃ r ∈ Set.Ioo a b, P.IsRoot r :=
  exists_isRoot_Ioo_of_mul_eval_neg hab (by
    by_contra hge; linarith [mul_neg_of_pos_of_neg h1 h2, mul_nonneg (not_lt.mp hge) h0.le])
/-- Monic `P : ℝ[X]` of degree `d` with roots in `d` disjoint `(a i, b i)` splits cleanly. -/
theorem splits_and_unique_roots_of_sign_changes {d : ℕ} {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree
    = d) {a b : Fin d → ℝ} (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo
      (a j) (b j))) (hroot : ∀ i : Fin d, ∃ r ∈ Set.Ioo (a i) (b i), P.IsRoot r) : P.Splits ∧
      P.roots.card = d ∧ (∀ z ∈ P.rootSet ℂ, z.im = 0 ∧ ∃ i : Fin d, z.re ∈ Set.Ioo (a i) (b i)) ∧
      (∀ i : Fin d, ∃! r, r ∈ Set.Ioo (a i) (b i) ∧ P.IsRoot r) ∧ (∀ i : Fin d, ∀ r ∈ Set.Ioo (a i)
        (b i), P.IsRoot r → rootMultiplicity r P = 1) := by
  choose r hr_mem hr_root using hroot; have hinj : Function.Injective r := fun i j hij ↦ by
    by_contra hne; exact Set.disjoint_iff.mp (hdisj hne) ⟨hr_mem i, hij ▸ hr_mem j⟩
  let s : Multiset ℝ := (univ : Finset (Fin d)).val.map r
  have hs_nd : s.Nodup := univ.nodup.map hinj; have hs_card : s.card = d := by simp [s]
  have hroots_eq : P.roots = s := (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun x ↦
    by by_cases hx : x ∈ s
       · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx; rw [Multiset.count_eq_one_of_mem hs_nd hx,
           count_roots]; exact (rootMultiplicity_pos hP.ne_zero).mpr (hr_root i)
       · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _) (by
    rw [hs_card, ← hd]; exact card_roots' P)).symm
  have hsplits : P.Splits := splits_iff_card_roots.mpr (by rw [hd, hroots_eq, hs_card])
  have hall (x : ℝ) : P.IsRoot x ↔ ∃ i : Fin d, x = r i := by
    rw [← mem_roots hP.ne_zero, hroots_eq]; simp [s, eq_comm]
  refine ⟨hsplits, hroots_eq ▸ hs_card, fun z hz ↦ ?_, fun i ↦ ⟨r i, ⟨hr_mem i, hr_root i⟩,
    fun x ⟨hx_mem, hx_root⟩ ↦ ?_⟩, fun i x _ hx_root ↦ ?_⟩
  · rw [mem_rootSet_of_ne hP.ne_zero, aeval_def, ← eval_map, show P = ∏ i : Fin d, (X - C (r i))
      by simpa [s, Finset.prod, Multiset.map_map, Function.comp_def, hroots_eq] using
        hsplits.eq_prod_roots_of_monic hP, Polynomial.map_prod, eval_prod, prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz; simp only [Polynomial.map_sub, Polynomial.map_X, map_C, eval_sub,
      eval_X, eval_C, sub_eq_zero] at hi; subst hi; exact ⟨Complex.ofReal_im _, i, by
      simpa using hr_mem i⟩
  · obtain ⟨j, rfl⟩ := (hall x).mp hx_root; by_contra hne
    exact Set.disjoint_iff.mp (hdisj fun h ↦ hne (congrArg r h.symm)) ⟨hx_mem, hr_mem j⟩
  · obtain ⟨j, rfl⟩ := (hall x).mp hx_root; rw [← count_roots, hroots_eq]
    exact Multiset.count_eq_one_of_mem hs_nd (Multiset.mem_map_of_mem r (mem_univ j))
/-- Finset of real roots of the unmodified reduced polynomial `reducedCharpoly n m wVec 0`. -/
noncomputable def unmodRoots (n m : ℕ) (wVec : Fin n → ℝ) : Finset ℝ := (reducedCharpoly n m wVec
  0).roots.toFinset
lemma unmodRoots_def (n m : ℕ) (wVec : Fin n → ℝ) : unmodRoots n m wVec = (reducedCharpoly n m wVec
  0).roots.toFinset := rfl
/-- Explicit membership characterization of `unmodRoots n m wVec`. -/
theorem mem_unmodRoots_iff {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 ≤ cutsetSum wVec) (x : ℝ) : x ∈ unmodRoots n m wVec ↔ x = betaMinus m (cutsetSum wVec)
      ∨ x = betaPlus m (cutsetSum wVec) ∨ (∃ k ∈ Icc 1 ((n - 1) / 2), x = alpha n (2 * k)) ∨ (Even
      n ∧ x = 4) := by
  rw [unmodRoots_def, Multiset.mem_toFinset, mem_roots (by
    rw [reducedCharpoly_zero hn hm hw]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (monic_prod_of_monic _ _ fun _ _ ↦
        monic_X_sub_C _).ne_zero) (by
          split_ifs
          exacts [map_ofNat (C : ℝ →+* ℝ[X]) 4 ▸ X_sub_C_ne_zero (4 : ℝ), one_ne_zero])),
    IsRoot.def, reducedCharpoly_zero hn hm hw]
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_prod, mul_eq_zero, prod_eq_zero_iff,
    sub_eq_zero, show eval x (if Even n then X - 4 else (1 : ℝ[X])) = if Even n then x - 4 else 1
    by split_ifs <;> simp, show (if Even n then x - 4 else (1 : ℝ)) = 0 ↔ Even n ∧ x = 4 by
      split_ifs with he <;> simp [he, sub_eq_zero], or_assoc, mem_Icc]
/-- Under `hbeta`, `reducedCharpoly n m wVec 0` has `n / 2 + 2` distinct real roots. -/
theorem card_unmodRoots {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 < cutsetSum wVec) (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) :
    (unmodRoots n m wVec).card = n / 2 + 2 ∧ reducedCharpoly n m wVec 0 = ∏ s ∈ unmodRoots n m
      wVec, (X - C s) := by
  set w := cutsetSum wVec; let cyc : Finset ℝ := (Icc 1 ((n - 1) / 2)).image fun k ↦ alpha n (2 * k)
  let tail : Finset ℝ := if Even n then {4} else ∅
  let S : Finset ℝ := insert (betaMinus m w) (insert (betaPlus m w) (cyc ∪ tail))
  have hS_eq : unmodRoots n m wVec = S := by ext x; rw [mem_unmodRoots_iff hn hm hw.le]; simp only
    [S, cyc, tail, w, mem_insert, mem_union, mem_image]; split_ifs with he <;> simp [he, eq_comm]
  have hge4 {y : ℝ} (hy : 4 ≤ y) : y ∉ cyc := fun hmem ↦ by
    obtain ⟨k, hk, _⟩ := mem_image.mp hmem
    rw [mem_Icc] at hk; linarith [alpha_lt_four (by omega) (by omega : 2 * k < n)]
  have hprod : ∏ s ∈ S, (X - C s) = reducedCharpoly n m wVec 0 := by
    rw [prod_insert (by rw [mem_insert, mem_union, not_or, not_or]; refine
        ⟨(betaMinus_lt_betaPlus hm hw.le).ne, fun hmem ↦ by
          obtain ⟨k, hk, heq⟩ := mem_image.mp hmem; rw [mem_Icc] at hk
          exact hbeta (2 * k) (by omega) heq.symm, by dsimp [tail]; split_ifs <;> simp
          [((betaMinus_lt_one hm hw.le).trans (by norm_num : (1 : ℝ) < 4)).ne]⟩),
      prod_insert (by rw [mem_union, not_or]; exact ⟨hge4 (four_lt_betaPlus hm hw).le, by
        dsimp [tail]; split_ifs <;> simp [(four_lt_betaPlus hm hw).ne']⟩),
      prod_union (by dsimp [tail]; split_ifs <;> simp [hge4 le_rfl]), prod_image fun _ h₁ _ h₂ e ↦
        by rw [mem_coe, mem_Icc] at h₁ h₂
           have := alpha_even_inj (by omega) (by omega) (by omega) e; omega,
      show ∏ s ∈ tail, (X - C s) = if Even n then X - 4 else 1 by dsimp [tail]; split_ifs <;>
        [simp [map_ofNat]; simp], reducedCharpoly_zero hn hm hw.le]; ring
  have hd := congrArg Polynomial.natDegree hprod; rw [natDegree_prod_of_monic _ _ fun _ _ ↦
    monic_X_sub_C _, natDegree_reducedCharpoly hn hm hw 0 hbeta] at hd
  exact ⟨hS_eq ▸ (by simpa using hd), hS_eq ▸ hprod.symm⟩
/-- Existence of arbitrarily small `η > 0` isolating `unmodRoots n m wVec`. -/
theorem exists_pos_pairwiseDisjoint_unmodRoots (n m : ℕ) (wVec : Fin n → ℝ) {η₀ : ℝ}
    (hη₀ : 0 < η₀) : ∃ η, 0 < η ∧ η < η₀ ∧ (unmodRoots n m wVec : Set ℝ).PairwiseDisjoint
      (fun r ↦ Set.Icc (r - η) (r + η)) := by
  let S := unmodRoots n m wVec; let gaps : Finset ℝ := insert (η₀ / 2) (((S ×ˢ S).filter
    fun p : ℝ × ℝ ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2| / 3)
  let η := gaps.min' (insert_nonempty _ _)
  refine ⟨η, (lt_min'_iff _ _).mpr fun g hg ↦ ?_, (min'_le gaps (η₀ / 2) (mem_insert_self _
    _)).trans_lt (by linarith), fun r hr s hs hrs ↦ Set.disjoint_left.mpr fun x hxr hxs ↦ ?_⟩
  · rcases mem_insert.mp hg with rfl | hg; · linarith
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hg; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr
      (mem_filter.mp hp).2)) (by norm_num)
  · have hle : η ≤ |r - s| / 3 := min'_le gaps _ (mem_insert_of_mem (mem_image.mpr ⟨(r, s),
      mem_filter.mpr ⟨mem_product.mpr ⟨hr, hs⟩, hrs⟩, rfl⟩))
    obtain ⟨_, _⟩ := Set.mem_Icc.mp hxr; obtain ⟨_, _⟩ := Set.mem_Icc.mp hxs
    linarith [abs_sub_le r x s, abs_pos.mpr (sub_ne_zero.mpr hrs), (abs_le.mpr ⟨by linarith, by
      linarith⟩ : |r - x| ≤ η), (abs_le.mpr ⟨by linarith, by linarith⟩ : |x - s| ≤ η)]
private lemma eval_unmod_endpoints_mul_neg {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {wVec : Fin n → ℝ}
    (hw : 0 < cutsetSum wVec) (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠ alpha n l) {η : ℝ}
    (hη : 0 < η) (hdisj : (unmodRoots n m wVec : Set ℝ).PairwiseDisjoint (fun r ↦ Set.Icc (r - η)
      (r + η))) {r : ℝ} (hr : r ∈ unmodRoots n m wVec) : (reducedCharpoly n m wVec 0).eval (r - η)
      * (reducedCharpoly n m wVec 0).eval (r + η) < 0 := by
  have hev (x : ℝ) : (reducedCharpoly n m wVec 0).eval x = (x - r) * ∏ s ∈ (unmodRoots n m
      wVec).erase r, (x - s) := by
    rw [(card_unmodRoots hn hm hw hbeta).2, eval_prod, ← mul_prod_erase _ _ hr]; simp
  have hpos : 0 < ∏ s ∈ (unmodRoots n m wVec).erase r, ((r - η - s) * (r + η - s)) := prod_pos
    fun s hs ↦ by
      obtain ⟨hsr, hsU⟩ := mem_erase.mp hs; have hnot : s ∉ Set.Icc (r - η) (r + η) := fun hmem ↦
        Set.disjoint_left.mp (hdisj hr hsU hsr.symm) hmem ⟨by linarith, by linarith⟩
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot; rcases hnot with h | h <;> nlinarith
  rw [hev (r - η), hev (r + η), sub_sub_cancel_left, add_sub_cancel_left, show (-η * ∏ s ∈
      (unmodRoots n m wVec).erase r, (r - η - s)) * (η * ∏ s ∈ (unmodRoots n m wVec).erase r,
      (r + η - s)) = -(η ^ 2 * ∏ s ∈ (unmodRoots n m wVec).erase r, ((r - η - s) * (r + η - s)))
    by rw [prod_mul_distrib]; ring]; exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hη) hpos)
/-- Local real-root perturbation and isolation theorem near `deltaVec = 0`. -/
theorem exists_pos_forall_local_reducedCharpoly {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    {wVec : Fin n → ℝ} (hw : 0 < cutsetSum wVec) (hbeta : ∀ l ≤ n, betaMinus m (cutsetSum wVec) ≠
      alpha n l) {η : ℝ} (hη : 0 < η) (hdisj : (unmodRoots n m wVec : Set ℝ).PairwiseDisjoint
      (fun r ↦ Set.Icc (r - η) (r + η))) : ∃ ε > 0, ∀ deltaVec : Fin m → ℝ, (∀ j, 0 ≤ deltaVec j)
      → modSum deltaVec < ε → hasRealSpectrum (modifiedLaplacian n m wVec deltaVec) ∧
      (∀ r ∈ unmodRoots n m wVec, ∃! x, x ∈ Set.Ioo (r - η) (r + η) ∧ (reducedCharpoly n m wVec
        deltaVec).IsRoot x) ∧ (∀ z ∈ spectrumComplex (modifiedLaplacian n m wVec deltaVec), z.im =
        0 ∧ (z.re = 1 ∨ (∃ k ≤ (n - 1) / 2, z.re = alpha n (2 * k)) ∨ ∃ r ∈ unmodRoots n m wVec,
        z.re ∈ Set.Ioo (r - η) (r + η))) ∧ (∀ r ∈ unmodRoots n m wVec, 0 < (reducedCharpoly n m wVec
        deltaVec).eval (r - η) * (reducedCharpoly n m wVec 0).eval (r - η) ∧ 0 < (reducedCharpoly n
        m wVec deltaVec).eval (r + η) * (reducedCharpoly n m wVec 0).eval (r + η)) := by
  let U := unmodRoots n m wVec; let P₀ := reducedCharpoly n m wVec 0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((Filter.eventually_all_finset U).mpr
    fun r hr ↦ by have h0 := eval_unmod_endpoints_mul_neg hn hm hw hbeta hη hdisj hr; exact
      (((continuous_eval_reducedCharpoly n m wVec (r - η)).mul continuous_const
        ).continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr (left_ne_zero_of_mul
        h0.ne)))).and (((continuous_eval_reducedCharpoly n m wVec (r + η)).mul
        continuous_const).continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr
        (right_ne_zero_of_mul h0.ne)))) : ∀ᶠ d : Fin m → ℝ in 𝓝 0, ∀ r ∈ U, 0 <
      (reducedCharpoly n m wVec d).eval (r - η) * P₀.eval (r - η) ∧ 0 < (reducedCharpoly n m wVec
      d).eval (r + η) * P₀.eval (r + η))
  refine ⟨ε, hε, fun d hnn hsum ↦ ?_⟩; have hsigns := hball ((dist_pi_lt_iff hε).mpr fun j ↦ by
    rw [Pi.zero_apply, dist_eq, sub_zero, abs_of_nonneg (hnn j)]; exact (single_le_sum (fun i _ ↦
      hnn i) (mem_univ j)).trans_lt hsum)
  set P := reducedCharpoly n m wVec d; let e : Fin (n / 2 + 2) ≃ U := (U.equivFin.trans
    (finCongr (card_unmodRoots hn hm hw hbeta).1)).symm
  obtain ⟨hsplits_P, -, hcomplex_P, hunique_fin, -⟩ := splits_and_unique_roots_of_sign_changes
    (monic_reducedCharpoly hn hm hw d hbeta) (natDegree_reducedCharpoly hn hm hw d hbeta)
    (fun i j hij ↦ (hdisj (e i).2 (e j).2 (fun h ↦ hij (e.injective (Subtype.ext h)))).mono
      Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self) fun i ↦ by
    obtain ⟨sL, sR⟩ := hsigns (e i) (e i).2; have h0 := eval_unmod_endpoints_mul_neg hn hm hw hbeta
      hη hdisj (e i).2; exact exists_isRoot_Ioo_of_mul_eval_neg (by linarith) (by
      by_contra hge; linarith [mul_pos sL sR, mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) h0.le])
  have hsplits_M : hasRealSpectrum (modifiedLaplacian n m wVec d) := by
    rw [hasRealSpectrum_iff_splits, charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn hm hw d
      hbeta, ← C_1, evenCyclePoly_def]
    exact (((Splits.X_sub_C (1 : ℝ)).pow (m - 2)).mul (Splits.prod fun _ _ ↦ Splits.X_sub_C _)).mul
      hsplits_P
  refine ⟨hsplits_M, fun r hr ↦ by simpa [e.apply_symm_apply] using hunique_fin (e.symm ⟨r, hr⟩),
    fun z hz ↦ ?_, hsigns⟩
  have him : z.im = 0 := hsplits_M z hz; have hz_eq : (z.re : ℂ) = z := Complex.ext rfl him.symm
  rw [← hz_eq, ofReal_mem_spectrumComplex_iff, charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn
    hm hw d hbeta, IsRoot.def, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_one,
    mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by omega : m - 2 ≠ 0), sub_eq_zero] at hz
  refine ⟨him, ?_⟩; rcases hz with (h1 | hev) | hP_root; · exact .inl h1
  · exact .inr (.inl ((isRoot_evenCyclePoly_iff n z.re).mp hev))
  · obtain ⟨_, i, hi⟩ := hcomplex_P z (by
      rw [mem_rootSet_of_ne (monic_reducedCharpoly hn hm hw d hbeta).ne_zero, ← hz_eq]
      change aeval (algebraMap ℝ ℂ z.re) P = 0
      rw [aeval_algebraMap_apply_eq_algebraMap_eval, hP_root, map_zero])
    exact .inr (.inr ⟨(e i : ℝ), (e i).2, hi⟩)
/-- Sign-comparison helper locating the unique root `x ∈ (r - η, r + η)` of `P` relative to `r`. -/
theorem unique_root_lt_or_gt_of_eval_mul {P P₀ : ℝ[X]} {r η x : ℝ} (hη : 0 < η)
    (hunique : ∃! y, y ∈ Set.Ioo (r - η) (r + η) ∧ P.IsRoot y) (hx : x ∈ Set.Ioo (r - η) (r + η)
      ∧ P.IsRoot x) (hL : 0 < P.eval (r - η) * P₀.eval (r - η))
    (hR : 0 < P.eval (r + η) * P₀.eval (r + η)) : (P.eval r * P₀.eval (r - η) < 0 → x < r) ∧
      (P.eval r = 0 → x = r) ∧ (P.eval r * P₀.eval (r + η) < 0 → r < x) := by
  refine ⟨fun hnegL ↦ ?_, fun h0 ↦ hunique.unique hx ⟨⟨by linarith, by linarith⟩, h0⟩, fun hnegR
    ↦ ?_⟩
  · obtain ⟨y, hyIoo, hyr⟩ := Ioo_root_of_pos_neg (by linarith : r - η < r) hL hnegL
      (mul_self_pos.mpr (right_ne_zero_of_mul hL.ne')); exact (hunique.unique hx ⟨⟨hyIoo.1, by
      linarith [hyIoo.2]⟩, hyr⟩) ▸ hyIoo.2
  · obtain ⟨y, hyIoo, hyr⟩ := Ioo_root_of_pos_neg (by linarith : r < r + η) (by linarith : 0 <
      P.eval r * (-P₀.eval (r + η))) (by linarith : P.eval (r + η) * (-P₀.eval (r + η)) < 0)
      (by simpa using mul_self_pos.mpr (right_ne_zero_of_mul hR.ne'))
    exact (hunique.unique hx ⟨⟨by linarith [hyIoo.1], hyIoo.2⟩, hyr⟩) ▸ hyIoo.1
end ReducedCharpoly
end Papers.arxiv_2409_01244
