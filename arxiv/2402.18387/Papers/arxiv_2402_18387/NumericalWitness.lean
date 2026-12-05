module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Babu, Christos Masouros,
   Constantinos B. Papadias, Yonina C. Eldar, "Precoding for Multi-Cell ISAC: from Coordinated
   Beamforming to Coordinated Multipoint and Bi-Static Sensing", arXiv:2402.18387 (v1),
   https://arxiv.org/abs/2402.18387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18387.BlockLevelPrecoding
public import Papers.arxiv_2402_18387.FisherInformation
public import Papers.arxiv_2402_18387.SymbolLevelPrecoding
public import Papers.arxiv_2402_18387.SystemModel

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Section VI Intended-Domain Numerical Witness

This module establishes `numericalSetupWitness`: an explicit non-degenerate Section VI
multi-cell ISAC witness (`J = 2` cells, `K = 3` users per cell, `Ntx = 6` transmit antennas,
`Nrx = 6` receive antennas, `L = 10` symbol slots, `Mpsk = 4` (QPSK), CSI ball radius
`δ = 1 / 100`) with strictly positive-definite echo noise covariances `C_{m,cbf}` and
`C_{m,cmp}` that simultaneously witnesses feasibility of `(P1)`, `(P2)`, `(P3)`, `(P3.A)`,
`(P3.B)`, and `(P4)`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2402_18387

private lemma diag_inv_eq {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma conjQuadForm_ite_eq {n : ℕ} (idx₁ idx₂ : Fin n) (c₁ c₂ : ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    conjQuadForm (fun i ↦ if i = idx₁ then c₁ else 0) M
      (fun j ↦ if j = idx₂ then c₂ else 0) = star c₁ * M idx₁ idx₂ * c₂ := by
  rw [conjQuadForm_eq_sum, Finset.sum_eq_single idx₁]
  · rw [Finset.sum_eq_single idx₂] <;> simp +contextual [mul_assoc]
  · intro i _ hi; simp [hi]
  · simp

private lemma blockSelect_sandwich_apply {J Ntx : ℕ} (n₁ n₂ : Fin J)
    (M : Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (i j : Fin (J * Ntx)) :
    (blockSelect J Ntx n₁ * M * (blockSelect J Ntx n₂)ᴴ) i j =
      if i.divNat = n₁ ∧ j.divNat = n₂ then M i j else 0 := by
  simp only [blockSelect_conjTranspose, Matrix.mul_apply, blockSelect_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases hi : i.divNat = n₁ <;> by_cases hj : j.divNat = n₂ <;> simp [hi, hj]
    · intro y _ hy; simp [hy.symm]
    · simp
  · intro x _ hx; simp [hx]
  · simp

private lemma vecTransposeMul_single_left {n : ℕ} (idx : Fin n) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul (EuclideanSpace.single idx c) v = c * v idx := by
  simp [vecTransposeMul_def]

private lemma finProdFinEquiv_divNat_w {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))

private lemma finProdFinEquiv_modNat_w {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).modNat = b :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))

private lemma norm_liftTx_le {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    ‖liftTxImRe x‖ ≤ 2 * ‖x‖ ∧ ‖liftTxReNegIm x‖ ≤ 2 * ‖x‖ := by
  have hle : ∀ u : EuclideanSpace ℝ (Fin (2 * n)),
      (∀ idx : Fin (2 * n), ‖u idx‖ ≤ ‖x idx.modNat‖) → ‖u‖ ≤ 2 * ‖x‖ := by
    intro u hu
    rw [← sq_le_sq₀ (norm_nonneg u) (by positivity), EuclideanSpace.norm_sq_eq]
    calc (∑ idx : Fin (2 * n), ‖u idx‖ ^ 2)
        ≤ ∑ idx : Fin (2 * n), ‖x idx.modNat‖ ^ 2 :=
          Finset.sum_le_sum fun idx _ ↦
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hu idx)
      _ = 2 * ∑ j : Fin n, ‖x j‖ ^ 2 := by
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp only [finProdFinEquiv_modNat_w]
          ring
      _ ≤ 4 * ‖x‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]; nlinarith [sq_nonneg ‖x‖]
      _ = (2 * ‖x‖) ^ 2 := by ring
  refine ⟨hle _ fun idx ↦ ?_, hle _ fun idx ↦ ?_⟩ <;>
    rcases finProdFinEquiv.surjective idx with ⟨⟨a, b⟩, rfl⟩ <;> fin_cases a <;>
    simp [liftTxImRe_apply, liftTxReNegIm_apply, finProdFinEquiv_divNat_w,
      finProdFinEquiv_modNat_w, Complex.abs_im_le_norm, Complex.abs_re_le_norm]

private lemma schurLmi4_slepianDiag_psd {x y : ℝ} (hx : 201 / 4 ≤ x) (hy : 3 / 8 ≤ y)
    (l : Fin 3) : (schurLmi4 (slepianBangsFim (x : ℂ) 0 (y : ℂ)) l 2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [schurLmi4_def, slepianBangsFim_def]
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_one, schurLmi4_def, slepianBangsFim_def]
    fin_cases l <;> simp <;>
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * x - 1 / 2) (sq_nonneg (u (Sum.inl 0))),
        mul_nonneg (by linarith : 0 ≤ 2 * y - 1 / 2) (sq_nonneg (u (Sum.inl 1))),
        mul_nonneg (by linarith : 0 ≤ 2 * y - 1 / 2) (sq_nonneg (u (Sum.inl 2))),
        sq_nonneg (u (Sum.inl 0) / 2 + u (Sum.inr 0)),
        sq_nonneg (u (Sum.inl 1) / 2 + u (Sum.inr 0)),
        sq_nonneg (u (Sum.inl 2) / 2 + u (Sum.inr 0)),
        sq_nonneg (u (Sum.inl 0)), sq_nonneg (u (Sum.inl 1)), sq_nonneg (u (Sum.inl 2))]

private def witnessCsgn (s : Fin 10) : ℂ := if s.1 < 5 then 1 else -1
private noncomputable def witnessPhiSlot (s : Fin 10) : ℝ := if s.1 < 5 then 0 else Real.pi

private noncomputable def witnessChCbf : CbfChannel 2 3 6 where
  h n m k := EuclideanSpace.single ⟨3 * n.1 + k.1, by omega⟩ (if n = m then (2 : ℂ) else 1 / 2)
  sigmaCSq := 1 / 100

private noncomputable def witnessBfCbf : CbfBeamformer 2 3 6 where
  w m k := EuclideanSpace.single ⟨3 * m.1 + k.1, by omega⟩ 1

private noncomputable def witnessChComp : CompChannel 2 3 6 where
  h k := EuclideanSpace.single ⟨k.1, by omega⟩ (2 : ℂ) +
    EuclideanSpace.single ⟨6 + (k.1 + 3) % 6, by omega⟩ 1
  sigmaCSq := 1 / 100

private noncomputable def witnessBfComp : CompBeamformer 2 3 6 where
  w k := EuclideanSpace.single ⟨k.1, by omega⟩ (1 : ℂ) +
    EuclideanSpace.single ⟨6 + (k.1 + 3) % 6, by omega⟩ 1

private noncomputable def witnessAlpha : Fin 2 → Fin 2 → ℂ :=
  fun n m ↦ if n = m then 1 else ((1 / Real.sqrt 3 : ℝ) : ℂ)
private def witnessA : Fin 2 → Fin 6 → ℂ := fun _ i ↦ if i = (0 : Fin 6) then 2 else 0
private def witnessAdot : Fin 2 → Fin 6 → ℂ := fun _ i ↦ if i = (1 : Fin 6) then 1 else 0
private def witnessVSteer : Fin 2 → Fin 2 → Fin 6 → ℂ :=
  fun n _ i ↦ if i = ⟨3 * n.1, by omega⟩ then 1 else 0
private def witnessVdot : Fin 2 → Fin 6 → ℂ :=
  fun m i ↦ if i = ⟨3 * m.1 + 1, by omega⟩ then 1 else 0
private noncomputable def witnessG : Fin 2 → Fin 2 → Matrix (Fin 6) (Fin 6) ℂ :=
  fun n m ↦ targetResponse (witnessAlpha n m) (witnessA m) (witnessVSteer n m)

private noncomputable def witnessXCbf (m : Fin 2) (s : Fin 10) : EuclideanSpace ℂ (Fin 6) :=
  witnessBfCbf.w m 0 + witnessCsgn s • witnessBfCbf.w m 1 + witnessBfCbf.w m 2

private noncomputable def witnessRCbf (m : Fin 2) (s : Fin 10) : Matrix (Fin 6) (Fin 6) ℂ :=
  vecMulVec (witnessXCbf m s).ofLp (star (witnessXCbf m s).ofLp)

private noncomputable def witnessXComp (s : Fin 10) : EuclideanSpace ℂ (Fin (2 * 6)) :=
  ∑ k : Fin 6, (if k.1 % 3 = 1 then witnessCsgn s else 1) • witnessBfComp.w k

private noncomputable def witnessRComp (s : Fin 10) : Matrix (Fin (2 * 6)) (Fin (2 * 6)) ℂ :=
  vecMulVec (witnessXComp s).ofLp (star (witnessXComp s).ofLp)

private lemma witnessCsgn_sq (s : Fin 10) : witnessCsgn s * witnessCsgn s = 1 := by
  by_cases hs : s.1 < 5 <;> simp [witnessCsgn, hs]

private lemma star_witnessCsgn (s : Fin 10) : star (witnessCsgn s) = witnessCsgn s := by
  by_cases hs : s.1 < 5 <;> simp [witnessCsgn, hs]

private lemma witnessCsgn_sum : (∑ s : Fin 10, witnessCsgn s) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, witnessCsgn]
  norm_num

private lemma phaseRotateVec_witnessSlot {n : ℕ} (s : Fin 10) (h : EuclideanSpace ℂ (Fin n)) :
    phaseRotateVec (-witnessPhiSlot s) h = witnessCsgn s • h := by
  by_cases hs : s.1 < 5
  · simp [phaseRotateVec_def, witnessPhiSlot, witnessCsgn, hs]
  · have hexp : Complex.I * ((-Real.pi : ℝ) : ℂ) = -(Real.pi * Complex.I) := by push_cast; ring
    rw [witnessPhiSlot, witnessCsgn, ite_eq_right hs, ite_eq_right hs, phaseRotateVec_def, hexp,
      Complex.exp_neg_pi_mul_I]

private lemma witnessCbf_schur (W : Fin 2 → Matrix (Fin 6) (Fin 6) ℂ)
    (hW0 : ∀ m : Fin 2, W m ⟨3 * m.1, by omega⟩ ⟨3 * m.1, by omega⟩ = 1)
    (hW1 : ∀ m : Fin 2, W m ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1 + 1, by omega⟩ = 1)
    (hW10 : ∀ m : Fin 2, W m ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1, by omega⟩ = 0)
    (m : Fin 2) (l : Fin 3) :
    (schurLmi4 (cbfFimOfCov 10 (cbfNoiseCov 10 (1 / 10) witnessG W m)⁻¹
      (witnessAlpha m m) (witnessA m) (witnessAdot m) (witnessVSteer m m) (witnessVdot m) (W m))
      l 2).PosSemidef := by
  let dCbf : Fin 6 → ℂ := fun i ↦ if i = (0 : Fin 6) then (403 / 30 : ℂ) else 1 / 10
  have hcov : cbfNoiseCov 10 (1 / 10) witnessG W m = Matrix.diagonal dCbf := by
    ext i j
    have hGW : ∀ n ∈ Finset.univ.erase m, (witnessG n m * W n * (witnessG n m)ᴴ) i j =
        if i = (0 : Fin 6) ∧ j = (0 : Fin 6) then (4 / 3 : ℂ) else 0 := fun n hn ↦ by
      have hnm : n ≠ m := (Finset.mem_erase.mp hn).1
      have hα : witnessAlpha n m = ((1 / Real.sqrt 3 : ℝ) : ℂ) := ite_eq_right hnm
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, witnessG, targetResponse_apply,
        hα, witnessA, witnessVSteer]
      have hs : ∀ x : Fin 6,
          (∑ y : Fin 6, ((1 / Real.sqrt 3 : ℝ) : ℂ) * (if i = (0 : Fin 6) then 2 else 0) *
            (if y = ⟨3 * n.1, by omega⟩ then 1 else 0) * W n y x) =
            ((1 / Real.sqrt 3 : ℝ) : ℂ) * (if i = (0 : Fin 6) then 2 else 0) *
              W n ⟨3 * n.1, by omega⟩ x := fun x ↦ by
        rw [Finset.sum_eq_single ⟨3 * n.1, by omega⟩]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      simp_rw [hs]
      rw [Finset.sum_eq_single ⟨3 * n.1, by omega⟩]
      · by_cases hi : i = (0 : Fin 6) <;> by_cases hj : j = (0 : Fin 6)
        · simp only [hi, hj, ↓reduceIte, hW0 n, mul_one]
          have h3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
            rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
            norm_num
          have hstar : star (((1 / Real.sqrt 3 : ℝ) : ℂ) * 2) =
              ((1 / Real.sqrt 3 : ℝ) : ℂ) * 2 := by simp [Complex.conj_ofReal]
          rw [hstar]
          calc ((1 / Real.sqrt 3 : ℝ) : ℂ) * 2 * (((1 / Real.sqrt 3 : ℝ) : ℂ) * 2)
              = 4 * (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) := by ring
            _ = 4 / 3 := by rw [h3]; norm_num
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      · intro x _ hx; simp [hx]
      · simp
    have herase : (∑ n ∈ Finset.univ.erase m, (witnessG n m * W n * (witnessG n m)ᴴ) i j) =
        if i = (0 : Fin 6) ∧ j = (0 : Fin 6) then (4 / 3 : ℂ) else 0 := by
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · have h01 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
        rw [h01, Finset.sum_singleton, hGW 1 (by decide)]
      · have h10 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
        rw [h10, Finset.sum_singleton, hGW 0 (by decide)]
    simp only [cbfNoiseCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, herase, Matrix.diagonal_apply, Matrix.one_apply, dCbf]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = (0 : Fin 6)
      · subst hi
        have h1 : (if (0 : Fin 6) = 0 ∧ (0 : Fin 6) = 0 then (4 / 3 : ℂ) else 0) = 4 / 3 :=
          ite_eq_left ⟨rfl, rfl⟩
        have h2 : (if (0 : Fin 6) = 0 then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
        have h3 : (if (0 : Fin 6) = 0 then (if (0 : Fin 6) = 0 then (403 / 30 : ℂ) else 1 / 10)
            else 0) = 403 / 30 := by
          rw [ite_eq_left rfl, ite_eq_left rfl]
        rw [h1, h2, h3]
        apply Complex.ext
        · simp; norm_num
        · simp
      · have h1 : (if i = 0 ∧ i = 0 then (4 / 3 : ℂ) else 0) = 0 :=
          ite_eq_right fun h ↦ absurd h.1 hi
        have h2 : (if i = i then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
        have h3 : (if i = i then (if i = 0 then (403 / 30 : ℂ) else (1 / 10 : ℂ)) else 0) =
            1 / 10 := by
          rw [ite_eq_left rfl, ite_eq_right fun h ↦ absurd h hi]
        rw [h1, h2, h3]; norm_num
    · by_cases hi : i = (0 : Fin 6)
      · subst hi; simp [hij, Ne.symm hij]
      · simp [hij, hi]
  have hinv : (cbfNoiseCov 10 (1 / 10) witnessG W m)⁻¹ =
      Matrix.diagonal (fun i : Fin 6 ↦ if i = (0 : Fin 6) then (30 / 403 : ℂ) else 10) := by
    rw [hcov, diag_inv_eq dCbf fun i ↦ by by_cases hi : i = (0 : Fin 6) <;> simp [dCbf, hi]]
    congr 1; ext i; by_cases hi : i = (0 : Fin 6) <;> simp [dCbf, hi]
  have hF : cbfFimOfCov 10 (cbfNoiseCov 10 (1 / 10) witnessG W m)⁻¹
      (witnessAlpha m m) (witnessA m) (witnessAdot m) (witnessVSteer m m) (witnessVdot m) (W m) =
      slepianBangsFim ((41500 / 403 : ℝ) : ℂ) 0 ((1200 / 403 : ℝ) : ℂ) := by
    have hα : witnessAlpha m m = 1 := ite_eq_left rfl
    have hA : witnessA m = fun i : Fin 6 ↦ if i = (0 : Fin 6) then 2 else 0 := rfl
    have hAd : witnessAdot m = fun i : Fin 6 ↦ if i = (1 : Fin 6) then 1 else 0 := rfl
    have hV : witnessVSteer m m = fun i : Fin 6 ↦ if i = ⟨3 * m.1, by omega⟩ then 1 else 0 := rfl
    have hVd : witnessVdot m = fun i : Fin 6 ↦ if i = ⟨3 * m.1 + 1, by omega⟩ then 1 else 0 := rfl
    rw [cbfFimOfCov_def, hinv, hα, hA, hAd, hV, hVd]
    dsimp only
    simp only [conjQuadForm_ite_eq, entryConj_apply, Matrix.diagonal_apply, hW0 m, hW1 m, hW10 m]
    congr 1 <;> simp <;> norm_num
  rw [hF]
  exact schurLmi4_slepianDiag_psd (by norm_num) (by norm_num) l

private lemma witnessComp_schur (W : Matrix (Fin 12) (Fin 12) ℂ)
    (hWc : ∀ n₁ n₂ : Fin 2, W ⟨9 * n₁.1, by omega⟩ ⟨9 * n₂.1, by omega⟩ = 1)
    (hWd : ∀ m : Fin 2, W ⟨9 * m.1 + 1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 1)
    (hW10 : ∀ m n : Fin 2, W ⟨9 * m.1 + 1, by omega⟩ ⟨9 * n.1, by omega⟩ = 0)
    (hW01 : ∀ m n : Fin 2, W ⟨9 * n.1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 0)
    (m : Fin 2) (l : Fin 3) :
    (schurLmi4 (compFimOfCov 10 m (compNoiseCov 6 (1 / 10))⁻¹
      (fun n ↦ witnessAlpha n m) (witnessA m) (witnessAdot m)
      (fun n ↦ witnessVSteer n m) (witnessVdot m) W) l 2).PosSemidef := by
  have hinv : (compNoiseCov 6 (1 / 10))⁻¹ = Matrix.diagonal (fun _ : Fin 6 ↦ (10 : ℂ)) := by
    have hcov : compNoiseCov 6 (1 / 10) = Matrix.diagonal (fun _ : Fin 6 ↦ (1 / 10 : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [compNoiseCov_def, hij]
    rw [hcov, diag_inv_eq _ fun _ ↦ by norm_num]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hvp : ∀ n : Fin 2, zeroPadVec 2 6 n (witnessVSteer n m) =
      fun idx : Fin (2 * 6) ↦ if idx = ⟨9 * n.1, by omega⟩ then 1 else 0 := fun n ↦ by
    ext idx; rw [zeroPadVec_def]
    have hiff : (idx.divNat = n ∧ idx.modNat = ⟨3 * n.1, by omega⟩) ↔
        idx = ⟨9 * n.1, by omega⟩ := by
      fin_cases idx <;> fin_cases n <;> decide
    by_cases h : idx = ⟨9 * n.1, by omega⟩
    · subst h; obtain ⟨h1, h2⟩ := hiff.mpr rfl
      simp [h1, h2, witnessVSteer]
    · have h12 : ¬(idx.divNat = n ∧ idx.modNat = ⟨3 * n.1, by omega⟩) := mt hiff.mp h
      by_cases h1 : idx.divNat = n
      · have h2 : idx.modNat ≠ ⟨3 * n.1, by omega⟩ := fun hm ↦ h12 ⟨h1, hm⟩
        simp [h, h1, h2, witnessVSteer]
      · simp [h, h1]
  have hvpdot : zeroPadVec 2 6 m (witnessVdot m) =
      fun idx : Fin (2 * 6) ↦ if idx = ⟨9 * m.1 + 1, by omega⟩ then 1 else 0 := by
    ext idx; rw [zeroPadVec_def]
    have hiff : (idx.divNat = m ∧ idx.modNat = ⟨3 * m.1 + 1, by omega⟩) ↔
        idx = ⟨9 * m.1 + 1, by omega⟩ := by fin_cases idx <;> fin_cases m <;> decide
    by_cases h : idx = ⟨9 * m.1 + 1, by omega⟩
    · subst h; obtain ⟨h1, h2⟩ := hiff.mpr rfl
      simp [h1, h2, witnessVdot]
    · have h12 : ¬(idx.divNat = m ∧ idx.modNat = ⟨3 * m.1 + 1, by omega⟩) := mt hiff.mp h
      by_cases h1 : idx.divNat = m
      · have h2 : idx.modNat ≠ ⟨3 * m.1 + 1, by omega⟩ := fun hm ↦ h12 ⟨h1, hm⟩
        simp [h, h1, h2, witnessVdot]
      · simp [h, h1]
  have hDs : ∀ n₁ n₂ : Fin 2,
      (blockSelect 2 6 n₁ * entryConj W * (blockSelect 2 6 n₂)ᴴ)
        ⟨9 * n₁.1, by omega⟩ ⟨9 * n₂.1, by omega⟩ = 1 := fun n₁ n₂ ↦ by
    rw [blockSelect_sandwich_apply]
    have hd1 : (⟨9 * n₁.1, by omega⟩ : Fin (2 * 6)).divNat = n₁ := by
      ext; simp [Fin.divNat]; omega
    have hd2 : (⟨9 * n₂.1, by omega⟩ : Fin (2 * 6)).divNat = n₂ := by
      ext; simp [Fin.divNat]; omega
    simp [hd1, hd2, entryConj_apply, hWc n₁ n₂]
  have hDd : (blockSelect 2 6 m * entryConj W * (blockSelect 2 6 m)ᴴ)
      ⟨9 * m.1 + 1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 1 := by
    rw [blockSelect_sandwich_apply]
    have hd : (⟨9 * m.1 + 1, by omega⟩ : Fin (2 * 6)).divNat = m := by
      ext; simp [Fin.divNat]; omega
    simp [hd, entryConj_apply, hWd m]
  have hD10 : ∀ n : Fin 2,
      (blockSelect 2 6 m * entryConj W * (blockSelect 2 6 n)ᴴ)
        ⟨9 * m.1 + 1, by omega⟩ ⟨9 * n.1, by omega⟩ = 0 := fun n ↦ by
    rw [blockSelect_sandwich_apply]
    have hd1 : (⟨9 * m.1 + 1, by omega⟩ : Fin (2 * 6)).divNat = m := by
      ext; simp [Fin.divNat]; omega
    have hd2 : (⟨9 * n.1, by omega⟩ : Fin (2 * 6)).divNat = n := by
      ext; simp [Fin.divNat]; omega
    simp [hd1, hd2, entryConj_apply, hW10 m n]
  have hD01 : ∀ n : Fin 2,
      (blockSelect 2 6 n * entryConj W * (blockSelect 2 6 m)ᴴ)
        ⟨9 * n.1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 0 := fun n ↦ by
    rw [blockSelect_sandwich_apply]
    have hd1 : (⟨9 * n.1, by omega⟩ : Fin (2 * 6)).divNat = n := by
      ext; simp [Fin.divNat]; omega
    have hd2 : (⟨9 * m.1 + 1, by omega⟩ : Fin (2 * 6)).divNat = m := by
      ext; simp [Fin.divNat]; omega
    simp [hd1, hd2, entryConj_apply, hW01 m n]
  have hAA : conjQuadForm (witnessA m) (compNoiseCov 6 (1 / 10))⁻¹ (witnessA m) = 40 := by
    rw [hinv, conjQuadForm_eq_sum]
    simp [witnessA, Fin.sum_univ_six, map_ofNat]; norm_num
  have hAdotA : conjQuadForm (witnessAdot m) (compNoiseCov 6 (1 / 10))⁻¹ (witnessA m) = 0 := by
    rw [hinv, conjQuadForm_eq_sum]
    simp [witnessAdot, witnessA]
  have hAAdot : conjQuadForm (witnessA m) (compNoiseCov 6 (1 / 10))⁻¹ (witnessAdot m) = 0 := by
    rw [hinv]
    change conjQuadForm (fun i : Fin 6 ↦ if i = 0 then 2 else 0) _
      (fun j : Fin 6 ↦ if j = 1 then 1 else 0) = 0
    rw [conjQuadForm_ite_eq]; simp
  have hAdotAdot :
      conjQuadForm (witnessAdot m) (compNoiseCov 6 (1 / 10))⁻¹ (witnessAdot m) = 10 := by
    rw [hinv, conjQuadForm_eq_sum]
    simp [witnessAdot]
  have hαm : witnessAlpha m m = 1 := ite_eq_left rfl
  have hsumα : (∑ n ∈ Finset.univ.erase m, witnessAlpha n m) = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have h01 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      rw [h01, Finset.sum_singleton]; exact ite_eq_right (by decide)
    · have h10 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      rw [h10, Finset.sum_singleton]; exact ite_eq_right (by decide)
  have hsumα_star :
      (∑ n ∈ Finset.univ.erase m, star (witnessAlpha n m)) = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [← star_sum, hsumα]; simp
  have hsumα_dbl : (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
      star (witnessAlpha n m) * witnessAlpha n' m) = (1 / 3 : ℂ) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsumα_star, hsumα]
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hF : compFimOfCov 10 m (compNoiseCov 6 (1 / 10))⁻¹
      (fun n ↦ witnessAlpha n m) (witnessA m) (witnessAdot m)
      (fun n ↦ witnessVSteer n m) (witnessVdot m) W =
      slepianBangsFim ((1600 / 3 + 200 / Real.sqrt 3 : ℝ) : ℂ) 0 ((400 : ℝ) : ℂ) := by
    rw [compFimOfCov_def]
    dsimp only
    simp only [hAA, hAdotA, hAAdot, hAdotAdot, hvp, hvpdot, conjQuadForm_ite_eq,
      hDs, hDd, hD10, hD01, hαm, Complex.normSq_one, Complex.ofReal_one, star_one, mul_one,
      mul_zero, zero_mul, add_zero]
    rw [hsumα, hsumα_star, hsumα_dbl]
    congr 1
    · push_cast; ring
    · norm_num
  rw [hF]
  exact schurLmi4_slepianDiag_psd
    (by linarith [show (0 : ℝ) ≤ 200 / Real.sqrt 3 by positivity]) (by norm_num) l

private lemma witnessComp_user_trace (m : Fin 2) (k : Fin (2 * 3)) :
    (blockSelect 2 6 m * compUserCov witnessBfComp k * (blockSelect 2 6 m)ᴴ).trace = 1 := by
  rw [Matrix.trace]
  have hdiv : ∀ y : Fin (2 * 6), y.divNat = if y.1 < 6 then 0 else 1 := by decide
  have hdiag : ∀ x : Fin (2 * 6),
      (blockSelect 2 6 m * compUserCov witnessBfComp k * (blockSelect 2 6 m)ᴴ).diag x =
        if (m = 0 ∧ x.1 = k.1) ∨ (m = 1 ∧ x.1 = 6 + (k.1 + 3) % 6) then 1 else 0 := fun x ↦ by
    rw [Matrix.diag_apply, blockSelect_sandwich_apply, compUserCov_def, vecMulVec_apply]
    fin_cases m <;> fin_cases k <;> fin_cases x <;> dsimp <;> simp [witnessBfComp, hdiv]
  have hcast : ∀ x : Fin (2 * 6),
      (if (m = 0 ∧ x.1 = k.1) ∨ (m = 1 ∧ x.1 = 6 + (k.1 + 3) % 6) then (1 : ℂ) else 0) =
        ((if (m = 0 ∧ x.1 = k.1) ∨ (m = 1 ∧ x.1 = 6 + (k.1 + 3) % 6) then 1 else 0 : ℕ) : ℂ) :=
    fun x ↦ by split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
  simp_rw [hdiag, hcast]
  rw [← Nat.cast_sum]
  have h1 : (∑ x : Fin (2 * 6),
      if (m = 0 ∧ x.1 = k.1) ∨ (m = 1 ∧ x.1 = 6 + (k.1 + 3) % 6) then 1 else 0) = 1 := by
    fin_cases m <;> fin_cases k <;> decide
  rw [h1]; norm_num

private lemma witnessComp_inner (k l : Fin 6) :
    vecTransposeMul (witnessChComp.h k) (witnessBfComp.w l) = if k = l then 3 else 0 := by
  simp only [witnessChComp, witnessBfComp, vecTransposeMul_add_left, vecTransposeMul_add_right,
    vecTransposeMul_single_left]
  by_cases hkl : k = l
  · subst hkl
    have hne1 : (⟨6 + (k.1 + 3) % 6, by omega⟩ : Fin 12) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
      have := Fin.mk.inj h; omega
    simp [hne1, hne1.symm]; norm_num
  · have hne1 : (⟨k.1, by omega⟩ : Fin 12) ≠ ⟨l.1, by omega⟩ := fun h ↦
      hkl (Fin.ext (Fin.mk.inj h))
    have hne2 : (⟨6 + (k.1 + 3) % 6, by omega⟩ : Fin 12) ≠ ⟨l.1, by omega⟩ := fun h ↦ by
      have := Fin.mk.inj h; omega
    have hne3 : (⟨k.1, by omega⟩ : Fin 12) ≠ ⟨6 + (l.1 + 3) % 6, by omega⟩ := fun h ↦ by
      have := Fin.mk.inj h; omega
    have hne4 : (⟨6 + (k.1 + 3) % 6, by omega⟩ : Fin 12) ≠
        ⟨6 + (l.1 + 3) % 6, by omega⟩ := fun h ↦ by
      have := Fin.mk.inj h; exact hkl (Fin.ext (by omega))
    simp [hkl, hne1, hne2, hne3, hne4]

private lemma witness_vecTransposeMul_sum_right {ι n : ℕ} (u : EuclideanSpace ℂ (Fin n))
    (f : Fin ι → EuclideanSpace ℂ (Fin n)) :
    vecTransposeMul u (∑ j : Fin ι, f j) = ∑ j : Fin ι, vecTransposeMul u (f j) := by
  have h : ∀ s : Finset (Fin ι),
      vecTransposeMul u (∑ j ∈ s, f j) = ∑ j ∈ s, vecTransposeMul u (f j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [vecTransposeMul_def]
    | insert a s ha ih => simp [Finset.sum_insert ha, vecTransposeMul_add_right, ih]
  exact h Finset.univ

private lemma witnessRComp_apply (s : Fin 10) (i j : Fin (2 * 6)) :
    witnessRComp s i j =
      (if i.modNat.1 % 3 = 1 then witnessCsgn s else 1) *
      (if j.modNat.1 % 3 = 1 then witnessCsgn s else 1) := by
  have hx : ∀ u : Fin (2 * 6),
      witnessXComp s u = if u.modNat.1 % 3 = 1 then witnessCsgn s else 1 := fun u ↦ by
    rw [witnessXComp, Fin.sum_univ_six]
    fin_cases u <;> simp [witnessBfComp]
  simp only [witnessRComp, vecMulVec_apply, Pi.star_apply, hx]
  split_ifs <;> simp [star_witnessCsgn]

private lemma witnessRComp_block_trace (m : Fin 2) (s : Fin 10) :
    (blockSelect 2 6 m * witnessRComp s * blockSelect 2 6 m).trace = 6 := by
  nth_rw 2 [← blockSelect_conjTranspose 2 6 m]
  rw [Matrix.trace]
  have hdiag : ∀ x : Fin (2 * 6),
      (blockSelect 2 6 m * witnessRComp s * (blockSelect 2 6 m)ᴴ).diag x =
        if x.divNat = m then 1 else 0 := fun x ↦ by
    rw [Matrix.diag_apply, blockSelect_sandwich_apply, witnessRComp_apply]
    have hm : x.modNat.1 % 3 = x.1 % 3 := by simp [Fin.modNat]
    by_cases hdiv : x.divNat = m
    · simp only [hdiv, and_self, ↓reduceIte, hm]
      by_cases hmod : x.1 % 3 = 1 <;> simp [hmod, witnessCsgn_sq s]
    · simp [hdiv]
  have hcast : ∀ x : Fin (2 * 6),
      (if x.divNat = m then (1 : ℂ) else 0) = ((if x.divNat = m then 1 else 0 : ℕ) : ℂ) :=
    fun x ↦ by split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
  simp_rw [hdiag, hcast]
  rw [← Nat.cast_sum]
  have h6 : (∑ x : Fin (2 * 6), if x.divNat = m then 1 else 0) = 6 := by
    fin_cases m <;> decide
  rw [h6]; norm_num

private lemma norm_witnessXCbf_le (m : Fin 2) (s : Fin 10) : ‖witnessXCbf m s‖ ≤ 3 := by
  have h1 : ‖witnessBfCbf.w m 0‖ ≤ 1 := by simp [witnessBfCbf]
  have h2 : ‖witnessCsgn s • witnessBfCbf.w m 1‖ ≤ 1 := by
    have hc1 : ‖witnessCsgn s‖ = 1 := by by_cases hs : s.1 < 5 <;> simp [witnessCsgn, hs]
    simp [witnessBfCbf, norm_smul, hc1]
  have h3 : ‖witnessBfCbf.w m 2‖ ≤ 1 := by simp [witnessBfCbf]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by norm_num))

/-- Intended-domain Section VI numerical witness (`J = 2` cells, `K = 3` users per cell,
`Ntx = 6` transmit antennas, `Nrx = 6` receive antennas, `L = 10` symbol slots, `Mpsk = 4`
(QPSK), and CSI uncertainty radius `δ = 1 / 100`): exhibits explicit non-degenerate channels,
beamformers, sensing steering vectors, and precoding covariances with strictly positive-definite
echo noise covariances `C_{m,cbf}` and `C_{m,cmp}` that are simultaneously feasible for
`(P1)`, `(P2)`, `(P3)`, `(P3.A)`, `(P3.B)`, and `(P4)`. -/
theorem numericalSetupWitness :
    ∃ (chCbf : CbfChannel 2 3 6) (bfCbf : CbfBeamformer 2 3 6)
      (chComp : CompChannel 2 3 6) (bfComp : CompBeamformer 2 3 6)
      (G : Fin 2 → Fin 2 → Matrix (Fin 6) (Fin 6) ℂ) (α : Fin 2 → Fin 2 → ℂ)
      (a adot : Fin 2 → Fin 6 → ℂ) (vSteer : Fin 2 → Fin 2 → Fin 6 → ℂ)
      (vdot : Fin 2 → Fin 6 → ℂ) (φCbf : Fin 2 → Fin 3 → Fin 10 → ℝ)
      (φComp : Fin (2 * 3) → Fin 10 → ℝ) (xCbf : Fin 2 → Fin 10 → EuclideanSpace ℂ (Fin 6))
      (RCbf : Fin 2 → Fin 10 → Matrix (Fin 6) (Fin 6) ℂ)
      (xComp : Fin 10 → EuclideanSpace ℂ (Fin (2 * 6)))
      (RComp : Fin 10 → Matrix (Fin (2 * 6)) (Fin (2 * 6)) ℂ) (t : Fin 2 → Fin 3 → ℝ),
      0 < chCbf.sigmaCSq ∧ 0 < chComp.sigmaCSq ∧
      (∀ m : Fin 2, (cbfNoiseCov 10 (1 / 10) G (fun j ↦ cbfTxCov bfCbf j) m).PosDef) ∧
      (∀ m : Fin 2, (cbfNoiseCov 10 (1 / 10) G (fun j ↦ slpSampleCov (RCbf j)) m).PosDef) ∧
      (compNoiseCov 6 (1 / 10)).PosDef ∧
      CbfP1Feasible 2 3 6 6 10 chCbf (1 / 10) α a adot vSteer (fun _ ↦ vdot)
        (1 / 100) 1 12 bfCbf t 1 ∧
      CompP2Feasible 2 3 6 6 10 chComp (1 / 10) α a adot vSteer vdot
        (1 / 100) 12 bfComp t 2 1 ∧
      CbfP3Feasible 2 3 6 6 10 4 chCbf φCbf (1 / 10) G (fun _ ↦ 1) a adot vSteer vdot
        (1 / 100) 1 12 xCbf RCbf t 1 ∧
      (∀ m : Fin 2, CbfP3ASdrFeasible 2 3 6 6 10 4 m chCbf φCbf (1 / 10) G (fun _ ↦ 1)
        a adot vSteer vdot (fun j ↦ slpSampleCov (RCbf j)) (1 / 100) 1 1 12
        (xCbf m) (RCbf m) (t m) 1) ∧
      (∀ m : Fin 2, CbfP3ARankOneFeasible 2 3 6 6 10 4 m chCbf φCbf (1 / 10) G (fun _ ↦ 1)
        a adot vSteer vdot (fun j ↦ slpSampleCov (RCbf j)) (1 / 100) 1 1 12
        (xCbf m) (t m) 1) ∧
      (∀ m : Fin 2, CbfP3BSdrFeasible 2 3 6 6 10 4 m chCbf φCbf (1 / 10) G (fun _ ↦ 1)
        a adot vSteer vdot (fun j ↦ slpSampleCov (RCbf j)) (t m) 1 (1 / 100) 1 12
        (xCbf m) (RCbf m) 1 1) ∧
      CompP4SdrFeasible 2 3 6 6 10 4 chComp φComp (1 / 10) α a adot vSteer vdot
        (1 / 100) 12 xComp RComp t 2 1 ∧
      CompP4RankOneFeasible 2 3 6 6 10 4 chComp φComp (1 / 10) α a adot vSteer vdot
        (1 / 100) 12 xComp t 2 1 := by
  let φCbf : Fin 2 → Fin 3 → Fin 10 → ℝ := fun _ k s ↦ if k = 1 then witnessPhiSlot s else 0
  let φComp : Fin (2 * 3) → Fin 10 → ℝ := fun k s ↦ if k.1 % 3 = 1 then witnessPhiSlot s else 0
  let t : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 2
  have hRCbf_cov : ∀ m : Fin 2,
      slpSampleCov (witnessRCbf m) ⟨3 * m.1, by omega⟩ ⟨3 * m.1, by omega⟩ = 1 ∧
      slpSampleCov (witnessRCbf m) ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1 + 1, by omega⟩ = 1 ∧
      slpSampleCov (witnessRCbf m) ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1, by omega⟩ = 0 := fun m ↦ by
    have hs0 : ∀ s : Fin 10, witnessRCbf m s ⟨3 * m.1, by omega⟩ ⟨3 * m.1, by omega⟩ = 1 :=
      fun s ↦ by
        fin_cases m <;>
          simp [witnessRCbf, witnessXCbf, witnessBfCbf, vecMulVec_apply]
    have hs1 : ∀ s : Fin 10,
        witnessRCbf m s ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1 + 1, by omega⟩ = 1 := fun s ↦ by
      fin_cases m <;> simp [witnessRCbf, witnessXCbf, witnessBfCbf, vecMulVec_apply,
        star_witnessCsgn, witnessCsgn_sq s]
    have hs10 : ∀ s : Fin 10,
        witnessRCbf m s ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1, by omega⟩ = witnessCsgn s := fun s ↦ by
      fin_cases m <;>
        simp [witnessRCbf, witnessXCbf, witnessBfCbf, vecMulVec_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp only [slpSampleCov_def, Matrix.smul_apply, Matrix.sum_apply, hs0, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, smul_eq_mul]; norm_num
    · simp only [slpSampleCov_def, Matrix.smul_apply, Matrix.sum_apply, hs1, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, smul_eq_mul]; norm_num
    · simp only [slpSampleCov_def, Matrix.smul_apply, Matrix.sum_apply, hs10, witnessCsgn_sum,
        smul_zero]
  have hcbf_blp_cov : ∀ m : Fin 2,
      cbfTxCov witnessBfCbf m ⟨3 * m.1, by omega⟩ ⟨3 * m.1, by omega⟩ = 1 ∧
      cbfTxCov witnessBfCbf m ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1 + 1, by omega⟩ = 1 ∧
      cbfTxCov witnessBfCbf m ⟨3 * m.1 + 1, by omega⟩ ⟨3 * m.1, by omega⟩ = 0 := fun m ↦ by
    fin_cases m <;> simp [cbfTxCov_def, cbfUserCov_def, witnessBfCbf, Fin.sum_univ_three,
      vecMulVec_apply]
  have hP1 : CbfP1Feasible 2 3 6 6 10 witnessChCbf (1 / 10) witnessAlpha witnessA witnessAdot
      witnessVSteer (fun _ ↦ witnessVdot) (1 / 100) 1 12 witnessBfCbf t 1 := by
    refine ⟨fun m l ↦ ?_, fun m n ↦ ?_, fun m k e he ↦ ?_, fun m ↦ ?_⟩
    · rw [cbfCellFim_def]
      exact witnessCbf_schur _ (fun m ↦ (hcbf_blp_cov m).1) (fun m ↦ (hcbf_blp_cov m).2.1)
        (fun m ↦ (hcbf_blp_cov m).2.2) m l
    · have hv : witnessVSteer m n =
          fun i : Fin 6 ↦ if i = ⟨3 * m.1, by omega⟩ then (1 : ℂ) else 0 := rfl
      have hstarv : star (witnessVSteer m n) =
          fun i : Fin 6 ↦ if i = ⟨3 * m.1, by omega⟩ then (1 : ℂ) else 0 := by
        ext i; simp [witnessVSteer]
      rw [cbfInterCellLeakage_def, hstarv, hv]
      simp only [dotProduct, Matrix.mulVec, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
        (hcbf_blp_cov m).1, Complex.one_re, le_refl]
    · rw [cbfSinr_def]
      have he' : ‖e‖ ≤ 1 / 100 :=
        (mem_csiBall_iff_norm_le (by norm_num)).mp ((cbfCsiBall_def 6 _).symm ▸ he)
      have hec : ∀ idx : Fin 6, ‖e idx‖ ≤ 1 / 100 := fun idx ↦ (PiLp.norm_apply_le e idx).trans he'
      have hvw : ∀ n' l', vecTransposeMul (witnessChCbf.h n' m k + e) (witnessBfCbf.w n' l') =
          (if n' = m ∧ l' = k then (2 : ℂ) else if n' ≠ m ∧ l' = k then 1 / 2 else 0) +
            e ⟨3 * n'.1 + l'.1, by omega⟩ := fun n' l' ↦ by
        rw [vecTransposeMul_add_left]
        fin_cases n' <;> fin_cases m <;> fin_cases l' <;> fin_cases k <;>
          simp [witnessChCbf, witnessBfCbf, vecTransposeMul_def]
      have hsig : (199 / 100 : ℝ) ^ 2 ≤
          ‖vecTransposeMul (witnessChCbf.h m m k + e) (witnessBfCbf.w m k)‖ ^ 2 := by
        rw [hvw m k]; simp only [true_and, ↓reduceIte]
        have htri := norm_sub_norm_le (2 : ℂ) (-e ⟨3 * m.1 + k.1, by omega⟩)
        rw [sub_neg_eq_add, norm_neg, show (‖(2 : ℂ)‖ : ℝ) = 2 by norm_num] at htri
        exact pow_le_pow_left₀ (by norm_num) (by linarith [hec ⟨3 * m.1 + k.1, by omega⟩]) 2
      have hintra : cbfIntraInterf witnessChCbf witnessBfCbf m k e ≤ 3 * (1 / 100 : ℝ) ^ 2 := by
        rw [cbfIntraInterf_def]
        have hle : ∀ l ∈ Finset.univ.erase k,
            ‖vecTransposeMul (witnessChCbf.h m m k + e) (witnessBfCbf.w m l)‖ ^ 2 ≤
              (1 / 100 : ℝ) ^ 2 := fun l hl ↦ by
          rw [hvw m l]
          simp only [(Finset.mem_erase.mp hl).1, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
            zero_add]
          exact pow_le_pow_left₀ (norm_nonneg _) (hec ⟨3 * m.1 + l.1, by omega⟩) 2
        exact (Finset.sum_le_sum hle).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.univ.erase k).card : ℝ) ≤ 3 := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          nlinarith)
      have hinter : cbfInterInterf witnessChCbf witnessBfCbf m k e ≤ 6 * (51 / 100 : ℝ) ^ 2 := by
        rw [cbfInterInterf_def]
        have hle : ∀ n ∈ Finset.univ.erase m,
            cbfInterInterfFrom witnessChCbf witnessBfCbf n m k e ≤
              3 * (51 / 100 : ℝ) ^ 2 := fun n hn ↦ by
          rw [cbfInterInterfFrom_def]
          have hnm : n ≠ m := (Finset.mem_erase.mp hn).1
          have hl : ∀ l : Fin 3,
              ‖vecTransposeMul (witnessChCbf.h n m k + e) (witnessBfCbf.w n l)‖ ^ 2 ≤
                (51 / 100 : ℝ) ^ 2 := fun l ↦ by
            rw [hvw n l]
            have hn1 : ‖(if n = m ∧ l = k then (2 : ℂ) else if n ≠ m ∧ l = k then 1 / 2 else 0) +
                e ⟨3 * n.1 + l.1, by omega⟩‖ ≤ 51 / 100 := by
              refine (norm_add_le _ _).trans ?_
              by_cases hlk : l = k
              · subst hlk; simp [hnm]; norm_num; linarith [hec ⟨3 * n.1 + l.1, by omega⟩]
              · simp [hnm, hlk]; linarith [hec ⟨3 * n.1 + l.1, by omega⟩]
            exact pow_le_pow_left₀ (norm_nonneg _) hn1 2
          exact (Finset.sum_le_sum fun l _ ↦ hl l).trans (by simp)
        exact (Finset.sum_le_sum hle).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.univ.erase m).card : ℝ) ≤ 2 := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          nlinarith)
      have hden : 0 < cbfIntraInterf witnessChCbf witnessBfCbf m k e +
          cbfInterInterf witnessChCbf witnessBfCbf m k e + witnessChCbf.sigmaCSq := by
        have h1 := cbfIntraInterf_nonneg witnessChCbf witnessBfCbf m k e
        have h2 := cbfInterInterf_nonneg witnessChCbf witnessBfCbf m k e
        have h3 : (0 : ℝ) < witnessChCbf.sigmaCSq := by norm_num [witnessChCbf]
        linarith
      rw [le_div_iff₀ hden]; have hσ : witnessChCbf.sigmaCSq = 1 / 100 := rfl; linarith
    · fin_cases m <;> simp [cbfUserCov_def, witnessBfCbf] <;> norm_num
  have hP2 : CompP2Feasible 2 3 6 6 10 witnessChComp (1 / 10) witnessAlpha witnessA witnessAdot
      witnessVSteer witnessVdot (1 / 100) 12 witnessBfComp t 2 1 := by
    have hc : ∀ n₁ n₂ : Fin 2,
        compTxCov witnessBfComp ⟨9 * n₁.1, by omega⟩ ⟨9 * n₂.1, by omega⟩ = 1 := fun n₁ n₂ ↦ by
      fin_cases n₁ <;> fin_cases n₂ <;>
        simp [compTxCov_def, compUserCov_def, witnessBfComp, Fin.sum_univ_six, vecMulVec_apply]
    have hd : ∀ m : Fin 2,
        compTxCov witnessBfComp ⟨9 * m.1 + 1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 1 := fun m ↦ by
      fin_cases m <;> simp [compTxCov_def, compUserCov_def, witnessBfComp, Fin.sum_univ_six,
        vecMulVec_apply]
    have h10 : ∀ m n : Fin 2,
        compTxCov witnessBfComp ⟨9 * m.1 + 1, by omega⟩ ⟨9 * n.1, by omega⟩ = 0 := fun m n ↦ by
      fin_cases m <;> fin_cases n <;> simp [compTxCov_def, compUserCov_def, witnessBfComp,
        Fin.sum_univ_six, vecMulVec_apply]
    have h01 : ∀ m n : Fin 2,
        compTxCov witnessBfComp ⟨9 * n.1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 0 := fun m n ↦ by
      fin_cases m <;> fin_cases n <;> simp [compTxCov_def, compUserCov_def, witnessBfComp,
        Fin.sum_univ_six, vecMulVec_apply]
    refine ⟨fun m l ↦ ?_, fun _ ↦ le_rfl, fun k e he ↦ ?_, fun m ↦ ?_⟩
    · rw [compCellFim_def]
      exact witnessComp_schur _ hc hd h10 h01 m l
    · rw [compSinr_def]
      have he' : ‖e‖ ≤ Real.sqrt 2 * (1 / 100) := (mem_compCsiBall_iff_norm_le (by norm_num)).mp he
      have he_pair : ∀ l : Fin 6,
          ‖e ⟨l.1, by omega⟩ + e ⟨6 + (l.1 + 3) % 6, by omega⟩‖ ≤ 2 / 100 := fun l ↦ by
        have hne : (⟨l.1, by omega⟩ : Fin (2 * 6)) ≠ ⟨6 + (l.1 + 3) % 6, by omega⟩ := fun h ↦ by
          have := Fin.mk.inj h; omega
        have h2 : ‖e ⟨l.1, by omega⟩‖ ^ 2 + ‖e ⟨6 + (l.1 + 3) % 6, by omega⟩‖ ^ 2 ≤ ‖e‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsub : ({⟨l.1, by omega⟩, ⟨6 + (l.1 + 3) % 6, by omega⟩} :
              Finset (Fin (2 * 6))) ⊆ Finset.univ := Finset.subset_univ _
          simpa [hne] using Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun idx : Fin (2 * 6) ↦ ‖e idx‖ ^ 2) hsub fun _ _ _ ↦ sq_nonneg _
        have he_sq : ‖e‖ ^ 2 ≤ 2 / 10000 := by
          calc ‖e‖ ^ 2 ≤ (Real.sqrt 2 * (1 / 100)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) he' 2
            _ = 2 / 10000 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hsq :
            (‖e ⟨l.1, by omega⟩‖ + ‖e ⟨6 + (l.1 + 3) % 6, by omega⟩‖) ^ 2 ≤ (2 / 100 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (‖e ⟨l.1, by omega⟩‖ - ‖e ⟨6 + (l.1 + 3) % 6, by omega⟩‖)]
        exact (norm_add_le _ _).trans ((sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (by norm_num)).mp hsq)
      have hvw : ∀ l : Fin 6, vecTransposeMul (witnessChComp.h k + e) (witnessBfComp.w l) =
          (if k = l then (3 : ℂ) else 0) +
            (e ⟨l.1, by omega⟩ + e ⟨6 + (l.1 + 3) % 6, by omega⟩) := fun l ↦ by
        rw [vecTransposeMul_add_left, witnessComp_inner]
        simp [witnessBfComp, vecTransposeMul_def, mul_add, Finset.sum_add_distrib]
      have hsig : (298 / 100 : ℝ) ^ 2 ≤
          ‖vecTransposeMul (witnessChComp.h k + e) (witnessBfComp.w k)‖ ^ 2 := by
        rw [hvw k]; simp only [↓reduceIte]
        have htri := norm_sub_norm_le (3 : ℂ)
          (-(e ⟨k.1, by omega⟩ + e ⟨6 + (k.1 + 3) % 6, by omega⟩))
        rw [sub_neg_eq_add, norm_neg, show (‖(3 : ℂ)‖ : ℝ) = 3 by norm_num] at htri
        exact pow_le_pow_left₀ (by norm_num) (by linarith [he_pair k]) 2
      have hinterf : (∑ l ∈ Finset.univ.erase k,
          ‖vecTransposeMul (witnessChComp.h k + e) (witnessBfComp.w l)‖ ^ 2) ≤
            6 * (2 / 100 : ℝ) ^ 2 := by
        have hle : ∀ l ∈ Finset.univ.erase k,
            ‖vecTransposeMul (witnessChComp.h k + e) (witnessBfComp.w l)‖ ^ 2 ≤
              (2 / 100 : ℝ) ^ 2 := fun l hl ↦ by
          rw [hvw l]; simp only [(Finset.mem_erase.mp hl).1.symm, ↓reduceIte, zero_add]
          exact pow_le_pow_left₀ (norm_nonneg _) (he_pair l) 2
        exact (Finset.sum_le_sum hle).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.univ.erase k).card : ℝ) ≤ 6 := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          nlinarith)
      have hden : 0 < (∑ l ∈ Finset.univ.erase k,
          ‖vecTransposeMul (witnessChComp.h k + e) (witnessBfComp.w l)‖ ^ 2) +
            witnessChComp.sigmaCSq := by
        have h1 : 0 ≤ ∑ l ∈ Finset.univ.erase k,
            ‖vecTransposeMul (witnessChComp.h k + e) (witnessBfComp.w l)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h2 : (0 : ℝ) < witnessChComp.sigmaCSq := by norm_num [witnessChComp]
        linarith
      rw [le_div_iff₀ hden]; have hσ : witnessChComp.sigmaCSq = 1 / 100 := rfl; linarith
    · rw [compPerBsPower_def]; simp_rw [witnessComp_user_trace]; norm_num
  have hXCbf_app : ∀ (m : Fin 2) (s : Fin 10) (idx : Fin 6), witnessXCbf m s idx =
      if idx.1 = 3 * m.1 then 1 else if idx.1 = 3 * m.1 + 1 then witnessCsgn s else
        if idx.1 = 3 * m.1 + 2 then 1 else 0 := fun m s idx ↦ by
    fin_cases m <;> fin_cases idx <;> simp [witnessXCbf, witnessBfCbf]
  have hP3AR1 : ∀ m : Fin 2, CbfP3ARankOneFeasible 2 3 6 6 10 4 m witnessChCbf φCbf (1 / 10)
      witnessG (fun _ ↦ 1) witnessA witnessAdot witnessVSteer witnessVdot
      (fun j ↦ slpSampleCov (witnessRCbf j)) (1 / 100) 1 1 12 (witnessXCbf m) (t m) 1 := by
    intro m
    refine ⟨zero_le_one, fun l ↦ ?_, fun n ↦ ?_, ?_, fun k s ↦ ?_, fun n hn k s ↦ ?_⟩
    · have hαm : (1 : ℂ) = witnessAlpha m m := (ite_eq_left rfl).symm
      change (schurLmi4 (cbfFimOfCov 10 (cbfNoiseCov 10 (1 / 10) witnessG
        (fun j ↦ slpSampleCov (witnessRCbf j)) m)⁻¹ (1 : ℂ) (witnessA m)
        (witnessAdot m) (witnessVSteer m m) (witnessVdot m)
        (slpSampleCov (witnessRCbf m))) l 2).PosSemidef
      rw [hαm]
      exact witnessCbf_schur _ (fun j ↦ (hRCbf_cov j).1)
        (fun j ↦ (hRCbf_cov j).2.1) (fun j ↦ (hRCbf_cov j).2.2) m l
    · have hv : star (witnessVSteer m n) =
          fun i : Fin 6 ↦ if i = ⟨3 * m.1, by omega⟩ then (1 : ℂ) else 0 := by
        ext i; simp [witnessVSteer]
      simp only [cbfSlpLeakage_def, hv, conjQuadForm_ite_eq]
      change Complex.re (star 1 *
        slpSampleCov (witnessRCbf m) ⟨3 * m.1, by omega⟩ ⟨3 * m.1, by omega⟩ * 1) ≤ 1
      rw [(hRCbf_cov m).1]; norm_num
    · have htr : ∀ s : Fin 10,
          (vecMulVec (witnessXCbf m s).ofLp (star (witnessXCbf m s).ofLp)).trace = 3 := fun s ↦ by
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, vecMulVec_apply, Pi.star_apply,
          hXCbf_app]
        fin_cases m <;> simp [star_witnessCsgn, witnessCsgn_sq s] <;> norm_num
      simp [cbfSlpPower_def, slpSampleCov_def, htr]; norm_num
    · have hrot : phaseRotateVec (-φCbf m k s) (witnessChCbf.h m m k) =
          EuclideanSpace.single ⟨3 * m.1 + k.1, by omega⟩
            (2 * (if k = 1 then witnessCsgn s else 1)) := by
        by_cases hk : k = 1
        · subst hk
          ext i
          by_cases hi : i = ⟨3 * m.1 + 1, by omega⟩ <;>
            simp [φCbf, witnessChCbf, phaseRotateVec_witnessSlot, PiLp.single_apply,
              hi, mul_comm]
        · simp [φCbf, witnessChCbf, hk, phaseRotateVec_def]
      have hmul : vecTransposeMul (phaseRotateVec (-φCbf m k s) (witnessChCbf.h m m k))
          (witnessXCbf m s) = 2 := by
        rw [hrot, vecTransposeMul_single_left, hXCbf_app]
        fin_cases k <;> simp [mul_assoc, witnessCsgn_sq s]
      have hre : ⟪liftChannelReal (phaseRotateVec (-φCbf m k s) (witnessChCbf.h m m k)),
          liftTxReNegIm (witnessXCbf m s)⟫_ℝ = 2 := by
        rw [← re_vecTransposeMul_eq_inner, hmul]; norm_num
      have him : ⟪liftChannelReal (phaseRotateVec (-φCbf m k s) (witnessChCbf.h m m k)),
          liftTxImRe (witnessXCbf m s)⟫_ℝ = 0 := by
        rw [← im_vecTransposeMul_eq_inner, hmul]; norm_num
      have hnorm_x := norm_witnessXCbf_le m s
      have ht : Real.tan (mpskAngle 4) = 1 := by simp [mpskAngle_def]
      have hnorm1 : ‖liftTxImRe (witnessXCbf m s) - liftTxReNegIm (witnessXCbf m s)‖ ≤ 12 := by
        have hl := norm_liftTx_le (witnessXCbf m s)
        exact (norm_sub_le _ _).trans (by linarith)
      have hnorm2 : ‖liftTxImRe (witnessXCbf m s) + liftTxReNegIm (witnessXCbf m s)‖ ≤ 12 := by
        have hl := norm_liftTx_le (witnessXCbf m s)
        exact (norm_add_le _ _).trans (by linarith)
      have hsqrt : Real.sqrt (witnessChCbf.sigmaCSq + 1 ^ 2) ≤ 11 / 10 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num [witnessChCbf]
      simp only [socpCiCond_def, inner_sub_right, inner_neg_right, hre, him, ht, one_smul]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hnm : m ≠ n := (Finset.mem_erase.mp hn).1.symm
      have hrot : phaseRotateVec (-φCbf m k s) (witnessChCbf.h m n k) =
          EuclideanSpace.single ⟨3 * m.1 + k.1, by omega⟩
            ((1 / 2 : ℂ) * (if k = 1 then witnessCsgn s else 1)) := by
        by_cases hk : k = 1
        · subst hk
          ext i
          by_cases hi : i = ⟨3 * m.1 + 1, by omega⟩ <;>
            simp [φCbf, witnessChCbf, hnm, phaseRotateVec_witnessSlot, PiLp.single_apply,
              hi, mul_comm]
        · simp [φCbf, witnessChCbf, hnm, hk, phaseRotateVec_def]
      have hmul : vecTransposeMul (phaseRotateVec (-φCbf m k s) (witnessChCbf.h m n k))
          (witnessXCbf m s) = 1 / 2 := by
        rw [hrot, vecTransposeMul_single_left, hXCbf_app]
        fin_cases k <;> simp [mul_assoc, witnessCsgn_sq s]
      have hnorm_x := norm_witnessXCbf_le m s
      rw [hmul, show (‖(1 / 2 : ℂ)‖ : ℝ) = 1 / 2 by norm_num,
        show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, Real.sqrt_one, div_one]
      nlinarith
  have hP3ASdr : ∀ m : Fin 2, CbfP3ASdrFeasible 2 3 6 6 10 4 m witnessChCbf φCbf (1 / 10)
      witnessG (fun _ ↦ 1) witnessA witnessAdot witnessVSteer witnessVdot
      (fun j ↦ slpSampleCov (witnessRCbf j)) (1 / 100) 1 1 12
      (witnessXCbf m) (witnessRCbf m) (t m) 1 :=
    fun m ↦ cbfSlp_rankOne_imp_sdr m witnessChCbf φCbf (1 / 10) witnessG (fun _ ↦ 1)
      witnessA witnessAdot witnessVSteer witnessVdot (fun j ↦ slpSampleCov (witnessRCbf j))
      (1 / 100) 1 1 12 (hP3AR1 m)
  have hP3 : CbfP3Feasible 2 3 6 6 10 4 witnessChCbf φCbf (1 / 10) witnessG (fun _ ↦ 1)
      witnessA witnessAdot witnessVSteer witnessVdot (1 / 100) 1 12
      witnessXCbf witnessRCbf t 1 := by
    refine ⟨zero_le_one, fun m ↦ (hP3ASdr m).2.1, fun m n ↦ (hP3ASdr m).2.2.1 n,
      fun m ↦ (hP3ASdr m).2.2.2.1, fun m ↦ (hP3ASdr m).2.2.2.2.1, fun m k s e he ↦ ?_⟩
    exact cbfSlp_socp_implies_robustCi (by norm_num) witnessChCbf.h (fun m k ↦ φCbf m k s)
      witnessChCbf.sigmaCSq (1 / 100) 1 1 (by norm_num) (by norm_num) zero_le_one
      (mpskAngle_tan_pos (by norm_num)).le (fun m ↦ witnessXCbf m s)
      (fun m k ↦ (hP3ASdr m).2.2.2.2.2.1 k s)
      (fun m n hn k ↦ (hP3ASdr m).2.2.2.2.2.2 n hn k s) m k e he
  have hP3BSdr : ∀ m : Fin 2, CbfP3BSdrFeasible 2 3 6 6 10 4 m witnessChCbf φCbf (1 / 10)
      witnessG (fun _ ↦ 1) witnessA witnessAdot witnessVSteer witnessVdot
      (fun j ↦ slpSampleCov (witnessRCbf j)) (t m) 1 (1 / 100) 1 12
      (witnessXCbf m) (witnessRCbf m) 1 1 := fun m ↦
    ⟨(hP3ASdr m).2.1, (hP3ASdr m).2.2.2.2.2.1, (hP3ASdr m).2.2.2.2.2.2, le_rfl,
      (hP3ASdr m).2.2.1, (hP3ASdr m).2.2.2.1, (hP3ASdr m).2.2.2.2.1⟩
  have hP4R1 : CompP4RankOneFeasible 2 3 6 6 10 4 witnessChComp φComp (1 / 10) witnessAlpha
      witnessA witnessAdot witnessVSteer witnessVdot (1 / 100) 12 witnessXComp t 2 1 := by
    have hR1c : ∀ n₁ n₂ : Fin 2,
        slpSampleCov witnessRComp ⟨9 * n₁.1, by omega⟩ ⟨9 * n₂.1, by omega⟩ = 1 := fun n₁ n₂ ↦ by
      have hm1 : (⟨9 * n₁.1, by omega⟩ : Fin (2 * 6)).modNat.1 % 3 ≠ 1 := by
        fin_cases n₁ <;> dsimp <;> decide
      have hm2 : (⟨9 * n₂.1, by omega⟩ : Fin (2 * 6)).modNat.1 % 3 ≠ 1 := by
        fin_cases n₂ <;> dsimp <;> decide
      simp only [slpSampleCov_def, Matrix.smul_apply, Matrix.sum_apply, witnessRComp_apply,
        hm1, hm2, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, smul_eq_mul]
      norm_num
    have hR1d : ∀ m : Fin 2,
        slpSampleCov witnessRComp ⟨9 * m.1 + 1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 1 := fun m ↦ by
      have hm : (⟨9 * m.1 + 1, by omega⟩ : Fin (2 * 6)).modNat.1 % 3 = 1 := by
        fin_cases m <;> dsimp
      simp only [slpSampleCov_def, Matrix.smul_apply, Matrix.sum_apply, witnessRComp_apply,
        hm, ↓reduceIte, witnessCsgn_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
    have hR1_10 : ∀ m n : Fin 2,
        slpSampleCov witnessRComp ⟨9 * m.1 + 1, by omega⟩ ⟨9 * n.1, by omega⟩ = 0 := fun m n ↦ by
      have hm1 : (⟨9 * m.1 + 1, by omega⟩ : Fin (2 * 6)).modNat.1 % 3 = 1 := by
        fin_cases m <;> dsimp
      have hm2 : (⟨9 * n.1, by omega⟩ : Fin (2 * 6)).modNat.1 % 3 ≠ 1 := by
        fin_cases n <;> dsimp <;> decide
      simp only [slpSampleCov_def, Matrix.smul_apply, Matrix.sum_apply, witnessRComp_apply,
        hm1, ↓reduceIte, hm2, mul_one, witnessCsgn_sum, smul_zero]
    have hR1_01 : ∀ m n : Fin 2,
        slpSampleCov witnessRComp ⟨9 * n.1, by omega⟩ ⟨9 * m.1 + 1, by omega⟩ = 0 := fun m n ↦ by
      have hm1 : (⟨9 * n.1, by omega⟩ : Fin (2 * 6)).modNat.1 % 3 ≠ 1 := by
        fin_cases n <;> dsimp <;> decide
      have hm2 : (⟨9 * m.1 + 1, by omega⟩ : Fin (2 * 6)).modNat.1 % 3 = 1 := by
        fin_cases m <;> dsimp
      simp only [slpSampleCov_def, Matrix.smul_apply, Matrix.sum_apply, witnessRComp_apply,
        hm1, ↓reduceIte, hm2, one_mul, witnessCsgn_sum, smul_zero]
    refine ⟨zero_le_one, witnessComp_schur _ hR1c hR1d hR1_10 hR1_01, fun _ ↦ le_rfl,
      fun m ↦ ?_, fun k s ↦ ?_⟩
    · rw [compSlpPower_def, slpSampleCov_def, blockSelect_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
      change Complex.re ((1 / (10 : ℂ)) • ∑ s : Fin 10,
        (blockSelect 2 6 m * witnessRComp s * blockSelect 2 6 m).trace) ≤ 12
      simp only [witnessRComp_block_trace, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    · have hrot : phaseRotateVec (-φComp k s) (witnessChComp.h k) =
          (if k.1 % 3 = 1 then witnessCsgn s else 1) • witnessChComp.h k := by
        by_cases hk : k.1 % 3 = 1
        · simp [φComp, hk, phaseRotateVec_witnessSlot]
        · simp [φComp, hk, phaseRotateVec_def]
      have hmul : vecTransposeMul (phaseRotateVec (-φComp k s) (witnessChComp.h k))
          (witnessXComp s) = 3 := by
        rw [hrot, vecTransposeMul_smul_left, witnessXComp]
        simp only [witness_vecTransposeMul_sum_right, vecTransposeMul_smul_right,
          witnessComp_inner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hk : k.1 % 3 = 1
        · simp [hk, ← mul_assoc, witnessCsgn_sq s]
        · simp [hk]
      have hre : ⟪liftChannelReal (phaseRotateVec (-φComp k s) (witnessChComp.h k)),
          liftTxReNegIm (witnessXComp s)⟫_ℝ = 3 := by
        rw [← re_vecTransposeMul_eq_inner, hmul]; norm_num
      have him : ⟪liftChannelReal (phaseRotateVec (-φComp k s) (witnessChComp.h k)),
          liftTxImRe (witnessXComp s)⟫_ℝ = 0 := by
        rw [← im_vecTransposeMul_eq_inner, hmul]; norm_num
      have hnorm_x : ‖witnessXComp s‖ ≤ 12 := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ j : Fin 6,
            ‖(if j.1 % 3 = 1 then witnessCsgn s else 1) • witnessBfComp.w j‖ ≤ 2 := fun j ↦ by
          have hc1 : ‖if j.1 % 3 = 1 then witnessCsgn s else 1‖ = 1 := by
            by_cases hj : j.1 % 3 = 1 <;> by_cases hs : s.1 < 5 <;> simp [witnessCsgn, hj, hs]
          rw [norm_smul, hc1, one_mul]
          have h1 : ‖(EuclideanSpace.single ⟨j.1, by omega⟩ (1 : ℂ) :
              EuclideanSpace ℂ (Fin 12))‖ ≤ 1 := by simp
          have h2 : ‖(EuclideanSpace.single ⟨6 + (j.1 + 3) % 6, by omega⟩ (1 : ℂ) :
              EuclideanSpace ℂ (Fin 12))‖ ≤ 1 := by simp
          exact (norm_add_le _ _).trans (by linarith)
        exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans (by norm_num)
      have ht : Real.tan (mpskAngle 4) = 1 := by simp [mpskAngle_def]
      have hnorm1 : ‖liftTxImRe (witnessXComp s) - liftTxReNegIm (witnessXComp s)‖ ≤ 48 := by
        have hl := norm_liftTx_le (witnessXComp s)
        exact (norm_sub_le _ _).trans (by linarith)
      have hnorm2 : ‖liftTxImRe (witnessXComp s) + liftTxReNegIm (witnessXComp s)‖ ≤ 48 := by
        have hl := norm_liftTx_le (witnessXComp s)
        exact (norm_add_le _ _).trans (by linarith)
      have hsqrt_c : Real.sqrt witnessChComp.sigmaCSq = 1 / 10 := by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num [witnessChComp]
      have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have hp1 : Real.sqrt (2 : ℝ) *
          ‖liftTxImRe (witnessXComp s) - liftTxReNegIm (witnessXComp s)‖ ≤ 96 :=
        (mul_le_mul hsqrt2 hnorm1 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have hp2 : Real.sqrt (2 : ℝ) *
          ‖liftTxImRe (witnessXComp s) + liftTxReNegIm (witnessXComp s)‖ ≤ 96 :=
        (mul_le_mul hsqrt2 hnorm2 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
      simp only [socpCiCond_def, inner_sub_right, inner_neg_right, hre, him, ht, hsqrt_c, one_smul]
      exact ⟨by linarith, by linarith⟩
  exact ⟨witnessChCbf, witnessBfCbf, witnessChComp, witnessBfComp, witnessG, witnessAlpha,
    witnessA, witnessAdot, witnessVSteer, witnessVdot, φCbf, φComp, witnessXCbf, witnessRCbf,
    witnessXComp, witnessRComp, t, by norm_num [witnessChCbf], by norm_num [witnessChComp],
    fun m ↦ cbfNoiseCov_posDef 10 (by norm_num) witnessG _
      (fun j ↦ cbfTxCov_posSemidef witnessBfCbf j) m,
    fun m ↦ cbfNoiseCov_posDef 10 (by norm_num) witnessG _
      (fun j ↦ slpSampleCov_posSemidef fun s ↦ Matrix.posSemidef_vecMulVec_self_star _) m,
    compNoiseCov_posDef (by norm_num), hP1, hP2, hP3, hP3ASdr, hP3AR1, hP3BSdr,
    compSlp_rankOne_imp_sdr witnessChComp φComp (1 / 10) witnessAlpha witnessA witnessAdot
      witnessVSteer witnessVdot (1 / 100) 12 hP4R1,
    hP4R1⟩

end Papers.arxiv_2402_18387
