module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03109.Measurement
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Upper Bound of $\gamma$ in Pauli Quantum Computing (Theorem 1 & Appendix C)

This module formalizes Theorem 1 (`\label{ubg}`, `main.tex:220-223`), its examples and $\eta$
optimality consequences (`main.tex:224-227`), and its proof in Appendix C (`main.tex:470-494`) of
Zhong-Xia Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"*
(`arXiv:2412.03109`).

## Main definitions

* `hadamardL1Norm`: $\sum_\alpha |\langle \alpha | H^{\otimes n} | \psi \rangle|$.
* `gammaBound`: $\gamma_S = (2 \sum_\alpha |\langle \alpha | H^{\otimes n} | \psi \rangle|)^{-1}$.
* `optimalNDME`: an explicit $(1+n)$-qubit density matrix achieving $\gamma = \gamma_S$ for any
  nonzero $n$-qubit state $|\psi\rangle$.

## Main results

* `hadamardN_mul_pauliXPow_mul_hadamardN`, `hadamardN_mul_pauliEncode_mul_hadamardN`:
  diagonalization $H^{\otimes n} Q_\alpha H^{\otimes n} = Z^\alpha$ and
  $H^{\otimes n} S(\psi) H^{\otimes n} = \mathrm{diag}(\beta \mapsto (H^{\otimes n}\psi)_\beta)$
  (`main.tex:480-482`).
* `theorem_gamma_upper_bound`: Theorem 1 (`\label{ubg}`, `main.tex:220-223`): every $\gamma$-NDME
  of `pauliEncode ψ` satisfies $\gamma \le \gamma_S$.
* `isNDME_optimalNDME`: tightness of Theorem 1 for every nonzero state $\psi$.
* `gammaBound_ket_zero`, `gammaBound_plusState`, `gammaBound_bounds_of_norm_eq_one`: extremal
  values $2^{-n/2 - 1} \le \gamma_S \le 1/2$ and achieving density matrices (`main.tex:224`).
* `eta_mul_hadamardL1Norm_le`, `eta_le_one_of_preserves_hadamardL1`,
  `eta_le_inv_sqrt_two_of_hadamard`: optimality upper bounds on $\eta$ (`main.tex:226-227`).
* `pqcMap_pureState_minusState1`, `pqcMap_pureState_minusState1_ne_plusState1`: Appendix C
  identities and formalization note on `main.tex:476`.
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Appendix C single-qubit identities (`main.tex:472-476`) -/

/-- The single-qubit $|-\rangle = (|0\rangle - |1\rangle)/\sqrt{2}$ state on `Fin 1 → Bool`. -/
noncomputable def minusState1 : Qubits 1 :=
  WithLp.toLp 2 fun x => if x 0 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- $\mathcal{PQC}[I / \sqrt{2}] = |0\rangle$ (`main.tex:473`). -/
theorem pqcMap_one_div_sqrt_two :
    pqcMap ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) =
      ket (0 : Fin 1 → Bool) := by
  rw [pqcMap_smul, pqcMap_one_qubit, smul_smul, mul_comm]
  have h1 := sqrt_two_pow_mul_inv 1
  simp only [pow_one] at h1
  rw [h1, one_smul]

/-- $\mathcal{PQC}[X / \sqrt{2}] = |1\rangle$ (`main.tex:474`). -/
theorem pqcMap_pauliX_div_sqrt_two :
    pqcMap ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliXPow (fun _ : Fin 1 => true)) =
      ket (fun _ : Fin 1 => true) := by
  rw [pqcMap_smul, pqcMap_pauliX_qubit, smul_smul, mul_comm]
  have h1 := sqrt_two_pow_mul_inv 1
  simp only [pow_one] at h1
  rw [h1, one_smul]

/-- $\mathcal{PQC}[|+\rangle\langle +|] = |+\rangle$ (`main.tex:475`). -/
theorem pqcMap_pureState_plusState1 :
    pqcMap (pureState (plusState 1)) = plusState 1 := by
  rw [← pauliEncode_plusState 1, pqcMap_pauliEncode]

/-- $\mathcal{PQC}[|-\rangle\langle -|] = |-\rangle$ (sharp correction of the RHS typo
`|+\rangle` in `main.tex:476`). -/
theorem pqcMap_pureState_minusState1 :
    pqcMap (pureState minusState1) = minusState1 := by
  have henc : pureState minusState1 = pauliEncode minusState1 := by
    ext y z
    simp only [pureState_apply, pauliEncode_apply, minusState1, pow_one, Complex.star_def]
    have hadd : (y + z) 0 = (y 0 ^^ z 0) := rfl
    rw [hadd]
    cases hy : y 0 <;> cases hz : z 0 <;> simp [Complex.conj_ofReal]
  rw [henc, pqcMap_pauliEncode]

/-- Formalization note (`main.tex:476`): $\mathcal{PQC}[|-\rangle\langle -|] = |-\rangle \neq
|+\rangle$. -/
theorem pqcMap_pureState_minusState1_ne_plusState1 :
    pqcMap (pureState minusState1) ≠ plusState 1 := by
  rw [pqcMap_pureState_minusState1]
  intro h
  have h1 := congrArg (fun v : Qubits 1 => (v.ofLp (fun _ => true)).re) h
  simp only [minusState1, plusState_apply, pow_one, ↓reduceIte, Complex.neg_re,
    Complex.ofReal_re] at h1
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  linarith

/-! ### Hadamard diagonalization of $Q_\alpha$ and $S(\psi)$ (`main.tex:478-482`) -/

/-- $H^{\otimes n} Q_\alpha H^{\otimes n} = Z^\alpha$. -/
theorem hadamardN_mul_pauliXPow_mul_hadamardN {n : ℕ} (α : Fin n → Bool) :
    hadamardN n * pauliXPow α * hadamardN n = pauliZPow α := by
  have hmul (y x : Fin n → Bool) :
      (hadamardN n * pauliXPow α) y x = hadamardN n y (x + α) := by
    rw [Matrix.mul_apply]
    simp only [pauliXPow_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (x + α) (fun w _ hw => by
      have : ¬(x = w + α) := fun h => hw (by rw [h, Cslib.BitString.add_cancel_right])
      simp [this]) (by simp)]
    simp [Cslib.BitString.add_cancel_right]
  ext y z
  rw [Matrix.mul_apply, pauliZPow_apply]
  simp_rw [hmul, hadamardN_apply]
  have hterm (x : Fin n → Bool) :
      ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal ((x + α) ⬝ᵥ y) : ℂ)) *
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (z ⬝ᵥ x) : ℂ)) =
      (((2 ^ n : ℝ)⁻¹ : ℂ) * (signVal (α ⬝ᵥ y) : ℂ)) *
        ((signVal (y ⬝ᵥ x) * signVal (z ⬝ᵥ x) : ℝ) : ℂ) := by
    have hdot : (x + α) ⬝ᵥ y = ((x ⬝ᵥ y) ^^ (α ⬝ᵥ y)) := by
      rw [add_dotProduct]
      rfl
    rw [hdot, signVal_xor, Complex.ofReal_mul, Complex.ofReal_mul, dotProduct_comm x y,
      ← inv_sqrt_two_pow_mul_self n]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [sum_signVal_dotProduct_mul_signVal_dotProduct y z, Fintype.card_fin]
  split_ifs with h
  · subst h
    push_cast
    have h2 : ((2 : ℂ) ^ n) ≠ 0 := by positivity
    rw [mul_assoc, mul_comm ((signVal (α ⬝ᵥ y) : ℂ)), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  · simp

/-- $H^{\otimes n} S(\psi) H^{\otimes n} = \mathrm{diag}(\beta \mapsto (H^{\otimes n}\psi)_\beta)$
(`main.tex:480-482`). -/
theorem hadamardN_mul_pauliEncode_mul_hadamardN {n : ℕ} (ψ : Qubits n) :
    hadamardN n * pauliEncode ψ * hadamardN n =
      Matrix.diagonal (hadamardN n *ᵥ ψ.ofLp) := by
  rw [pauliEncode_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, hadamardN_mul_pauliXPow_mul_hadamardN]
  ext y z
  simp only [Matrix.smul_apply, Matrix.sum_apply, pauliZPow_apply, Matrix.diagonal_apply,
    mulVec, dotProduct, hadamardN_apply, smul_eq_mul, mul_ite, mul_zero]
  by_cases h : y = z
  · subst h
    simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  · simp [h]

/-- Eq. `\label{bbb2}` (`main.tex:480`):
$\sum_\alpha |\langle \alpha | H^{\otimes n} | \psi \rangle| =
\sum_\alpha |\mathrm{Tr}((H^{\otimes n} |\alpha\rangle\langle \alpha| H^{\otimes n})\, S(\psi))|$.
-/
theorem sum_norm_hadamardN_eq_sum_norm_trace_proj {n : ℕ} (ψ : Qubits n) :
    ∑ α : Fin n → Bool, ‖(hadamardN n *ᵥ ψ.ofLp) α‖ =
      ∑ α : Fin n → Bool,
        ‖((hadamardN n * pureState (ket α) * hadamardN n) * pauliEncode ψ).trace‖ := by
  refine Finset.sum_congr rfl fun α _ => ?_
  have htr :
      ((hadamardN n * pureState (ket α) * hadamardN n) * pauliEncode ψ).trace =
        (hadamardN n *ᵥ ψ.ofLp) α := by
    calc
      ((hadamardN n * pureState (ket α) * hadamardN n) * pauliEncode ψ).trace
        = (pureState (ket α) * (hadamardN n * pauliEncode ψ * hadamardN n)).trace := by
          rw [Matrix.mul_assoc (hadamardN n), Matrix.mul_assoc (hadamardN n),
            Matrix.trace_mul_comm (hadamardN n)]
          simp only [Matrix.mul_assoc]
      _ = (pureState (ket α) * Matrix.diagonal (hadamardN n *ᵥ ψ.ofLp)).trace := by
          rw [hadamardN_mul_pauliEncode_mul_hadamardN]
      _ = (hadamardN n *ᵥ ψ.ofLp) α := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
            ket_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero]
          rw [Finset.sum_eq_single α (fun x _ hx => by simp [hx]) (by simp)]
          rw [Finset.sum_eq_single α (fun y _ hy => by simp [hy]) (by simp)]
          simp
  rw [htr]

/-! ### 2×2 positive-semidefinite off-diagonal bound (Eq. `\label{ppppp}`, `main.tex:491`) -/

/-- For any positive-semidefinite complex matrix $M$ and indices $i, j$,
$\|M_{ij}\| \le \sqrt{\mathrm{Re}(M_{ii})\,\mathrm{Re}(M_{jj})} \le
\frac{1}{2}(\mathrm{Re}(M_{ii}) + \mathrm{Re}(M_{jj}))$ (Eq. `\label{ppppp}`, `main.tex:491`). -/
theorem norm_entry_le_sqrt_diag_mul {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    0 ≤ (M i i).re ∧ 0 ≤ (M j j).re ∧
      ‖M i j‖ ≤ Real.sqrt ((M i i).re * (M j j).re) ∧
      Real.sqrt ((M i i).re * (M j j).re) ≤ ((M i i).re + (M j j).re) / 2 := by
  let _ := Fintype.ofFinite ι
  classical
  have hdiag (k : ι) : 0 ≤ (M k k).re ∧ (M k k).im = 0 := by
    have hnn := hM.dotProduct_mulVec_nonneg (Pi.single k 1)
    have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k 1) = M k k := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hval] at hnn
    have hpair := Complex.nonneg_iff.mp hnn
    exact ⟨hpair.1, hpair.2.symm⟩
  have hi_nn := (hdiag i).1
  have hj_nn := (hdiag j).1
  have hamgm : Real.sqrt ((M i i).re * (M j j).re) ≤ ((M i i).re + (M j j).re) / 2 := by
    have hsq : Real.sqrt ((M i i).re * (M j j).re) ^ 2 ≤ (((M i i).re + (M j j).re) / 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hi_nn hj_nn)]
      nlinarith [sq_nonneg ((M i i).re - (M j j).re)]
    exact le_of_sq_le_sq hsq (by linarith)
  refine ⟨hi_nn, hj_nn, ?_, hamgm⟩
  by_cases hij : i = j
  · subst hij
    have him := (hdiag i).2
    have hre : M i i = ((M i i).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hre, Complex.norm_real, Real.norm_of_nonneg hi_nn]
    simp only [Complex.ofReal_re]
    exact (Real.sqrt_mul_self hi_nn).symm.le
  · by_cases hzero : M i j = 0
    · rw [hzero, norm_zero]
      exact Real.sqrt_nonneg _
    · have hquad (t : ℝ) :
          0 ≤ (M i i).re * t ^ 2 - 2 * ‖M i j‖ * t + (M j j).re := by
        let phase : ℂ := star (M i j) / (‖M i j‖ : ℂ)
        let v : ι → ℂ := fun k => if k = i then (t : ℂ) else if k = j then -phase else 0
        have hnn := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
        have hphase_norm : star phase * phase = 1 := by
          have hne : (‖M i j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hzero
          simp only [phase, map_div₀, Complex.star_def, Complex.conj_ofReal]
          rw [div_mul_div_comm, Complex.conj_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          rw [sq]
          exact div_self (mul_ne_zero hne hne)
        have hphase_mul : M i j * phase = (‖M i j‖ : ℂ) := by
          have hne : (‖M i j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hzero
          simp only [phase, mul_div_assoc', Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast
          rw [sq, mul_div_cancel_right₀ _ hne]
        have hMji : M j i = star (M i j) := by
          have := congrFun (congrFun hM.isHermitian.eq j) i
          simpa [conjTranspose_apply] using this.symm
        have hphase_mul' : star phase * M j i = (‖M i j‖ : ℂ) := by
          rw [hMji, ← star_mul, hphase_mul, Complex.star_def, Complex.conj_ofReal]
        have hval :
            star v ⬝ᵥ (M *ᵥ v) =
              M i i * ((t : ℂ) ^ 2) - 2 * (‖M i j‖ : ℂ) * (t : ℂ) + M j j := by
          simp only [dotProduct, mulVec, Pi.star_apply]
          have hmv (k : ι) :
              ∑ l : ι, M k l * v l = M k i * (t : ℂ) - M k j * phase := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, M k l * v l = 0 := by
              refine Finset.sum_eq_zero fun l hl => ?_
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              simp [v, hli, hlj]
            rw [hrest, add_zero]
            simp only [v, ↓reduceIte, Ne.symm hij, mul_neg]
            ring
          simp_rw [hmv]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              star (v k) * (M k i * (t : ℂ) - M k j * phase) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [v, hki, hkj]
          rw [hrest, add_zero]
          simp only [v, ↓reduceIte, Ne.symm hij, star_neg, Complex.star_def, Complex.conj_ofReal]
          have h1 : (t : ℂ) * (M i i * (t : ℂ) - M i j * phase) +
              -star phase * (M j i * (t : ℂ) - M j j * phase) =
              M i i * (t : ℂ) ^ 2 - (M i j * phase) * (t : ℂ) -
                (star phase * M j i) * (t : ℂ) + M j j * (star phase * phase) := by
            simp only [Complex.star_def]
            ring
          rw [show -((starRingEnd ℂ) phase) * (M j i * ↑t - M j j * phase) =
              -star phase * (M j i * ↑t - M j j * phase) from rfl, h1,
            hphase_mul, hphase_mul', hphase_norm]
          ring
        rw [hval] at hnn
        have hre : (M i i * ((t : ℂ) ^ 2) - 2 * (‖M i j‖ : ℂ) * (t : ℂ) + M j j).re =
            (M i i).re * t ^ 2 - 2 * ‖M i j‖ * t + (M j j).re := by
          rw [← Complex.ofReal_pow]
          simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
          ring
        linarith
      have hsq : ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
        by_cases ha : (M i i).re = 0
        · have hlin : ∀ t : ℝ, 0 ≤ -2 * ‖M i j‖ * t + (M j j).re := fun t => by
            simpa [ha] using hquad t
          have hpos : 0 < ‖M i j‖ := norm_pos_iff.mpr hzero
          have := hlin (((M j j).re + 1) / (2 * ‖M i j‖))
          have hsimp : -2 * ‖M i j‖ * (((M j j).re + 1) / (2 * ‖M i j‖)) = -((M j j).re + 1) := by
            field_simp [ne_of_gt hpos]
          linarith
        · have ha_pos : 0 < (M i i).re := lt_of_le_of_ne hi_nn (Ne.symm ha)
          have hmin := hquad (‖M i j‖ / (M i i).re)
          have hcalc :
              (M i i).re * (‖M i j‖ / (M i i).re) ^ 2 - 2 * ‖M i j‖ * (‖M i j‖ / (M i i).re) +
                (M j j).re =
              ((M i i).re * (M j j).re - ‖M i j‖ ^ 2) / (M i i).re := by
            field_simp [ne_of_gt ha_pos]
            ring
          rw [hcalc] at hmin
          have hnum : 0 ≤ (M i i).re * (M j j).re - ‖M i j‖ ^ 2 := by
            have := mul_nonneg hmin (le_of_lt ha_pos)
            rwa [div_mul_cancel₀ _ (ne_of_gt ha_pos)] at this
          linarith
      rw [← Real.sqrt_sq (norm_nonneg (M i j))]
      exact Real.sqrt_le_sqrt hsq

/-! ### Theorem 1: Upper bound of $\gamma$ (`\label{ubg}`, `main.tex:220-223`) -/

/-- The Hadamard $\ell_1$-norm $\sum_\alpha |\langle \alpha | H^{\otimes n} | \psi \rangle|$
appearing in the denominator of Theorem 1 (`main.tex:222`). -/
noncomputable def hadamardL1Norm {n : ℕ} (ψ : Qubits n) : ℝ :=
  ∑ α : Fin n → Bool, ‖(hadamardN n *ᵥ ψ.ofLp) α‖

theorem hadamardL1Norm_eq_sum {n : ℕ} (ψ : Qubits n) :
    hadamardL1Norm ψ = ∑ α : Fin n → Bool, ‖(hadamardN n *ᵥ ψ.ofLp) α‖ := by
  rfl

/-- The tight NDME upper bound
$\gamma_S = \big(2 \sum_\alpha |\langle \alpha | H^{\otimes n} | \psi \rangle|\big)^{-1}$
(Theorem 1, `main.tex:222`). -/
noncomputable def gammaBound {n : ℕ} (ψ : Qubits n) : ℝ :=
  (2 * hadamardL1Norm ψ)⁻¹

theorem hadamardL1Norm_nonneg {n : ℕ} (ψ : Qubits n) : 0 ≤ hadamardL1Norm ψ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_hadamardN_mulVec {n : ℕ} (ψ : Qubits n) :
    ‖WithLp.toLp 2 (hadamardN n *ᵥ ψ.ofLp)‖ = ‖ψ‖ := by
  have heq : WithLp.toLp 2 (hadamardN n *ᵥ ψ.ofLp) =
      hadamardTransform (Equiv.prodPUnit.{0, 0} (Fin n → Bool)).symm ψ := by
    ext α
    exact congrFun (hadamardN_mulVec_eq_hadamardTransform n ψ) α
  rw [heq, (hadamardTransform _).norm_map]

theorem hadamardL1Norm_pos_of_ne_zero {n : ℕ} {ψ : Qubits n} (hψ : ψ ≠ 0) :
    0 < hadamardL1Norm ψ := by
  have hne : WithLp.toLp 2 (hadamardN n *ᵥ ψ.ofLp) ≠ 0 := by
    intro h0
    have hn : ‖ψ‖ = 0 := by rw [← norm_hadamardN_mulVec, h0, norm_zero]
    exact hψ (norm_eq_zero.mp hn)
  have hex : ∃ α : Fin n → Bool, (hadamardN n *ᵥ ψ.ofLp) α ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext α
    exact hall α
  obtain ⟨α, hα⟩ := hex
  exact lt_of_lt_of_le (norm_pos_iff.mpr hα)
    (Finset.single_le_sum (fun β _ => norm_nonneg _) (Finset.mem_univ α))

theorem gammaBound_pos_of_ne_zero {n : ℕ} {ψ : Qubits n} (hψ : ψ ≠ 0) :
    0 < gammaBound ψ := by
  unfold gammaBound
  have hpos := hadamardL1Norm_pos_of_ne_zero hψ
  positivity

/-- Core inequality of Appendix C (Eq. `\label{ppppp}`, `main.tex:491`):
for any $\gamma$-NDME $\rho$ of $S(\psi)$,
$\gamma \sum_\alpha |\langle \alpha | H^{\otimes n} | \psi \rangle| \le \frac{1}{2}$. -/
theorem gamma_mul_hadamardL1Norm_le_half {n : ℕ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n} {γ : ℝ}
    (h : IsNDME ρ (pauliEncode ψ) γ) :
    γ * hadamardL1Norm ψ ≤ 1 / 2 := by
  let U : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
    (1 : Matrix Bool Bool ℂ) ⊗ₖ hadamardN n
  have hU : U ∈ unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
    kronecker_mem_unitary (one_mem _) (hadamardN_mem_unitaryGroup n)
  let ρ' : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ := U * ρ * Uᴴ
  have hρ' : IsDensityMatrix ρ' := h.density.conj_unitary hU
  have hur : upperRightBlock ρ' = (γ : ℂ) • Matrix.diagonal (hadamardN n *ᵥ ψ.ofLp) := by
    have hUeq : U = blockDiag (hadamardN n) (hadamardN n) := by
      ext ⟨a, x⟩ ⟨b, y⟩
      cases a <;> cases b <;> simp [U, blockDiag_apply, kroneckerMap_apply]
    rw [show ρ' = blockDiag (hadamardN n) (hadamardN n) * ρ *
        (blockDiag (hadamardN n) (hadamardN n))ᴴ by rw [← hUeq],
      upperRightBlock_blockDiag_mul_conjTranspose, (hadamardN_isHermitian n).eq,
      h.upperRight_eq, Matrix.mul_smul, Matrix.smul_mul,
      hadamardN_mul_pauliEncode_mul_hadamardN]
  have hterm (α : Fin n → Bool) :
      γ * ‖(hadamardN n *ᵥ ψ.ofLp) α‖ ≤
        ((ρ' (false, α) (false, α)).re + (ρ' (true, α) (true, α)).re) / 2 := by
    have hbd := norm_entry_le_sqrt_diag_mul hρ'.posSemidef (false, α) (true, α)
    have hentry : ρ' (false, α) (true, α) = (γ : ℂ) * (hadamardN n *ᵥ ψ.ofLp) α := by
      have := congrFun (congrFun hur α) α
      simpa [upperRightBlock_apply] using this
    have hnorm : ‖ρ' (false, α) (true, α)‖ = γ * ‖(hadamardN n *ᵥ ψ.ofLp) α‖ := by
      rw [hentry, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h.gamma_pos)]
    linarith [hbd.2.2.1, hbd.2.2.2]
  calc
    γ * hadamardL1Norm ψ = ∑ α : Fin n → Bool, γ * ‖(hadamardN n *ᵥ ψ.ofLp) α‖ := by
      rw [hadamardL1Norm, Finset.mul_sum]
    _ ≤ ∑ α : Fin n → Bool,
          ((ρ' (false, α) (false, α)).re + (ρ' (true, α) (true, α)).re) / 2 :=
      Finset.sum_le_sum fun α _ => hterm α
    _ = (ρ'.trace.re) / 2 := by
      rw [← Finset.sum_div]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool,
        Finset.sum_add_distrib, Complex.add_re, Complex.re_sum]
      ring
    _ = 1 / 2 := by rw [hρ'.trace_eq_one, Complex.one_re]

/-- **Theorem 1 (Upper bound of $\gamma$)** (`\label{ubg}`, `main.tex:220-223`):
for any nonzero $n$-qubit state $|\psi_S\rangle$ and any $\gamma$-NDME $\rho_S$ of $S(\psi_S)$,
$$\gamma \le \gamma_S = \frac{1}{2 \sum_\alpha |\langle \alpha | H^{\otimes n} | \psi_S \rangle|}.$$
-/
theorem theorem_gamma_upper_bound {n : ℕ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n} {γ : ℝ}
    (hψ : ψ ≠ 0) (h : IsNDME ρ (pauliEncode ψ) γ) :
    γ ≤ gammaBound ψ := by
  have hpos := hadamardL1Norm_pos_of_ne_zero hψ
  have hmul := gamma_mul_hadamardL1Norm_le_half h
  rw [gammaBound, ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Unit-state form of Theorem 1 (`\label{ubg}`, `main.tex:220-223`). -/
theorem theorem_gamma_upper_bound_of_norm_eq_one {n : ℕ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n} {γ : ℝ}
    (hψ : ‖ψ‖ = 1) (h : IsNDME ρ (pauliEncode ψ) γ) :
    γ ≤ gammaBound ψ :=
  theorem_gamma_upper_bound (fun h0 => by simp [h0] at hψ) h

/-! ### Tightness: explicit density matrix achieving $\gamma = \gamma_S$ -/

/-- The diagonalized optimal density matrix whose $(0,\alpha),(1,\alpha)$ blocks are rank-1
matrices matching the phase of $(H^{\otimes n}\psi)_\alpha$ with weight
$|(H^{\otimes n}\psi)_\alpha| / (2 \sum_\beta |(H^{\otimes n}\psi)_\beta|)$. -/
private noncomputable def optimalNDMEDiag {n : ℕ} (ψ : Qubits n) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  fun p q =>
    if p.2 = q.2 then
      let χ := (hadamardN n *ᵥ ψ.ofLp) p.2
      let w : ℂ := ((gammaBound ψ : ℝ) : ℂ)
      match p.1, q.1 with
      | false, false => w * (‖χ‖ : ℂ)
      | true, true => w * (‖χ‖ : ℂ)
      | false, true => w * χ
      | true, false => w * star χ
    else 0

/-- An explicit $(1+n)$-qubit density matrix $\rho_{\mathrm{opt}}(\psi)$ achieving the tight
upper bound $\gamma = \gamma_S$ of Theorem 1 for every nonzero $n$-qubit state $\psi$. -/
noncomputable def optimalNDME {n : ℕ} (ψ : Qubits n) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamardN n) * optimalNDMEDiag ψ *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamardN n)ᴴ

/-- **Tightness of Theorem 1**: for every nonzero $n$-qubit state $\psi$, `optimalNDME ψ` is a
valid `(gammaBound ψ)`-NDME of `pauliEncode ψ`. -/
theorem isNDME_optimalNDME {n : ℕ} {ψ : Qubits n} (hψ : ψ ≠ 0) :
    IsNDME (optimalNDME ψ) (pauliEncode ψ) (gammaBound ψ) := by
  have hL1 : 0 < hadamardL1Norm ψ := hadamardL1Norm_pos_of_ne_zero hψ
  have hg : 0 < gammaBound ψ := gammaBound_pos_of_ne_zero hψ
  let U : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
    (1 : Matrix Bool Bool ℂ) ⊗ₖ hadamardN n
  have hU : U ∈ unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
    kronecker_mem_unitary (one_mem _) (hadamardN_mem_unitaryGroup n)
  have hdiag_dm : IsDensityMatrix (optimalNDMEDiag ψ) := by
    refine ⟨?_, ?_⟩
    · let v (α : Fin n → Bool) : EuclideanSpace ℂ (Bool × (Fin n → Bool)) :=
        let χ := (hadamardN n *ᵥ ψ.ofLp) α
        WithLp.toLp 2 fun p =>
          if p.2 = α then
            let s : ℂ := ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ)
            if p.1 then (if ‖χ‖ = 0 then 0 else s * (star χ / (‖χ‖ : ℂ))) else s
          else 0
      have hsum : optimalNDMEDiag ψ = ∑ α : Fin n → Bool, pureState (v α) := by
        ext ⟨a, x⟩ ⟨b, y⟩
        rw [Matrix.sum_apply]
        by_cases hxy : x = y
        · subst hxy
          rw [Finset.sum_eq_single x (fun α _ hα => by
            simp [pureState_apply, v, Ne.symm hα]) (by simp)]
          set χ := (hadamardN n *ᵥ ψ.ofLp) x
          have hs2 : ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) *
              ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) =
              ((gammaBound ψ : ℝ) : ℂ) * (‖χ‖ : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (le_of_lt hg) (norm_nonneg _)),
              Complex.ofReal_mul]
          by_cases hχ : ‖(hadamardN n *ᵥ ψ.ofLp) x‖ = 0
          · have hχ0 : (hadamardN n *ᵥ ψ.ofLp) x = 0 := norm_eq_zero.mp hχ
            cases a <;> cases b <;>
              simp [optimalNDMEDiag, pureState_apply, v, hχ0]
          · have hχC : (‖χ‖ : ℂ) ≠ 0 := by exact_mod_cast hχ
            have hnorm_sq : (starRingEnd ℂ) χ * χ = (‖χ‖ : ℂ) * (‖χ‖ : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
              push_cast; rfl
            cases a <;> cases b
            · simp only [optimalNDMEDiag, pureState_apply, v, ↓reduceIte, Bool.false_eq_true,
                Complex.star_def, Complex.conj_ofReal]
              exact hs2.symm
            · simp only [optimalNDMEDiag, pureState_apply, v, ↓reduceIte, Bool.false_eq_true, hχ,
                map_mul, map_div₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
              calc
                ((gammaBound ψ : ℝ) : ℂ) * χ
                  = (((gammaBound ψ : ℝ) : ℂ) * (‖χ‖ : ℂ)) * (χ / (‖χ‖ : ℂ)) := by
                    field_simp [hχC]
                _ = (((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) *
                      ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ)) * (χ / (‖χ‖ : ℂ)) := by
                    rw [hs2]
                _ = ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) *
                      (((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) * (χ / (‖χ‖ : ℂ))) := by ring
            · simp only [optimalNDMEDiag, pureState_apply, v, ↓reduceIte, Bool.false_eq_true, hχ,
                Complex.star_def, Complex.conj_ofReal]
              calc
                ((gammaBound ψ : ℝ) : ℂ) * (starRingEnd ℂ) χ
                  = (((gammaBound ψ : ℝ) : ℂ) * (‖χ‖ : ℂ)) * ((starRingEnd ℂ) χ / (‖χ‖ : ℂ)) := by
                    field_simp [hχC]
                _ = (((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) *
                      ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ)) *
                      ((starRingEnd ℂ) χ / (‖χ‖ : ℂ)) := by
                    rw [hs2]
                _ = ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) * ((starRingEnd ℂ) χ / (‖χ‖ : ℂ)) *
                      ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) := by ring
            · simp only [optimalNDMEDiag, pureState_apply, v, ↓reduceIte, hχ, map_mul,
                map_div₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
              calc
                ((gammaBound ψ : ℝ) : ℂ) * (‖χ‖ : ℂ)
                  = (((gammaBound ψ : ℝ) : ℂ) * (‖χ‖ : ℂ)) *
                      (((starRingEnd ℂ) χ * χ) / ((‖χ‖ : ℂ) * (‖χ‖ : ℂ))) := by
                    rw [hnorm_sq, div_self (mul_ne_zero hχC hχC), mul_one]
                _ = (((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) *
                      ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ)) *
                      (((starRingEnd ℂ) χ * χ) / ((‖χ‖ : ℂ) * (‖χ‖ : ℂ))) := by
                    rw [hs2]
                _ = ((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) * ((starRingEnd ℂ) χ / (‖χ‖ : ℂ)) *
                      (((Real.sqrt (gammaBound ψ * ‖χ‖) : ℝ) : ℂ) * (χ / (‖χ‖ : ℂ))) := by ring
        · simp only [optimalNDMEDiag, hxy, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun α _ => ?_
          by_cases hx : x = α
          · subst hx; simp [pureState_apply, v, Ne.symm hxy]
          · simp [pureState_apply, v, hx]
      rw [hsum]
      exact Matrix.posSemidef_sum _ fun α _ => posSemidef_pureState (v α)
    · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool,
        optimalNDMEDiag, ↓reduceIte]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]
      change ((gammaBound ψ : ℝ) : ℂ) * (hadamardL1Norm ψ : ℂ) +
          ((gammaBound ψ : ℝ) : ℂ) * (hadamardL1Norm ψ : ℂ) = 1
      rw [← two_mul, ← mul_assoc, gammaBound]
      have h2ne : (2 * hadamardL1Norm ψ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by linarith)
      push_cast
      rw [mul_comm (2 : ℂ), mul_assoc, inv_mul_cancel₀ h2ne]
  refine ⟨hdiag_dm.conj_unitary hU, hg, ?_⟩
  have hUeq : U = blockDiag (hadamardN n) (hadamardN n) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    cases a <;> cases b <;> simp [U, blockDiag_apply, kroneckerMap_apply]
  have hur_diag : upperRightBlock (optimalNDMEDiag ψ) =
      ((gammaBound ψ : ℝ) : ℂ) • Matrix.diagonal (hadamardN n *ᵥ ψ.ofLp) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [upperRightBlock_apply, optimalNDMEDiag]
    · simp [upperRightBlock_apply, optimalNDMEDiag, hxy]
  calc
    upperRightBlock (optimalNDME ψ)
      = hadamardN n * upperRightBlock (optimalNDMEDiag ψ) * (hadamardN n)ᴴ := by
        rw [optimalNDME, show ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamardN n) =
            blockDiag (hadamardN n) (hadamardN n) from hUeq]
        exact upperRightBlock_blockDiag_mul_conjTranspose _ _ _
    _ = ((gammaBound ψ : ℝ) : ℂ) •
          (hadamardN n * Matrix.diagonal (hadamardN n *ᵥ ψ.ofLp) * hadamardN n) := by
        rw [hur_diag, (hadamardN_isHermitian n).eq, Matrix.mul_smul, Matrix.smul_mul]
    _ = ((gammaBound ψ : ℝ) : ℂ) • pauliEncode ψ := by
        rw [← hadamardN_mul_pauliEncode_mul_hadamardN, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hadamardN_mul_self, Matrix.one_mul, Matrix.mul_assoc, hadamardN_mul_self,
          Matrix.mul_one]

/-! ### Extremal bounds & examples (`main.tex:224`) -/

/-- For every unit state $|\psi\rangle$,
$1 \le \sum_\alpha |\langle\alpha|H^{\otimes n}|\psi\rangle| \le 2^{n/2}$, hence
$2^{-n/2-1} \le \gamma_S \le \frac{1}{2}$ (`main.tex:224`). -/
theorem hadamardL1Norm_bounds_of_norm_eq_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    1 ≤ hadamardL1Norm ψ ∧ hadamardL1Norm ψ ≤ Real.sqrt (2 ^ n) := by
  have hsq : ∑ α : Fin n → Bool, ‖(hadamardN n *ᵥ ψ.ofLp) α‖ ^ 2 = 1 := by
    have hn := norm_hadamardN_mulVec ψ
    rw [hψ] at hn
    have h2 : ‖WithLp.toLp 2 (hadamardN n *ᵥ ψ.ofLp)‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa [EuclideanSpace.norm_sq_eq] using h2
  constructor
  · have hle : ∑ α : Fin n → Bool, ‖(hadamardN n *ᵥ ψ.ofLp) α‖ ^ 2 ≤
        (hadamardL1Norm ψ) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    rw [hsq] at hle
    have hnn := hadamardL1Norm_nonneg ψ
    nlinarith
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin n → Bool => (1 : ℝ))
      (g := fun α : Fin n → Bool => ‖(hadamardN n *ᵥ ψ.ofLp) α‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat] at hcs
    rw [hsq, mul_one] at hcs
    calc
      hadamardL1Norm ψ = Real.sqrt (hadamardL1Norm ψ ^ 2) :=
        (Real.sqrt_sq (hadamardL1Norm_nonneg ψ)).symm
      _ ≤ Real.sqrt (2 ^ n) := Real.sqrt_le_sqrt hcs

theorem gammaBound_bounds_of_norm_eq_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (2 * Real.sqrt (2 ^ n))⁻¹ ≤ gammaBound ψ ∧ gammaBound ψ ≤ 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := hadamardL1Norm_bounds_of_norm_eq_one hψ
  constructor
  · rw [gammaBound]
    exact inv_anti₀ (by linarith) (by linarith)
  · rw [gammaBound, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)

/-- Example (`main.tex:224`): for $|\psi_S\rangle = |0\rangle^{\otimes n}$,
$\gamma_S = 2^{-n/2 - 1} = (2 \cdot 2^{n/2})^{-1}$. -/
theorem gammaBound_ket_zero (n : ℕ) :
    gammaBound (ket (0 : Fin n → Bool)) = (2 * Real.sqrt (2 ^ n))⁻¹ := by
  unfold gammaBound hadamardL1Norm
  congr 2
  rw [hadamardN_mulVec_ket_zero]
  simp only [plusState_apply, Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpos : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
  rw [← div_eq_mul_inv, div_eq_iff (ne_of_gt hpos), Real.mul_self_sqrt (by positivity)]

/-- Example (`main.tex:224`): $\rho_S = 2^{-n-1}(I + X) \otimes I_n$ is a valid
$2^{-n/2-1}$-NDME of `pauliEncode (ket 0)`. -/
theorem isNDME_ket_zero_optimal (n : ℕ) :
    IsNDME
      ((((2 : ℝ) ^ (n + 1))⁻¹ : ℂ) •
        (((1 : Matrix Bool Bool ℂ) + pauliX) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
      (pauliEncode (ket (0 : Fin n → Bool)))
      ((2 * Real.sqrt (2 ^ n))⁻¹) := by
  have hplus : (1 : Matrix Bool Bool ℂ) + pauliX = (2 : ℝ) • pureState plusQubit := by
    ext a b
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = 2⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    cases a <;> cases b <;>
      simp [pureState_apply, plusQubit_apply, Complex.real_smul, Complex.conj_ofReal, h2]
  refine ⟨⟨?_, ?_⟩, by positivity, ?_⟩
  · have hpsd1 : ((1 : Matrix Bool Bool ℂ) + pauliX).PosSemidef := by
      rw [hplus]
      exact (posSemidef_pureState plusQubit).smul (by norm_num : (0 : ℝ) ≤ 2)
    have hpsd : (((1 : Matrix Bool Bool ℂ) + pauliX) ⊗ₖ
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).PosSemidef :=
      hpsd1.kronecker Matrix.PosSemidef.one
    have hsmul :
        ((((2 : ℝ) ^ (n + 1))⁻¹ : ℂ) •
          (((1 : Matrix Bool Bool ℂ) + pauliX) ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) =
        (((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) •
          (((1 : Matrix Bool Bool ℂ) + pauliX) ⊗ₖ
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
      ext p q
      simp [Complex.real_smul]
    rw [hsmul]
    exact hpsd.smul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹)
  · rw [Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_add, Matrix.trace_one,
      Matrix.trace_one]
    have htrX : pauliX.trace = 0 := by simp [Matrix.trace]
    rw [htrX, add_zero, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hne : ((2 : ℂ) ^ (n + 1)) ≠ 0 := by positivity
    push_cast
    rw [← pow_succ', inv_mul_cancel₀ hne]
  · ext y z
    rw [pauliEncode_ket, pauliXPow_zero]
    simp only [upperRightBlock_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.add_apply,
      Matrix.one_apply, pauliX_apply, Bool.false_eq_true, Bool.not_true, ↓reduceIte, zero_add,
      one_mul, smul_eq_mul]
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte, mul_one]
      have hsq : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) = (2 ^ n : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast; rfl
      have hpos : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
      have hne : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
      push_cast
      rw [pow_succ', ← hsq]
      field_simp [hne]
    · simp [hyz]

/-- Example (`main.tex:224`): for $|\psi_S\rangle = |+\rangle^{\otimes n}$, $\gamma_S = 1/2$. -/
theorem gammaBound_plusState (n : ℕ) : gammaBound (plusState n) = 1 / 2 := by
  unfold gammaBound hadamardL1Norm
  rw [hadamardN_mulVec_plusState]
  have hsum : ∑ α : Fin n → Bool, ‖(ket (0 : Fin n → Bool)).ofLp α‖ = 1 := by
    rw [Finset.sum_eq_single (0 : Fin n → Bool) (fun α _ hα => by simp [ket_apply, hα]) (by simp)]
    simp [ket_apply]
  rw [hsum]
  norm_num

/-! ### Upper bounds on $\eta$ for PQC operations (`main.tex:226-227`) -/

/-- **Upper bound on $\eta$ from Theorem 1** (`main.tex:226-227`):
if $\mathcal{C}$ is an $\eta$-PQC implementation of $V$, then for every nonzero state
$|\psi_0\rangle$,
$\eta \sum_\alpha |\langle\alpha|H^{\otimes n} V|\psi_0\rangle| \le
\sum_\alpha |\langle\alpha|H^{\otimes n}|\psi_0\rangle|$. -/
theorem eta_mul_hadamardL1Norm_le {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η : ℝ}
    (hC : IsPQCOp C V η) {ψ₀ : Qubits n} (hψ₀ : ψ₀ ≠ 0) :
    η * hadamardL1Norm (WithLp.toLp 2 (V *ᵥ ψ₀.ofLp)) ≤ hadamardL1Norm ψ₀ := by
  have hopt := isNDME_optimalNDME hψ₀
  have hout := hC.apply_pauliEncode hopt
  have hle := gamma_mul_hadamardL1Norm_le_half hout
  have hpos := hadamardL1Norm_pos_of_ne_zero hψ₀
  have hmul : gammaBound ψ₀ * (2 * hadamardL1Norm ψ₀) = 1 := by
    rw [gammaBound, inv_mul_cancel₀ (ne_of_gt (by linarith))]
  nlinarith

theorem eta_le_gammaBound_div {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η : ℝ}
    (hC : IsPQCOp C V η) {ψ₀ : Qubits n} (hψ₀ : ψ₀ ≠ 0)
    (hVψ₀ : WithLp.toLp 2 (V *ᵥ ψ₀.ofLp) ≠ 0) :
    η ≤ gammaBound (WithLp.toLp 2 (V *ᵥ ψ₀.ofLp)) / gammaBound ψ₀ := by
  have h1 := eta_mul_hadamardL1Norm_le hC hψ₀
  have hpos1 := hadamardL1Norm_pos_of_ne_zero hVψ₀
  unfold gammaBound
  rw [div_eq_mul_inv, inv_inv]
  have hdiv : η ≤ hadamardL1Norm ψ₀ / hadamardL1Norm (WithLp.toLp 2 (V *ᵥ ψ₀.ofLp)) :=
    (le_div_iff₀ hpos1).mpr h1
  calc
    η ≤ hadamardL1Norm ψ₀ / hadamardL1Norm (WithLp.toLp 2 (V *ᵥ ψ₀.ofLp)) := hdiv
    _ = (2 * hadamardL1Norm (WithLp.toLp 2 (V *ᵥ ψ₀.ofLp)))⁻¹ * (2 * hadamardL1Norm ψ₀) := by
      field_simp [ne_of_gt hpos1]

/-- Any PQC operation preserving $\sum_\alpha |\langle\alpha|H^{\otimes n}|\psi_0\rangle|$ on some
nonzero state $|\psi_0\rangle$ satisfies $\eta \le 1$ (`main.tex:226-227`). -/
theorem eta_le_one_of_preserves_hadamardL1 {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η : ℝ}
    (hC : IsPQCOp C V η) {ψ₀ : Qubits n} (hψ₀ : ψ₀ ≠ 0)
    (hpres : hadamardL1Norm (WithLp.toLp 2 (V *ᵥ ψ₀.ofLp)) = hadamardL1Norm ψ₀) :
    η ≤ 1 := by
  have h1 := eta_mul_hadamardL1Norm_le hC hψ₀
  rw [hpres] at h1
  have hpos := hadamardL1Norm_pos_of_ne_zero hψ₀
  nlinarith

/-- Optimality of $\eta = 1/\sqrt{2}$ for the single-qubit Hadamard gate (`main.tex:227, 326`):
any PQC implementation of $H$ satisfies $\eta \le 1/\sqrt{2}$. -/
theorem eta_le_inv_sqrt_two_of_hadamard {C : BlockDiagChannel (Fin 1 → Bool)} {η : ℝ}
    (hC : IsPQCOp C (hadamardN 1) η) :
    η ≤ (Real.sqrt 2)⁻¹ := by
  have hψ₀ : plusState 1 ≠ 0 := fun h0 => by
    have := norm_plusState 1
    simp [h0] at this
  have h1 := eta_mul_hadamardL1Norm_le hC hψ₀
  have hV : WithLp.toLp 2 (hadamardN 1 *ᵥ (plusState 1).ofLp) = ket (0 : Fin 1 → Bool) := by
    ext x
    exact congrFun (hadamardN_mulVec_plusState 1) x
  rw [hV] at h1
  have hL_plus : hadamardL1Norm (plusState 1) = 1 := by
    have hg := gammaBound_plusState 1
    rw [gammaBound] at hg
    have hinv : (2 * hadamardL1Norm (plusState 1))⁻¹ = 2⁻¹ := by simpa [one_div] using hg
    have := inv_injective hinv
    linarith
  have hL_zero : hadamardL1Norm (ket (0 : Fin 1 → Bool)) = Real.sqrt 2 := by
    have hg := gammaBound_ket_zero 1
    rw [gammaBound] at hg
    simp only [pow_one] at hg
    have := inv_injective hg
    linarith
  rw [hL_plus, hL_zero] at h1
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [← one_div]
  exact (le_div_iff₀ hpos).mpr h1

end Papers.arxiv_2412_03109
