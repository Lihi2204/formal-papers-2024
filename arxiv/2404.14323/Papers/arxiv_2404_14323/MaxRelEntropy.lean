module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v1),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2404_14323.SDP
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Classical-Quantum Additivity, Maximum Relative Entropy of Coherence, and Min-Entropy

Formalization of:
1. Convex linearity of the robustness of coherence on classical-quantum states
   $C_R(\sum_j p_j |j\rangle\langle j| \otimes \sigma_j) = \sum_j p_j C_R(\sigma_j)$ and
   computational-basis product invariance $C_R(|j\rangle\langle j| \otimes \sigma) = C_R(\sigma)$.
2. Extended-real maximum relative entropy $D_{\max}(\rho \| \sigma) \in [-\infty, \infty]$ and
   maximum relative entropy of coherence
   $C_{\max}(\rho) = \inf_{\sigma \in \mathcal{I}} D_{\max}(\rho \| \sigma) =
   \log_2(1 + C_R(\rho))$, together with faithfulness, dimension bounds, and MIO monotonicity.
3. Quantum min-entropy $S_{\min}(\rho) = -D_{\max}(\rho \| I)$ and its finiteness and dimension
   bounds on density matrices.

## Main declarations

- `Papers.arxiv_2404_14323.robustnessOfCoherence_cq_sum`
- `Papers.arxiv_2404_14323.robustnessOfCoherence_stdBasis_kronecker`
- `Papers.arxiv_2404_14323.maxRelEntropy`, `Papers.arxiv_2404_14323.maxRelEntropyCoherence`
- `Papers.arxiv_2404_14323.coe_maxRelEntropyCoherence`,
  `Papers.arxiv_2404_14323.coe_maxRelEntropyCoherence_le_maxRelEntropy`
- `Papers.arxiv_2404_14323.maxRelEntropyCoherence_eq_log_two_one_add`
- `Papers.arxiv_2404_14323.maxRelEntropyCoherence_eq_zero_iff`
- `Papers.arxiv_2404_14323.maxRelEntropyCoherence_maxCoherentState`
- `Papers.arxiv_2404_14323.maxRelEntropyCoherence_map_le_of_isMIO`
- `Papers.arxiv_2404_14323.minEntropy`, `Papers.arxiv_2404_14323.coe_neg_minEntropy`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v1`), Section IV (lines 499,
  529–530), Appendix B (Definition 3 `\label{def: entropy_co}`, lines 666–674), and Appendix D
  (Lemma S7 `\label{lem: roc_ensemble}`, lines 828–837).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Classical-quantum additivity and product invariance of $C_R$ -/

section ClassicalQuantumRobustness

/-- Convex linearity of the robustness of coherence on classical-quantum states:
$$C_R\left(\sum_{j} p_j |j\rangle\langle j| \otimes \sigma_j\right) = \sum_{j} p_j C_R(\sigma_j).$$
-/
theorem robustnessOfCoherence_cq_sum {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq κ] [DecidableEq n]
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (σ : κ → CStarMatrix n n ℂ) (hσ : ∀ j, CStarMatrix.IsDensityMatrix (σ j)) :
    robustnessOfCoherence
        (∑ j : κ, p j • CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
            CStarMatrix.ofMatrix.symm (σ j))) =
      ∑ j : κ, p j * robustnessOfCoherence (σ j) := by
  let Γ : CStarMatrix (κ × n) (κ × n) ℂ :=
    ∑ j : κ, p j • CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
        CStarMatrix.ofMatrix.symm (σ j))
  have hterm_dens (j : κ) :
      CStarMatrix.IsDensityMatrix
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
            CStarMatrix.ofMatrix.symm (σ j))) := by
    rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
      CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
    exact ⟨(CStarMatrix.nonneg_iff_posSemidef.mp (CStarMatrix.stdBasis_diag_nonneg j)).kronecker
      (CStarMatrix.nonneg_iff_posSemidef.mp (hσ j).nonneg),
      by rw [← CStarMatrix.trace_def, ← CStarMatrix.trace_def,
        (CStarMatrix.isDensityMatrix_pure_stdBasis j).trace_eq_one, (hσ j).trace_eq_one, mul_one]⟩
  have hΓ_dens : CStarMatrix.IsDensityMatrix Γ := by
    rw [CStarMatrix.isDensityMatrix_iff]
    refine ⟨Finset.sum_nonneg fun j _ ↦ smul_nonneg (hp j) (hterm_dens j).nonneg, ?_⟩
    dsimp only [Γ]
    rw [trace_sum]
    have htr_j (j : κ) : CStarMatrix.trace (p j • CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
          CStarMatrix.ofMatrix.symm (σ j))) = (p j : ℂ) := by
      rw [trace_real_smul, (hterm_dens j).trace_eq_one, mul_one]
    rw [Finset.sum_congr rfl fun j _ ↦ htr_j j, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  refine le_antisymm ?_ ?_
  · have hstep (s : κ → ℝ) (hs : ∀ j, s j ∈ robustnessFeasibleSet (σ j)) :
        robustnessOfCoherence Γ ≤ ∑ j : κ, p j * s j := by
      choose τ hτ hδ using fun j ↦ (hs j).2
      have hs0 : ∀ j, 0 ≤ s j := fun j ↦ (hs j).1
      set S_tot : ℝ := ∑ j : κ, p j * s j
      have hS_nonneg : 0 ≤ S_tot := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hs0 j)
      refine robustnessOfCoherence_le_of_mem ⟨hS_nonneg, ?_⟩
      by_cases hS0 : S_tot = 0
      · refine ⟨Γ, hΓ_dens, ?_⟩
        rw [hS0, add_zero, inv_one, one_smul, zero_smul, add_zero]
        have hinc_all : ∀ j : κ, p j ≠ 0 → IsIncoherentState (σ j) := by
          intro j hpj
          have hmul0 : p j * s j = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hp k) (hs0 k)).mp
              hS0 j (Finset.mem_univ j)
          have hsj0 : s j = 0 := (mul_eq_zero.mp hmul0).resolve_left hpj
          have hδj := hδ j
          rw [hsj0] at hδj
          simpa using hδj
        rw [isIncoherentState_iff_offDiag]
        refine ⟨hΓ_dens, fun a b hab ↦ ?_⟩
        simp only [Γ, CStarMatrix.sum_apply, CStarMatrix.smul_apply, Complex.real_smul,
          CStarMatrix.ofMatrix_apply, Matrix.kroneckerMap_apply, CStarMatrix.stdBasis_def,
          CStarMatrix.ofMatrix.symm_apply_apply, Matrix.single_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hpj : p j = 0
        · simp [hpj]
        · by_cases ha1 : a.1 = j <;> by_cases hb1 : b.1 = j
          · have ha2b2 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext (ha1.trans hb1.symm) h)
            have hoff := ((isIncoherentState_iff_offDiag _).mp (hinc_all j hpj)).2 a.2 b.2 ha2b2
            simp [ha1, hb1, hoff]
          · simp [Ne.symm hb1]
          · simp [Ne.symm ha1]
          · simp [Ne.symm ha1]
      · have hS_pos : 0 < S_tot := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
        let τ_tot : CStarMatrix (κ × n) (κ × n) ℂ :=
          ∑ j : κ, (p j * s j / S_tot) • CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
              CStarMatrix.ofMatrix.symm (τ j))
        have hτ_term (j : κ) :
            CStarMatrix.IsDensityMatrix
              (CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
                  CStarMatrix.ofMatrix.symm (τ j))) := by
          rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
            CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.trace_ofMatrix,
            Matrix.trace_kronecker]
          exact ⟨(CStarMatrix.nonneg_iff_posSemidef.mp
              (CStarMatrix.stdBasis_diag_nonneg j)).kronecker
            (CStarMatrix.nonneg_iff_posSemidef.mp (hτ j).nonneg),
            by rw [← CStarMatrix.trace_def, ← CStarMatrix.trace_def,
              (CStarMatrix.isDensityMatrix_pure_stdBasis j).trace_eq_one,
              (hτ j).trace_eq_one, mul_one]⟩
        have hτ_dens : CStarMatrix.IsDensityMatrix τ_tot := by
          rw [CStarMatrix.isDensityMatrix_iff]
          refine ⟨Finset.sum_nonneg fun j _ ↦
            smul_nonneg (div_nonneg (mul_nonneg (hp j) (hs0 j)) (le_of_lt hS_pos))
              (hτ_term j).nonneg, ?_⟩
          dsimp only [τ_tot]
          rw [trace_sum]
          have htr_τ (j : κ) : CStarMatrix.trace ((p j * s j / S_tot) • CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
                CStarMatrix.ofMatrix.symm (τ j))) = ((p j * s j / S_tot : ℝ) : ℂ) := by
            rw [trace_real_smul, (hτ_term j).trace_eq_one, mul_one]
          rw [Finset.sum_congr rfl fun j _ ↦ htr_τ j, ← Complex.ofReal_sum, ← Finset.sum_div,
            div_self (ne_of_gt hS_pos), Complex.ofReal_one]
        refine ⟨τ_tot, hτ_dens, ?_⟩
        rw [isIncoherentState_iff_offDiag]
        refine ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
          ⟨smul_nonneg (inv_nonneg.mpr (by linarith))
              (add_nonneg hΓ_dens.nonneg (smul_nonneg hS_nonneg hτ_dens.nonneg)),
            by rw [trace_real_smul, trace_add, trace_real_smul, hΓ_dens.trace_eq_one,
                 hτ_dens.trace_eq_one, mul_one]
               change (((1 + S_tot)⁻¹ : ℝ) : ℂ) * ((1 : ℝ) + (S_tot : ℝ)) = 1
               rw [← Complex.ofReal_add, ← Complex.ofReal_mul,
                 inv_mul_cancel₀ (by linarith), Complex.ofReal_one]⟩,
          fun a b hab ↦ ?_⟩
        simp only [Γ, τ_tot, CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.sum_apply,
          Complex.real_smul, CStarMatrix.ofMatrix_apply, Matrix.kroneckerMap_apply,
          CStarMatrix.stdBasis_def, CStarMatrix.ofMatrix.symm_apply_apply, Matrix.single_apply,
          mul_eq_zero]
        right
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases ha1 : a.1 = j <;> by_cases hb1 : b.1 = j
        · have ha2b2 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext (ha1.trans hb1.symm) h)
          have hoff := ((isIncoherentState_iff_offDiag _).mp (hδ j)).2 a.2 b.2 ha2b2
          simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, Complex.real_smul,
            mul_eq_zero] at hoff
          have h1s_ne : (((1 + s j)⁻¹ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith [hs0 j]))
          have hsum0 : σ j a.2 b.2 + (s j : ℂ) * τ j a.2 b.2 = 0 := hoff.resolve_left h1s_ne
          simp only [ha1, hb1, and_self, ↓reduceIte, one_mul]
          change ((p j : ℂ)) * σ j a.2 b.2 +
            ((S_tot : ℂ)) * (((p j * s j / S_tot : ℝ) : ℂ) * τ j a.2 b.2) = 0
          have hcoeff : ((S_tot : ℂ)) * (((p j * s j / S_tot : ℝ) : ℂ) * τ j a.2 b.2) =
              ((p j : ℂ)) * ((s j : ℂ) * τ j a.2 b.2) := by
            rw [Complex.ofReal_div, Complex.ofReal_mul]
            have hSne : (S_tot : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS_pos)
            field_simp [hSne]
          rw [hcoeff, ← mul_add, hsum0, mul_zero]
        · simp [Ne.symm hb1]
        · simp [Ne.symm ha1]
        · simp [Ne.symm ha1]
    exact hstep (fun j ↦ robustnessOfCoherence (σ j))
      fun j ↦ robustnessOfCoherence_mem_robustnessFeasibleSet (hσ j)
  · refine le_csInf (robustnessFeasibleSet_nonempty hΓ_dens) ?_
    rintro s ⟨hs0, τ, hτ, hδ⟩
    have hblock_le (j : κ) : p j * robustnessOfCoherence (σ j) ≤
        s * (CStarMatrix.trace (diagBlock τ j)).re := by
      have hτj_nonneg : 0 ≤ diagBlock τ j := diagBlock_nonneg hτ.nonneg j
      have hτj_tr_nonneg : 0 ≤ (CStarMatrix.trace (diagBlock τ j)).re :=
        (trace_re_nonneg_of_nonneg hτj_nonneg).1
      by_cases hpj : p j = 0
      · simp [hpj, mul_nonneg hs0 hτj_tr_nonneg]
      · have hpj_pos : 0 < p j := lt_of_le_of_ne (hp j) (Ne.symm hpj)
        have hΓj : diagBlock Γ j = p j • σ j := by
          ext a b
          simp only [Γ, diagBlock_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
            Complex.real_smul, CStarMatrix.ofMatrix_apply, Matrix.kroneckerMap_apply,
            CStarMatrix.stdBasis_def, CStarMatrix.ofMatrix.symm_apply_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        set qj : ℝ := (CStarMatrix.trace (diagBlock τ j)).re
        have hqj_im : (CStarMatrix.trace (diagBlock τ j)).im = 0 :=
          (trace_re_nonneg_of_nonneg hτj_nonneg).2
        have hqj_eq : CStarMatrix.trace (diagBlock τ j) = (qj : ℂ) :=
          Complex.ext rfl hqj_im
        by_cases hqj0 : qj = 0
        · have hτj_zero : diagBlock τ j = 0 :=
            eq_zero_of_nonneg_of_trace_eq_zero hτj_nonneg
              (by rw [hqj_eq, hqj0, Complex.ofReal_zero])
          have hσj_inc : IsIncoherentState (σ j) := by
            rw [isIncoherentState_iff_offDiag]
            refine ⟨hσ j, fun a b hab ↦ ?_⟩
            have hoff := ((isIncoherentState_iff_offDiag _).mp hδ).2 (j, a) (j, b)
              (fun h ↦ hab (Prod.mk.inj h).2)
            simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, Complex.real_smul,
              mul_eq_zero] at hoff
            have h1s_ne : (((1 + s)⁻¹ : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith))
            have hsum0 := hoff.resolve_left h1s_ne
            change Γ (j, a) (j, b) + (s : ℂ) * τ (j, a) (j, b) = 0 at hsum0
            have hΓab : Γ (j, a) (j, b) = (p j : ℂ) * σ j a b := by
              have h := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) hΓj
              simpa [Complex.real_smul] using h
            have hτab : τ (j, a) (j, b) = 0 := by
              have h := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) hτj_zero
              simpa using h
            rw [hΓab, hτab, mul_zero, add_zero, mul_eq_zero] at hsum0
            exact hsum0.resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hpj_pos))
          rw [robustnessOfCoherence_eq_zero_of_isIncoherentState hσj_inc, mul_zero, hqj0, mul_zero]
        · have hqj_pos : 0 < qj := lt_of_le_of_ne hτj_tr_nonneg (Ne.symm hqj0)
          set sj : ℝ := s * qj / p j
          have hsj_nonneg : 0 ≤ sj :=
            div_nonneg (mul_nonneg hs0 (le_of_lt hqj_pos)) (le_of_lt hpj_pos)
          set τj : CStarMatrix n n ℂ := qj⁻¹ • diagBlock τ j
          have hτj_dens : CStarMatrix.IsDensityMatrix τj := by
            rw [CStarMatrix.isDensityMatrix_iff]
            refine ⟨smul_nonneg (inv_nonneg.mpr (le_of_lt hqj_pos)) hτj_nonneg, ?_⟩
            dsimp [τj]
            rw [trace_real_smul, hqj_eq, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (ne_of_gt hqj_pos), Complex.ofReal_one]
          have hδj : IsIncoherentState (((1 + sj)⁻¹ : ℝ) • (σ j + sj • τj)) := by
            rw [isIncoherentState_iff_offDiag]
            refine ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
              ⟨smul_nonneg (inv_nonneg.mpr (by linarith))
                  (add_nonneg (hσ j).nonneg (smul_nonneg hsj_nonneg hτj_dens.nonneg)),
                by rw [trace_real_smul, trace_add, trace_real_smul, (hσ j).trace_eq_one,
                     hτj_dens.trace_eq_one, mul_one]
                   change (((1 + sj)⁻¹ : ℝ) : ℂ) * ((1 : ℝ) + (sj : ℝ)) = 1
                   rw [← Complex.ofReal_add, ← Complex.ofReal_mul,
                     inv_mul_cancel₀ (by linarith), Complex.ofReal_one]⟩,
              fun a b hab ↦ ?_⟩
            have hoff := ((isIncoherentState_iff_offDiag _).mp hδ).2 (j, a) (j, b)
              (fun h ↦ hab (Prod.mk.inj h).2)
            simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, Complex.real_smul,
              mul_eq_zero] at hoff
            have h1s_ne : (((1 + s)⁻¹ : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith))
            have hsum0 := hoff.resolve_left h1s_ne
            change Γ (j, a) (j, b) + (s : ℂ) * τ (j, a) (j, b) = 0 at hsum0
            have hΓab : Γ (j, a) (j, b) = (p j : ℂ) * σ j a b := by
              have h := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) hΓj
              simpa [Complex.real_smul] using h
            rw [hΓab] at hsum0
            simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, Complex.real_smul,
              mul_eq_zero]
            right
            have hcoeff : ((sj : ℂ)) * τj a b =
                ((p j : ℂ))⁻¹ * ((s : ℂ) * τ (j, a) (j, b)) := by
              dsimp [sj, τj]
              rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
              have hq_ne : (qj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hqj_pos)
              have hp_ne : (p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpj_pos)
              field_simp [hq_ne, hp_ne]
            rw [hcoeff]
            have hmul_p := congrArg (fun z : ℂ ↦ ((p j : ℂ))⁻¹ * z) hsum0
            have hp_ne : (p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpj_pos)
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul, mul_zero] at hmul_p
            exact hmul_p
          have hmem : sj ∈ robustnessFeasibleSet (σ j) := ⟨hsj_nonneg, τj, hτj_dens, hδj⟩
          have hle_sj := robustnessOfCoherence_le_of_mem hmem
          have hmul := mul_le_mul_of_nonneg_left hle_sj (le_of_lt hpj_pos)
          have hp_sj : p j * sj = s * qj := by
            dsimp [sj]; field_simp [ne_of_gt hpj_pos]
          linarith
    have htr_sum : ∑ j : κ, (CStarMatrix.trace (diagBlock τ j)).re = 1 := by
      have htot : CStarMatrix.trace τ = ∑ j : κ, CStarMatrix.trace (diagBlock τ j) := by
        rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [CStarMatrix.trace_def, Matrix.trace]
        rfl
      have hre := congrArg Complex.re htot
      rw [hτ.trace_eq_one, Complex.one_re, Complex.re_sum] at hre
      exact hre.symm
    calc ∑ j : κ, p j * robustnessOfCoherence (σ j)
        ≤ ∑ j : κ, s * (CStarMatrix.trace (diagBlock τ j)).re :=
          Finset.sum_le_sum fun j _ ↦ hblock_le j
      _ = s * ∑ j : κ, (CStarMatrix.trace (diagBlock τ j)).re := (Finset.mul_sum _ _ _).symm
      _ = s := by rw [htr_sum, mul_one]

/-- Invariance of the robustness of coherence under tensoring with a computational basis state:
$$C_R(|j\rangle\langle j| \otimes \sigma) = C_R(\sigma).$$ -/
theorem robustnessOfCoherence_stdBasis_kronecker {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq κ] [DecidableEq n] (j : κ)
    {σ : CStarMatrix n n ℂ} (hσ : CStarMatrix.IsDensityMatrix σ) :
    robustnessOfCoherence
        (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
            CStarMatrix.ofMatrix.symm σ)) =
      robustnessOfCoherence σ := by
  have hmul := one_add_robustnessOfCoherence_kronecker
    (CStarMatrix.isDensityMatrix_pure_stdBasis j) hσ
  rw [robustnessOfCoherence_eq_zero_of_isIncoherentState (isIncoherentState_stdBasis j)] at hmul
  linarith

end ClassicalQuantumRobustness

/-! ### 2. Maximum relative entropy and maximum relative entropy of coherence $C_{\max}(\rho)$ -/

section MaxRelEntropy

/-- The extended-real maximum relative entropy
$$D_{\max}(\rho \| \sigma) = \inf \{\lambda \in \mathbb{R} \mid \rho \le 2^\lambda \sigma\}
\in [-\infty, \infty],$$
taking the value $\top$ whenever no real $\lambda$ satisfies $\rho \le 2^\lambda \sigma$. -/
def maxRelEntropy {n : Type*} [Fintype n] (ρ σ : CStarMatrix n n ℂ) : EReal :=
  sInf (((↑) : ℝ → EReal) '' { lam : ℝ | ρ ≤ ((2 : ℝ) ^ lam) • σ })

/-- Definitional unfolding of `maxRelEntropy`. -/
theorem maxRelEntropy_def {n : Type*} [Fintype n] (ρ σ : CStarMatrix n n ℂ) :
    maxRelEntropy ρ σ = sInf (((↑) : ℝ → EReal) '' { lam : ℝ | ρ ≤ ((2 : ℝ) ^ lam) • σ }) := rfl

/-- `maxRelEntropy ρ σ` is infinite ($\top$) if and only if no real $\lambda$ satisfies
$\rho \le 2^\lambda \sigma$. -/
@[simp] theorem maxRelEntropy_eq_top_iff {n : Type*} [Fintype n]
    (ρ σ : CStarMatrix n n ℂ) :
    maxRelEntropy ρ σ = ⊤ ↔ ¬ ∃ lam : ℝ, ρ ≤ ((2 : ℝ) ^ lam) • σ := by
  rw [maxRelEntropy_def]
  refine ⟨fun htop ⟨lam, hlam⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hle : sInf (((↑) : ℝ → EReal) '' { x : ℝ | ρ ≤ ((2 : ℝ) ^ x) • σ }) ≤ (lam : EReal) :=
      sInf_le ⟨lam, hlam, rfl⟩
    rw [htop, top_le_iff] at hle
    exact EReal.coe_ne_top lam hle
  · have hemp : { x : ℝ | ρ ≤ ((2 : ℝ) ^ x) • σ } = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ hnot ⟨lam, hlam⟩
    rw [hemp, Set.image_empty, sInf_empty]

/-- For density matrices $\rho$ and $\sigma$, the maximum relative entropy is nonnegative:
$0 \le D_{\max}(\rho \| \sigma)$. -/
theorem maxRelEntropy_nonneg {n : Type*} [Fintype n]
    {ρ σ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (hσ : CStarMatrix.IsDensityMatrix σ) :
    0 ≤ maxRelEntropy ρ σ := by
  rw [maxRelEntropy_def]
  refine le_sInf ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rw [EReal.coe_nonneg]
  have htr_diff : 0 ≤ (CStarMatrix.trace (((2 : ℝ) ^ lam) • σ - ρ)).re :=
    (trace_re_nonneg_of_nonneg (sub_nonneg.mpr hlam)).1
  rw [trace_sub, Complex.sub_re, hρ.trace_eq_one, Complex.one_re, trace_real_smul,
    hσ.trace_eq_one, mul_one, Complex.ofReal_re] at htr_diff
  by_contra hlt
  push Not at hlt
  have hlt1 : (2 : ℝ) ^ lam < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hlt
  linarith

/-- The maximum relative entropy of coherence
$$C_{\max}(\rho) = \inf_{\sigma \in \mathcal{I}} D_{\max}(\rho \| \sigma),$$
defined via the extended-real infimum over incoherent states and projected to $\mathbb{R}$. -/
def maxRelEntropyCoherence {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) : ℝ :=
  (sInf { r : EReal | ∃ σ : CStarMatrix n n ℂ,
    IsIncoherentState σ ∧ r = maxRelEntropy ρ σ }).toReal

/-- Definitional unfolding of `maxRelEntropyCoherence`. -/
theorem maxRelEntropyCoherence_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    maxRelEntropyCoherence ρ =
      (sInf { r : EReal | ∃ σ : CStarMatrix n n ℂ,
        IsIncoherentState σ ∧ r = maxRelEntropy ρ σ }).toReal := rfl

/-- For every density matrix $\rho$, the extended-real infimum defining $C_{\max}(\rho)$ is finite
and equals the coercion of `maxRelEntropyCoherence ρ`. -/
theorem coe_maxRelEntropyCoherence {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ((maxRelEntropyCoherence ρ : ℝ) : EReal) =
      sInf { r : EReal | ∃ σ : CStarMatrix n n ℂ,
        IsIncoherentState σ ∧ r = maxRelEntropy ρ σ } := by
  set T : Set EReal := { r : EReal | ∃ σ : CStarMatrix n n ℂ,
    IsIncoherentState σ ∧ r = maxRelEntropy ρ σ }
  have h0_le : (0 : EReal) ≤ sInf T := by
    refine le_sInf ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact maxRelEntropy_nonneg hρ hσ.1
  have hne_bot : sInf T ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h0_le)
  have : Nonempty n := hρ.nonempty
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := Real.logb 2 (Fintype.card n)
  have hdom : ρ ≤ ((2 : ℝ) ^ c) • dephasingChannel n ρ := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos]
    exact le_card_smul_dephasingChannel_of_nonneg hρ.nonneg
  have hle_dmax : sInf T ≤ maxRelEntropy ρ (dephasingChannel n ρ) :=
    sInf_le ⟨dephasingChannel n ρ, isIncoherentState_dephasingChannel hρ, rfl⟩
  have hdmax_le_c : maxRelEntropy ρ (dephasingChannel n ρ) ≤ (c : EReal) := by
    rw [maxRelEntropy_def]
    exact sInf_le ⟨c, hdom, rfl⟩
  have hle_c : sInf T ≤ (c : EReal) := hle_dmax.trans hdmax_le_c
  have hne_top : sInf T ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle_c (EReal.coe_lt_top c))
  rw [maxRelEntropyCoherence_def]
  change ((sInf T).toReal : EReal) = sInf T
  generalize sInf T = x at hne_top hne_bot ⊢
  lift x to ℝ using ⟨hne_top, hne_bot⟩
  rfl

/-- Every incoherent state $\sigma \in \mathcal{I}$ yields an upper bound
$C_{\max}(\rho) \le D_{\max}(\rho \| \sigma)$ in $\overline{\mathbb{R}}$, including when
$D_{\max}(\rho \| \sigma) = \top$. -/
theorem coe_maxRelEntropyCoherence_le_maxRelEntropy {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) (hσ : IsIncoherentState σ) :
    ((maxRelEntropyCoherence ρ : ℝ) : EReal) ≤ maxRelEntropy ρ σ := by
  rw [coe_maxRelEntropyCoherence hρ]
  exact sInf_le ⟨σ, hσ, rfl⟩

/-- Exact logarithmic identity relating $C_{\max}(\rho)$ and the robustness of coherence
$C_R(\rho)$:
$$C_{\max}(\rho) = \log_2(1 + C_R(\rho)).$$ -/
theorem maxRelEntropyCoherence_eq_log_two_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    maxRelEntropyCoherence ρ = Real.logb 2 (1 + robustnessOfCoherence ρ) := by
  have h1c_pos : 0 < 1 + robustnessOfCoherence ρ := by
    linarith [robustnessOfCoherence_nonneg ρ]
  rw [← EReal.coe_eq_coe_iff, coe_maxRelEntropyCoherence hρ]
  set c : ℝ := Real.logb 2 (1 + robustnessOfCoherence ρ)
  refine le_antisymm ?_ ?_
  · obtain ⟨hs, τ, hτ, hσ⟩ := robustnessOfCoherence_mem_robustnessFeasibleSet hρ
    let σ : CStarMatrix n n ℂ :=
      ((1 + robustnessOfCoherence ρ)⁻¹ : ℝ) • (ρ + robustnessOfCoherence ρ • τ)
    have hle : ρ ≤ ((2 : ℝ) ^ c) • σ := by
      dsimp [c, σ]
      rw [Real.rpow_logb (by norm_num) (by norm_num) h1c_pos, smul_smul,
        mul_inv_cancel₀ h1c_pos.ne', one_smul, le_add_iff_nonneg_right]
      exact smul_nonneg hs hτ.nonneg
    have h1 : sInf { r : EReal | ∃ σ' : CStarMatrix n n ℂ,
        IsIncoherentState σ' ∧ r = maxRelEntropy ρ σ' } ≤ maxRelEntropy ρ σ :=
      sInf_le ⟨σ, hσ, rfl⟩
    have h2 : maxRelEntropy ρ σ ≤ (c : EReal) := by
      rw [maxRelEntropy_def]
      exact sInf_le ⟨c, hle, rfl⟩
    exact h1.trans h2
  · refine le_sInf ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [maxRelEntropy_def]
    refine le_sInf ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hle_pow : 1 + robustnessOfCoherence ρ ≤ (2 : ℝ) ^ lam := by
      rw [one_add_robustnessOfCoherence_eq_sInf hρ]
      exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨Real.rpow_nonneg (by norm_num) lam, σ, hσ, hlam⟩
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) h1c_pos).mpr hle_pow

/-- Nonnegativity of $C_{\max}(\rho)$ for every density matrix $\rho$. -/
theorem maxRelEntropyCoherence_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    0 ≤ maxRelEntropyCoherence ρ := by
  rw [maxRelEntropyCoherence_eq_log_two_one_add hρ]
  exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [robustnessOfCoherence_nonneg ρ])

/-- Dimension upper bound $C_{\max}(\rho) \le \log_2 d$ for every $d$-dimensional density matrix
$\rho$. -/
theorem maxRelEntropyCoherence_le_log_two_card {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    maxRelEntropyCoherence ρ ≤ Real.logb 2 (Fintype.card n) := by
  have := hρ.nonempty
  rw [maxRelEntropyCoherence_eq_log_two_one_add hρ]
  refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith [robustnessOfCoherence_nonneg ρ]) ?_
  linarith [robustnessOfCoherence_le_card_sub_one hρ]

/-- Exact value on the $d$-dimensional maximally coherent state: $C_{\max}(\Psi_d) = \log_2 d$. -/
theorem maxRelEntropyCoherence_maxCoherentState (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    maxRelEntropyCoherence (maxCoherentState n) = Real.logb 2 (Fintype.card n) := by
  rw [maxRelEntropyCoherence_eq_log_two_one_add (isDensityMatrix_maxCoherentState n),
    robustnessOfCoherence_maxCoherentState]
  ring_nf

/-- Faithfulness of $C_{\max}$: for every density matrix $\rho$, $C_{\max}(\rho) = 0$ if and only
if $\rho$ is an incoherent state. -/
theorem maxRelEntropyCoherence_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    maxRelEntropyCoherence ρ = 0 ↔ IsIncoherentState ρ := by
  rw [maxRelEntropyCoherence_eq_log_two_one_add hρ, ← robustnessOfCoherence_eq_zero_iff hρ]
  have hc_nonneg := robustnessOfCoherence_nonneg ρ
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, add_zero, Real.logb_one]⟩
  by_contra hc_ne
  have hc_pos : 0 < robustnessOfCoherence ρ := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
  have hlog_pos : 0 < Real.logb 2 (1 + robustnessOfCoherence ρ) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
  linarith

/-- Monotonicity of $C_{\max}$ under maximally incoherent operations:
$C_{\max}(\Phi(\rho)) \le C_{\max}(\rho)$ for every $\Phi \in \mathrm{MIO}$ and density matrix
$\rho$. -/
theorem maxRelEntropyCoherence_map_le_of_isMIO {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : QuantumChannel n m} (hΦ : IsMIO Φ)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    maxRelEntropyCoherence (Φ ρ) ≤ maxRelEntropyCoherence ρ := by
  have hΦρ : CStarMatrix.IsDensityMatrix (Φ ρ) :=
    (CStarMatrix.isDensityMatrix_iff _).mpr
      ⟨_root_.map_nonneg Φ hρ.nonneg, (Φ.trace_map ρ).trans hρ.trace_eq_one⟩
  rw [maxRelEntropyCoherence_eq_log_two_one_add hΦρ, maxRelEntropyCoherence_eq_log_two_one_add hρ]
  refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith [robustnessOfCoherence_nonneg (Φ ρ)]) ?_
  linarith [robustnessOfCoherence_map_le_of_isMIO hΦ hρ]

end MaxRelEntropy

/-! ### 3. Quantum min-entropy $S_{\min}(\rho) = -D_{\max}(\rho \| I)$ -/

section MinEntropy

/-- Every density matrix satisfies the operator inequality $\rho \le I$. -/
theorem densityMatrix_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ρ ≤ 1 := by
  rw [← sub_nonneg, CStarMatrix.nonneg_iff_posSemidef]
  let M : Matrix n n ℂ := CStarMatrix.ofMatrix.symm ρ
  have hM : M.IsDensityMatrix := hρ
  have hsub : CStarMatrix.ofMatrix.symm (1 - ρ) = 1 - (1 : ℂ) • M := by
    rw [one_smul]
    rfl
  rw [hsub, hM.isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : ℂ),
    Unitary.conjStarAlgAut_apply]
  have hsum : ∑ k : n, hM.isHermitian.eigenvalues k = 1 := by
    simpa [hM.isHermitian.trace_eq_sum_eigenvalues] using hM.re_trace
  have hdiag : (Matrix.diagonal fun j : n ↦
      1 - (1 : ℂ) * (hM.isHermitian.eigenvalues j : ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun j ↦ ?_
    have hj_le : hM.isHermitian.eigenvalues j ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ ↦ hM.posSemidef.eigenvalues_nonneg k) (Finset.mem_univ j)
    have hentry : 1 - (1 : ℂ) * (hM.isHermitian.eigenvalues j : ℂ) =
        ((1 - hM.isHermitian.eigenvalues j : ℝ) : ℂ) := by push_cast; ring
    rw [Pi.zero_apply, hentry, Complex.nonneg_iff]
    exact ⟨by simpa using sub_nonneg.mpr hj_le, by simp⟩
  exact hdiag.mul_mul_conjTranspose_same (hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- The quantum min-entropy of an operator $\rho$,
$$S_{\min}(\rho) = -D_{\max}(\rho \| I).$$ -/
def minEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : CStarMatrix n n ℂ) : ℝ :=
  -(maxRelEntropy ρ 1).toReal

/-- Definitional unfolding of `minEntropy`. -/
theorem minEntropy_def {n : Type*} [Fintype n] [DecidableEq n] (ρ : CStarMatrix n n ℂ) :
    minEntropy ρ = -(maxRelEntropy ρ 1).toReal := rfl

/-- For every density matrix $\rho$, $D_{\max}(\rho \| I)$ is finite and equals
$-S_{\min}(\rho)$. -/
theorem coe_neg_minEntropy {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ((-minEntropy ρ : ℝ) : EReal) = maxRelEntropy ρ 1 := by
  have : Nonempty n := hρ.nonempty
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hle_zero : maxRelEntropy ρ 1 ≤ (0 : EReal) := by
    rw [maxRelEntropy_def, ← EReal.coe_zero]
    refine sInf_le ⟨0, ?_, rfl⟩
    simpa using densityMatrix_le_one hρ
  have hge_neg_log : ((-Real.logb 2 (Fintype.card n) : ℝ) : EReal) ≤ maxRelEntropy ρ 1 := by
    rw [maxRelEntropy_def]
    refine le_sInf ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have htr : 0 ≤ (CStarMatrix.trace (((2 : ℝ) ^ lam) • (1 : CStarMatrix n n ℂ) - ρ)).re :=
      (trace_re_nonneg_of_nonneg (sub_nonneg.mpr hlam)).1
    rw [trace_sub, trace_real_smul, CStarMatrix.trace_one, hρ.trace_eq_one, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul,
      sub_zero, Complex.one_re] at htr
    have hinv_le : (Fintype.card n : ℝ)⁻¹ ≤ (2 : ℝ) ^ lam :=
      (inv_le_iff_one_le_mul₀' hd_pos).mpr (by linarith)
    have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hd_pos)).mpr
      hinv_le
    rwa [Real.logb_inv] at hlog
  have hne_top : maxRelEntropy ρ 1 ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hle_zero EReal.zero_lt_top)
  have hne_bot : maxRelEntropy ρ 1 ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hge_neg_log)
  rw [minEntropy_def, neg_neg]
  generalize maxRelEntropy ρ 1 = x at hne_top hne_bot ⊢
  lift x to ℝ using ⟨hne_top, hne_bot⟩
  rfl

/-- Nonnegativity of the quantum min-entropy $S_{\min}(\rho) \ge 0$ for every density matrix
$\rho$. -/
theorem minEntropy_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    0 ≤ minEntropy ρ := by
  suffices h : (-minEntropy ρ : ℝ) ≤ 0 by linarith
  rw [← EReal.coe_le_coe_iff, coe_neg_minEntropy hρ, EReal.coe_zero, maxRelEntropy_def,
    ← EReal.coe_zero]
  refine sInf_le ⟨0, ?_, rfl⟩
  simpa using densityMatrix_le_one hρ

/-- Dimension upper bound $S_{\min}(\rho) \le \log_2 d$ for every $d$-dimensional density matrix
$\rho$. -/
theorem minEntropy_le_log_two_card {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    minEntropy ρ ≤ Real.logb 2 (Fintype.card n) := by
  have : Nonempty n := hρ.nonempty
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  suffices h : (-Real.logb 2 (Fintype.card n) : ℝ) ≤ -minEntropy ρ by linarith
  rw [← EReal.coe_le_coe_iff, coe_neg_minEntropy hρ, maxRelEntropy_def]
  refine le_sInf ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rw [EReal.coe_le_coe_iff]
  have htr : 0 ≤ (CStarMatrix.trace (((2 : ℝ) ^ lam) • (1 : CStarMatrix n n ℂ) - ρ)).re :=
    (trace_re_nonneg_of_nonneg (sub_nonneg.mpr hlam)).1
  rw [trace_sub, trace_real_smul, CStarMatrix.trace_one, hρ.trace_eq_one, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul,
    sub_zero, Complex.one_re] at htr
  have hinv_le : (Fintype.card n : ℝ)⁻¹ ≤ (2 : ℝ) ^ lam :=
    (inv_le_iff_one_le_mul₀' hd_pos).mpr (by linarith)
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hd_pos)).mpr
    hinv_le
  rwa [Real.logb_inv] at hlog

end MinEntropy

end Papers.arxiv_2404_14323
