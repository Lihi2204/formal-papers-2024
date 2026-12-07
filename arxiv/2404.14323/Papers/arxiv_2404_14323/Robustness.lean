module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v4),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14323.Coherence

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Robustness of Coherence: Definition, SDP Characterizations, and Properties

Formalization of Definition 2 (Robustness of Coherence $C_R$), diagonal domination
$\rho \le d \cdot \Delta(\rho)$, dimension bounds $0 \le C_R(\rho) \le d - 1$, faithfulness
$C_R(\rho) = 0 \iff \rho \in \mathcal{I}$, MIO monotonicity, equivalent primal SDP form, weak
dual SDP bound, and exact value $C_R(\Psi_d) = d - 1$ on maximally coherent states from
`Main.tex` (`arXiv:2404.14323v4`, Section IV, line 499; Appendix B,
lines 637–664).

## Main declarations

- `Papers.arxiv_2404_14323.robustnessOfCoherence`: $C_R(\rho)$.
- `Papers.arxiv_2404_14323.robustnessOfCoherence_nonneg` and
  `Papers.arxiv_2404_14323.robustnessOfCoherence_le_card_sub_one`:
  $0 \le C_R(\rho) \le d - 1$.
- `Papers.arxiv_2404_14323.robustnessOfCoherence_eq_zero_iff`:
  $C_R(\rho) = 0 \iff \rho \in \mathcal{I}$.
- `Papers.arxiv_2404_14323.robustnessOfCoherence_map_le_of_isMIO`:
  $C_R(\Phi(\rho)) \le C_R(\rho)$.
- `Papers.arxiv_2404_14323.one_add_robustnessOfCoherence_eq_sInf`: primal SDP form.
- `Papers.arxiv_2404_14323.le_one_add_robustnessOfCoherence_of_posSemidef`: weak SDP dual bound.
- `Papers.arxiv_2404_14323.robustnessOfCoherence_maxCoherentState`: $C_R(\Psi_d) = d - 1$.

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v4`), Section IV (line 499) and
  Appendix B (Definition 2, lines 637–664).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Positive-semidefinite matrix estimates and diagonal domination -/

section PosSemidefHelpers

/-- Complex scalar multiplication inside `CStarMatrix.trace`. -/
theorem trace_smul_complex {n : Type*} [Fintype n] (c : ℂ) (A : CStarMatrix n n ℂ) :
    CStarMatrix.trace (c • A) = c * CStarMatrix.trace A := by
  rw [CStarMatrix.trace_def, Matrix.trace, CStarMatrix.trace_def, Matrix.trace, Finset.mul_sum]
  rfl

/-- Real scalar multiplication inside `CStarMatrix.trace`. -/
theorem trace_real_smul {n : Type*} [Fintype n] (r : ℝ) (A : CStarMatrix n n ℂ) :
    CStarMatrix.trace (r • A) = (r : ℂ) * CStarMatrix.trace A :=
  trace_smul_complex (r : ℂ) A

/-- Additivity of `CStarMatrix.trace`. -/
theorem trace_add {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.trace (A + B) = CStarMatrix.trace A + CStarMatrix.trace B := by
  rw [CStarMatrix.trace_def, Matrix.trace, CStarMatrix.trace_def, Matrix.trace,
    CStarMatrix.trace_def, Matrix.trace, ← Finset.sum_add_distrib]
  rfl

/-- Subtraction inside `CStarMatrix.trace`. -/
theorem trace_sub {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.trace (A - B) = CStarMatrix.trace A - CStarMatrix.trace B := by
  rw [CStarMatrix.trace_def, Matrix.trace, CStarMatrix.trace_def, Matrix.trace,
    CStarMatrix.trace_def, Matrix.trace, ← Finset.sum_sub_distrib]
  rfl

/-- Finite sum inside `CStarMatrix.trace`. -/
theorem trace_sum {ι n : Type*} [Fintype n] (s : Finset ι) (f : ι → CStarMatrix n n ℂ) :
    CStarMatrix.trace (∑ i ∈ s, f i) = ∑ i ∈ s, CStarMatrix.trace (f i) := by
  rw [CStarMatrix.trace_def, Matrix.trace]
  simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, CStarMatrix.sum_apply,
    CStarMatrix.trace_def, Matrix.trace]
  exact Finset.sum_comm

/-- For a positive semidefinite `M : CStarMatrix n n ℂ`, every diagonal entry has zero
imaginary part. -/
theorem diag_im_eq_zero_of_nonneg {n : Type*} [Fintype n] {M : CStarMatrix n n ℂ}
    (hM : 0 ≤ M) (i : n) : (M i i).im = 0 := by
  have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp hM
  have hdiag := hpsd.isHermitian.apply i i
  simp only [RCLike.star_def, Complex.conj_eq_iff_im] at hdiag
  exact hdiag

/-- For a positive semidefinite `M : CStarMatrix n n ℂ`, every diagonal entry has nonnegative
real part. -/
theorem diag_re_nonneg_of_nonneg {n : Type*} [Fintype n]
    {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) (i : n) : 0 ≤ (M i i).re := by
  classical
  let v : n → ℂ := fun k ↦ if k = i then 1 else 0
  have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM v
  have hsum : (∑ a : n, ∑ b : n, star (v a) * M a b * v b) = M i i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [v]
      · intro b _ hbi; simp [v, hbi]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [v, hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum] at hq
  exact (Complex.nonneg_iff.mp hq).1

/-- For a positive semidefinite `M : CStarMatrix n n ℂ`, the trace has nonnegative real part and
zero imaginary part. -/
theorem trace_re_nonneg_of_nonneg {n : Type*} [Fintype n]
    {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) :
    0 ≤ (CStarMatrix.trace M).re ∧ (CStarMatrix.trace M).im = 0 := by
  rw [CStarMatrix.trace_def, Matrix.trace]
  simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun i _ ↦ diag_re_nonneg_of_nonneg hM i,
    Finset.sum_eq_zero fun i _ ↦ diag_im_eq_zero_of_nonneg hM i⟩

/-- Off-diagonal entry norm bound: for `0 ≤ M`, `‖M i j‖ ≤ (CStarMatrix.trace M).re`. -/
theorem norm_entry_le_re_trace_of_nonneg {n : Type*} [Fintype n]
    {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) (i j : n) :
    ‖M i j‖ ≤ (CStarMatrix.trace M).re := by
  classical
  have htr : (M i i).re + (M j j).re ≤ 2 * (CStarMatrix.trace M).re := by
    rw [CStarMatrix.trace_def, Matrix.trace]
    simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, Complex.re_sum]
    have hi : (M i i).re ≤ ∑ k : n, (M k k).re :=
      Finset.single_le_sum (fun k _ ↦ diag_re_nonneg_of_nonneg hM k) (Finset.mem_univ i)
    have hj : (M j j).re ≤ ∑ k : n, (M k k).re :=
      Finset.single_le_sum (fun k _ ↦ diag_re_nonneg_of_nonneg hM k) (Finset.mem_univ j)
    linarith
  by_cases hij : i = j
  · subst hij
    have him := diag_im_eq_zero_of_nonneg hM i
    have hre := diag_re_nonneg_of_nonneg hM i
    have hnorm : ‖M i i‖ = (M i i).re := by
      rw [← Complex.re_add_im (M i i), him, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_of_nonneg hre]
      simp only [Complex.ofReal_re]
    linarith
  · have hji_ne : j ≠ i := Ne.symm hij
    have hre_bound (α : ℂ) (hα : ‖α‖ = 1) :
        2 * (α * M i j).re ≤ (M i i).re + (M j j).re := by
      let v : n → ℂ := fun k ↦ (if k = i then (1 : ℂ) else 0) - (if k = j then α else 0)
      have h0 : 0 ≤ (∑ a : n, ∑ b : n, star (v a) * M a b * v b).re :=
        (Complex.nonneg_iff.mp (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM v)).1
      have hsum : (∑ a : n, ∑ b : n, star (v a) * M a b * v b) =
          M i i - α * M i j - star α * M j i + (star α * α) * M j j := by
        have hstep (a : n) :
            (∑ b : n, star (v a) * M a b * v b) =
              star (v a) * (M a i - α * M a j) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji_ne, Finset.mem_univ j⟩)]
          have hrest : ∑ b ∈ (Finset.univ.erase i).erase j, star (v a) * M a b * v b = 0 := by
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
            have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
            simp [v, hbi, hbj]
          rw [hrest]
          simp [v, hij, hji_ne, mul_sub]
          ring
        simp_rw [hstep]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji_ne, Finset.mem_univ j⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase i).erase j,
            star (v a) * (M a i - α * M a j) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [v, hai, haj]
        rw [hrest]
        simp [v, hij, hji_ne]
        ring
      rw [hsum] at h0
      have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp hM
      have hji : M j i = star (M i j) := by
        have h := congrArg star (hpsd.isHermitian.apply i j)
        simpa using h
      have hstar_prod : (star α * M j i).re = (α * M i j).re := by
        rw [hji, ← star_mul, Complex.star_def, Complex.conj_re, mul_comm]
      have hnorm_sq : star α * α = (1 : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα, one_pow,
          Complex.ofReal_one]
      rw [hnorm_sq, one_mul] at h0
      simp only [Complex.add_re, Complex.sub_re, hstar_prod] at h0
      linarith
    by_cases hzero : M i j = 0
    · simp [hzero]
      linarith [diag_re_nonneg_of_nonneg hM i, diag_re_nonneg_of_nonneg hM j]
    · set α : ℂ := star (M i j) / (‖M i j‖ : ℂ)
      have hnorm_pos : 0 < ‖M i j‖ := norm_pos_iff.mpr hzero
      have hα : ‖α‖ = 1 := by
        simp [α, div_self (ne_of_gt hnorm_pos)]
      have hprod : (α * M i j).re = ‖M i j‖ := by
        have hcalc : α * M i j = ((‖M i j‖ : ℂ)) := by
          dsimp [α]
          rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (M i j)), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos))]
        rw [hcalc, Complex.ofReal_re]
      have hb := hre_bound α hα
      rw [hprod] at hb
      linarith

/-- A positive semidefinite matrix with trace zero is zero. -/
theorem eq_zero_of_nonneg_of_trace_eq_zero {n : Type*} [Fintype n]
    {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) (htr : CStarMatrix.trace M = 0) :
    M = 0 := by
  ext i j
  have hnorm := norm_entry_le_re_trace_of_nonneg hM i j
  rw [htr, Complex.zero_re] at hnorm
  exact norm_le_zero_iff.mp hnorm

/-- Diagonal domination for positive semidefinite matrices:
if `0 ≤ ρ`, then `ρ ≤ (Fintype.card n : ℝ) • dephasingChannel n ρ`. -/
theorem le_card_smul_dephasingChannel_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : 0 ≤ ρ) :
    ρ ≤ (Fintype.card n : ℝ) • dephasingChannel n ρ := by
  rw [← sub_nonneg, CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  have hpair (a b : n) :
      0 ≤ ∑ i : n, ∑ j : n,
        star ((if i = a then x a else 0) - (if i = b then x b else 0)) * ρ i j *
          ((if j = a then x a else 0) - (if j = b then x b else 0)) :=
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hρ
      (fun k ↦ (if k = a then x a else 0) - (if k = b then x b else 0))
  have hpair_eval (a b : n) :
      (∑ i : n, ∑ j : n,
        star ((if i = a then x a else 0) - (if i = b then x b else 0)) * ρ i j *
          ((if j = a then x a else 0) - (if j = b then x b else 0))) =
      star (x a) * ρ a a * x a - star (x a) * ρ a b * x b -
        star (x b) * ρ b a * x a + star (x b) * ρ b b * x b := by
    let u : n → ℂ := fun k ↦ (if k = a then x a else 0) - (if k = b then x b else 0)
    change (∑ i : n, ∑ j : n, star (u i) * ρ i j * u j) = _
    by_cases hab : a = b
    · subst hab; simp [u]
    · have hba : b ≠ a := Ne.symm hab
      have hinner (i : n) :
          (∑ j : n, star (u i) * ρ i j * u j) =
            star (u i) * (ρ i a * x a - ρ i b * x b) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, star (u i) * ρ i j * u j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
          have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [u, hja, hjb]
        rw [hrest]
        simp [u, hab, hba, mul_sub]
        ring
      simp_rw [hinner]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
          star (u i) * (ρ i a * x a - ρ i b * x b) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [u, hia, hib]
      rw [hrest]
      simp [u, hab, hba]
      ring
  have hsum_nonneg :
      0 ≤ ∑ a : n, ∑ b : n,
        (star (x a) * ρ a a * x a - star (x a) * ρ a b * x b -
          star (x b) * ρ b a * x a + star (x b) * ρ b b * x b) := by
    refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    rw [← hpair_eval a b]
    exact hpair a b
  have hsum_id :
      (∑ a : n, ∑ b : n,
        (star (x a) * ρ a a * x a - star (x a) * ρ a b * x b -
          star (x b) * ρ b a * x a + star (x b) * ρ b b * x b)) =
      (2 : ℂ) * ∑ i : n, ∑ j : n,
        star (x i) * (((Fintype.card n : ℝ) • dephasingChannel n ρ - ρ) i j) * x j := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, CStarMatrix.sub_apply, CStarMatrix.smul_apply, dephasingChannel_apply,
      Complex.real_smul, Complex.ofReal_natCast, mul_ite, mul_zero]
    have hswap : (∑ a : n, ∑ b : n, star (x b) * ρ b a * x a) =
        ∑ a : n, ∑ b : n, star (x a) * ρ a b * x b := Finset.sum_comm
    have hdiag_sum :
        (∑ i : n, ∑ j : n,
          star (x i) * ((if i = j then (Fintype.card n : ℂ) * ρ i i else 0) - ρ i j) * x j) =
        (Fintype.card n : ℂ) * (∑ i : n, star (x i) * ρ i i * x i) -
          ∑ i : n, ∑ j : n, star (x i) * ρ i j * x j := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hswap, hdiag_sum, ← Finset.sum_comm]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  rw [hsum_id] at hsum_nonneg
  rw [Complex.nonneg_iff] at hsum_nonneg ⊢
  rcases hsum_nonneg with ⟨hre, him⟩
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.mul_im] at hre him
  exact ⟨by linarith, by linarith⟩

/-- The `(j, j)`-diagonal block of a bipartite operator `M : CStarMatrix (κ × n) (κ × n) ℂ`. -/
def diagBlock {κ n : Type*} (M : CStarMatrix (κ × n) (κ × n) ℂ) (j : κ) :
    CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix fun a b ↦ M (j, a) (j, b)

/-- Entrywise evaluation of `diagBlock`. -/
@[simp, grind =] theorem diagBlock_apply {κ n : Type*} (M : CStarMatrix (κ × n) (κ × n) ℂ)
    (j : κ) (a b : n) :
    diagBlock M j a b = M (j, a) (j, b) := rfl

/-- Every diagonal block of a positive semidefinite bipartite matrix is positive semidefinite. -/
theorem diagBlock_nonneg {κ n : Type*} [Fintype κ] [Fintype n]
    {M : CStarMatrix (κ × n) (κ × n) ℂ} (hM : 0 ≤ M) (j : κ) :
    0 ≤ diagBlock M j := by
  classical
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hM ⊢
  intro y
  let x : κ × n → ℂ := fun p ↦ if p.1 = j then y p.2 else 0
  have hq := hM x
  have hsum : (∑ p : κ × n, ∑ q : κ × n, star (x p) * M p q * x q) =
      ∑ a : n, ∑ b : n, star (y a) * diagBlock M j a b * y b := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [x]
      · intro j' _ hj'; simp [x, hj']
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp [x, hj']
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [← hsum]
  exact hq

end PosSemidefHelpers

/-! ### 2. Robustness of coherence $C_R(\rho)$ -/

section RobustnessOfCoherence

/-- The feasible set $\{s \ge 0 \mid \exists \tau \in \mathcal{D},\ \frac{\rho + s\tau}{1+s} \in
\mathcal{I}\}$ defining the robustness of coherence `robustnessOfCoherence ρ`. -/
def robustnessFeasibleSet {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) : Set ℝ :=
  { s : ℝ | 0 ≤ s ∧ ∃ τ : CStarMatrix n n ℂ,
    CStarMatrix.IsDensityMatrix τ ∧
    IsIncoherentState (((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) }

/-- Definitional unfolding of `robustnessFeasibleSet`. -/
theorem robustnessFeasibleSet_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    robustnessFeasibleSet ρ =
      { s : ℝ | 0 ≤ s ∧ ∃ τ : CStarMatrix n n ℂ,
        CStarMatrix.IsDensityMatrix τ ∧
        IsIncoherentState (((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) } := rfl

/-- Membership characterization for `robustnessFeasibleSet`. -/
@[simp, grind =] theorem mem_robustnessFeasibleSet_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} {s : ℝ} :
    s ∈ robustnessFeasibleSet ρ ↔
      0 ≤ s ∧ ∃ τ : CStarMatrix n n ℂ,
        CStarMatrix.IsDensityMatrix τ ∧
        IsIncoherentState (((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) := Iff.rfl

/-- The robustness of coherence of a quantum state $\rho$,
$$C_R(\rho) = \inf_{\tau \in \mathcal{D}} \left\{ s \ge 0 \;\middle|\;
\frac{\rho + s\tau}{1 + s} \in \mathcal{I} \right\}.$$ -/
def robustnessOfCoherence {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) : ℝ :=
  sInf (robustnessFeasibleSet ρ)

/-- Definitional unfolding of `robustnessOfCoherence`. -/
theorem robustnessOfCoherence_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    robustnessOfCoherence ρ = sInf (robustnessFeasibleSet ρ) := rfl

/-- `robustnessFeasibleSet ρ` is bounded below by `0`. -/
theorem robustnessFeasibleSet_bddBelow {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    BddBelow (robustnessFeasibleSet ρ) :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- For any density matrix `ρ`, `(Fintype.card n : ℝ) - 1` lies in `robustnessFeasibleSet ρ`
(using $\Delta(\rho) \ge \frac{1}{d}\rho$). -/
theorem card_sub_one_mem_robustnessFeasibleSet {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (Fintype.card n : ℝ) - 1 ∈ robustnessFeasibleSet ρ := by
  have := hρ.nonempty
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge_one : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hs_nonneg : 0 ≤ (Fintype.card n : ℝ) - 1 := sub_nonneg.mpr hd_ge_one
  refine ⟨hs_nonneg, ?_⟩
  by_cases hd1 : (Fintype.card n : ℝ) = 1
  · have hs0 : (Fintype.card n : ℝ) - 1 = 0 := sub_eq_zero.mpr hd1
    rw [hs0]
    refine ⟨ρ, hρ, ?_⟩
    simp only [add_zero, inv_one, one_smul, zero_smul]
    have hcard1 : Fintype.card n = 1 := Nat.cast_eq_one.mp hd1
    have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
    rw [isIncoherentState_iff_offDiag]
    exact ⟨hρ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · have hs_pos : 0 < (Fintype.card n : ℝ) - 1 :=
      lt_of_le_of_ne hs_nonneg (Ne.symm (sub_ne_zero.mpr hd1))
    set s : ℝ := (Fintype.card n : ℝ) - 1
    set τ : CStarMatrix n n ℂ :=
      s⁻¹ • ((Fintype.card n : ℝ) • dephasingChannel n ρ - ρ)
    have hdom := le_card_smul_dephasingChannel_of_nonneg hρ.nonneg
    have hτ_nonneg : 0 ≤ τ := smul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) (sub_nonneg.mpr hdom)
    have hτ_tr : CStarMatrix.trace τ = 1 := by
      dsimp [τ]
      rw [trace_real_smul, trace_sub, trace_real_smul, (dephasingChannel n).trace_map ρ,
        hρ.trace_eq_one, mul_one]
      change ((s⁻¹ : ℝ) : ℂ) * (((Fintype.card n : ℝ) : ℂ) - (1 : ℝ)) = 1
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
      have hmul : s⁻¹ * ((Fintype.card n : ℝ) - 1) = 1 := inv_mul_cancel₀ (ne_of_gt hs_pos)
      rw [hmul, Complex.ofReal_one]
    refine ⟨τ, (CStarMatrix.isDensityMatrix_iff τ).mpr ⟨hτ_nonneg, hτ_tr⟩, ?_⟩
    have hcomb : ((1 + s)⁻¹ : ℝ) • (ρ + s • τ) = dephasingChannel n ρ := by
      have h1s : 1 + s = (Fintype.card n : ℝ) := by dsimp [s]; ring
      have hsτ : s • τ = (Fintype.card n : ℝ) • dephasingChannel n ρ - ρ := by
        dsimp [τ]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
      have hcancel : ρ + ((Fintype.card n : ℝ) • dephasingChannel n ρ - ρ) =
          (Fintype.card n : ℝ) • dephasingChannel n ρ := add_sub_cancel _ _
      rw [hsτ, hcancel, smul_smul, h1s, inv_mul_cancel₀ (ne_of_gt hd_pos), one_smul]
    rw [hcomb]
    exact isIncoherentState_dephasingChannel hρ

/-- `robustnessFeasibleSet ρ` is nonempty for every density matrix `ρ`. -/
theorem robustnessFeasibleSet_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (robustnessFeasibleSet ρ).Nonempty :=
  ⟨_, card_sub_one_mem_robustnessFeasibleSet hρ⟩

/-- Positivity: $0 \le C_R(\rho)$ for every matrix $\rho$. -/
theorem robustnessOfCoherence_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    0 ≤ robustnessOfCoherence ρ :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- Any feasible noise parameter gives an upper bound on $C_R(\rho)$. -/
theorem robustnessOfCoherence_le_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} {s : ℝ} (hs : s ∈ robustnessFeasibleSet ρ) :
    robustnessOfCoherence ρ ≤ s :=
  csInf_le (robustnessFeasibleSet_bddBelow ρ) hs

/-- Dimension upper bound: $C_R(\rho) \le d - 1$ for every $d$-dimensional density matrix. -/
theorem robustnessOfCoherence_le_card_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    robustnessOfCoherence ρ ≤ (Fintype.card n : ℝ) - 1 :=
  robustnessOfCoherence_le_of_mem (card_sub_one_mem_robustnessFeasibleSet hρ)

/-- Every incoherent state has zero robustness of coherence: $\rho \in \mathcal{I} \implies
C_R(\rho) = 0$. -/
theorem robustnessOfCoherence_eq_zero_of_isIncoherentState {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : IsIncoherentState ρ) :
    robustnessOfCoherence ρ = 0 := by
  refine le_antisymm ?_ (robustnessOfCoherence_nonneg ρ)
  refine robustnessOfCoherence_le_of_mem ⟨le_rfl, ρ, hρ.1, ?_⟩
  simpa using hρ

/-- Faithfulness (converse): if $\rho$ is a density matrix with $C_R(\rho) = 0$, then
$\rho \in \mathcal{I}$. -/
theorem isIncoherentState_of_robustnessOfCoherence_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (hzero : robustnessOfCoherence ρ = 0) :
    IsIncoherentState ρ := by
  rw [isIncoherentState_iff_offDiag]
  refine ⟨hρ, fun i j hij ↦ ?_⟩
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hlt : sInf (robustnessFeasibleSet ρ) < ε := by
    rw [← robustnessOfCoherence_def, hzero]; exact hε
  obtain ⟨s, hs_mem, hs_lt⟩ := (csInf_lt_iff (robustnessFeasibleSet_bddBelow ρ)
    (robustnessFeasibleSet_nonempty hρ)).mp hlt
  rcases hs_mem with ⟨hs_nonneg, τ, hτ, hδ⟩
  have hoff := ((isIncoherentState_iff_offDiag _).mp hδ).2 i j hij
  simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, Complex.real_smul,
    mul_eq_zero] at hoff
  have h1s_ne : (((1 + s)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith))
  have hsum_zero : ρ i j + (s : ℂ) * τ i j = 0 := hoff.resolve_left h1s_ne
  have hρ_eq : ρ i j = -((s : ℂ) * τ i j) := eq_neg_of_add_eq_zero_left hsum_zero
  have hτ_norm : ‖τ i j‖ ≤ 1 := by
    have h := norm_entry_le_re_trace_of_nonneg hτ.nonneg i j
    rw [hτ.trace_eq_one, Complex.one_re] at h
    exact h
  calc ‖ρ i j‖ = ‖-((s : ℂ) * τ i j)‖ := by rw [hρ_eq]
    _ = s * ‖τ i j‖ := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nonneg]
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left hτ_norm hs_nonneg
    _ ≤ ε := by linarith

/-- Faithfulness equivalence: for any density matrix $\rho$, $C_R(\rho) = 0 \iff \rho \in
\mathcal{I}$. -/
theorem robustnessOfCoherence_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    robustnessOfCoherence ρ = 0 ↔ IsIncoherentState ρ :=
  ⟨isIncoherentState_of_robustnessOfCoherence_eq_zero hρ,
    robustnessOfCoherence_eq_zero_of_isIncoherentState⟩

/-- Monotonicity under MIO: for every $\Phi \in \mathrm{MIO}$ and density matrix $\rho$,
$C_R(\Phi(\rho)) \le C_R(\rho)$. -/
theorem robustnessOfCoherence_map_le_of_isMIO {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : QuantumChannel n m} (hΦ : IsMIO Φ)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    robustnessOfCoherence (Φ ρ) ≤ robustnessOfCoherence ρ := by
  have hsmul (r : ℝ) (Y : CStarMatrix n n ℂ) : Φ (r • Y) = r • Φ Y := by
    change Φ ((r : ℂ) • Y) = (r : ℂ) • Φ Y
    exact map_smul Φ (r : ℂ) Y
  refine csInf_le_csInf (robustnessFeasibleSet_bddBelow _) (robustnessFeasibleSet_nonempty hρ) ?_
  rintro s ⟨hs, τ, hτ, hδ⟩
  refine ⟨hs, Φ τ, ?_, ?_⟩
  · exact (CStarMatrix.isDensityMatrix_iff _).mpr
      ⟨_root_.map_nonneg Φ hτ.nonneg, (Φ.trace_map τ).trans hτ.trace_eq_one⟩
  · have hmap := hΦ _ hδ
    rw [hsmul, map_add, hsmul] at hmap
    exact hmap

/-- Equivalent primal SDP characterization of the robustness of coherence:
$$1 + C_R(\rho) = \inf \{ \lambda \ge 0 \mid \exists \sigma \in \mathcal{I},\ \rho \le
\lambda \sigma \}.$$ -/
theorem one_add_robustnessOfCoherence_eq_sInf {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    1 + robustnessOfCoherence ρ =
      sInf { lam : ℝ | 0 ≤ lam ∧ ∃ σ : CStarMatrix n n ℂ,
        IsIncoherentState σ ∧ ρ ≤ lam • σ } := by
  set P : Set ℝ := { lam : ℝ | 0 ≤ lam ∧ ∃ σ : CStarMatrix n n ℂ,
    IsIncoherentState σ ∧ ρ ≤ lam • σ }
  have hPbdd : BddBelow P := ⟨0, fun _ h ↦ h.1⟩
  have hPne : P.Nonempty := by
    obtain ⟨s, hs⟩ := robustnessFeasibleSet_nonempty hρ
    rcases hs with ⟨hs0, τ, hτ, hδ⟩
    refine ⟨1 + s, by linarith, ((1 + s)⁻¹ : ℝ) • (ρ + s • τ), hδ, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul, le_add_iff_nonneg_right]
    exact smul_nonneg hs0 hτ.nonneg
  refine le_antisymm ?_ ?_
  · refine le_csInf hPne ?_
    rintro lam ⟨hlam, σ, hσ, hle⟩
    have htr_diff : 0 ≤ (CStarMatrix.trace (lam • σ - ρ)).re :=
      (trace_re_nonneg_of_nonneg (sub_nonneg.mpr hle)).1
    rw [trace_sub, Complex.sub_re, hρ.trace_eq_one, Complex.one_re, trace_real_smul,
      hσ.1.trace_eq_one, mul_one, Complex.ofReal_re] at htr_diff
    have hs_nonneg : 0 ≤ lam - 1 := by linarith
    suffices hmem : lam - 1 ∈ robustnessFeasibleSet ρ by
      have := robustnessOfCoherence_le_of_mem hmem
      linarith
    refine ⟨hs_nonneg, ?_⟩
    by_cases hlam1 : lam = 1
    · subst hlam1
      rw [one_smul] at hle
      have hdiff_tr : CStarMatrix.trace (σ - ρ) = 0 := by
        rw [trace_sub, hσ.1.trace_eq_one, hρ.trace_eq_one, sub_self]
      have heq : σ = ρ := sub_eq_zero.mp
        (eq_zero_of_nonneg_of_trace_eq_zero (sub_nonneg.mpr hle) hdiff_tr)
      refine ⟨ρ, hρ, ?_⟩
      simpa [← heq] using hσ
    · have hs_pos : 0 < lam - 1 := lt_of_le_of_ne hs_nonneg (Ne.symm (sub_ne_zero.mpr hlam1))
      set s : ℝ := lam - 1
      set τ : CStarMatrix n n ℂ := s⁻¹ • (lam • σ - ρ)
      have hτ_nonneg : 0 ≤ τ := smul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) (sub_nonneg.mpr hle)
      have hτ_tr : CStarMatrix.trace τ = 1 := by
        dsimp [τ]
        rw [trace_real_smul, trace_sub, trace_real_smul, hσ.1.trace_eq_one, hρ.trace_eq_one,
          mul_one]
        change ((s⁻¹ : ℝ) : ℂ) * ((lam : ℂ) - (1 : ℝ)) = 1
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hs_pos),
          Complex.ofReal_one]
      refine ⟨τ, (CStarMatrix.isDensityMatrix_iff τ).mpr ⟨hτ_nonneg, hτ_tr⟩, ?_⟩
      have h1s : 1 + s = lam := by dsimp [s]; ring
      have hcomb : ((1 + s)⁻¹ : ℝ) • (ρ + s • τ) = σ := by
        dsimp [τ]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
        have hcancel : ρ + (lam • σ - ρ) = lam • σ := add_sub_cancel _ _
        rw [hcancel, smul_smul, h1s, inv_mul_cancel₀ (by linarith), one_smul]
      rw [hcomb]
      exact hσ
  · have hle_sub : sInf P - 1 ≤ robustnessOfCoherence ρ := by
      refine le_csInf (robustnessFeasibleSet_nonempty hρ) ?_
      rintro s ⟨hs0, τ, hτ, hδ⟩
      have hmem : 1 + s ∈ P := by
        refine ⟨by linarith, ((1 + s)⁻¹ : ℝ) • (ρ + s • τ), hδ, ?_⟩
        rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul, le_add_iff_nonneg_right]
        exact smul_nonneg hs0 hτ.nonneg
      have := csInf_le hPbdd hmem
      linarith
    linarith

/-- Weak SDP dual lower bound for the robustness of coherence: for every positive semidefinite
operator $S \ge 0$ with $S_{ii} = 1$ for all $i$,
$$\mathrm{Re}\,\mathrm{Tr}(\rho S) \le 1 + C_R(\rho).$$ -/
theorem le_one_add_robustnessOfCoherence_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {S : CStarMatrix n n ℂ} (hS : 0 ≤ S) (hdiag : ∀ i : n, S i i = 1) :
    (CStarMatrix.trace (ρ * S)).re ≤ 1 + robustnessOfCoherence ρ := by
  have hle : (CStarMatrix.trace (ρ * S)).re - 1 ≤ robustnessOfCoherence ρ := by
    refine le_csInf (robustnessFeasibleSet_nonempty hρ) ?_
    rintro s ⟨hs0, τ, hτ, hδ⟩
    have hδ_tr : CStarMatrix.trace ((((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) * S) = 1 := by
      rw [hδ.eq_sum_stdBasis, Finset.sum_mul, trace_sum]
      have hterm (i : n) :
          CStarMatrix.trace ((((((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) i i).re : ℂ) •
            CStarMatrix.stdBasis i i * S) =
          (((((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) i i).re : ℂ) := by
        rw [smul_mul_assoc, trace_smul_complex, CStarMatrix.trace_stdBasis_mul, hdiag i, mul_one]
      have hcongr : (∑ i : n, CStarMatrix.trace ((((((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) i i).re : ℂ) •
          CStarMatrix.stdBasis i i * S)) =
          ∑ i : n, (((((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) i i).re : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
      rw [hcongr, ← Complex.ofReal_sum]
      have hre_sum :
          ∑ i : n, ((((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) i i).re =
            (CStarMatrix.trace (((1 + s)⁻¹ : ℝ) • (ρ + s • τ))).re := by
        rw [CStarMatrix.trace_def, Matrix.trace]
        simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, Complex.re_sum]
      rw [hre_sum, hδ.1.trace_eq_one, Complex.one_re, Complex.ofReal_one]
    have hexp :
        CStarMatrix.trace ((((1 + s)⁻¹ : ℝ) • (ρ + s • τ)) * S) =
          (((1 + s)⁻¹ : ℝ) : ℂ) *
            (CStarMatrix.trace (ρ * S) + (s : ℂ) * CStarMatrix.trace (τ * S)) := by
      rw [smul_mul_assoc, add_mul, smul_mul_assoc, trace_real_smul, trace_add, trace_real_smul]
    rw [hexp] at hδ_tr
    have h1s_pos : 0 < 1 + s := by linarith
    have hsum1 : CStarMatrix.trace (ρ * S) + (s : ℂ) * CStarMatrix.trace (τ * S) =
        ((1 + s : ℝ) : ℂ) := by
      have hmul := congrArg (fun z : ℂ ↦ ((1 + s : ℝ) : ℂ) * z) hδ_tr
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt h1s_pos),
        Complex.ofReal_one, one_mul, mul_one] at hmul
      exact hmul
    have hre1 := congrArg Complex.re hsum1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre1
    have hτS_nonneg : 0 ≤ (CStarMatrix.trace (τ * S)).re :=
      (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg hτ.nonneg hS)).1
    nlinarith
  linarith

/-- Exact robustness of coherence of the $d$-dimensional maximally coherent state $\Psi_d$:
$$C_R(\Psi_d) = d - 1.$$ -/
theorem robustnessOfCoherence_maxCoherentState (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    robustnessOfCoherence (maxCoherentState n) = (Fintype.card n : ℝ) - 1 := by
  have hΨ := isDensityMatrix_maxCoherentState n
  refine le_antisymm (robustnessOfCoherence_le_card_sub_one hΨ) ?_
  let S : CStarMatrix n n ℂ := (Fintype.card n : ℝ) • maxCoherentState n
  have hS_nonneg : 0 ≤ S := smul_nonneg (Nat.cast_nonneg _) hΨ.nonneg
  have hS_diag : ∀ i : n, S i i = 1 := by
    intro i
    simp only [S, CStarMatrix.smul_apply, maxCoherentState_apply, Complex.real_smul]
    have hne : ((Fintype.card n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact mul_inv_cancel₀ hne
  have htr : (CStarMatrix.trace (maxCoherentState n * S)).re = (Fintype.card n : ℝ) := by
    have hmul : maxCoherentState n * S = (Fintype.card n : ℝ) • maxCoherentState n := by
      dsimp [S]
      rw [mul_smul_comm]
      congr 1
      ext i j
      rw [CStarMatrix.mul_apply]
      simp only [maxCoherentState_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Complex.ofReal_natCast]
      have hne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hmul, trace_real_smul, hΨ.trace_eq_one, mul_one, Complex.ofReal_re]
  have hlow := le_one_add_robustnessOfCoherence_of_posSemidef hΨ hS_nonneg hS_diag
  rw [htr] at hlow
  linarith

end RobustnessOfCoherence

end Papers.arxiv_2404_14323
