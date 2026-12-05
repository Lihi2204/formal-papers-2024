module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v1), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_19096.Defs
import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Minimal Perturbed Dual-Unitary Model and Maximal-Disorder Projectors

Exact identities for the minimal perturbed dual-unitary circuit model (`sec:minexample`) and
computational-basis action of the `Z`-axis maximal-disorder projector `O_0^{(3)}` (Appendix C)
from `arXiv:2402.19096v1` (*"Structural Stability Hypothesis of Dual Unitary Quantum Chaos"*).

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v1`), Sec. `sec:minexample`
  (Eqs. `eq:model`, `eq:model2`, lines 750–792) and Appendix C (`sec:doublemoneta`, Eq. 1761,
  lines 1754–1766).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex MeasureTheory Filter
open scoped Kronecker

section SpecialGates

/-- At `ε₁ = ε₂ = π / 4`, the minimal model gate `minimalGate` reduces to the identity `1`
(`eq:model`, line 764). -/
theorem minimalGate_pi_div_four_eq_one :
    minimalGate (Real.pi / 4) (Real.pi / 4) = 1 := by
  rw [minimalGate_def, twoQubitGate_def]
  have hzero : (∑ k : Fin 3,
      ((![Real.pi / 4 - Real.pi / 4, Real.pi / 4 - Real.pi / 4, 0] k : ℝ) : ℂ) •
        xxCoupling k) = 0 := by simp [Fin.sum_univ_three]
  rw [hzero, smul_zero, NormedSpace.exp_zero]

/-- Two-qubit SWAP gate `|a b⟩ ↦ |b a⟩` on `Fin 2 × Fin 2`. -/
def swapGate : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p = (q.2, q.1) then 1 else 0

theorem swapGate_def :
    swapGate = Matrix.of fun p q ↦ if p = (q.2, q.1) then 1 else 0 := by rfl

@[simp]
theorem swapGate_apply (p q : Fin 2 × Fin 2) :
    swapGate p q = if p = (q.2, q.1) then 1 else 0 := by rfl

@[simp]
theorem swapGate_conjTranspose : swapGateᴴ = swapGate := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.conjTranspose_apply, swapGate_apply, Prod.ext_iff]
  by_cases h : q₁ = p₂ ∧ q₂ = p₁ <;> simp [h, eq_comm, and_comm]

@[simp]
theorem swapGate_mul_self : swapGate * swapGate = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, swapGate_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;> simp

theorem swapGate_mem_unitaryGroup :
    swapGate ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change swapGate * swapGateᴴ = 1
  rw [swapGate_conjTranspose, swapGate_mul_self]

@[simp]
theorem reshuffleGate_swapGate : reshuffleGate swapGate = swapGate := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [reshuffleGate_apply, swapGate_apply, Prod.ext_iff]
  by_cases h : i = l ∧ j = k <;> simp [h, eq_comm, and_comm]

theorem swapGate_isDualUnitary : IsDualUnitary swapGate := by
  rw [isDualUnitary_iff, reshuffleGate_swapGate]
  exact ⟨swapGate_mem_unitaryGroup, swapGate_mem_unitaryGroup⟩

/-- Heisenberg exchange identity `\sum_k \sigma^{(k)} \otimes \sigma^{(k)} = 2 \mathrm{SWAP} - I`.
-/
theorem sum_xxCoupling_eq :
    (∑ k : Fin 3, xxCoupling k) = (2 : ℂ) • swapGate - 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.sum_apply, xxCoupling_apply, pauliMat_def, pauliVec_def,
    TauCeti.pauli_apply, Matrix.sub_apply, Matrix.smul_apply, swapGate_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [Fin.sum_univ_three]
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    norm_num [Pi.single_apply, Matrix.of_apply]

private lemma hasSum_pow_div_factorial_complex (w : ℂ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * w ^ k) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) w).congr (fun k ↦ ?_)
  simp_rw [NormedSpace.expSeries_apply_eq]; simp [smul_eq_mul]

private lemma exp_smul_idempotent {m : Type*} [Fintype m] [DecidableEq m]
    (w : ℂ) {P : Matrix m m ℂ} (hP : P * P = P) :
    NormedSpace.exp (w • P) = (1 - P) + Complex.exp w • P := by
  have hpow : ∀ n : ℕ, (w • P) ^ (n + 1) = w ^ (n + 1) • P := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  ext i j
  have hseries := Matrix.exp_series_hasSum_exp_apply (w • P) i j
  have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_pow_div_factorial_complex w)
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_mul] at h0
  have hfull : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • ((w • P) ^ k) i j)
      ((1 : Matrix m m ℂ) i j + (Complex.exp w - 1) * P i j) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero, add_sub_cancel_left]
    convert h0.mul_right (P i j) using 1
    ext n; simp only [hpow n, Matrix.smul_apply, smul_eq_mul, Rat.smul_def, Rat.cast_inv,
      Rat.cast_natCast]; ring
  simpa [sub_eq_add_neg, add_mul, sub_mul, add_assoc, add_left_comm, add_comm] using
    hseries.unique hfull

/-- At `J₁ = J₂ = J₃ = π / 4`, the two-qubit interaction gate equals `e^{i\pi/4} \mathrm{SWAP}`
(`sec:minexample`, line 768). -/
theorem twoQubitGate_pi_div_four_eq_swap :
    twoQubitGate ![Real.pi / 4, Real.pi / 4, Real.pi / 4] =
      Complex.exp (I * (Real.pi / 4 : ℂ)) • swapGate := by
  rw [twoQubitGate_def]
  set Pplus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℂ) • (1 + swapGate)
  set Pminus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℂ) • (1 - swapGate)
  have hPp : Pplus * Pplus = Pplus := by
    simp only [Pplus, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, swapGate_mul_self]
    ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hPm : Pminus * Pminus = Pminus := by
    simp only [Pminus, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, swapGate_mul_self]
    ext p q; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPpPm : Pplus * Pminus = 0 := by
    simp only [Pplus, Pminus, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one,
      swapGate_mul_self]
    ext p q; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.zero_apply, smul_eq_mul]; ring
  have hPmPp : Pminus * Pplus = 0 := by
    simp only [Pplus, Pminus, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one,
      swapGate_mul_self]
    ext p q; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.zero_apply, smul_eq_mul]; ring
  have harg : (I • ∑ k : Fin 3,
      ((![Real.pi / 4, Real.pi / 4, Real.pi / 4] k : ℝ) : ℂ) • xxCoupling k) =
      (-(I * (Real.pi / 4 : ℂ))) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        ((I * (Real.pi / 2 : ℂ)) • Pplus + (-(I * (Real.pi / 2 : ℂ))) • Pminus) := by
    have hsum : (∑ k : Fin 3,
        ((![Real.pi / 4, Real.pi / 4, Real.pi / 4] k : ℝ) : ℂ) • xxCoupling k) =
        ((Real.pi : ℂ) / 4) • ∑ k : Fin 3, xxCoupling k := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.ofReal_div, Complex.ofReal_ofNat, smul_add]
    rw [hsum, sum_xxCoupling_eq]; ext p q
    simp only [Pplus, Pminus, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hcomm2 : Commute ((I * (Real.pi / 2 : ℂ)) • Pplus)
      ((-(I * (Real.pi / 2 : ℂ))) • Pminus) :=
    (show Commute Pplus Pminus by rw [Commute, SemiconjBy, hPpPm, hPmPp]).smul_left _
      |>.smul_right _
  rw [harg, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    Matrix.exp_add_of_commute _ _ hcomm2]
  have hexp1 : NormedSpace.exp
      ((-(I * (Real.pi / 4 : ℂ))) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
      Complex.exp (-(I * (Real.pi / 4 : ℂ))) • 1 := by
    rw [exp_smul_idempotent _ (one_mul 1), sub_self, zero_add]
  have h1mPp : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Pplus = Pminus := by
    ext p q; simp only [Pplus, Pminus, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have h1mPm : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - Pminus = Pplus := by
    ext p q; simp only [Pplus, Pminus, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hcexp_pos : Complex.exp (I * (Real.pi / 2 : ℂ)) = I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  have hcexp_neg : Complex.exp (-(I * (Real.pi / 2 : ℂ))) = -I := by
    rw [show -(I * (Real.pi / 2 : ℂ)) = (-(Real.pi / 2 : ℂ)) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.cos_pi_div_two, Complex.sin_neg, Complex.sin_pi_div_two]; simp
  rw [hexp1, exp_smul_idempotent _ hPp, exp_smul_idempotent _ hPm, h1mPp, h1mPm,
    hcexp_pos, hcexp_neg]
  have hprod : (Pminus + I • Pplus) * (Pplus + (-I) • Pminus) = I • swapGate := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hPpPm, hPmPp, hPp, hPm,
      smul_zero, zero_add, add_zero]
    ext p q; simp only [Pplus, Pminus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring_nf
  have hphase : Complex.exp (-(I * (Real.pi / 4 : ℂ))) * I =
      Complex.exp (I * (Real.pi / 4 : ℂ)) := by
    rw [show Complex.exp (-(I * (Real.pi / 4 : ℂ))) * I =
        Complex.exp (-(I * (Real.pi / 4 : ℂ))) * Complex.exp (I * (Real.pi / 2 : ℂ)) by
      rw [hcexp_pos], ← Complex.exp_add]; congr 1; ring
  rw [hprod, Matrix.smul_mul, Matrix.one_mul, smul_smul, hphase]

end SpecialGates

section DisorderProjector

/-- Sum of single-site Pauli operators `\sum_{\tau=0}^{t-1} \sigma^{(\alpha)}_{\tau + s}`
on the `2t`-qubit time lattice (`parity = 0` for `s = 0`, `parity = 1` for `s = 1/2`). -/
def pauliSumOp (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
  ∑ τ : Fin t, evenBrickLayer (fun j : Fin t ↦
    if j = τ then (if parity = 0 then pauliMat α ⊗ₖ 1 else 1 ⊗ₖ pauliMat α) else 1)

theorem pauliSumOp_def (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    pauliSumOp t parity α = ∑ τ : Fin t, evenBrickLayer (fun j : Fin t ↦
      if j = τ then (if parity = 0 then pauliMat α ⊗ₖ 1 else 1 ⊗ₖ pauliMat α) else 1) := by rfl

/-- Commutator generator `H_s^{(\alpha)} = \sum_\tau \sigma^{(\alpha)}_{\tau+s} \otimes 1 -
1 \otimes (\sigma^{(\alpha)}_{\tau+s})^*` for the maximal-disorder projector `eq:model2`. -/
def minimalDisorderGen (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  pauliSumOp t parity α ⊗ₖ 1 - 1 ⊗ₖ conjMat (pauliSumOp t parity α)

theorem minimalDisorderGen_def (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    minimalDisorderGen t parity α =
      pauliSumOp t parity α ⊗ₖ 1 - 1 ⊗ₖ conjMat (pauliSumOp t parity α) := by rfl

theorem minimalDisorderProj_eq_cfc (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    minimalDisorderProj t parity α =
      cfc (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) (minimalDisorderGen t parity α) := by
  rw [minimalDisorderProj_def]; dsimp only; rw [← pauliSumOp_def, ← minimalDisorderGen_def]

theorem isHermitian_pauliSumOp (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    (pauliSumOp t parity α).IsHermitian := by
  rw [pauliSumOp_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun τ _ ↦ ?_)
  rw [evenBrickLayer_conjTranspose]; congr 1; funext j
  split_ifs
  · simp [Matrix.conjTranspose_kronecker]
  · simp [Matrix.conjTranspose_kronecker]
  · simp

theorem isHermitian_minimalDisorderGen (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    (minimalDisorderGen t parity α).IsHermitian := by
  rw [minimalDisorderGen_def, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    (isHermitian_pauliSumOp t parity α).eq, ← conjMat_conjTranspose,
    (isHermitian_pauliSumOp t parity α).eq]

/-- `minimalDisorderProj t parity α` is Hermitian. -/
theorem isHermitian_minimalDisorderProj (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    (minimalDisorderProj t parity α).IsHermitian := by
  rw [minimalDisorderProj_eq_cfc]
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

/-- `minimalDisorderProj t parity α` is idempotent. -/
theorem minimalDisorderProj_mul_self (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    minimalDisorderProj t parity α * minimalDisorderProj t parity α =
      minimalDisorderProj t parity α := by
  rw [minimalDisorderProj_eq_cfc]
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hmul := cfc_mul f f (minimalDisorderGen t parity α)
    ((minimalDisorderGen t parity α).finite_real_spectrum.continuousOn f)
    ((minimalDisorderGen t parity α).finite_real_spectrum.continuousOn f)
  rw [← hmul]; refine cfc_congr (fun x _ ↦ ?_)
  by_cases hx : x = 0 <;> simp [f, hx]

private lemma toEuclideanLin_toLp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    WithLp.ofLp (Matrix.toEuclideanLin A (WithLp.toLp 2 v)) = A *ᵥ v := rfl

/-- `minimalDisorderProj t parity α` projects onto the kernel of `minimalDisorderGen t parity α`.
-/
theorem minimalDisorderProj_mulVec_eq_self_iff (t : ℕ) (parity : Fin 2) (α : Fin 3)
    (v : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) → ℂ) :
    minimalDisorderProj t parity α *ᵥ v = v ↔ minimalDisorderGen t parity α *ᵥ v = 0 := by
  have hH := isHermitian_minimalDisorderGen t parity α
  constructor
  · intro hv
    have hmul : minimalDisorderGen t parity α * minimalDisorderProj t parity α = 0 := by
      rw [minimalDisorderProj_eq_cfc, hH.mul_cfc,
        cfc_congr (fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx] :
          ∀ x ∈ spectrum ℝ (minimalDisorderGen t parity α),
            x * (if x = 0 then (1 : ℝ) else 0) = 0),
        cfc_const_zero]
    rw [← hv, Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  · intro hv
    have hlin : Matrix.toEuclideanLin (minimalDisorderGen t parity α) (WithLp.toLp 2 v) =
        ((0 : ℝ) : ℂ) • (WithLp.toLp 2 v) := by apply WithLp.ofLp_injective; simp [hv]
    have hv' := congrArg WithLp.ofLp (hH.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) hlin)
    rw [toEuclideanLin_toLp_apply, ← minimalDisorderProj_eq_cfc, WithLp.ofLp_smul] at hv'
    rw [hv']; split_ifs with h
    · simp
    · exact absurd rfl h

/-- Limit `σ → ∞` characterization of the maximal-disorder projector (`eq:model2`, line 762). -/
theorem tendsto_exp_minimalDisorderProj (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    Filter.Tendsto
      (fun σ : ℝ ↦
        NormedSpace.exp ((-(σ ^ 2 / 2 : ℂ)) • (minimalDisorderGen t parity α ^ 2)))
      Filter.atTop (nhds (minimalDisorderProj t parity α)) := by
  have hH := isHermitian_minimalDisorderGen t parity α
  set H := minimalDisorderGen t parity α
  have hspec : ∀ σ : ℝ, NormedSpace.exp ((-(σ ^ 2 / 2 : ℂ)) • (H ^ 2)) =
      cfc (fun x : ℝ ↦ Real.exp (-(σ ^ 2 / 2) * x ^ 2)) H := by
    intro σ
    have hHerm : ((-(σ ^ 2 / 2 : ℝ)) • (H ^ 2)).IsHermitian := by
      simp [Matrix.IsHermitian, pow_two, hH.eq]
    have hsmul : (-(σ ^ 2 / 2 : ℂ)) • (H ^ 2) = (-(σ ^ 2 / 2 : ℝ)) • (H ^ 2) := by ext p q; simp
    rw [hsmul, ← hHerm.cfc_exp]
    have hpow : cfc (fun x : ℝ ↦ x ^ 2) H = H ^ 2 := cfc_pow_id H 2 hH.isSelfAdjoint
    have hcm := cfc_const_mul (-(σ ^ 2 / 2)) (fun x : ℝ ↦ x ^ 2) H
      (H.finite_real_spectrum.continuousOn _)
    have hcmp := cfc_comp' Real.exp (fun x : ℝ ↦ -(σ ^ 2 / 2) * x ^ 2) H
      Real.continuous_exp.continuousOn (H.finite_real_spectrum.continuousOn _)
    rw [← hpow, ← hcm, ← hcmp]
  simp_rw [hspec, minimalDisorderProj_eq_cfc]
  refine TauCeti.tendsto_matrix_cfc_fun (fun x ↦ ?_) H
  by_cases hx : x = 0
  · subst hx; simp
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hlim : Filter.Tendsto (fun σ : ℝ ↦ -(σ ^ 2 / 2) * x ^ 2) Filter.atTop Filter.atBot := by
      have hsq : Filter.Tendsto (fun σ : ℝ ↦ σ ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)
      refine (Filter.tendsto_neg_atTop_atBot.comp
        (hsq.atTop_mul_const (r := x ^ 2 / 2) (half_pos hx2))).congr (fun σ ↦ ?_)
      dsimp only [Function.comp_def]; ring
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    exact Real.tendsto_exp_atBot.comp hlim

theorem conjMat_exp {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    conjMat (NormedSpace.exp A) = NormedSpace.exp (conjMat A) := by
  have h : ∀ B : Matrix m m ℂ, conjMat B = Bᴴᵀ := fun B ↦ by ext i j; simp
  rw [h, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, ← h]

private lemma exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix n n ℂ) := by
  have hpow : ∀ k : ℕ, (A ⊗ₖ (1 : Matrix n n ℂ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n ℂ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, one_mul, ← pow_succ]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases hij : i₂ = j₂
  · subst hij; simpa using Matrix.exp_apply_eq_of_forall_pow_apply_eq (A ⊗ₖ (1 : Matrix n n ℂ)) A
      (i₁, i₂) (j₁, i₂) i₁ j₁ (fun k ↦ by simp [hpow k])
  · have hser := Matrix.exp_series_hasSum_exp_apply (A ⊗ₖ (1 : Matrix n n ℂ)) (i₁, i₂) (j₁, j₂)
    have h0 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • ((A ⊗ₖ (1 : Matrix n n ℂ)) ^ k)
        (i₁, i₂) (j₁, j₂)) 0 := hasSum_zero.congr_fun (fun k ↦ by simp [hpow k, hij])
    simp [hser.unique h0, hij]

private lemma exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    NormedSpace.exp ((1 : Matrix m m ℂ) ⊗ₖ B) = (1 : Matrix m m ℂ) ⊗ₖ NormedSpace.exp B := by
  have hpow : ∀ k : ℕ, ((1 : Matrix m m ℂ) ⊗ₖ B) ^ k = (1 : Matrix m m ℂ) ⊗ₖ (B ^ k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, one_mul, ← pow_succ]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases hij : i₁ = j₁
  · subst hij; simpa using Matrix.exp_apply_eq_of_forall_pow_apply_eq ((1 : Matrix m m ℂ) ⊗ₖ B) B
      (i₁, i₂) (i₁, j₂) i₂ j₂ (fun k ↦ by simp [hpow k])
  · have hser := Matrix.exp_series_hasSum_exp_apply ((1 : Matrix m m ℂ) ⊗ₖ B) (i₁, i₂) (j₁, j₂)
    have h0 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (((1 : Matrix m m ℂ) ⊗ₖ B) ^ k)
        (i₁, i₂) (j₁, j₂)) 0 := hasSum_zero.congr_fun (fun k ↦ by simp [hpow k, hij])
    simp [hser.unique h0, hij]

theorem exp_pauliSumOp_kronecker_conj (t : ℕ) (parity : Fin 2) (α : Fin 3) (z : ℝ) :
    NormedSpace.exp ((I * (z : ℂ)) • pauliSumOp t parity α) ⊗ₖ
        conjMat (NormedSpace.exp ((I * (z : ℂ)) • pauliSumOp t parity α)) =
      NormedSpace.exp ((I * (z : ℂ)) • minimalDisorderGen t parity α) := by
  have hconj : conjMat ((I * (z : ℂ)) • pauliSumOp t parity α) =
      (-(I * (z : ℂ))) • conjMat (pauliSumOp t parity α) := by
    rw [conjMat_smul, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  rw [conjMat_exp, hconj]
  have hsplit : (I * (z : ℂ)) • minimalDisorderGen t parity α =
      ((I * (z : ℂ)) • pauliSumOp t parity α) ⊗ₖ 1 +
        1 ⊗ₖ ((-(I * (z : ℂ))) • conjMat (pauliSumOp t parity α)) := by
    rw [minimalDisorderGen_def, smul_sub, Matrix.smul_kronecker, Matrix.kronecker_smul,
      sub_eq_add_neg, ← neg_smul]
  have hcomm : Commute (((I * (z : ℂ)) • pauliSumOp t parity α) ⊗ₖ
        (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ))
      (1 ⊗ₖ ((-(I * (z : ℂ))) • conjMat (pauliSumOp t parity α))) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_kronecker_one, exp_one_kronecker,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

private lemma integral_cexp_gaussianReal (c : ℝ) :
    ∫ θ : ℝ, Complex.exp (I * ((c * θ : ℝ) : ℂ)) ∂(ProbabilityTheory.gaussianReal 0 1) =
      Complex.exp (-(c : ℂ) ^ 2 / 2) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) c
  rw [MeasureTheory.charFun_apply_real, show (fun x : ℝ ↦ Complex.exp ((c : ℂ) * (x : ℂ) * I)) =
    fun x : ℝ ↦ Complex.exp (I * ((c * x : ℝ) : ℂ)) from by ext x; congr 1; push_cast; ring] at hcf
  rw [hcf]; congr 1; simp; ring

private lemma matrixExpectation_gaussianReal_exp_I_smul {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (σ : ℝ) :
    matrixExpectation (ProbabilityTheory.gaussianReal 0 1)
        (fun θ : ℝ ↦ NormedSpace.exp ((I * (σ * θ : ℂ)) • H)) =
      NormedSpace.exp ((-(σ ^ 2 / 2 : ℂ)) • (H ^ 2)) := by
  let U : (Matrix m m ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  have hspec : H = (U : Matrix m m ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      (↑U⁻¹ : Matrix m m ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hH2 : H ^ 2 = (U : Matrix m m ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ) ^ 2) *
      (↑U⁻¹ : Matrix m m ℂ) := by
    rw [pow_two]; conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑U⁻¹ : Matrix m m ℂ) (U : Matrix m m ℂ),
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    congr 3; ext i; ring
  have hexp_diag : ∀ d : m → ℂ,
      NormedSpace.exp ((U : Matrix m m ℂ) * diagonal d * (↑U⁻¹ : Matrix m m ℂ)) =
        (U : Matrix m m ℂ) * diagonal (fun i ↦ Complex.exp (d i)) * (↑U⁻¹ : Matrix m m ℂ) := by
    intro d; rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.exp_eq_exp_ℂ]
  have hexp_lhs : ∀ θ : ℝ, NormedSpace.exp ((I * (σ * θ : ℂ)) • H) =
      (U : Matrix m m ℂ) *
        diagonal (fun i ↦ Complex.exp (I * ((σ * hH.eigenvalues i * θ : ℝ) : ℂ))) *
        (↑U⁻¹ : Matrix m m ℂ) := by
    intro θ; rw [← hexp_diag]; congr 1; conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← mul_smul_comm, ← diagonal_smul]
    congr 3; ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hexp_rhs : NormedSpace.exp ((-(σ ^ 2 / 2 : ℂ)) • (H ^ 2)) = (U : Matrix m m ℂ) *
      diagonal (fun i ↦ Complex.exp (-((σ * hH.eigenvalues i : ℝ) : ℂ) ^ 2 / 2)) *
      (↑U⁻¹ : Matrix m m ℂ) := by
    rw [← hexp_diag]; congr 1; conv_lhs => rw [hH2]
    rw [← Matrix.smul_mul, ← mul_smul_comm, ← diagonal_smul]
    congr 3; ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [hexp_rhs]; ext a b; rw [matrixExpectation_apply]
  have hmul_diag : ∀ d : m → ℂ, ((U : Matrix m m ℂ) * diagonal d * (↑U⁻¹ : Matrix m m ℂ)) a b =
      ∑ i : m, ((U : Matrix m m ℂ) a i * (↑U⁻¹ : Matrix m m ℂ) i b) * d i := by
    intro d; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  simp_rw [hexp_lhs, hmul_diag]
  have hint : ∀ i : m,
      Integrable (fun θ : ℝ ↦ ((U : Matrix m m ℂ) a i * (↑U⁻¹ : Matrix m m ℂ) i b) *
          Complex.exp (I * ((σ * hH.eigenvalues i * θ : ℝ) : ℂ)))
        (ProbabilityTheory.gaussianReal 0 1) := by
    intro i; refine Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _
    · exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards with θ; rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint i)]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [MeasureTheory.integral_const_mul, integral_cexp_gaussianReal (σ * hH.eigenvalues i)]

/-- Gaussian expectation identity for single-axis Pauli disorder (`sec:minexample`, line 755). -/
theorem matrixExpectation_gaussianReal_minimalDisorderGen
    (t : ℕ) (parity : Fin 2) (α : Fin 3) (σ : ℝ) :
    matrixExpectation (ProbabilityTheory.gaussianReal 0 1)
        (fun θ : ℝ ↦
          NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ⊗ₖ
            conjMat (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α))) =
      NormedSpace.exp ((-(σ ^ 2 / 2 : ℂ)) • (minimalDisorderGen t parity α ^ 2)) := by
  have heq : (fun θ : ℝ ↦
      NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ⊗ₖ
        conjMat (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α))) =
      fun θ : ℝ ↦ NormedSpace.exp ((I * (σ * θ : ℂ)) • minimalDisorderGen t parity α) := by
    ext θ a b; have h := exp_pauliSumOp_kronecker_conj t parity α (σ * θ)
    simpa [Complex.ofReal_mul] using congr_fun (congr_fun h a) b
  rw [heq]; simpa [Complex.ofReal_mul] using
    matrixExpectation_gaussianReal_exp_I_smul (isHermitian_minimalDisorderGen t parity α) σ

theorem tendsto_matrixExpectation_gaussianReal_minimalDisorderProj
    (t : ℕ) (parity : Fin 2) (α : Fin 3) :
    Filter.Tendsto
      (fun σ : ℝ ↦
        matrixExpectation (ProbabilityTheory.gaussianReal 0 1)
          (fun θ : ℝ ↦
            NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ⊗ₖ
              conjMat (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α))))
      Filter.atTop (nhds (minimalDisorderProj t parity α)) := by
  simp_rw [matrixExpectation_gaussianReal_minimalDisorderGen]
  exact tendsto_exp_minimalDisorderProj t parity α

theorem commute_pauliSumOp_zero_one (t : ℕ) (α β : Fin 3) :
    Commute (pauliSumOp t 0 α) (pauliSumOp t 1 β) := by
  rw [pauliSumOp_def, pauliSumOp_def]
  refine Commute.sum_left _ _ _ (fun τ _ ↦ Commute.sum_right _ _ _ (fun τ' _ ↦ ?_))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]; rw [Commute, SemiconjBy, evenBrickLayer_mul, evenBrickLayer_mul]
  congr 1; ext j
  by_cases hτ : j = τ <;> by_cases hτ' : j = τ'
  · subst hτ; subst hτ'; simp only [↓reduceIte]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  · subst hτ; simp [hτ']
  · subst hτ'; simp [hτ]
  · simp [hτ, hτ']

theorem commute_minimalDisorderGen_zero_one (t : ℕ) (α β : Fin 3) :
    Commute (minimalDisorderGen t 0 α) (minimalDisorderGen t 1 β) := by
  have h1 := commute_pauliSumOp_zero_one t α β
  have h2 : Commute (conjMat (pauliSumOp t 0 α)) (conjMat (pauliSumOp t 1 β)) := by
    rw [Commute, SemiconjBy, ← conjMat_mul, ← conjMat_mul, h1.eq]
  rw [minimalDisorderGen_def, minimalDisorderGen_def]
  refine Commute.sub_left (Commute.sub_right ?_ ?_) (Commute.sub_right ?_ ?_)
  · rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, h1.eq]
  · rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  · rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  · rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, h2.eq]

/-- Even (`s = 0`) and odd (`s = 1/2`) maximal-disorder projectors commute for all `α, β`. -/
theorem commute_minimalDisorderProj_zero_one (t : ℕ) (α β : Fin 3) :
    Commute (minimalDisorderProj t 0 α) (minimalDisorderProj t 1 β) := by
  have hcomm := commute_minimalDisorderGen_zero_one t α β
  have hA : Commute (minimalDisorderProj t 0 α) (minimalDisorderGen t 1 β) := by
    rw [minimalDisorderProj_eq_cfc]
    exact Commute.cfc hcomm (by rw [show star (minimalDisorderGen t 0 α) =
      minimalDisorderGen t 0 α from (isHermitian_minimalDisorderGen t 0 α).eq]; exact hcomm) _
  have hB : Commute (minimalDisorderProj t 1 β) (minimalDisorderProj t 0 α) := by
    rw [minimalDisorderProj_eq_cfc]
    exact Commute.cfc hA.symm (by rw [show star (minimalDisorderGen t 1 β) =
      minimalDisorderGen t 1 β from (isHermitian_minimalDisorderGen t 1 β).eq]; exact hA.symm) _
  exact hB.symm

private lemma exp_matrix_unitary_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (r : ℝ) :
    NormedSpace.exp ((I * (r : ℂ)) • H) ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp ((I * (r : ℂ)) • H) * (NormedSpace.exp ((I * (r : ℂ)) • H))ᴴ = 1
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal,
    show ((r : ℂ) * -I) • H = -((I * (r : ℂ)) • H) from by rw [← neg_smul]; congr 1; ring]
  have hcomm : Commute ((I * (r : ℂ)) • H) (-((I * (r : ℂ)) • H)) := Commute.neg_right rfl
  rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero]

private lemma unitary_entry_norm_le {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (i j : m) : ‖U i j‖ ≤ 1 := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : (U * Uᴴ) i i = 1 := by simp [hUU]
  have hre : ∑ k : m, ((U i k).re * (U i k).re + (U i k).im * (U i k).im) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re] using
      congrArg Complex.re h1
  have hsum : ∑ k : m, ‖U i k‖ ^ 2 = (1 : ℝ) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hre
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hj : ‖U i j‖ ^ 2 ≤ (1 : ℝ) := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

private lemma evenBrickLayer_siteInsert_exp (t : ℕ) (τ : Fin t)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : ℂ) :
    evenBrickLayer (fun j : Fin t ↦ if j = τ then NormedSpace.exp (c • A) else 1) =
      NormedSpace.exp (c • evenBrickLayer (fun j : Fin t ↦ if j = τ then A else 1)) := by
  let site (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    evenBrickLayer (fun j : Fin t ↦ if j = τ then B else 1)
  have h1 : site (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
    ext σ ρ
    by_cases h : σ = ρ
    · subst h; simp [site, evenBrickLayer_apply]
    · obtain ⟨j, hj⟩ : ∃ j, pairEquiv t σ j ≠ pairEquiv t ρ j := by
        by_contra hall; push Not at hall; exact h ((pairEquiv t).injective (funext hall))
      simp only [site, evenBrickLayer_apply, Matrix.one_apply, h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by split_ifs <;> simp [Matrix.one_apply_ne hj])
  have hmul : ∀ B₁ B₂, site B₁ * site B₂ = site (B₁ * B₂) := fun B₁ B₂ ↦ by
    dsimp only [site]; rw [evenBrickLayer_mul]; congr 1; ext j
    split_ifs <;> simp
  have hcs : ∀ (s : ℂ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      s • site B = site (s • B) := fun s B ↦ by
    ext σ ρ
    simp only [Matrix.smul_apply, smul_eq_mul, site, evenBrickLayer_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
    simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    have htail : (∏ j ∈ Finset.univ.erase τ,
        (if j = τ then s • B else (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
          (pairEquiv t σ j) (pairEquiv t ρ j)) =
        ∏ j ∈ Finset.univ.erase τ,
          (if j = τ then B else (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
            (pairEquiv t σ j) (pairEquiv t ρ j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [htail, mul_assoc]
  have hpow : ∀ k : ℕ, (c • site A) ^ k = site ((c • A) ^ k) := fun k ↦ by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, ih, hcs c A, hmul, ← pow_succ]
  change site (NormedSpace.exp (c • A)) = NormedSpace.exp (c • site A)
  ext σ ρ
  by_cases hother : ∀ j : Fin t, j ≠ τ → pairEquiv t σ j = pairEquiv t ρ j
  · have hpair : ∀ B, site B σ ρ = B (pairEquiv t σ τ) (pairEquiv t ρ τ) := fun B ↦ by
      simp only [site, evenBrickLayer_apply]
      rw [Finset.prod_eq_single τ]
      · simp
      · intro j _ hj; simp [hj, Matrix.one_apply, hother j hj]
      · intro hτ; exact absurd (Finset.mem_univ τ) hτ
    have hpow_eq : ∀ k : ℕ, ((c • site A) ^ k) σ ρ =
        ((c • A) ^ k) (pairEquiv t σ τ) (pairEquiv t ρ τ) := fun k ↦ by
      rw [hpow k, hpair]
    rw [hpair, Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ σ ρ _ _ hpow_eq]
  · push Not at hother
    rcases hother with ⟨j₀, hj₀_ne, hj₀⟩
    have hzero : ∀ B, site B σ ρ = 0 := fun B ↦ by
      simp only [site, evenBrickLayer_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀_ne, Matrix.one_apply_ne hj₀])
    have h0 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • ((c • site A) ^ k) σ ρ) 0 :=
      hasSum_zero.congr_fun fun k ↦ by rw [hpow k, hzero]; simp
    rw [hzero, (Matrix.exp_series_hasSum_exp_apply (c • site A) σ ρ).unique h0]

private lemma exp_sum_fin_of_commute {m : Type*} [Fintype m] [DecidableEq m] :
    ∀ (k : ℕ) (f : Fin k → Matrix m m ℂ),
      (∀ a b : Fin k, Commute (f a) (f b)) →
      NormedSpace.exp (∑ a : Fin k, f a) =
        (List.ofFn fun a : Fin k ↦ NormedSpace.exp (f a)).prod
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]
    have hcomm : Commute (f 0) (∑ a : Fin k, f a.succ) :=
      Commute.sum_right _ _ _ fun a _ ↦ hf 0 a.succ
    rw [Matrix.exp_add_of_commute _ _ hcomm,
      exp_sum_fin_of_commute k (fun a ↦ f a.succ) (fun a b ↦ hf a.succ b.succ)]

private lemma evenBrickLayer_prefix_prod (t : ℕ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ∀ k : ℕ, k ≤ t →
      evenBrickLayer (fun j : Fin t ↦ if j.1 < k then A else 1) =
        (List.ofFn fun τ : Fin k ↦
          evenBrickLayer (fun j : Fin t ↦ if j.1 = τ.1 then A else 1)).prod
  | 0, _ => by
    simp only [Nat.not_lt_zero, ↓reduceIte, List.ofFn_zero, List.prod_nil]
    ext σ ρ
    by_cases h : σ = ρ
    · subst h; simp [evenBrickLayer_apply]
    · obtain ⟨j, hj⟩ : ∃ j, pairEquiv t σ j ≠ pairEquiv t ρ j := by
        by_contra hall; push Not at hall; exact h ((pairEquiv t).injective (funext hall))
      simp only [evenBrickLayer_apply, Matrix.one_apply, h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  | k + 1, hk => by
    simp only [List.ofFn_succ', List.prod_concat, Fin.val_castSucc, Fin.val_last]
    rw [← evenBrickLayer_prefix_prod t A k (by omega), evenBrickLayer_mul]
    congr 1; ext j
    by_cases hlt : j.1 < k
    · have hne : j.1 ≠ k := by omega
      have hlt' : j.1 < k + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : j.1 = k
      · simp [heq]
      · have hlt' : ¬ (j.1 < k + 1) := by omega
        simp [hlt, heq, hlt']

private lemma evenBrickLayer_exp_pauli (t : ℕ) (parity : Fin 2) (α : Fin 3) (c : ℂ) :
    evenBrickLayer (fun _ : Fin t ↦ if parity = 0
        then NormedSpace.exp (c • pauliMat α) ⊗ₖ 1
        else 1 ⊗ₖ NormedSpace.exp (c • pauliMat α)) =
      NormedSpace.exp (c • pauliSumOp t parity α) := by
  let L : Fin t → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ := fun τ ↦
    evenBrickLayer (fun j : Fin t ↦
      if j = τ then (if parity = 0 then pauliMat α ⊗ₖ 1 else 1 ⊗ₖ pauliMat α) else 1)
  have hcomm : ∀ a b : Fin t, Commute (c • L a) (c • L b) := fun a b ↦ by
    refine Commute.smul_left (Commute.smul_right ?_ c) c
    dsimp only [L]; rw [Commute, SemiconjBy, evenBrickLayer_mul, evenBrickLayer_mul]
    congr 1; ext j
    by_cases ha : j = a <;> by_cases hb : j = b
    · subst ha; subst hb; rfl
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · simp [ha, hb]
  have hbase : evenBrickLayer (fun _ : Fin t ↦ if parity = 0
        then NormedSpace.exp (c • pauliMat α) ⊗ₖ 1
        else 1 ⊗ₖ NormedSpace.exp (c • pauliMat α)) =
      (List.ofFn fun τ : Fin t ↦ NormedSpace.exp (c • L τ)).prod := by
    have hpre := evenBrickLayer_prefix_prod t (if parity = 0
      then NormedSpace.exp (c • pauliMat α) ⊗ₖ 1
      else 1 ⊗ₖ NormedSpace.exp (c • pauliMat α)) t le_rfl
    have hconst : (fun j : Fin t ↦ if j.1 < t
        then (if parity = 0 then NormedSpace.exp (c • pauliMat α) ⊗ₖ 1
          else 1 ⊗ₖ NormedSpace.exp (c • pauliMat α))
        else 1) = fun _ : Fin t ↦ if parity = 0
        then NormedSpace.exp (c • pauliMat α) ⊗ₖ 1
        else 1 ⊗ₖ NormedSpace.exp (c • pauliMat α) := by
      ext j p q; simp [j.2]
    rw [hconst] at hpre
    rw [hpre]
    congr 1
    refine List.ofFn_inj.mpr (funext fun τ ↦ ?_)
    have hif : (fun j : Fin t ↦ if j.1 = τ.1 then (if parity = 0
          then NormedSpace.exp (c • pauliMat α) ⊗ₖ 1
          else 1 ⊗ₖ NormedSpace.exp (c • pauliMat α)) else 1) =
        fun j : Fin t ↦ if j = τ then (if parity = 0
          then NormedSpace.exp (c • pauliMat α) ⊗ₖ 1
          else 1 ⊗ₖ NormedSpace.exp (c • pauliMat α)) else 1 := by
      ext j p q; simp_rw [← Fin.ext_iff]
    rw [hif]
    by_cases hp : parity = 0
    · simp only [hp, ↓reduceIte]
      rw [← exp_kronecker_one, Matrix.smul_kronecker,
        evenBrickLayer_siteInsert_exp t τ (pauliMat α ⊗ₖ 1) c]
      simp [L, hp]
    · simp only [hp, ↓reduceIte]
      rw [← exp_one_kronecker, Matrix.kronecker_smul,
        evenBrickLayer_siteInsert_exp t τ (1 ⊗ₖ pauliMat α) c]
      simp [L, hp]
  rw [hbase, ← exp_sum_fin_of_commute t (fun τ ↦ c • L τ) hcomm, pauliSumOp_def, Finset.smul_sum]

/-- Four-angle independent standard Gaussian disorder measure `gaussianReal 0 1` on `ℝ⁴` for
`(θ^(1), θ^(3), φ^(1), φ^(3))` in the minimal-model maximal-disorder limit (`eq:model2`, lines
755, 810–813). -/
noncomputable def minimalDisorderMeasure : Measure (ℝ × ℝ × ℝ × ℝ) :=
  let γ := ProbabilityTheory.gaussianReal 0 1
  γ.prod (γ.prod (γ.prod γ))

instance instIsProbabilityMeasureMinimalDisorder :
    IsProbabilityMeasure minimalDisorderMeasure := by
  unfold minimalDisorderMeasure; infer_instance

/-- Single-qubit `u_x(θ^(1), θ^(3)) = exp(i σ θ^(1) σ^(1)) exp(i σ θ^(3) σ^(3))` (`line 811`).
-/
noncomputable def minimalDisorderU (σ : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((I * (σ * ω.1 : ℂ)) • pauliMat 0) *
    NormedSpace.exp ((I * (σ * ω.2.1 : ℂ)) • pauliMat 2)

/-- Single-qubit `v_x(φ^(1), φ^(3)) = exp(i σ φ^(1) σ^(1)) exp(i σ φ^(3) σ^(3))` (`line 812`).
-/
noncomputable def minimalDisorderV (σ : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((I * (σ * ω.2.2.1 : ℂ)) • pauliMat 0) *
    NormedSpace.exp ((I * (σ * ω.2.2.2 : ℂ)) • pauliMat 2)

theorem minimalDisorderU_mem_unitaryGroup (σ : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    minimalDisorderU σ ω ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _
    (by simpa [Complex.ofReal_mul] using
      exp_matrix_unitary_of_isHermitian (isHermitian_pauliMat 0) (σ * ω.1))
    (by simpa [Complex.ofReal_mul] using
      exp_matrix_unitary_of_isHermitian (isHermitian_pauliMat 2) (σ * ω.2.1))

theorem minimalDisorderV_mem_unitaryGroup (σ : ℝ) (ω : ℝ × ℝ × ℝ × ℝ) :
    minimalDisorderV σ ω ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _
    (by simpa [Complex.ofReal_mul] using
      exp_matrix_unitary_of_isHermitian (isHermitian_pauliMat 0) (σ * ω.2.2.1))
    (by simpa [Complex.ofReal_mul] using
      exp_matrix_unitary_of_isHermitian (isHermitian_pauliMat 2) (σ * ω.2.2.2))

private lemma measurable_exp_pauliSumOp (t : ℕ) (parity : Fin 2) (α : Fin 3) (σ : ℝ) :
    Measurable (fun θ : ℝ ↦
      NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ⊗ₖ
        conjMat (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α))) := by
  have hH := isHermitian_pauliSumOp t parity α
  let U : (Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)ˣ :=
    Unitary.toUnits hH.eigenvectorUnitary
  have hspec : pauliSumOp t parity α =
      (U : Matrix _ _ ℂ) * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (↑U⁻¹ : Matrix _ _ ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hexp_entry : ∀ a b (θ : ℝ),
      NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) a b =
        ∑ k, ((U : Matrix _ _ ℂ) a k * (↑U⁻¹ : Matrix _ _ ℂ) k b) *
          Complex.exp (I * ((σ * hH.eigenvalues k * θ : ℝ) : ℂ)) := fun a b θ ↦ by
    have hsm : (I * (σ * θ : ℂ)) • pauliSumOp t parity α = (U : Matrix _ _ ℂ) *
        diagonal (fun k ↦ I * ((σ * hH.eigenvalues k * θ : ℝ) : ℂ)) *
        (↑U⁻¹ : Matrix _ _ ℂ) := by
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← mul_smul_comm, ← diagonal_smul]
      congr 3; ext k; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsm, Matrix.exp_units_conj, Matrix.exp_diagonal]
    have hd : (NormedSpace.exp fun k ↦ I * ((σ * hH.eigenvalues k * θ : ℝ) : ℂ)) =
        fun k ↦ Complex.exp (I * ((σ * hH.eigenvalues k * θ : ℝ) : ℂ)) :=
      funext fun k ↦ by rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    rw [hd, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hmeas_entry : ∀ a b, Measurable (fun θ : ℝ ↦
      NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) a b) := fun a b ↦ by
    simp_rw [hexp_entry a b]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).measurable
  refine Matrix.measurable_iff.mpr fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def]
  exact (hmeas_entry i₁ j₁).mul (continuous_conj.measurable.comp (hmeas_entry i₂ j₂))

private lemma integrable_exp_pauliSumOp (t : ℕ) (parity : Fin 2) (α : Fin 3) (σ : ℝ) (i j) :
    Integrable (fun θ : ℝ ↦
      (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ⊗ₖ
        conjMat (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α))) i j)
      (ProbabilityTheory.gaussianReal 0 1) := by
  refine Integrable.of_bound
    ((Matrix.measurable_apply.comp (measurable_exp_pauliSumOp t parity α σ)).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hU : NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ∈
      Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
    simpa [Complex.ofReal_mul] using
      exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t parity α) (σ * θ)
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
  simpa only [one_mul] using mul_le_mul
    (unitary_entry_norm_le hU i.1 j.1) (unitary_entry_norm_le hU i.2 j.2)
    (norm_nonneg _) zero_le_one

private lemma matrixExpectation_prod_mul' {Ω₁ Ω₂ l m n : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype m]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (F : Ω₁ → Matrix l m ℂ) (G : Ω₂ → Matrix m n ℂ)
    (hF : ∀ i k, Integrable (fun ω ↦ F ω i k) μ₁)
    (hG : ∀ k j, Integrable (fun ω ↦ G ω k j) μ₂) :
    matrixExpectation (μ₁.prod μ₂) (fun z ↦ F z.1 * G z.2) =
      matrixExpectation μ₁ F * matrixExpectation μ₂ G := by
  ext i j; simp only [matrixExpectation_apply, Matrix.mul_apply]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hF i k).mul_prod (hG k j)]
  exact Finset.sum_congr rfl fun k _ ↦
    MeasureTheory.integral_prod_mul (fun ω₁ ↦ F ω₁ i k) (fun ω₂ ↦ G ω₂ k j)

/-- Exact finite-`σ` factorization of the 4-factor Gaussian `disorderChannel` (`eq:model2`). -/
theorem disorderChannel_minimalModel_eq_prod (t : ℕ) (σ : ℝ) :
    let γ := ProbabilityTheory.gaussianReal 0 1
    let E (parity : Fin 2) (α : Fin 3) := matrixExpectation γ fun θ : ℝ ↦
      NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ⊗ₖ
        conjMat (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α))
    disorderChannel minimalDisorderMeasure (minimalDisorderU σ) (minimalDisorderV σ) t =
      (E 0 0 * E 0 2) * (E 1 0 * E 1 2) := by
  intro γ E
  let F (parity : Fin 2) (α : Fin 3) (θ : ℝ) :=
    NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α) ⊗ₖ
      conjMat (NormedSpace.exp ((I * (σ * θ : ℂ)) • pauliSumOp t parity α))
  have hU_eq : ∀ ω : ℝ × ℝ × ℝ × ℝ,
      let uOp := evenBrickLayer (fun _ : Fin t ↦ minimalDisorderU σ ω ⊗ₖ 1)
      uOp ⊗ₖ conjMat uOp = F 0 0 ω.1 * F 0 2 ω.2.1 := fun ω ↦ by
    intro uOp
    have huOp : uOp = NormedSpace.exp ((I * (σ * ω.1 : ℂ)) • pauliSumOp t 0 0) *
        NormedSpace.exp ((I * (σ * ω.2.1 : ℂ)) • pauliSumOp t 0 2) := by
      dsimp only [uOp, minimalDisorderU]
      have hm : (fun _ : Fin t ↦
            (NormedSpace.exp ((I * (σ * ω.1 : ℂ)) • pauliMat 0) *
              NormedSpace.exp ((I * (σ * ω.2.1 : ℂ)) • pauliMat 2)) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          fun _ ↦ (NormedSpace.exp ((I * (σ * ω.1 : ℂ)) • pauliMat 0) ⊗ₖ 1) *
            (NormedSpace.exp ((I * (σ * ω.2.1 : ℂ)) • pauliMat 2) ⊗ₖ 1) := by
        ext j; rw [← Matrix.mul_kronecker_mul, mul_one]
      rw [hm, ← evenBrickLayer_mul]
      simpa using congrArg₂ (· * ·)
        (evenBrickLayer_exp_pauli t 0 0 (I * (σ * ω.1 : ℂ)))
        (evenBrickLayer_exp_pauli t 0 2 (I * (σ * ω.2.1 : ℂ)))
    rw [huOp, conjMat_mul, ← Matrix.mul_kronecker_mul]
  have hV_eq : ∀ ω : ℝ × ℝ × ℝ × ℝ,
      let vOp := evenBrickLayer (fun _ : Fin t ↦ 1 ⊗ₖ minimalDisorderV σ ω)
      vOp ⊗ₖ conjMat vOp = F 1 0 ω.2.2.1 * F 1 2 ω.2.2.2 := fun ω ↦ by
    intro vOp
    have hvOp : vOp = NormedSpace.exp ((I * (σ * ω.2.2.1 : ℂ)) • pauliSumOp t 1 0) *
        NormedSpace.exp ((I * (σ * ω.2.2.2 : ℂ)) • pauliSumOp t 1 2) := by
      dsimp only [vOp, minimalDisorderV]
      have hm : (fun _ : Fin t ↦
            (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              (NormedSpace.exp ((I * (σ * ω.2.2.1 : ℂ)) • pauliMat 0) *
                NormedSpace.exp ((I * (σ * ω.2.2.2 : ℂ)) • pauliMat 2))) =
          fun _ ↦ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              NormedSpace.exp ((I * (σ * ω.2.2.1 : ℂ)) • pauliMat 0)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              NormedSpace.exp ((I * (σ * ω.2.2.2 : ℂ)) • pauliMat 2)) := by
        ext j; rw [← Matrix.mul_kronecker_mul, one_mul]
      rw [hm, ← evenBrickLayer_mul]
      simpa using congrArg₂ (· * ·)
        (evenBrickLayer_exp_pauli t 1 0 (I * (σ * ω.2.2.1 : ℂ)))
        (evenBrickLayer_exp_pauli t 1 2 (I * (σ * ω.2.2.2 : ℂ)))
    rw [hvOp, conjMat_mul, ← Matrix.mul_kronecker_mul]
  have hF00 := integrable_exp_pauliSumOp t 0 0 σ
  have hF02 := integrable_exp_pauliSumOp t 0 2 σ
  have hF10 := integrable_exp_pauliSumOp t 1 0 σ
  have hF12 := integrable_exp_pauliSumOp t 1 2 σ
  have hfirst : matrixExpectation minimalDisorderMeasure (fun ω ↦ F 0 0 ω.1 * F 0 2 ω.2.1) =
      E 0 0 * E 0 2 := by
    rw [← matrixExpectation_prod_mul' γ γ (F 0 0) (F 0 2) hF00 hF02]
    ext i j; simp only [matrixExpectation_apply, minimalDisorderMeasure]
    have hint2 : Integrable (fun p : ℝ × ℝ ↦ (F 0 0 p.1 * F 0 2 p.2) i j) (γ.prod γ) := by
      simp only [Matrix.mul_apply]
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hF00 i k).mul_prod (hF02 k j)
    have hprod_id :
        (∫ ω : ℝ × ℝ × ℝ × ℝ, (F 0 0 ω.1 * F 0 2 ω.2.1) i j ∂(γ.prod (γ.prod (γ.prod γ)))) =
        ∫ z₁ : ℝ, ∫ z₂ : ℝ × ℝ × ℝ, (F 0 0 z₁ * F 0 2 z₂.1) i j ∂(γ.prod (γ.prod γ)) ∂γ := by
      refine MeasureTheory.integral_prod _ ?_
      have hm : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ ↦ (F 0 0 ω.1 * F 0 2 ω.2.1) i j) := by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun k _ ↦
          ((Matrix.measurable_apply.comp (measurable_exp_pauliSumOp t 0 0 σ)).comp
            measurable_fst).mul
          ((Matrix.measurable_apply.comp (measurable_exp_pauliSumOp t 0 2 σ)).comp
            (measurable_fst.comp measurable_snd))
      refine Integrable.of_bound hm.aestronglyMeasurable
          (Fintype.card ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) : ℝ)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Matrix.mul_apply]
      calc ‖∑ k, F 0 0 ω.1 i k * F 0 2 ω.2.1 k j‖
          ≤ ∑ k, ‖F 0 0 ω.1 i k * F 0 2 ω.2.1 k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hU1 : NormedSpace.exp ((I * (σ * ω.1 : ℂ)) • pauliSumOp t 0 0) ∈
              Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
            simpa [Complex.ofReal_mul] using
              exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 0 0) (σ * ω.1)
          have hU2 : NormedSpace.exp ((I * (σ * ω.2.1 : ℂ)) • pauliSumOp t 0 2) ∈
              Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
            simpa [Complex.ofReal_mul] using
              exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 0 2) (σ * ω.2.1)
          rw [norm_mul]
          calc ‖F 0 0 ω.1 i k‖ * ‖F 0 2 ω.2.1 k j‖
              ≤ 1 * 1 := mul_le_mul (by
                  simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                  simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU1 i.1 k.1)
                    (unitary_entry_norm_le hU1 i.2 k.2) (norm_nonneg _) zero_le_one)
                (by
                  simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                  simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU2 k.1 j.1)
                    (unitary_entry_norm_le hU2 k.2 j.2) (norm_nonneg _) zero_le_one)
                (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        _ = _ := by simp
    rw [hprod_id]
    have hinner : ∀ z₁ : ℝ,
        (∫ z₂ : ℝ × ℝ × ℝ, (F 0 0 z₁ * F 0 2 z₂.1) i j ∂(γ.prod (γ.prod γ))) =
          ∫ x : ℝ, (F 0 0 z₁ * F 0 2 x) i j ∂γ := fun z₁ ↦ by
      have hm : Measurable (fun z₂ : ℝ × ℝ × ℝ ↦ (F 0 0 z₁ * F 0 2 z₂.1) i j) := by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun k _ ↦
          measurable_const.mul ((Matrix.measurable_apply.comp
            (measurable_exp_pauliSumOp t 0 2 σ)).comp measurable_fst)
      have hint_z2 : Integrable (fun z₂ : ℝ × ℝ × ℝ ↦ (F 0 0 z₁ * F 0 2 z₂.1) i j)
          (γ.prod (γ.prod γ)) := by
        refine Integrable.of_bound hm.aestronglyMeasurable
          (Fintype.card ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) : ℝ)
          (Filter.Eventually.of_forall fun z₂ ↦ ?_)
        rw [Matrix.mul_apply]
        calc ‖∑ k, F 0 0 z₁ i k * F 0 2 z₂.1 k j‖
            ≤ ∑ k, ‖F 0 0 z₁ i k * F 0 2 z₂.1 k j‖ := norm_sum_le _ _
          _ ≤ ∑ _k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hU1 : NormedSpace.exp ((I * (σ * z₁ : ℂ)) • pauliSumOp t 0 0) ∈
                Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
              simpa [Complex.ofReal_mul] using
                exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 0 0) (σ * z₁)
            have hU2 : NormedSpace.exp ((I * (σ * z₂.1 : ℂ)) • pauliSumOp t 0 2) ∈
                Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
              simpa [Complex.ofReal_mul] using
                exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 0 2) (σ * z₂.1)
            rw [norm_mul]
            calc ‖F 0 0 z₁ i k‖ * ‖F 0 2 z₂.1 k j‖
                ≤ 1 * 1 := mul_le_mul (by
                    simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                    simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU1 i.1 k.1)
                      (unitary_entry_norm_le hU1 i.2 k.2) (norm_nonneg _) zero_le_one)
                  (by
                    simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                    simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU2 k.1 j.1)
                      (unitary_entry_norm_le hU2 k.2 j.2) (norm_nonneg _) zero_le_one)
                  (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          _ = _ := by simp
      rw [MeasureTheory.integral_prod _ hint_z2]
      simp [MeasureTheory.integral_const]
    simp_rw [hinner]
    exact (MeasureTheory.integral_prod _ hint2).symm
  have hsecond : matrixExpectation minimalDisorderMeasure (fun ω ↦ F 1 0 ω.2.2.1 * F 1 2 ω.2.2.2) =
      E 1 0 * E 1 2 := by
    rw [← matrixExpectation_prod_mul' γ γ (F 1 0) (F 1 2) hF10 hF12]
    ext i j; simp only [matrixExpectation_apply, minimalDisorderMeasure]
    have hint3 : Integrable (fun ω : ℝ × ℝ × ℝ × ℝ ↦ (F 1 0 ω.2.2.1 * F 1 2 ω.2.2.2) i j)
        (γ.prod (γ.prod (γ.prod γ))) := by
      have hm : Measurable (fun ω : ℝ × ℝ × ℝ × ℝ ↦ (F 1 0 ω.2.2.1 * F 1 2 ω.2.2.2) i j) := by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun k _ ↦
          ((Matrix.measurable_apply.comp (measurable_exp_pauliSumOp t 1 0 σ)).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
          ((Matrix.measurable_apply.comp (measurable_exp_pauliSumOp t 1 2 σ)).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (Fintype.card ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) : ℝ)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Matrix.mul_apply]
      calc ‖∑ k, F 1 0 ω.2.2.1 i k * F 1 2 ω.2.2.2 k j‖
          ≤ ∑ k, ‖F 1 0 ω.2.2.1 i k * F 1 2 ω.2.2.2 k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hU1 : NormedSpace.exp ((I * (σ * ω.2.2.1 : ℂ)) • pauliSumOp t 1 0) ∈
              Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
            simpa [Complex.ofReal_mul] using
              exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 1 0) (σ * ω.2.2.1)
          have hU2 : NormedSpace.exp ((I * (σ * ω.2.2.2 : ℂ)) • pauliSumOp t 1 2) ∈
              Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
            simpa [Complex.ofReal_mul] using
              exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 1 2) (σ * ω.2.2.2)
          rw [norm_mul]
          calc ‖F 1 0 ω.2.2.1 i k‖ * ‖F 1 2 ω.2.2.2 k j‖
              ≤ 1 * 1 := mul_le_mul (by
                  simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                  simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU1 i.1 k.1)
                    (unitary_entry_norm_le hU1 i.2 k.2) (norm_nonneg _) zero_le_one)
                (by
                  simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                  simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU2 k.1 j.1)
                    (unitary_entry_norm_le hU2 k.2 j.2) (norm_nonneg _) zero_le_one)
                (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        _ = _ := by simp
    have hprod1 : (∫ ω : ℝ × ℝ × ℝ × ℝ, (F 1 0 ω.2.2.1 * F 1 2 ω.2.2.2) i j
          ∂(γ.prod (γ.prod (γ.prod γ)))) =
        ∫ z : ℝ × ℝ × ℝ, (F 1 0 z.2.1 * F 1 2 z.2.2) i j ∂(γ.prod (γ.prod γ)) := by
      rw [MeasureTheory.integral_prod _ hint3]
      simp [MeasureTheory.integral_const]
    have hint4 : Integrable (fun z : ℝ × ℝ × ℝ ↦ (F 1 0 z.2.1 * F 1 2 z.2.2) i j)
        (γ.prod (γ.prod γ)) := by
      have hm : Measurable (fun z : ℝ × ℝ × ℝ ↦ (F 1 0 z.2.1 * F 1 2 z.2.2) i j) := by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun k _ ↦
          ((Matrix.measurable_apply.comp (measurable_exp_pauliSumOp t 1 0 σ)).comp
            (measurable_fst.comp measurable_snd)).mul
          ((Matrix.measurable_apply.comp (measurable_exp_pauliSumOp t 1 2 σ)).comp
            (measurable_snd.comp measurable_snd))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (Fintype.card ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) : ℝ)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Matrix.mul_apply]
      calc ‖∑ k, F 1 0 z.2.1 i k * F 1 2 z.2.2 k j‖
          ≤ ∑ k, ‖F 1 0 z.2.1 i k * F 1 2 z.2.2 k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hU1 : NormedSpace.exp ((I * (σ * z.2.1 : ℂ)) • pauliSumOp t 1 0) ∈
              Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
            simpa [Complex.ofReal_mul] using
              exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 1 0) (σ * z.2.1)
          have hU2 : NormedSpace.exp ((I * (σ * z.2.2 : ℂ)) • pauliSumOp t 1 2) ∈
              Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
            simpa [Complex.ofReal_mul] using
              exp_matrix_unitary_of_isHermitian (isHermitian_pauliSumOp t 1 2) (σ * z.2.2)
          rw [norm_mul]
          calc ‖F 1 0 z.2.1 i k‖ * ‖F 1 2 z.2.2 k j‖
              ≤ 1 * 1 := mul_le_mul (by
                  simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                  simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU1 i.1 k.1)
                    (unitary_entry_norm_le hU1 i.2 k.2) (norm_nonneg _) zero_le_one)
                (by
                  simp only [F, Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
                  simpa only [one_mul] using mul_le_mul (unitary_entry_norm_le hU2 k.1 j.1)
                    (unitary_entry_norm_le hU2 k.2 j.2) (norm_nonneg _) zero_le_one)
                (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        _ = _ := by simp
    rw [hprod1, MeasureTheory.integral_prod _ hint4]
    simp [MeasureTheory.integral_const]
  rw [disorderChannel_def]
  simp only [hU_eq, hV_eq, hfirst, hsecond]

/-- Maximal-disorder limit (`eq:model2`, lines 755–763, 810–813): as the Gaussian disorder scale
`σ → ∞`, the 4-factor disorder channel `\mathcal{O}` of `minimalDisorderU σ` and
`minimalDisorderV σ` converges to
`\mathcal{O}_0^{(1)} \mathcal{O}_{1/2}^{(1)} \mathcal{O}_0^{(3)} \mathcal{O}_{1/2}^{(3)}`. -/
theorem tendsto_disorderChannel_minimalModel_eq_model2 (t : ℕ) :
    Filter.Tendsto
      (fun σ : ℝ ↦
        disorderChannel minimalDisorderMeasure (minimalDisorderU σ) (minimalDisorderV σ) t)
      Filter.atTop
      (nhds (minimalDisorderProj t 0 0 * minimalDisorderProj t 1 0 *
        minimalDisorderProj t 0 2 * minimalDisorderProj t 1 2)) := by
  have hlim :=
    ((tendsto_matrixExpectation_gaussianReal_minimalDisorderProj t 0 0).mul
      (tendsto_matrixExpectation_gaussianReal_minimalDisorderProj t 0 2)).mul
    ((tendsto_matrixExpectation_gaussianReal_minimalDisorderProj t 1 0).mul
      (tendsto_matrixExpectation_gaussianReal_minimalDisorderProj t 1 2))
  have heq : (minimalDisorderProj t 0 0 * minimalDisorderProj t 0 2) *
        (minimalDisorderProj t 1 0 * minimalDisorderProj t 1 2) =
      minimalDisorderProj t 0 0 * minimalDisorderProj t 1 0 *
        minimalDisorderProj t 0 2 * minimalDisorderProj t 1 2 := by
    rw [Matrix.mul_assoc,
      ← Matrix.mul_assoc (minimalDisorderProj t 0 2) (minimalDisorderProj t 1 0),
      (commute_minimalDisorderProj_zero_one t 2 0).eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [heq] at hlim
  exact hlim.congr (fun σ ↦ (disorderChannel_minimalModel_eq_prod t σ).symm)

end DisorderProjector

section ZBasisAction

theorem pauliMat_two_eq_diagonal :
    pauliMat 2 = Matrix.diagonal (fun a : Fin 2 ↦ if a = 0 then (1 : ℂ) else -1) := by
  ext i j; rw [pauliMat_def, pauliVec_def, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem pauliSumOp_zero_two_eq_diagonal (t : ℕ) :
    pauliSumOp t 0 2 =
      Matrix.diagonal (fun σ : Fin (2 * t) → Fin 2 ↦
        ((∑ m : Fin t, if σ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1 : ℤ) : ℂ)) := by
  ext σ ρ; rw [pauliSumOp_def, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : σ = ρ
  · subst h; simp only [↓reduceIte, evenBrickLayer_apply, Fin.isValue, pauliMat_two_eq_diagonal]
    push_cast; refine Finset.sum_congr rfl (fun τ _ ↦ ?_)
    rw [Finset.prod_eq_single τ]
    · simp only [↓reduceIte, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
        pairEquiv_apply, mul_one]
    · intro j _ hj; simp [hj]
    · intro hτ; exact absurd (Finset.mem_univ τ) hτ
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero (fun τ _ ↦ ?_)
    simp only [evenBrickLayer_apply, Fin.isValue]
    obtain ⟨j, hj⟩ : ∃ j, pairEquiv t σ j ≠ pairEquiv t ρ j := by
      by_contra hall; push Not at hall; exact h ((pairEquiv t).injective (funext hall))
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [pairEquiv_apply, ne_eq, Prod.mk.injEq, not_and] at hj
    by_cases h1 : σ ⟨2 * j.1, by omega⟩ = ρ ⟨2 * j.1, by omega⟩
    · by_cases hjτ : j = τ
      · subst hjτ; simp only [↓reduceIte, Matrix.kroneckerMap_apply, pauliMat_two_eq_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply, pairEquiv_apply, h1, hj h1, mul_zero]
      · simp only [hjτ, ↓reduceIte, Matrix.one_apply, pairEquiv_apply, Prod.ext_iff, h1, hj h1,
          and_false]
    · by_cases hjτ : j = τ
      · subst hjτ; simp only [↓reduceIte, Matrix.kroneckerMap_apply, pauliMat_two_eq_diagonal,
          Matrix.diagonal_apply, pairEquiv_apply, h1, zero_mul]
      · simp only [hjτ, ↓reduceIte, Matrix.one_apply, pairEquiv_apply, Prod.ext_iff, h1,
          false_and]

theorem minimalDisorderGen_zero_two_eq_diagonal (t : ℕ) :
    minimalDisorderGen t 0 2 =
      Matrix.diagonal (fun p : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) ↦
        (((∑ m : Fin t, if p.1 ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1) -
          (∑ m : Fin t, if p.2 ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1) : ℤ) : ℂ)) := by
  rw [minimalDisorderGen_def, pauliSumOp_zero_two_eq_diagonal]
  ext ⟨σ₁, σ₂⟩ ⟨ρ₁, ρ₂⟩
  by_cases h1 : σ₁ = ρ₁ <;> by_cases h2 : σ₂ = ρ₂
  · subst h1 h2
    have hs : (∑ x : Fin t, (starRingEnd ℂ) (if σ₂ ⟨2 * x.1, by omega⟩ = 0 then 1 else -1)) =
        ∑ x : Fin t, if σ₂ ⟨2 * x.1, by omega⟩ = 0 then (1 : ℂ) else -1 :=
      Finset.sum_congr rfl (fun x _ ↦ by split_ifs <;> simp)
    simp [hs]
  all_goals simp [h1, h2]

/-- Computational-basis action of `O_0^{(3)}` (`minimalDisorderProj t 0 2`, Appendix C Eq. 1761).
-/
theorem minimalDisorderProj_zero_two_mulVec_single (t : ℕ)
    (σ₁ σ₂ : Fin (2 * t) → Fin 2) :
    minimalDisorderProj t 0 2 *ᵥ Pi.single (σ₁, σ₂) (1 : ℂ) =
      if (∑ m : Fin t, (if σ₁ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1)) =
          (∑ m : Fin t, (if σ₂ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1))
      then Pi.single (σ₁, σ₂) (1 : ℂ)
      else 0 := by
  let s₁ : ℤ := ∑ m : Fin t, if σ₁ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1
  let s₂ : ℤ := ∑ m : Fin t, if σ₂ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1
  let μ : ℝ := ((s₁ - s₂ : ℤ) : ℝ)
  have heig : minimalDisorderGen t 0 2 *ᵥ Pi.single (σ₁, σ₂) (1 : ℂ) =
      (μ : ℂ) • Pi.single (σ₁, σ₂) (1 : ℂ) := by
    rw [minimalDisorderGen_zero_two_eq_diagonal]; ext ⟨ρ₁, ρ₂⟩
    by_cases h : (ρ₁, ρ₂) = (σ₁, σ₂)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      simp only [Matrix.mulVec_diagonal, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one,
        μ, s₁, s₂, Complex.ofReal_intCast]
    · simp [Matrix.mulVec_diagonal, h]
  have hlin : Matrix.toEuclideanLin (minimalDisorderGen t 0 2)
      (WithLp.toLp 2 (Pi.single (σ₁, σ₂) (1 : ℂ))) =
      (μ : ℂ) • (WithLp.toLp 2 (Pi.single (σ₁, σ₂) (1 : ℂ))) := by
    apply WithLp.ofLp_injective; rw [toEuclideanLin_toLp_apply, heig, WithLp.ofLp_smul]
  have hv := congrArg WithLp.ofLp
    ((isHermitian_minimalDisorderGen t 0 2).toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) hlin)
  rw [toEuclideanLin_toLp_apply, WithLp.ofLp_smul, ← minimalDisorderProj_eq_cfc] at hv
  rw [hv]; have hμ : μ = 0 ↔ s₁ = s₂ := by simp [μ, sub_eq_zero]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hμ.mp h1) h2
  · exact absurd (hμ.mpr h2) h1
  · simp

/-- Equivalence between `Z`-spin sums and bit sums
`\sum_{m=0}^{t-1} f_{2m} = \sum_{m=0}^{t-1} b_{2m}` in Eq. 1761 of Appendix C. -/
theorem zSpinSum_eq_iff_evenSiteSum_eq (t : ℕ) (σ₁ σ₂ : Fin (2 * t) → Fin 2) :
    (∑ m : Fin t, (if σ₁ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1)) =
        (∑ m : Fin t, (if σ₂ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1)) ↔
      (∑ m : Fin t, (σ₁ ⟨2 * m.1, by omega⟩ : ℕ)) =
        ∑ m : Fin t, (σ₂ ⟨2 * m.1, by omega⟩ : ℕ) := by
  have hterm : ∀ σ : Fin (2 * t) → Fin 2,
      (∑ m : Fin t, (if σ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1)) =
        (t : ℤ) - 2 * ((∑ m : Fin t, (σ ⟨2 * m.1, by omega⟩ : ℕ) : ℕ) : ℤ) := by
    intro σ
    have hbit : ∀ m : Fin t, (if σ ⟨2 * m.1, by omega⟩ = 0 then (1 : ℤ) else -1) =
        1 - 2 * ((σ ⟨2 * m.1, by omega⟩ : ℕ) : ℤ) := by
      intro m; generalize σ ⟨2 * m.1, by omega⟩ = b; fin_cases b <;> norm_num
    simp_rw [hbit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Nat.cast_sum]
  rw [hterm σ₁, hterm σ₂]; omega

theorem minimalDisorderProj_zero_two_mulVec_single_eq_ite (t : ℕ)
    (σ₁ σ₂ : Fin (2 * t) → Fin 2) :
    minimalDisorderProj t 0 2 *ᵥ Pi.single (σ₁, σ₂) (1 : ℂ) =
      if (∑ m : Fin t, (σ₁ ⟨2 * m.1, by omega⟩ : ℕ)) =
          ∑ m : Fin t, (σ₂ ⟨2 * m.1, by omega⟩ : ℕ)
      then Pi.single (σ₁, σ₂) (1 : ℂ)
      else 0 := by
  simp only [minimalDisorderProj_zero_two_mulVec_single, zSpinSum_eq_iff_evenSiteSum_eq]

end ZBasisAction

end Papers.arxiv_2402_19096
