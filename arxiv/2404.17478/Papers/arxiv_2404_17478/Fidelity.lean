module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2404_17478.SpinFock
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermal Distribution and Gate Fidelities (`arXiv:2404.17478`, Appendix B)

This module formalizes Appendix B (`main.tex:793–853`): the bosonic thermal Boltzmann distribution,
Bell-basis state fidelity, finite-mode motional partial trace bridged to
`Cslib.Quantum.partialTraceRight`, and the weighted average gate-overlap fidelity.

## Main definitions

* `thermalProb`: bosonic thermal Boltzmann distribution `P_n = nbar^n / (nbar + 1)^{n+1}`
  (`main.tex:814, 827`).
* `ket00`, `targetBellState`, `diagSectorUnitary`, `targetMSUnitary`, `compositeState`,
  `blockDiagUnitary`, `bellFidelityMode`, `bellFidelity`, `averageFidelity`: two-qubit density
  matrices, partial trace via `Cslib.Quantum.partialTraceRight`, and exact Bell-state and average
  gate-overlap fidelities (`main.tex:795–839`).

## Main results

* `hasSum_thermalProb`, `hasSum_thermalProb_mean`: exact normalization `∑_n P_n = 1` and mean
  phonon number `∑_n n P_n = nbar`.
* `targetBellState_zero`, `partialTraceRight_blockDiag`: direct bridges to
  `Cslib.Quantum.maxEntangled` and `Cslib.Quantum.partialTraceRight`.
* `bellFidelity_diag_hamiltonian` (`eq:Bell fidelity sin dx dy`, independent of `d_z^{(n)}`),
  `bellFidelity_eq_one_iff` (`eq:opt Fid cond`), `bellFidelity_vacuum_eq_one_of_sub_eq_pi_div_two`
  (`eq:opt Fid cond n0`), `trace_diagSectorUnitary_mul_targetMS_conjTranspose`, and
  `averageFidelity_eq_one_of_dy_eq_neg_pi_div_two` (`eq:average fidelity dy`).
-/

public section

noncomputable section

open Complex Matrix
open scoped TensorProduct

namespace Papers.arxiv_2404_17478

/-! ### Appendix B: Thermal Boltzmann Distribution (`main.tex:814, 827`) -/

/-- Bosonic thermal Boltzmann population `P_n = nbar^n / (nbar + 1)^{n+1}` (`main.tex:814`). -/
def thermalProb (nbar : ℝ) (n : ℕ) : ℝ :=
  nbar ^ n / (nbar + 1) ^ (n + 1)

/-- Every thermal population is nonnegative for `nbar ≥ 0`. -/
theorem thermalProb_nonneg {nbar : ℝ} (hn : 0 ≤ nbar) (n : ℕ) :
    0 ≤ thermalProb nbar n := by
  unfold thermalProb
  positivity

/-- Zero-temperature vacuum limit `P_n(0) = δ_{n, 0}` (`main.tex:815`). -/
theorem thermalProb_zero_eq (n : ℕ) :
    thermalProb 0 n = if n = 0 then 1 else 0 := by
  unfold thermalProb
  cases n <;> simp

/-- Normalization of the thermal Boltzmann distribution: `∑_{n=0}^∞ P_n = 1`. -/
theorem hasSum_thermalProb {nbar : ℝ} (hn : 0 ≤ nbar) :
    HasSum (thermalProb nbar) 1 := by
  have hpos : 0 < nbar + 1 := by linarith
  have hq0 : 0 ≤ nbar / (nbar + 1) := div_nonneg hn hpos.le
  have hq1 : nbar / (nbar + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 / (nbar + 1))
  have hsum_val : 1 / (nbar + 1) * (1 - nbar / (nbar + 1))⁻¹ = 1 := by
    field_simp [hpos.ne']
    ring
  rw [hsum_val] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  unfold thermalProb
  rw [div_pow, pow_succ]
  field_simp [hpos.ne']

/-- Mean phonon number of the thermal Boltzmann distribution: `∑_{n=0}^∞ n P_n = nbar`. -/
theorem hasSum_thermalProb_mean {nbar : ℝ} (hn : 0 ≤ nbar) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * thermalProb nbar n) nbar := by
  have hpos : 0 < nbar + 1 := by linarith
  have hq_norm : ‖nbar / (nbar + 1)‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hn hpos.le), div_lt_one hpos]
    linarith
  have hseries := (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).mul_left (1 / (nbar + 1))
  have hval : 1 / (nbar + 1) * (nbar / (nbar + 1) / (1 - nbar / (nbar + 1)) ^ 2) = nbar := by
    field_simp [hpos.ne']
    ring
  rw [hval] at hseries
  refine hseries.congr_fun fun n ↦ ?_
  unfold thermalProb
  rw [div_pow, pow_succ]
  field_simp [hpos.ne']

/-! ### Appendix B: Two-Qubit States, Motional Partial Trace, Bell & Average Fidelity -/

/-- Initial two-qubit computational state `|00⟩` in `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
def ket00 : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  Cslib.Quantum.ket ((0 : Fin 2), (0 : Fin 2))

/-- Target entangled Bell state `|ψ_t(φ)⟩ = (|00⟩ + e^{i φ} |11⟩) / √2` (`main.tex:804`). -/
def targetBellState (φ : ℝ) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (Cslib.Quantum.ket ((0 : Fin 2), (0 : Fin 2)) +
      Complex.exp (Complex.I * (φ : ℂ)) • Cslib.Quantum.ket ((1 : Fin 2), (1 : Fin 2)))

/-- `|ψ_t(0)⟩` coincides with `Cslib.Quantum.maxEntangled (Fin 2)`. -/
theorem targetBellState_zero :
    targetBellState 0 = Cslib.Quantum.maxEntangled (Fin 2) := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [targetBellState, Cslib.Quantum.maxEntangled_apply, Cslib.Quantum.ket_apply]

/-- `ket00` is a unit vector, so `Cslib.Quantum.pureState ket00` is a valid density matrix. -/
theorem isDensityMatrix_pureState_ket00 :
    Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState ket00) := by
  apply Cslib.Quantum.isDensityMatrix_pureState
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp [ket00, Fin.sum_univ_two, Cslib.Quantum.ket_apply]

/-- `targetBellState φ` is a unit vector for every phase `φ ∈ ℝ`. -/
theorem norm_targetBellState (φ : ℝ) : ‖targetBellState φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  simp [targetBellState, Fin.sum_univ_two, Cslib.Quantum.ket_apply, hexp]
  norm_num

/-- Finite-mode composite initial state `ρ₀ ⊗ diag(P)` (`main.tex:804`). -/
def compositeState {N : ℕ} (P : Fin N → ℝ) (ρ₀ : TwoQubitOp) :
    Matrix ((Fin 2 × Fin 2) × Fin N) ((Fin 2 × Fin 2) × Fin N) ℂ :=
  Matrix.of fun ⟨i, n⟩ ⟨j, m⟩ ↦ if n = m then (P n : ℂ) * ρ₀ i j else 0

/-- Block-diagonal composite propagator `∑_n U_n ⊗ |n⟩⟨n|` on a finite Fock cutoff `Fin N`. -/
def blockDiagUnitary {N : ℕ} (U : Fin N → TwoQubitOp) :
    Matrix ((Fin 2 × Fin 2) × Fin N) ((Fin 2 × Fin 2) × Fin N) ℂ :=
  Matrix.of fun ⟨i, n⟩ ⟨j, m⟩ ↦ if n = m then U n i j else 0

/-- **Exact finite-mode motional partial trace via `Cslib.Quantum.partialTraceRight`
(`main.tex:796, 804`)**:
`Tr_motion { U_block (ρ₀ ⊗ diag(P)) U_block† } = ∑_n P_n U_n ρ₀ U_n†`. -/
theorem partialTraceRight_blockDiag {N : ℕ} (P : Fin N → ℝ) (ρ₀ : TwoQubitOp)
    (U : Fin N → TwoQubitOp) :
    Cslib.Quantum.partialTraceRight
        (blockDiagUnitary U * compositeState P ρ₀ * (blockDiagUnitary U)ᴴ) =
      ∑ n : Fin N, (P n : ℂ) • (U n * ρ₀ * (U n)ᴴ) := by
  ext i j
  rw [Cslib.Quantum.partialTraceRight_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.mul_apply, blockDiagUnitary, compositeState, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  have hcollapse : ∀ a b : Fin 2 × Fin 2,
      (∑ m : Fin N, (if n = m then U n i a else 0) * (if m = n then (P m : ℂ) * ρ₀ a b else 0)) =
        (P n : ℂ) * (U n i a * ρ₀ a b) := by
    intro a b
    rw [Finset.sum_eq_single n]
    · simp; ring
    · intro m _ hmn; simp [hmn]
    · intro h; exact (h (Finset.mem_univ n)).elim
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp only [↓reduceIte]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ ↦ hcollapse a b,
      ← Finset.mul_sum, mul_assoc]
  · intro m _ hmn
    simp [hmn.symm]
  · intro h; exact (h (Finset.mem_univ n)).elim

/-- Propagator `U_n = exp(-i (d_x J_x^2 + d_y J_y^2 + d_z J_z^2))` for the `n`-th Fock sector of
a diagonal effective Hamiltonian (`main.tex:801`, Eq. `eq:eff Hamiltonian diag`). -/
def diagSectorUnitary (dx dy dz : ℝ) : TwoQubitOp :=
  NormedSpace.exp
    (-Complex.I • ((dx : ℂ) • spinJx ^ 2 + (dy : ℂ) • spinJy ^ 2 + (dz : ℂ) • spinJz ^ 2))

/-- Target Mølmer–Sørensen gate propagator `U_target(φ) = exp(i φ J_y^2)` (`main.tex:826`). -/
def targetMSUnitary (φ : ℝ) : TwoQubitOp :=
  NormedSpace.exp ((Complex.I * (φ : ℂ)) • spinJy ^ 2)

/-- Single-mode Bell-state fidelity `⟨ψ_t(φ) | U |00⟩⟨00| U† | ψ_t(φ)⟩` (`main.tex:796`). -/
def bellFidelityMode (φ : ℝ) (U : TwoQubitOp) : ℂ :=
  (Cslib.Quantum.pureState (targetBellState φ) * (U * Cslib.Quantum.pureState ket00 * Uᴴ)).trace

/-- Infinite-mode thermal Bell-state fidelity `∑'_n P_n ⟨ψ_t(φ) | U_n |00⟩⟨00| U_n† | ψ_t(φ)⟩`
(`main.tex:796, 804–806`). -/
def bellFidelity (φ : ℝ) (P : ℕ → ℝ) (U : ℕ → TwoQubitOp) : ℂ :=
  ∑' n : ℕ, (P n : ℂ) * bellFidelityMode φ (U n)

/-- Weighted average (gate-overlap) fidelity
`F_av = (1/4) |Tr_qubits(∑'_n P_n U_n U_target(φ)†)|` (`main.tex:824`,
Eq. `eq:weighted average fidelity`). -/
def averageFidelity (φ : ℝ) (P : ℕ → ℝ) (U : ℕ → TwoQubitOp) : ℝ :=
  (1 / 4 : ℝ) * ‖∑' n : ℕ, (P n : ℂ) * (U n * (targetMSUnitary φ)ᴴ).trace‖

private lemma bell_projector_conjTranspose :
    projPhiPlusᴴ = projPhiPlus ∧ projPhiMinusᴴ = projPhiMinus ∧
    projPsiPlusᴴ = projPsiPlus ∧ projPsiMinusᴴ = projPsiMinus := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext ⟨a, b⟩ ⟨c, d⟩
     fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
       simp [Matrix.conjTranspose_apply, projPhiPlus_apply, projPhiMinus_apply,
         projPsiPlus_apply, projPsiMinus_apply])

private lemma bell_projector_traces :
    projPhiPlus.trace = 1 ∧ projPhiMinus.trace = 1 ∧
    projPsiPlus.trace = 1 ∧ projPsiMinus.trace = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, projPhiPlus_apply,
      projPhiMinus_apply, projPsiPlus_apply, projPsiMinus_apply]; norm_num)

/-- Every diagonal sector propagator `diagSectorUnitary dx dy dz` is unitary. -/
theorem diagSectorUnitary_mem_unitaryGroup (dx dy dz : ℝ) :
    diagSectorUnitary dx dy dz ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold diagSectorUnitary
  rw [exp_neg_I_diag_spin_sq]
  obtain ⟨h1h, h2h, h3h, h4h⟩ := bell_projector_conjTranspose
  obtain ⟨⟨h11, h22, h33, h44⟩,
    ⟨h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩⟩ := bell_projectors_mul
  have hexp_conj : ∀ θ : ℝ,
      Complex.exp (-Complex.I * (θ : ℂ)) * star (Complex.exp (-Complex.I * (θ : ℂ))) = 1 := by
    intro θ
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have : -Complex.I * (θ : ℂ) + -(-Complex.I) * (θ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  rw [Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1h, h2h, h3h, h4h]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    h11, h22, h33, h44, h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43,
    smul_zero, add_zero, zero_add]
  have ha : star (Complex.exp (-Complex.I * ((dx : ℂ) + (dz : ℂ)))) *
      Complex.exp (-Complex.I * ((dx : ℂ) + (dz : ℂ))) = 1 := by
    rw [mul_comm]; simpa [Complex.ofReal_add] using hexp_conj (dx + dz)
  have hb : star (Complex.exp (-Complex.I * ((dy : ℂ) + (dz : ℂ)))) *
      Complex.exp (-Complex.I * ((dy : ℂ) + (dz : ℂ))) = 1 := by
    rw [mul_comm]; simpa [Complex.ofReal_add] using hexp_conj (dy + dz)
  have hc : star (Complex.exp (-Complex.I * ((dx : ℂ) + (dy : ℂ)))) *
      Complex.exp (-Complex.I * ((dx : ℂ) + (dy : ℂ))) = 1 := by
    rw [mul_comm]; simpa [Complex.ofReal_add] using hexp_conj (dx + dy)
  rw [ha, hb, hc, one_smul, one_smul, one_smul]
  exact bell_projectors_sum_eq_one

/-- Spectral decomposition of `targetMSUnitary φ = exp(i φ J_y^2)` in the Bell basis. -/
theorem targetMSUnitary_eq_bell (φ : ℝ) :
    targetMSUnitary φ =
      projPhiPlus + Complex.exp (Complex.I * (φ : ℂ)) • projPhiMinus +
        Complex.exp (Complex.I * (φ : ℂ)) • projPsiPlus + projPsiMinus := by
  unfold targetMSUnitary
  have hgen : (Complex.I * (φ : ℂ)) • spinJy ^ 2 =
      (0 : ℂ) • projPhiPlus + (Complex.I * (φ : ℂ)) • projPhiMinus +
        (Complex.I * (φ : ℂ)) • projPsiPlus + (0 : ℂ) • projPsiMinus := by
    rw [spinJy_sq_eq_bell_projectors]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, zero_mul, zero_add, add_zero]
    ring
  rw [hgen, exp_bell_diagonal, Complex.exp_zero, one_smul, one_smul]

/-- **Single-mode Bell fidelity (`main.tex:806`)**:
for any `dx, dy, dz, φ ∈ ℝ`, `bellFidelityMode φ (diagSectorUnitary dx dy dz)` equals
`(1/2)(1 - sin(φ) sin(dx - dy))` and is completely independent of `dz`. -/
theorem bellFidelityMode_diag (φ dx dy dz : ℝ) :
    bellFidelityMode φ (diagSectorUnitary dx dy dz) =
      (((1 / 2 : ℝ) * (1 - Real.sin φ * Real.sin (dx - dy)) : ℝ) : ℂ) := by
  unfold bellFidelityMode diagSectorUnitary
  rw [exp_neg_I_diag_spin_sq]
  -- Compute `⟨ψ_t | U |00⟩` directly: `Tr(|ψ_t⟩⟨ψ_t| U |00⟩⟨00| U†) = |⟨ψ_t | U |00⟩|^2`.
  have htr : ∀ U : TwoQubitOp,
      (Cslib.Quantum.pureState (targetBellState φ) *
        (U * Cslib.Quantum.pureState ket00 * Uᴴ)).trace =
      (∑ i : Fin 2 × Fin 2, star ((targetBellState φ).ofLp i) * U i (0, 0)) *
        star (∑ i : Fin 2 × Fin 2, star ((targetBellState φ).ofLp i) * U i (0, 0)) := by
    intro U
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
      ket00, Cslib.Quantum.ket_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    simp only [Prod.mk.injEq, Fin.isValue, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      star_zero, star_one, mul_one, mul_zero, zero_mul, add_zero, star_add, star_mul',
      star_star]
    ring
  rw [htr]
  set U := Complex.exp (-Complex.I * ((dx : ℂ) + (dz : ℂ))) • projPhiPlus +
    Complex.exp (-Complex.I * ((dy : ℂ) + (dz : ℂ))) • projPhiMinus +
    Complex.exp (-Complex.I * ((dx : ℂ) + (dy : ℂ))) • projPsiPlus + projPsiMinus
  have hU00 : U (0, 0) (0, 0) =
      (Complex.exp (-Complex.I * ((dx : ℂ) + (dz : ℂ))) +
        Complex.exp (-Complex.I * ((dy : ℂ) + (dz : ℂ)))) / 2 := by
    simp only [U, Matrix.add_apply, Matrix.smul_apply, projPhiPlus_apply, projPhiMinus_apply,
      projPsiPlus_apply, projPsiMinus_apply, smul_eq_mul]
    norm_num; ring
  have hU11 : U (1, 1) (0, 0) =
      (Complex.exp (-Complex.I * ((dx : ℂ) + (dz : ℂ))) -
        Complex.exp (-Complex.I * ((dy : ℂ) + (dz : ℂ)))) / 2 := by
    simp only [U, Matrix.add_apply, Matrix.smul_apply, projPhiPlus_apply, projPhiMinus_apply,
      projPsiPlus_apply, projPsiMinus_apply, smul_eq_mul]
    norm_num; ring
  have hamp : (∑ i : Fin 2 × Fin 2, star ((targetBellState φ).ofLp i) * U i (0, 0)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (U (0, 0) (0, 0) + Complex.exp (-Complex.I * (φ : ℂ)) * U (1, 1) (0, 0)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, targetBellState, WithLp.ofLp_smul,
      WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, Cslib.Quantum.ket_apply, smul_eq_mul,
      Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, map_zero, map_one, mul_zero, add_zero, zero_add, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
    ring
  rw [hamp, hU00, hU11]
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 : ℂ) / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num)]
    push_cast; ring
  have hexp_star : ∀ a : ℝ, star (Complex.exp (-Complex.I * (a : ℂ))) =
      Complex.exp (Complex.I * (a : ℂ)) := by
    intro a
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
  have hadd_dxz : (dx : ℂ) + (dz : ℂ) = ((dx + dz : ℝ) : ℂ) := by push_cast; rfl
  have hadd_dyz : (dy : ℂ) + (dz : ℂ) = ((dy + dz : ℝ) : ℂ) := by push_cast; rfl
  rw [hadd_dxz, hadd_dyz]
  simp only [star_mul', star_add, star_sub, star_div₀, hexp_star, Complex.star_def,
    Complex.conj_ofReal, map_ofNat]
  have h1 : Complex.exp (-Complex.I * ((dx + dz : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dx + dz : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (-Complex.I * ((dy + dz : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dy + dz : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h3 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h4 : Complex.exp (-Complex.I * ((dx + dz : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dy + dz : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((dx - dy : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h5 : Complex.exp (-Complex.I * ((dy + dz : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dx + dz : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((dx - dy : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsin_eq : ∀ θ : ℝ,
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have ha : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    have hb : (-(θ : ℂ)) * Complex.I = -Complex.I * (θ : ℂ) := by ring
    rw [ha, hb]
    field_simp [hI]
    ring_nf
    simp
    ring
  have hsq2' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 : ℂ) / 2 := by
    simpa [Complex.star_def] using hsq2
  calc
    _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (1 / 4) *
          ((1 + Complex.exp (Complex.I * ↑φ) + Complex.exp (-Complex.I * ↑φ) +
              Complex.exp (-Complex.I * ↑φ) * Complex.exp (Complex.I * ↑φ)) *
            (Complex.exp (-Complex.I * ↑(dx + dz)) * Complex.exp (Complex.I * ↑(dx + dz))) +
           (1 - Complex.exp (Complex.I * ↑φ) - Complex.exp (-Complex.I * ↑φ) +
              Complex.exp (-Complex.I * ↑φ) * Complex.exp (Complex.I * ↑φ)) *
            (Complex.exp (-Complex.I * ↑(dy + dz)) * Complex.exp (Complex.I * ↑(dy + dz))) +
           (1 - Complex.exp (-Complex.I * ↑φ) * Complex.exp (Complex.I * ↑φ)) *
            (Complex.exp (-Complex.I * ↑(dx + dz)) * Complex.exp (Complex.I * ↑(dy + dz)) +
             Complex.exp (-Complex.I * ↑(dy + dz)) * Complex.exp (Complex.I * ↑(dx + dz))) +
           (Complex.exp (Complex.I * ↑φ) - Complex.exp (-Complex.I * ↑φ)) *
            (Complex.exp (-Complex.I * ↑(dy + dz)) * Complex.exp (Complex.I * ↑(dx + dz)) -
             Complex.exp (-Complex.I * ↑(dx + dz)) * Complex.exp (Complex.I * ↑(dy + dz)))) := by
        ring
    _ = ((1 : ℂ) / 2) * (1 / 4) *
          ((1 + Complex.exp (Complex.I * ↑φ) + Complex.exp (-Complex.I * ↑φ) + 1) * 1 +
           (1 - Complex.exp (Complex.I * ↑φ) - Complex.exp (-Complex.I * ↑φ) + 1) * 1 +
           (1 - 1) * (Complex.exp (-Complex.I * ↑(dx - dy)) +
             Complex.exp (Complex.I * ↑(dx - dy))) +
           (2 * Complex.I * (Real.sin φ : ℂ)) * (2 * Complex.I * (Real.sin (dx - dy) : ℂ))) := by
        rw [hsq2', h1, h2, h3, h4, h5, hsin_eq φ, hsin_eq (dx - dy)]
    _ = (((1 / 2 : ℝ) * (1 - Real.sin φ * Real.sin (dx - dy)) : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- **Bell-state fidelity formula (`main.tex:806`, Eq. `eq:Bell fidelity sin dx dy`)**:
for any normalized motional probability distribution `P` and any diagonal effective Hamiltonian
`∑_n (d_x^{(n)} J_x^2 + d_y^{(n)} J_y^2 + d_z^{(n)} J_z^2) ⊗ |n⟩⟨n|`,
`F_Bell = (1/2)(1 - ∑_n P_n sin(φ) sin(d_x^{(n)} - d_y^{(n)}))`, completely independent of `d_z`. -/
theorem bellFidelity_diag_hamiltonian (φ : ℝ) {P : ℕ → ℝ}
    (hP_nonneg : ∀ n, 0 ≤ P n) (hP_sum : HasSum P 1) (dx dy dz : ℕ → ℝ) :
    bellFidelity φ P (fun n ↦ diagSectorUnitary (dx n) (dy n) (dz n)) =
      (((1 / 2 : ℝ) * (1 - ∑' n : ℕ, P n * Real.sin φ * Real.sin (dx n - dy n)) : ℝ) : ℂ) := by
  have hsum_sin : Summable (fun n : ℕ ↦ P n * Real.sin φ * Real.sin (dx n - dy n)) := by
    refine Summable.of_norm_bounded (g := P) hP_sum.summable fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hP_nonneg n)]
    have h1 : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
    have h2 : |Real.sin (dx n - dy n)| ≤ 1 := Real.abs_sin_le_one _
    calc
      P n * |Real.sin φ| * |Real.sin (dx n - dy n)|
        ≤ P n * |Real.sin φ| * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (hP_nonneg n) (abs_nonneg _))
      _ = P n * |Real.sin φ| := mul_one _
      _ ≤ P n * 1 := mul_le_mul_of_nonneg_left h1 (hP_nonneg n)
      _ = P n := mul_one _
  have hhas : HasSum (fun n : ℕ ↦ P n * ((1 / 2 : ℝ) * (1 - Real.sin φ * Real.sin (dx n - dy n))))
      ((1 / 2 : ℝ) * (1 - ∑' n : ℕ, P n * Real.sin φ * Real.sin (dx n - dy n))) := by
    have hA : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * P n) ((1 / 2 : ℝ) * 1) :=
      hP_sum.mul_left (1 / 2)
    have hB : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (P n * Real.sin φ * Real.sin (dx n - dy n)))
        ((1 / 2 : ℝ) * ∑' n : ℕ, P n * Real.sin φ * Real.sin (dx n - dy n)) :=
      hsum_sin.hasSum.mul_left (1 / 2)
    have hsub := hA.sub hB
    rw [show (1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * ∑' n : ℕ, P n * Real.sin φ * Real.sin (dx n - dy n) =
      (1 / 2 : ℝ) * (1 - ∑' n : ℕ, P n * Real.sin φ * Real.sin (dx n - dy n)) by ring] at hsub
    refine hsub.congr_fun fun n ↦ by ring
  unfold bellFidelity
  have hC : HasSum
      (fun n : ℕ ↦ (P n : ℂ) * bellFidelityMode φ (diagSectorUnitary (dx n) (dy n) (dz n)))
      (((1 / 2 : ℝ) * (1 - ∑' n : ℕ, P n * Real.sin φ * Real.sin (dx n - dy n)) : ℝ) : ℂ) := by
    have hmap := Complex.hasSum_ofReal.mpr hhas
    refine hmap.congr_fun fun n ↦ ?_
    rw [bellFidelityMode_diag, ← Complex.ofReal_mul]
  exact hC.tsum_eq

/-- **Optimal Bell-fidelity condition (`main.tex:808–811`, Eq. `eq:opt Fid cond`)**:
at target Bell phase `φ = -π/2`, `F_Bell = 1` iff `∑_n P_n sin(d_x^{(n)} - d_y^{(n)}) = 1`. -/
theorem bellFidelity_eq_one_iff {P : ℕ → ℝ}
    (hP_nonneg : ∀ n, 0 ≤ P n) (hP_sum : HasSum P 1) (dx dy dz : ℕ → ℝ) :
    bellFidelity (-(Real.pi / 2)) P (fun n ↦ diagSectorUnitary (dx n) (dy n) (dz n)) = 1 ↔
      (∑' n : ℕ, P n * Real.sin (dx n - dy n)) = 1 := by
  rw [bellFidelity_diag_hamiltonian (-(Real.pi / 2)) hP_nonneg hP_sum dx dy dz, Real.sin_neg,
    Real.sin_pi_div_two]
  have hneg : (∑' n : ℕ, P n * (-1) * Real.sin (dx n - dy n)) =
      -(∑' n : ℕ, P n * Real.sin (dx n - dy n)) := by
    rw [← tsum_neg]
    congr 1; ext n; ring
  rw [hneg, sub_neg_eq_add, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

/-- **Zero-temperature Bell-fidelity condition (`main.tex:815–818`, Eq. `eq:opt Fid cond n0`)**:
at `nbar = 0`, `d_x^{(0)} - d_y^{(0)} = π/2` achieves unit Bell fidelity `F_Bell = 1`. -/
theorem bellFidelity_vacuum_eq_one_of_sub_eq_pi_div_two {dx dy dz : ℕ → ℝ}
    (h0 : dx 0 - dy 0 = Real.pi / 2) :
    bellFidelity (-(Real.pi / 2)) (thermalProb 0)
      (fun n ↦ diagSectorUnitary (dx n) (dy n) (dz n)) = 1 := by
  rw [bellFidelity_eq_one_iff (thermalProb_nonneg le_rfl) (hasSum_thermalProb le_rfl)]
  have hsingle : (∑' n : ℕ, thermalProb 0 n * Real.sin (dx n - dy n)) =
      thermalProb 0 0 * Real.sin (dx 0 - dy 0) := by
    refine tsum_eq_single 0 fun n hn ↦ ?_
    simp only [thermalProb_zero_eq, hn, ↓reduceIte, zero_mul]
  rw [hsingle, thermalProb_zero_eq]
  simp only [↓reduceIte, one_mul, h0, Real.sin_pi_div_two]

/-- Exact single-mode gate-overlap trace `Tr(U_n U_target(φ)†)` for a diagonal Hamiltonian. -/
theorem trace_diagSectorUnitary_mul_targetMS_conjTranspose (φ dx dy dz : ℝ) :
    (diagSectorUnitary dx dy dz * (targetMSUnitary φ)ᴴ).trace =
      Complex.exp (-Complex.I * ((dx : ℂ) + (dz : ℂ))) +
      Complex.exp (-Complex.I * ((dy : ℂ) + (dz : ℂ) + (φ : ℂ))) +
      Complex.exp (-Complex.I * ((dx : ℂ) + (dy : ℂ) + (φ : ℂ))) + 1 := by
  unfold diagSectorUnitary
  rw [exp_neg_I_diag_spin_sq, targetMSUnitary_eq_bell]
  obtain ⟨h1h, h2h, h3h, h4h⟩ := bell_projector_conjTranspose
  obtain ⟨⟨h11, h22, h33, h44⟩,
    ⟨h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩⟩ := bell_projectors_mul
  obtain ⟨t1, t2, t3, t4⟩ := bell_projector_traces
  have hstar : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1h, h2h, h3h, h4h, hstar]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    h11, h22, h33, h44, h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43,
    smul_zero, add_zero, zero_add, Matrix.trace_add, Matrix.trace_smul, t1, t2, t3, t4,
    smul_eq_mul, mul_one, ← Complex.exp_add]
  have hA : -Complex.I * (φ : ℂ) + -Complex.I * ((dy : ℂ) + (dz : ℂ)) =
      -Complex.I * ((dy : ℂ) + (dz : ℂ) + (φ : ℂ)) := by ring
  have hB : -Complex.I * (φ : ℂ) + -Complex.I * ((dx : ℂ) + (dy : ℂ)) =
      -Complex.I * ((dx : ℂ) + (dy : ℂ) + (φ : ℂ)) := by ring
  rw [hA, hB]

/-- **Average gate-overlap fidelity (`main.tex:824–839`, Eqs. `eq:weighted average fidelity`,
`eq:average fidelity dy`)**:
when `d_x^{(n)} = d_z^{(n)} = 0` and `d_y^{(n)} = -π/2`, the weighted average fidelity at
`φ = π/2` equals `1`. -/
theorem averageFidelity_eq_one_of_dy_eq_neg_pi_div_two {P : ℕ → ℝ} (hP_sum : HasSum P 1) :
    averageFidelity (Real.pi / 2) P
      (fun _ ↦ diagSectorUnitary 0 (-(Real.pi / 2)) 0) = 1 := by
  unfold averageFidelity
  have htr : (diagSectorUnitary 0 (-(Real.pi / 2)) 0 * (targetMSUnitary (Real.pi / 2))ᴴ).trace =
      4 := by
    rw [trace_diagSectorUnitary_mul_targetMS_conjTranspose]
    have h0 : -Complex.I * ((0 : ℂ) + (0 : ℂ)) = 0 := by ring
    have h1 : -Complex.I * (((-(Real.pi / 2) : ℝ) : ℂ) + (0 : ℂ) + ((Real.pi / 2 : ℝ) : ℂ)) =
      0 := by
      push_cast; ring
    have h2 : -Complex.I * ((0 : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ)) =
      0 := by
      push_cast; ring
    simp only [Complex.ofReal_zero, h0, h1, h2, Complex.exp_zero]
    norm_num
  have hsum : HasSum (fun n : ℕ ↦ (P n : ℂ) * (4 : ℂ)) (4 : ℂ) := by
    simpa using (Complex.hasSum_ofReal.mpr hP_sum).mul_right (4 : ℂ)
  simp_rw [htr]
  rw [hsum.tsum_eq]
  norm_num

end Papers.arxiv_2404_17478
