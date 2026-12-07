module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Golsa Ghiaasi, Bruno
   Clerckx, "Localized and Distributed Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Lossy Interconnections: Modeling and Optimization", arXiv:2402.05881 (v2),
   https://arxiv.org/abs/2402.05881v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2402_05881.CircuitModel
public import Papers.arxiv_2402_05881.SystemModel

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Lossless BD-RIS Optimization, Singular-Vector Beamforming, and Dissipated Power Monotonicity

This module formalizes the lossless susceptance reformulation and circuit-parameter recovery
(Section VI-A), dominant singular-vector beamforming optimality (Sections VI-A-2 and VI-B-2), and
Proposition 2 on average dissipated real power monotonicity (Section VI-B) of Nerini, Ghiaasi, and
Clerckx (`arXiv:2402.05881v2`) under standard Lean axioms. The auxiliary-variable lossy
reformulation (`\eqref{eq:Anm}`–`\eqref{eq:p3-lossy-c}`) is in
`Papers.arxiv_2402_05881.LossyOptimization`.

## Main declarations

- `Papers.arxiv_2402_05881.receivedSignalPower_eq_reduced_channel`: reduced-channel MIMO
  received power $P_R = P_T |\bar{h}_{RT} + \bar{\mathbf{h}}_R \boldsymbol{\Theta}
  \bar{\mathbf{h}}_T|^2$.
- `Papers.arxiv_2402_05881.modelBLosslessSusceptance`,
  `Papers.arxiv_2402_05881.modelBTopologyAdmittance`,
  `Papers.arxiv_2402_05881.modelBAdmittanceMatrix`,
  `Papers.arxiv_2402_05881.recoveredLosslessInterReactance`,
  `Papers.arxiv_2402_05881.recoveredLosslessShuntReactance`,
  `Papers.arxiv_2402_05881.modelBTopologyAdmittance_recoveredLossless`,
  `Papers.arxiv_2402_05881.modelBTopologyAdmittance_recoveredLossless_with_open_shunts`,
  `Papers.arxiv_2402_05881.lossless_phase_shift_invariance`: lossless susceptance reformulation,
  exact tunable-reactance recovery (including non-zero shunt-susceptance guards and open-circuit
  shunts), and phase-shift invariance of achievable lossless power.
- `Papers.arxiv_2402_05881.receivedSignalPower_le_sq_singularValues_zero`,
  `Papers.arxiv_2402_05881.exists_singularVector_receivedSignalPower_eq`: global optimality of
  dominant left and right singular vectors for fixed $\boldsymbol{\Theta}$.
- `Papers.arxiv_2402_05881.avgDissipatedPower`,
  `Papers.arxiv_2402_05881.avgDissipatedPower_eq_quadForm`,
  `Papers.arxiv_2402_05881.avgDissipatedPower_le_of_entry_reduced`,
  `Papers.arxiv_2402_05881.modelATopologyAdmittance`,
  `Papers.arxiv_2402_05881.avgDissipatedPower_modelA_le_of_abs_re_le`,
  `Papers.arxiv_2402_05881.avgDissipatedPower_modelA_le_of_abs_reactance_le`: average real
  dissipated power of an $N$-port network, quadratic-form reduction, dissipated-power monotonicity
  under off-diagonal real-admittance reduction, and its topology-aware realization on Simplified
  Model A.

## Source correspondence

- `main.tex` (`arXiv:2402.05881v2`):
  - Section VI-A (`\label{sec:optimization}`,
    `\eqref{eq:p1-lossless-obj}`–`\eqref{eq:p3-lossless-c}`):
    `receivedSignalPower_eq_reduced_channel`, `modelBLosslessSusceptance`,
    `modelBTopologyAdmittance`, `modelBAdmittanceMatrix_eq_I_smul_susceptance`,
    `recoveredLosslessInterReactance`, `recoveredLosslessShuntReactance`,
    `recoveredLosslessShuntReactance_ne_zero`,
    `modelBOffDiagAdmittance_recoveredLosslessInterReactance`,
    `modelBTopologyAdmittance_recoveredLossless`,
    `modelBTopologyAdmittance_recoveredLossless_with_open_shunts`,
    `modelBDiagAdmittance_recoveredLosslessShuntReactance`, `lossless_phase_shift_invariance`.
  - Sections VI-A-2 and VI-B-2 (combining/precoding update):
    `receivedSignalPower_le_sq_singularValues_zero`,
    `exists_singularVector_receivedSignalPower_eq`.
  - Section VI-B Proposition 2 (`\label{pro}`, `\eqref{eq:Gij}`–`\eqref{eq:Pav-prime}`):
    `avgDissipatedPower`, `avgDissipatedPower_eq_quadForm`,
    `avgDissipatedPower_le_of_entry_reduced`, `modelATopologyAdmittance`,
    `modelAAdmittanceMatrix`, `avgDissipatedPower_modelA_le_of_abs_re_le`,
    `avgDissipatedPower_modelA_le_of_abs_reactance_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_05881

open Complex Matrix
open scoped ComplexConjugate

private lemma neg_one_div_I_mul_real (s : ℝ) :
    (-1 : ℂ) / (I * (s : ℂ)) = I * ((1 / s : ℝ) : ℂ) := by
  by_cases hs : s = 0
  · simp [hs]
  · have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    push_cast; field_simp [hsc]; rw [Complex.I_sq]

private lemma one_div_I_mul_real (s : ℝ) :
    (1 : ℂ) / (I * (s : ℂ)) = I * ((-1 / s : ℝ) : ℂ) := by
  by_cases hs : s = 0
  · simp [hs]
  · have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    push_cast; field_simp [hsc]; rw [Complex.I_sq]; ring

private lemma neg_one_div_neg_one_div_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    -1 / (-1 / s) = s := by
  field_simp [hs]

private lemma neg_one_zpow_cast (k : ℤ) : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_zpow]

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num)]; exact Even.neg_one_zpow ⟨k, rfl⟩

private lemma abs_neg_one_zpow (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rcases Int.even_or_odd k with h | h <;> simp [h.neg_one_zpow]

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

/-! ### Lossless BD-RIS Optimization Reformulation and Reactance Recovery (Section VI-A) -/

/-- Reduced-channel MIMO received power:
$P_R = P_T |\bar{h}_{RT} + \bar{\mathbf{h}}_R \boldsymbol{\Theta} \bar{\mathbf{h}}_T|^2$. -/
theorem receivedSignalPower_eq_reduced_channel {N_R N_T N : ℕ} (P_T : ℝ) (g : Fin N_R → ℂ)
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_T : Matrix (Fin N) (Fin N_T) ℂ) (w : Fin N_T → ℂ) :
    receivedSignalPower P_T g H_RT H_R Θ H_T w =
      P_T * ‖dotProduct g (H_RT *ᵥ w) + dotProduct (g ᵥ* H_R) (Θ *ᵥ (H_T *ᵥ w))‖ ^ 2 := by
  rw [receivedSignalPower_def, mimoChannel_def]; congr 3
  rw [Matrix.add_mulVec, dotProduct_add]; congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

/-- Real susceptance matrix $\mathbf{B} \in \mathbb{R}^{N \times N}$ of Simplified Model B. -/
@[expose] def modelBLosslessSusceptance {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (β Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n m ↦ if n = m then -1 / X_diag m - ∑ k ∈ Finset.univ.erase m,
      Real.cos (β * ℓ k m) / (X_inter k m * Real.cos (β * ℓ k m) + Z₀ * Real.sin (β * ℓ k m))
    else 1 / (X_inter n m * Real.cos (β * ℓ n m) + Z₀ * Real.sin (β * ℓ n m))

/-- Symmetry of `modelBLosslessSusceptance` for symmetric reactances and lengths. -/
theorem modelBLosslessSusceptance_isSymm {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (β Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ)
    (hX : ∀ n m, X_inter n m = X_inter m n) (hℓ : ∀ n m, ℓ n m = ℓ m n) :
    (modelBLosslessSusceptance X_diag X_inter β Z₀ ℓ).IsSymm := by
  ext n m; by_cases hnm : n = m
  · subst hnm; rfl
  · simp [modelBLosslessSusceptance, hnm, Ne.symm hnm, hX n m, hℓ n m]

/-- Topology-aware Model B admittance matrix (`shuntConnected m = false` encodes an open-circuit
shunt $Z_m = \infty$, and `connected n m = false` encodes an open-circuit interconnection
$Z_{n,m} = \infty$). -/
@[expose] def modelBTopologyAdmittance {N : ℕ} (shuntConnected : Fin N → Bool)
    (connected : Fin N → Fin N → Bool) (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (β Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then
      (if shuntConnected m then 1 / (I * (X_diag m : ℂ)) else 0) - ∑ k ∈ Finset.univ.erase m,
        if connected k m then
          (Real.cos (β * ℓ k m) : ℂ) * modelBOffDiagAdmittance (X_inter k m) β Z₀ (ℓ k m) else 0
    else if connected n m then modelBOffDiagAdmittance (X_inter n m) β Z₀ (ℓ n m) else 0

/-- Full $N \times N$ Simplified Model B admittance matrix. -/
@[expose] def modelBAdmittanceMatrix {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (β Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  modelBTopologyAdmittance (fun _ ↦ true) (fun _ _ ↦ true) X_diag X_inter β Z₀ ℓ

/-- Every Model B admittance matrix satisfies $\mathbf{Y} = j \mathbf{B}$. -/
theorem modelBAdmittanceMatrix_eq_I_smul_susceptance {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (β Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ) :
    modelBAdmittanceMatrix X_diag X_inter β Z₀ ℓ =
      I • (modelBLosslessSusceptance X_diag X_inter β Z₀ ℓ).map Complex.ofReal := by
  have hden : ∀ x l : ℝ, I * (x : ℂ) * (Real.cos (β * l) : ℂ) + I * (Z₀ : ℂ) *
      (Real.sin (β * l) : ℂ) = I * ((x * Real.cos (β * l) + Z₀ * Real.sin (β * l) : ℝ) : ℂ) :=
    fun _ _ ↦ by push_cast; ring
  ext n m; simp only [modelBAdmittanceMatrix, modelBTopologyAdmittance, modelBLosslessSusceptance,
    Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ↓reduceIte]
  by_cases hnm : n = m
  · subst hnm; simp only [ite_true]; rw [one_div_I_mul_real]
    rw [Finset.sum_congr rfl (fun k _ ↦ show (Real.cos (β * ℓ k n) : ℂ) *
        modelBOffDiagAdmittance (X_inter k n) β Z₀ (ℓ k n) = I * ((Real.cos (β * ℓ k n) /
          (X_inter k n * Real.cos (β * ℓ k n) + Z₀ * Real.sin (β * ℓ k n)) : ℝ) : ℂ) by
      rw [modelBOffDiagAdmittance_def, hden, neg_one_div_I_mul_real]; push_cast; ring),
      ← Finset.mul_sum]; push_cast; ring
  · simp only [hnm, ite_false, modelBOffDiagAdmittance_def, hden, neg_one_div_I_mul_real]

/-- Unitarity and symmetry of the Model B scattering matrix. -/
theorem scatteringOfAdmittance_modelB_unitary_and_symm {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (β Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ)
    (hX : ∀ n m, X_inter n m = X_inter m n) (hℓ : ∀ n m, ℓ n m = ℓ m n) :
    let Θ := scatteringOfAdmittance Z₀ (modelBAdmittanceMatrix X_diag X_inter β Z₀ ℓ)
    Θ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ Θ.IsSymm := by
  have hB := modelBLosslessSusceptance_isSymm X_diag X_inter β Z₀ ℓ hX hℓ
  rw [modelBAdmittanceMatrix_eq_I_smul_susceptance]
  exact ⟨scatteringOfAdmittance_pureImag_mem_unitaryGroup Z₀ hB,
    scatteringOfAdmittance_isSymm Z₀ (by ext n m; simp [hB.apply n m])⟩

/-- Recovered lossless interconnection reactance
$X_{n,m} = \frac{1}{\cos(\beta \ell_{n,m}) B_{n,m}} - Z_0 \tan(\beta \ell_{n,m})$. -/
@[expose] def recoveredLosslessInterReactance (B_nm β Z₀ ℓ_nm : ℝ) : ℝ :=
  1 / (Real.cos (β * ℓ_nm) * B_nm) - Z₀ * Real.tan (β * ℓ_nm)

/-- Recovered lossless shunt reactance
$X_m = \frac{-1}{B_{m,m} + \sum_{n \neq m} \cos(\beta \ell_{n,m}) B_{n,m}}$. -/
@[expose] def recoveredLosslessShuntReactance {N : ℕ} (B_col : Fin N → ℝ)
    (B_mm β : ℝ) (ℓ_col : Fin N → ℝ) (m : Fin N) : ℝ :=
  -1 / (B_mm + ∑ n ∈ Finset.univ.erase m, Real.cos (β * ℓ_col n) * B_col n)

/-- Nonzero finite shunt reactance when the shunt susceptance denominator is nonzero. -/
theorem recoveredLosslessShuntReactance_ne_zero {N : ℕ} {B_col : Fin N → ℝ} {B_mm β : ℝ}
    {ℓ_col : Fin N → ℝ} {m : Fin N}
    (hshunt : B_mm + ∑ n ∈ Finset.univ.erase m, Real.cos (β * ℓ_col n) * B_col n ≠ 0) :
    recoveredLosslessShuntReactance B_col B_mm β ℓ_col m ≠ 0 :=
  div_ne_zero (by norm_num) hshunt

/-- Exact inversion of `modelBOffDiagAdmittance` by `recoveredLosslessInterReactance`. -/
theorem modelBOffDiagAdmittance_recoveredLosslessInterReactance {B_nm β Z₀ ℓ_nm : ℝ}
    (hB : B_nm ≠ 0) (hcos : Real.cos (β * ℓ_nm) ≠ 0) :
    modelBOffDiagAdmittance (recoveredLosslessInterReactance B_nm β Z₀ ℓ_nm) β Z₀ ℓ_nm =
      I * (B_nm : ℂ) := by
  rw [modelBOffDiagAdmittance_def]
  have hc : (Real.cos (β * ℓ_nm) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hBc : (B_nm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  rw [show I * (recoveredLosslessInterReactance B_nm β Z₀ ℓ_nm : ℂ) * (Real.cos (β * ℓ_nm) : ℂ) +
      I * (Z₀ : ℂ) * (Real.sin (β * ℓ_nm) : ℂ) = I * ((1 / B_nm : ℝ) : ℂ) by
    rw [recoveredLosslessInterReactance, Real.tan_eq_sin_div_cos]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
    field_simp [hc, hBc]; ring, neg_one_div_I_mul_real]; simp

/-- Full topology-aware lossless admittance recovery from a real susceptance matrix $\mathbf{B}$
with nonzero finite shunt susceptances at all ports. -/
theorem modelBTopologyAdmittance_recoveredLossless {N : ℕ} (connected : Fin N → Fin N → Bool)
    {B : Matrix (Fin N) (Fin N) ℝ} (β Z₀ : ℝ) (ℓ : Fin N → Fin N → ℝ)
    (hzero : ∀ n m, n ≠ m → connected n m = false → B n m = 0)
    (hoff : ∀ n m, n ≠ m → connected n m = true → B n m ≠ 0 ∧ Real.cos (β * ℓ n m) ≠ 0)
    (hshunt : ∀ m : Fin N, B m m + ∑ n ∈ Finset.univ.erase m, Real.cos (β * ℓ n m) * B n m ≠ 0) :
    modelBTopologyAdmittance (fun _ ↦ true) connected
      (fun m ↦ recoveredLosslessShuntReactance (fun n ↦ B n m) (B m m) β (fun n ↦ ℓ n m) m)
      (fun n m ↦ recoveredLosslessInterReactance (B n m) β Z₀ (ℓ n m)) β Z₀ ℓ =
      I • B.map Complex.ofReal := by
  ext n m; simp only [modelBTopologyAdmittance, Matrix.of_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, ↓reduceIte]
  by_cases hnm : n = m
  · subst hnm; simp only [ite_true]
    have hinv : (1 : ℂ) / (I * (recoveredLosslessShuntReactance
        (fun k ↦ B k n) (B n n) β (fun k ↦ ℓ k n) n : ℂ)) =
        I * ((B n n + ∑ k ∈ Finset.univ.erase n, Real.cos (β * ℓ k n) * B k n : ℝ) : ℂ) := by
      rw [one_div_I_mul_real, recoveredLosslessShuntReactance,
        neg_one_div_neg_one_div_of_ne_zero (hshunt n)]
    rw [hinv]
    rw [Finset.sum_congr rfl (fun k hk ↦ show (if connected k n then (Real.cos (β * ℓ k n) : ℂ) *
          modelBOffDiagAdmittance (recoveredLosslessInterReactance (B k n) β Z₀ (ℓ k n))
            β Z₀ (ℓ k n) else 0) = I * ((Real.cos (β * ℓ k n) * B k n : ℝ) : ℂ) by
      have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
      cases hc : connected k n
      · simp [hzero k n hkn hc]
      · simp [modelBOffDiagAdmittance_recoveredLosslessInterReactance
          (hoff k n hkn hc).1 (hoff k n hkn hc).2]; ring), ← Finset.mul_sum]; push_cast; ring
  · simp only [hnm, ite_false]; cases hc : connected n m
    · simp [hzero n m hnm hc]
    · simpa using modelBOffDiagAdmittance_recoveredLosslessInterReactance
        (Z₀ := Z₀) (hoff n m hnm hc).1 (hoff n m hnm hc).2

/-- Full topology-aware lossless admittance recovery allowing open-circuit shunts ($Z_m = \infty$,
`shuntConnected m = false`) whenever the required shunt susceptance at port $m$ vanishes, with
every active shunt reactance proven nonzero. -/
theorem modelBTopologyAdmittance_recoveredLossless_with_open_shunts {N : ℕ}
    (connected : Fin N → Fin N → Bool) {B : Matrix (Fin N) (Fin N) ℝ} (β Z₀ : ℝ)
    (ℓ : Fin N → Fin N → ℝ)
    (hzero : ∀ n m, n ≠ m → connected n m = false → B n m = 0)
    (hoff : ∀ n m, n ≠ m → connected n m = true → B n m ≠ 0 ∧ Real.cos (β * ℓ n m) ≠ 0) :
    let shuntDenom : Fin N → ℝ := fun m ↦
      B m m + ∑ n ∈ Finset.univ.erase m, Real.cos (β * ℓ n m) * B n m
    let shuntConn : Fin N → Bool := fun m ↦ decide (shuntDenom m ≠ 0)
    let X_diag : Fin N → ℝ := fun m ↦
      recoveredLosslessShuntReactance (fun n ↦ B n m) (B m m) β (fun n ↦ ℓ n m) m
    (∀ m, shuntConn m = true → X_diag m ≠ 0) ∧
      modelBTopologyAdmittance shuntConn connected X_diag
        (fun n m ↦ recoveredLosslessInterReactance (B n m) β Z₀ (ℓ n m)) β Z₀ ℓ =
        I • B.map Complex.ofReal := by
  intro shuntDenom shuntConn X_diag
  refine ⟨fun m hm ↦ recoveredLosslessShuntReactance_ne_zero (of_decide_eq_true hm), ?_⟩
  ext n m; simp only [modelBTopologyAdmittance, Matrix.of_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  by_cases hnm : n = m
  · subst hnm; simp only [ite_true]
    have hsh : (if shuntConn n then 1 / (I * (X_diag n : ℂ)) else 0) =
        I * ((shuntDenom n : ℝ) : ℂ) := by
      by_cases hsn : shuntDenom n = 0
      · have hfc : shuntConn n = false := decide_eq_false (not_not.mpr hsn)
        simp [hfc, hsn]
      · have htc : shuntConn n = true := decide_eq_true hsn
        simp only [htc, ite_true]
        rw [one_div_I_mul_real]
        dsimp [X_diag]
        rw [recoveredLosslessShuntReactance, neg_one_div_neg_one_div_of_ne_zero hsn]
    rw [hsh]
    dsimp [shuntDenom]
    rw [Finset.sum_congr rfl (fun k hk ↦ show (if connected k n then (Real.cos (β * ℓ k n) : ℂ) *
          modelBOffDiagAdmittance (recoveredLosslessInterReactance (B k n) β Z₀ (ℓ k n))
            β Z₀ (ℓ k n) else 0) = I * ((Real.cos (β * ℓ k n) * B k n : ℝ) : ℂ) by
      have hkn : k ≠ n := (Finset.mem_erase.mp hk).1
      cases hc : connected k n
      · simp [hzero k n hkn hc]
      · simp [modelBOffDiagAdmittance_recoveredLosslessInterReactance
          (hoff k n hkn hc).1 (hoff k n hkn hc).2]; ring), ← Finset.mul_sum]; push_cast; ring
  · simp only [hnm, ite_false]; cases hc : connected n m
    · simp [hzero n m hnm hc]
    · simpa using modelBOffDiagAdmittance_recoveredLosslessInterReactance
        (Z₀ := Z₀) (hoff n m hnm hc).1 (hoff n m hnm hc).2

/-- Exact inversion of `modelBDiagAdmittance` by a nonzero finite `recoveredLosslessShuntReactance`
when the shunt susceptance denominator is nonzero. -/
theorem modelBDiagAdmittance_recoveredLosslessShuntReactance {N : ℕ} {B_col : Fin N → ℝ}
    {B_mm β Z₀ : ℝ} {ℓ_col : Fin N → ℝ} {m : Fin N}
    (hoff : ∀ n ∈ Finset.univ.erase m, B_col n ≠ 0 ∧ Real.cos (β * ℓ_col n) ≠ 0)
    (hshunt : B_mm + ∑ n ∈ Finset.univ.erase m, Real.cos (β * ℓ_col n) * B_col n ≠ 0) :
    recoveredLosslessShuntReactance B_col B_mm β ℓ_col m ≠ 0 ∧
      modelBDiagAdmittance (recoveredLosslessShuntReactance B_col B_mm β ℓ_col m)
        (fun n ↦ recoveredLosslessInterReactance (B_col n) β Z₀ (ℓ_col n)) β Z₀ ℓ_col m =
        I * (B_mm : ℂ) := by
  refine ⟨recoveredLosslessShuntReactance_ne_zero hshunt, ?_⟩
  rw [modelBDiagAdmittance_def, one_div_I_mul_real, recoveredLosslessShuntReactance,
    neg_one_div_neg_one_div_of_ne_zero hshunt]
  rw [Finset.sum_congr rfl (fun k hk ↦ show (Real.cos (β * ℓ_col k) : ℂ) *
      modelBOffDiagAdmittance (recoveredLosslessInterReactance (B_col k) β Z₀ (ℓ_col k))
        β Z₀ (ℓ_col k) = I * ((Real.cos (β * ℓ_col k) * B_col k : ℝ) : ℂ) by
    simp [modelBOffDiagAdmittance_recoveredLosslessInterReactance (hoff k hk).1 (hoff k hk).2]
    ring), ← Finset.mul_sum]; push_cast; ring

/-- Phase-shift invariance of achievable lossless received signal power across transmission-line
length configurations $\boldsymbol{\ell}_1, \boldsymbol{\ell}_2$ (allowing open-circuit shunts
whenever the required shunt susceptance vanishes, without dividing by zero). -/
theorem lossless_phase_shift_invariance {N_R N_T N : ℕ} (P_T : ℝ) (g : Fin N_R → ℂ)
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin N) ℂ)
    (H_T : Matrix (Fin N) (Fin N_T) ℂ) (w : Fin N_T → ℂ) (connected : Fin N → Fin N → Bool)
    {B : Matrix (Fin N) (Fin N) ℝ} (β Z₀ : ℝ) (ℓ₁ ℓ₂ : Fin N → Fin N → ℝ)
    (hzero : ∀ n m, n ≠ m → connected n m = false → B n m = 0)
    (hoff₁ : ∀ n m, n ≠ m → connected n m = true → B n m ≠ 0 ∧ Real.cos (β * ℓ₁ n m) ≠ 0)
    (hoff₂ : ∀ n m, n ≠ m → connected n m = true → B n m ≠ 0 ∧ Real.cos (β * ℓ₂ n m) ≠ 0) :
    let shuntConn₁ : Fin N → Bool := fun m ↦
      decide (B m m + ∑ n ∈ Finset.univ.erase m, Real.cos (β * ℓ₁ n m) * B n m ≠ 0)
    let shuntConn₂ : Fin N → Bool := fun m ↦
      decide (B m m + ∑ n ∈ Finset.univ.erase m, Real.cos (β * ℓ₂ n m) * B n m ≠ 0)
    let Y₁ := modelBTopologyAdmittance shuntConn₁ connected
      (fun m ↦ recoveredLosslessShuntReactance (fun n ↦ B n m) (B m m) β (fun n ↦ ℓ₁ n m) m)
      (fun n m ↦ recoveredLosslessInterReactance (B n m) β Z₀ (ℓ₁ n m)) β Z₀ ℓ₁
    let Y₂ := modelBTopologyAdmittance shuntConn₂ connected
      (fun m ↦ recoveredLosslessShuntReactance (fun n ↦ B n m) (B m m) β (fun n ↦ ℓ₂ n m) m)
      (fun n m ↦ recoveredLosslessInterReactance (B n m) β Z₀ (ℓ₂ n m)) β Z₀ ℓ₂
    Y₁ = Y₂ ∧
      receivedSignalPower P_T g H_RT H_R (scatteringOfAdmittance Z₀ Y₁) H_T w =
        receivedSignalPower P_T g H_RT H_R (scatteringOfAdmittance Z₀ Y₂) H_T w := by
  have hY₁ := (modelBTopologyAdmittance_recoveredLossless_with_open_shunts
    connected β Z₀ ℓ₁ hzero hoff₁).2
  have hY₂ := (modelBTopologyAdmittance_recoveredLossless_with_open_shunts
    connected β Z₀ ℓ₂ hzero hoff₂).2
  have hY := hY₁.trans hY₂.symm
  exact ⟨hY, by rw [hY]⟩

/-! ### Global Optimality of Dominant Singular Vectors (Sections VI-A-2 and VI-B-2) -/

private lemma inner_euclideanSpace_toLp_star {N_R N_T : ℕ} (g : Fin N_R → ℂ)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (w : Fin N_T → ℂ) :
    inner ℂ (WithLp.toLp 2 (star g) : EuclideanSpace ℂ (Fin N_R))
      (H.toEuclideanLin (WithLp.toLp 2 w)) = dotProduct g (H *ᵥ w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]; simp only [star_star]
  exact dotProduct_comm (H *ᵥ w) g

private lemma norm_toEuclideanLin_apply_le_singularValues_zero {N_R N_T : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (x : EuclideanSpace ℂ (Fin N_T)) :
    ‖H.toEuclideanLin x‖ ≤ H.toEuclideanLin.singularValues 0 * ‖x‖ := by
  let A := H.toEuclideanLin
  let p := min (Module.finrank ℂ (EuclideanSpace ℂ (Fin N_T)))
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin N_R)))
  obtain ⟨v, w, hv, hw, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let c : Fin p → ℂ := fun i ↦ ((A.singularValues i : ℝ) : ℂ) * inner ℂ (v i) x
  have hAx : A x = ∑ i : Fin p, c i • w i := by
    conv_lhs => rw [hA]
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, ContinuousLinearMap.coe_coe,
      Finset.sum_apply, Pi.smul_apply, InnerProductSpace.rankOne_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c, smul_smul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (A.singularValues_nonneg 0) (norm_nonneg _)) two_ne_zero).mp ?_
  calc ‖A x‖ ^ 2 = (inner ℂ (A x) (A x)).re := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (A x)).symm
    _ = ∑ i : Fin p, A.singularValues i ^ 2 * ‖inner ℂ (v i) x‖ ^ 2 := by
        rw [hAx, sum_inner, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [inner_smul_right, orthonormal_iff_ite.mp hw i j]; simp [hji.symm])
          (fun h ↦ absurd (Finset.mem_univ i) h), inner_smul_right, orthonormal_iff_ite.mp hw i i]
        simp only [ite_true, mul_one]; change ((starRingEnd ℂ) (c i) * c i).re = _
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simp [c, abs_of_nonneg (A.singularValues_nonneg i), mul_pow]
    _ ≤ A.singularValues 0 ^ 2 * ∑ i : Fin p, ‖inner ℂ (v i) x‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (A.singularValues_nonneg _)
            (A.singularValues_antitone (Nat.zero_le _)) 2) (sq_nonneg _)
    _ ≤ A.singularValues 0 ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hv.sum_inner_products_le x) (sq_nonneg _)
    _ = (A.singularValues 0 * ‖x‖) ^ 2 := by ring

/-- Upper bound on the MIMO received signal power for any unit-norm $\mathbf{g}, \mathbf{w}$
and fixed $\boldsymbol{\Theta}$: $P_R \le P_T \sigma_1(\mathbf{H})^2$. -/
theorem receivedSignalPower_le_sq_singularValues_zero {N_R N_T N : ℕ} {P_T : ℝ}
    (hPT : 0 ≤ P_T) {g : Fin N_R → ℂ} (hg : ∑ i : Fin N_R, ‖g i‖ ^ 2 = 1)
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_T : Matrix (Fin N) (Fin N_T) ℂ)
    {w : Fin N_T → ℂ} (hw : ∑ j : Fin N_T, ‖w j‖ ^ 2 = 1) :
    receivedSignalPower P_T g H_RT H_R Θ H_T w ≤
      P_T * (mimoChannel H_RT H_R Θ H_T).toEuclideanLin.singularValues 0 ^ 2 := by
  let H := mimoChannel H_RT H_R Θ H_T
  let gE : EuclideanSpace ℂ (Fin N_R) := WithLp.toLp 2 (star g)
  let wE : EuclideanSpace ℂ (Fin N_T) := WithLp.toLp 2 w
  have hgE : ‖gE‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simpa [gE, Complex.norm_conj] using congrArg Real.sqrt hg
  have hwE : ‖wE‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simpa [wE] using congrArg Real.sqrt hw
  have hnorm : ‖dotProduct g (H *ᵥ w)‖ ≤ H.toEuclideanLin.singularValues 0 := by
    rw [← inner_euclideanSpace_toLp_star g H w]
    calc ‖inner ℂ gE (H.toEuclideanLin wE)‖ ≤ ‖gE‖ * ‖H.toEuclideanLin wE‖ := norm_inner_le_norm _ _
      _ ≤ H.toEuclideanLin.singularValues 0 * ‖wE‖ := by
          rw [hgE, one_mul]; exact norm_toEuclideanLin_apply_le_singularValues_zero H wE
      _ = H.toEuclideanLin.singularValues 0 := by rw [hwE, mul_one]
  rw [receivedSignalPower_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hPT

/-- Global optimality of dominant left and right singular vectors for fixed
$\boldsymbol{\Theta}$. -/
theorem exists_singularVector_receivedSignalPower_eq {N_R N_T N : ℕ}
    (hNR : 0 < N_R) (hNT : 0 < N_T) (P_T : ℝ)
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_T : Matrix (Fin N) (Fin N_T) ℂ) :
    ∃ (g : Fin N_R → ℂ) (w : Fin N_T → ℂ),
      (∑ i : Fin N_R, ‖g i‖ ^ 2 = 1) ∧ (∑ j : Fin N_T, ‖w j‖ ^ 2 = 1) ∧
        receivedSignalPower P_T g H_RT H_R Θ H_T w =
          P_T * (mimoChannel H_RT H_R Θ H_T).toEuclideanLin.singularValues 0 ^ 2 := by
  let H := mimoChannel H_RT H_R Θ H_T; let A := H.toEuclideanLin
  let p := min (Module.finrank ℂ (EuclideanSpace ℂ (Fin N_T)))
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin N_R)))
  have hp : 0 < p := by simp only [p, finrank_euclideanSpace_fin]; exact lt_min hNT hNR
  obtain ⟨v, u, hv, hu, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let i₀ : Fin p := ⟨0, hp⟩
  let g : Fin N_R → ℂ := star ((u i₀).ofLp); let w : Fin N_T → ℂ := (v i₀).ofLp
  refine ⟨g, w,
    by have h1 := congrArg (· ^ 2) (hu.1 i₀); rw [EuclideanSpace.norm_sq_eq] at h1
       simpa [g, Complex.norm_conj] using h1,
    by have h1 := congrArg (· ^ 2) (hv.1 i₀); rw [EuclideanSpace.norm_sq_eq] at h1
       simpa [w] using h1, ?_⟩
  have hAv : A (v i₀) = ((A.singularValues 0 : ℝ) : ℂ) • u i₀ := by
    conv_lhs => rw [hA]
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, ContinuousLinearMap.coe_coe,
      Finset.sum_apply, Pi.smul_apply, InnerProductSpace.rankOne_apply]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [orthonormal_iff_ite.mp hv i i₀]; simp [hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h), orthonormal_iff_ite.mp hv i₀ i₀]; simp [i₀]
  have hdot : dotProduct g (H *ᵥ w) = ((A.singularValues 0 : ℝ) : ℂ) := by
    rw [← inner_euclideanSpace_toLp_star g H w,
      show (WithLp.toLp 2 (star g) : EuclideanSpace ℂ (Fin N_R)) = u i₀ by ext i; simp [g]]
    change inner ℂ (u i₀) (A (v i₀)) = _
    rw [hAv, inner_smul_right, orthonormal_iff_ite.mp hu i₀ i₀]; simp
  rw [receivedSignalPower_def, show mimoChannel H_RT H_R Θ H_T = H from rfl, hdot,
    Complex.norm_of_nonneg (A.singularValues_nonneg 0)]

/-! ### Proposition 2: Average Dissipated Power Monotonicity (Section VI-B) -/

/-- Average real power dissipated by an $N$-port network:
$P_{\mathrm{av}} = \frac{1}{2} \Re\{\mathbf{v}^T (\mathbf{Y}\mathbf{v})^*\}$. -/
@[expose] def avgDissipatedPower {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct v (star (Y *ᵥ v))).re

/-- Quadratic form identity: for any symmetric admittance matrix $\mathbf{Y}$,
$P_{\mathrm{av}} = \frac{1}{2} \sum_{m, n} \Re\{v_n v_m^* [\mathbf{G}]_{n,m}\}$. -/
theorem avgDissipatedPower_eq_quadForm {N : ℕ} {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsSymm) (v : Fin N → ℂ) :
    avgDissipatedPower Y v = (1 / 2 : ℝ) * ∑ m : Fin N, ∑ n : Fin N,
      (v n * star (v m) * ((Y.map Complex.re) n m : ℂ)).re := by
  let G := Y.map Complex.re; let B := Y.map Complex.im
  have hB : ∑ m : Fin N, ∑ n : Fin N,
      ((v m).im * (v n).re - (v m).re * (v n).im) * B m n = 0 := by
    have hneg : ∑ m : Fin N, ∑ n : Fin N, ((v m).im * (v n).re - (v m).re * (v n).im) * B m n =
        -(∑ m : Fin N, ∑ n : Fin N, ((v m).im * (v n).re - (v m).re * (v n).im) * B m n) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show B n m = B m n by simp [B, hY.apply n m]]; ring
    linarith
  rw [avgDissipatedPower, show (dotProduct v (star (Y *ᵥ v))).re =
      ∑ m : Fin N, ∑ n : Fin N, ((v m).re * (v n).re + (v m).im * (v n).im) * G m n by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    calc _ = (∑ m, ∑ n, ((v m).re * (v n).re + (v m).im * (v n).im) * G m n) +
          ∑ m, ∑ n, ((v m).im * (v n).re - (v m).re * (v n).im) * B m n := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ by simp only [G, B, Matrix.map_apply]; ring
      _ = _ := by rw [hB, add_zero],
    show ∑ m : Fin N, ∑ n : Fin N, (v n * star (v m) * (G n m : ℂ)).re =
      ∑ m : Fin N, ∑ n : Fin N, ((v m).re * (v n).re + (v m).im * (v n).im) * G m n by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring]

/-- Passivity nonnegativity of `avgDissipatedPower` when $\Re\{\mathbf{Y}\} \succeq 0$. -/
theorem avgDissipatedPower_nonneg_of_posSemidef {N : ℕ} {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsSymm) (hG : (Y.map Complex.re).PosSemidef) (v : Fin N → ℂ) :
    0 ≤ avgDissipatedPower Y v := by
  let G := Y.map Complex.re
  rw [avgDissipatedPower_eq_quadForm hY v]; refine mul_nonneg (by norm_num) ?_
  rw [show ∑ m : Fin N, ∑ n : Fin N, (v n * star (v m) * (G n m : ℂ)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (G *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (G *ᵥ fun i ↦ (v i).im) by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show G m n = G n m by simp [G, hY.apply m n]]
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring]
  exact add_nonneg (hG.dotProduct_mulVec_nonneg _) (hG.dotProduct_mulVec_nonneg _)

/-- Monotonicity of average dissipated power under off-diagonal real-admittance reduction:
reducing $|\Re\{[\mathbf{Y}]_{i,j}\}|$ ($i \neq j$) by $\Delta \ge 0$ satisfies the exact power
difference identity and $P_{\mathrm{av}}' \le P_{\mathrm{av}} -
\frac{1}{2}|v_i - (-1)^{K_{i,j}} v_j|^2 \Delta \le P_{\mathrm{av}}$. -/
theorem avgDissipatedPower_le_of_entry_reduced {N : ℕ} {Y Y' : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsSymm) (hY' : Y'.IsSymm) {i j : Fin N} (hij : i ≠ j) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (α ℓ_ij : ℝ) (K_ij : ℤ)
    (hGij : (Y'.map Complex.re) i j = (Y.map Complex.re) i j + (-1 : ℝ) ^ K_ij * Δ)
    (hGji : (Y'.map Complex.re) j i = (Y.map Complex.re) j i + (-1 : ℝ) ^ K_ij * Δ)
    (hGii : (Y'.map Complex.re) i i = (Y.map Complex.re) i i - Real.cosh (α * ℓ_ij) * Δ)
    (hGjj : (Y'.map Complex.re) j j = (Y.map Complex.re) j j - Real.cosh (α * ℓ_ij) * Δ)
    (hrest : ∀ n m : Fin N, (n, m) ≠ (i, j) → (n, m) ≠ (j, i) →
      (n, m) ≠ (i, i) → (n, m) ≠ (j, j) → (Y'.map Complex.re) n m = (Y.map Complex.re) n m)
    (v : Fin N → ℂ) :
    avgDissipatedPower Y' v = avgDissipatedPower Y v -
      (1 / 2 : ℝ) * (‖v i‖ ^ 2 * Real.cosh (α * ℓ_ij) * Δ +
        ‖v j‖ ^ 2 * Real.cosh (α * ℓ_ij) * Δ -
        (-1 : ℝ) ^ K_ij * (v i * star (v j) + star (v i) * v j).re * Δ) ∧
      avgDissipatedPower Y' v ≤
        avgDissipatedPower Y v - (1 / 2 : ℝ) * ‖v i - (-1 : ℂ) ^ K_ij * v j‖ ^ 2 * Δ ∧
      avgDissipatedPower Y' v ≤ avgDissipatedPower Y v := by
  let G := Y.map Complex.re; let G' := Y'.map Complex.re
  let d : Fin N → Fin N → ℝ := fun m n ↦ (v n * star (v m) * ((G' n m - G n m : ℝ) : ℂ)).re
  have hdiff : avgDissipatedPower Y' v - avgDissipatedPower Y v =
      (1 / 2 : ℝ) * ∑ m : Fin N, ∑ n : Fin N, d m n := by
    rw [avgDissipatedPower_eq_quadForm hY' v, avgDissipatedPower_eq_quadForm hY v, ← mul_sub]
    simp_rw [← Finset.sum_sub_distrib, d, G, G', ← Complex.sub_re]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1; push_cast; ring
  have hvanish : ∀ m n : Fin N, (m ≠ i ∧ m ≠ j) ∨ (n ≠ i ∧ n ≠ j) → d m n = 0 := fun m n hmn ↦ by
    have hne : (n, m) ≠ (i, j) ∧ (n, m) ≠ (j, i) ∧ (n, m) ≠ (i, i) ∧ (n, m) ≠ (j, j) := by
      rcases hmn with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by grind, by grind, by grind, by grind⟩
    dsimp only [d, G, G']; rw [hrest n m hne.1 hne.2.1 hne.2.2.1 hne.2.2.2]; simp
  let S : Finset (Fin N) := {i, j}
  have hsum_eq : ∑ m : Fin N, ∑ n : Fin N, d m n = d i i + d i j + d j i + d j j := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun m _ hmS ↦
      Finset.sum_eq_zero fun n _ ↦ hvanish m n (Or.inl (by simpa [S] using hmS)),
      Finset.sum_congr rfl fun m _ ↦ (Finset.sum_subset (Finset.subset_univ S) fun n _ hnS ↦
        hvanish m n (Or.inr (by simpa [S] using hnS))).symm]
    simp only [S, Finset.sum_insert (Finset.notMem_singleton.mpr hij), Finset.sum_singleton]; ring
  have hvv : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have heq : avgDissipatedPower Y' v = avgDissipatedPower Y v -
      (1 / 2 : ℝ) * (‖v i‖ ^ 2 * Real.cosh (α * ℓ_ij) * Δ +
        ‖v j‖ ^ 2 * Real.cosh (α * ℓ_ij) * Δ -
        (-1 : ℝ) ^ K_ij * (v i * star (v j) + star (v i) * v j).re * Δ) := by
    rw [hsum_eq] at hdiff
    simp only [d, G, G', hGii, hGjj, hGji, hGij, sub_sub_cancel_left, add_sub_cancel_left,
      Complex.re_mul_ofReal, hvv] at hdiff
    have hcross : (v j * star (v i)).re + (v i * star (v j)).re =
        (v i * star (v j) + star (v i) * v j).re := by rw [Complex.add_re]; ring_nf
    linarith [hdiff, show (v j * star (v i)).re * ((-1 : ℝ) ^ K_ij * Δ) +
      (v i * star (v j)).re * ((-1 : ℝ) ^ K_ij * Δ) =
      (-1 : ℝ) ^ K_ij * (v i * star (v j) + star (v i) * v j).re * Δ by
      rw [← add_mul, hcross]; ring]
  have hnorm : ‖v i - (-1 : ℂ) ^ K_ij * v j‖ ^ 2 =
      ‖v i‖ ^ 2 + ‖v j‖ ^ 2 - (-1 : ℝ) ^ K_ij * (v i * star (v j) + star (v i) * v j).re := by
    rw [← hvv (v i - (-1 : ℂ) ^ K_ij * v j), star_sub, star_mul',
      show star ((-1 : ℂ) ^ K_ij) = (-1 : ℂ) ^ K_ij by
        rw [neg_one_zpow_cast, Complex.star_def, Complex.conj_ofReal]]
    have hsq1 : (-1 : ℂ) ^ K_ij * (-1 : ℂ) ^ K_ij = 1 := by
      rw [neg_one_zpow_cast, ← Complex.ofReal_mul, neg_one_zpow_mul_self, Complex.ofReal_one]
    calc ((v i - (-1 : ℂ) ^ K_ij * v j) * (star (v i) - (-1 : ℂ) ^ K_ij * star (v j))).re
        = (v i * star (v i) + ((-1 : ℂ) ^ K_ij * (-1 : ℂ) ^ K_ij) * (v j * star (v j)) -
            (-1 : ℂ) ^ K_ij * (v i * star (v j) + star (v i) * v j)).re := by ring_nf
      _ = _ := by
          rw [hsq1, one_mul, Complex.sub_re, Complex.add_re, neg_one_zpow_cast,
            Complex.re_ofReal_mul, hvv, hvv]
  have h1 : ‖v i‖ ^ 2 * Δ ≤ ‖v i‖ ^ 2 * Real.cosh (α * ℓ_ij) * Δ := by
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.one_le_cosh (α * ℓ_ij)) (sq_nonneg ‖v i‖)) hΔ
  have h2 : ‖v j‖ ^ 2 * Δ ≤ ‖v j‖ ^ 2 * Real.cosh (α * ℓ_ij) * Δ := by
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.one_le_cosh (α * ℓ_ij)) (sq_nonneg ‖v j‖)) hΔ
  have hbound : avgDissipatedPower Y' v ≤
      avgDissipatedPower Y v - (1 / 2 : ℝ) * ‖v i - (-1 : ℂ) ^ K_ij * v j‖ ^ 2 * Δ := by
    rw [heq, hnorm]; linarith
  have hpos : 0 ≤ (1 / 2 : ℝ) * ‖v i - (-1 : ℂ) ^ K_ij * v j‖ ^ 2 * Δ := by positivity
  exact ⟨heq, hbound, by linarith⟩

/-- Topology-aware Simplified Model A admittance matrix (`shuntConnected m = false` encodes an
open-circuit shunt $Z_m = \infty$, and `connected n m = false` encodes an open-circuit
interconnection $Z_{n,m} = \infty$). -/
@[expose] def modelATopologyAdmittance {N : ℕ} (shuntConnected : Fin N → Bool)
    (connected : Fin N → Fin N → Bool) (X_diag : Fin N → ℝ) (X_inter : Fin N → Fin N → ℝ)
    (α β Z₀ : ℝ) (K : Fin N → Fin N → ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then
      (if shuntConnected m then 1 / (I * (X_diag m : ℂ)) else 0) - ∑ k ∈ Finset.univ.erase m,
        if connected k m then
          (-1 : ℂ) ^ K k m * (Real.cosh (α * ((Real.pi / β) * K k m)) : ℂ) *
            modelAOffDiagAdmittance (X_inter k m) α β Z₀ (K k m) else 0
    else if connected n m then modelAOffDiagAdmittance (X_inter n m) α β Z₀ (K n m) else 0

@[simp]
theorem modelATopologyAdmittance_apply {N : ℕ} (shuntConnected : Fin N → Bool)
    (connected : Fin N → Fin N → Bool) (X_diag : Fin N → ℝ) (X_inter : Fin N → Fin N → ℝ)
    (α β Z₀ : ℝ) (K : Fin N → Fin N → ℤ) (n m : Fin N) :
    modelATopologyAdmittance shuntConnected connected X_diag X_inter α β Z₀ K n m =
      if n = m then
        (if shuntConnected m then 1 / (I * (X_diag m : ℂ)) else 0) - ∑ k ∈ Finset.univ.erase m,
          if connected k m then
            (-1 : ℂ) ^ K k m * (Real.cosh (α * ((Real.pi / β) * K k m)) : ℂ) *
              modelAOffDiagAdmittance (X_inter k m) α β Z₀ (K k m) else 0
      else if connected n m then modelAOffDiagAdmittance (X_inter n m) α β Z₀ (K n m) else 0 := rfl

/-- Symmetry of `modelATopologyAdmittance` for symmetric connectivity, reactances, and lengths. -/
theorem modelATopologyAdmittance_isSymm {N : ℕ} (shuntConnected : Fin N → Bool)
    (connected : Fin N → Fin N → Bool) (X_diag : Fin N → ℝ) (X_inter : Fin N → Fin N → ℝ)
    (α β Z₀ : ℝ) (K : Fin N → Fin N → ℤ) (hconn : ∀ n m, connected n m = connected m n)
    (hX : ∀ n m, X_inter n m = X_inter m n) (hK : ∀ n m, K n m = K m n) :
    (modelATopologyAdmittance shuntConnected connected X_diag X_inter α β Z₀ K).IsSymm := by
  ext n m; by_cases hnm : n = m
  · subst hnm; rfl
  · simp [modelATopologyAdmittance, hnm, Ne.symm hnm, hconn n m, hX n m, hK n m]

/-- Full $N \times N$ Simplified Model A admittance matrix $\mathbf{Y}$. -/
@[expose] def modelAAdmittanceMatrix {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (α β Z₀ : ℝ) (K : Fin N → Fin N → ℤ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then modelADiagAdmittance (X_diag m) (fun k ↦ X_inter k m) α β Z₀ (fun k ↦ K k m) m
    else modelAOffDiagAdmittance (X_inter n m) α β Z₀ (K n m)

/-- Symmetry of `modelAAdmittanceMatrix`. -/
theorem modelAAdmittanceMatrix_isSymm {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (α β Z₀ : ℝ) (K : Fin N → Fin N → ℤ)
    (hX : ∀ n m, X_inter n m = X_inter m n) (hK : ∀ n m, K n m = K m n) :
    (modelAAdmittanceMatrix X_diag X_inter α β Z₀ K).IsSymm := by
  ext n m; by_cases hnm : n = m
  · subst hnm; rfl
  · simp [modelAAdmittanceMatrix, hnm, Ne.symm hnm, hX n m, hK n m]

/-- Sum-over-off-diagonals representation of `modelADiagAdmittance`. -/
theorem modelADiagAdmittance_eq_sum_offDiag {N : ℕ} (X_m : ℝ) (X_col : Fin N → ℝ)
    (α β Z₀ : ℝ) (K_col : Fin N → ℤ) (m : Fin N) :
    modelADiagAdmittance X_m X_col α β Z₀ K_col m =
      1 / (I * (X_m : ℂ)) - ∑ n ∈ Finset.univ.erase m,
        (-1 : ℂ) ^ K_col n * (Real.cosh (α * ((Real.pi / β) * K_col n)) : ℂ) *
          modelAOffDiagAdmittance (X_col n) α β Z₀ (K_col n) := by
  rw [modelADiagAdmittance_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  set ℓ := (Real.pi / β) * K_col n
  have hcosh_ne : (Real.cosh (α * ℓ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  rw [show (Real.tanh (α * ℓ) : ℂ) = (Real.sinh (α * ℓ) : ℂ) / (Real.cosh (α * ℓ) : ℂ) by
    rw [Real.tanh_eq_sinh_div_cosh]; push_cast; rfl, modelAOffDiagAdmittance_def]
  have hmul : (I * (X_col n : ℂ) + (Z₀ : ℂ) * ((Real.sinh (α * ℓ) : ℂ) /
      (Real.cosh (α * ℓ) : ℂ))) * (Real.cosh (α * ℓ) : ℂ) =
      I * (X_col n : ℂ) * (Real.cosh (α * ℓ) : ℂ) + (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ) := by
    field_simp [hcosh_ne]
  by_cases hD : I * (X_col n : ℂ) * (Real.cosh (α * ℓ) : ℂ) +
      (Z₀ : ℂ) * (Real.sinh (α * ℓ) : ℂ) = 0
  · have hD' := (mul_eq_zero.mp (hmul.trans hD)).resolve_right hcosh_ne
    rw [hD, hD', div_zero, div_zero, mul_zero, neg_zero]
  · have hD' : I * (X_col n : ℂ) + (Z₀ : ℂ) * ((Real.sinh (α * ℓ) : ℂ) /
        (Real.cosh (α * ℓ) : ℂ)) ≠ 0 := fun hz ↦ hD (by rw [← hmul, hz, zero_mul])
    have hsq : ((-1 : ℂ) ^ K_col n) ^ 2 = 1 := by
      rw [sq, neg_one_zpow_cast, ← Complex.ofReal_mul, neg_one_zpow_mul_self, Complex.ofReal_one]
    field_simp [hcosh_ne, hD, hD']; rw [hsq, mul_one, ← div_mul_eq_mul_div, ← mul_assoc,
      mul_div_assoc α Real.pi β]
    exact (div_self (by simpa [ℓ, mul_assoc] using hD)).symm

/-- Fully-connected `modelATopologyAdmittance` coincides with `modelAAdmittanceMatrix`. -/
theorem modelATopologyAdmittance_all_true_eq {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (α β Z₀ : ℝ) (K : Fin N → Fin N → ℤ) :
    modelATopologyAdmittance (fun _ ↦ true) (fun _ _ ↦ true) X_diag X_inter α β Z₀ K =
      modelAAdmittanceMatrix X_diag X_inter α β Z₀ K := by
  ext n m; by_cases hnm : n = m
  · subst hnm
    simp [modelATopologyAdmittance, modelAAdmittanceMatrix, modelADiagAdmittance_eq_sum_offDiag]
  · simp [modelATopologyAdmittance, modelAAdmittanceMatrix, hnm]

private lemma modelATopologyAdmittance_diag_re {N : ℕ} (shuntConnected : Fin N → Bool)
    (connected : Fin N → Fin N → Bool) (X_diag : Fin N → ℝ) (X_inter : Fin N → Fin N → ℝ)
    (α β Z₀ : ℝ) (K : Fin N → Fin N → ℤ) (m : Fin N) :
    (modelATopologyAdmittance shuntConnected connected X_diag X_inter α β Z₀ K m m).re =
      -∑ k ∈ Finset.univ.erase m, if connected k m then
        (-1 : ℝ) ^ K k m * Real.cosh (α * ((Real.pi / β) * K k m)) *
          (modelAOffDiagAdmittance (X_inter k m) α β Z₀ (K k m)).re else 0 := by
  have hsh : (if shuntConnected m then (1 : ℂ) / (I * (X_diag m : ℂ)) else 0).re = 0 := by
    cases shuntConnected m
    · simp
    · simp only [ite_true]; rw [one_div_I_mul_real]; simp
  simp only [modelATopologyAdmittance, Matrix.of_apply, ite_true, Complex.sub_re, hsh, zero_sub,
    Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases connected k m
  · simp
  · simp only [ite_true, neg_one_zpow_cast, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- Direct topology-aware realization of dissipated-power monotonicity on Simplified Model A:
reducing $|\Re\{[\mathbf{Y}]_{i,j}\}|$ ($i \neq j$) to $|\Re\{[\mathbf{Y}']_{i,j}\}| \le
|\Re\{[\mathbf{Y}]_{i,j}\}|$ on a single connected interconnection (with arbitrary shunt
reactances and arbitrary symmetric topology) lowers average dissipated power by at least
$\frac{1}{2}|v_i - (-1)^{K_{i,j}} v_j|^2 \Delta$. -/
theorem avgDissipatedPower_modelA_le_of_abs_re_le {N : ℕ}
    (shuntConn shuntConn' : Fin N → Bool) (connected : Fin N → Fin N → Bool)
    (X_diag X_diag' : Fin N → ℝ) (X_inter : Fin N → Fin N → ℝ) (α β : ℝ) {Z₀ : ℝ}
    (hZ₀ : 0 < Z₀) (K : Fin N → Fin N → ℤ) (hconn : ∀ n m, connected n m = connected m n)
    (hX : ∀ n m, X_inter n m = X_inter m n) (hK : ∀ n m, K n m = K m n)
    {i j : Fin N} (hij : i ≠ j) (hpos : 0 < α * ((Real.pi / β) * K i j)) (X'_ij : ℝ)
    (hre_le : |(modelATopologyAdmittance shuntConn' connected X_diag'
        (fun n m ↦ if (n = i ∧ m = j) ∨ (n = j ∧ m = i) then X'_ij else X_inter n m)
        α β Z₀ K i j).re| ≤
      |(modelATopologyAdmittance shuntConn connected X_diag X_inter α β Z₀ K i j).re|)
    (v : Fin N → ℂ) :
    let X_inter' : Fin N → Fin N → ℝ := fun n m ↦
      if (n = i ∧ m = j) ∨ (n = j ∧ m = i) then X'_ij else X_inter n m
    let Y := modelATopologyAdmittance shuntConn connected X_diag X_inter α β Z₀ K
    let Y' := modelATopologyAdmittance shuntConn' connected X_diag' X_inter' α β Z₀ K
    let Δ := |(Y i j).re| - |(Y' i j).re|
    0 ≤ Δ ∧
      avgDissipatedPower Y' v ≤
        avgDissipatedPower Y v - (1 / 2 : ℝ) * ‖v i - (-1 : ℂ) ^ K i j * v j‖ ^ 2 * Δ ∧
      avgDissipatedPower Y' v ≤ avgDissipatedPower Y v := by
  intro X_inter' Y Y' Δ
  have hX' : ∀ n m, X_inter' n m = X_inter' m n := fun n m ↦ by
    dsimp [X_inter']; split_ifs <;> first | rfl | (exfalso; tauto) | exact hX n m
  have hY := modelATopologyAdmittance_isSymm shuntConn connected X_diag X_inter α β Z₀ K
    hconn hX hK
  have hY' := modelATopologyAdmittance_isSymm shuntConn' connected X_diag' X_inter' α β Z₀ K
    hconn hX' hK
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hre_le
  let ℓ_ij := (Real.pi / β) * K i j
  have hre_sign_eq : ∀ x : ℝ,
      (modelAOffDiagAdmittance x α β Z₀ (K i j)).re =
        -((-1 : ℝ) ^ K i j) * |(modelAOffDiagAdmittance x α β Z₀ (K i j)).re| := fun x ↦ by
    obtain ⟨he, ho⟩ := modelAOffDiagAdmittance_re_sign x α β hZ₀ (K i j) hpos
    rcases Int.even_or_odd (K i j) with h | h
    · rw [h.neg_one_zpow, abs_of_neg (he h)]; ring
    · rw [h.neg_one_zpow, abs_of_pos (ho h)]; ring
  have hGij : (Y'.map Complex.re) i j = (Y.map Complex.re) i j + (-1 : ℝ) ^ K i j * Δ := by
    simp only [Matrix.map_apply]
    cases hc : connected i j
    · simp only [Y, Y', Δ, modelATopologyAdmittance, Matrix.of_apply, hij, ite_false, hc,
        Bool.false_eq_true, Complex.zero_re, abs_zero, sub_self, mul_zero, add_zero]
    · have hy : (Y i j).re = -((-1 : ℝ) ^ K i j) * |(Y i j).re| := by
        simpa [Y, modelATopologyAdmittance, hij, hc] using hre_sign_eq (X_inter i j)
      have hy' : (Y' i j).re = -((-1 : ℝ) ^ K i j) * |(Y' i j).re| := by
        simpa [Y', modelATopologyAdmittance, hij, hc, X_inter'] using hre_sign_eq X'_ij
      dsimp [Δ]; linarith
  have hGji : (Y'.map Complex.re) j i = (Y.map Complex.re) j i + (-1 : ℝ) ^ K i j * Δ := by
    have hs1 : (Y' j i).re = (Y' i j).re := congrArg Complex.re (hY'.apply j i).symm
    have hs2 : (Y j i).re = (Y i j).re := congrArg Complex.re (hY.apply j i).symm
    simpa only [Matrix.map_apply, hs1, hs2] using hGij
  have hdiag_diff : ∀ a b : Fin N, a ≠ b →
      (∀ k ∈ Finset.univ.erase a, k ≠ b → X_inter' k a = X_inter k a) → K b a = K i j →
      (Y'.map Complex.re) b a = (Y.map Complex.re) b a + (-1 : ℝ) ^ K i j * Δ →
      (Y'.map Complex.re) a a = (Y.map Complex.re) a a - Real.cosh (α * ℓ_ij) * Δ := by
    intro a b hab hother hKab hba
    simp only [Y, Y', Matrix.map_apply, modelATopologyAdmittance_diag_re]
    have hcongr : ∑ k ∈ Finset.univ.erase a, ((if connected k a then (-1 : ℝ) ^ K k a *
          Real.cosh (α * ((Real.pi / β) * K k a)) *
          (modelAOffDiagAdmittance (X_inter k a) α β Z₀ (K k a)).re else 0) -
        (if connected k a then (-1 : ℝ) ^ K k a * Real.cosh (α * ((Real.pi / β) * K k a)) *
          (modelAOffDiagAdmittance (X_inter' k a) α β Z₀ (K k a)).re else 0)) =
        -(Real.cosh (α * ℓ_ij) * Δ) := by
      rw [Finset.sum_eq_single b (fun k hk hkb ↦ by rw [hother k hk hkb, sub_self])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩) h)]
      cases hcb : connected b a
      · have hΔ0 : Δ = 0 := by
          have hba0 : (Y'.map Complex.re) b a = (Y.map Complex.re) b a := by
            simp [Y, Y', modelATopologyAdmittance, hab.symm, hcb]
          have hmul0 : (-1 : ℝ) ^ K i j * Δ = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).resolve_left (zpow_ne_zero _ (by norm_num))
        simp [hΔ0]
      · have hba' : (modelAOffDiagAdmittance (X_inter' b a) α β Z₀ (K i j)).re =
            (modelAOffDiagAdmittance (X_inter b a) α β Z₀ (K i j)).re + (-1 : ℝ) ^ K i j * Δ := by
          simpa [Y, Y', Matrix.map_apply, modelATopologyAdmittance, hab.symm, hcb, hKab] using hba
        simp only [ite_true, hKab]; rw [hba']
        calc _ = -(((-1 : ℝ) ^ K i j * (-1 : ℝ) ^ K i j) * (Real.cosh (α * ℓ_ij) * Δ)) := by
              dsimp [ℓ_ij]; ring
          _ = _ := by rw [neg_one_zpow_mul_self, one_mul]
    rw [Finset.sum_sub_distrib] at hcongr; linarith
  have hGii := hdiag_diff i j hij (fun k hka hkb ↦ by
    simp [X_inter', (Finset.mem_erase.mp hka).1, hkb]) (hK j i) hGji
  have hGjj := hdiag_diff j i hij.symm (fun k hka hkb ↦ by
    simp [X_inter', (Finset.mem_erase.mp hka).1, hkb]) rfl hGij
  have hrest : ∀ n m : Fin N, (n, m) ≠ (i, j) → (n, m) ≠ (j, i) →
      (n, m) ≠ (i, i) → (n, m) ≠ (j, j) → (Y'.map Complex.re) n m = (Y.map Complex.re) n m := by
    intro n m h1 h2 h3 h4; by_cases hnm : n = m
    · subst hnm; simp only [Y, Y', Matrix.map_apply, modelATopologyAdmittance_diag_re]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show X_inter' k n = X_inter k n by
        simp [X_inter', (show n ≠ i from fun h ↦ h3 (by subst h; rfl)),
          (show n ≠ j from fun h ↦ h4 (by subst h; rfl))]]
    · simp [Y, Y', Matrix.map_apply, modelATopologyAdmittance, hnm,
        show X_inter' n m = X_inter n m by
          simp [X_inter', show ¬(n = i ∧ m = j) from fun ⟨hn, hm⟩ ↦ h1 (by subst hn hm; rfl),
            show ¬(n = j ∧ m = i) from fun ⟨hn, hm⟩ ↦ h2 (by subst hn hm; rfl)]]
  obtain ⟨_, hb1, hb2⟩ := avgDissipatedPower_le_of_entry_reduced hY hY' hij hΔ α ℓ_ij (K i j)
    hGij hGji hGii hGjj hrest v
  exact ⟨hΔ, hb1, hb2⟩

/-- Simplified Model A circuit realization of dissipated-power monotonicity: increasing
$|X_{i,j}| \le |X'_{i,j}|$ ($i \neq j$) produces $(\mathbf{Y}, \mathbf{Y}')$ with
$\Delta = |\Re\{[\mathbf{Y}]_{i,j}\}| - |\Re\{[\mathbf{Y}']_{i,j}\}| \ge 0$, reducing
$P_{\mathrm{av}}$ by at least $\frac{1}{2}|v_i - (-1)^{K_{i,j}} v_j|^2 \Delta$. -/
theorem avgDissipatedPower_modelA_le_of_abs_reactance_le {N : ℕ} (X_diag : Fin N → ℝ)
    (X_inter : Fin N → Fin N → ℝ) (α β : ℝ) {Z₀ : ℝ} (hZ₀ : 0 < Z₀) (K : Fin N → Fin N → ℤ)
    (hX : ∀ n m, X_inter n m = X_inter m n) (hK : ∀ n m, K n m = K m n) {i j : Fin N} (hij : i ≠ j)
    (hpos : 0 < α * ((Real.pi / β) * K i j)) {X'_ij : ℝ} (habs : |X_inter i j| ≤ |X'_ij|)
    (v : Fin N → ℂ) :
    let X_inter' : Fin N → Fin N → ℝ := fun n m ↦
      if (n = i ∧ m = j) ∨ (n = j ∧ m = i) then X'_ij else X_inter n m
    let Y := modelAAdmittanceMatrix X_diag X_inter α β Z₀ K
    let Y' := modelAAdmittanceMatrix X_diag X_inter' α β Z₀ K
    let Δ := |(Y i j).re| - |(Y' i j).re|
    0 ≤ Δ ∧
      avgDissipatedPower Y' v ≤
        avgDissipatedPower Y v - (1 / 2 : ℝ) * ‖v i - (-1 : ℂ) ^ K i j * v j‖ ^ 2 * Δ ∧
      avgDissipatedPower Y' v ≤ avgDissipatedPower Y v := by
  intro X_inter' Y Y' Δ
  let ℓ_ij := (Real.pi / β) * K i j
  have hnum_pos : 0 < Z₀ * Real.sinh (α * ℓ_ij) := mul_pos hZ₀ (sinh_pos_of_pos hpos)
  have hden_pos :
      0 < X_inter i j ^ 2 * Real.cosh (α * ℓ_ij) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ_ij) ^ 2 := by
    positivity
  have hden_le : X_inter i j ^ 2 * Real.cosh (α * ℓ_ij) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ_ij) ^ 2 ≤
      X'_ij ^ 2 * Real.cosh (α * ℓ_ij) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ_ij) ^ 2 := by
    have hsq : X_inter i j ^ 2 ≤ X'_ij ^ 2 := by
      rw [← sq_abs (X_inter i j), ← sq_abs X'_ij]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [sq_nonneg (Real.cosh (α * ℓ_ij))]
  have habs_val : ∀ x : ℝ, |(modelAOffDiagAdmittance x α β Z₀ (K i j)).re| =
      Z₀ * Real.sinh (α * ℓ_ij) /
        (x ^ 2 * Real.cosh (α * ℓ_ij) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ_ij) ^ 2) := fun x ↦ by
    have hd : 0 < x ^ 2 * Real.cosh (α * ℓ_ij) ^ 2 + Z₀ ^ 2 * Real.sinh (α * ℓ_ij) ^ 2 := by
      positivity
    rw [(modelAOffDiagAdmittance_re_im x α β Z₀ (K i j)).1, abs_div, abs_of_pos hd,
      show -((-1 : ℝ) ^ K i j) * Z₀ * Real.sinh (α * ℓ_ij) =
        (-1 : ℝ) ^ K i j * (-(Z₀ * Real.sinh (α * ℓ_ij))) by ring,
      abs_mul, abs_neg_one_zpow, one_mul, abs_neg, abs_of_pos hnum_pos]
  have hre_le : |(modelATopologyAdmittance (fun _ ↦ true) (fun _ _ ↦ true) X_diag X_inter'
        α β Z₀ K i j).re| ≤
      |(modelATopologyAdmittance (fun _ ↦ true) (fun _ _ ↦ true) X_diag X_inter
        α β Z₀ K i j).re| := by
    simp only [modelATopologyAdmittance, Matrix.of_apply, hij, ite_false, ite_true, X_inter',
      and_self, true_or]
    rw [habs_val, habs_val]
    exact div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_le
  simpa only [Y, Y', Δ, modelATopologyAdmittance_all_true_eq] using
    avgDissipatedPower_modelA_le_of_abs_re_le (fun _ ↦ true) (fun _ ↦ true) (fun _ _ ↦ true)
      X_diag X_diag X_inter α β hZ₀ K (fun _ _ ↦ rfl) hX hK hij hpos X'_ij hre_le v

end Papers.arxiv_2402_05881
