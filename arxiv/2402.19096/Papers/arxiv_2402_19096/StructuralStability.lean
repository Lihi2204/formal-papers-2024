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

public import Papers.arxiv_2402_19096.DoubleMomentum
public import Papers.arxiv_2402_19096.FloquetTransfer
public import Papers.arxiv_2402_19096.FoldedDisorderExpectation
public import Papers.arxiv_2402_19096.FoldedSpectralBounds
public import Papers.arxiv_2402_19096.FoldedTransfer
public import Papers.arxiv_2402_19096.JordanSFF
public import Papers.arxiv_2402_19096.MinimalModel
public import Papers.arxiv_2402_19096.PerturbationTheory
public import Papers.arxiv_2402_19096.TransferChannel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases

/-!
# End-to-End Structural Stability Theorem, Section 5 Resolvent Argument, and Localization

Formalizes the complete Sec. 4 structural stability theorem, the Sec. 5 biorthogonal resolvent
decomposition and space-time folded decay synthesis, and the localization breakdown at
`ε₁ = ε₂ = π / 4` for `arXiv:2402.19096v1` under standard Lean axioms.

## Main declarations
- `unitDoubleMomentumState`, `sffTransferMatrix_dualUnitary_adj_mulVec_doubleMomentumProj`,
  `sffTransferMatrix_dualUnitary_adj_mulVec_unitDoubleMomentumState`: normalized sector fixed
  states `|1_{(ν,ν)}⟩` that are exact left and right unit eigenvectors at dual-unitarity.
- `sectorProj`, `PerturbativeLeadingBranch`, `NoLeadingEigenvalueCrossing`,
  `leadingEigenvalue_exp_close_to_one`, `structural_stability_sff_ramp`,
  `structural_stability_spectralFormFactor_ramp`: Assumption 1 (`asmp:asmp1`) and the end-to-end
  Sec. 4 structural stability theorem (`eq:eigenvalueapprox`, `eq:K_approx`, `eq:CUEform`).
- `projectedResolvent_eq_biorthogonal_sum`, `projectedResolvent_eq_biorthogonal_sum_with_nilpotent`,
  `pertSymbol_single_eq_biorthogonal_sum`, `pertSymbol_single_truncation_err`: Sec. 5
  biorthogonal resolvent decomposition (`eq:spectraldecG`, including zero-eigenvalue Jordan blocks)
  and single-mode truncation (`eq:approxG`, `eq:approxncoeff`).
- `perturbation_resolvent_shift_decay`, `cellSpaceTransfer_resolvent_shift_decay`,
  `minimalGate_pi_div_four_folded_growth`, `minimalGate_chaotic_folded_decay`: space-time folded
  decay synthesis (`eq:appn2`–`eq:Btaut`) for disorder-averaged `sffTransferMatrix` and
  deterministic `cellSpaceTransfer`, plus localization breakdown at `ε₁ = ε₂ = π / 4`.

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v1`), Sec. 4
  (`sec:pertubationtheory`, Assumption `asmp:asmp1`, Assumption `asmp:asmp2`, Eqs.
  `eq:eigenvalueapprox`, `eq:K_approx`, `eq:CUEform`, lines 920–1092) and Sec. 5
  (`sec:discussion`, Eqs. `eq:spectraldecG`–`eq:estimates`, lines 1171–1523).

## Formalization notes
- Sec. 5, line 1217 asserts `\sum_{\tau=1}^{t-1} 2^{2\gcd(t,\tau)} \le 2^t`, which fails for all
  even `t \ge 4`; `perturbation_resolvent_shift_decay` proves the sharp bound
  `D_rem \le (t - 1) 2^{-t}`.
- Sec. 5, line 1461 omits `\cos(2\epsilon_i) \neq 0` from the chaoticity criterion for
  `(\epsilon_1, \epsilon_2) \neq (\pi/4, \pi/4)` (failing e.g. at `(\pi/4, 0)`);
  `minimalGate_chaotic_folded_decay` carries `cos(2 ε₁) ≠ 0` and `cos(2 ε₂) ≠ 0`.
- Eqs. `eq:appn2` (line 1200) and `eq:ntermfinal` (line 1475) informally write `\lambda_1^{-1}` /
  `\lambda_1^{-2}` when substituting `\mathcal{Q}(T_0/\lambda_1)^\ell`; the exact `\mathcal{Q}
  T_0^\ell` identity proved here does not depend on that heuristic prefactor.
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex MeasureTheory
open scoped Kronecker

/-! ### 1. Normalized Sector Fixed States and Left-Right Eigenproperty -/

private lemma doubleMomentumProj_trace_eq_ofReal (t : ℕ) [NeZero t] (ν : Fin t) :
    (doubleMomentumProj t ν).trace = ((doubleMomentumProj t ν).trace.re : ℂ) := by
  have hH : (doubleMomentumProj t ν).IsHermitian := doubleMomentumProj_isHermitian t ν
  have hconj : (starRingEnd ℂ) (doubleMomentumProj t ν).trace =
      (doubleMomentumProj t ν).trace := by
    calc (starRingEnd ℂ) (doubleMomentumProj t ν).trace
        = ((doubleMomentumProj t ν)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (doubleMomentumProj t ν).trace := by rw [hH.eq]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Normalized double-momentum fixed state `|1_{(\nu,\nu)}\rangle =
|Y^{(\nu)}\rangle / \sqrt{\mathrm{tr}(Y^{(\nu)})}` (Eq. `eq:eigs`). -/
noncomputable def unitDoubleMomentumState (t : ℕ) [NeZero t] (ν : Fin t) :
    (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) → ℂ :=
  ((Real.sqrt (doubleMomentumProj t ν).trace.re : ℂ)⁻¹) •
    opToState (doubleMomentumProj t ν)

lemma unitDoubleMomentumState_def (t : ℕ) [NeZero t] (ν : Fin t) :
    unitDoubleMomentumState t ν =
      ((Real.sqrt (doubleMomentumProj t ν).trace.re : ℂ)⁻¹) •
        opToState (doubleMomentumProj t ν) := by rfl

theorem star_unitDoubleMomentumState_dotProduct (t : ℕ) [NeZero t] (ν ν' : Fin t) :
    star (unitDoubleMomentumState t ν) ⬝ᵥ unitDoubleMomentumState t ν' =
      if ν = ν' then 1 else 0 := by
  rw [unitDoubleMomentumState_def, unitDoubleMomentumState_def, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, star_opToState_dotProduct,
    (doubleMomentumProj_isHermitian t ν).eq, doubleMomentumProj_mul_doubleMomentumProj]
  by_cases h : ν = ν'
  · subst h
    simp only [↓reduceIte]
    let r : ℝ := (doubleMomentumProj t ν).trace.re
    have hpos : 0 < r := (doubleMomentumProj_trace_pos t ν).1
    have htr : (doubleMomentumProj t ν).trace = (r : ℂ) := doubleMomentumProj_trace_eq_ofReal t ν
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt hpos.le
    change star ((Real.sqrt r : ℂ)⁻¹) *
        ((Real.sqrt r : ℂ)⁻¹ * (doubleMomentumProj t ν).trace) = 1
    rw [htr, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, hsq,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  · simp [h]

theorem star_unitDoubleMomentumState_dotProduct_self (t : ℕ) [NeZero t] (ν : Fin t) :
    star (unitDoubleMomentumState t ν) ⬝ᵥ unitDoubleMomentumState t ν = 1 := by
  simp [star_unitDoubleMomentumState_dotProduct]

theorem doubleMomentumSector_mulVec_unitDoubleMomentumState (t : ℕ) [NeZero t] (ν ν' μ : Fin t) :
    (doubleMomentumProj t ν ⊗ₖ conjMat (doubleMomentumProj t ν')) *ᵥ
        unitDoubleMomentumState t μ =
      if ν = μ ∧ ν' = μ then unitDoubleMomentumState t μ else 0 := by
  rw [unitDoubleMomentumState_def, Matrix.mulVec_smul, doubleMomentumSector_mulVec_opToState]
  split_ifs <;> simp

theorem sffTransferMatrix_dualUnitary_mulVec_unitDoubleMomentumState
    {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ν : Fin t) :
    sffTransferMatrix t V W μ u v *ᵥ unitDoubleMomentumState t ν =
      unitDoubleMomentumState t ν := by
  rw [unitDoubleMomentumState_def, Matrix.mulVec_smul,
    sffTransferMatrix_dualUnitary_mulVec_doubleMomentumProj t hV hW μ u v hu hv hu_u hv_u ν]

private lemma contraction_adj_mulVec_eq_self {ι : Type*} [Fintype ι]
    {T : Matrix ι ι ℂ} {v : ι → ℂ}
    (hnorm : ∀ x : ι → ℂ, ∑ p, ‖(T *ᵥ x) p‖ ^ 2 ≤ ∑ p, ‖x p‖ ^ 2)
    (hfix : T *ᵥ v = v) : Tᴴ *ᵥ v = v := by
  let w : ι → ℂ := Tᴴ *ᵥ v
  have hadj (x y : ι → ℂ) : star (Tᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (T *ᵥ y) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsq_le : ∑ p, ‖w p‖ ^ 2 ≤ ∑ p, ‖v p‖ ^ 2 := by
    by_cases hw0 : ∑ p, ‖w p‖ ^ 2 = 0
    · rw [hw0]; exact Finset.sum_nonneg fun p _ ↦ sq_nonneg _
    · have hw_pos : 0 < ∑ p, ‖w p‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hw0)
      have hw_eq : ∑ p, ‖w p‖ ^ 2 = (star v ⬝ᵥ (T *ᵥ w)).re := by
        rw [← dotProduct_star_self_re, ← hadj]
      have hre_le : (star v ⬝ᵥ (T *ᵥ w)).re ≤ ∑ p, ‖v p‖ * ‖(T *ᵥ w) p‖ := by
        calc (star v ⬝ᵥ (T *ᵥ w)).re
            ≤ ‖star v ⬝ᵥ (T *ᵥ w)‖ := Complex.re_le_norm _
          _ = ‖∑ p, star (v p) * (T *ᵥ w) p‖ := rfl
          _ ≤ ∑ p, ‖star (v p) * (T *ᵥ w) p‖ := norm_sum_le _ _
          _ = ∑ p, ‖v p‖ * ‖(T *ᵥ w) p‖ :=
            Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, norm_star]
      have hcs : (∑ p, ‖v p‖ * ‖(T *ᵥ w) p‖) ^ 2 ≤
          (∑ p, ‖v p‖ ^ 2) * (∑ p, ‖(T *ᵥ w) p‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ ‖v p‖) (fun p ↦ ‖(T *ᵥ w) p‖)
      have hsq_chain : (∑ p, ‖w p‖ ^ 2) * (∑ p, ‖w p‖ ^ 2) ≤
          (∑ p, ‖v p‖ ^ 2) * (∑ p, ‖w p‖ ^ 2) := by
        calc (∑ p, ‖w p‖ ^ 2) * (∑ p, ‖w p‖ ^ 2)
            = ((star v ⬝ᵥ (T *ᵥ w)).re) ^ 2 := by rw [← hw_eq, sq]
          _ ≤ (∑ p, ‖v p‖ * ‖(T *ᵥ w) p‖) ^ 2 :=
            pow_le_pow_left₀ (hw_eq ▸ hw_pos.le) hre_le 2
          _ ≤ (∑ p, ‖v p‖ ^ 2) * (∑ p, ‖(T *ᵥ w) p‖ ^ 2) := hcs
          _ ≤ (∑ p, ‖v p‖ ^ 2) * (∑ p, ‖w p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hnorm w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact le_of_mul_le_mul_right hsq_chain hw_pos
  have hdiff_zero : ∑ p, ‖(w - v) p‖ ^ 2 = 0 := by
    have hdot_wv : star w ⬝ᵥ v = star v ⬝ᵥ v := by
      calc star w ⬝ᵥ v = star (Tᴴ *ᵥ v) ⬝ᵥ v := rfl
        _ = star v ⬝ᵥ (T *ᵥ v) := hadj v v
        _ = star v ⬝ᵥ v := by rw [hfix]
    have hdot_vw : star v ⬝ᵥ w = star v ⬝ᵥ v := by
      have hconj : star v ⬝ᵥ w = star (star w ⬝ᵥ v) := by
        simp [dotProduct, mul_comm]
      have hreal : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
        simp [dotProduct, mul_comm]
      rw [hconj, hdot_wv, hreal]
    have hnorm_diff : (∑ p, ‖(w - v) p‖ ^ 2 : ℝ) = ∑ p, ‖w p‖ ^ 2 - ∑ p, ‖v p‖ ^ 2 := by
      rw [← dotProduct_star_self_re, ← dotProduct_star_self_re, ← dotProduct_star_self_re]
      change (star (w - v) ⬝ᵥ (w - v)).re = (star w ⬝ᵥ w).re - (star v ⬝ᵥ v).re
      rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot_wv, hdot_vw]
      simp only [Complex.sub_re]
      ring
    linarith [Finset.sum_nonneg (s := Finset.univ) fun p (_ : p ∈ Finset.univ) ↦
      sq_nonneg ‖(w - v) p‖]
  ext p
  have hp : ‖(w - v) p‖ ^ 2 = 0 :=
    le_antisymm (hdiff_zero ▸ Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖(w - v) q‖)
      (Finset.mem_univ p)) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))

theorem sffTransferMatrix_dualUnitary_adj_mulVec_doubleMomentumProj
    {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ν : Fin t) :
    (sffTransferMatrix t V W μ u v)ᴴ *ᵥ opToState (doubleMomentumProj t ν) =
      opToState (doubleMomentumProj t ν) :=
  contraction_adj_mulVec_eq_self
    (sffTransferMatrix_dualUnitary_mulVec_norm_sq_le t hV hW μ u v hu hv hu_u hv_u)
    (sffTransferMatrix_dualUnitary_mulVec_doubleMomentumProj t hV hW μ u v hu hv hu_u hv_u ν)

theorem sffTransferMatrix_dualUnitary_adj_mulVec_unitDoubleMomentumState
    {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ν : Fin t) :
    (sffTransferMatrix t V W μ u v)ᴴ *ᵥ unitDoubleMomentumState t ν =
      unitDoubleMomentumState t ν := by
  rw [unitDoubleMomentumState_def, Matrix.mulVec_smul,
    sffTransferMatrix_dualUnitary_adj_mulVec_doubleMomentumProj t hV hW μ u v hu hv hu_u hv_u ν]

theorem star_unitDoubleMomentumState_vecMul_sffTransferMatrix
    {Ω : Type*} [MeasurableSpace Ω] (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ν : Fin t) :
    star (unitDoubleMomentumState t ν) ᵥ* sffTransferMatrix t V W μ u v =
      star (unitDoubleMomentumState t ν) := by
  have hadj := sffTransferMatrix_dualUnitary_adj_mulVec_unitDoubleMomentumState
    t hV hW μ u v hu hv hu_u hv_u ν
  ext j
  have hj := congrFun (congrArg star hadj) j
  simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul', mul_comm] using hj

/-! ### 2. Sector Projectors, Assumption 1, and Sec. 4 Structural Stability Theorem -/

/-- Double-momentum sector projector `P_{(ν,ν')} = Y^{(ν)} ⊗ (Y^{(ν')})^*`. -/
noncomputable def sectorProj (t : ℕ) [NeZero t] (ν ν' : Fin t) :
    Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
  doubleMomentumProj t ν ⊗ₖ conjMat (doubleMomentumProj t ν')

lemma sectorProj_def (t : ℕ) [NeZero t] (ν ν' : Fin t) :
    sectorProj t ν ν' = doubleMomentumProj t ν ⊗ₖ conjMat (doubleMomentumProj t ν') := by rfl

lemma sectorProj_isHermitian (t : ℕ) [NeZero t] (ν ν' : Fin t) :
    (sectorProj t ν ν').IsHermitian := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [sectorProj_def, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    conjMat_apply, star_mul']
  rw [← Matrix.conjTranspose_apply (doubleMomentumProj t ν),
    ← Matrix.conjTranspose_apply (doubleMomentumProj t ν'),
    (doubleMomentumProj_isHermitian t ν).eq, (doubleMomentumProj_isHermitian t ν').eq]

lemma sectorProj_mul_sectorProj (t : ℕ) [NeZero t] (ν₁ ν₁' ν₂ ν₂' : Fin t) :
    sectorProj t ν₁ ν₁' * sectorProj t ν₂ ν₂' =
      if ν₁ = ν₂ ∧ ν₁' = ν₂' then sectorProj t ν₁ ν₁' else 0 := by
  rw [sectorProj_def, sectorProj_def, ← Matrix.mul_kronecker_mul, ← conjMat_mul,
    doubleMomentumProj_mul_doubleMomentumProj, doubleMomentumProj_mul_doubleMomentumProj]
  by_cases h1 : ν₁ = ν₂ <;> by_cases h2 : ν₁' = ν₂' <;> simp [h1, h2]

lemma sum_sectorProj (t : ℕ) [NeZero t] :
    (∑ ν : Fin t, ∑ ν' : Fin t, sectorProj t ν ν') = 1 := by
  have hsumL : (∑ ν : Fin t, doubleMomentumProj t ν) = 1 := sum_doubleMomentumProj t
  have hsumR : (∑ ν' : Fin t, conjMat (doubleMomentumProj t ν')) = 1 := by
    ext σ ρ
    have h0 := congr_fun (congr_fun hsumL σ) ρ
    simpa [Matrix.sum_apply, conjMat_apply, Matrix.one_apply, apply_ite star] using
      congrArg star h0
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [sectorProj_def, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.ext_iff]
  calc ∑ ν : Fin t, ∑ ν' : Fin t,
        doubleMomentumProj t ν a₁ b₁ * conjMat (doubleMomentumProj t ν') a₂ b₂
      = (∑ ν : Fin t, doubleMomentumProj t ν a₁ b₁) *
          ∑ ν' : Fin t, conjMat (doubleMomentumProj t ν') a₂ b₂ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (1 : Matrix (Fin (2 * t) → Fin 2) _ ℂ) a₁ b₁ *
          (1 : Matrix (Fin (2 * t) → Fin 2) _ ℂ) a₂ b₂ := by
        rw [← Matrix.sum_apply, hsumL, ← Matrix.sum_apply, hsumR]
    _ = if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0 := by
        by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [Matrix.one_apply, h1, h2]

lemma sffTransferMatrix_dualUnitary_sector_unit (t : ℕ) [NeZero t]
    {Ω : Type*} [MeasurableSpace Ω] {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ν : Fin t) :
    let P := sectorProj t ν ν
    let T₀sec := P * sffTransferMatrix t V W μ u v
    let e₀ := unitDoubleMomentumState t ν
    T₀sec *ᵥ e₀ = e₀ ∧ star e₀ ᵥ* T₀sec = star e₀ := by
  dsimp only
  have hP : sectorProj t ν ν *ᵥ unitDoubleMomentumState t ν = unitDoubleMomentumState t ν := by
    simpa [sectorProj_def] using doubleMomentumSector_mulVec_unitDoubleMomentumState t ν ν ν
  have hR : sffTransferMatrix t V W μ u v *ᵥ unitDoubleMomentumState t ν =
      unitDoubleMomentumState t ν :=
    sffTransferMatrix_dualUnitary_mulVec_unitDoubleMomentumState
      t hV hW μ u v hu hv hu_u hv_u ν
  have hL : star (unitDoubleMomentumState t ν) ᵥ* sffTransferMatrix t V W μ u v =
      star (unitDoubleMomentumState t ν) :=
    star_unitDoubleMomentumState_vecMul_sffTransferMatrix t hV hW μ u v hu hv hu_u hv_u ν
  refine ⟨by rw [← Matrix.mulVec_mulVec, hR, hP], ?_⟩
  have hvec : star (unitDoubleMomentumState t ν) ᵥ* sectorProj t ν ν =
      star (unitDoubleMomentumState t ν) := by
    ext j
    have hj := congrArg star (congrFun hP j)
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul'] at hj
    rw [Matrix.vecMul, dotProduct]
    change (∑ i, star (unitDoubleMomentumState t ν i) * sectorProj t ν ν i j) =
      star (unitDoubleMomentumState t ν j)
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : (sectorProj t ν ν) i j = star ((sectorProj t ν ν) j i) := by
      have hc := congr_fun (congr_fun (sectorProj_isHermitian t ν ν).eq i) j
      simpa [Matrix.conjTranspose_apply] using hc.symm
    rw [hij, mul_comm]
  rw [← Matrix.vecMul_vecMul, hvec, hL]

/-- Convergent dressed perturbative branch `(c, w)` for the leading eigenvalue problem
`(T₀ + x \bar{\mathcal{T}}_\epsilon) |\lambda\rangle = \lambda |\lambda\rangle` evaluated
at `x = \epsilon` (`eq:perturbativeeeq`, `eq:lambdax`, `eq:pertordern`). -/
structure PerturbativeLeadingBranch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T T₀ : Matrix ι ι ℂ) (e₀ : ι → ℂ) (ε : ℝ) where
  /-- Perturbative eigenvalue Taylor coefficients `c n = λ^{(n)}`. -/
  c : ℕ → ℂ
  /-- Perturbative eigenvector Taylor coefficients `w n = |λ^{(n)}⟩`. -/
  w : ℕ → (ι → ℂ)
  hc0 : c 0 = 1
  hw0 : w 0 = e₀
  horth : ∀ n : ℕ, 1 ≤ n → star e₀ ⬝ᵥ w n = 0
  hrec : ∀ n : ℕ, 1 ≤ n →
    (1 - T₀) *ᵥ w n =
      pertBarTransfer T T₀ ε *ᵥ w (n - 1) - ∑ k ∈ Finset.Icc 1 n, c k • w (n - k)
  hsum_c : Summable fun n : ℕ ↦ ‖(ε : ℂ) ^ n * c n‖
  hsum_w : Summable fun n : ℕ ↦ ‖(ε : ℂ) ^ n • w n‖

/-- Assumption 1 (`asmp:asmp1`, lines 940–943; Eq. `eq:K_approx`, lines 858–868):
No leading eigenvalue crossing. Each diagonal sector `(ν, ν)` (`ν : Fin t`) admits a
convergent dressed perturbative continuation `branch ν` of its unit eigenvalue from
`T₀sec ν` to `Tsec ν` at coupling `ε`, and the full transfer matrix `T` admits a Jordan normal
form decomposition whose `t` leading eigenvalue slots match the `t` continued sector branches
while all remaining Jordan eigenvalues lie inside a sub-leading disk of radius `r < 1`. -/
structure NoLeadingEigenvalueCrossing {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (T : Matrix ι ι ℂ) (Tsec T₀sec : Fin t → Matrix ι ι ℂ)
    (e₀ : Fin t → (ι → ℂ)) (ε r : ℝ) where
  hr0 : 0 ≤ r
  hr1 : r < 1
  hunit : ∀ ν : Fin t, IsUnit (1 - compProj (e₀ ν) * T₀sec ν * compProj (e₀ ν))
  /-- Convergent dressed perturbative branch continuing sector `(ν, ν)` from `T₀sec ν` to
  `Tsec ν` at coupling `ε`. -/
  branch : ∀ ν : Fin t, PerturbativeLeadingBranch (Tsec ν) (T₀sec ν) (e₀ ν) ε
  /-- Invertible similarity matrix conjugating the reindexed transfer matrix `T` to Jordan form. -/
  R : (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ)ˣ
  /-- Eigenvalue diagonal entries of the Jordan normal form of `T`. -/
  d : Fin (Fintype.card ι) → ℂ
  /-- Strictly upper-triangular nilpotent part of the Jordan normal form of `T`. -/
  K : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ
  hK : K.IsStrictlyUpperTriangular
  hsim : T.reindex (Fintype.equivFin ι) (Fintype.equivFin ι) =
    R.val * (Matrix.diagonal d + K) * R.inv
  htr : ∀ L : ℕ, (T ^ L).trace = ∑ i : Fin (Fintype.card ι), d i ^ L
  /-- Injection assigning each diagonal double-momentum sector `ν : Fin t` to its leading
  Jordan eigenvalue index. -/
  slot : Fin t ↪ Fin (Fintype.card ι)
  hlead : ∀ ν : Fin t, d (slot ν) = ∑' n : ℕ, (ε : ℂ) ^ n * (branch ν).c n
  hsub : ∀ i ∉ Finset.univ.image slot, ‖d i‖ ≤ r

/-- Exponential proximity of each sector's leading eigenvalue to `1` (`eq:eigenvalueapprox`,
lines 923, 1088–1092): under Assumptions 1 and 2, for `0 ≤ ε ≤ exp (-(α + γ)) / 4`,
every continued sector eigenvalue `λ_{0,(ν,ν)}` satisfies
`|λ_{0,(ν,ν)} - 1| ≤ (e^{-α + β t₀} / 2) e^{-β t}`. -/
theorem leadingEigenvalue_exp_close_to_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (T : Matrix ι ι ℂ) (Tsec T₀sec : Fin t → Matrix ι ι ℂ)
    (e₀ : Fin t → (ι → ℂ)) {α β γ t₀ ε r : ℝ} {t_real : ℝ}
    (hnorm : ∀ ν : Fin t, star (e₀ ν) ⬝ᵥ e₀ ν = 1)
    (hR : ∀ ν : Fin t, T₀sec ν *ᵥ e₀ ν = e₀ ν)
    (hL : ∀ ν : Fin t, star (e₀ ν) ᵥ* T₀sec ν = star (e₀ ν))
    (hε0 : 0 ≤ ε) (hε : ε ≤ Real.exp (-(α + γ)) / 4) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : t₀ ≤ t_real)
    (hasmp1 : NoLeadingEigenvalueCrossing t T Tsec T₀sec e₀ ε r)
    (hasmp2 : ∀ ν : Fin t, PertSymbolDecayBound (pertBarTransfer (Tsec ν) (T₀sec ν) ε)
      (projectedResolvent (T₀sec ν) (e₀ ν)) (e₀ ν) α β γ t₀ t_real)
    (ν : Fin t) :
    hasmp1.d (hasmp1.slot ν) =
        pertEigenvalueSeries (pertBarTransfer (Tsec ν) (T₀sec ν) ε)
          (projectedResolvent (T₀sec ν) (e₀ ν)) (e₀ ν) ε ∧
      ‖hasmp1.d (hasmp1.slot ν) - 1‖ ≤
        (Real.exp (-α + β * t₀) / 2) * Real.exp (-β * t_real) := by
  let Tbar := pertBarTransfer (Tsec ν) (T₀sec ν) ε
  let G := projectedResolvent (T₀sec ν) (e₀ ν)
  let b := hasmp1.branch ν
  have huniq : ∀ n : ℕ, b.c n = pertVal Tbar G (e₀ ν) n ∧ b.w n = pertVec Tbar G (e₀ ν) n :=
    perturbation_coeffs_unique (hnorm ν) (hL ν)
      (projectedResolvent_mul_one_sub (hnorm ν) (hR ν) (hL ν) (hasmp1.hunit ν))
      (projectedResolvent_mulVec_self (hnorm ν)) b.hc0 b.hw0 b.horth b.hrec
  have hsum_val : Summable fun n : ℕ ↦ (ε : ℂ) ^ n * pertVal Tbar G (e₀ ν) n := by
    refine Summable.of_norm ?_
    simpa only [funext fun n ↦ (huniq n).1] using b.hsum_c
  have hlead_eq : hasmp1.d (hasmp1.slot ν) = pertEigenvalueSeries Tbar G (e₀ ν) ε := by
    rw [hasmp1.hlead ν, pertEigenvalueSeries_eq_tsum hsum_val]
    exact tsum_congr fun n ↦ by
      rw [show (hasmp1.branch ν).c n = b.c n from rfl, (huniq n).1]
  exact ⟨hlead_eq, hlead_eq ▸ (pertSeries_exp_decay hε0 le_rfl hε hβ hγ ht (hasmp2 ν)).2⟩

private lemma norm_pow_sub_one_le {z : ℂ} (L : ℕ) :
    ‖z ^ L - 1‖ ≤ (L : ℝ) * ‖z - 1‖ * Real.exp ((L : ℝ) * ‖z - 1‖) := by
  have hz1 : z ^ L - 1 = (z - 1) * ∑ k ∈ Finset.range L, z ^ k := by
    rw [mul_comm]
    simpa only [one_pow, mul_one] using (geom_sum₂_mul z 1 L).symm
  have hnorm_z : ‖z‖ ≤ Real.exp ‖z - 1‖ := by
    have htr : ‖z‖ ≤ 1 + ‖z - 1‖ := by
      simpa [sub_add_cancel] using norm_add_le (1 : ℂ) (z - 1)
    exact htr.trans (by linarith [Real.add_one_le_exp ‖z - 1‖])
  have hsum_le : ‖∑ k ∈ Finset.range L, z ^ k‖ ≤ (L : ℝ) * Real.exp ((L : ℝ) * ‖z - 1‖) := by
    calc ‖∑ k ∈ Finset.range L, z ^ k‖
        ≤ ∑ k ∈ Finset.range L, ‖z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range L, ‖z‖ ^ k := Finset.sum_congr rfl fun k _ ↦ norm_pow z k
      _ ≤ ∑ _k ∈ Finset.range L, Real.exp ((L : ℝ) * ‖z - 1‖) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          calc ‖z‖ ^ k ≤ (Real.exp ‖z - 1‖) ^ k :=
                pow_le_pow_left₀ (norm_nonneg z) hnorm_z k
            _ = Real.exp ((k : ℝ) * ‖z - 1‖) := by
                rw [← Real.exp_nat_mul]
            _ ≤ Real.exp ((L : ℝ) * ‖z - 1‖) := by
                rw [Real.exp_le_exp]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (norm_nonneg _)
      _ = (L : ℝ) * Real.exp ((L : ℝ) * ‖z - 1‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖z ^ L - 1‖ = ‖z - 1‖ * ‖∑ k ∈ Finset.range L, z ^ k‖ := by rw [hz1, norm_mul]
    _ ≤ ‖z - 1‖ * ((L : ℝ) * Real.exp ((L : ℝ) * ‖z - 1‖)) :=
      mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ = (L : ℝ) * ‖z - 1‖ * Real.exp ((L : ℝ) * ‖z - 1‖) := by ring

/-- End-to-end Sec. 4 structural stability theorem (`eq:eigenvalueapprox`, `eq:K_approx`,
`eq:CUEform`): under Assumptions 1 and 2, for `0 ≤ ε ≤ exp (-(α + γ)) / 4` and `t₀ ≤ t`,
`|\mathrm{tr}(T^L) - t| ≤ |\iota| r^L + t L \delta \exp(L \delta)` with
`\delta = (e^{-α + β t₀} / 2) e^{-β t}`. -/
theorem structural_stability_sff_ramp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (T : Matrix ι ι ℂ) (Tsec T₀sec : Fin t → Matrix ι ι ℂ)
    (e₀ : Fin t → (ι → ℂ)) {α β γ t₀ ε r : ℝ} {t_real : ℝ}
    (hnorm : ∀ ν : Fin t, star (e₀ ν) ⬝ᵥ e₀ ν = 1)
    (hR : ∀ ν : Fin t, T₀sec ν *ᵥ e₀ ν = e₀ ν)
    (hL : ∀ ν : Fin t, star (e₀ ν) ᵥ* T₀sec ν = star (e₀ ν))
    (hε0 : 0 ≤ ε) (hε : ε ≤ Real.exp (-(α + γ)) / 4) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : t₀ ≤ t_real)
    (hasmp1 : NoLeadingEigenvalueCrossing t T Tsec T₀sec e₀ ε r)
    (hasmp2 : ∀ ν : Fin t, PertSymbolDecayBound (pertBarTransfer (Tsec ν) (T₀sec ν) ε)
      (projectedResolvent (T₀sec ν) (e₀ ν)) (e₀ ν) α β γ t₀ t_real)
    (L : ℕ) :
    let δ : ℝ := (Real.exp (-α + β * t₀) / 2) * Real.exp (-β * t_real)
    ‖(T ^ L).trace - (t : ℂ)‖ ≤
      (Fintype.card ι : ℝ) * r ^ L + (t : ℝ) * ((L : ℝ) * δ * Real.exp ((L : ℝ) * δ)) := by
  intro δ
  let S : Finset (Fin (Fintype.card ι)) := Finset.univ.image hasmp1.slot
  have hsub_tr : ‖(T ^ L).trace - ∑ i ∈ S, hasmp1.d i ^ L‖ ≤ (Fintype.card ι : ℝ) * r ^ L := by
    rw [hasmp1.htr L]
    exact trace_pow_sub_leading_norm_le hasmp1.d S hasmp1.hr0 hasmp1.hsub L
  have hsumS : ∑ i ∈ S, hasmp1.d i ^ L = ∑ ν : Fin t, hasmp1.d (hasmp1.slot ν) ^ L := by
    rw [Finset.sum_image fun a _ b _ hab ↦ hasmp1.slot.injective hab]
  have hlead_bd : ‖(∑ ν : Fin t, hasmp1.d (hasmp1.slot ν) ^ L) - (t : ℂ)‖ ≤
      (t : ℝ) * ((L : ℝ) * δ * Real.exp ((L : ℝ) * δ)) := by
    rw [show (∑ ν : Fin t, hasmp1.d (hasmp1.slot ν) ^ L) - (t : ℂ) =
        ∑ ν : Fin t, (hasmp1.d (hasmp1.slot ν) ^ L - 1) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]]
    calc ‖∑ ν : Fin t, (hasmp1.d (hasmp1.slot ν) ^ L - 1)‖
        ≤ ∑ ν : Fin t, ‖hasmp1.d (hasmp1.slot ν) ^ L - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _ν : Fin t, (L : ℝ) * δ * Real.exp ((L : ℝ) * δ) := by
          refine Finset.sum_le_sum fun ν _ ↦ ?_
          have hν : ‖hasmp1.d (hasmp1.slot ν) - 1‖ ≤ δ :=
            (leadingEigenvalue_exp_close_to_one t T Tsec T₀sec e₀ hnorm hR hL hε0 hε hβ hγ ht
              hasmp1 hasmp2 ν).2
          have hexp : Real.exp ((L : ℝ) * ‖hasmp1.d (hasmp1.slot ν) - 1‖) ≤
              Real.exp ((L : ℝ) * δ) := by
            rw [Real.exp_le_exp]; exact mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg _)
          calc ‖hasmp1.d (hasmp1.slot ν) ^ L - 1‖
              ≤ (L : ℝ) * ‖hasmp1.d (hasmp1.slot ν) - 1‖ *
                  Real.exp ((L : ℝ) * ‖hasmp1.d (hasmp1.slot ν) - 1‖) :=
                norm_pow_sub_one_le L
            _ ≤ (L : ℝ) * δ * Real.exp ((L : ℝ) * δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg _)) hexp
                  (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      _ = (t : ℝ) * ((L : ℝ) * δ * Real.exp ((L : ℝ) * δ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ‖(T ^ L).trace - (t : ℂ)‖
      = ‖((T ^ L).trace - ∑ i ∈ S, hasmp1.d i ^ L) +
          ((∑ ν : Fin t, hasmp1.d (hasmp1.slot ν) ^ L) - (t : ℂ))‖ := by
        rw [hsumS, sub_add_sub_cancel]
    _ ≤ ‖(T ^ L).trace - ∑ i ∈ S, hasmp1.d i ^ L‖ +
          ‖(∑ ν : Fin t, hasmp1.d (hasmp1.slot ν) ^ L) - (t : ℂ)‖ := norm_add_le _ _
    _ ≤ (Fintype.card ι : ℝ) * r ^ L + (t : ℝ) * ((L : ℝ) * δ * Real.exp ((L : ℝ) * δ)) :=
        add_le_add hsub_tr hlead_bd

/-- Specialization of `structural_stability_sff_ramp` to the Floquet ensemble
`spectralFormFactor t L V W μ uOdd vOdd uEven vEven` (`K(t, L)` vs `K_{CUE}(t, L) = t` for
`t ≤ 2^{2L}`, Eq. `eq:CUEform`). -/
theorem structural_stability_spectralFormFactor_ramp
    {Ω : Type*} [MeasurableSpace Ω] (t L : ℕ) [NeZero t] [NeZero L]
    (V W V₀ W₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hV₀ : IsDualUnitary V₀) (hW₀ : IsDualUnitary W₀)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (uOdd vOdd uEven vEven u v : Ω → Matrix (Fin 2) (Fin 2) ℂ)
    (huO : Measurable uOdd) (hvO : Measurable vOdd)
    (huE : Measurable uEven) (hvE : Measurable vEven)
    (hu : Measurable u) (hv : Measurable v)
    (huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvE_u : ∀ ω, vEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hmap1 : Measure.map (fun ω ↦ (uOdd ω)ᵀ) μ = Measure.map u μ)
    (hmap2 : Measure.map vOdd μ = Measure.map (fun ω ↦ (u ω)ᴴ) μ)
    (hmap3 : Measure.map (fun ω ↦ (uEven ω)ᵀ) μ = Measure.map (fun ω ↦ (v ω)ᴴ) μ)
    (hmap4 : Measure.map vEven μ = Measure.map v μ)
    {α β γ t₀ ε r : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ Real.exp (-(α + γ)) / 4)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : t₀ ≤ (t : ℝ))
    (hasmp1 : NoLeadingEigenvalueCrossing t (sffTransferMatrix t V W μ u v)
      (fun ν ↦ sectorProj t ν ν * sffTransferMatrix t V W μ u v)
      (fun ν ↦ sectorProj t ν ν * sffTransferMatrix t V₀ W₀ μ u v)
      (unitDoubleMomentumState t) ε r)
    (hasmp2 : ∀ ν : Fin t, PertSymbolDecayBound
      (pertBarTransfer (sectorProj t ν ν * sffTransferMatrix t V W μ u v)
        (sectorProj t ν ν * sffTransferMatrix t V₀ W₀ μ u v) ε)
      (projectedResolvent (sectorProj t ν ν * sffTransferMatrix t V₀ W₀ μ u v)
        (unitDoubleMomentumState t ν))
      (unitDoubleMomentumState t ν) α β γ t₀ (t : ℝ)) :
    let δ : ℝ := (Real.exp (-α + β * t₀) / 2) * Real.exp (-β * (t : ℝ))
    |spectralFormFactor t L V W μ uOdd vOdd uEven vEven - (t : ℝ)| ≤
      (4 ^ (2 * t) : ℝ) * r ^ L + (t : ℝ) * ((L : ℝ) * δ * Real.exp ((L : ℝ) * δ)) := by
  intro δ
  have hsff := spectralFormFactor_eq_sffTransferMatrix_trace_pow t L V W μ uOdd vOdd uEven vEven
    u v huO hvO huE hvE hu hv huO_u hvO_u huE_u hvE_u hmap1 hmap2 hmap3 hmap4
  have hunit (ν : Fin t) := sffTransferMatrix_dualUnitary_sector_unit t hV₀ hW₀ μ u v hu hv
    hu_u hv_u ν
  have hbd := structural_stability_sff_ramp t (sffTransferMatrix t V W μ u v)
    (fun ν ↦ sectorProj t ν ν * sffTransferMatrix t V W μ u v)
    (fun ν ↦ sectorProj t ν ν * sffTransferMatrix t V₀ W₀ μ u v)
    (unitDoubleMomentumState t) (star_unitDoubleMomentumState_dotProduct_self t)
    (fun ν ↦ (hunit ν).1) (fun ν ↦ (hunit ν).2) hε0 hε hβ hγ ht hasmp1 hasmp2 L
  have hcard : (Fintype.card ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) : ℝ) =
      4 ^ (2 * t) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    norm_cast
    rw [show 2 ^ (2 * t) * 2 ^ (2 * t) = (2 * 2) ^ (2 * t) by rw [mul_pow]]
  have hre : |spectralFormFactor t L V W μ uOdd vOdd uEven vEven - (t : ℝ)| ≤
      ‖((sffTransferMatrix t V W μ u v) ^ L).trace - (t : ℂ)‖ := by
    rw [hsff, show ((sffTransferMatrix t V W μ u v ^ L).trace).re - (t : ℝ) =
      (((sffTransferMatrix t V W μ u v ^ L).trace - (t : ℂ)).re) by simp]
    exact Complex.abs_re_le_norm _
  exact hre.trans (hcard ▸ hbd)

/-! ### 3. Section 5 Biorthogonal Resolvent Decomposition and Single-Mode Truncation -/

private lemma vecMulVec_mul_vecMulVec {κ : Type*} [Fintype κ] (u₁ v₁ u₂ v₂ : κ → ℂ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma star_dotProduct_eig_zero {κ : Type*} [Fintype κ] {T₀ : Matrix κ κ ℂ}
    {e₀ r : κ → ℂ} {μ : ℂ} (hL : star e₀ ᵥ* T₀ = star e₀) (hr : T₀ *ᵥ r = μ • r)
    (hμ : μ ≠ 1) : star e₀ ⬝ᵥ r = 0 := by
  have h1 : μ * (star e₀ ⬝ᵥ r) = star e₀ ⬝ᵥ r := by
    calc μ * (star e₀ ⬝ᵥ r) = star e₀ ⬝ᵥ (μ • r) := by rw [dotProduct_smul, smul_eq_mul]
      _ = star e₀ ⬝ᵥ (T₀ *ᵥ r) := by rw [hr]
      _ = (star e₀ ᵥ* T₀) ⬝ᵥ r := Matrix.dotProduct_mulVec _ _ _
      _ = star e₀ ⬝ᵥ r := by rw [hL]
  exact (mul_eq_zero.mp (by linear_combination h1 : (μ - 1) * (star e₀ ⬝ᵥ r) = 0)).resolve_left
    (sub_ne_zero.mpr hμ)

private lemma eig_dotProduct_e0_zero {κ : Type*} [Fintype κ] {T₀ : Matrix κ κ ℂ}
    {e₀ l : κ → ℂ} {μ : ℂ} (hR : T₀ *ᵥ e₀ = e₀) (hl : l ᵥ* T₀ = μ • l)
    (hμ : μ ≠ 1) : l ⬝ᵥ e₀ = 0 := by
  have h1 : μ * (l ⬝ᵥ e₀) = l ⬝ᵥ e₀ := by
    calc μ * (l ⬝ᵥ e₀) = (μ • l) ⬝ᵥ e₀ := by rw [smul_dotProduct, smul_eq_mul]
      _ = (l ᵥ* T₀) ⬝ᵥ e₀ := by rw [hl]
      _ = l ⬝ᵥ (T₀ *ᵥ e₀) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = l ⬝ᵥ e₀ := by rw [hR]
  exact (mul_eq_zero.mp (by linear_combination h1 : (μ - 1) * (l ⬝ᵥ e₀) = 0)).resolve_left
    (sub_ne_zero.mpr hμ)

/-- Biorthogonal spectral decomposition of the projected resolvent `\mathcal G` (`eq:spectraldecG`,
line 1174): `\mathcal G = \sum_j (1 - \lambda_j)^{-1} \frac{|\lambda_j,\mathrm{r}\rangle
\langle\lambda_j,\mathrm{l}|}{\langle\lambda_j,\mathrm{l}|\lambda_j,\mathrm{r}\rangle}`,
together with all positive powers `\mathcal G^n`. -/
theorem projectedResolvent_eq_biorthogonal_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : ℕ} (T₀ : Matrix κ κ ℂ) (e₀ : κ → ℂ)
    (r l : Fin m → (κ → ℂ)) (μ : Fin m → ℂ)
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hr_eig : ∀ j, T₀ *ᵥ r j = μ j • r j) (hl_eig : ∀ j, l j ᵥ* T₀ = μ j • l j)
    (hμ_ne : ∀ j, μ j ≠ 1) (hlr_diag : ∀ j, l j ⬝ᵥ r j ≠ 0)
    (hlr_orth : ∀ j k, j ≠ k → l j ⬝ᵥ r k = 0)
    (hcomp : compProj e₀ = ∑ j : Fin m, (l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j)) :
    let P : Fin m → Matrix κ κ ℂ :=
      fun j ↦ (l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j)
    IsUnit (1 - compProj e₀ * T₀ * compProj e₀) ∧
      projectedResolvent T₀ e₀ = ∑ j : Fin m, (1 - μ j)⁻¹ • P j ∧
      ∀ n : ℕ, 1 ≤ n →
        (projectedResolvent T₀ e₀) ^ n = ∑ j : Fin m, ((1 - μ j)⁻¹ ^ n) • P j := by
  intro P
  have hcompP : compProj e₀ = ∑ j : Fin m, P j := hcomp
  have hPP : ∀ j k, P j * P k = if j = k then P j else 0 := fun j k ↦ by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec, smul_smul]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      rw [inv_mul_cancel_right₀ (hlr_diag j)]
    · simp only [hjk, ↓reduceIte, hlr_orth j k hjk, mul_zero, zero_smul]
  have hEP : ∀ j, eigenProj e₀ * P j = 0 := fun j ↦ by
    dsimp [P]; rw [eigenProj_def, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
      star_dotProduct_eig_zero hL (hr_eig j) (hμ_ne j), zero_smul, smul_zero]
  have hPE : ∀ j, P j * eigenProj e₀ = 0 := fun j ↦ by
    dsimp [P]; rw [eigenProj_def, Matrix.smul_mul, vecMulVec_mul_vecMulVec,
      eig_dotProduct_e0_zero hR (hl_eig j) (hμ_ne j), zero_smul, smul_zero]
  have hEE : eigenProj e₀ * eigenProj e₀ = eigenProj e₀ := by
    rw [eigenProj_def, vecMulVec_mul_vecMulVec, hnorm, one_smul]
  have hPT : ∀ j, P j * T₀ = μ j • P j := fun j ↦ by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.vecMulVec_mul, hl_eig j, smul_comm]
    congr 1; ext a b; simp [Matrix.vecMulVec_apply]; ring
  have hQP : ∀ j, compProj e₀ * P j = P j := fun j ↦ by
    rw [hcompP, Matrix.sum_mul]
    simp [hPP]
  have hPQ : ∀ j, P j * compProj e₀ = P j := fun j ↦ by
    rw [hcompP, Matrix.mul_sum]
    simp [hPP]
  have hQTQ : compProj e₀ * T₀ * compProj e₀ = ∑ j : Fin m, μ j • P j := by
    rw [hcompP, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hPT j, Matrix.smul_mul, ← hcompP, hPQ j]
  have hA_eq : 1 - compProj e₀ * T₀ * compProj e₀ =
      eigenProj e₀ + ∑ j : Fin m, (1 - μ j) • P j := by
    have h1 : (1 : Matrix κ κ ℂ) = eigenProj e₀ + ∑ j : Fin m, P j := by
      rw [← hcompP, compProj_def, add_sub_cancel]
    calc 1 - compProj e₀ * T₀ * compProj e₀
        = (eigenProj e₀ + ∑ j : Fin m, P j) - ∑ j : Fin m, μ j • P j := by rw [← h1, hQTQ]
      _ = eigenProj e₀ + ∑ j : Fin m, (P j - μ j • P j) := by
          rw [add_sub_assoc, Finset.sum_sub_distrib]
      _ = eigenProj e₀ + ∑ j : Fin m, (1 - μ j) • P j := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sub_smul, one_smul]
  let B : Matrix κ κ ℂ := eigenProj e₀ + ∑ j : Fin m, (1 - μ j)⁻¹ • P j
  have hAB : (1 - compProj e₀ * T₀ * compProj e₀) * B = 1 := by
    rw [hA_eq]; dsimp [B]
    have h12 : eigenProj e₀ * ∑ j : Fin m, (1 - μ j)⁻¹ • P j = 0 := by
      rw [Matrix.mul_sum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.mul_smul, hEP j,
        smul_zero]
    have h21 : (∑ j : Fin m, (1 - μ j) • P j) * eigenProj e₀ = 0 := by
      rw [Matrix.sum_mul]; exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.smul_mul, hPE j,
        smul_zero]
    have h22 : (∑ j : Fin m, (1 - μ j) • P j) * ∑ k : Fin m, (1 - μ k)⁻¹ • P k =
        ∑ j : Fin m, P j := by
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hPP]
      simp [sub_ne_zero.mpr (hμ_ne j).symm]
    rw [add_mul, mul_add, mul_add, hEE, h12, h21, h22, add_zero, zero_add, ← hcompP, compProj_def,
      add_sub_cancel]
  have hBA : B * (1 - compProj e₀ * T₀ * compProj e₀) = 1 := by
    rw [hA_eq]; dsimp [B]
    have h12 : eigenProj e₀ * ∑ j : Fin m, (1 - μ j) • P j = 0 := by
      rw [Matrix.mul_sum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.mul_smul, hEP j,
        smul_zero]
    have h21 : (∑ j : Fin m, (1 - μ j)⁻¹ • P j) * eigenProj e₀ = 0 := by
      rw [Matrix.sum_mul]; exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.smul_mul, hPE j,
        smul_zero]
    have h22 : (∑ j : Fin m, (1 - μ j)⁻¹ • P j) * ∑ k : Fin m, (1 - μ k) • P k =
        ∑ j : Fin m, P j := by
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hPP]
      simp [sub_ne_zero.mpr (hμ_ne j).symm]
    rw [add_mul, mul_add, mul_add, hEE, h12, h21, h22, add_zero, zero_add, ← hcompP, compProj_def,
      add_sub_cancel]
  have hinv : (1 - compProj e₀ * T₀ * compProj e₀)⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hG : projectedResolvent T₀ e₀ = ∑ j : Fin m, (1 - μ j)⁻¹ • P j := by
    rw [projectedResolvent_def, hinv]; dsimp [B]
    rw [Matrix.mul_add, Matrix.add_mul]
    have hQE : compProj e₀ * eigenProj e₀ = 0 := by
      rw [hcompP, Matrix.sum_mul]; exact Finset.sum_eq_zero fun j _ ↦ hPE j
    rw [hQE, Matrix.zero_mul, zero_add, Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, hQP]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, hPQ]
  refine ⟨⟨⟨1 - compProj e₀ * T₀ * compProj e₀, B, hAB, hBA⟩, rfl⟩, hG, fun n hn ↦ ?_⟩
  rw [hG]
  have hpow : ∀ d : ℕ, (∑ j : Fin m, (1 - μ j)⁻¹ • P j) ^ (d + 1) =
      ∑ j : Fin m, ((1 - μ j)⁻¹ ^ (d + 1)) • P j := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_sum]
      simp_rw [Matrix.smul_mul, Matrix.mul_smul, hPP]
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul]
      rw [← pow_succ]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hpow d

/-- Extension of `eq:spectraldecG` allowing non-trivial Jordan blocks strictly at eigenvalue `0`
(Sec. 5, lines 1171–1175 and Footnote 4): if `Q = P₀ + \sum_j P_j` where `T₀ P₀ = P₀ T₀ = N₀` is
nilpotent (`N₀^p = 0`), then `\mathcal G = \sum_{k=0}^{p-1} N₀^k P₀ + \sum_j (1-\lambda_j)^{-1}
P_j`, where `(P₀ - N₀)⁻¹|_{im P₀}` remains bounded independent of `1 - \lambda_1`. -/
theorem projectedResolvent_eq_biorthogonal_sum_with_nilpotent
    {κ : Type*} [Fintype κ] [DecidableEq κ] {m p : ℕ} (hp : 1 ≤ p)
    (T₀ P₀ N₀ : Matrix κ κ ℂ) (e₀ : κ → ℂ)
    (r l : Fin m → (κ → ℂ)) (μ : Fin m → ℂ)
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hr_eig : ∀ j, T₀ *ᵥ r j = μ j • r j) (hl_eig : ∀ j, l j ᵥ* T₀ = μ j • l j)
    (hμ_ne : ∀ j, μ j ≠ 1) (hlr_diag : ∀ j, l j ⬝ᵥ r j ≠ 0)
    (hlr_orth : ∀ j k, j ≠ k → l j ⬝ᵥ r k = 0)
    (hP₀_sq : P₀ * P₀ = P₀) (hN₀_nil : N₀ ^ p = 0)
    (hT₀_P₀ : T₀ * P₀ = N₀) (hP₀_T₀ : P₀ * T₀ = N₀)
    (hP₀_E : P₀ * eigenProj e₀ = 0) (hE_P₀ : eigenProj e₀ * P₀ = 0)
    (hP₀_P : ∀ j, P₀ * ((l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j)) = 0)
    (hP_P₀ : ∀ j, ((l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j)) * P₀ = 0)
    (hcomp : compProj e₀ = P₀ + ∑ j : Fin m, (l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j)) :
    let P : Fin m → Matrix κ κ ℂ :=
      fun j ↦ (l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j)
    let R₀ : Matrix κ κ ℂ := P₀ + ∑ k ∈ Finset.Ico 1 p, N₀ ^ k
    IsUnit (1 - compProj e₀ * T₀ * compProj e₀) ∧
      projectedResolvent T₀ e₀ = R₀ + ∑ j : Fin m, (1 - μ j)⁻¹ • P j := by
  intro P R₀
  have hP₀_N₀ : P₀ * N₀ = N₀ := by
    conv_lhs => rw [← hP₀_T₀]
    rw [← Matrix.mul_assoc, hP₀_sq, hP₀_T₀]
  have hN₀_P₀ : N₀ * P₀ = N₀ := by
    conv_lhs => rw [← hT₀_P₀]
    rw [Matrix.mul_assoc, hP₀_sq, hT₀_P₀]
  have hcompP : compProj e₀ = P₀ + ∑ j : Fin m, P j := hcomp
  have hPP : ∀ j k, P j * P k = if j = k then P j else 0 := fun j k ↦ by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec, smul_smul]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]; rw [inv_mul_cancel_right₀ (hlr_diag j)]
    · simp only [hjk, ↓reduceIte, hlr_orth j k hjk, mul_zero, zero_smul]
  have hEP : ∀ j, eigenProj e₀ * P j = 0 := fun j ↦ by
    dsimp [P]; rw [eigenProj_def, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
      star_dotProduct_eig_zero hL (hr_eig j) (hμ_ne j), zero_smul, smul_zero]
  have hPE : ∀ j, P j * eigenProj e₀ = 0 := fun j ↦ by
    dsimp [P]; rw [eigenProj_def, Matrix.smul_mul, vecMulVec_mul_vecMulVec,
      eig_dotProduct_e0_zero hR (hl_eig j) (hμ_ne j), zero_smul, smul_zero]
  have hEE : eigenProj e₀ * eigenProj e₀ = eigenProj e₀ := by
    rw [eigenProj_def, vecMulVec_mul_vecMulVec, hnorm, one_smul]
  have hPT : ∀ j, P j * T₀ = μ j • P j := fun j ↦ by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.vecMulVec_mul, hl_eig j, smul_comm]
    congr 1; ext a b; simp [Matrix.vecMulVec_apply]; ring
  have hQP₀ : compProj e₀ * P₀ = P₀ := by
    rw [hcompP, Matrix.add_mul, hP₀_sq, Matrix.sum_mul, Finset.sum_eq_zero fun j _ ↦ hP_P₀ j,
      add_zero]
  have hP₀Q : P₀ * compProj e₀ = P₀ := by
    rw [hcompP, Matrix.mul_add, hP₀_sq, Matrix.mul_sum, Finset.sum_eq_zero fun j _ ↦ hP₀_P j,
      add_zero]
  have hQP : ∀ j, compProj e₀ * P j = P j := fun j ↦ by
    rw [hcompP, Matrix.add_mul, hP₀_P j, zero_add, Matrix.sum_mul]; simp [hPP]
  have hPQ : ∀ j, P j * compProj e₀ = P j := fun j ↦ by
    rw [hcompP, Matrix.mul_add, hP_P₀ j, zero_add, Matrix.mul_sum]; simp [hPP]
  have hQTQ : compProj e₀ * T₀ * compProj e₀ = N₀ + ∑ j : Fin m, μ j • P j := by
    have hleft : compProj e₀ * T₀ = N₀ + ∑ j : Fin m, μ j • P j := by
      rw [hcompP, Matrix.add_mul, hP₀_T₀, Matrix.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ hPT j
    have hN₀Q : N₀ * compProj e₀ = N₀ := by
      rw [← hN₀_P₀, Matrix.mul_assoc, hP₀Q]
    rw [hleft, Matrix.add_mul, hN₀Q, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, hPQ j]
  have hN_pow_P₀ : ∀ k ≥ 1, N₀ ^ k * P₀ = N₀ ^ k := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ, Matrix.mul_assoc, hN₀_P₀]
  have hP₀_N_pow : ∀ k ≥ 1, P₀ * N₀ ^ k = N₀ ^ k := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ', ← Matrix.mul_assoc, hP₀_N₀]
  have hshift : ∑ k ∈ Finset.Ico 1 p, N₀ ^ (k + 1) = ∑ k ∈ Finset.Ico 2 (p + 1), N₀ ^ k := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_Ico] at hk ⊢; omega, by
        rw [Finset.mem_Ico] at hk; omega⟩) fun _ _ ↦ rfl
  have htel : (∑ k ∈ Finset.Ico 1 p, N₀ ^ k) - ∑ k ∈ Finset.Ico 2 (p + 1), N₀ ^ k = N₀ := by
    by_cases hp1 : p = 1
    · subst hp1; have hN0 : N₀ = 0 := by simpa using hN₀_nil
      simp [hN0]
    · have hp2 : 2 ≤ p := by omega
      have hI1 : Finset.Ico 1 p = insert 1 (Finset.Ico 2 p) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hI2 : Finset.Ico 2 (p + 1) = insert p (Finset.Ico 2 p) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hI1, hI2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hN₀_nil, zero_add,
        pow_one]
      abel
  have hR₀_invL : (P₀ - N₀) * R₀ = P₀ := by
    dsimp [R₀]
    rw [sub_mul, mul_add, hP₀_sq, mul_add, hN₀_P₀, Matrix.mul_sum, Matrix.mul_sum]
    have h1 : (∑ k ∈ Finset.Ico 1 p, P₀ * N₀ ^ k) = ∑ k ∈ Finset.Ico 1 p, N₀ ^ k :=
      Finset.sum_congr rfl fun k hk ↦ hP₀_N_pow k (Finset.mem_Ico.mp hk).1
    have h2 : (∑ k ∈ Finset.Ico 1 p, N₀ * N₀ ^ k) = ∑ k ∈ Finset.Ico 1 p, N₀ ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (pow_succ' N₀ k).symm
    rw [h1, h2, hshift]
    calc (P₀ + ∑ k ∈ Finset.Ico 1 p, N₀ ^ k) - (N₀ + ∑ k ∈ Finset.Ico 2 (p + 1), N₀ ^ k)
        = P₀ + ((∑ k ∈ Finset.Ico 1 p, N₀ ^ k) - ∑ k ∈ Finset.Ico 2 (p + 1), N₀ ^ k) - N₀ := by
          abel
      _ = P₀ := by rw [htel]; abel
  have hR₀_invR : R₀ * (P₀ - N₀) = P₀ := by
    dsimp [R₀]
    rw [mul_sub, add_mul, hP₀_sq, add_mul, hP₀_N₀, Matrix.sum_mul, Matrix.sum_mul]
    have h1 : (∑ k ∈ Finset.Ico 1 p, N₀ ^ k * P₀) = ∑ k ∈ Finset.Ico 1 p, N₀ ^ k :=
      Finset.sum_congr rfl fun k hk ↦ hN_pow_P₀ k (Finset.mem_Ico.mp hk).1
    have h2 : (∑ k ∈ Finset.Ico 1 p, N₀ ^ k * N₀) = ∑ k ∈ Finset.Ico 1 p, N₀ ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (pow_succ N₀ k).symm
    rw [h1, h2, hshift]
    calc (P₀ + ∑ k ∈ Finset.Ico 1 p, N₀ ^ k) - (N₀ + ∑ k ∈ Finset.Ico 2 (p + 1), N₀ ^ k)
        = P₀ + ((∑ k ∈ Finset.Ico 1 p, N₀ ^ k) - ∑ k ∈ Finset.Ico 2 (p + 1), N₀ ^ k) - N₀ := by
          abel
      _ = P₀ := by rw [htel]; abel
  have hA_eq : 1 - compProj e₀ * T₀ * compProj e₀ =
      eigenProj e₀ + (P₀ - N₀) + ∑ j : Fin m, (1 - μ j) • P j := by
    have h1 : (1 : Matrix κ κ ℂ) = eigenProj e₀ + P₀ + ∑ j : Fin m, P j := by
      rw [add_assoc (eigenProj e₀), ← hcompP, compProj_def, add_sub_cancel]
    calc 1 - compProj e₀ * T₀ * compProj e₀
        = (eigenProj e₀ + P₀ + ∑ j : Fin m, P j) - (N₀ + ∑ j : Fin m, μ j • P j) := by
          rw [← h1, hQTQ]
      _ = eigenProj e₀ + (P₀ - N₀) + ∑ j : Fin m, (P j - μ j • P j) := by
          rw [Finset.sum_sub_distrib]; abel
      _ = eigenProj e₀ + (P₀ - N₀) + ∑ j : Fin m, (1 - μ j) • P j := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sub_smul, one_smul]
  have hN_E : N₀ * eigenProj e₀ = 0 := by rw [← hN₀_P₀, Matrix.mul_assoc, hP₀_E, Matrix.mul_zero]
  have hE_N : eigenProj e₀ * N₀ = 0 := by rw [← hP₀_N₀, ← Matrix.mul_assoc, hE_P₀, Matrix.zero_mul]
  have hN_P : ∀ j, N₀ * P j = 0 := fun j ↦ by rw [← hN₀_P₀, Matrix.mul_assoc, hP₀_P j,
    Matrix.mul_zero]
  have hP_N : ∀ j, P j * N₀ = 0 := fun j ↦ by rw [← hP₀_N₀, ← Matrix.mul_assoc, hP_P₀ j,
    Matrix.zero_mul]
  have hR₀_E : R₀ * eigenProj e₀ = 0 := by
    dsimp [R₀]; rw [add_mul, hP₀_E, zero_add, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hk).1
      rw [pow_succ, Matrix.mul_assoc, hN_E, Matrix.mul_zero]
  have hE_R₀ : eigenProj e₀ * R₀ = 0 := by
    dsimp [R₀]; rw [mul_add, hE_P₀, zero_add, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hk).1
      rw [pow_succ', ← Matrix.mul_assoc, hE_N, Matrix.zero_mul]
  have hR₀_P : ∀ j, R₀ * P j = 0 := fun j ↦ by
    dsimp [R₀]; rw [add_mul, hP₀_P j, zero_add, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hk).1
      rw [pow_succ, Matrix.mul_assoc, hN_P j, Matrix.mul_zero]
  have hP_R₀ : ∀ j, P j * R₀ = 0 := fun j ↦ by
    dsimp [R₀]; rw [mul_add, hP_P₀ j, zero_add, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hk).1
      rw [pow_succ', ← Matrix.mul_assoc, hP_N j, Matrix.zero_mul]
  let B : Matrix κ κ ℂ := eigenProj e₀ + R₀ + ∑ j : Fin m, (1 - μ j)⁻¹ • P j
  have hAB : (1 - compProj e₀ * T₀ * compProj e₀) * B = 1 := by
    rw [hA_eq]; dsimp [B]
    have h1 : (eigenProj e₀ + (P₀ - N₀)) * (eigenProj e₀ + R₀) = eigenProj e₀ + P₀ := by
      rw [add_mul, mul_add (eigenProj e₀) (eigenProj e₀) R₀, hEE, hE_R₀, add_zero,
        mul_add (P₀ - N₀) (eigenProj e₀) R₀, sub_mul, hP₀_E, hN_E, sub_self, zero_add, hR₀_invL]
    have h2 : (eigenProj e₀ + (P₀ - N₀)) * ∑ j : Fin m, (1 - μ j)⁻¹ • P j = 0 := by
      rw [Matrix.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : (eigenProj e₀ + (P₀ - N₀)) * P j = 0 := by
        rw [add_mul, sub_mul, hEP j, hP₀_P j, hN_P j, sub_self, add_zero]
      rw [Matrix.mul_smul _ _ (P j), hj, smul_zero]
    have h3 : (∑ j : Fin m, (1 - μ j) • P j) * (eigenProj e₀ + R₀) = 0 := by
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : P j * (eigenProj e₀ + R₀) = 0 := by
        rw [mul_add, hPE j, hP_R₀ j, add_zero]
      rw [Matrix.smul_mul _ (P j), hj, smul_zero]
    have h4 : (∑ j : Fin m, (1 - μ j) • P j) * ∑ k : Fin m, (1 - μ k)⁻¹ • P k =
        ∑ j : Fin m, P j := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hPP]
      simp [sub_ne_zero.mpr (hμ_ne j).symm]
    rw [add_mul, mul_add _ (eigenProj e₀ + R₀), mul_add _ (eigenProj e₀ + R₀), h1, h2, h3, h4]
    rw [add_zero, zero_add, add_assoc, ← hcompP, compProj_def, add_sub_cancel]
  have hBA : B * (1 - compProj e₀ * T₀ * compProj e₀) = 1 := by
    rw [hA_eq]; dsimp [B]
    have h1 : (eigenProj e₀ + R₀) * (eigenProj e₀ + (P₀ - N₀)) = eigenProj e₀ + P₀ := by
      rw [add_mul, mul_add (eigenProj e₀) (eigenProj e₀) (P₀ - N₀), hEE, mul_sub, hE_P₀, hE_N,
        sub_self, add_zero, mul_add R₀ (eigenProj e₀) (P₀ - N₀), hR₀_E, zero_add, hR₀_invR]
    have h2 : (eigenProj e₀ + R₀) * ∑ j : Fin m, (1 - μ j) • P j = 0 := by
      rw [Matrix.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : (eigenProj e₀ + R₀) * P j = 0 := by
        rw [add_mul, hEP j, hR₀_P j, add_zero]
      rw [Matrix.mul_smul _ _ (P j), hj, smul_zero]
    have h3 : (∑ j : Fin m, (1 - μ j)⁻¹ • P j) * (eigenProj e₀ + (P₀ - N₀)) = 0 := by
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : P j * (eigenProj e₀ + (P₀ - N₀)) = 0 := by
        rw [mul_add, mul_sub, hPE j, hP_P₀ j, hP_N j, sub_self, add_zero]
      rw [Matrix.smul_mul _ (P j), hj, smul_zero]
    have h4 : (∑ j : Fin m, (1 - μ j)⁻¹ • P j) * ∑ k : Fin m, (1 - μ k) • P k =
        ∑ j : Fin m, P j := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hPP]
      simp [sub_ne_zero.mpr (hμ_ne j).symm]
    rw [add_mul, mul_add _ (eigenProj e₀ + (P₀ - N₀)), mul_add _ (eigenProj e₀ + (P₀ - N₀)),
      h1, h2, h3, h4, add_zero, zero_add, add_assoc, ← hcompP, compProj_def, add_sub_cancel]
  have hinv : (1 - compProj e₀ * T₀ * compProj e₀)⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hQR₀ : compProj e₀ * R₀ = R₀ := by
    dsimp [R₀]; rw [mul_add, hQP₀, Matrix.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← hP₀_N_pow k (Finset.mem_Ico.mp hk).1, ← Matrix.mul_assoc, hQP₀]
  have hR₀Q : R₀ * compProj e₀ = R₀ := by
    dsimp [R₀]; rw [add_mul, hP₀Q, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← hN_pow_P₀ k (Finset.mem_Ico.mp hk).1, Matrix.mul_assoc, hP₀Q]
  have hQE : compProj e₀ * eigenProj e₀ = 0 := by
    rw [hcompP, Matrix.add_mul, hP₀_E, zero_add, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun j _ ↦ hPE j
  refine ⟨⟨⟨1 - compProj e₀ * T₀ * compProj e₀, B, hAB, hBA⟩, rfl⟩, ?_⟩
  rw [projectedResolvent_def, hinv]; dsimp [B]
  rw [Matrix.mul_add, Matrix.mul_add, hQE, Matrix.add_mul, Matrix.add_mul, Matrix.zero_mul,
    zero_add, hQR₀, hR₀Q, Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, hQP]
  rw [Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, hPQ]

/-- Biorthogonal expansion of the single-mode perturbation symbol `[n]` (Eq. `eq:peaked` and
Eq. `eq:approxncoeff`, lines 1124, 1185). -/
theorem pertSymbol_single_eq_biorthogonal_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : ℕ} (T₀ Tbar : Matrix κ κ ℂ) (e₀ : κ → ℂ)
    (r l : Fin m → (κ → ℂ)) (μ : Fin m → ℂ)
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hr_eig : ∀ j, T₀ *ᵥ r j = μ j • r j) (hl_eig : ∀ j, l j ᵥ* T₀ = μ j • l j)
    (hμ_ne : ∀ j, μ j ≠ 1) (hlr_diag : ∀ j, l j ⬝ᵥ r j ≠ 0)
    (hlr_orth : ∀ j k, j ≠ k → l j ⬝ᵥ r k = 0)
    (hcomp : compProj e₀ = ∑ j : Fin m, (l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j))
    {n : ℕ} (hn : 1 ≤ n) :
    pertSymbol Tbar (projectedResolvent T₀ e₀) e₀ [n] =
      ∑ j : Fin m, ((1 - μ j)⁻¹ ^ n) * (l j ⬝ᵥ r j)⁻¹ *
        (star e₀ ⬝ᵥ (Tbar *ᵥ r j)) * (l j ⬝ᵥ (Tbar *ᵥ e₀)) := by
  have hGpow := (projectedResolvent_eq_biorthogonal_sum T₀ e₀ r l μ hnorm hR hL hr_eig hl_eig
    hμ_ne hlr_diag hlr_orth hcomp).2.2 n hn
  rw [pertSymbol_def, symbolVec_cons, symbolVec_nil, hGpow, Matrix.sum_mulVec, Matrix.mulVec_sum,
    dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_smul, dotProduct_smul, Matrix.vecMulVec_mulVec]
  simp only [smul_eq_mul, op_smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul]
  ring

/-- Quantitative truncation error for `[n]` (`eq:approxG`, `eq:approxncoeff`, lines 1177–1187):
if `1 - λ₁` (`j₀`) is strictly smaller in magnitude than `δ₂ ≤ |1 - λ_j|` for all `j ≠ j₀`,
then the sub-leading contribution to `[n]` decays like `δ₂^{-n}`. -/
theorem pertSymbol_single_truncation_err {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : ℕ} (T₀ Tbar : Matrix κ κ ℂ) (e₀ : κ → ℂ)
    (r l : Fin m → (κ → ℂ)) (μ : Fin m → ℂ)
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hr_eig : ∀ j, T₀ *ᵥ r j = μ j • r j) (hl_eig : ∀ j, l j ᵥ* T₀ = μ j • l j)
    (hμ_ne : ∀ j, μ j ≠ 1) (hlr_diag : ∀ j, l j ⬝ᵥ r j ≠ 0)
    (hlr_orth : ∀ j k, j ≠ k → l j ⬝ᵥ r k = 0)
    (hcomp : compProj e₀ = ∑ j : Fin m, (l j ⬝ᵥ r j)⁻¹ • Matrix.vecMulVec (r j) (l j))
    (j₀ : Fin m) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hgap : ∀ j, j ≠ j₀ → δ₂ ≤ ‖1 - μ j‖)
    {n : ℕ} (hn : 1 ≤ n) :
    let w : Fin m → ℂ :=
      fun j ↦ (l j ⬝ᵥ r j)⁻¹ * (star e₀ ⬝ᵥ (Tbar *ᵥ r j)) * (l j ⬝ᵥ (Tbar *ᵥ e₀))
    ‖pertSymbol Tbar (projectedResolvent T₀ e₀) e₀ [n] - ((1 - μ j₀)⁻¹ ^ n) * w j₀‖ ≤
      (∑ j ∈ Finset.univ.erase j₀, ‖w j‖) * (δ₂⁻¹) ^ n := by
  intro w
  rw [pertSymbol_single_eq_biorthogonal_sum T₀ Tbar e₀ r l μ hnorm hR hL hr_eig hl_eig
    hμ_ne hlr_diag hlr_orth hcomp hn]
  have hsum_eq :
      (∑ j : Fin m, ((1 - μ j)⁻¹ ^ n) * (l j ⬝ᵥ r j)⁻¹ *
          (star e₀ ⬝ᵥ (Tbar *ᵥ r j)) * (l j ⬝ᵥ (Tbar *ᵥ e₀))) =
        ∑ j : Fin m, ((1 - μ j)⁻¹ ^ n) * w j :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
  rw [hsum_eq]
  have hdiff :
      (∑ j : Fin m, ((1 - μ j)⁻¹ ^ n) * w j) - ((1 - μ j₀)⁻¹ ^ n) * w j₀ =
        ∑ j ∈ Finset.univ.erase j₀, ((1 - μ j)⁻¹ ^ n) * w j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ((1 - μ j)⁻¹ ^ n) * w j)
      (Finset.mem_univ j₀)]
    ring
  rw [hdiff, Finset.sum_mul]
  calc ‖∑ j ∈ Finset.univ.erase j₀, ((1 - μ j)⁻¹ ^ n) * w j‖
      ≤ ∑ j ∈ Finset.univ.erase j₀, ‖((1 - μ j)⁻¹ ^ n) * w j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase j₀, ‖w j‖ * (δ₂⁻¹) ^ n := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        rw [norm_mul, norm_pow, norm_inv, mul_comm]
        gcongr
        exact hgap j hne

/-! ### 4. Section 5 Space-Time Folded Decay Synthesis and Localization Breakdown -/

/-- Combined Sec. 5 space-time folded decay reduction (`eq:appn2`, `eq:expansionterm`, `eq:TtoB`,
`eq:Bt`, `eq:Btaut`) for the full disorder-averaged transfer matrix `sffTransferMatrix t V W μ u v`:
expresses `\langle 1_{(0,0)} | \bar{T}_\epsilon T_0^\ell Q \bar{T}_\epsilon | 1_{(0,0)} \rangle`
in terms of the disorder expectations over `μ^{\otimes 4(\ell+2)}` and `μ^{\otimes 4}` of the
folded transfer traces `\mathcal{B}_{\ell+2,\tau}` and `\mathcal{B}_{1,\tau}`, together with the
corrected `O(t 2^{-t})` shift-overlap denominator bound (`sum_gcd_shift_trace_le`). -/
theorem perturbation_resolvent_shift_decay {Ω : Type*} [MeasurableSpace Ω] (t ℓ : ℕ) [NeZero t]
    (V₀ W₀ V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hV₀ : IsDualUnitary V₀) (hW₀ : IsDualUnitary W₀)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ε : ℂ} (hε : ε ≠ 0) :
    let T := sffTransferMatrix t V W μ u v
    let T₀ := sffTransferMatrix t V₀ W₀ μ u v
    let e₀ := unitDoubleMomentumState t 0
    let Q := compProj e₀
    let Tbar := pertBarTransfer T T₀ ε
    let μ4 := μ.prod (μ.prod (μ.prod μ))
    let Vchain : Fin (ℓ + 2) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun c ↦ if c.1 = 0 ∨ c.1 = ℓ + 1 then V else V₀
    let Wchain : Fin (ℓ + 2) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun c ↦ if c.1 = 0 ∨ c.1 = ℓ + 1 then W else W₀
    let Vcfg (cfg : Fin (ℓ + 2) → Ω × Ω × Ω × Ω) (c : Fin (ℓ + 2)) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Vchain c * ((u (cfg c).1)ᵀ ⊗ₖ (u (cfg c).2.1)ᴴ)
    let Wcfg (cfg : Fin (ℓ + 2) → Ω × Ω × Ω × Ω) (c : Fin (ℓ + 2)) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Wchain c * (conjMat (v (cfg c).2.2.1) ⊗ₖ v (cfg c).2.2.2)
    let Vω (ω : Ω × Ω × Ω × Ω) : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ V * ((u ω.1)ᵀ ⊗ₖ (u ω.2.1)ᴴ)
    let Wω (ω : Ω × Ω × Ω × Ω) : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ W * (conjMat (v ω.2.2.1) ⊗ₖ v ω.2.2.2)
    let Bsum (n : ℕ) (hn : 0 < n) (Vs Ws : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
        ℂ :=
      (foldedTransferBZero n hn Vs Ws ^ t).trace +
        ∑ k : Fin (t - 1),
          (foldedTransferBTau n (k.1 + 1) hn (Nat.succ_pos k.1) Vs Ws ^ t).trace
    let D_rem : ℝ := (2 : ℝ) ^ (-(2 * t : ℤ)) *
      ∑ k : Fin (t - 1), (2 : ℝ) ^ (2 * Nat.gcd t (k.1 + 1))
    0 ≤ D_rem ∧ D_rem ≤ ((t - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) ∧
      star e₀ ⬝ᵥ ((Tbar * T₀ ^ ℓ * Q * Tbar) *ᵥ e₀) =
        (ε ^ 2)⁻¹ *
          (((∫ cfg : Fin (ℓ + 2) → Ω × Ω × Ω × Ω,
              Bsum (ℓ + 2) (by omega) (Vcfg cfg) (Wcfg cfg) ∂(Measure.pi fun _ ↦ μ4)) /
              (1 + (D_rem : ℂ))) -
            ((∫ ω : Ω × Ω × Ω × Ω, Bsum 1 (by omega) (Vω ω) (Wω ω) ∂μ4) /
              (1 + (D_rem : ℂ))) ^ 2) := by
  intro T T₀ e₀ Q Tbar μ4 Vchain Wchain Vcfg Wcfg Vω Wω Bsum D_rem
  have htpos : 0 < t := NeZero.pos t
  have hT₀R : T₀ *ᵥ e₀ = e₀ :=
    sffTransferMatrix_dualUnitary_mulVec_unitDoubleMomentumState t hV₀ hW₀ μ u v hu hv hu_u hv_u 0
  have hT₀adj : T₀ᴴ *ᵥ e₀ = e₀ :=
    sffTransferMatrix_dualUnitary_adj_mulVec_unitDoubleMomentumState
      t hV₀ hW₀ μ u v hu hv hu_u hv_u 0
  have hD_nonneg : 0 ≤ D_rem :=
    mul_nonneg (zpow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by norm_num) _)
  have hgcd_fin :
      (∑ k : Fin (t - 1), (2 : ℝ) ^ (2 * Nat.gcd t (k.1 + 1))) =
        ∑ τ ∈ Finset.Ico 1 t, (2 : ℝ) ^ (2 * Nat.gcd t τ) := by
    refine Finset.sum_bij (fun k _ ↦ k.1 + 1)
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun τ hτ ↦ ?_) fun _ _ ↦ rfl
    rw [Finset.mem_Ico] at hτ
    exact ⟨⟨τ - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  have hD_le : D_rem ≤ ((t - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
    dsimp [D_rem]
    rw [hgcd_fin]
    have hbd := sum_gcd_shift_trace_le t htpos
    calc (2 : ℝ) ^ (-(2 * t : ℤ)) * ∑ τ ∈ Finset.Ico 1 t, (2 : ℝ) ^ (2 * Nat.gcd t τ)
        ≤ (2 : ℝ) ^ (-(2 * t : ℤ)) * (((t - 1 : ℕ) : ℝ) * (2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left hbd (zpow_nonneg (by norm_num) _)
      _ = ((t - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-(2 * t : ℤ)) * (2 : ℝ) ^ (t : ℤ)) := by
          rw [zpow_natCast]; ring
      _ = ((t - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(2 * t : ℤ) + (t : ℤ) = -(t : ℤ) by
            omega]
  have hD_cast : (D_rem : ℂ) = (2 : ℂ) ^ (-(2 * t : ℤ)) *
      ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1)) := by
    dsimp [D_rem]; push_cast; rfl
  have hev_ratio : ∀ (M : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ),
      star e₀ ⬝ᵥ (M *ᵥ e₀) = (star (opToState (doubleMomentumProj t 0)) ⬝ᵥ
        (M *ᵥ opToState (doubleMomentumProj t 0))) /
        (star (opToState (doubleMomentumProj t 0)) ⬝ᵥ opToState (doubleMomentumProj t 0)) := by
    intro M
    let Y₀ := doubleMomentumProj t 0
    let r : ℝ := Y₀.trace.re
    have hpos : 0 < r := (doubleMomentumProj_trace_pos t 0).1
    have htr : Y₀.trace = (r : ℂ) := doubleMomentumProj_trace_eq_ofReal t 0
    have hYY : star (opToState Y₀) ⬝ᵥ opToState Y₀ = (r : ℂ) := by
      rw [star_opToState_dotProduct, (doubleMomentumProj_isHermitian t 0).eq,
        doubleMomentumProj_mul_doubleMomentumProj, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact htr
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt hpos.le
    rw [hYY, eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne')]
    dsimp only [e₀, Y₀]; rw [unitDoubleMomentumState_def, Matrix.mulVec_smul, star_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, map_inv₀,
      Complex.conj_ofReal]
    calc ((Real.sqrt r : ℂ)⁻¹ *
            ((Real.sqrt r : ℂ)⁻¹ * (star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀)))) * (r : ℂ)
        = (star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀)) *
            (((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ))⁻¹ * (r : ℂ)) := by rw [mul_inv]; ring
      _ = star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀) := by
          rw [hsq, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), mul_one]
  have hchain : (List.ofFn fun c : Fin (ℓ + 2) ↦
      sffTransferMatrix t (Vchain c) (Wchain c) μ u v).prod = T * T₀ ^ ℓ * T := by
    have hcons : (List.ofFn fun _ : Fin ℓ ↦ T₀).prod = T₀ ^ ℓ := by
      rw [List.ofFn_const, List.prod_replicate]
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.prod_concat]
    have h0 : sffTransferMatrix t (Vchain 0) (Wchain 0) μ u v = T := by
      have hv0 : Vchain 0 = V := by simp [Vchain]
      have hw0 : Wchain 0 = W := by simp [Wchain]
      rw [hv0, hw0]
    have hlast : sffTransferMatrix t (Vchain (Fin.last ℓ).succ) (Wchain (Fin.last ℓ).succ)
        μ u v = T := by
      have hvl : Vchain (Fin.last ℓ).succ = V := by simp [Vchain]
      have hwl : Wchain (Fin.last ℓ).succ = W := by simp [Wchain]
      rw [hvl, hwl]
    have hmid : (fun i : Fin ℓ ↦
        sffTransferMatrix t (Vchain i.castSucc.succ) (Wchain i.castSucc.succ) μ u v) =
        fun _ : Fin ℓ ↦ T₀ := by
      funext i
      dsimp [Vchain, Wchain, T₀]
      simp [i.isLt.ne]
    rw [h0, hlast, hmid, hcons, ← Matrix.mul_assoc]
  have hterm1 : star e₀ ⬝ᵥ ((T * T₀ ^ ℓ * T) *ᵥ e₀) =
      (∫ cfg : Fin (ℓ + 2) → Ω × Ω × Ω × Ω,
          Bsum (ℓ + 2) (by omega) (Vcfg cfg) (Wcfg cfg) ∂(Measure.pi fun _ ↦ μ4)) /
        (1 + (D_rem : ℂ)) := by
    rw [← hchain, hev_ratio,
      sffChain_zero_expectation_eq_folded_ratio (ℓ + 2) t (by omega) Vchain Wchain
        μ u v hu hv hu_u hv_u,
      ← hD_cast]
  have hterm2 : star e₀ ⬝ᵥ (T *ᵥ e₀) =
      (∫ ω : Ω × Ω × Ω × Ω, Bsum 1 (by omega) (Vω ω) (Wω ω) ∂μ4) / (1 + (D_rem : ℂ)) := by
    rw [hev_ratio T,
      sffCell_zero_expectation_eq_folded_ratio t V W μ u v hu hv hu_u hv_u, ← hD_cast]
  have hres := resolvent_complement_expectation_eq T T₀ e₀
    (star_unitDoubleMomentumState_dotProduct_self t 0) hT₀R hT₀adj hε ℓ
  refine ⟨hD_nonneg, hD_le, ?_⟩
  dsimp only [Q, Tbar]
  rw [compProj_def, eigenProj_def, pertBarTransfer_def, hres, hterm1, hterm2]

/-- Deterministic specialization of `perturbation_resolvent_shift_decay` to `cellSpaceTransfer`
(`Measure.dirac ()`, `u = v = 1`). -/
theorem cellSpaceTransfer_resolvent_shift_decay (t ℓ : ℕ) [NeZero t]
    (V₀ W₀ V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hV₀ : IsDualUnitary V₀) (hW₀ : IsDualUnitary W₀) {ε : ℂ} (hε : ε ≠ 0) :
    let T := cellSpaceTransfer V W t
    let T₀ := cellSpaceTransfer V₀ W₀ t
    let e₀ := unitDoubleMomentumState t 0
    let Q := compProj e₀
    let Tbar := pertBarTransfer T T₀ ε
    let Vchain : Fin (ℓ + 2) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun c ↦ if c.1 = 0 ∨ c.1 = ℓ + 1 then V else V₀
    let Wchain : Fin (ℓ + 2) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun c ↦ if c.1 = 0 ∨ c.1 = ℓ + 1 then W else W₀
    let Bsum (n : ℕ) (hn : 0 < n) (Vs Ws : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
        ℂ :=
      (foldedTransferBZero n hn Vs Ws ^ t).trace +
        ∑ k : Fin (t - 1),
          (foldedTransferBTau n (k.1 + 1) hn (Nat.succ_pos k.1) Vs Ws ^ t).trace
    let D_rem : ℝ := (2 : ℝ) ^ (-(2 * t : ℤ)) *
      ∑ k : Fin (t - 1), (2 : ℝ) ^ (2 * Nat.gcd t (k.1 + 1))
    0 ≤ D_rem ∧ D_rem ≤ ((t - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) ∧
      star e₀ ⬝ᵥ ((Tbar * T₀ ^ ℓ * Q * Tbar) *ᵥ e₀) =
        (ε ^ 2)⁻¹ *
          ((Bsum (ℓ + 2) (by omega) Vchain Wchain / (1 + (D_rem : ℂ))) -
            (Bsum 1 (by omega) (fun _ ↦ V) (fun _ ↦ W) / (1 + (D_rem : ℂ))) ^ 2) := by
  have h := perturbation_resolvent_shift_decay t ℓ V₀ W₀ V W hV₀ hW₀ (Measure.dirac ())
    (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    measurable_const measurable_const (fun _ ↦ Submonoid.one_mem _)
    (fun _ ↦ Submonoid.one_mem _) hε
  simpa only [sffTransferMatrix_dirac_one_eq_cellSpaceTransfer, Matrix.transpose_one,
    Matrix.conjTranspose_one, conjMat_one, Matrix.one_kronecker_one, Matrix.mul_one,
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] using h

private lemma kronecker_mem_unitaryGroup' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ Matrix.unitaryGroup m ℂ) (hB : B ∈ Matrix.unitaryGroup n ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  change A * Aᴴ = 1 at hA
  change B * Bᴴ = 1 at hB
  change (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.one_kronecker_one]

/-- Chaotic minimal-model gates `minimalGate ε₁ ε₂ * (u ⊗ₖ v)` with `cos (2 ε₁) ≠ 0`,
`cos (2 ε₂) ≠ 0` unconditionally obey both `eq:Bt` and `eq:Btaut` exponential trace decay
(Sec. 5, lines 1450–1467). -/
theorem minimalGate_chaotic_folded_decay (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    {ε₁ ε₂ : ℝ} (h1 : Real.cos (2 * ε₁) ≠ 0) (h2 : Real.cos (2 * ε₂) ≠ 0)
    (uV vV uW vW : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (huV : ∀ c, uV c ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvV : ∀ c, vV c ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (huW : ∀ c, uW c ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hvW : ∀ c, vW c ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let V : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun c ↦ minimalGate ε₁ ε₂ * (uV c ⊗ₖ vV c)
    let W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun c ↦ minimalGate ε₁ ε₂ * (uW c ⊗ₖ vW c)
    (∃ (C₀ β₀ : ℝ), 0 ≤ C₀ ∧ 0 < β₀ ∧
        ∀ t : ℕ, ‖((foldedTransferBZero n hn V W ^ t).trace) - 1‖ ≤ C₀ * Real.exp (-β₀ * t)) ∧
      (∃ (Cτ βτ : ℝ), 0 ≤ Cτ ∧ 0 < βτ ∧
        ∀ t : ℕ, ‖((foldedTransferBTau n τ hn hτ V W ^ t).trace)‖ ≤ Cτ * Real.exp (-βτ * t)) := by
  intro V W
  have hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := fun c ↦
    Submonoid.mul_mem _ (minimalGate_mem_unitaryGroup ε₁ ε₂)
      (kronecker_mem_unitaryGroup' (huV c) (hvV c))
  have hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := fun c ↦
    Submonoid.mul_mem _ (minimalGate_mem_unitaryGroup ε₁ ε₂)
      (kronecker_mem_unitaryGroup' (huW c) (hvW c))
  have hfail : ∀ x : Fin (2 * n),
      ¬ SatisfiesLeftCondition (gateSeq n V W x) ∧
        ¬ SatisfiesRightCondition (gateSeq n V W x) := by
    intro x
    rcases Nat.even_or_odd' x.1 with ⟨k, hk | hk⟩
    · have hx : x = ⟨2 * k, by omega⟩ := Fin.ext hk
      rw [hx, gateSeq_even]
      exact minimalGate_fails_left_right_condition h1 h2 (huV _) (hvV _)
    · have hx : x = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      rw [hx, gateSeq_odd]
      exact minimalGate_fails_left_right_condition h1 h2 (huW _) (hvW _)
  have hno0 : ¬ ∃ x y : Fin (2 * n), x ≤ y ∧
      SatisfiesLeftCondition (gateSeq n V W x) ∧ SatisfiesRightCondition (gateSeq n V W y) := by
    rintro ⟨x, _, _, hLx, _⟩; exact (hfail x).1 hLx
  exact ⟨foldedTransferBZero_trace_pow_exp_decay n hn hV hW hno0,
    foldedTransferBTau_trace_pow_exp_decay n τ hn hτ hV hW
      (fun c ↦ (minimalGate_fails_left_right_condition h1 h2 (huV c) (hvV c)).1)
      (fun c ↦ (minimalGate_fails_left_right_condition h1 h2 (huW c) (hvW c)).1)⟩

/-- Localization breakdown at `ε₁ = ε₂ = π / 4` (Sec. 5, lines 1520–1523):
the gate satisfies both `SatisfiesLeftCondition` and `SatisfiesRightCondition`, so
`\mathcal B_{n, 0} = 1` and `\tr(\mathcal B_{n, 0}^t) = 4^{2n - 1}` for all `t : ℕ`,
breaking the exponential decay `eq:Bt` (e.g., `n = 2` gives `|\tr(\mathcal B_{2, 0}^t) - 1|
= 63` for all `t`). -/
theorem minimalGate_pi_div_four_folded_growth (n : ℕ) (hn : 0 < n) (t : ℕ) :
    let U := minimalGate (Real.pi / 4) (Real.pi / 4)
    SatisfiesLeftCondition U ∧ SatisfiesRightCondition U ∧
      foldedTransferBZero n hn (fun _ ↦ U) (fun _ ↦ U) = 1 ∧
      ((foldedTransferBZero n hn (fun _ ↦ U) (fun _ ↦ U)) ^ t).trace =
        (4 : ℂ) ^ (2 * n - 1) := by
  intro U
  have hU1 : U = 1 := minimalGate_pi_div_four_eq_one
  have hLR := minimalGate_pi_div_four_satisfiesLeftRight
  have hL1 : leftBoundaryMat 1 = 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [leftBoundaryMat_apply, Fin.sum_univ_two] <;> norm_num
  have hR1 : rightBoundaryMat 1 = 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [rightBoundaryMat_apply, Fin.sum_univ_two] <;> norm_num
  have hV0 : foldedLayerV0 n hn (fun _ ↦ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = 1 := by
    ext σ ρ
    rw [foldedLayerV0_apply, Matrix.one_apply]
    by_cases hσρ : σ = ρ
    · subst hσρ; simp [hL1, foldedTwoQubitGate_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσρ]
      have hne : ∃ i : Fin (2 * n - 1), σ i ≠ ρ i := by
        by_contra hall; push Not at hall; exact hσρ (funext hall)
      rcases hne with ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · have h0 : σ ⟨0, by omega⟩ ≠ ρ ⟨0, by omega⟩ := by
          rwa [show (⟨0, by omega⟩ : Fin (2 * n - 1)) = i from Fin.ext hi0.symm]
        have hL0 : leftBoundaryMat 1 (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) = 0 := by
          rw [hL1, Matrix.one_apply, ite_eq_right_iff]; exact fun h ↦ absurd h h0
        simp [hL0]
      · let c : Fin (n - 1) := ⟨(i.1 - 1) / 2, by omega⟩
        have hpos : (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩) ≠
            (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩) := by
          rcases Nat.even_or_odd' (i.1 - 1) with ⟨k, hk | hk⟩
          · have h2k : 2 * c.1 + 1 = i.1 := by dsimp [c]; omega
            intro heq; exact hi (by simpa [Fin.ext_iff, h2k] using congrArg Prod.fst heq)
          · have h2k : 2 * c.1 + 2 = i.1 := by dsimp [c]; omega
            intro heq; exact hi (by simpa [Fin.ext_iff, h2k] using congrArg Prod.snd heq)
        have hG0 : foldedTwoQubitGate 1
            (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
            (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩) = 0 := by
          rw [foldedTwoQubitGate_one, Matrix.one_apply, ite_eq_right_iff]
          exact fun h ↦ absurd h hpos
        rw [Finset.prod_eq_zero (Finset.mem_univ c) hG0, mul_zero]
  have hW0 : foldedLayerW0 n hn (fun _ ↦ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = 1 := by
    ext σ ρ
    rw [foldedLayerW0_apply, Matrix.one_apply]
    by_cases hσρ : σ = ρ
    · subst hσρ; simp [hR1, foldedTwoQubitGate_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσρ]
      have hne : ∃ i : Fin (2 * n - 1), σ i ≠ ρ i := by
        by_contra hall; push Not at hall; exact hσρ (funext hall)
      rcases hne with ⟨i, hi⟩
      by_cases hil : i.1 = 2 * n - 2
      · have hl : σ ⟨2 * n - 2, by omega⟩ ≠ ρ ⟨2 * n - 2, by omega⟩ := by
          rwa [show (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) = i from Fin.ext hil.symm]
        have hR0 : rightBoundaryMat 1 (σ ⟨2 * n - 2, by omega⟩) (ρ ⟨2 * n - 2, by omega⟩) = 0 := by
          rw [hR1, Matrix.one_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hl
        simp [hR0]
      · let c : Fin (n - 1) := ⟨i.1 / 2, by omega⟩
        have hpos : (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩) ≠
            (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩) := by
          rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
          · have h2k : 2 * c.1 = i.1 := by dsimp [c]; omega
            intro heq; exact hi (by simpa [Fin.ext_iff, h2k] using congrArg Prod.fst heq)
          · have h2k : 2 * c.1 + 1 = i.1 := by dsimp [c]; omega
            intro heq; exact hi (by simpa [Fin.ext_iff, h2k] using congrArg Prod.snd heq)
        have hG0 : foldedTwoQubitGate 1
            (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
            (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩) = 0 := by
          rw [foldedTwoQubitGate_one, Matrix.one_apply, ite_eq_right_iff]
          exact fun h ↦ absurd h hpos
        rw [Finset.prod_eq_zero (Finset.mem_univ c) hG0, zero_mul]
  have hB1 : foldedTransferBZero n hn (fun _ ↦ U) (fun _ ↦ U) = 1 := by
    rw [foldedTransferBZero_def, hU1, hV0, hW0, Matrix.one_mul]
  refine ⟨hLR.1, hLR.2, hB1, ?_⟩
  rw [hB1, one_pow, Matrix.trace_one, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  norm_cast
  norm_num

end Papers.arxiv_2402_19096
