module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.BoundaryIsometries
public import Papers.arxiv_2402_19096.CatalanCombinatorics
public import Papers.arxiv_2402_19096.Defs
public import Papers.arxiv_2402_19096.DoubleMomentum
public import Papers.arxiv_2402_19096.FoldedBoundary
public import Papers.arxiv_2402_19096.FoldedSpectralBounds
public import Papers.arxiv_2402_19096.FoldedTransfer
public import Papers.arxiv_2402_19096.MinimalModel
public import Papers.arxiv_2402_19096.MomentumSectorEval
public import Papers.arxiv_2402_19096.PerturbationTheory
public import Papers.arxiv_2402_19096.TwoQubitFidelity
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Verified Counterexamples to Mathematical Errata in `arXiv:2402.19096v2`

Provides machine-checked genuine-carrier counterexamples and convention checks for the
mathematical errata documented in `arxiv_2.tex` (`arXiv:2402.19096v2`),
alongside their sharp repairs in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder

private lemma pauliMat_one_eq : pauliMat 1 = !![(0 : ℂ), -I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat_def, pauliVec_def, TauCeti.pauli_apply]

/-- Convention check 1 (`eq:SFFTM2`, Sec. 2.2): `arxiv_2.tex` (`v2`) already writes `u_x^*` and
`(1 ⊗ v_x^T) ⊗_r (1 ⊗ v_x^\dag)` where `v_x^\dag = (v_x^T)^*` (whereas `v1` wrote `u_x^\dag`).
This lemma verifies that using `U_L ⊗ U_L^\dag` instead of `U_L ⊗ U_L^*` fails for `t = 1,
u = \sigma^{(2)}` (`pauliMat 1`), mapping `|1\rangle` to `-|1\rangle` rather than fixing
`|1\rangle`, whereas `disorderChannel` using `conjMat` fixes `|1\rangle`. -/
theorem erratum_eq_SFFTM2_disorderChannel_dag_vs_conj :
    let u : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 1
    let UL := evenBrickLayer (fun _ : Fin 1 ↦ u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let O_dag := UL ⊗ₖ ULᴴ
    let idState := opToState (1 : Matrix (Fin (2 * 1) → Fin 2) (Fin (2 * 1) → Fin 2) ℂ)
    u ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      O_dag *ᵥ idState ≠ idState ∧
      disorderChannel (Measure.dirac ()) (fun _ ↦ u) (fun _ ↦ 1) 1 *ᵥ idState = idState := by
  intro u UL O_dag idState
  have hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ := pauliMat_mem_unitaryGroup 1
  have huH : uᴴ = u := pauliMat_conjTranspose 1
  have hULH : ULᴴ = UL := by
    dsimp [UL]
    rw [evenBrickLayer_conjTranspose]
    congr 1; funext _; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    have ha : u b₁ a₁ = star (u a₁ b₁) := by
      have h := congr_fun (congr_fun huH b₁) a₁
      simpa [Matrix.conjTranspose_apply] using h.symm
    simp only [Matrix.one_apply, apply_ite star, ha, star_star, eq_comm, mul_comm]
    split_ifs <;> simp
  have hUL_sq : UL * UL = 1 := by
    dsimp [UL]
    rw [evenBrickLayer_mul]
    have hsq : (u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (u ⊗ₖ 1) = 1 := by
      rw [← Matrix.mul_kronecker_mul, pauliMat_mul_self 1, Matrix.mul_one,
        Matrix.one_kronecker_one]
    simp_rw [hsq]
    ext σ τ
    simp only [evenBrickLayer_apply, Matrix.one_apply]
    by_cases h : σ = τ
    · subst h; simp
    · have hne : pairEquiv 1 σ 0 ≠ pairEquiv 1 τ 0 := fun hp ↦ h ((pairEquiv 1).injective
        (funext fun j ↦ by fin_cases j; exact hp))
      simp [h, hne]
  have hUL_T : ULᵀ = -UL := by
    dsimp [UL]
    ext σ τ
    rw [Matrix.transpose_apply, Matrix.neg_apply, evenBrickLayer_apply, evenBrickLayer_apply]
    simp only [Fin.prod_univ_one, Matrix.kroneckerMap_apply, pairEquiv_apply, Matrix.one_apply]
    have huT : uᵀ = -u := by
      dsimp [u]; rw [pauliMat_one_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hEntry : u (τ ⟨2 * (0 : Fin 1).1, by omega⟩) (σ ⟨2 * (0 : Fin 1).1, by omega⟩) =
        -u (σ ⟨2 * (0 : Fin 1).1, by omega⟩) (τ ⟨2 * (0 : Fin 1).1, by omega⟩) := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using
        congr_fun (congr_fun huT (σ ⟨2 * (0 : Fin 1).1, by omega⟩))
          (τ ⟨2 * (0 : Fin 1).1, by omega⟩)
    rw [hEntry]
    simp [eq_comm]
    split_ifs <;> ring
  have hUL_conj : conjMat UL = -UL := by
    have hT : ULᵀ = conjMat UL := by
      ext σ τ
      have hc := congr_fun (congr_fun hULH τ) σ
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, conjMat_apply] using hc.symm
    rw [← hT, hUL_T]
  have hO_eq : O_dag *ᵥ idState = -idState := by
    dsimp [O_dag, idState]
    rw [hULH]
    nth_rw 2 [← conjMat_conjMat UL]
    rw [kronecker_mulVec_opToState, Matrix.mul_one, ← conjMat_conjTranspose, hULH, hUL_conj,
      Matrix.mul_neg, hUL_sq]
    ext ⟨σ, ρ⟩; simp [opToState_apply, Matrix.neg_apply]
  have hne : O_dag *ᵥ idState ≠ idState := by
    rw [hO_eq]
    intro heq
    have h0 := congr_fun heq (fun _ ↦ 0, fun _ ↦ 0)
    simp [idState, opToState_apply] at h0
    norm_num at h0
  have hcorr : disorderChannel (Measure.dirac ()) (fun _ ↦ u) (fun _ ↦ 1) 1 *ᵥ idState =
      idState := by
    let FL := evenBrickLayer (fun _ : Fin 1 ↦ u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let FR := evenBrickLayer (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1)
    have hFL_u : FL ∈ Matrix.unitaryGroup (Fin (2 * 1) → Fin 2) ℂ := by
      refine evenBrickLayer_mem_unitaryGroup fun _ ↦ ?_
      rw [Matrix.mem_unitaryGroup_iff]
      change (u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (u ⊗ₖ 1)ᴴ = 1
      have hc : (u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = uᴴ ⊗ₖ 1 := by
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.one_apply, eq_comm, apply_ite star]
      rw [hc, ← Matrix.mul_kronecker_mul,
        show u * uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hu, Matrix.mul_one,
        Matrix.one_kronecker_one]
    have hFR1 : FR = 1 := by
      dsimp [FR]; rw [Matrix.one_kronecker_one]
      ext σ τ; simp only [evenBrickLayer_apply, Matrix.one_apply]
      by_cases h : σ = τ
      · subst h; simp
      · have hne' : pairEquiv 1 σ 0 ≠ pairEquiv 1 τ 0 := fun hp ↦ h ((pairEquiv 1).injective
          (funext fun j ↦ by fin_cases j; exact hp))
        simp [h, hne']
    have hdir : ∀ M : Matrix ((Fin (2 * 1) → Fin 2) × (Fin (2 * 1) → Fin 2))
        ((Fin (2 * 1) → Fin 2) × (Fin (2 * 1) → Fin 2)) ℂ,
        matrixExpectation (Measure.dirac ()) (fun _ ↦ M) = M := fun M ↦ by
      ext i j; simp [matrixExpectation_apply]
    rw [disorderChannel_def, hdir, hdir, ← Matrix.mulVec_mulVec]
    change (FL ⊗ₖ conjMat FL) *ᵥ ((FR ⊗ₖ conjMat FR) *ᵥ idState) = idState
    rw [hFR1, conjMat_one, Matrix.one_kronecker_one, Matrix.one_mulVec,
      kronecker_mulVec_opToState, Matrix.mul_one,
      show FL * FLᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hFL_u]
  exact ⟨hu, hne, hcorr⟩

/-- Erratum 2 (Sec. 2, line 720): writing the `(ν, ν')` sector projector as `Y^{(ν)} ⊗ Y^{(ν')}`
rather than `Y^{(ν)} ⊗ (Y^{(ν')})^*` annihilates `|Y^{(1)}\rangle` at `t = 3, ν = ν' = 1`. -/
theorem erratum_line720_sector_projector_unconjugated :
    let v := opToState (doubleMomentumProj 3 1)
    v ≠ 0 ∧
      (doubleMomentumProj 3 1 ⊗ₖ doubleMomentumProj 3 1) *ᵥ v = 0 ∧
      (doubleMomentumProj 3 1 ⊗ₖ conjMat (doubleMomentumProj 3 1)) *ᵥ v = v := by
  intro v
  have hv_ne : v ≠ 0 := (doubleMomentumProj_trace_pos 3 1).2
  have h0 : (doubleMomentumProj 3 1 ⊗ₖ doubleMomentumProj 3 1) *ᵥ v = 0 := by
    have hconj : doubleMomentumProj 3 1 = conjMat (doubleMomentumProj 3 2) := by
      rw [conjMat_doubleMomentumProj]; rfl
    nth_rw 2 [hconj]
    rw [doubleMomentumSector_mulVec_opToState]
    simp
  have hc : (doubleMomentumProj 3 1 ⊗ₖ conjMat (doubleMomentumProj 3 1)) *ᵥ v = v := by
    simpa using doubleMomentumSector_mulVec_opToState 3 1 1 1
  exact ⟨hv_ne, h0, hc⟩

/-- Erratum 3 (Sec. 2, line 784): omitting the outer parentheses around `\tr|\cdot|` in
`F(\rho_\infty, \rho_{\tilde U}) = \tr|\sqrt{\rho_\infty}\sqrt{\rho_{\tilde U}}|^2` gives
`1/4 ≠ 1` at the dual-unitary point `ε₁ = ε₂ = 0`. -/
theorem erratum_line784_fidelity_missing_parens :
    let ρ_inf : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 4 : ℂ) • 1
    let U := reshuffleGate (minimalGate 0 0)
    let ρU : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 4 : ℂ) • (U * Uᴴ)
    uhlmannFidelity ρ_inf ρU = 1 ∧
      ((CFC.abs (CFC.sqrt ρ_inf * CFC.sqrt ρU)) ^ 2).trace = (1 / 4 : ℂ) := by
  intro ρ_inf U ρU
  have hU_u : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    (isDualUnitary_iff.mp minimalGate_zero_isDualUnitary).2
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_u
  have hρeq : ρU = ρ_inf := by dsimp [ρU, ρ_inf]; rw [hUU]
  have hfid : uhlmannFidelity ρ_inf ρU = 1 := by
    rw [uhlmannFidelity_minimalGate (by simp only [abs_zero]; positivity)
      (by simp only [abs_zero]; positivity)]
    simp
  have hq4 : (0 : ℂ) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  have hq2 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  have hρ_psd : ρ_inf.PosSemidef := Matrix.PosSemidef.one.smul hq4
  have hhalf_psd : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hq2
  have hsqrt : CFC.sqrt ρ_inf = (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [CFC.sqrt_eq_iff _ _ hρ_psd.nonneg hhalf_psd.nonneg]
    dsimp [ρ_inf]; rw [smul_mul_smul_comm, Matrix.one_mul]; norm_num
  have hsq_eq : CFC.sqrt ρ_inf * CFC.sqrt ρU = ρ_inf := by
    rw [hρeq, hsqrt, smul_mul_smul_comm, Matrix.one_mul]; dsimp [ρ_inf]; norm_num
  have habs : CFC.abs (CFC.sqrt ρ_inf * CFC.sqrt ρU) = ρ_inf := by
    rw [hsq_eq]; exact Matrix.abs_of_posSemidef hρ_psd
  refine ⟨hfid, ?_⟩
  rw [habs, pow_two]
  dsimp [ρ_inf]
  rw [smul_mul_smul_comm, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  norm_num

/-- Erratum 4 (`eq:lambda1`, line 1009): the fifth-order formula prints `2[0][1][3]` instead of
`2[][1][3]`, yielding a discrepancy of `1/8 ≠ 0` on a `2 × 2` system. -/
theorem erratum_eq_lambda1_order5_zero_symbol :
    let Tbar : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 0]
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1 / 2]
    let e₀ : Fin 2 → ℂ := ![1, 0]
    let sym := pertSymbol Tbar G e₀
    let paperFormula :=
      sym [1, 1, 1, 1] - sym [1, 1] * sym [2] + sym [] * sym [2] ^ 2 -
        sym [1, 2] * sym [1] - sym [2, 1] * sym [1] + 2 * sym [0] * sym [1] * sym [3] -
        sym [2, 1, 1] - sym [1, 2, 1] - sym [1, 1, 2] + sym [] ^ 2 * sym [3, 1] +
        sym [] ^ 2 * sym [2, 2] + sym [] ^ 2 * sym [1, 3] - sym [] ^ 3 * sym [4]
    pertVal Tbar G e₀ 5 - paperFormula = (-1 / 8 : ℂ) ∧ pertVal Tbar G e₀ 5 ≠ paperFormula := by
  intro Tbar G e₀ sym paperFormula
  have hs_nil : pertSymbol Tbar G e₀ [] = 1 := by
    rw [pertSymbol_nil]
    simp [Tbar, e₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hdiff : pertVal Tbar G e₀ 5 - paperFormula =
      2 * sym [] * sym [1] * sym [3] - 2 * sym [0] * sym [1] * sym [3] := by
    dsimp [paperFormula, sym]
    rw [pertVal_five Tbar G e₀, hs_nil]
    ring
  have hs0 : sym [0] = 2 := by
    dsimp [sym]; rw [pertSymbol_cons, symbolVec_nil]
    simp [Tbar, G, e₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    norm_num
  have hs1 : sym [1] = 1 / 2 := by
    dsimp [sym]; rw [pertSymbol_cons, symbolVec_nil]
    simp [Tbar, G, e₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hs3 : sym [3] = 1 / 8 := by
    have hG3 : G ^ 3 = !![(0 : ℂ), 0; 0, 1 / 8] := by
      rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    dsimp [sym]; rw [pertSymbol_cons, symbolVec_nil, hG3]
    simp [Tbar, e₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hval : pertVal Tbar G e₀ 5 - paperFormula = (-1 / 8 : ℂ) := by
    rw [hdiff, show sym [] = 1 from hs_nil, hs0, hs1, hs3]; norm_num
  refine ⟨hval, fun h ↦ ?_⟩
  rw [sub_eq_zero.mpr h] at hval
  norm_num at hval

/-- Erratum 5 (lines 1016 and 1030): the double sum `\sum_{i=1}^q \sum_{j=1}^{p_q} k_{ij}`
writes `p_q` (the length of the last block) rather than `p_i`, miscounting when blocks have
unequal lengths (e.g., `q = 2, p_1 = 2, p_2 = 1`). -/
theorem erratum_line1016_1030_p_q_index :
    let p : Fin 2 → ℕ := ![2, 1]
    let k : Fin 2 → ℕ → ℕ := fun _ _ ↦ 1
    (∑ i : Fin 2, ∑ j : Fin (p i), k i j) = 3 ∧
      (∑ i : Fin 2, ∑ j : Fin (p 1), k i j) = 2 := by
  decide

/-- Erratum 6 (`eq:lambdanboundmod`, lines 1048–1049): omitting `t₀ ≤ t` and `0 ≤ γ` breaks
the bound `|λ^{(n)}| ≤ e^{-α - β(t - t₀)} e^{(α + γ)n} N_n` even when `β > 0`. -/
theorem erratum_eq_lambdanboundmod_missing_hypotheses :
    (let Tbar : Matrix (Fin 2) (Fin 2) ℂ := !![5 / 2, 1; 5 / 2, 0]
     let G : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
     let e₀ : Fin 2 → ℂ := ![1, 0]
     PertSymbolDecayBound Tbar G e₀ 0 1 0 1 0 ∧
       Real.exp (-0 - 1 * ((0 : ℝ) - 1)) * Real.exp ((0 + 0) * 3) * (pertTermCount 3 : ℝ) <
         ‖pertVal Tbar G e₀ 3‖) ∧
    (let Tbar : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1 / 8; 1, 0]
     let G : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
     let e₀ : Fin 2 → ℂ := ![1, 0]
     PertSymbolDecayBound Tbar G e₀ 0 1 (-1) 0 0 ∧
       Real.exp (-0 - 1 * ((0 : ℝ) - 0)) * Real.exp ((0 + -1) * 3) * (pertTermCount 3 : ℝ) <
         ‖pertVal Tbar G e₀ 3‖) := by
  have hGpow : ∀ k : ℕ, 1 ≤ k →
      (!![(0 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ k = !![0, 0; 0, 1] := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show d + 1 + 1 = (d + 1) + 1 by omega, pow_succ, ih (by omega)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · intro Tbar G e₀
    have hsv_cons : ∀ (k : ℕ) (hk : 1 ≤ k) (v : Fin 2 → ℂ),
        Tbar *ᵥ (G ^ k *ᵥ v) = ![v 1, 0] := fun k hk v ↦ by
      rw [hGpow k hk]
      ext i; fin_cases i <;> simp [Tbar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hnil : pertSymbol Tbar G e₀ [] = 5 / 2 := by
      rw [pertSymbol_nil]
      simp [Tbar, e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hsing : ∀ (k : ℕ), 1 ≤ k → pertSymbol Tbar G e₀ [k] = 5 / 2 := fun k hk ↦ by
      rw [pertSymbol_cons, symbolVec_nil, hsv_cons k hk]
      simp [Tbar, e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have htwo : ∀ (k₁ k₂ : ℕ) (ks : List ℕ), 1 ≤ k₁ → 1 ≤ k₂ →
        symbolVec Tbar G e₀ (k₁ :: k₂ :: ks) = ![(0 : ℂ), 0] := by
      intro k₁ k₂ ks hk₁ hk₂
      rw [symbolVec_cons, symbolVec_cons, hsv_cons k₂ hk₂, hsv_cons k₁ hk₁]
      simp
    have hbd : PertSymbolDecayBound Tbar G e₀ 0 1 0 1 0 := by
      rw [pertSymbolDecayBound_def]
      refine ⟨?_, fun ks hne hpos ↦ ?_⟩
      · rw [hnil]
        have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        simpa [show ‖(5 / 2 : ℂ)‖ = 5 / 2 by norm_num] using he1.le
      · cases ks with
        | nil => contradiction
        | cons k₁ rest =>
          cases rest with
          | nil =>
            rw [hsing k₁ (hpos k₁ (by simp))]
            have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            simpa [show ‖(5 / 2 : ℂ)‖ = 5 / 2 by norm_num] using he1.le
          | cons k₂ tail =>
            rw [pertSymbol_def, htwo k₁ k₂ tail (hpos k₁ (by simp)) (hpos k₂ (by simp)),
              show star e₀ ⬝ᵥ ![(0 : ℂ), 0] = 0 by simp [dotProduct],
              norm_zero]
            positivity
    have hv3 : pertVal Tbar G e₀ 3 = -(25 / 4 : ℂ) := by
      rw [pertVal_three]
      have h11 : pertSymbol Tbar G e₀ [1, 1] = 0 := by
        rw [pertSymbol_def, htwo 1 1 [] le_rfl le_rfl]; simp [e₀, dotProduct]
      rw [h11, hnil, hsing 2 (by omega)]; norm_num
    refine ⟨hbd, ?_⟩
    rw [hv3, norm_neg, show ‖(25 / 4 : ℂ)‖ = 25 / 4 by norm_num, pertTermCount_three]
    have hexp : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    norm_num; linarith
  · intro Tbar G e₀
    have hsv_cons : ∀ (k : ℕ) (hk : 1 ≤ k) (v : Fin 2 → ℂ),
        Tbar *ᵥ (G ^ k *ᵥ v) = ![(1 / 8 : ℂ) * v 1, 0] := fun k hk v ↦ by
      rw [hGpow k hk]
      ext i; fin_cases i <;> simp [Tbar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hnil : pertSymbol Tbar G e₀ [] = 1 := by
      rw [pertSymbol_nil]
      simp [Tbar, e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hsing : ∀ (k : ℕ), 1 ≤ k → pertSymbol Tbar G e₀ [k] = 1 / 8 := fun k hk ↦ by
      rw [pertSymbol_cons, symbolVec_nil, hsv_cons k hk]
      simp [Tbar, e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have htwo : ∀ (k₁ k₂ : ℕ) (ks : List ℕ), 1 ≤ k₁ → 1 ≤ k₂ →
        symbolVec Tbar G e₀ (k₁ :: k₂ :: ks) = ![(0 : ℂ), 0] := by
      intro k₁ k₂ ks hk₁ hk₂
      rw [symbolVec_cons, symbolVec_cons, hsv_cons k₂ hk₂, hsv_cons k₁ hk₁]; simp
    have hbd : PertSymbolDecayBound Tbar G e₀ 0 1 (-1) 0 0 := by
      rw [pertSymbolDecayBound_def]
      refine ⟨?_, fun ks hne hpos ↦ ?_⟩
      · rw [hnil]; simp
      · cases ks with
        | nil => contradiction
        | cons k₁ rest =>
          cases rest with
          | nil =>
            rw [hsing k₁ (hpos k₁ (by simp))]
            simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
              add_zero, sub_self, mul_zero, Real.exp_zero, one_mul, zero_mul]
            rw [show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
            have he2 : Real.exp 2 < 8 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos 1]
            rw [show (-1 : ℝ) * (((0 + 1 + 1 : ℕ) : ℝ)) = -2 by norm_num, Real.exp_neg]
            exact le_inv_of_le_inv₀ (by positivity) (by linarith)
          | cons k₂ tail =>
            rw [pertSymbol_def, htwo k₁ k₂ tail (hpos k₁ (by simp)) (hpos k₂ (by simp)),
              show star e₀ ⬝ᵥ ![(0 : ℂ), 0] = 0 by simp [dotProduct],
              norm_zero]
            positivity
    have hv3 : pertVal Tbar G e₀ 3 = -(1 / 8 : ℂ) := by
      rw [pertVal_three]
      have h11 : pertSymbol Tbar G e₀ [1, 1] = 0 := by
        rw [pertSymbol_def, htwo 1 1 [] le_rfl le_rfl]; simp [e₀, dotProduct]
      rw [h11, hnil, hsing 2 (by omega)]; norm_num
    refine ⟨hbd, ?_⟩
    rw [hv3, norm_neg, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num, pertTermCount_three]
    have he1 : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (19 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    simp only [neg_zero, sub_zero, mul_zero, Real.exp_zero, one_mul, zero_add, neg_mul,
      Nat.cast_ofNat]
    rw [Real.exp_neg]
    calc (Real.exp 3)⁻¹ * 2 < (19 : ℝ)⁻¹ * 2 := by gcongr
      _ < 1 / 8 := by norm_num

/-- Erratum 7 (Sec. 4, line 1069): prose states `\mathcal N_3 = 3`, whereas `pertTermCount 3 =
\mathcal C_2 = 2`. -/
theorem erratum_line1069_N3_eq_two :
    pertTermCount 3 = 2 ∧ pertTermCount 3 ≠ 3 ∧ catalan 2 = 2 := by
  exact ⟨pertTermCount_three, by rw [pertTermCount_three]; decide,
    by rw [← pertTermCount_eq_catalan 2]; exact pertTermCount_three⟩

/-- Erratum 8 (Sec. 5, line 1217): `\sum_{\tau=1}^{t-1} 2^{2\gcd(t,\tau)} \le 2^t` fails at
`t = 4` (`24 > 16`) and for all even `t = 2 k` (`k ≥ 2`). -/
theorem erratum_line1217_gcd_sum_exceeds_two_pow :
    (∑ τ ∈ Finset.Ico 1 4, (2 : ℕ) ^ (2 * Nat.gcd 4 τ)) = 24 ∧
      (2 : ℕ) ^ 4 < ∑ τ ∈ Finset.Ico 1 4, (2 : ℕ) ^ (2 * Nat.gcd 4 τ) ∧
      ∀ k : ℕ, 2 ≤ k →
        (2 : ℕ) ^ (2 * k) < ∑ τ ∈ Finset.Ico 1 (2 * k), (2 : ℕ) ^ (2 * Nat.gcd (2 * k) τ) := by
  refine ⟨by decide, by decide, fun k hk ↦ ?_⟩
  have h1_mem : 1 ∈ Finset.Ico 1 (2 * k) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hk_mem : k ∈ Finset.Ico 1 (2 * k) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hne : (1 : ℕ) ≠ k := by omega
  have hsub : {1, k} ⊆ Finset.Ico 1 (2 * k) :=
    Finset.insert_subset_iff.mpr ⟨h1_mem, Finset.singleton_subset_iff.mpr hk_mem⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun τ ↦ (2 : ℕ) ^ (2 * Nat.gcd (2 * k) τ)) hsub
  rw [Finset.sum_pair hne, show Nat.gcd (2 * k) 1 = 1 from Nat.gcd_one_right (2 * k),
    show Nat.gcd (2 * k) k = k from Nat.gcd_eq_right (dvd_mul_left k 2)] at hle
  omega

/-- Erratum 9 (`eq:TtoB`, lines 1328 & 1420): omitting the factor `2^{2t}` fails at `t = 1,
n = 1` with `V = W = swapGate`, where `\tr(\mathcal B_{1,0}) = \tr(\mathcal B_{1,1}) = 1`
while the `cellSpaceTransfer` overlaps both equal `4`. -/
theorem erratum_eq_TtoB_missing_factor :
    let V : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun _ ↦ swapGate
    let W : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun _ ↦ swapGate
    let v₁ := opToState (1 : Matrix (Fin (2 * 1) → Fin 2) (Fin (2 * 1) → Fin 2) ℂ)
    ((foldedTransferBZero 1 (by omega) V W) ^ 1).trace = 1 ∧
      ((foldedTransferBTau 1 1 (by omega) (by omega) V W) ^ 1).trace = 1 ∧
      star v₁ ⬝ᵥ (cellSpaceTransfer swapGate swapGate 1 *ᵥ v₁) = 4 ∧
      star v₁ ⬝ᵥ (cellSpaceTransfer swapGate swapGate 1 *ᵥ
        opToState ((siteShift (2 * 1) ^ (2 * 1))ᴴ)) = 4 := by
  intro V W v₁
  have hL : leftBoundaryMat swapGate = Matrix.of fun i j : Fin 2 × Fin 2 ↦
      if i.1 = i.2 ∧ j.1 = j.2 then (1 / 2 : ℂ) else 0 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [leftBoundaryMat_apply, swapGate_apply, Fin.sum_univ_two]
  have hR : rightBoundaryMat swapGate = Matrix.of fun i j : Fin 2 × Fin 2 ↦
      if i.1 = i.2 ∧ j.1 = j.2 then (1 / 2 : ℂ) else 0 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [rightBoundaryMat_apply, swapGate_apply, Fin.sum_univ_two]
  have hEmpty : IsEmpty (Fin (1 - 1)) := ⟨fun c ↦ Nat.not_lt_zero c.1 c.2⟩
  have hB0 : ((foldedTransferBZero 1 (by omega) V W) ^ 1).trace = 1 := by
    rw [pow_one, foldedTransferBZero_def, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, foldedLayerV0_apply, foldedLayerW0_apply]
    have hV1 : ∀ σ ρ : Fin (2 * 1 - 1) → Fin 2 × Fin 2,
        leftBoundaryMat (V ⟨0, by omega⟩) (σ ⟨0, by omega⟩) (ρ ⟨0, by omega⟩) *
          (∏ c : Fin (1 - 1), foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
            (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
            (ρ ⟨2 * c.1 + 1, by omega⟩, ρ ⟨2 * c.1 + 2, by omega⟩)) =
        if (σ 0).1 = (σ 0).2 ∧ (ρ 0).1 = (ρ 0).2 then (1 / 2 : ℂ) else 0 := fun σ ρ ↦ by
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      dsimp [V]; rw [hL]; rfl
    have hW1 : ∀ σ ρ : Fin (2 * 1 - 1) → Fin 2 × Fin 2,
        (∏ c : Fin (1 - 1), foldedTwoQubitGate (W ⟨c.1, by omega⟩)
            (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)
            (ρ ⟨2 * c.1, by omega⟩, ρ ⟨2 * c.1 + 1, by omega⟩)) *
          rightBoundaryMat (W ⟨1 - 1, by omega⟩) (σ ⟨2 * 1 - 2, by omega⟩)
            (ρ ⟨2 * 1 - 2, by omega⟩) =
        if (σ 0).1 = (σ 0).2 ∧ (ρ 0).1 = (ρ 0).2 then (1 / 2 : ℂ) else 0 := fun σ ρ ↦ by
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      dsimp [W]; rw [hR]; rfl
    simp_rw [hV1, hW1]
    let e1 : (Fin (2 * 1 - 1) → Fin 2 × Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun f ↦ f 0
        invFun := fun a _ ↦ a
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hs1 :
        (∑ σ : Fin (2 * 1 - 1) → Fin 2 × Fin 2, ∑ ρ : Fin (2 * 1 - 1) → Fin 2 × Fin 2,
          (if (σ 0).1 = (σ 0).2 ∧ (ρ 0).1 = (ρ 0).2 then (1 / 2 : ℂ) else 0) *
          (if (ρ 0).1 = (ρ 0).2 ∧ (σ 0).1 = (σ 0).2 then (1 / 2 : ℂ) else 0)) =
        ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
          (if a.1 = a.2 ∧ b.1 = b.2 then (1 / 2 : ℂ) else 0) *
          (if b.1 = b.2 ∧ a.1 = a.2 then (1 / 2 : ℂ) else 0) :=
      Fintype.sum_equiv e1 _ _ fun _ ↦ Fintype.sum_equiv e1 _ _ fun _ ↦ rfl
    rw [hs1]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hC : cornerBoundaryMat swapGate = Matrix.of fun p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
      if p.1.1 = q.2.1 ∧ q.2.2 = q.1.1 ∧ p.1.2 = p.2.1 ∧ p.2.2 = q.1.2 then (1 / 2 : ℂ) else 0 := by
    ext ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩
    by_cases h1 : a₁ = b₃ ∧ b₄ = b₁ <;> by_cases h2 : a₂ = a₃ ∧ a₄ = b₂ <;>
      simp [cornerBoundaryMat_apply, swapGate_apply, h1, h2]
  have hB1 : ((foldedTransferBTau 1 1 (by omega) (by omega) V W) ^ 1).trace = 1 := by
    rw [pow_one, foldedTransferBTau_def, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, foldedLayerVTau_apply, foldedLayerWTau_apply]
    let e2 : (Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
      { toFun := fun f ↦ (f ⟨0, by omega⟩, f ⟨1, by omega⟩)
        invFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hVτ : ∀ σ ω : Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2,
        leftBoundaryMat (V ⟨0, by omega⟩) (σ ⟨0, by omega⟩) (ω ⟨0, by omega⟩) *
          (∏ c : Fin (1 - 1), foldedTwoQubitGate (V ⟨c.1 + 1, by omega⟩)
            (σ ⟨2 * c.1 + 1, by omega⟩, σ ⟨2 * c.1 + 2, by omega⟩)
            (ω ⟨2 * c.1 + 1, by omega⟩, ω ⟨2 * c.1 + 2, by omega⟩)) *
          (@foldedShiftMat 1 ⟨by omega⟩ (fun d ↦ σ ⟨2 * 1 - 1 + d.1, by omega⟩)
            (fun d ↦ ω ⟨2 * 1 - 1 + d.1, by omega⟩)) =
        (if (e2 σ).1.1 = (e2 σ).1.2 ∧ (e2 ω).1.1 = (e2 ω).1.2 then (1 / 2 : ℂ) else 0) *
          (if (e2 σ).2 = (e2 ω).2 then 1 else 0) := fun σ ω ↦ by
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, foldedShiftMat_apply]
      dsimp [V, e2]; rw [hL, Matrix.of_apply]
      congr 1
      refine if_congr ⟨fun h ↦ by simpa using congr_fun h 0,
        fun h ↦ funext fun d ↦ by rw [Subsingleton.elim d 0]; simpa using h⟩ rfl rfl
    have hWτ : ∀ ω σ : Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2,
        (∏ c : Fin (1 - 1), foldedTwoQubitGate (W ⟨c.1, by omega⟩)
            (ω ⟨2 * c.1, by omega⟩, ω ⟨2 * c.1 + 1, by omega⟩)
            (σ ⟨2 * c.1, by omega⟩, σ ⟨2 * c.1 + 1, by omega⟩)) *
          cornerBoundaryMat (W ⟨1 - 1, by omega⟩)
            (ω ⟨2 * 1 - 2, by omega⟩, ω ⟨2 * 1 - 1, by omega⟩)
            (σ ⟨2 * 1 - 2, by omega⟩, σ ⟨2 * 1 - 1, by omega⟩) *
          (if (fun d : Fin (1 - 1) ↦ ω ⟨2 * 1 + d.1, by omega⟩) =
              (fun d : Fin (1 - 1) ↦ σ ⟨2 * 1 + d.1, by omega⟩) then (1 : ℂ) else 0) =
        (if (e2 ω).1.1 = (e2 σ).2.1 ∧ (e2 σ).2.2 = (e2 σ).1.1 ∧
            (e2 ω).1.2 = (e2 ω).2.1 ∧ (e2 ω).2.2 = (e2 σ).1.2 then (1 / 2 : ℂ) else 0) :=
      fun ω σ ↦ by
        rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        have heq_empty : (fun d : Fin (1 - 1) ↦ ω ⟨2 * 1 + d.1, by omega⟩) =
            (fun d : Fin (1 - 1) ↦ σ ⟨2 * 1 + d.1, by omega⟩) :=
          funext fun d ↦ absurd d.2 (Nat.not_lt_zero d.1)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq_empty h), mul_one]
        dsimp [W, e2]; rw [hC, Matrix.of_apply]
    simp_rw [hVτ, hWτ]
    have hs2 :
        (∑ σ : Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2,
          ∑ ω : Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2,
            ((if (e2 σ).1.1 = (e2 σ).1.2 ∧ (e2 ω).1.1 = (e2 ω).1.2 then (1 / 2 : ℂ) else 0) *
              (if (e2 σ).2 = (e2 ω).2 then 1 else 0)) *
            (if (e2 ω).1.1 = (e2 σ).2.1 ∧ (e2 σ).2.2 = (e2 σ).1.1 ∧
                (e2 ω).1.2 = (e2 ω).2.1 ∧ (e2 ω).2.2 = (e2 σ).1.2
              then (1 / 2 : ℂ) else 0)) =
        ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
          ∑ q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
            ((if p.1.1 = p.1.2 ∧ q.1.1 = q.1.2 then (1 / 2 : ℂ) else 0) *
              (if p.2 = q.2 then 1 else 0)) *
            (if q.1.1 = p.2.1 ∧ p.2.2 = p.1.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.1.2
              then (1 / 2 : ℂ) else 0) :=
      Fintype.sum_equiv e2 _ _ fun _ ↦ Fintype.sum_equiv e2 _ _ fun _ ↦ rfl
    rw [hs2]
    have hq_collapse : ∀ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        (∑ q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
          ((if p.1.1 = p.1.2 ∧ q.1.1 = q.1.2 then (1 / 2 : ℂ) else 0) *
            (if p.2 = q.2 then 1 else 0)) *
          (if q.1.1 = p.2.1 ∧ p.2.2 = p.1.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.1.2
            then (1 / 2 : ℂ) else 0)) =
          if p.1.1 = p.1.2 ∧ p.2.2 = p.1.1 then (1 / 4 : ℂ) else 0 := fun p ↦ by
      rw [Finset.sum_eq_single ((p.2.1, p.2.1), p.2)]
      · by_cases h1 : p.1.1 = p.1.2
        · rw [← h1]
          by_cases h2 : p.2.2 = p.1.1 <;> simp [h2]; norm_num
        · simp [h1]
      · rintro ⟨⟨q₁, q₂⟩, r⟩ _ hne
        by_cases hr : p.2 = r
        · subst hr
          have hq : q₁ ≠ p.2.1 ∨ q₂ ≠ p.2.1 := by
            by_contra hall; push Not at hall
            exact hne (Prod.ext (Prod.ext hall.1 hall.2) rfl)
          rcases hq with hq | hq <;> simp [hq]
        · simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hq_collapse, Fintype.sum_prod_type]
    have hp2 : ∀ a₁ a₂ : Fin 2,
        (∑ b₂ : Fin 2, if a₁ = a₂ ∧ b₂ = a₁ then (1 / 4 : ℂ) else 0) =
          if a₁ = a₂ then (1 / 4 : ℂ) else 0 := fun a₁ a₂ ↦ by
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro b₂ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hp2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hchain : (List.ofFn fun c : Fin 1 ↦ cellSpaceTransfer (V c) (W c) 1).prod =
      cellSpaceTransfer swapGate swapGate 1 := by
    simp [V, W, List.ofFn_succ, List.ofFn_zero]
  have h0_overlap : star v₁ ⬝ᵥ (cellSpaceTransfer swapGate swapGate 1 *ᵥ v₁) = 4 := by
    have h := cellSpaceTransfer_eq_foldedTransferBZero 1 1 (by omega) V W
    rw [hchain, hB0] at h
    exact h.trans (by norm_num)
  have h1_overlap : star v₁ ⬝ᵥ (cellSpaceTransfer swapGate swapGate 1 *ᵥ
      opToState ((siteShift (2 * 1) ^ (2 * 1))ᴴ)) = 4 := by
    have h := cellSpaceTransfer_eq_foldedTransferBTau 1 1 1 (by omega) (by omega) V W
    rw [hchain, hB1] at h
    exact h.trans (by norm_num)
  exact ⟨hB0, hB1, h0_overlap, h1_overlap⟩

/-- Erratum 10 (`eq:leftcondition`, `eq:rightcondition`, lines 1446–1447): omitting `a ≠ c \1`
allows the trivial identity `a = \1` to hold for every unitary gate, including chaotic
`minimalGate 0.1 0.2`. -/
theorem erratum_eq_leftRightCondition_missing_nonscalar :
    let U := minimalGate 0.1 0.2
    U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) * Uᴴ = 1 ⊗ₖ 1 ∧
      ¬ SatisfiesLeftCondition U ∧ ¬ SatisfiesRightCondition U := by
  intro U
  have hU := minimalGate_mem_unitaryGroup 0.1 0.2
  have htriv : U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) * Uᴴ = 1 ⊗ₖ 1 := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one,
      show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hU]
  have h1 : Real.cos (2 * 0.1) ≠ 0 := by
    apply ne_of_gt
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have h2 : Real.cos (2 * 0.2) ≠ 0 := by
    apply ne_of_gt
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hfail := minimalGate_fails_left_right_condition h1 h2
    (Submonoid.one_mem (Matrix.unitaryGroup (Fin 2) ℂ))
    (Submonoid.one_mem (Matrix.unitaryGroup (Fin 2) ℂ))
  rw [Matrix.one_kronecker_one, Matrix.mul_one] at hfail
  exact ⟨htriv, hfail.1, hfail.2⟩

/-- Erratum 11 (Appendix B, line 1698): `U_n (\1 \otimes a) = b \otimes \1` with `b = \frac{1}{2}
\tr_2[U_n (\1 \otimes a)]` does not force `U_n = \1 \otimes a^\dag`, as shown by `U_n = X \otimes Z`
with `a = Z, b = X`. -/
theorem erratum_appB_line1698_tensor_product_gate :
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliMat 0 ⊗ₖ pauliMat 2
    let a : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 2
    let b : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 0
    U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      a ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a) = b ⊗ₖ 1 ∧
      (1 / 2 : ℂ) • Matrix.partialTraceRight (U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a)) = b ∧
      ∀ x : Matrix (Fin 2) (Fin 2) ℂ, U ≠ 1 ⊗ₖ x := by
  intro U a b
  have hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change U * Uᴴ = 1
    dsimp [U]
    rw [Matrix.conjTranspose_kronecker, pauliMat_conjTranspose, pauliMat_conjTranspose,
      ← Matrix.mul_kronecker_mul, pauliMat_mul_self, pauliMat_mul_self, Matrix.one_kronecker_one]
  have ha : a ∈ Matrix.unitaryGroup (Fin 2) ℂ := pauliMat_mem_unitaryGroup 2
  have hEq : U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a) = b ⊗ₖ 1 := by
    dsimp [U, a, b]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, pauliMat_mul_self 2]
  have hpt : (1 / 2 : ℂ) • Matrix.partialTraceRight (U * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ a)) =
      b := by
    rw [hEq, Matrix.partialTraceRight_kronecker, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_smul]
    norm_num
  refine ⟨hU, ha, hEq, hpt, fun x hx ↦ ?_⟩
  have h00 := congr_fun (congr_fun hx (0, 0)) (1, 0)
  have h02 : pauliMat 0 0 1 = 1 ∧ pauliMat 2 0 0 = 1 := by
    simp [pauliMat_def, pauliVec_def, TauCeti.pauli_apply]
  simp [U, Matrix.kroneckerMap_apply, h02.1, h02.2] at h00

/-- Erratum 12 (Appendix C, line 1713): minimal periods `L_f` are divisors of `t`
(`twoSitePeriod_dvd_t`), not integer multiples of `t`, as shown at `t = 4`. -/
theorem erratum_appC_line1713_period_divides_t :
    let f₀ : Fin (2 * 4) → Fin 2 := fun _ ↦ 0
    let f₂ : Fin (2 * 4) → Fin 2 := fun i ↦ if i.1 / 2 % 2 = 0 then 0 else 1
    twoSitePeriod 4 f₀ = 1 ∧ twoSitePeriod 4 f₂ = 2 ∧
      ¬ (4 ∣ twoSitePeriod 4 f₀) ∧ ¬ (4 ∣ twoSitePeriod 4 f₂) ∧
      ∀ f : Fin (2 * 4) → Fin 2, twoSitePeriod 4 f ∣ 4 := by
  intro f₀ f₂
  have h1 : twoSitePeriod 4 f₀ = 1 := by
    have hshift1 : twoShiftState 4 1 f₀ = f₀ := by
      ext i; simp [twoShiftState_def, f₀]
    exact Nat.dvd_one.mp ((twoShiftState_eq_self_iff_dvd 4 1 f₀).mp hshift1)
  have h2 : twoSitePeriod 4 f₂ = 2 := by
    have hshift2 : twoShiftState 4 2 f₂ = f₂ := by
      ext i; fin_cases i <;> simp [twoShiftState_def, finShift_val, f₂]
    have hshift1 : twoShiftState 4 1 f₂ ≠ f₂ := by
      intro h; have h0 := congr_fun h ⟨0, by omega⟩
      simp [twoShiftState_def, finShift_val, f₂] at h0
    have hdvd : twoSitePeriod 4 f₂ ∣ 2 :=
      (twoShiftState_eq_self_iff_dvd 4 2 f₂).mp hshift2
    have hne1 : twoSitePeriod 4 f₂ ≠ 1 := fun heq ↦
      hshift1 (by have h := twoShiftState_twoSitePeriod 4 f₂; rw [heq] at h; exact h)
    have hle : twoSitePeriod 4 f₂ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hpos := twoSitePeriod_pos 4 f₂
    omega
  exact ⟨h1, h2, by omega, by omega, fun f ↦ twoSitePeriod_dvd_t 4 f⟩

/-- Erratum 13 (Appendix C, line 1737): the factorized product `\prod_{j=0}^t` contains `t + 1`
factors rather than `t` factors (`j = 0, \dots, t - 1`), failing already at `t = 1` for `I \cdot 1`.
-/
theorem erratum_appC_line1737_off_by_one_product :
    let U := (I : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    let f : Fin (2 * 1) → Fin 2 := fun _ ↦ 0
    (∏ j : Fin 1, U (f ⟨2 * j.1, by omega⟩, f ⟨2 * j.1 + 1, by omega⟩)
      (f ⟨2 * j.1, by omega⟩, f ⟨2 * j.1 + 1, by omega⟩)) = I ∧
      (∏ j ∈ Finset.range (1 + 1), U (f ⟨(2 * j) % 2, Nat.mod_lt _ (by omega)⟩,
          f ⟨(2 * j + 1) % 2, Nat.mod_lt _ (by omega)⟩)
        (f ⟨(2 * j) % 2, Nat.mod_lt _ (by omega)⟩,
          f ⟨(2 * j + 1) % 2, Nat.mod_lt _ (by omega)⟩)) = (-1 : ℂ) ∧
      (I : ℂ) ≠ (-1 : ℂ) := by
  intro U f
  refine ⟨?_, ?_, ?_⟩
  · simp [U]
  · rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp [U, Complex.I_mul_I]
  · intro h; have := congrArg Complex.im h; simp at this

/-- Erratum 14 (Appendix C, line 1751): writing `\tilde{\mathbb U}_o^{(l)\dagger}` with
undefined index `l` fails even if interpreted as `l = \nu'` without negating the momentum
sector (`-\nu' \bmod t`), as shown for `t = 3, \nu = 0, \nu' = 1, A = \Pi_6^2`. -/
theorem erratum_appC_line1751_undefined_index_l :
    let : NeZero (2 * 3) := ⟨by decide⟩
    let A := siteShift (2 * 3) ^ 2
    let f₀ : Fin (2 * 3) → Fin 2 := fun _ ↦ 0
    let seed : Fin (2 * 3) → Fin 2 := fun i ↦ if i.1 = 0 then 1 else 0
    let b₁ : Fin (2 * 3) → Fin 2 := orbitRep 3 seed
    f₀ ∈ sectorOrbitReps 3 0 ∧ b₁ ∈ sectorOrbitReps 3 1 ∧
      (A ⊗ₖ conjMat A) *ᵥ vecTensor (orbitBasisState 3 f₀ 0) (orbitBasisState 3 b₁ 1) =
        Complex.exp (-2 * Real.pi * I / 3) •
          vecTensor (orbitBasisState 3 f₀ 0) (orbitBasisState 3 b₁ 1) ∧
      Complex.exp (-2 * Real.pi * I / 3) ≠ Complex.exp (2 * Real.pi * I / 3) := by
  intro _ A f₀ seed b₁
  have hL0 : twoSitePeriod 3 f₀ = 1 := by
    have hshift1 : twoShiftState 3 1 f₀ = f₀ := by
      ext i; simp [twoShiftState_def, f₀]
    exact Nat.dvd_one.mp ((twoShiftState_eq_self_iff_dvd 3 1 f₀).mp hshift1)
  have hf_mem : f₀ ∈ sectorOrbitReps 3 0 := by
    let ψ : (Fin (2 * 3) → Fin 2) → ℂ := Pi.single f₀ (1 : ℂ)
    have hobs0 : orbitBasisState 3 f₀ 0 = ψ := by
      rw [orbitBasisState_def]
      dsimp only
      simp_rw [siteShift_two_mul_pow_mulVec_single]
      rw [Finset.sum_eq_single ⟨0, hL0 ▸ Nat.zero_lt_one⟩]
      · simp [hL0, ψ]
      · intro r _ hr; exfalso; apply hr; ext; have := r.2; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsingle : doubleMomentumProj 3 0 *ᵥ ψ = ψ := by
      rw [show ψ = Pi.single f₀ (1 : ℂ) from rfl, doubleMomentumProj_mulVec_single]
      simp [hL0, hobs0, ψ]
    have hexp := eq_sum_orbitBasisState_of_doubleMomentumProj 3 0 hsingle
    have hval := congrFun hexp f₀
    have h1 : ψ f₀ = 1 := by simp [ψ]
    rw [h1] at hval
    have hne0 : ∃ g ∈ sectorOrbitReps 3 0,
        ((star (orbitBasisState 3 g 0) ⬝ᵥ ψ) • orbitBasisState 3 g 0) f₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_apply, Finset.sum_eq_zero hall] at hval
      exact one_ne_zero hval
    rcases hne0 with ⟨g, hg_mem, hg0⟩
    have hobs : orbitBasisState 3 g 0 f₀ ≠ 0 := fun hz ↦ hg0 (by simp [hz])
    rw [orbitBasisState_def] at hobs
    dsimp only at hobs
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      siteShift_two_mul_pow_mulVec_single] at hobs
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hobs).2
    have hpi : (Pi.single (twoShiftState 3 r.1 g) (1 : ℂ) :
        (Fin (2 * 3) → Fin 2) → ℂ) f₀ ≠ 0 := fun hp ↦ hr (by simp [hp])
    have hsh : twoShiftState 3 r.1 g = f₀ := by
      by_contra hne
      have hzero : (Pi.single (twoShiftState 3 r.1 g) (1 : ℂ) :
          (Fin (2 * 3) → Fin 2) → ℂ) f₀ = 0 := by simp [hne]
      exact hpi hzero
    have hgf : g = f₀ := by
      ext1 j
      let i : Fin (2 * 3) := ⟨(j.1 + (6 - (2 * r.1) % 6)) % 6, Nat.mod_lt _ (by omega)⟩
      have hfin : finShift (2 * 3) i (2 * r.1) = j := by
        ext
        simp only [finShift_val, i]
        have hdiv := Nat.div_add_mod (2 * r.1) 6
        have hmod : (2 * r.1) % 6 < 6 := Nat.mod_lt _ (by omega)
        have hj : j.1 < 6 := j.2
        have hsum : (j.1 + (6 - (2 * r.1) % 6)) + 2 * r.1 = j.1 + 6 * ((2 * r.1) / 6 + 1) := by
          omega
        rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      have hi0 := congr_fun hsh i
      rw [twoShiftState_def] at hi0
      dsimp only at hi0
      rw [hfin] at hi0
      exact hi0
    exact hgf ▸ hg_mem
  have hLseed : twoSitePeriod 3 seed = 3 := by
    have hne1 : twoShiftState 3 1 seed ≠ seed := by
      intro h; have h0 := congr_fun h ⟨0, by omega⟩
      rw [twoShiftState_def] at h0
      dsimp only [seed] at h0
      simp [finShift_val] at h0
    have hne2 : twoShiftState 3 2 seed ≠ seed := by
      intro h; have h0 := congr_fun h ⟨0, by omega⟩
      rw [twoShiftState_def] at h0
      dsimp only [seed] at h0
      simp [finShift_val] at h0
    have hpos := twoSitePeriod_pos 3 seed
    have hle := twoSitePeriod_le_t 3 seed
    by_contra hneq
    have hp : twoSitePeriod 3 seed = 1 ∨ twoSitePeriod 3 seed = 2 := by omega
    rcases hp with h | h
    · exact hne1 (by have hs := twoShiftState_twoSitePeriod 3 seed; rw [h] at hs; exact hs)
    · exact hne2 (by have hs := twoShiftState_twoSitePeriod 3 seed; rw [h] at hs; exact hs)
  have hL1 : twoSitePeriod 3 b₁ = 3 :=
    (twoSitePeriod_eq_of_twoShiftEquiv 3 (orbitRep_equiv 3 seed)).symm.trans hLseed
  have hb_mem : b₁ ∈ sectorOrbitReps 3 1 := by
    rw [mem_sectorOrbitReps_iff]
    refine ⟨orbitRep_mem_orbitReps 3 seed, ?_⟩
    rw [hL1]
    simp
  have hkron : (A ⊗ₖ conjMat A) *ᵥ vecTensor (orbitBasisState 3 f₀ 0) (orbitBasisState 3 b₁ 1) =
      vecTensor (A *ᵥ orbitBasisState 3 f₀ 0) (conjMat A *ᵥ orbitBasisState 3 b₁ 1) := by
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      vecTensor_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hconjA : conjMat A = A := by
    ext σ τ
    simp only [A, conjMat_apply, siteShift_pow_apply]
    split_ifs <;> simp
  have hAf0 : A *ᵥ orbitBasisState 3 f₀ 0 = orbitBasisState 3 f₀ 0 := by
    have h0 := siteShift_sq_mulVec_orbitBasisState 3 f₀ 0 (by simp)
    simpa [A] using h0
  have hAb1 : conjMat A *ᵥ orbitBasisState 3 b₁ 1 =
      Complex.exp (-2 * Real.pi * I / 3) • orbitBasisState 3 b₁ 1 := by
    rw [hconjA]
    have h1 := siteShift_sq_mulVec_orbitBasisState 3 b₁ 1 (by rw [hL1]; simp)
    simpa [A] using h1
  have hvec : (A ⊗ₖ conjMat A) *ᵥ vecTensor (orbitBasisState 3 f₀ 0) (orbitBasisState 3 b₁ 1) =
      Complex.exp (-2 * Real.pi * I / 3) •
        vecTensor (orbitBasisState 3 f₀ 0) (orbitBasisState 3 b₁ 1) := by
    rw [hkron, hAf0, hAb1]
    ext ⟨a, b⟩
    simp [vecTensor_apply, smul_eq_mul, mul_comm, mul_left_comm]
  have hne : Complex.exp (-2 * Real.pi * I / 3) ≠ Complex.exp (2 * Real.pi * I / 3) := by
    intro h
    have him := congrArg Complex.im h
    have hL : (Complex.exp (-2 * Real.pi * I / 3)).im = -Real.sin (2 * Real.pi / 3) := by
      rw [show (-2 * (Real.pi : ℂ) * I / 3 : ℂ) = (((-(2 * Real.pi / 3) : ℝ) : ℂ) * I) by
          push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hR : (Complex.exp (2 * Real.pi * I / 3)).im = Real.sin (2 * Real.pi / 3) := by
      rw [show (2 * (Real.pi : ℂ) * I / 3 : ℂ) = (((2 * Real.pi / 3 : ℝ) : ℂ) * I) by
          push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    rw [hL, hR] at him
    have hsin : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  exact ⟨hf_mem, hb_mem, hvec, hne⟩

/-- Erratum 15 (Sec. 5, line 1461): `(ε₁, ε₂) = (π / 4, 0) ≠ (π / 4, π / 4)` is a non-identity
point where `minimalGate (π / 4) 0 * (u ⊗ₖ v)` still satisfies both `SatisfiesLeftCondition` and
`SatisfiesRightCondition` for **every** `u, v ∈ U(2)` (measure `1`, not `0`), and at
`u = v = 1` the `n = 1` folded matrices `B_{1,0}` and `B_{1,1}` are rank-2 orthogonal
projectors with trace `2` for all `t ≥ 1` (`B_{1,1}` has eigenvalue `1`), violating `eq:Bt` and
`eq:Btaut`. -/
theorem erratum_line1461_minimalGate_caseI_endpoint :
    let U := minimalGate (Real.pi / 4) 0
    ((Real.pi / 4 : ℝ), (0 : ℝ)) ≠ (Real.pi / 4, Real.pi / 4) ∧
      (∀ u v : Matrix (Fin 2) (Fin 2) ℂ,
        u ∈ Matrix.unitaryGroup (Fin 2) ℂ → v ∈ Matrix.unitaryGroup (Fin 2) ℂ →
        SatisfiesLeftCondition (U * (u ⊗ₖ v)) ∧
          SatisfiesRightCondition (U * (u ⊗ₖ v))) ∧
      let V : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun _ ↦ U
      Module.End.HasEigenvalue
          (foldedTransferBTau 1 1 (by omega) (by omega) V V).mulVecLin 1 ∧
        (∀ t : ℕ, 1 ≤ t →
          ((foldedTransferBZero 1 (by omega) V V ^ t).trace = 2 ∧
            (foldedTransferBTau 1 1 (by omega) (by omega) V V ^ t).trace = 2)) := by
  intro U
  have hne : ((Real.pi / 4 : ℝ), (0 : ℝ)) ≠ (Real.pi / 4, Real.pi / 4) := by
    intro h
    have h0 := congrArg Prod.snd h
    linarith [Real.pi_pos]
  let c : ℂ := (Real.cos (Real.pi / 4) : ℂ)
  let Y : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 1
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    dsimp [c]
    norm_cast
    rw [Real.cos_pi_div_four, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hU_eq : U = c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (I * c) • (Y ⊗ₖ Y) := by
    have hform := twoQubitGate_formula ![0, Real.pi / 4, 0]
    have hv0 : ![0, Real.pi / 4, 0] 0 = 0 := rfl
    have hv1 : ![0, Real.pi / 4, 0] 1 = Real.pi / 4 := rfl
    have hv2 : ![0, Real.pi / 4, 0] 2 = 0 := rfl
    have hU_def : U = twoQubitGate ![0, Real.pi / 4, 0] := by
      dsimp [U]
      rw [minimalGate_def]
      congr 1
      ext k
      fin_cases k <;> simp
    rw [hU_def, hform, hv0, hv1, hv2]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Y, pauliMat_one_eq, Matrix.kroneckerMap_apply, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four, c, -Complex.ofReal_cos,
        -Complex.ofReal_sin]
  have hU_u : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    minimalGate_mem_unitaryGroup (Real.pi / 4) 0
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_u
  have hY2 : Y * Y = 1 := pauliMat_mul_self 1
  have hY_ns : ∀ k : ℂ, Y ≠ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro k hk
    have h01 := congr_fun (congr_fun hk 0) 1
    simp [Y, pauliMat_one_eq] at h01
  have hcommL : Commute U ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Y) := by
    rw [hU_eq]
    refine Commute.add_left (Commute.smul_left (Commute.one_left _) _) (Commute.smul_left ?_ _)
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, hY2]
  have hcommR : Commute U (Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hU_eq]
    refine Commute.add_left (Commute.smul_left (Commute.one_left _) _) (Commute.smul_left ?_ _)
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, hY2]
  have hLU : SatisfiesLeftCondition U :=
    satisfiesLeftCondition_iff.mpr
      ⟨Y, Y, hY_ns, by rw [hcommL.eq, Matrix.mul_assoc, hUU, Matrix.mul_one]⟩
  have hRU : SatisfiesRightCondition U :=
    satisfiesRightCondition_iff.mpr
      ⟨Y, Y, hY_ns, by rw [hcommR.eq, Matrix.mul_assoc, hUU, Matrix.mul_one]⟩
  have hcond : ∀ u v : Matrix (Fin 2) (Fin 2) ℂ,
      u ∈ Matrix.unitaryGroup (Fin 2) ℂ → v ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      SatisfiesLeftCondition (U * (u ⊗ₖ v)) ∧ SatisfiesRightCondition (U * (u ⊗ₖ v)) := by
    intro u v hu hv
    rw [satisfiesLeftCondition_mul_kronecker_iff hu hv,
      satisfiesRightCondition_mul_kronecker_iff hu hv]
    exact ⟨hLU, hRU⟩
  have hY_star : ∀ i j : Fin 2, star (Y i j) = -Y i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Y, pauliMat_one_eq]
  have hY_skew : ∀ i j : Fin 2, Y j i = -Y i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Y, pauliMat_one_eq]
  have hc_star : star c = c := by
    rw [Complex.star_def]; exact Complex.conj_ofReal _
  have h1_star : ∀ p q : Fin 2,
      star ((1 : Matrix (Fin 2) (Fin 2) ℂ) p q) = (1 : Matrix (Fin 2) (Fin 2) ℂ) p q :=
    fun p q ↦ by simp [Matrix.one_apply, apply_ite star]
  have hU_apply : ∀ a₁ a₂ b₁ b₂ : Fin 2,
      U (a₁, a₂) (b₁, b₂) = c * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ b₁ *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ b₂ + I * (Y a₁ b₁ * Y a₂ b₂)) := by
    intro a₁ a₂ b₁ b₂
    rw [hU_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.kroneckerMap_apply]
    simp only [Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2] <;> ring
  have hU_star : ∀ a₁ a₂ b₁ b₂ : Fin 2,
      star (U (a₁, a₂) (b₁, b₂)) = c * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ b₁ *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ b₂ - I * (Y a₁ b₁ * Y a₂ b₂)) := by
    intro a₁ a₂ b₁ b₂
    rw [hU_apply, star_mul, star_add, star_mul, star_mul, star_mul, hc_star, hY_star, hY_star,
      h1_star, h1_star, Complex.star_def, Complex.conj_I]
    ring
  have hmul : ∀ x y : ℂ, (c * x) * (c * y) = (1 / 2 : ℂ) * (x * y) := fun x y ↦ by
    rw [mul_mul_mul_comm, hc_sq]
  let P₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℂ) • (1 - Y ⊗ₖ Y)
  have hL_eq : leftBoundaryMat U = P₀ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [leftBoundaryMat_apply]
    have hterm : ∀ r s : Fin 2, U (r, i₁) (s, j₁) * star (U (r, i₂) (s, j₂)) =
        (1 / 2 : ℂ) * (((1 : Matrix (Fin 2) (Fin 2) ℂ) r s *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁ + I * (Y r s * Y i₁ j₁)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) r s * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂ -
            I * (Y r s * Y i₂ j₂))) := fun r s ↦ by
      rw [hU_apply, hU_star, hmul]
    simp_rw [hterm]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [P₀, Y, pauliMat_one_eq, Matrix.kroneckerMap_apply, Fin.sum_univ_two] <;> norm_num
  have hR_eq : rightBoundaryMat U = P₀ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [rightBoundaryMat_apply]
    have hterm : ∀ r s : Fin 2, U (i₁, r) (j₁, s) * star (U (i₂, r) (j₂, s)) =
        (1 / 2 : ℂ) * (((1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁ *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) r s + I * (Y i₁ j₁ * Y r s)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) r s -
            I * (Y i₂ j₂ * Y r s))) := fun r s ↦ by
      rw [hU_apply, hU_star, hmul]
    simp_rw [hterm]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [P₀, Y, pauliMat_one_eq, Matrix.kroneckerMap_apply, Fin.sum_univ_two] <;> norm_num
  have hP₀_sq : P₀ * P₀ = P₀ := by
    dsimp [P₀]
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, ← Matrix.mul_kronecker_mul, hY2,
      Matrix.one_kronecker_one]
    simp_rw [Matrix.one_mul, Matrix.mul_one]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hP₀_tr : P₀.trace = 2 := by
    have hYtr : Y.trace = 0 := by simp [Y, pauliMat_one_eq, Matrix.trace]
    dsimp [P₀]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_kronecker,
      hYtr, mul_zero, sub_zero, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    norm_num
  refine ⟨hne, hcond, ?_⟩
  intro V
  have : IsEmpty (Fin (1 - 1)) := ⟨fun d ↦ Nat.not_lt_zero d.1 d.2⟩
  let B₀ := foldedTransferBZero 1 (by omega) V V
  let e1 : (Fin (2 * 1 - 1) → Fin 2 × Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun f ↦ f 0
      invFun := fun a _ ↦ a
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  have hV0_eq : foldedLayerV0 1 (by omega) V = Matrix.reindex e1.symm e1.symm P₀ := by
    ext σ ρ
    rw [foldedLayerV0_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    dsimp [V]
    rw [hL_eq]
    simp [e1]
  have hW0_eq : foldedLayerW0 1 (by omega) V = Matrix.reindex e1.symm e1.symm P₀ := by
    ext σ ρ
    rw [foldedLayerW0_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    dsimp [V]
    rw [hR_eq]
    simp [e1]
  have hB₀_eq : B₀ = Matrix.reindex e1.symm e1.symm P₀ := by
    dsimp [B₀]
    rw [foldedTransferBZero_def, hV0_eq, hW0_eq]
    change (Matrix.reindexAlgEquiv ℂ ℂ e1.symm P₀) * (Matrix.reindexAlgEquiv ℂ ℂ e1.symm P₀) =
      Matrix.reindexAlgEquiv ℂ ℂ e1.symm P₀
    rw [← map_mul, hP₀_sq]
  have hB₀_sq : B₀ * B₀ = B₀ := by
    rw [hB₀_eq]
    change (Matrix.reindexAlgEquiv ℂ ℂ e1.symm P₀) * (Matrix.reindexAlgEquiv ℂ ℂ e1.symm P₀) =
      Matrix.reindexAlgEquiv ℂ ℂ e1.symm P₀
    rw [← map_mul, hP₀_sq]
  have hB₀_tr : B₀.trace = 2 := by
    rw [hB₀_eq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.reindex_apply, Equiv.symm_symm]
    exact (Equiv.sum_comp e1 fun a ↦ P₀ a a).trans hP₀_tr
  have hB₀_pow : ∀ t : ℕ, 1 ≤ t → (B₀ ^ t).trace = 2 := fun t ht ↦ by
    have hp : B₀ ^ t = B₀ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
      induction d with
      | zero => simp
      | succ d ih => rw [show d + 1 + 1 = (d + 1) + 1 by omega, pow_succ, ih (by omega), hB₀_sq]
    rw [hp, hB₀_tr]
  let B₁ := foldedTransferBTau 1 1 (by omega) (by omega) V V
  let e2 : (Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
    { toFun := fun f ↦ (f ⟨0, by omega⟩, f ⟨1, by omega⟩)
      invFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let w₁ : (Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2) → ℂ := fun p ↦
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (p ⟨0, by omega⟩).1 (p ⟨0, by omega⟩).2 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (p ⟨1, by omega⟩).1 (p ⟨1, by omega⟩).2 -
    I * Y (p ⟨0, by omega⟩).1 (p ⟨0, by omega⟩).2 * Y (p ⟨1, by omega⟩).1 (p ⟨1, by omega⟩).2
  let w₂ : (Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2) → ℂ := fun p ↦
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (p ⟨0, by omega⟩).1 (p ⟨0, by omega⟩).2 *
      Y (p ⟨1, by omega⟩).1 (p ⟨1, by omega⟩).2 +
    I * Y (p ⟨0, by omega⟩).1 (p ⟨0, by omega⟩).2 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (p ⟨1, by omega⟩).1 (p ⟨1, by omega⟩).2
  have hw₁_e2 : ∀ a b : Fin 2 × Fin 2, w₁ (e2.symm (a, b)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 a.2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) b.1 b.2 -
        I * Y a.1 a.2 * Y b.1 b.2 := fun _ _ ↦ rfl
  have hw₂_e2 : ∀ a b : Fin 2 × Fin 2, w₂ (e2.symm (a, b)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 a.2 * Y b.1 b.2 +
        I * Y a.1 a.2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) b.1 b.2 := fun _ _ ↦ rfl
  have hP₀_sum : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ) (i₁ i₂ j₁ j₂ : Fin 2),
      (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a * (M a.1 j₁ * N a.2 j₂)) =
        (1 / 2 : ℂ) * (M i₁ j₁ * N i₂ j₂ - (Y * M) i₁ j₁ * (Y * N) i₂ j₂) := by
    intro M N i₁ i₂ j₁ j₂
    have hP₀_app : ∀ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a * (M a.1 j₁ * N a.2 j₂) =
        (1 / 2 : ℂ) * ((if (i₁, i₂) = a then (1 : ℂ) else 0) * (M a.1 j₁ * N a.2 j₂) -
          Y i₁ a.1 * Y i₂ a.2 * (M a.1 j₁ * N a.2 j₂)) := fun a ↦ by
      simp [P₀, Matrix.one_apply, Matrix.kroneckerMap_apply]; split_ifs <;> ring
    simp_rw [hP₀_app, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have h1 : (∑ a : Fin 2 × Fin 2,
        (if (i₁, i₂) = a then (1 : ℂ) else 0) * (M a.1 j₁ * N a.2 j₂)) = M i₁ j₁ * N i₂ j₂ := by
      rw [Finset.sum_eq_single (i₁, i₂)]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ a : Fin 2 × Fin 2, Y i₁ a.1 * Y i₂ a.2 * (M a.1 j₁ * N a.2 j₂)) =
        (Y * M) i₁ j₁ * (Y * N) i₂ j₂ := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by ring
    rw [h1, h2]
  have hSumA : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 j₂)) =
      (1 / 2 : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ i₂ *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ - Y i₁ i₂ * Y j₁ j₂) := by
    intro i₁ i₂ j₁ j₂
    rw [hP₀_sum 1 1, Matrix.mul_one]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Y, pauliMat_one_eq]
  have hSumB : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a *
        (Y a.1 j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 j₂)) =
      (1 / 2 : ℂ) * (Y i₁ i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ i₂ * Y j₁ j₂) := by
    intro i₁ i₂ j₁ j₂
    rw [hP₀_sum Y 1, hY2, Matrix.mul_one]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Y, pauliMat_one_eq]
  have hSumC : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 j₁ * Y a.2 j₂)) =
      -(1 / 2 : ℂ) * (Y i₁ i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ i₂ * Y j₁ j₂) := by
    intro i₁ i₂ j₁ j₂
    rw [hP₀_sum 1 Y, Matrix.mul_one, hY2]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Y, pauliMat_one_eq]
  have hSumD : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a * (Y a.1 j₁ * Y a.2 j₂)) =
      -(1 / 2 : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ i₂ *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ - Y i₁ i₂ * Y j₁ j₂) := by
    intro i₁ i₂ j₁ j₂
    rw [hP₀_sum Y Y, hY2]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Y, pauliMat_one_eq]
  have hB₁_eq : B₁ = (1 / 8 : ℂ) •
      (Matrix.vecMulVec w₁ (star w₁) + Matrix.vecMulVec w₂ (star w₂)) := by
    ext σ ρ
    dsimp [B₁]
    rw [foldedTransferBTau_apply]
    have hVτ : ∀ ω, foldedLayerVTau 1 1 (by omega) (by omega) V σ ω =
        P₀ (e2 σ).1 (e2 ω).1 * (if (e2 σ).2 = (e2 ω).2 then 1 else 0) := fun ω ↦ by
      rw [foldedLayerVTau_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        foldedShiftMat_apply]
      dsimp [V, e2]; rw [hL_eq]
      congr 1
      refine if_congr ⟨fun h ↦ by simpa using congr_fun h 0,
        fun h ↦ funext fun d ↦ by rw [Subsingleton.elim d 0]; simpa using h⟩ rfl rfl
    have hWτ : ∀ ω, foldedLayerWTau 1 1 (by omega) (by omega) V ω ρ =
        cornerBoundaryMat U ((e2 ω).1, (e2 ω).2) ((e2 ρ).1, (e2 ρ).2) := fun ω ↦ by
      rw [foldedLayerWTau_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      have heq_empty : (fun d : Fin (1 - 1) ↦ ω ⟨2 * 1 + d.1, by omega⟩) =
          (fun d : Fin (1 - 1) ↦ ρ ⟨2 * 1 + d.1, by omega⟩) :=
        funext fun d ↦ absurd d.2 (Nat.not_lt_zero d.1)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq_empty h), mul_one]
      rfl
    simp_rw [hVτ, hWτ]
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    have hcol : ∀ a : Fin 2 × Fin 2,
        (∑ b : Fin 2 × Fin 2, P₀ (e2 σ).1 a * (if (e2 σ).2 = b then (1 : ℂ) else 0) *
          cornerBoundaryMat U (a, b) ((e2 ρ).1, (e2 ρ).2)) =
        P₀ (e2 σ).1 a * cornerBoundaryMat U (a, (e2 σ).2) ((e2 ρ).1, (e2 ρ).2) := fun a ↦ by
      rw [Finset.sum_eq_single (e2 σ).2]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcol]
    let i₁ := (e2 σ).1.1; let i₂ := (e2 σ).1.2
    let i₃ := (e2 σ).2.1; let i₄ := (e2 σ).2.2
    let j₁ := (e2 ρ).1.1; let j₂ := (e2 ρ).1.2
    let j₃ := (e2 ρ).2.1; let j₄ := (e2 ρ).2.2
    have hcb : ∀ a : Fin 2 × Fin 2,
        P₀ (i₁, i₂) a * cornerBoundaryMat U (a, (i₃, i₄)) ((j₁, j₂), (j₃, j₄)) =
          (1 / 4 : ℂ) * (
            P₀ (i₁, i₂) a * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 j₁ *
              (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 j₂) *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₃ i₄) -
            I * (P₀ (i₁, i₂) a * (Y a.1 j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 j₂)) *
              (Y j₃ j₄ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₃ i₄) +
            I * (P₀ (i₁, i₂) a * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 j₁ * Y a.2 j₂)) *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ * Y i₃ i₄) +
            P₀ (i₁, i₂) a * (Y a.1 j₁ * Y a.2 j₂) * (Y j₃ j₄ * Y i₃ i₄)) := fun a ↦ by
      rw [cornerBoundaryMat_apply_prod, mul_assoc, hU_apply, hU_star, mul_mul_mul_comm _ _ c,
        hc_sq, hY_skew j₃ j₄, hY_skew i₃ i₄,
        show (1 : Matrix (Fin 2) (Fin 2) ℂ) j₄ j₃ = (1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ by
          simp [Matrix.one_apply, eq_comm],
        show (1 : Matrix (Fin 2) (Fin 2) ℂ) i₄ i₃ = (1 : Matrix (Fin 2) (Fin 2) ℂ) i₃ i₄ by
          simp [Matrix.one_apply, eq_comm]]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hsum_exp :
        (∑ a : Fin 2 × Fin 2,
          P₀ (i₁, i₂) a * cornerBoundaryMat U (a, (i₃, i₄)) ((j₁, j₂), (j₃, j₄))) =
        (1 / 4 : ℂ) * (
          (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 j₂)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₃ i₄) -
          I * (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a *
              (Y a.1 j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 j₂)) *
            (Y j₃ j₄ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₃ i₄) +
          I * (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 j₁ * Y a.2 j₂)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ * Y i₃ i₄) +
          (∑ a : Fin 2 × Fin 2, P₀ (i₁, i₂) a * (Y a.1 j₁ * Y a.2 j₂)) *
            (Y j₃ j₄ * Y i₃ i₄)) := by
      simp_rw [hcb]
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hw1_s : w₁ σ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₃ i₄ -
          I * Y i₁ i₂ * Y i₃ i₄ := rfl
    have hw2_s : w₂ σ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ i₂ * Y i₃ i₄ +
          I * Y i₁ i₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₃ i₄ := rfl
    have hw1_r : w₁ ρ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ -
          I * Y j₁ j₂ * Y j₃ j₄ := rfl
    have hw2_r : w₂ ρ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ * Y j₃ j₄ +
          I * Y j₁ j₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ := rfl
    have hsw1 : star (w₁ ρ) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ +
          I * Y j₁ j₂ * Y j₃ j₄ := by
      rw [hw1_r, star_sub, star_mul, star_mul, star_mul, h1_star, h1_star, hY_star, hY_star,
        Complex.star_def, Complex.conj_I]
      ring
    have hsw2 : star (w₂ ρ) =
        -(1 : Matrix (Fin 2) (Fin 2) ℂ) j₁ j₂ * Y j₃ j₄ +
          I * Y j₁ j₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) j₃ j₄ := by
      rw [hw2_r, star_add, star_mul, star_mul, star_mul, h1_star, h1_star, hY_star, hY_star,
        Complex.star_def, Complex.conj_I]
      ring
    change (∑ a : Fin 2 × Fin 2,
        P₀ (i₁, i₂) a * cornerBoundaryMat U (a, (i₃, i₄)) ((j₁, j₂), (j₃, j₄))) =
      (1 / 8 : ℂ) * (w₁ σ * star (w₁ ρ) + w₂ σ * star (w₂ ρ))
    rw [hsum_exp, hSumA, hSumB, hSumC, hSumD, hsw1, hsw2, hw1_s, hw2_s]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hw11 : star w₁ ⬝ᵥ w₁ = 8 := by
    rw [dotProduct, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp_rw [Pi.star_apply, hw₁_e2]
    simp [Y, pauliMat_one_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hw22 : star w₂ ⬝ᵥ w₂ = 8 := by
    rw [dotProduct, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp_rw [Pi.star_apply, hw₂_e2]
    simp [Y, pauliMat_one_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hw12 : star w₁ ⬝ᵥ w₂ = 0 := by
    rw [dotProduct, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp_rw [Pi.star_apply, hw₁_e2, hw₂_e2]
    simp [Y, pauliMat_one_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hw21 : star w₂ ⬝ᵥ w₁ = 0 := by
    rw [dotProduct, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp_rw [Pi.star_apply, hw₁_e2, hw₂_e2]
    simp [Y, pauliMat_one_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hB₁_w₁ : B₁ *ᵥ w₁ = w₁ := by
    rw [hB₁_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.vecMulVec_mulVec, hw11, hw21]
    ext p
    simp [smul_eq_mul]
    ring
  have hw₁_ne : w₁ ≠ 0 := by
    intro h
    have h0 := congr_fun h (fun _ ↦ (0, 0))
    simp [w₁, Y, pauliMat_one_eq] at h0
  have hEig : Module.End.HasEigenvalue B₁.mulVecLin 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨by simpa [Module.End.mem_eigenspace_iff] using hB₁_w₁,
        hw₁_ne⟩)
  have hmul_vv : ∀ a b c d : (Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2) → ℂ,
      Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
    intro a b c d
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hB₁_sq : B₁ * B₁ = B₁ := by
    rw [hB₁_eq, smul_mul_smul_comm, add_mul, mul_add, mul_add, hmul_vv, hmul_vv, hmul_vv, hmul_vv]
    simp only [hw11, hw22, hw12, hw21, zero_smul, add_zero, zero_add]
    ext σ ρ
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hB₁_tr : B₁.trace = 2 := by
    have htr_vv : ∀ v : (Fin (2 * 1 - 1 + 1) → Fin 2 × Fin 2) → ℂ,
        (Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ v := fun v ↦ by
      simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]
    rw [hB₁_eq, Matrix.trace_smul, Matrix.trace_add, htr_vv, htr_vv, hw11, hw22, smul_eq_mul]
    norm_num
  have hB₁_pow : ∀ t : ℕ, 1 ≤ t → (B₁ ^ t).trace = 2 := fun t ht ↦ by
    have hp : B₁ ^ t = B₁ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
      induction d with
      | zero => simp
      | succ d ih => rw [show d + 1 + 1 = (d + 1) + 1 by omega, pow_succ, ih (by omega), hB₁_sq]
    rw [hp, hB₁_tr]
  exact ⟨hEig, fun t ht ↦ ⟨hB₀_pow t ht, hB₁_pow t ht⟩⟩

/-- Erratum 16 (`eq:perturbativesymbols`, line 1015): the printed monomial sign `(-1)^{q + 1}`
ignores the `m` empty factors `[]`, giving `+1` instead of `-1` on `- [] [2]` at `n = 3`. -/
theorem erratum_eq_perturbativesymbols_sign :
    let Tbar : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 0]
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1 / 2]
    let e₀ : Fin 2 → ℂ := ![1, 0]
    let paperSignSum : ℂ :=
      ((pertScalarTerms 3).map fun (_, ms) ↦
        ((-1 : ℤ) ^ ((ms.filter (· ≠ [])).length + 1) : ℂ) *
          (ms.map (pertSymbol Tbar G e₀)).prod).sum
    ((1 : ℤ), [[1, 1]]) ∈ pertScalarTerms 3 ∧
      ((-1 : ℤ), [[2], []]) ∈ pertScalarTerms 3 ∧
      ((-1 : ℤ) ^ ((([[2], []] : List (List ℕ)).filter (· ≠ [])).length + 1)) ≠ (-1 : ℤ) ∧
      pertVal Tbar G e₀ 3 = (-1 / 4 : ℂ) ∧
      paperSignSum = (1 / 4 : ℂ) ∧
      pertVal Tbar G e₀ 3 ≠ paperSignSum := by
  intro Tbar G e₀ paperSignSum
  have hterms : pertScalarTerms 3 = [(1, [[1, 1]]), (-1, [[2], []])] := pertScalarTerms_three
  have hmem1 : ((1 : ℤ), [[1, 1]]) ∈ pertScalarTerms 3 := by rw [hterms]; simp
  have hmem2 : ((-1 : ℤ), [[2], []]) ∈ pertScalarTerms 3 := by rw [hterms]; simp
  have hsign_ne :
      ((-1 : ℤ) ^ ((([[2], []] : List (List ℕ)).filter (· ≠ [])).length + 1)) ≠ (-1 : ℤ) := by
    decide
  have hs_nil : pertSymbol Tbar G e₀ [] = 1 := by
    rw [pertSymbol_nil]
    simp [Tbar, e₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hs11 : pertSymbol Tbar G e₀ [1, 1] = 0 := by
    rw [pertSymbol_cons, symbolVec_cons, symbolVec_nil]
    simp [Tbar, G, e₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hs2 : pertSymbol Tbar G e₀ [2] = 1 / 4 := by
    have hG2 : G ^ 2 = !![(0 : ℂ), 0; 0, 1 / 4] := by
      rw [pow_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [pertSymbol_cons, symbolVec_nil, hG2]
    simp [Tbar, e₀, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  have hv3 : pertVal Tbar G e₀ 3 = (-1 / 4 : ℂ) := by
    rw [pertVal_three, hs11, hs_nil, hs2]
    norm_num
  have hpap : paperSignSum = (1 / 4 : ℂ) := by
    dsimp [paperSignSum]
    rw [hterms]
    simp [hs11, hs_nil, hs2]
  have hne : pertVal Tbar G e₀ 3 ≠ paperSignSum := by
    rw [hv3, hpap]
    norm_num
  exact ⟨hmem1, hmem2, hsign_ne, hv3, hpap, hne⟩

end Papers.arxiv_2402_19096
