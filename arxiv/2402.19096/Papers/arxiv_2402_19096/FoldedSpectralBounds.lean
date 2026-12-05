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

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2402_19096.WirePeeling

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Folded Transfer Spectral Bounds, Appendix B (`app:proofBtau`), and Theorem 1 (`eq:Bt`)

Proves Appendix B (`\rho(\mathcal{B}_{n,\tau}) < 1` and `eq:Btaut`), Theorem 1 (`eq:Bt`) via
two-sided wire peeling and Jordan normal form, and the `minimalGate` classification of
`arXiv:2402.19096v2` under standard Lean axioms.

## Source correspondence
- `arxiv_2.tex` (`arXiv:2402.19096v2`), Sec. 5
  (`sec:discussion`, Eqs. `eq:leftcondition`, `eq:rightcondition`, `eq:Bt`, `eq:Btaut`) and
  Appendix B (`app:proofBtau`).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex
open scoped Kronecker

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ### 1. Spectral Radius and Exponential Decay of `\mathcal{B}_{n,\tau}` (`app:proofBtau`) -/

theorem foldedTransferBTau_norm_sq_le (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (v : (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) → ℂ) :
    (star (foldedTransferBTau n τ hn hτ V W *ᵥ v) ⬝ᵥ
      (foldedTransferBTau n τ hn hτ V W *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  rw [foldedTransferBTau_def]
  exact mulVec_contraction_mul (foldedLayerVTau_norm_sq_le n τ hn hτ hV)
    (foldedLayerWTau_norm_sq_le n τ hn hτ hW) v

theorem foldedTransferBTau_no_unit_eigenvalue (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hnoV : ∀ c, ¬ SatisfiesLeftCondition (V c))
    (hnoW : ∀ c, ¬ SatisfiesLeftCondition (W c))
    {v : (Fin (2 * n - 1 + τ) → Fin 2 × Fin 2) → ℂ} {μ : ℂ}
    (hv : v ≠ 0) (hμ : 1 ≤ ‖μ‖) :
    foldedTransferBTau n τ hn hτ V W *ᵥ v ≠ μ • v := by
  have : NeZero τ := ⟨hτ.ne'⟩; intro heig
  have hμ1 : ‖μ‖ = 1 := le_antisymm (eigval_norm_le_one_of_contraction
    (foldedTransferBTau_norm_sq_le n τ hn hτ hV hW) hv heig) hμ
  set Vτ := foldedLayerVTau n τ hn hτ V; set Wτ := foldedLayerWTau n τ hn hτ W; set w := Wτ *ᵥ v
  have hVw : Vτ *ᵥ w = μ • v := by
    rw [Matrix.mulVec_mulVec]; simpa [Vτ, Wτ, foldedTransferBTau_def] using heig
  have hw_norm : normSq w = normSq v := (norm_eq_of_contraction_mul
    (foldedLayerVTau_norm_sq_le n τ hn hτ hV) (foldedLayerWTau_norm_sq_le n τ hn hτ hW)
    (by rw [← foldedTransferBTau_def, heig, normSq_smul, hμ1, one_pow, one_mul])).1
  have hcr : (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1 + τ)) ≠ ⟨2 * n - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have hpref := foldedLayer_peel_left_prefix hn (le_self_add : 2 * n - 1 ≤ 2 * n - 1 + τ)
    hV hW Vτ Wτ (liftTail n τ) (lift2 hcr (cornerBoundaryMat (W ⟨n - 1, by omega⟩)))
    (liftTail_mem_unitaryGroup n τ)
    (fun s hs ↦ liftTail_fixesWire n τ hs)
    (fun s hs ↦ fixesWire_lift2 hcr (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) _)
    (lift2_norm_sq_le hcr (cornerBoundaryMat_norm_sq_le (hW ⟨n - 1, by omega⟩)))
    (foldedLayerVTau_eq_list_prod n τ hn hτ V) (foldedLayerWTau_eq_list_prod n τ hn hτ W)
    hμ1 rfl hVw hw_norm (2 * n - 1) le_rfl (fun _ ↦ hnoV _)
    (fun _ _ _ ↦ hnoW _) (fun _ _ _ ↦ hnoV _)
  have hcn : normSq (lift2 hcr (cornerBoundaryMat (W ⟨n - 1, by omega⟩)) *ᵥ v) = normSq v := by
    have hdot := normSq_unitary (adjGateList_unitary n (N := 2 * n - 1 + τ) 0 (by omega)
      fun c ↦ hW ⟨c.1, by omega⟩) (lift2 hcr (cornerBoundaryMat (W ⟨n - 1, by omega⟩)) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← foldedLayerWTau_eq_list_prod n τ hn hτ W,
      show foldedLayerWTau n τ hn hτ W *ᵥ v = w from rfl, hw_norm] at hdot
    exact hdot.symm
  rcases (isCircWire_iff_split2 v hcr).mp (hpref (2 * n - 2) (by omega)).1 with ⟨f, hf⟩
  let A : _ → M2 := fun γ ↦ opToStateLinearEquiv.symm (f γ)
  have hA (a b γ) : v ((split2Equiv hcr).symm ((a, b), γ)) = circVec a * opToState (A γ) b := by
    rw [hf a b γ, ← opToStateLinearEquiv_apply]; simp [A]
  have h1 (γ) : (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
      (lift2 hcr (cornerBoundaryMat (W ⟨n - 1, by omega⟩)) *ᵥ v) ((split2Equiv hcr).symm (p, γ))) =
      cornerBoundaryMat (W ⟨n - 1, by omega⟩) *ᵥ fun q ↦ circVec q.1 * opToState (A γ) q.2 :=
    funext fun p ↦ by
      rw [lift2_def, kronReindex_one_left_mulVec]; congr 2; ext1 ⟨a, b⟩; exact hA a b γ
  have h2 (γ) : (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
      v ((split2Equiv hcr).symm (p, γ))) = fun q ↦ circVec q.1 * opToState (A γ) q.2 :=
    funext fun ⟨a, b⟩ ↦ hA a b γ
  rw [dotProduct_star_reindex_prod (split2Equiv hcr),
    dotProduct_star_reindex_prod (split2Equiv hcr) v] at hcn
  simp_rw [h1, h2] at hcn
  obtain ⟨σ, hσ⟩ : ∃ σ, v σ ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
  have hA0 : A (split2Equiv hcr σ).2 ≠ 0 := fun h0 ↦ hσ (by
    have h := hA (split2Equiv hcr σ).1.1 (split2Equiv hcr σ).1.2 (split2Equiv hcr σ).2
    rw [Equiv.symm_apply_apply, h0, show opToState (0 : M2) (split2Equiv hcr σ).1.2 = 0 by
      rcases (split2Equiv hcr σ).1.2 with ⟨_, _⟩; simp, mul_zero] at h; exact h)
  exact hnoW ⟨n - 1, by omega⟩ (cornerBoundaryMat_norm_eq_circVec_opToState (hW ⟨n - 1, by omega⟩)
    hA0 (eq_of_sum_le_of_sum_eq (fun γ ↦ cornerBoundaryMat_norm_sq_le (hW ⟨n - 1, by omega⟩) _)
    hcn (split2Equiv hcr σ).2)).2.2.1

private lemma matrix_jnf_spectral_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ),
      (∀ i, 0 < r i) ∧ (∑ i, r i = Fintype.card ι) ∧
      (∀ i, ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = μ i • v) ∧
      (∀ t : ℕ, (M ^ t).trace = ∑ i : Fin p, (r i : ℂ) * (μ i) ^ t) ∧
      (∀ (ν : ℂ) (m : ℕ), (∑ i with μ i = ν, min m (r i)) = Module.finrank ℂ
        (LinearMap.ker (((M - algebraMap ℂ (Matrix ι ι ℂ) ν) ^ m).mulVecLin))) := by
  classical
  let N := Fintype.card ι; let e : ι ≃ Fin N := Fintype.equivFin ι
  let M' : Matrix (Fin N) (Fin N) ℂ := Matrix.reindexAlgEquiv ℂ ℂ e M
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix M'
  refine ⟨p, r, μ, hr, hsum, fun i ↦ ?_, fun t ↦ ?_, fun ν m ↦ ?_⟩
  · obtain ⟨u, hu⟩ := ((hsim.hasEigenvalue_iff (μ i)).mpr
      ((Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ i)).mpr
        ⟨i, rfl⟩)).exists_hasEigenvector
    refine ⟨u ∘ e, fun h0 ↦ hu.2 (funext fun k ↦ by simpa using congr_fun h0 (e.symm k)),
      funext fun x ↦ ?_⟩
    have hk := congr_fun hu.apply_eq_smul (e x)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M', Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Pi.smul_apply,
      smul_eq_mul] at hk
    change (∑ y, M x y * u (e y)) = μ i * u (e x)
    rw [← hk]; simpa using (e.symm.sum_comp fun y ↦ M x y * u (e y)).symm
  · have htr1 : (M ^ t).trace = (M' ^ t).trace := by
      rw [show M' ^ t = (M ^ t).reindex e e by simpa [M', Matrix.coe_reindexAlgEquiv] using
        (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) M t).symm, Matrix.trace, Matrix.trace]
      exact (e.symm.sum_comp fun x ↦ (M ^ t) x x).symm
    have htr3 : ((Matrix.jordanNormalMatrix r μ hsum) ^ t).trace =
        ∑ i : Fin p, (r i : ℂ) * (μ i) ^ t := by
      rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow, Matrix.trace,
        ← (finSigmaFinEquiv.trans (finCongr hsum)).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiag (j : Fin (r i)) : (Matrix.sigmaBlockDiag r hsum fun k ↦
          (Matrix.upperJordanBlock (r k) (μ k)) ^ t).diag
          (finSigmaFinEquiv.trans (finCongr hsum) ⟨i, j⟩) = (μ i) ^ t := by
        change Matrix.sigmaBlockDiag r hsum (fun k ↦ (Matrix.upperJordanBlock (r k) (μ k)) ^ t)
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩)) = (μ i) ^ t
        rw [Matrix.sigmaBlockDiag_apply_same, Matrix.upperJordanBlock_pow_apply]; simp
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [htr1, (hsim.pow t).trace_eq, htr3]
  · let B := (M - algebraMap ℂ (Matrix ι ι ℂ) ν) ^ m
    have hB : (M' - algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) ν) ^ m = B.reindex e e := by
      rw [← AlgEquiv.commutes (Matrix.reindexAlgEquiv ℂ ℂ e) ν, ← map_sub, ← map_pow]; rfl
    let Φ : (ι → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
      { toFun := (· ∘ e.symm), invFun := (· ∘ e), left_inv := fun _ ↦ funext fun _ ↦ by simp,
        right_inv := fun _ ↦ funext fun _ ↦ by simp,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hmul (v : ι → ℂ) : (B.reindex e e) *ᵥ (Φ v) = Φ (B *ᵥ v) := funext fun k ↦
      e.symm.sum_comp fun x ↦ B (e.symm k) x * v x
    let Ψ : LinearMap.ker B.mulVecLin ≃ₗ[ℂ] LinearMap.ker ((B.reindex e e).mulVecLin) :=
      { toFun := fun v ↦ ⟨Φ v.1, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul,
          show B *ᵥ v.1 = 0 from LinearMap.mem_ker.mp v.2]; rfl⟩,
        invFun := fun u ↦ ⟨Φ.symm u.1, by
          have hu0 : (B.reindex e e) *ᵥ u.1 = 0 := LinearMap.mem_ker.mp u.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          exact Φ.injective (by rw [← hmul, Φ.apply_symm_apply, hu0, map_zero])⟩,
        left_inv := fun v ↦ Subtype.ext (Φ.symm_apply_apply v.1),
        right_inv := fun u ↦ Subtype.ext (Φ.apply_symm_apply u.1),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [(Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν m).symm.trans
      (hsim.finrank_ker_sub_pow_eq ν m).symm, hB, ← Ψ.finrank_eq]

private lemma sum_smul_pow_exp_decay {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (S : Finset (Fin p)) (hμ : ∀ k ∈ S, ‖μ k‖ < 1) :
    ∃ (C β : ℝ), 0 ≤ C ∧ 0 < β ∧
      ∀ t : ℕ, ‖∑ k ∈ S, (r k : ℂ) * (μ k) ^ t‖ ≤ C * Real.exp (-β * t) := by
  by_cases hS : S.Nonempty
  · let r₀ := max (S.sup' hS (fun k ↦ ‖μ k‖)) (1 / 2)
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hr₀_lt : r₀ < 1 := max_lt ((Finset.sup'_lt_iff hS).mpr hμ) (by norm_num)
    refine ⟨∑ k ∈ S, (r k : ℝ), -Real.log r₀, Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _,
      neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt), fun t ↦ ?_⟩
    rw [show Real.exp (-(-Real.log r₀) * t) = r₀ ^ t by
        rw [neg_neg, Real.exp_mul, Real.exp_log hr₀_pos, Real.rpow_natCast], Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((Finset.le_sup' (fun j ↦ ‖μ j‖) hk).trans (le_max_left _ _)) t) (Nat.cast_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
    exact ⟨0, 1, le_rfl, zero_lt_one, fun t ↦ by simp⟩

theorem foldedTransferBTau_eigenvalues_lt_one (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hnoV : ∀ c, ¬ SatisfiesLeftCondition (V c))
    (hnoW : ∀ c, ¬ SatisfiesLeftCondition (W c))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (foldedTransferBTau n τ hn hτ V W).mulVecLin μ) :
    ‖μ‖ < 1 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector; by_contra hge; push Not at hge
  exact foldedTransferBTau_no_unit_eigenvalue n τ hn hτ hV hW hnoV hnoW hv.2 hge hv.apply_eq_smul

theorem foldedTransferBTau_trace_pow_exp_decay (n τ : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hnoV : ∀ c, ¬ SatisfiesLeftCondition (V c))
    (hnoW : ∀ c, ¬ SatisfiesLeftCondition (W c)) :
    ∃ (C β : ℝ), 0 ≤ C ∧ 0 < β ∧
      ∀ t : ℕ, ‖((foldedTransferBTau n τ hn hτ V W ^ t).trace)‖ ≤ C * Real.exp (-β * t) := by
  obtain ⟨p, r, μ, _, _, heig, htr, _⟩ :=
    matrix_jnf_spectral_data (foldedTransferBTau n τ hn hτ V W)
  obtain ⟨C, β, hC, hβ, hdec⟩ := sum_smul_pow_exp_decay r μ Finset.univ fun k _ ↦ by
    obtain ⟨v, hv, hev⟩ := heig k; by_contra hge; push Not at hge
    exact foldedTransferBTau_no_unit_eigenvalue n τ hn hτ hV hW hnoV hnoW hv hge hev
  exact ⟨C, β, hC, hβ, fun t ↦ by simpa only [htr t] using hdec t⟩

/-! ### 2. Kos–Prosen–Bertini Theorem 1 (`eq:Bt`) for `\mathcal{B}_{n, 0}` -/

/-- Spatial sequence of the `2n` two-qubit gates
`(V_0, W_0, V_1, W_1, \dots, V_{n-1}, W_{n-1})` in `\mathcal{B}_{n, 0}`. -/
def gateSeq (n : ℕ) (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Fin (2 * n) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x ↦ if x.1 % 2 = 0 then V ⟨x.1 / 2, by omega⟩ else W ⟨x.1 / 2, by omega⟩

theorem gateSeq_def (n : ℕ) (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    gateSeq n V W =
      fun x ↦ if x.1 % 2 = 0 then V ⟨x.1 / 2, by omega⟩ else W ⟨x.1 / 2, by omega⟩ := by rfl

@[simp]
theorem gateSeq_even (n : ℕ) (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c : ℕ) (hc : 2 * c < 2 * n) :
    gateSeq n V W ⟨2 * c, hc⟩ = V ⟨c, by omega⟩ := by simp [gateSeq]

@[simp]
theorem gateSeq_odd (n : ℕ) (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c : ℕ) (hc : 2 * c + 1 < 2 * n) :
    gateSeq n V W ⟨2 * c + 1, hc⟩ = W ⟨c, by omega⟩ := by
  simp [gateSeq, show (2 * c + 1) / 2 = c by omega]

theorem foldedTransferBZero_norm_sq_le (n : ℕ) (hn : 0 < n)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (v : (Fin (2 * n - 1) → Fin 2 × Fin 2) → ℂ) :
    (star (foldedTransferBZero n hn V W *ᵥ v) ⬝ᵥ
      (foldedTransferBZero n hn V W *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  rw [foldedTransferBZero_def]; exact mulVec_contraction_mul
    (foldedLayerV0_norm_sq_le n hn hV) (foldedLayerW0_norm_sq_le n hn hW) v

theorem foldedTransferBZero_mulVec_circTensorVec (n : ℕ) (hn : 0 < n)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    foldedTransferBZero n hn V W *ᵥ circTensorVec (2 * n - 1) = circTensorVec (2 * n - 1) ∧
      (foldedTransferBZero n hn V W)ᴴ *ᵥ circTensorVec (2 * n - 1) =
        circTensorVec (2 * n - 1) := by
  have hstep {V' W' : Fin n → M4} (hV' : ∀ c, V' c ∈ Matrix.unitaryGroup _ ℂ)
      (hW' : ∀ c, W' c ∈ Matrix.unitaryGroup _ ℂ) :
      foldedLayerV0 n hn V' *ᵥ circTensorVec (2 * n - 1) = circTensorVec (2 * n - 1) ∧
        foldedLayerW0 n hn W' *ᵥ circTensorVec (2 * n - 1) = circTensorVec (2 * n - 1) :=
    ⟨by rw [foldedLayerV0_eq_list_prod, ← Matrix.mulVec_mulVec, adjGateList_mulVec_circTensorVec n 1
        (by omega) fun c ↦ hV' _, isCircWire_lift1_mulVec ⟨0, by omega⟩
        (leftBoundaryMat_mulVec_circVec (hV' ⟨0, hn⟩)).1 (isCircWire_circTensorVec _ _)],
      by rw [foldedLayerW0_eq_list_prod, ← Matrix.mulVec_mulVec, isCircWire_lift1_mulVec
        ⟨2 * n - 2, by omega⟩ (rightBoundaryMat_mulVec_circVec (hW' ⟨n - 1, by omega⟩)).1
        (isCircWire_circTensorVec _ _), adjGateList_mulVec_circTensorVec n 0 (by omega)
        fun c ↦ hW' _]⟩
  have hV_conj : (foldedLayerV0 n hn V)ᴴ = foldedLayerV0 n hn (fun c ↦ (V c)ᴴ) := by
    ext _ _; simp only [Matrix.conjTranspose_apply, foldedLayerV0_apply, star_mul, star_prod]
    rw [mul_comm, ← leftBoundaryMat_conjTranspose, Matrix.conjTranspose_apply]
    congr 1; exact Finset.prod_congr rfl fun c _ ↦ by
      rw [← foldedTwoQubitGate_conjTranspose, Matrix.conjTranspose_apply]
  have hW_conj : (foldedLayerW0 n hn W)ᴴ = foldedLayerW0 n hn (fun c ↦ (W c)ᴴ) := by
    ext _ _; simp only [Matrix.conjTranspose_apply, foldedLayerW0_apply, star_mul, star_prod]
    rw [mul_comm, ← rightBoundaryMat_conjTranspose, Matrix.conjTranspose_apply]
    congr 1; exact Finset.prod_congr rfl fun c _ ↦ by
      rw [← foldedTwoQubitGate_conjTranspose, Matrix.conjTranspose_apply]
  have h1 := hstep hV hW
  have h2 := hstep (fun c ↦ by simpa only [star_eq_conjTranspose] using Unitary.star_mem (hV c))
    (fun c ↦ by simpa only [star_eq_conjTranspose] using Unitary.star_mem (hW c))
  exact ⟨by rw [foldedTransferBZero_def, ← Matrix.mulVec_mulVec, h1.2, h1.1],
    by rw [foldedTransferBZero_def, Matrix.conjTranspose_mul, hV_conj, hW_conj,
      ← Matrix.mulVec_mulVec, h2.1, h2.2]⟩

theorem foldedTransferBZero_no_perp_unit_eigenvalue (n : ℕ) (hn : 0 < n)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hno : ¬ ∃ x y : Fin (2 * n), x ≤ y ∧
      SatisfiesLeftCondition (gateSeq n V W x) ∧
      SatisfiesRightCondition (gateSeq n V W y))
    {v : (Fin (2 * n - 1) → Fin 2 × Fin 2) → ℂ} {μ : ℂ}
    (hv : v ≠ 0) (hμ : 1 ≤ ‖μ‖) (hperp : star (circTensorVec (2 * n - 1)) ⬝ᵥ v = 0) :
    foldedTransferBZero n hn V W *ᵥ v ≠ μ • v := by
  intro heig
  have hμ1 : ‖μ‖ = 1 := le_antisymm (eigval_norm_le_one_of_contraction
    (foldedTransferBZero_norm_sq_le n hn hV hW) hv heig) hμ
  set V0 := foldedLayerV0 n hn V; set W0 := foldedLayerW0 n hn W; set w := W0 *ᵥ v
  have hVw : V0 *ᵥ w = μ • v := by
    rw [foldedTransferBZero_def] at heig; simpa [V0, W0, w, Matrix.mulVec_mulVec] using heig
  have hw_norm : normSq w = normSq v := (norm_eq_of_contraction_mul
    (foldedLayerV0_norm_sq_le n hn hV) (foldedLayerW0_norm_sq_le n hn hW)
    (by rw [← foldedTransferBZero_def, heig, normSq_smul, hμ1, one_pow, one_mul])).1
  have hleft_prefix (B : ℕ) (hB : B ≤ 2 * n - 1)
      (hp : ∀ (k : ℕ) (_ : k < B), ¬ SatisfiesLeftCondition (gateSeq n V W ⟨k, by omega⟩)) :
      ∀ (k : ℕ) (_ : k < B), IsCircWire v ⟨k, by omega⟩ ∧ IsCircWire w ⟨k, by omega⟩ :=
    foldedLayer_peel_left_prefix hn le_rfl hV hW V0 W0 1
      (lift1 ⟨2 * n - 2, by omega⟩ (rightBoundaryMat (W ⟨n - 1, by omega⟩)))
      (Submonoid.one_mem _) (fun _ _ ↦ fixesWire_one _)
      (fun _ _ ↦ fixesWire_lift1 (by simp [Fin.ext_iff]; omega) _)
      (lift1_norm_sq_le _ (rightBoundaryMat_norm_sq_le (hW ⟨n - 1, by omega⟩)))
      ((foldedLayerV0_eq_list_prod n hn V).trans (Matrix.mul_one _).symm)
      (foldedLayerW0_eq_list_prod n hn W) hμ1 rfl hVw hw_norm B hB
      (fun h0 ↦ by have h := hp 0 h0; rwa [show (⟨0, by omega⟩ : Fin (2 * n)) =
        ⟨2 * 0, by omega⟩ from rfl, gateSeq_even] at h)
      (fun k hk _ ↦ by have h := hp (k + 1) hk; rwa [show (⟨k + 1, by omega⟩ : Fin (2 * n)) =
        ⟨2 * (k / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega), gateSeq_odd] at h)
      (fun k hk _ ↦ by have h := hp (k + 1) hk; rwa [show (⟨k + 1, by omega⟩ : Fin (2 * n)) =
        ⟨2 * (k / 2 + 1), by omega⟩ from Fin.ext (by dsimp; omega), gateSeq_even] at h)
  have hright_base (hnoR : ¬ SatisfiesRightCondition (gateSeq n V W ⟨2 * n - 1, by omega⟩)) :
      IsCircWire v ⟨2 * n - 2, by omega⟩ ∧ IsCircWire w ⟨2 * n - 2, by omega⟩ := by
    have hnoW : ¬ SatisfiesRightCondition (W ⟨n - 1, by omega⟩) := by
      rwa [show (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) = ⟨2 * (n - 1) + 1, by omega⟩ from
        Fin.ext (by dsimp; omega), gateSeq_odd] at hnoR
    let sL : Fin (2 * n - 1) := ⟨2 * n - 2, by omega⟩
    exact peel_right_base sL (hW ⟨n - 1, by omega⟩) hnoW
      (adjGateList n (N := 2 * n - 1) 0 (by omega) fun c ↦ W ⟨c.1, by omega⟩)
      (adjGateList_fixesWire n 0 (by omega) _ (.inr (by dsimp [sL]; omega)))
      (normSq_unitary (adjGateList_unitary n 0 (by omega) fun c ↦ hW _))
      (by rw [Matrix.mulVec_mulVec, ← foldedLayerW0_eq_list_prod n hn W]) hw_norm
  have hright_step (k : ℕ) (hk : k + 1 ≤ 2 * n - 2) (hv1 : IsCircWire v ⟨k + 1, by omega⟩)
      (hw1 : IsCircWire w ⟨k + 1, by omega⟩)
      (hno1 : ¬ SatisfiesRightCondition (gateSeq n V W ⟨k + 1, by omega⟩)) :
      IsCircWire v ⟨k, by omega⟩ ∧ IsCircWire w ⟨k, by omega⟩ := by
    let c : Fin (n - 1) := ⟨k / 2, by omega⟩
    by_cases hpar : k % 2 = 0
    · have hnoW : ¬ SatisfiesRightCondition (W ⟨c.1, by omega⟩) := by
        rwa [show (⟨k + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * c.1 + 1, by omega⟩ from
          Fin.ext (by dsimp [c]; omega), gateSeq_odd] at hno1
      obtain ⟨R, hWeq, hRp, hRq, hRle⟩ := foldedLayerW_extract_aux (N := 2 * n - 1) le_rfl hW
        (lift1 ⟨2 * n - 2, by omega⟩ (rightBoundaryMat (W ⟨n - 1, by omega⟩)))
        (fun _ _ ↦ fixesWire_lift1 (by simp [Fin.ext_iff]; omega) _)
        (lift1_norm_sq_le _ (rightBoundaryMat_norm_sq_le (hW ⟨n - 1, by omega⟩))) c
      have hs := peel_step_right _ (hW ⟨c.1, by omega⟩) hnoW W0 R
        ((foldedLayerW0_eq_list_prod n hn W).trans hWeq) hRp hRq hRle (c := 1) (by norm_num)
        (by simp [w]) hw_norm.symm (isCircWire_congr (by dsimp [c]; omega) hv1)
        (isCircWire_congr (by dsimp [c]; omega) hw1)
      exact ⟨isCircWire_congr (by dsimp [c]; omega) hs.1,
        isCircWire_congr (by dsimp [c]; omega) hs.2⟩
    · have hnoV : ¬ SatisfiesRightCondition (V ⟨c.1 + 1, by omega⟩) := by
        rwa [show (⟨k + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * (c.1 + 1), by omega⟩ from
          Fin.ext (by dsimp [c]; omega), gateSeq_even] at hno1
      obtain ⟨R, hVeq, hRp, hRq, hRle⟩ := foldedLayerV_extract_aux (N := 2 * n - 1) hn le_rfl hV c
      have hs := peel_step_right _ (hV ⟨c.1 + 1, by omega⟩) hnoV V0 R
        ((foldedLayerV0_eq_list_prod n hn V).trans hVeq) hRp hRq hRle hμ1 hVw hw_norm
        (isCircWire_congr (by dsimp [c]; omega) hw1) (isCircWire_congr (by dsimp [c]; omega) hv1)
      exact ⟨isCircWire_congr (by dsimp [c]; omega) hs.2,
        isCircWire_congr (by dsimp [c]; omega) hs.1⟩
  have hall_circ : ∀ j : Fin (2 * n - 1), IsCircWire v j := by
    classical
    let S := Finset.univ.filter fun x : Fin (2 * n) ↦ SatisfiesLeftCondition (gateSeq n V W x)
    by_cases hS : S.Nonempty
    · let m := S.min' hS
      have hno_ge (y : Fin (2 * n)) (hmy : m ≤ y) : ¬ SatisfiesRightCondition (gateSeq n V W y) :=
        fun hyR ↦ hno ⟨m, y, hmy, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, hyR⟩
      have hpref := hleft_prefix m.1 (by omega) fun k hk hxL ↦ lt_irrefl (⟨k, by omega⟩ :
        Fin (2 * n)) (lt_of_lt_of_le (Fin.lt_def.mpr hk)
          (Finset.min'_le S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩)))
      have hsuf : ∀ d : ℕ, d ≤ 2 * n - 2 → m.1 ≤ 2 * n - 2 - d →
          IsCircWire v ⟨2 * n - 2 - d, by omega⟩ ∧ IsCircWire w ⟨2 * n - 2 - d, by omega⟩ := by
        intro d; induction d with
        | zero =>
          intro _ _; simpa using hright_base
            (hno_ge ⟨2 * n - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)))
        | succ d ih =>
          intro hd hm; have hlt : 2 * n - 2 - (d + 1) + 1 = 2 * n - 2 - d := by omega
          obtain ⟨hv1, hw1⟩ := ih (by omega) (by omega)
          exact hright_step (2 * n - 2 - (d + 1)) (by omega) (isCircWire_congr hlt.symm hv1)
            (isCircWire_congr hlt.symm hw1) (hno_ge _ (Fin.le_def.mpr (by dsimp; omega)))
      intro ⟨j, hj⟩; by_cases hjm : j < m.1
      · exact (hpref j hjm).1
      · exact isCircWire_congr (by dsimp; omega) (hsuf (2 * n - 2 - j) (by omega) (by omega)).1
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact fun ⟨j, hj⟩ ↦ (hleft_prefix (2 * n - 1) le_rfl (fun k _ hx ↦ by
        have hxS : (⟨k, by omega⟩ : Fin (2 * n)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [hS] at hxS; exact Finset.notMem_empty _ hxS) j hj).1
  obtain ⟨c, hc⟩ := eq_smul_circTensorVec_of_forall_isCircWire hall_circ
  rw [hc, dotProduct_smul, smul_eq_mul, star_circTensorVec_dotProduct, mul_one] at hperp
  rw [hc, hperp, zero_smul] at hv; exact hv rfl

theorem foldedTransferBZero_finrank_ker_sub_one_sq (n : ℕ) (hn : 0 < n)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hno : ¬ ∃ x y : Fin (2 * n), x ≤ y ∧
      SatisfiesLeftCondition (gateSeq n V W x) ∧
      SatisfiesRightCondition (gateSeq n V W y)) :
    Module.finrank ℂ (LinearMap.ker ((foldedTransferBZero n hn V W - 1).mulVecLin)) = 1 ∧
      Module.finrank ℂ
        (LinearMap.ker (((foldedTransferBZero n hn V W - 1) ^ 2).mulVecLin)) = 1 := by
  let B := foldedTransferBZero n hn V W; let u := circTensorVec (2 * n - 1)
  obtain ⟨hBu, hBdu⟩ := foldedTransferBZero_mulVec_circTensorVec n hn hV hW
  have hker1 : LinearMap.ker ((B - 1).mulVecLin) = ℂ ∙ u := by
    refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hv
      let vp := v - (star u ⬝ᵥ v) • u
      have hvp0 : vp = 0 := by
        by_contra hne
        refine foldedTransferBZero_no_perp_unit_eigenvalue n hn hV hW hno (μ := 1) hne
          (by norm_num) (by simp [vp, dotProduct_sub, dotProduct_smul,
            star_circTensorVec_dotProduct, u]) ?_
        dsimp [vp]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, show B *ᵥ v = v from hv,
          show B *ᵥ u = u from hBu, one_smul]
      rw [sub_eq_zero.mp hvp0]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec, hBu, sub_self]
  have hdim1 : Module.finrank ℂ (LinearMap.ker ((B - 1).mulVecLin)) = 1 := by
    rw [hker1, finrank_span_singleton (circTensorVec_ne_zero _)]
  have hker2 : LinearMap.ker (((B - 1) ^ 2).mulVecLin) = LinearMap.ker ((B - 1).mulVecLin) := by
    refine le_antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, pow_two, ← Matrix.mulVec_mulVec] at hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker1 ▸ (show (B - 1) *ᵥ v ∈
        LinearMap.ker ((B - 1).mulVecLin) from by rw [LinearMap.mem_ker]; exact hv))
      have hdot1 : star u ⬝ᵥ ((B - 1) *ᵥ v) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_mulVec_star, hBdu,
          sub_self]
      have hdot2 : star u ⬝ᵥ (c • u) = c := by
        rw [dotProduct_smul, smul_eq_mul, star_circTensorVec_dotProduct, mul_one]
      rw [hc, hdot1] at hdot2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hc, ← hdot2,
        zero_smul]
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      rw [pow_two, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact ⟨hdim1, by rw [hker2, hdim1]⟩

theorem foldedTransferBZero_trace_pow_exp_decay (n : ℕ) (hn : 0 < n)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hno : ¬ ∃ x y : Fin (2 * n), x ≤ y ∧
      SatisfiesLeftCondition (gateSeq n V W x) ∧
      SatisfiesRightCondition (gateSeq n V W y)) :
    ∃ (C β : ℝ), 0 ≤ C ∧ 0 < β ∧
      ∀ t : ℕ, ‖((foldedTransferBZero n hn V W ^ t).trace) - 1‖ ≤ C * Real.exp (-β * t) := by
  let B := foldedTransferBZero n hn V W
  obtain ⟨p, r, μ, hr, _, heig, htr, hker⟩ := matrix_jnf_spectral_data B
  obtain ⟨hdim1, hdim2⟩ := foldedTransferBZero_finrank_ker_sub_one_sq n hn hV hW hno
  have h1 : (∑ i with μ i = 1, min 1 (r i)) = 1 := by
    have hk := hker 1 1; rw [map_one, pow_one] at hk; exact hk.trans hdim1
  have h2 : (∑ i with μ i = 1, min 2 (r i)) = 1 := by
    have hk := hker 1 2; rw [map_one] at hk; exact hk.trans hdim2
  have hcard : (Finset.univ.filter fun i ↦ μ i = 1).card = 1 := by
    rw [Finset.card_eq_sum_ones]
    simpa [fun i ↦ show min 1 (r i) = 1 from by have := hr i; omega] using h1
  obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp hcard
  have hi₁_mem : μ i₁ = 1 := (Finset.mem_filter.mp
    (show i₁ ∈ Finset.univ.filter (fun i ↦ μ i = 1) from
      hi₁_eq ▸ Finset.mem_singleton_self i₁)).2
  have huniq (i : Fin p) : μ i = 1 ↔ i = i₁ := ⟨fun h ↦ by
    have hm : i ∈ Finset.univ.filter (fun j ↦ μ j = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    simpa [hi₁_eq] using hm, by rintro rfl; exact hi₁_mem⟩
  have hr1 : r i₁ = 1 := by
    have hsum2 : (∑ i with μ i = 1, min 2 (r i)) = min 2 (r i₁) := by
      rw [hi₁_eq, Finset.sum_singleton]
    rw [hsum2] at h2; have := hr i₁; omega
  have hlt : ∀ k ∈ Finset.univ.erase i₁, ‖μ k‖ < 1 := fun k hk ↦ by
    have hμne1 : μ k ≠ 1 := fun h ↦ (Finset.mem_erase.mp hk).1 ((huniq k).mp h)
    obtain ⟨v, hv, hev⟩ := heig k; by_contra hge; push Not at hge
    have hdot : star (circTensorVec (2 * n - 1)) ⬝ᵥ v =
        μ k * (star (circTensorVec (2 * n - 1)) ⬝ᵥ v) := by
      conv_lhs =>
        rw [show star (circTensorVec (2 * n - 1)) =
            star (Bᴴ *ᵥ circTensorVec (2 * n - 1)) by
          rw [(foldedTransferBZero_mulVec_circTensorVec n hn hV hW).2]]
      rw [← dotProduct_mulVec_star, hev, dotProduct_smul, smul_eq_mul]
    have hperp : star (circTensorVec (2 * n - 1)) ⬝ᵥ v = 0 :=
      (mul_eq_zero.mp (by linear_combination -hdot :
        (μ k - 1) * (star (circTensorVec (2 * n - 1)) ⬝ᵥ v) = 0)).resolve_left
        (sub_ne_zero.mpr hμne1)
    exact foldedTransferBZero_no_perp_unit_eigenvalue n hn hV hW hno hv hge hperp hev
  obtain ⟨C, β, hC, hβ, hdec⟩ := sum_smul_pow_exp_decay r μ (Finset.univ.erase i₁) hlt
  refine ⟨C, β, hC, hβ, fun t ↦ ?_⟩
  rw [show (B ^ t).trace - 1 = ∑ k ∈ Finset.univ.erase i₁, (r k : ℂ) * (μ k) ^ t by
    rw [htr t, ← Finset.add_sum_erase Finset.univ (fun k ↦ (r k : ℂ) * (μ k) ^ t)
      (Finset.mem_univ i₁), hr1, hi₁_mem]; simp]
  exact hdec t

/-! ### 3. Classification of `minimalGate` under Left and Right Conditions -/

theorem minimalGate_pi_div_four_satisfiesLeftRight :
    SatisfiesLeftCondition (minimalGate (Real.pi / 4) (Real.pi / 4)) ∧
      SatisfiesRightCondition (minimalGate (Real.pi / 4) (Real.pi / 4)) := by
  have hId : minimalGate (Real.pi / 4) (Real.pi / 4) = 1 := by
    rw [minimalGate_def, twoQubitGate_def, show (∑ k : Fin 3,
      ((![Real.pi / 4 - Real.pi / 4, Real.pi / 4 - Real.pi / 4, 0] k : ℂ)) • xxCoupling k) =
      0 from by simp [Fin.sum_univ_three], smul_zero, NormedSpace.exp_zero]
  exact ⟨satisfiesLeftCondition_iff.mpr ⟨pauliMat 0, pauliMat 0, pauli0_ne_smul_one, by simp [hId]⟩,
    satisfiesRightCondition_iff.mpr ⟨pauliMat 0, pauliMat 0, pauli0_ne_smul_one, by simp [hId]⟩⟩

private lemma minimalGate_eq (ε₁ ε₂ : ℝ) :
    let c₁ : ℂ := Complex.cos (ε₁ - ε₂); let s₁ : ℂ := -I * Complex.sin (ε₁ - ε₂)
    let c₂ : ℂ := Complex.sin (ε₁ + ε₂); let s₂ : ℂ := I * Complex.cos (ε₁ + ε₂)
    minimalGate ε₁ ε₂ = Matrix.of fun p q : Fin 2 × Fin 2 ↦
      if p = q then (if p.1 = p.2 then c₁ else c₂)
      else if p.1 ≠ q.1 ∧ p.2 ≠ q.2 then (if p.1 = p.2 then s₁ else s₂) else 0 := by
  intro c₁ s₁ c₂ s₂
  let Pval : M4 := Matrix.of fun p q ↦
    if p = (0, 0) ∧ q = (0, 0) ∨ p = (0, 0) ∧ q = (0, 1) ∨ p = (1, 1) ∧ q = (0, 0) ∨
      p = (0, 1) ∧ q = (1, 0) ∨ p = (0, 1) ∧ q = (1, 1) ∨ p = (1, 0) ∧ q = (1, 0) then 1
    else if p = (1, 1) ∧ q = (0, 1) ∨ p = (1, 0) ∧ q = (1, 1) then -1 else 0
  let Pinv : M4 := (1 / 2 : ℂ) • Pvalᴴ
  have ⟨hvi, hiv⟩ : Pval * Pinv = 1 ∧ Pinv * Pval = 1 := by
    constructor <;> (ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;>
      fin_cases j₂ <;> (simp only [Pinv, Pval, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.one_apply]; norm_num))
  let U : M4ˣ := ⟨Pval, Pinv, hvi, hiv⟩
  let θ₁ : ℂ := Real.pi / 4 - ε₁; let θ₂ : ℂ := Real.pi / 4 - ε₂
  let d : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then I * (θ₁ - θ₂) else if p = (0, 1) then
    -(I * (θ₁ - θ₂)) else if p = (1, 0) then I * (θ₁ + θ₂) else -(I * (θ₁ + θ₂))
  have hH_diag : I • ∑ k : Fin 3, ((![Real.pi / 4 - ε₁, Real.pi / 4 - ε₂, 0] k : ℂ)) •
      xxCoupling k = U.val * Matrix.diagonal d * U.inv := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      (simp only [U, Pval, Pinv, d, θ₁, θ₂, Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Fintype.sum_prod_type, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; simp [pauliMat_def, TauCeti.pauli_apply]) <;> ring
  have hexp : minimalGate ε₁ ε₂ = U.val * Matrix.diagonal (fun p ↦ Complex.exp (d p)) * U.inv := by
    rw [minimalGate_def, twoQubitGate_def, hH_diag]
    change NormedSpace.exp (U * Matrix.diagonal d * U⁻¹) = _
    rw [Matrix.exp_units_conj U, Matrix.exp_diagonal, show (NormedSpace.exp d :
      Fin 2 × Fin 2 → ℂ) = fun p ↦ Complex.exp (d p) from
      funext fun p ↦ by rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]]; rfl
  have he1p : Complex.exp (I * (θ₁ - θ₂)) = c₁ + s₁ := by
    rw [show I * (θ₁ - θ₂) = (-(ε₁ - ε₂ : ℂ)) * I by dsimp [θ₁, θ₂]; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; dsimp [c₁, s₁]; ring
  have he1m : Complex.exp (-(I * (θ₁ - θ₂))) = c₁ - s₁ := by
    rw [show -(I * (θ₁ - θ₂)) = (ε₁ - ε₂ : ℂ) * I by dsimp [θ₁, θ₂]; ring, Complex.exp_mul_I]
    dsimp [c₁, s₁]; ring
  have he2p : Complex.exp (I * (θ₁ + θ₂)) = c₂ + s₂ := by
    rw [show I * (θ₁ + θ₂) = (Real.pi / 2 - (ε₁ + ε₂) : ℂ) * I by dsimp [θ₁, θ₂]; ring,
      Complex.exp_mul_I, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub]
    dsimp [c₂, s₂]; ring
  have he2m : Complex.exp (-(I * (θ₁ + θ₂))) = c₂ - s₂ := by
    rw [show -(I * (θ₁ + θ₂)) = (-(Real.pi / 2 - (ε₁ + ε₂) : ℂ)) * I by dsimp [θ₁, θ₂]; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two_sub,
      Complex.sin_pi_div_two_sub]; dsimp [c₂, s₂]; ring
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [hexp]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [U, Pval, Pinv, d, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
      he1p, he1m, he2p, he2m] <;> ring

theorem minimalGate_fails_left_right_condition {ε₁ ε₂ : ℝ}
    (h1 : Real.cos (2 * ε₁) ≠ 0) (h2 : Real.cos (2 * ε₂) ≠ 0)
    {u v : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hv : v ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ¬ SatisfiesLeftCondition (minimalGate ε₁ ε₂ * (u ⊗ₖ v)) ∧
      ¬ SatisfiesRightCondition (minimalGate ε₁ ε₂ * (u ⊗ₖ v)) := by
  rw [satisfiesLeftCondition_mul_kronecker_iff hu hv,
    satisfiesRightCondition_mul_kronecker_iff hu hv]
  let U := minimalGate ε₁ ε₂
  change ¬ SatisfiesLeftCondition U ∧ ¬ SatisfiesRightCondition U
  let c₁ : ℂ := Complex.cos (ε₁ - ε₂); let s₁ : ℂ := -I * Complex.sin (ε₁ - ε₂)
  let c₂ : ℂ := Complex.sin (ε₁ + ε₂); let s₂ : ℂ := I * Complex.cos (ε₁ + ε₂)
  have hU_eq := minimalGate_eq ε₁ ε₂; dsimp only at hU_eq
  have hswap : swapMat * U * swapMat = U := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [U, hU_eq, swapMat_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hnoL : ¬ SatisfiesLeftCondition U := by
    intro hL; obtain ⟨a, a', ha, hEq⟩ := satisfiesLeftCondition_iff.mp hL
    have hUU : U * ((1 : M2) ⊗ₖ a) = ((1 : M2) ⊗ₖ a') * U := by
      have hU2 := unitary_ct_mul (minimalGate_mem_unitaryGroup ε₁ ε₂)
      rw [← hEq, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one]
    have hE (i j k l : Fin 2) : U (i, j) (k, 0) * a 0 l + U (i, j) (k, 1) * a 1 l =
        a' j 0 * U (i, 0) (k, l) + a' j 1 * U (i, 1) (k, l) := by
      have h := congr_fun (congr_fun hUU (i, j)) (k, l)
      fin_cases i <;> fin_cases k <;> simpa [Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fin.sum_univ_two] using h
    have h00_01 : c₁ * a 0 1 = a' 0 1 * c₂ := by simpa [U, hU_eq, c₁, c₂] using hE 0 0 0 1
    have h10_11 : c₂ * a 0 1 = a' 0 1 * c₁ := by simpa [U, hU_eq, c₁, c₂] using hE 1 0 1 1
    have h11_10 : c₁ * a 1 0 = a' 1 0 * c₂ := by simpa [U, hU_eq, c₁, c₂] using hE 1 1 1 0
    have h01_00 : c₂ * a 1 0 = a' 1 0 * c₁ := by simpa [U, hU_eq, c₁, c₂] using hE 0 1 0 0
    have h00_00 : c₁ * a 0 0 = a' 0 0 * c₁ := by simpa [U, hU_eq, c₁] using hE 0 0 0 0
    have h11_11 : c₁ * a 1 1 = a' 1 1 * c₁ := by simpa [U, hU_eq, c₁] using hE 1 1 1 1
    have h10_10 : c₂ * a 0 0 = a' 0 0 * c₂ := by simpa [U, hU_eq, c₂] using hE 1 0 1 0
    have h01_01 : c₂ * a 1 1 = a' 1 1 * c₂ := by simpa [U, hU_eq, c₂] using hE 0 1 0 1
    have h00_11 : s₁ * a 1 1 = a' 0 0 * s₁ := by simpa [U, hU_eq, s₁] using hE 0 0 1 1
    have h11_00 : s₁ * a 0 0 = a' 1 1 * s₁ := by simpa [U, hU_eq, s₁] using hE 1 1 0 0
    have h01_10 : s₂ * a 0 0 = a' 1 1 * s₂ := by simpa [U, hU_eq, s₂] using hE 0 1 1 0
    have h10_01 : s₂ * a 1 1 = a' 0 0 * s₂ := by simpa [U, hU_eq, s₂] using hE 1 0 0 1
    have hdiff_ne : c₁ ^ 2 - c₂ ^ 2 ≠ 0 := by
      have s_sq (x : ℂ) : Complex.sin x ^ 2 = 1 - Complex.cos x ^ 2 :=
        eq_sub_of_add_eq' (Complex.cos_sq_add_sin_sq _)
      rw [show c₁ ^ 2 - c₂ ^ 2 = Complex.cos (2 * ε₁) * Complex.cos (2 * ε₂) by
        dsimp [c₁, c₂]; rw [Complex.cos_sub, Complex.sin_add, Complex.cos_two_mul,
          Complex.cos_two_mul, add_sq, add_sq, mul_pow, mul_pow, mul_pow, mul_pow, s_sq, s_sq]
        ring]
      exact mul_ne_zero (by simpa [Complex.ofReal_cos] using Complex.ofReal_ne_zero.mpr h1)
        (by simpa [Complex.ofReal_cos] using Complex.ofReal_ne_zero.mpr h2)
    have ha01 : a 0 1 = 0 := (mul_eq_zero.mp (by linear_combination c₁ * h00_01 - c₂ * h10_11 :
      (c₁ ^ 2 - c₂ ^ 2) * a 0 1 = 0)).resolve_left hdiff_ne
    have ha10 : a 1 0 = 0 := (mul_eq_zero.mp (by linear_combination c₁ * h11_10 - c₂ * h01_00 :
      (c₁ ^ 2 - c₂ ^ 2) * a 1 0 = 0)).resolve_left hdiff_ne
    let d := a 0 0 - a 1 1; let d' := a' 0 0 - a' 1 1
    have hcd1 : c₁ * d = c₁ * d' := by linear_combination h00_00 - h11_11
    have hcd2 : c₂ * d = c₂ * d' := by linear_combination h10_10 - h01_01
    have hsd1 : s₁ * d = -(s₁ * d') := by linear_combination h11_00 - h00_11
    have hsd2 : s₂ * d = -(s₂ * d') := by linear_combination h01_10 - h10_01
    have hkill {x y : ℂ} (hx : x * d = x * d') (hy : y * d = -(y * d')) (hx0 : x ≠ 0)
        (hy0 : y ≠ 0) : d = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination y * hx + x * hy :
        2 * (x * y * d) = 0)).resolve_left (by norm_num))).resolve_left (mul_ne_zero hx0 hy0)
    have hcs_ne : (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ (s₁ ≠ 0 ∨ s₂ ≠ 0) := by
      refine ⟨by by_contra h0; push Not at h0; rw [h0.1, h0.2] at hdiff_ne; simp at hdiff_ne, ?_⟩
      have hs_sq : s₂ ^ 2 - s₁ ^ 2 = -(c₁ ^ 2 - c₂ ^ 2) := by
        have h1s := eq_sub_of_add_eq' (Complex.cos_sq_add_sin_sq (ε₁ - ε₂ : ℂ))
        have h2s := eq_sub_of_add_eq (Complex.cos_sq_add_sin_sq (ε₁ + ε₂ : ℂ))
        dsimp [c₁, c₂, s₁, s₂]; rw [mul_pow, mul_pow, neg_sq, Complex.I_sq, h1s, h2s]; ring
      by_contra h0; push Not at h0; rw [h0.1, h0.2, zero_pow (by norm_num), sub_self] at hs_sq
      exact hdiff_ne (neg_eq_zero.mp hs_sq.symm)
    have hd0 : d = 0 := by
      rcases hcs_ne.1 with hc | hc <;> rcases hcs_ne.2 with hs | hs <;>
        [exact hkill hcd1 hsd1 hc hs; exact hkill hcd1 hsd2 hc hs;
         exact hkill hcd2 hsd1 hc hs; exact hkill hcd2 hsd2 hc hs]
    exact ha (a 0 0) (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha01, ha10,
      sub_eq_zero.mp hd0])
  exact ⟨hnoL, by rw [satisfiesRightCondition_iff_left_swap, hswap]; exact hnoL⟩

end Papers.arxiv_2402_19096
