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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2404_14323.PostDiscCoherence

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Coherence-Distinguishability Duality Relation

Formalization of ensemble von Neumann and min-entropies for mutually orthogonal pure-state
ensembles and the coherence-distinguishability wave-particle duality relations (both the general
min-entropy inequality with strict non-uniform characterization and the uniform von Neumann
entropy trade-off).

## Main declarations

- `Papers.arxiv_2404_14323.vonNeumannEntropyBits`, `Papers.arxiv_2404_14323.ensembleEntropy`,
  `Papers.arxiv_2404_14323.ensembleMinEntropy`
- `Papers.arxiv_2404_14323.ensembleEntropy_pure_eq`,
  `Papers.arxiv_2404_14323.ensembleMinEntropy_pure_eq`,
  `Papers.arxiv_2404_14323.ensembleEntropy_uniform`,
  `Papers.arxiv_2404_14323.ensembleMinEntropy_uniform`
- `Papers.arxiv_2404_14323.postDiscCoherenceEta_le_of_isMutuallyOrthogonal`,
  `Papers.arxiv_2404_14323.coherence_minEntropy_duality`,
  `Papers.arxiv_2404_14323.coherence_minEntropy_duality_strict_of_nonuniform`,
  `Papers.arxiv_2404_14323.coherence_distinguishability_duality`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v4`), Section IV (Theorem 3
  `\label{thm:roc_upper}`, lines 517–535) and Appendix D (`\label{appendix: trade_off}`, Theorem S8
  `\label{theo:dual_min}`, lines 844–887; restatement and proof of `\label{thm:roc_upper}`,
  lines 892–904).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Ensemble entropies $\mathbf{S}(\Omega)$ and $\mathbf{S}_{\min}(\Omega)$ -/

section EnsembleEntropies

/-- Base-2 von Neumann entropy $S(\rho) = -\mathrm{Tr}(\rho \log_2 \rho)$ of an operator
`ρ : CStarMatrix n n ℂ`, measured in bits. -/
def vonNeumannEntropyBits {n : Type*} [Fintype n] [DecidableEq n] (ρ : CStarMatrix n n ℂ) : ℝ :=
  (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy / Real.log 2

/-- Definitional unfolding of `vonNeumannEntropyBits`. -/
theorem vonNeumannEntropyBits_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) :
    vonNeumannEntropyBits ρ = (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy / Real.log 2 := rfl

/-- Nonnegativity of `vonNeumannEntropyBits ρ` for every density matrix `ρ`. -/
theorem vonNeumannEntropyBits_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    0 ≤ vonNeumannEntropyBits ρ :=
  div_nonneg (Matrix.IsDensityMatrix.vonNeumannEntropy_nonneg hρ)
    (Real.log_nonneg (by norm_num))

/-- Dimension upper bound $S(\rho) \le \log_2 d$ for every $d$-dimensional density matrix `ρ`. -/
theorem vonNeumannEntropyBits_le_log_two_card {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    vonNeumannEntropyBits ρ ≤ Real.logb 2 (Fintype.card n) := by
  rw [vonNeumannEntropyBits_def, Real.logb]
  exact div_le_div_of_nonneg_right (Matrix.IsDensityMatrix.vonNeumannEntropy_le_log_card hρ)
    (Real.log_nonneg (by norm_num))

/-- Ensemble von Neumann entropy $\mathbf{S}(\Omega) = S(\hat{\omega})$ of the average state. -/
def ensembleEntropy {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) : ℝ :=
  vonNeumannEntropyBits Ω.averageState

/-- Definitional unfolding of `ensembleEntropy`. -/
theorem ensembleEntropy_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) :
    ensembleEntropy Ω = vonNeumannEntropyBits Ω.averageState := rfl

/-- Ensemble min-entropy $\mathbf{S}_{\min}(\Omega) = S_{\min}(\hat{\omega})$ of the average
state. -/
def ensembleMinEntropy {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) : ℝ :=
  minEntropy Ω.averageState

/-- Definitional unfolding of `ensembleMinEntropy`. -/
theorem ensembleMinEntropy_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) :
    ensembleMinEntropy Ω = minEntropy Ω.averageState := rfl

private lemma vonNeumannEntropy_diagonal_ofReal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) :
    (Matrix.diagonal fun j : κ ↦ (p j : ℂ)).vonNeumannEntropy =
      ∑ j : κ, Real.negMulLog (p j) := by
  let D : Matrix κ κ ℂ := Matrix.diagonal fun j : κ ↦ (p j : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hdiag (j : κ) : cfc Real.negMulLog D j j = (Real.negMulLog (p j) : ℂ) := by
    let Pj : Matrix κ κ ℂ := Matrix.single j j 1
    let Sj : Matrix κ κ ℂ := algebraMap ℝ (Matrix κ κ ℂ) (p j)
    have hSj : Sj.IsHermitian := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Sj, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
      · simp [Sj, Algebra.algebraMap_eq_smul_one, hab, Ne.symm hab]
    have hinter : D * Pj = Pj * Sj := by
      ext a b
      by_cases ha : a = j
      · subst ha
        by_cases hb : b = a
        · subst hb; simp [D, Pj, Sj, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
        · simp [D, Pj, Sj, Algebra.algebraMap_eq_smul_one, hb, Ne.symm hb]
      · simp [D, Pj, Sj, Algebra.algebraMap_eq_smul_one, ha, Ne.symm ha]
    have hcfc := congrArg (fun M : Matrix κ κ ℂ ↦ M j j)
      (hD.cfc_mul_eq_mul_cfc hSj hinter Real.negMulLog)
    rw [cfc_algebraMap] at hcfc
    simpa [Pj, Algebra.algebraMap_eq_smul_one, Complex.real_smul] using hcfc
  rw [Matrix.vonNeumannEntropy_def, Matrix.trace]
  change (∑ i : κ, cfc Real.negMulLog D i i).re = _
  simp_rw [hdiag]
  simp [Complex.re_sum]

/-- For a mutually orthogonal pure-state ensemble $\Omega = \{(p_j, |\psi_j\rangle)\}$, the ensemble
von Neumann entropy equals the Shannon entropy of the prior distribution in bits:
$$\mathbf{S}(\Omega) = \frac{1}{\ln 2} \sum_j (-p_j \ln p_j).$$ -/
theorem ensembleEntropy_pure_eq {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    {Ω : PureStateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal) :
    ensembleEntropy Ω.toStateEnsemble =
      (∑ j : κ, Real.negMulLog (Ω.prob j)) / Real.log 2 := by
  classical
  let W : Matrix n κ ℂ := Matrix.of fun a j ↦ Ω.vec j a
  have hW : Wᴴ * W = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, W, Matrix.conjTranspose_apply, Matrix.of_apply]
      simpa [mul_comm] using Ω.unit_norm i
    · simp only [hij, ↓reduceIte, W, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact horth hij
  have havg : CStarMatrix.ofMatrix.symm Ω.toStateEnsemble.averageState =
      W * Matrix.diagonal (fun j : κ ↦ (Ω.prob j : ℂ)) * Wᴴ := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [StateEnsemble.averageState_def, PureStateEnsemble.toStateEnsemble_prob,
      PureStateEnsemble.toStateEnsemble_state, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.pureState_apply,
      Complex.real_smul, Matrix.conjTranspose_apply, W, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [ensembleEntropy_def, vonNeumannEntropyBits_def, havg,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW, vonNeumannEntropy_diagonal_ofReal]

/-- For a mutually orthogonal pure-state ensemble $\Omega = \{(p_j, |\psi_j\rangle)\}$, the ensemble
min-entropy equals $-\log_2(\max_j p_j)$. -/
theorem ensembleMinEntropy_pure_eq {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    {Ω : PureStateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal) :
    ensembleMinEntropy Ω.toStateEnsemble =
      -Real.logb 2
        (Finset.univ.sup' (@Finset.univ_nonempty _ _ Ω.toStateEnsemble.nonempty_index) Ω.prob) := by
  set hne := @Finset.univ_nonempty _ _ Ω.toStateEnsemble.nonempty_index
  set pmax : ℝ := Finset.univ.sup' hne Ω.prob
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne Ω.prob
  have hp_le (j : κ) : Ω.prob j ≤ pmax := Finset.le_sup' Ω.prob (Finset.mem_univ j)
  have hpmax_pos : 0 < pmax := by
    by_contra hnp; push Not at hnp
    linarith [Ω.sum_prob_eq_one,
      Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ (hp_le j).trans hnp]
  suffices h : (-ensembleMinEntropy Ω.toStateEnsemble : ℝ) = Real.logb 2 pmax by linarith
  rw [ensembleMinEntropy_def, ← EReal.coe_eq_coe_iff,
    coe_neg_minEntropy Ω.toStateEnsemble.isDensityMatrix_averageState, maxRelEntropy_def]
  set lam₀ : ℝ := Real.logb 2 pmax
  refine le_antisymm ?_ ?_
  · refine sInf_le ⟨lam₀, ?_, rfl⟩
    change Ω.toStateEnsemble.averageState ≤ ((2 : ℝ) ^ lam₀) • (1 : CStarMatrix n n ℂ)
    rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpmax_pos]
    have hsum_le : ∑ j : κ, CStarMatrix.pureState (Ω.vec j) ≤ 1 :=
      sub_nonneg.mp <| one_sub_sum_pureState_nonneg Finset.univ (fun j _ ↦ Ω.unit_norm j)
        fun i _ j _ hij ↦ horth hij
    calc Ω.toStateEnsemble.averageState
        = ∑ j : κ, Ω.prob j • CStarMatrix.pureState (Ω.vec j) := rfl
      _ ≤ ∑ j : κ, pmax • CStarMatrix.pureState (Ω.vec j) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sub_nonneg, ← sub_smul]
            exact smul_nonneg (sub_nonneg.mpr (hp_le j)) (CStarMatrix.pureState_nonneg _)
      _ = pmax • ∑ j : κ, CStarMatrix.pureState (Ω.vec j) := (Finset.smul_sum).symm
      _ ≤ pmax • (1 : CStarMatrix n n ℂ) := by
          rw [← sub_nonneg, ← smul_sub]
          exact smul_nonneg hpmax_pos.le (sub_nonneg.mpr hsum_le)
  · refine le_sInf ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rw [EReal.coe_le_coe_iff]
    refine (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpmax_pos).mpr ?_
    let P₀ : CStarMatrix n n ℂ := CStarMatrix.pureState (Ω.vec j₀)
    have htr_nonneg :
        0 ≤ (CStarMatrix.trace ((((2 : ℝ) ^ lam) • (1 : CStarMatrix n n ℂ) -
          Ω.toStateEnsemble.averageState) * P₀)).re :=
      (Complex.nonneg_iff.mp
        (CStarMatrix.trace_mul_nonneg (sub_nonneg.mpr hlam) (CStarMatrix.pureState_nonneg _))).1
    have htr_avg : CStarMatrix.trace (Ω.toStateEnsemble.averageState * P₀) = (pmax : ℂ) := by
      rw [StateEnsemble.averageState_def, Finset.sum_mul, trace_sum, Finset.sum_eq_single j₀]
      · simp only [PureStateEnsemble.toStateEnsemble_prob, PureStateEnsemble.toStateEnsemble_state,
          smul_mul_assoc, trace_real_smul, P₀, trace_pureState_mul_pureState]
        have hu : ∑ a : n, star (Ω.vec j₀ a) * Ω.vec j₀ a = 1 := by
          simpa [mul_comm] using Ω.unit_norm j₀
        rw [hu, star_one, mul_one, mul_one, ← hj₀]
      · intro j _ hjj₀
        rw [smul_mul_assoc, trace_real_smul]
        have h0 : CStarMatrix.trace (Ω.toStateEnsemble.state j * P₀) = 0 :=
          (Ω.isMutuallyOrthogonal_iff_toStateEnsemble.mp horth) hjj₀
        rw [h0, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j₀)).elim
    rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_real_smul, CStarMatrix.trace_pureState,
      Ω.unit_norm j₀, mul_one, htr_avg, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      at htr_nonneg
    linarith

/-- For a uniform mutually orthogonal pure-state ensemble of cardinality $|\kappa|$,
$\mathbf{S}(\Omega) = \log_2 |\kappa|$. -/
theorem ensembleEntropy_uniform {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n] [Nonempty κ]
    {vec : κ → n → ℂ} {hunit : ∀ j, ∑ a : n, vec j a * star (vec j a) = 1}
    (horth : (PureStateEnsemble.uniform vec hunit).IsMutuallyOrthogonal) :
    ensembleEntropy (PureStateEnsemble.uniform vec hunit).toStateEnsemble =
      Real.logb 2 (Fintype.card κ) := by
  have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ensembleEntropy_pure_eq horth]
  simp only [PureStateEnsemble.uniform_prob, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.negMulLog, Real.log_inv, Real.logb]
  congr 1; field_simp [hk_ne]

/-- For a uniform mutually orthogonal pure-state ensemble of cardinality $|\kappa|$,
$\mathbf{S}_{\min}(\Omega) = \log_2 |\kappa|$. -/
theorem ensembleMinEntropy_uniform {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [Nonempty κ] {vec : κ → n → ℂ} {hunit : ∀ j, ∑ a : n, vec j a * star (vec j a) = 1}
    (horth : (PureStateEnsemble.uniform vec hunit).IsMutuallyOrthogonal) :
    ensembleMinEntropy (PureStateEnsemble.uniform vec hunit).toStateEnsemble =
      Real.logb 2 (Fintype.card κ) := by
  have hprob : (PureStateEnsemble.uniform vec hunit).prob = fun _ ↦ (Fintype.card κ : ℝ)⁻¹ := rfl
  rw [ensembleMinEntropy_pure_eq horth, hprob, Finset.sup'_const, Real.logb_inv, neg_neg]

end EnsembleEntropies

/-! ### 2. Coherence-distinguishability duality relations -/

section DualityRelations

/-- Upper bound on the optimal post-discrimination robustness $\eta(\Omega)$ for a mutually
orthogonal pure-state ensemble in terms of the positive-probability support $S_+$ and
$p_{\max} = \max_i p_i$: $\eta(\Omega) \le p_{\max} \cdot (|n| - |S_+|)$. -/
theorem postDiscCoherenceEta_le_of_isMutuallyOrthogonal {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {Ω : PureStateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal) :
    postDiscCoherenceEta Ω.toStateEnsemble ≤
      Finset.univ.sup' (@Finset.univ_nonempty _ _ Ω.toStateEnsemble.nonempty_index) Ω.prob *
        ((Fintype.card n : ℝ) - ((Finset.univ.filter fun i : κ ↦ 0 < Ω.prob i).card : ℝ)) := by
  have : Nonempty n := Ω.toStateEnsemble.nonempty_sys
  set hne := @Finset.univ_nonempty _ _ Ω.toStateEnsemble.nonempty_index
  set pmax : ℝ := Finset.univ.sup' hne Ω.prob
  set Spos : Finset κ := Finset.univ.filter fun i : κ ↦ 0 < Ω.prob i
  have hpmax_nonneg : 0 ≤ pmax := by
    obtain ⟨i₀⟩ := Ω.toStateEnsemble.nonempty_index
    exact (Ω.prob_nonneg i₀).trans (Finset.le_sup' Ω.prob (Finset.mem_univ i₀))
  let Pperp : CStarMatrix n n ℂ := 1 - ∑ i ∈ Spos, CStarMatrix.pureState (Ω.vec i)
  have hPperp_nonneg : 0 ≤ Pperp :=
    one_sub_sum_pureState_nonneg Spos (fun i _ ↦ Ω.unit_norm i) fun i _ j _ hij ↦ horth hij
  have hPperp_tr : CStarMatrix.trace Pperp = (Fintype.card n : ℂ) - (Spos.card : ℂ) :=
    trace_one_sub_sum_pureState Spos fun i _ ↦ Ω.unit_norm i
  have horth_st : Ω.toStateEnsemble.IsMutuallyOrthogonal :=
    Ω.isMutuallyOrthogonal_iff_toStateEnsemble.mp horth
  refine csSup_le ((mioOptimalDiscSet_nonempty Ω.toStateEnsemble).image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  let σ (i : κ) : CStarMatrix n n ℂ :=
    QuantumChannel.partialTraceLeft κ n (Φ (CStarMatrix.pureState (Ω.vec i)))
  have hσ_dens (i : κ) : CStarMatrix.IsDensityMatrix (σ i) :=
    isDensityMatrix_map (QuantumChannel.partialTraceLeft κ n)
      (isDensityMatrix_map Φ (Ω.toStateEnsemble.isDensityMatrix i))
  have hΦ1_offDiag (p q : κ × n) (hpq : p ≠ q) : Φ 1 p q = 0 := by
    let c : ℝ := (Fintype.card n : ℝ)⁻¹
    have hinc : IsIncoherentState (Φ (c • 1)) := hΦ.1 _ (isIncoherentState_inv_card_smul_one)
    have hsmul : Φ (c • (1 : CStarMatrix n n ℂ)) = c • Φ 1 := by
      change Φ ((c : ℂ) • 1) = (c : ℂ) • Φ 1
      exact map_smul Φ (c : ℂ) 1
    rw [hsmul] at hinc
    have hoff := ((isIncoherentState_iff_offDiag _).mp hinc).2 p q hpq
    simp only [c, CStarMatrix.smul_apply, Complex.real_smul, mul_eq_zero, Complex.ofReal_eq_zero,
      inv_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at hoff
    exact hoff
  have hblock_decomp (i : κ) (hi : i ∈ Spos) :
      diagBlock (Φ 1) i = σ i + diagBlock (Φ Pperp) i := by
    have h1 : (1 : CStarMatrix n n ℂ) = (∑ k ∈ Spos, CStarMatrix.pureState (Ω.vec k)) + Pperp := by
      dsimp [Pperp]; abel
    have hsum_block :
        diagBlock (∑ k ∈ Spos, Φ (CStarMatrix.pureState (Ω.vec k))) i = σ i := by
      ext a b
      rw [diagBlock_apply, CStarMatrix.sum_apply, Finset.sum_eq_single i]
      · have hfac := mem_mioOptimalDiscSet_factorization horth_st hΦ (Finset.mem_filter.mp hi).2
        have h := congrArg (fun M : CStarMatrix (κ × n) (κ × n) ℂ ↦ M (i, a) (i, b)) hfac
        simpa [σ, CStarMatrix.stdBasis_def, Matrix.kroneckerMap_apply] using h
      · intro k hk hki
        have hfac := mem_mioOptimalDiscSet_factorization horth_st hΦ (Finset.mem_filter.mp hk).2
        have h := congrArg (fun M : CStarMatrix (κ × n) (κ × n) ℂ ↦ M (i, a) (i, b)) hfac
        simpa [CStarMatrix.stdBasis_def, Matrix.kroneckerMap_apply, Matrix.single_apply,
          hki] using h
      · intro hi'; exact (hi' hi).elim
    ext a b
    have hlin : Φ 1 = (∑ k ∈ Spos, Φ (CStarMatrix.pureState (Ω.vec k))) + Φ Pperp := by
      conv_lhs => rw [h1]
      rw [map_add, map_sum]
    have h := congrArg (fun M : CStarMatrix (κ × n) (κ × n) ℂ ↦ M (i, a) (i, b)) hlin
    have hs := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) hsum_block
    simpa [diagBlock_apply] using h.trans (congrArg (· + Φ Pperp (i, a) (i, b)) hs)
  have hrob_le (i : κ) (hi : i ∈ Spos) :
      robustnessOfCoherence (σ i) ≤ (CStarMatrix.trace (diagBlock (Φ Pperp) i)).re := by
    let R : CStarMatrix n n ℂ := diagBlock (Φ Pperp) i
    have hR_nn : 0 ≤ R := diagBlock_nonneg (_root_.map_nonneg Φ hPperp_nonneg) i
    set qi : ℝ := (CStarMatrix.trace R).re
    have hqi_nn : 0 ≤ qi := (trace_re_nonneg_of_nonneg hR_nn).1
    have hqi_eq : CStarMatrix.trace R = (qi : ℂ) :=
      Complex.ext rfl (trace_re_nonneg_of_nonneg hR_nn).2
    have hsum_off (a b : n) (hab : a ≠ b) : (σ i + R) a b = 0 := by
      have hd := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) (hblock_decomp i hi)
      exact hd.symm.trans (hΦ1_offDiag (i, a) (i, b) fun h ↦ hab (Prod.mk.inj h).2)
    rcases hqi_nn.eq_or_lt with hq0 | hq_pos
    · have hR0 : R = 0 :=
        eq_zero_of_nonneg_of_trace_eq_zero hR_nn (by rw [hqi_eq, ← hq0, Complex.ofReal_zero])
      have hinc : IsIncoherentState (σ i) := by
        rw [isIncoherentState_iff_offDiag]
        exact ⟨hσ_dens i, fun a b hab ↦ by simpa [hR0] using hsum_off a b hab⟩
      rw [robustnessOfCoherence_eq_zero_of_isIncoherentState hinc, ← hq0]
    · let τ : CStarMatrix n n ℂ := qi⁻¹ • R
      have hτ_dens : CStarMatrix.IsDensityMatrix τ := by
        rw [CStarMatrix.isDensityMatrix_iff]
        refine ⟨smul_nonneg (inv_nonneg.mpr hq_pos.le) hR_nn, ?_⟩
        dsimp [τ]
        rw [trace_real_smul, hqi_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hq_pos.ne',
          Complex.ofReal_one]
      have hqi_tau : qi • τ = R := by
        dsimp [τ]; rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
      refine robustnessOfCoherence_le_of_mem ⟨hq_pos.le, τ, hτ_dens, ?_⟩
      rw [isIncoherentState_iff_offDiag]
      refine ⟨(CStarMatrix.isDensityMatrix_iff _).mpr
        ⟨smul_nonneg (inv_nonneg.mpr (by linarith))
            (add_nonneg (hσ_dens i).nonneg (smul_nonneg hq_pos.le hτ_dens.nonneg)),
          by rw [trace_real_smul, trace_add, trace_real_smul, (hσ_dens i).trace_eq_one,
               hτ_dens.trace_eq_one, mul_one]
             change (((1 + qi)⁻¹ : ℝ) : ℂ) * ((1 : ℝ) + (qi : ℝ)) = 1
             rw [← Complex.ofReal_add, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith),
               Complex.ofReal_one]⟩,
        fun a b hab ↦ by rw [hqi_tau, CStarMatrix.smul_apply, hsum_off a b hab, smul_zero]⟩
  have hobj_Spos : postDiscCoherenceObj Ω.toStateEnsemble Φ =
      ∑ i ∈ Spos, Ω.prob i * robustnessOfCoherence (σ i) := by
    rw [postDiscCoherenceObj_def]
    refine (Finset.sum_subset (Finset.subset_univ Spos) fun i _ hi ↦ ?_).symm
    have hnp : ¬ 0 < Ω.prob i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hp0 : Ω.prob i = 0 := le_antisymm (not_lt.mp hnp) (Ω.prob_nonneg i)
    simp [hp0]
  have hsum_q_le : ∑ i ∈ Spos, (CStarMatrix.trace (diagBlock (Φ Pperp) i)).re ≤
      (Fintype.card n : ℝ) - (Spos.card : ℝ) := by
    have htot : ∑ i : κ, (CStarMatrix.trace (diagBlock (Φ Pperp) i)).re =
        (Fintype.card n : ℝ) - (Spos.card : ℝ) := by
      have htr_blocks : ∑ i : κ, CStarMatrix.trace (diagBlock (Φ Pperp) i) =
          CStarMatrix.trace (Φ Pperp) := by
        rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [CStarMatrix.trace_def, Matrix.trace]; rfl
      have hre := congrArg Complex.re
        (htr_blocks.trans ((Φ.trace_map Pperp).trans hPperp_tr))
      simpa [Complex.re_sum] using hre
    rw [← htot]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
      (trace_re_nonneg_of_nonneg (diagBlock_nonneg (_root_.map_nonneg Φ hPperp_nonneg) i)).1
  calc postDiscCoherenceObj Ω.toStateEnsemble Φ
      = ∑ i ∈ Spos, Ω.prob i * robustnessOfCoherence (σ i) := hobj_Spos
    _ ≤ ∑ i ∈ Spos, pmax * (CStarMatrix.trace (diagBlock (Φ Pperp) i)).re :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul (Finset.le_sup' Ω.prob (Finset.mem_univ i))
          (hrob_le i hi) (robustnessOfCoherence_nonneg _) hpmax_nonneg
    _ = pmax * ∑ i ∈ Spos, (CStarMatrix.trace (diagBlock (Φ Pperp) i)).re :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ pmax * ((Fintype.card n : ℝ) - (Spos.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_q_le hpmax_nonneg

/-- Coherence–min-entropy duality relation: for every mutually orthogonal $d$-dimensional pure-state
ensemble $\Omega = \{(p_i, |\psi_i\rangle)\}_{i \in \kappa}$,
$$\mathbf{C}_{\mathrm{MIO}}(\Omega) + \mathbf{S}_{\min}(\Omega) \le \log_2 d.$$ -/
theorem coherence_minEntropy_duality {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] {Ω : PureStateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal) :
    postDiscCoherence Ω.toStateEnsemble + ensembleMinEntropy Ω.toStateEnsemble ≤
      Real.logb 2 (Fintype.card n) := by
  have : Nonempty n := Ω.toStateEnsemble.nonempty_sys
  set hne := @Finset.univ_nonempty _ _ Ω.toStateEnsemble.nonempty_index
  set pmax : ℝ := Finset.univ.sup' hne Ω.prob
  set Spos : Finset κ := Finset.univ.filter fun i : κ ↦ 0 < Ω.prob i
  have hpmax_pos : 0 < pmax := by
    by_contra hnp; push Not at hnp
    linarith [Ω.sum_prob_eq_one,
      Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
        (Finset.le_sup' Ω.prob (Finset.mem_univ i)).trans hnp]
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_Spos : ∑ i ∈ Spos, Ω.prob i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ Spos), Ω.sum_prob_eq_one]
    intro i _ hi
    have hnp : ¬ 0 < Ω.prob i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact le_antisymm (not_lt.mp hnp) (Ω.prob_nonneg i)
  have h1_le_card_pmax : 1 ≤ (Spos.card : ℝ) * pmax := by
    calc (1 : ℝ) = ∑ i ∈ Spos, Ω.prob i := hsum_Spos.symm
      _ ≤ ∑ _i ∈ Spos, pmax :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' Ω.prob (Finset.mem_univ i)
      _ = (Spos.card : ℝ) * pmax := by simp [nsmul_eq_mul]
  have heta_bound := postDiscCoherenceEta_le_of_isMutuallyOrthogonal horth
  have h1_eta_le : 1 + postDiscCoherenceEta Ω.toStateEnsemble ≤ pmax * (Fintype.card n : ℝ) := by
    nlinarith
  have hlog_le : postDiscCoherence Ω.toStateEnsemble ≤
      Real.logb 2 pmax + Real.logb 2 (Fintype.card n) := by
    rw [postDiscCoherence_def, ← Real.logb_mul hpmax_pos.ne' hd_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by linarith [postDiscCoherenceEta_nonneg Ω.toStateEnsemble]) h1_eta_le
  rw [ensembleMinEntropy_pure_eq horth]
  linarith

/-- Strict non-uniform coherence–min-entropy inequality: if $\Omega$ is a mutually orthogonal
pure-state ensemble with strictly positive prior weights ($p_i > 0$ for all $i$) and non-uniform
prior distribution ($\exists i,\ p_i \ne 1/|\kappa|$), then
$$\mathbf{C}_{\mathrm{MIO}}(\Omega) + \mathbf{S}_{\min}(\Omega) < \log_2 d.$$ -/
theorem coherence_minEntropy_duality_strict_of_nonuniform {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {Ω : PureStateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal)
    (hpos : ∀ i : κ, 0 < Ω.prob i) (hnonunif : ∃ i : κ, Ω.prob i ≠ (Fintype.card κ : ℝ)⁻¹) :
    postDiscCoherence Ω.toStateEnsemble + ensembleMinEntropy Ω.toStateEnsemble <
      Real.logb 2 (Fintype.card n) := by
  have : Nonempty κ := Ω.toStateEnsemble.nonempty_index
  have : Nonempty n := Ω.toStateEnsemble.nonempty_sys
  set hne := @Finset.univ_nonempty _ _ Ω.toStateEnsemble.nonempty_index
  set pmax : ℝ := Finset.univ.sup' hne Ω.prob
  have hp_le (i : κ) : Ω.prob i ≤ pmax := Finset.le_sup' Ω.prob (Finset.mem_univ i)
  have hk_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hpmax_gt_inv : (Fintype.card κ : ℝ)⁻¹ < pmax := by
    by_contra hle; push Not at hle
    have hdiff_zero : ∑ j : κ, ((Fintype.card κ : ℝ)⁻¹ - Ω.prob j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hk_pos.ne', Ω.sum_prob_eq_one, sub_self]
    obtain ⟨i₀, hi₀⟩ := hnonunif
    have hi₀_eq := sub_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr ((hp_le j).trans hle)).mp
        hdiff_zero i₀ (Finset.mem_univ i₀)
    exact hi₀ hi₀_eq.symm
  have hpmax_pos : 0 < pmax := lt_trans (inv_pos.mpr hk_pos) hpmax_gt_inv
  have hk_mul_pmax_gt : 1 < (Fintype.card κ : ℝ) * pmax := by
    have hmul := mul_lt_mul_of_pos_left hpmax_gt_inv hk_pos
    rwa [mul_inv_cancel₀ hk_pos.ne'] at hmul
  have hSpos_eq : (Finset.univ.filter fun i : κ ↦ 0 < Ω.prob i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ hpos i
  have heta_bound := postDiscCoherenceEta_le_of_isMutuallyOrthogonal horth
  rw [hSpos_eq, Finset.card_univ] at heta_bound
  have h1_eta_lt : 1 + postDiscCoherenceEta Ω.toStateEnsemble < pmax * (Fintype.card n : ℝ) := by
    nlinarith
  have hlog_lt : postDiscCoherence Ω.toStateEnsemble <
      Real.logb 2 pmax + Real.logb 2 (Fintype.card n) := by
    rw [postDiscCoherence_def, ← Real.logb_mul hpmax_pos.ne' hd_pos.ne']
    exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr (by linarith [postDiscCoherenceEta_nonneg Ω.toStateEnsemble]))
      (Set.mem_Ioi.mpr (mul_pos hpmax_pos hd_pos)) h1_eta_lt
  rw [ensembleMinEntropy_pure_eq horth]
  linarith

/-- Coherence–distinguishability duality relation: for every uniform mutually orthogonal
$d$-dimensional pure-state ensemble $\Omega = \{(1/|\kappa|, |\psi_j\rangle)\}_{j \in \kappa}$,
$$\mathbf{C}_{\mathrm{MIO}}(\Omega) + \mathbf{S}(\Omega) \le \log_2 d.$$ -/
theorem coherence_distinguishability_duality {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] [Nonempty κ] {vec : κ → n → ℂ}
    {hunit : ∀ j, ∑ a : n, vec j a * star (vec j a) = 1}
    (horth : (PureStateEnsemble.uniform vec hunit).IsMutuallyOrthogonal) :
    postDiscCoherence (PureStateEnsemble.uniform vec hunit).toStateEnsemble +
      ensembleEntropy (PureStateEnsemble.uniform vec hunit).toStateEnsemble ≤
      Real.logb 2 (Fintype.card n) := by
  rw [ensembleEntropy_uniform horth, ← ensembleMinEntropy_uniform horth]
  exact coherence_minEntropy_duality horth

end DualityRelations

end Papers.arxiv_2404_14323
