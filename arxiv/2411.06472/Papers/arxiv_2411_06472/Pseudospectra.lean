module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v3), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2411_06472.Appendix
public import Papers.arxiv_2411_06472.Eigenvalues
public import Papers.arxiv_2411_06472.GeneralizedEigenspace
public import Papers.arxiv_2411_06472.JordanResolvent
public import Papers.arxiv_2411_06472.Model

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Time-Dependent Pseudospectra, Exact $b = 0$ Bridge, Boundary Times, and Witnesses

Formalization of Sections 3.3 and 4.1 of `arXiv:2411.06472v3` (`MKS_KIAS_2024_e3a_submit.tex`),
including spectral and pseudospectral characterizations, sharp and paper-exponent pseudospectral
inclusion bounds with exact infimal constants, monotonicity and limiting behavior of the
pseudospectral exponent, exact identification of the general Jordan eigenbasis and condition
numbers with the Appendix B $b = 0$ formulas, boundary-time regimes $t = 0$ and $t = n - 2$,
concrete joint non-vacuity witnesses, and counterexamples to literal source discrepancies, all
under standard Lean axioms.

## Main declarations

- `spectrum_dynMat_eq`, `mem_pseudospectrum_dynMat_iff_resolvent`,
  `mem_pseudospectrum_dynMat_iff_exists_add`: spectrum and equivalent resolvent / perturbation
  characterizations of the $\varepsilon$-pseudospectrum of $S^{(b)}(t, \delta J)$.
- `pseudospectrum_subset_sharp`, `pseudospectrum_subset_paper_small`,
  `pseudospectrum_subset_fixed_eps`, `sInf_pseudospectrum_const_nonzero`,
  `sInf_pseudospectrum_const_zero_sharp`, `sInf_pseudospectrum_const_zero_paper`,
  `sInf_pseudospectrum_const_nonzero_fixed_eps`: Theorem 3.8 pseudospectral upper inclusions and
  exact asymptotic vs. fixed-$\varepsilon$ infimal constants.
- `pseudospectrum_iInter_eq_spectrum`, `psExponent`, `psExponent_strictMono_t`,
  `psExponent_terminal_tendsto`, `psExponent_strictAnti_n`, `psExponent_tendsto_zero_n`:
  Remark 3.9 shrinkage, monotonicity, and scaling behavior.
- `genRightEigVec_b_zero`, `genLeftEigVec_b_zero`, `maxGenCondNum_b_zero`,
  `bZero_max_tkappa0_eq`: exact $b = 0$ bridge identifying the general Jordan chains and
  generalized condition numbers with Appendix B and establishing
  $\max_{1 \le t \le n - 2} t \kappa_0(t) = 2(n - 2)$.
- `boundary_zero_time`, `boundary_final_time_diag`, `boundary_final_time_similar_diag`,
  `strict_defectivity_intermediate`: boundary regimes at $t = 0$ and $t = n - 2$ and strict
  intermediate-time defectivity $g_0(t) < a_0(t)$, $k_0(t) \ge 2$.
- `witness_n4_t1_b1`, `witnessLam6`, `witness_n6_t2_b0`, `counterexample_remark3_3_V_inv`,
  `counterexample_prop36_thm38_strict_inf`, `counterexample_nonzero_multiple_root`,
  `counterexample_terminal_non_diagonalizable`: joint non-vacuity witnesses and genuine-carrier
  counterexamples for Sec. 1(ii)/(iv), Remark 3.5, Proposition 3.6, and Theorem 3.8.

## Source correspondence (`arXiv:2411.06472v3`, `MKS_KIAS_2024_e3a_submit.tex`)

- Definition 3.7 (`thm:PS`, `eq:PS1`) & Definition 4.1 (`thm:PS2`):
  `spectrum_dynMat_eq`, `mem_pseudospectrum_dynMat_iff_resolvent`,
  `mem_pseudospectrum_dynMat_iff_exists_add`.
- Theorem 3.8 (`thm:upperPS`, `eq:upperPS`): `pseudospectrum_subset_sharp`,
  `pseudospectrum_subset_paper_small`, `pseudospectrum_subset_fixed_eps`,
  `sInf_pseudospectrum_const_nonzero`, `sInf_pseudospectrum_const_zero_sharp`,
  `sInf_pseudospectrum_const_zero_paper`, `sInf_pseudospectrum_const_nonzero_fixed_eps`.
- Remark 3.9 (`thm:remarks_PS`) & Appendix B (`sec:b0`, `eq:tkappa0_b0`):
  `pseudospectrum_iInter_eq_spectrum`, `psExponent`, `psExponent_strictMono_t`,
  `psExponent_terminal_tendsto`, `psExponent_strictAnti_n`, `psExponent_tendsto_zero_n`,
  `genRightEigVec_b_zero`, `genLeftEigVec_b_zero`, `maxGenCondNum_b_zero`,
  `bZero_max_tkappa0_eq`.
- Boundary times and Sec. 1(iii)–(iv): `boundary_zero_time`, `boundary_final_time_diag`,
  `boundary_final_time_similar_diag`, `strict_defectivity_intermediate`.
-/

public noncomputable section

namespace Papers.arxiv_2411_06472

open Matrix BigOperators Polynomial
open scoped Matrix.Norms.L2Operator

/-! ### Section 3.3 & Section 4.1: Spectrum and Pseudospectrum Characterizations -/

/-- Exact spectrum of $S^{(b)}(t, \delta J)$ when the $p_1(t) + 1$ nonzero eigenvalues are
distinct: $\sigma(S^{(b)}(t, \delta J)) = \{0\} \cup \{\lambda_1, \dots, \lambda_{p_1(t)+1}\}$. -/
theorem spectrum_dynMat_eq {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0)
    (lam : Fin (p1 n t + 1) → ℂ) (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ j, (eigenPoly n t b δ).IsRoot (lam j)) :
    spectrum ℂ (dynMat n t b δ) = {0} ∪ Set.range lam := by
  classical
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hroot := (mem_spectrum_dynMat_iff_of_ne_zero (by omega) b δ hz0).mp hz
      have hPne : eigenPoly n t b δ ≠ 0 := (eigenPoly_monic n t b δ).ne_zero
      let S : Finset ℂ := Finset.univ.image lam
      have hsub : S ⊆ (eigenPoly n t b δ).roots.toFinset := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hlam_root j))
      have hcard : (eigenPoly n t b δ).roots.toFinset.card ≤ S.card := calc
        (eigenPoly n t b δ).roots.toFinset.card ≤ (eigenPoly n t b δ).roots.card :=
          Multiset.toFinset_card_le _
        _ = p1 n t + 1 := card_roots_eigenPoly n t b δ
        _ = S.card := by rw [Finset.card_image_of_injective _ hlam_inj, Finset.card_fin]
      have hzS : z ∈ S := (Finset.eq_of_subset_of_card_le hsub hcard).symm ▸
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hroot)
      rcases Finset.mem_image.mp hzS with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact zero_mem_spectrum_dynMat ht1 ht2 b δ
    · exact (mem_spectrum_dynMat_iff_of_ne_zero (by omega) b δ
        (ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root j))).mpr (hlam_root j)

/-- Definition 3.7 (`thm:PS`, `eq:PS1`): off the spectrum, membership in the
$\varepsilon$-pseudospectrum of $S^{(b)}(t, \delta J)$ is equivalent to the resolvent norm bound
$\|(z I - S^{(b)}(t, \delta J))^{-1}\|_2 > \varepsilon^{-1}$. -/
theorem mem_pseudospectrum_dynMat_iff_resolvent {n t : ℕ} (b δ : ℂ) {z : ℂ} {ε : ℝ}
    (hz : z ∉ spectrum ℂ (dynMat n t b δ)) (hε : 0 < ε) :
    z ∈ (dynMat n t b δ).pseudospectrum ε ↔
      ε⁻¹ < ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ := by
  rw [Matrix.mem_pseudospectrum_iff]; simp [hε, hz]

/-- Definition 4.1 (`thm:PS2`): perturbation characterization of the $\varepsilon$-pseudospectrum
of $S^{(b)}(t, \delta J)$ via additive perturbations $E$ with $\|E\|_2 < \varepsilon$. -/
theorem mem_pseudospectrum_dynMat_iff_exists_add {n t : ℕ} (b δ : ℂ) (ε : ℝ) (z : ℂ) :
    z ∈ (dynMat n t b δ).pseudospectrum ε ↔
      ∃ E : Matrix (Fin n) (Fin n) ℂ, ‖E‖ < ε ∧ z ∈ spectrum ℂ (dynMat n t b δ + E) :=
  Matrix.mem_pseudospectrum_iff_exists_add_spectrum

/-! ### Theorem 3.8: Pseudospectral Inclusions and Exact Infimal Constants -/

private lemma csInf_eq_of_gt_mem_and_lt_notMem {S : Set ℝ} {L : ℝ}
    (hgt : ∀ C > L, C ∈ S) (hlt : ∀ C ∈ S, L ≤ C) : sInf S = L := by
  have hne : S.Nonempty := ⟨L + 1, hgt (L + 1) (by linarith)⟩
  have hbdd : BddBelow S := ⟨L, hlt⟩
  refine le_antisymm ?_ (le_csInf hne hlt)
  by_contra h; push Not at h
  linarith [csInf_le hbdd (hgt ((L + sInf S) / 2) (by linarith))]

section Thm38

variable {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2)
  {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0)
  (lam : Fin (p1 n t + 1) → ℂ) (hlam_inj : Function.Injective lam)
  (hlam_root : ∀ j, (eigenPoly n t b δ).IsRoot (lam j))

include hn ht1 ht2 hδ hc0 hlam_inj hlam_root

omit ht1 in
private lemma resolvent_exterior_bound {r₀ : ℝ} (hr₀ : 0 < r₀)
    {r : Fin (p1 n t + 1) → ℝ} (hr : ∀ j, 0 < r j) :
    ∃ M ≥ 0, ∀ z : ℂ, r₀ ≤ ‖z‖ → (∀ j, r j ≤ ‖z - lam j‖) →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤ M := by
  let term0 : (ℓ : Fin t) → ℕ → Matrix (Fin n) (Fin n) ℂ := fun ℓ m ↦
    ∑ p : Fin (jordanBlockSize n t ℓ),
      if hp : p.1 + m < jordanBlockSize n t ℓ then
        Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ p.1)
          (star (genLeftEigVec hn ht2 b lam ℓ ⟨p.1 + m, hp⟩))
      else 0
  let M : ℝ :=
    (∑ ℓ : Fin t, ∑ m ∈ Finset.range (jordanBlockSize n t ℓ), (r₀ ^ (m + 1))⁻¹ * ‖term0 ℓ m‖) +
      ∑ j : Fin (p1 n t + 1), (r j)⁻¹ * ‖spectralProj hn ht2 b lam j‖
  have hM_nn : 0 ≤ M := add_nonneg
    (Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hr₀.le _)) (norm_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hr j).le) (norm_nonneg _))
  refine ⟨M, hM_nn, fun z hz0 hzlam ↦ ?_⟩
  have hz0_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz0; linarith
  have hzlam_ne : ∀ j, z ≠ lam j := fun j h ↦ by
    have := hzlam j; rw [h, sub_self, norm_zero] at this; linarith [hr j]
  rw [resolvent_jordan_expansion hn ht2 hδ hc0 lam hlam_inj hlam_root hz0_ne hzlam_ne]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
    rw [norm_smul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos hr₀ _) (pow_le_pow_left₀ hr₀.le hz0 _)) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, norm_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (hr j) (hzlam j)) (norm_nonneg _)

private lemma pseudospectrum_subset_of_local_bounds {α C₀ : ℝ} (hα : 0 < α) (hC₀ : 0 < C₀)
    {C : Fin (p1 n t + 1) → ℝ} (hC : ∀ j, 0 < C j)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound0 : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₀ →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤ C₀ * ‖z‖ ^ (-α⁻¹))
    (hboundj : ∀ j : Fin (p1 n t + 1), ∃ r > 0, ∀ z : ℂ, z ≠ lam j → ‖z - lam j‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤ C j * ‖z - lam j‖⁻¹) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (dynMat n t b δ).pseudospectrum ε ⊆
        Metric.ball 0 ((ε * C₀) ^ α) ∪ ⋃ j : Fin (p1 n t + 1), Metric.ball (lam j) (ε * C j) := by
  choose r hr hbr using hboundj
  obtain ⟨M, hM_nn, hM⟩ := resolvent_exterior_bound hn ht2 hδ hc0 lam hlam_inj hlam_root hr₀ hr
  refine ⟨(M + 1)⁻¹, by positivity, fun ε hε hεle z hz ↦ ?_⟩
  by_cases hspec : z ∈ spectrum ℂ (dynMat n t b δ)
  · rw [spectrum_dynMat_eq hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root] at hspec
    rcases hspec with rfl | ⟨j, rfl⟩
    · exact Or.inl (by
        rw [Metric.mem_ball, dist_self]; exact Real.rpow_pos_of_pos (mul_pos hε hC₀) α)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, by
        rw [Metric.mem_ball, dist_self]; exact mul_pos hε (hC j)⟩)
  · have hres := (mem_pseudospectrum_dynMat_iff_resolvent b δ hspec hε).mp hz
    have hspec' := hspec
    rw [spectrum_dynMat_eq hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root] at hspec'
    have hz0 : z ≠ 0 := fun h ↦ hspec' (Or.inl h)
    have hzlam : ∀ j, z ≠ lam j := fun j h ↦ hspec' (Or.inr ⟨j, h.symm⟩)
    by_cases hnear0 : ‖z‖ ≤ r₀
    · left; rw [Metric.mem_ball, dist_zero_right]
      have h1 : ε⁻¹ < C₀ * ‖z‖ ^ (-α⁻¹) := lt_of_lt_of_le hres (hbound0 z hz0 hnear0)
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hpow_pos : 0 < ‖z‖ ^ α⁻¹ := Real.rpow_pos_of_pos hzpos _
      rw [Real.rpow_neg hzpos.le] at h1
      have h2 : ‖z‖ ^ α⁻¹ < ε * C₀ := by
        have hmul := mul_lt_mul_of_pos_right h1 (mul_pos hε hpow_pos)
        have hL : ε⁻¹ * (ε * ‖z‖ ^ α⁻¹) = ‖z‖ ^ α⁻¹ := by field_simp [hε.ne']
        have hR : C₀ * (‖z‖ ^ α⁻¹)⁻¹ * (ε * ‖z‖ ^ α⁻¹) = ε * C₀ := by field_simp [hpow_pos.ne']
        linarith
      calc ‖z‖ = (‖z‖ ^ α⁻¹) ^ α := (Real.rpow_inv_rpow hzpos.le hα.ne').symm
        _ < (ε * C₀) ^ α := Real.rpow_lt_rpow hpow_pos.le h2 hα
    · push Not at hnear0
      by_cases hnearj : ∃ j, ‖z - lam j‖ ≤ r j
      · rcases hnearj with ⟨j, hj⟩
        right; refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ε⁻¹ < C j * ‖z - lam j‖⁻¹ := lt_of_lt_of_le hres (hbr j z (hzlam j) hj)
        have hpos : 0 < ‖z - lam j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hzlam j))
        have hmul := mul_lt_mul_of_pos_right h1 (mul_pos hε hpos)
        have hL : ε⁻¹ * (ε * ‖z - lam j‖) = ‖z - lam j‖ := by field_simp [hε.ne']
        have hR : C j * ‖z - lam j‖⁻¹ * (ε * ‖z - lam j‖) = ε * C j := by field_simp [hpos.ne']
        linarith
      · push Not at hnearj
        have hleM := hM z hnear0.le (fun j ↦ (hnearj j).le)
        have hM1 : M + 1 ≤ ε⁻¹ := by rw [← inv_inv (M + 1)]; exact inv_anti₀ hε hεle
        linarith

private lemma resolvent_norm_bound_near_zero_of_exp_lt {α C₀ : ℝ} (hα0 : 0 < α)
    (hα : α < 1 / (jordanIndex n t : ℝ)) (hC₀ : 0 < C₀) :
    ∃ r > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ ≤ C₀ * ‖z‖ ^ (-α⁻¹) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
  have hk₀_pos : (0 : ℝ) < (jordanIndex n t : ℝ) := by
    exact_mod_cast hℓ₀ ▸ jordanBlockSize_pos hn ht2 ℓ₀
  have hinv_gt : (jordanIndex n t : ℝ) < α⁻¹ := by
    have hmul : α * (jordanIndex n t : ℝ) < 1 := by
      have h1 := mul_lt_mul_of_pos_right hα hk₀_pos
      rwa [div_mul_cancel₀ _ hk₀_pos.ne'] at h1
    rw [← one_div, lt_div_iff₀' hα0]; exact hmul
  set θ : ℝ := α⁻¹ - (jordanIndex n t : ℝ)
  have hθ : 0 < θ := sub_pos.mpr hinv_gt
  set C₁ : ℝ := ‖leadingZeroPoleMat hn ht2 b lam‖ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨r₁, hr₁, hbound₁⟩ :=
    resolvent_norm_bound_near_zero_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
      (show ‖leadingZeroPoleMat hn ht2 b lam‖ < C₁ by linarith)
  let r₂ : ℝ := (C₀ / C₁) ^ θ⁻¹
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos hC₀ hC₁_pos) _
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz0 hzr ↦ ?_⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h2 : ‖z‖ ^ θ ≤ C₀ / C₁ :=
    (Real.rpow_le_rpow hzpos.le (hzr.trans (min_le_right _ _)) hθ.le).trans_eq
      (Real.rpow_inv_rpow (div_pos hC₀ hC₁_pos).le hθ.ne')
  have hpow : ‖z‖ ^ (-(jordanIndex n t : ℤ)) = ‖z‖ ^ θ * ‖z‖ ^ (-α⁻¹) := by
    rw [← Real.rpow_add hzpos, ← Real.rpow_intCast]
    exact congrArg (‖z‖ ^ ·) (by push_cast; dsimp [θ]; ring)
  calc ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖
      ≤ C₁ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) := hbound₁ z hz0 (hzr.trans (min_le_left _ _))
    _ = (C₁ * ‖z‖ ^ θ) * ‖z‖ ^ (-α⁻¹) := by rw [hpow]; ring
    _ ≤ C₀ * ‖z‖ ^ (-α⁻¹) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀' hC₁_pos).mp h2) (Real.rpow_nonneg hzpos.le _)

/-- Sharp Theorem 3.8 (`thm:upperPS`): for every $C_0 > \|N_0(t)\|_2$ and $C_j > \kappa_j(t)$,
the $\varepsilon$-pseudospectrum is contained in the union of the sharp-exponent disk around $0$
and the linear disks around $\lambda_j$ for all sufficiently small $\varepsilon > 0$. -/
theorem pseudospectrum_subset_sharp {C₀ : ℝ}
    (hC₀ : ‖leadingZeroPoleMat hn ht2 b lam‖ < C₀)
    {C : Fin (p1 n t + 1) → ℝ} (hC : ∀ j, eigCondNum hn ht2 b lam j < C j) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (dynMat n t b δ).pseudospectrum ε ⊆
        Metric.ball 0 ((ε * C₀) ^ (1 / (jordanIndex n t : ℝ))) ∪
          ⋃ j : Fin (p1 n t + 1), Metric.ball (lam j) (ε * C j) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
  have hk₀_pos : (0 : ℝ) < (jordanIndex n t : ℝ) := by
    exact_mod_cast hℓ₀ ▸ jordanBlockSize_pos hn ht2 ℓ₀
  obtain ⟨r₀, hr₀, hb0⟩ :=
    resolvent_norm_bound_near_zero_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hC₀
  refine pseudospectrum_subset_of_local_bounds hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
    (by positivity) (lt_of_le_of_lt (norm_nonneg _) hC₀)
    (fun j ↦ lt_trans (eigCondNum_pos hn ht2 hδ hc0 lam hlam_inj hlam_root j) (hC j))
    hr₀ (fun z hz0 hzr ↦ ?_)
    (fun j ↦ resolvent_norm_bound_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root j (hC j))
  have hpow : ‖z‖ ^ (-((1 / (jordanIndex n t : ℝ))⁻¹)) = ‖z‖ ^ (-(jordanIndex n t : ℤ)) := by
    rw [← Real.rpow_intCast]; congr 1; simp
  rw [hpow]
  exact hb0 z hz0 hzr

/-- Paper-exponent Theorem 3.8 (`thm:upperPS`, `eq:upperPS`) for small $\varepsilon$: since
$(t + 1)/(n + t + 1) < 1/k_0(t)$, the inclusion holds for every $C_0 > 0$ and $C_j > \kappa_j(t)$
on a sufficiently small interval $(0, \varepsilon_0]$. -/
theorem pseudospectrum_subset_paper_small {C₀ : ℝ} (hC₀ : 0 < C₀)
    {C : Fin (p1 n t + 1) → ℝ} (hC : ∀ j, eigCondNum hn ht2 b lam j < C j) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (dynMat n t b δ).pseudospectrum ε ⊆
        Metric.ball 0 ((ε * C₀) ^ (((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ))) ∪
          ⋃ j : Fin (p1 n t + 1), Metric.ball (lam j) (ε * C j) := by
  obtain ⟨r₀, hr₀, hb0⟩ :=
    resolvent_norm_bound_near_zero_paper hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hC₀
  refine pseudospectrum_subset_of_local_bounds hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
    (by positivity) hC₀
    (fun j ↦ lt_trans (eigCondNum_pos hn ht2 hδ hc0 lam hlam_inj hlam_root j) (hC j))
    hr₀ (fun z hz0 hzr ↦ by simpa [inv_div] using hb0 z hz0 hzr)
    (fun j ↦ resolvent_norm_bound_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root j (hC j))

/-- Exact asymptotic infimum of $C_j(t)$ in Theorem 3.8 for every admissible zero-disk exponent
$0 < \alpha \le 1/k_0(t)$ (covering both the sharp exponent $1/k_0(t)$ and the paper exponent
$(t + 1)/(n + t + 1)$): $\inf C_j = \kappa_j(t)$. -/
theorem sInf_pseudospectrum_const_nonzero (j : Fin (p1 n t + 1)) {α : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / (jordanIndex n t : ℝ)) :
    sInf {c : ℝ | 0 < c ∧ ∃ C₀ > 0, ∃ C : Fin (p1 n t + 1) → ℝ,
      C j = c ∧ (∀ i, 0 < C i) ∧ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        (dynMat n t b δ).pseudospectrum ε ⊆
          Metric.ball 0 ((ε * C₀) ^ α) ∪
            ⋃ i : Fin (p1 n t + 1), Metric.ball (lam i) (ε * C i)} =
      eigCondNum hn ht2 b lam j := by
  classical
  refine csInf_eq_of_gt_mem_and_lt_notMem (fun c hc ↦ ?_) (fun c hc ↦ ?_)
  · have hc_pos : 0 < c := lt_trans (eigCondNum_pos hn ht2 hδ hc0 lam hlam_inj hlam_root j) hc
    let C : Fin (p1 n t + 1) → ℝ := fun i ↦ if i = j then c else eigCondNum hn ht2 b lam i + 1
    have hC_gt : ∀ i, eigCondNum hn ht2 b lam i < C i := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa [C] using hc
      · simp [C, hij]
    have hC_pos : ∀ i, 0 < C i := fun i ↦
      lt_trans (eigCondNum_pos hn ht2 hδ hc0 lam hlam_inj hlam_root i) (hC_gt i)
    refine ⟨hc_pos, ‖leadingZeroPoleMat hn ht2 b lam‖ + 1, by positivity, C, by simp [C],
      hC_pos, ?_⟩
    rcases eq_or_lt_of_le hα with rfl | hαlt
    · exact pseudospectrum_subset_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
        (by linarith) hC_gt
    · obtain ⟨r₀, hr₀, hb0⟩ :=
        resolvent_norm_bound_near_zero_of_exp_lt hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
          (C₀ := ‖leadingZeroPoleMat hn ht2 b lam‖ + 1) hα0 hαlt (by positivity)
      exact pseudospectrum_subset_of_local_bounds hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root
        hα0 (by positivity) hC_pos hr₀ hb0
        (fun i ↦
          resolvent_norm_bound_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root i (hC_gt i))
  · rcases hc with ⟨hc_pos, C₀, hC₀, C, hCj, hC_pos, ε₀, hε₀, hsub⟩
    by_contra hlt; push Not at hlt
    let c' : ℝ := (c + eigCondNum hn ht2 b lam j) / 2
    have hcc' : c < c' := by dsimp [c']; linarith
    have hc'k : c' < eigCondNum hn ht2 b lam j := by dsimp [c']; linarith
    have hlam_ne0 : ∀ i, lam i ≠ 0 := fun i ↦ ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root i)
    let S : Finset ℂ := insert 0 ((Finset.univ.erase j).image lam)
    let sep : ℝ := S.inf' (Finset.insert_nonempty _ _) fun w ↦ ‖lam j - w‖
    have hsep_pos : 0 < sep := by
      rw [Finset.lt_inf'_iff]; intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simpa using norm_pos_iff.mpr (hlam_ne0 j)
      · rcases Finset.mem_image.mp hw' with ⟨i, hi, rfl⟩
        exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
          (Finset.mem_erase.mp hi).1 (hlam_inj h.symm))
    let Cmax : ℝ := ∑ i : Fin (p1 n t + 1), C i
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    have hC_le_max : ∀ i, C i ≤ Cmax := fun i ↦
      Finset.single_le_sum (fun k _ ↦ (hC_pos k).le) (Finset.mem_univ i)
    let r₁ : ℝ := c * ε₀
    let r₂ : ℝ := sep / 3
    let r₃ : ℝ := c * (sep / 3) ^ α⁻¹ / (2 * C₀)
    let r₄ : ℝ := c * (sep / 3) / (Cmax + 1)
    let r : ℝ := min (min r₁ r₂) (min r₃ r₄)
    have hr : 0 < r := lt_min (lt_min (mul_pos hc_pos hε₀) (by positivity))
      (lt_min (div_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _)) (by positivity))
        (div_pos (mul_pos hc_pos (by positivity)) (by linarith)))
    obtain ⟨z, hzj, hzr, hgt⟩ :=
      resolvent_norm_lower_near_nonzero hn ht2 hδ hc0 lam hlam_inj hlam_root j hc'k hr
    have hzpos : 0 < ‖z - lam j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzj)
    let ε : ℝ := ‖z - lam j‖ / c
    have hε_pos : 0 < ε := div_pos hzpos hc_pos
    have hε_le : ε ≤ ε₀ := (div_le_iff₀ hc_pos).mpr
      (by linarith [hzr.trans ((min_le_left _ _).trans (min_le_left _ _))])
    have hmem_ps : z ∈ (dynMat n t b δ).pseudospectrum ε := by
      rw [Matrix.mem_pseudospectrum_iff]
      refine ⟨hε_pos, Or.inr ?_⟩
      rw [show ε⁻¹ = c * ‖z - lam j‖⁻¹ by dsimp [ε]; rw [inv_div, div_eq_mul_inv]]
      exact lt_trans (mul_lt_mul_of_pos_right hcc' (inv_pos.mpr hzpos)) hgt
    rcases hsub ε hε_pos hε_le hmem_ps with hball0 | hballj
    · rw [Metric.mem_ball, dist_zero_right] at hball0
      have hsep0 : sep ≤ ‖lam j‖ := by
        simpa using Finset.inf'_le (f := fun x ↦ ‖lam j - x‖) (Finset.mem_insert_self 0 _)
      have hzr2 : ‖z - lam j‖ ≤ sep / 3 := hzr.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hz_ge : sep / 3 < ‖z‖ := by
        have htri : ‖lam j‖ ≤ ‖z‖ + ‖z - lam j‖ := by
          simpa [norm_sub_rev] using norm_add_le z (lam j - z)
        linarith
      have hεC₀ : ε * C₀ < (sep / 3) ^ α⁻¹ := by
        have hzr3 : ‖z - lam j‖ ≤ r₃ := hzr.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h1 : ε * C₀ ≤ (sep / 3) ^ α⁻¹ / 2 := by
          dsimp [ε, r₃] at hzr3 ⊢
          rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
          have hmul := mul_le_mul_of_nonneg_right hzr3 hC₀.le
          have hrhs : c * (sep / 3) ^ α⁻¹ / (2 * C₀) * C₀ = (sep / 3) ^ α⁻¹ / 2 * c := by
            field_simp [hC₀.ne']
          linarith
        linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < sep / 3) α⁻¹]
      have hball_lt : (ε * C₀) ^ α < sep / 3 := calc
        (ε * C₀) ^ α < ((sep / 3) ^ α⁻¹) ^ α :=
          Real.rpow_lt_rpow (mul_pos hε_pos hC₀).le hεC₀ hα0
        _ = sep / 3 := Real.rpow_inv_rpow (by positivity) hα0.ne'
      linarith
    · rcases Set.mem_iUnion.mp hballj with ⟨i, hi⟩
      rw [Metric.mem_ball, dist_eq_norm] at hi
      by_cases hij : i = j
      · subst hij; rw [hCj] at hi
        linarith [div_mul_cancel₀ ‖z - lam i‖ hc_pos.ne']
      · have hsepi : sep ≤ ‖lam j - lam i‖ :=
          Finset.inf'_le (f := fun x ↦ ‖lam j - x‖) (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, rfl⟩))
        have hzr2 : ‖z - lam j‖ ≤ sep / 3 :=
          hzr.trans ((min_le_left _ _).trans (min_le_right _ _))
        have hzi_ge : sep / 3 < ‖z - lam i‖ := by
          have htri : ‖lam j - lam i‖ ≤ ‖z - lam j‖ + ‖z - lam i‖ := by
            have := norm_add_le (lam j - z) (z - lam i)
            rwa [sub_add_sub_cancel, norm_sub_rev (lam j) z] at this
          linarith
        have hzr4 : ‖z - lam j‖ ≤ r₄ := hzr.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h1 : ε ≤ (sep / 3) / (Cmax + 1) := by
          dsimp [ε, r₄] at hzr4 ⊢
          rw [div_le_iff₀ hc_pos]; linarith [show c * (sep / 3) / (Cmax + 1) =
            sep / 3 / (Cmax + 1) * c by ring]
        have h2 : C i / (Cmax + 1) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith [hC_le_max i])
        have hεCi : ε * C i ≤ sep / 3 := calc
          ε * C i ≤ ((sep / 3) / (Cmax + 1)) * C i := mul_le_mul_of_nonneg_right h1 (hC_pos i).le
          _ = (sep / 3) * (C i / (Cmax + 1)) := by ring
          _ ≤ (sep / 3) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = sep / 3 := mul_one _
        linarith

/-- Exact asymptotic infimum of $C_0(t)$ in Theorem 3.8 for the sharp exponent $1/k_0(t)$:
$\inf C_0 = \|N_0(t)\|_2 \le t \kappa_0(t)$. -/
theorem sInf_pseudospectrum_const_zero_sharp :
    sInf {C₀ : ℝ | 0 < C₀ ∧ ∃ C : Fin (p1 n t + 1) → ℝ, (∀ i, 0 < C i) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        (dynMat n t b δ).pseudospectrum ε ⊆
          Metric.ball 0 ((ε * C₀) ^ (1 / (jordanIndex n t : ℝ))) ∪
            ⋃ i : Fin (p1 n t + 1), Metric.ball (lam i) (ε * C i)} =
      ‖leadingZeroPoleMat hn ht2 b lam‖ := by
  classical
  have hN₀_pos : 0 < ‖leadingZeroPoleMat hn ht2 b lam‖ :=
    norm_pos_iff.mpr (leadingZeroPoleMat_ne_zero hn ht2 hδ hc0 lam hlam_inj hlam_root ht1)
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht1
  have hk₀_pos : (0 : ℝ) < (jordanIndex n t : ℝ) := by
    exact_mod_cast hℓ₀ ▸ jordanBlockSize_pos hn ht2 ℓ₀
  refine csInf_eq_of_gt_mem_and_lt_notMem (fun C₀ hC₀ ↦ ?_) (fun C₀ hC₀ ↦ ?_)
  · refine ⟨lt_trans hN₀_pos hC₀, fun i ↦ eigCondNum hn ht2 b lam i + 1,
      fun i ↦ by linarith [eigCondNum_pos hn ht2 hδ hc0 lam hlam_inj hlam_root i],
      pseudospectrum_subset_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hC₀
        (fun i ↦ by linarith)⟩
  · rcases hC₀ with ⟨hC₀_pos, C, hC_pos, ε₀, hε₀, hsub⟩
    by_contra hlt; push Not at hlt
    let C₀' : ℝ := (C₀ + ‖leadingZeroPoleMat hn ht2 b lam‖) / 2
    have hCC' : C₀ < C₀' := by dsimp [C₀']; linarith
    have hC'N : C₀' < ‖leadingZeroPoleMat hn ht2 b lam‖ := by dsimp [C₀']; linarith
    have hlam_ne0 : ∀ i, lam i ≠ 0 := fun i ↦ ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root i)
    have hne_fin : (Finset.univ : Finset (Fin (p1 n t + 1))).Nonempty :=
      ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    let sep : ℝ := Finset.univ.inf' hne_fin fun i ↦ ‖lam i‖
    have hsep_pos : 0 < sep :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ norm_pos_iff.mpr (hlam_ne0 i)
    let Cmax : ℝ := ∑ i : Fin (p1 n t + 1), C i
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    have hC_le_max : ∀ i, C i ≤ Cmax := fun i ↦
      Finset.single_le_sum (fun k _ ↦ (hC_pos k).le) (Finset.mem_univ i)
    let r₁ : ℝ := (C₀ * ε₀) ^ (1 / (jordanIndex n t : ℝ))
    let r₂ : ℝ := sep / 3
    let r₃ : ℝ := (C₀ * (sep / 3) / (Cmax + 1)) ^ (1 / (jordanIndex n t : ℝ))
    let r : ℝ := min r₁ (min r₂ r₃)
    have hr : 0 < r := lt_min (Real.rpow_pos_of_pos (mul_pos hC₀_pos hε₀) _)
      (lt_min (by positivity) (Real.rpow_pos_of_pos
        (div_pos (mul_pos hC₀_pos (by positivity)) (by linarith)) _))
    obtain ⟨z, hz0, hzr, hgt⟩ :=
      resolvent_norm_lower_near_zero_sharp hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hC'N hr
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let ε : ℝ := ‖z‖ ^ jordanIndex n t / C₀
    have hε_pos : 0 < ε := div_pos (pow_pos hzpos _) hC₀_pos
    have hε_le : ε ≤ ε₀ := by
      have hpow : ‖z‖ ^ jordanIndex n t ≤ C₀ * ε₀ := calc
        ‖z‖ ^ jordanIndex n t = ‖z‖ ^ (jordanIndex n t : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ r₁ ^ (jordanIndex n t : ℝ) :=
            Real.rpow_le_rpow hzpos.le (hzr.trans (min_le_left _ _)) hk₀_pos.le
        _ = C₀ * ε₀ := by
            dsimp [r₁]; rw [one_div]
            exact Real.rpow_inv_rpow (mul_pos hC₀_pos hε₀).le hk₀_pos.ne'
      exact (div_le_iff₀ hC₀_pos).mpr (by linarith)
    have hmem_ps : z ∈ (dynMat n t b δ).pseudospectrum ε := by
      rw [Matrix.mem_pseudospectrum_iff]
      refine ⟨hε_pos, Or.inr ?_⟩
      rw [show ε⁻¹ = C₀ * ‖z‖ ^ (-(jordanIndex n t : ℤ)) by
        dsimp [ε]; rw [inv_div, div_eq_mul_inv, _root_.zpow_neg, zpow_natCast]]
      exact lt_trans (mul_lt_mul_of_pos_right hCC' (zpow_pos hzpos _)) hgt
    rcases hsub ε hε_pos hε_le hmem_ps with hball0 | hballj
    · rw [Metric.mem_ball, dist_zero_right] at hball0
      have heq : (ε * C₀) ^ (1 / (jordanIndex n t : ℝ)) = ‖z‖ := by
        rw [show ε * C₀ = ‖z‖ ^ jordanIndex n t from div_mul_cancel₀ _ hC₀_pos.ne',
          ← Real.rpow_natCast, one_div, Real.rpow_rpow_inv hzpos.le hk₀_pos.ne']
      linarith
    · rcases Set.mem_iUnion.mp hballj with ⟨i, hi⟩
      rw [Metric.mem_ball, dist_eq_norm] at hi
      have hsepi : sep ≤ ‖lam i‖ := Finset.inf'_le (f := fun x ↦ ‖lam x‖) (Finset.mem_univ i)
      have hzr2 : ‖z‖ ≤ sep / 3 := hzr.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hzi_ge : sep / 3 < ‖z - lam i‖ := by
        have htri : ‖lam i‖ ≤ ‖z‖ + ‖z - lam i‖ := by
          simpa [norm_sub_rev] using norm_add_le z (lam i - z)
        linarith
      have hε_le' : ε ≤ (sep / 3) / (Cmax + 1) := by
        have hpow : ‖z‖ ^ jordanIndex n t ≤ C₀ * (sep / 3) / (Cmax + 1) := calc
          ‖z‖ ^ jordanIndex n t = ‖z‖ ^ (jordanIndex n t : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ r₃ ^ (jordanIndex n t : ℝ) :=
              Real.rpow_le_rpow hzpos.le (hzr.trans ((min_le_right _ _).trans (min_le_right _ _)))
                hk₀_pos.le
          _ = C₀ * (sep / 3) / (Cmax + 1) := by
              dsimp [r₃]; rw [one_div]
              exact Real.rpow_inv_rpow
                (div_nonneg (mul_nonneg hC₀_pos.le (by positivity)) (by linarith)) hk₀_pos.ne'
        dsimp [ε]; rw [div_le_iff₀ hC₀_pos]
        linarith [show C₀ * (sep / 3) / (Cmax + 1) = sep / 3 / (Cmax + 1) * C₀ by ring]
      have h2 : C i / (Cmax + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hC_le_max i])
      have hεCi : ε * C i ≤ sep / 3 := calc
        ε * C i ≤ ((sep / 3) / (Cmax + 1)) * C i :=
          mul_le_mul_of_nonneg_right hε_le' (hC_pos i).le
        _ = (sep / 3) * (C i / (Cmax + 1)) := by ring
        _ ≤ (sep / 3) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = sep / 3 := mul_one _
      linarith

/-- Exact asymptotic infimum of $C_0(t)$ in Theorem 3.8 (`eq:upperPS`) for the paper's exponent
$(t + 1)/(n + t + 1)$: the infimum equals $0$. -/
theorem sInf_pseudospectrum_const_zero_paper :
    sInf {C₀ : ℝ | 0 < C₀ ∧ ∃ C : Fin (p1 n t + 1) → ℝ, (∀ i, 0 < C i) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        (dynMat n t b δ).pseudospectrum ε ⊆
          Metric.ball 0 ((ε * C₀) ^ (((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ))) ∪
            ⋃ i : Fin (p1 n t + 1), Metric.ball (lam i) (ε * C i)} = 0 := by
  have hset : {C₀ : ℝ | 0 < C₀ ∧ ∃ C : Fin (p1 n t + 1) → ℝ, (∀ i, 0 < C i) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        (dynMat n t b δ).pseudospectrum ε ⊆
          Metric.ball 0 ((ε * C₀) ^ (((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ))) ∪
            ⋃ i : Fin (p1 n t + 1), Metric.ball (lam i) (ε * C i)} = Set.Ioi 0 :=
    Set.ext fun C₀ ↦ ⟨And.left, fun hC₀ ↦
      ⟨hC₀, fun i ↦ eigCondNum hn ht2 b lam i + 1,
        fun i ↦ by linarith [eigCondNum_pos hn ht2 hδ hc0 lam hlam_inj hlam_root i],
        pseudospectrum_subset_paper_small hn ht1 ht2 hδ hc0 lam hlam_inj hlam_root hC₀
          (fun i ↦ by linarith)⟩⟩
  rw [hset, csInf_Ioi]

end Thm38

/-- Theorem 3.8 (`eq:upperPS`) at any fixed $\varepsilon > 0$: because the
$\varepsilon$-pseudospectrum is bounded, there exist $C_0 > 0$ and $C_j > 0$ satisfying eq.
`(3.26)` at that single $\varepsilon$. -/
theorem pseudospectrum_subset_fixed_eps {n t : ℕ} (b δ : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ > 0, ∃ C : Fin (p1 n t + 1) → ℝ, (∀ j, 0 < C j) ∧
      (dynMat n t b δ).pseudospectrum ε ⊆
        Metric.ball 0 ((ε * C₀) ^ (((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ))) ∪
          ⋃ j : Fin (p1 n t + 1), Metric.ball (lam j) (ε * C j) := by
  let R : ℝ := ‖dynMat n t b δ‖ + ε + 1
  have hR : 0 < R := by positivity
  let α : ℝ := ((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ)
  have hα : 0 < α := by positivity
  refine ⟨R ^ α⁻¹ / ε, div_pos (Real.rpow_pos_of_pos hR _) hε, fun _ ↦ 1, fun _ ↦ zero_lt_one,
    fun z hz ↦ Or.inl ?_⟩
  rw [Metric.mem_ball, dist_zero_right,
    show (ε * (R ^ α⁻¹ / ε)) ^ α = R by
      rw [mul_div_cancel₀ _ hε.ne', Real.rpow_inv_rpow hR.le hα.ne']]
  linarith [Matrix.norm_le_of_mem_pseudospectrum hz]

/-- At any single fixed $\varepsilon > 0$, the infimum of $C_j > 0$ over tuples $(C_0, C)$
satisfying `(3.26)` equals $0$, demonstrating that the infimum characterization in Theorem 3.8
holds only asymptotically as $\varepsilon \to 0^+$. -/
theorem sInf_pseudospectrum_const_nonzero_fixed_eps {n t : ℕ} (b δ : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) {ε : ℝ} (hε : 0 < ε) (j : Fin (p1 n t + 1)) :
    sInf {c : ℝ | 0 < c ∧ ∃ C₀ > 0, ∃ C : Fin (p1 n t + 1) → ℝ,
      C j = c ∧ (∀ i, 0 < C i) ∧
        (dynMat n t b δ).pseudospectrum ε ⊆
          Metric.ball 0 ((ε * C₀) ^ (((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ))) ∪
            ⋃ i : Fin (p1 n t + 1), Metric.ball (lam i) (ε * C i)} = 0 := by
  let R : ℝ := ‖dynMat n t b δ‖ + ε + 1
  have hR : 0 < R := by positivity
  let α : ℝ := ((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ)
  have hα : 0 < α := by positivity
  let C₀ : ℝ := R ^ α⁻¹ / ε
  have hset : {c : ℝ | 0 < c ∧ ∃ C₀ > 0, ∃ C : Fin (p1 n t + 1) → ℝ,
      C j = c ∧ (∀ i, 0 < C i) ∧
        (dynMat n t b δ).pseudospectrum ε ⊆
          Metric.ball 0 ((ε * C₀) ^ α) ∪
            ⋃ i : Fin (p1 n t + 1), Metric.ball (lam i) (ε * C i)} = Set.Ioi 0 :=
    Set.ext fun c ↦ ⟨And.left, fun hc ↦ ⟨hc, C₀, div_pos (Real.rpow_pos_of_pos hR _) hε,
      fun _ ↦ c, rfl, fun _ ↦ hc, fun z hz ↦ Or.inl (by
        rw [Metric.mem_ball, dist_zero_right,
          show (ε * C₀) ^ α = R by
            dsimp [C₀]; rw [mul_div_cancel₀ _ hε.ne', Real.rpow_inv_rpow hR.le hα.ne']]
        linarith [Matrix.norm_le_of_mem_pseudospectrum hz])⟩⟩
  rw [hset, csInf_Ioi]

/-! ### Remark 3.9: Shrinkage, Exponent Monotonicity, and Exact $b = 0$ Bridge -/

/-- Remark 3.9(i) (`thm:remarks_PS`): the intersection of all $\varepsilon$-pseudospectra equals
the exact spectrum, and the zero-eigenvalue disk radius $(\varepsilon C_0)^{(t+1)/(n+t+1)}$
shrinks to $0$ as $\varepsilon \to 0^+$. -/
theorem pseudospectrum_iInter_eq_spectrum (n t : ℕ) (b δ : ℂ) :
    (⋂ (ε : ℝ) (_ : 0 < ε), (dynMat n t b δ).pseudospectrum ε) = spectrum ℂ (dynMat n t b δ) ∧
      ∀ C₀ > 0, Filter.Tendsto
        (fun ε : ℝ ↦ (ε * C₀) ^ (((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  constructor
  · ext z; simp only [Set.mem_iInter]
    refine ⟨fun hz ↦ ?_, fun hz ε hε ↦ Matrix.spectrum_subset_pseudospectrum _ hε hz⟩
    by_contra hspec
    let ε : ℝ := (‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hres := (mem_pseudospectrum_dynMat_iff_resolvent b δ hspec hε).mp (hz ε hε)
    have hinv : ε⁻¹ = ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - dynMat n t b δ)⁻¹‖ + 1 := inv_inv _
    linarith
  · intro C₀ _
    set α : ℝ := ((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ)
    have hα : 0 < α := by positivity
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ ε * C₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun ε : ℝ ↦ ε * C₀) (nhds (0 : ℝ)) (nhds (0 * C₀)) :=
        (continuous_id.mul continuous_const).tendsto 0
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ α) (nhds (0 : ℝ)) (nhds ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hα.le).continuousAt.tendsto
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using hpow.comp hmul

/-- The pseudospectral scaling exponent $(t + 1) / (n + t + 1)$ from Theorem 3.8 and Remark 3.9.
-/
def psExponent (n t : ℕ) : ℝ :=
  ((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ)

/-- Definitional expansion of `psExponent`. -/
theorem psExponent_def (n t : ℕ) :
    psExponent n t = ((t + 1 : ℕ) : ℝ) / ((n + t + 1 : ℕ) : ℝ) := by rfl

/-- Remark 3.9(ii): for fixed $n \ge 1$, the exponent $(t + 1)/(n + t + 1)$ is strictly increasing
in $t$, taking value $2 / (n + 2)$ at $t = 1$ and $(n - 1) / (2 n - 1)$ at $t = n - 2$
($n \ge 2$). -/
theorem psExponent_strictMono_t {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (psExponent n) ∧
      psExponent n 1 = 2 / ((n : ℝ) + 2) ∧
      (2 ≤ n → psExponent n (n - 2) = ((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) := by
  refine ⟨fun t₁ t₂ hlt ↦ ?_, ?_, fun hn2 ↦ ?_⟩
  · rw [psExponent_def, psExponent_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have ht_lt : (t₁ : ℝ) < (t₂ : ℝ) := Nat.cast_lt.mpr hlt
    push_cast; nlinarith
  · rw [psExponent_def]; push_cast; ring
  · rw [psExponent_def,
      show ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 by
        rw [show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one],
      show ((n + (n - 2) + 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by
        rw [show n + (n - 2) + 1 = 2 * n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ 2 * n),
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]]

/-- Remark 3.9(ii): at the terminal time $t = n - 2$, the exponent $(n - 1)/(2 n - 1)$ converges
to $1 / 2$ as $n \to \infty$. -/
theorem psExponent_terminal_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ psExponent n (n - 2)) Filter.atTop (nhds (1 / 2)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ))⁻¹) / (2 - ((n : ℝ))⁻¹))
      Filter.atTop (nhds ((1 - 0) / (2 - 0))) :=
    (tendsto_const_nhds.sub hinv).div (tendsto_const_nhds.sub hinv) (by norm_num)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ))⁻¹) / (2 - ((n : ℝ))⁻¹))
      Filter.atTop (nhds (1 / 2)) := by simpa using hlim0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [(psExponent_strictMono_t (by omega : 1 ≤ n)).2.2 hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Remark 3.9(iii): for fixed $t$, the exponent $n \mapsto (t + 1)/(n + t + 1)$ is strictly
decreasing in $n$. -/
theorem psExponent_strictAnti_n (t : ℕ) : StrictAnti (fun n : ℕ ↦ psExponent n t) := by
  intro n₁ n₂ hlt; dsimp only; rw [psExponent_def, psExponent_def]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by exact_mod_cast (by omega))

/-- Remark 3.9(iii): for fixed $t$, the exponent $(t + 1)/(n + t + 1) \to 0$ as $n \to \infty$. -/
theorem psExponent_tendsto_zero_n (t : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ psExponent n t) Filter.atTop (nhds 0) := by
  have hadd : Filter.Tendsto (fun n : ℕ ↦ ((n + t + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by exact_mod_cast (by omega : n ≤ n + t + 1))
      tendsto_natCast_atTop_atTop
  simpa [psExponent_def, div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hadd)

/-! ### Exact $b = 0$ Bridge to Appendix B -/

private lemma superdiagonalShiftInv_zero (n : ℕ) :
    PaperLib.Matrix.superdiagonalShiftInv n (0 : ℂ) = 1 := by
  simpa using PaperLib.Matrix.one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv n (0 : ℂ)

private lemma downShift_mulVec_stdBasisVec_bridge {n k : ℕ} (j : Fin n) (hj : (j : ℕ) + k < n) :
    downShift n k *ᵥ stdBasisVec n j = stdBasisVec n ⟨(j : ℕ) + k, hj⟩ := by
  ext i; rw [downShift_mulVec_apply, stdBasisVec_apply]
  by_cases hi : k ≤ (i : ℕ)
  · simp only [hi, ↓reduceDIte, stdBasisVec_apply, Fin.ext_iff]; exact if_congr (by omega) rfl rfl
  · simp [hi, Fin.ext_iff, show (i : ℕ) ≠ (j : ℕ) + k by omega]

/-- Exact $b = 0$ bridge for generalized right-eigenvectors: `genRightEigVec` at $b = 0$
coincides with the closed-form Appendix B vector `bZeroRightEigVec`. -/
theorem genRightEigVec_b_zero {n t : ℕ} (ht : t + 1 ≤ n) (ℓ : Fin t)
    (q : Fin (jordanBlockSize n t ℓ)) :
    genRightEigVec n t ht 0 ℓ q.1 = bZeroRightEigVec n t ℓ q := by
  rcases q with ⟨m, hm⟩
  induction m with
  | zero => rw [genRightEigVec_zero, rightEigVecBase_def, bZeroRightEigVec_def]; simp
  | succ m ih =>
    have hm' : m < jordanBlockSize n t ℓ := Nat.lt_of_succ_lt hm
    have hlt := (mul_add_lt_iff_lt_jordanBlockSize ℓ (m + 1)).mpr hm
    rw [genRightEigVec_succ, ih hm', jordanStep_def, superdiagonalShiftInv_zero,
      Matrix.one_mulVec, bZeroRightEigVec_def, Matrix.mulVec_sub]
    have h1 : downShift n (t + 1) *ᵥ
        stdBasisVec n ⟨m * (t + 1), by
          have := (mul_add_lt_iff_lt_jordanBlockSize ℓ m).mpr hm'; omega⟩ =
        stdBasisVec n ⟨(m + 1) * (t + 1), by omega⟩ := by
      rw [downShift_mulVec_stdBasisVec_bridge _ (by simp; nlinarith)]
      congr 1; exact Fin.ext (by simp; ring)
    have h2 : downShift n (t + 1) *ᵥ
        stdBasisVec n ⟨m * (t + 1) + ((ℓ : ℕ) + 1),
          (mul_add_lt_iff_lt_jordanBlockSize ℓ m).mpr hm'⟩ =
        stdBasisVec n ⟨(m + 1) * (t + 1) + ((ℓ : ℕ) + 1), hlt⟩ := by
      rw [downShift_mulVec_stdBasisVec_bridge _ (by simp; nlinarith)]
      congr 1; exact Fin.ext (by simp; ring)
    rw [h1, h2, vecSum_sub, vecSum_stdBasisVec, vecSum_stdBasisVec, sub_self, neg_zero, zero_smul,
      zero_add, bZeroRightEigVec_def]

private lemma bZeroLeftEigVec_vecMul_pow_eq_zero {n t : ℕ} (δ : ℂ) (ℓ : Fin t) :
    ∀ (k : ℕ) (hk : k < jordanBlockSize n t ℓ),
      bZeroLeftEigVec n t ℓ ⟨jordanBlockSize n t ℓ - 1 - k, by omega⟩ ᵥ*
        (dynMat n t 0 δ ^ (k + 1)) = 0
  | 0, hk => by
    have h0 : (⟨jordanBlockSize n t ℓ - 1 - 0, by omega⟩ : Fin (jordanBlockSize n t ℓ)) =
        ⟨jordanBlockSize n t ℓ - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
      Fin.ext (Nat.sub_zero _)
    rw [pow_one, h0]
    exact bZeroLeftEigVec_left_chain_top δ ℓ (by omega)
  | k + 1, hk => by
    rw [pow_succ', ← Matrix.vecMul_vecMul,
      bZeroLeftEigVec_left_chain_step δ ℓ ⟨jordanBlockSize n t ℓ - 1 - (k + 1), by omega⟩
        (by dsimp; omega)]
    have hidx : (⟨jordanBlockSize n t ℓ - 1 - (k + 1) + 1, by omega⟩ :
        Fin (jordanBlockSize n t ℓ)) = ⟨jordanBlockSize n t ℓ - 1 - k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact bZeroLeftEigVec_vecMul_pow_eq_zero δ ℓ k (by omega)

private lemma dynMat_pow_mulVec_nonZeroRightEigVec {n t : ℕ} (hn : 1 ≤ n) {b δ z : ℂ}
    (hδ : δ ≠ 0) (hz0 : z ≠ 0) (hz : (eigenPoly n t b δ).IsRoot z) :
    ∀ k : ℕ, dynMat n t b δ ^ k *ᵥ nonZeroRightEigVec n t b z =
      z ^ k • nonZeroRightEigVec n t b z
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, dynMat_pow_mulVec_nonZeroRightEigVec hn hδ hz0 hz k,
      Matrix.mulVec_smul, dynMat_mulVec_nonZeroRightEigVec hn hδ hz0 hz, smul_smul, pow_succ]

private lemma jordanBasisCol_inl {n t : ℕ} (ht : t + 1 ≤ n) (b : ℂ) (lam : Fin (p1 n t + 1) → ℂ)
    (ℓ : Fin t) (q : Fin (jordanBlockSize n t ℓ)) :
    jordanBasisCol ht b lam (Sum.inl ⟨ℓ, q⟩) = genRightEigVec n t ht b ℓ q.1 := rfl

private lemma jordanBasisCol_inr {n t : ℕ} (ht : t + 1 ≤ n) (b : ℂ) (lam : Fin (p1 n t + 1) → ℂ)
    (j : Fin (p1 n t + 1)) :
    jordanBasisCol ht b lam (Sum.inr j) = nonZeroRightEigVec n t b (lam j) := rfl

/-- Exact $b = 0$ bridge for generalized left-eigenvectors: `genLeftEigVec` extracted from
$W(t) = (V(t)^{-1})^\dagger$ at $b = 0$ coincides identically with the explicit Appendix B vector
`bZeroLeftEigVec`. -/
theorem genLeftEigVec_b_zero {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) {δ : ℂ} (hδ : δ ≠ 0)
    (lam : Fin (p1 n t + 1) → ℂ) (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ j, (eigenPoly n t 0 δ).IsRoot (lam j)) (ℓ : Fin t)
    (p : Fin (jordanBlockSize n t ℓ)) :
    genLeftEigVec hn ht2 0 lam ℓ p = bZeroLeftEigVec n t ℓ p := by
  have hc0 : c0Const n t 0 ≠ 0 := by
    simpa using c0Const_ne_zero_of_nonneg (n := n) (t := t) (by omega) (le_refl (0 : ℝ))
  have horth_nz : ∀ j : Fin (p1 n t + 1),
      dotProduct (star (bZeroLeftEigVec n t ℓ p)) (nonZeroRightEigVec n t 0 (lam j)) = 0 := by
    intro j
    have hlam_ne0 : lam j ≠ 0 := ne_zero_of_isRoot_eigenPoly hδ hc0 (hlam_root j)
    let k : ℕ := jordanBlockSize n t ℓ - 1 - p.1
    have hp_eq : (⟨jordanBlockSize n t ℓ - 1 - k, by omega⟩ : Fin (jordanBlockSize n t ℓ)) = p :=
      Fin.ext (by dsimp [k]; omega)
    have hkill : bZeroLeftEigVec n t ℓ p ᵥ* (dynMat n t 0 δ ^ (k + 1)) = 0 := by
      simpa [hp_eq] using bZeroLeftEigVec_vecMul_pow_eq_zero (n := n) δ ℓ k (by omega)
    have hmul : (lam j) ^ (k + 1) *
        dotProduct (star (bZeroLeftEigVec n t ℓ p)) (nonZeroRightEigVec n t 0 (lam j)) = 0 := by
      rw [star_bZeroLeftEigVec, ← smul_eq_mul, ← dotProduct_smul,
        ← dynMat_pow_mulVec_nonZeroRightEigVec (by omega) hδ hlam_ne0 (hlam_root j) (k + 1),
        Matrix.dotProduct_mulVec, hkill, zero_dotProduct]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hlam_ne0)
  set V := jordanBasisMat hn ht2 0 lam
  set W := jordanDualMat hn ht2 0 lam
  set e := jordanIdxEquiv hn ht2
  let u : Fin n → ℂ := star (bZeroLeftEigVec n t ℓ p) - star (genLeftEigVec hn ht2 0 lam ℓ p)
  have huV : u ᵥ* V = 0 := by
    ext c; obtain ⟨x, rfl⟩ := e.surjective c
    dsimp only [u]; rw [Pi.zero_apply, Matrix.sub_vecMul, Pi.sub_apply]
    have hcol : ∀ w : Fin n → ℂ,
        (w ᵥ* V) (e x) = dotProduct w (jordanBasisCol (by omega) 0 lam x) :=
      fun w ↦ by
        rw [Matrix.vecMul, dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show V i (e x) = jordanBasisCol (by omega) 0 lam x i by
            simpa [Matrix.col_apply] using congrFun (jordanBasisMat_col_equiv hn ht2 0 lam x) i]
    rw [hcol, hcol, sub_eq_zero]
    rcases x with ⟨r, q⟩ | j
    · rw [jordanBasisCol_inl, genRightEigVec_b_zero (by omega) r q, bZeroLeftEigVec_biorthonormal,
        ← genRightEigVec_b_zero (by omega) r q,
        dotProduct_star_genLeftEigVec_genRightEigVec hn ht2 hδ hc0 lam hlam_inj hlam_root ℓ r p q]
      have hiff : (ℓ = r ∧ p.1 = q.1) ↔
          ((⟨ℓ, p⟩ : Σ k : Fin t, Fin (jordanBlockSize n t k)) = ⟨r, q⟩) :=
        ⟨fun ⟨h1, h2⟩ ↦ by subst h1; exact congrArg (Sigma.mk ℓ) (Fin.ext h2),
         fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
      exact if_congr hiff rfl rfl
    · rw [jordanBasisCol_inr, horth_nz j]
      have h1 := congrFun (congrFun
        (jordanDualMat_conjTranspose_mul_jordanBasisMat hn ht2 hδ hc0 lam hlam_inj hlam_root)
        (e (Sum.inl ⟨ℓ, p⟩))) (e (Sum.inr j))
      have hLHS : (Wᴴ * V) (e (Sum.inl ⟨ℓ, p⟩)) (e (Sum.inr j)) =
          dotProduct (star (genLeftEigVec hn ht2 0 lam ℓ p))
            (nonZeroRightEigVec n t 0 (lam j)) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hV : V i (e (Sum.inr j)) = nonZeroRightEigVec n t 0 (lam j) i := by
          simpa [Matrix.col_apply, jordanBasisCol_inr] using
            congrFun (jordanBasisMat_col_equiv hn ht2 0 lam (Sum.inr j)) i
        have hW : Wᴴ (e (Sum.inl ⟨ℓ, p⟩)) i = star (genLeftEigVec hn ht2 0 lam ℓ p) i := rfl
        rw [hV, hW]
      have hRHS : (1 : Matrix (Fin n) (Fin n) ℂ) (e (Sum.inl ⟨ℓ, p⟩)) (e (Sum.inr j)) = 0 := by
        simp [e.injective.eq_iff]
      rw [hLHS, hRHS] at h1; exact h1.symm
  have hu0 : u = 0 := calc
    u = u ᵥ* (1 : Matrix (Fin n) (Fin n) ℂ) := (Matrix.vecMul_one u).symm
    _ = u ᵥ* (V * Wᴴ) := by
        rw [jordanBasisMat_mul_jordanDualMat_conjTranspose hn ht2 hδ hc0 lam hlam_inj hlam_root]
    _ = (u ᵥ* V) ᵥ* Wᴴ := (Matrix.vecMul_vecMul u V Wᴴ).symm
    _ = 0 := by rw [huV, Matrix.zero_vecMul]
  simpa using congrArg star (sub_eq_zero.mp hu0).symm

/-- Exact $b = 0$ bridge for the maximal generalized condition number: `maxGenCondNum` at $b = 0$
equals the closed-form Appendix B quantity `bZeroGenCondNum`. -/
theorem maxGenCondNum_b_zero {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2)
    {δ : ℂ} (hδ : δ ≠ 0) (lam : Fin (p1 n t + 1) → ℂ) (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ j, (eigenPoly n t 0 δ).IsRoot (lam j)) :
    maxGenCondNum hn ht1 ht2 0 lam = bZeroGenCondNum n t ht1 ht2 := by
  have hpt : ∀ ℓ : Fin t,
      genCondNum hn ht2 0 lam ℓ = bZeroGenCondNumEll n t ht1 ht2 ℓ := fun ℓ ↦ by
    change ‖WithLp.toLp 2 (genRightEigVec n t (by omega) 0 ℓ 0)‖ *
        ‖WithLp.toLp 2 (genLeftEigVec hn ht2 0 lam ℓ
          ⟨jordanBlockSize n t ℓ - 1, Nat.sub_lt (jordanBlockSize_pos hn ht2 ℓ) Nat.one_pos⟩)‖ =
      ‖WithLp.toLp 2 (bZeroRightEigVec n t ℓ ⟨0, jordanBlockSize_pos hn ht2 ℓ⟩)‖ *
        ‖WithLp.toLp 2 (bZeroLeftEigVec n t ℓ
          ⟨jordanBlockSize n t ℓ - 1, Nat.sub_lt (jordanBlockSize_pos hn ht2 ℓ) Nat.one_pos⟩)‖
    rw [genRightEigVec_b_zero (n := n) (t := t) (by omega) ℓ ⟨0, jordanBlockSize_pos hn ht2 ℓ⟩,
      genLeftEigVec_b_zero hn ht2 hδ lam hlam_inj hlam_root ℓ
        ⟨jordanBlockSize n t ℓ - 1, Nat.sub_lt (jordanBlockSize_pos hn ht2 ℓ) Nat.one_pos⟩]
  exact le_antisymm
    (Finset.sup'_le _ _ fun ℓ hℓ ↦
      (hpt ℓ).le.trans (Finset.le_sup' (bZeroGenCondNumEll n t ht1 ht2) hℓ))
    (Finset.sup'_le _ _ fun ℓ hℓ ↦
      (hpt ℓ).symm.le.trans (Finset.le_sup' (genCondNum hn ht2 0 lam) hℓ))

/-- Sharp $b = 0$ maximum in Remark 3.9(ii): for every $n \ge 3$ and $1 \le t \le n - 2$,
$t \kappa_0(t) \le 2 (n - 2)$, with equality attained at the terminal time $t = n - 2$. -/
theorem bZero_max_tkappa0_eq {n : ℕ} (hn : 3 ≤ n) :
    (∀ (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2),
      (t : ℝ) * bZeroGenCondNum n t ht1 ht2 ≤ 2 * ((n - 2 : ℕ) : ℝ)) ∧
      ((n - 2 : ℕ) : ℝ) * bZeroGenCondNum n (n - 2) (by omega) le_rfl =
        2 * ((n - 2 : ℕ) : ℝ) := by
  refine ⟨fun t ht1 ht2 ↦ ?_, mul_bZeroGenCondNum_terminal hn⟩
  have ht_le : (t : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr ht2
  by_cases hξ0 : xi n t = 0
  · rw [mul_bZeroGenCondNum_xi_zero ht1 ht2 hξ0]
    have hdiv : 2 * (t : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    have hsqrt : Real.sqrt (2 * (t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ 2 := calc
      Real.sqrt (2 * (t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  · by_cases hξ1 : xi n t = 1
    · rw [mul_bZeroGenCondNum_xi_one ht1 ht2 hξ1]; linarith
    · have hbound := (mul_bZeroGenCondNum_ge_two ht1 ht2 (by omega : 2 ≤ xi n t)).2.1
      have hsq : Real.sqrt (2 * (t : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤ 2 * (t : ℝ) := calc
        Real.sqrt (2 * (t : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤ Real.sqrt ((2 * (t : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by
            rw [Nat.cast_sub ht1, Nat.cast_one]; nlinarith [Nat.cast_nonneg (α := ℝ) t])
        _ = 2 * (t : ℝ) := Real.sqrt_sq (by positivity)
      linarith

/-! ### Boundary Times ($t = 0$ and $t = T = n - 2$) -/

/-- Boundary time $t = 0$: the zero eigenvalue has algebraic multiplicity $a_0(0) = 0$ and the
dynamical matrix $S^{(b)}(0, \delta J)$ is nonsingular whenever $\delta \ne 0$ and
$c_0(n, 0, b) \ne 0$. -/
theorem boundary_zero_time {n : ℕ} (hn : 1 ≤ n) {b δ : ℂ} (hδ : δ ≠ 0)
    (hc0 : c0Const n 0 b ≠ 0) :
    a0Formula n 0 = 0 ∧
      Polynomial.rootMultiplicity 0 (dynMat n 0 b δ).charpoly = 0 ∧
      LinearMap.ker (dynMat n 0 b δ).mulVecLin = ⊥ := by
  have ha0 : a0Formula n 0 = 0 := by rw [a0Formula_def, p1_def]; simp; omega
  refine ⟨ha0, by rw [rootMultiplicity_zero_charpoly_dynMat hn hδ hc0, ha0], ?_⟩
  rw [Submodule.eq_bot_iff]; intro v hv
  obtain ⟨hvan, hsum⟩ := (mem_ker_dynMat_iff hn b hδ v).mp hv
  have hv0 : v ⟨0, hn⟩ = 0 := by
    rw [vecSum_def, Finset.sum_eq_single ⟨0, hn⟩] at hsum
    · exact hsum
    · intro j _ hj; exact hvan j (by have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h); omega)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  ext j; by_cases hj0 : (j : ℕ) = 0
  · exact (show j = ⟨0, hn⟩ from Fin.ext hj0) ▸ hv0
  · exact hvan j (by omega)

private lemma dynJordanForm_eq {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2)
    (lam : Fin (p1 n t + 1) → ℂ) :
    dynJordanForm hn ht2 lam =
      Matrix.jordanNormalMatrix (dynBlockSizes n t) (dynBlockEigs n t lam)
        (sum_dynBlockSizes hn ht2) := rfl

/-- Terminal time $t = T = n - 2$ ($n \ge 3$): $a_0(n - 2) = n - 2$, every zero Jordan block
has size $1$ ($k_0(n - 2) = 1$), and `dynJordanForm` is strictly diagonal. -/
theorem boundary_final_time_diag {n : ℕ} (hn : 3 ≤ n)
    (lam : Fin (p1 n (n - 2) + 1) → ℂ) :
    a0Formula n (n - 2) = n - 2 ∧
      jordanIndex n (n - 2) = 1 ∧
      (∀ ℓ : Fin (n - 2), jordanBlockSize n (n - 2) ℓ = 1) ∧
      (dynJordanForm (n := n) (t := n - 2) (by omega) le_rfl lam).IsDiag := by
  have hdiv : n / (n - 2 + 1) = 1 := by
    conv_lhs => arg 1; rw [show n = (n - 2 + 1) * 1 + 1 by omega]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hxi : xi n (n - 2) = 1 := by
    rw [xi_def]
    conv_lhs => arg 1; rw [show n = (n - 2 + 1) * 1 + 1 by omega]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hp1 : p1 n (n - 2) = 1 := by
    rw [p1_def, show n - 2 + 1 = n - 1 by omega, Nat.div_self (by omega)]
  have ha0 : a0Formula n (n - 2) = n - 2 := by rw [a0Formula_def, hp1]; omega
  have hk0 : jordanIndex n (n - 2) = 1 := by rw [jordanIndex_def, hxi, hdiv]; simp
  have hd : ∀ ℓ : Fin (n - 2), jordanBlockSize n (n - 2) ℓ = 1 := fun ℓ ↦ by
    rw [jordanBlockSize_def, hxi, hdiv]; simp
  refine ⟨ha0, hk0, hd, fun i j hij ↦ ?_⟩
  dsimp only
  rw [dynJordanForm_eq, Matrix.jordanNormalMatrix_apply]
  dsimp only
  split_ifs with hblock
  · exfalso
    set e := finSigmaFinEquiv.trans (finCongr (sum_dynBlockSizes (n := n) (t := n - 2)
      (by omega) le_rfl))
    have hsz1 : dynBlockSizes n (n - 2) (e.symm i).1 = 1 := by
      by_cases hlt : ((e.symm i).1 : ℕ) < n - 2
      · rw [show (e.symm i).1 = Fin.castAdd (p1 n (n - 2) + 1) ⟨(e.symm i).1.1, hlt⟩ from
          Fin.ext rfl, dynBlockSizes_castAdd]
        exact hd ⟨(e.symm i).1.1, hlt⟩
      · rw [show (e.symm i).1 = Fin.natAdd (n - 2) ⟨(e.symm i).1.1 - (n - 2), by omega⟩ from
          Fin.ext (by simp; omega), dynBlockSizes_natAdd]
    have hsz2 : dynBlockSizes n (n - 2) (e.symm j).1 = 1 := hblock ▸ hsz1
    have h1 := (e.symm i).2.2
    have h2 := (e.symm j).2.2
    exact hij (e.symm.injective (Sigma.ext hblock
      (Fin.heq_ext_iff (congrArg (dynBlockSizes n (n - 2)) hblock) |>.mpr (by omega))))
  · rfl

/-- Intermediate-time strict defectivity (Sec. 1(iii)): for $n \ge 4$, $1 \le t \le n - 3$,
$\delta \ne 0$, and $c_0(n, t, b) \ne 0$, the zero eigenvalue satisfies $g_0(t) = t < a_0(t)$ and
Jordan index $k_0(t) \ge 2$. -/
theorem strict_defectivity_intermediate {n t : ℕ} (hn : 4 ≤ n) (ht1 : 1 ≤ t) (ht3 : t ≤ n - 3)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) :
    t < a0Formula n t ∧
      Module.finrank ℂ (Module.End.eigenspace (dynMat n t b δ).mulVecLin 0) <
        Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) ∧
      2 ≤ jordanIndex n t := by
  have ht2 : t ≤ n - 2 := by omega
  have hlt : t < a0Formula n t := by
    rw [a0Formula_def, p1_def]
    set q := (n - 1) / (t + 1)
    have hq_mul : q * (t + 1) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (t + 1)
    have hq_add : q + t + 1 ≤ n - 1 := by
      by_cases hq2 : 2 ≤ q
      · have h2t : 2 * t ≤ q * t := Nat.mul_le_mul_right t hq2
        have hmul : q * (t + 1) = q * t + q := by ring
        omega
      · omega
    omega
  have hfin :
      Module.finrank ℂ (Module.End.eigenspace (dynMat n t b δ).mulVecLin 0) <
        Module.finrank ℂ (Module.End.maxGenEigenspace (dynMat n t b δ).mulVecLin 0) := by
    rw [geometric_multiplicity_zero (by omega) ht2 b hδ,
      finrank_maxGenEigenspace_zero_eq (by omega) hδ hc0]
    exact hlt
  have hk0 : 2 ≤ jordanIndex n t := by
    rw [jordanIndex_def, xi_def]
    have hdiv_pos : 1 ≤ n / (t + 1) := Nat.div_pos (by omega) (by omega)
    by_cases h2 : 2 ≤ n / (t + 1)
    · split_ifs <;> omega
    · have hdm := Nat.div_add_mod n (t + 1)
      rw [show n / (t + 1) = 1 by omega, mul_one] at hdm
      split_ifs <;> omega
  exact ⟨hlt, hfin, hk0⟩

/-- Terminal-time diagonalizability (Sec. 1(iv)): for $n \ge 3$, any $b \in \mathbb{C}$, and any
$\delta \ne 0$ with $n^2 \delta + 4 \ne 0$ (in particular, all real $\delta > 0$),
$S^{(b)}(n - 2, \delta J)$ is similar to a diagonal matrix. -/
theorem boundary_final_time_similar_diag {n : ℕ} (hn : 3 ≤ n) (b : ℂ) {δ : ℂ} (hδ : δ ≠ 0)
    (hdisc : (n : ℂ) ^ 2 * δ + 4 ≠ 0) :
    ∃ D : Matrix (Fin n) (Fin n) ℂ, D.IsDiag ∧ Matrix.IsSimilar (dynMat n (n - 2) b δ) D := by
  have hp1 : p1 n (n - 2) = 1 := by
    rw [p1_def, show n - 2 + 1 = n - 1 by omega, Nat.div_self (by omega)]
  have hc0_eq : eigenPolyCoeff n (n - 2) b 1 = 1 := by
    rw [eigenPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [show n - 2 + 1 < n by omega, show ¬ (n - 2 + 1 + 1 < n) by omega,
      show n - (n - 2 + 1) = 1 by omega]
  have hc0 : c0Const n (n - 2) b ≠ 0 := by rw [c0Const_def, hp1, hc0_eq]; exact one_ne_zero
  set Δ : ℂ := δ * ((n : ℂ) ^ 2 * δ + 4)
  set r : ℂ := Complex.exp (Complex.log Δ / 2)
  have hr_ne : r ≠ 0 := Complex.exp_ne_zero _
  have hr_sq : r ^ 2 = Δ := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (mul_ne_zero hδ hdisc)]
  let lam : Fin (p1 n (n - 2) + 1) → ℂ := fun j ↦
    if j.1 = 0 then ((n : ℂ) * δ + r) / 2 else ((n : ℂ) * δ - r) / 2
  have hinj : Function.Injective lam := by
    intro j k hjk
    have hne : ((n : ℂ) * δ + r) / 2 ≠ ((n : ℂ) * δ - r) / 2 := fun h ↦
      hr_ne (by linear_combination h)
    by_cases hj : j.1 = 0 <;> by_cases hk : k.1 = 0
    · exact Fin.ext (by omega)
    · exfalso; simp only [lam, hj, hk, ↓reduceIte] at hjk; exact hne hjk
    · exfalso; simp only [lam, hj, hk, ↓reduceIte] at hjk; exact hne hjk.symm
    · exact Fin.ext (by have := j.2; have := k.2; omega)
  have hroot : ∀ j, (eigenPoly n (n - 2) b δ).IsRoot (lam j) := fun j ↦ by
    rw [Polynomial.IsRoot, eigenPoly_eval, hp1, Finset.sum_range_succ, Finset.sum_range_one,
      eigenPolyCoeff_zero, hc0_eq]
    dsimp only [lam]; split_ifs <;> linear_combination hr_sq / 4
  exact ⟨dynJordanForm (n := n) (t := n - 2) (by omega) le_rfl lam,
    (boundary_final_time_diag hn lam).2.2.2,
    dynMat_isSimilar_jordanForm (by omega) le_rfl hδ hc0 lam hinj hroot⟩

/-! ### Concrete Joint Non-Vacuity Witnesses and Source Discrepancy Counterexamples -/

/-- Joint non-vacuity witness with $b \ne 0$ and defective zero eigenvalue ($n = 4, t = 1, b = 1,
\delta = 1, k_0 = 2$): exhibits distinct nonzero roots $2 \pm \sqrt{7}$ of `eigenPoly 4 1 1 1`. -/
theorem witness_n4_t1_b1 :
    let lam : Fin (p1 4 1 + 1) → ℂ := ![(2 + Real.sqrt 7 : ℂ), (2 - Real.sqrt 7 : ℂ)]
    Function.Injective lam ∧
      (∀ j, (eigenPoly 4 1 1 1).IsRoot (lam j)) ∧
      c0Const 4 1 1 ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ jordanIndex 4 1 = 2 := by
  intro lam
  have hlam0 : lam 0 = 2 + Real.sqrt 7 := rfl
  have hlam1 : lam ⟨1, by decide⟩ = 2 - Real.sqrt 7 := rfl
  have hsqrt7 : ((Real.sqrt 7 : ℂ)) ^ 2 = 7 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsqrt7_pos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (2 + Real.sqrt 7 : ℂ) ≠ (2 - Real.sqrt 7 : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re] at hre
    linarith
  have heval : ∀ z : ℂ, (eigenPoly 4 1 1 1).eval z = z ^ 2 - (4 * z + 3) := fun z ↦ by
    rw [eigenPoly_eval, show p1 4 1 = 1 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : eigenPolyCoeff 4 1 1 0 = 4 := by simp [eigenPolyCoeff_zero]
    have hc1 : eigenPolyCoeff 4 1 1 1 = 3 := by
      rw [eigenPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hc0, hc1]; ring
  refine ⟨?_, ?_, ?_, one_ne_zero, by decide⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [hlam0, hlam1] using hab) hne
    · exact absurd (by simpa [hlam0, hlam1] using hab.symm) hne
    · rfl
  · intro j; rw [Polynomial.IsRoot, heval]
    fin_cases j
    · dsimp only
      rw [show lam ⟨0, by decide⟩ = 2 + Real.sqrt 7 from rfl]
      linear_combination hsqrt7
    · rw [hlam1]; linear_combination hsqrt7
  · simpa using c0Const_ne_zero_of_nonneg (n := 4) (t := 1) (by omega) (by norm_num : (0 : ℝ) ≤ 1)

/-- Explicit nonzero eigenvalues $3 \pm 2\sqrt{3}$ for the multi-block defective test system
$(n, t, b, \delta) = (6, 2, 0, 1)$. -/
def witnessLam6 : Fin (p1 6 2 + 1) → ℂ :=
  ![(3 + 2 * Real.sqrt 3 : ℂ), (3 - 2 * Real.sqrt 3 : ℂ)]

/-- Definitional expansion of `witnessLam6`. -/
theorem witnessLam6_def :
    witnessLam6 = ![(3 + 2 * Real.sqrt 3 : ℂ), (3 - 2 * Real.sqrt 3 : ℂ)] := by rfl

/-- Joint non-vacuity witness for the multi-block defective $b = 0$ system $(n, t, b, \delta) =
(6, 2, 0, 1)$ ($a_0 = 4$, $k_0 = 2$, two Jordan blocks of size $2$). -/
theorem witness_n6_t2_b0 :
    Function.Injective witnessLam6 ∧
      (∀ j, (eigenPoly 6 2 0 1).IsRoot (witnessLam6 j)) ∧
      c0Const 6 2 0 ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ jordanIndex 6 2 = 2 := by
  have hlam0 : witnessLam6 0 = 3 + 2 * Real.sqrt 3 := by rw [witnessLam6_def]; rfl
  have hlam1 : witnessLam6 ⟨1, by decide⟩ = 3 - 2 * Real.sqrt 3 := by rw [witnessLam6_def]; rfl
  have hsqrt3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (3 + 2 * Real.sqrt 3 : ℂ) ≠ (3 - 2 * Real.sqrt 3 : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im] at hre
    linarith
  have heval : ∀ z : ℂ, (eigenPoly 6 2 0 1).eval z = z ^ 2 - (6 * z + 3) := fun z ↦ by
    rw [eigenPoly_eval, show p1 6 2 = 1 by decide, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : eigenPolyCoeff 6 2 0 0 = 6 := by simp [eigenPolyCoeff_zero]
    have hc1 : eigenPolyCoeff 6 2 0 1 = 3 := by
      rw [eigenPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hc0, hc1]; ring
  refine ⟨?_, ?_, ?_, one_ne_zero, by decide⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [hlam0, hlam1] using hab) hne
    · exact absurd (by simpa [hlam0, hlam1] using hab.symm) hne
    · rfl
  · intro j; rw [Polynomial.IsRoot, heval]
    fin_cases j
    · dsimp only
      rw [show witnessLam6 ⟨0, by decide⟩ = 3 + 2 * Real.sqrt 3 by rw [witnessLam6_def]; rfl]
      linear_combination 4 * hsqrt3
    · rw [hlam1]; linear_combination 4 * hsqrt3
  · simpa using c0Const_ne_zero_of_nonneg (n := 6) (t := 2) (by omega) (le_refl (0 : ℝ))

private lemma bZeroLeftEntry_xi_zero {n t : ℕ} (hξ : xi n t = 0) (ℓ : Fin t) (s blk rem : ℕ) :
    bZeroLeftEntry n t ℓ s blk rem =
      if blk = s then
        if rem = ℓ.1 + 1 then -((t : ℂ) / ((t + 1 : ℕ) : ℂ)) else 1 / ((t + 1 : ℕ) : ℂ)
      else 0 := by
  change (if xi n t = 0 then _ else _) = _
  simp [hξ]

/-- Counterexample to the literal $W(t) = V(t)^{-1}$ equation in Remark 3.5 (`thm:remark3_3`,
eq. `(3.20)`): at $(n, t, b, \delta) = (6, 2, 0, 1)$, $W(2) \ne V(2)^{-1}$ while
$W(2)^\dagger = V(2)^{-1}$. -/
theorem counterexample_remark3_3_V_inv :
    jordanDualMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6 ≠
      (jordanBasisMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6)⁻¹ ∧
      (jordanDualMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6)ᴴ =
        (jordanBasisMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6)⁻¹ := by
  obtain ⟨hinj, hroot, _, _, _⟩ := witness_n6_t2_b0
  set W := jordanDualMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6
  set V := jordanBasisMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6
  have hWh : Wᴴ = V⁻¹ := by rw [show W = V⁻¹ᴴ from rfl, Matrix.conjTranspose_conjTranspose]
  refine ⟨fun hEq ↦ ?_, hWh⟩
  have h01 : W ⟨0, by omega⟩ ⟨1, by omega⟩ = Wᴴ ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    congrFun (congrFun (hEq.trans hWh.symm) ⟨0, by omega⟩) ⟨1, by omega⟩
  have he0 : jordanIdxEquiv (n := 6) (t := 2) (by omega) (by omega)
      (Sum.inl ⟨⟨0, by omega⟩, ⟨0, by decide⟩⟩) = ⟨0, by omega⟩ := by decide
  have he1 : jordanIdxEquiv (n := 6) (t := 2) (by omega) (by omega)
      (Sum.inl ⟨⟨0, by omega⟩, ⟨1, by decide⟩⟩) = ⟨1, by omega⟩ := by decide
  have hL : W ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    have hcol : W ⟨0, by omega⟩ ⟨1, by omega⟩ =
        genLeftEigVec (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6
          ⟨0, by omega⟩ ⟨1, by decide⟩ ⟨0, by omega⟩ := by rw [← he1]; rfl
    rw [hcol, genLeftEigVec_b_zero (by omega) (by omega) one_ne_zero witnessLam6 hinj hroot,
      bZeroLeftEigVec_apply, bZeroLeftEntry_xi_zero (by decide)]
    simp
  have hR : Wᴴ ⟨0, by omega⟩ ⟨1, by omega⟩ = -(2 / 3 : ℂ) := by
    rw [Matrix.conjTranspose_apply]
    have hcol : W ⟨1, by omega⟩ ⟨0, by omega⟩ =
        genLeftEigVec (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6
          ⟨0, by omega⟩ ⟨0, by decide⟩ ⟨1, by omega⟩ := by rw [← he0]; rfl
    rw [hcol, genLeftEigVec_b_zero (by omega) (by omega) one_ne_zero witnessLam6 hinj hroot,
      bZeroLeftEigVec_apply, bZeroLeftEntry_xi_zero (by decide)]
    simp
  rw [hL, hR] at h01
  norm_num at h01

private lemma three_coord_proj_sq (a b c : ℂ) :
    ‖(2 * a - b - c) / 3‖ ^ 2 + ‖(-a + 2 * b - c) / 3‖ ^ 2 + ‖(-a - b + 2 * c) / 3‖ ^ 2 ≤
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith [sq_nonneg (a.re + b.re + c.re), sq_nonneg (a.im + b.im + c.im)]

private lemma leadingZeroPoleMat_eq {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) (b : ℂ)
    (lam : Fin (p1 n t + 1) → ℂ) :
    leadingZeroPoleMat hn ht2 b lam =
      ∑ ℓ : Fin t,
        if jordanBlockSize n t ℓ = jordanIndex n t then
          Matrix.vecMulVec (genRightEigVec n t (by omega) b ℓ 0)
            (star (genLeftEigVec hn ht2 b lam ℓ ⟨jordanBlockSize n t ℓ - 1,
              by have := jordanBlockSize_pos hn ht2 ℓ; omega⟩))
        else 0 := rfl

/-- Counterexample to the literal $\inf C_0(t) = t \kappa_0(t)$ claim in Proposition 3.6 and
Theorem 3.8: at $(n, t, b, \delta) = (6, 2, 0, 1)$, the sharp infimal constant $\|N_0(2)\|_2$
equals $1$, whereas $2 \kappa_0(2) = 4 / \sqrt{3} > 1$. -/
theorem counterexample_prop36_thm38_strict_inf :
    ‖leadingZeroPoleMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6‖ = 1 ∧
      (2 : ℝ) * maxGenCondNum (n := 6) (t := 2) (by omega) (by omega) (by omega) 0 witnessLam6 =
        4 / Real.sqrt 3 ∧
      ‖leadingZeroPoleMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6‖ <
        (2 : ℝ) *
          maxGenCondNum (n := 6) (t := 2) (by omega) (by omega) (by omega) 0 witnessLam6 := by
  obtain ⟨hinj, hroot, _, _, _⟩ := witness_n6_t2_b0
  set N₀ := leadingZeroPoleMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6
  have hkappa :
      (2 : ℝ) * maxGenCondNum (n := 6) (t := 2) (by omega) (by omega) (by omega) 0 witnessLam6 =
        4 / Real.sqrt 3 := by
    have h2 := mul_bZeroGenCondNum_xi_zero (n := 6) (t := 2) (by omega) (by omega) (by decide)
    norm_num at h2
    rw [maxGenCondNum_b_zero (by omega) (by omega) (by omega) one_ne_zero witnessLam6 hinj hroot,
      h2, show Real.sqrt 4 = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hvec_mulVec : ∀ (v w u : Fin 6 → ℂ), Matrix.vecMulVec v w *ᵥ u = (w ⬝ᵥ u) • v := by
    intro v w u; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hN₀_eq : N₀ =
      Matrix.vecMulVec (bZeroRightEigVec 6 2 0 ⟨0, by decide⟩)
        (bZeroLeftEigVec 6 2 0 ⟨1, by decide⟩) +
      Matrix.vecMulVec (bZeroRightEigVec 6 2 1 ⟨0, by decide⟩)
        (bZeroLeftEigVec 6 2 1 ⟨1, by decide⟩) := by
    have hN₀_def :
        N₀ = leadingZeroPoleMat (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6 := rfl
    rw [hN₀_def, leadingZeroPoleMat_eq, Fin.sum_univ_two]
    have hterm : ∀ ℓ : Fin 2,
        (if jordanBlockSize 6 2 ℓ = jordanIndex 6 2 then
          Matrix.vecMulVec (genRightEigVec 6 2 (by omega) 0 ℓ 0)
            (star (genLeftEigVec (n := 6) (t := 2) (by omega) (by omega) 0 witnessLam6 ℓ
              ⟨jordanBlockSize 6 2 ℓ - 1,
                by have := jordanBlockSize_pos (n := 6) (t := 2) (by omega) (by omega) ℓ; omega⟩))
        else 0) =
        Matrix.vecMulVec (bZeroRightEigVec 6 2 ℓ ⟨0, by fin_cases ℓ <;> decide⟩)
          (bZeroLeftEigVec 6 2 ℓ ⟨1, by fin_cases ℓ <;> decide⟩) := fun ℓ ↦ by
      have hd : jordanBlockSize 6 2 ℓ = 2 := by fin_cases ℓ <;> decide
      have hk : jordanIndex 6 2 = 2 := by decide
      have hcond : jordanBlockSize 6 2 ℓ = jordanIndex 6 2 := hd.trans hk.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hidx : (⟨jordanBlockSize 6 2 ℓ - 1,
          by have := jordanBlockSize_pos (n := 6) (t := 2) (by omega) (by omega) ℓ; omega⟩ :
          Fin (jordanBlockSize 6 2 ℓ)) = ⟨1, by omega⟩ := Fin.ext (by simp [hd])
      rw [hidx, genLeftEigVec_b_zero (by omega) (by omega) one_ne_zero witnessLam6 hinj hroot,
        star_bZeroLeftEigVec,
        genRightEigVec_b_zero (n := 6) (t := 2) (by omega) ℓ ⟨0, by omega⟩]
    rw [hterm 0, hterm 1]
  have hmulVec : ∀ u : Fin 6 → ℂ, N₀ *ᵥ u =
      ![(2 * u 3 - u 4 - u 5) / 3, (-u 3 + 2 * u 4 - u 5) / 3, (-u 3 - u 4 + 2 * u 5) / 3,
        0, 0, 0] := fun u ↦ by
    have hdot0 : bZeroLeftEigVec 6 2 0 ⟨1, by decide⟩ ⬝ᵥ u = (u 3 - 2 * u 4 + u 5) / 3 := by
      simp [dotProduct, Fin.sum_univ_six, bZeroLeftEigVec_apply,
        bZeroLeftEntry_xi_zero (n := 6) (t := 2) (by decide)]; ring
    have hdot1 : bZeroLeftEigVec 6 2 1 ⟨1, by decide⟩ ⬝ᵥ u = (u 3 + u 4 - 2 * u 5) / 3 := by
      simp [dotProduct, Fin.sum_univ_six, bZeroLeftEigVec_apply,
        bZeroLeftEntry_xi_zero (n := 6) (t := 2) (by decide)]; ring
    rw [hN₀_eq, Matrix.add_mulVec, hvec_mulVec, hvec_mulVec, hdot0, hdot1]
    ext i
    fin_cases i <;> simp [bZeroRightEigVec_def, stdBasisVec_apply] <;> ring
  have hnorm : ‖N₀‖ = 1 := by
    set T := Matrix.toEuclideanCLM (n := Fin 6) (𝕜 := ℂ) N₀
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine le_antisymm ?_ ?_
    · refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have hTx : ∀ i : Fin 6, T x i = (N₀ *ᵥ WithLp.ofLp x) i := fun i ↦
        congrFun (Matrix.ofLp_toEuclideanCLM N₀ x) i
      have hL : ∑ i : Fin 6, ‖T x i‖ ^ 2 =
          ‖(2 * x 3 - x 4 - x 5) / 3‖ ^ 2 + ‖(-x 3 + 2 * x 4 - x 5) / 3‖ ^ 2 +
            ‖(-x 3 - x 4 + 2 * x 5) / 3‖ ^ 2 := by
        rw [Fin.sum_univ_six]; simp_rw [hTx, hmulVec]
        simp [Matrix.cons_val_zero]
      have hR : ∑ i : Fin 6, ‖x i‖ ^ 2 =
          ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 + ‖x 5‖ ^ 2 := by
        rw [Fin.sum_univ_six]
      rw [hL, hR]
      linarith [three_coord_proj_sq (x 3) (x 4) (x 5),
        show 0 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 by positivity]
    · let u₀ : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 1, -1, 0]
      have hu₀_norm : ‖u₀‖ = Real.sqrt 2 := by
        rw [EuclideanSpace.norm_eq]; congr 1
        simp [u₀, Fin.sum_univ_six]; norm_num
      have hTu₀_norm : ‖T u₀‖ = Real.sqrt 2 := by
        rw [EuclideanSpace.norm_eq]; congr 1
        have hTx : ∀ i : Fin 6, T u₀ i = (N₀ *ᵥ WithLp.ofLp u₀) i := fun i ↦
          congrFun (Matrix.ofLp_toEuclideanCLM N₀ u₀) i
        simp_rw [hTx, hmulVec]; simp [u₀, Fin.sum_univ_six]; norm_num
      have hle := T.le_opNorm u₀
      rw [hTu₀_norm, hu₀_norm] at hle
      exact le_of_mul_le_mul_right (by linarith) (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨hnorm, hkappa, ?_⟩
  rw [hnorm, hkappa, one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
  calc Real.sqrt 3 < Real.sqrt (4 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 4 := Real.sqrt_sq (by norm_num)

private lemma mulVec_eq_zero_of_sq_mulVec_eq_zero_of_isSimilar_isDiag {n : ℕ}
    {A D : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsDiag) (hsim : Matrix.IsSimilar A D) (μ : ℂ)
    {v : Fin n → ℂ}
    (hv : ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ 2) *ᵥ v = 0) :
    (A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) *ᵥ v = 0 := by
  obtain ⟨P, hP⟩ := hsim.sub_algebraMap μ
  set A' := A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ
  set D' := D - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ
  have hD' : D' = Matrix.diagonal (fun i ↦ D i i - μ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D', Matrix.algebraMap_eq_diagonal]
    · simp [D', hD hij, Matrix.algebraMap_eq_diagonal, hij]
  have hPA : P.val * A' = D' * P.val := by
    calc P.val * A' = (P.val * A' * P.inv) * P.val := by simp [Matrix.mul_assoc]
      _ = D' * P.val := by rw [hP]
  have hPA2 : P.val * A' ^ 2 = D' ^ 2 * P.val := by
    rw [sq, sq, ← Matrix.mul_assoc, hPA, Matrix.mul_assoc, hPA, ← Matrix.mul_assoc]
  have hD2v : (D' ^ 2) *ᵥ (P.val *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hPA2, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hDv : D' *ᵥ (P.val *ᵥ v) = 0 := by
    rw [hD', Matrix.diagonal_pow] at hD2v; rw [hD']; ext i
    simpa [Matrix.mulVec_diagonal] using congrFun hD2v i
  have hAv : P.val *ᵥ (A' *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hPA, ← Matrix.mulVec_mulVec, hDv]
  rw [← Matrix.one_mulVec (A' *ᵥ v), ← P.inv_val, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]

private lemma rootMultiplicity_X_pow_mul_sub_sq {a : ℕ} {μ : ℂ} (hμ : μ ≠ 0) :
    Polynomial.rootMultiplicity μ
        ((Polynomial.X : ℂ[X]) ^ a * (Polynomial.X - Polynomial.C μ) ^ 2) = 2 := by
  have h1 : (Polynomial.X : ℂ[X]) ^ a ≠ 0 := pow_ne_zero a Polynomial.X_ne_zero
  have h2 : (Polynomial.X - Polynomial.C μ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero μ)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2),
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hr ↦
      absurd (by simpa [Polynomial.IsRoot] using hr) (pow_ne_zero a hμ)),
    zero_add, Polynomial.rootMultiplicity_X_sub_C_pow]

private lemma dynMat_b0_t1_mulVec_apply {n : ℕ} (δ : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (dynMat n 1 0 δ *ᵥ v) i =
      (if h : (i : ℕ) + 2 < n then v ⟨(i : ℕ) + 2, h⟩ else 0) + δ * vecSum v := by
  rw [dynMat_mulVec, nilpotentToeplitz_def, zero_smul, add_zero]
  simp [shiftMat_pow_mulVec_apply, allOnesVec_apply]

/-- Counterexample to unconditional simplicity of nonzero eigenvalues (Sec. 1(ii)/(iv), Sec. 3.2,
Remark 3.5, Proposition 3.6, Theorem 3.8): at $(n, t, b, \delta) = (4, 1, 0, -1/2)$,
$c_0(4, 1, 0) = 2 \ne 0$, yet `eigenPoly 4 1 0 (-1/2) = (X + 1)^2` has a defective double nonzero
root $\lambda = -1$ with algebraic multiplicity $2$ and geometric multiplicity $1$. -/
theorem counterexample_nonzero_multiple_root :
    c0Const 4 1 0 = 2 ∧
      eigenPoly 4 1 0 (-(1 / 2 : ℂ)) = (Polynomial.X + 1) ^ 2 ∧
      Polynomial.rootMultiplicity (-1 : ℂ) (dynMat 4 1 0 (-(1 / 2 : ℂ))).charpoly = 2 ∧
      Module.finrank ℂ
        (Module.End.eigenspace (dynMat 4 1 0 (-(1 / 2 : ℂ))).mulVecLin (-1)) = 1 := by
  have hc0_1 : eigenPolyCoeff 4 1 0 1 = 2 := by
    rw [eigenPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have hc0 : c0Const 4 1 0 = 2 := by rw [c0Const_def, show p1 4 1 = 1 by decide, hc0_1]
  have hP : eigenPoly 4 1 0 (-(1 / 2 : ℂ)) = (Polynomial.X + 1) ^ 2 := Polynomial.funext fun z ↦ by
    rw [eigenPoly_eval, show p1 4 1 = 1 by decide, Finset.sum_range_succ, Finset.sum_range_one,
      eigenPolyCoeff_zero, hc0_1]; simp; ring
  have hmult :
      Polynomial.rootMultiplicity (-1 : ℂ) (dynMat 4 1 0 (-(1 / 2 : ℂ))).charpoly = 2 := by
    rw [charpoly_dynMat (by omega), hP, show a0Formula 4 1 = 2 by decide,
      show (Polynomial.X + 1 : ℂ[X]) = Polynomial.X - Polynomial.C (-1 : ℂ) by
        simp [sub_neg_eq_add]]
    exact rootMultiplicity_X_pow_mul_sub_sq (by norm_num)
  let v0 : Fin 4 → ℂ := ![0, 0, 1, 1]
  have hspan : Module.End.eigenspace (dynMat 4 1 0 (-(1 / 2 : ℂ))).mulVecLin (-1) =
      Submodule.span ℂ {v0} := by
    ext v; rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]; constructor
    · intro hv
      have hrow : ∀ i : Fin 4, (dynMat 4 1 0 (-(1 / 2 : ℂ)) *ᵥ v) i = -v i := fun i ↦ by
        simpa [Matrix.mulVecLin_apply] using congrFun hv i
      have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
      simp only [dynMat_b0_t1_mulVec_apply, vecSum_def, Fin.sum_univ_four, Fin.val_zero,
        Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3; refine ⟨v 2, ?_⟩; ext i
      fin_cases i
      · simp [v0]; linear_combination -(h0 + h2)
      · simp [v0]; linear_combination -(h1 + h3)
      · simp [v0]
      · simp [v0]; linear_combination h3 - h2
    · rintro ⟨c, rfl⟩; ext i
      fin_cases i <;> simp [v0, dynMat_b0_t1_mulVec_apply, vecSum_def, Fin.sum_univ_four] <;> ring
  have hv0 : v0 ≠ 0 := fun h ↦ by simpa [v0] using congrFun h 2
  exact ⟨hc0, hP, hmult, by rw [hspan, finrank_span_singleton hv0]⟩

/-- Counterexample to unconditional terminal-time diagonalizability (Sec. 1(iv), $t = T = n - 2$):
at $(n, t, b, \delta) = (3, 1, 0, -4/9)$, $c_0(3, 1, 0) = 1 \ne 0$, yet
`eigenPoly 3 1 0 (-4/9) = (X + C (2/3))^2` has a defective double nonzero root $\lambda = -2/3$
of algebraic multiplicity $2$ and geometric multiplicity $1$, so $S^{(0)}(1, (-4/9) J)$ is not
similar to any diagonal matrix. -/
theorem counterexample_terminal_non_diagonalizable :
    c0Const 3 1 0 = 1 ∧
      eigenPoly 3 1 0 (-(4 / 9 : ℂ)) = (Polynomial.X + Polynomial.C (2 / 3 : ℂ)) ^ 2 ∧
      Polynomial.rootMultiplicity (-(2 / 3 : ℂ)) (dynMat 3 1 0 (-(4 / 9 : ℂ))).charpoly = 2 ∧
      Module.finrank ℂ
        (Module.End.eigenspace (dynMat 3 1 0 (-(4 / 9 : ℂ))).mulVecLin (-(2 / 3))) = 1 ∧
      ¬ ∃ D : Matrix (Fin 3) (Fin 3) ℂ,
        D.IsDiag ∧ Matrix.IsSimilar (dynMat 3 1 0 (-(4 / 9 : ℂ))) D := by
  set M := dynMat 3 1 0 (-(4 / 9 : ℂ)); set μ : ℂ := -(2 / 3 : ℂ)
  have hc0_1 : eigenPolyCoeff 3 1 0 1 = 1 := by
    rw [eigenPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have hc0 : c0Const 3 1 0 = 1 := by rw [c0Const_def, show p1 3 1 = 1 by decide, hc0_1]
  have hP : eigenPoly 3 1 0 (-(4 / 9 : ℂ)) = (Polynomial.X + Polynomial.C (2 / 3 : ℂ)) ^ 2 :=
    Polynomial.funext fun z ↦ by
      rw [eigenPoly_eval, show p1 3 1 = 1 by decide, Finset.sum_range_succ, Finset.sum_range_one,
        eigenPolyCoeff_zero, hc0_1]; simp; ring
  have hmult : Polynomial.rootMultiplicity μ M.charpoly = 2 := by
    rw [charpoly_dynMat (by omega), hP, show a0Formula 3 1 = 1 by decide,
      show Polynomial.X + Polynomial.C (2 / 3 : ℂ) = Polynomial.X - Polynomial.C μ by
        simp [μ, sub_neg_eq_add]]
    exact rootMultiplicity_X_pow_mul_sub_sq (by norm_num [μ])
  let v0 : Fin 3 → ℂ := ![-1, 2, 2]
  have hspan : Module.End.eigenspace M.mulVecLin μ = Submodule.span ℂ {v0} := by
    ext v; rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]; constructor
    · intro hv
      have hrow : ∀ i : Fin 3, (M *ᵥ v) i = μ * v i := fun i ↦ by
        simpa [Matrix.mulVecLin_apply] using congrFun hv i
      have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
      simp only [M, μ, dynMat_b0_t1_mulVec_apply, vecSum_def, Fin.sum_univ_three, Fin.val_zero,
        Fin.val_one, Fin.val_two] at h0 h1 h2
      norm_num at h0 h1 h2; refine ⟨-v 0, ?_⟩; ext i
      fin_cases i
      · simp [v0]
      · simp [v0]; linear_combination -3 * h0 + (3 / 2 : ℂ) * h1 - (9 / 2 : ℂ) * h2
      · simp [v0]; linear_combination -3 * h0 - 3 * h2
    · rintro ⟨c, rfl⟩; ext i
      fin_cases i <;> simp [v0, M, μ, dynMat_b0_t1_mulVec_apply, vecSum_def,
        Fin.sum_univ_three] <;> ring
  have hv0 : v0 ≠ 0 := fun h ↦ by simpa [v0] using congrFun h 1
  have hnotdiag : ¬ ∃ D : Matrix (Fin 3) (Fin 3) ℂ, D.IsDiag ∧ Matrix.IsSimilar M D := by
    rintro ⟨D, hD, hsim⟩
    let w : Fin 3 → ℂ := ![-6, 3, 3]
    set A' := M - algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ
    have hAw : A' *ᵥ w = v0 := by
      ext i; fin_cases i <;> simp [A', M, μ, w, v0, Matrix.sub_mulVec,
        Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, dynMat_b0_t1_mulVec_apply,
        vecSum_def, Fin.sum_univ_three] <;> ring
    have hA2w : (A' ^ 2) *ᵥ w = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec, hAw]; ext i
      fin_cases i <;> simp [A', M, μ, v0, Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal,
        Matrix.mulVec_diagonal, dynMat_b0_t1_mulVec_apply, vecSum_def, Fin.sum_univ_three] <;> ring
    have h0 := mulVec_eq_zero_of_sq_mulVec_eq_zero_of_isSimilar_isDiag hD hsim μ hA2w
    rw [hAw] at h0; exact hv0 h0
  exact ⟨hc0, hP, hmult, by rw [hspan, finrank_span_singleton hv0], hnotdiag⟩

end Papers.arxiv_2411_06472
