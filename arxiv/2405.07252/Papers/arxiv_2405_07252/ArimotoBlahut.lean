module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v2),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Arimoto-Blahut Algorithm Extension and Add-$\beta$ Analysis

Formalization of Section IV (`Arimoto Blahut Algorithm Extension`) of `arXiv:2405.07252v2`:
Theorem 3, Algorithm 1, and the
Section IV-B-2 add-$\beta$ factor equivalence (`main.tex:637-651`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2405_07252

section ArimotoBlahutBounds

variable {Y : Type*}

/-- Lower bound $R_L \equiv E_{\pi(\phi)}\{D_{c,N}(P_\phi \| Q_\pi) - D_{c,N}(P_\phi \| \Theta)\}$
on the min-max regret (`arXiv:2405.07252v2`, Theorem 3, eq. 29). -/
@[expose] def abLowerBound [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (p : PMF (PMF (Fin N → Y))) : EReal :=
  (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) : EReal) -
    (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal)

/-- Definitional unfolding of `abLowerBound`. -/
lemma abLowerBound_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (p : PMF (PMF (Fin N → Y))) :
    abLowerBound hN Θ p =
      (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) : EReal) -
        (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) := rfl

/-- Upper bound $R_U \equiv \sup_{P_\phi \in \Phi} (D_{c,N}(P_\phi \| Q_\pi) -
D_{c,N}(P_\phi \| \Theta))$ on the min-max regret (`arXiv:2405.07252v2`, Theorem 3, eq. 30). -/
@[expose] def abUpperBound [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) (p : PMF (PMF (Fin N → Y))) : EReal :=
  ⨆ P_φ ∈ Φ,
    ((condKLDiv hN P_φ (mixturePredictor hN p) : EReal) - (condSetDiv hN P_φ Θ : EReal))

/-- Definitional unfolding of `abUpperBound`. -/
lemma abUpperBound_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) (p : PMF (PMF (Fin N → Y))) :
    abUpperBound hN Θ Φ p =
      ⨆ P_φ ∈ Φ,
        ((condKLDiv hN P_φ (mixturePredictor hN p) : EReal) - (condSetDiv hN P_φ Θ : EReal)) := rfl

private lemma mixturePredictor_ne_zero_of_support [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {p : PMF (PMF (Fin N → Y))} (hfin : p.support.Finite) {P_φ : PMF (Fin N → Y)}
    (hP : p P_φ ≠ 0) {y : Fin N → Y} (hy : P_φ y ≠ 0) :
    mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y) ≠ 0 := by
  have hmem : P_φ ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hP)
  have hmix_ne : mixtureJointPMF p y ≠ 0 := by
    rw [mixtureJointPMF_apply_eq_sum p hfin y]
    intro hsum
    exact mul_ne_zero hP hy ((Finset.sum_eq_zero_iff.mp hsum) P_φ hmem)
  have hpre_ne : prefixPMF hN (mixtureJointPMF p) (batchPrefix hN y) ≠ 0 :=
    prefixPMF_ne_zero_of_ne_zero hN hmix_ne
  rw [mixturePredictor_def, modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre_ne h)),
    PMF.ofFintype_apply, snocSeq_batchPrefix_testOutcome]
  exact (ENNReal.ofReal_pos.mpr (condProb_pos_of_ne_zero hN hmix_ne)).ne'

private lemma condKLDiv_mixturePredictor_ne_top [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {p : PMF (PMF (Fin N → Y))} (hfin : p.support.Finite) {P_φ : PMF (Fin N → Y)}
    (hP : p P_φ ≠ 0) :
    condKLDiv hN P_φ (mixturePredictor hN p) ≠ ∞ := by
  rw [condKLDiv_eq_ofReal_sum hN (fun _ hy ↦ mixturePredictor_ne_zero_of_support hN hfin hP hy)]
  exact ENNReal.ofReal_ne_top

private lemma priorExpectation_mixturePredictor_le_condKLDiv [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) (p : PMF (PMF (Fin N → Y))) (hfin : p.support.Finite)
    (Q : (Fin (N - 1) → Y) → PMF Y)
    (hQ : ∀ P_φ ∈ hfin.toFinset, condKLDiv hN P_φ Q ≠ ∞) :
    priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) ≤
      priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) := by
  let S := hfin.toFinset
  have hL_ne : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) ≠ ∞ := by
    rw [priorExpectation_eq_sum p hfin]
    refine ENNReal.sum_ne_top.mpr fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p P) ?_
    exact condKLDiv_mixturePredictor_ne_top hN hfin
      ((PMF.mem_support_iff _ _).mp (hfin.mem_toFinset.mp hP))
  have hR_ne : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) ≠ ∞ := by
    rw [priorExpectation_eq_sum p hfin]
    exact ENNReal.sum_ne_top.mpr fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p P) (hQ P hP)
  rw [← ENNReal.toReal_le_toReal hL_ne hR_ne, ← sub_nonneg]
  have hQ_supp : ∀ P ∈ S, ∀ y : Fin N → Y, P y ≠ 0 →
      Q (batchPrefix hN y) (testOutcome hN y) ≠ 0 := by
    intro P hP y hy hQ0
    exact hQ P hP (condKLDiv_eq_top_of_not_ac hN hy hQ0)
  have hL_real : (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p))).toReal =
      ∑ P ∈ S, (p P).toReal * ∑ y : Fin N → Y, (P y).toReal *
        Real.log (condProb hN P y /
          (mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y)).toReal) := by
    rw [priorExpectation_eq_sum p hfin, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hP0 : p P ≠ 0 := (PMF.mem_support_iff _ _).mp (hfin.mem_toFinset.mp hP)
      have hsupp : ∀ y : Fin N → Y, P y ≠ 0 →
          mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y) ≠ 0 :=
        fun _ hy ↦ mixturePredictor_ne_zero_of_support hN hfin hP0 hy
      rw [ENNReal.toReal_mul, condKLDiv_eq_ofReal_sum hN hsupp,
        ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P hsupp)]
    · intro P hP
      have hP0 : p P ≠ 0 := (PMF.mem_support_iff _ _).mp (hfin.mem_toFinset.mp hP)
      exact ENNReal.mul_ne_top (PMF.apply_ne_top p P)
        (condKLDiv_mixturePredictor_ne_top hN hfin hP0)
  have hR_real : (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q)).toReal =
      ∑ P ∈ S, (p P).toReal * ∑ y : Fin N → Y, (P y).toReal *
        Real.log (condProb hN P y /
          (Q (batchPrefix hN y) (testOutcome hN y)).toReal) := by
    rw [priorExpectation_eq_sum p hfin, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [ENNReal.toReal_mul, condKLDiv_eq_ofReal_sum hN (hQ_supp P hP),
        ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P (hQ_supp P hP))]
    · intro P hP
      exact ENNReal.mul_ne_top (PMF.apply_ne_top p P) (hQ P hP)
  rw [hR_real, hL_real, ← Finset.sum_sub_distrib]
  have hdiff_sum : ∑ P ∈ S, ((p P).toReal * ∑ y : Fin N → Y, (P y).toReal *
        Real.log (condProb hN P y / (Q (batchPrefix hN y) (testOutcome hN y)).toReal) -
      (p P).toReal * ∑ y : Fin N → Y, (P y).toReal *
        Real.log (condProb hN P y /
          (mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y)).toReal)) =
      ∑ u : Fin (N - 1) → Y, (prefixPMF hN (mixtureJointPMF p) u).toReal *
        discreteKLDiv (fun z ↦ (mixturePredictor hN p u z).toReal)
          (fun z ↦ (Q u z).toReal) := by
    have h1 : ∀ P ∈ S,
        (p P).toReal * ∑ y : Fin N → Y, (P y).toReal *
          Real.log (condProb hN P y / (Q (batchPrefix hN y) (testOutcome hN y)).toReal) -
        (p P).toReal * ∑ y : Fin N → Y, (P y).toReal *
          Real.log (condProb hN P y /
            (mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y)).toReal) =
        (p P).toReal * ∑ y : Fin N → Y, (P y).toReal *
          Real.log ((mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y)).toReal /
            (Q (batchPrefix hN y) (testOutcome hN y)).toReal) := by
      intro P hP
      have hP0 : p P ≠ 0 := (PMF.mem_support_iff _ _).mp (hfin.mem_toFinset.mp hP)
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hPy : P y = 0
      · simp [hPy]
      · have hcp := condProb_pos_of_ne_zero hN hPy
        have hQp := ENNReal.toReal_pos (hQ_supp P hP y hPy) (PMF.apply_ne_top _ _)
        have hmp := ENNReal.toReal_pos
          (mixturePredictor_ne_zero_of_support hN hfin hP0 hPy) (PMF.apply_ne_top _ _)
        rw [← mul_sub, Real.log_div hcp.ne' hQp.ne', Real.log_div hcp.ne' hmp.ne',
          Real.log_div hmp.ne' hQp.ne']
        ring
    rw [Finset.sum_congr rfl h1]
    simp_rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type,
      seqSplitEquiv_symm_apply, batchPrefix_snocSeq, testOutcome_snocSeq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm, discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [← mul_assoc]
    by_cases hpre : prefixPMF hN (mixtureJointPMF p) u = 0
    · have hPz : ∀ P ∈ S, p P * P (snocSeq hN u z) = 0 := by
        intro P hP
        by_contra hne
        have hmix : mixtureJointPMF p (snocSeq hN u z) ≠ 0 := by
          rw [mixtureJointPMF_apply_eq_sum p hfin]
          intro hs
          exact hne ((Finset.sum_eq_zero_iff.mp hs) P hP)
        have hp0 := prefixPMF_ne_zero_of_ne_zero hN hmix
        rw [batchPrefix_snocSeq] at hp0
        exact hp0 hpre
      have hterm0 : ∀ P ∈ S, (p P).toReal * (P (snocSeq hN u z)).toReal *
          Real.log ((mixturePredictor hN p u z).toReal / (Q u z).toReal) = 0 := by
        intro P hP
        have hmul0 : (p P).toReal * (P (snocSeq hN u z)).toReal = 0 := by
          rw [← ENNReal.toReal_mul, hPz P hP, ENNReal.toReal_zero]
        simp [hmul0]
      rw [Finset.sum_eq_zero hterm0, hpre, ENNReal.toReal_zero, zero_mul, zero_mul]
    · have hpre_real : (prefixPMF hN (mixtureJointPMF p) u).toReal ≠ 0 :=
        (ENNReal.toReal_pos hpre (PMF.apply_ne_top _ _)).ne'
      have hmix_eq : ∑ P ∈ S, (p P).toReal * (P (snocSeq hN u z)).toReal =
          (prefixPMF hN (mixtureJointPMF p) u).toReal * (mixturePredictor hN p u z).toReal := by
        rw [mixturePredictor_def, toReal_modelCondKernel_of_prefix_ne_zero hN hpre,
          condProb_def, batchPrefix_snocSeq, mul_div_cancel₀ _ hpre_real,
          mixtureJointPMF_apply_eq_sum p hfin, ENNReal.toReal_sum]
        · refine Finset.sum_congr rfl fun P _ ↦ ENNReal.toReal_mul.symm
        · intro P _
          exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
      rw [← Finset.sum_mul, hmix_eq]
  rw [hdiff_sum]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  by_cases hpre : prefixPMF hN (mixtureJointPMF p) u = 0
  · simp [hpre]
  · refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one _) (PMF.sum_toReal_eq_one _) fun z hQz ↦ ?_)
    have hQz0 : Q u z = 0 := by
      by_contra hne
      exact ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩ hQz
    have hmix0 : mixtureJointPMF p (snocSeq hN u z) = 0 := by
      rw [mixtureJointPMF_apply_eq_sum p hfin]
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      by_cases hP0 : p P = 0
      · simp [hP0]
      · have hPz : P (snocSeq hN u z) = 0 := by
          by_contra hne
          have hq := hQ_supp P hP (snocSeq hN u z) hne
          simp only [batchPrefix_snocSeq, testOutcome_snocSeq] at hq
          exact hq hQz0
        simp [hPz]
    rw [mixturePredictor_def, toReal_modelCondKernel_of_prefix_ne_zero hN hpre,
      condProb_def, batchPrefix_snocSeq, hmix0, ENNReal.toReal_zero, zero_div]

/-- Lower bound $R_L \le R^*_N(\Theta, \Phi)$ for any finitely supported prior $\pi$ on $\Phi$
when $\Theta$ is nonempty (`arXiv:2405.07252v2`, Theorem 3, left inequality). -/
theorem abLowerBound_le_minimaxBatchRegret [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p) :
    abLowerBound hN Θ p ≤ minimaxBatchRegret hN Θ Φ := by
  rcases hp with ⟨hfin, hsub⟩
  rw [minimaxBatchRegret_def]
  refine le_iInf fun Q ↦ ?_
  set M : EReal := ⨆ P_φ ∈ Φ, ⨆ P_θ ∈ Θ, batchRegret hN P_φ P_θ Q
  by_cases hM : M = ⊤
  · rw [hM]
    exact le_top
  · by_cases hset_top : priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) = ⊤
    · rw [abLowerBound_def, hset_top, EReal.coe_ennreal_top, EReal.sub_top]
      exact bot_le
    · let S := hfin.toFinset
      have hset_mem_ne : ∀ P_φ ∈ S, condSetDiv hN P_φ Θ ≠ ⊤ := by
        intro P_φ hP htop
        apply hset_top
        rw [priorExpectation_eq_sum p hfin, ENNReal.sum_eq_top]
        refine ⟨P_φ, hP, ?_⟩
        have hP0 : p P_φ ≠ 0 := (PMF.mem_support_iff _ _).mp (hfin.mem_toFinset.mp hP)
        exact ENNReal.mul_eq_top.mpr (Or.inl ⟨hP0, htop⟩)
      have hex_θ : ∀ P_φ ∈ S, ∃ P_θ ∈ Θ, condKLDivModel hN P_φ P_θ ≠ ⊤ := by
        intro P_φ hP
        have hinf_ne : (⨅ P_θ ∈ Θ, condKLDivModel hN P_φ P_θ) ≠ ⊤ := hset_mem_ne P_φ hP
        by_contra hall
        push Not at hall
        apply hinf_ne
        rw [iInf₂_eq_top]
        exact fun P_θ hθ ↦ hall P_θ hθ
      have hQ_ne : ∀ P_φ ∈ S, condKLDiv hN P_φ Q ≠ ⊤ := by
        intro P_φ hP hQtop
        have hΦ : P_φ ∈ Φ := hsub (hfin.mem_toFinset.mp hP)
        obtain ⟨P_θ, hθ, hθ_ne⟩ := hex_θ P_φ hP
        have hleM : batchRegret hN P_φ P_θ Q ≤ M :=
          le_iSup₂_of_le P_φ hΦ (le_iSup₂_of_le P_θ hθ le_rfl)
        rw [batchRegret_def, hQtop, EReal.coe_ennreal_top,
          ← EReal.coe_ennreal_toReal hθ_ne, EReal.top_sub_coe] at hleM
        exact hM (top_le_iff.mp hleM)
      have hmix_le : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) ≤
          priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) :=
        priorExpectation_mixturePredictor_le_condKLDiv hN p hfin Q hQ_ne
      have hEQ_ne : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) ≠ ⊤ := by
        rw [priorExpectation_eq_sum p hfin]
        exact ENNReal.sum_ne_top.mpr fun P hP ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top p P) (hQ_ne P hP)
      have hEmix_ne : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ (mixturePredictor hN p)) ≠ ⊤ :=
        ne_top_of_le_ne_top hEQ_ne hmix_le
      have hobj_le : abLowerBound hN Θ p ≤
          (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) : EReal) -
            (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) := by
        rw [abLowerBound_def, ← EReal.coe_ennreal_toReal hEmix_ne,
          ← EReal.coe_ennreal_toReal hEQ_ne, ← EReal.coe_ennreal_toReal hset_top,
          ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact sub_le_sub_right ((ENNReal.toReal_le_toReal hEmix_ne hEQ_ne).mpr hmix_le) _
      have hexp_le : (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) : EReal) -
          (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) ≤ M := by
        rw [← EReal.coe_ennreal_toReal hEQ_ne, ← EReal.coe_ennreal_toReal hset_top, ← EReal.coe_sub,
          priorExpectation_eq_sum p hfin, priorExpectation_eq_sum p hfin,
          ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p P) (hQ_ne P hP)),
          ENNReal.toReal_sum (fun P hP ↦
            ENNReal.mul_ne_top (PMF.apply_ne_top p P) (hset_mem_ne P hP)),
          ← Finset.sum_sub_distrib]
        have hsum_eq : (∑ P ∈ S, ((p P * condKLDiv hN P Q).toReal -
            (p P * condSetDiv hN P Θ).toReal)) =
            ∑ P ∈ S, (p P).toReal *
              ((condKLDiv hN P Q).toReal - (condSetDiv hN P Θ).toReal) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_sub]
        rw [hsum_eq]
        have hM_bot : M ≠ ⊥ := by
          intro hbot
          obtain ⟨P_φ₀, hP₀⟩ := p.support_nonempty
          obtain ⟨P_θ₁, hθ₁⟩ := hΘ
          have hmem₀ : P_φ₀ ∈ S := hfin.mem_toFinset.mpr hP₀
          have hΦ₀ : P_φ₀ ∈ Φ := hsub hP₀
          have hle₁ : batchRegret hN P_φ₀ P_θ₁ Q ≤ M :=
            le_iSup₂_of_le P_φ₀ hΦ₀ (le_iSup₂_of_le P_θ₁ hθ₁ le_rfl)
          rw [hbot, le_bot_iff, batchRegret_def,
            ← EReal.coe_ennreal_toReal (hQ_ne P_φ₀ hmem₀)] at hle₁
          by_cases hθ₁_ne : condKLDivModel hN P_φ₀ P_θ₁ = ⊤
          · obtain ⟨P_θ₀, hθ₀, hθ₀_ne⟩ := hex_θ P_φ₀ hmem₀
            have hle₀ : batchRegret hN P_φ₀ P_θ₀ Q ≤ M :=
              le_iSup₂_of_le P_φ₀ hΦ₀ (le_iSup₂_of_le P_θ₀ hθ₀ le_rfl)
            rw [hbot, le_bot_iff, batchRegret_def,
              ← EReal.coe_ennreal_toReal (hQ_ne P_φ₀ hmem₀),
              ← EReal.coe_ennreal_toReal hθ₀_ne, ← EReal.coe_sub] at hle₀
            exact EReal.coe_ne_bot _ hle₀
          · rw [← EReal.coe_ennreal_toReal hθ₁_ne, ← EReal.coe_sub] at hle₁
            exact EReal.coe_ne_bot _ hle₁
        rw [← EReal.coe_toReal hM hM_bot, EReal.coe_le_coe_iff]
        have hp_sum : ∑ P ∈ S, (p P).toReal = 1 := by
          rw [← ENNReal.toReal_sum (fun P _ ↦ PMF.apply_ne_top p P)]
          have htsum : ∑ P ∈ S, p P = 1 := by
            refine (tsum_eq_sum (s := S) fun P hP ↦ ?_).symm.trans p.tsum_coe
            by_contra hne
            exact hP (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
          rw [htsum, ENNReal.toReal_one]
        calc ∑ P ∈ S, (p P).toReal * ((condKLDiv hN P Q).toReal - (condSetDiv hN P Θ).toReal)
            ≤ ∑ P ∈ S, (p P).toReal * M.toReal := by
              refine Finset.sum_le_sum fun P hP ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
              have hlt : condSetDiv hN P Θ < condSetDiv hN P Θ + ENNReal.ofReal δ :=
                ENNReal.lt_add_right (hset_mem_ne P hP) (ENNReal.ofReal_pos.mpr hδ).ne'
              rw [condSetDiv_def, iInf_lt_iff] at hlt
              rcases hlt with ⟨P_θ, hlt'⟩
              rw [iInf_lt_iff] at hlt'
              rcases hlt' with ⟨hθ, hlt_θ⟩
              have hθ_ne : condKLDivModel hN P P_θ ≠ ⊤ :=
                ne_top_of_lt (hlt_θ.trans (ENNReal.add_lt_top.mpr
                  ⟨(lt_top_iff_ne_top.mpr (hset_mem_ne P hP)), ENNReal.ofReal_lt_top⟩))
              have hΦ : P ∈ Φ := hsub (hfin.mem_toFinset.mp hP)
              have hleM : batchRegret hN P P_θ Q ≤ M :=
                le_iSup₂_of_le P hΦ (le_iSup₂_of_le P_θ hθ le_rfl)
              rw [batchRegret_def, ← EReal.coe_ennreal_toReal (hQ_ne P hP),
                ← EReal.coe_ennreal_toReal hθ_ne, ← EReal.coe_sub,
                ← EReal.coe_toReal hM hM_bot, EReal.coe_le_coe_iff] at hleM
              have hlt_real : (condKLDivModel hN P P_θ).toReal ≤
                  (condSetDiv hN P Θ).toReal + δ := by
                have hle_enn := ENNReal.toReal_mono
                  (ENNReal.add_ne_top.mpr ⟨hset_mem_ne P hP, ENNReal.ofReal_ne_top⟩) hlt_θ.le
                rwa [ENNReal.toReal_add (hset_mem_ne P hP) ENNReal.ofReal_ne_top,
                  ENNReal.toReal_ofReal hδ.le] at hle_enn
              linarith
          _ = (∑ P ∈ S, (p P).toReal) * M.toReal := by rw [Finset.sum_mul]
          _ = M.toReal := by rw [hp_sum, one_mul]
      exact hobj_le.trans hexp_le

/-- Upper bound $R^*_N(\Theta, \Phi) \le R_U$ (`arXiv:2405.07252v2`, Theorem 3, right
inequality). -/
theorem minimaxBatchRegret_le_abUpperBound [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) (p : PMF (PMF (Fin N → Y))) :
    minimaxBatchRegret hN Θ Φ ≤ abUpperBound hN Θ Φ p := by
  rw [minimaxBatchRegret_def, abUpperBound_def]
  refine iInf_le_of_le (mixturePredictor hN p) ?_
  refine iSup₂_le fun P_φ hφ ↦ iSup₂_le fun P_θ hθ ↦ ?_
  refine le_iSup₂_of_le P_φ hφ ?_
  rw [batchRegret_def]
  have hle : (condSetDiv hN P_φ Θ : EReal) ≤ (condKLDivModel hN P_φ P_θ : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (condSetDiv_le_of_mem hN P_φ hθ)
  exact EReal.sub_le_sub le_rfl hle

/-- **Theorem 3** (`\label{thmArimotoBlahut}`, `main.tex:486-508`, `arXiv:2405.07252v2`):
for any model sets $\Theta, \Phi$ with $\Theta$ nonempty and any finitely supported prior $\pi$ on
$\Phi$, $R_L \le R^*_N(\Theta, \Phi) \le R_U$. -/
theorem thmArimotoBlahut_sandwich [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p) :
    abLowerBound hN Θ p ≤ minimaxBatchRegret hN Θ Φ ∧
      minimaxBatchRegret hN Θ Φ ≤ abUpperBound hN Θ Φ p :=
  ⟨abLowerBound_le_minimaxBatchRegret hN hΘ hp, minimaxBatchRegret_le_abUpperBound hN Θ Φ p⟩

end ArimotoBlahutBounds

section ArimotoBlahutAlgorithm

variable {Y : Type*}

/-- Unnormalized multiplicative-weights update $\tilde{\pi}(\phi)_{i+1} = \pi_i(\phi)
\exp(\lambda(D_{c,N}(P_\phi \| Q_{\pi_i}) - D_{c,N}(P_\phi \| \Theta)))$ (`arXiv:2405.07252v2`,
Algorithm 1, line 548). -/
@[expose] def abUnnormWeight [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y)))
    (P_φ : PMF (Fin N → Y)) : ℝ≥0∞ :=
  if p P_φ = 0 ∨ condSetDiv hN P_φ Θ = ⊤ then 0
  else p P_φ * ENNReal.ofReal (Real.exp (lam *
    ((condKLDiv hN P_φ (mixturePredictor hN p)).toReal -
      (condSetDiv hN P_φ Θ).toReal)))

/-- Definitional unfolding of `abUnnormWeight`. -/
@[simp]
lemma abUnnormWeight_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y)))
    (P_φ : PMF (Fin N → Y)) :
    abUnnormWeight hN Θ lam p P_φ =
      if p P_φ = 0 ∨ condSetDiv hN P_φ Θ = ⊤ then 0
      else p P_φ * ENNReal.ofReal (Real.exp (lam *
        ((condKLDiv hN P_φ (mixturePredictor hN p)).toReal -
          (condSetDiv hN P_φ Θ).toReal))) := rfl

private lemma abUnnormWeight_eq_zero_of_apply_eq_zero [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y)))
    {P_φ : PMF (Fin N → Y)} (hP : p P_φ = 0) :
    abUnnormWeight hN Θ lam p P_φ = 0 := by
  rw [abUnnormWeight_def]
  exact ite_eq_left (Or.inl hP)

/-- Normalized multiplicative-weights Arimoto-Blahut update step $\pi_{i+1}(\phi) =
\tilde{\pi}(\phi)_{i+1} / \sum_{\phi'} \tilde{\pi}(\phi')_{i+1}$ (`arXiv:2405.07252v2`,
Algorithm 1, `main.tex:547-549`). -/
@[expose] def abUpdateStep [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y))) :
    PMF (PMF (Fin N → Y)) :=
  let Z : ℝ≥0∞ := ∑' P_φ, abUnnormWeight hN Θ lam p P_φ
  ⟨fun P_φ ↦ if Z ≠ 0 ∧ Z ≠ ⊤ then abUnnormWeight hN Θ lam p P_φ / Z else p P_φ, by
    by_cases hZ : Z ≠ 0 ∧ Z ≠ ⊤
    · simp_rw [ite_eq_left hZ]
      refine CompleteLattice.summable.hasSum_iff.mpr ?_
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
      exact ENNReal.div_self hZ.1 hZ.2
    · simp_rw [ite_eq_right hZ]
      exact p.property⟩

/-- Definitional unfolding of `abUpdateStep`. -/
@[simp]
lemma abUpdateStep_apply [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y))) (P_φ : PMF (Fin N → Y)) :
    abUpdateStep hN Θ lam p P_φ =
      let Z : ℝ≥0∞ := ∑' P', abUnnormWeight hN Θ lam p P'
      if Z ≠ 0 ∧ Z ≠ ⊤ then abUnnormWeight hN Θ lam p P_φ / Z else p P_φ := rfl

/-- Total probability mass of `abUpdateStep` is always `1`. -/
lemma abUpdateStep_tsum_eq_one [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y))) :
    ∑' P_φ, abUpdateStep hN Θ lam p P_φ = 1 :=
  (abUpdateStep hN Θ lam p).tsum_coe

/-- Explicit normalized formula for `abUpdateStep` when the partition function is positive and
finite. -/
lemma abUpdateStep_apply_of_ne_zero [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y)))
    (hZ0 : ∑' P_φ, abUnnormWeight hN Θ lam p P_φ ≠ 0)
    (hZtop : ∑' P_φ, abUnnormWeight hN Θ lam p P_φ ≠ ⊤) (P_φ : PMF (Fin N → Y)) :
    abUpdateStep hN Θ lam p P_φ =
      abUnnormWeight hN Θ lam p P_φ / ∑' P', abUnnormWeight hN Θ lam p P' := by
  rw [abUpdateStep_apply]
  exact ite_eq_left ⟨hZ0, hZtop⟩

private lemma abUpdateStep_apply_eq_zero_of_apply_eq_zero [Fintype Y] [Nonempty Y] {N : ℕ}
    (hN : 1 ≤ N) (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p : PMF (PMF (Fin N → Y)))
    {P_φ : PMF (Fin N → Y)} (hP0 : p P_φ = 0) :
    abUpdateStep hN Θ lam p P_φ = 0 := by
  rw [abUpdateStep_apply]
  dsimp only
  split_ifs
  · rw [abUnnormWeight_eq_zero_of_apply_eq_zero hN Θ lam p hP0, ENNReal.zero_div]
  · exact hP0

/-- Finite-sum normalization $\sum_{P_\phi \in \mathrm{supp}(p)} \pi_{i+1}(P_\phi) = 1$ for any
finitely supported prior `p`. -/
lemma abUpdateStep_sum_eq_one [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) {p : PMF (PMF (Fin N → Y))}
    (hfin : p.support.Finite) :
    ∑ P_φ ∈ hfin.toFinset, abUpdateStep hN Θ lam p P_φ = 1 := by
  refine (tsum_eq_sum (s := hfin.toFinset) fun P_φ hP ↦ ?_).symm.trans
    (abUpdateStep_tsum_eq_one hN Θ lam p)
  refine abUpdateStep_apply_eq_zero_of_apply_eq_zero hN Θ lam p ?_
  by_contra hne
  exact hP (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))

/-- `abUpdateStep` preserves finite support within $\Phi$. -/
theorem isFinPriorOn_abUpdateStep [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) {Φ : Set (PMF (Fin N → Y))}
    {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p) :
    IsFinPriorOn Φ (abUpdateStep hN Θ lam p) := by
  have hsub_supp : (abUpdateStep hN Θ lam p).support ⊆ p.support := by
    intro P_φ hP
    rw [PMF.mem_support_iff] at hP ⊢
    intro hP0
    exact hP (abUpdateStep_apply_eq_zero_of_apply_eq_zero hN Θ lam p hP0)
  exact ⟨hp.1.subset hsub_supp, hsub_supp.trans hp.2⟩

/-- $n$-step Arimoto-Blahut iteration starting from initial prior $\pi_0$ (`arXiv:2405.07252v2`,
Algorithm 1, `main.tex:534-557`). -/
@[expose] def abIter [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p₀ : PMF (PMF (Fin N → Y))) :
    ℕ → PMF (PMF (Fin N → Y))
  | 0 => p₀
  | n + 1 => abUpdateStep hN Θ lam (abIter hN Θ lam p₀ n)

@[simp]
lemma abIter_zero [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p₀ : PMF (PMF (Fin N → Y))) :
    abIter hN Θ lam p₀ 0 = p₀ := rfl

@[simp]
lemma abIter_succ [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p₀ : PMF (PMF (Fin N → Y))) (n : ℕ) :
    abIter hN Θ lam p₀ (n + 1) = abUpdateStep hN Θ lam (abIter hN Θ lam p₀ n) := rfl

/-- Total probability mass of the $n$-th Arimoto-Blahut iterate `abIter` is `1`. -/
lemma abIter_tsum_eq_one [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) (p₀ : PMF (PMF (Fin N → Y))) (n : ℕ) :
    ∑' P_φ, abIter hN Θ lam p₀ n P_φ = 1 :=
  (abIter hN Θ lam p₀ n).tsum_coe

/-- Every iterate `abIter hN Θ lam p₀ n` remains a finitely supported prior on $\Phi$. -/
theorem isFinPriorOn_abIter [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) (lam : ℝ) {Φ : Set (PMF (Fin N → Y))}
    {p₀ : PMF (PMF (Fin N → Y))} (hp₀ : IsFinPriorOn Φ p₀) (n : ℕ) :
    IsFinPriorOn Φ (abIter hN Θ lam p₀ n) := by
  induction n with
  | zero => exact hp₀
  | succ n ih => exact isFinPriorOn_abUpdateStep hN Θ lam ih

/-- **Stopping-gap corollary** (`arXiv:2405.07252v2`, Algorithm 1, `main.tex:530,545`): once
$R_U - R_L \le \varepsilon$, $R^*_N(\Theta, \Phi)$ lies within $\varepsilon$ of $R_L$ and $R_U$. -/
theorem abStopping_regret_gap [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p) {ε : ℝ}
    (hstop : abUpperBound hN Θ Φ p - abLowerBound hN Θ p ≤ (ε : EReal)) :
    minimaxBatchRegret hN Θ Φ - abLowerBound hN Θ p ≤ (ε : EReal) ∧
      abUpperBound hN Θ Φ p - minimaxBatchRegret hN Θ Φ ≤ (ε : EReal) := by
  obtain ⟨hL, hU⟩ := thmArimotoBlahut_sandwich hN hΘ hp
  exact ⟨(EReal.sub_le_sub hU le_rfl).trans hstop, (EReal.sub_le_sub le_rfl hL).trans hstop⟩

/-- **Midpoint estimator bound** (`arXiv:2405.07252v2`, `main.tex:530`): when $R_L$ and $R_U$ are
finite and $R_U - R_L \le \varepsilon$, $(R_L + R_U)/2$ approximates $R^*_N(\Theta, \Phi)$ within
$\varepsilon / 2$. -/
theorem abStopping_midpoint_error [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p) {ε : ℝ}
    (hL_top : abLowerBound hN Θ p ≠ ⊤) (hL_bot : abLowerBound hN Θ p ≠ ⊥)
    (hU_top : abUpperBound hN Θ Φ p ≠ ⊤) (hU_bot : abUpperBound hN Θ Φ p ≠ ⊥)
    (hstop : (abUpperBound hN Θ Φ p).toReal - (abLowerBound hN Θ p).toReal ≤ ε) :
    |(minimaxBatchRegret hN Θ Φ).toReal -
        ((abLowerBound hN Θ p).toReal + (abUpperBound hN Θ Φ p).toReal) / 2| ≤ ε / 2 := by
  obtain ⟨hL, hU⟩ := thmArimotoBlahut_sandwich hN hΘ hp
  have hM_bot : minimaxBatchRegret hN Θ Φ ≠ ⊥ :=
    ne_of_gt ((bot_lt_iff_ne_bot.mpr hL_bot).trans_le hL)
  have hM_top : minimaxBatchRegret hN Θ Φ ≠ ⊤ :=
    ne_of_lt (hU.trans_lt (lt_top_iff_ne_top.mpr hU_top))
  have hL_real : (abLowerBound hN Θ p).toReal ≤ (minimaxBatchRegret hN Θ Φ).toReal := by
    rw [← EReal.coe_toReal hL_top hL_bot, ← EReal.coe_toReal hM_top hM_bot,
      EReal.coe_le_coe_iff] at hL
    exact hL
  have hU_real : (minimaxBatchRegret hN Θ Φ).toReal ≤ (abUpperBound hN Θ Φ p).toReal := by
    rw [← EReal.coe_toReal hM_top hM_bot, ← EReal.coe_toReal hU_top hU_bot,
      EReal.coe_le_coe_iff] at hU
    exact hU
  rw [abs_le]
  constructor <;> linarith

end ArimotoBlahutAlgorithm

section AddBetaAnalysis

/-- Empirical mean $P_{\mathrm{emp}} \equiv \frac{\sum_{n=1}^{N-1} y_n}{N-1}$ of a binary
training prefix $y^{N-1} \in \{0,1\}^{N-1}$ (`arXiv:2405.07252v2`, Section IV-B-2, `main.tex:638`).
-/
@[expose] def empiricalMean {N : ℕ} (u : Fin (N - 1) → Fin 2) : ℝ :=
  (∑ i : Fin (N - 1), ((u i).1 : ℝ)) / ((N - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `empiricalMean`. -/
lemma empiricalMean_def {N : ℕ} (u : Fin (N - 1) → Fin 2) :
    empiricalMean u = (∑ i : Fin (N - 1), ((u i).1 : ℝ)) / ((N - 1 : ℕ) : ℝ) := rfl

lemma empiricalMean_nonneg {N : ℕ} (u : Fin (N - 1) → Fin 2) :
    0 ≤ empiricalMean u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma empiricalMean_le_one {N : ℕ} (hN : 2 ≤ N) (u : Fin (N - 1) → Fin 2) :
    empiricalMean u ≤ 1 := by
  rw [empiricalMean_def, div_le_one (Nat.cast_pos.mpr (by omega))]
  have hsum : (∑ i : Fin (N - 1), ((u i).1 : ℝ)) ≤ ∑ _ : Fin (N - 1), (1 : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact_mod_cast Nat.lt_succ_iff.mp (u i).2
  simpa using hsum

/-- Add-$\beta$ predictive probability $\frac{P_{\mathrm{emp}}(N-1) + \beta}{N - 1 + 2\beta}$ for
next-symbol outcome $y_N = 1$ (`arXiv:2405.07252v2`, eq. 36). -/
@[expose] def addBetaPredictor (N : ℕ) (pEmp beta : ℝ) : ℝ :=
  (pEmp * ((N - 1 : ℕ) : ℝ) + beta) / (((N - 1 : ℕ) : ℝ) + 2 * beta)

/-- Definitional unfolding of `addBetaPredictor`. -/
lemma addBetaPredictor_def (N : ℕ) (pEmp beta : ℝ) :
    addBetaPredictor N pEmp beta =
      (pEmp * ((N - 1 : ℕ) : ℝ) + beta) / (((N - 1 : ℕ) : ℝ) + 2 * beta) := rfl

/-- Implied add-$\beta$ bias factor $\beta(P_{\mathrm{emp}}) =
(N - 1) \frac{Q_\pi(y_N = 1 \mid P_{\mathrm{emp}}) - P_{\mathrm{emp}}}{1 -
2 Q_\pi(y_N = 1 \mid P_{\mathrm{emp}})}$ (`arXiv:2405.07252v2`, eq. 37). -/
@[expose] def addBetaFactor (N : ℕ) (pEmp q : ℝ) : ℝ :=
  ((N - 1 : ℕ) : ℝ) * ((q - pEmp) / (1 - 2 * q))

/-- Definitional unfolding of `addBetaFactor`. -/
lemma addBetaFactor_def (N : ℕ) (pEmp q : ℝ) :
    addBetaFactor N pEmp q = ((N - 1 : ℕ) : ℝ) * ((q - pEmp) / (1 - 2 * q)) := rfl

/-- Exact algebraic equivalence between the add-$\beta$ predictive formula (eq. 36) and the
implied $\beta(P_{\mathrm{emp}})$ factor (eq. 37) (`arXiv:2405.07252v2`, `main.tex:637-651`). -/
theorem addBetaPredictor_eq_iff_addBetaFactor {N : ℕ} {pEmp q beta : ℝ}
    (hden1 : ((N - 1 : ℕ) : ℝ) + 2 * beta ≠ 0) (hden2 : 1 - 2 * q ≠ 0) :
    q = addBetaPredictor N pEmp beta ↔ beta = addBetaFactor N pEmp q := by
  rw [addBetaPredictor_def, addBetaFactor_def]
  constructor
  · intro hq
    have hq_mul : pEmp * ((N - 1 : ℕ) : ℝ) + beta =
        q * (((N - 1 : ℕ) : ℝ) + 2 * beta) := (div_eq_iff hden1).mp hq.symm
    rw [← mul_div_assoc, eq_div_iff hden2]
    linear_combination hq_mul
  · intro hbeta
    have h1 : beta * (1 - 2 * q) = ((N - 1 : ℕ) : ℝ) * (q - pEmp) := by
      rw [hbeta, ← mul_div_assoc, div_mul_cancel₀ _ hden2]
    refine (eq_div_iff hden1).mpr ?_
    linear_combination -h1

/-- Specialization of `addBetaPredictor_eq_iff_addBetaFactor` to the binary Bayesian mixture
predictor $Q_\pi(y_N = 1 \mid y^{N-1})$ and empirical mean $P_{\mathrm{emp}}(y^{N-1})$
(`arXiv:2405.07252v2`, eqs. 36-37). -/
theorem mixturePredictor_one_eq_iff_addBetaFactor {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Fin 2))) (u : Fin (N - 1) → Fin 2) {beta : ℝ}
    (hden1 : ((N - 1 : ℕ) : ℝ) + 2 * beta ≠ 0)
    (hden2 : 1 - 2 * (mixturePredictor hN p u 1).toReal ≠ 0) :
    (mixturePredictor hN p u 1).toReal = addBetaPredictor N (empiricalMean u) beta ↔
      beta = addBetaFactor N (empiricalMean u) (mixturePredictor hN p u 1).toReal :=
  addBetaPredictor_eq_iff_addBetaFactor hden1 hden2

end AddBetaAnalysis

section NonVacuity

private def abBernPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (p : ℝ≥0∞) else 1 - p) (by
    have hp1 : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp
    simp [add_tsub_cancel_of_le hp1])

private def abIidBernoulli2 (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun y : Fin 2 → Bool ↦ abBernPMF p hp (y 0) * abBernPMF p hp (y 1)) (by
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun y ↦ (y 0, y 1), fun q i ↦ if i = 0 then q.1 else q.2,
       fun y ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsum : (∑ x : Bool, ∑ y : Bool,
        abBernPMF p hp (e.symm (x, y) 0) * abBernPMF p hp (e.symm (x, y) 1)) =
        (∑ b₀ : Bool, abBernPMF p hp b₀) * (∑ b₁ : Bool, abBernPMF p hp b₁) := by
      simp [e]; ring
    rw [hsum, (tsum_fintype _).symm.trans (abBernPMF p hp).tsum_coe, one_mul])

/-- **Non-vacuity witness for Theorem 3 and Algorithm 1**: on `N = 2`, `Y = Bool`, with
$\Theta = \{\mathrm{Ber}(1/2)^2\} \subset \Phi = \{\mathrm{Ber}(1/2)^2, \mathrm{Ber}(1/4)^2\}$
and uniform initial prior $p_0$, $R_L$ and $R_U$ are finite, `thmArimotoBlahut_sandwich` holds,
and every `abIter` iterate remains a finitely supported prior on $\Phi$. -/
theorem exists_nondegenerate_arimotoBlahut_witness :
    ∃ (Θ Φ : Set (PMF (Fin 2 → Bool))) (p₀ : PMF (PMF (Fin 2 → Bool))),
      Θ.Nonempty ∧ Θ ⊂ Φ ∧ IsFinPriorOn Φ p₀ ∧
        abLowerBound (by decide : 1 ≤ 2) Θ p₀ ≠ ⊤ ∧
        abLowerBound (by decide : 1 ≤ 2) Θ p₀ ≠ ⊥ ∧
        abUpperBound (by decide : 1 ≤ 2) Θ Φ p₀ ≠ ⊤ ∧
        abUpperBound (by decide : 1 ≤ 2) Θ Φ p₀ ≠ ⊥ ∧
        (∀ n : ℕ, IsFinPriorOn Φ (abIter (by decide : 1 ≤ 2) Θ 1 p₀ n)) ∧
        (abLowerBound (by decide : 1 ≤ 2) Θ p₀ ≤
            minimaxBatchRegret (by decide : 1 ≤ 2) Θ Φ ∧
          minimaxBatchRegret (by decide : 1 ≤ 2) Θ Φ ≤
            abUpperBound (by decide : 1 ≤ 2) Θ Φ p₀) := by
  have h12 : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hhalf : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by ext; norm_num
  let P₁ := abIidBernoulli2 (1 / 2) h12
  let P₂ := abIidBernoulli2 (1 / 4) h14
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have hv := congrArg (fun P : PMF (Fin 2 → Bool) ↦ (P (fun _ ↦ true)).toReal) h
    simp only [P₁, P₂, abIidBernoulli2, abBernPMF, PMF.ofFintype_apply, ↓reduceIte,
      ENNReal.toReal_mul] at hv
    norm_num at hv
  let Θ : Set (PMF (Fin 2 → Bool)) := {P₁}
  let Φ : Set (PMF (Fin 2 → Bool)) := {P₁, P₂}
  let p₀ : PMF (PMF (Fin 2 → Bool)) := (PMF.pure P₁).mix hhalf (PMF.pure P₂)
  have hp₀ : IsFinPriorOn Φ p₀ := isFinPriorOn_mix hhalf (isFinPriorOn_pure (by simp [Φ]))
    (isFinPriorOn_pure (by simp [Φ]))
  have hsub : Θ ⊆ Φ := by intro P hP; simp only [Θ, Set.mem_singleton_iff] at hP; simp [Φ, hP]
  have hssub : Θ ⊂ Φ := ⟨hsub, fun h ↦ hne (Set.mem_singleton_iff.mp (h (by simp [Φ]))).symm⟩
  have hfull : ∀ {q : ℝ≥0} (hq : q ≤ 1), 0 < q → q < 1 → ∀ y : Fin 2 → Bool,
      abIidBernoulli2 q hq y ≠ 0 := fun hq h0 h1 y ↦ by
    have hb : ∀ b : Bool, abBernPMF _ hq b ≠ 0 := fun b ↦ by
      cases b <;> simp only [abBernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
      · exact (tsub_pos_of_lt (ENNReal.coe_lt_one_iff.mpr h1)).ne'
      · exact (ENNReal.coe_pos.mpr h0).ne'
    simp only [abIidBernoulli2, PMF.ofFintype_apply]
    exact mul_ne_zero (hb (y 0)) (hb (y 1))
  have hP₁_ne : ∀ y : Fin 2 → Bool, P₁ y ≠ 0 := hfull h12 (by norm_num) (by norm_num)
  have hP₁_full : ∀ y : Fin 2 → Bool,
      modelCondKernel (by decide : 1 ≤ 2) P₁ (batchPrefix (by decide : 1 ≤ 2) y)
        (testOutcome (by decide : 1 ≤ 2) y) ≠ 0 := fun y ↦ by
    have hpre := prefixPMF_ne_zero_of_ne_zero (by decide : 1 ≤ 2) (hP₁_ne y)
    rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)), PMF.ofFintype_apply,
      snocSeq_batchPrefix_testOutcome]
    exact (ENNReal.ofReal_pos.mpr (condProb_pos_of_ne_zero (by decide : 1 ≤ 2) (hP₁_ne y))).ne'
  have hset_fin : ∀ P : PMF (Fin 2 → Bool),
      condSetDiv (by decide : 1 ≤ 2) P Θ ≠ ∞ := fun P ↦
    ne_top_of_le_ne_top (by
      rw [condKLDivModel_def, condKLDiv_eq_ofReal_sum (by decide : 1 ≤ 2) fun y _ ↦ hP₁_full y]
      exact ENNReal.ofReal_ne_top)
      (condSetDiv_le_of_mem (by decide : 1 ≤ 2) P (by simp [Θ]))
  have hp₁_pos : p₀ P₁ ≠ 0 := by simp [p₀, PMF.mix_apply]
  have hp₂_pos : p₀ P₂ ≠ 0 := by simp [p₀, PMF.mix_apply]
  have hkl_fin : ∀ P ∈ Φ, condKLDiv (by decide : 1 ≤ 2) P
      (mixturePredictor (by decide : 1 ≤ 2) p₀) ≠ ∞ := by
    rintro P (rfl | rfl)
    · exact condKLDiv_mixturePredictor_ne_top (by decide : 1 ≤ 2) hp₀.1 hp₁_pos
    · exact condKLDiv_mixturePredictor_ne_top (by decide : 1 ≤ 2) hp₀.1 hp₂_pos
  have hEkl_fin : priorExpectation p₀ (fun P_φ ↦
      condKLDiv (by decide : 1 ≤ 2) P_φ (mixturePredictor (by decide : 1 ≤ 2) p₀)) ≠ ∞ := by
    rw [priorExpectation_eq_sum p₀ hp₀.1]
    exact ENNReal.sum_ne_top.mpr fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (hkl_fin P (hp₀.2 (hp₀.1.mem_toFinset.mp hP)))
  have hEset_fin : priorExpectation p₀ (fun P_φ ↦ condSetDiv (by decide : 1 ≤ 2) P_φ Θ) ≠ ∞ := by
    rw [priorExpectation_eq_sum p₀ hp₀.1]
    exact ENNReal.sum_ne_top.mpr fun P _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hset_fin P)
  have hL_eq : ∃ r : ℝ, abLowerBound (by decide : 1 ≤ 2) Θ p₀ = (r : EReal) :=
    ⟨_, by rw [abLowerBound_def, ← EReal.coe_ennreal_toReal hEkl_fin,
      ← EReal.coe_ennreal_toReal hEset_fin, ← EReal.coe_sub]⟩
  have hU_top : abUpperBound (by decide : 1 ≤ 2) Θ Φ p₀ ≠ ⊤ := by
    let r₁ := (condKLDiv (by decide : 1 ≤ 2) P₁
      (mixturePredictor (by decide : 1 ≤ 2) p₀)).toReal -
      (condSetDiv (by decide : 1 ≤ 2) P₁ Θ).toReal
    let r₂ := (condKLDiv (by decide : 1 ≤ 2) P₂
      (mixturePredictor (by decide : 1 ≤ 2) p₀)).toReal -
      (condSetDiv (by decide : 1 ≤ 2) P₂ Θ).toReal
    have hle : abUpperBound (by decide : 1 ≤ 2) Θ Φ p₀ ≤ ((max r₁ r₂ : ℝ) : EReal) := by
      rw [abUpperBound_def]; refine iSup₂_le fun P hP ↦ ?_
      rw [← EReal.coe_ennreal_toReal (hkl_fin P hP), ← EReal.coe_ennreal_toReal (hset_fin P),
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases hP with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hU_bot : abUpperBound (by decide : 1 ≤ 2) Θ Φ p₀ ≠ ⊥ := by
    have hle : ((condKLDiv (by decide : 1 ≤ 2) P₁
        (mixturePredictor (by decide : 1 ≤ 2) p₀) : EReal) -
        (condSetDiv (by decide : 1 ≤ 2) P₁ Θ : EReal)) ≤
        abUpperBound (by decide : 1 ≤ 2) Θ Φ p₀ :=
      abUpperBound_def _ Θ Φ p₀ ▸ le_iSup₂_of_le P₁ (by simp [Φ]) le_rfl
    rw [← EReal.coe_ennreal_toReal (hkl_fin P₁ (by simp [Φ])),
      ← EReal.coe_ennreal_toReal (hset_fin P₁), ← EReal.coe_sub] at hle
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
  rcases hL_eq with ⟨rL, hrL⟩
  exact ⟨Θ, Φ, p₀, ⟨P₁, rfl⟩, hssub, hp₀, hrL ▸ EReal.coe_ne_top _, hrL ▸ EReal.coe_ne_bot _,
    hU_top, hU_bot, isFinPriorOn_abIter (by decide : 1 ≤ 2) Θ 1 hp₀,
    thmArimotoBlahut_sandwich (by decide : 1 ≤ 2) ⟨P₁, rfl⟩ hp₀⟩

end NonVacuity

end Papers.arxiv_2405_07252
