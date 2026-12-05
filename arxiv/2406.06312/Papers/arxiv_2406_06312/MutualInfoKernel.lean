module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.MutualInfoMachine

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Block Renewal Decomposition and Visit Measure `miEpochMu` of `miEstMachine`

Proves the block renewal decomposition `miTransMatrix_prodEquiv_eq` of `miEstMachine` under
`miProdEquiv`, substochasticity and `perronRoot < 1` for `miEpochStayKernel`, and defines the
intra-epoch expected visit vector `miEpochMu` (`e_{u₀} (I - Q_{MI})⁻¹`).

## Main declarations

- **Block transition decomposition**: `miEpochStayKernel_apply_u0_col`,
  `miTransMatrix_prodEquiv_eq`.
- **Substochasticity and spectral radius**: `miEpochStayKernel_nonneg`,
  `miEpochExitKernel_nonneg`, `miEpochStayKernel_row_add_exit`,
  `miEpochStayKernel_isRowSubstochastic`, `perronRoot_miEpochStayKernel_lt_one`.
- **Intra-epoch visit measure**: `miEpochMu`, `miEpochMu_nonneg`, `miEpochMu_hasSum_pow`,
  `miEpochMu_eq_single_add_vecMul`, `miEpochMu_u0_eq_one`, `sum_miEpochMu_ge_one`,
  `sum_miEpochMu_mul_sum_exit_eq_one`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Transition Block Identity and Substochasticity -/

section TransitionBlock

private lemma transMatrix_bernoulli_apply' {S_b : ℕ} (hSb : 2 ≤ S_b)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (sb sb' : Fin S_b) :
    (((bernoulliPMF θ h0 h1).bind ((biasEstMachine S_b hSb).transition sb)) sb').toReal =
      samaniegoMatrix S_b θ sb sb' := by
  rw [← biasEstMachine_transMatrix_bernoulliPMF hSb h0 h1, FiniteStateMachine.transMatrix_apply,
    PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun b _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (PMF.apply_ne_top _ sb'))]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

private lemma bernoulli_bind_toReal' {α : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (g : Bool → PMF α) (y : α) :
    (((bernoulliPMF q hq0 hq1).bind g) y).toReal =
      q * (g true y).toReal + (1 - q) * (g false y).toReal := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, bernoulliPMF_true_toReal, bernoulliPMF_false_toReal]

private lemma pure_tuple_toReal {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (a a' : α) (b b' : β) (c c' : γ) (d d' : δ) :
    ((PMF.pure (a, b, c, d)) (a', b', c', d')).toReal =
      if (a' = a ∧ c' = c ∧ d = d') ∧ b' = b then 1 else 0 := by
  rw [PMF.pure_apply]
  by_cases h : (a', b', c', d') = (a, b, c, d)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp
  · have h' : ¬ ((a' = a ∧ c' = c ∧ d = d') ∧ b' = b) := by
      rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩; exact h rfl
    simp [h, h']

private lemma miEpochFinishPMF_eval {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
      Fin (2 * clockStates (n * m) c))
    (sb₁ sb' : Fin (miBiasStates (clockStates (n * m) c) β δ))
    (u' : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
    have hSb2 : 2 ≤ miBiasStates (clockStates (n * m) c) β δ :=
      miBiasStates_ge_two (by omega : 1 ≤ clockStates (n * m) c) hβ hδ
    (miEpochFinishPMF hn hm hM2 hSb2 k sb₁ (u'.1, u'.2.1, u'.2.2, sb')).toReal =
      (if u' = miInitEpochU hn hm hc then 1 else 0) *
        miEpochBiasKernel (clockStates (n * m) c)
          (miBiasStates (clockStates (n * m) c) β δ) k sb₁ sb' := by
  intro hM2 hSb2
  rw [miEpochFinishPMF_def, miEpochBiasKernel_def]
  have hinit := miInitEpochU_def hn hm hc
  by_cases hsat : k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0
  · simp only [hsat, ↓reduceDIte, ↓reduceIte, Matrix.one_apply, PMF.pure_apply, Prod.mk.injEq]
    by_cases hu' : u' = miInitEpochU hn hm hc
    · have hz1 : u'.1 = (⟨0, by omega⟩, ⟨0, by omega⟩) := by rw [hu', hinit]
      have hz2 : u'.2.1 = ⟨0, by omega⟩ := by rw [hu', hinit]
      have hz3 : u'.2.2 = (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) := by rw [hu', hinit]
      by_cases hsb : sb₁ = sb'
      · subst hsb; rw [hz1, hz2, hz3]; simp [hu']
      · rw [hz1, hz2, hz3]; simp [hu', hsb, Ne.symm hsb]
    · have hfalse : ¬ (u'.1 = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
          u'.2.1 = (⟨0, by omega⟩ : Fin (clockStates (n * m) c)) ∧
          u'.2.2 = (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) ∧ sb' = sb₁) :=
        fun ⟨h1, h2, h3, _⟩ ↦ hu' ((Prod.ext h1 (Prod.ext h2 h3)).trans hinit.symm)
      simp [hu', hfalse]
  · simp only [hsat, ↓reduceDIte, ↓reduceIte]
    rw [PMF.map_apply]
    by_cases hu' : u' = miInitEpochU hn hm hc
    · have hz1 : u'.1 = (⟨0, by omega⟩, ⟨0, by omega⟩) := by rw [hu', hinit]
      have hz2 : u'.2.1 = ⟨0, by omega⟩ := by rw [hu', hinit]
      have hz3 : u'.2.2 = (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) := by rw [hu', hinit]
      conv_lhs =>
        arg 1
        rw [tsum_eq_single sb' (fun sb₂ hne ↦ by
          have hneq : (u'.1, u'.2.1, u'.2.2, sb') ≠
              ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩,
                (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), sb₂) :=
            fun h ↦ hne (congrArg (fun t ↦ t.2.2.2) h).symm
          simp [hneq])]
      rw [hz1, hz2, hz3, hu']
      simp only [↓reduceIte, one_mul]
      exact transMatrix_bernoulli_apply' hSb2 _ _ _ sb₁ sb'
    · conv_lhs =>
        arg 1
        rw [tsum_eq_zero_iff.mpr (fun sb₂ ↦ by
          have hneq : (u'.1, u'.2.1, u'.2.2, sb') ≠
              ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩,
                (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), sb₂) :=
            fun h ↦ hu' ((Prod.ext (congrArg (fun t ↦ t.1) h)
              (Prod.ext (congrArg (fun t ↦ t.2.1) h)
                (congrArg (fun t ↦ t.2.2.1) h))).trans hinit.symm)
          simp [hneq])]
      rw [ENNReal.toReal_zero]
      simp [hu']

lemma miEpochStayKernel_apply_u0_col {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    miEpochStayKernel hn hm hc p u (miInitEpochU hn hm hc) = 0 := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  rw [miEpochStayKernel_apply, miInitEpochU_def]
  dsimp only
  by_cases hu0 : u.2.1.val = 0
  · simp [hu0]
  · simp only [hu0, ↓reduceIte, clkStayKernel_apply_zero (by omega : 1 ≤ clockStates (n * m) c),
      mul_zero]

/-- Exact block renewal identity for the transition matrix of `miEstMachine` under `miProdEquiv`.
-/
theorem miTransMatrix_prodEquiv_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (u u' : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)))
    (sb sb' : Fin (miBiasStates (clockStates (n * m) c) β δ)) :
    ((miEstMachine hn hm hc hβ hδ).transMatrix p)
        (miProdEquiv n m c β δ (u, sb)) (miProdEquiv n m c β δ (u', sb')) =
      miEpochStayKernel hn hm hc p u u' * (if sb = sb' then 1 else 0) +
        if u' = miInitEpochU hn hm hc then
          ∑ k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
              Fin (2 * clockStates (n * m) c),
            miEpochExitKernel hn hm hc p k u *
              miEpochBiasKernel (clockStates (n * m) c)
                (miBiasStates (clockStates (n * m) c) β δ) k sb sb'
        else 0 := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  have hSb2 : 2 ≤ miBiasStates (clockStates (n * m) c) β δ :=
    miBiasStates_ge_two (by omega : 1 ≤ clockStates (n * m) c) hβ hδ
  have _hneM : NeZero (clockStates (n * m) c) := ⟨by omega⟩
  let clk1 : Fin (clockStates (n * m) c) := ⟨1, by omega⟩
  let cnt1 : Fin (2 * clockStates (n * m) c) := ⟨1, by omega⟩
  have htrans_apply : ∀ z_in : Fin n × Fin m,
      ((miEstMachine hn hm hc hβ hδ).transition (miProdEquiv n m c β δ (u, sb)) z_in
        (miProdEquiv n m c β δ (u', sb'))).toReal =
      (miStepTuplePMF hn hm hc hβ hδ (u.1, u.2.1, u.2.2, sb) z_in
        (u'.1, u'.2.1, u'.2.2, sb')).toReal := fun z_in ↦ by
    rw [miEstMachine_transition]
    have hsymm : (miStateEquiv n m c β δ).symm (miProdEquiv n m c β δ (u, sb)) =
        (u.1, u.2.1, u.2.2, sb) := by
      rw [miProdEquiv_apply, Equiv.symm_apply_apply]
    rw [hsymm, miProdEquiv_apply, PMF.map_apply, tsum_eq_single (u'.1, u'.2.1, u'.2.2, sb')]
    · simp
    · intro st hne
      have hinj : miStateEquiv n m c β δ (u'.1, u'.2.1, u'.2.2, sb') ≠
          miStateEquiv n m c β δ st := fun h ↦ hne ((miStateEquiv n m c β δ).injective h).symm
      simp [hinj]
  rw [FiniteStateMachine.transMatrix_apply]
  simp_rw [htrans_apply]
  by_cases hclk0 : u.2.1.val = 0
  · have hstep_z : ∀ z_in : Fin n × Fin m,
        (miStepTuplePMF hn hm hc hβ hδ (u.1, u.2.1, u.2.2, sb) z_in
          (u'.1, u'.2.1, u'.2.2, sb')).toReal =
        (if u'.1 = z_in ∧ u'.2.2 = (cnt1, cnt1, cnt1) ∧ sb = sb' then
          (1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < clockStates (n * m) c then
              if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) +
        (if 2 < clockStates (n * m) c then 0 else if u' = miInitEpochU hn hm hc then
          (1 / 2 : ℝ) * miEpochBiasKernel (clockStates (n * m) c)
            (miBiasStates (clockStates (n * m) c) β δ) (cnt1, cnt1, cnt1) sb sb' else 0) := by
      intro z_in
      rw [miStepTuplePMF_def]
      dsimp only
      simp only [hclk0, ↓reduceIte]
      rw [bernoulli_bind_toReal', show (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 by norm_num,
        show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2M : 2 < clockStates (n * m) c
      · simp only [h2M, ↓reduceDIte, ↓reduceIte, add_zero]
        rw [pure_tuple_toReal, pure_tuple_toReal]
        have hne12 : (⟨2, h2M⟩ : Fin (clockStates (n * m) c)) ≠ clk1 :=
          Fin.ne_of_val_ne (by simp [clk1])
        by_cases hcnd : u'.1 = z_in ∧
            u'.2.2 = (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩) ∧ sb = sb'
        · simp only [hcnd, cnt1, true_and, ↓reduceIte]
          by_cases hc1 : u'.2.1 = clk1
          · simp [hc1, hne12.symm, clk1]
          · by_cases hc2 : u'.2.1 = ⟨2, h2M⟩
            · simp [hc2, hne12, clk1]
            · simp [hc1, hc2, clk1]
        · simp [hcnd, cnt1]
      · simp only [h2M, ↓reduceDIte, ↓reduceIte]
        rw [miEpochFinishPMF_eval hn hm hc hβ hδ, pure_tuple_toReal]
        by_cases hu' : u' = miInitEpochU hn hm hc
        · have hc0 : (miInitEpochU hn hm hc).2.1 ≠ ⟨1, by omega⟩ := by
            rw [miInitEpochU_def]; exact Fin.ne_of_val_ne (by simp)
          simp [hu', hc0, clk1, cnt1]
        · simp [hu']
          by_cases hcnd : u'.1 = z_in ∧
              u'.2.2 = (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩) ∧ sb = sb'
          · simp only [hcnd, cnt1, true_and, ↓reduceIte]
            by_cases hclk : u'.2.1 = ⟨1, by omega⟩ <;> simp [hclk, clk1]
          · simp [hcnd, cnt1]
    simp_rw [hstep_z]
    rw [Finset.sum_congr rfl fun z _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
    have hsum1 : (∑ z_in : Fin n × Fin m, (p z_in).toReal *
        if u'.1 = z_in ∧ u'.2.2 = (cnt1, cnt1, cnt1) ∧ sb = sb' then
          (1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < clockStates (n * m) c then
              if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) =
        miEpochStayKernel hn hm hc p u u' * (if sb = sb' then 1 else 0) := by
      rw [miEpochStayKernel_apply]
      simp only [hclk0, ↓reduceIte]
      by_cases hcs : u'.2.2 = (cnt1, cnt1, cnt1) ∧ sb = sb'
      · rw [Fintype.sum_eq_single u'.1 (fun x hx ↦ by simp [hx.symm])]
        simp only [hcs.1, hcs.2, clk1, cnt1, ↓reduceIte, mul_one, and_self]; ring
      · rw [Finset.sum_eq_zero (fun x _ ↦ by simp [hcs])]
        by_cases hc1 : u'.2.2 = (cnt1, cnt1, cnt1)
        · have hsbf : sb ≠ sb' := fun h ↦ hcs ⟨hc1, h⟩
          simp [hc1, hsbf, cnt1]
        · simp [hc1, cnt1]
    have hsum2 : (∑ z_in : Fin n × Fin m, (p z_in).toReal *
        if 2 < clockStates (n * m) c then 0 else if u' = miInitEpochU hn hm hc then
          (1 / 2 : ℝ) * miEpochBiasKernel (clockStates (n * m) c)
            (miBiasStates (clockStates (n * m) c) β δ) (cnt1, cnt1, cnt1) sb sb' else 0) =
        if u' = miInitEpochU hn hm hc then
          ∑ k, miEpochExitKernel hn hm hc p k u *
            miEpochBiasKernel (clockStates (n * m) c)
              (miBiasStates (clockStates (n * m) c) β δ) k sb sb'
        else 0 := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
      by_cases hu' : u' = miInitEpochU hn hm hc
      · simp only [hu', ↓reduceIte]
        have hterm : ∀ k, miEpochExitKernel hn hm hc p k u *
              miEpochBiasKernel (clockStates (n * m) c)
                (miBiasStates (clockStates (n * m) c) β δ) k sb sb' =
            (if 2 < clockStates (n * m) c then 0
              else (1 / 2 : ℝ) * (if k = (cnt1, cnt1, cnt1) then 1 else 0)) *
              miEpochBiasKernel (clockStates (n * m) c)
                (miBiasStates (clockStates (n * m) c) β δ) k sb sb' := fun k ↦ by
          rw [miEpochExitKernel_apply]; simp [hclk0, cnt1]
        simp_rw [hterm]
        split_ifs with h2M
        · simp
        · rw [Fintype.sum_eq_single (cnt1, cnt1, cnt1) (fun k hk ↦ by simp [hk])]
          simp
      · simp only [hu', ↓reduceIte]; split_ifs <;> rfl
    rw [hsum1, hsum2]
  · have hstep_z : ∀ z_in : Fin n × Fin m,
        (miStepTuplePMF hn hm hc hβ hδ (u.1, u.2.1, u.2.2, sb) z_in
          (u'.1, u'.2.1, u'.2.2, sb')).toReal =
        ∑ k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
            Fin (2 * clockStates (n * m) c),
          (miCondCntStep (clockStates (n * m) c) u.1 z_in u.2.2 k).toReal *
          ((if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' then
              clkStayKernel (clockStates (n * m) c) u.2.1 u'.2.1 else 0) +
           (if u' = miInitEpochU hn hm hc then
             clkExitVec (clockStates (n * m) c) u.2.1 *
               miEpochBiasKernel (clockStates (n * m) c)
                 (miBiasStates (clockStates (n * m) c) β δ) k sb sb' else 0)) := by
      intro z_in
      rw [miStepTuplePMF_def]
      dsimp only
      simp only [hclk0, ↓reduceIte]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun k _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.toReal_mul]
      congr 1
      rw [bernoulli_bind_toReal']
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hnext : u.2.1.val + 1 < clockStates (n * m) c
      · simp only [hnext, ↓reduceDIte]
        rw [pure_tuple_toReal, pure_tuple_toReal, clkStayKernel_apply, clkExitVec_def]
        have heq_m : ¬ (u.2.1.val + 1 = clockStates (n * m) c) := by omega
        simp only [hclk0, ↓reduceIte, hnext, ↓reduceDIte, heq_m, zero_mul, add_zero, ite_self]
        have hne_fin : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates (n * m) c)) ≠ u.2.1 :=
          Fin.ne_of_val_ne (by simp)
        by_cases hcnd : u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb'
        · simp only [hcnd, true_and, ↓reduceIte]
          by_cases h1 : u'.2.1 = u.2.1 <;> by_cases h2 : u'.2.1 = ⟨u.2.1.val + 1, hnext⟩
          · exact absurd (h1.symm.trans h2) hne_fin.symm
          · simp [h1]; ring
          · simp [h2]; ring
          · simp [h1, h2]
        · simp [hcnd]
      · have heq_m : u.2.1.val + 1 = clockStates (n * m) c := by have := u.2.1.isLt; omega
        simp only [hnext, ↓reduceDIte]
        rw [miEpochFinishPMF_eval hn hm hc hβ hδ, pure_tuple_toReal, clkStayKernel_apply,
          clkExitVec_def]
        simp only [hclk0, ↓reduceIte, hnext, ↓reduceDIte]
        by_cases hu' : u' = miInitEpochU hn hm hc
        · have hclk' : (miInitEpochU hn hm hc).2.1 ≠ u.2.1 := fun h ↦ hclk0 (by
            have hv := congrArg Fin.val h; rw [miInitEpochU_def] at hv; exact hv.symm)
          simp [hu', hclk', heq_m]
        · simp only [hu', ↓reduceIte, zero_mul, add_zero]
          by_cases hcnd : u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb'
          · simp only [hcnd, true_and, ↓reduceIte]
            by_cases hclk : u'.2.1 = u.2.1 <;> simp [hclk]
          · simp [hcnd]
    simp_rw [hstep_z, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsumk : ∀ k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
          Fin (2 * clockStates (n * m) c),
        (∑ z_in : Fin n × Fin m, (p z_in).toReal *
          (miCondCntStep (clockStates (n * m) c) u.1 z_in u.2.2 k).toReal) =
        (miNextCntPMF hM2 p u.1 u.2.2 k).toReal := fun k ↦ by
      rw [miNextCntPMF_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun z _ ↦ ENNReal.toReal_mul.symm
    simp_rw [← mul_assoc, ← Finset.sum_mul, hsumk, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_eq_single u'.2.2]
      · rw [miEpochStayKernel_apply]; simp only [hclk0, ↓reduceIte]
        by_cases h1 : u'.1 = u.1 <;> by_cases h2 : sb = sb' <;> simp [h1, h2]
      · intro k hk
        have hne : ¬ (u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb') := fun h ↦ hk h.2.1.symm
        simp [hne]
    · by_cases hu' : u' = miInitEpochU hn hm hc
      · simp only [hu', ↓reduceIte]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [miEpochExitKernel_apply]; simp only [hclk0, ↓reduceIte]; ring
      · simp [hu']

lemma miEpochStayKernel_nonneg {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u u' : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    0 ≤ miEpochStayKernel hn hm hc p u u' := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  rw [miEpochStayKernel_apply]
  dsimp only
  by_cases hu0 : u.2.1.val = 0
  · simp only [hu0, ↓reduceIte]
    by_cases hcnd : u'.2.2 = (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
    · simp only [hcnd, ↓reduceIte]
      have hp : 0 ≤ (p u'.1).toReal := ENNReal.toReal_nonneg
      have hclk : 0 ≤ (if u'.2.1 = ⟨1, by omega⟩ then (1 : ℝ) else 0) +
          (if h : 2 < clockStates (n * m) c then
            if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0) := by
        split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg hp (by norm_num)) hclk
    · simp [hcnd]
  · simp only [hu0, ↓reduceIte]
    have hc0 : 0 ≤ clkStayKernel (clockStates (n * m) c) u.2.1 u'.2.1 := by
      rw [clkStayKernel_apply]
      simp only [hu0, ↓reduceIte]
      have h1sub : 0 ≤ 1 - (2 : ℝ) ^ (-(u.2.1.val : ℤ)) :=
        sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
      exact add_nonneg (by split_ifs <;> [exact h1sub; exact le_rfl])
        (by split_ifs <;> positivity)
    exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) ENNReal.toReal_nonneg) hc0

lemma miEpochExitKernel_nonneg {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
      Fin (2 * clockStates (n * m) c))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    0 ≤ miEpochExitKernel hn hm hc p k u := by
  rw [miEpochExitKernel_apply]
  dsimp only
  by_cases hu0 : u.2.1.val = 0
  · simp only [hu0, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hu0, ↓reduceIte]
    have hce : 0 ≤ clkExitVec (clockStates (n * m) c) u.2.1 := by
      rw [clkExitVec_def]; split_ifs <;> positivity
    exact mul_nonneg hce ENNReal.toReal_nonneg

lemma miEpochStayKernel_row_add_exit {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    (∑ u', miEpochStayKernel hn hm hc p u u') +
      (∑ k, miEpochExitKernel hn hm hc p k u) = 1 := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  let clk1 : Fin (clockStates (n * m) c) := ⟨1, by omega⟩
  let cnt1 : Fin (2 * clockStates (n * m) c) := ⟨1, by omega⟩
  by_cases hu0 : u.2.1.val = 0
  · have hstay : (∑ u', miEpochStayKernel hn hm hc p u u') =
        if 2 < clockStates (n * m) c then 1 else 1 / 2 := by
      have hterm : ∀ u', miEpochStayKernel hn hm hc p u u' =
          if u'.2.2 = (cnt1, cnt1, cnt1) then (p u'.1).toReal * (1 / 2 : ℝ) *
            ((if u'.2.1 = clk1 then 1 else 0) +
              (if h : 2 < clockStates (n * m) c then
                if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0 := by
        intro u'; rw [miEpochStayKernel_apply]; simp [hu0, clk1, cnt1]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      have hmid : ∀ xy : Fin n × Fin m,
          (∑ ck : Fin (clockStates (n * m) c) ×
              (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
                Fin (2 * clockStates (n * m) c)),
            if ck.2 = (cnt1, cnt1, cnt1) then (p xy).toReal * (1 / 2 : ℝ) *
              ((if ck.1 = clk1 then (1 : ℝ) else 0) +
                (if h : 2 < clockStates (n * m) c then
                  if ck.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) =
          ∑ c' : Fin (clockStates (n * m) c), (p xy).toReal * (1 / 2 : ℝ) *
            ((if c' = clk1 then (1 : ℝ) else 0) +
              (if h : 2 < clockStates (n * m) c then
                if c' = ⟨2, h⟩ then 1 else 0 else 0)) := fun xy ↦ by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun c' _ ↦ Fintype.sum_ite_eq' (cnt1, cnt1, cnt1) _
      simp_rw [hmid]
      have hclk_sum : (∑ c' : Fin (clockStates (n * m) c), ((if c' = clk1 then (1 : ℝ) else 0) +
          if h : 2 < clockStates (n * m) c then if c' = ⟨2, h⟩ then 1 else 0 else 0)) =
          if 2 < clockStates (n * m) c then 2 else 1 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        split_ifs <;> norm_num
      have hpull_c : ∀ xy : Fin n × Fin m,
          (∑ c' : Fin (clockStates (n * m) c), (p xy).toReal * (1 / 2 : ℝ) *
            ((if c' = clk1 then (1 : ℝ) else 0) +
              if h : 2 < clockStates (n * m) c then
                if c' = ⟨2, h⟩ then 1 else 0 else 0)) =
          (p xy).toReal * (1 / 2 : ℝ) *
            (if 2 < clockStates (n * m) c then 2 else 1) := fun xy ↦ by
        rw [← Finset.mul_sum, hclk_sum]
      simp_rw [hpull_c, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
      split_ifs <;> norm_num
    have hexit : (∑ k, miEpochExitKernel hn hm hc p k u) =
        if 2 < clockStates (n * m) c then 0 else 1 / 2 := by
      have hterm : ∀ k, miEpochExitKernel hn hm hc p k u =
          if 2 < clockStates (n * m) c then 0
          else (1 / 2 : ℝ) * (if k = (cnt1, cnt1, cnt1) then 1 else 0) :=
        fun k ↦ by rw [miEpochExitKernel_apply]; simp [hu0, cnt1]
      simp_rw [hterm]
      split_ifs <;> simp
    rw [hstay, hexit]
    split_ifs <;> norm_num
  · have hstay : (∑ u', miEpochStayKernel hn hm hc p u u') =
        ∑ c' : Fin (clockStates (n * m) c), clkStayKernel (clockStates (n * m) c) u.2.1 c' := by
      have hterm : ∀ u', miEpochStayKernel hn hm hc p u u' =
          (if u'.1 = u.1 then 1 else 0) *
            (miNextCntPMF hM2 p u.1 u.2.2 u'.2.2).toReal *
            clkStayKernel (clockStates (n * m) c) u.2.1 u'.2.1 := by
        intro u'; rw [miEpochStayKernel_apply]; simp [hu0]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      have hmid : ∀ xy : Fin n × Fin m,
          (∑ ck : Fin (clockStates (n * m) c) ×
              (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
                Fin (2 * clockStates (n * m) c)),
            (if xy = u.1 then (1 : ℝ) else 0) *
              (miNextCntPMF hM2 p u.1 u.2.2 ck.2).toReal *
              clkStayKernel (clockStates (n * m) c) u.2.1 ck.1) =
          (if xy = u.1 then (1 : ℝ) else 0) *
            ∑ c' : Fin (clockStates (n * m) c), ∑ k,
              (miNextCntPMF hM2 p u.1 u.2.2 k).toReal *
                clkStayKernel (clockStates (n * m) c) u.2.1 c' := fun xy ↦ by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hmid, ← Finset.sum_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [PMF.sum_toReal_eq_one (miNextCntPMF hM2 p u.1 u.2.2), one_mul]
    have hexit : (∑ k, miEpochExitKernel hn hm hc p k u) =
        clkExitVec (clockStates (n * m) c) u.2.1 := by
      have hterm : ∀ k, miEpochExitKernel hn hm hc p k u =
          clkExitVec (clockStates (n * m) c) u.2.1 *
            (miNextCntPMF hM2 p u.1 u.2.2 k).toReal := fun k ↦ by
        rw [miEpochExitKernel_apply]; simp [hu0]
      simp_rw [hterm, ← Finset.mul_sum, PMF.sum_toReal_eq_one (miNextCntPMF hM2 p u.1 u.2.2),
        mul_one]
    rw [hstay, hexit]
    simp_rw [clkStayKernel_apply, clkExitVec_def]
    simp only [hu0, ↓reduceIte]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hnext : u.2.1.val + 1 < clockStates (n * m) c
    · have hne : ¬ (u.2.1.val + 1 = clockStates (n * m) c) := by omega
      simp only [hnext, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hne]
      ring
    · have heq : u.2.1.val + 1 = clockStates (n * m) c := by have := u.2.1.isLt; omega
      simp only [hnext, ↓reduceDIte, Finset.sum_const_zero, add_zero]
      simp only [heq, ↓reduceIte]
      ring

lemma miEpochStayKernel_isRowSubstochastic {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) (p : PMF (Fin n × Fin m)) : (miEpochStayKernel hn hm hc p).IsRowSubstochastic := by
  refine ⟨miEpochStayKernel_nonneg hn hm hc p, fun u ↦ ?_⟩
  have hsum := miEpochStayKernel_row_add_exit hn hm hc p u
  have he : 0 ≤ ∑ k, miEpochExitKernel hn hm hc p k u :=
    Finset.sum_nonneg fun k _ ↦ miEpochExitKernel_nonneg hn hm hc p k u
  linarith

end TransitionBlock

/-! ### 2. Spectral Radius and Intra-Epoch Visit Measure `miEpochMu` -/

section IntraEpochVisitMeasure

private lemma rowSum_pow_succ_lt_one_of_pos' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsRowSubstochastic) {u v : ι} (huv : 0 < Q u v)
    {t : ℕ} (ht : ∑ w : ι, (Q ^ t) v w < 1) :
    ∑ w : ι, (Q ^ (t + 1)) u w < 1 := by
  have hmul_entry : ∀ w : ι, (Q ^ (t + 1)) u w = ∑ z : ι, Q u z * (Q ^ t) z w := fun w ↦ by
    rw [pow_succ']
    exact Matrix.mul_apply
  simp_rw [hmul_entry]
  have hrew : ∑ w : ι, ∑ z : ι, Q u z * (Q ^ t) z w =
      ∑ z : ι, Q u z * ∑ w : ι, (Q ^ t) z w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have hlt : ∑ z : ι, Q u z * ∑ w : ι, (Q ^ t) z w < ∑ z : ι, Q u z * 1 := by
    refine Finset.sum_lt_sum (fun z _ ↦ mul_le_mul_of_nonneg_left
      ((hQ.pow t).rowSum_le_one z) (hQ.nonneg u z)) ?_
    exact ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_left ht huv⟩
  simp only [mul_one] at hlt
  exact hlt.trans_le (hQ.rowSum_le_one u)

theorem perronRoot_miEpochStayKernel_lt_one {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) (p : PMF (Fin n × Fin m)) :
    Matrix.perronRoot (miEpochStayKernel hn hm hc p) < 1 := by
  let Q := miEpochStayKernel hn hm hc p
  have hQ : Q.IsRowSubstochastic := miEpochStayKernel_isRowSubstochastic hn hm hc p
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hQ ?_
  have hpos_clk : ∀ d : ℕ,
      ∀ u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
        (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
          Fin (2 * clockStates (n * m) c)),
      1 ≤ u.2.1.val → clockStates (n * m) c - u.2.1.val ≤ d →
        ∃ t : ℕ, 0 < t ∧ ∑ w, (Q ^ t) u w < 1 := by
    intro d
    induction d with
    | zero =>
      intro u hu1 hd
      exfalso; have := u.2.1.isLt; omega
    | succ d ih =>
      intro u hu1 hd
      by_cases htop : u.2.1.val + 1 = clockStates (n * m) c
      · refine ⟨1, Nat.one_pos, ?_⟩
        rw [pow_one]
        have hsum := miEpochStayKernel_row_add_exit hn hm hc p u
        have hex : ∑ k, miEpochExitKernel hn hm hc p k u =
            (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := by
          have hterm : ∀ k, miEpochExitKernel hn hm hc p k u =
              (2 : ℝ) ^ (-(u.2.1.val : ℤ)) *
                (miNextCntPMF hM2 p u.1 u.2.2 k).toReal := fun k ↦ by
            rw [miEpochExitKernel_apply]
            have hne0 : u.2.1.val ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, clkExitVec_def, htop]
          simp_rw [hterm, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := by positivity
        linarith
      · have hnext : u.2.1.val + 1 < clockStates (n * m) c := by have := u.2.1.isLt; omega
        have hsum1 : ∑ k, (miNextCntPMF hM2 p u.1 u.2.2 k).toReal = 1 :=
          PMF.sum_toReal_eq_one _
        have hex : ∃ k, 0 < (miNextCntPMF hM2 p u.1 u.2.2 k).toReal := by
          by_contra hnone
          push Not at hnone
          have hz : ∑ k, (miNextCntPMF hM2 p u.1 u.2.2 k).toReal = 0 :=
            Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) ENNReal.toReal_nonneg
          linarith
        obtain ⟨k, hk⟩ := hex
        let v : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
            (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
              Fin (2 * clockStates (n * m) c)) :=
          (u.1, ⟨u.2.1.val + 1, hnext⟩, k)
        have huv : 0 < Q u v := by
          dsimp [Q, v]
          rw [miEpochStayKernel_apply]
          have hne0 : u.2.1.val ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, clkStayKernel_apply]
          have hne_clk : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates (n * m) c)) ≠ u.2.1 :=
            Fin.ne_of_val_ne (by simp)
          simp only [hne_clk, ↓reduceIte, hnext, ↓reduceDIte, zero_add, one_mul]
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := by positivity
          exact mul_pos hk hpow_pos
        obtain ⟨t, _, ht⟩ := ih v (by simp [v]) (by simp [v]; omega)
        exact ⟨t + 1, Nat.succ_pos t, rowSum_pow_succ_lt_one_of_pos' hQ huv ht⟩
  intro u
  by_cases hu0 : u.2.1.val = 0
  · by_cases h2M : 2 < clockStates (n * m) c
    · have hex_xy : ∃ xy : Fin n × Fin m, 0 < (p xy).toReal := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ xy : Fin n × Fin m, (p xy).toReal = 0 :=
          Finset.sum_eq_zero fun xy _ ↦ le_antisymm (hnone xy) ENNReal.toReal_nonneg
        linarith [PMF.sum_toReal_eq_one p]
      obtain ⟨xy, hxy⟩ := hex_xy
      let cnt1 : Fin (2 * clockStates (n * m) c) := ⟨1, by omega⟩
      let v : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
          (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
            Fin (2 * clockStates (n * m) c)) :=
        (xy, ⟨1, by omega⟩, (cnt1, cnt1, cnt1))
      have huv : 0 < Q u v := by
        dsimp [Q, v]
        rw [miEpochStayKernel_apply]
        simp only [hu0, ↓reduceIte]
        have hne12 : (⟨1, by omega⟩ : Fin (clockStates (n * m) c)) ≠ ⟨2, h2M⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
        exact mul_pos (mul_pos hxy (by norm_num)) one_pos
      obtain ⟨t, _, ht⟩ := hpos_clk (clockStates (n * m) c) v (by simp [v]) (by simp [v])
      exact ⟨t + 1, Nat.succ_pos t, rowSum_pow_succ_lt_one_of_pos' hQ huv ht⟩
    · refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one]
      have hsum := miEpochStayKernel_row_add_exit hn hm hc p u
      let cnt1 : Fin (2 * clockStates (n * m) c) := ⟨1, by omega⟩
      have hex : ∑ k, miEpochExitKernel hn hm hc p k u = (1 / 2 : ℝ) := by
        have hterm : ∀ k, miEpochExitKernel hn hm hc p k u =
            (1 / 2 : ℝ) * (if k = (cnt1, cnt1, cnt1) then 1 else 0) := fun k ↦ by
          rw [miEpochExitKernel_apply]; simp [hu0, h2M, cnt1]
        simp_rw [hterm]
        simp
      linarith
  · exact hpos_clk (clockStates (n * m) c) u (Nat.one_le_iff_ne_zero.mpr hu0) (Nat.sub_le _ _)

/-- Unnormalized epoch expected visit count vector `μ_MI = e_{u₀} ᵥ* (1 - Q_MI)⁻¹`. -/
def miEpochMu {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) : ℝ :=
  ((1 - miEpochStayKernel hn hm hc p)⁻¹) (miInitEpochU hn hm hc) u

lemma miEpochMu_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    miEpochMu hn hm hc p u =
      ((1 - miEpochStayKernel hn hm hc p)⁻¹) (miInitEpochU hn hm hc) u := by
  rfl

lemma miEpochMu_nonneg {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    0 ≤ miEpochMu hn hm hc p u :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (miEpochStayKernel_nonneg hn hm hc p)
    (perronRoot_miEpochStayKernel_lt_one hn hm hc p) (miInitEpochU hn hm hc) u

lemma miEpochMu_hasSum_pow {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    HasSum (fun t : ℕ ↦ ((miEpochStayKernel hn hm hc p) ^ t) (miInitEpochU hn hm hc) u)
      (miEpochMu hn hm hc p u) := by
  have h := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_miEpochStayKernel_lt_one hn hm hc p)
  exact Pi.hasSum.mp (Pi.hasSum.mp h (miInitEpochU hn hm hc)) u

lemma miEpochMu_eq_single_add_vecMul {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m)) :
    miEpochMu hn hm hc p =
      Pi.single (miInitEpochU hn hm hc) (1 : ℝ) +
        miEpochMu hn hm hc p ᵥ* miEpochStayKernel hn hm hc p := by
  have hunit := Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_miEpochStayKernel_lt_one hn hm hc p)
  have hdet : IsUnit (1 - miEpochStayKernel hn hm hc p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 - miEpochStayKernel hn hm hc p)⁻¹ * (1 - miEpochStayKernel hn hm hc p) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  ext u
  have hrow := congrFun (congrFun hmul (miInitEpochU hn hm hc)) u
  rw [Matrix.mul_apply, Matrix.one_apply] at hrow
  have hsub : ∀ j, (1 - miEpochStayKernel hn hm hc p) j u =
      (if j = u then (1 : ℝ) else 0) - miEpochStayKernel hn hm hc p j u := fun j ↦ by
    simp [Matrix.sub_apply, Matrix.one_apply]
  simp_rw [hsub, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero] at hrow
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
  rw [Pi.add_apply, Pi.single_apply, miEpochMu_def, Matrix.vecMul, dotProduct]
  simp_rw [miEpochMu_def]
  by_cases h : miInitEpochU hn hm hc = u
  · subst h; simp only [↓reduceIte] at hrow ⊢; linarith
  · simp only [h, Ne.symm h, ↓reduceIte] at hrow ⊢; linarith

lemma miEpochMu_u0_eq_one {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m)) :
    miEpochMu hn hm hc p (miInitEpochU hn hm hc) = 1 := by
  have h := congrFun (miEpochMu_eq_single_add_vecMul hn hm hc p) (miInitEpochU hn hm hc)
  simp only [Pi.add_apply, Pi.single_eq_same, Matrix.vecMul, dotProduct,
    miEpochStayKernel_apply_u0_col, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

lemma sum_miEpochMu_ge_one {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m)) :
    1 ≤ ∑ u, miEpochMu hn hm hc p u := by
  calc (1 : ℝ) = miEpochMu hn hm hc p (miInitEpochU hn hm hc) :=
        (miEpochMu_u0_eq_one hn hm hc p).symm
    _ ≤ ∑ u, miEpochMu hn hm hc p u :=
        Finset.single_le_sum (fun u _ ↦ miEpochMu_nonneg hn hm hc p u) (Finset.mem_univ _)

lemma sum_miEpochMu_mul_sum_exit_eq_one {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) (p : PMF (Fin n × Fin m)) :
    ∑ u, miEpochMu hn hm hc p u * ∑ k, miEpochExitKernel hn hm hc p k u = 1 := by
  have hpoint : ∀ u, miEpochMu hn hm hc p u =
      (if u = miInitEpochU hn hm hc then (1 : ℝ) else 0) +
        (miEpochMu hn hm hc p ᵥ* miEpochStayKernel hn hm hc p) u := fun u ↦ by
    rw [congrFun (miEpochMu_eq_single_add_vecMul hn hm hc p) u, Pi.add_apply, Pi.single_apply]
  have hbal : ∑ u, miEpochMu hn hm hc p u =
      1 + ∑ w, miEpochMu hn hm hc p w * ∑ u, miEpochStayKernel hn hm hc p w u := by
    calc ∑ u, miEpochMu hn hm hc p u
        = ∑ u, ((if u = miInitEpochU hn hm hc then (1 : ℝ) else 0) +
            (miEpochMu hn hm hc p ᵥ* miEpochStayKernel hn hm hc p) u) :=
          Finset.sum_congr rfl fun u _ ↦ hpoint u
      _ = 1 + ∑ w, miEpochMu hn hm hc p w * ∑ u, miEpochStayKernel hn hm hc p w u := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          congr 1
          simp only [Matrix.vecMul, dotProduct]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
  have hsplit : ∑ w, miEpochMu hn hm hc p w * ∑ u, miEpochStayKernel hn hm hc p w u =
      (∑ w, miEpochMu hn hm hc p w) -
        ∑ w, miEpochMu hn hm hc p w * ∑ k, miEpochExitKernel hn hm hc p k w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hr := miEpochStayKernel_row_add_exit hn hm hc p w
    have hsub : ∑ u, miEpochStayKernel hn hm hc p w u =
        1 - ∑ k, miEpochExitKernel hn hm hc p k w := by linarith
    rw [hsub, mul_sub, mul_one]
  linarith

end IntraEpochVisitMeasure

end Papers.arxiv_2406_06312

end
