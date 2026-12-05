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

public import Papers.arxiv_2406_06312.ClockCoupling
public import Papers.arxiv_2406_06312.EntropyMachineConvergence
public import Papers.arxiv_2406_06312.SamaniegoMixing

/-!
# Coalescent Markovian Coupling for the Full `entEstMachine` Chain (`lem:sample_comp`)

Constructs an explicit coalescent Markovian coupling `entFullCoupling` of the full
`entTotalStates n c β δ`-state transition matrix `(entEstMachine hn hc hβ hδ).transMatrix p`
(`alg:ent_est`), using `clkTransMatrix` (`ClockCoupling`) and `samaniegoCoupling`
(`SamaniegoMixing`) for the mixing-time analysis in `EntropyFullMixing`.

## Main declarations

- **Block representation & epoch bias coupling**: `entBlockTrans`,
  `entBlockTrans_isStochasticMatrix`, `entBlockTrans_eq`, `entBlockTrans_clk_marginal`,
  `entEpochBiasCoupling`, `entEpochBiasCoupling_isMarkovCoupling`,
  `entEpochBiasCoupling_isCoalescentCoupling`, `entEpochBiasCoupling_samaniegoGapPotential_drift`.
- **Full-machine coupling**: `entStepStayCond`, `entStepAdvCond`, `entBlockCoupling`,
  `entBlockCoupling_isMarkovCoupling`, `entBlockCoupling_isCoalescentCoupling`, `entFullCoupling`,
  `entFullCoupling_isMarkovCoupling`, `entFullCoupling_isCoalescentCoupling`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 3.2 (`\label{alg:ent_est}`, L288–360) and Section 3.4 (`\label{thm:couple}`, L594–664).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

private lemma pmfSumToRealEqOne {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top q a), h, ENNReal.toReal_one]

/-! ### 1. Block Transition Representation and Epoch-Bias Coupling -/

section BlockAndBiasCoupling

/-- Block representation of `(entEstMachine hn hc hβ hδ).transMatrix p` on `V = U × Fin S_b`. -/
def entBlockTrans {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (p : PMF (Fin n)) :
    Matrix ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ))
      ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) ℝ :=
  Matrix.of fun z w ↦
    ((entEstMachine hn hc hβ hδ).transMatrix p)
      (entProdEquiv n c β δ z) (entProdEquiv n c β δ w)

lemma entBlockTrans_apply {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (z w : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) :
    entBlockTrans hn hc hβ hδ p z w =
      ((entEstMachine hn hc hβ hδ).transMatrix p)
        (entProdEquiv n c β δ z) (entProdEquiv n c β δ w) := by
  rfl

lemma entBlockTrans_isStochasticMatrix {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    IsStochasticMatrix (entBlockTrans hn hc hβ hδ p) := by
  have hP := (entEstMachine hn hc hβ hδ).transMatrix_isStochasticMatrix p
  rw [isStochasticMatrix_iff]
  refine ⟨fun z w ↦ hP.nonneg _ _, fun z ↦ ?_⟩
  simp_rw [entBlockTrans_apply]
  rw [(entProdEquiv n c β δ).sum_comp]
  exact hP.row_sum _

lemma entBlockTrans_eq {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (p : PMF (Fin n))
    (u u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb sb' : Fin (entBiasStates (clockStates n c) β δ)) :
    entBlockTrans hn hc hβ hδ p (u, sb) (u', sb') =
      entEpochStayKernel hn hc p u u' * (if sb = sb' then 1 else 0) +
        if u' = entInitEpochU hn hc then
          ∑ k : Fin (2 * clockStates n c),
            entEpochExitKernel hn hc p k u *
              entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb sb'
        else 0 :=
  entTransMatrix_prodEquiv_eq hn hc hβ hδ p u u' sb sb'

lemma entEpochBiasKernel_isStochasticMatrix {M S_b : ℕ} (hM : 2 ≤ M) (hSb : 2 ≤ S_b)
    (k : Fin (2 * M)) : IsStochasticMatrix (entEpochBiasKernel M S_b k) := by
  rw [entEpochBiasKernel_def]
  split_ifs
  · exact isStochasticMatrix_one
  · have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have h0 : 0 ≤ 1 - (k.val : ℝ) / (2 * (M : ℝ)) := by
      rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast k.isLt.le
    have h1 : 1 - (k.val : ℝ) / (2 * (M : ℝ)) ≤ 1 := by
      rw [sub_le_self_iff]; positivity
    exact samaniegoMatrix_isStochasticMatrix hSb h0 h1

theorem entBlockTrans_clk_marginal {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ)) (c' : Fin (clockStates n c)) :
    ∑ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        ∑ sb' : Fin (entBiasStates (clockStates n c) β δ),
          (if u'.2.1 = c' then entBlockTrans hn hc hβ hδ p (u, sb) (u', sb') else 0) =
      clkTransMatrix (clockStates n c) u.2.1 c' := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  have hterm : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
      (∑ sb' : Fin (entBiasStates (clockStates n c) β δ),
        if u'.2.1 = c' then entBlockTrans hn hc hβ hδ p (u, sb) (u', sb') else 0) =
      if u'.2.1 = c' then
        entEpochStayKernel hn hc p u u' +
          (if u' = entInitEpochU hn hc then
            ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u else 0)
      else 0 := fun u' ↦ by
    by_cases huc : u'.2.1 = c'
    · simp only [huc, ↓reduceIte, entBlockTrans_eq, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_eq_single sb (fun sb' hne ↦ by simp [hne.symm])]
        simp
      · by_cases hu0 : u' = entInitEpochU hn hc
        · simp only [hu0, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, (entEpochBiasKernel_isStochasticMatrix hM2 hSb2 k).row_sum sb,
            mul_one]
        · simp [hu0]
    · simp [huc]
  simp_rw [hterm]
  have hsplit : (∑ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
      if u'.2.1 = c' then
        entEpochStayKernel hn hc p u u' +
          (if u' = entInitEpochU hn hc then
            ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u else 0)
      else 0) =
      (∑ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        if u'.2.1 = c' then entEpochStayKernel hn hc p u u' else 0) +
      (if c'.val = 0 then
        ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u else 0) := by
    have hrew : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        (if u'.2.1 = c' then
          entEpochStayKernel hn hc p u u' +
            (if u' = entInitEpochU hn hc then
              ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u else 0)
        else 0) =
        (if u'.2.1 = c' then entEpochStayKernel hn hc p u u' else 0) +
          if u' = entInitEpochU hn hc ∧ u'.2.1 = c' then
            ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u else 0 := fun u' ↦ by
      by_cases h1 : u'.2.1 = c'
      · by_cases h2 : u' = entInitEpochU hn hc
        · subst h2; simp [h1]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hrew, Finset.sum_add_distrib]
    congr 1
    by_cases hc0 : c'.val = 0
    · simp only [hc0, ↓reduceIte]
      rw [Fintype.sum_eq_single (entInitEpochU hn hc)]
      · have h0' : (entInitEpochU hn hc).2.1 = c' := Fin.ext (by simp [entInitEpochU_def, hc0])
        simp [h0']
      · intro u' hu'
        simp [hu']
    · simp only [hc0, ↓reduceIte]
      refine Finset.sum_eq_zero fun u' _ ↦ ?_
      by_cases h1 : u' = entInitEpochU hn hc
      · subst h1
        have hne : (entInitEpochU hn hc).2.1 ≠ c' := fun h ↦
          hc0 (by rw [← h, entInitEpochU_def])
        simp [hne]
      · simp [h1]
  rw [hsplit, clkTransMatrix_apply]
  by_cases hu0 : u.2.1.val = 0
  · simp only [hu0, ↓reduceIte]
    have h1 : (∑ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        if u'.2.1 = c' then entEpochStayKernel hn hc p u u' else 0) =
        (if c'.val = 1 then (1 / 2 : ℝ) else 0) +
          if 2 < clockStates n c then if c'.val = 2 then (1 / 2 : ℝ) else 0 else 0 := by
      have hterm1 : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
          (if u'.2.1 = c' then entEpochStayKernel hn hc p u u' else 0) =
          if u'.2.2 = ⟨1, by omega⟩ then
            (p u'.1).toReal * ((1 / 2 : ℝ) *
              ((if c'.val = 1 ∧ u'.2.1 = ⟨1, by omega⟩ then 1 else 0) +
                if h : 2 < clockStates n c then
                  if c'.val = 2 ∧ u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0 := fun u' ↦ by
        rw [entEpochStayKernel_apply]
        simp only [hu0, ↓reduceIte]
        by_cases hk : u'.2.2 = ⟨1, by omega⟩
        · by_cases huc : u'.2.1 = c'
          · simp only [huc, hk, ↓reduceIte]
            have h1eq : (c'.val = 1) ↔ c' = ⟨1, by omega⟩ :=
              ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
            by_cases h2M : 2 < clockStates n c
            · have h2eq : (c'.val = 2) ↔ c' = ⟨2, h2M⟩ :=
                ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
              simp only [h2M, ↓reduceDIte, h1eq, h2eq, and_self]
              ring
            · simp only [h2M, ↓reduceDIte, h1eq, and_self]
              ring
          · have hf1 : ¬ (c'.val = 1 ∧ u'.2.1 = ⟨1, by omega⟩) := fun h ↦
              huc (h.2.trans (Fin.ext h.1.symm))
            have hf2 : ∀ h : 2 < clockStates n c, ¬ (c'.val = 2 ∧ u'.2.1 = ⟨2, h⟩) := fun _ h ↦
              huc (h.2.trans (Fin.ext h.1.symm))
            simp only [huc, hk, ↓reduceIte, hf1]
            by_cases h2M : 2 < clockStates n c
            · simp [h2M, hf2 h2M]
            · simp [h2M]
        · simp [hk]
      simp_rw [hterm1]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hinner_x : ∀ x : Fin n,
          (∑ c'' : Fin (clockStates n c), ∑ k : Fin (2 * clockStates n c),
            if k = ⟨1, by omega⟩ then
              (p x).toReal * ((1 / 2 : ℝ) *
                ((if c'.val = 1 ∧ c'' = ⟨1, by omega⟩ then (1 : ℝ) else 0) +
                  if h : 2 < clockStates n c then
                    if c'.val = 2 ∧ c'' = ⟨2, h⟩ then 1 else 0 else 0)) else 0) =
          (p x).toReal * ((if c'.val = 1 then (1 / 2 : ℝ) else 0) +
            if 2 < clockStates n c then if c'.val = 2 then (1 / 2 : ℝ) else 0 else 0) :=
        fun x ↦ by
          simp_rw [Fintype.sum_ite_eq']
          have hs1 : (∑ c'' : Fin (clockStates n c), (p x).toReal * ((1 / 2 : ℝ) *
              if c'.val = 1 ∧ c'' = ⟨1, by omega⟩ then (1 : ℝ) else 0)) =
              (p x).toReal * (if c'.val = 1 then (1 / 2 : ℝ) else 0) := by
            by_cases hc1 : c'.val = 1
            · rw [Fintype.sum_eq_single (⟨1, by omega⟩ : Fin (clockStates n c))
                (fun c'' hc'' ↦ by simp [hc''])]
              simp [hc1]
            · simp [hc1]
          have hs2 : (∑ c'' : Fin (clockStates n c), (p x).toReal * ((1 / 2 : ℝ) *
              if h : 2 < clockStates n c then
                if c'.val = 2 ∧ c'' = ⟨2, h⟩ then (1 : ℝ) else 0 else 0)) =
              (p x).toReal * (if 2 < clockStates n c then
                if c'.val = 2 then (1 / 2 : ℝ) else 0 else 0) := by
            by_cases h2M : 2 < clockStates n c
            · simp only [h2M, ↓reduceDIte, ↓reduceIte]
              by_cases hc2 : c'.val = 2
              · rw [Fintype.sum_eq_single (⟨2, h2M⟩ : Fin (clockStates n c))
                  (fun c'' hc'' ↦ by simp [hc''])]
                simp [hc2]
              · simp [hc2]
            · simp [h2M]
          have hadd_term : ∀ c'' : Fin (clockStates n c),
              (p x).toReal * ((1 / 2 : ℝ) *
                ((if c'.val = 1 ∧ c'' = ⟨1, by omega⟩ then (1 : ℝ) else 0) +
                  if h : 2 < clockStates n c then
                    if c'.val = 2 ∧ c'' = ⟨2, h⟩ then (1 : ℝ) else 0 else 0)) =
              (p x).toReal * ((1 / 2 : ℝ) *
                if c'.val = 1 ∧ c'' = ⟨1, by omega⟩ then (1 : ℝ) else 0) +
              (p x).toReal * ((1 / 2 : ℝ) *
                if h : 2 < clockStates n c then
                  if c'.val = 2 ∧ c'' = ⟨2, h⟩ then (1 : ℝ) else 0 else 0) := fun _ ↦ by ring
          simp_rw [hadd_term]
          rw [Finset.sum_add_distrib, hs1, hs2, ← mul_add]
      simp_rw [hinner_x, ← Finset.sum_mul, pmfSumToRealEqOne p, one_mul]
    have h2 : (if c'.val = 0 then
          ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u else 0) =
        if 2 < clockStates n c then 0 else if c'.val = 0 then (1 / 2 : ℝ) else 0 := by
      have hsumk : (∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u) =
          if 2 < clockStates n c then 0 else 1 / 2 := by
        have ht : ∀ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u =
            if 2 < clockStates n c then 0 else (1 / 2 : ℝ) * (if k = ⟨1, by omega⟩ then 1 else 0) :=
          fun k ↦ by rw [entEpochExitKernel_apply]; simp [hu0]
        simp_rw [ht]
        split_ifs <;> simp
      rw [hsumk]
      split_ifs <;> rfl
    rw [h1, h2]
    by_cases h2M : 2 < clockStates n c <;> simp [h2M]
  · simp only [hu0, ↓reduceIte]
    have h1 : (∑ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        if u'.2.1 = c' then entEpochStayKernel hn hc p u u' else 0) =
        clkStayKernel (clockStates n c) u.2.1 c' := by
      have hterm1 : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
          (if u'.2.1 = c' then entEpochStayKernel hn hc p u u' else 0) =
          (if u'.1 = u.1 ∧ u'.2.1 = c' then
            (entNextCntPMF hM2 p u.1 u.2.2 u'.2.2).toReal *
              clkStayKernel (clockStates n c) u.2.1 c' else 0) := fun u' ↦ by
        rw [entEpochStayKernel_apply]
        simp only [hu0, ↓reduceIte]
        by_cases hx : u'.1 = u.1 <;> by_cases hc' : u'.2.1 = c' <;> simp [hx, hc']
      simp_rw [hterm1]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Fintype.sum_eq_single u.1 (fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hx])]
      rw [Fintype.sum_eq_single c' (fun c'' hc'' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hc''])]
      calc (∑ x : Fin (2 * clockStates n c),
            if u.1 = u.1 ∧ c' = c' then
              (entNextCntPMF hM2 p u.1 u.2.2 x).toReal *
                clkStayKernel (clockStates n c) u.2.1 c'
            else 0)
          = ∑ x : Fin (2 * clockStates n c),
              (entNextCntPMF hM2 p u.1 u.2.2 x).toReal *
                clkStayKernel (clockStates n c) u.2.1 c' :=
            Finset.sum_congr rfl fun _ _ ↦ ite_eq_left ⟨rfl, rfl⟩
        _ = (∑ x : Fin (2 * clockStates n c),
              (entNextCntPMF hM2 p u.1 u.2.2 x).toReal) *
              clkStayKernel (clockStates n c) u.2.1 c' := (Finset.sum_mul _ _ _).symm
        _ = clkStayKernel (clockStates n c) u.2.1 c' := by rw [pmfSumToRealEqOne, one_mul]
    have h2 : (if c'.val = 0 then
          ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u else 0) =
        if c'.val = 0 then clkExitVec (clockStates n c) u.2.1 else 0 := by
      have hsumk : (∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u) =
          clkExitVec (clockStates n c) u.2.1 := by
        have ht : ∀ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u =
            clkExitVec (clockStates n c) u.2.1 * (entNextCntPMF hM2 p u.1 u.2.2 k).toReal :=
          fun k ↦ by rw [entEpochExitKernel_apply]; simp [hu0]
        simp_rw [ht, ← Finset.mul_sum]
        rw [pmfSumToRealEqOne, mul_one]
      rw [hsumk]
    rw [h1, h2, clkStayKernel_apply, clkExitVec_def]
    simp only [hu0, ↓reduceIte]
    by_cases hnext : u.2.1.val + 1 < clockStates n c
    · have hne : ¬ (u.2.1.val + 1 = clockStates n c) := by omega
      simp [hnext, hne]
    · have heq : u.2.1.val + 1 = clockStates n c := by have := u.2.1.isLt; omega
      simp [heq]

/-- Epoch-exit coupling matrix for the Samaniego bias register on `Fin S_b × Fin S_b`:
identity on `Fin S_b × Fin S_b` when saturated (`k = 0`), and `samaniegoCoupling` otherwise. -/
def entEpochBiasCoupling (M S_b : ℕ) (k : Fin (2 * M)) :
    Matrix (Fin S_b × Fin S_b) (Fin S_b × Fin S_b) ℝ :=
  if k.val = 0 then (1 : Matrix (Fin S_b × Fin S_b) (Fin S_b × Fin S_b) ℝ)
  else samaniegoCoupling S_b (1 - (k.val : ℝ) / (2 * (M : ℝ)))

lemma entEpochBiasCoupling_def (M S_b : ℕ) (k : Fin (2 * M)) :
    entEpochBiasCoupling M S_b k =
      if k.val = 0 then (1 : Matrix (Fin S_b × Fin S_b) (Fin S_b × Fin S_b) ℝ)
      else samaniegoCoupling S_b (1 - (k.val : ℝ) / (2 * (M : ℝ))) := by
  rfl

lemma entEpochBiasCoupling_isMarkovCoupling {M S_b : ℕ} (hM : 2 ≤ M) (hSb : 2 ≤ S_b)
    (k : Fin (2 * M)) :
    IsMarkovCoupling (entEpochBiasKernel M S_b k) (entEpochBiasCoupling M S_b k) := by
  rw [entEpochBiasKernel_def, entEpochBiasCoupling_def]
  split_ifs with hk0
  · rw [isMarkovCoupling_iff]
    refine ⟨isStochasticMatrix_one, fun x y x' ↦ ?_, fun x y y' ↦ ?_⟩
    · simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases hx : x = x'
      · subst hx; simp
      · simp [hx]
    · simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases hy : y = y'
      · subst hy; simp
      · simp [hy]
  · have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have h0 : 0 ≤ 1 - (k.val : ℝ) / (2 * (M : ℝ)) := by
      rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast k.isLt.le
    have h1 : 1 - (k.val : ℝ) / (2 * (M : ℝ)) ≤ 1 := by
      rw [sub_le_self_iff]; positivity
    exact samaniegoCoupling_isMarkovCoupling hSb h0 h1

lemma entEpochBiasCoupling_isCoalescentCoupling (M S_b : ℕ) (k : Fin (2 * M)) :
    IsCoalescentCoupling (entEpochBiasCoupling M S_b k) := by
  rw [isCoalescentCoupling_iff, entEpochBiasCoupling_def]
  intro x x' y' hne
  split_ifs
  · simp only [Matrix.one_apply, Prod.mk.injEq]
    have hneq : ¬ (x = x' ∧ x = y') := fun h ↦ hne (h.1.symm.trans h.2)
    simp [hneq]
  · exact (isCoalescentCoupling_iff _).mp
      (samaniegoCoupling_isCoalescentCoupling S_b _) x x' y' hne

lemma entEpochBiasCoupling_samaniegoGapPotential_drift {M S_b : ℕ} (hSb : 2 ≤ S_b)
    (k : Fin (2 * M)) (z : Fin S_b × Fin S_b) :
    ∑ w : Fin S_b × Fin S_b,
        entEpochBiasCoupling M S_b k z w * samaniegoGapPotential S_b w =
      samaniegoGapPotential S_b z - (if k.val = 0 ∨ z.1 = z.2 then 0 else 1) := by
  rw [entEpochBiasCoupling_def]
  by_cases hk0 : k.val = 0
  · simp [hk0, Matrix.one_apply]
  · simp only [hk0, ↓reduceIte, false_or]
    exact samaniegoCoupling_samaniegoGapPotential_drift hSb _ z

end BlockAndBiasCoupling

/-! ### 2. Full-Chain Coupling `entBlockCoupling` and `entFullCoupling` -/

section FullChainCoupling

/-- One-step stay distribution of `(u, sb)` given non-advancing clock (`1 ≤ u.2.1.val`). -/
def entStepStayCond {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ))
    (z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) : ℝ :=
  if z'.1.1 = u.1 ∧ z'.1.2.1 = u.2.1 ∧ z'.2 = sb then
    (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 z'.1.2.2).toReal
  else 0

lemma entStepStayCond_apply {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ))
    (z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) :
    entStepStayCond (β := β) (δ := δ) hn hc p u sb z' =
      if z'.1.1 = u.1 ∧ z'.1.2.1 = u.2.1 ∧ z'.2 = sb then
        (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 z'.1.2.2).toReal
      else 0 := by
  rfl

/-- One-step clock-advance distribution of `(u, sb)` given advancing clock (`1 ≤ u.2.1.val`). -/
def entStepAdvCond {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ))
    (z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) : ℝ :=
  if hnext : u.2.1.val + 1 < clockStates n c then
    if z'.1.1 = u.1 ∧ z'.1.2.1 = ⟨u.2.1.val + 1, hnext⟩ ∧ z'.2 = sb then
      (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 z'.1.2.2).toReal
    else 0
  else
    if z'.1 = entInitEpochU hn hc then
      ∑ k : Fin (2 * clockStates n c),
        (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 k).toReal *
          entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb z'.2
    else 0

lemma entStepAdvCond_apply {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ))
    (z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) :
    entStepAdvCond hn hc p u sb z' =
      if hnext : u.2.1.val + 1 < clockStates n c then
        if z'.1.1 = u.1 ∧ z'.1.2.1 = ⟨u.2.1.val + 1, hnext⟩ ∧ z'.2 = sb then
          (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 z'.1.2.2).toReal
        else 0
      else
        if z'.1 = entInitEpochU hn hc then
          ∑ k : Fin (2 * clockStates n c),
            (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 k).toReal *
              entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ)
                k sb z'.2
        else 0 := by
  rfl

lemma entStepStayCond_nonneg {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ))
    (z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) :
    0 ≤ entStepStayCond (β := β) (δ := δ) hn hc p u sb z' := by
  rw [entStepStayCond]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma entStepAdvCond_nonneg {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ))
    (z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) :
    0 ≤ entStepAdvCond hn hc p u sb z' := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  rw [entStepAdvCond]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl
  · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg
      ((entEpochBiasKernel_isStochasticMatrix hM2 hSb2 k).nonneg sb z'.2)
  · exact le_rfl

lemma sum_entStepStayCond {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ)) :
    ∑ z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
        Fin (entBiasStates (clockStates n c) β δ),
      entStepStayCond (β := β) (δ := δ) hn hc p u sb z' = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, entStepStayCond]
  rw [Fintype.sum_eq_single u.1 (fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])]
  rw [Fintype.sum_eq_single u.2.1 (fun c' hc' ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [hc'])]
  exact (Finset.sum_congr rfl fun k _ ↦ by
    rw [Fintype.sum_eq_single sb (fun sb' hsb ↦ by simp [hsb])]
    exact ite_eq_left ⟨rfl, rfl, rfl⟩).trans
      (pmfSumToRealEqOne (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2))

lemma sum_entStepAdvCond {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ)) :
    ∑ z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
        Fin (entBiasStates (clockStates n c) β δ),
      entStepAdvCond hn hc p u sb z' = 1 := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  rw [Fintype.sum_prod_type]
  simp_rw [entStepAdvCond]
  by_cases hnext : u.2.1.val + 1 < clockStates n c
  · simp only [hnext, ↓reduceDIte]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single u.1 (fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])]
    rw [Fintype.sum_eq_single ⟨u.2.1.val + 1, hnext⟩ (fun c' hc' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hc'])]
    exact (Finset.sum_congr rfl fun k _ ↦ by
      rw [Fintype.sum_eq_single sb (fun sb' hsb ↦ by simp [hsb])]
      exact ite_eq_left ⟨rfl, rfl, rfl⟩).trans
        (pmfSumToRealEqOne (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2))
  · simp only [hnext, ↓reduceDIte]
    rw [Fintype.sum_eq_single (entInitEpochU hn hc) (fun u' hu' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hu'])]
    simp only [↓reduceIte]
    rw [Finset.sum_comm]
    have hrow : ∀ k : Fin (2 * clockStates n c),
        (∑ sb' : Fin (entBiasStates (clockStates n c) β δ),
          (entNextCntPMF hM2 p u.1 u.2.2 k).toReal *
            entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb sb') =
        (entNextCntPMF hM2 p u.1 u.2.2 k).toReal := fun k ↦ by
      rw [← Finset.mul_sum, (entEpochBiasKernel_isStochasticMatrix hM2 hSb2 k).row_sum sb, mul_one]
    simp_rw [hrow]
    exact pmfSumToRealEqOne _

lemma entStepCond_mix_eq {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    {u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)} (hu0 : 1 ≤ u.2.1.val)
    (sb : Fin (entBiasStates (clockStates n c) β δ))
    (z' : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) :
    (2 : ℝ) ^ (-(u.2.1.val : ℤ)) * entStepAdvCond hn hc p u sb z' +
        (1 - (2 : ℝ) ^ (-(u.2.1.val : ℤ))) * entStepStayCond (β := β) (δ := δ) hn hc p u sb z' =
      entBlockTrans hn hc hβ hδ p (u, sb) z' := by
  have hu0' : u.2.1.val ≠ 0 := by omega
  rcases z' with ⟨u', sb'⟩
  rw [entBlockTrans_eq, entEpochStayKernel_apply, entStepAdvCond, entStepStayCond]
  simp only [hu0', ↓reduceIte, clkStayKernel_apply]
  by_cases hnext : u.2.1.val + 1 < clockStates n c
  · rw [dite_eq_left hnext, dite_eq_left hnext]
    by_cases hu'0 : u' = entInitEpochU hn hc
    · have hclk0' : u'.2.1.val = 0 := by rw [hu'0, entInitEpochU_def]
      have hne_u : u'.2.1 ≠ u.2.1 := fun h ↦ hu0' (by rw [← hclk0', h])
      have hne_n : u'.2.1 ≠ ⟨u.2.1.val + 1, hnext⟩ := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [hclk0'] at hv
      rw [ite_eq_left hu'0]
      simp only [hne_u, hne_n, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero]
      rw [zero_add]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      rw [entEpochExitKernel_apply, clkExitVec_def]
      have hne_M : u.2.1.val + 1 ≠ clockStates n c := by omega
      simp [hu0', hne_M]
    · rw [ite_eq_right hu'0, add_zero]
      by_cases h1 : u'.1 = u.1
      · by_cases h2 : sb' = sb
        · subst h2
          rw [ite_eq_left h1, ite_eq_left (rfl : sb' = sb')]
          by_cases h3 : u'.2.1 = u.2.1 <;> by_cases h4 : u'.2.1 = ⟨u.2.1.val + 1, hnext⟩
          · exfalso; rw [h3] at h4; exact absurd (congrArg Fin.val h4) (by simp)
          · rw [ite_eq_right (fun h ↦ h4 h.2.1), ite_eq_left ⟨h1, h3, rfl⟩,
              ite_eq_left h3, ite_eq_right h4]
            ring
          · rw [ite_eq_left ⟨h1, h4, rfl⟩, ite_eq_right (fun h ↦ h3 h.2.1),
              ite_eq_right h3, ite_eq_left h4]
            ring
          · rw [ite_eq_right (fun h ↦ h4 h.2.1), ite_eq_right (fun h ↦ h3 h.2.1),
              ite_eq_right h3, ite_eq_right h4]
            simp
        · have h2' : sb ≠ sb' := Ne.symm h2
          simp [h2, h2']
      · simp [h1]
  · have hM_eq : u.2.1.val + 1 = clockStates n c := by have := u.2.1.isLt; omega
    rw [dite_eq_right hnext, dite_eq_right hnext]
    by_cases hu' : u' = entInitEpochU hn hc
    · have hclk0' : u'.2.1.val = 0 := by rw [hu', entInitEpochU_def]
      have hne_c : u'.2.1 ≠ u.2.1 := fun h ↦ hu0' (by rw [← hclk0', h])
      rw [ite_eq_left hu', ite_eq_left hu']
      simp only [hne_c, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero]
      rw [zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [entEpochExitKernel_apply, clkExitVec_def]
      simp only [hu0', ↓reduceIte, hM_eq]
      ring
    · rw [ite_eq_right hu', ite_eq_right hu', add_zero, mul_zero, zero_add]
      by_cases h1 : u'.1 = u.1
      · by_cases h2 : sb' = sb
        · subst h2
          rw [ite_eq_left h1, ite_eq_left (rfl : sb' = sb')]
          by_cases h3 : u'.2.1 = u.2.1
          · rw [ite_eq_left ⟨h1, h3, rfl⟩, ite_eq_left h3]; ring
          · rw [ite_eq_right (fun h ↦ h3 h.2.1), ite_eq_right h3]; simp
        · have h2' : sb ≠ sb' := Ne.symm h2
          simp [h2, h2']
      · simp [h1]

lemma entEpochStayKernel_eq_of_clk_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) {u₁ u₂ : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)}
    (h1 : u₁.2.1.val = 0) (h2 : u₂.2.1.val = 0) (u' : _) :
    entEpochStayKernel hn hc p u₁ u' = entEpochStayKernel hn hc p u₂ u' := by
  rw [entEpochStayKernel_apply, entEpochStayKernel_apply]
  simp only [h1, h2, ↓reduceIte]

lemma entEpochExitKernel_eq_of_clk_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) {u₁ u₂ : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)}
    (h1 : u₁.2.1.val = 0) (h2 : u₂.2.1.val = 0) (k : Fin (2 * clockStates n c)) :
    entEpochExitKernel hn hc p k u₁ = entEpochExitKernel hn hc p k u₂ := by
  rw [entEpochExitKernel_apply, entEpochExitKernel_apply]
  simp only [h1, h2, ↓reduceIte]

/-- Coalescent Markovian coupling of `entBlockTrans hn hc hβ hδ p` on `V × V` (`V = U × Fin S_b`):
1. Diagonal `(z₁ = z₂)`: stay coupled along `entBlockTrans`.
2. Equal intra-epoch tuple or both at clock `0`: match next intra-epoch tuple `u'₁ = u'₂` and
   couple the bias register via `entEpochBiasCoupling`.
3. Distinct `u₁ ≠ u₂` with equal positive clock `u₁.2.1 = u₂.2.1`: share the clock-advance
   Bernoulli coin while sampling counter and exit bias updates conditionally independently.
4. Distinct clocks `u₁.2.1 ≠ u₂.2.1`: evolve independently until the clocks coalesce. -/
def entBlockCoupling {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (p : PMF (Fin n)) :
    Matrix
      (((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
        Fin (entBiasStates (clockStates n c) β δ)) ×
       ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
        Fin (entBiasStates (clockStates n c) β δ)))
      (((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
        Fin (entBiasStates (clockStates n c) β δ)) ×
       ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
        Fin (entBiasStates (clockStates n c) β δ))) ℝ :=
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  Matrix.of fun z w ↦
    let u₁ := z.1.1; let sb₁ := z.1.2
    let u₂ := z.2.1; let sb₂ := z.2.2
    let u'₁ := w.1.1; let sb'₁ := w.1.2
    let u'₂ := w.2.1; let sb'₂ := w.2.2
    if z.1 = z.2 then
      if w.1 = w.2 then entBlockTrans hn hc hβ hδ p z.1 w.1 else 0
    else if (u₁ = u₂) ∨ (u₁.2.1.val = 0 ∧ u₂.2.1.val = 0) then
      if u'₁ = u'₂ then
        entEpochStayKernel hn hc p u₁ u'₁ *
            (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) +
          if u'₁ = entInitEpochU hn hc then
            ∑ k : Fin (2 * M),
              entEpochExitKernel hn hc p k u₁ *
                entEpochBiasCoupling M S_b k (sb₁, sb₂) (sb'₁, sb'₂)
          else 0
      else 0
    else if u₁.2.1 = u₂.2.1 then
      let pc : ℝ := (2 : ℝ) ^ (-(u₁.2.1.val : ℤ))
      pc * (entStepAdvCond hn hc p u₁ sb₁ w.1 * entStepAdvCond hn hc p u₂ sb₂ w.2) +
        (1 - pc) *
          (entStepStayCond (β := β) (δ := δ) hn hc p u₁ sb₁ w.1 *
            entStepStayCond (β := β) (δ := δ) hn hc p u₂ sb₂ w.2)
    else
      entBlockTrans hn hc hβ hδ p z.1 w.1 * entBlockTrans hn hc hβ hδ p z.2 w.2

lemma entBlockCoupling_apply {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n)) (z w : _) :
    entBlockCoupling hn hc hβ hδ p z w =
      let u₁ := z.1.1; let sb₁ := z.1.2
      let u₂ := z.2.1; let sb₂ := z.2.2
      let u'₁ := w.1.1; let sb'₁ := w.1.2
      let u'₂ := w.2.1; let sb'₂ := w.2.2
      if z.1 = z.2 then
        if w.1 = w.2 then entBlockTrans hn hc hβ hδ p z.1 w.1 else 0
      else if (u₁ = u₂) ∨ (u₁.2.1.val = 0 ∧ u₂.2.1.val = 0) then
        if u'₁ = u'₂ then
          entEpochStayKernel hn hc p u₁ u'₁ *
              (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) +
            if u'₁ = entInitEpochU hn hc then
              ∑ k : Fin (2 * clockStates n c),
                entEpochExitKernel hn hc p k u₁ *
                  entEpochBiasCoupling (clockStates n c)
                    (entBiasStates (clockStates n c) β δ) k (sb₁, sb₂) (sb'₁, sb'₂)
            else 0
        else 0
      else if u₁.2.1 = u₂.2.1 then
        let pc : ℝ := (2 : ℝ) ^ (-(u₁.2.1.val : ℤ))
        pc * (entStepAdvCond hn hc p u₁ sb₁ w.1 * entStepAdvCond hn hc p u₂ sb₂ w.2) +
          (1 - pc) *
            (entStepStayCond (β := β) (δ := δ) hn hc p u₁ sb₁ w.1 *
              entStepStayCond (β := β) (δ := δ) hn hc p u₂ sb₂ w.2)
      else
        entBlockTrans hn hc hβ hδ p z.1 w.1 * entBlockTrans hn hc hβ hδ p z.2 w.2 := by
  rfl

theorem entBlockCoupling_isMarkovCoupling {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    IsMarkovCoupling (entBlockTrans hn hc hβ hδ p) (entBlockCoupling hn hc hβ hδ p) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  have hP := entBlockTrans_isStochasticMatrix hn hc hβ hδ p
  have hB : ∀ k : Fin (2 * clockStates n c),
      IsStochasticMatrix (entEpochBiasCoupling (clockStates n c)
          (entBiasStates (clockStates n c) β δ) k) ∧
        (∀ x y x', ∑ y', entEpochBiasCoupling (clockStates n c)
            (entBiasStates (clockStates n c) β δ) k (x, y) (x', y') =
          entEpochBiasKernel (clockStates n c)
            (entBiasStates (clockStates n c) β δ) k x x') ∧
        (∀ x y y', ∑ x', entEpochBiasCoupling (clockStates n c)
            (entBiasStates (clockStates n c) β δ) k (x, y) (x', y') =
          entEpochBiasKernel (clockStates n c)
            (entBiasStates (clockStates n c) β δ) k y y') :=
    fun k ↦ (isMarkovCoupling_iff _ _).mp (entEpochBiasCoupling_isMarkovCoupling hM2 hSb2 k)
  have hnonneg : ∀ z w, 0 ≤ entBlockCoupling hn hc hβ hδ p z w := by
    rintro ⟨⟨u₁, sb₁⟩, ⟨u₂, sb₂⟩⟩ ⟨⟨u'₁, sb'₁⟩, ⟨u'₂, sb'₂⟩⟩
    rw [entBlockCoupling_apply]
    dsimp only
    by_cases h12 : (u₁, sb₁) = (u₂, sb₂)
    · rw [ite_eq_left h12]
      by_cases hw : (u'₁, sb'₁) = (u'₂, sb'₂)
      · rw [ite_eq_left hw]; exact hP.nonneg _ _
      · rw [ite_eq_right hw]
    · rw [ite_eq_right h12]
      by_cases hc2 : u₁ = u₂ ∨ (u₁.2.1.val = 0 ∧ u₂.2.1.val = 0)
      · rw [ite_eq_left hc2]
        by_cases hu' : u'₁ = u'₂
        · rw [ite_eq_left hu']
          refine add_nonneg (mul_nonneg (entEpochStayKernel_nonneg hn hc p u₁ u'₁)
            (by split_ifs <;> norm_num)) ?_
          by_cases hu0 : u'₁ = entInitEpochU hn hc
          · rw [ite_eq_left hu0]
            exact Finset.sum_nonneg fun k _ ↦
              mul_nonneg (entEpochExitKernel_nonneg hn hc p k u₁) ((hB k).1.nonneg _ _)
          · rw [ite_eq_right hu0]
        · rw [ite_eq_right hu']
      · rw [ite_eq_right hc2]
        by_cases hc3 : u₁.2.1 = u₂.2.1
        · rw [ite_eq_left hc3]
          have hpc0 : 0 ≤ (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) := by positivity
          have hpc1 : (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) ≤ 1 :=
            zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          exact add_nonneg
            (mul_nonneg hpc0 (mul_nonneg (entStepAdvCond_nonneg hn hc hβ hδ p _ _ _)
              (entStepAdvCond_nonneg hn hc hβ hδ p _ _ _)))
            (mul_nonneg (sub_nonneg.mpr hpc1)
              (mul_nonneg (entStepStayCond_nonneg hn hc p _ _ _)
                (entStepStayCond_nonneg hn hc p _ _ _)))
        · rw [ite_eq_right hc3]
          exact mul_nonneg (hP.nonneg _ _) (hP.nonneg _ _)
  have hfst : ∀ x y x', ∑ y', entBlockCoupling hn hc hβ hδ p (x, y) (x', y') =
      entBlockTrans hn hc hβ hδ p x x' := by
    rintro ⟨u₁, sb₁⟩ ⟨u₂, sb₂⟩ ⟨u'₁, sb'₁⟩
    by_cases h12 : (u₁, sb₁) = (u₂, sb₂)
    · have hcond : ∀ y', entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) ((u'₁, sb'₁), y') =
          if y' = (u'₁, sb'₁) then entBlockTrans hn hc hβ hδ p (u₁, sb₁) (u'₁, sb'₁) else 0 :=
        fun y' ↦ by
          rw [entBlockCoupling_apply]
          dsimp only
          rw [ite_eq_left h12]
          by_cases hy : y' = (u'₁, sb'₁)
          · rw [ite_eq_left hy, ite_eq_left hy.symm]
          · rw [ite_eq_right hy, ite_eq_right (fun h ↦ hy h.symm)]
      simp_rw [hcond]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · by_cases hc2 : u₁ = u₂ ∨ (u₁.2.1.val = 0 ∧ u₂.2.1.val = 0)
      · rw [Fintype.sum_prod_type]
        have hrew : ∀ u'₂ sb'₂,
            entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) ((u'₁, sb'₁), (u'₂, sb'₂)) =
            if u'₂ = u'₁ then
              entEpochStayKernel hn hc p u₁ u'₁ *
                  (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) +
                if u'₁ = entInitEpochU hn hc then
                  ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u₁ *
                    entEpochBiasCoupling (clockStates n c)
                      (entBiasStates (clockStates n c) β δ) k (sb₁, sb₂) (sb'₁, sb'₂)
                else 0
            else 0 := fun u'₂ sb'₂ ↦ by
          rw [entBlockCoupling_apply]
          dsimp only
          rw [ite_eq_right h12, ite_eq_left hc2]
          by_cases hu : u'₂ = u'₁
          · rw [ite_eq_left hu, ite_eq_left hu.symm]
          · rw [ite_eq_right hu, ite_eq_right (fun h ↦ hu h.symm)]
        simp_rw [hrew]
        rw [Fintype.sum_eq_single u'₁ (fun u'₂ hu' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hu'])]
        simp only [↓reduceIte, Finset.sum_add_distrib]
        rw [entBlockTrans_eq]
        congr 1
        · by_cases hsb : sb₁ = sb'₁
          · subst hsb
            rw [Fintype.sum_eq_single sb₂ (fun sb'₂ hne ↦ by simp [hne])]
            simp
          · simp [hsb, Ne.symm hsb]
        · by_cases hu' : u'₁ = entInitEpochU hn hc
          · simp_rw [ite_eq_left hu']
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.mul_sum, (hB k).2.1 sb₁ sb₂ sb'₁]
          · simp_rw [ite_eq_right hu']
            simp
      · by_cases hc3 : u₁.2.1 = u₂.2.1
        · have hu1_pos : 1 ≤ u₁.2.1.val := by
            by_contra! hle
            have hz1 : u₁.2.1.val = 0 := by omega
            have hz2 : u₂.2.1.val = 0 := by rw [← hc3]; exact hz1
            exact hc2 (Or.inr ⟨hz1, hz2⟩)
          have hrew : ∀ y',
              entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) ((u'₁, sb'₁), y') =
              (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) *
                  (entStepAdvCond hn hc p u₁ sb₁ (u'₁, sb'₁) *
                    entStepAdvCond hn hc p u₂ sb₂ y') +
                (1 - (2 : ℝ) ^ (-(u₁.2.1.val : ℤ))) *
                  (entStepStayCond (β := β) (δ := δ) hn hc p u₁ sb₁ (u'₁, sb'₁) *
                    entStepStayCond (β := β) (δ := δ) hn hc p u₂ sb₂ y') := fun y' ↦ by
            rw [entBlockCoupling_apply]
            dsimp only
            rw [ite_eq_right h12, ite_eq_right hc2, ite_eq_left hc3]
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_entStepAdvCond hn hc hβ hδ p u₂ sb₂,
            sum_entStepStayCond hn hc p u₂ sb₂, mul_one]
          exact entStepCond_mix_eq hn hc hβ hδ p hu1_pos sb₁ (u'₁, sb'₁)
        · have hrew : ∀ y',
              entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) ((u'₁, sb'₁), y') =
              entBlockTrans hn hc hβ hδ p (u₁, sb₁) (u'₁, sb'₁) *
                entBlockTrans hn hc hβ hδ p (u₂, sb₂) y' := fun y' ↦ by
            rw [entBlockCoupling_apply]
            dsimp only
            rw [ite_eq_right h12, ite_eq_right hc2, ite_eq_right hc3]
          simp_rw [hrew, ← Finset.mul_sum, hP.row_sum (u₂, sb₂), mul_one]
  have hsnd : ∀ x y y', ∑ x', entBlockCoupling hn hc hβ hδ p (x, y) (x', y') =
      entBlockTrans hn hc hβ hδ p y y' := by
    rintro ⟨u₁, sb₁⟩ ⟨u₂, sb₂⟩ ⟨u'₂, sb'₂⟩
    by_cases h12 : (u₁, sb₁) = (u₂, sb₂)
    · have hcond : ∀ x', entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) (x', (u'₂, sb'₂)) =
          if x' = (u'₂, sb'₂) then entBlockTrans hn hc hβ hδ p (u₂, sb₂) (u'₂, sb'₂) else 0 :=
        fun x' ↦ by
          rw [entBlockCoupling_apply]
          dsimp only
          rw [ite_eq_left h12]
          by_cases hx' : x' = (u'₂, sb'₂)
          · rw [ite_eq_left hx', ite_eq_left hx', h12, hx']
          · rw [ite_eq_right hx', ite_eq_right hx']
      simp_rw [hcond]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · by_cases hc2 : u₁ = u₂ ∨ (u₁.2.1.val = 0 ∧ u₂.2.1.val = 0)
      · have hQ_eq : ∀ u', entEpochStayKernel hn hc p u₁ u' = entEpochStayKernel hn hc p u₂ u' :=
          fun u' ↦ by
            rcases hc2 with rfl | ⟨h1, h2⟩
            · rfl
            · exact entEpochStayKernel_eq_of_clk_zero hn hc p h1 h2 u'
        have hR_eq : ∀ k, entEpochExitKernel hn hc p k u₁ = entEpochExitKernel hn hc p k u₂ :=
          fun k ↦ by
            rcases hc2 with rfl | ⟨h1, h2⟩
            · rfl
            · exact entEpochExitKernel_eq_of_clk_zero hn hc p h1 h2 k
        rw [Fintype.sum_prod_type]
        have hrew : ∀ u'₁ sb'₁,
            entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) ((u'₁, sb'₁), (u'₂, sb'₂)) =
            if u'₁ = u'₂ then
              entEpochStayKernel hn hc p u₂ u'₂ *
                  (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) +
                if u'₂ = entInitEpochU hn hc then
                  ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u₂ *
                    entEpochBiasCoupling (clockStates n c)
                      (entBiasStates (clockStates n c) β δ) k (sb₁, sb₂) (sb'₁, sb'₂)
                else 0
            else 0 := fun u'₁ sb'₁ ↦ by
          rw [entBlockCoupling_apply]
          dsimp only
          rw [ite_eq_right h12, ite_eq_left hc2]
          by_cases hu : u'₁ = u'₂
          · subst hu
            rw [ite_eq_left rfl, ite_eq_left rfl, hQ_eq u'₁]
            congr 1
            split_ifs
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hR_eq k]
            · rfl
          · rw [ite_eq_right hu, ite_eq_right hu]
        simp_rw [hrew]
        rw [Fintype.sum_eq_single u'₂ (fun u'₁ hu' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hu'])]
        simp only [↓reduceIte, Finset.sum_add_distrib]
        rw [entBlockTrans_eq]
        congr 1
        · by_cases hsb : sb₂ = sb'₂
          · subst hsb
            rw [Fintype.sum_eq_single sb₁ (fun sb'₁ hne ↦ by simp [hne])]
            simp
          · simp [hsb, Ne.symm hsb]
        · by_cases hu' : u'₂ = entInitEpochU hn hc
          · simp_rw [ite_eq_left hu']
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.mul_sum, (hB k).2.2 sb₁ sb₂ sb'₂]
          · simp_rw [ite_eq_right hu']
            simp
      · by_cases hc3 : u₁.2.1 = u₂.2.1
        · have hu2_pos : 1 ≤ u₂.2.1.val := by
            by_contra! hle
            have hz2 : u₂.2.1.val = 0 := by omega
            have hz1 : u₁.2.1.val = 0 := by rw [hc3]; exact hz2
            exact hc2 (Or.inr ⟨hz1, hz2⟩)
          have hrew : ∀ x',
              entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) (x', (u'₂, sb'₂)) =
              (2 : ℝ) ^ (-(u₂.2.1.val : ℤ)) *
                  (entStepAdvCond hn hc p u₁ sb₁ x' *
                    entStepAdvCond hn hc p u₂ sb₂ (u'₂, sb'₂)) +
                (1 - (2 : ℝ) ^ (-(u₂.2.1.val : ℤ))) *
                  (entStepStayCond (β := β) (δ := δ) hn hc p u₁ sb₁ x' *
                    entStepStayCond (β := β) (δ := δ) hn hc p u₂ sb₂ (u'₂, sb'₂)) := fun x' ↦ by
            rw [entBlockCoupling_apply]
            dsimp only
            rw [ite_eq_right h12, ite_eq_right hc2, ite_eq_left hc3, hc3]
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            sum_entStepAdvCond hn hc hβ hδ p u₁ sb₁,
            sum_entStepStayCond hn hc p u₁ sb₁, one_mul]
          exact entStepCond_mix_eq hn hc hβ hδ p hu2_pos sb₂ (u'₂, sb'₂)
        · have hrew : ∀ x',
              entBlockCoupling hn hc hβ hδ p ((u₁, sb₁), (u₂, sb₂)) (x', (u'₂, sb'₂)) =
              entBlockTrans hn hc hβ hδ p (u₁, sb₁) x' *
                entBlockTrans hn hc hβ hδ p (u₂, sb₂) (u'₂, sb'₂) := fun x' ↦ by
            rw [entBlockCoupling_apply]
            dsimp only
            rw [ite_eq_right h12, ite_eq_right hc2, ite_eq_right hc3]
          simp_rw [hrew, ← Finset.sum_mul, hP.row_sum (u₁, sb₁), one_mul]
  rw [isMarkovCoupling_iff]
  refine ⟨⟨hnonneg, fun z ↦ ?_⟩, hfst, hsnd⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hfst z.1 z.2]
  exact hP.row_sum z.1

theorem entBlockCoupling_isCoalescentCoupling {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    IsCoalescentCoupling (entBlockCoupling hn hc hβ hδ p) := by
  rw [isCoalescentCoupling_iff]
  intro x x' y' hne
  rw [entBlockCoupling_apply]
  simp [hne]

/-- Full-chain coalescent Markovian coupling of `(entEstMachine hn hc hβ hδ).transMatrix p` on
`Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)`. -/
def entFullCoupling {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (p : PMF (Fin n)) :
    Matrix (Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ))
      (Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)) ℝ :=
  Matrix.of fun s w ↦
    entBlockCoupling hn hc hβ hδ p
      ((entProdEquiv n c β δ).symm s.1, (entProdEquiv n c β δ).symm s.2)
      ((entProdEquiv n c β δ).symm w.1, (entProdEquiv n c β δ).symm w.2)

lemma entFullCoupling_apply {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (s w : Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)) :
    entFullCoupling hn hc hβ hδ p s w =
      entBlockCoupling hn hc hβ hδ p
        ((entProdEquiv n c β δ).symm s.1, (entProdEquiv n c β δ).symm s.2)
        ((entProdEquiv n c β δ).symm w.1, (entProdEquiv n c β δ).symm w.2) := by
  rfl

theorem entFullCoupling_isMarkovCoupling {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    IsMarkovCoupling ((entEstMachine hn hc hβ hδ).transMatrix p)
      (entFullCoupling hn hc hβ hδ p) := by
  obtain ⟨hQs, hQfst, hQsnd⟩ :=
    (isMarkovCoupling_iff _ _).mp (entBlockCoupling_isMarkovCoupling hn hc hβ hδ p)
  let e := entProdEquiv n c β δ
  rw [isMarkovCoupling_iff]
  refine ⟨⟨fun s w ↦ hQs.nonneg _ _, fun s ↦ ?_⟩, fun x y x' ↦ ?_, fun x y y' ↦ ?_⟩
  · simp_rw [entFullCoupling_apply]
    rw [Fintype.sum_prod_type]
    have hsum : (∑ w₁, ∑ w₂, entBlockCoupling hn hc hβ hδ p (e.symm s.1, e.symm s.2)
        (e.symm w₁, e.symm w₂)) =
        ∑ v : _ × _, entBlockCoupling hn hc hβ hδ p (e.symm s.1, e.symm s.2) v := by
      rw [Fintype.sum_prod_type]
      rw [e.symm.sum_comp (fun a ↦ ∑ b, entBlockCoupling hn hc hβ hδ p (e.symm s.1, e.symm s.2)
        (a, e.symm b))]
      exact Finset.sum_congr rfl fun a _ ↦
        e.symm.sum_comp (fun b ↦ entBlockCoupling hn hc hβ hδ p (e.symm s.1, e.symm s.2) (a, b))
    rw [hsum]
    exact hQs.row_sum _
  · simp_rw [entFullCoupling_apply]
    rw [e.symm.sum_comp (fun b ↦ entBlockCoupling hn hc hβ hδ p
      (e.symm x, e.symm y) (e.symm x', b)), hQfst _ _ _, entBlockTrans_apply]
    dsimp only [e]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · simp_rw [entFullCoupling_apply]
    rw [e.symm.sum_comp (fun a ↦ entBlockCoupling hn hc hβ hδ p
      (e.symm x, e.symm y) (a, e.symm y')), hQsnd _ _ _, entBlockTrans_apply]
    dsimp only [e]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem entFullCoupling_isCoalescentCoupling {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    IsCoalescentCoupling (entFullCoupling hn hc hβ hδ p) := by
  rw [isCoalescentCoupling_iff]
  intro x x' y' hne
  rw [entFullCoupling_apply]
  have hne' : (entProdEquiv n c β δ).symm x' ≠ (entProdEquiv n c β δ).symm y' := fun h ↦
    hne ((entProdEquiv n c β δ).symm.injective h)
  exact (isCoalescentCoupling_iff _).mp
    (entBlockCoupling_isCoalescentCoupling hn hc hβ hδ p) _ _ _ hne'

end FullChainCoupling

end Papers.arxiv_2406_06312

end
