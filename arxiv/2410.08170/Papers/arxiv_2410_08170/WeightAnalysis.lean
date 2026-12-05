module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.EulerTour
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2410_08170.Diameter

/-!
# Weight Analysis of Algorithm 1 (Claims 3.6 & 3.8, Lemma 3.9)

This module proves Claim 3.6, Claim 3.8, and Lemma 3.9 of Hershkowitz and Huang,
*Simple Length-Constrained Minimum Spanning Trees* (`arXiv:2410.08170`).

## Main definitions

* `Papers.arxiv_2410_08170.expectedWeight`: expected total edge weight `E[w(H)]` of a random
  subgraph `H ~ μ`.
* `Papers.arxiv_2410_08170.expectedRoundWeight`: expected partial subgraph weight `E[w(T_R)]`.
* `Papers.arxiv_2410_08170.expectedChargingPotential`: expected charging potential `E[Φ(C_i)]`.

## Main results

* `claim_med_with`, `claim_med`: Claim 3.6, `w(T_i) - w(T_{i-1}) ≤ Φ(C_i)`.
* `Papers.arxiv_2410_08170.claim_hard_conditional`, `Papers.arxiv_2410_08170.claim_hard`:
  Claim 3.8, `E[Φ(C_i)] ≤ (2 / p) * OPT_h` (giving `2 * n ^ ε * OPT_h` at
  `p = n ^ (-ε)`).
* `Papers.arxiv_2410_08170.expectedWeight_with_le`,
  `Papers.arxiv_2410_08170.lemma_randstarscost_general`,
  `Papers.arxiv_2410_08170.lemma_randstarscost`: Lemma 3.9,
  `E[w(H)] ≤ (8 * n ^ ε / ε) * OPT_h` for `0 < ε ≤ 1`.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph
open scoped NNReal ENNReal

section ClaimMed

/-- **Claim 3.6** (`\label{claim:med}`, `main.tex:501–504`), general chooser form: for any round
choosing `h`-hop paths of weight at most `d^{(h)}(u, v)` to a `d^{(h)}`-nearest sampled vertex,
the weight increase `w(T_i) - w(T_{i-1})` is at most `Φ(C_i)`. -/
theorem claim_med_with {V : Type*} [Finite V] [DecidableEq V]
    {G Topt : SimpleGraph V} {h : ℕ}
    (hTopt : IsLengthConstrainedSpanningTree G h Topt) (C : EulerianTourCycle Topt)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {pathGraph : V → V → SimpleGraph V} {nearest : Finset V → V → V}
    (hP_wt : ∀ u v, (pathGraph u v).edgeWeightSum w ≤ hopDist G w h u v)
    (hN_min : ∀ S : Finset V, S.Nonempty → ∀ u v, v ∈ S →
      hopDist G w h u (nearest S u) ≤ hopDist G w h u v)
    (Tprev : SimpleGraph V) {Sprev Scurr : Finset V}
    (hsub : Scurr ⊆ Sprev) (hcurr : Scurr.Nonempty) :
    (mergeStepWith pathGraph nearest Tprev Sprev Scurr).edgeWeightSum w -
      Tprev.edgeWeightSum w ≤ chargingPotential C w hsub hcurr := by
  classical
  have h1 := edgeWeightSum_mergeStepWith_sub_le pathGraph nearest Tprev Sprev Scurr hw
  let idxOf : V → Fin Sprev.card := fun u =>
    if hu : u ∈ Sprev then (contractedVert_surj_on C Sprev hu).choose
    else ⟨0, Finset.card_pos.mpr (hcurr.mono hsub)⟩
  have hidx_vert : ∀ u ∈ Sprev, contractedVert C Sprev (idxOf u) = u := by
    intro u hu
    simp only [idxOf, dite_eq_left hu]
    exact (contractedVert_surj_on C Sprev hu).choose_spec
  rw [chargingPotential_eq]
  have hsum_le :
      ∑ u ∈ Sprev \ Scurr, (pathGraph u (nearest Scurr u)).edgeWeightSum w ≤
        ∑ j : Fin Sprev.card, chargingWeight C w hsub hcurr j := by
    calc
      ∑ u ∈ Sprev \ Scurr, (pathGraph u (nearest Scurr u)).edgeWeightSum w
        ≤ ∑ u ∈ Sprev \ Scurr, chargingWeight C w hsub hcurr (idxOf u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu_prev : u ∈ Sprev := (Finset.mem_sdiff.mp hu).1
          let j := idxOf u
          have hj : contractedVert C Sprev j = u := hidx_vert u hu_prev
          calc
            (pathGraph u (nearest Scurr u)).edgeWeightSum w
              ≤ hopDist G w h u (nearest Scurr u) := hP_wt u _
            _ ≤ hopDist G w h u (nextSampled C hsub hcurr j) :=
                hN_min Scurr hcurr u _ (nextSampled_mem C hsub hcurr j)
            _ = hopDist G w h (contractedVert C Sprev j)
                  (contractedVert C Sprev
                    ⟨(j.1 + nextSampledSteps C hsub hcurr j) % Sprev.card,
                      Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩) := by
                rw [hj, nextSampled_eq]
            _ ≤ chargingWeight C w hsub hcurr j := by
                rw [chargingWeight_eq_pathWeight]
                exact hopDist_le_contractedPathWeight hTopt C hw Sprev j _
      _ = ∑ j ∈ (Sprev \ Scurr).image idxOf, chargingWeight C w hsub hcurr j := by
          rw [Finset.sum_image]
          intro u₁ hu₁ u₂ hu₂ heq
          have h1' := hidx_vert u₁ (Finset.mem_sdiff.mp hu₁).1
          have h2' := hidx_vert u₂ (Finset.mem_sdiff.mp hu₂).1
          rw [← h1', ← h2', heq]
      _ ≤ ∑ j : Fin Sprev.card, chargingWeight C w hsub hcurr j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => chargingWeight_nonneg C hw hsub hcurr j
  exact h1.trans hsum_le

/-- **Claim 3.6** (`\label{claim:med}`, `main.tex:501–504`): for any round `i` of Algorithm 1,
`w(T_i) - w(T_{i-1}) ≤ Φ(C_i)`. -/
theorem claim_med {V : Type*} [Finite V] [DecidableEq V]
    {G Topt : SimpleGraph V} {h : ℕ}
    (hTopt : IsLengthConstrainedSpanningTree G h Topt) (C : EulerianTourCycle Topt)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (Tprev : SimpleGraph V)
    {Sprev Scurr : Finset V} (hsub : Scurr ⊆ Sprev) (hcurr : Scurr.Nonempty) :
    (mergeStep G w h Tprev Sprev Scurr).edgeWeightSum w - Tprev.edgeWeightSum w ≤
      chargingPotential C w hsub hcurr := by
  rw [mergeStep_eq]
  have hG : HasLengthConstrainedSpanningTree G h := hTopt.has
  exact claim_med_with hTopt C hw
    (fun u v => edgeWeightSum_minHopWalkGraph_le (hG.edist_le u v) hw)
    (fun _ hS u _ hv => hopDist_nearestSampled_le hS u hv)
    Tprev hsub hcurr

end ClaimMed

section ClaimHardAndWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Product probability of all coordinates in `A : Finset V` returning `false` under independent
`Bernoulli(p)` coins equals `(1 - p) ^ A.card`. -/
private lemma prob_all_false_pi (p : ℝ≥0) (hp : p ≤ 1) (A : Finset V) :
    ∑ coins : V → Bool,
      ((Cslib.Probability.PMF.pi (fun _ : V => bernoulliPMF p hp)) coins).toReal *
        (if ∀ v ∈ A, coins v = false then (1 : ℝ) else 0) =
      (1 - (p : ℝ)) ^ A.card := by
  have hterm : ∀ coins : V → Bool,
      ((Cslib.Probability.PMF.pi (fun _ : V => bernoulliPMF p hp)) coins).toReal *
        (if ∀ v ∈ A, coins v = false then (1 : ℝ) else 0) =
      ∏ v : V, ((bernoulliPMF p hp (coins v)).toReal *
        if v ∈ A → coins v = false then (1 : ℝ) else 0) := by
    intro coins
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ v ∈ A, coins v = false
    · rw [ite_eq_left h]
      symm
      exact Finset.prod_eq_one fun v _ => ite_eq_left (fun hv => h v hv)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨v₀, hv₀A, hv₀⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      exact ite_eq_right (fun hall => hv₀ (hall hv₀A))
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun v b =>
    (bernoulliPMF p hp b).toReal * if v ∈ A → b = false then (1 : ℝ) else 0)]
  have hfactor : ∀ v : V,
      ∑ b : Bool, (bernoulliPMF p hp b).toReal * (if v ∈ A → b = false then (1 : ℝ) else 0) =
        if v ∈ A then (1 - (p : ℝ)) else 1 := by
    intro v
    rw [Fintype.sum_bool, bernoulliPMF_true_toReal p hp, bernoulliPMF_false_toReal p hp]
    by_cases hv : v ∈ A
    · simp [hv]
    · simp [hv]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Claim 3.8 (conditional on active set `Sprev`)** (`\label{claim:hard}`, `main.tex:521–565`):
for any active set `Sprev` containing `r`, any sampling probability `0 < p ≤ 1`, and any Eulerian
tour cycle `C` of an optimal tree `Topt`, the conditional expectation of `Φ(C_i)` is at most
`(2 / p) * w(Topt)`. -/
theorem claim_hard_conditional {Topt : SimpleGraph V} (C : EulerianTourCycle Topt)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (r : V) {Sprev : Finset V} (hr : r ∈ Sprev)
    {p : ℝ≥0} (hp0 : (0 : ℝ) < (p : ℝ)) (hp1 : p ≤ 1) :
    ∑ Scurr : Finset V,
      (sampleActivePMF r p hp1 Sprev Scurr).toReal *
        (if h : Scurr ⊆ Sprev ∧ Scurr.Nonempty then
          chargingPotential C w h.1 h.2 else 0) ≤
      (2 / (p : ℝ)) * Topt.edgeWeightSum w := by
  let tS : ℕ := Sprev.card
  have htS_pos : 0 < tS := Finset.card_pos.mpr ⟨r, hr⟩
  let sampleSet : (V → Bool) → Finset V := fun coins =>
    insert r (Sprev.filter fun v => coins v = true)
  have hsample_ok : ∀ coins : V → Bool, sampleSet coins ⊆ Sprev ∧ (sampleSet coins).Nonempty := by
    intro coins
    refine ⟨?_, ⟨r, Finset.mem_insert_self r _⟩⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hr
    · exact (Finset.mem_filter.mp hv').1
  rw [sampleActivePMF_eq_map, Cslib.Probability.PMF.sum_map_mul]
  let π := Cslib.Probability.PMF.pi (fun _ : V => bernoulliPMF p hp1)
  have hphi_eq : ∀ coins : V → Bool,
      (if h : sampleSet coins ⊆ Sprev ∧ (sampleSet coins).Nonempty then
        chargingPotential C w h.1 h.2 else 0) =
      ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' *
        ∑ m ∈ Finset.range tS,
          if ∀ a ≤ m, contractedVert C Sprev
            ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins then (1 : ℝ) else 0 := by
    intro coins
    rw [dite_eq_left (hsample_ok coins)]
    let h := hsample_ok coins
    rw [chargingPotential_eq]
    simp_rw [chargingWeight_eq]
    have hstep1 : ∀ j : Fin tS,
        ∑ m ∈ Finset.range (nextSampledSteps C h.1 h.2 j),
          contractedEdgeWeight C w Sprev ⟨(j.1 + m) % tS, Nat.mod_lt _ htS_pos⟩ =
        ∑ m ∈ Finset.range tS,
          if m < nextSampledSteps C h.1 h.2 j then
            contractedEdgeWeight C w Sprev ⟨(j.1 + m) % tS, Nat.mod_lt _ htS_pos⟩
          else 0 := fun j => by
      have hle : nextSampledSteps C h.1 h.2 j ≤ tS := (nextSampledSteps_lt C h.1 h.2 j).le
      rw [← Finset.sum_filter]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_congr rfl fun j _ => hstep1 j]
    rw [Finset.sum_comm]
    have hreindex : ∀ m ∈ Finset.range tS,
        ∑ j : Fin tS,
          (if m < nextSampledSteps C h.1 h.2 j then
            contractedEdgeWeight C w Sprev ⟨(j.1 + m) % tS, Nat.mod_lt _ htS_pos⟩ else 0) =
        ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' *
          if ∀ a ≤ m, contractedVert C Sprev
            ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins then (1 : ℝ) else 0 := by
      intro m hm
      have hm_lt : m < tS := Finset.mem_range.mp hm
      let shift : Fin tS ≃ Fin tS :=
        { toFun := fun j => ⟨(j.1 + m) % tS, Nat.mod_lt _ htS_pos⟩
          invFun := fun k' => ⟨(k'.1 + tS - m) % tS, Nat.mod_lt _ htS_pos⟩
          left_inv := fun j => by
            ext
            dsimp only
            by_cases hlt : j.1 + m < tS
            · rw [Nat.mod_eq_of_lt hlt]
              have : j.1 + m + tS - m = tS + j.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
            · have h2 : (j.1 + m) % tS = j.1 + m - tS := by
                have : j.1 + m = tS + (j.1 + m - tS) := by omega
                conv_lhs => rw [this]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [h2]
              have : j.1 + m - tS + tS - m = j.1 := by omega
              rw [this, Nat.mod_eq_of_lt j.2]
          right_inv := fun k' => by
            ext
            dsimp only
            rw [Nat.mod_add_mod]
            have : k'.1 + tS - m + m = tS + k'.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt k'.2] }
      rw [← Equiv.sum_comp shift.symm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      have hshift_eq : (⟨((shift.symm k').1 + m) % tS, Nat.mod_lt _ htS_pos⟩ : Fin tS) = k' :=
        shift.apply_symm_apply k'
      rw [hshift_eq]
      have hcond_iff :
          m < nextSampledSteps C h.1 h.2 (shift.symm k') ↔
          (∀ a ≤ m, contractedVert C Sprev
            ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins) := by
        rw [lt_nextSampledSteps_iff C h.1 h.2 (shift.symm k') hm_lt]
        constructor
        · intro hall a ha
          have h1 := hall (m - a) (Nat.sub_le m a)
          have hidx : ((shift.symm k').1 + (m - a)) % Sprev.card = (k'.1 + tS - a) % tS := by
            simp only [shift, Equiv.coe_fn_symm_mk]
            change ((k'.1 + tS - m) % tS + (m - a)) % tS = (k'.1 + tS - a) % tS
            rw [Nat.mod_add_mod]
            congr 1
            omega
          have hfin : (⟨((shift.symm k').1 + (m - a)) % Sprev.card,
              Nat.mod_lt _ (Nat.zero_lt_of_lt (shift.symm k').2)⟩ : Fin Sprev.card) =
              ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ := Fin.ext hidx
          rwa [← hfin]
        · intro hall a ha
          have h1 := hall (m - a) (Nat.sub_le m a)
          have hidx : (k'.1 + tS - (m - a)) % tS = ((shift.symm k').1 + a) % Sprev.card := by
            simp only [shift, Equiv.coe_fn_symm_mk]
            change (k'.1 + tS - (m - a)) % tS = ((k'.1 + tS - m) % tS + a) % tS
            rw [Nat.mod_add_mod]
            congr 1
            omega
          have hfin : (⟨(k'.1 + tS - (m - a)) % tS, Nat.mod_lt _ htS_pos⟩ : Fin Sprev.card) =
              ⟨((shift.symm k').1 + a) % Sprev.card,
                Nat.mod_lt _ (Nat.zero_lt_of_lt (shift.symm k').2)⟩ := Fin.ext hidx
          rwa [← hfin]
      by_cases hc : ∀ a ≤ m, contractedVert C Sprev
          ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins
      · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc, mul_one]
      · rw [ite_eq_right (fun h' => hc (hcond_iff.mp h')), ite_eq_right hc, mul_zero]
    rw [Finset.sum_congr rfl hreindex, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
  have hcongr_phi :
      (∑ coins : V → Bool, (π coins).toReal *
        (if h : sampleSet coins ⊆ Sprev ∧ (sampleSet coins).Nonempty then
          chargingPotential C w h.1 h.2 else 0)) =
      ∑ coins : V → Bool, (π coins).toReal *
        ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' *
          ∑ m ∈ Finset.range tS,
            if ∀ a ≤ m, contractedVert C Sprev
              ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun coins _ => congrArg _ (hphi_eq coins)
  change (∑ coins : V → Bool, (π coins).toReal *
    (if h : sampleSet coins ⊆ Sprev ∧ (sampleSet coins).Nonempty then
      chargingPotential C w h.1 h.2 else 0)) ≤ _
  rw [hcongr_phi]
  have hswap :
      (∑ coins : V → Bool, (π coins).toReal *
        ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' *
          ∑ m ∈ Finset.range tS,
            if ∀ a ≤ m, contractedVert C Sprev
              ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins then
              (1 : ℝ) else 0) =
      ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' *
        ∑ m ∈ Finset.range tS,
          ∑ coins : V → Bool, (π coins).toReal *
            if ∀ a ≤ m, contractedVert C Sprev
              ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins then
              (1 : ℝ) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp_rw [← mul_assoc, mul_comm (π _).toReal (contractedEdgeWeight C w Sprev k'),
      mul_assoc]
    exact Finset.sum_comm
  rw [hswap]
  have harc_prob : ∀ (k' : Fin tS) (m : ℕ), m < tS →
      ∑ coins : V → Bool, (π coins).toReal *
        (if ∀ a ≤ m, contractedVert C Sprev
          ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins then (1 : ℝ) else 0) ≤
        (1 - (p : ℝ)) ^ (m + 1) := by
    intro k' m hm
    let arcIdx : ℕ → Fin tS := fun a => ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩
    let A : Finset V := (Finset.range (m + 1)).image fun a => contractedVert C Sprev (arcIdx a)
    have hA_card : A.card = m + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a₁ ha₁ a₂ ha₂ heq
      have ha₁' : a₁ < m + 1 := Finset.mem_range.mp ha₁
      have ha₂' : a₂ < m + 1 := Finset.mem_range.mp ha₂
      have hidx_eq : arcIdx a₁ = arcIdx a₂ := contractedVert_injective C Sprev heq
      have hval : (k'.1 + tS - a₁) % tS = (k'.1 + tS - a₂) % tS := congrArg Fin.val hidx_eq
      by_cases h1 : a₁ ≤ k'.1
      · by_cases h2 : a₂ ≤ k'.1
        · have e1 : (k'.1 + tS - a₁) % tS = k'.1 - a₁ := by
            have : k'.1 + tS - a₁ = tS + (k'.1 - a₁) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have e2 : (k'.1 + tS - a₂) % tS = k'.1 - a₂ := by
            have : k'.1 + tS - a₂ = tS + (k'.1 - a₂) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : (k'.1 + tS - a₁) % tS = k'.1 - a₁ := by
            have : k'.1 + tS - a₁ = tS + (k'.1 - a₁) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have e2 : (k'.1 + tS - a₂) % tS = k'.1 + tS - a₂ :=
            Nat.mod_eq_of_lt (by omega)
          omega
      · by_cases h2 : a₂ ≤ k'.1
        · have e1 : (k'.1 + tS - a₁) % tS = k'.1 + tS - a₁ :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (k'.1 + tS - a₂) % tS = k'.1 - a₂ := by
            have : k'.1 + tS - a₂ = tS + (k'.1 - a₂) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : (k'.1 + tS - a₁) % tS = k'.1 + tS - a₁ :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (k'.1 + tS - a₂) % tS = k'.1 + tS - a₂ :=
            Nat.mod_eq_of_lt (by omega)
          omega
    by_cases hrA : r ∈ A
    · have hzero : ∀ coins : V → Bool,
          ¬ (∀ a ≤ m, contractedVert C Sprev (arcIdx a) ∉ sampleSet coins) := by
        intro coins hall
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hrA
        exact hall a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) (Finset.mem_insert_self _ _)
      have hsum0 :
          (∑ coins : V → Bool, (π coins).toReal *
            if ∀ a ≤ m, contractedVert C Sprev (arcIdx a) ∉ sampleSet coins then (1 : ℝ) else 0) =
          0 := Finset.sum_eq_zero fun coins _ => by rw [ite_eq_right (hzero coins), mul_zero]
      rw [hsum0]
      exact pow_nonneg (by have : (p : ℝ) ≤ 1 := hp1; linarith) _
    · have hequiv : ∀ coins : V → Bool,
          (∀ a ≤ m, contractedVert C Sprev (arcIdx a) ∉ sampleSet coins) ↔
          (∀ v ∈ A, coins v = false) := by
        intro coins
        constructor
        · intro hall v hv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
          have hnot := hall a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
          have hvS : contractedVert C Sprev (arcIdx a) ∈ Sprev := contractedVert_mem C Sprev _
          cases hc : coins (contractedVert C Sprev (arcIdx a))
          · rfl
          · exfalso
            exact hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvS, hc⟩))
        · intro hall a ha hmem
          have hvA : contractedVert C Sprev (arcIdx a) ∈ A :=
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
          rcases Finset.mem_insert.mp hmem with hreq | hfilt
          · exact hrA (hreq ▸ hvA)
          · have htrue := (Finset.mem_filter.mp hfilt).2
            have hfalse := hall _ hvA
            rw [hfalse] at htrue
            exact Bool.false_ne_true htrue
      have hcongr :
          ∑ coins : V → Bool, (π coins).toReal *
            (if ∀ a ≤ m, contractedVert C Sprev (arcIdx a) ∉ sampleSet coins then (1 : ℝ) else 0) =
          ∑ coins : V → Bool, (π coins).toReal *
            (if ∀ v ∈ A, coins v = false then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun coins _ => ?_
        by_cases h1 : ∀ v ∈ A, coins v = false
        · rw [ite_eq_left ((hequiv coins).mpr h1), ite_eq_left h1]
        · rw [ite_eq_right (fun h' => h1 ((hequiv coins).mp h')), ite_eq_right h1]
      rw [hcongr, prob_all_false_pi p hp1 A, hA_card]
  have hgeom : ∑ m ∈ Finset.range tS, (1 - (p : ℝ)) ^ (m + 1) ≤ 1 / (p : ℝ) := by
    have hq_nn : 0 ≤ 1 - (p : ℝ) := by have : (p : ℝ) ≤ 1 := hp1; linarith
    have hq_ne : 1 - (p : ℝ) ≠ 1 := by linarith
    have hpow : ∀ m : ℕ, (1 - (p : ℝ)) ^ (m + 1) = (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ m := fun m => by
      rw [pow_succ']
    simp_rw [hpow, ← Finset.mul_sum]
    rw [geom_sum_eq hq_ne]
    have hden : (1 - (p : ℝ)) - 1 = -(p : ℝ) := by ring
    rw [hden]
    have h1 : ((1 - (p : ℝ)) ^ tS - 1) / -(p : ℝ) = (1 - (1 - (p : ℝ)) ^ tS) / (p : ℝ) := by
      field_simp [hp0.ne']
      ring
    rw [h1]
    have hnum : (1 - (p : ℝ)) * (1 - (1 - (p : ℝ)) ^ tS) ≤ 1 := by
      have hp_le1 : 1 - (p : ℝ) ≤ 1 := by linarith
      have hpow_nn : 0 ≤ (1 - (p : ℝ)) ^ tS := pow_nonneg hq_nn tS
      have h2 : 1 - (1 - (p : ℝ)) ^ tS ≤ 1 := by linarith
      nlinarith
    calc
      (1 - (p : ℝ)) * ((1 - (1 - (p : ℝ)) ^ tS) / (p : ℝ))
        = ((1 - (p : ℝ)) * (1 - (1 - (p : ℝ)) ^ tS)) / (p : ℝ) := by ring
      _ ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right hnum hp0.le
  calc
    ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' *
        ∑ m ∈ Finset.range tS, ∑ coins : V → Bool, (π coins).toReal *
          (if ∀ a ≤ m, contractedVert C Sprev
            ⟨(k'.1 + tS - a) % tS, Nat.mod_lt _ htS_pos⟩ ∉ sampleSet coins then (1 : ℝ) else 0)
      ≤ ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' *
          ∑ m ∈ Finset.range tS, (1 - (p : ℝ)) ^ (m + 1) := by
        refine Finset.sum_le_sum fun k' _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (contractedEdgeWeight_nonneg C hw Sprev k')
        exact Finset.sum_le_sum fun m hm => harc_prob k' m (Finset.mem_range.mp hm)
    _ ≤ ∑ k' : Fin tS, contractedEdgeWeight C w Sprev k' * (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun k' _ => ?_
        exact mul_le_mul_of_nonneg_left hgeom (contractedEdgeWeight_nonneg C hw Sprev k')
    _ = (∑ k' : Fin tS, contractedEdgeWeight C w Sprev k') * (1 / (p : ℝ)) := by
        rw [← Finset.sum_mul]
    _ = (2 * Topt.edgeWeightSum w) * (1 / (p : ℝ)) := by
        rw [sum_contractedEdgeWeight_eq C w ⟨r, hr⟩]
    _ = (2 / (p : ℝ)) * Topt.edgeWeightSum w := by ring

omit [Fintype V] [DecidableEq V] in
/-- Expected total edge weight `E[w(H)]` of a random subgraph `H ~ μ`. -/
noncomputable def expectedWeight (μ : PMF (SimpleGraph V)) (w : Sym2 V → ℝ) : ℝ :=
  ∑' H : SimpleGraph V, (μ H).toReal * H.edgeWeightSum w

omit [Fintype V] [DecidableEq V] in
lemma expectedWeight_eq_sum [Fintype (SimpleGraph V)] (μ : PMF (SimpleGraph V)) (w : Sym2 V → ℝ) :
    expectedWeight μ w = ∑ H : SimpleGraph V, (μ H).toReal * H.edgeWeightSum w :=
  tsum_fintype _

omit [Fintype V] [DecidableEq V] in
/-- Expected partial subgraph weight `E[w(T_R)]` after `R` rounds of Algorithm 1. -/
noncomputable def expectedRoundWeight (μ : PMF (RoundState V)) (w : Sym2 V → ℝ) : ℝ :=
  ∑' st : RoundState V, (μ st).toReal * st.subgraph.edgeWeightSum w

omit [Fintype V] [DecidableEq V] in
private lemma expectedRoundWeight_eq_sum [Fintype (RoundState V)] (μ : PMF (RoundState V))
    (w : Sym2 V → ℝ) :
    expectedRoundWeight μ w = ∑ st : RoundState V, (μ st).toReal * st.subgraph.edgeWeightSum w :=
  tsum_fintype _

/-- Expected charging potential `E[Φ(C_{i+1})]` in round `i + 1` of Algorithm 1. -/
noncomputable def expectedChargingPotential {Topt : SimpleGraph V} (C : EulerianTourCycle Topt)
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (h : ℕ)
    (p : ℝ≥0) (hp1 : p ≤ 1) (i : ℕ) : ℝ :=
  ∑' st : RoundState V, (algStarsRoundsPMF G w r h p hp1 i st).toReal *
    (∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
      (if hok : Scurr ⊆ st.active ∧ Scurr.Nonempty then
        chargingPotential C w hok.1 hok.2 else 0))

/-- **Claim 3.8** (`\label{claim:hard}`, `main.tex:521–523`): in any round `i + 1` of Algorithm 1
(averaging over both `S_i` and `S_{i+1}`), `E[Φ(C_{i+1})] ≤ (2 / p) * OPT_h`. In particular, for
`p = n ^ (-ε)`, `E[Φ(C_{i+1})] ≤ 2 * n ^ ε * OPT_h`. -/
theorem claim_hard {G Topt : SimpleGraph V} {h : ℕ} {w : Sym2 V → ℝ}
    (hTopt : IsLengthConstrainedSpanningTree G h Topt)
    (hopt : Topt.edgeWeightSum w = optWeight G w h)
    (C : EulerianTourCycle Topt) (hw : ∀ e, 0 ≤ w e) (r : V)
    {p : ℝ≥0} (hp0 : (0 : ℝ) < (p : ℝ)) (hp1 : p ≤ 1) (i : ℕ) :
    expectedChargingPotential C G w r h p hp1 i ≤ (2 / (p : ℝ)) * optWeight G w h := by
  classical
  have : Fintype (RoundState V) := Fintype.ofFinite (RoundState V)
  unfold expectedChargingPotential
  rw [tsum_fintype]
  have hG : HasLengthConstrainedSpanningTree G h := hTopt.has
  let μ := algStarsRoundsPMF G w r h p hp1 i
  have hroot : ∀ st ∈ μ.support, r ∈ st.active := by
    intro st hst
    have hst' : st ∈ (algStarsRoundsWithPMF (minHopWalkGraph G w h) (nearestSampled G w h)
        r p hp1 i).support := by
      simpa only [μ, algStarsRoundsPMF_eq] using hst
    exact (roundState_invariant_with
      (minHopWalkGraph_le G w h)
      (fun u v => edist_minHopWalkGraph_le (hG.edist_le u v) w)
      (fun _ hS u => nearestSampled_mem hS u)
      r p hp1 i st hst').1
  have hpt : ∀ st : RoundState V,
      (μ st).toReal *
        (∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
          (if hok : Scurr ⊆ st.active ∧ Scurr.Nonempty then
            chargingPotential C w hok.1 hok.2 else 0)) ≤
      (μ st).toReal * ((2 / (p : ℝ)) * optWeight G w h) := by
    intro st
    by_cases hsupp : st ∈ μ.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← hopt]
      exact claim_hard_conditional C hw r (hroot st hsupp) hp0 hp1
    · have hzero : μ st = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [hzero]
  change ∑ st : RoundState V, (μ st).toReal * _ ≤ _
  calc
    ∑ st : RoundState V, (μ st).toReal * _
      ≤ ∑ st : RoundState V, (μ st).toReal * ((2 / (p : ℝ)) * optWeight G w h) :=
        Finset.sum_le_sum fun st _ => hpt st
    _ = (∑ st : RoundState V, (μ st).toReal) * ((2 / (p : ℝ)) * optWeight G w h) := by
        rw [← Finset.sum_mul]
    _ = (2 / (p : ℝ)) * optWeight G w h := by
        rw [Cslib.Probability.PMF.sum_toReal, one_mul]

/-- One-round expected weight increase bound for any valid chooser instantiation:
`E[w(T_{i+1})] ≤ E[w(T_i)] + (2 / p) * OPT_h`. -/
theorem expectedRoundWeight_succ_le_with {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {pathGraph : V → V → SimpleGraph V} {nearest : Finset V → V → V}
    (hP_le : ∀ u v, pathGraph u v ≤ G)
    (hP_dist : ∀ u v, (pathGraph u v).edist u v ≤ h)
    (hP_wt : ∀ u v, (pathGraph u v).edgeWeightSum w ≤ hopDist G w h u v)
    (hN_mem : ∀ S : Finset V, S.Nonempty → ∀ u, nearest S u ∈ S)
    (hN_min : ∀ S : Finset V, S.Nonempty → ∀ u v, v ∈ S →
      hopDist G w h u (nearest S u) ≤ hopDist G w h u v)
    (r : V) {p : ℝ≥0} (hp0 : (0 : ℝ) < (p : ℝ)) (hp1 : p ≤ 1) (i : ℕ) :
    expectedRoundWeight (algStarsRoundsWithPMF pathGraph nearest r p hp1 (i + 1)) w ≤
      expectedRoundWeight (algStarsRoundsWithPMF pathGraph nearest r p hp1 i) w +
        (2 / (p : ℝ)) * optWeight G w h := by
  classical
  have : Fintype (RoundState V) := Fintype.ofFinite (RoundState V)
  let μ := algStarsRoundsWithPMF pathGraph nearest r p hp1 i
  have hlhs :
      expectedRoundWeight (algStarsRoundsWithPMF pathGraph nearest r p hp1 (i + 1)) w =
        ∑ st : RoundState V, (μ st).toReal *
          ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
            (mergeStepWith pathGraph nearest st.subgraph st.active Scurr).edgeWeightSum w := by
    rw [expectedRoundWeight_eq_sum, algStarsRoundsWithPMF_succ, Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun st _ => ?_
    congr 1
    rw [algStarsRoundWithPMF_eq_map, Cslib.Probability.PMF.sum_map_mul]
  have hbase :
      expectedRoundWeight μ w =
        ∑ st : RoundState V, (μ st).toReal *
          ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
            st.subgraph.edgeWeightSum w := by
    rw [expectedRoundWeight_eq_sum]
    refine Finset.sum_congr rfl fun st _ => ?_
    congr 1
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [hlhs]
  suffices hdiff :
      ∑ st : RoundState V, (μ st).toReal *
        ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
          ((mergeStepWith pathGraph nearest st.subgraph st.active Scurr).edgeWeightSum w -
            st.subgraph.edgeWeightSum w) ≤
        (2 / (p : ℝ)) * optWeight G w h by
    have hsplit :
        (∑ st : RoundState V, (μ st).toReal *
          ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
            ((mergeStepWith pathGraph nearest st.subgraph st.active Scurr).edgeWeightSum w -
              st.subgraph.edgeWeightSum w)) =
        (∑ st : RoundState V, (μ st).toReal *
          ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
            (mergeStepWith pathGraph nearest st.subgraph st.active Scurr).edgeWeightSum w) -
          expectedRoundWeight μ w := by
      rw [hbase]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hcond_bound : ∀ st ∈ μ.support,
      ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
        ((mergeStepWith pathGraph nearest st.subgraph st.active Scurr).edgeWeightSum w -
          st.subgraph.edgeWeightSum w) ≤
        (2 / (p : ℝ)) * optWeight G w h := by
    intro st hst
    have hr_st : r ∈ st.active :=
      (roundState_invariant_with hP_le hP_dist hN_mem r p hp1 i st hst).1
    by_cases hn : 2 ≤ Fintype.card V
    · obtain ⟨Topt, hTopt, hTopt_wt⟩ := exists_optSpanningTree hG w
      obtain ⟨C, _⟩ := exists_eulerianTourCycle hTopt.isTree hn r
      calc
        ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
            ((mergeStepWith pathGraph nearest st.subgraph st.active Scurr).edgeWeightSum w -
              st.subgraph.edgeWeightSum w)
          ≤ ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
              (if hok : Scurr ⊆ st.active ∧ Scurr.Nonempty then
                chargingPotential C w hok.1 hok.2 else 0) := by
            refine Finset.sum_le_sum fun Scurr _ => ?_
            by_cases hS : Scurr ∈ (sampleActivePMF r p hp1 st.active).support
            · have hok : Scurr ⊆ st.active ∧ Scurr.Nonempty :=
                ⟨mem_support_sampleActivePMF_subset hr_st hS,
                  ⟨r, mem_support_sampleActivePMF_root r p hp1 st.active Scurr hS⟩⟩
              rw [dite_eq_left hok]
              exact mul_le_mul_of_nonneg_left
                (claim_med_with hTopt C hw hP_wt hN_min st.subgraph hok.1 hok.2)
                ENNReal.toReal_nonneg
            · have hzero : sampleActivePMF r p hp1 st.active Scurr = 0 := by
                simpa [PMF.mem_support_iff] using hS
              simp [hzero]
        _ ≤ (2 / (p : ℝ)) * Topt.edgeWeightSum w :=
            claim_hard_conditional C hw r hr_st hp0 hp1
        _ = (2 / (p : ℝ)) * optWeight G w h := by rw [hTopt_wt]
    · have hsubsing : Subsingleton V :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hzero_sum :
          ∑ Scurr : Finset V, (sampleActivePMF r p hp1 st.active Scurr).toReal *
            ((mergeStepWith pathGraph nearest st.subgraph st.active Scurr).edgeWeightSum w -
              st.subgraph.edgeWeightSum w) ≤ 0 := by
        refine Finset.sum_nonpos fun Scurr _ => ?_
        by_cases hS : Scurr ∈ (sampleActivePMF r p hp1 st.active).support
        · have hr' : r ∈ Scurr := mem_support_sampleActivePMF_root r p hp1 st.active Scurr hS
          have hdiff_emp : st.active \ Scurr = ∅ := by
            ext u
            simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
            intro _
            rwa [Subsingleton.elim u r]
          have hle := edgeWeightSum_mergeStepWith_sub_le
            pathGraph nearest st.subgraph st.active Scurr hw
          rw [hdiff_emp, Finset.sum_empty] at hle
          exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hle
        · have hzero : sampleActivePMF r p hp1 st.active Scurr = 0 := by
            simpa [PMF.mem_support_iff] using hS
          simp [hzero]
      have hopt_nn : 0 ≤ (2 / (p : ℝ)) * optWeight G w h :=
        mul_nonneg (by positivity) (optWeight_nonneg hG hw)
      linarith
  calc
    ∑ st : RoundState V, (μ st).toReal * _
      ≤ ∑ st : RoundState V, (μ st).toReal * ((2 / (p : ℝ)) * optWeight G w h) := by
        refine Finset.sum_le_sum fun st _ => ?_
        by_cases hst : st ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (hcond_bound st hst) ENNReal.toReal_nonneg
        · have hzero : μ st = 0 := by simpa [PMF.mem_support_iff] using hst
          simp [hzero]
    _ = (∑ st : RoundState V, (μ st).toReal) * ((2 / (p : ℝ)) * optWeight G w h) := by
        rw [← Finset.sum_mul]
    _ = (2 / (p : ℝ)) * optWeight G w h := by
        rw [Cslib.Probability.PMF.sum_toReal, one_mul]

/-- General `(p, R)` expected weight bound for any valid chooser and shortest-path-tree
instantiation of Algorithm 1: `E[w(H)] ≤ (2 * R / p) * OPT_h`. -/
theorem expectedWeight_with_le {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {pathGraph : V → V → SimpleGraph V} {nearest : Finset V → V → V}
    {spt : SimpleGraph V → SimpleGraph V}
    (hP_le : ∀ u v, pathGraph u v ≤ G)
    (hP_dist : ∀ u v, (pathGraph u v).edist u v ≤ h)
    (hP_wt : ∀ u v, (pathGraph u v).edgeWeightSum w ≤ hopDist G w h u v)
    (hN_mem : ∀ S : Finset V, S.Nonempty → ∀ u, nearest S u ∈ S)
    (hN_min : ∀ S : Finset V, S.Nonempty → ∀ u v, v ∈ S →
      hopDist G w h u (nearest S u) ≤ hopDist G w h u v)
    (hspt_le : ∀ H : SimpleGraph V, spt H ≤ H)
    (r : V) {p : ℝ≥0} (hp0 : (0 : ℝ) < (p : ℝ)) (hp1 : p ≤ 1) (R : ℕ) :
    expectedWeight (algStarsWithPMF pathGraph nearest spt r p hp1 R) w ≤
      (2 * (R : ℝ) / (p : ℝ)) * optWeight G w h := by
  classical
  have : Fintype (RoundState V) := Fintype.ofFinite (RoundState V)
  have : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  have hrounds : ∀ k : ℕ,
      expectedRoundWeight (algStarsRoundsWithPMF pathGraph nearest r p hp1 k) w ≤
        (2 * (k : ℝ) / (p : ℝ)) * optWeight G w h := by
    intro k
    induction k with
    | zero =>
      rw [expectedRoundWeight_eq_sum, algStarsRoundsWithPMF_zero]
      have hpure : ∑ st : RoundState V,
          (PMF.pure (⟨⊥, Finset.univ⟩ : RoundState V) st).toReal * st.subgraph.edgeWeightSum w =
          (⊥ : SimpleGraph V).edgeWeightSum w := by
        rw [Finset.sum_eq_single ⟨⊥, Finset.univ⟩]
        · simp
        · intro b _ hb
          simp [PMF.pure_apply, hb]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hpure, edgeWeightSum_bot]
      simp
    | succ k ih =>
      have hstep := expectedRoundWeight_succ_le_with hG hw hP_le hP_dist hP_wt hN_mem hN_min
        r hp0 hp1 k
      have hring : (2 * ((k + 1 : ℕ) : ℝ) / (p : ℝ)) * optWeight G w h =
          (2 * (k : ℝ) / (p : ℝ)) * optWeight G w h + (2 / (p : ℝ)) * optWeight G w h := by
        push_cast
        ring
      linarith
  have hspt_bound :
      expectedWeight (algStarsWithPMF pathGraph nearest spt r p hp1 R) w ≤
        expectedRoundWeight (algStarsRoundsWithPMF pathGraph nearest r p hp1 R) w := by
    rw [expectedWeight_eq_sum, expectedRoundWeight_eq_sum, algStarsWithPMF_eq_map,
      Cslib.Probability.PMF.sum_map_mul]
    refine Finset.sum_le_sum fun st _ => ?_
    exact mul_le_mul_of_nonneg_left (edgeWeightSum_mono (hspt_le st.subgraph) hw)
      ENNReal.toReal_nonneg
  exact hspt_bound.trans (hrounds R)

/-- General `(p, R)` version of Lemma 3.9 for `algStarsPMF`:
`E[w(H)] ≤ (2 * R / p) * OPT_h`. -/
theorem lemma_randstarscost_general {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (r : V)
    {p : ℝ≥0} (hp0 : (0 : ℝ) < (p : ℝ)) (hp1 : p ≤ 1) (R : ℕ) :
    expectedWeight (algStarsPMF G w r h p hp1 R) w ≤
      (2 * (R : ℝ) / (p : ℝ)) * optWeight G w h := by
  rw [algStarsPMF_eq]
  exact expectedWeight_with_le hG hw
    (minHopWalkGraph_le G w h)
    (fun u v => edist_minHopWalkGraph_le (hG.edist_le u v) w)
    (fun u v => edgeWeightSum_minHopWalkGraph_le (hG.edist_le u v) hw)
    (fun _ hS u => nearestSampled_mem hS u)
    (fun _ hS u _ hv => hopDist_nearestSampled_le hS u hv)
    (fun H => bfsForest_le H r)
    r hp0 hp1 R

/-- **Lemma 3.9 (Weight)** (`\label{lemma:randstarscost}`, `main.tex:569–571`):
for `0 < ε ≤ 1`, Algorithm 1 with `R = ⌈3 / ε⌉` rounds and sampling probability `p = n ^ (-ε)`
terminates with expected weight at most `(8 * n ^ ε / ε) * OPT_h`. -/
theorem lemma_randstarscost {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (r : V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    expectedWeight
      (algStarsPMF G w r h (algStarsProb V ε) (algStarsProb_le_one r hε0.le)
        (algStarsRoundCount ε)) w ≤
      (8 * (Fintype.card V : ℝ) ^ ε / ε) * optWeight G w h := by
  have hgen := lemma_randstarscost_general hG hw r
    (algStarsProb_pos r ε) (algStarsProb_le_one r hε0.le) (algStarsRoundCount ε)
  have hprob_eq : ((algStarsProb V ε : ℝ)) = (Fintype.card V : ℝ) ^ (-ε) := algStarsProb_coe V ε
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : Nonempty V := ⟨r⟩
    exact_mod_cast Fintype.card_pos (α := V)
  have hinv : ((Fintype.card V : ℝ) ^ (-ε))⁻¹ = (Fintype.card V : ℝ) ^ ε := by
    rw [Real.rpow_neg hn_pos.le, inv_inv]
  have hcoeff :
      2 * (algStarsRoundCount ε : ℝ) / ((algStarsProb V ε : ℝ)) ≤
        8 * (Fintype.card V : ℝ) ^ ε / ε := by
    rw [hprob_eq, div_eq_mul_inv, hinv]
    have h2R : 2 * (algStarsRoundCount ε : ℝ) ≤ 8 / ε := two_mul_roundCount_le hε0 hε1
    have hpow_nn : 0 ≤ (Fintype.card V : ℝ) ^ ε := Real.rpow_nonneg hn_pos.le ε
    calc
      2 * (algStarsRoundCount ε : ℝ) * (Fintype.card V : ℝ) ^ ε
        ≤ (8 / ε) * (Fintype.card V : ℝ) ^ ε := mul_le_mul_of_nonneg_right h2R hpow_nn
      _ = 8 * (Fintype.card V : ℝ) ^ ε / ε := by ring
  exact hgen.trans (mul_le_mul_of_nonneg_right hcoeff (optWeight_nonneg hG hw))

end ClaimHardAndWeight

end Papers.arxiv_2410_08170
