module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, Sebastian Schubert, "Online
   $b$-Matching with Stochastic Rewards", arXiv:2411.16947, https://arxiv.org/abs/2411.16947.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16947.UpperBoundSOpt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1 and Corollary 1: `(1 - 1/e)` Upper Bound (`arXiv:2411.16947`, §2.2)

This module combines the universal online upper bound (`UpperBoundSBal.lean`) and the `Greedy`
lower bound on `SOpt` (`UpperBoundSOpt.lean`) via vertex splitting to prove:

* `sopt_upperGraph_unit_le_cap`: `SOpt(G_{n·b}^1(q, p)) ≤ SOpt(G_n^b(b·q, p))`.
* **Theorem 1** (`theorem_upper_bound_sopt`): no randomized online algorithm achieves competitive
  ratio strictly greater than `1 - 1/e` against `SOpt`, for any uniform capacity `b ≥ 1`, even
  for equal vanishing edge probabilities.
* **Corollary 1** (`corollary_upper_bound_opt`): the same `1 - 1/e` upper bound against the
  non-stochastic LP benchmark `Opt`.
-/

open scoped Topology
open Filter

public section

namespace Papers.arxiv_2411_16947

/-- Vertex splitting + subgraph reduction (`arXiv:2411.16947`, proof of Theorem 1):
for every `n, b, q ≥ 1` and `p ∈ [0, 1]`,
`SOpt(G_{n·b}^1(q, p)) ≤ SOpt(G_n^b(b·q, p))`. -/
theorem sopt_upperGraph_unit_le_cap (n b q : ℕ) (_hb : 1 ≤ b) (_hq : 1 ≤ q)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (upperGraph (n * b) 1 q p hp).sopt ≤ (upperGraph n b (b * q) p hp).sopt := by
  rw [← (upperGraph n b (b * q) p hp).sopt_vertexSplit b (fun _ ↦ rfl)]
  let G1 := upperGraph (n * b) 1 q p hp
  let Gsplit := (upperGraph n b (b * q) p hp).vertexSplit b
  have hT : (n * b) * q = n * (b * q) := Nat.mul_assoc n b q
  refine csSup_le ⟨(DetOfflineAlg.mk fun _ _ ↦ none).expectedReward G1, ⟨fun _ _ ↦ none⟩, rfl⟩ ?_
  rintro _ ⟨A, rfl⟩
  dsimp only
  let eS : Fin n × Fin b ≃ Fin (n * b) := finProdFinEquiv
  let mapHist : List (Option (Fin n × Fin b) × Bool) → List (Option (Fin (n * b)) × Bool) :=
    fun hist ↦ hist.map fun x ↦ (x.1.map eS, x.2)
  let A' : DetOfflineAlg (Fin n × Fin b) (n * (b * q)) :=
    ⟨fun r hist ↦
      match A.choose (Fin.cast hT.symm r) (mapHist hist) with
      | some u =>
        if u ∈ G1.neighbors (Fin.cast hT.symm r) then some (eS.symm u) else none
      | none => none⟩
  have hmatches (hist : List (Option (Fin n × Fin b) × Bool)) (u : Fin (n * b)) :
      matchesOfHist (mapHist hist) u = matchesOfHist hist (eS.symm u) := by
    induction hist with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, ok⟩
      have hcons1 (x : Option (Fin (n * b)) × Bool) (l : List (Option (Fin (n * b)) × Bool))
          (a : Fin (n * b)) :
          matchesOfHist (x :: l) a = matchesOfHist [x] a + matchesOfHist l a := by
        simpa using matchesOfHist_append [x] l a
      have hcons2 (x : Option (Fin n × Fin b) × Bool) (l : List (Option (Fin n × Fin b) × Bool))
          (a : Fin n × Fin b) :
          matchesOfHist (x :: l) a = matchesOfHist [x] a + matchesOfHist l a := by
        simpa using matchesOfHist_append [x] l a
      simp only [mapHist, List.map_cons]
      rw [hcons1, hcons2, ih]
      congr 1
      cases c with
      | none => simp [matchesOfHist_singleton]
      | some v =>
        have heq : eS v = u ↔ v = eS.symm u := eS.eq_symm_apply.symm
        simp [matchesOfHist_singleton, heq]
  have hedge_sub (r : Fin (n * (b * q))) (u : Fin (n * b))
      (hu : u ∈ G1.neighbors (Fin.cast hT.symm r)) :
      eS.symm u ∈ Gsplit.neighbors r := by
    simp only [G1, upperGraph_neighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.val_cast] at hu
    simp only [Gsplit, BMatchingInstance.vertexSplit_neighbors, upperGraph_neighbors]
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    have hdiv : r.1 / (b * q) = (r.1 / q) / b := by
      rw [Nat.div_div_eq_div_mul, mul_comm q b]
    rw [hdiv]
    have h1 : (r.1 / q) / b ≤ u.1 / b := Nat.div_le_div_right hu
    have h2 : (eS.symm u).1.1 = u.1 / b := by
      simp [eS, finProdFinEquiv]
    omega
  have hdist (t : ℕ) (ht : t ≤ n * (b * q)) :
      (A'.runHistoryDist Gsplit t ht).map mapHist = A.runHistoryDist G1 t (hT.symm ▸ ht) := by
    induction t with
    | zero => simp [mapHist]
    | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      let r : Fin (n * (b * q)) := ⟨t, ht⟩
      let r1 : Fin ((n * b) * q) := Fin.cast hT.symm r
      have hstep_comm (h : List (Option (Fin n × Fin b) × Bool)) :
          (A'.stepPMF Gsplit r h).map mapHist = A.stepPMF G1 r1 (mapHist h) := by
        rw [A'.stepPMF_eq_match, A.stepPMF_eq_match]
        cases hch : A.choose r1 (mapHist h) with
        | none =>
          simp [A', r1, hch, mapHist]
        | some u =>
          by_cases hmem : u ∈ G1.neighbors r1
          · have hmem' : eS.symm u ∈ Gsplit.neighbors r := hedge_sub r u hmem
            have hlt_iff : matchesOfHist h (eS.symm u) < Gsplit.cap (eS.symm u) ↔
                matchesOfHist (mapHist h) u < G1.cap u := by
              rw [hmatches h u]
              rfl
            by_cases hlt : matchesOfHist (mapHist h) u < G1.cap u
            · have hlt' : matchesOfHist h (eS.symm u) < Gsplit.cap (eS.symm u) := hlt_iff.mpr hlt
              have hadm' : admissibleStep Gsplit.cap (Gsplit.neighbors r) (matchesOfHist h)
                  (A'.choose r h) = some (eS.symm u) := by
                simp only [A', r1, hch, hmem, ↓reduceIte]
                exact admissibleStep_some_of_mem hmem' hlt'
              have hadm : admissibleStep G1.cap (G1.neighbors r1) (matchesOfHist (mapHist h))
                  (some u) = some u :=
                admissibleStep_some_of_mem hmem hlt
              rw [hadm', hadm, PMF.map_comp]
              have hprob : bernoulliReal (Gsplit.prob (eS.symm u) r)
                    (Gsplit.prob_mem_Icc (eS.symm u) r) =
                  bernoulliReal (G1.prob u r1) (G1.prob_mem_Icc u r1) := rfl
              rw [hprob]
              congr 1
              ext ok
              simp [mapHist]
            · have hlt' : ¬ matchesOfHist h (eS.symm u) < Gsplit.cap (eS.symm u) :=
                mt hlt_iff.mp hlt
              have hadm' : admissibleStep Gsplit.cap (Gsplit.neighbors r) (matchesOfHist h)
                  (A'.choose r h) = none := by
                simp only [A', r1, hch, hmem, ↓reduceIte]
                exact admissibleStep_some_of_not fun h ↦ hlt' h.2
              have hadm : admissibleStep G1.cap (G1.neighbors r1) (matchesOfHist (mapHist h))
                  (some u) = none :=
                admissibleStep_some_of_not fun h ↦ hlt h.2
              rw [hadm', hadm]
              simp [mapHist]
          · simp [A', r1, hch, hmem, admissibleStep_some, mapHist]
      simp only [DetOfflineAlg.runHistoryDist_succ, PMF.map_bind, ← hprev, PMF.bind_map]
      ext x
      simp only [PMF.bind_apply]
      refine tsum_congr fun h ↦ ?_
      rw [hstep_comm h]
      rfl
  have hEq : A'.expectedReward Gsplit = A.expectedReward G1 := by
    rw [A'.expectedReward_eq_tsum_runHistoryDist, A.expectedReward_eq_tsum_runHistoryDist]
    have hfin : (A'.runHistoryDist Gsplit (n * (b * q)) le_rfl).support.Finite := by
      rw [← A'.edgePMF_map_runHistoryUpTo Gsplit (n * (b * q)) le_rfl, PMF.support_map]
      exact Set.toFinite _
    have hdistT : (A'.runHistoryDist Gsplit (n * (b * q)) le_rfl).map mapHist =
        A.runHistoryDist G1 ((n * b) * q) le_rfl := by
      have hrun_eq : ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ (n * b) * q) (ht₂ : t₂ ≤ (n * b) * q),
          t₁ = t₂ → A.runHistoryDist G1 t₁ ht₁ = A.runHistoryDist G1 t₂ ht₂ := by
        rintro t₁ t₂ ht₁ ht₂ rfl; rfl
      exact (hdist (n * (b * q)) le_rfl).trans (hrun_eq _ le_rfl hT.symm)
    rw [← hdistT, tsum_map_toReal_mul hfin mapHist]
    refine tsum_congr fun h ↦ ?_
    congr 1
    refine Fintype.sum_equiv eS _ _ fun v ↦ ?_
    simp only [Gsplit, G1, BMatchingInstance.vertexSplit_weight, upperGraph_weight,
      one_mul, hmatches h (eS v), Equiv.symm_apply_apply]
  rw [← hEq]
  exact Gsplit.expectedReward_le_sopt A'

/-- **Theorem 1 (`arXiv:2411.16947`, §2.2)**:
For every uniform server capacity `b ≥ 1`, every target competitive ratio `c > 1 - 1/e`, every
probability threshold `p₀ > 0`, and every family of randomized online algorithms
`μ : ∀ n, RandOnlineAlg (Fin n)`, there exists a concrete finite unweighted uniform-capacity-`b`
bipartite instance `G` with equal edge probability `p ∈ (0, p₀]` and `0 < G.sopt` on which
`(μ n).expectedReward G < c * G.sopt`. -/
theorem theorem_upper_bound_sopt {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 1 - Real.exp (-1) < c)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (μ : ∀ n : ℕ, RandOnlineAlg (Fin n)) :
    ∃ (n K : ℕ) (p : ℝ) (G : BMatchingInstance (Fin n) (n * K)),
      1 ≤ n ∧ p ∈ Set.Icc 0 1 ∧ p ∈ Set.Ioc 0 p₀ ∧
      (∀ s, G.cap s = b) ∧ (∀ s, G.weight s = 1) ∧ (∀ s r, G.prob s r = p) ∧
      0 < G.sopt ∧ (μ n).expectedReward G < c * G.sopt := by
  set α : ℝ := 1 - Real.exp (-1)
  have hα_pos : 0 < α := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hc_pos : 0 < c := lt_trans hα_pos hc
  have hgre_nb : Tendsto (fun n : ℕ ↦ greedyExpectedPois (n * b) (n * b) / ((n * b : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hmul : Tendsto (fun n : ℕ ↦ n * b) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_right n hb)⟩
    exact lemma_Gre_tendsto.comp hmul
  have hratio_lim :
      Tendsto (fun n : ℕ ↦
          ((⌈α * (n + 1 : ℝ)⌉₊ : ℝ) / (n : ℝ)) /
            (greedyExpectedPois (n * b) (n * b) / ((n * b : ℕ) : ℝ)))
        atTop (𝓝 α) := by
    have h := tendsto_lemma_sbal_bound.div hgre_nb one_ne_zero
    rw [div_one] at h
    exact h.congr fun _ ↦ rfl
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      ((⌈α * (n + 1 : ℝ)⌉₊ : ℝ) / (n : ℝ)) /
        (greedyExpectedPois (n * b) (n * b) / ((n * b : ℕ) : ℝ)) < c :=
    hratio_lim.eventually (gt_mem_nhds hc)
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < greedyExpectedPois (n * b) (n * b) / ((n * b : ℕ) : ℝ) :=
    hgre_nb.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn_ratio, hn_pos⟩ :=
    ((eventually_ge_atTop 1).and (hev_ratio.and hev_pos)).exists
  have hnb_pos : (0 : ℝ) < ((n * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn1 hb)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hT_pos : 0 < greedyExpectedPois (n * b) (n * b) := by
    have := (lt_div_iff₀ hnb_pos).mp hn_pos
    linarith
  have hstrict_T :
      (⌈α * (n + 1 : ℝ)⌉₊ : ℝ) * (b : ℝ) < c * greedyExpectedPois (n * b) (n * b) := by
    have hgre_pos : 0 < greedyExpectedPois (n * b) (n * b) / ((n * b : ℕ) : ℝ) := by linarith
    have h1 := (div_lt_iff₀ hgre_pos).mp hn_ratio
    have h2 := mul_lt_mul_of_pos_right h1 hnb_pos
    have hEq1 : ((⌈α * (n + 1 : ℝ)⌉₊ : ℝ) / (n : ℝ)) * ((n * b : ℕ) : ℝ) =
        (⌈α * (n + 1 : ℝ)⌉₊ : ℝ) * (b : ℝ) := by
      push_cast; field_simp [hnR_pos.ne']
    have hEq2 : c * (greedyExpectedPois (n * b) (n * b) / ((n * b : ℕ) : ℝ)) *
        ((n * b : ℕ) : ℝ) = c * greedyExpectedPois (n * b) (n * b) := by
      field_simp [hnb_pos.ne']
    linarith
  let pSeq : ℕ → ℝ := fun q ↦ ((q + 1 : ℕ) : ℝ)⁻¹
  have hpSeq_Icc (q : ℕ) : pSeq q ∈ Set.Icc 0 1 :=
    ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
  have hlim_fin :
      Tendsto (fun q : ℕ ↦ c * greedyExpectedFin (n * b) (n * b) (q + 1) (pSeq q) (hpSeq_Icc q))
        atTop (𝓝 (c * greedyExpectedPois (n * b) (n * b))) := by
    have h := (tendsto_greedyExpectedFin (n * b) (n * b) le_rfl).const_mul c
    exact h.congr fun q ↦ by simp [pSeq]
  have hev_fin : ∀ᶠ q : ℕ in atTop,
      (⌈α * (n + 1 : ℝ)⌉₊ : ℝ) * (b : ℝ) <
        c * greedyExpectedFin (n * b) (n * b) (q + 1) (pSeq q) (hpSeq_Icc q) :=
    hlim_fin.eventually (lt_mem_nhds hstrict_T)
  have hlim_pos :
      Tendsto (fun q : ℕ ↦ greedyExpectedFin (n * b) (n * b) (q + 1) (pSeq q) (hpSeq_Icc q))
        atTop (𝓝 (greedyExpectedPois (n * b) (n * b))) :=
    (tendsto_greedyExpectedFin (n * b) (n * b) le_rfl).congr fun q ↦ by simp [pSeq]
  have hev_pos_fin : ∀ᶠ q : ℕ in atTop,
      0 < greedyExpectedFin (n * b) (n * b) (q + 1) (pSeq q) (hpSeq_Icc q) :=
    hlim_pos.eventually (lt_mem_nhds hT_pos)
  have hev_p0 : ∀ᶠ q : ℕ in atTop, pSeq q ≤ p₀ := by
    have hlim_p : Tendsto pSeq atTop (𝓝 0) :=
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun q ↦ by simp [pSeq, one_div]
    exact hlim_p.eventually (Iic_mem_nhds hp₀)
  obtain ⟨q, hq_fin, hq_pos, hq_p0⟩ := (hev_fin.and (hev_pos_fin.and hev_p0)).exists
  let K := b * (q + 1)
  let p := pSeq q
  have hp := hpSeq_Icc q
  have hKp : (K : ℝ) * p = (b : ℝ) := by
    simp only [K, p, pSeq, Nat.cast_mul]
    have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  obtain ⟨σ, hσ⟩ := RandOnlineAlg.exists_expectedReward_le
    (fun σ : Equiv.Perm (Fin n) ↦ permInstance σ (upperGraph n b K p hp))
    (fun A ↦ by
      simpa only [RandOnlineAlg.expectedReward_pure] using
        lemma_online_total_bound hn1 hp hKp (PMF.pure A))
    (μ n)
  let G := permInstance σ (upperGraph n b K p hp)
  have hsopt_ge : greedyExpectedFin (n * b) (n * b) (q + 1) p hp ≤ G.sopt := by
    calc greedyExpectedFin (n * b) (n * b) (q + 1) p hp
        = (greedyAlg (n * b)).expectedReward (upperGraph (n * b) 1 (q + 1) p hp) :=
          greedyExpectedFin_self (n * b) (q + 1) p hp
      _ ≤ (upperGraph (n * b) 1 (q + 1) p hp).sopt :=
          (upperGraph (n * b) 1 (q + 1) p hp).expectedReward_le_sopt _
      _ ≤ (upperGraph n b K p hp).sopt :=
          sopt_upperGraph_unit_le_cap n b (q + 1) hb (Nat.succ_pos q) p hp
      _ = G.sopt := (sopt_permInstance σ _).symm
  refine ⟨n, K, p, G, hn1, hp, ⟨inv_pos.mpr (by positivity), hq_p0⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, lt_of_lt_of_le hq_pos hsopt_ge, ?_⟩
  have hmul_le : c * greedyExpectedFin (n * b) (n * b) (q + 1) p hp ≤ c * G.sopt :=
    mul_le_mul_of_nonneg_left hsopt_ge hc_pos.le
  linarith

/-- **Corollary 1 (`arXiv:2411.16947`, §2.2)**:
No randomized online algorithm achieves competitive ratio strictly greater than `1 - 1/e` against
the non-stochastic benchmark `Opt`, for any uniform server capacity `b ≥ 1`, even for equal
vanishing edge probabilities. -/
theorem corollary_upper_bound_opt {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 1 - Real.exp (-1) < c)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (μ : ∀ n : ℕ, RandOnlineAlg (Fin n)) :
    ∃ (n K : ℕ) (p : ℝ) (G : BMatchingInstance (Fin n) (n * K)),
      1 ≤ n ∧ p ∈ Set.Icc 0 1 ∧ p ∈ Set.Ioc 0 p₀ ∧
      (∀ s, G.cap s = b) ∧ (∀ s, G.weight s = 1) ∧ (∀ s r, G.prob s r = p) ∧
      0 < G.opt ∧ (μ n).expectedReward G < c * G.opt := by
  obtain ⟨n, K, p, G, hn1, hp, hp0, hcap, hwt, hprob, hsopt_pos, hlt⟩ :=
    theorem_upper_bound_sopt hb hc hp₀ μ
  have hc_pos : 0 < c := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hle : G.sopt ≤ G.opt := G.sopt_le_opt
  exact ⟨n, K, p, G, hn1, hp, hp0, hcap, hwt, hprob, lt_of_lt_of_le hsopt_pos hle,
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hle hc_pos.le)⟩

end Papers.arxiv_2411_16947
