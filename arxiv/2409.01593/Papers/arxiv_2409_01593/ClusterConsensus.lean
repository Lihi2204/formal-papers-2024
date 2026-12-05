module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import Papers.arxiv_2409_01593.AuxiliaryLemmas
public import Papers.arxiv_2409_01593.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Cluster Diameter Monotonicity and Consensus

Formalization of Lemma 3 and its full proof from Appendix B in `main.tex`:
1. Single-step and multi-step diameter non-increase for an isolated agent subset
   (`dwStep_diam_le_of_isolated`, `control_diam_antitone_of_isolated`).
2. Asymptotic consensus on an isolated complete subset under infinitely many star-communication
   blocks of length $T \ge 1$ (`control_asymptotic_consensus`).

## Main declarations

* `Papers.arxiv_2409_01593.dwStep_diam_le_of_isolated`: single-step diameter contraction
  $\mathrm{diam}(\mathcal{N}^1, X(t+1)) \le \mathrm{diam}(\mathcal{N}^1, X(t))$ when no edge
  connects $\mathcal{N}^1$ to $\mathcal{N} \setminus \mathcal{N}^1$.
* `Papers.arxiv_2409_01593.control_diam_antitone_of_isolated`: multi-step diameter
  monotonicity along a DW-control trajectory while $\mathcal{N}^1$ remains isolated.
* `Papers.arxiv_2409_01593.control_asymptotic_consensus`: Lemma 3 part (ii), proving
  `AsymptoticConsensus` on $\mathcal{N}^1$ when $\mathcal{N}^1$ remains complete and isolated
  from time $t$ onward and infinitely many blocks $[(k-1)T, kT)$ contain star communications
  centered at some $m_k \in \mathcal{N}^1$.

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Section III.A
`\label{vc}`–`\label{vc_0}`, Appendix B `\label{proof_vc}`):
* Lemma `\label{vc}` part 1 and Appendix B proof part i: `dwStep_diam_le_of_isolated`,
  `control_diam_antitone_of_isolated`.
* Lemma `\label{vc}` part 2, Appendix B `(\ref{vc_3_1})`–`(\ref{vc_8})`:
  `control_asymptotic_consensus`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset

namespace Papers.arxiv_2409_01593

/-! ### 1. Diameter monotonicity for isolated subsets (Lemma 3, part (i)) -/

/-- When there is no edge between `N₁` and `Finset.univ \ N₁`, each agent `k ∈ N₁` updates to a
convex combination of `X k` and `X k'` for some `k' ∈ N₁`. -/
private lemma dwStep_mem_convex_of_isolated {n d : ℕ} {r μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (e : AgentPair n) {X : OpinionState n d} {N₁ : Finset (Fin n)}
    (hiso : ¬ HasEdgeBetween r X N₁ (Finset.univ \ N₁)) {k : Fin n} (hk : k ∈ N₁) :
    ∃ k' ∈ N₁, ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      dwStep r μ e X k = (1 - lam) • X k + lam • X k' := by
  by_cases hk1 : k = e.1.1
  · subst hk1
    rw [dwStep_apply_fst]
    split_ifs with hcond
    · have he2 : e.1.2 ∈ N₁ := by
        by_contra hnot
        apply hiso
        refine ⟨e.1.1, hk, e.1.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, Or.inr ?_⟩
        exact (mem_commEdges_iff r X e.1.2 e.1.1).mpr hcond
      refine ⟨e.1.2, he2, μ e.1.1, (hμ e.1.1).1.le, (hμ e.1.1).2.le, ?_⟩
      module
    · refine ⟨e.1.1, hk, 0, le_rfl, zero_le_one, ?_⟩
      module
  · by_cases hk2 : k = e.1.2
    · subst hk2
      rw [dwStep_apply_snd]
      split_ifs with hcond
      · have he1 : e.1.1 ∈ N₁ := by
          by_contra hnot
          apply hiso
          refine ⟨e.1.2, hk, e.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, Or.inr ?_⟩
          exact (mem_commEdges_iff r X e.1.1 e.1.2).mpr hcond
        refine ⟨e.1.1, he1, μ e.1.2, (hμ e.1.2).1.le, (hμ e.1.2).2.le, ?_⟩
        module
      · refine ⟨e.1.2, hk, 0, le_rfl, zero_le_one, ?_⟩
        module
    · have hnotmem : ¬ memPair k e := by simp [memPair_iff, hk1, hk2]
      rw [dwStep_apply_other r μ e X hnotmem]
      refine ⟨k, hk, 0, le_rfl, zero_le_one, ?_⟩
      module

/-- The distance between two convex combinations of points in `N₁` is bounded by
`clusterDiam X N₁`. -/
private lemma norm_convex_combo_sub_le {n d : ℕ} (X : OpinionState n d) {N₁ : Finset (Fin n)}
    {a a' b b' : Fin n} (ha : a ∈ N₁) (ha' : a' ∈ N₁) (hb : b ∈ N₁) (hb' : b' ∈ N₁)
    {la lb : ℝ} (hla0 : 0 ≤ la) (hla1 : la ≤ 1) (hlb0 : 0 ≤ lb) (hlb1 : lb ≤ 1) :
    ‖((1 - la) • X a + la • X a') - ((1 - lb) • X b + lb • X b')‖ ≤ clusterDiam X N₁ := by
  set D : ℝ := clusterDiam X N₁
  set w1 : ℝ := (1 - la) * (1 - lb)
  set w2 : ℝ := (1 - la) * lb
  set w3 : ℝ := la * (1 - lb)
  set w4 : ℝ := la * lb
  have hw1 : 0 ≤ w1 := mul_nonneg (sub_nonneg.mpr hla1) (sub_nonneg.mpr hlb1)
  have hw2 : 0 ≤ w2 := mul_nonneg (sub_nonneg.mpr hla1) hlb0
  have hw3 : 0 ≤ w3 := mul_nonneg hla0 (sub_nonneg.mpr hlb1)
  have hw4 : 0 ≤ w4 := mul_nonneg hla0 hlb0
  have hwsum : w1 + w2 + w3 + w4 = 1 := by simp only [w1, w2, w3, w4]; ring
  have hvec : ((1 - la) • X a + la • X a') - ((1 - lb) • X b + lb • X b') =
      w1 • (X a - X b) + w2 • (X a - X b') + w3 • (X a' - X b) + w4 • (X a' - X b') := by
    simp only [w1, w2, w3, w4]
    module
  rw [hvec]
  calc ‖w1 • (X a - X b) + w2 • (X a - X b') + w3 • (X a' - X b) + w4 • (X a' - X b')‖
      ≤ ‖w1 • (X a - X b) + w2 • (X a - X b') + w3 • (X a' - X b)‖ +
          ‖w4 • (X a' - X b')‖ := norm_add_le _ _
    _ ≤ ‖w1 • (X a - X b) + w2 • (X a - X b')‖ + ‖w3 • (X a' - X b)‖ +
          ‖w4 • (X a' - X b')‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖w1 • (X a - X b)‖ + ‖w2 • (X a - X b')‖ + ‖w3 • (X a' - X b)‖ +
          ‖w4 • (X a' - X b')‖ := by gcongr; exact norm_add_le _ _
    _ = w1 * ‖X a - X b‖ + w2 * ‖X a - X b'‖ + w3 * ‖X a' - X b‖ + w4 * ‖X a' - X b'‖ := by
          simp only [norm_smul, Real.norm_of_nonneg hw1, Real.norm_of_nonneg hw2,
            Real.norm_of_nonneg hw3, Real.norm_of_nonneg hw4]
    _ ≤ w1 * D + w2 * D + w3 * D + w4 * D := by
          gcongr
          · exact dist_le_clusterDiam X ha hb
          · exact dist_le_clusterDiam X ha hb'
          · exact dist_le_clusterDiam X ha' hb
          · exact dist_le_clusterDiam X ha' hb'
    _ = (w1 + w2 + w3 + w4) * D := by ring
    _ = D := by rw [hwsum, one_mul]

/-- **Lemma 3, part (i)** (single step): if there is no edge between `N₁` and `Finset.univ \ N₁`
at state `X`, then `clusterDiam (dwStep r μ e X) N₁ ≤ clusterDiam X N₁`. -/
theorem dwStep_diam_le_of_isolated {n d : ℕ} {r μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (e : AgentPair n) {X : OpinionState n d} {N₁ : Finset (Fin n)}
    (hiso : ¬ HasEdgeBetween r X N₁ (Finset.univ \ N₁)) :
    clusterDiam (dwStep r μ e X) N₁ ≤ clusterDiam X N₁ := by
  rw [clusterDiam_le_iff _ (clusterDiam_nonneg X N₁)]
  intro a ha b hb
  obtain ⟨a', ha', la, hla0, hla1, hxa⟩ := dwStep_mem_convex_of_isolated hμ e hiso ha
  obtain ⟨b', hb', lb, hlb0, hlb1, hxb⟩ := dwStep_mem_convex_of_isolated hμ e hiso hb
  rw [hxa, hxb]
  exact norm_convex_combo_sub_le X ha ha' hb hb' hla0 hla1 hlb0 hlb1

/-- **Lemma 3, part (i)** (multi-step): if there is no edge between `N₁` and `Finset.univ \ N₁`
during `[t, t')`, then `clusterDiam (dwControlTraj r μ u X₀ t') N₁ ≤
clusterDiam (dwControlTraj r μ u X₀ t) N₁`. -/
theorem control_diam_antitone_of_isolated {n d : ℕ} {r μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (u : ℕ → AgentPair n) (X₀ : OpinionState n d) {N₁ : Finset (Fin n)} {t t' : ℕ}
    (htt' : t ≤ t')
    (hiso : ∀ s, t ≤ s → s < t' →
      ¬ HasEdgeBetween r (dwControlTraj r μ u X₀ s) N₁ (Finset.univ \ N₁)) :
    clusterDiam (dwControlTraj r μ u X₀ t') N₁ ≤ clusterDiam (dwControlTraj r μ u X₀ t) N₁ := by
  induction htt' with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [dwControlTraj_succ]
    refine (dwStep_diam_le_of_isolated hμ (u m) (hiso m hm (Nat.lt_succ_self m))).trans ?_
    exact ih fun s hs hsm ↦ hiso s hs (Nat.lt_succ_of_lt hsm)

/-! ### 2. Matrix representation and asymptotic consensus on complete isolated subsets -/

/-- When `N₁.card ≤ 1`, `clusterDiam X N₁` vanishes identically. -/
private lemma clusterDiam_eq_zero_of_card_le_one {n d : ℕ} (X : OpinionState n d)
    {N₁ : Finset (Fin n)} (hcard : N₁.card ≤ 1) :
    clusterDiam X N₁ = 0 := by
  apply le_antisymm _ (clusterDiam_nonneg X N₁)
  rw [clusterDiam_le_iff X le_rfl]
  intro i hi j hj
  have hij : i = j := Finset.card_le_one.mp hcard i hi j hj
  subst hij
  simp

/-- Restricted single-step transition matrix $P(s) \in \mathbb{R}^{N_1 \times N_1}$ from equations
`(\ref{vc_2})`–`(\ref{vc_3})` of Appendix B. -/
private noncomputable def stepMat {n : ℕ} (μ : Fin n → ℝ) (N₁ : Finset (Fin n))
    (e : AgentPair n) : Matrix { x : Fin n // x ∈ N₁ } { x : Fin n // x ∈ N₁ } ℝ :=
  if e.1.1 ∈ N₁ ∧ e.1.2 ∈ N₁ then
    fun k l ↦
      if k = l then
        if k.1 = e.1.1 then 1 - μ e.1.1
        else if k.1 = e.1.2 then 1 - μ e.1.2
        else 1
      else
        if (k.1 = e.1.1 ∧ l.1 = e.1.2) ∨ (k.1 = e.1.2 ∧ l.1 = e.1.1) then μ k.1
        else 0
  else
    1

private lemma stepMat_pos {n : ℕ} (μ : Fin n → ℝ) (N₁ : Finset (Fin n)) (e : AgentPair n)
    (he : e.1.1 ∈ N₁ ∧ e.1.2 ∈ N₁) (k l : { x : Fin n // x ∈ N₁ }) :
    stepMat μ N₁ e k l =
      if k = l then
        if k.1 = e.1.1 then 1 - μ e.1.1
        else if k.1 = e.1.2 then 1 - μ e.1.2
        else 1
      else
        if (k.1 = e.1.1 ∧ l.1 = e.1.2) ∨ (k.1 = e.1.2 ∧ l.1 = e.1.1) then μ k.1
        else 0 := by
  simp [stepMat, he]

private lemma stepMat_neg {n : ℕ} (μ : Fin n → ℝ) (N₁ : Finset (Fin n)) (e : AgentPair n)
    (he : ¬ (e.1.1 ∈ N₁ ∧ e.1.2 ∈ N₁)) (k l : { x : Fin n // x ∈ N₁ }) :
    stepMat μ N₁ e k l =
      (1 : Matrix { x : Fin n // x ∈ N₁ } { x : Fin n // x ∈ N₁ } ℝ) k l := by
  simp [stepMat, he]

private lemma stepMat_isStochastic {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (N₁ : Finset (Fin n)) (e : AgentPair n) :
    ProbabilityTheory.IsStochasticMatrix (stepMat μ N₁ e) := by
  by_cases he : e.1.1 ∈ N₁ ∧ e.1.2 ∈ N₁
  · rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun k l ↦ ?_, fun k ↦ ?_⟩
    · rw [stepMat_pos μ N₁ e he]
      split_ifs
      · linarith [(hμ e.1.1).2]
      · linarith [(hμ e.1.2).2]
      · exact zero_le_one
      · exact (hμ k.1).1.le
      · exact le_rfl
    · set i₀ : { x : Fin n // x ∈ N₁ } := ⟨e.1.1, he.1⟩
      set j₀ : { x : Fin n // x ∈ N₁ } := ⟨e.1.2, he.2⟩
      have hij : i₀ ≠ j₀ := fun h ↦ e.2.ne (congrArg Subtype.val h)
      by_cases hki : k = i₀
      · subst hki
        have hsum : ∑ l : { x : Fin n // x ∈ N₁ }, stepMat μ N₁ e i₀ l =
            stepMat μ N₁ e i₀ i₀ + stepMat μ N₁ e i₀ j₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
          have hrest : ∑ l ∈ (Finset.univ.erase i₀).erase j₀, stepMat μ N₁ e i₀ l = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hlj : l ≠ j₀ := (Finset.mem_erase.mp hl).1
            have hli : l ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hl1 : l.1 ≠ e.1.1 := fun h ↦ hli (Subtype.ext h)
            have hl2 : l.1 ≠ e.1.2 := fun h ↦ hlj (Subtype.ext h)
            rw [stepMat_pos μ N₁ e he]
            simp [hli.symm, hl1, hl2]
          rw [hrest, add_zero]
        rw [hsum, stepMat_pos μ N₁ e he, stepMat_pos μ N₁ e he]
        simp [i₀, j₀, hij, e.2.ne]
      · by_cases hkj : k = j₀
        · subst hkj
          have hsum : ∑ l : { x : Fin n // x ∈ N₁ }, stepMat μ N₁ e j₀ l =
              stepMat μ N₁ e j₀ j₀ + stepMat μ N₁ e j₀ i₀ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase j₀).erase i₀, stepMat μ N₁ e j₀ l = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hli : l ≠ i₀ := (Finset.mem_erase.mp hl).1
              have hlj : l ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have hl1 : l.1 ≠ e.1.1 := fun h ↦ hli (Subtype.ext h)
              have hl2 : l.1 ≠ e.1.2 := fun h ↦ hlj (Subtype.ext h)
              rw [stepMat_pos μ N₁ e he]
              simp [hlj.symm, hl1, hl2]
            rw [hrest, add_zero]
          rw [hsum, stepMat_pos μ N₁ e he, stepMat_pos μ N₁ e he]
          simp [i₀, j₀, hij.symm, e.2.ne']
        · have hk1 : k.1 ≠ e.1.1 := fun h ↦ hki (Subtype.ext h)
          have hk2 : k.1 ≠ e.1.2 := fun h ↦ hkj (Subtype.ext h)
          rw [Finset.sum_eq_single k]
          · rw [stepMat_pos μ N₁ e he]; simp [hk1, hk2]
          · intro l _ hlk
            rw [stepMat_pos μ N₁ e he]; simp [hlk.symm, hk1, hk2]
          · intro hk_not; exact absurd (Finset.mem_univ k) hk_not
  · have heq1 : stepMat μ N₁ e = 1 := by ext k l; exact stepMat_neg μ N₁ e he k l
    rw [heq1]
    exact ProbabilityTheory.isStochasticMatrix_one

private lemma stepMat_diag_ge {n : ℕ} [NeZero n] {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (N₁ : Finset (Fin n)) (e : AgentPair n) (k : { x : Fin n // x ∈ N₁ }) :
    1 - muMax μ ≤ stepMat μ N₁ e k k := by
  have hi₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hmax_pos : 0 < muMax μ := (hμ hi₀).1.trans_le (le_muMax μ hi₀)
  by_cases he : e.1.1 ∈ N₁ ∧ e.1.2 ∈ N₁
  · rw [stepMat_pos μ N₁ e he, ite_eq_left rfl]
    split_ifs
    · linarith [le_muMax μ e.1.1]
    · linarith [le_muMax μ e.1.2]
    · linarith
  · rw [stepMat_neg μ N₁ e he, Matrix.one_apply_eq]
    linarith

private lemma stepMat_mul_state {n d : ℕ} {r μ : Fin n → ℝ} (e : AgentPair n)
    {X : OpinionState n d} {N₁ : Finset (Fin n)}
    (hcomp : IsCompleteSubset r X N₁)
    (hiso : ¬ HasEdgeBetween r X N₁ (Finset.univ \ N₁))
    (k : { x : Fin n // x ∈ N₁ }) :
    dwStep r μ e X k.1 = ∑ l : { x : Fin n // x ∈ N₁ }, stepMat μ N₁ e k l • X l.1 := by
  by_cases he : e.1.1 ∈ N₁ ∧ e.1.2 ∈ N₁
  · set i₀ : { x : Fin n // x ∈ N₁ } := ⟨e.1.1, he.1⟩
    set j₀ : { x : Fin n // x ∈ N₁ } := ⟨e.1.2, he.2⟩
    have hij : i₀ ≠ j₀ := fun h ↦ e.2.ne (congrArg Subtype.val h)
    have hbidir := hcomp.2 e.1.1 he.1 e.1.2 he.2 e.2.ne
    have h12 : ‖X e.1.1 - X e.1.2‖ ≤ r e.1.2 := (mem_commEdges_iff r X e.1.1 e.1.2).mp hbidir.1
    have h21 : ‖X e.1.2 - X e.1.1‖ ≤ r e.1.1 := (mem_commEdges_iff r X e.1.2 e.1.1).mp hbidir.2
    by_cases hki : k = i₀
    · subst hki
      have hsum : ∑ l : { x : Fin n // x ∈ N₁ }, stepMat μ N₁ e i₀ l • X l.1 =
          stepMat μ N₁ e i₀ i₀ • X i₀.1 + stepMat μ N₁ e i₀ j₀ • X j₀.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase i₀).erase j₀, stepMat μ N₁ e i₀ l • X l.1 = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlj : l ≠ j₀ := (Finset.mem_erase.mp hl).1
          have hli : l ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hl1 : l.1 ≠ e.1.1 := fun h ↦ hli (Subtype.ext h)
          have hl2 : l.1 ≠ e.1.2 := fun h ↦ hlj (Subtype.ext h)
          rw [stepMat_pos μ N₁ e he]
          simp [hli.symm, hl1, hl2]
        rw [hrest, add_zero]
      rw [hsum, stepMat_pos μ N₁ e he, stepMat_pos μ N₁ e he]
      simp [i₀, j₀, dwStep_apply_fst, h21, hij, e.2.ne]
      module
    · by_cases hkj : k = j₀
      · subst hkj
        have hsum : ∑ l : { x : Fin n // x ∈ N₁ }, stepMat μ N₁ e j₀ l • X l.1 =
            stepMat μ N₁ e j₀ j₀ • X j₀.1 + stepMat μ N₁ e j₀ i₀ • X i₀.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)]
          have hrest :
              ∑ l ∈ (Finset.univ.erase j₀).erase i₀, stepMat μ N₁ e j₀ l • X l.1 = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hli : l ≠ i₀ := (Finset.mem_erase.mp hl).1
            have hlj : l ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hl1 : l.1 ≠ e.1.1 := fun h ↦ hli (Subtype.ext h)
            have hl2 : l.1 ≠ e.1.2 := fun h ↦ hlj (Subtype.ext h)
            rw [stepMat_pos μ N₁ e he]
            simp [hlj.symm, hl1, hl2]
          rw [hrest, add_zero]
        rw [hsum, stepMat_pos μ N₁ e he, stepMat_pos μ N₁ e he]
        simp [i₀, j₀, dwStep_apply_snd, h12, hij.symm, e.2.ne']
        module
      · have hk1 : k.1 ≠ e.1.1 := fun h ↦ hki (Subtype.ext h)
        have hk2 : k.1 ≠ e.1.2 := fun h ↦ hkj (Subtype.ext h)
        have hnotmem : ¬ memPair k.1 e := by simp [memPair_iff, hk1, hk2]
        rw [dwStep_apply_other r μ e X hnotmem, Finset.sum_eq_single k]
        · rw [stepMat_pos μ N₁ e he]; simp [hk1, hk2]
        · intro l _ hlk
          rw [stepMat_pos μ N₁ e he]; simp [hlk.symm, hk1, hk2]
        · intro hk_not; exact absurd (Finset.mem_univ k) hk_not
  · have hsum1 : ∑ l : { x : Fin n // x ∈ N₁ }, stepMat μ N₁ e k l • X l.1 = X k.1 := by
      simp_rw [stepMat_neg μ N₁ e he, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      simp
    rw [hsum1]
    by_cases hk1 : k.1 = e.1.1
    · have he2 : e.1.2 ∉ N₁ := fun h2 ↦ he ⟨hk1 ▸ k.2, h2⟩
      have hno : ¬ ‖X e.1.2 - X e.1.1‖ ≤ r e.1.1 := by
        intro hcond
        apply hiso
        refine ⟨k.1, k.2, e.1.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he2⟩, Or.inr ?_⟩
        rw [hk1]
        exact (mem_commEdges_iff r X e.1.2 e.1.1).mpr hcond
      rw [hk1, dwStep_apply_fst, ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
    · by_cases hk2 : k.1 = e.1.2
      · have he1 : e.1.1 ∉ N₁ := fun h1 ↦ he ⟨h1, hk2 ▸ k.2⟩
        have hno : ¬ ‖X e.1.1 - X e.1.2‖ ≤ r e.1.2 := by
          intro hcond
          apply hiso
          refine ⟨k.1, k.2, e.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he1⟩, Or.inr ?_⟩
          rw [hk2]
          exact (mem_commEdges_iff r X e.1.1 e.1.2).mpr hcond
        rw [hk2, dwStep_apply_snd, ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
      · have hnotmem : ¬ memPair k.1 e := by simp [memPair_iff, hk1, hk2]
        exact dwStep_apply_other r μ e X hnotmem

private lemma stepMat_unorderedPair_offdiag {n : ℕ} (μ : Fin n → ℝ) (N₁ : Finset (Fin n))
    {l m : Fin n} (hl : l ∈ N₁) (hm : m ∈ N₁) (hlm : l ≠ m) :
    stepMat μ N₁ (unorderedPair l m hlm) ⟨l, hl⟩ ⟨m, hm⟩ = μ l := by
  by_cases hlt : l < m
  · simp [stepMat, unorderedPair_def, hlt, hl, hm, hlm]
  · simp [stepMat, unorderedPair_def, hlt, hl, hm, hlm]

private lemma stepMat_unorderedPair_diag {n : ℕ} (μ : Fin n → ℝ) (N₁ : Finset (Fin n))
    {l m : Fin n} (hl : l ∈ N₁) (hm : m ∈ N₁) (hlm : l ≠ m) :
    stepMat μ N₁ (unorderedPair l m hlm) ⟨m, hm⟩ ⟨m, hm⟩ = 1 - μ m := by
  by_cases hlt : l < m
  · simp [stepMat, unorderedPair_def, hlt, hl, hm, hlm.symm]
  · simp [stepMat, unorderedPair_def, hlt, hl, hm]

private lemma isStochasticMatrix_mul {S : Type*} [Fintype S]
    {A B : Matrix S S ℝ} (hA : ProbabilityTheory.IsStochasticMatrix A)
    (hB : ProbabilityTheory.IsStochasticMatrix B) :
    ProbabilityTheory.IsStochasticMatrix (A * B) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff] at hA hB ⊢
  refine ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (hB.1 k j), fun i ↦ ?_⟩
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB.2, mul_one]
  exact hA.2 i

private lemma matProd_stepMat_isStochastic {n : ℕ} {μ : Fin n → ℝ} (hμ : ValidWeights μ)
    (N₁ : Finset (Fin n)) (u : ℕ → AgentPair n) (start m : ℕ) :
    ProbabilityTheory.IsStochasticMatrix
      (matProd (fun j ↦ stepMat μ N₁ (u (start + j))) m) := by
  induction m with
  | zero => exact ProbabilityTheory.isStochasticMatrix_one
  | succ m ih => exact isStochasticMatrix_mul (stepMat_isStochastic hμ N₁ _) ih

private lemma dwControlTraj_add_eq_matProd {n d : ℕ} {r μ : Fin n → ℝ}
    (u : ℕ → AgentPair n) (X₀ : OpinionState n d) {N₁ : Finset (Fin n)} {t start : ℕ}
    (hstart : t ≤ start)
    (hcomp : ∀ s ≥ t, IsCompleteSubset r (dwControlTraj r μ u X₀ s) N₁)
    (hiso : ∀ s ≥ t, ¬ HasEdgeBetween r (dwControlTraj r μ u X₀ s) N₁ (Finset.univ \ N₁))
    (m : ℕ) (k : { x : Fin n // x ∈ N₁ }) :
    dwControlTraj r μ u X₀ (start + m) k.1 =
      ∑ l : { x : Fin n // x ∈ N₁ },
        matProd (fun j ↦ stepMat μ N₁ (u (start + j))) m k l •
          dwControlTraj r μ u X₀ start l.1 := by
  induction m generalizing k with
  | zero =>
    simp [matProd_zero, Matrix.one_apply, ite_smul, zero_smul]
  | succ m ih =>
    have hs : t ≤ start + m := le_add_right hstart
    rw [← Nat.add_assoc, dwControlTraj_succ,
      stepMat_mul_state (u (start + m)) (hcomp (start + m) hs) (hiso (start + m) hs) k]
    simp_rw [ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [matProd_succ, Matrix.mul_apply, Finset.sum_smul]

private lemma rowOscillation_stateSub_eq_clusterDiam {n d : ℕ} (X : OpinionState n d)
    (N₁ : Finset (Fin n)) :
    rowOscillation (fun k : { x : Fin n // x ∈ N₁ } ↦ X k.1) = clusterDiam X N₁ := by
  apply le_antisymm
  · rw [rowOscillation_le_iff _ (clusterDiam_nonneg X N₁)]
    intro a b
    exact dist_le_clusterDiam X a.2 b.2
  · rw [clusterDiam_le_iff _ (rowOscillation_nonneg _)]
    intro i hi j hj
    exact norm_sub_le_rowOscillation (fun k : { x : Fin n // x ∈ N₁ } ↦ X k.1) ⟨i, hi⟩ ⟨j, hj⟩

/-- Across any good block `[(k - 1) * T, k * T)` with `(k - 1) * T ≥ t` on a complete isolated
subset `N₁` of size `≥ 2`, the cluster diameter contracts by at least `1 - δ'`. -/
private lemma block_diam_contraction {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ) (u : ℕ → AgentPair n) (X₀ : OpinionState n d)
    {N₁ : Finset (Fin n)} (hcard : 2 ≤ N₁.card) {T t k : ℕ}
    (hT : 1 ≤ T) (hk : 1 ≤ k) (hkt : t ≤ (k - 1) * T)
    (hcomp : ∀ s ≥ t, IsCompleteSubset r (dwControlTraj r μ u X₀ s) N₁)
    (hiso : ∀ s ≥ t, ¬ HasEdgeBetween r (dwControlTraj r μ u X₀ s) N₁ (Finset.univ \ N₁))
    {m_k : Fin n} (hm_k : m_k ∈ N₁)
    (hblock : ∀ l ∈ N₁, (hlm : l ≠ m_k) →
      ∃ s ∈ Finset.Ico ((k - 1) * T) (k * T), u s = unorderedPair l m_k hlm) :
    clusterDiam (dwControlTraj r μ u X₀ (k * T)) N₁ ≤
      (1 - min ((1 - muMax μ) ^ (T - 1) * muMin μ) ((1 - muMax μ) ^ T)) *
        clusterDiam (dwControlTraj r μ u X₀ ((k - 1) * T)) N₁ := by
  set start : ℕ := (k - 1) * T
  set A : ℕ → Matrix { x : Fin n // x ∈ N₁ } { x : Fin n // x ∈ N₁ } ℝ :=
    fun j ↦ stepMat μ N₁ (u (start + j))
  set Φ : Matrix { x : Fin n // x ∈ N₁ } { x : Fin n // x ∈ N₁ } ℝ := matProd A T
  set η : ℝ := 1 - muMax μ
  have hη_pos : 0 < η := sub_pos.mpr (muMax_lt_one hμ)
  have hnonneg : ∀ j < T, ∀ a b : { x : Fin n // x ∈ N₁ }, 0 ≤ A j a b :=
    fun j _ a b ↦ (stepMat_isStochastic hμ N₁ (u (start + j))).nonneg a b
  have hdiag : ∀ j < T, ∀ a : { x : Fin n // x ∈ N₁ }, η ≤ A j a a :=
    fun j _ a ↦ stepMat_diag_ge hμ N₁ (u (start + j)) a
  have hkT : k * T = start + T := by
    calc k * T = ((k - 1) + 1) * T := by congr 1; omega
      _ = start + T := by simp only [start, Nat.add_mul, one_mul]
  set m' : { x : Fin n // x ∈ N₁ } := ⟨m_k, hm_k⟩
  set δ' : ℝ := min (η ^ (T - 1) * muMin μ) (η ^ T)
  have hcol : ∀ l' : { x : Fin n // x ∈ N₁ }, δ' ≤ Φ l' m' := by
    intro l'
    by_cases hlm' : l' = m'
    · subst hlm'
      have hex : ∃ a ∈ N₁, a ≠ m_k := by
        by_contra hall
        push Not at hall
        have hsub : N₁ ⊆ {m_k} := fun a ha ↦ Finset.mem_singleton.mpr (hall a ha)
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton m_k).le
        omega
      obtain ⟨a, ha, ham⟩ := hex
      obtain ⟨s, hs_ico, hs_eq⟩ := hblock a ha ham
      rw [Finset.mem_Ico] at hs_ico
      set j : ℕ := s - start
      have hj_lt : j < T := by omega
      have hstart_j : start + j = s := by omega
      have hA_diag : A j m' m' = 1 - μ m_k := by
        simp only [A, hstart_j, hs_eq, m']
        exact stepMat_unorderedPair_diag μ N₁ ha hm_k ham
      have hΦ_ge : η ^ (T - 1) * (1 - μ m_k) ≤ Φ m' m' := by
        rw [← hA_diag]
        exact diag_pos_matProd_entry_ge hη_pos.le hnonneg hdiag hj_lt m' m'
      have hμ_le : η ≤ 1 - μ m_k := sub_le_sub_left (le_muMax μ m_k) 1
      have hpow : η ^ T = η ^ (T - 1) * η := by
        conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ]
      refine (min_le_right _ _).trans (le_trans ?_ hΦ_ge)
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hμ_le (pow_nonneg hη_pos.le _)
    · have hlm : l'.1 ≠ m_k := fun h ↦ hlm' (Subtype.ext h)
      obtain ⟨s, hs_ico, hs_eq⟩ := hblock l'.1 l'.2 hlm
      rw [Finset.mem_Ico] at hs_ico
      set j : ℕ := s - start
      have hj_lt : j < T := by omega
      have hstart_j : start + j = s := by omega
      have hA_off : A j l' m' = μ l'.1 := by
        simp only [A, hstart_j, hs_eq, m']
        exact stepMat_unorderedPair_offdiag μ N₁ l'.2 hm_k hlm
      have hΦ_ge : η ^ (T - 1) * μ l'.1 ≤ Φ l' m' := by
        rw [← hA_off]
        exact diag_pos_matProd_entry_ge hη_pos.le hnonneg hdiag hj_lt l' m'
      refine (min_le_left _ _).trans (le_trans ?_ hΦ_ge)
      exact mul_le_mul_of_nonneg_left (muMin_le μ l'.1) (pow_nonneg hη_pos.le _)
  have hΦ_stoch : ProbabilityTheory.IsStochasticMatrix Φ :=
    matProd_stepMat_isStochastic hμ N₁ u start T
  have hδ'_pair : ∀ h l : { x : Fin n // x ∈ N₁ },
      δ' ≤ ∑ m : { x : Fin n // x ∈ N₁ }, min (Φ h m) (Φ l m) := by
    intro h l
    refine (le_min (hcol h) (hcol l)).trans ?_
    exact Finset.single_le_sum (fun m _ ↦ le_min (hΦ_stoch.nonneg h m) (hΦ_stoch.nonneg l m))
      (Finset.mem_univ m')
  have hstate_eq :
      (fun a : { x : Fin n // x ∈ N₁ } ↦ dwControlTraj r μ u X₀ (k * T) a.1) =
        fun a ↦ ∑ l : { x : Fin n // x ∈ N₁ },
          Φ a l • dwControlTraj r μ u X₀ start l.1 := by
    funext a
    rw [hkT]
    exact dwControlTraj_add_eq_matProd u X₀ hkt hcomp hiso T a
  rw [← rowOscillation_stateSub_eq_clusterDiam, ← rowOscillation_stateSub_eq_clusterDiam,
    hstate_eq]
  exact dobrushin_contraction_of_min_col hΦ_stoch hδ'_pair _

/-- **Lemma 3, part (ii)**: if `N₁` remains a complete subset with
no edges to `Finset.univ \ N₁` from time `t` onward, and infinitely many blocks
`[(k - 1) * T, k * T)` contain star communications centered at some `m_k ∈ N₁`, then asymptotic
consensus is reached on `N₁`. -/
theorem control_asymptotic_consensus {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ)
    (u : ℕ → AgentPair n) (X₀ : OpinionState n d)
    {N₁ : Finset (Fin n)} {T t : ℕ} (hT : 1 ≤ T)
    (hcomp : ∀ s ≥ t, IsCompleteSubset r (dwControlTraj r μ u X₀ s) N₁)
    (hiso : ∀ s ≥ t, ¬ HasEdgeBetween r (dwControlTraj r μ u X₀ s) N₁ (Finset.univ \ N₁))
    (hcomm : ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m_k ∈ N₁,
      ∀ l ∈ N₁, (hlm : l ≠ m_k) →
        ∃ s ∈ Finset.Ico ((k - 1) * T) (k * T), u s = unorderedPair l m_k hlm) :
    AsymptoticConsensus (dwControlTraj r μ u X₀) N₁ := by
  rw [asymptoticConsensus_iff]
  by_cases hcard : N₁.card ≤ 1
  · have hzero : (fun s ↦ clusterDiam (dwControlTraj r μ u X₀ s) N₁) = fun _ ↦ 0 :=
      funext fun s ↦ clusterDiam_eq_zero_of_card_le_one _ hcard
    rw [hzero]
    exact tendsto_const_nhds
  · push Not at hcard
    set D : ℕ → ℝ := fun s ↦ clusterDiam (dwControlTraj r μ u X₀ s) N₁
    have hD_anti : ∀ {s₁ s₂ : ℕ}, t ≤ s₁ → s₁ ≤ s₂ → D s₂ ≤ D s₁ := fun hs₁ hs₁₂ ↦
      control_diam_antitone_of_isolated hμ u X₀ hs₁₂ fun s hs _ ↦ hiso s (hs₁.trans hs)
    set η : ℝ := 1 - muMax μ
    set δ' : ℝ := min (η ^ (T - 1) * muMin μ) (η ^ T)
    set q : ℝ := 1 - δ'
    have hη_pos : 0 < η := sub_pos.mpr (muMax_lt_one hμ)
    have hη_lt_one : η < 1 := by
      have hi₀ : Fin n := ⟨0, NeZero.pos n⟩
      have hmax_pos : 0 < muMax μ := (hμ hi₀).1.trans_le (le_muMax μ hi₀)
      linarith
    have hδ'_pos : 0 < δ' :=
      lt_min (mul_pos (pow_pos hη_pos _) (muMin_pos hμ)) (pow_pos hη_pos _)
    have hδ'_le_one : δ' ≤ 1 :=
      (min_le_right _ _).trans (pow_le_one₀ hη_pos.le hη_lt_one.le)
    have hq_nonneg : 0 ≤ q := sub_nonneg.mpr hδ'_le_one
    have hq_lt_one : q < 1 := sub_lt_self 1 hδ'_pos
    have hgood : ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ (t ≤ (k - 1) * T → D (k * T) ≤ q * D ((k - 1) * T)) := by
      intro K
      obtain ⟨k, hkK, hk1, m_k, hm_k, hblock⟩ := hcomm K
      exact ⟨k, hkK, hk1, fun hkt ↦
        block_diam_contraction hμ u X₀ hcard hT hk1 hkt hcomp hiso hm_k hblock⟩
    let stepIdx : ℕ → ℕ := Nat.rec
      (Classical.choose (hgood (t + 1)))
      (fun _ prev ↦ Classical.choose (hgood (prev + 1)))
    have hstep0_ge : t + 1 ≤ stepIdx 0 := (Classical.choose_spec (hgood (t + 1))).1
    have hstep_succ_ge : ∀ m : ℕ, stepIdx m + 1 ≤ stepIdx (m + 1) :=
      fun m ↦ (Classical.choose_spec (hgood (stepIdx m + 1))).1
    have hstep_pos : ∀ m : ℕ, 1 ≤ stepIdx m := by
      intro m
      cases m with
      | zero => exact (Classical.choose_spec (hgood (t + 1))).2.1
      | succ m => exact (Classical.choose_spec (hgood (stepIdx m + 1))).2.1
    have hstep_decay : ∀ m : ℕ,
        t ≤ (stepIdx m - 1) * T → D (stepIdx m * T) ≤ q * D ((stepIdx m - 1) * T) := by
      intro m
      cases m with
      | zero => exact (Classical.choose_spec (hgood (t + 1))).2.2
      | succ m => exact (Classical.choose_spec (hgood (stepIdx m + 1))).2.2
    have hstep_start_ge_t : ∀ m : ℕ, t ≤ (stepIdx m - 1) * T := by
      intro m
      induction m with
      | zero =>
        calc t = t * 1 := (mul_one t).symm
          _ ≤ (stepIdx 0 - 1) * T := Nat.mul_le_mul (by omega) hT
      | succ m ih =>
        have h1 : stepIdx m + 1 ≤ stepIdx (m + 1) := hstep_succ_ge m
        have h2 : stepIdx m - 1 ≤ stepIdx (m + 1) - 1 := by omega
        exact ih.trans (Nat.mul_le_mul_right T h2)
    have hgeom : ∀ m : ℕ, D (stepIdx m * T) ≤ q ^ (m + 1) * D t := by
      intro m
      induction m with
      | zero =>
        have hstart : t ≤ (stepIdx 0 - 1) * T := hstep_start_ge_t 0
        calc D (stepIdx 0 * T) ≤ q * D ((stepIdx 0 - 1) * T) := hstep_decay 0 hstart
          _ ≤ q * D t := mul_le_mul_of_nonneg_left (hD_anti le_rfl hstart) hq_nonneg
          _ = q ^ 1 * D t := by ring
      | succ m ih =>
        have h1 : stepIdx m + 1 ≤ stepIdx (m + 1) := hstep_succ_ge m
        have hle_start : stepIdx m * T ≤ (stepIdx (m + 1) - 1) * T :=
          Nat.mul_le_mul_right T (by omega)
        have hstart_t : t ≤ stepIdx m * T :=
          (hstep_start_ge_t m).trans (Nat.mul_le_mul_right T (Nat.sub_le _ _))
        have hstart_next : t ≤ (stepIdx (m + 1) - 1) * T := hstep_start_ge_t (m + 1)
        calc D (stepIdx (m + 1) * T)
            ≤ q * D ((stepIdx (m + 1) - 1) * T) := hstep_decay (m + 1) hstart_next
          _ ≤ q * D (stepIdx m * T) :=
              mul_le_mul_of_nonneg_left (hD_anti hstart_t hle_start) hq_nonneg
          _ ≤ q * (q ^ (m + 1) * D t) := mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = q ^ (m + 2) * D t := by ring
    have htend_rhs : Tendsto (fun m : ℕ ↦ q ^ (m + 1) * D t) atTop (𝓝 0) := by
      have hp : Tendsto (fun m : ℕ ↦ q ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
      have hp1 : Tendsto (fun m : ℕ ↦ q ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr hp
      simpa using hp1.mul_const (D t)
    rw [Metric.tendsto_atTop] at htend_rhs ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := htend_rhs ε hε
    refine ⟨stepIdx M * T, fun s hs ↦ ?_⟩
    have hS0_t : t ≤ stepIdx M * T :=
      (hstep_start_ge_t M).trans (Nat.mul_le_mul_right T (Nat.sub_le _ _))
    have hDs_nonneg : 0 ≤ D s := clusterDiam_nonneg _ _
    have hDs_le : D s ≤ q ^ (M + 1) * D t := (hD_anti hS0_t hs).trans (hgeom M)
    have hM_lt : q ^ (M + 1) * D t < ε := by
      have h := hM M le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg hq_nonneg _) (clusterDiam_nonneg _ _))] at h
      exact h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hDs_nonneg]
    exact hDs_le.trans_lt hM_lt

end Papers.arxiv_2409_01593
