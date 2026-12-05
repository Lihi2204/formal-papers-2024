module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiranjib Mukherjee, Konstantin Recke,
   "Coarse embeddability, $L^1$-compression and Percolations on General Graphs",
   arXiv:2406.04222, https://arxiv.org/abs/2406.04222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04222.PoissonPercolation

import Mathlib.MeasureTheory.Measure.Count

/-!
# Percolation Characterizations of Coarse Embeddability and General Connectivity Decay

Percolation characterizations of coarse embeddability into a Hilbert space for locally finite
connected graphs and finitely generated groups, universal FKG connectivity decay on infinite
locally finite connected graphs, finite-graph sharpness, and explicit Cayley-graph witnesses on
`Multiplicative ℤ` for `arXiv:2406.04222v4` ("Coarse embeddability, $L^1$-compression and
Percolations on General Graphs" by Chiranjib Mukherjee and Konstantin Recke), proved under
standard Lean axioms.

## Main declarations
- `theorem_Coarse_Embeddability_fkg`, `theorem_Coarse_Embeddability`, `theorem_CE`.
- `cor_CE_groups`, `cor_CE_groups_forall`, `cor_CE_groups_exists`,
  `cor_CE_groups_forall_iff_exists`.
- `VanishesAtInfinity.hasConnectivityDecay`, `prop_GeneralDecay`, `not_prop_GeneralDecay_of_finite`.
- `graphAdmitsHilbertCoarseEmbedding_multiplicativeInt`,
  `groupAdmitsHilbertCoarseEmbedding_multiplicativeInt`,
  `multiplicativeInt_theorem_CE_witness`, `multiplicativeInt_cor_CE_groups_witness`,
  `multiplicativeInt_prop_GeneralDecay_witness`, `multiplicativeInt_fkg_percolation_witness`.

## Source correspondence
- `General_percolation.tex` (`20 October, 2026`):
  - `\label{theorem-CE}`, `\label{theorem-Coarse-Embeddability}`, `\label{equ-TPFvanishing}`:
    `theorem_Coarse_Embeddability_fkg`, `theorem_Coarse_Embeddability`, `theorem_CE`.
  - `\label{cor-CE-groups}`: `cor_CE_groups`, `cor_CE_groups_forall`, `cor_CE_groups_exists`,
    `cor_CE_groups_forall_iff_exists`.
  - `\label{prop-GeneralDecay}`, `\label{section-ClosingRemarks}` (F): `prop_GeneralDecay`,
    `not_prop_GeneralDecay_of_finite`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_04222

universe u

/-! ### 1. Coarse Embeddability into a Hilbert Space for Graphs -/

section GraphCoarseEmbeddability

/-- Forward implication of the coarse-embeddability characterization strengthened with positive
associations: if a locally finite connected graph $G$ admits a coarse embedding into a Hilbert
space, then for every $p < 1$ there exists a general bond percolation $P$ on $G$ satisfying
`HasMarginalsGt G P p`, `SatisfiesFKG G P`, and `VanishesAtInfinity G P`. -/
theorem theorem_Coarse_Embeddability_fkg {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) (hEmb : GraphAdmitsHilbertCoarseEmbedding G hG) :
    ∀ p : ℝ, p < 1 → ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P),
      HasMarginalsGt G P p ∧ SatisfiesFKG G P ∧ VanishesAtInfinity G P := by
  intro p hp
  obtain ⟨k, ρ₁, ρ₂, hk, _, hρ₂_mono, _, _, hρ₁_tend, hb⟩ := hEmb.exists_cnd_nonneg
  let M : ℝ := Real.sqrt (ρ₂ 1) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ Real.sqrt (ρ₂ 1) := Real.sqrt_nonneg _
    linarith
  let p₀ : ℝ := max p (1 / 2)
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le (by norm_num) (le_max_right p (1 / 2))
  have hp₀_lt_one : p₀ < 1 := max_lt hp (by norm_num)
  have hlog_neg : Real.log p₀ < 0 := Real.log_neg hp₀_pos hp₀_lt_one
  let t : ℝ := (-Real.log p₀) / (2 * M)
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hlog_neg) (by positivity)
  obtain ⟨P, hProb, hFKG, hMargEq, hTPF, _⟩ :=
    prop_GeneralConstruction_of_pos G hG hk ht_pos
  refine ⟨P, hProb, hasMarginalsGt_iff.mpr fun e ↦ ?_, hFKG, ?_⟩
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [hMargEq u v hs]
      have hadj : G.Adj u v := G.mem_edgeSet.mp hs
      have hd_le : (G.dist u v : ℝ) ≤ 1 := by
        exact_mod_cast SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
      have hkuv_le : Real.sqrt (k u v) ≤ M := by
        have hk_le : k u v ≤ ρ₂ 1 := (hb u v).2.trans (hρ₂_mono hd_le)
        have hsq_le : Real.sqrt (k u v) ≤ Real.sqrt (ρ₂ 1) := Real.sqrt_le_sqrt hk_le
        dsimp [M]; linarith
      have hmul_le : t * Real.sqrt (k u v) ≤ (-Real.log p₀) / 2 := by
        calc t * Real.sqrt (k u v)
            ≤ t * M := mul_le_mul_of_nonneg_left hkuv_le ht_pos.le
          _ = (-Real.log p₀) / 2 := by dsimp [t]; field_simp [hM_pos.ne']
      have hexp_gt : p₀ < Real.exp (-t * Real.sqrt (k u v)) := by
        rw [← Real.exp_log hp₀_pos]
        exact Real.exp_lt_exp.mpr (by linarith)
      exact (le_max_left p (1 / 2)).trans_lt hexp_gt
  · refine (@vanishesAtInfinity_iff V G P hProb).mpr fun ε hε ↦ ?_
    let ε₀ : ℝ := min ε (1 / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
    have hε₀_lt_one : ε₀ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    let B : ℝ := (-Real.log ε₀) / t
    have hB_pos : 0 < B :=
      div_pos (neg_pos.mpr (Real.log_neg hε₀_pos hε₀_lt_one)) ht_pos
    obtain ⟨R, hR⟩ := Filter.tendsto_atTop_atTop.mp hρ₁_tend (B ^ 2 + 1)
    refine ⟨R, fun u v huv ↦ ?_⟩
    have hk_ge : B ^ 2 + 1 ≤ k u v := (hR (G.dist u v : ℝ) huv.le).trans (hb u v).1
    have hB_lt_sqrt : B < Real.sqrt (k u v) := by
      calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_pos.le).symm
        _ < Real.sqrt (k u v) := Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith)
    have hmul_gt : -Real.log ε₀ < t * Real.sqrt (k u v) := by
      have htb : t * B = -Real.log ε₀ := mul_div_cancel₀ (-Real.log ε₀) ht_pos.ne'
      linarith [mul_lt_mul_of_pos_left hB_lt_sqrt ht_pos]
    calc twoPointFun G P u v
        ≤ Real.exp (-t * Real.sqrt (k u v)) := (hTPF u v).2
      _ < Real.exp (Real.log ε₀) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε₀ := Real.exp_log hε₀_pos
      _ ≤ ε := min_le_left ε (1 / 2)

/-- Percolation characterization of coarse embeddability into a Hilbert space for locally finite
connected graphs: $G$ admits a coarse embedding into a Hilbert space if and only if for every
$p < 1$ there exists a general bond percolation $P$ on $G$ with edge marginals strictly greater
than $p$ whose two-point connectivity function vanishes at infinity. -/
theorem theorem_Coarse_Embeddability {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) :
    GraphAdmitsHilbertCoarseEmbedding G hG ↔
      ∀ p : ℝ, p < 1 → ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P),
        HasMarginalsGt G P p ∧ VanishesAtInfinity G P := by
  refine ⟨fun hEmb p hp ↦ ?_, fun hPerc ↦ ?_⟩
  · obtain ⟨P, hProb, hMarg, _, hVan⟩ := theorem_Coarse_Embeddability_fkg G hG hEmb p hp
    exact ⟨P, hProb, hMarg, hVan⟩
  · have : Countable V := hG.countable_of_locallyFinite
    refine graphAdmitsHilbertCoarseEmbedding_of_posDef_family G hG fun R ε _ hε ↦ ?_
    let N : ℕ := ⌈R / ε⌉₊ + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let q : ℝ := 1 / (N : ℝ)
    have hq_pos : 0 < q := div_pos one_pos hN_pos
    have hRε : R * q < ε := by
      have hRN : R / ε < (N : ℝ) := by
        calc R / ε ≤ (⌈R / ε⌉₊ : ℝ) := Nat.le_ceil (R / ε)
          _ < (⌈R / ε⌉₊ : ℝ) + 1 := lt_add_one _
          _ = (N : ℝ) := by push_cast [N]; rfl
      have hR_lt : R < ε * (N : ℝ) := mul_comm (N : ℝ) ε ▸ (div_lt_iff₀ hε).mp hRN
      calc R * q = R / (N : ℝ) := by dsimp [q]; ring
        _ < ε := (div_lt_iff₀ hN_pos).mpr hR_lt
    obtain ⟨P, hProb, hMarg, hVan⟩ := hPerc (1 - q) (by linarith)
    obtain ⟨hNorm, hPD⟩ := @lemma_TPF_PD V G P hProb
    obtain ⟨r₀, hr₀⟩ := (@vanishesAtInfinity_iff V G P hProb).mp hVan (1 / 2) (by norm_num)
    exact ⟨twoPointFun G P, hNorm, hPD, ⟨r₀, hr₀⟩, fun u v huv ↦
      @abs_one_sub_twoPointFun_lt_of_dist_le V _ G hG P hProb q R ε hq_pos.le
        hMarg.hasMarginalsGe hRε u v huv⟩

/-- Percolation characterization of coarse embeddability into a Hilbert space for locally finite
connected graphs (introductory main-theorem formulation). -/
theorem theorem_CE {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.Connected) :
    GraphAdmitsHilbertCoarseEmbedding G hG ↔
      ∀ p : ℝ, p < 1 → ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P),
        HasMarginalsGt G P p ∧ VanishesAtInfinity G P :=
  theorem_Coarse_Embeddability G hG

end GraphCoarseEmbeddability

/-! ### 2. Coarse Embeddability into a Hilbert Space for Finitely Generated Groups -/

section GroupCoarseEmbeddability

/-- Percolation characterization of Hilbert coarse embeddability of a finitely generated group
$\Gamma$ on any given Cayley graph `SimpleGraph.mulCayley S`. -/
theorem cor_CE_groups {Γ : Type u} [Group Γ] [Group.FG Γ] (S : Set Γ) (hS : IsCayleyGenSet S) :
    GroupAdmitsHilbertCoarseEmbedding Γ ↔
      ∀ p : ℝ, p < 1 →
        ∃ (P : Measure ((SimpleGraph.mulCayley S).edgeSet → Bool))
          (_ : IsProbabilityMeasure P),
          HasMarginalsGt (SimpleGraph.mulCayley S) P p ∧
            VanishesAtInfinity (SimpleGraph.mulCayley S) P :=
  hS.groupAdmitsHilbertCoarseEmbedding_iff.trans
    (@theorem_CE Γ (SimpleGraph.mulCayley S) hS.locallyFinite_mulCayley hS.connected_mulCayley)

/-- Universal Cayley-graph formulation: a finitely generated group $\Gamma$ embeds coarsely into a
Hilbert space if and only if every Cayley graph `SimpleGraph.mulCayley S` admits general bond
percolations with edge marginals $> p$ and vanishing two-point connectivity at infinity for all
$p < 1$. -/
theorem cor_CE_groups_forall {Γ : Type u} [Group Γ] [Group.FG Γ] :
    GroupAdmitsHilbertCoarseEmbedding Γ ↔
      ∀ (S : Set Γ), IsCayleyGenSet S → ∀ p : ℝ, p < 1 →
        ∃ (P : Measure ((SimpleGraph.mulCayley S).edgeSet → Bool))
          (_ : IsProbabilityMeasure P),
          HasMarginalsGt (SimpleGraph.mulCayley S) P p ∧
            VanishesAtInfinity (SimpleGraph.mulCayley S) P := by
  refine ⟨fun hEmb S hS ↦ (cor_CE_groups S hS).mp hEmb, fun hAll ↦ ?_⟩
  obtain ⟨S, hS₀⟩ := Group.exists_isFiniteSymmGenSet Γ
  have hS : IsCayleyGenSet S := IsCayleyGenSet.of_isFiniteSymmGenSet hS₀
  exact (cor_CE_groups S hS).mpr (hAll S hS)

/-- Existential Cayley-graph formulation: a finitely generated group $\Gamma$ embeds coarsely into
a Hilbert space if and only if some Cayley graph `SimpleGraph.mulCayley S` admits general bond
percolations with edge marginals $> p$ and vanishing two-point connectivity at infinity for all
$p < 1$. -/
theorem cor_CE_groups_exists {Γ : Type u} [Group Γ] [Group.FG Γ] :
    GroupAdmitsHilbertCoarseEmbedding Γ ↔
      ∃ (S : Set Γ), IsCayleyGenSet S ∧ ∀ p : ℝ, p < 1 →
        ∃ (P : Measure ((SimpleGraph.mulCayley S).edgeSet → Bool))
          (_ : IsProbabilityMeasure P),
          HasMarginalsGt (SimpleGraph.mulCayley S) P p ∧
            VanishesAtInfinity (SimpleGraph.mulCayley S) P := by
  refine ⟨fun hEmb ↦ ?_, fun ⟨S, hS, hP⟩ ↦ (cor_CE_groups S hS).mpr hP⟩
  obtain ⟨S, hS₀⟩ := Group.exists_isFiniteSymmGenSet Γ
  have hS : IsCayleyGenSet S := IsCayleyGenSet.of_isFiniteSymmGenSet hS₀
  exact ⟨S, hS, (cor_CE_groups S hS).mp hEmb⟩

/-- Equivalence between the universal ("every Cayley graph") and existential ("some Cayley graph")
percolation conditions for a finitely generated group $\Gamma$. -/
theorem cor_CE_groups_forall_iff_exists {Γ : Type u} [Group Γ] [Group.FG Γ] :
    (∀ (S : Set Γ), IsCayleyGenSet S → ∀ p : ℝ, p < 1 →
      ∃ (P : Measure ((SimpleGraph.mulCayley S).edgeSet → Bool))
        (_ : IsProbabilityMeasure P),
        HasMarginalsGt (SimpleGraph.mulCayley S) P p ∧
          VanishesAtInfinity (SimpleGraph.mulCayley S) P) ↔
    (∃ (S : Set Γ), IsCayleyGenSet S ∧ ∀ p : ℝ, p < 1 →
      ∃ (P : Measure ((SimpleGraph.mulCayley S).edgeSet → Bool))
        (_ : IsProbabilityMeasure P),
        HasMarginalsGt (SimpleGraph.mulCayley S) P p ∧
          VanishesAtInfinity (SimpleGraph.mulCayley S) P) :=
  cor_CE_groups_forall.symm.trans cor_CE_groups_exists

end GroupCoarseEmbeddability

/-! ### 3. General Connectivity Decay on Infinite Graphs and Finite-Graph Sharpness -/

section GeneralConnectivityDecay

/-- On any infinite locally finite connected graph $G$, every metric ball is finite, so for every
vertex $o \in V$ and radius $R \in \mathbb{N}$ there exists $v \in V$ with $d_G(o, v) > R$. -/
private lemma exists_dist_gt_of_infinite {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) [Infinite V] (o : V) (R : ℕ) : ∃ v : V, R < G.dist o v := by
  have _ : Finite (G.metricBall o R) := G.finite_metricBall o R
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (Set.toFinite (G.metricBall o R)).toFinset
  rw [Set.Finite.mem_toFinset] at hv
  refine ⟨v, lt_of_not_ge fun hle ↦ hv ?_⟩
  obtain ⟨w, hw⟩ := (hG o v).exists_walk_length_eq_dist
  exact G.mem_metricBall_iff_exists_walk.mpr ⟨w, hw.le.trans hle⟩

/-- On any infinite locally finite connected graph $G$, uniform vanishing of the two-point
function at infinity (`VanishesAtInfinity G P`) implies global connectivity decay
(`HasConnectivityDecay G P`). -/
theorem VanishesAtInfinity.hasConnectivityDecay {V : Type u} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) [Infinite V] {P : Measure (G.edgeSet → Bool)}
    [IsProbabilityMeasure P] (hVan : VanishesAtInfinity G P) :
    HasConnectivityDecay G P := by
  refine hasConnectivityDecay_iff.mpr fun ε hε ↦ ?_
  obtain ⟨o⟩ := hG.nonempty
  obtain ⟨R, hR⟩ := vanishesAtInfinity_iff.mp hVan ε hε
  obtain ⟨v, hv⟩ := exists_dist_gt_of_infinite G hG o ⌈max 0 R⌉₊
  have hR_lt : R < (G.dist o v : ℝ) := by
    calc R ≤ max 0 R := le_max_right 0 R
      _ ≤ (⌈max 0 R⌉₊ : ℝ) := Nat.le_ceil _
      _ < (G.dist o v : ℝ) := by exact_mod_cast hv
  exact ⟨o, v, hR o v hR_lt⟩

/-- Counting-measure representation of $|n - m|$ via symmetric differences of tail intervals
$A_n = \{n, n + 1, \dots\} \subseteq \mathbb{N}$. -/
private lemma count_symmDiff_Ici_nat (n m : ℕ) :
    ENNReal.ofReal |(n : ℝ) - (m : ℝ)| = Measure.count (symmDiff (Set.Ici n) (Set.Ici m)) := by
  have hset : symmDiff (Set.Ici n) (Set.Ici m) = (Finset.Ico (min n m) (max n m) : Set ℕ) := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_Ici, Finset.coe_Ico, Set.mem_Ico]
    omega
  rw [hset, Measure.count_apply_finset, Nat.card_Ico]
  rcases le_total n m with hnm | hmn
  · have habs : |(n : ℝ) - (m : ℝ)| = ((m - n : ℕ) : ℝ) := by
      have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm
      rw [hcast, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnm))]
    rw [habs, min_eq_left hnm, max_eq_right hnm, ENNReal.ofReal_natCast]
  · have habs : |(n : ℝ) - (m : ℝ)| = ((n - m : ℕ) : ℝ) := by
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
      rw [hcast, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmn))]
    rw [habs, min_eq_right hmn, max_eq_left hmn, ENNReal.ofReal_natCast]

/-- On every locally finite, connected, infinite graph $G$ and for every $p < 1$, there exists a
general bond percolation $P$ with edge marginals strictly greater than $p$ satisfying the FKG
inequality and global connectivity decay $\inf_{u, v \in V} P[u \leftrightarrow v] = 0$. -/
theorem prop_GeneralDecay {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.Connected) [Infinite V] (p : ℝ) (hp : p < 1) :
    ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P),
      HasMarginalsGt G P p ∧ SatisfiesFKG G P ∧ HasConnectivityDecay G P := by
  obtain ⟨o⟩ := hG.nonempty
  let k (u v : V) : ℝ := |(G.dist o u : ℝ) - (G.dist o v : ℝ)|
  have hk_md : IsMeasureDefiniteKernel k :=
    IsMeasureDefiniteKernel.of_measure Measure.count (fun v : V ↦ Set.Ici (G.dist o v))
      (fun _ ↦ measurableSet_Ici) (fun _ _ ↦ abs_nonneg _)
      (fun u v ↦ count_symmDiff_Ici_nat (G.dist o u) (G.dist o v))
  have hk_lip : ∀ u v : V, k u v ≤ (G.dist u v : ℝ) := fun u v ↦ by
    let _ : MetricSpace V := hG.metricSpace
    have h₁ : (G.dist o u : ℝ) ≤ (G.dist o v : ℝ) + (G.dist u v : ℝ) := by
      have htri := dist_triangle o v u
      rw [hG.metricSpace_dist_eq, hG.metricSpace_dist_eq, hG.metricSpace_dist_eq,
        SimpleGraph.dist_comm (u := v) (v := u)] at htri
      exact htri
    have h₂ : (G.dist o v : ℝ) ≤ (G.dist o u : ℝ) + (G.dist u v : ℝ) := by
      have htri := dist_triangle o u v
      rwa [hG.metricSpace_dist_eq, hG.metricSpace_dist_eq, hG.metricSpace_dist_eq] at htri
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let p₀ : ℝ := max p (1 / 2)
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le (by norm_num) (le_max_right p (1 / 2))
  have hp₀_lt_one : p₀ < 1 := max_lt hp (by norm_num)
  have hlog_neg : Real.log p₀ < 0 := Real.log_neg hp₀_pos hp₀_lt_one
  let t : ℝ := (-Real.log p₀) / 2
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hlog_neg) (by norm_num)
  obtain ⟨P, hProb, hFKG, hMargEq, hTPF, _⟩ :=
    cor_ConstructionL1_of_pos G hG (Or.inl hk_md) ht_pos
  refine ⟨P, hProb, hasMarginalsGt_iff.mpr fun e ↦ ?_, hFKG, hasConnectivityDecay_iff.mpr ?_⟩
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [hMargEq u v hs]
      have hadj : G.Adj u v := G.mem_edgeSet.mp hs
      have hd_le : (G.dist u v : ℝ) ≤ 1 := by
        exact_mod_cast SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
      have hkuv_le : k u v ≤ 1 := (hk_lip u v).trans hd_le
      have hmul_le : t * k u v ≤ (-Real.log p₀) / 2 := by
        calc t * k u v ≤ t * 1 := mul_le_mul_of_nonneg_left hkuv_le ht_pos.le
          _ = (-Real.log p₀) / 2 := mul_one t
      have hexp_gt : p₀ < Real.exp (-t * k u v) := by
        rw [← Real.exp_log hp₀_pos]
        exact Real.exp_lt_exp.mpr (by linarith)
      exact (le_max_left p (1 / 2)).trans_lt hexp_gt
  · intro ε hε
    let ε₀ : ℝ := min ε (1 / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
    have hε₀_lt_one : ε₀ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    let R : ℕ := ⌈(-Real.log ε₀) / t⌉₊ + 1
    obtain ⟨v, hv⟩ := exists_dist_gt_of_infinite G hG o R
    have hkov : k o v = (G.dist o v : ℝ) := by
      dsimp [k]
      rw [SimpleGraph.dist_self, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have hdiv_lt : (-Real.log ε₀) / t < k o v := by
      calc (-Real.log ε₀) / t
          ≤ (⌈(-Real.log ε₀) / t⌉₊ : ℝ) := Nat.le_ceil _
        _ < (R : ℝ) := by push_cast [R]; linarith
        _ < (G.dist o v : ℝ) := by exact_mod_cast hv
        _ = k o v := hkov.symm
    have hmul_gt : -Real.log ε₀ < t * k o v := (div_lt_iff₀' ht_pos).mp hdiv_lt
    refine ⟨o, v, ?_⟩
    calc twoPointFun G P o v
        ≤ Real.exp (-t * k o v) := (hTPF o v).2
      _ < Real.exp (Real.log ε₀) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε₀ := Real.exp_log hε₀_pos
      _ ≤ ε := min_le_left ε (1 / 2)

/-- Sharpness of `[Infinite V]` in `prop_GeneralDecay`: on every finite connected graph $G$, there
exists $p < 1$ such that no probability measure $P$ on $\{0, 1\}^{E(G)}$ simultaneously satisfies
`HasMarginalsGt G P p` and `HasConnectivityDecay G P`. -/
theorem not_prop_GeneralDecay_of_finite {V : Type u} (G : SimpleGraph V) [Finite V]
    (hG : G.Connected) :
    ∃ p : ℝ, p < 1 ∧ ¬ ∃ (P : Measure (G.edgeSet → Bool)) (_ : IsProbabilityMeasure P),
      HasMarginalsGt G P p ∧ HasConnectivityDecay G P := by
  have : Countable V := Finite.to_countable
  have hne : Nonempty V := hG.nonempty
  let _ : Fintype V := Fintype.ofFinite V
  let M : ℕ := (Finset.univ : Finset (V × V)).sup fun x ↦ G.dist x.1 x.2
  have hM_ge : ∀ u v : V, G.dist u v ≤ M := fun u v ↦
    Finset.le_sup (f := fun x : V × V ↦ G.dist x.1 x.2) (Finset.mem_univ (u, v))
  let q : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hq_pos : 0 < q := by positivity
  refine ⟨1 - q, by linarith, ?_⟩
  rintro ⟨P, hProb, hMarg, hDec⟩
  obtain ⟨u, v, huv_lt⟩ := (@hasConnectivityDecay_iff V hne G P).mp hDec (1 / 2) (by norm_num)
  have hlow := @twoPointFun_ge_one_sub_dist_mul V _ G hG P hProb q hMarg.hasMarginalsGe u v
  have hd_mul : (G.dist u v : ℝ) * q ≤ 1 / 2 := by
    have hd_le : (G.dist u v : ℝ) ≤ (M : ℝ) + 1 := by
      have : (G.dist u v : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge u v
      linarith
    calc (G.dist u v : ℝ) * q
        ≤ ((M : ℝ) + 1) * q := mul_le_mul_of_nonneg_right hd_le hq_pos.le
      _ = 1 / 2 := by dsimp [q]; field_simp
  linarith

end GeneralConnectivityDecay

/-! ### 4. Genuine Domain Instantiation on the Cayley Graph of `Multiplicative ℤ` -/

section MultiplicativeIntWitness

private lemma int_abs_sub_eq_one_of_inv_mul_mem {a b : Multiplicative ℤ} (hne : a ≠ b)
    (hab : a⁻¹ * b ∈ Group.intSymmGenSet) :
    |((Multiplicative.toAdd a : ℤ) : ℝ) - ((Multiplicative.toAdd b : ℤ) : ℝ)| = 1 := by
  rcases Group.mem_intSymmGenSet_iff.mp hab with h | h | h
  · have hd : Multiplicative.toAdd b - Multiplicative.toAdd a = 1 := by
      have := congrArg Multiplicative.toAdd h
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
    have hdR : ((Multiplicative.toAdd b : ℤ) : ℝ) - ((Multiplicative.toAdd a : ℤ) : ℝ) = 1 := by
      exact_mod_cast hd
    rw [abs_sub_comm, hdR]; norm_num
  · have hd : Multiplicative.toAdd b - Multiplicative.toAdd a = -1 := by
      have := congrArg Multiplicative.toAdd h
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this; omega
    have hdR : ((Multiplicative.toAdd b : ℤ) : ℝ) - ((Multiplicative.toAdd a : ℤ) : ℝ) = -1 := by
      exact_mod_cast hd
    rw [abs_sub_comm, hdR]; norm_num
  · exact absurd (inv_mul_eq_one.mp h) hne

private lemma int_abs_sub_le_walk_length :
    ∀ {x y : Multiplicative ℤ}
      (w : (SimpleGraph.mulCayley Group.intSymmGenSet).Walk x y),
      |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| ≤ (w.length : ℝ)
  | _, _, .nil => by simp
  | x, y, .cons (v := z) hadj w => by
    have hstep :
        |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd z : ℤ) : ℝ)| = 1 := by
      rcases (SimpleGraph.mulCayley_adj Group.intSymmGenSet x z).mp hadj with ⟨hne, h₁ | h₂⟩
      · exact int_abs_sub_eq_one_of_inv_mul_mem hne h₁
      · rw [abs_sub_comm]; exact int_abs_sub_eq_one_of_inv_mul_mem hne.symm h₂
    have hih := int_abs_sub_le_walk_length w
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)|
        ≤ |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd z : ℤ) : ℝ)| +
            |((Multiplicative.toAdd z : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ 1 + (w.length : ℝ) := by linarith
      _ = (w.length : ℝ) + 1 := add_comm _ _

private lemma exists_walk_mulCayley_intSymmGenSet_le_natAbs :
    ∀ (k : ℕ) {x y : Multiplicative ℤ},
      (Multiplicative.toAdd y - Multiplicative.toAdd x).natAbs = k →
        ∃ w : (SimpleGraph.mulCayley Group.intSymmGenSet).Walk x y, w.length ≤ k
  | 0, x, y, hk => by
    have hxy : x = y := Multiplicative.toAdd.injective
      (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hk)).symm
    subst hxy
    exact ⟨.nil, le_rfl⟩
  | k + 1, x, y, hk => by
    let s : ℤ := if 0 ≤ Multiplicative.toAdd y - Multiplicative.toAdd x then 1 else -1
    let z : Multiplicative ℤ := x * Multiplicative.ofAdd s
    have hs_mem : Multiplicative.ofAdd s ∈ Group.intSymmGenSet := by
      dsimp [s]; split_ifs <;> simp
    have hxz_ne : x ≠ z := by
      intro hEq
      have hs0 : s = 0 := by
        have := congrArg Multiplicative.toAdd hEq
        simp only [z, toAdd_mul, toAdd_ofAdd] at this
        omega
      dsimp [s] at hs0; split_ifs at hs0; omega
    have hadj : (SimpleGraph.mulCayley Group.intSymmGenSet).Adj x z :=
      (SimpleGraph.mulCayley_adj Group.intSymmGenSet x z).mpr
        ⟨hxz_ne, Or.inl (by simp [z, hs_mem])⟩
    have hrem : (Multiplicative.toAdd y - Multiplicative.toAdd z).natAbs = k := by
      have hto : Multiplicative.toAdd z = Multiplicative.toAdd x + s := by simp [z]
      rw [hto]; dsimp [s]; split_ifs with hnonneg <;> omega
    obtain ⟨w, hw⟩ := exists_walk_mulCayley_intSymmGenSet_le_natAbs k hrem
    refine ⟨.cons hadj w, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    exact Nat.add_le_add_right hw 1

/-- The Cayley graph of `Multiplicative ℤ` with respect to `Group.intSymmGenSet` embeds coarsely
(in fact isometrically via `toAdd`) into the $1$-dimensional real Hilbert space $\mathbb{R}$. -/
theorem graphAdmitsHilbertCoarseEmbedding_multiplicativeInt :
    GraphAdmitsHilbertCoarseEmbedding (SimpleGraph.mulCayley Group.intSymmGenSet)
      (IsCayleyGenSet.of_isFiniteSymmGenSet
        Group.isFiniteSymmGenSet_intSymmGenSet).connected_mulCayley := by
  let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
  let G := SimpleGraph.mulCayley Group.intSymmGenSet
  have hconn := hS.connected_mulCayley
  rw [graphAdmitsHilbertCoarseEmbedding_def,
    @admitsHilbertCoarseEmbedding_iff_control (Multiplicative ℤ)
      hconn.metricSpace.toPseudoMetricSpace]
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance,
    fun x ↦ ((Multiplicative.toAdd x : ℤ) : ℝ), id, fun t ↦ max 0 t,
    monotone_id, fun _ _ h ↦ max_le_max le_rfl h, fun _ _ ↦ le_max_left 0 _,
    tendsto_id, fun x y ↦ ?_⟩
  change (G.dist x y : ℝ) ≤
      ‖((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)‖ ∧
    ‖((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)‖ ≤
      max 0 (G.dist x y : ℝ)
  rw [Real.norm_eq_abs]
  obtain ⟨w_geo, hw_geo⟩ := (hconn x y).exists_walk_length_eq_dist
  have hlow : |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| ≤
      (G.dist x y : ℝ) :=
    (int_abs_sub_le_walk_length w_geo).trans_eq (by exact_mod_cast hw_geo)
  obtain ⟨w_up, hw_up⟩ := exists_walk_mulCayley_intSymmGenSet_le_natAbs _ rfl (x := x) (y := y)
  have hup_nat : G.dist x y ≤ (Multiplicative.toAdd y - Multiplicative.toAdd x).natAbs :=
    (SimpleGraph.dist_le w_up).trans hw_up
  have hup : (G.dist x y : ℝ) ≤
      |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| := by
    calc (G.dist x y : ℝ)
        ≤ ((Multiplicative.toAdd y - Multiplicative.toAdd x).natAbs : ℝ) := by
          exact_mod_cast hup_nat
      _ = |((Multiplicative.toAdd y - Multiplicative.toAdd x : ℤ) : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs]
      _ = |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)| := by
          push_cast; exact abs_sub_comm _ _
  exact ⟨hup, hlow.trans (le_max_right 0 _)⟩

/-- `Multiplicative ℤ` embeds coarsely into a real Hilbert space. -/
theorem groupAdmitsHilbertCoarseEmbedding_multiplicativeInt :
    GroupAdmitsHilbertCoarseEmbedding (Multiplicative ℤ) :=
  (IsCayleyGenSet.of_isFiniteSymmGenSet
    Group.isFiniteSymmGenSet_intSymmGenSet).groupAdmitsHilbertCoarseEmbedding_iff.mpr
    graphAdmitsHilbertCoarseEmbedding_multiplicativeInt

/-- Direct instantiation of `theorem_CE` on the Cayley graph of `Multiplicative ℤ` with respect
to `Group.intSymmGenSet`. -/
theorem multiplicativeInt_theorem_CE_witness (p : ℝ) (hp : p < 1) :
    ∃ (P : Measure ((SimpleGraph.mulCayley Group.intSymmGenSet).edgeSet → Bool))
      (_ : IsProbabilityMeasure P),
      HasMarginalsGt (SimpleGraph.mulCayley Group.intSymmGenSet) P p ∧
      VanishesAtInfinity (SimpleGraph.mulCayley Group.intSymmGenSet) P := by
  let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
  exact (@theorem_CE (Multiplicative ℤ) (SimpleGraph.mulCayley Group.intSymmGenSet)
    hS.locallyFinite_mulCayley hS.connected_mulCayley).mp
    graphAdmitsHilbertCoarseEmbedding_multiplicativeInt p hp

/-- Direct instantiation of `cor_CE_groups` on `(Multiplicative ℤ, Group.intSymmGenSet)`. -/
theorem multiplicativeInt_cor_CE_groups_witness (p : ℝ) (hp : p < 1) :
    ∃ (P : Measure ((SimpleGraph.mulCayley Group.intSymmGenSet).edgeSet → Bool))
      (_ : IsProbabilityMeasure P),
      HasMarginalsGt (SimpleGraph.mulCayley Group.intSymmGenSet) P p ∧
      VanishesAtInfinity (SimpleGraph.mulCayley Group.intSymmGenSet) P :=
  (cor_CE_groups Group.intSymmGenSet
    (IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet)).mp
    groupAdmitsHilbertCoarseEmbedding_multiplicativeInt p hp

/-- Direct instantiation of `prop_GeneralDecay` on the infinite locally finite connected Cayley
graph of `Multiplicative ℤ` with respect to `Group.intSymmGenSet`. -/
theorem multiplicativeInt_prop_GeneralDecay_witness (p : ℝ) (hp : p < 1) :
    ∃ (P : Measure ((SimpleGraph.mulCayley Group.intSymmGenSet).edgeSet → Bool))
      (_ : IsProbabilityMeasure P),
      HasMarginalsGt (SimpleGraph.mulCayley Group.intSymmGenSet) P p ∧
      SatisfiesFKG (SimpleGraph.mulCayley Group.intSymmGenSet) P ∧
      HasConnectivityDecay (SimpleGraph.mulCayley Group.intSymmGenSet) P := by
  let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
  exact @prop_GeneralDecay (Multiplicative ℤ) (SimpleGraph.mulCayley Group.intSymmGenSet)
    hS.locallyFinite_mulCayley hS.connected_mulCayley inferInstance p hp

/-- Joint FKG instantiation on `Multiplicative ℤ` combining `theorem_Coarse_Embeddability_fkg`
and `VanishesAtInfinity.hasConnectivityDecay`: for every $p < 1$, the standard Cayley graph of
`Multiplicative ℤ` admits a general bond percolation simultaneously satisfying `HasMarginalsGt`,
`SatisfiesFKG`, `VanishesAtInfinity`, and `HasConnectivityDecay`. -/
theorem multiplicativeInt_fkg_percolation_witness (p : ℝ) (hp : p < 1) :
    ∃ (P : Measure ((SimpleGraph.mulCayley Group.intSymmGenSet).edgeSet → Bool))
      (_ : IsProbabilityMeasure P),
      HasMarginalsGt (SimpleGraph.mulCayley Group.intSymmGenSet) P p ∧
      SatisfiesFKG (SimpleGraph.mulCayley Group.intSymmGenSet) P ∧
      VanishesAtInfinity (SimpleGraph.mulCayley Group.intSymmGenSet) P ∧
      HasConnectivityDecay (SimpleGraph.mulCayley Group.intSymmGenSet) P := by
  let hS := IsCayleyGenSet.of_isFiniteSymmGenSet Group.isFiniteSymmGenSet_intSymmGenSet
  let G := SimpleGraph.mulCayley Group.intSymmGenSet
  let _ : G.LocallyFinite := hS.locallyFinite_mulCayley
  have hconn := hS.connected_mulCayley
  obtain ⟨P, hProb, hMarg, hFKG, hVan⟩ :=
    theorem_Coarse_Embeddability_fkg G hconn
      graphAdmitsHilbertCoarseEmbedding_multiplicativeInt p hp
  exact ⟨P, hProb, hMarg, hFKG, hVan, hVan.hasConnectivityDecay hconn⟩

end MultiplicativeIntWitness

end Papers.arxiv_2406_04222
