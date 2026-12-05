module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00214.CommonSubgraphTerms

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Common Subgraph Phase Transition and Admissible-Region Characterization

Phase transition for the maximum common induced subgraph of two independent Erdős–Rényi random
graphs `G(n, p)` and `G(n, q)` and the second-moment characterization of the admissible region
`\mathbb{Y} \subseteq (0, 1)^2` in Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214v2`),
proved under standard Lean axioms:

1. Equivalence between `n`-isomorphism and exact graph isomorphism on `n`-vertex graphs
   (`isMIsomorphic_card_iff_areIsomorphic`), downward monotonicity `isMIsomorphic_mono`, and
   measure monotonicity `isMIsomorphic_prob_antitone`.
2. Phase II first-moment vanishing `tendsto_integral_partialIsoCount_commonUpperSeq` along
   `commonUpperSeq`.
3. Phase transition for the common subgraph problem (`tendsto_prob_isMIsomorphic_commonLowerSeq`,
   `tendsto_prob_isMIsomorphic_commonUpperSeq`, monotonicity extensions, and combined
   `thm2_phase_transition`).
4. Normalized second-moment ratio `partialIsoSecondMomentRatio`, exact joint correlation on
   `\mathscr{H}_{m,0}` (`prob_both_isPartialIso_eq_of_mem_partialIsoPairSet_zero` and
   `termT_self_zero_eq`), divergence outside `admissibleRegion`
   (`tendsto_partialIsoSecondMomentRatio_atTop_of_not_mem`), and the `↔` and set-level
   characterizations `propc_admissible_iff_tendsto_one`,
   `propc_not_admissible_iff_tendsto_atTop`, `admissibleRegion_eq_setOf_tendsto_one`, and
   `sdiff_admissibleRegion_eq_setOf_tendsto_atTop`.
5. Concrete intended-domain non-vacuity witnesses `thm2_nonvacuous_witness` at `(1/2, 1/2)` and
   `propc_complement_nonvacuous_witness` at `(1/10, 9/10)` with `C_n = \log \log n`.

## Main declarations

- `isMIsomorphic_card_iff_areIsomorphic`, `isMIsomorphic_mono`, `isMIsomorphic_prob_antitone`.
- `tendsto_integral_partialIsoCount_commonUpperSeq`.
- `tendsto_prob_isMIsomorphic_commonLowerSeq`, `tendsto_prob_isMIsomorphic_commonUpperSeq`,
  `tendsto_prob_isMIsomorphic_of_eventually_le_commonLowerSeq`,
  `tendsto_prob_isMIsomorphic_of_eventually_commonUpperSeq_le`, `thm2_phase_transition`.
- `partialIsoSecondMomentRatio`, `partialIsoSecondMomentRatio_def`,
  `partialIsoSecondMomentRatio_apply`,
  `prob_both_isPartialIso_eq_of_mem_partialIsoPairSet_zero`, `termT_self_zero_eq`,
  `tendsto_partialIsoSecondMomentRatio_atTop_of_not_mem`,
  `propc_admissible_iff_tendsto_one`, `propc_not_admissible_iff_tendsto_atTop`,
  `admissibleRegion_eq_setOf_tendsto_one`, `sdiff_admissibleRegion_eq_setOf_tendsto_atTop`.
- `thm2_nonvacuous_witness`, `propc_complement_nonvacuous_witness`.

## Source correspondence

- `isomphasetr_arxivV2.tex` L562–563 (`n`-isomorphic iff isomorphic on size-`n` graphs):
  `isMIsomorphic_card_iff_areIsomorphic`.
- `isomphasetr_arxivV2.tex` `\label{ENasymptlem}` (L1740–1746):
  `tendsto_integral_partialIsoCount_commonUpperSeq`.
- `isomphasetr_arxivV2.tex` `\label{thm2}` (L607–627 & L2907–2919):
  `tendsto_prob_isMIsomorphic_commonLowerSeq`, `tendsto_prob_isMIsomorphic_commonUpperSeq`,
  `thm2_phase_transition`.
- `isomphasetr_arxivV2.tex` `\label{propc}`, `\label{rlb}` (L2922–3035):
  `partialIsoSecondMomentRatio`, `prob_both_isPartialIso_eq_of_mem_partialIsoPairSet_zero`,
  `tendsto_partialIsoSecondMomentRatio_atTop_of_not_mem`, `propc_admissible_iff_tendsto_one`,
  `propc_not_admissible_iff_tendsto_atTop`, `admissibleRegion_eq_setOf_tendsto_one`,
  `sdiff_admissibleRegion_eq_setOf_tendsto_atTop`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open Filter Asymptotics MeasureTheory SimpleGraph
open scoped Finset Nat Topology

/-! ### 1. Exact isomorphism vs. `n`-isomorphism and monotonicity in `m` -/

section IsomorphismAndMonotonicity

/-- On two finite vertex sets `U` and `V` of common cardinality `n`, `G` and `H` are
`n`-isomorphic if and only if they are isomorphic as graphs. -/
theorem isMIsomorphic_card_iff_areIsomorphic {U V : Type*} [Fintype U] [Fintype V] {n : ℕ}
    (hU : Fintype.card U = n) (hV : Fintype.card V = n)
    (G : SimpleGraph U) (H : SimpleGraph V) :
    IsMIsomorphic n G H ↔ AreIsomorphic G H := by
  rw [isMIsomorphic_iff, areIsomorphic_iff]
  constructor
  · rintro ⟨s, t, hs, ht, ⟨iso⟩⟩
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (hs.trans hU.symm)
    have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (ht.trans hV.symm)
    let eU : G ≃g G.induce (s : Set U) :=
      { toEquiv :=
          { toFun := fun u ↦ ⟨u, hs_univ ▸ Finset.mem_univ u⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    let eV : H ≃g H.induce (t : Set V) :=
      { toEquiv :=
          { toFun := fun v ↦ ⟨v, ht_univ ▸ Finset.mem_univ v⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact Nonempty.intro (eU.trans (iso.trans eV.symm))
  · rintro ⟨ψ⟩
    refine ⟨Finset.univ, Finset.univ, by simp [hU], by simp [hV], ?_⟩
    let eU : G.induce ((Finset.univ : Finset U) : Set U) ≃g G :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun u ↦ ⟨u, Finset.mem_univ u⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    let eV : H ≃g H.induce ((Finset.univ : Finset V) : Set V) :=
      { toEquiv :=
          { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact Nonempty.intro (eU.trans (ψ.trans eV))

/-- Downward monotonicity of `IsMIsomorphic`: if `m₁ ≤ m₂` and `G, H` are `m₂`-isomorphic, then
`G, H` are `m₁`-isomorphic. -/
theorem isMIsomorphic_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {U V : Type*}
    {G : SimpleGraph U} {H : SimpleGraph V} (h : IsMIsomorphic m₂ G H) :
    IsMIsomorphic m₁ G H := by
  classical
  rcases (isMIsomorphic_iff m₂ G H).mp h with ⟨s, t, hs, _, ⟨iso⟩⟩
  obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq (hm.trans_eq hs.symm)
  let ι : {u : U // u ∈ s₁} ↪ V :=
    ⟨fun u ↦ (iso ⟨u.1, hs₁_sub u.2⟩).1, fun _ _ heq ↦
      Subtype.ext (Subtype.mk.inj (iso.injective (Subtype.ext heq)))⟩
  let t₁ : Finset V := s₁.attach.map ι
  have ht₁_card : t₁.card = m₁ := by
    rw [Finset.card_map, Finset.card_attach, hs₁_card]
  let toF : {u : U // u ∈ (s₁ : Set U)} → {v : V // v ∈ (t₁ : Set V)} :=
    fun u ↦ ⟨ι ⟨u.1, u.2⟩, Finset.mem_coe.mpr (Finset.mem_map_of_mem ι (Finset.mem_attach s₁ _))⟩
  have hinj : Function.Injective toF := fun _ _ heq ↦
    Subtype.ext (Subtype.mk.inj (ι.injective
      (congrArg (fun x : {v : V // v ∈ (t₁ : Set V)} ↦ x.1) heq)))
  have hsurj : Function.Surjective toF := fun ⟨v, hv⟩ ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨u, _, rfl⟩
    exact ⟨⟨u.1, u.2⟩, rfl⟩
  refine (isMIsomorphic_iff m₁ G H).mpr ⟨s₁, t₁, hs₁_card, ht₁_card,
    Nonempty.intro ⟨Equiv.ofBijective toF ⟨hinj, hsurj⟩, ?_⟩⟩
  intro a b
  change H.Adj (iso ⟨a.1, hs₁_sub a.2⟩).1 (iso ⟨b.1, hs₁_sub b.2⟩).1 ↔ G.Adj a.1 b.1
  exact iso.map_rel_iff

/-- Antitone monotonicity of `m`-isomorphism probability: if `m₁ ≤ m₂`, then
`P(X is m₂-isomorphic to Y) ≤ P(X is m₁-isomorphic to Y)`. -/
theorem isMIsomorphic_prob_antitone {U V : Type*} [Finite U] [Finite V]
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (p q : unitInterval) :
    (pairGraphMeasure U V p q).real {z | IsMIsomorphic m₂ z.1 z.2} ≤
      (pairGraphMeasure U V p q).real {z | IsMIsomorphic m₁ z.1 z.2} := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ hz ↦ isMIsomorphic_mono hm hz)

end IsomorphismAndMonotonicity

/-! ### 2. Phase II first-moment vanishing and common-subgraph phase transition -/

section PhaseTransition

private lemma prob_real_le_one_cs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := by
  rw [MeasureTheory.measureReal_def]
  calc
    (P s).toReal ≤ (P Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (Set.subset_univ s))
    _ = 1 := by simp

private lemma eventually_two_mul_lt_of_isBigO_log_cs {m : ℕ → ℕ}
    (hm_log : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n)) :
    ∀ᶠ n : ℕ in atTop, 2 * m n < n := by
  have hlog_id : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (hm_log.trans_isLittleO hlog_id).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 1,
    hdiv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [div_lt_iff₀ hn_pos] at hlt
  have h2 : ((2 * m n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
  exact Nat.cast_lt.mp h2

/-- Along `commonUpperSeq (p : ℝ) (q : ℝ) C`, the expected number `\mathbb{E}[N]` of partial
isomorphisms between `G(n, p)` and `G(n, q)` converges to `0` for `p, q ∈ (0, 1)` whenever
`C n → ∞` and `C n / \log n → 0`. -/
theorem tendsto_integral_partialIsoCount_commonUpperSeq (p q : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        ∫ z, (partialIsoCount (Fin n) (Fin n) (commonUpperSeq (p : ℝ) (q : ℝ) C n) z : ℝ)
          ∂(pairGraphMeasure (Fin n) (Fin n) p q))
      atTop (𝓝 0) := by
  refine (tendsto_partialIsoExpect_ceil_zero hp hq hC_top hC_div).congr fun n ↦ ?_
  dsimp only
  rw [integral_partialIsoCount_eq, card_partialInj, Fintype.card_fin,
    Nat.cast_mul, ← commonUpperSeq_def]

/-- Phase I of the common subgraph phase transition: for `(p, q) ∈ \mathbb{Y}`, `C n → ∞`, and
`C n / \log n → 0`, the probability that `G(n, p)` and `G(n, q)` are `m_-(n)`-isomorphic
converges to `1` along `commonLowerSeq`. -/
theorem tendsto_prob_isMIsomorphic_commonLowerSeq (p q : unitInterval)
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin n) (Fin n) p q).real
          {z | IsMIsomorphic (commonLowerSeq (p : ℝ) (q : ℝ) C n) z.1 z.2})
      atTop (𝓝 1) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have hm_log := isBigO_commonLowerSeq_log hlam hC_div
  have hrat_inv :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          (∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ)
              ∂(pairGraphMeasure (Fin n) (Fin n) p q)) ^ 2 /
            (∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ^ 2
              ∂(pairGraphMeasure (Fin n) (Fin n) p q)))
        atTop (𝓝 1) := by
    have hinv := (tendsto_second_moment_ratio_partialIsoCount_one hpq hC_top hC_div).inv₀
      one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun n ↦ inv_div _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrat_inv tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ prob_real_le_one_cs _ _)
  filter_upwards [eventually_two_mul_lt_of_isBigO_log_cs hm_log] with n h2m
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  let Pμ := pairGraphMeasure (Fin n) (Fin n) p q
  have hmn : m ≤ n := by omega
  have hcard_pos : 0 < Fintype.card (PartialInj (Fin n) (Fin n) m) := by
    rw [card_partialInj, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hmn) (Nat.descFactorial_pos.mpr hmn)
  have hE_pos : 0 < ∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ∂Pμ := by
    rw [integral_partialIsoCount_eq]
    have htau_pos : 0 < tau (p : ℝ) (q : ℝ) := tau_pos hp hq
    positivity
  have hpz := second_moment_pos_le_prob Pμ (fun _ ↦ Nat.cast_nonneg _) hE_pos
  have hset :
      {z : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
        0 < (partialIsoCount (Fin n) (Fin n) m z : ℝ)} =
      {z | IsMIsomorphic m z.1 z.2} := by
    ext z
    change 0 < (partialIsoCount (Fin n) (Fin n) m z : ℝ) ↔ IsMIsomorphic m z.1 z.2
    rw [Nat.cast_pos, isMIsomorphic_iff_partialIsoCount_pos]
  rwa [hset] at hpz

/-- Phase II of the common subgraph phase transition: for `p, q ∈ (0, 1)`, `C n → ∞`, and
`C n / \log n → 0`, the probability that `G(n, p)` and `G(n, q)` are `m_+(n)`-isomorphic
converges to `0` along `commonUpperSeq`. -/
theorem tendsto_prob_isMIsomorphic_commonUpperSeq (p q : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin n) (Fin n) p q).real
          {z | IsMIsomorphic (commonUpperSeq (p : ℝ) (q : ℝ) C n) z.1 z.2})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_partialIsoCount_commonUpperSeq p q hp hq hC_top hC_div)
    (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hset :
      {z : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
        IsMIsomorphic (commonUpperSeq (p : ℝ) (q : ℝ) C n) z.1 z.2} =
      {z | 0 < partialIsoCount (Fin n) (Fin n) (commonUpperSeq (p : ℝ) (q : ℝ) C n) z} := by
    ext z
    exact isMIsomorphic_iff_partialIsoCount_pos _ z
  rw [hset]
  exact prob_count_pos_le_integral _ _

/-- Monotonicity extension of Phase I: for any sequence `m : ℕ → ℕ` eventually bounded above by
`commonLowerSeq (p : ℝ) (q : ℝ) C`, `P(G(n, p) is m(n)-isomorphic to G(n, q)) → 1`. -/
theorem tendsto_prob_isMIsomorphic_of_eventually_le_commonLowerSeq (p q : unitInterval)
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m n ≤ commonLowerSeq (p : ℝ) (q : ℝ) C n) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin n) (Fin n) p q).real {z | IsMIsomorphic (m n) z.1 z.2})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_isMIsomorphic_commonLowerSeq p q hpq hC_top hC_div)
    tendsto_const_nhds
    (hm.mono fun _ hle ↦ isMIsomorphic_prob_antitone hle p q)
    (Filter.Eventually.of_forall fun _ ↦ prob_real_le_one_cs _ _)

/-- Monotonicity extension of Phase II: for any sequence `m : ℕ → ℕ` eventually bounded below by
`commonUpperSeq (p : ℝ) (q : ℝ) C`, `P(G(n, p) is m(n)-isomorphic to G(n, q)) → 0`. -/
theorem tendsto_prob_isMIsomorphic_of_eventually_commonUpperSeq_le (p q : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, commonUpperSeq (p : ℝ) (q : ℝ) C n ≤ m n) :
    Tendsto
      (fun n : ℕ ↦
        (pairGraphMeasure (Fin n) (Fin n) p q).real {z | IsMIsomorphic (m n) z.1 z.2})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (tendsto_prob_isMIsomorphic_commonUpperSeq p q hp hq hC_top hC_div)
    (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
    (hm.mono fun _ hle ↦ isMIsomorphic_prob_antitone hle p q)

/-- Phase transition for the common subgraph problem between independent `G(n, p)` and `G(n, q)`
with `(p, q) ∈ \mathbb{Y}`, `C n → ∞`, and `C n / \log n → 0`: both `commonLowerSeq` and
`commonUpperSeq` diverge to `∞`, while the `m`-isomorphism probability tends to `1` along
`commonLowerSeq` and to `0` along `commonUpperSeq`. -/
theorem thm2_phase_transition (p q : unitInterval)
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (commonLowerSeq (p : ℝ) (q : ℝ) C) atTop atTop ∧
      Tendsto (commonUpperSeq (p : ℝ) (q : ℝ) C) atTop atTop ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin n) (Fin n) p q).real
            {z | IsMIsomorphic (commonLowerSeq (p : ℝ) (q : ℝ) C n) z.1 z.2})
        atTop (𝓝 1) ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin n) (Fin n) p q).real
            {z | IsMIsomorphic (commonUpperSeq (p : ℝ) (q : ℝ) C n) z.1 z.2})
        atTop (𝓝 0) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  exact ⟨tendsto_commonLowerSeq_atTop hlam hC_div,
    tendsto_commonUpperSeq_atTop hlam hC_div,
    tendsto_prob_isMIsomorphic_commonLowerSeq p q hpq hC_top hC_div,
    tendsto_prob_isMIsomorphic_commonUpperSeq p q hp hq hC_top hC_div⟩

end PhaseTransition

/-! ### 3. Second-moment characterization of the admissible region `\mathbb{Y}` -/

section AdmissibleRegionCharacterization

/-- Normalized second-moment ratio `\mathbb{E}[N^2] / (\mathbb{E}[N])^2` of `partialIsoCount`
at the lower threshold `commonLowerSeq (p : ℝ) (q : ℝ) C n`. -/
noncomputable def partialIsoSecondMomentRatio (p q : unitInterval) (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∫ z, (partialIsoCount (Fin n) (Fin n) (commonLowerSeq (p : ℝ) (q : ℝ) C n) z : ℝ) ^ 2
      ∂(pairGraphMeasure (Fin n) (Fin n) p q)) /
    (∫ z, (partialIsoCount (Fin n) (Fin n) (commonLowerSeq (p : ℝ) (q : ℝ) C n) z : ℝ)
      ∂(pairGraphMeasure (Fin n) (Fin n) p q)) ^ 2

/-- Unapplied definition lemma for `partialIsoSecondMomentRatio`. -/
theorem partialIsoSecondMomentRatio_def (p q : unitInterval) (C : ℕ → ℝ) :
    partialIsoSecondMomentRatio p q C = fun n ↦
      (∫ z, (partialIsoCount (Fin n) (Fin n) (commonLowerSeq (p : ℝ) (q : ℝ) C n) z : ℝ) ^ 2
          ∂(pairGraphMeasure (Fin n) (Fin n) p q)) /
        (∫ z, (partialIsoCount (Fin n) (Fin n) (commonLowerSeq (p : ℝ) (q : ℝ) C n) z : ℝ)
          ∂(pairGraphMeasure (Fin n) (Fin n) p q)) ^ 2 := by
  unfold partialIsoSecondMomentRatio; rfl

/-- Evaluation of `partialIsoSecondMomentRatio` at `n`. -/
@[simp]
theorem partialIsoSecondMomentRatio_apply (p q : unitInterval) (C : ℕ → ℝ) (n : ℕ) :
    partialIsoSecondMomentRatio p q C n =
      (∫ z, (partialIsoCount (Fin n) (Fin n) (commonLowerSeq (p : ℝ) (q : ℝ) C n) z : ℝ) ^ 2
          ∂(pairGraphMeasure (Fin n) (Fin n) p q)) /
        (∫ z, (partialIsoCount (Fin n) (Fin n) (commonLowerSeq (p : ℝ) (q : ℝ) C n) z : ℝ)
          ∂(pairGraphMeasure (Fin n) (Fin n) p q)) ^ 2 := by
  unfold partialIsoSecondMomentRatio; rfl

/-- Exact joint partial-isomorphism probability on `\mathscr{H}_{m,0}`: when `f` and `g` share
the same `m`-element domain (`d = m`) and have disjoint ranges (`r = 0`), every component of the
auxiliary edge graph lies in `\mathcal{C}_{1,2}` and the joint probability equals
`\tau_{1,2}(p, q)^{\binom{m}{2}}`. -/
theorem prob_both_isPartialIso_eq_of_mem_partialIsoPairSet_zero
    {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {m : ℕ}
    {f g : PartialInj U V m} (hfg : (f, g) ∈ partialIsoPairSet U V m m 0)
    (p q : unitInterval) :
    (pairGraphMeasure U V p q).real
        {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} =
      (taujk (p : ℝ) (q : ℝ) 1 2) ^ m.choose 2 := by
  rw [prob_both_isPartialIso_eq_prod_classes]
  rcases eq_or_lt_of_le (Nat.zero_le (m.choose 2)) with hm0 | hm_pos
  · simp [← hm0]
  · rcases mem_partialIsoPairSet.mp hfg with ⟨hd, hr⟩
    set M := 2 * m.choose 2
    have h2M : 2 ≤ M := by omega
    have hZ0 : (agreeEdgeSet f g).card = 0 := by
      have hle := card_agreeEdgeSet_le_ran_choose f g
      rw [hr] at hle
      simpa using hle
    have hdeg2 := sum_commonDegTwo_classes_eq f g
    rw [hr, hZ0] at hdeg2
    simp only [Nat.choose_zero_succ, Nat.sub_zero] at hdeg2
    have hdeg2_zero := Finset.sum_eq_zero_iff.mp hdeg2
    have hL1_card : (commonLeftDegOneSet f g).card = 0 := by
      rw [(card_commonLeftDegOne_eq f g).1, hZ0, hd]
      omega
    have hL1_sum := (card_commonLeftDegOne_eq f g).2
    rw [hL1_card] at hL1_sum
    have hL1_zero := Finset.sum_eq_zero_iff.mp hL1_sum
    have hdiag0 : ∀ j ∈ Finset.Icc 1 M, (commonCompClass f g j j).card = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hd2 := hdeg2_zero j hj
      have hl1 := hL1_zero j hj
      have hp0 : (commonPathDiagCompClass f g j).card = 0 := by omega
      have hc0 : (commonCycleCompClass f g j).card = 0 := by nlinarith
      rw [card_commonCompClass_diag_eq, hp0, hc0]
    have hsub0 : ∀ j ∈ Finset.Icc 1 M, (commonCompClass f g (j + 1) j).card = 0 := by
      intro j hj
      have hl1 := hL1_zero j hj
      omega
    have hsup0 : ∀ j ∈ Finset.Icc 1 M, j ≠ 1 → (commonCompClass f g j (j + 1)).card = 0 := by
      intro j hj hj_ne
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hd2 := hdeg2_zero j hj
      have hjm1 : 1 ≤ j - 1 := by omega
      nlinarith
    have h12_mem : (1, 2) ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    rw [Finset.prod_eq_single (1, 2)]
    · have hleft := (card_commonLeftVerts_eq f g).2
      rw [hd, show 2 * m.choose 2 - m.choose 2 = m.choose 2 by omega] at hleft
      have h1_mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [Finset.sum_eq_single 1] at hleft
      · rw [hdiag0 1 h1_mem, hsub0 1 h1_mem] at hleft
        have hcard12 : (commonCompClass f g 1 2).card = m.choose 2 := by simpa using hleft
        rw [hcard12]
      · intro j hj hj_ne
        rw [hdiag0 j hj, hsup0 j hj hj_ne, hsub0 j hj]
        simp
      · intro hnot
        exact False.elim (hnot h1_mem)
    · intro jk hjk hne
      rcases Finset.mem_product.mp hjk with ⟨hj, hk⟩
      by_cases htri : jk.1 + 1 = jk.2 ∨ jk.1 = jk.2 ∨ jk.2 + 1 = jk.1
      · rcases htri with h1 | h2 | h3
        · have hj_ne : jk.1 ≠ 1 := fun h1' ↦ hne (Prod.ext h1' (by omega))
          rw [← h1, hsup0 jk.1 hj hj_ne, pow_zero]
        · rw [← h2, hdiag0 jk.1 hj, pow_zero]
        · rw [← h3, hsub0 jk.2 hk, pow_zero]
      · rw [commonCompClass_eq_empty_unless f g htri, Finset.card_empty, pow_zero]
    · intro hnot
      exact False.elim (hnot h12_mem)

/-- Exact evaluation of `\mathsf{T}_{m,0}` for `p, q : unitInterval`. -/
theorem termT_self_zero_eq (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (p q : unitInterval) (m : ℕ) :
    termT U V p q m m 0 =
      (((partialIsoPairSet U V m m 0).card : ℝ) / (Fintype.card (PartialInj U V m) : ℝ) ^ 2) *
        (taujk (p : ℝ) (q : ℝ) 1 2 / tau (p : ℝ) (q : ℝ) ^ 2) ^ m.choose 2 := by
  rw [termT_def]
  have hcongr : ∀ fg ∈ partialIsoPairSet U V m m 0,
      ((pairGraphMeasure U V p q).real
          {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
        (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
          ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2})) =
        (taujk (p : ℝ) (q : ℝ) 1 2 / tau (p : ℝ) (q : ℝ) ^ 2) ^ m.choose 2 := by
    intro fg hfg
    rw [prob_both_isPartialIso_eq_of_mem_partialIsoPairSet_zero hfg p q,
      prob_isPartialIso_eq fg.1 p q, prob_isPartialIso_eq fg.2 p q, div_pow, ← pow_mul,
      mul_comm 2 (m.choose 2), pow_mul, sq]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma partialIsoSecondMomentRatio_eventually_symm {p q : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      partialIsoSecondMomentRatio p q C n = partialIsoSecondMomentRatio q p C n := by
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have hm_log := isBigO_commonLowerSeq_log hlam hC_div
  filter_upwards [eventually_ge_atTop 1, eventually_two_mul_lt_of_isBigO_log_cs hm_log]
    with n hn1 h2m
  have hm_symm : commonLowerSeq (p : ℝ) (q : ℝ) C n = commonLowerSeq (q : ℝ) (p : ℝ) C n := by
    rw [commonLowerSeq_def, commonLowerSeq_def, mStar_symm hlam hn1]
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  have hmn : m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  rw [partialIsoSecondMomentRatio_apply, partialIsoSecondMomentRatio_apply, ← hm_symm,
    second_moment_ratio_eq_sum_termT (Fin n) (Fin n) hp hq hmn hmn,
    second_moment_ratio_eq_sum_termT (Fin n) (Fin n) hq hp hmn hmn,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  exact termT_symm (Fin n) (Fin n) p q m d r

private lemma tendsto_partialIsoSecondMomentRatio_atTop_of_taujk_one_two_ge
    {p q : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1)
    (h12 : tau (p : ℝ) (q : ℝ) ^ ((3 : ℝ) / 2) ≤ taujk (p : ℝ) (q : ℝ) 1 2)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (partialIsoSecondMomentRatio p q C) atTop atTop := by
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have htau : 0 < tau (p : ℝ) (q : ℝ) := tau_pos hp hq
  have hm_log := isBigO_commonLowerSeq_log hlam hC_div
  have hchi := tendsto_chiLower_one hm_log
  have hfact :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          ((m ! : ℝ) / ((n : ℝ) ^ m * tau (p : ℝ) (q : ℝ) ^ ((m.choose 2 : ℝ) / 2))))
        atTop atTop :=
    tendsto_factorial_div_pow_mul_rpow_floor_atTop hp hq hC_top hC_div
  have hlow_top := hchi.pos_mul_atTop zero_lt_one hfact
  refine tendsto_atTop_mono' atTop ?_ hlow_top
  filter_upwards [eventually_two_mul_lt_of_isBigO_log_cs hm_log] with n h2m
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  have hmn : m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hchi_le := (chiDR_mem_Icc_chiLower_chiUpper h2m le_rfl (Nat.zero_le m)).1
  have hchi_nn : 0 ≤ chiLower n m := by
    rw [chiLower_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : 2 * (m : ℝ) < (n : ℝ) := by exact_mod_cast h2m
    have hbase : 0 ≤ 1 - 2 * (m : ℝ) / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]; linarith
    exact pow_nonneg hbase _
  have hbase_le :
      1 / tau (p : ℝ) (q : ℝ) ^ ((1 : ℝ) / 2) ≤
        taujk (p : ℝ) (q : ℝ) 1 2 / tau (p : ℝ) (q : ℝ) ^ 2 := by
    have hsplit : tau (p : ℝ) (q : ℝ) ^ 2 =
        tau (p : ℝ) (q : ℝ) ^ ((3 : ℝ) / 2) * tau (p : ℝ) (q : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add htau]
      norm_num
    rw [hsplit, div_le_div_iff₀ (Real.rpow_pos_of_pos htau _)
      (mul_pos (Real.rpow_pos_of_pos htau _) (Real.rpow_pos_of_pos htau _))]
    have hr1 : 0 < tau (p : ℝ) (q : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos htau _
    nlinarith
  have hpow_le :
      1 / tau (p : ℝ) (q : ℝ) ^ ((m.choose 2 : ℝ) / 2) ≤
        (taujk (p : ℝ) (q : ℝ) 1 2 / tau (p : ℝ) (q : ℝ) ^ 2) ^ m.choose 2 := by
    have hrpow_eq :
        (1 / tau (p : ℝ) (q : ℝ) ^ ((1 : ℝ) / 2)) ^ m.choose 2 =
          1 / tau (p : ℝ) (q : ℝ) ^ ((m.choose 2 : ℝ) / 2) := by
      rw [one_div_pow,
        ← Real.rpow_natCast (tau (p : ℝ) (q : ℝ) ^ ((1 : ℝ) / 2)) (m.choose 2),
        ← Real.rpow_mul htau.le]
      congr 2
      ring
    rw [← hrpow_eq]
    exact pow_le_pow_left₀ (by positivity) hbase_le (m.choose 2)
  have hcard_ratio :
      ((partialIsoPairSet (Fin n) (Fin n) m m 0).card : ℝ) /
          (Fintype.card (PartialInj (Fin n) (Fin n) m) : ℝ) ^ 2 =
        chiDR n m m 0 * ((m ! : ℝ) / (n : ℝ) ^ m) := by
    rw [card_partialIsoPairSet_div_sq (Fin n) (Fin n) (Fintype.card_fin n) (Fintype.card_fin n)
      le_rfl (Nat.zero_le m) h2m.le]
    simp [Nat.descFactorial_self]
  have hterm_ge :
      chiLower n m *
          ((m ! : ℝ) / ((n : ℝ) ^ m * tau (p : ℝ) (q : ℝ) ^ ((m.choose 2 : ℝ) / 2))) ≤
        termT (Fin n) (Fin n) p q m m 0 := by
    have hfac_nn : 0 ≤ (m ! : ℝ) / (n : ℝ) ^ m := by positivity
    have hpow_nn : 0 ≤ 1 / tau (p : ℝ) (q : ℝ) ^ ((m.choose 2 : ℝ) / 2) := by positivity
    have hchiDR_nn : 0 ≤ chiDR n m m 0 := hchi_nn.trans hchi_le
    rw [termT_self_zero_eq (Fin n) (Fin n) p q m, hcard_ratio]
    calc
      chiLower n m *
          ((m ! : ℝ) / ((n : ℝ) ^ m * tau (p : ℝ) (q : ℝ) ^ ((m.choose 2 : ℝ) / 2)))
        = (chiLower n m * ((m ! : ℝ) / (n : ℝ) ^ m)) *
            (1 / tau (p : ℝ) (q : ℝ) ^ ((m.choose 2 : ℝ) / 2)) := by
          field_simp
      _ ≤ (chiDR n m m 0 * ((m ! : ℝ) / (n : ℝ) ^ m)) *
            (taujk (p : ℝ) (q : ℝ) 1 2 / tau (p : ℝ) (q : ℝ) ^ 2) ^ m.choose 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hchi_le hfac_nn) hpow_le hpow_nn
            (mul_nonneg hchiDR_nn hfac_nn)
  have hsum_ge :
      termT (Fin n) (Fin n) p q m m 0 ≤
        ∑ d ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 0 m, termT (Fin n) (Fin n) p q m d r := by
    have hm_mem : m ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le m, le_rfl⟩
    have h0_mem : 0 ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩
    have h1 : termT (Fin n) (Fin n) p q m m 0 ≤
        ∑ r ∈ Finset.Icc 0 m, termT (Fin n) (Fin n) p q m m r :=
      Finset.single_le_sum (fun r _ ↦ termT_nonneg (Fin n) (Fin n) p q m m r) h0_mem
    have h2 : ∑ r ∈ Finset.Icc 0 m, termT (Fin n) (Fin n) p q m m r ≤
        ∑ d ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 0 m, termT (Fin n) (Fin n) p q m d r :=
      Finset.single_le_sum
        (f := fun d ↦ ∑ r ∈ Finset.Icc 0 m, termT (Fin n) (Fin n) p q m d r)
        (fun d _ ↦ Finset.sum_nonneg fun r _ ↦ termT_nonneg (Fin n) (Fin n) p q m d r) hm_mem
    exact h1.trans h2
  dsimp only
  rw [partialIsoSecondMomentRatio_apply,
    second_moment_ratio_eq_sum_termT (Fin n) (Fin n) hp hq hmn hmn]
  exact hterm_ge.trans hsum_ge

/-- On `(0, 1)^2 \setminus \mathbb{Y}`, the normalized second-moment ratio
`partialIsoSecondMomentRatio p q C` diverges to `∞` whenever `C n → ∞` and
`C n / \log n → 0`. -/
theorem tendsto_partialIsoSecondMomentRatio_atTop_of_not_mem (p q : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1)
    (hnot : ((p : ℝ), (q : ℝ)) ∉ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (partialIsoSecondMomentRatio p q C) atTop atTop := by
  have hge : tau (p : ℝ) (q : ℝ) ^ ((3 : ℝ) / 2) ≤
      max (taujk (p : ℝ) (q : ℝ) 1 2) (taujk (p : ℝ) (q : ℝ) 2 1) := by
    by_contra hlt
    exact hnot (mem_admissibleRegion_iff.mpr ⟨hp, hq, not_le.mp hlt⟩)
  rcases le_max_iff.mp hge with h12 | h21
  · exact tendsto_partialIsoSecondMomentRatio_atTop_of_taujk_one_two_ge hp hq h12 hC_top hC_div
  · have h12_qp : tau (q : ℝ) (p : ℝ) ^ ((3 : ℝ) / 2) ≤ taujk (q : ℝ) (p : ℝ) 1 2 := by
      rwa [tau_symm (p : ℝ) (q : ℝ), taujk_symm (p : ℝ) (q : ℝ) 2 1] at h21
    have hqp :=
      tendsto_partialIsoSecondMomentRatio_atTop_of_taujk_one_two_ge hq hp h12_qp hC_top hC_div
    exact hqp.congr' ((partialIsoSecondMomentRatio_eventually_symm hp hq hC_div).mono
      fun _ h ↦ h.symm)

private lemma not_tendsto_one_and_atTop {f : ℕ → ℝ}
    (h1 : Tendsto f atTop (𝓝 1)) (htop : Tendsto f atTop atTop) : False := by
  obtain ⟨_, hlt, hge⟩ :=
    ((h1.eventually (gt_mem_nhds one_lt_two)).and (htop.eventually_ge_atTop 2)).exists
  linarith

/-- Second-moment characterization of the admissible region `\mathbb{Y}`: for `p, q ∈ (0, 1)` and
`C n → ∞` with `C n / \log n → 0`, `(p, q) ∈ \mathbb{Y}` if and only if
`\lim_{n \to \infty} \mathbb{E}[N^2] / (\mathbb{E}[N])^2 = 1`. -/
theorem propc_admissible_iff_tendsto_one (p q : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ((p : ℝ), (q : ℝ)) ∈ admissibleRegion ↔
      Tendsto (partialIsoSecondMomentRatio p q C) atTop (𝓝 1) := by
  constructor
  · intro hpq
    exact (tendsto_second_moment_ratio_partialIsoCount_one hpq hC_top hC_div).congr fun n ↦
      (partialIsoSecondMomentRatio_apply p q C n).symm
  · intro h1
    by_contra hnot
    exact not_tendsto_one_and_atTop h1
      (tendsto_partialIsoSecondMomentRatio_atTop_of_not_mem p q hp hq hnot hC_top hC_div)

/-- Second-moment characterization of the complement `(0, 1)^2 \setminus \mathbb{Y}`: for
`p, q ∈ (0, 1)` and `C n → ∞` with `C n / \log n → 0`, `(p, q) ∉ \mathbb{Y}` if and only if
`\lim_{n \to \infty} \mathbb{E}[N^2] / (\mathbb{E}[N])^2 = \infty`. -/
theorem propc_not_admissible_iff_tendsto_atTop (p q : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (hq : (q : ℝ) ∈ Set.Ioo 0 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ((p : ℝ), (q : ℝ)) ∉ admissibleRegion ↔
      Tendsto (partialIsoSecondMomentRatio p q C) atTop atTop := by
  constructor
  · intro hnot
    exact tendsto_partialIsoSecondMomentRatio_atTop_of_not_mem p q hp hq hnot hC_top hC_div
  · intro htop hpq
    exact not_tendsto_one_and_atTop
      ((tendsto_second_moment_ratio_partialIsoCount_one hpq hC_top hC_div).congr fun n ↦
        (partialIsoSecondMomentRatio_apply p q C n).symm) htop

/-- Set-level identity characterizing `admissibleRegion` inside `(0, 1) × (0, 1)` as the locus
where `partialIsoSecondMomentRatio` converges to `1`. -/
theorem admissibleRegion_eq_setOf_tendsto_one {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    admissibleRegion =
      {x : ℝ × ℝ |
        ∃ (hp : x.1 ∈ Set.Ioo (0 : ℝ) 1) (hq : x.2 ∈ Set.Ioo (0 : ℝ) 1),
          Tendsto (partialIsoSecondMomentRatio (probUnit hp) (probUnit hq) C) atTop (𝓝 1)} := by
  ext ⟨p, q⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hpq
    rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
    refine ⟨hp, hq, ?_⟩
    exact (propc_admissible_iff_tendsto_one (probUnit hp) (probUnit hq) hp hq hC_top hC_div).mp
      hpq
  · rintro ⟨hp, hq, h1⟩
    exact (propc_admissible_iff_tendsto_one (probUnit hp) (probUnit hq) hp hq hC_top hC_div).mpr
      h1

/-- Set-level identity characterizing `(0, 1) × (0, 1) \setminus admissibleRegion` as the locus
where `partialIsoSecondMomentRatio` diverges to `∞`. -/
theorem sdiff_admissibleRegion_eq_setOf_tendsto_atTop {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) \ admissibleRegion =
      {x : ℝ × ℝ |
        ∃ (hp : x.1 ∈ Set.Ioo (0 : ℝ) 1) (hq : x.2 ∈ Set.Ioo (0 : ℝ) 1),
          Tendsto (partialIsoSecondMomentRatio (probUnit hp) (probUnit hq) C) atTop atTop} := by
  ext ⟨p, q⟩
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp, hq⟩, hnot⟩
    refine ⟨hp, hq, ?_⟩
    exact (propc_not_admissible_iff_tendsto_atTop (probUnit hp) (probUnit hq) hp hq hC_top
      hC_div).mp hnot
  · rintro ⟨hp, hq, htop⟩
    refine ⟨⟨hp, hq⟩, ?_⟩
    exact (propc_not_admissible_iff_tendsto_atTop (probUnit hp) (probUnit hq) hp hq hC_top
      hC_div).mpr htop

end AdmissibleRegionCharacterization

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma tendsto_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_log_div_log_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Concrete intended-domain non-vacuity witness for `thm2_phase_transition` and
`propc_admissible_iff_tendsto_one` at `(p₀, q₀) = (1/2, 1/2)` and `C₀ n = \log \log n`, jointly
verifying all hypotheses and concluding Phase I `→ 1`, Phase II `→ 0`, threshold divergence, and
second-moment ratio `→ 1`. -/
theorem thm2_nonvacuous_witness :
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let q₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let C₀ : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
    ((p₀ : ℝ), (q₀ : ℝ)) ∈ admissibleRegion ∧
      (p₀ : ℝ) ∈ Set.Ioo 0 1 ∧
      (q₀ : ℝ) ∈ Set.Ioo 0 1 ∧
      Tendsto C₀ atTop atTop ∧
      Tendsto (fun n : ℕ ↦ C₀ n / Real.log n) atTop (𝓝 0) ∧
      Tendsto (commonLowerSeq (p₀ : ℝ) (q₀ : ℝ) C₀) atTop atTop ∧
      Tendsto (commonUpperSeq (p₀ : ℝ) (q₀ : ℝ) C₀) atTop atTop ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin n) (Fin n) p₀ q₀).real
            {z | IsMIsomorphic (commonLowerSeq (p₀ : ℝ) (q₀ : ℝ) C₀ n) z.1 z.2})
        atTop (𝓝 1) ∧
      Tendsto
        (fun n : ℕ ↦
          (pairGraphMeasure (Fin n) (Fin n) p₀ q₀).real
            {z | IsMIsomorphic (commonUpperSeq (p₀ : ℝ) (q₀ : ℝ) C₀ n) z.1 z.2})
        atTop (𝓝 0) ∧
      Tendsto (partialIsoSecondMomentRatio p₀ q₀ C₀) atTop (𝓝 1) := by
  dsimp only
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let C₀ : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
  have hp₀ : (p₀ : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num [p₀], by norm_num [p₀]⟩
  have hq₀ : (q₀ : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num [q₀], by norm_num [q₀]⟩
  have hpq₀ : ((p₀ : ℝ), (q₀ : ℝ)) ∈ admissibleRegion := half_half_mem_admissibleRegion
  have hC₀_top : Tendsto C₀ atTop atTop := tendsto_log_log_atTop
  have hC₀_div : Tendsto (fun n : ℕ ↦ C₀ n / Real.log n) atTop (𝓝 0) :=
    tendsto_log_log_div_log_zero
  obtain ⟨hmL, hmU, hI, hII⟩ := thm2_phase_transition p₀ q₀ hpq₀ hC₀_top hC₀_div
  have hrat :=
    (propc_admissible_iff_tendsto_one p₀ q₀ hp₀ hq₀ hC₀_top hC₀_div).mp hpq₀
  exact ⟨hpq₀, hp₀, hq₀, hC₀_top, hC₀_div, hmL, hmU, hI, hII, hrat⟩

/-- Concrete intended-domain non-vacuity witness for `propc_not_admissible_iff_tendsto_atTop` at
`(p₁, q₁) = (1/10, 9/10) ∈ (0, 1)^2 \setminus \mathbb{Y}` and `C₀ n = \log \log n`, jointly
verifying all hypotheses and concluding `Tendsto (partialIsoSecondMomentRatio p₁ q₁ C₀) atTop
atTop`. -/
theorem propc_complement_nonvacuous_witness :
    let p₁ : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let q₁ : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
    let C₀ : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
    (p₁ : ℝ) ∈ Set.Ioo 0 1 ∧
      (q₁ : ℝ) ∈ Set.Ioo 0 1 ∧
      ((p₁ : ℝ), (q₁ : ℝ)) ∉ admissibleRegion ∧
      Tendsto C₀ atTop atTop ∧
      Tendsto (fun n : ℕ ↦ C₀ n / Real.log n) atTop (𝓝 0) ∧
      Tendsto (partialIsoSecondMomentRatio p₁ q₁ C₀) atTop atTop := by
  dsimp only
  let p₁ : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let q₁ : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  let C₀ : ℕ → ℝ := fun n ↦ Real.log (Real.log n)
  have hp₁ : (p₁ : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num [p₁], by norm_num [p₁]⟩
  have hq₁ : (q₁ : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num [q₁], by norm_num [q₁]⟩
  have hnot : ((p₁ : ℝ), (q₁ : ℝ)) ∉ admissibleRegion :=
    tenth_nine_tenths_not_mem_admissibleRegion
  have hC₀_top : Tendsto C₀ atTop atTop := tendsto_log_log_atTop
  have hC₀_div : Tendsto (fun n : ℕ ↦ C₀ n / Real.log n) atTop (𝓝 0) :=
    tendsto_log_log_div_log_zero
  have hdiv :=
    (propc_not_admissible_iff_tendsto_atTop p₁ q₁ hp₁ hq₁ hC₀_top hC₀_div).mp hnot
  exact ⟨hp₁, hq₁, hnot, hC₀_top, hC₀_div, hdiv⟩

end NonVacuityWitnesses

end Papers.arxiv_2410_00214
