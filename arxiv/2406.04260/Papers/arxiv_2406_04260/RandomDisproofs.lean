module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04260.Defs
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Refutations of Observation (ii) and Literal Explicit Constant Formulas

This module provides `sorry`-free disproofs under standard Lean axioms of two classes of literal
compiled claims in Girão and Hurley (arXiv:2406.04260):

1. **Observation (ii) in Sections 3 and 4**: for every $d \ge 2^{20}$ and sufficiently large $n$,
   no graph $G$ on `Fin n` with at least $n / 2$ vertices of degree at least $d / 2$ can avoid a
   subset $S$ with $|S| \in [n / (200 d \log d),\, n / (100 d \log d)]$ and
   $e(G[S]) > (1 + 1 / 5) |S|$. Consequently, in the binomial random graph $G(n, d / n)$ with
   $d > 2^{20 \Delta}$ ($\Delta \ge 1$), the probability of Observation (ii) is at most $1 / 2$ for
   all sufficiently large $n$ and therefore does not tend to $1$.
2. **Boundary failures of the literal explicit formulas** in the 2-colour induced size Ramsey,
   density induced size Ramsey, and $q$-colour induced size Ramsey theorems (when $\Delta = 1$,
   $\varepsilon = 1$, or $q = 1$, where $\log \Delta$, $\log(1 / \varepsilon)$, or $\log q$
   vanishes).
-/

public section

namespace Papers.arxiv_2406_04260

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### Observation (ii) event and deterministic/probabilistic refutations -/

/-- The literal compiled Observation (ii) event on `SimpleGraph (Fin n)` with parameter `d`: every
subset $S \subseteq \mathrm{Fin}\, n$ with
$n / (200 d \log d) \le |S| \le n / (100 d \log d)$ spans at most $(1 + 1 / 5) |S|$ edges. -/
def ObservationIIEvent (n : ℕ) (d : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ (S : Finset (Fin n)),
    (n : ℝ) / (200 * d * Real.log d) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (n : ℝ) / (100 * d * Real.log d) →
    ∀ [DecidableRel G.Adj],
      ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (1 + 1 / 5 : ℝ) * (S.card : ℝ)}

/-- Definitional unfolding of `ObservationIIEvent`. -/
lemma observationIIEvent_def (n : ℕ) (d : ℝ) :
    ObservationIIEvent n d =
      {G | ∀ (S : Finset (Fin n)),
        (n : ℝ) / (200 * d * Real.log d) ≤ (S.card : ℝ) →
        (S.card : ℝ) ≤ (n : ℝ) / (100 * d * Real.log d) →
        ∀ [DecidableRel G.Adj],
          ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤
            (1 + 1 / 5 : ℝ) * (S.card : ℝ)} := by rfl

/-- Membership characterization for `ObservationIIEvent`. -/
@[simp]
theorem mem_observationIIEvent_iff {n : ℕ} {d : ℝ} {G : SimpleGraph (Fin n)} :
    G ∈ ObservationIIEvent n d ↔
      ∀ (S : Finset (Fin n)),
        (n : ℝ) / (200 * d * Real.log d) ≤ (S.card : ℝ) →
        (S.card : ℝ) ≤ (n : ℝ) / (100 * d * Real.log d) →
        ∀ [DecidableRel G.Adj],
          ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤
            (1 + 1 / 5 : ℝ) * (S.card : ℝ) := by rfl

section ObservationIIHelpers

private lemma log_ge_thirteen {d : ℝ} (hd : (2 : ℝ) ^ 20 ≤ d) :
    (13 : ℝ) ≤ Real.log d := by
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have h1 : Real.log ((2 : ℝ) ^ 20) ≤ Real.log d :=
    Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at h1
  norm_num at h1
  linarith

private lemma log_le_ratio {d : ℝ} (hd : (2 : ℝ) ^ 20 ≤ d) :
    Real.log d ≤ 14 * d / (2 : ℝ) ^ 20 := by
  have h20_pos : (0 : ℝ) < (2 : ℝ) ^ 20 := by positivity
  set t : ℝ := d / (2 : ℝ) ^ 20
  have ht1 : 1 ≤ t := (one_le_div h20_pos).mpr hd
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hd_eq : d = (2 : ℝ) ^ 20 * t := by
    dsimp only [t]
    field_simp
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by
    have h := Real.log_two_lt_d9
    linarith
  have hlogd : Real.log d = 20 * Real.log 2 + Real.log t := by
    rw [hd_eq, Real.log_mul (ne_of_gt h20_pos) (ne_of_gt ht_pos), Real.log_pow]
    norm_num
  have h1 : Real.log d ≤ 14 * t := by linarith
  have h2 : 14 * t = 14 * d / (2 : ℝ) ^ 20 := by
    dsimp only [t]
    ring
  linarith

private lemma measurableSet_fin_nat {n : ℕ} (s : Set (Fin n → ℕ)) : MeasurableSet s := by
  have hs : s = ⋃ ω ∈ s, ({ω} : Set (Fin n → ℕ)) := (Set.biUnion_of_singleton s).symm
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun ω _ ↦ ?_
  have hsing : ({ω} : Set (Fin n → ℕ)) = Set.univ.pi fun i ↦ ({ω i} : Set ℕ) := by
    ext f
    simp [funext_iff]
  rw [hsing]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _

private lemma bernoulli_real_singleton_one (p : unitInterval) :
    Ber((1 : ℕ), 0, p).real ({1} : Set ℕ) = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)

private lemma bernoulli_real_singleton_zero (p : unitInterval) :
    Ber((1 : ℕ), 0, p).real ({0} : Set ℕ) = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl

private lemma ae_zero_or_one_pi_bernoulli {n : ℕ} (p : unitInterval) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)),
      ∀ i : Fin n, ω i = 0 ∨ ω i = 1 := by
  set P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hlaw : HasLaw (fun ω : Fin n → ℕ ↦ ω i) Ber((1 : ℕ), 0, p) P :=
    hasLaw_eval_pi_bernoulliMeasure p i
  have h01_real : P.real {ω | ω i = 0 ∨ ω i = 1} = 1 := by
    have hunion : ({ω : Fin n → ℕ | ω i = 0 ∨ ω i = 1} : Set (Fin n → ℕ)) =
        {ω | ω i = 0} ∪ {ω | ω i = 1} := by ext ω; simp
    have hdisj : Disjoint ({ω : Fin n → ℕ | ω i = 0} : Set (Fin n → ℕ)) {ω | ω i = 1} := by
      rw [Set.disjoint_left]
      intro ω h0 h1
      simp only [Set.mem_ofPred_eq] at h0 h1
      omega
    rw [hunion, measureReal_union hdisj (measurableSet_fin_nat _),
      measureReal_eq_zero_of_hasLaw_bernoulliMeasure hlaw,
      measureReal_eq_one_of_hasLaw_bernoulliMeasure hlaw]
    ring
  have hcomp_real : P.real ({ω : Fin n → ℕ | ¬(ω i = 0 ∨ ω i = 1)}) = 0 := by
    have hc : ({ω : Fin n → ℕ | ¬(ω i = 0 ∨ ω i = 1)} : Set (Fin n → ℕ)) =
        ({ω | ω i = 0 ∨ ω i = 1})ᶜ := rfl
    rw [hc, probReal_compl_eq_one_sub (measurableSet_fin_nat _), h01_real, sub_self]
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hcomp_real

private lemma cylinder_two_ones_prob {n : ℕ} (p : unitInterval)
    (v : Fin n) (U e : Finset (Fin n)) (hvU : v ∉ U) (heU : e ⊆ U) (hecard : e.card = 2) :
    (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)).real
      (Set.univ.pi fun i : Fin n ↦
        if i ∈ e then ({1} : Set ℕ) else if i ∈ U ∨ i = v then ({0} : Set ℕ) else Set.univ) =
      (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (U.card - 1) := by
  set P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  let s : Fin n → Set ℕ := fun i ↦
    if i ∈ e then ({1} : Set ℕ) else if i ∈ U ∨ i = v then ({0} : Set ℕ) else Set.univ
  have hpi : P (Set.univ.pi s) = ∏ i : Fin n, Ber((1 : ℕ), 0, p) (s i) := Measure.pi_pi _ s
  rw [Measure.real_def, hpi, ENNReal.toReal_prod]
  have hterm : ∀ i : Fin n,
      (Ber((1 : ℕ), 0, p) (s i)).toReal =
        if i ∈ e then (p : ℝ) else if i ∈ insert v (U \ e) then 1 - (p : ℝ) else 1 := by
    intro i
    change Ber((1 : ℕ), 0, p).real (s i) = _
    by_cases hie : i ∈ e
    · simp only [s, hie, ↓reduceIte]
      exact bernoulli_real_singleton_one p
    · have hiff : (i ∈ U ∨ i = v) ↔ i ∈ insert v (U \ e) := by
        simp [hie, or_comm]
      by_cases hiUv : i ∈ U ∨ i = v
      · simp only [s, hie, hiUv, ↓reduceIte, hiff.mp hiUv]
        exact bernoulli_real_singleton_zero p
      · have hni : i ∉ insert v (U \ e) := mt hiff.mpr hiUv
        simp only [s, hie, hiUv, ↓reduceIte, hni, Measure.real_def, measure_univ,
          ENNReal.toReal_one]
  simp_rw [hterm]
  have hdisj : Disjoint e (insert v (U \ e)) := by
    rw [Finset.disjoint_left]
    intro i hie hiins
    rcases Finset.mem_insert.mp hiins with rfl | hiUe
    · exact hvU (heU hie)
    · exact (Finset.mem_sdiff.mp hiUe).2 hie
  have hprod_split :
      ∏ i : Fin n, (if i ∈ e then (p : ℝ) else if i ∈ insert v (U \ e) then 1 - (p : ℝ) else 1) =
        (∏ i ∈ e, (p : ℝ)) * (∏ i ∈ insert v (U \ e), (1 - (p : ℝ))) := by
    have h1 : ∀ i : Fin n,
        (if i ∈ e then (p : ℝ) else if i ∈ insert v (U \ e) then 1 - (p : ℝ) else 1) =
          (if i ∈ e then (p : ℝ) else 1) * (if i ∈ insert v (U \ e) then 1 - (p : ℝ) else 1) := by
      intro i
      by_cases hie : i ∈ e
      · have hni : i ∉ insert v (U \ e) := Finset.disjoint_left.mp hdisj hie
        simp [hie, hni]
      · simp [hie]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hprod_split, Finset.prod_const, Finset.prod_const, hecard]
  have hv_not_sdiff : v ∉ U \ e := fun h ↦ hvU (Finset.mem_sdiff.mp h).1
  have hcard_ins : (insert v (U \ e)).card = U.card - 1 := by
    rw [Finset.card_insert_of_notMem hv_not_sdiff, Finset.card_sdiff_of_subset heU, hecard]
    have h2le : 2 ≤ U.card := hecard ▸ Finset.card_le_card heU
    omega
  rw [hcard_ins]

private lemma prob_two_neighbors_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : unitInterval) (v : Fin n) {D₀ : ℕ} (hD₀ : D₀ ≤ G.degree v) :
    (D₀.choose 2 : ℝ) * ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (D₀ - 1)) ≤
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)).real
        {ω : Fin n → ℕ |
          ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card} := by
  set P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
  have hdeg : D₀ ≤ (G.neighborFinset v).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hD₀
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdeg
  have hvU : v ∉ U := fun hv ↦ G.notMem_neighborFinset_self v (hUsub hv)
  let rect : Finset (Fin n) → Set (Fin n → ℕ) := fun e ↦
    Set.univ.pi fun i : Fin n ↦
      if i ∈ e then ({1} : Set ℕ) else if i ∈ U ∨ i = v then ({0} : Set ℕ) else Set.univ
  have hsub : (⋃ e ∈ U.powersetCard 2, rect e) ⊆
      {ω : Fin n → ℕ | ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card} := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨e, he, hωe⟩ := hω
    obtain ⟨heU, hecard⟩ := Finset.mem_powersetCard.mp he
    have hve : v ∉ e := fun hv ↦ hvU (heU hv)
    have hωv : ω v = 0 := by
      have hv_mem := hωe v (Set.mem_univ v)
      simpa [hve] using hv_mem
    have hes : e ⊆ (G.neighborFinset v).filter (fun u ↦ ω u = 1) := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨hUsub (heU hu), ?_⟩
      have hu_mem := hωe u (Set.mem_univ u)
      simpa [hu] using hu_mem
    refine ⟨hωv, ?_⟩
    exact hecard ▸ Finset.card_le_card hes
  have hdisj : (↑(U.powersetCard 2) : Set (Finset (Fin n))).PairwiseDisjoint rect := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨he₁U, he₁card⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp he₁)
    obtain ⟨he₂U, he₂card⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp he₂)
    have hnsub : ¬ e₁ ⊆ e₂ := fun hsub12 ↦
      hne (Finset.eq_of_subset_of_card_le hsub12 (by omega))
    obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.mp hnsub
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω1 hω2
    have h1 : ω u = 1 := by simpa [hu1] using hω1 u (Set.mem_univ u)
    have h2 : ω u = 0 := by simpa [hu2, he₁U hu1] using hω2 u (Set.mem_univ u)
    omega
  have hmono : P.real (⋃ e ∈ U.powersetCard 2, rect e) ≤
      P.real {ω : Fin n → ℕ |
        ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card} :=
    measureReal_mono hsub
  rw [measureReal_biUnion_finset hdisj (fun e _ ↦ measurableSet_fin_nat (rect e))] at hmono
  have hsum : ∑ e ∈ U.powersetCard 2, P.real (rect e) =
      (D₀.choose 2 : ℝ) * ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (D₀ - 1)) := by
    have hconst : ∀ e ∈ U.powersetCard 2,
        P.real (rect e) = (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (D₀ - 1) := by
      intro e he
      obtain ⟨heU, hecard⟩ := Finset.mem_powersetCard.mp he
      rw [cylinder_two_ones_prob p v U e hvU heU hecard, hUcard]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hUcard,
      nsmul_eq_mul]
  linarith

private lemma induced_edgeFinset_card_ge_two_mul {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {S₀ T' : Finset (Fin n)} (hdisj : Disjoint S₀ T')
    (hdeg : ∀ v ∈ T', 2 ≤ ((G.neighborFinset v).filter (fun u ↦ u ∈ S₀)).card) :
    2 * T'.card ≤ (G.induce ((S₀ ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset.card := by
  classical
  let S : Finset (Fin n) := S₀ ∪ T'
  let pairs : Finset (Fin n × Fin n) :=
    T'.biUnion fun v ↦ ((G.neighborFinset v).filter (fun u ↦ u ∈ S₀)).image fun u ↦ (v, u)
  have hpairs_card : 2 * T'.card ≤ pairs.card := by
    have hdisj_p : (↑T' : Set (Fin n)).PairwiseDisjoint
        (fun v ↦ ((G.neighborFinset v).filter (fun u ↦ u ∈ S₀)).image fun u ↦ (v, u)) := by
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hx2
      exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.card_biUnion hdisj_p]
    calc 2 * T'.card = ∑ _v ∈ T', 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ T', (((G.neighborFinset v).filter (fun u ↦ u ∈ S₀)).image
            fun u ↦ (v, u)).card := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2)]
          exact hdeg v hv
  have hcard : pairs.card ≤ (G.induce (S : Set (Fin n))).edgeFinset.card := by
    let g : {p // p ∈ pairs} → Sym2 (S : Set (Fin n)) := fun ⟨p, hp⟩ ↦ by
      have hp' := Finset.mem_biUnion.mp hp
      have hp1 : p.1 ∈ S := by
        obtain ⟨v, hv, hmem⟩ := hp'
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hmem
        have : p.1 = v := (Prod.mk.inj heq).1.symm
        exact Finset.mem_coe.mpr (Finset.mem_union_right S₀ (this ▸ hv))
      have hp2 : p.2 ∈ S := by
        obtain ⟨v, _, hmem⟩ := hp'
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
        have : p.2 = u := (Prod.mk.inj heq).2.symm
        exact Finset.mem_coe.mpr
          (Finset.mem_union_left T' (this ▸ (Finset.mem_filter.mp hu).2))
      exact s(⟨p.1, hp1⟩, ⟨p.2, hp2⟩)
    have hg_mem : ∀ x ∈ pairs.attach, g x ∈ (G.induce (S : Set (Fin n))).edgeFinset := by
      rintro ⟨p, hp⟩ _
      rw [SimpleGraph.mem_edgeFinset]
      obtain ⟨v, hv, hmem⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
      have h1 : p.1 = v := (Prod.mk.inj heq).1.symm
      have h2 : p.2 = u := (Prod.mk.inj heq).2.symm
      have hadj : G.Adj p.1 p.2 := by
        rw [h1, h2]
        exact (SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_filter.mp hu).1
      exact hadj
    have hg_inj : Set.InjOn g (pairs.attach : Set {p // p ∈ pairs}) := by
      rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ heq
      obtain ⟨vp, hvp, hmemp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨up, hup, heqp⟩ := Finset.mem_image.mp hmemp
      have hp1 : p.1 ∈ T' := (Prod.mk.inj heqp).1 ▸ hvp
      have hp2 : p.2 ∈ S₀ := (Prod.mk.inj heqp).2 ▸ (Finset.mem_filter.mp hup).2
      obtain ⟨vq, hvq, hmemq⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨uq, huq, heqq⟩ := Finset.mem_image.mp hmemq
      have hq1 : q.1 ∈ T' := (Prod.mk.inj heqq).1 ▸ hvq
      have hq2 : q.2 ∈ S₀ := (Prod.mk.inj heqq).2 ▸ (Finset.mem_filter.mp huq).2
      have hsym := Sym2.eq_iff.mp heq
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      · exfalso
        have hval : p.1 = q.2 := congrArg Subtype.val h1
        exact Finset.disjoint_left.mp hdisj (hval ▸ hq2) hp1
    simpa [Finset.card_attach] using Finset.card_le_card_of_injOn g hg_mem hg_inj
  exact hpairs_card.trans hcard

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = (f i + fun a ↦ ∑ j ∈ s, f j a) := by
      ext a
      simp [Finset.sum_insert hi]
    rw [heq]
    exact hfi.add hfs

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ :=
      integrable_finset_sum_real s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

end ObservationIIHelpers

/-- **Deterministic refutation of Observation (ii)**: for every $d \ge 2^{20}$, there exists $N_0$
such that for every $n \ge N_0$ and every graph $G$ on `Fin n` with at least $n / 2$ vertices of
degree at least $d / 2$, there is a subset $S \subseteq \mathrm{Fin}\, n$ with
$n / (200 d \log d) \le |S| \le n / (100 d \log d)$ and
$e(G[S]) > (1 + 1 / 5) |S|$. -/
theorem exists_dense_subset_in_window_of_many_high_degree {d : ℝ} (hd : (2 : ℝ) ^ 20 ≤ d) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (n : ℝ) / 2 ≤
        ((Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))).card : ℝ) →
      ∃ S : Finset (Fin n),
        (n : ℝ) / (200 * d * Real.log d) ≤ (S.card : ℝ) ∧
        (S.card : ℝ) ≤ (n : ℝ) / (100 * d * Real.log d) ∧
        (1 + 1 / 5 : ℝ) * (S.card : ℝ) <
          ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have hlog13 : (13 : ℝ) ≤ Real.log d := log_ge_thirteen hd
  have hlog_pos : (0 : ℝ) < Real.log d := lt_of_lt_of_le (by norm_num) hlog13
  have hlog_ub : Real.log d ≤ 14 * d / (2 : ℝ) ^ 20 := log_le_ratio hd
  set α : ℝ := 1 / (600 * d * Real.log d)
  have hα_pos : 0 < α := by positivity
  have hα_lt_one : α < 1 := by
    dsimp only [α]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) < 600 * (2 : ℝ) ^ 20 * 13 := by norm_num
    nlinarith
  let pα : unitInterval := ⟨α, le_of_lt hα_pos, le_of_lt hα_lt_one⟩
  refine ⟨Nat.ceil (150 / α ^ 2) + 1, fun n hn G _ hdeg ↦ ?_⟩
  have hn_gt : 150 / α ^ 2 < (n : ℝ) := by
    have h1 : 150 / α ^ 2 ≤ (Nat.ceil (150 / α ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (150 / α ^ 2) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_gt
  set P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, pα)
  let D₀ : ℕ := Nat.ceil (d / 2)
  have hD₀_ge : d / 2 ≤ (D₀ : ℝ) := Nat.le_ceil (d / 2)
  have hD₀_lt : (D₀ : ℝ) < d / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD₀_choose : (3 / 25 : ℝ) * d ^ 2 ≤ (D₀.choose 2 : ℝ) := by
    have hchoose : (D₀.choose 2 : ℝ) = (D₀ : ℝ) * ((D₀ : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1le : 1 ≤ D₀ := by
        have : (1 : ℝ) < (D₀ : ℝ) := by linarith
        exact_mod_cast le_of_lt this
      have hmul : 2 ∣ D₀ * (D₀ - 1) := Nat.even_mul_pred_self D₀ |>.two_dvd
      rw [Nat.cast_div hmul (by norm_num), Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one,
        Nat.cast_ofNat]
    rw [hchoose]
    have h220 : (1048576 : ℝ) ≤ d := by norm_num at hd; exact hd
    nlinarith
  have hpow_ge : (9 / 10 : ℝ) ≤ (1 - α) ^ (D₀ - 1) := by
    have hbern : 1 - ((D₀ - 1 : ℕ) : ℝ) * α ≤ (1 - α) ^ (D₀ - 1) := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -α by linarith) (D₀ - 1)
      simpa [sub_eq_add_neg, neg_mul] using h
    have hD₀_mul : ((D₀ - 1 : ℕ) : ℝ) * α ≤ 1 / 10 := by
      have hle : ((D₀ - 1 : ℕ) : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast Nat.sub_le D₀ 1
      have h220 : (1048576 : ℝ) ≤ d := by norm_num at hd; exact hd
      have hden : 600 * d * Real.log d ≥ 7800 * d := by nlinarith
      have hnum : (D₀ : ℝ) ≤ d := by linarith
      have h1 : (D₀ : ℝ) * α ≤ d / (7800 * d) := by
        dsimp only [α]
        rw [mul_one_div]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      have h2 : d / (7800 * d) = 1 / 7800 := by field_simp
      nlinarith
    linarith
  have hper_v : ∀ v : Fin n, d / 2 ≤ (G.degree v : ℝ) →
      13 * α ≤ P.real
        {ω : Fin n → ℕ |
          ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card} := by
    intro v hv
    have hD₀_le : D₀ ≤ G.degree v := Nat.ceil_le.mpr hv
    have hprob := prob_two_neighbors_ge G pα v hD₀_le
    have hprod_ge : 13 * α ≤ (D₀.choose 2 : ℝ) * (α ^ 2 * (1 - α) ^ (D₀ - 1)) := by
      have h1 : (3 / 25 : ℝ) * d ^ 2 * (α ^ 2 * (9 / 10 : ℝ)) ≤
          (D₀.choose 2 : ℝ) * (α ^ 2 * (1 - α) ^ (D₀ - 1)) := by
        gcongr
      have hαd : d * α = 1 / (600 * Real.log d) := by
        dsimp only [α]
        field_simp
      have hratio : (2 : ℝ) ^ 20 / 14 ≤ d / Real.log d := by
        rw [div_le_div_iff₀ (by norm_num) hlog_pos]
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20)).mp hlog_ub
        linarith
      have hsimp : (3 / 25 : ℝ) * d ^ 2 * (α ^ 2 * (9 / 10 : ℝ)) =
          (27 / 150000 : ℝ) * (d / Real.log d) * α := by
        dsimp only [α]
        field_simp
        ring
      rw [hsimp] at h1
      have hnum : (13 : ℝ) ≤ (27 / 150000 : ℝ) * ((2 : ℝ) ^ 20 / 14) := by norm_num
      nlinarith
    exact hprod_ge.trans (by simpa [pα] using hprob)
  let Ev : Fin n → Set (Fin n → ℕ) := fun v ↦
    {ω : Fin n → ℕ | ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card}
  let B : Set (Fin n → ℕ) :=
    {ω : Fin n → ℕ |
      ((∑ i : Fin n, ω i : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * (α * (n : ℝ)) ∨
      (6 / 5 : ℝ) * (α * (n : ℝ)) ≤ ((∑ i : Fin n, ω i : ℕ) : ℝ)}
  have hPB : P.real B ≤ 150 / (α * (n : ℝ)) := by
    have hlaw : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, pα) P := by
      simpa using hasLaw_sum_pi_bernoulliMeasure (Fin n) pα
    have hlo : P.real {ω : Fin n → ℕ |
        ((∑ i : Fin n, ω i : ℕ) : ℝ) ≤ (1 - (1 / 5 : ℝ)) * ((pα : ℝ) * (n : ℝ))} ≤
        Real.exp (-((pα : ℝ) * (n : ℝ)) * (1 / 5 : ℝ) ^ 2 / 2) :=
      measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw (by norm_num)
    have hhi : P.real {ω : Fin n → ℕ |
        (1 + (1 / 5 : ℝ)) * ((pα : ℝ) * (n : ℝ)) ≤ ((∑ i : Fin n, ω i : ℕ) : ℝ)} ≤
        Real.exp (-((pα : ℝ) * (n : ℝ)) * (1 / 5 : ℝ) ^ 2 / 3) :=
      measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hlaw
        (by norm_num) (by norm_num)
    have hunion : B =
        {ω : Fin n → ℕ |
          ((∑ i : Fin n, ω i : ℕ) : ℝ) ≤ (1 - (1 / 5 : ℝ)) * ((pα : ℝ) * (n : ℝ))} ∪
        {ω : Fin n → ℕ |
          (1 + (1 / 5 : ℝ)) * ((pα : ℝ) * (n : ℝ)) ≤ ((∑ i : Fin n, ω i : ℕ) : ℝ)} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_union, pα]
      norm_num
    have hsub : P.real B ≤
        Real.exp (-(α * (n : ℝ)) / 50) + Real.exp (-(α * (n : ℝ)) / 75) := by
      rw [hunion]
      refine (measureReal_union_le _ _).trans ?_
      have hlo_eq : -((pα : ℝ) * (n : ℝ)) * (1 / 5 : ℝ) ^ 2 / 2 = -(α * (n : ℝ)) / 50 := by
        dsimp only [pα]
        ring
      have hhi_eq : -((pα : ℝ) * (n : ℝ)) * (1 / 5 : ℝ) ^ 2 / 3 = -(α * (n : ℝ)) / 75 := by
        dsimp only [pα]
        ring
      rw [hlo_eq] at hlo
      rw [hhi_eq] at hhi
      linarith
    have hexp_le : Real.exp (-(α * (n : ℝ)) / 50) ≤ Real.exp (-(α * (n : ℝ)) / 75) := by
      apply Real.exp_le_exp.mpr
      have : 0 < α * (n : ℝ) := by positivity
      linarith
    have h75 : Real.exp (-(α * (n : ℝ)) / 75) ≤ 75 / (α * (n : ℝ)) := by
      have hx : 0 < α * (n : ℝ) / 75 := by positivity
      have h1 : α * (n : ℝ) / 75 ≤ Real.exp (α * (n : ℝ) / 75) := by
        linarith [Real.add_one_le_exp (α * (n : ℝ) / 75)]
      rw [show -(α * (n : ℝ)) / 75 = -(α * (n : ℝ) / 75) by ring, Real.exp_neg]
      calc (Real.exp (α * (n : ℝ) / 75))⁻¹ ≤ (α * (n : ℝ) / 75)⁻¹ :=
            inv_anti₀ hx h1
        _ = 75 / (α * (n : ℝ)) := by rw [inv_div]
    have hadd : 75 / (α * (n : ℝ)) + 75 / (α * (n : ℝ)) = 150 / (α * (n : ℝ)) := by ring
    linarith
  let S₀ : (Fin n → ℕ) → Finset (Fin n) := fun ω ↦ Finset.univ.filter (fun i ↦ ω i = 1)
  let T : (Fin n → ℕ) → Finset (Fin n) := fun ω ↦
    Finset.univ.filter (fun v ↦
      ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card)
  have hex : ∃ ω : Fin n → ℕ, (∀ i : Fin n, ω i = 0 ∨ ω i = 1) ∧ ω ∉ B ∧
      3 * (S₀ ω).card ≤ (T ω).card := by
    by_contra hall
    push Not at hall
    have hpt : ∀ᵐ ω ∂P,
        ((T ω).card : ℝ) ≤
          3 * ((∑ i : Fin n, ω i : ℕ) : ℝ) + (n : ℝ) * B.indicator (1 : (Fin n → ℕ) → ℝ) ω := by
      filter_upwards [ae_zero_or_one_pi_bernoulli pα] with ω h01
      have hsum_eq : (∑ i : Fin n, ω i) = (S₀ ω).card := by
        calc ∑ i : Fin n, ω i
            = ∑ i : Fin n, if ω i = 1 then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rcases h01 i with h0 | h1
                · simp [h0]
                · simp [h1]
          _ = (S₀ ω).card := by simp [S₀]
      by_cases hωB : ω ∈ B
      · have hTn : ((T ω).card : ℝ) ≤ (n : ℝ) := by
          have : (T ω).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        simp only [Set.indicator_of_mem hωB, Pi.one_apply, mul_one]
        have hnn : (0 : ℝ) ≤ 3 * ((∑ i : Fin n, ω i : ℕ) : ℝ) := by positivity
        linarith
      · have hlt : (T ω).card < 3 * (S₀ ω).card := hall ω h01 hωB
        have hle : ((T ω).card : ℝ) ≤ 3 * ((S₀ ω).card : ℝ) := by
          exact_mod_cast le_of_lt hlt
        simp only [Set.indicator_of_notMem hωB, mul_zero, add_zero, hsum_eq]
        exact hle
    have hT_eq : ∀ ω : Fin n → ℕ,
        ((T ω).card : ℝ) = ∑ v : Fin n, (Ev v).indicator (1 : (Fin n → ℕ) → ℝ) ω := by
      intro ω
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : ω ∈ Ev v
      · have hv' : ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card := hv
        simp [hv', Set.indicator_of_mem hv]
      · have hv' : ¬(ω v = 0 ∧ 2 ≤ ((G.neighborFinset v).filter (fun u ↦ ω u = 1)).card) := hv
        simp [hv', Set.indicator_of_notMem hv]
    have hT_int : Integrable (fun ω ↦ ((T ω).card : ℝ)) P := by
      simp_rw [hT_eq]
      exact integrable_finset_sum_real Finset.univ fun v _ ↦
        (integrable_const (1 : ℝ)).indicator (measurableSet_fin_nat (Ev v))
    have hS_int : Integrable (fun ω : Fin n → ℕ ↦ ((∑ i : Fin n, ω i : ℕ) : ℝ)) P := by
      have hae : (fun ω : Fin n → ℕ ↦ ((∑ i : Fin n, ω i : ℕ) : ℝ)) =ᵐ[P]
          (fun ω ↦ ∑ i : Fin n,
            ({ω' : Fin n → ℕ | ω' i = 1}).indicator (1 : (Fin n → ℕ) → ℝ) ω) := by
        filter_upwards [ae_zero_or_one_pi_bernoulli pα] with ω h01
        have h1 : ∀ i : Fin n,
            (ω i : ℝ) = ({ω' : Fin n → ℕ | ω' i = 1}).indicator (1 : (Fin n → ℕ) → ℝ) ω := by
          intro i
          rcases h01 i with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ h1 i
      exact (integrable_finset_sum_real Finset.univ fun i _ ↦
        (integrable_const (1 : ℝ)).indicator (measurableSet_fin_nat _)).congr hae.symm
    have hB_int : Integrable (fun ω : Fin n → ℕ ↦
        (n : ℝ) * B.indicator (1 : (Fin n → ℕ) → ℝ) ω) P :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_fin_nat B)).const_mul (n : ℝ)
    have hint_le : ∫ ω, ((T ω).card : ℝ) ∂P ≤
        ∫ ω, (3 * ((∑ i : Fin n, ω i : ℕ) : ℝ) +
          (n : ℝ) * B.indicator (1 : (Fin n → ℕ) → ℝ) ω) ∂P :=
      integral_mono_ae hT_int ((hS_int.const_mul 3).add hB_int) hpt
    have hlhs : (13 / 2 : ℝ) * (α * (n : ℝ)) ≤ ∫ ω, ((T ω).card : ℝ) ∂P := by
      simp_rw [hT_eq]
      rw [integral_finset_sum_real Finset.univ
        (f := fun v ↦ (Ev v).indicator (1 : (Fin n → ℕ) → ℝ))
        fun v _ ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_fin_nat (Ev v))]
      simp_rw [integral_indicator_one (measurableSet_fin_nat (Ev _))]
      let H : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))
      have h1 : ∑ v ∈ H, P.real (Ev v) ≤ ∑ v : Fin n, P.real (Ev v) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      have h2 : (H.card : ℝ) * (13 * α) ≤ ∑ v ∈ H, P.real (Ev v) := by
        calc (H.card : ℝ) * (13 * α) = ∑ _v ∈ H, (13 * α) := by simp
          _ ≤ ∑ v ∈ H, P.real (Ev v) :=
              Finset.sum_le_sum fun v hv ↦ hper_v v (Finset.mem_filter.mp hv).2
      have h3 : (13 / 2 : ℝ) * (α * (n : ℝ)) ≤ (H.card : ℝ) * (13 * α) := by
        nlinarith [hdeg]
      linarith
    have hrhs : ∫ ω, (3 * ((∑ i : Fin n, ω i : ℕ) : ℝ) +
          (n : ℝ) * B.indicator (1 : (Fin n → ℕ) → ℝ) ω) ∂P <
        4 * (α * (n : ℝ)) := by
      rw [integral_add (hS_int.const_mul 3) hB_int, integral_const_mul, integral_const_mul,
        integral_indicator_one (measurableSet_fin_nat B),
        integral_natCast_sum_pi_bernoulliMeasure (Fin n) pα]
      simp only [Fintype.card_fin, pα]
      have hmul : (n : ℝ) * P.real B ≤ 150 / α := by
        calc (n : ℝ) * P.real B ≤ (n : ℝ) * (150 / (α * (n : ℝ))) := by gcongr
          _ = 150 / α := by field_simp
      have h150 : 150 / α < α * (n : ℝ) := by
        have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < α ^ 2)).mp hn_gt
        have h' : 150 < α * (α * (n : ℝ)) := by nlinarith
        exact (div_lt_iff₀ hα_pos).mpr (by linarith)
      linarith
    have hαn : 0 < α * (n : ℝ) := by positivity
    linarith
  obtain ⟨ω, h01, hωB, hTge⟩ := hex
  have hsum_eq : (∑ i : Fin n, ω i) = (S₀ ω).card := by
    calc ∑ i : Fin n, ω i
        = ∑ i : Fin n, if ω i = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases h01 i with h0 | h1
            · simp [h0]
            · simp [h1]
      _ = (S₀ ω).card := by simp [S₀]
  have hS₀_lo : (4 / 5 : ℝ) * (α * (n : ℝ)) < ((S₀ ω).card : ℝ) := by
    rw [← hsum_eq]
    by_contra h
    exact hωB (Or.inl (le_of_not_gt h))
  have hS₀_hi : ((S₀ ω).card : ℝ) < (6 / 5 : ℝ) * (α * (n : ℝ)) := by
    rw [← hsum_eq]
    by_contra h
    exact hωB (Or.inr (le_of_not_gt h))
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hTge
  have hdisj : Disjoint (S₀ ω) T' := by
    rw [Finset.disjoint_left]
    intro v hvS hvT'
    have h1 : ω v = 1 := (Finset.mem_filter.mp hvS).2
    have h0 : ω v = 0 := (Finset.mem_filter.mp (hT'sub hvT')).2.1
    omega
  refine ⟨S₀ ω ∪ T', ?_, ?_, ?_⟩
  · have hcard : ((S₀ ω ∪ T').card : ℝ) = 4 * ((S₀ ω).card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, hT'card]
      push_cast
      ring
    rw [hcard]
    have hwin : (n : ℝ) / (200 * d * Real.log d) = 3 * (α * (n : ℝ)) := by
      dsimp only [α]
      field_simp
      ring
    linarith
  · have hcard : ((S₀ ω ∪ T').card : ℝ) = 4 * ((S₀ ω).card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, hT'card]
      push_cast
      ring
    rw [hcard]
    have hwin : (n : ℝ) / (100 * d * Real.log d) = 6 * (α * (n : ℝ)) := by
      dsimp only [α]
      field_simp
      ring
    linarith
  · have hcard : ((S₀ ω ∪ T').card : ℝ) = 4 * ((S₀ ω).card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, hT'card]
      push_cast
      ring
    have hedge_nat : 2 * T'.card ≤
        (G.induce ((S₀ ω ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset.card := by
      refine induced_edgeFinset_card_ge_two_mul G hdisj fun v hv ↦ ?_
      have h2 := (Finset.mem_filter.mp (hT'sub hv)).2.2
      have hfeq : (G.neighborFinset v).filter (fun u ↦ u ∈ S₀ ω) =
          (G.neighborFinset v).filter (fun u ↦ ω u = 1) := by
        ext u
        simp [S₀]
      rwa [hfeq]
    have hedge : 6 * ((S₀ ω).card : ℝ) ≤
        ((G.induce ((S₀ ω ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset.card : ℝ) := by
      have hcast : (2 * T'.card : ℝ) ≤
          ((G.induce ((S₀ ω ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset.card : ℝ) := by
        exact_mod_cast hedge_nat
      rw [hT'card] at hcast
      push_cast at hcast
      linarith
    have hS₀_pos : (0 : ℝ) < ((S₀ ω).card : ℝ) := lt_trans (by positivity) hS₀_lo
    rw [hcard]
    linarith

/-- Corollary of `exists_dense_subset_in_window_of_many_high_degree` phrased directly in terms of
`ObservationIIEvent`. -/
theorem not_mem_observationIIEvent_of_many_high_degree {d : ℝ} (hd : (2 : ℝ) ^ 20 ≤ d) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (n : ℝ) / 2 ≤
        ((Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))).card : ℝ) →
      G ∉ ObservationIIEvent n d := by
  obtain ⟨N₀, hN₀⟩ := exists_dense_subset_in_window_of_many_high_degree hd
  refine ⟨N₀, fun n hn G _ hdeg hmem ↦ ?_⟩
  obtain ⟨S, hlo, hhi, hlt⟩ := hN₀ n hn G hdeg
  exact not_le_of_gt hlt (hmem S hlo hhi)

private lemma inhomogeneous_real_apply_eq_sum {n : ℕ} (q : unitInterval)
    (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.inhomogeneousRandomMeasure (Fin n) (fun _ ↦ q)).real A =
      ∑ G : SimpleGraph (Fin n),
        A.indicator (SimpleGraph.inhomogeneousWeight (fun _ ↦ q)) G := by
  classical
  rw [Measure.real_def, SimpleGraph.inhomogeneousRandomMeasure_apply]
  have hind : ∀ G : SimpleGraph (Fin n),
      A.indicator (fun G' ↦ ENNReal.ofReal (SimpleGraph.inhomogeneousWeight (fun _ ↦ q) G')) G =
        ENNReal.ofReal (A.indicator (SimpleGraph.inhomogeneousWeight (fun _ ↦ q)) G) := by
    intro G
    by_cases hG : G ∈ A <;> simp [hG]
  simp_rw [hind]
  rw [← ENNReal.ofReal_sum_of_nonneg fun G _ ↦
    Set.indicator_nonneg (fun G' _ ↦ SimpleGraph.inhomogeneousWeight_nonneg _ G') G,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun G _ ↦
      Set.indicator_nonneg (fun G' _ ↦ SimpleGraph.inhomogeneousWeight_nonneg _ G') G)]

private lemma sum_weight_edge_ite {n : ℕ} (q : unitInterval) {v u : Fin n} (hvu : v ≠ u) :
    ∑ G : SimpleGraph (Fin n),
      SimpleGraph.inhomogeneousWeight (fun _ ↦ q) G *
        (@ite ℝ (G.Adj v u) (Classical.propDecidable _) 1 0) = (q : ℝ) := by
  classical
  have hdiag : ¬ (s(v, u) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hvu
  have hmem := SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem (V := Fin n) (fun _ ↦ q) hdiag
  rw [inhomogeneous_real_apply_eq_sum] at hmem
  rw [← hmem]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases hadj : G.Adj v u
  · simp [hadj]
  · simp [hadj]

private lemma sum_weight_two_edges_ite {n : ℕ} (q : unitInterval) {v u w : Fin n}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    ∑ G : SimpleGraph (Fin n),
      SimpleGraph.inhomogeneousWeight (fun _ ↦ q) G *
        (@ite ℝ (G.Adj v u) (Classical.propDecidable _) 1 0) *
        (@ite ℝ (G.Adj v w) (Classical.propDecidable _) 1 0) = (q : ℝ) ^ 2 := by
  classical
  let e₁ : Sym2 (Fin n) := s(v, u)
  let e₂ : Sym2 (Fin n) := s(v, w)
  have hene : e₁ ≠ e₂ := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact huw rfl
    · exact hvw rfl
  have hA : ∀ e ∈ ({e₁, e₂} : Finset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he2
    · exact Sym2.mk_isDiag_iff.not.mpr hvu
    · rw [Finset.mem_singleton.mp he2]
      exact Sym2.mk_isDiag_iff.not.mpr hvw
  have hcyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder (V := Fin n) (fun _ ↦ q)
    (A := {e₁, e₂}) (B := ∅) hA (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (Finset.disjoint_empty_right _)
  have hreal :
      (SimpleGraph.inhomogeneousRandomMeasure (Fin n) (fun _ ↦ q)).real
        {G : SimpleGraph (Fin n) | (∀ e ∈ ({e₁, e₂} : Finset (Sym2 (Fin n))), e ∈ G.edgeSet) ∧
          (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∉ G.edgeSet)} = (q : ℝ) ^ 2 := by
    rw [Measure.real_def, hcyl, Finset.prod_pair hene, Finset.prod_empty, mul_one,
      ← sq, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [inhomogeneous_real_apply_eq_sum] at hreal
  rw [← hreal]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v w <;> simp [e₁, e₂, h1, h2]

private lemma sum_weight_degree_var {n : ℕ} [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj]
    (q : unitInterval) (v : Fin n) :
    ∑ G : SimpleGraph (Fin n),
      SimpleGraph.inhomogeneousWeight (fun _ ↦ q) G *
        ((G.degree v : ℝ) - ((n - 1 : ℕ) : ℝ) * (q : ℝ)) ^ 2 =
      ((n - 1 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
  classical
  let w : SimpleGraph (Fin n) → ℝ := SimpleGraph.inhomogeneousWeight (fun _ ↦ q)
  let U : Finset (Fin n) := Finset.univ.erase v
  have hUcard : U.card = n - 1 := by simp [U]
  let X : Fin n → SimpleGraph (Fin n) → ℝ := fun u G ↦
    (@ite ℝ (G.Adj v u) (Classical.propDecidable _) 1 0) - (q : ℝ)
  have hdeg_eq : ∀ G : SimpleGraph (Fin n),
      (G.degree v : ℝ) - ((n - 1 : ℕ) : ℝ) * (q : ℝ) = ∑ u ∈ U, X u G := by
    intro G
    have hdeg : (G.degree v : ℝ) =
        ∑ u ∈ U, @ite ℝ (G.Adj v u) (Classical.propDecidable _) 1 0 := by
      have hnb : G.neighborFinset v = U.filter (fun u ↦ G.Adj v u) := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, and_true, U]
        exact ⟨fun h ↦ ⟨G.ne_of_adj h |>.symm, h⟩, fun h ↦ h.2⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : G.Adj v u <;> simp [h]
    rw [hdeg, ← hUcard, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hexpand :
      ∑ G : SimpleGraph (Fin n), w G * ((G.degree v : ℝ) - ((n - 1 : ℕ) : ℝ) * (q : ℝ)) ^ 2 =
        ∑ u ∈ U, ∑ u' ∈ U, ∑ G : SimpleGraph (Fin n), w G * (X u G * X u' G) := by
    calc ∑ G : SimpleGraph (Fin n), w G * ((G.degree v : ℝ) - ((n - 1 : ℕ) : ℝ) * (q : ℝ)) ^ 2
        = ∑ G : SimpleGraph (Fin n), w G * ((∑ u ∈ U, X u G) * (∑ u' ∈ U, X u' G)) := by
            refine Finset.sum_congr rfl fun G _ ↦ ?_
            rw [hdeg_eq G, sq]
      _ = ∑ G : SimpleGraph (Fin n), ∑ u ∈ U, ∑ u' ∈ U, w G * (X u G * X u' G) := by
            refine Finset.sum_congr rfl fun G _ ↦ ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ u ∈ U, ∑ u' ∈ U, ∑ G : SimpleGraph (Fin n), w G * (X u G * X u' G) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
  rw [hexpand]
  have hsum1 : ∑ G : SimpleGraph (Fin n), w G = 1 :=
    SimpleGraph.sum_inhomogeneousWeight_eq_one (V := Fin n) (fun _ ↦ q)
  have hcov : ∀ u ∈ U, ∀ u' ∈ U,
      ∑ G : SimpleGraph (Fin n), w G * (X u G * X u' G) =
        if u = u' then (q : ℝ) * (1 - (q : ℝ)) else 0 := by
    intro u hu u' hu'
    have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    have hvu' : v ≠ u' := (Finset.mem_erase.mp hu').1.symm
    have h1 := sum_weight_edge_ite q hvu
    have h1' := sum_weight_edge_ite q hvu'
    by_cases heq : u = u'
    · subst heq
      simp only [↓reduceIte]
      have hsq : ∀ G : SimpleGraph (Fin n),
          w G * (X u G * X u G) =
            w G * (@ite ℝ (G.Adj v u) (Classical.propDecidable _) 1 0) * (1 - 2 * (q : ℝ)) +
            w G * (q : ℝ) ^ 2 := by
        intro G
        dsimp only [X]
        by_cases h : G.Adj v u
        · simp only [h, ↓reduceIte]
          ring
        · simp only [h, ↓reduceIte]
          ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [h1, hsum1]
      ring
    · simp only [heq, ↓reduceIte]
      have h2 := sum_weight_two_edges_ite q hvu hvu' heq
      have hprod : ∀ G : SimpleGraph (Fin n),
          w G * (X u G * X u' G) =
            w G * (@ite ℝ (G.Adj v u) (Classical.propDecidable _) 1 0) *
              (@ite ℝ (G.Adj v u') (Classical.propDecidable _) 1 0) -
            (q : ℝ) * (w G * (@ite ℝ (G.Adj v u) (Classical.propDecidable _) 1 0)) -
            (q : ℝ) * (w G * (@ite ℝ (G.Adj v u') (Classical.propDecidable _) 1 0)) +
            (q : ℝ) ^ 2 * w G := by
        intro G
        dsimp only [X]
        ring
      simp_rw [hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2, h1, h1', hsum1]
      ring
  have hinner : ∀ u ∈ U,
      ∑ u' ∈ U, ∑ G : SimpleGraph (Fin n), w G * (X u G * X u' G) = (q : ℝ) * (1 - (q : ℝ)) := by
    intro u hu
    rw [Finset.sum_congr rfl fun u' hu' ↦ hcov u hu u' hu']
    simp [hu]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hUcard, nsmul_eq_mul, mul_assoc]

/-- Quantitative probabilistic refutation of Observation (ii) in $G(n, d / n)$: for $\Delta \ge 1$,
$d > 2^{20 \Delta}$, and $p(n) = d / n$ eventually, the probability of `ObservationIIEvent n d` is
eventually at most $1 / 2$. -/
theorem binomialRandom_real_observationIIEvent_le_half {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ℝ}
    (hd : (2 : ℝ) ^ (20 * Δ) < d) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = d / (n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.binomialRandomMeasure (Fin n) (p n)).real (ObservationIIEvent n d) ≤ 1 / 2 := by
  have hd20 : (2 : ℝ) ^ 20 ≤ d := by
    have hpow : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (20 * Δ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hpow.trans (le_of_lt hd)
  obtain ⟨N₀, hN₀⟩ := not_mem_observationIIEvent_of_many_high_degree hd20
  filter_upwards [hp, Filter.eventually_ge_atTop (max N₀ 4)] with n hpn hn
  classical
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd20
  rw [← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure (Fin n) (p n)]
  let w : SimpleGraph (Fin n) → ℝ := SimpleGraph.inhomogeneousWeight (fun _ ↦ p n)
  have hw_nn : ∀ G : SimpleGraph (Fin n), 0 ≤ w G :=
    fun G ↦ SimpleGraph.inhomogeneousWeight_nonneg _ G
  have hmean : (3 / 4 : ℝ) * d ≤ ((n - 1 : ℕ) : ℝ) * (p n : ℝ) := by
    rw [hpn, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have h1 : (3 / 4 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have h2 : ((3 / 4 : ℝ) * (n : ℝ)) * (d / (n : ℝ)) ≤ ((n : ℝ) - 1) * (d / (n : ℝ)) := by
      gcongr
    have h3 : ((3 / 4 : ℝ) * (n : ℝ)) * (d / (n : ℝ)) = (3 / 4 : ℝ) * d := by field_simp
    linarith
  have hmean_ub : ((n - 1 : ℕ) : ℝ) * (p n : ℝ) ≤ d := by
    rw [hpn, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have h1 : ((n : ℝ) - 1) * (d / (n : ℝ)) ≤ (n : ℝ) * (d / (n : ℝ)) := by gcongr; linarith
    have h2 : (n : ℝ) * (d / (n : ℝ)) = d := by field_simp
    linarith
  have hdeg_tail : ∀ v : Fin n,
      (SimpleGraph.inhomogeneousRandomMeasure (Fin n) (fun _ ↦ p n)).real
        {G : SimpleGraph (Fin n) | (G.degree v : ℝ) < d / 2} ≤ 1 / 100 := by
    intro v
    rw [inhomogeneous_real_apply_eq_sum]
    have hvar := sum_weight_degree_var (p n) v
    have hcheb :
        (d / 4) ^ 2 * ∑ G : SimpleGraph (Fin n),
          ({G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2}).indicator w G ≤
          ∑ G : SimpleGraph (Fin n), w G *
            ((G.degree v : ℝ) - ((n - 1 : ℕ) : ℝ) * (p n : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun G _ ↦ ?_
      by_cases hG : (G.degree v : ℝ) < d / 2
      · have hmem : G ∈ {G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2} := hG
        rw [Set.indicator_of_mem hmem]
        have hdiff : d / 4 ≤ ((n - 1 : ℕ) : ℝ) * (p n : ℝ) - (G.degree v : ℝ) := by linarith
        have hsq : (d / 4) ^ 2 ≤ ((G.degree v : ℝ) - ((n - 1 : ℕ) : ℝ) * (p n : ℝ)) ^ 2 := by
          nlinarith
        have := mul_le_mul_of_nonneg_left hsq (hw_nn G)
        linarith
      · have hnot : G ∉ {G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2} := hG
        rw [Set.indicator_of_notMem hnot, mul_zero]
        exact mul_nonneg (hw_nn G) (sq_nonneg _)
    have hvar_ub : ((n - 1 : ℕ) : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ≤ d := by
      have hp0 : (0 : ℝ) ≤ (p n : ℝ) := (p n).2.1
      have hp1 : 1 - (p n : ℝ) ≤ 1 := by linarith
      have hnn : 0 ≤ ((n - 1 : ℕ) : ℝ) * (p n : ℝ) := by positivity
      nlinarith
    have h220 : (1048576 : ℝ) ≤ d := by norm_num at hd20; exact hd20
    nlinarith
  rw [inhomogeneous_real_apply_eq_sum]
  have hpt : ∀ G : SimpleGraph (Fin n),
      ((n : ℝ) / 2) * (ObservationIIEvent n d).indicator w G ≤
        ∑ v : Fin n,
          ({G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2}).indicator w G := by
    intro G
    by_cases hG : G ∈ ObservationIIEvent n d
    · rw [Set.indicator_of_mem hG]
      have hnot_many : ¬ (n : ℝ) / 2 ≤
          ((Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))).card : ℝ) :=
        fun hmany ↦ hN₀ n hn0 G hmany hG
      have hcomp : (Finset.univ.filter (fun v : Fin n ↦ (G.degree v : ℝ) < d / 2)).card +
          (Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))).card = n := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : Fin n ↦ (G.degree v : ℝ) < d / 2))
            (Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))) := by
          rw [Finset.disjoint_filter]
          intro v _ hlt hle
          linarith
        have hunion :
            (Finset.univ.filter (fun v : Fin n ↦ (G.degree v : ℝ) < d / 2)) ∪
            (Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))) = Finset.univ := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact lt_or_ge _ _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hcomp_r :
          ((Finset.univ.filter (fun v : Fin n ↦ (G.degree v : ℝ) < d / 2)).card : ℝ) +
          ((Finset.univ.filter (fun v : Fin n ↦ d / 2 ≤ (G.degree v : ℝ))).card : ℝ) =
          (n : ℝ) := by exact_mod_cast hcomp
      have hsum_eq :
          (∑ v : Fin n,
            ({G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2}).indicator w G) =
            ((Finset.univ.filter (fun v : Fin n ↦ (G.degree v : ℝ) < d / 2)).card : ℝ) * w G := by
        have hterm : ∀ v : Fin n,
            ({G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2}).indicator w G =
            if (G.degree v : ℝ) < d / 2 then w G else 0 := by
          intro v
          by_cases hv : (G.degree v : ℝ) < d / 2
          · simp [Set.indicator, hv]
          · simp [Set.indicator, hv]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
      rw [hsum_eq]
      have := hw_nn G
      nlinarith
    · rw [Set.indicator_of_notMem hG, mul_zero]
      exact Finset.sum_nonneg fun v _ ↦ Set.indicator_nonneg (fun G' _ ↦ hw_nn G') G
  have hsum_le :
      ((n : ℝ) / 2) * ∑ G : SimpleGraph (Fin n), (ObservationIIEvent n d).indicator w G ≤
        ∑ v : Fin n, ∑ G : SimpleGraph (Fin n),
          ({G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2}).indicator w G := by
    rw [Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum fun G _ ↦ hpt G
  have htail_sum :
      ∑ v : Fin n, ∑ G : SimpleGraph (Fin n),
          ({G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2}).indicator w G ≤
        (n : ℝ) * (1 / 100) := by
    calc ∑ v : Fin n, ∑ G : SimpleGraph (Fin n),
            ({G' : SimpleGraph (Fin n) | (G'.degree v : ℝ) < d / 2}).indicator w G
        ≤ ∑ _v : Fin n, (1 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hv := hdeg_tail v
            rwa [inhomogeneous_real_apply_eq_sum] at hv
      _ = (n : ℝ) * (1 / 100) := by simp
  nlinarith

/-- **Probabilistic refutation of Observation (ii) in $G(n, d / n)$**: for every $\Delta \ge 1$,
every $d > 2^{20 \Delta}$, and any sequence $p : \mathbb{N} \to [0, 1]$ with $p(n) = d / n$
eventually, the probability of `ObservationIIEvent n d` under $G(\mathrm{Fin}\, n, p(n))$ does
not converge to $1$. -/
theorem disproof_observation_ii_binomialRandom {Δ : ℕ} (hΔ : 1 ≤ Δ) {d : ℝ}
    (hd : (2 : ℝ) ^ (20 * Δ) < d) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = d / (n : ℝ)) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandomMeasure (Fin n) (p n)).real (ObservationIIEvent n d))
      Filter.atTop (nhds 1) := by
  intro htend
  have hle := binomialRandom_real_observationIIEvent_le_half hΔ hd hp
  have h1le : (1 : ℝ) ≤ 1 / 2 := le_of_tendsto htend hle
  linarith

/-- **Non-vacuity witness** for the standing hypotheses of `disproof_observation_ii_binomialRandom`:
taking $\Delta = 1$, $d = 2^{20} + 1$, and $p(n) = \min(1, d / n)$ inhabits all hypotheses jointly
on the genuine probability space `SimpleGraph.binomialRandomMeasure (Fin (2 ^ 21)) (p (2 ^ 21))`. -/
theorem exists_nontrivial_observation_ii_standing_witness :
    ∃ (Δ : ℕ) (d : ℝ) (p : ℕ → unitInterval),
      1 ≤ Δ ∧ (2 : ℝ) ^ (20 * Δ) < d ∧
      (∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = d / (n : ℝ)) ∧
      ∃ n : ℕ, 2 ≤ n ∧ (p n : ℝ) = d / (n : ℝ) ∧
        IsProbabilityMeasure (SimpleGraph.binomialRandomMeasure (Fin n) (p n)) := by
  let d : ℝ := (2 : ℝ) ^ 20 + 1
  let p : ℕ → unitInterval := fun n ↦
    if h : 2 ^ 21 ≤ n then
      ⟨d / (n : ℝ), by positivity, by
        have hn : (2 : ℝ) ^ 21 ≤ (n : ℝ) := by exact_mod_cast h
        rw [div_le_one (by positivity)]
        dsimp only [d]
        norm_num at hn ⊢
        linarith⟩
    else 0
  refine ⟨1, d, p, le_rfl, by dsimp only [d]; norm_num, ?_, 2 ^ 21, by norm_num, ?_,
    inferInstance⟩
  · filter_upwards [Filter.eventually_ge_atTop (2 ^ 21)] with n hn
    simp only [p, hn, ↓reduceDIte]
  · simp only [p, le_rfl, ↓reduceDIte]

/-! ### Refutations of literal explicit constant formulas for induced size Ramsey theorems -/

section LiteralFormulaDisproofs

private lemma pathGraph_two_eq_top : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]

private lemma isTree_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [← pathGraph_two_eq_top]
  exact SimpleGraph.isTree_pathGraph_add_one 1

/-- **Refutation of the literal explicit constant formula in `thm: 2coloursizeramsey`**: when
$\Delta = 1$ and $T = K_2$ (`⊤ : SimpleGraph (Fin 2)`), $\log \Delta = \log 1 = 0$, so the literal
strict bound $\hat{r}_{\mathrm{ind}}(T) < 10^{25} \Delta^3 (\log \Delta) n$ forces
$\hat{r}_{\mathrm{ind}}(K_2) < 0$, which is impossible. -/
theorem disproof_thm_2coloursizeramsey_literal_formula :
    ¬ (∀ Δ : ℕ, ∀ {n : ℕ} {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
      T.IsTree → Fintype.card W = n → (∀ w : W, T.degree w ≤ Δ) →
      (inducedSizeRamseyNumber T : ℝ) <
        (10 ^ 25 : ℝ) * (Δ : ℝ) ^ 3 * Real.log (Δ : ℝ) * (n : ℝ)) := by
  intro h
  have hK2 := h 1 (⊤ : SimpleGraph (Fin 2)) isTree_top_fin_two (Fintype.card_fin 2)
    (fun w ↦ by simp)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_mul] at hK2
  have hnn : (0 : ℝ) ≤ (inducedSizeRamseyNumber (⊤ : SimpleGraph (Fin 2)) : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- **Refutation of the literal explicit constant formula in `thm: sizeramsey`**: at $\Delta = 1$,
$n = 2$, $\varepsilon = 1 / 2$, the factor $\log \Delta = \log 1 = 0$ makes the literal strict
edge bound force $e(G) < 0$, which is impossible. -/
theorem disproof_thm_sizeramsey_literal_formula :
    ¬ (∀ (Δ n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        (G.edgeFinset.card : ℝ) <
          ((10 ^ 42 : ℝ) * (Δ : ℝ) ^ 3 * Real.log (Δ : ℝ) *
            (Real.log (1 / ε)) ^ 3 / ε ^ 2) * (n : ℝ) ∧
        ∀ (J : SimpleGraph (Fin N)) [DecidableRel J.Adj],
          J ≤ G → ε * (G.edgeFinset.card : ℝ) ≤ (J.edgeFinset.card : ℝ) →
          ∀ {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
            T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ Δ) →
            ContainsInducedIn J G T) := by
  intro h
  obtain ⟨N, G, _, hedge, _⟩ := h 1 2 (1 / 2) (by omega) (by norm_num)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_mul, zero_div] at hedge
  have hnn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  linarith

/-- Second boundary witness for the literal formula in `thm: sizeramsey`: even restricting to
$\Delta \ge 2$, $n \ge 1$, and $0 < \varepsilon \le 1$, taking $\Delta = 2$, $n = 2$, and
$\varepsilon = 1$ makes $\log(1 / \varepsilon) = \log 1 = 0$, again forcing $e(G) < 0$. -/
theorem disproof_thm_sizeramsey_literal_formula_of_two_le_maxDeg :
    ¬ (∀ (Δ n : ℕ) (ε : ℝ), 2 ≤ Δ → 1 ≤ n → 0 < ε → ε ≤ 1 →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        (G.edgeFinset.card : ℝ) <
          ((10 ^ 42 : ℝ) * (Δ : ℝ) ^ 3 * Real.log (Δ : ℝ) *
            (Real.log (1 / ε)) ^ 3 / ε ^ 2) * (n : ℝ) ∧
        ∀ (J : SimpleGraph (Fin N)) [DecidableRel J.Adj],
          J ≤ G → ε * (G.edgeFinset.card : ℝ) ≤ (J.edgeFinset.card : ℝ) →
          ∀ {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
            T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ Δ) →
            ContainsInducedIn J G T) := by
  intro h
  obtain ⟨N, G, _, hedge, _⟩ := h 2 2 1 le_rfl (by omega) zero_lt_one le_rfl
  simp only [div_one, Real.log_one, zero_pow (by norm_num : 3 ≠ 0), mul_zero] at hedge
  have hnn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Refutation of the literal explicit constant formula in `thm: sizeramseyqcolours`**: at
$q = 2$, $\Delta = 1$, $n = 2$, the factor $\log \Delta = \log 1 = 0$ forces $e(G) = 0$, so $G$
has no edges and cannot contain an induced copy of the tree $K_2$. -/
theorem disproof_thm_sizeramseyqcolours_literal_formula :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ (q Δ n : ℕ), 1 ≤ q → 1 ≤ Δ → 1 ≤ n →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        (G.edgeFinset.card : ℝ) ≤
          C * (Δ : ℝ) ^ 3 * Real.log (Δ : ℝ) * (q : ℝ) ^ 2 *
            (Real.log (q : ℝ)) ^ 3 * (n : ℝ) ∧
        ∀ {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
          T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ Δ) →
          IsInducedEdgeRamsey q G T) := by
  rintro ⟨C, _, h⟩
  obtain ⟨N, G, _, hedge, hram⟩ := h 2 1 2 (by omega) le_rfl (by omega)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_mul] at hedge
  have hcard0 : G.edgeFinset.card = 0 := by
    have h0 : (G.edgeFinset.card : ℝ) ≤ 0 := hedge
    exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
  have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard0
  have hK2 := hram (⊤ : SimpleGraph (Fin 2)) isTree_top_fin_two
    (by simp) (fun w ↦ by simp)
  rw [isInducedEdgeRamsey_def] at hK2
  obtain ⟨_, hcont⟩ := hK2 (fun _ ↦ ⟨0, by omega⟩)
  rw [containsInducedIn_def] at hcont
  obtain ⟨f, _⟩ := hcont
  have hadj : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have hmem : s(f 0, f 1) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

/-- Second boundary witness for the literal formula in `thm: sizeramseyqcolours`: even restricting
to $\Delta \ge 2$, taking $q = 1$, $\Delta = 2$, $n = 2$ makes $\log q = \log 1 = 0$, again forcing
$e(G) = 0$ and contradicting the containment of $K_2$. -/
theorem disproof_thm_sizeramseyqcolours_literal_formula_of_two_le_maxDeg :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ (q Δ n : ℕ), 1 ≤ q → 2 ≤ Δ → 1 ≤ n →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        (G.edgeFinset.card : ℝ) ≤
          C * (Δ : ℝ) ^ 3 * Real.log (Δ : ℝ) * (q : ℝ) ^ 2 *
            (Real.log (q : ℝ)) ^ 3 * (n : ℝ) ∧
        ∀ {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
          T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ Δ) →
          IsInducedEdgeRamsey q G T) := by
  rintro ⟨C, _, h⟩
  obtain ⟨N, G, _, hedge, hram⟩ := h 1 2 2 le_rfl le_rfl (by omega)
  simp only [Nat.cast_one, Real.log_one, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul]
    at hedge
  have hcard0 : G.edgeFinset.card = 0 := by
    have h0 : (G.edgeFinset.card : ℝ) ≤ 0 := hedge
    exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
  have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard0
  have hK2 := hram (⊤ : SimpleGraph (Fin 2)) isTree_top_fin_two
    (by simp) (fun w ↦ by simp)
  rw [isInducedEdgeRamsey_def] at hK2
  obtain ⟨_, hcont⟩ := hK2 (fun _ ↦ ⟨0, by omega⟩)
  rw [containsInducedIn_def] at hcont
  obtain ⟨f, _⟩ := hcont
  have hadj : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have hmem : s(f 0, f 1) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

end LiteralFormulaDisproofs

end Papers.arxiv_2406_04260
