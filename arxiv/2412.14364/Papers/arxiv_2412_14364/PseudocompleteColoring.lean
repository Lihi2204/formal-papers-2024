module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14364.RandomColoringCoupling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Basic

/-!
# Random Pseudocomplete Colorings and the Pseudoachromatic Number

Formalization of the distributional random $(d + 1)$-coloring lemma and the minimum-degree lower
bound on the pseudoachromatic number from Sections 1 and 4.1 (`dirac.tex`, lines 607--612,
877--891, and 1065--1085) of Michael Krivelevich, Alan Lew, and Peleg Michaeli, *Minimum degree
conditions for graph rigidity* (`arXiv:2412.14364`), under standard Lean axioms:

1. **Independent subset-avoidance probability bound**: `measureReal_disjoint_le_of_iIndepSet`,
   converting mutual independence and marginal lower bounds on $V' \subseteq V$ into exponential
   subset-avoidance $\mathbb{P}(S \cap V_i = \emptyset) \le (1 - p)^{|S|}$ for any $S \subseteq V'$.
2. **Distributional random $(d + 1)$-coloring lemma** (`\label{lem:randomcol}`):
   `randomColMeasure_not_pseudocomplete_le_of_eps`, `exists_random_coloring_distribution`,
   `exists_random_pseudocomplete_coloring_of_eps`, and `exists_random_pseudocomplete_coloring`.
3. **Minimum degree vs. pseudoachromatic number** (`\label{thm:pseudo}`):
   `exists_pseudoachromaticNumber_ge`, proving $\psi_s(G) \ge d + 1$ for every $n$-vertex graph
   ($n \ge n_0$) with $\delta(G) \ge d$ and $1 \le d \le c n / \log^2 n$.

## Main declarations

* `Papers.«arxiv-2412.14364».measureReal_disjoint_le_of_iIndepSet`.
* `Papers.«arxiv-2412.14364».randomColMeasure_not_pseudocomplete_le_of_eps`,
  `Papers.«arxiv-2412.14364».exists_random_coloring_distribution`,
  `Papers.«arxiv-2412.14364».exists_random_pseudocomplete_coloring_of_eps`,
  `Papers.«arxiv-2412.14364».exists_random_pseudocomplete_coloring`.
* `Papers.«arxiv-2412.14364».exists_pseudoachromaticNumber_ge`.

## Source correspondence

* Section 1 (`dirac.tex`, lines 607--612, `\label{thm:pseudo}`):
  `exists_pseudoachromaticNumber_ge`.
* Section 4.1 (`dirac.tex`, lines 877--891 and 1065--1085, `\label{lem:randomcol}`):
  `measureReal_disjoint_le_of_iIndepSet`, `randomColMeasure_not_pseudocomplete_le_of_eps`,
  `exists_random_coloring_distribution`, `exists_random_pseudocomplete_coloring_of_eps`,
  `exists_random_pseudocomplete_coloring`.
-/

public section

open Finset MeasureTheory
open scoped ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2412_14364

/-! ### 1. Subset-avoidance under mutually independent vertex-color events -/

section DisjointOfIndepSet

/-- Subset-avoidance bound for any coloring distribution with mutually independent vertex-color
events on $V'$: if $\mathbb{P}(v \in V_i) \ge p$ for all $v \in V'$ and the events
$\{v \in V_i\}_{v \in V'}$ are mutually independent under $\mu$, then for every $S \subseteq V'$ we
have $\mu(S \cap V_i = \emptyset) \le (1 - p)^{|S|}$. -/
theorem measureReal_disjoint_le_of_iIndepSet {V : Type*} [Fintype V] {k : ℕ}
    {μ : Measure (V → Fin k)} [IsProbabilityMeasure μ] {V' : Finset V} {i : Fin k} {p : ℝ}
    (hmem : ∀ v ∈ V', p ≤ μ.real {ω | v ∈ coloringOfAssign ω i})
    (hindep : ProbabilityTheory.iIndepSet
      (fun v : ↥V' ↦ {ω : V → Fin k | v.1 ∈ coloringOfAssign ω i}) μ)
    {S : Finset V} (hS : S ⊆ V') :
    μ.real {ω | Disjoint S (coloringOfAssign ω i)} ≤ (1 - p) ^ S.card := by
  classical
  let E : ↥V' → Set (V → Fin k) := fun v ↦ {ω : V → Fin k | v.1 ∈ coloringOfAssign ω i}
  let S' : Finset ↥V' := S.subtype (· ∈ V')
  have hS'_card : S'.card = S.card := by
    have hmap : S'.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext w; simp only [S', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, hx, he⟩ ↦ he ▸ hx, fun hw ↦ ⟨⟨w, hS hw⟩, hw, rfl⟩⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
  have hset : {ω : V → Fin k | Disjoint S (coloringOfAssign ω i)} = ⋂ v ∈ S', (E v)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.disjoint_left, Set.mem_iInter, S', Finset.mem_subtype,
      E, Set.mem_compl_iff]
    exact ⟨fun h ⟨v, _⟩ hvS ↦ h hvS, fun h v hvS ↦ h ⟨v, hS hvS⟩ hvS⟩
  have hprod_meas : μ (⋂ v ∈ S', (E v)ᶜ) = ∏ v ∈ S', μ (E v)ᶜ :=
    (ProbabilityTheory.iIndepSet_iff E μ).mp hindep S' fun v _ ↦
      MeasurableSet.compl (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  rw [hset, MeasureTheory.measureReal_def, hprod_meas, ENNReal.toReal_prod, ← hS'_card]
  have hterm_nn : ∀ v : ↥V', 0 ≤ (μ (E v)ᶜ).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hterm_le : ∀ v ∈ S', (μ (E v)ᶜ).toReal ≤ 1 - p := fun v _ ↦ by
    have hmeas_v : MeasurableSet (E v) := by
      have heq : E v = (fun ω : V → Fin k ↦ ω v.1) ⁻¹' ({i} : Set (Fin k)) := by
        ext ω; simp [E]
      rw [heq]; exact (measurableSet_singleton i).preimage (measurable_pi_apply v.1)
    change μ.real (E v)ᶜ ≤ 1 - p
    rw [MeasureTheory.measureReal_compl hmeas_v, MeasureTheory.probReal_univ]
    linarith [hmem v.1 v.2]
  have hprod_le : ∀ (T : Finset ↥V'), T ⊆ S' →
      ∏ v ∈ T, (μ (E v)ᶜ).toReal ≤ ∏ _v ∈ T, (1 - p) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hsub
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_mem : a ∈ S' := hsub (Finset.mem_insert_self a T)
      have hT_sub : T ⊆ S' := (Finset.subset_insert a T).trans hsub
      have h1p_nn : 0 ≤ 1 - p := (hterm_nn a).trans (hterm_le a ha_mem)
      exact mul_le_mul (hterm_le a ha_mem) (ih hT_sub)
        (Finset.prod_nonneg fun v _ ↦ hterm_nn v) h1p_nn
  simpa using hprod_le S' Finset.Subset.rfl

end DisjointOfIndepSet

/-! ### 2. Asymptotic failure tail and the random $(d + 1)$-coloring lemma
(`\label{lem:randomcol}`) -/

section RandomColoring

private lemma exists_n₀_randomCol_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      1 / (Real.log (n : ℝ)) ^ 4 +
        (n : ℝ) * Real.exp (-60 * (Real.log (n : ℝ)) ^ 2) +
        (n : ℝ) ^ 2 * (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15)) ≤ ε ∧
      (1 : ℝ) ≤ Real.log (n : ℝ) ∧
      20 * (600 * Real.log (n : ℝ) + 1) ≤ (n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 / (Real.log x) ^ 4) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 4) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_log_atTop
    exact (tendsto_inv_atTop_zero.comp hpow).congr fun x ↦ (one_div _).symm
  have h2 : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-60 * (Real.log x) ^ 2))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by positivity) ?_
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1))
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := by linarith [Real.exp_pos 1]
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
    have hexp_log : 2 * Real.log x ≤ 60 * (Real.log x) ^ 2 := by nlinarith
    have hpow : x * Real.exp (-60 * (Real.log x) ^ 2) ≤ x * x ^ (-2 : ℝ) := by
      gcongr
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    calc x * Real.exp (-60 * (Real.log x) ^ 2)
        ≤ x * x ^ (-2 : ℝ) := hpow
      _ = x ^ (-1 : ℝ) := by
          nth_rw 1 [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]; norm_num
  have h3a : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * (2 * Real.exp (-(600 * Real.log x) / 288)))
      Filter.atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ x ^ 2 * (2 * Real.exp (-(600 * Real.log x) / 288))) =ᶠ[Filter.atTop]
        fun x : ℝ ↦ 2 * x ^ (-(1 / 12 : ℝ)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hlog : -(600 * Real.log x) / 288 = -(25 / 12 : ℝ) * Real.log x := by ring
      rw [hlog, ← Real.log_rpow hx (-(25 / 12 : ℝ)), Real.exp_log (Real.rpow_pos_of_pos hx _),
        ← Real.rpow_natCast x 2]
      calc x ^ ((2 : ℕ) : ℝ) * (2 * x ^ (-(25 / 12 : ℝ)))
          = 2 * (x ^ (2 : ℝ) * x ^ (-(25 / 12 : ℝ))) := by norm_num; ring
        _ = 2 * x ^ ((2 : ℝ) + -(25 / 12 : ℝ)) := by rw [← Real.rpow_add hx]
        _ = 2 * x ^ (-(1 / 12 : ℝ)) := by norm_num
    have ht0 : Filter.Tendsto (fun x : ℝ ↦ 2 * x ^ (-(1 / 12 : ℝ))) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).const_mul 2
    exact ht0.congr' heq.symm
  have h3b : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-(600 * Real.log x) / 15))
      Filter.atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ x ^ 2 * Real.exp (-(600 * Real.log x) / 15)) =ᶠ[Filter.atTop]
        fun x : ℝ ↦ x ^ (-38 : ℝ) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hlog : -(600 * Real.log x) / 15 = (-40 : ℝ) * Real.log x := by ring
      rw [hlog, ← Real.log_rpow hx (-40), Real.exp_log (Real.rpow_pos_of_pos hx _),
        ← Real.rpow_natCast x 2, ← Real.rpow_add hx]
      norm_num
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 38)).congr' heq.symm
  have hsum : Filter.Tendsto (fun x : ℝ ↦
      1 / (Real.log x) ^ 4 + x * Real.exp (-60 * (Real.log x) ^ 2) +
        x ^ 2 * (2 * Real.exp (-(600 * Real.log x) / 288) +
          Real.exp (-(600 * Real.log x) / 15))) Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) + 0 + (0 + 0) = 0 := by norm_num
    rw [← h0]
    exact ((h1.add h2).add (h3a.add h3b)).congr fun x ↦ by ring
  have hgrow : Filter.Tendsto (fun x : ℝ ↦
      (20 * (600 * Real.log x + 1)) * (24000 * (Real.log x) ^ 2) / x) Filter.atTop (𝓝 0) := by
    have ht0 : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 3 / x) Filter.atTop (𝓝 0) := by
      have hlo := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1)
      exact hlo.tendsto_div_nhds_zero.congr' ((Filter.eventually_gt_atTop 0).mono fun x _ ↦ by
        simp [Real.rpow_one])
    have hlog2 : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) Filter.atTop (𝓝 0) := by
      have hlo := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)
      exact hlo.tendsto_div_nhds_zero.congr' ((Filter.eventually_gt_atTop 0).mono fun x _ ↦ by
        simp [Real.rpow_one])
    have heq : ∀ x : ℝ, (20 * (600 * Real.log x + 1)) * (24000 * (Real.log x) ^ 2) / x =
        288000000 * ((Real.log x) ^ 3 / x) + 480000 * ((Real.log x) ^ 2 / x) := fun x ↦ by ring
    simp_rw [heq]
    simpa using (ht0.const_mul 288000000).add (hlog2.const_mul 480000)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      1 / (Real.log x) ^ 4 + x * Real.exp (-60 * (Real.log x) ^ 2) +
        x ^ 2 * (2 * Real.exp (-(600 * Real.log x) / 288) +
          Real.exp (-(600 * Real.log x) / 15)) ≤ ε ∧
      (1 : ℝ) ≤ Real.log x ∧
      20 * (600 * Real.log x + 1) ≤ x / (24000 * (Real.log x) ^ 2) := by
    filter_upwards [hsum (Iic_mem_nhds hε),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      Filter.eventually_gt_atTop (0 : ℝ),
      hgrow (Iic_mem_nhds one_pos)] with x hx1 hx2 hx3 hx4
    refine ⟨hx1, hx2, ?_⟩
    have hden : 0 < 24000 * (Real.log x) ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    exact (div_le_one hx3).mp hx4
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨max 2 (Nat.ceil M), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_real : M ≤ (n : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right 2 (Nat.ceil M)).trans hn)
  exact hM (n : ℝ) hn_real

private lemma maxDegree_induce_randomColSubset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d K : ℕ}
    (hlog1 : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ))
    (hK_ge1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ 600 * Real.log (Fintype.card V : ℝ) + 1)
    (hV20 : 20 * d ≤ Fintype.card V)
    (hdn : (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2))
    (hℓ_lt : chosenHighDegCount G d < d) :
    ((G.induce (randomColSubset G d : Set V)).maxDegree : ℝ) ≤
      ((randomColSubset G d).card : ℝ) / (4 * (K : ℝ)) ∧
    ((d - chosenHighDegCount G d : ℕ) : ℝ) ≤
      ((randomColSubset G d).card : ℝ) / (4 * (K : ℝ)) := by
  set n := Fintype.card V
  set ℓ := chosenHighDegCount G d
  set V' := randomColSubset G d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hd1 : 1 ≤ d := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hV'_ge : 19 * (n : ℝ) / 20 ≤ (V'.card : ℝ) := by
    have hdn_nat : d ≤ n := by omega
    have h1' : (n : ℝ) - (d : ℝ) ≤ (V'.card : ℝ) := by
      have hcard : ((n - d : ℕ) : ℝ) ≤ (V'.card : ℝ) :=
        by exact_mod_cast card_randomColSubset_ge G d
      rwa [Nat.cast_sub hdn_nat] at hcard
    have h2' : 20 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV20
    linarith
  have hV'high : ∀ v ∈ V', (G.degree v : ℝ) < 5 * (d : ℝ) * Real.log (n : ℝ) := fun v hv ↦ by
    have hvL : v ∉ chosenHighDegList G d := (mem_randomColSubset_iff G).mp hv
    have hvnot : v ∉ highDegVertices G d := fun hvH ↦ by
      have hcard : d < (highDegVertices G d).card := by
        by_contra hle; push Not at hle
        have hℓ_eq : chosenHighDegCount G d = (highDegVertices G d).card := by
          rw [chosenHighDegCount_def]; exact min_eq_left hle
        have htake : chosenHighDegList G d = (highDegVertices G d).toList := by
          rw [chosenHighDegList_def, hℓ_eq, ← Finset.length_toList]; exact List.take_length
        exact hvL (htake ▸ Finset.mem_toList.mpr hvH)
      have hℓ_eq : ℓ = d := by
        rw [show ℓ = chosenHighDegCount G d from rfl, chosenHighDegCount_def]
        exact min_eq_right hcard.le
      omega
    exact not_le.mp fun hdeg ↦ hvnot ((mem_highDegVertices_iff G).mpr hdeg)
  have hdeg_le : (G.induce (V' : Set V)).maxDegree ≤
      Nat.floor (5 * (d : ℝ) * Real.log (n : ℝ)) := by
    refine (G.induce (V' : Set V)).maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
    rw [← (G.induce (V' : Set V)).card_neighborFinset_eq_degree]
    have hsub : ((G.induce (V' : Set V)).neighborFinset v).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆ G.neighborFinset v.1 := fun w hw ↦ by
      rcases Finset.mem_map.mp hw with ⟨⟨w', hw'⟩, hwN, rfl⟩
      exact (G.mem_neighborFinset v.1 w').mpr
        ((G.induce (V' : Set V)).mem_neighborFinset v ⟨w', hw'⟩ |>.mp hwN)
    have hcard_le : ((G.induce (V' : Set V)).neighborFinset v).card ≤ G.degree v.1 := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
        ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have hlt : (((G.induce (V' : Set V)).neighborFinset v).card : ℝ) <
        5 * (d : ℝ) * Real.log (n : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hcard_le) (hV'high v.1 v.2)
    exact Nat.le_floor hlt.le
  have h1 : ((G.induce (V' : Set V)).maxDegree : ℝ) ≤ 5 * (d : ℝ) * Real.log (n : ℝ) :=
    (by exact_mod_cast hdeg_le : ((G.induce (V' : Set V)).maxDegree : ℝ) ≤
        (Nat.floor (5 * (d : ℝ) * Real.log (n : ℝ)) : ℝ)).trans
      (Nat.floor_le (by positivity))
  have h4K_pos : (0 : ℝ) < 4 * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    linarith
  have hprod_max : 4 * (K : ℝ) * (5 * (d : ℝ) * Real.log (n : ℝ)) ≤ 19 * (n : ℝ) / 20 := by
    have h4K : 4 * (K : ℝ) ≤ 4 * (600 * Real.log (n : ℝ) + 1) := by linarith
    have hd_bound : 5 * (d : ℝ) * Real.log (n : ℝ) ≤
        (n : ℝ) / (4800 * Real.log (n : ℝ)) := by
      calc 5 * (d : ℝ) * Real.log (n : ℝ)
          ≤ 5 * ((n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2)) * Real.log (n : ℝ) := by gcongr
        _ = (n : ℝ) / (4800 * Real.log (n : ℝ)) := by
            have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
            field_simp [hlog_ne]; ring
    have hcomb : 4 * (600 * Real.log (n : ℝ) + 1) * ((n : ℝ) / (4800 * Real.log (n : ℝ))) ≤
        19 * (n : ℝ) / 20 := by
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      rw [show 4 * (600 * Real.log (n : ℝ) + 1) * ((n : ℝ) / (4800 * Real.log (n : ℝ))) =
          (n : ℝ) * ((2400 * Real.log (n : ℝ) + 4) / (4800 * Real.log (n : ℝ))) by ring]
      have hfrac : (2400 * Real.log (n : ℝ) + 4) / (4800 * Real.log (n : ℝ)) ≤ 19 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc (n : ℝ) * ((2400 * Real.log (n : ℝ) + 4) / (4800 * Real.log (n : ℝ)))
          ≤ (n : ℝ) * (19 / 20) := mul_le_mul_of_nonneg_left hfrac hn_pos.le
        _ = 19 * (n : ℝ) / 20 := by ring
    exact (mul_le_mul h4K hd_bound (by positivity) (by positivity)).trans hcomb
  have hprod_d : 4 * (K : ℝ) * ((d - ℓ : ℕ) : ℝ) ≤ 19 * (n : ℝ) / 20 := by
    have hd'_le : ((d - ℓ : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d ℓ
    have hle_log : (d : ℝ) ≤ 5 * (d : ℝ) * Real.log (n : ℝ) := by nlinarith
    calc 4 * (K : ℝ) * ((d - ℓ : ℕ) : ℝ)
        ≤ 4 * (K : ℝ) * (5 * (d : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hd'_le.trans hle_log) h4K_pos.le
      _ ≤ 19 * (n : ℝ) / 20 := hprod_max
  refine ⟨(le_div_iff₀ h4K_pos).mpr ?_, (le_div_iff₀ h4K_pos).mpr ?_⟩
  · calc ((G.induce (V' : Set V)).maxDegree : ℝ) * (4 * (K : ℝ))
        ≤ (5 * (d : ℝ) * Real.log (n : ℝ)) * (4 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 h4K_pos.le
      _ = 4 * (K : ℝ) * (5 * (d : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ 19 * (n : ℝ) / 20 := hprod_max
      _ ≤ (V'.card : ℝ) := hV'_ge
  · linarith

private lemma randomColMeasure_lowPair_no_edge_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hmin : d ≤ G.minDegree)
    (hlog1 : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ))
    (hV20 : 20 * d ≤ Fintype.card V)
    (hdn : (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2))
    {i j : Fin (d + 1)} (hlt : i.val < j.val) (hiℓ : chosenHighDegCount G d ≤ i.val) :
    (randomColMeasure G d).real
        ({ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} \
          {ω | ∃ c : Fin (d + 1), chosenHighDegCount G d ≤ c.val ∧
            ((coloringOfAssign ω c).card : ℝ) <
              (Fintype.card V : ℝ) / (5 * ((d - chosenHighDegCount G d : ℕ) : ℝ))}) ≤
      2 * Real.exp (-(600 * Real.log (Fintype.card V : ℝ)) / 288) +
        Real.exp (-(600 * Real.log (Fintype.card V : ℝ)) / 15) := by
  set n := Fintype.card V
  set ℓ := chosenHighDegCount G d
  set V' := randomColSubset G d
  have hℓ_lt : ℓ < d := by have := j.isLt; omega
  have hjℓ : ℓ ≤ j.val := hiℓ.trans hlt.le
  have hd1 : 1 ≤ d := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set K : ℕ := Nat.ceil (600 * Real.log (n : ℝ))
  have hK_ge1 : 1 ≤ K := Nat.one_le_ceil_iff.mpr (by linarith)
  have hK_le : (K : ℝ) ≤ 600 * Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  rcases maxDegree_induce_randomColSubset_le G hlog1 hK_ge1 hK_le hV20 hdn hℓ_lt with
    ⟨hmaxV', hdV'⟩
  have hV'_ge : 19 * (n : ℝ) / 20 ≤ (V'.card : ℝ) := by
    have hdn_nat : d ≤ n := by omega
    have h1' : (n : ℝ) - (d : ℝ) ≤ (V'.card : ℝ) := by
      have hcard : ((n - d : ℕ) : ℝ) ≤ (V'.card : ℝ) :=
        by exact_mod_cast card_randomColSubset_ge G d
      rwa [Nat.cast_sub hdn_nat] at hcard
    have h2' : 20 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV20
    linarith
  let E₁ : Set (V → Fin (d + 1)) :=
    {ω | ∃ c : Fin (d + 1), ℓ ≤ c.val ∧
      ((coloringOfAssign ω c).card : ℝ) < (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ))}
  let S_good : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun q : ℕ × ℕ ↦
      (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ)) ≤ (q.1 : ℝ) ∧
      (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ)) ≤ (q.2 : ℝ) ∧
      q.1 + q.2 ≤ V'.card
  let F_q : ℕ × ℕ → Set (V → Fin (d + 1)) := fun q ↦
    {ω | (coloringOfAssign ω i ∩ V').card = q.1 ∧
      (coloringOfAssign ω j ∩ V').card = q.2 ∧
      ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v}
  have hsub_biUnion :
      ({ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} \ E₁) ∩
        {ω | ∀ c : Fin (d + 1), ℓ ≤ c.val → coloringOfAssign ω c ⊆ V'} ⊆
        ⋃ q ∈ S_good, F_q q := by
    rintro ω ⟨⟨hno, hnotE₁⟩, hsubV'⟩
    simp only [E₁, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnotE₁
    have hinter1 : coloringOfAssign ω i ∩ V' = coloringOfAssign ω i :=
      Finset.inter_eq_left.mpr (hsubV' i hiℓ)
    have hinter2 : coloringOfAssign ω j ∩ V' = coloringOfAssign ω j :=
      Finset.inter_eq_left.mpr (hsubV' j hjℓ)
    have hcard1 : (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ)) ≤
        ((coloringOfAssign ω i ∩ V').card : ℝ) := by
      rw [hinter1]; exact hnotE₁ i hiℓ
    have hcard2 : (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ)) ≤
        ((coloringOfAssign ω j ∩ V').card : ℝ) := by
      rw [hinter2]; exact hnotE₁ j hjℓ
    have hdisj : Disjoint (coloringOfAssign ω i ∩ V') (coloringOfAssign ω j ∩ V') :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Fin.ne_of_lt hlt)
          ((mem_coloringOfAssign_iff.mp (Finset.mem_inter.mp hv1).1).symm.trans
            (mem_coloringOfAssign_iff.mp (Finset.mem_inter.mp hv2).1))
    have hsum_le : (coloringOfAssign ω i ∩ V').card + (coloringOfAssign ω j ∩ V').card ≤
        V'.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
        Finset.inter_subset_right)
    have hlt1 : (coloringOfAssign ω i ∩ V').card < n + 1 := by
      have := Finset.card_le_univ (coloringOfAssign ω i ∩ V')
      have : (Finset.univ : Finset V).card = n := Finset.card_univ
      omega
    have hlt2 : (coloringOfAssign ω j ∩ V').card < n + 1 := by
      have := Finset.card_le_univ (coloringOfAssign ω j ∩ V')
      have : (Finset.univ : Finset V).card = n := Finset.card_univ
      omega
    exact Set.mem_iUnion₂.mpr ⟨((coloringOfAssign ω i ∩ V').card,
      (coloringOfAssign ω j ∩ V').card), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt1, Finset.mem_range.mpr hlt2⟩,
        hcard1, hcard2, hsum_le⟩, rfl, rfl, hno⟩
  have hmono_ae : (randomColMeasure G d).real
      ({ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} \ E₁) ≤
      (randomColMeasure G d).real (⋃ q ∈ S_good, F_q q) := by
    have hae : (({ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j,
          G.Adj u v} \ E₁) ∩
        {ω | ∀ c : Fin (d + 1), ℓ ≤ c.val → coloringOfAssign ω c ⊆ V'} :
          Set (V → Fin (d + 1))) =ᵐ[randomColMeasure G d]
        ({ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j,
          G.Adj u v} \ E₁) := by
      filter_upwards [ae_coloringOfAssign_subset_randomColSubset G d] with ω hω
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
    rw [← MeasureTheory.measureReal_congr hae]
    exact MeasureTheory.measureReal_mono hsub_biUnion (MeasureTheory.measure_ne_top _ _)
  have hterm_q : ∀ q ∈ S_good,
      (randomColMeasure G d).real (F_q q) ≤
      (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
        Real.exp (-(600 * Real.log (n : ℝ)) / 15)) *
        (randomColMeasure G d).real {ω |
          (coloringOfAssign ω i ∩ V').card = q.1 ∧
          (coloringOfAssign ω j ∩ V').card = q.2} := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨-, hq1, hq2, hqsum⟩
    have hKx : K ≤ q.1 := by
      have hd_pos : (0 : ℝ) < ((d - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_le_q1 : (K : ℝ) ≤ (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ)) := by
        have h2 : 5 * ((d - ℓ : ℕ) : ℝ) ≤ 5 * (d : ℝ) := by
          have : ((d - ℓ : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d ℓ
          linarith
        have h3 : 5 * (d : ℝ) ≤ 5 * ((n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2)) := by
          linarith
        have hK5d : (K : ℝ) * (5 * ((d - ℓ : ℕ) : ℝ)) ≤ (n : ℝ) := by
          have hA : (K : ℝ) * (5 * ((d - ℓ : ℕ) : ℝ)) ≤
              (600 * Real.log (n : ℝ) + 1) * (5 * (d : ℝ)) :=
            mul_le_mul hK_le h2 (by positivity) (by positivity)
          have hB : (600 * Real.log (n : ℝ) + 1) * (5 * (d : ℝ)) ≤
              (600 * Real.log (n : ℝ) + 1) *
                (5 * ((n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          have hC : (600 * Real.log (n : ℝ) + 1) *
                (5 * ((n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2))) =
              (n : ℝ) * ((3000 * Real.log (n : ℝ) + 5) /
                (24000 * (Real.log (n : ℝ)) ^ 2)) := by ring
          have hfrac : (3000 * Real.log (n : ℝ) + 5) /
              (24000 * (Real.log (n : ℝ)) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          nlinarith [mul_le_of_le_one_right hn_pos.le hfrac]
        exact (le_div_iff₀ (by positivity)).mpr hK5d
      exact_mod_cast hK_le_q1.trans hq1
    have hbound_q := randomColMeasure_real_no_edge_given_sizes G hmin hℓ_lt
      (Fin.ne_of_lt hlt) hK_ge1 hKx hqsum hmaxV' hdV'
    refine hbound_q.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_)
      MeasureTheory.measureReal_nonneg)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      have h1 : 600 * Real.log (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      linarith [show -(K : ℝ) / 288 = -((K : ℝ) / 288) by ring,
        show -(600 * Real.log (n : ℝ)) / 288 = -((600 * Real.log (n : ℝ)) / 288) by ring]
    · refine Real.exp_le_exp.mpr ?_
      have hK1 : 600 * Real.log (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      have hV'le : (V'.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ V').trans_eq Finset.card_univ
      have hd'_pos : (0 : ℝ) < ((d - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdy_ge : (n : ℝ) / 5 ≤ ((d - ℓ : ℕ) : ℝ) * (q.2 : ℝ) := by
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * ((d - ℓ : ℕ) : ℝ))).mp hq2
        linarith
      have hnum : (n : ℝ) * (600 * Real.log (n : ℝ)) / 5 ≤
          ((d - ℓ : ℕ) : ℝ) * (K : ℝ) * (q.2 : ℝ) := by
        calc (n : ℝ) * (600 * Real.log (n : ℝ)) / 5
            = ((n : ℝ) / 5) * (600 * Real.log (n : ℝ)) := by ring
          _ ≤ (((d - ℓ : ℕ) : ℝ) * (q.2 : ℝ)) * (K : ℝ) :=
              mul_le_mul hdy_ge hK1 (by positivity) (by positivity)
          _ = ((d - ℓ : ℕ) : ℝ) * (K : ℝ) * (q.2 : ℝ) := by ring
      have hV'_pos : (0 : ℝ) < (V'.card : ℝ) := by linarith
      have hdiv1 : (600 * Real.log (n : ℝ)) / 15 ≤
          ((d - ℓ : ℕ) : ℝ) * (K : ℝ) * (q.2 : ℝ) / (3 * (V'.card : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h1 : 3 * (V'.card : ℝ) * (600 * Real.log (n : ℝ)) ≤
            3 * (n : ℝ) * (600 * Real.log (n : ℝ)) := by nlinarith
        nlinarith
      linarith [show -((d - ℓ : ℕ) : ℝ) * (K : ℝ) * (q.2 : ℝ) / (3 * (V'.card : ℝ)) =
          -(((d - ℓ : ℕ) : ℝ) * (K : ℝ) * (q.2 : ℝ) / (3 * (V'.card : ℝ))) by ring,
        show -(600 * Real.log (n : ℝ)) / 15 = -((600 * Real.log (n : ℝ)) / 15) by ring]
  have hsum_q_le_one :
      ∑ q ∈ S_good, (randomColMeasure G d).real {ω |
        (coloringOfAssign ω i ∩ V').card = q.1 ∧
        (coloringOfAssign ω j ∩ V').card = q.2} ≤ 1 := by
    have hdisj_S : (↑S_good : Set (ℕ × ℕ)).PairwiseDisjoint fun q ↦ {ω : V → Fin (d + 1) |
        (coloringOfAssign ω i ∩ V').card = q.1 ∧
        (coloringOfAssign ω j ∩ V').card = q.2} := by
      intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro ω ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj_S
      (fun _ _ ↦ MeasurableSet.of_discrete) (fun _ _ ↦ MeasureTheory.measure_ne_top _ _)]
    exact MeasureTheory.measureReal_le_one
  calc (randomColMeasure G d).real
        ({ω | ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v} \ E₁)
      ≤ (randomColMeasure G d).real (⋃ q ∈ S_good, F_q q) := hmono_ae
    _ ≤ ∑ q ∈ S_good, (randomColMeasure G d).real (F_q q) :=
        MeasureTheory.measureReal_biUnion_finset_le S_good F_q
    _ ≤ ∑ q ∈ S_good, (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15)) *
          (randomColMeasure G d).real {ω |
            (coloringOfAssign ω i ∩ V').card = q.1 ∧
            (coloringOfAssign ω j ∩ V').card = q.2} :=
        Finset.sum_le_sum hterm_q
    _ = (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15)) *
          ∑ q ∈ S_good, (randomColMeasure G d).real {ω |
            (coloringOfAssign ω i ∩ V').card = q.1 ∧
            (coloringOfAssign ω j ∩ V').card = q.2} := by
        rw [Finset.mul_sum]
    _ ≤ (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15)) * 1 :=
        mul_le_mul_of_nonneg_left hsum_q_le_one (by positivity)
    _ = 2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15) := mul_one _

private lemma randomColMeasure_not_pseudocomplete_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    {n₀ : ℕ} (hn₀_tail : ∀ n : ℕ, n₀ ≤ n →
      1 / (Real.log (n : ℝ)) ^ 4 +
        (n : ℝ) * Real.exp (-60 * (Real.log (n : ℝ)) ^ 2) +
        (n : ℝ) ^ 2 * (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15)) ≤ ε ∧
      (1 : ℝ) ≤ Real.log (n : ℝ) ∧
      20 * (600 * Real.log (n : ℝ) + 1) ≤ (n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2))
    (hn₀ : max 2 n₀ ≤ Fintype.card V) {d : ℕ} (hd : 1 ≤ d) (hmin : d ≤ G.minDegree)
    (hdn : (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2)) :
    (randomColMeasure G d).real
        {ω | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} ≤ ε := by
  set n := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left 2 n₀).trans hn₀
  have hnn₀ : n₀ ≤ n := (le_max_right 2 n₀).trans hn₀
  rcases hn₀_tail n hnn₀ with ⟨htail, hlog1, -⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set ℓ := chosenHighDegCount G d
  have hℓ_le_d : ℓ ≤ d := chosenHighDegCount_le G d
  have hV20 : 20 * d ≤ n := by
    have h1 : 20 * (d : ℝ) ≤ (n : ℝ) / (1200 * (Real.log (n : ℝ)) ^ 2) := by
      calc 20 * (d : ℝ)
          ≤ 20 * ((n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2)) := by linarith
        _ = (n : ℝ) / (1200 * (Real.log (n : ℝ)) ^ 2) := by ring
    have h2 : (n : ℝ) / (1200 * (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.log (n : ℝ) - 1)]
    exact_mod_cast h1.trans h2
  let E₁ : Set (V → Fin (d + 1)) :=
    {ω | ∃ i : Fin (d + 1), ℓ ≤ i.val ∧
      ((coloringOfAssign ω i).card : ℝ) < (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ))}
  let E₂ : Set (V → Fin (d + 1)) :=
    {ω | ∃ i j : Fin (d + 1), i ≠ j ∧
      ¬ ∃ u ∈ coloringOfAssign ω i, ∃ v ∈ coloringOfAssign ω j, G.Adj u v}
  have hbad_sub : {ω : V → Fin (d + 1) | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} ⊆
      E₁ ∪ E₂ := fun ω hno ↦ by
    have h2 : 2 ≤ d + 1 := by omega
    change ¬ IsPseudocompleteColoring G (coloringOfAssign ω) at hno
    rw [isPseudocompleteColoring_iff_coloring_of_two_le G h2] at hno
    push Not at hno
    obtain ⟨i, j, hij, hno_edge⟩ := hno (isVertexColoring_coloringOfAssign ω)
    exact Set.mem_union_right _ ⟨i, j, hij, fun ⟨u, hu, v, hv, hadj⟩ ↦ hno_edge u hu v hv hadj⟩
  have hE₁_le : (randomColMeasure G d).real E₁ ≤
      (n : ℝ) * Real.exp (-60 * (Real.log (n : ℝ)) ^ 2) := by
    by_cases hℓ_lt : ℓ < d
    · have hE₁_eq : E₁ = ⋃ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ ℓ ≤ i.val),
          {ω : V → Fin (d + 1) |
            ((coloringOfAssign ω i).card : ℝ) < (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ))} := by
        ext ω; simp [E₁]
      rw [hE₁_eq]
      refine (MeasureTheory.measureReal_biUnion_finset_le
        (Finset.univ.filter fun i : Fin (d + 1) ↦ ℓ ≤ i.val) _).trans ?_
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ ℓ ≤ i.val),
          (randomColMeasure G d).real {ω |
            ((coloringOfAssign ω i).card : ℝ) < (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ))} ≤
            Real.exp (-60 * (Real.log (n : ℝ)) ^ 2) := fun i hi ↦ by
        refine (randomColMeasure_real_small_class_le G hV20 hℓ_lt
          (Finset.mem_filter.mp hi).2).trans (Real.exp_le_exp.mpr ?_)
        have hd'_le : ((d - ℓ : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d ℓ
        have hd'_pos : (0 : ℝ) < ((d - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hbound : 400 * ((d - ℓ : ℕ) : ℝ) ≤
            (n : ℝ) / (60 * (Real.log (n : ℝ)) ^ 2) := by
          have h1 : 400 * (d : ℝ) ≤ 400 * ((n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2)) := by
            linarith
          have h2 : 400 * ((n : ℝ) / (24000 * (Real.log (n : ℝ)) ^ 2)) =
              (n : ℝ) / (60 * (Real.log (n : ℝ)) ^ 2) := by ring
          linarith
        have hdiv : 60 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (400 * ((d - ℓ : ℕ) : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hlog_pos : 0 < 60 * (Real.log (n : ℝ)) ^ 2 := by positivity
          calc 60 * (Real.log (n : ℝ)) ^ 2 * (400 * ((d - ℓ : ℕ) : ℝ))
              ≤ 60 * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) / (60 * (Real.log (n : ℝ)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hbound hlog_pos.le
            _ = (n : ℝ) := by field_simp [hlog_pos.ne']
        linarith [show -(n : ℝ) / (400 * ((d - ℓ : ℕ) : ℝ)) =
            -((n : ℝ) / (400 * ((d - ℓ : ℕ) : ℝ))) by ring]
      have hcard_le : ((Finset.univ.filter fun i : Fin (d + 1) ↦ ℓ ≤ i.val).card : ℝ) ≤
          (n : ℝ) := by
        have h1 : (Finset.univ.filter fun i : Fin (d + 1) ↦ ℓ ≤ i.val).card ≤ d + 1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        have h2 : d + 1 ≤ n := by omega
        exact_mod_cast h1.trans h2
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ ℓ ≤ i.val),
              (randomColMeasure G d).real {ω |
                ((coloringOfAssign ω i).card : ℝ) < (n : ℝ) / (5 * ((d - ℓ : ℕ) : ℝ))}
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ ℓ ≤ i.val),
              Real.exp (-60 * (Real.log (n : ℝ)) ^ 2) := Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter fun i : Fin (d + 1) ↦ ℓ ≤ i.val).card : ℝ) *
              Real.exp (-60 * (Real.log (n : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * Real.exp (-60 * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    · have hℓ_eq : ℓ = d := by omega
      have hsub_empty : E₁ = ∅ := by
        ext ω; simp only [E₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and, not_lt]
        intro i _
        rw [hℓ_eq, Nat.sub_self, Nat.cast_zero, mul_zero, div_zero]
        exact Nat.cast_nonneg _
      rw [hsub_empty, MeasureTheory.measureReal_empty]
      positivity
  have hE₂_le : (randomColMeasure G d).real (E₂ \ E₁) ≤
      1 / (Real.log (n : ℝ)) ^ 4 +
        (n : ℝ) ^ 2 * (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15)) := by
    let pairs : Finset (Fin (d + 1) × Fin (d + 1)) :=
      Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1.val < p.2.val
    let pairsHigh : Finset (Fin (d + 1) × Fin (d + 1)) :=
      pairs.filter fun p ↦ p.1.val < ℓ
    let pairsLow : Finset (Fin (d + 1) × Fin (d + 1)) :=
      pairs.filter fun p ↦ ℓ ≤ p.1.val
    have hE₂_sub : E₂ \ E₁ ⊆
        (⋃ p ∈ pairsHigh, {ω |
          ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v}) ∪
        (⋃ p ∈ pairsLow, {ω |
          ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v} \ E₁) := by
      rintro ω ⟨⟨i, j, hij, hno⟩, hnotE₁⟩
      have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · by_cases hiℓ : i.val < ℓ
        · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨(i, j),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hiℓ⟩, hno⟩)
        · push Not at hiℓ
          exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨(i, j),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hiℓ⟩,
            hno, hnotE₁⟩)
      · have hno_swap : ¬ ∃ u ∈ coloringOfAssign ω j, ∃ v ∈ coloringOfAssign ω i, G.Adj u v := by
          rintro ⟨u, hu, v, hv, hadj⟩; exact hno ⟨v, hv, u, hu, hadj.symm⟩
        by_cases hjℓ : j.val < ℓ
        · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨(j, i),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hjℓ⟩,
            hno_swap⟩)
        · push Not at hjℓ
          exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨(j, i),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hjℓ⟩,
            hno_swap, hnotE₁⟩)
    have hunion_le : (randomColMeasure G d).real (E₂ \ E₁) ≤
        (randomColMeasure G d).real (⋃ p ∈ pairsHigh, {ω |
          ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v}) +
        (randomColMeasure G d).real (⋃ p ∈ pairsLow, {ω |
          ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v} \ E₁) :=
      (MeasureTheory.measureReal_mono hE₂_sub (MeasureTheory.measure_ne_top _ _)).trans
        (MeasureTheory.measureReal_union_le _ _)
    have hHigh_le : (randomColMeasure G d).real (⋃ p ∈ pairsHigh, {ω |
        ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v}) ≤
        1 / (Real.log (n : ℝ)) ^ 4 := by
      refine (MeasureTheory.measureReal_biUnion_finset_le pairsHigh _).trans ?_
      have hterm : ∀ p ∈ pairsHigh, (randomColMeasure G d).real {ω |
          ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v} ≤
          (n : ℝ) ^ (-2 : ℝ) := fun p hp ↦
        randomColMeasure_real_highDeg_hit G hd hn2 hlog1 (Finset.mem_filter.mp hp).2 p.2
      have hcard_dd : pairsHigh.card ≤ d * d := by
        have hdd : (Finset.range d ×ˢ Finset.range d).card = d * d := by simp
        rw [← hdd]
        refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.val, p.2.val - 1))
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        · rcases Finset.mem_filter.mp hp with ⟨hp', hiℓ⟩
          have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp').2
          have hp2 : p.2.val < d + 1 := p.2.isLt
          have hp2_sub : p.2.val - 1 < d := by omega
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (lt_of_lt_of_le hiℓ hℓ_le_d),
              Finset.mem_range.mpr hp2_sub⟩)
        · rcases Finset.mem_filter.mp hp₁ with ⟨hp₁', -⟩
          rcases Finset.mem_filter.mp hp₂ with ⟨hp₂', -⟩
          have hlt₁ : p₁.1.val < p₁.2.val := (Finset.mem_filter.mp hp₁').2
          have hlt₂ : p₂.1.val < p₂.2.val := (Finset.mem_filter.mp hp₂').2
          have heq1 : p₁.1.val = p₂.1.val := congrArg Prod.fst heq
          have heq2 : p₁.2.val - 1 = p₂.2.val - 1 := congrArg Prod.snd heq
          exact Prod.ext (Fin.ext heq1) (Fin.ext (by omega))
      have hd_div_n : (d : ℝ) / (n : ℝ) ≤ 1 / (Real.log (n : ℝ)) ^ 2 := by
        have hdn' : (d : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
          hdn.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) (by nlinarith))
        exact (div_le_div_iff₀ hn_pos (by positivity)).mpr (by
          have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (n : ℝ)) ^ 2)).mp hdn'
          linarith)
      have hdd_mul : (pairsHigh.card : ℝ) * (n : ℝ) ^ (-2 : ℝ) ≤
          1 / (Real.log (n : ℝ)) ^ 4 := by
        have hcard_r : (pairsHigh.card : ℝ) ≤ (d : ℝ) ^ 2 := by
          have h1 : (pairsHigh.card : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hcard_dd
          simpa [sq] using h1
        have hrpow_eq : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast, one_div]
        calc (pairsHigh.card : ℝ) * (n : ℝ) ^ (-2 : ℝ)
            ≤ (d : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right hcard_r (by positivity)
          _ = ((d : ℝ) / (n : ℝ)) ^ 2 := by rw [hrpow_eq]; ring
          _ ≤ (1 / (Real.log (n : ℝ)) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hd_div_n 2
          _ = 1 / (Real.log (n : ℝ)) ^ 4 := by ring
      calc ∑ p ∈ pairsHigh, (randomColMeasure G d).real {ω |
              ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v}
          ≤ ∑ _p ∈ pairsHigh, (n : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hterm
        _ = (pairsHigh.card : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / (Real.log (n : ℝ)) ^ 4 := hdd_mul
    have hLow_le : (randomColMeasure G d).real (⋃ p ∈ pairsLow, {ω |
        ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v} \ E₁) ≤
        (n : ℝ) ^ 2 * (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
          Real.exp (-(600 * Real.log (n : ℝ)) / 15)) := by
      refine (MeasureTheory.measureReal_biUnion_finset_le pairsLow _).trans ?_
      have hterm : ∀ p ∈ pairsLow, (randomColMeasure G d).real ({ω |
          ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v} \ E₁) ≤
          2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
            Real.exp (-(600 * Real.log (n : ℝ)) / 15) := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp', hiℓ⟩
        exact randomColMeasure_lowPair_no_edge_le G hmin hlog1 hV20 hdn
          (Finset.mem_filter.mp hp').2 hiℓ
      have hcard_le : (pairsLow.card : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : pairsLow.card ≤ (d + 1) * (d + 1) := by
          calc pairsLow.card ≤ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).card :=
                Finset.card_le_univ _
            _ = (d + 1) * (d + 1) := by simp
        have h2 : (d + 1) * (d + 1) ≤ n * n := by
          have : d + 1 ≤ n := by omega
          exact Nat.mul_le_mul this this
        have h3 : (pairsLow.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
        simpa [sq] using h3
      calc ∑ p ∈ pairsLow, (randomColMeasure G d).real ({ω |
              ¬ ∃ u ∈ coloringOfAssign ω p.1, ∃ v ∈ coloringOfAssign ω p.2, G.Adj u v} \ E₁)
          ≤ ∑ _p ∈ pairsLow, (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
              Real.exp (-(600 * Real.log (n : ℝ)) / 15)) := Finset.sum_le_sum hterm
        _ = (pairsLow.card : ℝ) * (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
              Real.exp (-(600 * Real.log (n : ℝ)) / 15)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-(600 * Real.log (n : ℝ)) / 288) +
              Real.exp (-(600 * Real.log (n : ℝ)) / 15)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    linarith
  have hcomb : (randomColMeasure G d).real
      {ω | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} ≤
      (randomColMeasure G d).real E₁ + (randomColMeasure G d).real (E₂ \ E₁) := by
    have hsub : {ω : V → Fin (d + 1) | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} ⊆
        E₁ ∪ (E₂ \ E₁) := by
      intro ω hω
      rcases hbad_sub hω with h1 | h2
      · exact Or.inl h1
      · by_cases h1 : ω ∈ E₁
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h1⟩
    exact (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)).trans
      (MeasureTheory.measureReal_union_le _ _)
  linarith

/-- High-probability failure bound for `randomColMeasure G d`: for every $\varepsilon > 0$, there
exists $n_0 \ge 2$ such that for every finite graph $G$ on $n \ge n_0$ vertices and every
$1 \le d \le \delta(G)$ with $d \le \frac{n}{24000 \log^2 n}$, the probability under
`randomColMeasure G d` that `coloringOfAssign ω` fails to be pseudocomplete is at most
$\varepsilon$. -/
theorem randomColMeasure_not_pseudocomplete_le_of_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {d : ℕ}, n₀ ≤ Fintype.card V → 1 ≤ d → d ≤ G.minDegree →
      (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2) →
      (randomColMeasure G d).real {ω | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} ≤ ε := by
  obtain ⟨n₀, hn₀2, htail⟩ := exists_n₀_randomCol_tail ε hε
  refine ⟨n₀, hn₀2, fun {V} _ _ G _ {d} hn hd hmin hdn ↦ ?_⟩
  exact randomColMeasure_not_pseudocomplete_le G htail (max_le (hn₀2.trans hn) hn) hd hmin hdn

/-- **Random $(d + 1)$-coloring distribution lemma** (`\label{lem:randomcol}`): there exists a
constant $c > 0$ such that for every $\varepsilon > 0$, there is $n_0 \ge 2$ so that every finite
graph $G$ on $n \ge n_0$ vertices with $\delta(G) \ge d$ and $1 \le d \le c n / \log^2 n$ admits a
probability distribution $\mu$ over $(d + 1)$-colorings satisfying:
1. There exists $V' \subseteq V$ with $|V'| \ge |V| - d$ such that for every color $i$ and every
   $v \in V'$, $\mu(v \in V_i) \ge 1 / (2 d)$ and the events $\{v \in V_i\}_{v \in V'}$ are
   mutually independent under $\mu$;
2. With probability at least $1 - \varepsilon$, the coloring is pseudocomplete on $G$. -/
theorem exists_random_coloring_distribution :
    ∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {d : ℕ}, n₀ ≤ Fintype.card V → 1 ≤ d → d ≤ G.minDegree →
        (d : ℝ) ≤ c * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2 →
        ∃ μ : Measure (V → Fin (d + 1)), IsProbabilityMeasure μ ∧
          (∃ V' : Finset V, Fintype.card V - d ≤ V'.card ∧
            ∀ i : Fin (d + 1),
              (∀ v ∈ V', 1 / (2 * (d : ℝ)) ≤ μ.real {ω | v ∈ coloringOfAssign ω i}) ∧
              ProbabilityTheory.iIndepSet
                (fun v : ↥V' ↦ {ω : V → Fin (d + 1) | v.1 ∈ coloringOfAssign ω i}) μ) ∧
          1 - ε ≤ μ.real {ω | IsPseudocompleteColoring G (coloringOfAssign ω)} := by
  refine ⟨1 / 24000, by norm_num, fun {ε} hε ↦ ?_⟩
  obtain ⟨n₀, hn₀2, hfail⟩ := randomColMeasure_not_pseudocomplete_le_of_eps hε
  refine ⟨n₀, hn₀2, fun {V} _ _ G _ {d} hn hd hmin hdc ↦ ?_⟩
  have hdn : (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2) := by
    linarith [show (1 : ℝ) / 24000 * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2) by ring]
  refine ⟨randomColMeasure G d, inferInstance,
    ⟨randomColSubset G d, card_randomColSubset_ge G d, fun i ↦
      ⟨fun v hv ↦ randomColMeasure_real_mem_ge G hd hv i,
        iIndepSet_randomColMeasure_mem G d i⟩⟩, ?_⟩
  have hbad := hfail G hn hd hmin hdn
  have hmeas : MeasurableSet {ω : V → Fin (d + 1) |
      IsPseudocompleteColoring G (coloringOfAssign ω)} := MeasurableSet.of_discrete
  have hcompl : {ω : V → Fin (d + 1) | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} =
      {ω : V → Fin (d + 1) | IsPseudocompleteColoring G (coloringOfAssign ω)}ᶜ := rfl
  rw [hcompl, MeasureTheory.measureReal_compl hmeas, MeasureTheory.probReal_univ] at hbad
  linarith

/-- Deterministic existence corollary of `\label{lem:randomcol}` for any $\varepsilon > 0$: for
$n \ge n_0$, $1 \le d \le \delta(G)$, and $d \le \frac{n}{24000 \log^2 n}$, $G$ admits a
pseudocomplete $(d + 1)$-coloring. -/
theorem exists_random_pseudocomplete_coloring_of_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {d : ℕ}, n₀ ≤ Fintype.card V → 1 ≤ d → d ≤ G.minDegree →
      (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2) →
      ∃ C : Fin (d + 1) → Finset V, IsPseudocompleteColoring G C := by
  obtain ⟨n₀, hn₀2, hfail⟩ :=
    randomColMeasure_not_pseudocomplete_le_of_eps (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨n₀, hn₀2, fun {V} _ _ G _ {d} hn hd hmin hdn ↦ ?_⟩
  have hlt1 : (randomColMeasure G d).real
      {ω | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} < 1 :=
    (hfail G hn hd hmin hdn).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hex : ∃ ω : V → Fin (d + 1), IsPseudocompleteColoring G (coloringOfAssign ω) := by
    by_contra hall; push Not at hall
    have heq : {ω : V → Fin (d + 1) | ¬ IsPseudocompleteColoring G (coloringOfAssign ω)} =
        Set.univ := by ext ω; exact ⟨fun _ ↦ trivial, fun _ ↦ hall ω⟩
    rw [heq, MeasureTheory.probReal_univ] at hlt1
    linarith
  obtain ⟨ω, hω⟩ := hex
  exact ⟨coloringOfAssign ω, hω⟩

/-- Specialization of `exists_random_pseudocomplete_coloring_of_eps` at $\varepsilon = 1 / 2$. -/
theorem exists_random_pseudocomplete_coloring :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {d : ℕ}, n₀ ≤ Fintype.card V → 1 ≤ d → d ≤ G.minDegree →
      (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2) →
      ∃ C : Fin (d + 1) → Finset V, IsPseudocompleteColoring G C :=
  exists_random_pseudocomplete_coloring_of_eps (ε := 1 / 2) (by norm_num)

end RandomColoring

/-! ### 3. Pseudoachromatic number and minimum degree (`\label{thm:pseudo}`) -/

section PseudoachromaticTheorem

/-- **Minimum degree vs. pseudoachromatic number** (`\label{thm:pseudo}`): there exist constants
$c > 0$ and $n_0 \ge 2$ such that every finite graph $G$ on $n \ge n_0$ vertices with minimum
degree $\delta(G) \ge d$ where $1 \le d \le c n / \log^2 n$ satisfies $\psi_s(G) \ge d + 1$. -/
theorem exists_pseudoachromaticNumber_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}, n₀ ≤ Fintype.card V → 1 ≤ d →
      (d : ℝ) ≤ c * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2 →
      d ≤ G.minDegree → d + 1 ≤ pseudoachromaticNumber G := by
  obtain ⟨n₀, hn₀2, hcol⟩ := exists_random_pseudocomplete_coloring
  refine ⟨1 / 24000, by norm_num, n₀, hn₀2, fun {V} _ _ G _ {d} hn hd hdc hmin ↦ ?_⟩
  have hdn : (d : ℝ) ≤ (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2) := by
    linarith [show (1 : ℝ) / 24000 * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) / (24000 * (Real.log (Fintype.card V : ℝ)) ^ 2) by ring]
  obtain ⟨C, hC⟩ := hcol G hn hd hmin hdn
  exact le_pseudoachromaticNumber_of_isPseudocompleteColoring hC

end PseudoachromaticTheorem

end Papers.arxiv_2412_14364
