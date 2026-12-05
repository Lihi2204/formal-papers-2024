module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Pranshu Gupta,
   Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia, "Dirac's theorem for graphs of
   bounded bandwidth", arXiv:2407.05889v2, https://arxiv.org/abs/2407.05889v2, DOI:
   https://doi.org/10.37236/13474. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Conjectures
public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.SpanningSubdivision
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2407_05889.GreedyAlgorithm
import Papers.arxiv_2407_05889.RandomGeometricGraphConcentration

/-!
# Greedy, Pósa, and Half-Degree Resilience Cores for 1D Random Geometric Graphs

This module provides the core sub-regime greedy argument, Pósa large-radius criterion, and
deterministic half-degree path-power reduction used in the 1D random geometric graph local
resilience theorems (`main.tex`, lines 134–148):

1. **Sub-regime greedy core (`main.tex:134, 137`)**:
   - `Papers.arxiv_2407_05889.rgg_greedy_sub_regime_core`: for every `ε > 0`, `c > 0`, and `ℓ ≥ 1`,
     constructs `C > 0` and measurable bad event sequences `bad n` of probability tending to `0`
     such that whenever `r n ≥ C * log n / n` and `r n ≤ 1 - c`, every `H ≤ G(n, r n)` whose
     sorted degree sequence exceeds `min (ℓ + i) (min ((1 + ε) * n * r n) deg_G(perm i))`
     contains a spanning `K_{2, ℓ}`-subdivision rooted at `perm 0` and `perm (n - 1)`.
2. **Large-radius Pósa criterion (`main.tex:137`)**:
   - `Papers.arxiv_2407_05889.rgg_posa_of_large_degree`: when `n ≥ 48`, `r > 3 / 4`,
     `(1 + ε) * r > 1`, and `[0, 3 / 4]` and `[1 / 4, 1]` are sufficiently populated, the greedy
     degree sequence implies Hamiltonicity via Pósa's theorem (`SimpleGraph.isHamiltonian_of_posa`).
3. **Half-degree conjecture reduction (`main.tex:148`)**:
   - `Papers.arxiv_2407_05889.rgg_isHamiltonian_of_half_degree_ge_of_sandwich`: deterministic
     reduction from `(1 / 2 + ε) * deg_G(v)` local resilience on a path-power sandwich to
     Hamiltonicity assuming `SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture`.

## Main declarations

* `Papers.arxiv_2407_05889.rgg_greedy_sub_regime_core`
* `Papers.arxiv_2407_05889.rgg_posa_of_large_degree`
* `Papers.arxiv_2407_05889.rgg_isHamiltonian_of_half_degree_ge_of_sandwich`

## Source correspondence

* `main.tex`, lines 134–148.

## Formalization notes

* See `Papers/arxiv_2407_05889/RandomGeometricGraph.lean` for the boundary-degree note on
  `main.tex:134`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ENNReal

namespace Papers.arxiv_2407_05889

/-! ### 1. Boundary & Interior Greedy Local Resilience Helpers -/

private lemma comap_neighborSet_ncard_eq {n : ℕ} (perm : Fin n ≃ Fin n)
    (A : SimpleGraph (Fin n)) (i : Fin n) :
    ((A.comap perm).neighborSet i).ncard = (A.neighborSet (perm i)).ncard := by
  let hiso : A.comap perm ≃g A := SimpleGraph.Iso.comap perm A
  rw [← Set.ncard_image_of_injective _ hiso.injective, hiso.image_neighborSet,
    SimpleGraph.Iso.comap_apply]

private lemma mul_min_le_min_mul (k₁ k₂ a : ℕ) (hk : k₁ ≤ k₂) :
    k₁ * min a k₂ ≤ k₂ * min a k₁ := by
  by_cases ha : a ≤ k₁
  · rw [min_eq_left ha, min_eq_left (ha.trans hk)]
    exact Nat.mul_le_mul_right a hk
  · rw [min_eq_right (not_le.mp ha).le, Nat.mul_comm k₂ k₁]
    exact Nat.mul_le_mul_left k₁ (min_le_right a k₂)

private lemma greedy_boundary_intervals_bad_exists {δ C : ℝ} (hδ : 0 < δ) (hδ12 : δ ≤ 1 / 12)
    (hC : 0 < C) (r : ℕ → ℝ) (hr : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) :
    ∃ bad_bd : ∀ n : ℕ, Set (Fin n → I),
      (∀ n : ℕ, MeasurableSet (bad_bd n)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad_bd n))
        Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, ∀ Ψ ∉ bad_bd n, 0 < r n → r n ≤ 1 →
        (1 / 2 : ℝ) * (n * (δ * r n)) <
          (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Ico 0 (δ * r n)} : ℝ) ∧
        (1 / 2 : ℝ) * (n * (δ * r n)) <
          (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r n) 1} : ℝ)) := by
  let c_bd : ℝ := δ / 8
  have hc_bd : 0 < c_bd := by positivity
  let bad_L (n : ℕ) : Set (Fin n → I) :=
    if 0 < r n ∧ r n ≤ 1 then
      {Ψ | (#{i : Fin n | (Ψ i : ℝ) ∈ Set.Ico 0 (δ * r n)} : ℝ) ≤
        (1 - 1 / 2 : ℝ) * (n * (δ * r n))}
    else ∅
  let bad_R (n : ℕ) : Set (Fin n → I) :=
    if 0 < r n ∧ r n ≤ 1 then
      {Ψ | (#{i : Fin n | (Ψ i : ℝ) ∈ Set.Ioc (1 - δ * r n) 1} : ℝ) ≤
        (1 - 1 / 2 : ℝ) * (n * (δ * r n))}
    else ∅
  let bad_bd (n : ℕ) : Set (Fin n → I) := bad_L n ∪ bad_R n
  refine ⟨bad_bd, ?_, ?_, ?_⟩
  · intro n
    have hmL : MeasurableSet (bad_L n) := by
      dsimp only [bad_L]; split_ifs
      · exact measurableSet_card_filter_pred_le _
          (measurableSet_Ico.preimage measurable_subtype_coe) _
      · exact MeasurableSet.empty
    have hmR : MeasurableSet (bad_R n) := by
      dsimp only [bad_R]; split_ifs
      · exact measurableSet_card_filter_pred_le _
          (measurableSet_Ioc.preimage measurable_subtype_coe) _
      · exact MeasurableSet.empty
    exact hmL.union hmR
  · have hupper : ∀ n : ℕ,
        (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad_bd n) ≤
          2 * Real.exp (-c_bd * n * r n) := fun n ↦ by
      have hL_le : (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad_L n) ≤
          Real.exp (-c_bd * n * r n) := by
        dsimp only [bad_L]; split_ifs with h
        · let pL : I → Prop := fun x ↦ (x : ℝ) ∈ Set.Ico 0 (δ * r n)
          have hvol : (volume : Measure I).real {x : I | pL x} = δ * r n := by
            simpa [pL] using unitInterval_real_Ico_eq le_rfl (mul_pos hδ h.1).le
              (by nlinarith [h.2])
          have hch := prob_card_pred_le (n := n) pL
            (measurableSet_Ico.preimage measurable_subtype_coe) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [hvol] at hch
          have hexp : Real.exp (-(n * (δ * r n)) * ((1 : ℝ) / 2) ^ 2 / 2) =
              Real.exp (-c_bd * n * r n) := by congr 1; dsimp [c_bd]; ring
          rwa [hexp] at hch
        · rw [measureReal_empty]; exact (Real.exp_pos _).le
      have hR_le : (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad_R n) ≤
          Real.exp (-c_bd * n * r n) := by
        dsimp only [bad_R]; split_ifs with h
        · let pR : I → Prop := fun x ↦ (x : ℝ) ∈ Set.Ioc (1 - δ * r n) 1
          have hvol : (volume : Measure I).real {x : I | pR x} = δ * r n := by
            have h0 := unitInterval_real_Ioc_eq (a := 1 - δ * r n) (b := 1)
              (by nlinarith [h.2]) (by nlinarith [h.1]) le_rfl
            simpa [pR, sub_sub_cancel] using h0
          have hch := prob_card_pred_le (n := n) pR
            (measurableSet_Ioc.preimage measurable_subtype_coe) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [hvol] at hch
          have hexp : Real.exp (-(n * (δ * r n)) * ((1 : ℝ) / 2) ^ 2 / 2) =
              Real.exp (-c_bd * n * r n) := by congr 1; dsimp [c_bd]; ring
          rwa [hexp] at hch
        · rw [measureReal_empty]; exact (Real.exp_pos _).le
      exact (measureReal_union_le _ _).trans (by linarith)
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-c_bd * n * r n))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_exp_neg_mul_zero c_bd C hc_bd hC r hr)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall hupper)
  · intro n Ψ hΨ hr_pos hr1
    have hnotL : Ψ ∉ bad_L n := fun h ↦ hΨ (.inl h)
    have hnotR : Ψ ∉ bad_R n := fun h ↦ hΨ (.inr h)
    simp only [bad_L, hr_pos, hr1, and_self, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnotL
    simp only [bad_R, hr_pos, hr1, and_self, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnotR
    exact ⟨by linarith, by linarith⟩

private lemma greedy_boundary_coord_bounds {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : ℓ + 2 ≤ n)
    (Ψ : Fin n → I) {r δ : ℝ}
    (hcnt_L : ℓ + 1 ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ico 0 (δ * r)})
    (hcnt_R : ℓ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r) 1}) :
    let perm := Tuple.sort Ψ
    (∀ u : Fin n, n - ℓ ≤ u.val → 1 - δ * r < (Ψ (perm u) : ℝ)) ∧
      (Ψ (perm ⟨0, by omega⟩) : ℝ) < δ * r := by
  classical
  intro perm
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · by_contra! hle
    have hsub_R : Finset.univ.filter (fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r) 1) ⊆
        (Finset.univ.filter fun m' : Fin n ↦ n - ℓ < m'.val).image perm := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [Finset.mem_image]
      refine ⟨perm.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, perm.apply_symm_apply m⟩
      by_contra! hm_le
      have hmon := monotone_comp_sort Ψ
        (Fin.le_iff_val_le_val.mpr (hm_le.trans hu))
      simp only [perm, Equiv.apply_symm_apply] at hmon
      linarith [hm.2.1]
    have hle_R := (Finset.card_le_card hsub_R).trans Finset.card_image_le
    rw [card_filter_gt_sub_le hℓ (by omega)] at hle_R
    omega
  · by_contra! hge
    have hemp : Finset.univ.filter (fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Ico 0 (δ * r)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ hm
      have hmon := monotone_comp_sort Ψ (a := ⟨0, by omega⟩) (b := perm.symm m)
        (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      simp only [perm, Equiv.apply_symm_apply] at hmon
      linarith [hm.2]
    rw [hemp, Finset.card_empty] at hcnt_L
    omega

private lemma greedy_boundary_endpoints_ok {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : ℓ + 2 ≤ n)
    (Ψ : Fin n → I) {r δ ε : ℝ} (hr_pos : 0 < r) (hr3 : r ≤ 1 - 3 * δ)
    (hδ : 0 < δ) (hδ12 : δ ≤ 1 / 12) (H : SimpleGraph (Fin n))
    (hHG : H ≤ SimpleGraph.geometricGraph Ψ r)
    (hcnt_L : ℓ + 1 ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ico 0 (δ * r)})
    (hcnt_R : ℓ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r) 1})
    (hcnt_end : (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 - (1 + δ) * r) 1} : ℝ) < (1 + ε) * n * r)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val : ℝ)
        (min ((1 + ε) * n * r)
          (((SimpleGraph.geometricGraph Ψ r).neighborSet (Tuple.sort Ψ i)).ncard : ℝ)) ≤
        ((H.neighborSet (Tuple.sort Ψ i)).ncard : ℝ)) :
    let perm := Tuple.sort Ψ
    let H' := H.comap perm
    ℓ ≤ (H'.neighborSet ⟨0, by omega⟩).ncard ∧
      (ℓ = 1 ∨ ¬ H'.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩) ∧
      (∀ u : Fin n, n - ℓ ≤ u.val → u.val < n - 1 → H'.Adj u ⟨n - 1, by omega⟩) := by
  classical
  intro perm H'
  let G' := (SimpleGraph.geometricGraph Ψ r).comap perm
  have hH'G' : H' ≤ G' := fun _ _ h ↦ hHG h
  have hdeg' : ∀ i : Fin n,
      min (ℓ + i.val : ℝ) (min ((1 + ε) * n * r) ((G'.neighborSet i).ncard : ℝ)) ≤
        ((H'.neighborSet i).ncard : ℝ) := fun i ↦ by
    rw [comap_neighborSet_ncard_eq perm, comap_neighborSet_ncard_eq perm]
    exact hdeg i
  obtain ⟨hxu_gt, hx0_lt⟩ := greedy_boundary_coord_bounds hℓ hn Ψ hcnt_L hcnt_R
  have hdeg0_G : ℓ ≤ (G'.neighborSet ⟨0, by omega⟩).ncard := by
    let L0 := Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Ico 0 (δ * r)
    let S0 := L0.erase (perm ⟨0, by omega⟩)
    have hS0_sub : (S0.image perm.symm : Set (Fin n)) ⊆ G'.neighborSet ⟨0, by omega⟩ := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨m, hm, rfl⟩ := hw
      rw [Finset.mem_erase, Finset.mem_filter] at hm
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, SimpleGraph.geometricGraph_adj]
      refine ⟨fun heq ↦ hm.1 (by simpa [perm] using congrArg perm heq.symm), ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, perm.apply_symm_apply, abs_sub_comm]
      have hx00 : 0 ≤ (Ψ (Tuple.sort Ψ ⟨0, by omega⟩) : ℝ) := (Ψ (perm ⟨0, by omega⟩)).2.1
      have hle_dr : |(Ψ m : ℝ) - (Ψ (Tuple.sort Ψ ⟨0, by omega⟩) : ℝ)| ≤ δ * r :=
        abs_sub_le_iff.mpr
          ⟨by linarith [hm.2.2.1, hm.2.2.2, hx0_lt, hx00],
           by linarith [hm.2.2.1, hm.2.2.2, hx0_lt, hx00]⟩
      have hdr_le : δ * r ≤ r := by nlinarith
      dsimp only [perm]
      exact hle_dr.trans hdr_le
    have hcard_S0 : ℓ ≤ (S0.image perm.symm).card := by
      rw [Finset.card_image_of_injective _ perm.symm.injective]
      have hle := Finset.pred_card_le_card_erase (s := L0) (a := perm ⟨0, by omega⟩)
      change ℓ + 1 ≤ L0.card at hcnt_L
      dsimp only [S0]
      omega
    exact hcard_S0.trans (by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hS0_sub (Set.toFinite _))
  have hdeg0 : ℓ ≤ (H'.neighborSet ⟨0, by omega⟩).ncard := by
    have h0 := hdeg' ⟨0, by omega⟩
    simp only [CharP.cast_eq_zero, add_zero] at h0
    have hG0 : (ℓ : ℝ) ≤ (G'.neighborSet ⟨0, by omega⟩).ncard := by exact_mod_cast hdeg0_G
    have hsub_R : (Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r) 1) ⊆
        Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Icc (1 - (1 + δ) * r) 1 := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_univ _, ⟨by linarith [hm.2.1], hm.2.2⟩⟩
    have hcnt_R_r : (ℓ : ℝ) ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r) 1} := by
      exact_mod_cast hcnt_R
    have hcard_le : (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r) 1} : ℝ) ≤
        #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 - (1 + δ) * r) 1} := by
      exact_mod_cast Finset.card_le_card hsub_R
    have hle_eps : (ℓ : ℝ) ≤ (1 + ε) * n * r :=
      hcnt_R_r.trans (hcard_le.trans hcnt_end.le)
    have hmin : (ℓ : ℝ) ≤ min (ℓ : ℝ) (min ((1 + ε) * n * r)
        ((G'.neighborSet ⟨0, by omega⟩).ncard : ℝ)) :=
      le_min le_rfl (le_min hle_eps hG0)
    exact_mod_cast hmin.trans h0
  refine ⟨hdeg0, .inr fun hadj ↦ ?_, fun u hu_ge hu_lt ↦ ?_⟩
  · have hadjG := hH'G' hadj
    rw [comap_sort_adj_iff Ψ r (Fin.mk_lt_mk.mpr (by omega : 0 < n - 1))] at hadjG
    have hxn1 := hxu_gt ⟨n - 1, by omega⟩ (by dsimp; omega)
    have hr1 : r ≤ 1 := by linarith
    have hdr : δ * r ≤ δ := mul_le_of_le_one_right hδ.le hr1
    linarith
  · have hu_gt : 1 - δ * r < (Ψ (perm u) : ℝ) := hxu_gt u hu_ge
    have hG_adj : G'.Adj u ⟨n - 1, by omega⟩ := by
      rw [comap_sort_adj_iff Ψ r (Fin.mk_lt_mk.mpr hu_lt)]
      have h1 : (Ψ (perm ⟨n - 1, by omega⟩) : ℝ) ≤ 1 := (Ψ (perm ⟨n - 1, by omega⟩)).2.2
      nlinarith
    have hG_deg_lt : ((G'.neighborSet u).ncard : ℝ) < (1 + ε) * n * r := by
      let S_R := Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Icc (1 - (1 + δ) * r) 1
      have hsub_N : G'.neighborSet u ⊆ (S_R.image perm.symm : Set (Fin n)) := by
        intro w hw
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
          SimpleGraph.geometricGraph_adj] at hw
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨perm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, perm.symm_apply_apply w⟩
        rw [Subtype.dist_eq, Real.dist_eq] at hw
        have hdist := abs_sub_le_iff.mp hw.2
        exact ⟨by linarith, (Ψ (perm w)).2.2⟩
      have hnc : (G'.neighborSet u).ncard ≤ S_R.card := by
        calc
          (G'.neighborSet u).ncard ≤
              ((S_R.image perm.symm : Finset (Fin n)) : Set (Fin n)).ncard :=
            Set.ncard_le_ncard hsub_N (Set.toFinite _)
          _ = (S_R.image perm.symm).card := Set.ncard_coe_finset _
          _ ≤ S_R.card := Finset.card_image_le
      have hnc_r : ((G'.neighborSet u).ncard : ℝ) ≤ S_R.card := by exact_mod_cast hnc
      linarith
    have hlt_n : (G'.neighborSet u).ncard ≤ n - 1 := by
      have hsub : G'.neighborSet u ⊆ (Finset.univ.erase u : Finset (Fin n)) := fun w hw ↦
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(G'.ne_of_adj hw).symm, Finset.mem_univ _⟩)
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hG_le_u : ((G'.neighborSet u).ncard : ℝ) ≤ (ℓ + u.val : ℝ) := by
      have h1 : ((G'.neighborSet u).ncard : ℝ) ≤ n - 1 := by
        have : 1 ≤ n := by omega
        exact_mod_cast hlt_n
      have h2 : (n : ℝ) ≤ (ℓ + u.val : ℝ) := by exact_mod_cast (by omega : n ≤ ℓ + u.val)
      linarith
    have hHu := hdeg' u
    rw [min_eq_right hG_deg_lt.le, min_eq_right hG_le_u] at hHu
    have hset_eq : H'.neighborSet u = G'.neighborSet u :=
      Set.eq_of_subset_of_ncard_le (SimpleGraph.neighborSet_mono hH'G' u)
        (by exact_mod_cast hHu) (Set.toFinite _)
    rw [← SimpleGraph.mem_neighborSet, hset_eq, SimpleGraph.mem_neighborSet]
    exact hG_adj

private lemma greedy_interior_left_lt_of_upperGrid {n : ℕ} (Ψ : Fin n → I)
    {r δ ε : ℝ} (hr_pos : 0 < r) (hδ : 0 < δ) (hL_hi_lt : (1 + δ) * r < 1)
    (hhi_grid : ∀ t : ℕ, (t : ℝ) * (δ * r) + (1 + δ) * r ≤ 1 →
      (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc ((t : ℝ) * (δ * r))
        ((t : ℝ) * (δ * r) + (1 + δ) * r)} : ℝ) < (1 + ε / 4) * n * r)
    (hhi_right : (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 - (1 + δ) * r) 1} : ℝ) <
      (1 + ε / 4) * n * r)
    (i : Fin n) :
    let perm := Tuple.sort Ψ
    let G' := (SimpleGraph.geometricGraph Ψ r).comap perm
    ({w : Fin n | w < i ∧ G'.Adj w i}.ncard : ℝ) < (1 + ε / 4) * n * r := by
  classical
  intro perm G'
  let xi : ℝ := (Ψ (perm i) : ℝ)
  have hbound_Icc : ∀ {a b : ℝ},
      (∀ w : Fin n, w < i → G'.Adj w i → (Ψ (perm w) : ℝ) ∈ Set.Icc a b) →
      (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} : ℝ) < (1 + ε / 4) * n * r →
      ({w : Fin n | w < i ∧ G'.Adj w i}.ncard : ℝ) < (1 + ε / 4) * n * r := by
    intro a b hab hcnt
    have hsub_W : {w : Fin n | w < i ∧ G'.Adj w i} ⊆
        (((Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Icc a b).image perm.symm :
          Finset (Fin n)) : Set (Fin n)) := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨perm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab w hw.1 hw.2⟩,
        perm.symm_apply_apply w⟩
    have hnc : {w : Fin n | w < i ∧ G'.Adj w i}.ncard ≤
        #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} := by
      calc
        {w : Fin n | w < i ∧ G'.Adj w i}.ncard
          ≤ (((Finset.univ.filter fun m : Fin n ↦
              (Ψ m : ℝ) ∈ Set.Icc a b).image perm.symm : Finset (Fin n)) :
              Set (Fin n)).ncard := Set.ncard_le_ncard hsub_W (Set.toFinite _)
        _ = ((Finset.univ.filter fun m : Fin n ↦
              (Ψ m : ℝ) ∈ Set.Icc a b).image perm.symm).card := Set.ncard_coe_finset _
        _ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} := Finset.card_image_le
    have hnc_r : ({w : Fin n | w < i ∧ G'.Adj w i}.ncard : ℝ) ≤
        #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} := by exact_mod_cast hnc
    linarith
  by_cases hxi_r : xi - r < 0
  · refine hbound_Icc (a := 0) (b := (1 + δ) * r) (fun w hwi hwadj ↦ ?_) ?_
    · rw [comap_sort_adj_iff Ψ r hwi] at hwadj
      have hwi_le : (Ψ (perm w) : ℝ) ≤ xi := monotone_comp_sort Ψ hwi.le
      exact ⟨(Ψ (perm w)).2.1, by nlinarith [mul_pos hδ hr_pos]⟩
    · have h0 := hhi_grid 0 (by simpa using hL_hi_lt.le)
      simpa using h0
  · have hxi_r0 : 0 ≤ xi - r := not_lt.mp hxi_r
    let η := δ * r
    have hη_pos : 0 < η := mul_pos hδ hr_pos
    let t : ℕ := ⌊(xi - r) / η⌋₊
    have ht_lo : (t : ℝ) * η ≤ xi - r :=
      (le_div_iff₀ hη_pos).mp (Nat.floor_le (div_nonneg hxi_r0 hη_pos.le))
    have ht_hi : xi - r < (t : ℝ) * η + η := by
      have hlt := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one ((xi - r) / η))
      dsimp [t]; linarith
    by_cases ht1 : (t : ℝ) * η + (1 + δ) * r ≤ 1
    · refine hbound_Icc (a := (t : ℝ) * η) (b := (t : ℝ) * η + (1 + δ) * r)
        (fun w hwi hwadj ↦ ?_) (hhi_grid t ht1)
      rw [comap_sort_adj_iff Ψ r hwi] at hwadj
      have hwi_le : (Ψ (perm w) : ℝ) ≤ xi := monotone_comp_sort Ψ hwi.le
      exact ⟨by linarith, by dsimp [η] at *; linarith⟩
    · refine hbound_Icc (a := 1 - (1 + δ) * r) (b := 1) (fun w hwi hwadj ↦ ?_) hhi_right
      rw [comap_sort_adj_iff Ψ r hwi] at hwadj
      exact ⟨by linarith, (Ψ (perm w)).2.2⟩

private lemma greedy_interior_right_full_of_lowerGrid {n ℓ : ℕ} (Ψ : Fin n → I)
    {r c₁_lo L_lo_fac : ℝ} (hr_pos : 0 < r) (hc₁_lo : 0 < c₁_lo) (hsum_lo : c₁_lo + L_lo_fac = 1)
    (hlo : ∀ t : ℕ, 1 ≤ t → (t : ℝ) * (c₁_lo * r) + L_lo_fac * r ≤ 1 →
      ℓ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioo ((t : ℝ) * (c₁_lo * r))
        ((t : ℝ) * (c₁_lo * r) + L_lo_fac * r)})
    {i : Fin n} (hi_lt : i.val < n - ℓ) :
    let perm := Tuple.sort Ψ
    let G' := (SimpleGraph.geometricGraph Ψ r).comap perm
    ℓ ≤ {u : Fin n | i < u ∧ G'.Adj i u}.ncard := by
  classical
  intro perm G'
  let xi : ℝ := (Ψ (perm i) : ℝ)
  have hxi0 : 0 ≤ xi := (Ψ (perm i)).2.1
  by_cases hxi_ub : 1 ≤ xi + r
  · have hsub_R : ((Finset.univ.filter fun u : Fin n ↦ i < u : Finset (Fin n)) :
        Set (Fin n)) ⊆ {u : Fin n | i < u ∧ G'.Adj i u} := by
      intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      refine ⟨hu.2, ?_⟩
      rw [comap_sort_adj_iff Ψ r hu.2]
      linarith [(Ψ (perm u)).2.2]
    have hcard_R : ℓ ≤ #{u : Fin n | i < u} := by
      rw [← Fintype.card_fin ℓ, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun a : Fin ℓ ↦ ⟨i.val + 1 + a.val, by have := a.isLt; omega⟩)
        (fun a _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩))
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact hcard_R.trans (by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub_R (Set.toFinite _))
  · have hxi_lt1 : xi + r < 1 := not_le.mp hxi_ub
    let η := c₁_lo * r
    have hη_pos : 0 < η := mul_pos hc₁_lo hr_pos
    let t : ℕ := ⌊xi / η⌋₊ + 1
    have hti : xi < (t : ℝ) * η := by
      have hlt := Nat.lt_floor_add_one (xi / η)
      push_cast [t]
      exact (div_lt_iff₀ hη_pos).mp hlt
    have hti_ub : (t : ℝ) * η ≤ xi + η := by
      have hfl := Nat.floor_le (div_nonneg hxi0 hη_pos.le)
      push_cast [t]
      nlinarith [(le_div_iff₀ hη_pos).mp hfl]
    have hub : (t : ℝ) * η + L_lo_fac * r ≤ xi + r := by
      have hsum_r : c₁_lo * r + L_lo_fac * r = r := by
        calc
          c₁_lo * r + L_lo_fac * r = (c₁_lo + L_lo_fac) * r := by ring
          _ = 1 * r := by rw [hsum_lo]
          _ = r := one_mul r
      dsimp [η]; linarith
    have hcnt := hlo t (Nat.le_add_left 1 _) (hub.trans hxi_lt1.le)
    have hsub_U : (((Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈
        Set.Ioo ((t : ℝ) * η) ((t : ℝ) * η + L_lo_fac * r)).image perm.symm :
        Finset (Fin n)) : Set (Fin n)) ⊆ {u : Fin n | i < u ∧ G'.Adj i u} := by
      intro u hu
      rw [Finset.mem_coe, Finset.mem_image] at hu
      obtain ⟨m, hm, rfl⟩ := hu
      rw [Finset.mem_filter] at hm
      have hm_in := hm.2
      have hiu : i < perm.symm m := by
        by_contra! hle
        have hmon := monotone_comp_sort Ψ hle
        simp only [perm, Equiv.apply_symm_apply] at hmon
        linarith [hm_in.1]
      refine ⟨hiu, ?_⟩
      rw [comap_sort_adj_iff Ψ r hiu]
      simp only [perm, Equiv.apply_symm_apply]
      linarith [hm_in.2]
    have hcard_U : ℓ ≤ ((Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈
        Set.Ioo ((t : ℝ) * η) ((t : ℝ) * η + L_lo_fac * r)).image perm.symm).card := by
      rwa [Finset.card_image_of_injective _ perm.symm.injective]
    exact hcard_U.trans (by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub_U (Set.toFinite _))

private lemma greedy_interior_step_dichotomy {n ℓ : ℕ} (Ψ : Fin n → I)
    {r δ ε c₁_lo L_lo_fac : ℝ} (hr_pos : 0 < r) (hδ : 0 < δ) (hc₁_lo : 0 < c₁_lo)
    (hsum_lo : c₁_lo + L_lo_fac = 1) (hL_hi_lt : (1 + δ) * r < 1)
    (hM3 : (ℓ : ℝ) ≤ (ε / 4) * n * r) (H : SimpleGraph (Fin n))
    (hHG : H ≤ SimpleGraph.geometricGraph Ψ r)
    (hlo : ∀ t : ℕ, 1 ≤ t → (t : ℝ) * (c₁_lo * r) + L_lo_fac * r ≤ 1 →
      ℓ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioo ((t : ℝ) * (c₁_lo * r))
        ((t : ℝ) * (c₁_lo * r) + L_lo_fac * r)})
    (hhi_grid : ∀ t : ℕ, (t : ℝ) * (δ * r) + (1 + δ) * r ≤ 1 →
      (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc ((t : ℝ) * (δ * r))
        ((t : ℝ) * (δ * r) + (1 + δ) * r)} : ℝ) < (1 + ε / 4) * n * r)
    (hhi_right : (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 - (1 + δ) * r) 1} : ℝ) <
      (1 + ε / 4) * n * r)
    (hdeg : ∀ i : Fin n,
      min (ℓ + i.val : ℝ)
        (min ((1 + ε) * n * r)
          (((SimpleGraph.geometricGraph Ψ r).neighborSet (Tuple.sort Ψ i)).ncard : ℝ)) ≤
        ((H.neighborSet (Tuple.sort Ψ i)).ncard : ℝ)) :
    let perm := Tuple.sort Ψ
    let G' := (SimpleGraph.geometricGraph Ψ r).comap perm
    let H' := H.comap perm
    ∀ i : Fin n, 1 ≤ i.val → i.val < n - ℓ →
      ({w : Fin n | w < i ∧ G'.Adj w i}.ncard + ℓ ≤ (H'.neighborSet i).ncard) ∨
        ((∀ u : Fin n, G'.Adj i u → H'.Adj i u) ∧ ℓ ≤ {u : Fin n | i < u ∧ G'.Adj i u}.ncard) := by
  classical
  intro perm G' H' i _ hi_lt
  have hH'G' : H' ≤ G' := fun _ _ h ↦ hHG h
  have hi_deg := hdeg i
  rw [← comap_neighborSet_ncard_eq perm, ← comap_neighborSet_ncard_eq perm] at hi_deg
  rcases le_or_gt (ℓ + i.val : ℝ) (min ((1 + ε) * n * r) ((G'.neighborSet i).ncard : ℝ))
    with hcase1 | hcase2
  · rw [min_eq_left hcase1] at hi_deg
    left
    have hsub : {w : Fin n | w < i ∧ G'.Adj w i} ⊆
        ((Finset.univ.filter fun w : Fin n ↦ w < i : Finset (Fin n)) : Set (Fin n)) :=
      fun _ hw ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩)
    have hle_i := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
    rw [card_filter_lt_eq_val] at hle_i
    have hle_H : ℓ + i.val ≤ (H'.neighborSet i).ncard := by exact_mod_cast hi_deg
    omega
  · rw [min_eq_right hcase2.le] at hi_deg
    rcases le_or_gt ((1 + ε) * n * r) ((G'.neighborSet i).ncard : ℝ) with hcase2a | hcase2b
    · rw [min_eq_left hcase2a] at hi_deg
      left
      have hleft_lt := greedy_interior_left_lt_of_upperGrid Ψ hr_pos hδ hL_hi_lt hhi_grid
        hhi_right i
      have hsum_lt : ({w : Fin n | w < i ∧ G'.Adj w i}.ncard : ℝ) + ℓ < (1 + ε) * n * r := by
        linarith
      exact_mod_cast (hsum_lt.le.trans hi_deg)
    · rw [min_eq_right hcase2b.le] at hi_deg
      right
      have hset_eq : H'.neighborSet i = G'.neighborSet i :=
        Set.eq_of_subset_of_ncard_le (SimpleGraph.neighborSet_mono hH'G' i)
          (by exact_mod_cast hi_deg) (Set.toFinite _)
      refine ⟨fun u hu ↦ ?_,
        greedy_interior_right_full_of_lowerGrid Ψ hr_pos hc₁_lo hsum_lo hlo hi_lt⟩
      rwa [← SimpleGraph.mem_neighborSet, hset_eq, SimpleGraph.mem_neighborSet]

private lemma greedy_sub_regime_bounds {n ℓ : ℕ} {ε c δ ε' L_lo_fac L_hi_fac C r : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ12 : δ ≤ 1 / 12) (h12δ : 12 * δ ≤ ε) (h3δ : 3 * δ ≤ c)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hL_lo_def : L_lo_fac = 1 - ε' / 6)
    (hL_hi_def : L_hi_fac = 1 + δ) (hC : 0 < C)
    (hrn : C * Real.log n / n ≤ r)
    (hM : max (ℓ / (1 - ε' / 3)) (max (2 * ((ℓ + 1 : ℕ) : ℝ) / δ) (4 * ℓ / ε)) ≤ C * Real.log n)
    (hln : 0 < Real.log n) (hn1 : 1 ≤ n) (hrub : r ≤ 1 - c) :
    0 < r ∧ r ≤ 1 ∧ r ≤ 1 - 3 * δ ∧
      (ℓ : ℝ) ≤ (1 - ε' / 3) * n * r ∧
      ((ℓ + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n * (δ * r)) ∧
      (ℓ : ℝ) ≤ (ε / 4) * n * r ∧
      L_lo_fac * r ≤ 1 ∧ (1 + δ) * r < 1 ∧
      (1 + δ) * (n * (L_hi_fac * r)) ≤ (1 + ε / 4) * n * r := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hrn
  have hr1 : r ≤ 1 := hrub.trans (by linarith)
  have hr3 : r ≤ 1 - 3 * δ := hrub.trans (by linarith)
  have hnr : max (ℓ / (1 - ε' / 3)) (max (2 * ((ℓ + 1 : ℕ) : ℝ) / δ) (4 * ℓ / ε)) ≤ n * r := by
    have := mul_le_mul_of_nonneg_left hrn hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at this
    exact hM.trans this
  have hM1 : (ℓ : ℝ) ≤ (1 - ε' / 3) * n * r := by
    have hpos : 0 < 1 - ε' / 3 := by linarith
    have h1 : ℓ / (1 - ε' / 3) ≤ n * r := (le_max_left _ _).trans hnr
    calc
      (ℓ : ℝ) = (1 - ε' / 3) * (ℓ / (1 - ε' / 3)) := (mul_div_cancel₀ _ hpos.ne').symm
      _ ≤ (1 - ε' / 3) * (n * r) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = (1 - ε' / 3) * n * r := by ring
  have hM2 : ((ℓ + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n * (δ * r)) := by
    have h2 : 2 * ((ℓ + 1 : ℕ) : ℝ) / δ ≤ n * r :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hnr
    rw [div_le_iff₀ hδ] at h2; linarith
  have hM3 : (ℓ : ℝ) ≤ (ε / 4) * n * r := by
    have h3 : 4 * (ℓ : ℝ) / ε ≤ n * r :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hnr
    rw [div_le_iff₀ hε] at h3; linarith
  have hL_lo_ub : L_lo_fac * r ≤ 1 := by rw [hL_lo_def]; nlinarith
  have hL_hi_lt : (1 + δ) * r < 1 := by nlinarith
  have hmul_hi : (1 + δ) * (n * (L_hi_fac * r)) ≤ (1 + ε / 4) * n * r := by
    have hcoef : (1 + δ) * L_hi_fac ≤ 1 + ε / 4 := by
      rw [hL_hi_def]; nlinarith [mul_le_mul_of_nonneg_left hδ12 hδ.le]
    have hnr0 : 0 ≤ (n : ℝ) * r := mul_nonneg hn_pos.le hr_pos.le
    calc
      (1 + δ) * (n * (L_hi_fac * r)) = ((1 + δ) * L_hi_fac) * ((n : ℝ) * r) := by ring
      _ ≤ (1 + ε / 4) * ((n : ℝ) * r) := mul_le_mul_of_nonneg_right hcoef hnr0
      _ = (1 + ε / 4) * n * r := by ring
  exact ⟨hr_pos, hr1, hr3, hM1, hM2, hM3, hL_lo_ub, hL_hi_lt, hmul_hi⟩

/-! ### 2. Exported Greedy, Pósa, and Half-Degree Bridge Theorems -/

/-- **Sub-regime greedy local resilience core (`main.tex:134, 137`)**: for every `ε > 0`, `c > 0`,
and `1 ≤ ℓ`, there exists `C > 0` such that whenever `r n ≥ C * Real.log n / n` eventually, there
is a measurable bad event sequence `bad n` of probability tending to `0` outside which, whenever
`r n ≤ 1 - c` and `ℓ + 2 ≤ n`, every spanning subgraph `H ≤ G(n, r n)` whose sorted degrees satisfy
`min (ℓ + i) (min ((1 + ε) * n * r n) deg_G(perm i)) ≤ deg_H(perm i)` contains a spanning
`K_{2, ℓ}`-subdivision rooted at `perm 0` and `perm (n - 1)` (where `perm := Tuple.sort Ψ`). -/
theorem rgg_greedy_sub_regime_core {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, C * Real.log n / n ≤ r n) →
      ∃ (bad : ∀ n : ℕ, Set (Fin n → I)),
        (∀ n : ℕ, MeasurableSet (bad n)) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (uniformSampleMeasure (Fin n) (volume : Measure I)).real (bad n))
          Filter.atTop (nhds 0) ∧
        (∀ᶠ n : ℕ in Filter.atTop, ∀ Ψ ∉ bad n, r n ≤ 1 - c →
          let G := SimpleGraph.geometricGraph Ψ (r n)
          let perm := Tuple.sort Ψ
          ∀ (hn : ℓ + 2 ≤ n) (H : SimpleGraph (Fin n)),
            H ≤ G →
            (∀ i : Fin n,
              min ((ℓ + i.val : ℝ))
                (min ((1 + ε) * n * r n) (((G.neighborSet (perm i)).ncard : ℝ))) ≤
                ((H.neighborSet (perm i)).ncard : ℝ)) →
            H.IsRootedKTwoLSpanningSubdivision ℓ (perm ⟨0, by omega⟩) (perm ⟨n - 1, by omega⟩) ∧
            SimpleGraph.IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin ℓ)) H) := by
  let δ : ℝ := min (ε / 12) (min (1 / 12) (c / 3))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ12 : δ ≤ 1 / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have h12δ : 12 * δ ≤ ε := by have : δ ≤ ε / 12 := min_le_left _ _; linarith
  have h3δ : 3 * δ ≤ c := by
    have : δ ≤ c / 3 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  let c₁_lo : ℝ := ε' / 6
  let L_lo_fac : ℝ := 1 - ε' / 6
  let δ_lo : ℝ := (ε' / 6) / L_lo_fac
  let c₂_lo : ℝ := L_lo_fac * δ_lo ^ 2 / 2
  let L_hi_fac : ℝ := 1 + δ
  let c₂_hi : ℝ := L_hi_fac * δ ^ 2 / 3
  have hc₁_lo : 0 < c₁_lo := by positivity
  have hL_lo : 0 < L_lo_fac := by dsimp [L_lo_fac]; linarith
  have hδ_lo : 0 < δ_lo := div_pos hc₁_lo hL_lo
  have hc₂_lo : 0 < c₂_lo := by positivity
  have hL_hi : 0 < L_hi_fac := by dsimp [L_hi_fac]; linarith
  have hc₂_hi : 0 < c₂_hi := by positivity
  let C : ℝ := max (max (1 / c₁_lo) (2 / c₂_lo)) (max (1 / δ) (2 / c₂_hi))
  have hC1_lo : 1 ≤ c₁_lo * C :=
    (div_le_iff₀' hc₁_lo).mp ((le_max_left _ _).trans (le_max_left _ _))
  have hC2_lo : 2 ≤ c₂_lo * C :=
    (div_le_iff₀' hc₂_lo).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hC1_hi : 1 ≤ δ * C :=
    (div_le_iff₀' hδ).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hC2_hi : 2 ≤ c₂_hi * C :=
    (div_le_iff₀' hc₂_hi).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 0 < C := by nlinarith
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  obtain ⟨bad_lo, hm1, hz1, hs1⟩ := rgg_lowerGrid_Ioo_bad_exists hc₁_lo hL_lo hδ_lo.le
    hC1_lo hC2_lo r hr
  obtain ⟨bad_hi, hm2, hz2, hs2⟩ := rgg_upperGrid_Icc_bad_exists hδ hL_hi hδ.le
    (by linarith) hC1_hi hC2_hi r hr
  obtain ⟨bad_bd, hm3, hz3, hs3⟩ := greedy_boundary_intervals_bad_exists hδ hδ12 hC r hr
  let bad (n : ℕ) : Set (Fin n → I) := (bad_lo n ∪ bad_hi n) ∪ bad_bd n
  refine ⟨bad, fun n ↦ ((hm1 n).union (hm2 n)).union (hm3 n), ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hz1.add hz2).add hz3)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall fun n ↦ (measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl))
  · let M₀ : ℝ := max (ℓ / (1 - ε' / 3)) (max (2 * ((ℓ + 1 : ℕ) : ℝ) / δ) (4 * ℓ / ε))
    have hlog_big : ∀ᶠ n : ℕ in Filter.atTop, M₀ ≤ C * Real.log n :=
      ((Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hC).eventually_ge_atTop M₀
    have hlog_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    have hn1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    filter_upwards [hr, hlog_big, hlog_pos, hn1] with n hrn hM hln hn1 Ψ hΨ hrub
    obtain ⟨hr_pos, hr1, hr3, hM1, hM2, hM3, hL_lo_ub, hL_hi_lt, hmul_hi⟩ :=
      greedy_sub_regime_bounds hε hδ hδ12 h12δ h3δ hε'0 hε'1 rfl rfl hC hrn hM hln hn1 hrub
    have hbd_cnt := hs3 n Ψ (fun h ↦ hΨ (.inr h)) hr_pos hr1
    have hcnt_L : ℓ + 1 ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ico 0 (δ * r n)} :=
      by exact_mod_cast (hM2.trans_lt hbd_cnt.1).le
    have hcnt_R : ℓ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r n) 1} := by
      have hlt : (ℓ : ℝ) < #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioc (1 - δ * r n) 1} :=
        (by push_cast; linarith : (ℓ : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ)).trans_lt (hM2.trans_lt hbd_cnt.2)
      exact_mod_cast hlt.le
    have hhi_spec := hs2 n Ψ (fun h ↦ hΨ (.inl (.inr h))) hr_pos hL_hi_lt.le
    have hcnt_end : (#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 - (1 + δ) * r n) 1} : ℝ) <
        (1 + ε) * n * r n := by
      have h1 := hhi_spec.2.trans_le hmul_hi
      linarith
    dsimp only
    intro hn H hHG hdeg
    have hlo_ok : ∀ t : ℕ, 1 ≤ t → (t : ℝ) * (c₁_lo * r n) + L_lo_fac * r n ≤ 1 →
        ℓ ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Ioo ((t : ℝ) * (c₁_lo * r n))
          ((t : ℝ) * (c₁_lo * r n) + L_lo_fac * r n)} := fun t ht1 htub ↦ by
      have hcnt := hs1 n Ψ (fun h ↦ hΨ (.inl (.inl h))) hr_pos hL_lo_ub t ht1 htub
      have hprod : (1 - δ_lo) * (n * (L_lo_fac * r n)) = (1 - ε' / 3) * n * r n := by
        have h6 : 6 - ε' ≠ 0 := by linarith
        dsimp [δ_lo, L_lo_fac]; field_simp [hL_lo.ne', h6]; ring
      rw [hprod] at hcnt
      exact_mod_cast (hM1.trans_lt hcnt).le
    have hend := greedy_boundary_endpoints_ok hℓ hn Ψ hr_pos hr3 hδ hδ12 H hHG
      hcnt_L hcnt_R hcnt_end hdeg
    have hloc := greedy_interior_step_dichotomy Ψ hr_pos hδ hc₁_lo
      (by dsimp [c₁_lo, L_lo_fac]; ring) hL_hi_lt hM3 H hHG hlo_ok
      (fun t htub ↦ (hhi_spec.1 t htub).trans_le hmul_hi)
      (hhi_spec.2.trans_le hmul_hi) hdeg
    have hNeZero : NeZero n := ⟨by omega⟩
    have hsub_H' := greedyRun_isRootedKTwoLSpanningSubdivision
      (G := H.comap (Tuple.sort Ψ))
      (K := (SimpleGraph.geometricGraph Ψ (r n)).comap (Tuple.sort Ψ))
      (starts := greedyStarts (H.comap (Tuple.sort Ψ)) ℓ)
      hℓ hn (fun _ _ h ↦ hHG h)
      (hasLeftUmbrella_geometricGraph_comap_sort Ψ (r n))
      (greedyStarts_injective _ hend.1)
      (greedyStarts_of_val_eq_zero _ (j := ⟨0, hℓ⟩) rfl) hend.1
      (fun j hj ↦ greedyStarts_adj_zero _ hend.1 (Nat.pos_of_ne_zero hj))
      hend.2.2 hend.2.1 hloc
    have hsub_H : H.IsRootedKTwoLSpanningSubdivision ℓ
        (Tuple.sort Ψ ⟨0, by omega⟩) (Tuple.sort Ψ ⟨n - 1, by omega⟩) :=
      ((SimpleGraph.Iso.comap (Tuple.sort Ψ) H).isRootedKTwoLSpanningSubdivision_iff
        ℓ ⟨0, by omega⟩ ⟨n - 1, by omega⟩).mp hsub_H'
    exact ⟨hsub_H, hsub_H.isSpanningTopologicalMinor⟩

/-- **Large-radius Pósa criterion (`main.tex:137`)**: for `48 ≤ n`, `3 / 4 < r`, `1 < (1 + ε) * r`,
and sufficiently populated `[0, 3 / 4]` and `[1 / 4, 1]` subintervals, every spanning subgraph
`H ≤ G(n, r)` satisfying the strengthened greedy degree-sequence lower bound is Hamiltonian. -/
theorem rgg_posa_of_large_degree {n : ℕ} (hn : 48 ≤ n) (Ψ : Fin n → I)
    {r ε : ℝ} (hr34 : (3 : ℝ) / 4 < r) (h1r : 1 < (1 + ε) * r)
    (hcnt1 : (1 - 1 / 12 : ℝ) * (n * (3 / 4 : ℝ)) <
      #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (0 : ℝ) (3 / 4)})
    (hcnt2 : (1 - 1 / 12 : ℝ) * (n * (3 / 4 : ℝ)) <
      #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 1})
    (H : SimpleGraph (Fin n))
    (hdeg : ∀ i : Fin n,
      min (2 + i.val : ℝ)
        (min ((1 + ε) * n * r)
          (((SimpleGraph.geometricGraph Ψ r).neighborSet (Tuple.sort Ψ i)).ncard : ℝ)) ≤
        ((H.neighborSet (Tuple.sort Ψ i)).ncard : ℝ)) :
    H.IsHamiltonian := by
  classical
  let G := SimpleGraph.geometricGraph Ψ r
  let perm := Tuple.sort Ψ
  have hdeg_G : ∀ v : Fin n, (2 / 3 : ℝ) * n ≤ (G.neighborSet v).ncard := fun v ↦ by
    have hge_s : ∀ {a b : ℝ}, (1 - 1 / 12 : ℝ) * (n * (3 / 4 : ℝ)) <
        #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} →
        (∀ m : Fin n, (Ψ m : ℝ) ∈ Set.Icc a b → |(Ψ m : ℝ) - (Ψ v : ℝ)| ≤ 3 / 4) →
        (2 / 3 : ℝ) * n ≤ (G.neighborSet v).ncard := fun {a b} hcnt hball ↦ by
      let S := (Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Icc a b).erase v
      have hsub_N : (S : Set (Fin n)) ⊆ G.neighborSet v := fun w hw ↦ by
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hw
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.geometricGraph_adj, Subtype.dist_eq,
          Real.dist_eq, abs_sub_comm]
        exact ⟨hw.1.symm, (hball w hw.2.2).trans hr34.le⟩
      have hnc : S.card ≤ (G.neighborSet v).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_N (Set.toFinite _)
      have h2 := Finset.pred_card_le_card_erase (s :=
        Finset.univ.filter fun m : Fin n ↦ (Ψ m : ℝ) ∈ Set.Icc a b) (a := v)
      have hn_r : (48 : ℝ) ≤ n := by exact_mod_cast hn
      have h2r : ((#{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} : ℕ) : ℝ) - 1 ≤ S.card := by
        have hpos : (0 : ℝ) < #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} := by linarith
        have hc1 : 1 ≤ #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} :=
          Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.cast_zero] at hpos; exact lt_irrefl 0 hpos
        exact_mod_cast (by omega : #{m : Fin n | (Ψ m : ℝ) ∈ Set.Icc a b} - 1 ≤ S.card)
      have hnc_r : (S.card : ℝ) ≤ (G.neighborSet v).ncard := by exact_mod_cast hnc
      linarith
    rcases le_total (Ψ v : ℝ) (1 / 2) with hv12 | hv12
    · exact hge_s hcnt1 fun m hm ↦
        abs_sub_le_iff.mpr ⟨by linarith [hv12, hm.1, hm.2, (Ψ v).2.1],
          by linarith [hv12, hm.1, hm.2, (Ψ v).2.1]⟩
    · exact hge_s hcnt2 fun m hm ↦
        abs_sub_le_iff.mpr ⟨by linarith [hv12, hm.2, (Ψ v).2.2, hm.1],
          by linarith [hv12, hm.2, (Ψ v).2.2, hm.1]⟩
  have hH_lb : ∀ i : Fin n, min (2 + i.val : ℝ) ((2 / 3 : ℝ) * n) ≤ (H.degree (perm i) : ℝ) := by
    intro i
    rw [← SimpleGraph.ncard_neighborSet]
    have h1 : min (2 + i.val : ℝ) ((2 / 3 : ℝ) * n) ≤
        min (2 + i.val : ℝ) (min ((1 + ε) * n * r) ((G.neighborSet (perm i)).ncard : ℝ)) := by
      refine min_le_min le_rfl (le_min ?_ (hdeg_G (perm i)))
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc
        (2 / 3 : ℝ) * n ≤ n := by linarith
        _ ≤ (1 + ε) * r * n := by nlinarith
        _ = (1 + ε) * n * r := by ring
    exact h1.trans (hdeg i)
  let τ : Fin n ≃ Fin n := Tuple.sort (fun v : Fin n ↦ H.degree v)
  have hmono : Monotone fun k : Fin n ↦ H.degree (τ k) :=
    Tuple.monotone_sort (fun v : Fin n ↦ H.degree v)
  have hposa : ∀ k : Fin n, 2 * (k.val + 1) ≤ n - 1 → k.val + 2 ≤ H.degree (τ k) := fun k hk ↦ by
    by_contra! hlt
    have hk_bd : (k.val + 2 : ℝ) ≤ (2 / 3 : ℝ) * n := by
      have hk1 : 2 * (k.val + 1) + 1 ≤ n := by omega
      have : 2 * ((k.val : ℝ) + 1) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
      have hn_r : (48 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    let A := Finset.univ.filter fun j : Fin n ↦ j ≤ k
    let B := Finset.univ.filter fun i : Fin n ↦ i.val < k.val
    have himg : (A.image (fun j ↦ perm.symm (τ j))) ⊆ B := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hdeg_j : H.degree (perm (perm.symm (τ j))) < k.val + 2 := by
        rw [perm.apply_symm_apply]; exact (hmono hj.2).trans_lt hlt
      have hdeg_r : (H.degree (perm (perm.symm (τ j))) : ℝ) < k.val + 2 := by
        exact_mod_cast hdeg_j
      have hlb := hH_lb (perm.symm (τ j))
      have hle_case :
          (2 + (perm.symm (τ j)).val : ℝ) ≤ (H.degree (perm (perm.symm (τ j))) : ℝ) := by
        rcases le_total (2 + (perm.symm (τ j)).val : ℝ) ((2 / 3 : ℝ) * n) with h1 | h1
        · rwa [min_eq_left h1] at hlb
        · rw [min_eq_right h1] at hlb; linarith
      have hlt_r : ((perm.symm (τ j)).val : ℝ) < k.val := by linarith
      exact_mod_cast hlt_r
    have hcardA : A.card = k.val + 1 := by
      have : A.card = Fintype.card (Fin (k.val + 1)) := by
        refine Finset.card_bij (fun j hj ↦ ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ ↦ ⟨⟨x.val, by have := x.isLt; have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by
              have := x.isLt; omega)⟩, rfl⟩)
      simpa using this
    have hcardB : B.card = k.val := card_filter_lt_eq_val k
    have hinj : Function.Injective (fun j ↦ perm.symm (τ j)) :=
      perm.symm.injective.comp τ.injective
    have hle_card := (Finset.card_image_of_injective A hinj).symm.trans_le
      (Finset.card_le_card himg)
    omega
  refine SimpleGraph.isHamiltonian_of_posa τ (by omega : 3 ≤ n) hmono
    (fun k hk ↦ hposa k hk.le) fun k hk ↦ ?_
  have hle_k : k ≤ ⟨k.val + 1, SimpleGraph.val_add_one_lt_of_two_mul_eq_sub_one hk⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_succ _)
  exact (hposa k hk.le).trans (hmono hle_k)

private lemma half_degree_floor_bounds {n : ℕ} {ε η r : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη12 : η ≤ 1 / 2) (hη_eps : (1 + ε) * η ≤ ε) (hnr_6 : 6 / η ≤ (n : ℝ) * r)
    (hnr_16 : 16 / ε ≤ (n : ℝ) * r) :
    let k₁ : ℕ := ⌊(1 - η / 3) * n * r⌋₊
    let k₂ : ℕ := ⌊(1 + η / 3) * n * r⌋₊
    k₁ ≤ k₂ ∧ 2 ≤ k₂ ∧ 8 / ε ≤ (k₂ : ℝ) ∧ (1 + ε / 2) * (k₂ : ℝ) ≤ (1 + 2 * ε) * (k₁ : ℝ) := by
  intro k₁ k₂
  have hnr_pos : 0 < (n : ℝ) * r := lt_of_lt_of_le (by positivity) hnr_6
  have hk₁_lb : (1 - η / 2) * ((n : ℝ) * r) ≤ k₁ := by
    have h1 : (1 - η / 3) * ((n : ℝ) * r) - 1 ≤ k₁ := by
      have hfl := Nat.lt_floor_add_one ((1 - η / 3) * n * r)
      have heq : (1 - η / 3) * n * r = (1 - η / 3) * ((n : ℝ) * r) := by ring
      linarith
    have h2 : 1 ≤ (η / 6) * ((n : ℝ) * r) := by
      have := mul_le_mul_of_nonneg_left hnr_6 (by positivity : 0 ≤ η / 6)
      have heq : η / 6 * (6 / η) = 1 := by field_simp [hη.ne']
      linarith
    linarith
  have hk₁_ge2 : 2 ≤ k₁ := by
    have h56 : (5 : ℝ) / 6 ≤ 1 - η / 3 := by linarith
    have h12_div : (12 : ℝ) ≤ 6 / η := (le_div_iff₀ hη).mpr (by linarith)
    have h10 : 10 ≤ (1 - η / 3) * ((n : ℝ) * r) := by
      have hmul : (5 / 6 : ℝ) * 12 ≤ (1 - η / 3) * ((n : ℝ) * r) :=
        mul_le_mul h56 (h12_div.trans hnr_6) (by norm_num) (by linarith)
      linarith
    exact Nat.le_floor (by rw [mul_assoc]; linarith)
  have hk₁_le_k₂ : k₁ ≤ k₂ := Nat.floor_mono (by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hnr_pos.le)
  have hk₂_ge2 : 2 ≤ k₂ := hk₁_ge2.trans hk₁_le_k₂
  have hk₂_ub : (k₂ : ℝ) ≤ (1 + η / 3) * ((n : ℝ) * r) := by
    rw [← mul_assoc]
    exact Nat.floor_le (by rw [mul_assoc]; exact mul_nonneg (by linarith) hnr_pos.le)
  have hk₂_lb : 8 / ε ≤ k₂ := by
    have h34 : (3 : ℝ) / 4 ≤ 1 - η / 2 := by linarith
    have hmul : (3 / 4 : ℝ) * (16 / ε) ≤ (1 - η / 2) * ((n : ℝ) * r) :=
      mul_le_mul h34 hnr_16 (by positivity) (by linarith)
    have h8_12 : 8 / ε ≤ (3 / 4 : ℝ) * (16 / ε) := by
      have : (3 / 4 : ℝ) * (16 / ε) = 12 / ε := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) hε.le
    exact (h8_12.trans (hmul.trans hk₁_lb)).trans (by exact_mod_cast hk₁_le_k₂)
  have hcoef_k : (1 + ε / 2) * (k₂ : ℝ) ≤ (1 + 2 * ε) * (k₁ : ℝ) := by
    have hpoly : (1 + η / 3) + ε ≤ (1 + 2 * ε) * (1 - η / 2) := by nlinarith
    have hmul1 : (1 + η / 3) * ((n : ℝ) * r) + ε * ((n : ℝ) * r) ≤
        (1 + 2 * ε) * ((1 - η / 2) * ((n : ℝ) * r)) := by
      have := mul_le_mul_of_nonneg_right hpoly hnr_pos.le
      linarith
    have hmul2 : (1 + 2 * ε) * ((1 - η / 2) * ((n : ℝ) * r)) ≤ (1 + 2 * ε) * (k₁ : ℝ) :=
      mul_le_mul_of_nonneg_left hk₁_lb (by positivity)
    have hε_nr : (ε / 2) * (k₂ : ℝ) ≤ ε * ((n : ℝ) * r) := by
      have hk2_76 : (k₂ : ℝ) ≤ (7 / 6 : ℝ) * ((n : ℝ) * r) :=
        hk₂_ub.trans (mul_le_mul_of_nonneg_right (by linarith) hnr_pos.le)
      nlinarith
    linarith
  exact ⟨hk₁_le_k₂, hk₂_ge2, hk₂_lb, hcoef_k⟩

private lemma half_degree_pathPower_of_sandwich {n : ℕ} (hn4 : 4 ≤ n)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη12 : η ≤ 1 / 2) (hη_eps : (1 + ε) * η ≤ ε)
    (Ψ : Fin n → I) {r : ℝ} (hnr_6 : 6 / η ≤ (n : ℝ) * r)
    (hnr_16 : 16 / ε ≤ (n : ℝ) * r) (hn_eps : 8 / ε + 1 ≤ (n : ℝ))
    (hsand : let perm := Tuple.sort Ψ
      (SimpleGraph.pathGraph n).graphPower ⌊(1 - η / 3) * n * r⌋₊ ≤
        (SimpleGraph.geometricGraph Ψ r).comap perm ∧
      (SimpleGraph.geometricGraph Ψ r).comap perm ≤
        (SimpleGraph.pathGraph n).graphPower ⌊(1 + η / 3) * n * r⌋₊)
    (H : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n,
      (1 / 2 + ε) * (((SimpleGraph.geometricGraph Ψ r).neighborSet v).ncard : ℝ) ≤
        ((H.neighborSet v).ncard : ℝ)) :
    2 ≤ ⌊(1 + η / 3) * n * r⌋₊ ∧
      ∀ i : Fin n,
        (((SimpleGraph.pathGraph n).graphPower ⌊(1 + η / 3) * n * r⌋₊).neighborSet i).ncard + 4 ≤
          2 * ((H.comap (Tuple.sort Ψ)).neighborSet i).ncard := by
  let perm := Tuple.sort Ψ
  let k₁ : ℕ := ⌊(1 - η / 3) * n * r⌋₊
  let k₂ : ℕ := ⌊(1 + η / 3) * n * r⌋₊
  obtain ⟨hk₁_le_k₂, hk₂_ge2, hk₂_lb, hcoef_k⟩ :=
    half_degree_floor_bounds hε hη hη12 hη_eps hnr_6 hnr_16
  have hk₂_pos : 0 < k₂ := by omega
  refine ⟨hk₂_ge2, fun i ↦ ?_⟩
  let H' := H.comap perm
  have hP1_le_G : ((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i ⊆
      ((SimpleGraph.geometricGraph Ψ r).comap perm).neighborSet i :=
    SimpleGraph.neighborSet_mono hsand.1 i
  have hd1 : (((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i).ncard ≤
      ((SimpleGraph.geometricGraph Ψ r).neighborSet (perm i)).ncard := by
    rw [← comap_neighborSet_ncard_eq perm]
    exact Set.ncard_le_ncard hP1_le_G (Set.toFinite _)
  have hdH : (1 / 2 + ε) *
      ((((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i).ncard : ℝ) ≤
      (H'.neighborSet i).ncard := by
    rw [comap_neighborSet_ncard_eq perm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hd1) (by positivity)).trans (hdeg (perm i))
  have hnat_ratio :
      k₁ * (((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard ≤
        k₂ * (((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i).ncard := by
    rw [SimpleGraph.ncard_neighborSet_graphPower_pathGraph,
      SimpleGraph.ncard_neighborSet_graphPower_pathGraph]
    have h1 := mul_min_le_min_mul k₁ k₂ i.val hk₁_le_k₂
    have h2 := mul_min_le_min_mul k₁ k₂ (n - 1 - i.val) hk₁_le_k₂
    linarith
  have hreal_ratio :
      (k₁ : ℝ) * ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) ≤
        (k₂ : ℝ) * ((((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i).ncard : ℝ) := by
    exact_mod_cast hnat_ratio
  have hk2_H :
      (1 + ε / 2) * (k₂ : ℝ) *
        ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) ≤
        2 * (k₂ : ℝ) * (H'.neighborSet i).ncard := by
    have h1 : (1 + ε / 2) * (k₂ : ℝ) *
        ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) ≤
        (1 + 2 * ε) * (k₁ : ℝ) *
        ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_k (Nat.cast_nonneg _)
    have h2 : (1 + 2 * ε) * (k₁ : ℝ) *
        ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) ≤
        (1 + 2 * ε) * (k₂ : ℝ) *
        ((((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i).ncard : ℝ) := by
      have : (1 + 2 * ε) * ((k₁ : ℝ) *
          ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ)) ≤
          (1 + 2 * ε) * ((k₂ : ℝ) *
          ((((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal_ratio (by positivity)
      linarith
    have h3 : (1 + 2 * ε) * (k₂ : ℝ) *
        ((((SimpleGraph.pathGraph n).graphPower k₁).neighborSet i).ncard : ℝ) ≤
        2 * (k₂ : ℝ) * (H'.neighborSet i).ncard := by
      have hk2_nn : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
      nlinarith
    exact h1.trans (h2.trans h3)
  have hk2_pos_r : (0 : ℝ) < k₂ := by exact_mod_cast hk₂_pos
  have hdiv : (1 + ε / 2) *
      ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) ≤
      2 * (H'.neighborSet i).ncard := by
    nlinarith
  have hdeg_min : min ((n - 1 : ℕ) : ℝ) (k₂ : ℝ) ≤
      ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) := by
    rw [SimpleGraph.ncard_neighborSet_graphPower_pathGraph]
    have hi_lt : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
    have hnat : min (n - 1) k₂ ≤ min i.val k₂ + min (n - 1 - i.val) k₂ := by omega
    exact_mod_cast hnat
  have hn1 : 1 ≤ n := by omega
  have hn1_ge : 8 / ε ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1]
    linarith
  have h8eps : 8 / ε ≤ ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) :=
    (le_min hn1_ge hk₂_lb).trans hdeg_min
  have h4 : (4 : ℝ) ≤ (ε / 2) *
      ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) := by
    have := mul_le_mul_of_nonneg_left h8eps (by positivity : 0 ≤ ε / 2)
    have heq : ε / 2 * (8 / ε) = 4 := by field_simp [hε.ne']; norm_num
    linarith
  have hreal : ((((SimpleGraph.pathGraph n).graphPower k₂).neighborSet i).ncard : ℝ) + 4 ≤
      2 * (H'.neighborSet i).ncard := by linarith
  exact_mod_cast hreal

/-- **Deterministic half-degree conjecture reduction (`main.tex:148`)**: assuming
`SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture`, any spanning subgraph `H ≤ G(n, r)` on
`n ≥ 4` vertices satisfying `(1 / 2 + ε) * deg_G(v) ≤ deg_H(v)` is Hamiltonian whenever
`G(n, r).comap (Tuple.sort Ψ)` is sandwiched between `(1 ± η / 3) * n * r` path powers with
`6 / η ≤ n * r`, `16 / ε ≤ n * r`, `8 / ε + 1 ≤ n`, `η ≤ 1 / 2`, and `(1 + ε) * η ≤ ε`. -/
theorem rgg_isHamiltonian_of_half_degree_ge_of_sandwich
    (hconj : SimpleGraph.PathPowerHalfDegreeHamiltonianConjecture)
    {n : ℕ} (hn4 : 4 ≤ n) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη12 : η ≤ 1 / 2)
    (hη_eps : (1 + ε) * η ≤ ε) (Ψ : Fin n → I) {r : ℝ}
    (hnr_6 : 6 / η ≤ (n : ℝ) * r) (hnr_16 : 16 / ε ≤ (n : ℝ) * r) (hn_eps : 8 / ε + 1 ≤ (n : ℝ))
    (hsand : let perm := Tuple.sort Ψ
      (SimpleGraph.pathGraph n).graphPower ⌊(1 - η / 3) * n * r⌋₊ ≤
        (SimpleGraph.geometricGraph Ψ r).comap perm ∧
      (SimpleGraph.geometricGraph Ψ r).comap perm ≤
        (SimpleGraph.pathGraph n).graphPower ⌊(1 + η / 3) * n * r⌋₊)
    (H : SimpleGraph (Fin n)) (hHG : H ≤ SimpleGraph.geometricGraph Ψ r)
    (hdeg : ∀ v : Fin n,
      (1 / 2 + ε) * (((SimpleGraph.geometricGraph Ψ r).neighborSet v).ncard : ℝ) ≤
        ((H.neighborSet v).ncard : ℝ)) :
    H.IsHamiltonian := by
  let perm := Tuple.sort Ψ
  let H' := H.comap perm
  have hH'P : H' ≤ (SimpleGraph.pathGraph n).graphPower ⌊(1 + η / 3) * n * r⌋₊ :=
    fun _ _ h ↦ hsand.2 (hHG h)
  obtain ⟨hk₂_ge2, hdeg_half⟩ := half_degree_pathPower_of_sandwich hn4 hε hη hη12 hη_eps
    Ψ hnr_6 hnr_16 hn_eps hsand H hdeg
  have hH'_ham : H'.IsHamiltonian := hconj hn4 hk₂_ge2 H' hH'P hdeg_half
  intro hne1
  have hne1' : Fintype.card (Fin n) ≠ 1 := hne1
  obtain ⟨a, p, hp⟩ := hH'_ham hne1'
  let hiso : H' ≃g H := SimpleGraph.Iso.comap perm H
  exact ⟨hiso a, p.map hiso.toHom, hp.map hiso.bijective⟩

end Papers.arxiv_2407_05889
