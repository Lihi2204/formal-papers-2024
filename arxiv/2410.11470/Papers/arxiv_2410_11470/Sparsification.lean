module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Sparsification and Partial Cover Claims (`sec:bicriteria`, `sec:analysis-20-apprx`, App.B)

This module proves:
* Claim `cl:bicri` (triangle inequality for `clusterCost`),
* Lemma `lem:OptU-compare-to-OptV` (Appendix B: `Opt_k(W) ≤ 2 * Opt_k(V)` for `W ⊆ V`),
* Theorem `thm:black box sparse` (black-box composition of an $(\alpha_S, \beta)$-sparsifier with a
  dynamic $\alpha_A$-approximation $k$-center algorithm, for both worst-case and amortized bounds),
* Claims `claim:mu-to-opt`, `claim:subset-opt-to-full-opt`, and `claim:OldHalf-to-NewFull` on the
  partial cover diameter $\mu_k^\beta(W)$, plus the symmetric-difference bound
  `muCover_lazy_updates` used in Appendix C.

## Main results

* `clusterCost_triangle`: Claim `cl:bicri` — `cl(S, V) ≤ cl(U, V) + cl(S, U)`.
* `optKCenter_subset_le_two_mul`: Lemma `lem:OptU-compare-to-OptV` — `Opt_k(W) ≤ 2 * Opt_k(V)`.
* `black_box_sparsification_approx`, `black_box_sparsification_composed`:
  Theorem `thm:black box sparse`.
* `muCover_one_le_two_mul_optKCenter`: Claim `claim:mu-to-opt`.
* `muCover_one_mono`: Claim `claim:subset-opt-to-full-opt`.
* `muCover_half_le_muCover_one_of_symmDiff`: Claim `claim:OldHalf-to-NewFull`.
* `muCover_lazy_updates`: `(muCover (k + s) 1 W : ℝ≥0∞) ≤ 2 * optKCenter k W'` when
  `|W ∆ W'| ≤ s`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

section SparsificationCore

variable {V : Type*} [PseudoMetricSpace V]

/-- **Claim `cl:bicri`** (Section 3.1): For any finite subsets `S, U, W`,
`cl(S, W) ≤ cl(U, W) + cl(S, U)`. -/
theorem clusterCost_triangle (S U W : Finset V) :
    clusterCost S W ≤ clusterCost U W + clusterCost S U := by
  by_cases hW : W.Nonempty
  · by_cases hU : U.Nonempty
    · by_cases hS : S.Nonempty
      · rw [clusterCost_le_iff]
        intro x hx
        obtain ⟨y', hy'U, hy'eq⟩ := exists_mem_eq_pointDist hU x
        obtain ⟨yStar, hyStarS, hyStareq⟩ := exists_mem_eq_pointDist hS y'
        calc pointDist S x
            ≤ (nndist x yStar : ℝ≥0∞) := pointDist_le_of_mem hyStarS
          _ ≤ ((nndist x y' + nndist y' yStar : ℝ≥0) : ℝ≥0∞) :=
              ENNReal.coe_le_coe.2 (nndist_triangle x y' yStar)
          _ = (nndist x y' : ℝ≥0∞) + (nndist y' yStar : ℝ≥0∞) := ENNReal.coe_add _ _
          _ = pointDist U x + pointDist S y' := by rw [hy'eq, hyStareq]
          _ ≤ clusterCost U W + clusterCost S U :=
              add_le_add (pointDist_le_clusterCost hx) (pointDist_le_clusterCost hy'U)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS, clusterCost_empty_left hU, add_top]
        exact le_top
    · rw [Finset.not_nonempty_iff_eq_empty.1 hU, clusterCost_empty_left hW, top_add]
      exact le_top
  · rw [Finset.not_nonempty_iff_eq_empty.1 hW, clusterCost_empty_right]
    exact bot_le

/-- **Lemma `lem:OptU-compare-to-OptV`** (Appendix B): For any metric space `V`, integer `k ≥ 1`,
and `W ⊆ V`, we have `Opt_k(W) ≤ 2 * Opt_k(V)`. -/
theorem optKCenter_subset_le_two_mul {k : ℕ} (hk : 1 ≤ k) {W Vset : Finset V} (hWV : W ⊆ Vset) :
    optKCenter k W ≤ 2 * optKCenter k Vset := by
  classical
  by_cases hW : W.Nonempty
  · have hV : Vset.Nonempty := hW.mono hWV
    obtain ⟨Ustar, hUsub, hUcard, hUeq⟩ := exists_optKCenter k Vset
    have hUopt_lt : optKCenter k Vset < ⊤ := optKCenter_lt_top hk Vset
    have hUne : Ustar.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, clusterCost_empty_left hV] at hUeq
      exact hUopt_lt.ne hUeq.symm
    let proj : V → V := fun u => (exists_mem_eq_pointDist hW u).choose
    have hproj_mem : ∀ u, proj u ∈ W := fun u => (exists_mem_eq_pointDist hW u).choose_spec.1
    have hproj_dist : ∀ u, (nndist u (proj u) : ℝ≥0∞) = pointDist W u :=
      fun u => (exists_mem_eq_pointDist hW u).choose_spec.2
    let S : Finset V := Ustar.image proj
    have hSW : S ⊆ W := by
      intro s hs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hs
      exact hproj_mem u
    have hScard : S.card ≤ k := (Finset.card_image_le).trans hUcard
    refine (optKCenter_le_clusterCost hSW hScard).trans ?_
    rw [← hUeq, clusterCost_le_iff]
    intro x hxW
    have hxV : x ∈ Vset := hWV hxW
    obtain ⟨u, huU, hueq⟩ := exists_mem_eq_pointDist hUne x
    have hpu_le : (nndist u (proj u) : ℝ≥0∞) ≤ (nndist x u : ℝ≥0∞) := by
      rw [hproj_dist u, nndist_comm x u]
      exact pointDist_le_of_mem hxW
    calc pointDist S x
        ≤ (nndist x (proj u) : ℝ≥0∞) := pointDist_le_of_mem (Finset.mem_image_of_mem proj huU)
      _ ≤ ((nndist x u + nndist u (proj u) : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 (nndist_triangle x u (proj u))
      _ = (nndist x u : ℝ≥0∞) + (nndist u (proj u) : ℝ≥0∞) := ENNReal.coe_add _ _
      _ ≤ (nndist x u : ℝ≥0∞) + (nndist x u : ℝ≥0∞) := add_le_add le_rfl hpu_le
      _ = 2 * (nndist x u : ℝ≥0∞) := (two_mul _).symm
      _ = 2 * pointDist Ustar x := by rw [hueq]
      _ ≤ 2 * clusterCost Ustar Vset :=
          mul_le_mul_of_nonneg_left (pointDist_le_clusterCost hxV) bot_le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hW, optKCenter_empty]
    exact bot_le

/-- **Approximation composition in Theorem `thm:black box sparse`** (Section 3.1): If `U ⊆ W` is
an `α_S`-approximate bicriteria solution on `W` and `S ⊆ U` is an `α_A`-approximate solution on
`U`, then `cl(S, W) ≤ (α_S + 2 * α_A) * Opt_k(W)`. -/
theorem black_box_sparsification_approx {k : ℕ} (hk : 1 ≤ k) {αS αA : ℝ≥0} {S U W : Finset V}
    (hUW : U ⊆ W) (hU : clusterCost U W ≤ (αS : ℝ≥0∞) * optKCenter k W)
    (hS : clusterCost S U ≤ (αA : ℝ≥0∞) * optKCenter k U) :
    clusterCost S W ≤ ((αS + 2 * αA : ℝ≥0) : ℝ≥0∞) * optKCenter k W := by
  have hsub := optKCenter_subset_le_two_mul hk hUW
  calc clusterCost S W
      ≤ clusterCost U W + clusterCost S U := clusterCost_triangle S U W
    _ ≤ (αS : ℝ≥0∞) * optKCenter k W + (αA : ℝ≥0∞) * optKCenter k U := add_le_add hU hS
    _ ≤ (αS : ℝ≥0∞) * optKCenter k W + (αA : ℝ≥0∞) * (2 * optKCenter k W) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub bot_le)
    _ = ((αS + 2 * αA : ℝ≥0) : ℝ≥0∞) * optKCenter k W := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, add_mul]
        congr 1
        ring

/-- **Theorem `thm:black box sparse` (Worst-case and amortized resource composition)**:
Given a sequence of `T` updates on `V` handled by an `(α_S, β)`-sparsifier producing intermediate
subsets `U_t ⊆ V_t` with step update times `tS t` and step recourses `rS t`, composed with an
inner `α_A`-approximate dynamic `k`-center algorithm with per-update time `TA` and per-update
recourse `RA`, the composed algorithm maintains an `(α_S + 2 * α_A)`-approximate solution at every
step, with amortized update time `≤ TS_avg + RS_avg * TA` and amortized recourse
`≤ RS_avg * RA`. -/
theorem black_box_sparsification_composed {k T : ℕ} (hk : 1 ≤ k) {αS αA : ℝ≥0}
    (Vseq Useq Sseq : Fin (T + 1) → Finset V)
    (hUW : ∀ t, Useq t ⊆ Vseq t)
    (happroxS : ∀ t, clusterCost (Useq t) (Vseq t) ≤ (αS : ℝ≥0∞) * optKCenter k (Vseq t))
    (happroxA : ∀ t, clusterCost (Sseq t) (Useq t) ≤ (αA : ℝ≥0∞) * optKCenter k (Useq t))
    (tS rS tComp rComp : Fin T → ℝ) (TA RA TS_avg RS_avg : ℝ)
    (hTA : 0 ≤ TA) (hRA : 0 ≤ RA)
    (htComp : ∀ t, tComp t ≤ tS t + rS t * TA)
    (hrComp : ∀ t, rComp t ≤ rS t * RA)
    (hTS_sum : ∑ t : Fin T, tS t ≤ (T : ℝ) * TS_avg)
    (hRS_sum : ∑ t : Fin T, rS t ≤ (T : ℝ) * RS_avg) :
    (∀ t, clusterCost (Sseq t) (Vseq t) ≤ ((αS + 2 * αA : ℝ≥0) : ℝ≥0∞) * optKCenter k (Vseq t)) ∧
    (∑ t : Fin T, tComp t ≤ (T : ℝ) * (TS_avg + RS_avg * TA)) ∧
    (∑ t : Fin T, rComp t ≤ (T : ℝ) * (RS_avg * RA)) := by
  refine ⟨fun t => black_box_sparsification_approx hk (hUW t) (happroxS t) (happroxA t), ?_, ?_⟩
  · calc ∑ t : Fin T, tComp t
        ≤ ∑ t : Fin T, (tS t + rS t * TA) := Finset.sum_le_sum fun t _ => htComp t
      _ = (∑ t : Fin T, tS t) + (∑ t : Fin T, rS t) * TA := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (T : ℝ) * TS_avg + ((T : ℝ) * RS_avg) * TA :=
          add_le_add hTS_sum (mul_le_mul_of_nonneg_right hRS_sum hTA)
      _ = (T : ℝ) * (TS_avg + RS_avg * TA) := by ring
  · calc ∑ t : Fin T, rComp t
        ≤ ∑ t : Fin T, (rS t * RA) := Finset.sum_le_sum fun t _ => hrComp t
      _ = (∑ t : Fin T, rS t) * RA := by rw [← Finset.sum_mul]
      _ ≤ ((T : ℝ) * RS_avg) * RA := mul_le_mul_of_nonneg_right hRS_sum hRA
      _ = (T : ℝ) * (RS_avg * RA) := by ring

end SparsificationCore

section MuCoverClaims

variable {V : Type*} [PseudoMetricSpace V]

/-- **Claim `claim:mu-to-opt`** (Section 3.3.1): For any `k ≥ 1` and finite `W`,
`μ_k^1(W) ≤ 2 * Opt_k(W)`. -/
theorem muCover_one_le_two_mul_optKCenter {k : ℕ} (hk : 1 ≤ k) (W : Finset V) :
    (muCover k 1 W : ℝ≥0∞) ≤ 2 * optKCenter k W := by
  classical
  by_cases hW : W.Nonempty
  · obtain ⟨Sstar, hSsub, hScard, hSeq⟩ := exists_optKCenter k W
    have hopt_lt : optKCenter k W < ⊤ := optKCenter_lt_top hk W
    have hSne : Sstar.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, clusterCost_empty_left hW] at hSeq
      exact hopt_lt.ne hSeq.symm
    obtain ⟨r, hr⟩ := exists_clusterCost_eq_coe (W := W) hSne
    have hopt_eq : optKCenter k W = (r : ℝ≥0∞) := hSeq.symm.trans hr
    rw [hopt_eq, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    let slist := Sstar.toList
    have hslen : slist.length ≤ k := by simpa [slist] using hScard
    let centerOf : Fin k → Option V := fun i => slist[i.1]?
    have hex_idx : ∀ x ∈ W, ∃ i : Fin k, ∃ c : V, centerOf i = some c ∧ nndist x c ≤ r := by
      intro x hx
      obtain ⟨c, hcS, hxc⟩ := clusterCost_le_coe_iff.1 hr.le x hx
      have hcl : c ∈ slist := Finset.mem_toList.2 hcS
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hcl
      refine ⟨⟨idx, hidx.trans_le hslen⟩, c, ?_, hxc⟩
      change slist[idx]? = some c
      rw [List.getElem?_eq_getElem hidx, hget]
    let assign : V → Fin k := fun x =>
      if hx : x ∈ W then (hex_idx x hx).choose else ⟨0, hk⟩
    let C : Fin k → Finset V := fun i => W.filter fun x => assign x = i
    have hC : IsPartialCover k 1 W C := by
      refine ⟨fun i => Finset.filter_subset _ W, ?_, ?_⟩
      · intro i j hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        exact hij ((Finset.mem_filter.1 hxi).2.symm.trans (Finset.mem_filter.1 hxj).2)
      · have hbiUnion : Finset.univ.biUnion C = W := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
          exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨assign x, hx, rfl⟩⟩
        have hcard_sum : ∑ i : Fin k, (C i).card = W.card := by
          rw [← Finset.card_biUnion (fun i _ j _ hij => by
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxi hxj
            exact hij ((Finset.mem_filter.1 hxi).2.symm.trans (Finset.mem_filter.1 hxj).2)),
            hbiUnion]
        rw [← Nat.cast_sum, hcard_sum]
        simp
    refine (muCover_le_iff hk le_rfl).2 ⟨C, hC, fun i => ?_⟩
    rw [finsetDiam_le_iff]
    intro x hx y hy
    have hxW : x ∈ W := (Finset.mem_filter.1 hx).1
    have hyW : y ∈ W := (Finset.mem_filter.1 hy).1
    have hax : assign x = i := (Finset.mem_filter.1 hx).2
    have hay : assign y = i := (Finset.mem_filter.1 hy).2
    have hxspec := (hex_idx x hxW).choose_spec
    have hyspec := (hex_idx y hyW).choose_spec
    have hax' : (hex_idx x hxW).choose = i := by simpa only [assign, hxW, ↓reduceDIte] using hax
    have hay' : (hex_idx y hyW).choose = i := by simpa only [assign, hyW, ↓reduceDIte] using hay
    rw [hax'] at hxspec
    rw [hay'] at hyspec
    obtain ⟨cx, hcx_eq, hdx⟩ := hxspec
    obtain ⟨cy, hcy_eq, hdy⟩ := hyspec
    have hce : cx = cy := Option.some.inj (hcx_eq.symm.trans hcy_eq)
    subst hce
    calc nndist x y
        ≤ nndist x cx + nndist cx y := nndist_triangle x cx y
      _ = nndist x cx + nndist y cx := by rw [nndist_comm cx y]
      _ ≤ r + r := add_le_add hdx hdy
      _ = 2 * r := (two_mul r).symm
  · rw [Finset.not_nonempty_iff_eq_empty.1 hW]
    have hmu0 : muCover k 1 (∅ : Finset V) = 0 := by
      refine le_antisymm ?_ bot_le
      refine (muCover_le_iff hk le_rfl).2 ⟨fun _ => ∅, ?_, fun _ => by simp⟩
      refine ⟨fun _ => Finset.Subset.refl ∅, fun _ _ _ => Finset.disjoint_empty_left ∅, by simp⟩
    simp [hmu0]

/-- **Claim `claim:subset-opt-to-full-opt`** (Section 3.3.1): For any `k ≥ 1` and `W ⊆ Vset`,
`μ_k^1(W) ≤ μ_k^1(Vset)`. -/
theorem muCover_one_mono {k : ℕ} (hk : 1 ≤ k) {W Vset : Finset V} (hWV : W ⊆ Vset) :
    muCover k 1 W ≤ muCover k 1 Vset := by
  classical
  obtain ⟨C, hC, hEq⟩ := exists_optimal_muCover hk le_rfl Vset
  let C' : Fin k → Finset V := fun i => C i ∩ W
  have hpart_V : Finset.univ.biUnion C = Vset := by
    have hsub : Finset.univ.biUnion C ⊆ Vset := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.1 hx
      exact hC.subset i hxi
    have hcard_ge : Vset.card ≤ (Finset.univ.biUnion C).card := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hC.disjoint hij)]
      have hc := hC.cover_ge
      simp only [NNReal.coe_one, one_mul] at hc
      exact Nat.cast_le (α := ℝ).1 (by rwa [Nat.cast_sum])
    exact Finset.eq_of_subset_of_card_le hsub hcard_ge
  have hC' : IsPartialCover k 1 W C' := by
    refine ⟨fun i => Finset.inter_subset_right, ?_, ?_⟩
    · intro i j hij
      exact (hC.disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
    · have hbiUnion : Finset.univ.biUnion C' = W := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C', Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hxW⟩; exact hxW
        · intro hxW
          have hxV : x ∈ Finset.univ.biUnion C := hpart_V.symm ▸ hWV hxW
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.1 hxV
          exact ⟨i, hxi, hxW⟩
      have hcard_eq : ∑ i : Fin k, (C' i).card = W.card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij =>
          (hC.disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left), hbiUnion]
      rw [← Nat.cast_sum, hcard_eq]
      simp
  refine (muCover_le_iff hk le_rfl).2 ⟨C', hC', fun i => ?_⟩
  exact (finsetDiam_mono Finset.inter_subset_left).trans
    (familyMaxDiam_le_iff.1 hEq.le i)

/-- **Claim `claim:OldHalf-to-NewFull`** (Section 3.3.1): For any `k ≥ 1` and finite sets `W, W'`
satisfying `|W ∆ W'| ≤ |W| / 4` (i.e., `4 * |W ∆ W'| ≤ |W|`), we have
`μ_k^{1/2}(W') ≤ μ_k^1(W)`. -/
theorem muCover_half_le_muCover_one_of_symmDiff [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    {W W' : Finset V} (hdiff : 4 * (W ∆ W').card ≤ W.card) :
    muCover k (1 / 2) W' ≤ muCover k 1 W := by
  have hhalf_le : ((1 / 2 : ℝ≥0)) ≤ 1 := by norm_num
  obtain ⟨C, hC, hEq⟩ := exists_optimal_muCover hk le_rfl W
  let C' : Fin k → Finset V := fun i => C i ∩ W'
  have hpart_W : Finset.univ.biUnion C = W := by
    have hsub : Finset.univ.biUnion C ⊆ W := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.1 hx
      exact hC.subset i hxi
    have hcard_ge : W.card ≤ (Finset.univ.biUnion C).card := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hC.disjoint hij)]
      have hc := hC.cover_ge
      simp only [NNReal.coe_one, one_mul] at hc
      exact Nat.cast_le (α := ℝ).1 (by rwa [Nat.cast_sum])
    exact Finset.eq_of_subset_of_card_le hsub hcard_ge
  have hinter_ge : W'.card ≤ 2 * (W ∩ W').card := by
    have hW_split : W.card = (W ∩ W').card + (W \ W').card :=
      (Finset.card_inter_add_card_sdiff W W').symm
    have hW'_split : W'.card = (W ∩ W').card + (W' \ W).card := by
      rw [Finset.inter_comm]
      exact (Finset.card_inter_add_card_sdiff W' W).symm
    have hsym_split : (W ∆ W').card = (W \ W').card + (W' \ W).card := by
      have hdj : Disjoint (W \ W') (W' \ W) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
      have hU : W ∆ W' = (W \ W') ∪ (W' \ W) := by ext x; simp [Finset.mem_symmDiff]
      rw [hU, Finset.card_union_of_disjoint hdj]
    omega
  have hC' : IsPartialCover k (1 / 2) W' C' := by
    refine ⟨fun i => Finset.inter_subset_right, ?_, ?_⟩
    · intro i j hij
      exact (hC.disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
    · have hbiUnion : Finset.univ.biUnion C' = W ∩ W' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C', Finset.mem_inter]
        constructor
        · rintro ⟨i, hxi, hxW'⟩
          exact ⟨hC.subset i hxi, hxW'⟩
        · rintro ⟨hxW, hxW'⟩
          have hxU : x ∈ Finset.univ.biUnion C := hpart_W.symm ▸ hxW
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.1 hxU
          exact ⟨i, hxi, hxW'⟩
      have hcard_eq : ∑ i : Fin k, (C' i).card = (W ∩ W').card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij =>
          (hC.disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left), hbiUnion]
      rw [← Nat.cast_sum, hcard_eq]
      have hreal : (W'.card : ℝ) ≤ 2 * ((W ∩ W').card : ℝ) := by exact_mod_cast hinter_ge
      have hhalf : (((1 / 2 : ℝ≥0)) : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      linarith
  refine (muCover_le_iff hk hhalf_le).2 ⟨C', hC', fun i => ?_⟩
  exact (finsetDiam_mono Finset.inter_subset_left).trans
    (familyMaxDiam_le_iff.1 hEq.le i)

/-- **Partial-cover lazy-updates bound** (used in Appendix C to prove the 4-approximation of
`BufferedSparsifier` unconditionally without the internal-center factor-2 loss of
`lem:lazy-updates`): whenever `|W ∆ W'| ≤ s` and `k ≥ 1`, we have
`μ_{k + s}^1(W) ≤ 2 * Opt_k(W')`. -/
theorem muCover_lazy_updates [DecidableEq V] {k s : ℕ} (hk : 1 ≤ k) {W W' : Finset V}
    (hdiff : (W ∆ W').card ≤ s) :
    (muCover (k + s) 1 W : ℝ≥0∞) ≤ 2 * optKCenter k W' := by
  have hks : 1 ≤ k + s := by omega
  by_cases hW' : W'.Nonempty
  · obtain ⟨Sstar, hSsub, hScard, hSeq⟩ := exists_optKCenter k W'
    have hopt_lt : optKCenter k W' < ⊤ := optKCenter_lt_top hk W'
    have hSne : Sstar.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, clusterCost_empty_left hW'] at hSeq
      exact hopt_lt.ne hSeq.symm
    obtain ⟨r, hr⟩ := exists_clusterCost_eq_coe (W := W') hSne
    have hopt_eq : optKCenter k W' = (r : ℝ≥0∞) := hSeq.symm.trans hr
    rw [hopt_eq, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    let slist := Sstar.toList
    have hslen : slist.length ≤ k := by simpa [slist] using hScard
    let centerOf : Fin k → Option V := fun i => slist[i.1]?
    have hex_idx : ∀ x ∈ W ∩ W', ∃ i : Fin k, ∃ c : V, centerOf i = some c ∧ nndist x c ≤ r := by
      intro x hx
      obtain ⟨c, hcS, hxc⟩ := clusterCost_le_coe_iff.1 hr.le x (Finset.mem_inter.1 hx).2
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.2 hcS)
      refine ⟨⟨idx, hidx.trans_le hslen⟩, c, ?_, hxc⟩
      change slist[idx]? = some c
      rw [List.getElem?_eq_getElem hidx, hget]
    let assign : V → Fin k := fun x =>
      if hx : x ∈ W ∩ W' then (hex_idx x hx).choose else ⟨0, hk⟩
    let dlist := (W \ W').toList
    have hdlen : dlist.length ≤ s := by
      have hsub : W \ W' ⊆ W ∆ W' := fun x hx =>
        Finset.mem_symmDiff.2 (Or.inl (Finset.mem_sdiff.1 hx))
      have hle : (W \ W').card ≤ s := (Finset.card_le_card hsub).trans hdiff
      simpa [dlist] using hle
    let C : Fin (k + s) → Finset V := fun idx =>
      if hlt : idx.1 < k then
        (W ∩ W').filter fun x => assign x = ⟨idx.1, hlt⟩
      else
        match dlist[idx.1 - k]? with
        | some z => {z}
        | none => ∅
    have hC_sub : ∀ idx, C idx ⊆ W := by
      intro idx
      dsimp only [C]
      split_ifs with hlt
      · exact (Finset.filter_subset _ _).trans Finset.inter_subset_left
      · cases hget : dlist[idx.1 - k]? with
        | none => exact Finset.empty_subset W
        | some z =>
          have hz : z ∈ W \ W' := Finset.mem_toList.1 (List.mem_of_getElem? hget)
          exact Finset.singleton_subset_iff.2 (Finset.mem_sdiff.1 hz).1
    have hC_disj : Pairwise fun i j : Fin (k + s) => Disjoint (C i) (C j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      dsimp only [C] at hxi hxj
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
      · simp only [hi, ↓reduceDIte] at hxi
        simp only [hj, ↓reduceDIte] at hxj
        have hEq : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ :=
          (Finset.mem_filter.1 hxi).2.symm.trans (Finset.mem_filter.1 hxj).2
        exact hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq))
      · simp only [hi, ↓reduceDIte] at hxi
        simp only [hj, ↓reduceDIte] at hxj
        cases hget : dlist[j.1 - k]? with
        | none => simp [hget] at hxj
        | some z =>
          simp only [hget, Finset.mem_singleton] at hxj
          subst hxj
          have hz : x ∈ W \ W' := Finset.mem_toList.1 (List.mem_of_getElem? hget)
          exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_inter.1 (Finset.mem_filter.1 hxi).1).2
      · simp only [hi, ↓reduceDIte] at hxi
        simp only [hj, ↓reduceDIte] at hxj
        cases hget : dlist[i.1 - k]? with
        | none => simp [hget] at hxi
        | some z =>
          simp only [hget, Finset.mem_singleton] at hxi
          subst hxi
          have hz : x ∈ W \ W' := Finset.mem_toList.1 (List.mem_of_getElem? hget)
          exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_inter.1 (Finset.mem_filter.1 hxj).1).2
      · simp only [hi, ↓reduceDIte] at hxi
        simp only [hj, ↓reduceDIte] at hxj
        cases hgi : dlist[i.1 - k]? with
        | none => simp [hgi] at hxi
        | some zi =>
          cases hgj : dlist[j.1 - k]? with
          | none => simp [hgj] at hxj
          | some zj =>
            simp only [hgi, Finset.mem_singleton] at hxi
            simp only [hgj, Finset.mem_singleton] at hxj
            have hnd : dlist.Nodup := Finset.nodup_toList (W \ W')
            have hli : i.1 - k < dlist.length := (List.getElem?_eq_some_iff.1 hgi).1
            have hlj : j.1 - k < dlist.length := (List.getElem?_eq_some_iff.1 hgj).1
            have hveq : dlist[i.1 - k] = dlist[j.1 - k] := by
              have h1 := (List.getElem?_eq_some_iff.1 hgi).2
              have h2 := (List.getElem?_eq_some_iff.1 hgj).2
              rw [h1, h2, ← hxi, ← hxj]
            have hidx_eq : i.1 - k = j.1 - k := (List.Nodup.getElem_inj_iff hnd).1 hveq
            exact hij (Fin.ext (by omega))
    have hbiUnion : Finset.univ.biUnion C = W := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨idx, hx⟩; exact hC_sub idx hx
      · intro hxW
        by_cases hxW' : x ∈ W'
        · have hxI : x ∈ W ∩ W' := Finset.mem_inter.2 ⟨hxW, hxW'⟩
          let a := assign x
          refine ⟨⟨a.1, by omega⟩, ?_⟩
          simp [C, a.2, hxI, a]
        · have hxd : x ∈ dlist := Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hxW, hxW'⟩)
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hxd
          refine ⟨⟨k + m, by omega⟩, ?_⟩
          have hnotlt : ¬ (k + m < k) := by omega
          have hsub_eq : k + m - k = m := by omega
          simp only [C, hnotlt, ↓reduceDIte, hsub_eq]
          rw [List.getElem?_eq_getElem hm, hget]
          exact Finset.mem_singleton_self x
    have hC : IsPartialCover (k + s) 1 W C := by
      refine ⟨hC_sub, hC_disj, ?_⟩
      have hcard_eq : ∑ i : Fin (k + s), (C i).card = W.card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij => hC_disj hij), hbiUnion]
      rw [← Nat.cast_sum, hcard_eq]
      simp
    refine (muCover_le_iff hks le_rfl).2 ⟨C, hC, fun idx => ?_⟩
    dsimp only [C]
    split_ifs with hlt
    · rw [finsetDiam_le_iff]
      intro x hx y hy
      have hxI : x ∈ W ∩ W' := (Finset.mem_filter.1 hx).1
      have hyI : y ∈ W ∩ W' := (Finset.mem_filter.1 hy).1
      have hax : (hex_idx x hxI).choose = ⟨idx.1, hlt⟩ := by
        have h := (Finset.mem_filter.1 hx).2
        simpa only [assign, hxI, ↓reduceDIte] using h
      have hay : (hex_idx y hyI).choose = ⟨idx.1, hlt⟩ := by
        have h := (Finset.mem_filter.1 hy).2
        simpa only [assign, hyI, ↓reduceDIte] using h
      have hxspec := (hex_idx x hxI).choose_spec
      have hyspec := (hex_idx y hyI).choose_spec
      rw [hax] at hxspec
      rw [hay] at hyspec
      obtain ⟨cx, hcx, hdx⟩ := hxspec
      obtain ⟨cy, hcy, hdy⟩ := hyspec
      have hce : cx = cy := Option.some.inj (hcx.symm.trans hcy)
      subst hce
      calc nndist x y
          ≤ nndist x cx + nndist cx y := nndist_triangle x cx y
        _ = nndist x cx + nndist y cx := by rw [nndist_comm cx y]
        _ ≤ r + r := add_le_add hdx hdy
        _ = 2 * r := (two_mul r).symm
    · cases hget : dlist[idx.1 - k]? with
      | none => simp
      | some z => simp
  · have hWe : W' = ∅ := Finset.not_nonempty_iff_eq_empty.1 hW'
    subst hWe
    have hWle : W.card ≤ s := by
      have hEq : W ∆ (∅ : Finset V) = W := symmDiff_bot W
      rwa [hEq] at hdiff
    have hmu0 : muCover (k + s) 1 W = 0 := by
      refine le_antisymm ?_ bot_le
      let wlist := W.toList
      have hwlen : wlist.length ≤ k + s := by
        have hlen_eq : wlist.length = W.card := by simp [wlist]
        omega
      let C : Fin (k + s) → Finset V := fun i =>
        match wlist[i.1]? with
        | some z => {z}
        | none => ∅
      have hC_sub : ∀ i, C i ⊆ W := fun i => by
        dsimp only [C]
        cases h : wlist[i.1]? with
        | none => exact Finset.empty_subset W
        | some z =>
          exact Finset.singleton_subset_iff.2 (Finset.mem_toList.1 (List.mem_of_getElem? h))
      have hC_disj : Pairwise fun i j : Fin (k + s) => Disjoint (C i) (C j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        dsimp only [C] at hxi hxj
        cases hgi : wlist[i.1]? with
        | none => simp [hgi] at hxi
        | some zi =>
          cases hgj : wlist[j.1]? with
          | none => simp [hgj] at hxj
          | some zj =>
            simp only [hgi, Finset.mem_singleton] at hxi
            simp only [hgj, Finset.mem_singleton] at hxj
            have hnd : wlist.Nodup := Finset.nodup_toList W
            have hli := (List.getElem?_eq_some_iff.1 hgi).1
            have hlj := (List.getElem?_eq_some_iff.1 hgj).1
            have hveq : wlist[i.1] = wlist[j.1] := by
              rw [(List.getElem?_eq_some_iff.1 hgi).2, (List.getElem?_eq_some_iff.1 hgj).2,
                ← hxi, ← hxj]
            exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hveq))
      have hbiUnion : Finset.univ.biUnion C = W := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hx⟩; exact hC_sub i hx
        · intro hx
          obtain ⟨m, hm, hget⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
          refine ⟨⟨m, hm.trans_le hwlen⟩, ?_⟩
          dsimp only [C]
          have hm' : m < wlist.length := hm
          rw [List.getElem?_eq_getElem hm', hget]
          exact Finset.mem_singleton_self x
      refine (muCover_le_iff hks le_rfl).2 ⟨C, ⟨hC_sub, hC_disj, ?_⟩, fun i => ?_⟩
      · have hcard_eq : ∑ i : Fin (k + s), (C i).card = W.card := by
          rw [← Finset.card_biUnion (fun i _ j _ hij => hC_disj hij), hbiUnion]
        rw [← Nat.cast_sum, hcard_eq]
        simp
      · dsimp only [C]; cases wlist[i.1]? <;> simp
    simp [hmu0]

end MuCoverClaims

end Papers.arxiv_2410_11470
