module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18777.Defs
public import Papers.arxiv_2403_18777.IndepSetStarContainer
import Papers.arxiv_2403_18777.HypergraphContainer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Container Shrinking Lemma and Blais–Seth Graph Container Lemma

This module formalizes Section 4.3 (`lem:containers-shrinking2`) and the unconditional proof of
Blais–Seth FOCS 2023 Lemma 5 (`lem:GCL-indepset` and `lem:BSindepset`) from Sections 1.2 & 4.4 of
Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
Property Testing* (`arXiv:2403.18777`), for Algorithm 2's inner and outer containers.

## Main results

* `Papers.arxiv_2403_18777.outerContainer_shrinking_combined` &
  `Papers.arxiv_2403_18777.outerContainer_shrinking` (`lem:containers-shrinking2`):
  one-step shrinking of `|D_{t+1} \ D|`.
* `Papers.arxiv_2403_18777.graph_container_lemma_indepset` (`lem:GCL-indepset`):
  unconditional proof of Blais–Seth Lemma 5 for Algorithm 2's inner containers.
* `Papers.arxiv_2403_18777.graph_container_family_indepset` (`lem:BSindepset`):
  container-family corollary.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Sections 1.2, 4.3 & 4.4.
* Eric Blais and Cameron Seth, *Testing Cliques and Independent Sets*, FOCS 2023.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset SimpleGraph Cslib.DenseGraphTesting SemiHomogeneousPartitionProp

/-! ### 4. Outer Container Shrinking Lemma (`lem:containers-shrinking2`) -/

section OuterShrinking

private lemma mul_choose_eq_mul_choose_pred {u m : ℕ} (hm : 1 ≤ m) (hmu : m ≤ u) :
    m * u.choose m = u * (u - 1).choose (m - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
      cases u with
      | zero => omega
      | succ u' =>
          simp only [Nat.add_sub_cancel]
          simpa [mul_comm] using (Nat.add_one_mul_choose_eq u' m').symm

/-- General one-step shrinking of `|D_{t+1} \ D|` driven by a lower bound `c * ε * n^2` on the
average cross-edges from `C' = D ∩ C_{t+1}` to every `m`-subset `R ⊆ D_t \ D`. -/
theorem outerContainer_shrinking_of_cross {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I D : Finset V} (hI : G.IsIndepSet (I : Set V))
    {t m : ℕ} (ht : 2 * t < #I) (hm1 : 1 ≤ m)
    (hDsub : D ⊆ starOuterContainer G I (t + 1))
    (hDt_ge : #D + m ≤ #(starOuterContainer G I t))
    {Ecross : ℝ} (hEcross_pos : 0 < Ecross)
    (hcross : ∀ R ∈ (starOuterContainer G I t \ D).powersetCard m,
      Ecross ≤ (crossEdgeCount G (D ∩ starInnerContainer G I (t + 1)) R : ℝ)) :
    (#(starOuterContainer G I (t + 1) \ D) : ℝ) ≤
      (1 - Ecross / ((m : ℝ) * (#(D ∩ starInnerContainer G I (t + 1)) : ℝ))) *
        (#(starOuterContainer G I t \ D) : ℝ) := by
  classical
  set Dt := starOuterContainer G I t
  set Dt1 := starOuterContainer G I (t + 1)
  set Ct1 := starInnerContainer G I (t + 1)
  set C' := D ∩ Ct1
  set U := Dt \ D
  have hDt1_sub : Dt1 ⊆ Dt := starOuterContainer_antitone G hI (Nat.le_succ t)
  have hDsubDt : D ⊆ Dt := hDsub.trans hDt1_sub
  have hU_card : m ≤ #U := by rw [Finset.card_sdiff_of_subset hDsubDt]; omega
  have hU_pos : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast (show 0 < #U by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  -- Average `hcross` over `R ∈ U.powersetCard m`
  have hsum_ge : ((#U).choose m : ℝ) * Ecross ≤
      ((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G C' U : ℝ) := by
    have h1 : ((#U).choose m : ℝ) * Ecross ≤
        ∑ R ∈ U.powersetCard m, (crossEdgeCount G C' R : ℝ) := by
      calc ((#U).choose m : ℝ) * Ecross
          = ∑ _R ∈ U.powersetCard m, Ecross := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ ∑ R ∈ U.powersetCard m, (crossEdgeCount G C' R : ℝ) :=
            Finset.sum_le_sum fun R hR => hcross R hR
    have h2 : (∑ R ∈ U.powersetCard m, (crossEdgeCount G C' R : ℝ)) =
        ((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G C' U : ℝ) := by
      exact_mod_cast sum_powersetCard_crossEdgeCount G C' U hm1
    linarith
  have hch_id : m * (#U).choose m = #U * (#U - 1).choose (m - 1) :=
    mul_choose_eq_mul_choose_pred hm1 hU_card
  have hch1_pos : (0 : ℝ) < ((#U - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m - 1 ≤ #U - 1 by omega)
  have hcross_U : Ecross * (#U : ℝ) / (m : ℝ) ≤ (crossEdgeCount G C' U : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have hchr : (m : ℝ) * ((#U).choose m : ℝ) = (#U : ℝ) * ((#U - 1).choose (m - 1) : ℝ) := by
      exact_mod_cast hch_id
    have hmul : (#U : ℝ) * ((#U - 1).choose (m - 1) : ℝ) * Ecross ≤
        (m : ℝ) * (((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G C' U : ℝ)) := by
      rw [← hchr, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_ge hm_pos.le
    have hrew : ((#U - 1).choose (m - 1) : ℝ) * (Ecross * (#U : ℝ)) ≤
        ((#U - 1).choose (m - 1) : ℝ) * ((crossEdgeCount G C' U : ℝ) * (m : ℝ)) := by linarith
    exact le_of_mul_le_mul_left hrew hch1_pos
  -- Pigeonhole over `w ∈ C'`
  have hC'_ne : C'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : crossEdgeCount G C' U = 0 := by
      rw [hemp, crossEdgeCount_eq_sum_gDegIn, Finset.sum_empty]
    rw [hzero, Nat.cast_zero] at hcross_U
    have hpos : 0 < Ecross * (#U : ℝ) / (m : ℝ) := by positivity
    linarith
  have hC'_pos : (0 : ℝ) < (#C' : ℝ) := by exact_mod_cast Finset.card_pos.mpr hC'_ne
  have hex_w : ∃ w ∈ C', Ecross * (#U : ℝ) / ((m : ℝ) * (#C' : ℝ)) ≤ (gDegIn G U w : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : (∑ w ∈ C', (gDegIn G U w : ℝ)) <
        ∑ _w ∈ C', Ecross * (#U : ℝ) / ((m : ℝ) * (#C' : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hC'_ne hall
    have hsum_eq : (∑ w ∈ C', (gDegIn G U w : ℝ)) = (crossEdgeCount G C' U : ℝ) := by
      exact_mod_cast (crossEdgeCount_eq_sum_gDegIn G C' U).symm
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul] at hlt
    have hrhs : (#C' : ℝ) * (Ecross * (#U : ℝ) / ((m : ℝ) * (#C' : ℝ))) =
        Ecross * (#U : ℝ) / (m : ℝ) := by
      field_simp [hm_pos.ne', hC'_pos.ne']
    linarith
  rcases hex_w with ⟨w, hwC', hwdeg⟩
  have hwCt1 : w ∈ Ct1 := (Finset.mem_inter.mp hwC').2
  -- Extract step witness `(u, v)` and show at least `gDegIn G U w` vertices leave `U`
  obtain ⟨u, v, huF, hvF, _, hvmax, hDno, _⟩ := starStep_witness G hI ht
  have hrem_ge : gDegIn G U w ≤ #U - #(Dt1 \ D) := by
    -- Pick `z ∈ {u, v}` with `gDegIn G Dt w ≤ gDegIn G Dt z`: if `w = u` take `u`, else `v`
    have hex_z : ∃ z : V, z ∈ starFingerprint G I (t + 1) ∧ gDegIn G Dt w ≤ gDegIn G Dt z := by
      by_cases hwu : w = u
      · exact ⟨u, huF, hwu ▸ le_rfl⟩
      · exact ⟨v, hvF, hvmax w hwCt1 hwu⟩
    rcases hex_z with ⟨z, hzF, hzdeg⟩
    -- Every neighbor of `z` in `Dt` lies in `U \ (Dt1 \ D)`!
    have hnbr_sub : Dt.filter (fun x => G.Adj z x) ⊆ U \ (Dt1 \ D) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxDt, hadj⟩
      have hxnotDt1 : x ∉ Dt1 := fun h => starFingerprint_no_adj_outer G hI (t + 1) z hzF x h hadj
      have hxnotD : x ∉ D := fun h => hxnotDt1 (hDsub h)
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_sdiff.mpr ⟨hxDt, hxnotD⟩, fun h => hxnotDt1 (Finset.mem_sdiff.mp h).1⟩
    have hsub_U : Dt1 \ D ⊆ U := Finset.sdiff_subset_sdiff hDt1_sub le_rfl
    have hcard_le : gDegIn G Dt z ≤ #U - #(Dt1 \ D) := by
      rw [gDegIn_eq_card, ← Finset.card_sdiff_of_subset hsub_U]
      exact Finset.card_le_card hnbr_sub
    exact (gDegIn_mono G Finset.sdiff_subset w).trans (hzdeg.trans hcard_le)
  have hleU : #(Dt1 \ D) ≤ #U := Finset.card_le_card (Finset.sdiff_subset_sdiff hDt1_sub le_rfl)
  have hcast : (#(Dt1 \ D) : ℝ) + (gDegIn G U w : ℝ) ≤ (#U : ℝ) := by
    have : #(Dt1 \ D) + gDegIn G U w ≤ #U := by omega
    exact_mod_cast this
  have hrew : (1 - Ecross / ((m : ℝ) * (#C' : ℝ))) * (#U : ℝ) =
      (#U : ℝ) - Ecross * (#U : ℝ) / ((m : ℝ) * (#C' : ℝ)) := by ring
  rw [hrew]
  linarith

/-- Combined-margin integer form of `lem:containers-shrinking2` (used in `IndepSetStarLemma.lean`):
if `D ⊆ D_{t+1}`, `|D| + m = M ≤ |D_t|`, `C' := D ∩ C_{t+1}`, the edges touching `C'` inside `D`
number at most `ε n^2 / 4`, and `M - |C'| ≤ c * √ε * n` with `c^2 / 2 < 1 / 4`, then
`e(C', R) ≥ (3/4 - c^2 / 2) ε n^2` for every `R ∈ (D_t \ D).powersetCard m`, giving
`|D_{t+1} \ D| ≤ (1 - (3/4 - c^2 / 2) * ε n^2 / (m * M)) * |D_t \ D|`. -/
theorem outerContainer_shrinking_combined {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ρ ε c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I D : Finset V} (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : 2 * t < #I)
    (hDsub : D ⊆ starOuterContainer G I (t + 1))
    (hDt_ge : Nat.ceil (ρ * (Fintype.card V : ℝ)) ≤ #(starOuterContainer G I t))
    (hD_lt : #D < Nat.ceil (ρ * (Fintype.card V : ℝ)))
    (hc_small : c ^ 2 / 2 < 1 / 4)
    (hC'_edges :
      (inducedEdgeCount G (D ∩ starInnerContainer G I (t + 1)) : ℝ) +
      (crossEdgeCount G (D ∩ starInnerContainer G I (t + 1))
        (D \ (D ∩ starInnerContainer G I (t + 1))) : ℝ) ≤
      ε * ((Fintype.card V : ℝ) ^ 2) / 4)
    (hC'_size :
      ((Nat.ceil (ρ * (Fintype.card V : ℝ)) - #(D ∩ starInnerContainer G I (t + 1)) : ℕ) : ℝ) ≤
        c * Real.sqrt ε * (Fintype.card V : ℝ)) :
    let n := Fintype.card V
    let M := Nat.ceil (ρ * (n : ℝ))
    let m := M - #D
    (#(starOuterContainer G I (t + 1) \ D) : ℝ) ≤
      (1 - (3 / 4 - c ^ 2 / 2) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ))) *
        (#(starOuterContainer G I t \ D) : ℝ) := by
  classical
  intro n M m
  have ⟨hM2, hMn, _, _, _, _, _, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2
  change M ≤ n at hMn
  change M ≤ #(starOuterContainer G I t) at hDt_ge
  change #D < M at hD_lt
  set C' := D ∩ starInnerContainer G I (t + 1)
  have hC'subD : C' ⊆ D := Finset.inter_subset_left
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcoeff_pos : 0 < (3 / 4 - c ^ 2 / 2) * ε * ((n : ℝ) ^ 2) := by
    have : 0 < 3 / 4 - c ^ 2 / 2 := by linarith
    positivity
  have hcross : ∀ R ∈ (starOuterContainer G I t \ D).powersetCard m,
      (3 / 4 - c ^ 2 / 2) * ε * ((n : ℝ) ^ 2) ≤ (crossEdgeCount G C' R : ℝ) := by
    intro R hR
    rcases Finset.mem_powersetCard.mp hR with ⟨hRU, hRc⟩
    have hdisjDR : Disjoint D R :=
      Finset.disjoint_of_subset_right hRU Finset.disjoint_sdiff
    have hcardDR : #(D ∪ R) = M := by
      rw [Finset.card_union_of_disjoint hdisjDR, hRc]; omega
    have htot := hS_edges (D ∪ R) hcardDR.ge
    -- Partition `D ∪ R = C' ∪ ((D \ C') ∪ R)`
    have hdisj1 : Disjoint (D \ C') R :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjDR
    have hdisj2 : Disjoint C' ((D \ C') ∪ R) :=
      Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_sdiff, Finset.disjoint_of_subset_left hC'subD hdisjDR⟩
    have hunion : D ∪ R = C' ∪ ((D \ C') ∪ R) := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hC'subD]
    have hdecomp : inducedEdgeCount G (D ∪ R) =
        inducedEdgeCount G C' + crossEdgeCount G C' (D \ C') + crossEdgeCount G C' R +
        inducedEdgeCount G ((D \ C') ∪ R) := by
      rw [hunion, inducedEdgeCount_union_disjoint G hdisj2]
      have hcr : crossEdgeCount G C' ((D \ C') ∪ R) =
          crossEdgeCount G C' (D \ C') + crossEdgeCount G C' R := by
        rw [crossEdgeCount_eq_sum_gDegIn, crossEdgeCount_eq_sum_gDegIn,
          crossEdgeCount_eq_sum_gDegIn, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => gDegIn_union_disjoint G hdisj1 v
      omega
    have hcard_rest : #((D \ C') ∪ R) = M - #C' := by
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff_of_subset hC'subD, hRc]
      have hle : #C' ≤ #D := Finset.card_le_card hC'subD
      omega
    have hrest_edges : (inducedEdgeCount G ((D \ C') ∪ R) : ℝ) ≤
        (c ^ 2 / 2) * ε * ((n : ℝ) ^ 2) := by
      have h1 : inducedEdgeCount G ((D \ C') ∪ R) ≤ (M - #C').choose 2 := by
        rw [← hcard_rest]; exact inducedEdgeCount_le_choose_two G _
      have h2 : ((M - #C').choose 2 : ℝ) ≤ ((M - #C' : ℕ) : ℝ) ^ 2 / 2 := by
        have hnat : 2 * (M - #C').choose 2 ≤ (M - #C') * (M - #C') := by
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hr : 2 * ((M - #C').choose 2 : ℝ) ≤ ((M - #C' : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast hnat
        linarith
      have hsq : ((M - #C' : ℕ) : ℝ) ^ 2 ≤ (c * Real.sqrt ε * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hC'_size 2
      have hsq_eq : (c * Real.sqrt ε * (n : ℝ)) ^ 2 = c ^ 2 * ε * ((n : ℝ) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le]
      have h1r : (inducedEdgeCount G ((D \ C') ∪ R) : ℝ) ≤ ((M - #C').choose 2 : ℝ) := by
        exact_mod_cast h1
      linarith
    have hdecomp_r : (inducedEdgeCount G (D ∪ R) : ℝ) =
        (inducedEdgeCount G C' : ℝ) + (crossEdgeCount G C' (D \ C') : ℝ) +
        (crossEdgeCount G C' R : ℝ) + (inducedEdgeCount G ((D \ C') ∪ R) : ℝ) := by
      exact_mod_cast hdecomp
    linarith
  have hbase := outerContainer_shrinking_of_cross hI ht hm1 hDsub (by omega) hcoeff_pos hcross
  have hC'_le_M : (#C' : ℝ) ≤ (M : ℝ) := by
    have : #C' ≤ #D := Finset.card_le_card hC'subD
    exact_mod_cast (show #C' ≤ M by omega)
  have hC'_pos : (0 : ℝ) < (#C' : ℝ) := by
    by_contra h0
    have hC0 : #C' = 0 := by
      have : (#C' : ℝ) ≤ 0 := not_lt.mp h0
      have hnn : (0 : ℝ) ≤ (#C' : ℝ) := Nat.cast_nonneg _
      have heq : (#C' : ℝ) = 0 := le_antisymm this hnn
      exact_mod_cast heq
    rw [hC0, Nat.sub_zero] at hC'_size
    have hM_sq : (M : ℝ) ^ 2 ≤ c ^ 2 * ε * ((n : ℝ) ^ 2) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hC'_size 2
      rwa [mul_pow, mul_pow, Real.sq_sqrt hε0.le] at hsq
    have ⟨_, _, _, _, hε_lt, _, _, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
    have hεn2 : ε * ((n : ℝ) ^ 2) < (M : ℝ) ^ 2 / 2 := by
      change ε < ((M : ℝ) / (n : ℝ)) ^ 2 / 2 at hε_lt
      rw [div_pow, div_div, lt_div_iff₀ (by positivity)] at hε_lt
      linarith
    have : c ^ 2 < 1 / 2 := by linarith
    nlinarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hdiv_le : (3 / 4 - c ^ 2 / 2) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ)) ≤
      (3 / 4 - c ^ 2 / 2) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (#C' : ℝ)) := by
    gcongr
  have hU_nn : (0 : ℝ) ≤ (#(starOuterContainer G I t \ D) : ℝ) := Nat.cast_nonneg _
  exact hbase.trans (mul_le_mul_of_nonneg_right (by linarith) hU_nn)

/-- **Lemma `lem:containers-shrinking2` (Outer Container Shrinking Lemma, `main.tex:944-949`)**:
for an `ε`-far graph `G`, independent set `I`, genuine step `2 * t < #I` with `|D_t| ≥ ρ n`,
and subset `D ⊆ D_{t+1}` of size `|D| = (ρ - α) n` (exact integer `ρ n` and `α n`,
`0 < α ≤ √ε / 2`) with `e(G[D]) ≤ 3/8 ε n^2` and `|D ∩ C_{t+1}| ≥ (ρ - √ε / 2) n`,
`|D_{t+1} \ D| ≤ (1 - ε / (4 ρ α)) |D_t \ D|`. -/
theorem outerContainer_shrinking {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ρ ε α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I D : Finset V} (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : 2 * t < #I)
    (hDt_ge : ρ * (Fintype.card V : ℝ) ≤ (#(starOuterContainer G I t) : ℝ))
    (hα0 : 0 < α) (hα_le : α ≤ Real.sqrt ε / 2)
    (hDsub : D ⊆ starOuterContainer G I (t + 1))
    (hD_card : (#D : ℝ) = (ρ - α) * (Fintype.card V : ℝ))
    (hM_int : ∃ M : ℕ, (M : ℝ) = ρ * (Fintype.card V : ℝ))
    (hD_edges : (inducedEdgeCount G D : ℝ) ≤ 3 / 8 * ε * ((Fintype.card V : ℝ) ^ 2))
    (hC'_card : (ρ - Real.sqrt ε / 2) * (Fintype.card V : ℝ) ≤
      (#(D ∩ starInnerContainer G I (t + 1)) : ℝ)) :
    (#(starOuterContainer G I (t + 1) \ D) : ℝ) ≤
      (1 - ε / (4 * ρ * α)) * (#(starOuterContainer G I t \ D) : ℝ) := by
  classical
  set n := Fintype.card V
  rcases hM_int with ⟨M, hM_eq⟩
  have hceil : Nat.ceil (ρ * (n : ℝ)) = M := by
    rw [← hM_eq]; exact Nat.ceil_natCast M
  have ⟨hM2, hMn, _, _, _, _, _, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  rw [hceil] at hM2 hMn hS_edges
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hD_lt : #D < M := by
    have hlt : (#D : ℝ) < (M : ℝ) := by rw [hD_card, hM_eq]; nlinarith
    exact_mod_cast hlt
  set m := M - #D
  have hm1 : 1 ≤ m := by omega
  have hm_eq : (m : ℝ) = α * (n : ℝ) := by
    have hcast : (m : ℝ) = (M : ℝ) - (#D : ℝ) := Nat.cast_sub hD_lt.le
    rw [hcast, hM_eq, hD_card]; ring
  set Dt := starOuterContainer G I t
  set Dt1 := starOuterContainer G I (t + 1)
  set C' := D ∩ starInnerContainer G I (t + 1)
  set U := Dt \ D
  have hDt_geM : M ≤ #Dt := by
    have : (M : ℝ) ≤ (#Dt : ℝ) := hM_eq ▸ hDt_ge
    exact_mod_cast this
  have hDsubDt : D ⊆ Dt := hDsub.trans (starOuterContainer_antitone G hI (Nat.le_succ t))
  have hU_card : m ≤ #U := by rw [Finset.card_sdiff_of_subset hDsubDt]; omega
  -- Paper's exact argument (`main.tex:952-966`): first show `e(D, U) ≥ ε n / (2 α) * |U|`
  have hcross_DR : ∀ R ∈ U.powersetCard m,
      ε * ((n : ℝ) ^ 2) / 2 ≤ (crossEdgeCount G D R : ℝ) := by
    intro R hR
    rcases Finset.mem_powersetCard.mp hR with ⟨hRU, hRc⟩
    have hdisj : Disjoint D R := Finset.disjoint_of_subset_right hRU Finset.disjoint_sdiff
    have hcard : #(D ∪ R) = M := by rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
    have htot := hS_edges (D ∪ R) hcard.ge
    have hdecomp : (inducedEdgeCount G (D ∪ R) : ℝ) =
        (inducedEdgeCount G D : ℝ) + (crossEdgeCount G D R : ℝ) +
        (inducedEdgeCount G R : ℝ) := by
      exact_mod_cast inducedEdgeCount_union_disjoint G hdisj
    have hR_edges : (inducedEdgeCount G R : ℝ) ≤ ε * ((n : ℝ) ^ 2) / 8 := by
      have h1 : inducedEdgeCount G R ≤ m.choose 2 := by
        rw [← hRc]; exact inducedEdgeCount_le_choose_two G R
      have h2 : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
        have hnat : 2 * m.choose 2 ≤ m * m := by
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hr : 2 * (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hnat
        linarith
      have hsq : (m : ℝ) ^ 2 ≤ (Real.sqrt ε / 2 * (n : ℝ)) ^ 2 := by
        rw [hm_eq]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hα_le hn_pos.le) 2
      have hsq_eq : (Real.sqrt ε / 2 * (n : ℝ)) ^ 2 = ε * ((n : ℝ) ^ 2) / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hε0.le]; ring
      have h1r : (inducedEdgeCount G R : ℝ) ≤ (m.choose 2 : ℝ) := by exact_mod_cast h1
      linarith
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsum_ge : ((#U).choose m : ℝ) * (ε * ((n : ℝ) ^ 2) / 2) ≤
      ((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G D U : ℝ) := by
    have h1 : ((#U).choose m : ℝ) * (ε * ((n : ℝ) ^ 2) / 2) ≤
        ∑ R ∈ U.powersetCard m, (crossEdgeCount G D R : ℝ) := by
      calc _ = ∑ _R ∈ U.powersetCard m, (ε * ((n : ℝ) ^ 2) / 2) := by
              rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ ∑ R ∈ U.powersetCard m, (crossEdgeCount G D R : ℝ) :=
              Finset.sum_le_sum fun R hR => hcross_DR R hR
    have h2 : (∑ R ∈ U.powersetCard m, (crossEdgeCount G D R : ℝ)) =
        ((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G D U : ℝ) := by
      exact_mod_cast sum_powersetCard_crossEdgeCount G D U hm1
    linarith
  have hch_id : m * (#U).choose m = #U * (#U - 1).choose (m - 1) :=
    mul_choose_eq_mul_choose_pred hm1 hU_card
  have hch1_pos : (0 : ℝ) < ((#U - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m - 1 ≤ #U - 1 by omega)
  have hDU_ge : ε * (#U : ℝ) * (n : ℝ) / (2 * α) ≤ (crossEdgeCount G D U : ℝ) := by
    have hchr : (m : ℝ) * ((#U).choose m : ℝ) = (#U : ℝ) * ((#U - 1).choose (m - 1) : ℝ) := by
      exact_mod_cast hch_id
    have hmul : (#U : ℝ) * ((#U - 1).choose (m - 1) : ℝ) * (ε * ((n : ℝ) ^ 2) / 2) ≤
        (m : ℝ) * (((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G D U : ℝ)) := by
      rw [← hchr, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_ge hm_pos.le
    have hrew : ((#U - 1).choose (m - 1) : ℝ) * ((#U : ℝ) * (ε * ((n : ℝ) ^ 2) / 2)) ≤
        ((#U - 1).choose (m - 1) : ℝ) * ((m : ℝ) * (crossEdgeCount G D U : ℝ)) := by linarith
    have hcancel := le_of_mul_le_mul_left hrew hch1_pos
    rw [hm_eq] at hcancel
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Bound edges from `D \ C'` to `U` by `|D \ C'| * |U| ≤ (√ε / 2) n * |U| ≤ ε n / (4 α) * |U|`
  have hDC'_card : (#(D \ C') : ℝ) ≤ (Real.sqrt ε / 2) * (n : ℝ) := by
    have hsub : C' ⊆ D := Finset.inter_subset_left
    have hcast : (#(D \ C') : ℝ) = (#D : ℝ) - (#C' : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hcast, hD_card]
    nlinarith
  have hD_split : crossEdgeCount G D U =
      crossEdgeCount G C' U + crossEdgeCount G (D \ C') U := by
    rw [crossEdgeCount_eq_sum_gDegIn, crossEdgeCount_eq_sum_gDegIn, crossEdgeCount_eq_sum_gDegIn,
      ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset Finset.inter_subset_left]
  have hrem_le : (crossEdgeCount G (D \ C') U : ℝ) ≤ ε * (#U : ℝ) * (n : ℝ) / (4 * α) := by
    have h1 : crossEdgeCount G (D \ C') U ≤ #(D \ C') * #U := by
      rw [crossEdgeCount_eq_card]
      calc #(((D \ C') ×ˢ U).filter fun p => G.Adj p.1 p.2) ≤ #((D \ C') ×ˢ U) :=
            Finset.card_filter_le _ _
        _ = #(D \ C') * #U := Finset.card_product _ _
    have h1r : (crossEdgeCount G (D \ C') U : ℝ) ≤ (#(D \ C') : ℝ) * (#U : ℝ) := by
      exact_mod_cast h1
    have h2 : (Real.sqrt ε / 2) * (n : ℝ) ≤ ε * (n : ℝ) / (4 * α) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
      have hmul := mul_le_mul_of_nonneg_left hα_le (Real.sqrt_nonneg ε)
      nlinarith
    have hU_nn : (0 : ℝ) ≤ (#U : ℝ) := Nat.cast_nonneg _
    calc (crossEdgeCount G (D \ C') U : ℝ) ≤ (#(D \ C') : ℝ) * (#U : ℝ) := h1r
      _ ≤ (Real.sqrt ε / 2 * (n : ℝ)) * (#U : ℝ) := mul_le_mul_of_nonneg_right hDC'_card hU_nn
      _ ≤ (ε * (n : ℝ) / (4 * α)) * (#U : ℝ) := mul_le_mul_of_nonneg_right h2 hU_nn
      _ = ε * (#U : ℝ) * (n : ℝ) / (4 * α) := by ring
  have hC'U_ge : ε * (#U : ℝ) * (n : ℝ) / (4 * α) ≤ (crossEdgeCount G C' U : ℝ) := by
    have hsr : (crossEdgeCount G D U : ℝ) =
        (crossEdgeCount G C' U : ℝ) + (crossEdgeCount G (D \ C') U : ℝ) := by
      exact_mod_cast hD_split
    have h2x : ε * (#U : ℝ) * (n : ℝ) / (2 * α) = 2 * (ε * (#U : ℝ) * (n : ℝ) / (4 * α)) := by
      ring
    linarith
  -- Pigeonhole over `w ∈ C'` (`|C'| ≤ |D| < ρ n`) and step witness
  have hU_pos : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast (show 0 < #U by omega)
  have hC'_ne : C'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : crossEdgeCount G C' U = 0 := by
      rw [hemp, crossEdgeCount_eq_sum_gDegIn, Finset.sum_empty]
    rw [h0, Nat.cast_zero] at hC'U_ge
    have : 0 < ε * (#U : ℝ) * (n : ℝ) / (4 * α) := by positivity
    linarith
  have hC'_pos : (0 : ℝ) < (#C' : ℝ) := by exact_mod_cast Finset.card_pos.mpr hC'_ne
  have hC'_le_ρn : (#C' : ℝ) ≤ ρ * (n : ℝ) := by
    have h1 : (#C' : ℝ) ≤ (#D : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    rw [hD_card] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
  have hex_w : ∃ w ∈ C', ε * (#U : ℝ) / (4 * ρ * α) ≤ (gDegIn G U w : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : (∑ w ∈ C', (gDegIn G U w : ℝ)) <
        ∑ _w ∈ C', ε * (#U : ℝ) / (4 * ρ * α) :=
      Finset.sum_lt_sum_of_nonempty hC'_ne hall
    have hsum_eq : (∑ w ∈ C', (gDegIn G U w : ℝ)) = (crossEdgeCount G C' U : ℝ) := by
      exact_mod_cast (crossEdgeCount_eq_sum_gDegIn G C' U).symm
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul] at hlt
    have hle : (#C' : ℝ) * (ε * (#U : ℝ) / (4 * ρ * α)) ≤ ε * (#U : ℝ) * (n : ℝ) / (4 * α) := by
      calc (#C' : ℝ) * (ε * (#U : ℝ) / (4 * ρ * α))
          ≤ (ρ * (n : ℝ)) * (ε * (#U : ℝ) / (4 * ρ * α)) :=
            mul_le_mul_of_nonneg_right hC'_le_ρn (by positivity)
        _ = ε * (#U : ℝ) * (n : ℝ) / (4 * α) := by
            rw [eq_div_iff (by positivity : (4 * α : ℝ) ≠ 0)]
            calc (ρ * (n : ℝ)) * (ε * (#U : ℝ) / (4 * ρ * α)) * (4 * α)
                = (n : ℝ) * (ε * (#U : ℝ) / (4 * ρ * α) * (4 * ρ * α)) := by ring
              _ = (n : ℝ) * (ε * (#U : ℝ)) := by rw [div_mul_cancel₀ _ (by positivity)]
              _ = ε * (#U : ℝ) * (n : ℝ) := by ring
    linarith
  rcases hex_w with ⟨w, hwC', hwdeg⟩
  obtain ⟨u, v, huF, hvF, _, hvmax, _, _⟩ := starStep_witness G hI ht
  have hrem_ge : gDegIn G U w ≤ #U - #(Dt1 \ D) := by
    have hex_z : ∃ z : V, z ∈ starFingerprint G I (t + 1) ∧ gDegIn G Dt w ≤ gDegIn G Dt z := by
      by_cases hwu : w = u
      · exact ⟨u, huF, hwu ▸ le_rfl⟩
      · exact ⟨v, hvF, hvmax w (Finset.mem_inter.mp hwC').2 hwu⟩
    rcases hex_z with ⟨z, hzF, hzdeg⟩
    have hnbr_sub : Dt.filter (fun x => G.Adj z x) ⊆ U \ (Dt1 \ D) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxDt, hadj⟩
      have hxnotDt1 : x ∉ Dt1 := fun h => starFingerprint_no_adj_outer G hI (t + 1) z hzF x h hadj
      have hxnotD : x ∉ D := fun h => hxnotDt1 (hDsub h)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxDt, hxnotD⟩,
        fun h => hxnotDt1 (Finset.mem_sdiff.mp h).1⟩
    have hsub_U : Dt1 \ D ⊆ U :=
      Finset.sdiff_subset_sdiff (starOuterContainer_antitone G hI (Nat.le_succ t)) le_rfl
    have hcard_le : gDegIn G Dt z ≤ #U - #(Dt1 \ D) := by
      rw [gDegIn_eq_card, ← Finset.card_sdiff_of_subset hsub_U]
      exact Finset.card_le_card hnbr_sub
    exact (gDegIn_mono G Finset.sdiff_subset w).trans (hzdeg.trans hcard_le)
  have hleU : #(Dt1 \ D) ≤ #U :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff
      (starOuterContainer_antitone G hI (Nat.le_succ t))
      le_rfl)
  have hcast : (#(Dt1 \ D) : ℝ) + (gDegIn G U w : ℝ) ≤ (#U : ℝ) := by
    have : #(Dt1 \ D) + gDegIn G U w ≤ #U := by omega
    exact_mod_cast this
  have hrew : (1 - ε / (4 * ρ * α)) * (#U : ℝ) = (#U : ℝ) - ε * (#U : ℝ) / (4 * ρ * α) := by ring
  rw [hrew]
  linarith

end OuterShrinking

/-! ### 5. Unconditional Proof of Blais–Seth Lemma 5 (`lem:GCL-indepset` & `lem:BSindepset`) -/

section BlaisSethContainerLemma

/-- One-step shrinking of the inner container `|C_{t+1} \ C|` for any `C ⊆ C_{t+1}` with
`e(G[C]) ≤ ε n^2 / 4` and `|C_t| ≥ M = ⌈ρ n⌉ > |C|`, using `hypergraph_edges_bound_finset` at
`ℓ = 2` for internal edges in `C_t \ C`. -/
private lemma innerContainer_shrinking_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I C : Finset V} (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : 2 * t < #I)
    (hCsub : C ⊆ starInnerContainer G I (t + 1))
    (hCt_ge : Nat.ceil (ρ * (Fintype.card V : ℝ)) ≤ #(starInnerContainer G I t))
    (hC_lt : #C < Nat.ceil (ρ * (Fintype.card V : ℝ)))
    (hC_edges : (inducedEdgeCount G C : ℝ) ≤ ε * ((Fintype.card V : ℝ) ^ 2) / 4) :
    let n := Fintype.card V
    let M := Nat.ceil (ρ * (n : ℝ))
    let m := M - #C
    (#(starInnerContainer G I (t + 1) \ C) : ℝ) ≤
      (1 - (3 / 8) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ))) *
        (#(starInnerContainer G I t \ C) : ℝ) := by
  classical
  intro n M m
  have ⟨hM2, hMn, _, _, _, _, _, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2
  change M ≤ n at hMn
  change M ≤ #(starInnerContainer G I t) at hCt_ge
  change #C < M at hC_lt
  set Ct := starInnerContainer G I t
  set Ct1 := starInnerContainer G I (t + 1)
  set U := Ct \ C
  have hCt1_sub : Ct1 ⊆ Ct := starInnerContainer_antitone G hI (Nat.le_succ t)
  have hCsubCt : C ⊆ Ct := hCsub.trans hCt1_sub
  have hm1 : 1 ≤ m := by omega
  have hU_card : m ≤ #U := by rw [Finset.card_sdiff_of_subset hCsubCt]; omega
  have hU_pos : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast (show 0 < #U by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  -- For every `R ∈ U.powersetCard m`, `e(C, R) + e(G[R]) ≥ 3/4 ε n^2`
  have hR_sum : ∀ R ∈ U.powersetCard m,
      3 / 4 * ε * ((n : ℝ) ^ 2) ≤
        (crossEdgeCount G C R : ℝ) + (inducedEdgeCount G R : ℝ) := by
    intro R hR
    rcases Finset.mem_powersetCard.mp hR with ⟨hRU, hRc⟩
    have hdisj : Disjoint C R := Finset.disjoint_of_subset_right hRU Finset.disjoint_sdiff
    have hcard : #(C ∪ R) = M := by rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
    have htot := hS_edges (C ∪ R) hcard.ge
    have hdecomp : (inducedEdgeCount G (C ∪ R) : ℝ) =
        (inducedEdgeCount G C : ℝ) + (crossEdgeCount G C R : ℝ) +
        (inducedEdgeCount G R : ℝ) := by
      exact_mod_cast inducedEdgeCount_union_disjoint G hdisj
    linarith
  have htot_avg : ((#U).choose m : ℝ) * (3 / 4 * ε * ((n : ℝ) ^ 2)) ≤
      (∑ R ∈ U.powersetCard m, (crossEdgeCount G C R : ℝ)) +
      (∑ R ∈ U.powersetCard m, (inducedEdgeCount G R : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ _R ∈ U.powersetCard m, (3 / 4 * ε * ((n : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun R hR => hR_sum R hR
  obtain ⟨u, _, huF, _, humax, _, _, hCrem⟩ := starStep_witness G hI ht
  have hu_rem_ge : gDegIn G Ct u ≤ #U - #(Ct1 \ C) := by
    have hnbr : Ct.filter (fun x => G.Adj u x) ⊆ U \ (Ct1 \ C) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxCt, hadj⟩
      have hxnotCt1 : x ∉ Ct1 := hCrem x hxCt (Or.inl hadj)
      have hxnotC : x ∉ C := fun h => hxnotCt1 (hCsub h)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxCt, hxnotC⟩,
        fun h => hxnotCt1 (Finset.mem_sdiff.mp h).1⟩
    have hsub_U : Ct1 \ C ⊆ U := Finset.sdiff_subset_sdiff hCt1_sub le_rfl
    rw [gDegIn_eq_card, ← Finset.card_sdiff_of_subset hsub_U]
    exact Finset.card_le_card hnbr
  have hleU : #(Ct1 \ C) ≤ #U := Finset.card_le_card (Finset.sdiff_subset_sdiff hCt1_sub le_rfl)
  -- Split into Case A (cross edges ≥ 3/8 ε n^2) and Case B (internal edges ≥ 3/8 ε n^2)
  have hrew_goal : (1 - (3 / 8) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ))) * (#U : ℝ) =
      (#U : ℝ) - (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ)) := by ring
  rw [hrew_goal]
  by_cases hcaseA :
      ((#U).choose m : ℝ) * (3 / 8 * ε * ((n : ℝ) ^ 2)) ≤
        ∑ R ∈ U.powersetCard m, (crossEdgeCount G C R : ℝ)
  · -- Case A: high cross-edge density from `C` to `U`
    have hsum_eq : (∑ R ∈ U.powersetCard m, (crossEdgeCount G C R : ℝ)) =
        ((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G C U : ℝ) := by
      exact_mod_cast sum_powersetCard_crossEdgeCount G C U hm1
    rw [hsum_eq] at hcaseA
    have hch_id : m * (#U).choose m = #U * (#U - 1).choose (m - 1) :=
      mul_choose_eq_mul_choose_pred hm1 hU_card
    have hch1_pos : (0 : ℝ) < ((#U - 1).choose (m - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m - 1 ≤ #U - 1 by omega)
    have hCU : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / (m : ℝ) ≤ (crossEdgeCount G C U : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      have hchr : (m : ℝ) * ((#U).choose m : ℝ) = (#U : ℝ) * ((#U - 1).choose (m - 1) : ℝ) := by
        exact_mod_cast hch_id
      have hmul : (#U : ℝ) * ((#U - 1).choose (m - 1) : ℝ) * (3 / 8 * ε * ((n : ℝ) ^ 2)) ≤
          (m : ℝ) * (((#U - 1).choose (m - 1) : ℝ) * (crossEdgeCount G C U : ℝ)) := by
        rw [← hchr, mul_assoc]; exact mul_le_mul_of_nonneg_left hcaseA hm_pos.le
      have hrew : ((#U - 1).choose (m - 1) : ℝ) * ((3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ)) ≤
          ((#U - 1).choose (m - 1) : ℝ) * ((crossEdgeCount G C U : ℝ) * (m : ℝ)) := by linarith
      exact le_of_mul_le_mul_left hrew hch1_pos
    have hC_ne : C.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : crossEdgeCount G C U = 0 := by
        rw [hemp, crossEdgeCount_eq_sum_gDegIn, Finset.sum_empty]
      rw [h0, Nat.cast_zero] at hCU
      have : 0 < (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / (m : ℝ) := by positivity
      linarith
    have hC_le_M : (#C : ℝ) ≤ (M : ℝ) := by exact_mod_cast hC_lt.le
    have hex_w : ∃ w ∈ C,
        (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ)) ≤ (gDegIn G U w : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : (∑ w ∈ C, (gDegIn G U w : ℝ)) <
          ∑ _w ∈ C, (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hC_ne hall
      have hse : (∑ w ∈ C, (gDegIn G U w : ℝ)) = (crossEdgeCount G C U : ℝ) := by
        exact_mod_cast (crossEdgeCount_eq_sum_gDegIn G C U).symm
      rw [hse, Finset.sum_const, nsmul_eq_mul] at hlt
      have hle : (#C : ℝ) * ((3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ))) ≤
          (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / (m : ℝ) := by
        calc _ ≤ (M : ℝ) * ((3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ))) :=
                mul_le_mul_of_nonneg_right hC_le_M (by positivity)
          _ = (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / (m : ℝ) := by
                field_simp [hm_pos.ne', hM_pos.ne']
      linarith
    rcases hex_w with ⟨w, hwC, hwdeg⟩
    have hdeg_le : gDegIn G U w ≤ #U - #(Ct1 \ C) :=
      (gDegIn_mono G Finset.sdiff_subset w).trans ((humax w (hCsub hwC)).trans hu_rem_ge)
    have hcast : (#(Ct1 \ C) : ℝ) + (gDegIn G U w : ℝ) ≤ (#U : ℝ) := by
      have : #(Ct1 \ C) + gDegIn G U w ≤ #U := by omega
      exact_mod_cast this
    linarith
  · -- Case B: high internal edge density inside `U` (`m ≥ 2` automatically)
    have hcaseB : ((#U).choose m : ℝ) * (3 / 8 * ε * ((n : ℝ) ^ 2)) ≤
        ∑ R ∈ U.powersetCard m, (inducedEdgeCount G R : ℝ) := by linarith
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_eq1 : m = 1 := by omega
      have hzero : ∑ R ∈ U.powersetCard m, (inducedEdgeCount G R : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun R hR => ?_
        have hRc : #R = 1 := by rw [(Finset.mem_powersetCard.mp hR).2, hm_eq1]
        have hle : inducedEdgeCount G R ≤ (1 : ℕ).choose 2 := by
          rw [← hRc]; exact inducedEdgeCount_le_choose_two G R
        have : inducedEdgeCount G R = 0 := Nat.eq_zero_of_le_zero hle
        exact_mod_cast this
      rw [hzero] at hcaseB
      have hch_pos : (0 : ℝ) < ((#U).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hU_card
      have : 0 < ((#U).choose m : ℝ) * (3 / 8 * ε * ((n : ℝ) ^ 2)) := by positivity
      linarith
    have hsum_eq : (∑ R ∈ U.powersetCard m, (inducedEdgeCount G R : ℝ)) =
        ((#U - 2).choose (m - 2) : ℝ) * (inducedEdgeCount G U : ℝ) := by
      exact_mod_cast sum_powersetCard_inducedEdgeCount G U hm2
    rw [hsum_eq] at hcaseB
    have hch_id : m * (m - 1) * (#U).choose m =
        #U * (#U - 1) * (#U - 2).choose (m - 2) := by
      have h1 : m * (#U).choose m = #U * (#U - 1).choose (m - 1) :=
        mul_choose_eq_mul_choose_pred hm1 hU_card
      have h2 : (m - 1) * (#U - 1).choose (m - 1) = (#U - 1) * (#U - 2).choose (m - 2) :=
        mul_choose_eq_mul_choose_pred (by omega) (by omega)
      calc m * (m - 1) * (#U).choose m = (m - 1) * (m * (#U).choose m) := by ring
        _ = (m - 1) * (#U * (#U - 1).choose (m - 1)) := by rw [h1]
        _ = #U * ((m - 1) * (#U - 1).choose (m - 1)) := by ring
        _ = #U * ((#U - 1) * (#U - 2).choose (m - 2)) := by rw [h2]
        _ = #U * (#U - 1) * (#U - 2).choose (m - 2) := by ring
    have hch2_pos : (0 : ℝ) < ((#U - 2).choose (m - 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m - 2 ≤ #U - 2 by omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hU1_pos : (0 : ℝ) < ((#U - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < #U - 1 by omega)
    have hEU_ge :
        3 / 8 * ε * ((n : ℝ) ^ 2) * (#U : ℝ) * ((#U - 1 : ℕ) : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) ≤
          (inducedEdgeCount G U : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hchr : (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((#U).choose m : ℝ) =
          (#U : ℝ) * ((#U - 1 : ℕ) : ℝ) * ((#U - 2).choose (m - 2) : ℝ) := by
        exact_mod_cast hch_id
      have hmul := mul_le_mul_of_nonneg_left hcaseB (show 0 ≤
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) by positivity)
      have hrew : ((#U - 2).choose (m - 2) : ℝ) *
            (3 / 8 * ε * ((n : ℝ) ^ 2) * (#U : ℝ) * ((#U - 1 : ℕ) : ℝ)) ≤
          ((#U - 2).choose (m - 2) : ℝ) *
            ((inducedEdgeCount G U : ℝ) * ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) := by
        have : (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (((#U).choose m : ℝ) * (3 / 8 * ε * ((n : ℝ) ^ 2))) =
            ((#U - 2).choose (m - 2) : ℝ) *
              (3 / 8 * ε * ((n : ℝ) ^ 2) * (#U : ℝ) * ((#U - 1 : ℕ) : ℝ)) := by
          calc _ = ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((#U).choose m : ℝ)) *
                  (3 / 8 * ε * ((n : ℝ) ^ 2)) := by ring
            _ = _ := by rw [hchr]; ring
        linarith
      exact le_of_mul_le_mul_left hrew hch2_pos
    -- Apply `hypergraph_edges_bound_finset` at `ℓ = 2` to `G[U]`
    let EU : Finset (Finset V) :=
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ U).image Sym2.toFinset
    have hEU_spec : ∀ e ∈ EU, e ⊆ U ∧ e.card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
      rcases Finset.mem_filter.mp hs with ⟨hsG, hsU⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hsG
        have hpair : s(a, b).toFinset = {a, b} := by ext x; simp [Sym2.mem_toFinset]
        rw [hpair]
        exact ⟨Finset.insert_subset (hsU a (by simp))
          (Finset.singleton_subset_iff.mpr (hsU b (by simp))), Finset.card_pair hadj.ne⟩
    have hEU_card : #EU = inducedEdgeCount G U := by
      rw [inducedEdgeCount_eq_card]
      refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ heq => ?_
      have h1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hs₁).1
      have h2 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hs₂).1
      induction s₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hp1 : s(a₁, b₁).toFinset = {a₁, b₁} := by ext x; simp [Sym2.mem_toFinset]
          have hp2 : s(a₂, b₂).toFinset = {a₂, b₂} := by ext x; simp [Sym2.mem_toFinset]
          rw [hp1, hp2] at heq
          have ha : a₁ ∈ ({a₂, b₂} : Finset V) := by rw [← heq]; simp
          have hb : b₁ ∈ ({a₂, b₂} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl h1.ne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl h1.ne
    have hEU_deg : ∀ v ∈ U, #(EU.filter fun e => v ∈ e) = gDegIn G U v := by
      intro v hvU
      rw [gDegIn_eq_card]
      symm
      refine Finset.card_bij (fun w _ => ({v, w} : Finset V)) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwU, hadj⟩
        rw [Finset.mem_filter]
        refine ⟨?_, by simp⟩
        rw [Finset.mem_image]
        refine ⟨s(v, w), ?_, by ext x; simp [Sym2.mem_toFinset]⟩
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hadj, fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hne1 : v ≠ w₁ := (Finset.mem_filter.mp hw₁).2.ne
        have hw1_mem : w₁ ∈ ({v, w₂} : Finset V) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_mem
        rcases hw1_mem with hvw | hww
        · exact absurd hvw.symm hne1
        · exact hww
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heEU, hve⟩
        rcases Finset.mem_image.mp heEU with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨hsG, hsU⟩
        induction s using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hsG
          have hpair : s(a, b).toFinset = {a, b} := by ext x; simp [Sym2.mem_toFinset]
          rw [hpair] at hve ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨hsU b (by simp), hadj⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨hsU a (by simp), hadj.symm⟩, Finset.pair_comm v a⟩
    have hbound := hypergraph_edges_bound_finset (show 2 ≤ 2 from le_rfl) U EU hEU_spec
    dsimp only at hbound
    rw [hEU_card, Nat.choose_one_right] at hbound
    set H := U.filter fun v => (inducedEdgeCount G U : ℝ) / (#U : ℝ) < (gDegIn G U v : ℝ)
    have hH_eq :
        (U.filter fun v =>
          ((2 - 1 : ℕ) * inducedEdgeCount G U : ℝ) / (#U : ℝ) <
            (#(EU.filter fun e => v ∈ e) : ℝ)) = H := by
      ext v
      simp only [H, Finset.mem_filter]
      constructor <;> rintro ⟨hvU, hlt⟩
      · refine ⟨hvU, ?_⟩
        rw [hEU_deg v hvU] at hlt
        simpa using hlt
      · refine ⟨hvU, ?_⟩
        rw [hEU_deg v hvU]
        simpa using hlt
    rw [hH_eq] at hbound
    have hm_le_M : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m ≤ M by omega)
    have hm1_le_M : ((m - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m - 1 ≤ M by omega)
    by_cases hlow : (gDegIn G Ct u : ℝ) ≤ (inducedEdgeCount G U : ℝ) / (#U : ℝ)
    · -- Subcase B1: every vertex in `H` has degree > `deg_{C_t}(u)` and is removed from `C_{t+1}`
      have hH_sub : H ⊆ U \ (Ct1 \ C) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwU, hwgt⟩
        have hwCt : w ∈ Ct := (Finset.mem_sdiff.mp hwU).1
        have hgt_nat : gDegIn G Ct u < gDegIn G Ct w := by
          have h1 : (gDegIn G Ct u : ℝ) < (gDegIn G U w : ℝ) := lt_of_le_of_lt hlow hwgt
          have h2 : (gDegIn G U w : ℝ) ≤ (gDegIn G Ct w : ℝ) := by
            exact_mod_cast gDegIn_mono G Finset.sdiff_subset w
          exact_mod_cast (lt_of_lt_of_le h1 h2)
        have hwnotCt1 : w ∉ Ct1 := hCrem w hwCt (Or.inr (Or.inr hgt_nat))
        exact Finset.mem_sdiff.mpr ⟨hwU, fun h => hwnotCt1 (Finset.mem_sdiff.mp h).1⟩
      have hsub_U : Ct1 \ C ⊆ U := Finset.sdiff_subset_sdiff hCt1_sub le_rfl
      have hH_le : #H ≤ #U - #(Ct1 \ C) := by
        rw [← Finset.card_sdiff_of_subset hsub_U]; exact Finset.card_le_card hH_sub
      have hH_ge : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ)) ≤ (#H : ℝ) := by
        have h1 : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) ≤
            (inducedEdgeCount G U : ℝ) / ((#U - 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hU1_pos]
          have hrew : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) *
              ((#U - 1 : ℕ) : ℝ) =
              3 / 8 * ε * ((n : ℝ) ^ 2) * (#U : ℝ) * ((#U - 1 : ℕ) : ℝ) /
                ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by ring
          rw [hrew]; exact hEU_ge
        have h2 : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ)) ≤
            (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
          gcongr
        exact h2.trans (h1.trans hbound)
      have hcast : (#(Ct1 \ C) : ℝ) + (#H : ℝ) ≤ (#U : ℝ) := by
        have : #(Ct1 \ C) + #H ≤ #U := by omega
        exact_mod_cast this
      linarith
    · -- Subcase B2: `deg_{C_t}(u) > E_2 / |U| ≥ 3/8 ε n^2 |U| / (m M)`
      push Not at hlow
      have hratio : (#U : ℝ) / (m : ℝ) ≤ ((#U - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hm1_pos]
        have hnat : #U * (m - 1) ≤ (#U - 1) * m := by
          have h1 : #U * (m - 1) + #U = #U * m := by
            calc #U * (m - 1) + #U = #U * ((m - 1) + 1) := by ring
              _ = #U * m := by rw [Nat.sub_add_cancel hm1]
          have h2 : (#U - 1) * m + m = #U * m := by
            calc (#U - 1) * m + m = ((#U - 1) + 1) * m := by ring
              _ = #U * m := by rw [Nat.sub_add_cancel (by omega)]
          omega
        exact_mod_cast hnat
      have hu_ge :
          (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ)) ≤ (gDegIn G Ct u : ℝ) := by
        have h1 : (3 / 8) * ε * ((n : ℝ) ^ 2) * ((#U - 1 : ℕ) : ℝ) /
            ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) ≤ (inducedEdgeCount G U : ℝ) / (#U : ℝ) := by
          rw [le_div_iff₀ hU_pos]
          have hrew : (3 / 8) * ε * ((n : ℝ) ^ 2) * ((#U - 1 : ℕ) : ℝ) /
              ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * (#U : ℝ) =
              3 / 8 * ε * ((n : ℝ) ^ 2) * (#U : ℝ) * ((#U - 1 : ℕ) : ℝ) /
                ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by ring
          rw [hrew]; exact hEU_ge
        have h2 : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (m : ℝ)) ≤
            (3 / 8) * ε * ((n : ℝ) ^ 2) * ((#U - 1 : ℕ) : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
          have hL : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (m : ℝ)) =
              ((3 / 8) * ε * ((n : ℝ) ^ 2) / (m : ℝ)) * ((#U : ℝ) / (m : ℝ)) := by ring
          have hR : (3 / 8) * ε * ((n : ℝ) ^ 2) * ((#U - 1 : ℕ) : ℝ) /
              ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) =
              ((3 / 8) * ε * ((n : ℝ) ^ 2) / (m : ℝ)) *
                (((#U - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by ring
          rw [hL, hR]
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
        have h3 : (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (M : ℝ)) ≤
            (3 / 8) * ε * ((n : ℝ) ^ 2) * (#U : ℝ) / ((m : ℝ) * (m : ℝ)) := by
          gcongr
        exact h3.trans (h2.trans (h1.trans hlow.le))
      have hcast : (#(Ct1 \ C) : ℝ) + (gDegIn G Ct u : ℝ) ≤ (#U : ℝ) := by
        have : #(Ct1 \ C) + gDegIn G Ct u ≤ #U := by omega
        exact_mod_cast this
      linarith

/-- Exponential decay helper valid for all `γ : ℝ` (even when `γ > 1`). -/
theorem exp_decay_of_step {a : ℕ → ℝ} {γ : ℝ} {T : ℕ} (hnn : ∀ k, 0 ≤ a k)
    (hstep : ∀ k < T, a (k + 1) ≤ (1 - γ) * a k) :
    ∀ k ≤ T, a k ≤ Real.exp (-(γ * (k : ℝ))) * a 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hkT
      have hprev := ih (by omega)
      have hs := hstep k (by omega)
      by_cases hle1 : γ ≤ 1
      · have h1m_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hle1
        have h1m_exp : 1 - γ ≤ Real.exp (-γ) := by
          have := Real.add_one_le_exp (-γ); linarith
        calc a (k + 1) ≤ (1 - γ) * a k := hs
          _ ≤ Real.exp (-γ) * a k := mul_le_mul_of_nonneg_right h1m_exp (hnn k)
          _ ≤ Real.exp (-γ) * (Real.exp (-(γ * (k : ℝ))) * a 0) :=
              mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
          _ = Real.exp (-γ + -(γ * (k : ℝ))) * a 0 := by rw [← mul_assoc, ← Real.exp_add]
          _ = Real.exp (-(γ * ((k + 1 : ℕ) : ℝ))) * a 0 := by push_cast; congr 2; ring
      · push Not at hle1
        have hle0 : a (k + 1) ≤ 0 := hs.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn k))
        exact hle0.trans (mul_nonneg (Real.exp_pos _).le (hnn 0))

/-- **Lemma `lem:GCL-indepset` (Blais–Seth FOCS 2023 Lemma 5, `main.tex:979-987`)**:
proved unconditionally under standard Lean axioms for Algorithm 2's inner containers `C_t` with
`ρ' := ⌈ρ n⌉ / n` (equal to `ρ` whenever `ρ n ∈ ℕ`). For every independent set `I` in a graph `G`
that is `ε`-far from `HasRhoIndepSet ρ`, there exists `1 ≤ t ≤ (8 (ρ')^2 / ε) ln(2 ρ' / ε)` such
that `|C_t| ≤ (ρ' - t * ε / (8 ρ' ln(2 ρ' / ε))) n` and `e(G[C_t]) ≤ ε n^2 / 4`. -/
theorem graph_container_lemma_indepset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    let n := Fintype.card V
    let ρ' := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * Real.log (2 * ρ' / ε) ∧
      (#(starInnerContainer G I t) : ℝ) ≤
        (ρ' - (t : ℝ) * (ε / (8 * ρ' * Real.log (2 * ρ' / ε)))) * (n : ℝ) ∧
      (inducedEdgeCount G (starInnerContainer G I t) : ℝ) ≤ ε * ((n : ℝ) ^ 2) / 4 := by
  classical
  intro n ρ'
  set M := Nat.ceil (ρ * (n : ℝ))
  have ⟨hM2, hMn, hρle, hρ'1, hεlt, h4lt, hLgt, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2
  change M ≤ n at hMn
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set L := Real.log (2 * ρ' / ε)
  have hL_pos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have hM_eq : ρ' * (n : ℝ) = (M : ℝ) := div_mul_cancel₀ (M : ℝ) hn_pos.ne'
  -- Let `t₀` be the least `t` with `e(G[C_t]) ≤ ε n^2 / 4`
  have hex_t0 : ∃ t : ℕ, (inducedEdgeCount G (starInnerContainer G I t) : ℝ) ≤
      ε * ((n : ℝ) ^ 2) / 4 := by
    refine ⟨(#I + 1) / 2 + 1, ?_⟩
    have hCeq := (starContainers_terminal G hI (Nat.lt_succ_self _)).2.1
    rw [hCeq, inducedEdgeCount_eq_zero_of_isIndepSet G hI, Nat.cast_zero]
    positivity
  set t₀ := Nat.find hex_t0
  have ht0_spec : (inducedEdgeCount G (starInnerContainer G I t₀) : ℝ) ≤
      ε * ((n : ℝ) ^ 2) / 4 := Nat.find_spec hex_t0
  have ht0_min : ∀ t < t₀, ε * ((n : ℝ) ^ 2) / 4 <
      (inducedEdgeCount G (starInnerContainer G I t) : ℝ) := fun t ht =>
    lt_of_not_ge (Nat.find_min hex_t0 ht)
  have ht0_ge1 : 1 ≤ t₀ := by
    by_contra h0
    have h0eq : t₀ = 0 := by omega
    rw [h0eq, (starContainers_zero G I).2.1] at ht0_spec
    have huniv := hS_edges Finset.univ (by rw [Finset.card_univ]; exact hMn)
    have hpos : 0 < ε * ((n : ℝ) ^ 2) := by positivity
    linarith
  have ht0_le_term : t₀ ≤ (#I + 1) / 2 + 1 := by
    refine Nat.find_min' hex_t0 ?_
    have hCeq := (starContainers_terminal G hI (Nat.lt_succ_self _)).2.1
    rw [hCeq, inducedEdgeCount_eq_zero_of_isIndepSet G hI, Nat.cast_zero]
    positivity
  set C := starInnerContainer G I t₀
  have hC_lt_M : #C < M := by
    by_contra hge
    push Not at hge
    have he := hS_edges C hge
    have hpos : 0 < ε * ((n : ℝ) ^ 2) := by positivity
    linarith
  set m := M - #C
  have hm1 : 1 ≤ m := by omega
  have hm_le_M : m ≤ M := Nat.sub_le M #C
  set α : ℝ := (m : ℝ) / (n : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα_le_ρ' : α ≤ ρ' := div_le_div_of_nonneg_right (by exact_mod_cast hm_le_M) hn_pos.le
  -- Lower bound `m * M > (3/4) ε n^2`, hence `ρ' * α / ε > 3/4` and `α > ε / (2 ρ')`
  have hmM_gt : 3 / 4 * ε * ((n : ℝ) ^ 2) ≤ (m : ℝ) * (M : ℝ) := by
    have hcard_compl : m ≤ #(Finset.univ \ C) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
      omega
    obtain ⟨R, hRsub, hRc⟩ := Finset.exists_subset_card_eq hcard_compl
    have hdisj : Disjoint C R := Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
    have hcard : #(C ∪ R) = M := by rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
    have htot := hS_edges (C ∪ R) hcard.ge
    have hdecomp : (inducedEdgeCount G (C ∪ R) : ℝ) =
        (inducedEdgeCount G C : ℝ) + (crossEdgeCount G C R : ℝ) +
        (inducedEdgeCount G R : ℝ) := by
      exact_mod_cast inducedEdgeCount_union_disjoint G hdisj
    have hcr_le : crossEdgeCount G C R ≤ #C * m := by
      rw [crossEdgeCount_eq_card, ← hRc]
      calc #((C ×ˢ R).filter fun p => G.Adj p.1 p.2) ≤ #(C ×ˢ R) := Finset.card_filter_le _ _
        _ = #C * #R := Finset.card_product C R
    have hR_le : inducedEdgeCount G R ≤ m * m := by
      have h1 : inducedEdgeCount G R ≤ m.choose 2 := by
        rw [← hRc]; exact inducedEdgeCount_le_choose_two G R
      rw [Nat.choose_two_right] at h1
      exact h1.trans ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1)))
    have hsum_le : crossEdgeCount G C R + inducedEdgeCount G R ≤ m * M := by
      have hCM : #C + m = M := by omega
      calc crossEdgeCount G C R + inducedEdgeCount G R ≤ #C * m + m * m :=
        Nat.add_le_add hcr_le hR_le
        _ = m * (#C + m) := by ring
        _ = m * M := by rw [hCM]
    have hsum_r : (crossEdgeCount G C R : ℝ) + (inducedEdgeCount G R : ℝ) ≤ (m : ℝ) * (M : ℝ) := by
      exact_mod_cast hsum_le
    linarith
  have hρα_ge : (3 / 4 : ℝ) ≤ ρ' * α / ε := by
    rw [le_div_iff₀ hε0]
    have heq : ρ' * α = ((m : ℝ) * (M : ℝ)) / ((n : ℝ) ^ 2) := by
      dsimp only [ρ', α]; ring
    rw [heq, le_div_iff₀ (by positivity)]
    linarith
  have hα_gt : ε / (2 * ρ') < α := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 3 / 4 * ε ≤ ρ' * α := (le_div_iff₀ hε0).mp hρα_ge
    nlinarith
  have hlog_inv_lt : Real.log (1 / α) < L := by
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_div_iff₀ hα_pos hε0]
    have := (div_lt_iff₀ (by positivity)).mp hα_gt
    linarith
  -- Define `t*`: largest `t < t₀` with `|C_t| ≥ M`
  let bigSet := (Finset.range t₀).filter fun t => M ≤ #(starInnerContainer G I t)
  have hbig_ne : bigSet.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht0_ge1, by
      rw [(starContainers_zero G I).2.1, Finset.card_univ]; exact hMn⟩⟩
  set tstar := bigSet.max' hbig_ne
  have htstar_mem : tstar ∈ bigSet := Finset.max'_mem bigSet hbig_ne
  have htstar_lt_t0 : tstar < t₀ := Finset.mem_range.mp (Finset.mem_filter.mp htstar_mem).1
  have htstar_ge_M : M ≤ #(starInnerContainer G I tstar) := (Finset.mem_filter.mp htstar_mem).2
  have hafter_lt_M : ∀ t, tstar < t → t ≤ t₀ → #(starInnerContainer G I t) < M := by
    intro t ht1 ht2
    by_cases heq : t = t₀
    · exact heq ▸ hC_lt_M
    · by_contra hge
      push Not at hge
      have hmem : t ∈ bigSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have hle := Finset.le_max' bigSet t hmem
      omega
  -- Phase 1: exponential shrinking up to `t*` gives `t* ≤ (8 / 3) * (ρ' * α / ε) * L`
  set γ : ℝ := (3 / 8) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hdecay : (#(starInnerContainer G I tstar \ C) : ℝ) ≤
      Real.exp (-(γ * (tstar : ℝ))) * (#(starInnerContainer G I 0 \ C) : ℝ) := by
    refine exp_decay_of_step (a := fun k => (#(starInnerContainer G I k \ C) : ℝ))
      (fun k => Nat.cast_nonneg _) (fun k hk => ?_) tstar le_rfl
    have hk_lt_term : 2 * k < #I := by omega
    have hCsub : C ⊆ starInnerContainer G I (k + 1) :=
      starInnerContainer_antitone G hI (by omega)
    have hCk_ge : M ≤ #(starInnerContainer G I k) :=
      htstar_ge_M.trans (Finset.card_le_card (starInnerContainer_antitone G hI (by omega)))
    exact innerContainer_shrinking_step hρ0 hρ1 hε0 hfar hI hk_lt_term hCsub hCk_ge hC_lt_M ht0_spec
  have htstar_bound : (tstar : ℝ) ≤ (8 / 3) * (ρ' * α / ε) * L := by
    have hCsub_tstar : C ⊆ starInnerContainer G I tstar :=
      starInnerContainer_antitone G hI htstar_lt_t0.le
    have hlhs_ge : (m : ℝ) ≤ (#(starInnerContainer G I tstar \ C) : ℝ) := by
      have : m ≤ #(starInnerContainer G I tstar \ C) := by
        rw [Finset.card_sdiff_of_subset hCsub_tstar]; omega
      exact_mod_cast this
    have hrhs_le : (#(starInnerContainer G I 0 \ C) : ℝ) ≤ (n : ℝ) := by
      have : #(starInnerContainer G I 0 \ C) ≤ n := by
        calc _ ≤ #(Finset.univ : Finset V) := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Finset.card_univ
      exact_mod_cast this
    have hα_exp : α ≤ Real.exp (-(γ * (tstar : ℝ))) := by
      dsimp only [α]
      rw [div_le_iff₀ hn_pos]
      calc (m : ℝ) ≤ (#(starInnerContainer G I tstar \ C) : ℝ) := hlhs_ge
        _ ≤ Real.exp (-(γ * (tstar : ℝ))) * (#(starInnerContainer G I 0 \ C) : ℝ) := hdecay
        _ ≤ Real.exp (-(γ * (tstar : ℝ))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hrhs_le (Real.exp_pos _).le
    have hlog := Real.log_le_log hα_pos hα_exp
    rw [Real.log_exp] at hlog
    have hlog_neg : -Real.log α = Real.log (1 / α) := by
      rw [one_div, Real.log_inv]
    have hγt_le : γ * (tstar : ℝ) ≤ L := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hγ_eq : γ = (3 / 8) * (ε / (ρ' * α)) := by
      dsimp only [γ, ρ', α]
      rw [show Nat.ceil (ρ * (n : ℝ)) = M from rfl]
      field_simp [hn_pos.ne', hM_pos.ne', hm_pos.ne']
    rw [hγ_eq] at hγt_le
    have hinv : (8 / 3) * (ρ' * α / ε) * ((3 / 8) * (ε / (ρ' * α)) * (tstar : ℝ)) =
      (tstar : ℝ) := by
      field_simp [hε0.ne', hρ'_pos.ne', hα_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hγt_le (show 0 ≤ (8 / 3) * (ρ' * α / ε) by positivity)
    linarith
  -- Phase 2: for every `tstar + 2 ≤ t < t₀`, `|C_{t-1}| - |C_t| > ε n / (2 ρ')`
  have hphase2_step : ∀ t, tstar + 2 ≤ t → t < t₀ →
      ε * (n : ℝ) / (2 * ρ') <
        (#(starInnerContainer G I (t - 1)) : ℝ) - (#(starInnerContainer G I t) : ℝ) := by
    intro t ht1 ht2
    have hCt_lt_M : #(starInnerContainer G I t) < M := hafter_lt_M t (by omega) ht2.le
    have hCt_edges := ht0_min t ht2
    have hsum_deg : ε * ((n : ℝ) ^ 2) / 2 <
        ∑ w ∈ starInnerContainer G I t, (gDegIn G (starInnerContainer G I t) w : ℝ) := by
      have h2 : (2 : ℝ) * (inducedEdgeCount G (starInnerContainer G I t) : ℝ) =
          ∑ w ∈ starInnerContainer G I t, (gDegIn G (starInnerContainer G I t) w : ℝ) := by
        exact_mod_cast two_mul_inducedEdgeCount G (starInnerContainer G I t)
      linarith
    have hCt_ne : (starInnerContainer G I t).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_deg
      have : 0 < ε * ((n : ℝ) ^ 2) / 2 := by positivity
      linarith
    have hex_w : ∃ w ∈ starInnerContainer G I t,
        ε * (n : ℝ) / (2 * ρ') < (gDegIn G (starInnerContainer G I t) w : ℝ) := by
      by_contra hall
      push Not at hall
      have hle := Finset.sum_le_sum hall
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      have hC_le_M : (#(starInnerContainer G I t) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hCt_lt_M.le
      have hrhs : (#(starInnerContainer G I t) : ℝ) * (ε * (n : ℝ) / (2 * ρ')) ≤
          ε * ((n : ℝ) ^ 2) / 2 := by
        calc _ ≤ (M : ℝ) * (ε * (n : ℝ) / (2 * ρ')) :=
                mul_le_mul_of_nonneg_right hC_le_M (by positivity)
          _ = (ρ' * (n : ℝ)) * (ε * (n : ℝ) / (2 * ρ')) := by rw [hM_eq]
          _ = ε * ((n : ℝ) ^ 2) / 2 := by field_simp [hρ'_pos.ne']
      linarith
    rcases hex_w with ⟨w, hwCt, hwdeg⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have ht'_gen : 2 * t' < #I := by omega
    obtain ⟨u, _, _, _, humax, _, _, hCrem⟩ := starStep_witness G hI ht'_gen
    have hu_ge : gDegIn G (starInnerContainer G I (t' + 1)) w ≤
        gDegIn G (starInnerContainer G I t') u :=
      (gDegIn_mono G (starInnerContainer_antitone G hI (Nat.le_succ t')) w).trans (humax w hwCt)
    have hnbr : (starInnerContainer G I t').filter (fun x => G.Adj u x) ⊆
        starInnerContainer G I t' \ starInnerContainer G I (t' + 1) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxCt', hadj⟩
      exact Finset.mem_sdiff.mpr ⟨hxCt', hCrem x hxCt' (Or.inl hadj)⟩
    have hsub := starInnerContainer_antitone G hI (Nat.le_succ t')
    have hdiff_ge : gDegIn G (starInnerContainer G I t') u ≤
        #(starInnerContainer G I t') - #(starInnerContainer G I (t' + 1)) := by
      rw [gDegIn_eq_card, ← Finset.card_sdiff_of_subset hsub]
      exact Finset.card_le_card hnbr
    have hdiff_r : (gDegIn G (starInnerContainer G I (t' + 1)) w : ℝ) ≤
        (#(starInnerContainer G I t') : ℝ) - (#(starInnerContainer G I (t' + 1)) : ℝ) := by
      rw [← Nat.cast_sub (Finset.card_le_card hsub)]
      exact_mod_cast hu_ge.trans hdiff_ge
    linarith
  -- Telescope Phase 2 over `k ∈ range (t₀ - tstar - 2)`
  have hphase2_bound : ((t₀ - tstar - 2 : ℕ) : ℝ) ≤ 2 * ρ' * α / ε := by
    set d := t₀ - tstar - 2
    by_cases hd0 : d = 0
    · rw [hd0, Nat.cast_zero]; positivity
    · have hsum_lt : (d : ℝ) * (ε * (n : ℝ) / (2 * ρ')) ≤
          (#(starInnerContainer G I (tstar + 1)) : ℝ) -
          (#(starInnerContainer G I (tstar + 1 + d)) : ℝ) := by
        have htele : ∀ k : ℕ, k ≤ d →
            (k : ℝ) * (ε * (n : ℝ) / (2 * ρ')) ≤
              (#(starInnerContainer G I (tstar + 1)) : ℝ) -
              (#(starInnerContainer G I (tstar + 1 + k)) : ℝ) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have hst := hphase2_step (tstar + 1 + (k + 1)) (by omega) (by omega)
              have hsub1 : tstar + 1 + (k + 1) - 1 = tstar + 1 + k := by omega
              rw [hsub1] at hst
              push_cast
              linarith
        exact htele d le_rfl
      have hhi : (#(starInnerContainer G I (tstar + 1)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (hafter_lt_M (tstar + 1) (by omega) (by omega)).le
      have hlo : (#C : ℝ) ≤ (#(starInnerContainer G I (tstar + 1 + d)) : ℝ) := by
        exact_mod_cast Finset.card_le_card (starInnerContainer_antitone G hI (by omega))
      have hdiff_M : (M : ℝ) - (#C : ℝ) = α * (n : ℝ) := by
        dsimp only [α]
        rw [div_mul_cancel₀ _ hn_pos.ne', Nat.cast_sub hC_lt_M.le]
      have hstep : (d : ℝ) * (ε * (n : ℝ) / (2 * ρ')) ≤ α * (n : ℝ) := by linarith
      rw [le_div_iff₀ hε0]
      have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * ρ' / (n : ℝ) by positivity)
      have hL : (2 * ρ' / (n : ℝ)) * ((d : ℝ) * (ε * (n : ℝ) / (2 * ρ'))) = (d : ℝ) * ε := by
        field_simp [hn_pos.ne', hρ'_pos.ne']
      have hR : (2 * ρ' / (n : ℝ)) * (α * (n : ℝ)) = 2 * ρ' * α := by
        field_simp [hn_pos.ne']
      linarith
  -- Combine: `t₀ ≤ tstar + 2 + (t₀ - tstar - 2) ≤ (8 / 3 * L + 14 / 3) * (ρ' α / ε) ≤ 8 L (ρ' α /
  -- ε)`
  have ht0_le_nat : t₀ ≤ tstar + 2 + (t₀ - tstar - 2) := by omega
  have ht0_le_r : (t₀ : ℝ) ≤ (tstar : ℝ) + 2 + ((t₀ - tstar - 2 : ℕ) : ℝ) := by
    exact_mod_cast ht0_le_nat
  have h2_le : (2 : ℝ) ≤ (8 / 3) * (ρ' * α / ε) := by linarith
  have ht0_le_8L : (t₀ : ℝ) ≤ 8 * (ρ' * α / ε) * L := by
    have h1 : (t₀ : ℝ) ≤ (8 / 3 * L + 14 / 3) * (ρ' * α / ε) := by
      have : 2 * ρ' * α / ε = 2 * (ρ' * α / ε) := by ring
      linarith
    have hcoeff : 8 / 3 * L + 14 / 3 ≤ 8 * L := by linarith
    have hpos : 0 ≤ ρ' * α / ε := by positivity
    calc (t₀ : ℝ) ≤ (8 / 3 * L + 14 / 3) * (ρ' * α / ε) := h1
      _ ≤ (8 * L) * (ρ' * α / ε) := mul_le_mul_of_nonneg_right hcoeff hpos
      _ = 8 * (ρ' * α / ε) * L := by ring
  refine ⟨t₀, ht0_ge1, ?_, ?_, ht0_spec⟩
  · calc (t₀ : ℝ) ≤ 8 * (ρ' * α / ε) * L := ht0_le_8L
      _ ≤ 8 * (ρ' * ρ' / ε) * L := by
          have : 0 ≤ L := hL_pos.le
          gcongr
      _ = (8 * ρ' ^ 2 / ε) * L := by ring
  · have hα_ge : (t₀ : ℝ) * (ε / (8 * ρ' * L)) ≤ α := by
      have hmul := mul_le_mul_of_nonneg_right ht0_le_8L
        (show 0 ≤ ε / (8 * ρ' * L) by positivity)
      have hR : 8 * (ρ' * α / ε) * L * (ε / (8 * ρ' * L)) = α := by
        field_simp [hε0.ne', hρ'_pos.ne', hL_pos.ne']
      linarith
    have hC_eq : (#C : ℝ) = (ρ' - α) * (n : ℝ) := by
      have hsub : (#C : ℝ) = (M : ℝ) - (m : ℝ) := by
        have : #C + m = M := by omega
        have hr : (#C : ℝ) + (m : ℝ) = (M : ℝ) := by exact_mod_cast this
        linarith
      rw [hsub, ← hM_eq]
      dsimp only [α]
      rw [sub_mul, hM_eq, div_mul_cancel₀ _ hn_pos.ne']
    rw [hC_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) hn_pos.le

/-- Exact-integer corollary of `graph_container_lemma_indepset`: when `ρ * n` is an integer
(matching `main.tex:984` literally), `ρ' = ρ`. -/
theorem graph_container_lemma_indepset_of_int {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    (hM_int : ∃ M : ℕ, (M : ℝ) = ρ * (Fintype.card V : ℝ))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    let n := Fintype.card V
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ (8 * ρ ^ 2 / ε) * Real.log (2 * ρ / ε) ∧
      (#(starInnerContainer G I t) : ℝ) ≤
        (ρ - (t : ℝ) * (ε / (8 * ρ * Real.log (2 * ρ / ε)))) * (n : ℝ) ∧
      (inducedEdgeCount G (starInnerContainer G I t) : ℝ) ≤ ε * ((n : ℝ) ^ 2) / 4 := by
  intro n
  have ⟨hM2, hMn, _, _, _, _, _, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases hM_int with ⟨M, hM_eq⟩
  have hρ'_eq : (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ) = ρ := by
    rw [← hM_eq, Nat.ceil_natCast, hM_eq, mul_div_cancel_right₀ ρ hn_pos.ne']
  have h := graph_container_lemma_indepset hρ0 hρ1 hε0 hfar hI
  dsimp only at h
  rwa [hρ'_eq] at h

/-- **Lemma `lem:BSindepset` (Blais–Seth FOCS 2023 Lemma 5, container-family form,
`main.tex:258-267`)**: for every graph `G` on `n` vertices that is `ε`-far from
`HasRhoIndepSet ρ`, there is a collection of fingerprints `ℱ ⊆ P(V)` and a container map
`C : Finset V → Finset V` (using `t = ⌊|F| / 2⌋` for even fingerprints and explicit `C(F) = F`
when `|I| < 2 t`) covering every independent set `I` of `G` with `F ⊆ I ⊆ C(F)`,
`|F| ≤ (16 (ρ')^2 / ε) ln(2 ρ' / ε)`, and
`|C(F)| ≤ (ρ' - |F| * ε / (16 ρ' ln(2 ρ' / ε))) n`. -/
theorem graph_container_family_indepset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε) :
    let n := Fintype.card V
    let ρ' := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    ∃ (ℱ : Finset (Finset V)) (C : Finset V → Finset V),
      ∀ I : Finset V, G.IsIndepSet (I : Set V) →
        ∃ F ∈ ℱ, F ⊆ I ∧ I ⊆ C F ∧
          (#F : ℝ) ≤ (16 * ρ' ^ 2 / ε) * Real.log (2 * ρ' / ε) ∧
          (#(C F) : ℝ) ≤
            (ρ' - (#F : ℝ) * (ε / (16 * ρ' * Real.log (2 * ρ' / ε)))) * (n : ℝ) := by
  classical
  intro n ρ'
  set L := Real.log (2 * ρ' / ε)
  have ⟨_, _, hρle, _, _, _, hLgt, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  have hL_pos : 0 < L := by linarith
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  let C : Finset V → Finset V := fun F =>
    if (#(starInnerContainer G F (#F / 2)) : ℝ) ≤
        (ρ' - (#F : ℝ) * (ε / (16 * ρ' * L))) * (n : ℝ) then
      starInnerContainer G F (#F / 2)
    else
      F
  refine ⟨Finset.univ, C, fun I hI => ?_⟩
  obtain ⟨t, ht1, ht_le, hCt_le, _⟩ := graph_container_lemma_indepset hρ0 hρ1 hε0 hfar hI
  change (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L at ht_le
  change (#(starInnerContainer G I t) : ℝ) ≤
    (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) at hCt_le
  set F := starFingerprint G I t
  have hFI : F ⊆ I := starFingerprint_subset_core G hI t
  have hF_card : #F = min #I (2 * t) := card_starFingerprint G hI t
  have hF_le_2t : (#F : ℝ) ≤ 2 * (t : ℝ) := by
    have : #F ≤ 2 * t := hF_card ▸ min_le_right #I (2 * t)
    exact_mod_cast this
  have hF_size : (#F : ℝ) ≤ (16 * ρ' ^ 2 / ε) * L := by
    have h2x : 2 * ((8 * ρ' ^ 2 / ε) * L) = (16 * ρ' ^ 2 / ε) * L := by ring
    linarith
  have hbound_F : (#(starInnerContainer G I t) : ℝ) ≤
      (ρ' - (#F : ℝ) * (ε / (16 * ρ' * L))) * (n : ℝ) := by
    have hcoeff : 0 ≤ ε / (16 * ρ' * L) := by positivity
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hstep : (#F : ℝ) * (ε / (16 * ρ' * L)) ≤ (t : ℝ) * (ε / (8 * ρ' * L)) := by
      have : (2 * (t : ℝ)) * (ε / (16 * ρ' * L)) = (t : ℝ) * (ε / (8 * ρ' * L)) := by ring
      nlinarith
    exact hCt_le.trans (mul_le_mul_of_nonneg_right (by linarith) hn_nn)
  refine ⟨F, Finset.mem_univ F, hFI, ?_, hF_size, ?_⟩
  · dsimp only [C]
    split_ifs with hgood
    · by_cases h2t : 2 * t ≤ #I
      · have hF2t : #F = 2 * t := by rw [hF_card, min_eq_right h2t]
        have hdiv : #F / 2 = t := by omega
        rw [hdiv, (starContainer_closure G hI t).1]
        exact core_subset_starInnerContainer G hI t
      · have hFeq : F = I :=
        Finset.eq_of_subset_of_card_le hFI (by rw [hF_card, min_eq_left (by omega)])
        rw [hFeq]
        exact core_subset_starInnerContainer G hI _
    · -- `hgood` is false, so `2 * t > #I`, hence `F = I`!
      have h2t_gt : #I < 2 * t := by
        by_contra h2t
        push Not at h2t
        have hF2t : #F = 2 * t := by rw [hF_card, min_eq_right h2t]
        have hdiv : #F / 2 = t := by omega
        apply hgood
        rw [hdiv, (starContainer_closure G hI t).1]
        exact hbound_F
      have hFeq : F = I :=
        Finset.eq_of_subset_of_card_le hFI (by rw [hF_card, min_eq_left h2t_gt.le])
      rw [hFeq]
  · dsimp only [C]
    split_ifs with hgood
    · exact hgood
    · have hle : (#F : ℝ) ≤ (#(starInnerContainer G I t) : ℝ) := by
        exact_mod_cast Finset.card_le_card (hFI.trans (core_subset_starInnerContainer G hI t))
      exact hle.trans hbound_F

end BlaisSethContainerLemma

end Papers.arxiv_2403_18777
