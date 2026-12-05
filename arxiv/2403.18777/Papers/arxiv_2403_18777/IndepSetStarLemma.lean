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

public import Papers.arxiv_2403_18777.BlaisSethContainer
public import Papers.arxiv_2403_18777.Defs
public import Papers.arxiv_2403_18777.IndepSetStarContainer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Container Lemma for Independent Set Stars (`lem:GCL-indepset-queries` & `lem:ISstar`)

This module formalizes Section 4.4 (`lem:GCL-indepset-queries`, `main.tex:992-1051`) and Section 1.2
(`lem:ISstar`, `main.tex:362-374`) of Eric Blais and Cameron Seth, *New Graph and Hypergraph
Container Lemmas with Applications in Property Testing* (`arXiv:2403.18777`), unconditionally under
standard Lean axioms.

## Main results

* `Papers.arxiv_2403_18777.graph_container_lemma_indepset_queries` (`lem:GCL-indepset-queries`):
  for every graph `G` that is `ε`-far from `HasRhoIndepSet ρ` and every independent set `I`, there
  exists `1 ≤ t ≤ (8 (ρ')^2 / ε) ln(2 ρ' / ε)` (with `ρ' = ⌈ρ n⌉ / n`) such that either
  `t ≥ 4 ρ' ln(2 ρ' / ε) / √ε` and `|C_t| ≤ (ρ' - t ε / (8 ρ' ln(2 ρ' / ε))) n`, or
  `t < 4 ρ' ln(2 ρ' / ε) / √ε` and `|D_t| ≤ (ρ' - t ε / (8 ρ' ln(2 ρ' / ε))) n`.
* `Papers.arxiv_2403_18777.literal_lem_ISstar_counterexample`: concrete `Fin 10` counterexample
  (`K_1 ⊔ K_9`, `ρ = 1/2`, `ε = 1/100`) refuting the literal small-core container-family statement
  of `lem:ISstar` (`main.tex:362-374`) even with a nonempty core `I = {0}`.
* `Papers.arxiv_2403_18777.indepSetStar_container_family_indexed`: sharp repaired container-family
  form of `lem:ISstar` indexed by `(F, t)`, valid for all independent set stars `(I, J)`.
* `Papers.arxiv_2403_18777.indepSetStar_container_family_large_core`: sharp repaired pure-function
  `C, D : Finset V → Finset V` form of `lem:ISstar`, valid for every independent set star whose core
  satisfies `|I| ≥ (16 (ρ')^2 / ε) ln(2 ρ' / ε)`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Sections 1.2 & 4.4.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset SimpleGraph Cslib.DenseGraphTesting SemiHomogeneousPartitionProp

/-! ### 1. Helper Bounds for Phase 1 & Phase 2 Outer-Container Shrinking -/

section OuterPhaseHelpers

/-- Combined-margin shrinking with an inner core `C₀ ⊆ D ∩ C_{t+1}` whose incident edges in `D`
number at most `ε n^2 / 4` and whose complement margin `M - |C₀| ≤ 0.57 √ε n`:
`|D_{t+1} \ D| ≤ (1 - (1 / 2) * ε n^2 / (m * M)) * |D_t \ D|`. -/
private lemma outerContainer_shrinking_with_core {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I D C₀ : Finset V} (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : 2 * t < #I)
    (hDsub : D ⊆ starOuterContainer G I (t + 1))
    (hC₀D : C₀ ⊆ D) (hC₀Ct1 : C₀ ⊆ starInnerContainer G I (t + 1))
    (hDt_ge : Nat.ceil (ρ * (Fintype.card V : ℝ)) ≤ #(starOuterContainer G I t))
    (hD_lt : #D < Nat.ceil (ρ * (Fintype.card V : ℝ)))
    (hC₀_edges :
      (inducedEdgeCount G C₀ : ℝ) + (crossEdgeCount G C₀ (D \ C₀) : ℝ) ≤
        ε * ((Fintype.card V : ℝ) ^ 2) / 4)
    (hC₀_size :
      ((Nat.ceil (ρ * (Fintype.card V : ℝ)) - #C₀ : ℕ) : ℝ) ≤
        (0.57 : ℝ) * Real.sqrt ε * (Fintype.card V : ℝ)) :
    let n := Fintype.card V
    let M := Nat.ceil (ρ * (n : ℝ))
    let m := M - #D
    (#(starOuterContainer G I (t + 1) \ D) : ℝ) ≤
      (1 - (1 / 2) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ))) *
        (#(starOuterContainer G I t \ D) : ℝ) := by
  classical
  intro n M m
  have ⟨hM2, hMn, _, _, hεlt, _, _, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2
  change M ≤ n at hMn
  change M ≤ #(starOuterContainer G I t) at hDt_ge
  change #D < M at hD_lt
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hEcross_pos : 0 < (1 / 2 : ℝ) * ε * ((n : ℝ) ^ 2) := by positivity
  set C' := D ∩ starInnerContainer G I (t + 1)
  have hC₀subC' : C₀ ⊆ C' := Finset.subset_inter hC₀D hC₀Ct1
  have hcross : ∀ R ∈ (starOuterContainer G I t \ D).powersetCard m,
      (1 / 2 : ℝ) * ε * ((n : ℝ) ^ 2) ≤ (crossEdgeCount G C' R : ℝ) := by
    intro R hR
    rcases Finset.mem_powersetCard.mp hR with ⟨hRU, hRc⟩
    have hdisjDR : Disjoint D R :=
      Finset.disjoint_of_subset_right hRU Finset.disjoint_sdiff
    have hcardDR : #(D ∪ R) = M := by
      rw [Finset.card_union_of_disjoint hdisjDR, hRc]; omega
    have htot := hS_edges (D ∪ R) hcardDR.ge
    have hdisj1 : Disjoint (D \ C₀) R :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjDR
    have hdisj2 : Disjoint C₀ ((D \ C₀) ∪ R) :=
      Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_sdiff, Finset.disjoint_of_subset_left hC₀D hdisjDR⟩
    have hunion : D ∪ R = C₀ ∪ ((D \ C₀) ∪ R) := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hC₀D]
    have hdecomp : inducedEdgeCount G (D ∪ R) =
        inducedEdgeCount G C₀ + crossEdgeCount G C₀ (D \ C₀) + crossEdgeCount G C₀ R +
        inducedEdgeCount G ((D \ C₀) ∪ R) := by
      rw [hunion, inducedEdgeCount_union_disjoint G hdisj2]
      have hcr : crossEdgeCount G C₀ ((D \ C₀) ∪ R) =
          crossEdgeCount G C₀ (D \ C₀) + crossEdgeCount G C₀ R := by
        rw [crossEdgeCount_eq_sum_gDegIn, crossEdgeCount_eq_sum_gDegIn,
          crossEdgeCount_eq_sum_gDegIn, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => gDegIn_union_disjoint G hdisj1 v
      omega
    have hcard_rest : #((D \ C₀) ∪ R) = M - #C₀ := by
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff_of_subset hC₀D, hRc]
      have hle : #C₀ ≤ #D := Finset.card_le_card hC₀D
      omega
    have hrest_edges : (inducedEdgeCount G ((D \ C₀) ∪ R) : ℝ) ≤
        (1 / 4 : ℝ) * ε * ((n : ℝ) ^ 2) := by
      have h1 : inducedEdgeCount G ((D \ C₀) ∪ R) ≤ (M - #C₀).choose 2 := by
        rw [← hcard_rest]; exact inducedEdgeCount_le_choose_two G _
      have h2 : ((M - #C₀).choose 2 : ℝ) ≤ ((M - #C₀ : ℕ) : ℝ) ^ 2 / 2 := by
        have hnat : 2 * (M - #C₀).choose 2 ≤ (M - #C₀) * (M - #C₀) := by
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hr : 2 * ((M - #C₀).choose 2 : ℝ) ≤ ((M - #C₀ : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast hnat
        linarith
      have hsq : ((M - #C₀ : ℕ) : ℝ) ^ 2 ≤ ((0.57 : ℝ) * Real.sqrt ε * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hC₀_size 2
      have hsq_eq : ((0.57 : ℝ) * Real.sqrt ε * (n : ℝ)) ^ 2 =
          (0.57 : ℝ) ^ 2 * ε * ((n : ℝ) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le]
      have h1r : (inducedEdgeCount G ((D \ C₀) ∪ R) : ℝ) ≤ ((M - #C₀).choose 2 : ℝ) := by
        exact_mod_cast h1
      have hconst : (0.57 : ℝ) ^ 2 / 2 ≤ 1 / 4 := by norm_num
      have hεn2 : 0 ≤ ε * ((n : ℝ) ^ 2) := by positivity
      nlinarith
    have hdecomp_r : (inducedEdgeCount G (D ∪ R) : ℝ) =
        (inducedEdgeCount G C₀ : ℝ) + (crossEdgeCount G C₀ (D \ C₀) : ℝ) +
        (crossEdgeCount G C₀ R : ℝ) + (inducedEdgeCount G ((D \ C₀) ∪ R) : ℝ) := by
      exact_mod_cast hdecomp
    have hcr_mono : crossEdgeCount G C₀ R ≤ crossEdgeCount G C' R := by
      rw [crossEdgeCount_eq_sum_gDegIn, crossEdgeCount_eq_sum_gDegIn]
      exact Finset.sum_le_sum_of_subset hC₀subC'
    have hcr_r : (crossEdgeCount G C₀ R : ℝ) ≤ (crossEdgeCount G C' R : ℝ) := by
      exact_mod_cast hcr_mono
    linarith
  have hbase := outerContainer_shrinking_of_cross hI ht hm1 hDsub (by omega) hEcross_pos hcross
  have hC'_le_M : (#C' : ℝ) ≤ (M : ℝ) := by
    have : #C' ≤ #D := Finset.card_le_card Finset.inter_subset_left
    exact_mod_cast (show #C' ≤ M by omega)
  have hC'_pos : (0 : ℝ) < (#C' : ℝ) := by
    by_contra h0
    have hC'0 : #C' = 0 := by
      have : (#C' : ℝ) ≤ 0 := not_lt.mp h0
      have heq : (#C' : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast heq
    have hC₀0 : #C₀ = 0 := by
      have := Finset.card_le_card hC₀subC'; omega
    rw [hC₀0, Nat.sub_zero] at hC₀_size
    have hM_sq : (M : ℝ) ^ 2 ≤ (0.57 : ℝ) ^ 2 * ε * ((n : ℝ) ^ 2) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hC₀_size 2
      rwa [mul_pow, mul_pow, Real.sq_sqrt hε0.le] at hsq
    have hεn2 : ε * ((n : ℝ) ^ 2) < (M : ℝ) ^ 2 / 2 := by
      change ε < ((M : ℝ) / (n : ℝ)) ^ 2 / 2 at hεlt
      rw [div_pow, div_div, lt_div_iff₀ (by positivity)] at hεlt
      linarith
    have : (0.57 : ℝ) ^ 2 < 1 / 2 := by norm_num
    nlinarith
  have hdiv_le : (1 / 2 : ℝ) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ)) ≤
      (1 / 2 : ℝ) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (#C' : ℝ)) := by
    gcongr
  exact hbase.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- Phase 1 exponential-decay bound: if `D ⊆ D_T`, `C₀ ⊆ D ∩ C_T` satisfies
`e(C₀) + e(C₀, D \ C₀) ≤ ε n^2 / 4`
and `M - |C₀| ≤ 0.57 √ε n`, and every `t < T` with `|D_t| ≥ M` is a genuine step (`2 * t < #I`),
then EVERY `t ≤ T` with `|D_t| ≥ M` satisfies `t ≤ (2 ρ' α / ε) ln(1 / α)` where `α =
  (M - |D|) / n`. -/
private lemma outer_phase1_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I D C₀ : Finset V} (hI : G.IsIndepSet (I : Set V)) {T : ℕ}
    (hDsub : D ⊆ starOuterContainer G I T)
    (hC₀D : C₀ ⊆ D) (hC₀CT : C₀ ⊆ starInnerContainer G I T)
    (hD_lt : #D < Nat.ceil (ρ * (Fintype.card V : ℝ)))
    (hgen : ∀ t < T, Nat.ceil (ρ * (Fintype.card V : ℝ)) ≤ #(starOuterContainer G I t) → 2 * t < #I)
    (hC₀_edges :
      (inducedEdgeCount G C₀ : ℝ) + (crossEdgeCount G C₀ (D \ C₀) : ℝ) ≤
        ε * ((Fintype.card V : ℝ) ^ 2) / 4)
    (hC₀_size :
      ((Nat.ceil (ρ * (Fintype.card V : ℝ)) - #C₀ : ℕ) : ℝ) ≤
        (0.57 : ℝ) * Real.sqrt ε * (Fintype.card V : ℝ))
    {t : ℕ} (htT : t ≤ T) (hDt_ge : Nat.ceil (ρ * (Fintype.card V : ℝ)) ≤
      #(starOuterContainer G I t)) :
    let n := Fintype.card V
    let M := Nat.ceil (ρ * (n : ℝ))
    let ρ' := (M : ℝ) / (n : ℝ)
    let α := ((M - #D : ℕ) : ℝ) / (n : ℝ)
    (t : ℝ) ≤ (2 * ρ' * α / ε) * Real.log (1 / α) := by
  classical
  intro n M ρ' α
  have ⟨hM2, hMn, hρle, _, _, _, _, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2
  change M ≤ n at hMn
  change #D < M at hD_lt
  change M ≤ #(starOuterContainer G I t) at hDt_ge
  set m := M - #D
  have hm1 : 1 ≤ m := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have hα_pos : 0 < α := by positivity
  set γ : ℝ := (1 / 2) * ε * ((n : ℝ) ^ 2) / ((m : ℝ) * (M : ℝ))
  have hdecay : (#(starOuterContainer G I t \ D) : ℝ) ≤
      Real.exp (-(γ * (t : ℝ))) * (#(starOuterContainer G I 0 \ D) : ℝ) := by
    refine exp_decay_of_step (a := fun k => (#(starOuterContainer G I k \ D) : ℝ))
      (fun k => Nat.cast_nonneg _) (fun k hk => ?_) t le_rfl
    have hDk_ge : M ≤ #(starOuterContainer G I k) :=
      hDt_ge.trans (Finset.card_le_card (starOuterContainer_antitone G hI (by omega)))
    have hk_gen : 2 * k < #I := hgen k (by omega) hDk_ge
    have hDsub_k1 : D ⊆ starOuterContainer G I (k + 1) :=
      hDsub.trans (starOuterContainer_antitone G hI (by omega))
    have hC₀sub_k1 : C₀ ⊆ starInnerContainer G I (k + 1) :=
      hC₀CT.trans (starInnerContainer_antitone G hI (by omega))
    exact outerContainer_shrinking_with_core hρ0 hρ1 hε0 hfar hI hk_gen hDsub_k1 hC₀D hC₀sub_k1
      hDk_ge hD_lt hC₀_edges hC₀_size
  have hDsub_t : D ⊆ starOuterContainer G I t :=
    hDsub.trans (starOuterContainer_antitone G hI htT)
  have hlhs : (m : ℝ) ≤ (#(starOuterContainer G I t \ D) : ℝ) := by
    have : m ≤ #(starOuterContainer G I t \ D) := by
      rw [Finset.card_sdiff_of_subset hDsub_t]; omega
    exact_mod_cast this
  have hrhs : (#(starOuterContainer G I 0 \ D) : ℝ) ≤ (n : ℝ) := by
    have : #(starOuterContainer G I 0 \ D) ≤ n := by
      calc _ ≤ #(Finset.univ : Finset V) := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Finset.card_univ
    exact_mod_cast this
  have hα_exp : α ≤ Real.exp (-(γ * (t : ℝ))) := by
    dsimp only [α]
    rw [div_le_iff₀ hn_pos]
    calc (m : ℝ) ≤ (#(starOuterContainer G I t \ D) : ℝ) := hlhs
      _ ≤ Real.exp (-(γ * (t : ℝ))) * (#(starOuterContainer G I 0 \ D) : ℝ) := hdecay
      _ ≤ Real.exp (-(γ * (t : ℝ))) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hrhs (Real.exp_pos _).le
  have hlog := Real.log_le_log hα_pos hα_exp
  rw [Real.log_exp] at hlog
  have hlog_neg : -Real.log α = Real.log (1 / α) := by rw [one_div, Real.log_inv]
  have hγt_le : γ * (t : ℝ) ≤ Real.log (1 / α) := by linarith
  have hγ_eq : γ = ε / (2 * ρ' * α) := by
    dsimp only [γ, ρ', α]
    rw [show M - #D = m from rfl]
    field_simp [hn_pos.ne', hM_pos.ne', hm_pos.ne']
  rw [hγ_eq] at hγt_le
  have hmul := mul_le_mul_of_nonneg_left hγt_le (show 0 ≤ 2 * ρ' * α / ε by positivity)
  have hL : (2 * ρ' * α / ε) * (ε / (2 * ρ' * α) * (t : ℝ)) = (t : ℝ) := by
    field_simp [hε0.ne', hρ'_pos.ne', hα_pos.ne']
  linarith

/-- Phase 2 single-step outer-container drop: whenever `t ≥ 1`, `2 * (t - 1) < #I`, `|D_t| < M`,
and `∑_{v ∈ C_t} deg_{D_t}(v) > ε n^2 / 4`, removing the neighbors of `v_t` decreases `|D|` by
strictly more than `ε n / (4 ρ')`. -/
private lemma outer_phase2_step {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t : ℕ}
    (ht1 : 1 ≤ t) (ht_gen : 2 * (t - 1) < #I)
    (hDt_lt : #(starOuterContainer G I t) < Nat.ceil (ρ * (Fintype.card V : ℝ)))
    (hdeg_gt : ε * ((Fintype.card V : ℝ) ^ 2) / 4 <
      ∑ w ∈ starInnerContainer G I t, (gDegIn G (starOuterContainer G I t) w : ℝ)) :
    let n := Fintype.card V
    let ρ' := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    ε * (n : ℝ) / (4 * ρ') <
      (#(starOuterContainer G I (t - 1)) : ℝ) - (#(starOuterContainer G I t) : ℝ) := by
  classical
  intro n ρ'
  set M := Nat.ceil (ρ * (n : ℝ))
  have ⟨hM2, hMn, hρle, _, _, _, _, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2
  change M ≤ n at hMn
  change #(starOuterContainer G I t) < M at hDt_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have hM_eq : ρ' * (n : ℝ) = (M : ℝ) := div_mul_cancel₀ (M : ℝ) hn_pos.ne'
  have hCt_lt_M : #(starInnerContainer G I t) < M :=
    lt_of_le_of_lt (Finset.card_le_card (starInnerContainer_subset_outer G hI t)) hDt_lt
  have hCt_ne : (starInnerContainer G I t).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hdeg_gt
    have : 0 < ε * ((n : ℝ) ^ 2) / 4 := by positivity
    linarith
  have hex_w : ∃ w ∈ starInnerContainer G I t,
      ε * (n : ℝ) / (4 * ρ') < (gDegIn G (starOuterContainer G I t) w : ℝ) := by
    by_contra hall
    push Not at hall
    have hle := Finset.sum_le_sum hall
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hC_le_M : (#(starInnerContainer G I t) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hCt_lt_M.le
    have hrhs : (#(starInnerContainer G I t) : ℝ) * (ε * (n : ℝ) / (4 * ρ')) ≤
        ε * ((n : ℝ) ^ 2) / 4 := by
      calc _ ≤ (M : ℝ) * (ε * (n : ℝ) / (4 * ρ')) :=
              mul_le_mul_of_nonneg_right hC_le_M (by positivity)
        _ = (ρ' * (n : ℝ)) * (ε * (n : ℝ) / (4 * ρ')) := by rw [hM_eq]
        _ = ε * ((n : ℝ) ^ 2) / 4 := by field_simp [hρ'_pos.ne']
    linarith
  rcases hex_w with ⟨w, hwCt, hwdeg⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht_gen ⊢
  obtain ⟨u, v, huF, hvF, _, hvmax, _, _⟩ := starStep_witness G hI ht_gen
  -- Since `gDegIn G D_{t'+1} u = 0 < gDegIn G D_{t'+1} w`, necessarily `w ≠ u`!
  have hwu : w ≠ u := by
    intro heq
    subst heq
    have h0 : gDegIn G (starOuterContainer G I (t' + 1)) w = 0 := by
      rw [gDegIn_eq_zero_iff]
      exact fun x hx => starFingerprint_no_adj_outer G hI (t' + 1) w huF x hx
    rw [h0, Nat.cast_zero] at hwdeg
    have : 0 < ε * (n : ℝ) / (4 * ρ') := by positivity
    linarith
  have hv_ge : gDegIn G (starOuterContainer G I (t' + 1)) w ≤
      gDegIn G (starOuterContainer G I t') v :=
    (gDegIn_mono G (starOuterContainer_antitone G hI (Nat.le_succ t')) w).trans (hvmax w hwCt hwu)
  have hnbr : (starOuterContainer G I t').filter (fun x => G.Adj v x) ⊆
      starOuterContainer G I t' \ starOuterContainer G I (t' + 1) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxDt', hadj⟩
    exact Finset.mem_sdiff.mpr
      ⟨hxDt', fun h => starFingerprint_no_adj_outer G hI (t' + 1) v hvF x h hadj⟩
  have hsub := starOuterContainer_antitone G hI (Nat.le_succ t')
  have hdiff_ge : gDegIn G (starOuterContainer G I t') v ≤
      #(starOuterContainer G I t') - #(starOuterContainer G I (t' + 1)) := by
    rw [gDegIn_eq_card, ← Finset.card_sdiff_of_subset hsub]
    exact Finset.card_le_card hnbr
  have hdiff_r : (gDegIn G (starOuterContainer G I (t' + 1)) w : ℝ) ≤
      (#(starOuterContainer G I t') : ℝ) - (#(starOuterContainer G I (t' + 1)) : ℝ) := by
    rw [← Nat.cast_sub (Finset.card_le_card hsub)]
    exact_mod_cast hv_ge.trans hdiff_ge
  linarith

end OuterPhaseHelpers

/-! ### 2. Lemma `lem:GCL-indepset-queries` (`main.tex:992-1051`) -/

section IndepSetStarGCL

/-- Step 3 helper for `graph_container_lemma_indepset_queries`: given `t₁ = ⌈T_mid⌉` whose inner
container `C = C_{t₁}` has `e(C) ≤ ε n^2 / 4` and `M - |C| ≤ 0.57 √ε n`, the first step `t_d`
where `∑_{w ∈ C_t} deg_{D_t}(w) ≤ ε n^2 / 4` satisfies `t_d < t₁`. -/
private lemma outer_td_lt_t1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t₁ t_d : ℕ}
    (ht₁_ge : 4 * ((Nat.ceil (ρ * (Fintype.card V : ℝ)) : ℝ) / (Fintype.card V : ℝ)) *
        Real.log (2 * ((Nat.ceil (ρ * (Fintype.card V : ℝ)) : ℝ) / (Fintype.card V : ℝ)) / ε) /
        Real.sqrt ε ≤ (t₁ : ℝ))
    (hC_edges : (inducedEdgeCount G (starInnerContainer G I t₁) : ℝ) ≤
      ε * ((Fintype.card V : ℝ) ^ 2) / 4)
    (hC_margin : ((Nat.ceil (ρ * (Fintype.card V : ℝ)) - #(starInnerContainer G I t₁) : ℕ) : ℝ) ≤
      (0.57 : ℝ) * Real.sqrt ε * (Fintype.card V : ℝ))
    (hgen_t1 : ∀ t ≤ t₁, Nat.ceil (ρ * (Fintype.card V : ℝ)) ≤ #(starOuterContainer G I t) →
      2 * t < #I)
    (htd_min : ∀ t < t_d, ε * ((Fintype.card V : ℝ) ^ 2) / 4 <
      ∑ w ∈ starInnerContainer G I t, (gDegIn G (starOuterContainer G I t) w : ℝ))
    (htd_le_term : t_d ≤ (#I + 1) / 2 + 1) :
    t_d < t₁ := by
  classical
  set n := Fintype.card V
  set M := Nat.ceil (ρ * (n : ℝ))
  set ρ' : ℝ := (M : ℝ) / (n : ℝ)
  set L : ℝ := Real.log (2 * ρ' / ε)
  set T_mid : ℝ := 4 * ρ' * L / Real.sqrt ε
  set C := starInnerContainer G I t₁
  have ⟨hM2, hMn, hρle, _, hεlt, _, hLgt, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2; change M ≤ n at hMn; change ρ ≤ ρ' at hρle
  change ε < ρ' ^ 2 / 2 at hεlt; change (1.375 : ℝ) < L at hLgt
  change T_mid ≤ (t₁ : ℝ) at ht₁_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hratio_gt : (1.41 : ℝ) < ρ' / Real.sqrt ε := by
    rw [lt_div_iff₀ hsqrt_pos]
    have hsq : (1.41 * Real.sqrt ε) ^ 2 < ρ' ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε0.le]
      have : (1.41 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith
    nlinarith
  have hC_lt_M : #C < M := by
    by_contra hge; push Not at hge
    have := hS_edges C hge
    have : 0 < ε * ((n : ℝ) ^ 2) := by positivity
    linarith
  have hC_alpha_gt : ε / (2 * ρ') < ((M - #C : ℕ) : ℝ) / (n : ℝ) := by
    have hcard_compl : M - #C ≤ #(Finset.univ \ C) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]; omega
    obtain ⟨R, hRsub, hRc⟩ := Finset.exists_subset_card_eq hcard_compl
    have hdisj : Disjoint C R := Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
    have hcard : #(C ∪ R) = M := by rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
    have htot := hS_edges (C ∪ R) hcard.ge
    have hdecomp : (inducedEdgeCount G (C ∪ R) : ℝ) =
        (inducedEdgeCount G C : ℝ) + (crossEdgeCount G C R : ℝ) +
        (inducedEdgeCount G R : ℝ) := by
      exact_mod_cast inducedEdgeCount_union_disjoint G hdisj
    have hcr_le : crossEdgeCount G C R ≤ #C * (M - #C) := by
      rw [crossEdgeCount_eq_card, ← hRc]
      calc _ ≤ #(C ×ˢ R) := Finset.card_filter_le _ _
        _ = #C * #R := Finset.card_product C R
    have hR_le : inducedEdgeCount G R ≤ (M - #C) * (M - #C) := by
      have h1 : inducedEdgeCount G R ≤ (M - #C).choose 2 := by
        rw [← hRc]; exact inducedEdgeCount_le_choose_two G R
      rw [Nat.choose_two_right] at h1
      exact h1.trans ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)))
    have hsum_le : crossEdgeCount G C R + inducedEdgeCount G R ≤ (M - #C) * M := by
      have hCM : #C + (M - #C) = M := by omega
      calc _ ≤ #C * (M - #C) + (M - #C) * (M - #C) := Nat.add_le_add hcr_le hR_le
        _ = (M - #C) * (#C + (M - #C)) := by ring
        _ = (M - #C) * M := by rw [hCM]
    have hsum_r : (crossEdgeCount G C R : ℝ) + (inducedEdgeCount G R : ℝ) ≤
        ((M - #C : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hsum_le
    have hmM : 3 / 4 * ε * ((n : ℝ) ^ 2) ≤ ((M - #C : ℕ) : ℝ) * (M : ℝ) := by linarith
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    have h1 : ((M - #C : ℕ) : ℝ) * (2 * ρ') = 2 * ((M - #C : ℕ) : ℝ) * (M : ℝ) / (n : ℝ) := by
      dsimp only [ρ']; ring
    rw [h1, lt_div_iff₀ hn_pos]
    have hpos : 0 < ε * ((n : ℝ) ^ 2) := by positivity
    have hrew : ε * (n : ℝ) * (n : ℝ) = ε * ((n : ℝ) ^ 2) := by ring
    linarith
  have htstar_C_bound : ∀ t ≤ t₁, M ≤ #(starOuterContainer G I t) →
      (t : ℝ) ≤ (1.14 : ℝ) * ρ' * L / Real.sqrt ε := by
    intro t ht1 hDt
    have hC_empty : crossEdgeCount G C (C \ C) = 0 := by
      rw [Finset.sdiff_self, crossEdgeCount_eq_sum_gDegIn]
      refine Finset.sum_eq_zero fun v _ => by rw [gDegIn_eq_zero_iff]; simp
    have hC_ed : (inducedEdgeCount G C : ℝ) + (crossEdgeCount G C (C \ C) : ℝ) ≤
        ε * ((n : ℝ) ^ 2) / 4 := by rw [hC_empty, Nat.cast_zero, add_zero]; exact hC_edges
    have hph1 := outer_phase1_bound hρ0 hρ1 hε0 hfar hI
      (starInnerContainer_subset_outer G hI t₁) le_rfl le_rfl hC_lt_M
      (fun s hs => hgen_t1 s hs.le) hC_ed hC_margin ht1 hDt
    dsimp only at hph1
    set αC : ℝ := ((M - #C : ℕ) : ℝ) / (n : ℝ)
    have hαC_pos : 0 < αC := by
      have : 0 < M - #C := by omega
      positivity
    have hαC_le : αC ≤ (0.57 : ℝ) * Real.sqrt ε := by
      dsimp only [αC]; rw [div_le_iff₀ hn_pos]; exact hC_margin
    have hlog_le : Real.log (1 / αC) ≤ L := by
      refine (Real.log_lt_log (by positivity) ?_).le
      rw [div_lt_div_iff₀ hαC_pos hε0]
      have := (div_lt_iff₀ (by positivity)).mp hC_alpha_gt
      linarith
    have hlog_nn : 0 ≤ Real.log (1 / αC) := by
      have hα_le1 : αC ≤ 1 := by
        dsimp only [αC]; rw [div_le_one hn_pos]; exact_mod_cast (show M - #C ≤ n by omega)
      exact Real.log_nonneg ((one_le_div hαC_pos).mpr hα_le1)
    calc (t : ℝ) ≤ (2 * ρ' * αC / ε) * Real.log (1 / αC) := hph1
      _ ≤ (2 * ρ' * ((0.57 : ℝ) * Real.sqrt ε) / ε) * L := by
          have h1 : 2 * ρ' * αC / ε ≤ 2 * ρ' * ((0.57 : ℝ) * Real.sqrt ε) / ε := by gcongr
          exact mul_le_mul h1 hlog_le hlog_nn (by positivity)
      _ = (1.14 : ℝ) * ρ' * L / Real.sqrt ε := by
          field_simp [hε0.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hε0.le]; ring
  by_contra hge_t1
  push Not at hge_t1
  let bigD1 := (Finset.range (t₁ + 1)).filter fun t => M ≤ #(starOuterContainer G I t)
  have hbigD1_ne : bigD1.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      rw [(starContainers_zero G I).2.2, Finset.card_univ]; exact hMn⟩⟩
  set s1 := bigD1.max' hbigD1_ne
  have hs1_mem := Finset.max'_mem bigD1 hbigD1_ne
  have hs1_le : s1 ≤ t₁ :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs1_mem).1)
  have hs1_geM : M ≤ #(starOuterContainer G I s1) := (Finset.mem_filter.mp hs1_mem).2
  have hs1_bound : (s1 : ℝ) ≤ (1.14 : ℝ) * ρ' * L / Real.sqrt ε :=
    htstar_C_bound s1 hs1_le hs1_geM
  have hs1_lt_t1 : s1 < t₁ := by
    have : (s1 : ℝ) < T_mid := by
      dsimp only [T_mid]
      have hpos : 0 < ρ' * L / Real.sqrt ε := by positivity
      have h114 : (1.14 : ℝ) * ρ' * L / Real.sqrt ε = 1.14 * (ρ' * L / Real.sqrt ε) := by ring
      have h4 : (4 : ℝ) * ρ' * L / Real.sqrt ε = 4 * (ρ' * L / Real.sqrt ε) := by ring
      linarith
    exact_mod_cast (lt_of_lt_of_le this ht₁_ge)
  have hafter_lt : ∀ t, s1 < t → t ≤ t₁ → #(starOuterContainer G I t) < M := by
    intro t ht1 ht2
    by_contra hge; push Not at hge
    have hmem : t ∈ bigD1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have := Finset.le_max' bigD1 t hmem
    omega
  set d := t₁ - 1 - (s1 + 1)
  have hd_bound : (d : ℝ) ≤ (2.28 : ℝ) * ρ' / Real.sqrt ε := by
    by_cases hd0 : d = 0
    · rw [hd0, Nat.cast_zero]; positivity
    · have htele : ∀ k ≤ d,
          (k : ℝ) * (ε * (n : ℝ) / (4 * ρ')) ≤
            (#(starOuterContainer G I (s1 + 1)) : ℝ) -
            (#(starOuterContainer G I (s1 + 1 + k)) : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            have hst := outer_phase2_step hρ0 hρ1 hε0 hfar hI
              (show 1 ≤ s1 + 1 + (k + 1) by omega)
              (show 2 * (s1 + 1 + (k + 1) - 1) < #I by omega)
              (hafter_lt _ (by omega) (by omega)) (htd_min _ (by omega))
            have hsub1 : s1 + 1 + (k + 1) - 1 = s1 + 1 + k := by omega
            rw [hsub1] at hst
            push_cast; linarith
      have hsum := htele d le_rfl
      have hhi : (#(starOuterContainer G I (s1 + 1)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (hafter_lt (s1 + 1) (by omega) (by omega)).le
      have hlo : (#C : ℝ) ≤ (#(starOuterContainer G I (s1 + 1 + d)) : ℝ) := by
        exact_mod_cast Finset.card_le_card ((starInnerContainer_subset_outer G hI t₁).trans
          (starOuterContainer_antitone G hI (by omega)))
      have hdiff_le : (M : ℝ) - (#C : ℝ) ≤ (0.57 : ℝ) * Real.sqrt ε * (n : ℝ) := by
        rw [← Nat.cast_sub hC_lt_M.le]; exact hC_margin
      have hstep : (d : ℝ) * (ε * (n : ℝ) / (4 * ρ')) ≤ (0.57 : ℝ) * Real.sqrt ε * (n : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 4 * ρ' / (ε * (n : ℝ)) by positivity)
      have hL : (4 * ρ' / (ε * (n : ℝ))) * ((d : ℝ) * (ε * (n : ℝ) / (4 * ρ'))) = (d : ℝ) := by
        field_simp [hε0.ne', hn_pos.ne', hρ'_pos.ne']
      have hR : (4 * ρ' / (ε * (n : ℝ))) * ((0.57 : ℝ) * Real.sqrt ε * (n : ℝ)) =
          (2.28 : ℝ) * ρ' / Real.sqrt ε := by
        field_simp [hε0.ne', hn_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hε0.le]; ring
      linarith
  have ht1_nat : t₁ ≤ s1 + 2 + d := by omega
  have ht1_r : (t₁ : ℝ) ≤ (s1 : ℝ) + 2 + (d : ℝ) := by exact_mod_cast ht1_nat
  have h2_le : (2 : ℝ) < (1.04 : ℝ) * (ρ' * L / Real.sqrt ε) := by
    have h1a : (1.41 : ℝ) * 1.375 < (ρ' / Real.sqrt ε) * L :=
      mul_lt_mul hratio_gt hLgt.le (by norm_num) (by positivity)
    have hrew : (ρ' / Real.sqrt ε) * L = ρ' * L / Real.sqrt ε := by ring
    have hnum : (2 : ℝ) < (1.04 : ℝ) * (1.41 * 1.375) := by norm_num
    linarith
  have hd_le2 : (2.28 : ℝ) * ρ' / Real.sqrt ε < (1.66 : ℝ) * (ρ' * L / Real.sqrt ε) := by
    have hpos : 0 < ρ' / Real.sqrt ε := by positivity
    have h1 := mul_lt_mul_of_pos_left hLgt (show 0 < (1.66 : ℝ) * (ρ' / Real.sqrt ε) by positivity)
    have h2 : (2.28 : ℝ) * (ρ' / Real.sqrt ε) < ((1.66 : ℝ) * 1.375) * (ρ' / Real.sqrt ε) :=
      mul_lt_mul_of_pos_right (by norm_num) hpos
    have hL1 : (2.28 : ℝ) * ρ' / Real.sqrt ε = 2.28 * (ρ' / Real.sqrt ε) := by ring
    have hM1 : ((1.66 : ℝ) * 1.375) * (ρ' / Real.sqrt ε) =
        (1.66 : ℝ) * (ρ' / Real.sqrt ε) * 1.375 := by ring
    have hR1 : (1.66 : ℝ) * (ρ' * L / Real.sqrt ε) = (1.66 * (ρ' / Real.sqrt ε)) * L := by ring
    linarith
  have hcontra : (t₁ : ℝ) < T_mid := by
    dsimp only [T_mid]
    have hpos : 0 < ρ' * L / Real.sqrt ε := by positivity
    have h114 : (1.14 : ℝ) * ρ' * L / Real.sqrt ε = 1.14 * (ρ' * L / Real.sqrt ε) := by ring
    have h4 : (4 : ℝ) * ρ' * L / Real.sqrt ε = 4 * (ρ' * L / Real.sqrt ε) := by ring
    linarith
  linarith

/-- Steps 4–5 helper for `graph_container_lemma_indepset_queries`: once `t_d < t₁`, the outer
container `D_{t_d}` satisfies `|D_{t_d}| ≤ (ρ' - t_d * ε / (8 ρ' L)) n`. -/
private lemma outer_td_size_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t₁ t_d : ℕ}
    (htd_ge1 : 1 ≤ t_d) (htd_lt_t1 : t_d < t₁)
    (htd_spec : (∑ w ∈ starInnerContainer G I t_d,
      (gDegIn G (starOuterContainer G I t_d) w : ℝ)) ≤ ε * ((Fintype.card V : ℝ) ^ 2) / 4)
    (htd_min : ∀ t < t_d, ε * ((Fintype.card V : ℝ) ^ 2) / 4 <
      ∑ w ∈ starInnerContainer G I t, (gDegIn G (starOuterContainer G I t) w : ℝ))
    (htd_le_term : t_d ≤ (#I + 1) / 2 + 1)
    (hC_margin : ((Nat.ceil (ρ * (Fintype.card V : ℝ)) - #(starInnerContainer G I t₁) : ℕ) : ℝ) ≤
      (0.57 : ℝ) * Real.sqrt ε * (Fintype.card V : ℝ))
    (hgen_t1 : ∀ t ≤ t₁, Nat.ceil (ρ * (Fintype.card V : ℝ)) ≤ #(starOuterContainer G I t) →
      2 * t < #I) :
    let n := Fintype.card V
    let ρ' := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    let L := Real.log (2 * ρ' / ε)
    (#(starOuterContainer G I t_d) : ℝ) ≤ (ρ' - (t_d : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) := by
  classical
  intro n ρ' L
  set M := Nat.ceil (ρ * (n : ℝ))
  set C := starInnerContainer G I t₁
  set D := starOuterContainer G I t_d
  set C_td := starInnerContainer G I t_d
  have ⟨hM2, hMn, hρle, _, _, _, hLgt, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2; change M ≤ n at hMn; change ρ ≤ ρ' at hρle; change (1.375 : ℝ) < L at hLgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have hL_pos : 0 < L := by linarith
  have hM_eq : ρ' * (n : ℝ) = (M : ℝ) := div_mul_cancel₀ (M : ℝ) hn_pos.ne'
  have hC_sub_Ctd : C ⊆ C_td := starInnerContainer_antitone G hI htd_lt_t1.le
  have hCtd_sub_D : C_td ⊆ D := starInnerContainer_subset_outer G hI t_d
  have hCtd_edges :
      (inducedEdgeCount G C_td : ℝ) + (crossEdgeCount G C_td (D \ C_td) : ℝ) ≤
        ε * ((n : ℝ) ^ 2) / 4 := by
    have hsplit : ∑ w ∈ C_td, gDegIn G D w =
        2 * inducedEdgeCount G C_td + crossEdgeCount G C_td (D \ C_td) := by
      have h1 : ∑ w ∈ C_td, gDegIn G D w =
          (∑ w ∈ C_td, gDegIn G C_td w) + ∑ w ∈ C_td, gDegIn G (D \ C_td) w := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← gDegIn_union_disjoint G Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hCtd_sub_D]
      rw [h1, ← two_mul_inducedEdgeCount G C_td, ← crossEdgeCount_eq_sum_gDegIn G C_td (D \ C_td)]
    have hle : inducedEdgeCount G C_td + crossEdgeCount G C_td (D \ C_td) ≤
        ∑ w ∈ C_td, gDegIn G D w := by omega
    have hr : (inducedEdgeCount G C_td : ℝ) + (crossEdgeCount G C_td (D \ C_td) : ℝ) ≤
        ∑ w ∈ C_td, (gDegIn G D w : ℝ) := by exact_mod_cast hle
    exact hr.trans htd_spec
  have hCtd_margin : ((M - #C_td : ℕ) : ℝ) ≤ (0.57 : ℝ) * Real.sqrt ε * (n : ℝ) := by
    have hle : M - #C_td ≤ M - #C := Nat.sub_le_sub_left (Finset.card_le_card hC_sub_Ctd) M
    exact (Nat.cast_le.mpr hle).trans hC_margin
  have hD_lt_M : #D < M := by
    by_contra hge; push Not at hge
    have hCtd_lt_M : #C_td < M := by
      by_contra hCge; push Not at hCge
      have htot := hS_edges C_td hCge
      have : 0 < ε * ((n : ℝ) ^ 2) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) (crossEdgeCount G C_td (D \ C_td))]
    have hcompl : M - #C_td ≤ #(D \ C_td) := by rw [Finset.card_sdiff_of_subset hCtd_sub_D]; omega
    obtain ⟨R, hRsub, hRc⟩ := Finset.exists_subset_card_eq hcompl
    have hdisj : Disjoint C_td R := Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
    have hcard : #(C_td ∪ R) = M := by rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
    have htot := hS_edges (C_td ∪ R) hcard.ge
    have hdecomp : (inducedEdgeCount G (C_td ∪ R) : ℝ) =
        (inducedEdgeCount G C_td : ℝ) + (crossEdgeCount G C_td R : ℝ) +
        (inducedEdgeCount G R : ℝ) := by
      exact_mod_cast inducedEdgeCount_union_disjoint G hdisj
    have hcr_le : (crossEdgeCount G C_td R : ℝ) ≤ (crossEdgeCount G C_td (D \ C_td) : ℝ) := by
      have : crossEdgeCount G C_td R ≤ crossEdgeCount G C_td (D \ C_td) := by
        rw [crossEdgeCount_eq_sum_gDegIn, crossEdgeCount_eq_sum_gDegIn]
        exact Finset.sum_le_sum fun v _ => gDegIn_mono G hRsub v
      exact_mod_cast this
    have hR_le : (inducedEdgeCount G R : ℝ) ≤ (0.57 : ℝ) ^ 2 / 2 * ε * ((n : ℝ) ^ 2) := by
      have h1 : inducedEdgeCount G R ≤ (M - #C_td).choose 2 := by
        rw [← hRc]; exact inducedEdgeCount_le_choose_two G R
      have h2 : ((M - #C_td).choose 2 : ℝ) ≤ ((M - #C_td : ℕ) : ℝ) ^ 2 / 2 := by
        have hnat : 2 * (M - #C_td).choose 2 ≤ (M - #C_td) * (M - #C_td) := by
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hr : 2 * ((M - #C_td).choose 2 : ℝ) ≤ ((M - #C_td : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast hnat
        linarith
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hCtd_margin 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le] at hsq
      have h1r : (inducedEdgeCount G R : ℝ) ≤ ((M - #C_td).choose 2 : ℝ) := by exact_mod_cast h1
      linarith
    have hεn2 : 0 < ε * ((n : ℝ) ^ 2) := by positivity
    have hlt4 : (0.57 : ℝ) ^ 2 / 2 * (ε * ((n : ℝ) ^ 2)) < (1 / 4 : ℝ) * (ε * ((n : ℝ) ^ 2)) :=
      mul_lt_mul_of_pos_right (by norm_num) hεn2
    have hrew : (0.57 : ℝ) ^ 2 / 2 * ε * ((n : ℝ) ^ 2) =
        (0.57 : ℝ) ^ 2 / 2 * (ε * ((n : ℝ) ^ 2)) := by ring
    linarith
  set m := M - #D
  have hm1 : 1 ≤ m := by omega
  set α : ℝ := (m : ℝ) / (n : ℝ)
  have hα_pos : 0 < α := by positivity
  have hρα_ge : (0.58 : ℝ) ≤ ρ' * α / ε := by
    have hD_edges : (inducedEdgeCount G D : ℝ) ≤ (0.42 : ℝ) * ε * ((n : ℝ) ^ 2) := by
      have hunion : D = C_td ∪ (D \ C_td) := (Finset.union_sdiff_of_subset hCtd_sub_D).symm
      have hdecomp : (inducedEdgeCount G D : ℝ) =
          (inducedEdgeCount G C_td : ℝ) + (crossEdgeCount G C_td (D \ C_td) : ℝ) +
          (inducedEdgeCount G (D \ C_td) : ℝ) := by
        conv_lhs => rw [hunion]
        exact_mod_cast inducedEdgeCount_union_disjoint G Finset.disjoint_sdiff
      have hrest : (inducedEdgeCount G (D \ C_td) : ℝ) ≤
          (0.57 : ℝ) ^ 2 / 2 * ε * ((n : ℝ) ^ 2) := by
        have hcard_le : #(D \ C_td) ≤ M - #C_td := by
          rw [Finset.card_sdiff_of_subset hCtd_sub_D]; omega
        have h1 : inducedEdgeCount G (D \ C_td) ≤ (M - #C_td).choose 2 :=
          (inducedEdgeCount_le_choose_two G _).trans (Nat.choose_le_choose 2 hcard_le)
        have h2 : ((M - #C_td).choose 2 : ℝ) ≤ ((M - #C_td : ℕ) : ℝ) ^ 2 / 2 := by
          have hnat : 2 * (M - #C_td).choose 2 ≤ (M - #C_td) * (M - #C_td) := by
            rw [Nat.choose_two_right]
            exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
          have hr : 2 * ((M - #C_td).choose 2 : ℝ) ≤ ((M - #C_td : ℕ) : ℝ) ^ 2 := by
            rw [sq]; exact_mod_cast hnat
          linarith
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hCtd_margin 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le] at hsq
        have h1r : (inducedEdgeCount G (D \ C_td) : ℝ) ≤ ((M - #C_td).choose 2 : ℝ) := by
          exact_mod_cast h1
        linarith
      have hεn2 : 0 ≤ ε * ((n : ℝ) ^ 2) := by positivity
      have hle42 : ((0.57 : ℝ) ^ 2 / 2 + 1 / 4) * (ε * ((n : ℝ) ^ 2)) ≤
          (0.42 : ℝ) * (ε * ((n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hεn2
      have hrew : (0.57 : ℝ) ^ 2 / 2 * ε * ((n : ℝ) ^ 2) + ε * ((n : ℝ) ^ 2) / 4 =
          ((0.57 : ℝ) ^ 2 / 2 + 1 / 4) * (ε * ((n : ℝ) ^ 2)) := by ring
      linarith
    have hcompl : m ≤ #(Finset.univ \ D) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]; omega
    obtain ⟨R, hRsub, hRc⟩ := Finset.exists_subset_card_eq hcompl
    have hdisj : Disjoint D R := Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
    have hcard : #(D ∪ R) = M := by rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
    have htot := hS_edges (D ∪ R) hcard.ge
    have hdecomp : (inducedEdgeCount G (D ∪ R) : ℝ) =
        (inducedEdgeCount G D : ℝ) + (crossEdgeCount G D R : ℝ) +
        (inducedEdgeCount G R : ℝ) := by
      exact_mod_cast inducedEdgeCount_union_disjoint G hdisj
    have hcr_le : crossEdgeCount G D R ≤ #D * m := by
      rw [crossEdgeCount_eq_card, ← hRc]
      calc _ ≤ #(D ×ˢ R) := Finset.card_filter_le _ _
        _ = #D * #R := Finset.card_product D R
    have hR_le : inducedEdgeCount G R ≤ m * m := by
      have h1 : inducedEdgeCount G R ≤ m.choose 2 := by
        rw [← hRc]; exact inducedEdgeCount_le_choose_two G R
      rw [Nat.choose_two_right] at h1
      exact h1.trans ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1)))
    have hsum_le : crossEdgeCount G D R + inducedEdgeCount G R ≤ m * M := by
      have hDM : #D + m = M := by omega
      calc _ ≤ #D * m + m * m := Nat.add_le_add hcr_le hR_le
        _ = m * (#D + m) := by ring
        _ = m * M := by rw [hDM]
    have hsum_r : (crossEdgeCount G D R : ℝ) + (inducedEdgeCount G R : ℝ) ≤ (m : ℝ) * (M : ℝ) := by
      exact_mod_cast hsum_le
    have hmM : (0.58 : ℝ) * ε * ((n : ℝ) ^ 2) ≤ (m : ℝ) * (M : ℝ) := by linarith
    rw [le_div_iff₀ hε0]
    have heq : ρ' * α = ((m : ℝ) * (M : ℝ)) / ((n : ℝ) ^ 2) := by dsimp only [ρ', α]; ring
    rw [heq, le_div_iff₀ (by positivity)]
    linarith
  have hlog_inv_lt : Real.log (1 / α) < L := by
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_div_iff₀ hα_pos hε0]
    have h1 : 0.58 * ε ≤ ρ' * α := (le_div_iff₀ hε0).mp hρα_ge
    linarith
  let bigD := (Finset.range t_d).filter fun t => M ≤ #(starOuterContainer G I t)
  have hbigD_ne : bigD.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htd_ge1, by
      rw [(starContainers_zero G I).2.2, Finset.card_univ]; exact hMn⟩⟩
  set sd := bigD.max' hbigD_ne
  have hsd_mem := Finset.max'_mem bigD hbigD_ne
  have hsd_lt_td : sd < t_d := Finset.mem_range.mp (Finset.mem_filter.mp hsd_mem).1
  have hsd_geM : M ≤ #(starOuterContainer G I sd) := (Finset.mem_filter.mp hsd_mem).2
  have hsd_bound : (sd : ℝ) ≤ (2 * ρ' * α / ε) * L := by
    have hph1 := outer_phase1_bound hρ0 hρ1 hε0 hfar hI le_rfl hCtd_sub_D le_rfl hD_lt_M
      (fun s hs => hgen_t1 s (by omega)) hCtd_edges hCtd_margin hsd_lt_td.le hsd_geM
    dsimp only at hph1
    exact hph1.trans (mul_le_mul_of_nonneg_left hlog_inv_lt.le (by positivity))
  have hafter_td : ∀ t, sd < t → t ≤ t_d → #(starOuterContainer G I t) < M := by
    intro t ht1 ht2
    by_cases heq : t = t_d
    · exact heq ▸ hD_lt_M
    · by_contra hge; push Not at hge
      have hmem : t ∈ bigD := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have := Finset.le_max' bigD t hmem
      omega
  set d2 := t_d - sd - 2
  have hd2_bound : (d2 : ℝ) ≤ 4 * ρ' * α / ε := by
    by_cases hd0 : d2 = 0
    · rw [hd0, Nat.cast_zero]; positivity
    · have htele : ∀ k ≤ d2,
          (k : ℝ) * (ε * (n : ℝ) / (4 * ρ')) ≤
            (#(starOuterContainer G I (sd + 1)) : ℝ) -
            (#(starOuterContainer G I (sd + 1 + k)) : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            have hst := outer_phase2_step hρ0 hρ1 hε0 hfar hI
              (show 1 ≤ sd + 1 + (k + 1) by omega)
              (show 2 * (sd + 1 + (k + 1) - 1) < #I by omega)
              (hafter_td _ (by omega) (by omega)) (htd_min _ (by omega))
            have hsub1 : sd + 1 + (k + 1) - 1 = sd + 1 + k := by omega
            rw [hsub1] at hst
            push_cast; linarith
      have hsum := htele d2 le_rfl
      have hhi : (#(starOuterContainer G I (sd + 1)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (hafter_td (sd + 1) (by omega) (by omega)).le
      have hlo : (#D : ℝ) ≤ (#(starOuterContainer G I (sd + 1 + d2)) : ℝ) := by
        exact_mod_cast Finset.card_le_card (starOuterContainer_antitone G hI (by omega))
      have hdiff : (M : ℝ) - (#D : ℝ) = α * (n : ℝ) := by
        dsimp only [α]; rw [div_mul_cancel₀ _ hn_pos.ne', Nat.cast_sub hD_lt_M.le]
      have hstep : (d2 : ℝ) * (ε * (n : ℝ) / (4 * ρ')) ≤ α * (n : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 4 * ρ' / (ε * (n : ℝ)) by positivity)
      have hL : (4 * ρ' / (ε * (n : ℝ))) * ((d2 : ℝ) * (ε * (n : ℝ) / (4 * ρ'))) = (d2 : ℝ) := by
        field_simp [hε0.ne', hn_pos.ne', hρ'_pos.ne']
      have hR : (4 * ρ' / (ε * (n : ℝ))) * (α * (n : ℝ)) = 4 * ρ' * α / ε := by
        field_simp [hε0.ne', hn_pos.ne']
      linarith
  have htd_nat : t_d ≤ sd + 2 + d2 := by omega
  have htd_r : (t_d : ℝ) ≤ (sd : ℝ) + 2 + (d2 : ℝ) := by exact_mod_cast htd_nat
  have h2_le : (2 : ℝ) ≤ (3.45 : ℝ) * (ρ' * α / ε) := by linarith
  have htd_8L : (t_d : ℝ) ≤ 8 * (ρ' * α / ε) * L := by
    have h1 : (t_d : ℝ) ≤ (2 * L + 7.45) * (ρ' * α / ε) := by
      have : 4 * ρ' * α / ε = 4 * (ρ' * α / ε) := by ring
      have : (2 * ρ' * α / ε) * L = (2 * L) * (ρ' * α / ε) := by ring
      linarith
    have hcoeff : 2 * L + 7.45 ≤ 8 * L := by linarith
    calc (t_d : ℝ) ≤ (2 * L + 7.45) * (ρ' * α / ε) := h1
      _ ≤ (8 * L) * (ρ' * α / ε) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 8 * (ρ' * α / ε) * L := by ring
  have hα_ge : (t_d : ℝ) * (ε / (8 * ρ' * L)) ≤ α := by
    have hmul := mul_le_mul_of_nonneg_right htd_8L (show 0 ≤ ε / (8 * ρ' * L) by positivity)
    have hR : 8 * (ρ' * α / ε) * L * (ε / (8 * ρ' * L)) = α := by
      field_simp [hε0.ne', hρ'_pos.ne', hL_pos.ne']
    linarith
  have hD_eq : (#D : ℝ) = (ρ' - α) * (n : ℝ) := by
    have hsub : (#D : ℝ) = (M : ℝ) - (m : ℝ) := by
      have : #D + m = M := by omega
      have hr : (#D : ℝ) + (m : ℝ) = (M : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub, ← hM_eq]; dsimp only [α]; rw [sub_mul, hM_eq, div_mul_cancel₀ _ hn_pos.ne']
  rw [hD_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) hn_pos.le

/-- **Lemma `lem:GCL-indepset-queries` (`main.tex:992-1051`)**: for any graph `G` on `n` vertices
that is `ε`-far from `HasRhoIndepSet ρ` and any independent set `I` in `G`, with `ρ' := ⌈ρ n⌉ / n`
(equal to `ρ` whenever `ρ n ∈ ℕ`) and `L := ln(2 ρ' / ε)`, there exists
`1 ≤ t ≤ (8 (ρ')^2 / ε) L` such that either:
* `t ≥ 4 ρ' L / √ε` and `|C_t(I)| ≤ (ρ' - t ε / (8 ρ' L)) n`, or
* `t < 4 ρ' L / √ε` and `|D_t(I)| ≤ (ρ' - t ε / (8 ρ' L)) n`. -/
theorem graph_container_lemma_indepset_queries {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    let n := Fintype.card V
    let ρ' := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    let L := Real.log (2 * ρ' / ε)
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L ∧
      (((4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ)) ∧
        (#(starInnerContainer G I t) : ℝ) ≤
          (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ)) ∨
       (((t : ℝ) < 4 * ρ' * L / Real.sqrt ε) ∧
        (#(starOuterContainer G I t) : ℝ) ≤
          (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ))) := by
  classical
  intro n ρ' L
  set M := Nat.ceil (ρ * (n : ℝ))
  have ⟨hM2, hMn, hρle, hρ'1, hεlt, h4lt, hLgt, hS_edges⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  change 2 ≤ M at hM2
  change M ≤ n at hMn
  change ρ ≤ ρ' at hρle
  change ε < ρ' ^ 2 / 2 at hεlt
  change (1.375 : ℝ) < L at hLgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have hL_pos : 0 < L := by linarith
  have hM_eq : ρ' * (n : ℝ) = (M : ℝ) := div_mul_cancel₀ (M : ℝ) hn_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_sqrt : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
  have hratio_gt : (1.41 : ℝ) < ρ' / Real.sqrt ε := by
    rw [lt_div_iff₀ hsqrt_pos]
    have hsq : (1.41 * Real.sqrt ε) ^ 2 < ρ' ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε0.le]
      have : (1.41 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith
    nlinarith
  set T_mid : ℝ := 4 * ρ' * L / Real.sqrt ε
  set T_max : ℝ := (8 * ρ' ^ 2 / ε) * L
  have hTmid_gt7 : (7.7 : ℝ) < T_mid := by
    dsimp only [T_mid]
    have h1 : 4 * (1.41 : ℝ) * 1.375 < 4 * (ρ' / Real.sqrt ε) * L := by
      have h1a : 4 * (1.41 : ℝ) < 4 * (ρ' / Real.sqrt ε) := by linarith
      exact mul_lt_mul h1a hLgt.le (by norm_num) (by positivity)
    have hrew : 4 * (ρ' / Real.sqrt ε) * L = 4 * ρ' * L / Real.sqrt ε := by ring
    linarith
  have hTmax_gap : T_mid + 2 < T_max := by
    have hfactor : T_max = T_mid * (2 * (ρ' / Real.sqrt ε)) := by
      dsimp only [T_max, T_mid]
      field_simp [hε0.ne', hsqrt_pos.ne']
      rw [Real.sq_sqrt hε0.le]; ring
    have h1 : T_mid * (2 * 1.41) < T_mid * (2 * (ρ' / Real.sqrt ε)) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have hterm1 : T_mid * (ε / (8 * ρ' * L)) = Real.sqrt ε / 2 := by
    dsimp only [T_mid]
    field_simp [hρ'_pos.ne', hL_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hε0.le]; ring
  have hterm_unit : ε / (8 * ρ' * L) < (0.07 : ℝ) * Real.sqrt ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1a : 1.41 * Real.sqrt ε < ρ' := (lt_div_iff₀ hsqrt_pos).mp hratio_gt
    have h1b : (0.07 : ℝ) * 8 * (1.41 * Real.sqrt ε) * 1.375 <
        (0.07 : ℝ) * 8 * ρ' * L := by
      have : (0.07 : ℝ) * 8 * (1.41 * Real.sqrt ε) < (0.07 : ℝ) * 8 * ρ' := by linarith
      exact mul_lt_mul this hLgt.le (by norm_num) (by positivity)
    have h2 : (0.07 : ℝ) * Real.sqrt ε * (8 * ρ' * L) =
        Real.sqrt ε * ((0.07 : ℝ) * 8 * ρ' * L) := by ring
    have h3 : Real.sqrt ε * ((0.07 : ℝ) * 8 * (1.41 * Real.sqrt ε) * 1.375) =
        ((0.07 : ℝ) * 8 * 1.41 * 1.375) * ε := by
      calc _ = ((0.07 : ℝ) * 8 * 1.41 * 1.375) * (Real.sqrt ε * Real.sqrt ε) := by ring
        _ = _ := by rw [hsq_sqrt]
    have h4 := mul_lt_mul_of_pos_left h1b hsqrt_pos
    have h5 : (1 : ℝ) * ε < ((0.07 : ℝ) * 8 * 1.41 * 1.375) * ε :=
      mul_lt_mul_of_pos_right (by norm_num) hε0
    linarith
  -- Step 1: define `t_c` as the largest `t ≤ ⌊T_max⌋` satisfying `lem:GCL-indepset`
  obtain ⟨t_init, ht_init1, ht_init_le, ht_init_C, ht_init_E⟩ :=
    graph_container_lemma_indepset hρ0 hρ1 hε0 hfar hI
  change (t_init : ℝ) ≤ T_max at ht_init_le
  change (#(starInnerContainer G I t_init) : ℝ) ≤
    (ρ' - (t_init : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) at ht_init_C
  set Tmax_nat := Nat.floor T_max
  let goodC := (Finset.range (Tmax_nat + 1)).filter fun t =>
    (#(starInnerContainer G I t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) ∧
    (inducedEdgeCount G (starInnerContainer G I t) : ℝ) ≤ ε * ((n : ℝ) ^ 2) / 4
  have hgoodC_ne : goodC.Nonempty := by
    refine ⟨t_init, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ht_init_C, ht_init_E⟩⟩
    have : t_init ≤ Tmax_nat := Nat.le_floor ht_init_le
    omega
  set t_c := goodC.max' hgoodC_ne
  have htc_mem : t_c ∈ goodC := Finset.max'_mem goodC hgoodC_ne
  rcases Finset.mem_filter.mp htc_mem with ⟨htc_r, htc_C, htc_E⟩
  have htc_le_max : (t_c : ℝ) ≤ T_max := by
    have hle : t_c ≤ Tmax_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp htc_r)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  have htc_ge1 : 1 ≤ t_c := by
    have h1 : t_init ≤ t_c := Finset.le_max' goodC t_init (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Nat.le_floor ht_init_le; omega), ht_init_C, ht_init_E⟩)
    omega
  by_cases hbranch : T_mid ≤ (t_c : ℝ)
  · exact ⟨t_c, htc_ge1, htc_le_max, Or.inl ⟨hbranch, htc_C⟩⟩
  push Not at hbranch
  -- Branch 2: `t_c < T_mid`. Let `t₁ = ⌈T_mid⌉` and `C = C_{t₁}`.
  set t₁ := Nat.ceil T_mid
  have ht₁_ge : T_mid ≤ (t₁ : ℝ) := Nat.le_ceil T_mid
  have ht₁_lt : (t₁ : ℝ) < T_mid + 1 := Nat.ceil_lt_add_one (by positivity)
  have htc_lt_t1 : t_c < t₁ := by
    have : (t_c : ℝ) < (t₁ : ℝ) := lt_of_lt_of_le hbranch ht₁_ge
    exact_mod_cast this
  have ht₁_le_Tmax : t₁ + 1 ≤ Tmax_nat := by
    refine Nat.le_floor ?_
    push_cast; linarith
  set C := starInnerContainer G I t₁
  have hC_edges : (inducedEdgeCount G C : ℝ) ≤ ε * ((n : ℝ) ^ 2) / 4 := by
    have hsub := starInnerContainer_antitone G hI htc_lt_t1.le
    exact (Nat.cast_le.mpr (inducedEdgeCount_mono G hsub)).trans htc_E
  have hC_large : (ρ' - (t₁ : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) < (#C : ℝ) := by
    by_contra hle; push Not at hle
    have hmem : t₁ ∈ goodC := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hle, hC_edges⟩
    have := Finset.le_max' goodC t₁ hmem
    omega
  have hC_margin : ((M - #C : ℕ) : ℝ) ≤ (0.57 : ℝ) * Real.sqrt ε * (n : ℝ) := by
    have hC_lt_M : #C < M := by
      by_contra hge; push Not at hge
      have := hS_edges C hge
      have : 0 < ε * ((n : ℝ) ^ 2) := by positivity
      linarith
    have hsub_eq : ((M - #C : ℕ) : ℝ) = (M : ℝ) - (#C : ℝ) := Nat.cast_sub hC_lt_M.le
    rw [hsub_eq, ← hM_eq]
    have h1 : (t₁ : ℝ) * (ε / (8 * ρ' * L)) < (0.57 : ℝ) * Real.sqrt ε := by
      have hmul := mul_lt_mul_of_pos_right ht₁_lt (show 0 < ε / (8 * ρ' * L) by positivity)
      linarith
    have h2 : (t₁ : ℝ) * (ε / (8 * ρ' * L)) * (n : ℝ) < (0.57 : ℝ) * Real.sqrt ε * (n : ℝ) :=
      mul_lt_mul_of_pos_right h1 hn_pos
    have h3 : (ρ' - (t₁ : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) =
        ρ' * (n : ℝ) - (t₁ : ℝ) * (ε / (8 * ρ' * L)) * (n : ℝ) := by ring
    linarith
  set t_half := (#I + 1) / 2
  have hD_thalf_lt : t_half ≤ t₁ → #(starOuterContainer G I t_half) < M := by
    intro hle_t1
    have hC1_edges : (inducedEdgeCount G (starInnerContainer G I (t₁ + 1)) : ℝ) ≤
        ε * ((n : ℝ) ^ 2) / 4 := by
      have hsub := starInnerContainer_antitone G hI (show t_c ≤ t₁ + 1 by omega)
      exact (Nat.cast_le.mpr (inducedEdgeCount_mono G hsub)).trans htc_E
    have hC1_large : (ρ' - ((t₁ + 1 : ℕ) : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) <
        (#(starInnerContainer G I (t₁ + 1)) : ℝ) := by
      by_contra hle; push Not at hle
      have hmem : t₁ + 1 ∈ goodC := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hle, hC1_edges⟩
      have := Finset.le_max' goodC (t₁ + 1) hmem
      omega
    have hC1_eqI : starInnerContainer G I (t₁ + 1) = I :=
      (starContainers_terminal G hI (by omega)).2.1
    rw [hC1_eqI] at hC1_large
    have hI_lt_M : #I < M := by
      by_contra hge; push Not at hge
      have := hS_edges I hge
      rw [inducedEdgeCount_eq_zero_of_isIndepSet G hI, Nat.cast_zero] at this
      have : 0 < ε * ((n : ℝ) ^ 2) := by positivity
      linarith
    have hI_margin : ((M - #I : ℕ) : ℝ) ≤ (0.64 : ℝ) * Real.sqrt ε * (n : ℝ) := by
      have hsub_eq : ((M - #I : ℕ) : ℝ) = (M : ℝ) - (#I : ℝ) := Nat.cast_sub hI_lt_M.le
      rw [hsub_eq, ← hM_eq]
      have hlt2 : ((t₁ + 1 : ℕ) : ℝ) < T_mid + 2 := by push_cast; linarith
      have hmul := mul_lt_mul_of_pos_right hlt2 (show 0 < ε / (8 * ρ' * L) by positivity)
      have h1 : ((t₁ + 1 : ℕ) : ℝ) * (ε / (8 * ρ' * L)) < (0.64 : ℝ) * Real.sqrt ε := by
        linarith
      have h2 : ((t₁ + 1 : ℕ) : ℝ) * (ε / (8 * ρ' * L)) * (n : ℝ) <
          (0.64 : ℝ) * Real.sqrt ε * (n : ℝ) := mul_lt_mul_of_pos_right h1 hn_pos
      have h3 : (ρ' - ((t₁ + 1 : ℕ) : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) =
          ρ' * (n : ℝ) - ((t₁ + 1 : ℕ) : ℝ) * (ε / (8 * ρ' * L)) * (n : ℝ) := by ring
      linarith
    by_contra hDge; push Not at hDge
    have hIsub : I ⊆ starOuterContainer G I t_half :=
      (core_subset_starInnerContainer G hI t_half).trans
        (starInnerContainer_subset_outer G hI t_half)
    have hcompl : M - #I ≤ #(starOuterContainer G I t_half \ I) := by
      rw [Finset.card_sdiff_of_subset hIsub]; omega
    obtain ⟨R, hRsub, hRc⟩ := Finset.exists_subset_card_eq hcompl
    have hdisj : Disjoint I R := Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
    have hcard : #(I ∪ R) = M := by rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
    have htot := hS_edges (I ∪ R) hcard.ge
    have hFhalf : starFingerprint G I t_half = I :=
      Finset.eq_of_subset_of_card_le (starFingerprint_subset_core G hI t_half)
        (by rw [card_starFingerprint G hI t_half, min_eq_left (by omega)])
    have hcr0 : crossEdgeCount G I R = 0 := by
      rw [crossEdgeCount_eq_sum_gDegIn]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [gDegIn_eq_zero_iff]
      intro w hw
      exact starFingerprint_no_adj_outer G hI t_half u (hFhalf.symm ▸ hu) w
        (Finset.sdiff_subset (hRsub hw))
    have hdecomp : inducedEdgeCount G (I ∪ R) = inducedEdgeCount G R := by
      rw [inducedEdgeCount_union_disjoint G hdisj, inducedEdgeCount_eq_zero_of_isIndepSet G hI,
        hcr0, zero_add, zero_add]
    have hR_edges : (inducedEdgeCount G R : ℝ) ≤ (0.64 : ℝ) ^ 2 / 2 * ε * ((n : ℝ) ^ 2) := by
      have h1 : inducedEdgeCount G R ≤ (M - #I).choose 2 := by
        rw [← hRc]; exact inducedEdgeCount_le_choose_two G R
      have h2 : ((M - #I).choose 2 : ℝ) ≤ ((M - #I : ℕ) : ℝ) ^ 2 / 2 := by
        have hnat : 2 * (M - #I).choose 2 ≤ (M - #I) * (M - #I) := by
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hr : 2 * ((M - #I).choose 2 : ℝ) ≤ ((M - #I : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast hnat
        linarith
      have hsq : ((M - #I : ℕ) : ℝ) ^ 2 ≤ ((0.64 : ℝ) * Real.sqrt ε * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hI_margin 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le] at hsq
      have h1r : (inducedEdgeCount G R : ℝ) ≤ ((M - #I).choose 2 : ℝ) := by exact_mod_cast h1
      linarith
    rw [hdecomp] at htot
    have hεn2 : 0 < ε * ((n : ℝ) ^ 2) := by positivity
    have hlt1 : (0.64 : ℝ) ^ 2 / 2 * (ε * ((n : ℝ) ^ 2)) < (1 : ℝ) * (ε * ((n : ℝ) ^ 2)) :=
      mul_lt_mul_of_pos_right (by norm_num) hεn2
    have hrew : (0.64 : ℝ) ^ 2 / 2 * ε * ((n : ℝ) ^ 2) =
        (0.64 : ℝ) ^ 2 / 2 * (ε * ((n : ℝ) ^ 2)) := by ring
    linarith
  have hgen_t1 : ∀ t ≤ t₁, M ≤ #(starOuterContainer G I t) → 2 * t < #I := by
    intro t ht1 hDt
    by_cases hlt : t < t_half
    · omega
    · exfalso
      have hge : t_half ≤ t := by omega
      have hsub := starOuterContainer_antitone G hI hge
      have h1 : M ≤ #(starOuterContainer G I t_half) := hDt.trans (Finset.card_le_card hsub)
      have h2 := hD_thalf_lt (hge.trans ht1)
      omega
  -- Step 2: define `t_d`, the least `t` with `∑_{v ∈ C_t} gDegIn G D_t v ≤ ε n^2 / 4`
  have hex_td : ∃ t : ℕ,
      (∑ w ∈ starInnerContainer G I t, (gDegIn G (starOuterContainer G I t) w : ℝ)) ≤
        ε * ((n : ℝ) ^ 2) / 4 := by
    refine ⟨t_half + 1, ?_⟩
    have h0 := (starContainers_terminal G hI (Nat.lt_succ_self _)).2.2
    have hsum0 : ∑ w ∈ starInnerContainer G I (t_half + 1),
        (gDegIn G (starOuterContainer G I (t_half + 1)) w : ℝ) = 0 :=
      Finset.sum_eq_zero fun w hw => by rw [h0 w hw, Nat.cast_zero]
    rw [hsum0]; positivity
  set t_d := Nat.find hex_td
  have htd_spec : (∑ w ∈ starInnerContainer G I t_d,
      (gDegIn G (starOuterContainer G I t_d) w : ℝ)) ≤ ε * ((n : ℝ) ^ 2) / 4 :=
    Nat.find_spec hex_td
  have htd_min : ∀ t < t_d, ε * ((n : ℝ) ^ 2) / 4 <
      ∑ w ∈ starInnerContainer G I t, (gDegIn G (starOuterContainer G I t) w : ℝ) := fun t ht =>
    lt_of_not_ge (Nat.find_min hex_td ht)
  have htd_ge1 : 1 ≤ t_d := by
    by_contra h0
    have heq : t_d = 0 := by omega
    rw [heq, (starContainers_zero G I).2.1, (starContainers_zero G I).2.2] at htd_spec
    have h2e : (2 : ℝ) * (inducedEdgeCount G (Finset.univ : Finset V) : ℝ) =
        ∑ w ∈ (Finset.univ : Finset V), (gDegIn G Finset.univ w : ℝ) := by
      exact_mod_cast two_mul_inducedEdgeCount G Finset.univ
    have huniv := hS_edges Finset.univ (by rw [Finset.card_univ]; exact hMn)
    have : 0 < ε * ((n : ℝ) ^ 2) := by positivity
    linarith
  have htd_le_term : t_d ≤ t_half + 1 := by
    refine Nat.find_min' hex_td ?_
    have h0 := (starContainers_terminal G hI (Nat.lt_succ_self _)).2.2
    have hsum0 : ∑ w ∈ starInnerContainer G I (t_half + 1),
        (gDegIn G (starOuterContainer G I (t_half + 1)) w : ℝ) = 0 :=
      Finset.sum_eq_zero fun w hw => by rw [h0 w hw, Nat.cast_zero]
    rw [hsum0]; positivity
  have htd_lt_t1 : t_d < t₁ :=
    outer_td_lt_t1 hρ0 hρ1 hε0 hfar hI ht₁_ge hC_edges hC_margin hgen_t1 htd_min htd_le_term
  have htd_lt_Tmid : (t_d : ℝ) < T_mid := by
    have hle : (t_d : ℝ) + 1 ≤ (t₁ : ℝ) := by exact_mod_cast htd_lt_t1
    linarith
  have hD_bound := outer_td_size_bound hρ0 hρ1 hε0 hfar hI htd_ge1 htd_lt_t1
    htd_spec htd_min htd_le_term hC_margin hgen_t1
  exact ⟨t_d, htd_ge1, by linarith, Or.inr ⟨htd_lt_Tmid, hD_bound⟩⟩

/-- Exact-integer corollary of `graph_container_lemma_indepset_queries`: when `ρ * n` is an
integer (matching `main.tex:994-998` literally), `ρ' = ρ`. -/
theorem graph_container_lemma_indepset_queries_of_int {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    (hM_int : ∃ M : ℕ, (M : ℝ) = ρ * (Fintype.card V : ℝ))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    let n := Fintype.card V
    let L := Real.log (2 * ρ / ε)
    ∃ t : ℕ, 1 ≤ t ∧
      (t : ℝ) ≤ (8 * ρ ^ 2 / ε) * L ∧
      (((4 * ρ * L / Real.sqrt ε ≤ (t : ℝ)) ∧
        (#(starInnerContainer G I t) : ℝ) ≤
          (ρ - (t : ℝ) * (ε / (8 * ρ * L))) * (n : ℝ)) ∨
       (((t : ℝ) < 4 * ρ * L / Real.sqrt ε) ∧
        (#(starOuterContainer G I t) : ℝ) ≤
          (ρ - (t : ℝ) * (ε / (8 * ρ * L))) * (n : ℝ))) := by
  intro n L
  have ⟨hM2, hMn, _, _, _, _, _, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases hM_int with ⟨M, hM_eq⟩
  have hρ'_eq : (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ) = ρ := by
    rw [← hM_eq, Nat.ceil_natCast, hM_eq, mul_div_cancel_right₀ ρ hn_pos.ne']
  have h := graph_container_lemma_indepset_queries hρ0 hρ1 hε0 hfar hI
  dsimp only at h
  rwa [hρ'_eq] at h

end IndepSetStarGCL

/-! ### 3. Lemma `lem:ISstar` (`main.tex:362-374`): Counterexample & Sharp Repairs -/

section LemmaISStar

/-- **Source-note counterexample (`main.tex:362-374`)**: on `G = K_1 ⊔ K_9` (`Fin 10`, isolated
vertex `0`, complete graph on `{1, ..., 9}`) with `ρ = 1 / 2` and `ε = 1 / 100`, `G` is `ε`-far
from `HasRhoIndepSet (1 / 2)` (with `ρ * n = 5 ∈ ℕ`), and `I = {0}`, `J = Finset.univ.erase 0`
is an independent set star with a **nonempty** core `I` and `I ∪ J = Finset.univ`. No
fingerprint `F ⊆ I` and outer container `D(F) ⊇ I ∪ J` can satisfy the literal outer-container
bound `|D(F)| ≤ (ρ - |F| ε / (8 ρ ln(2 ρ / ε))) n` when `|F| < 4 ρ ln(2 ρ / ε) / √ε`. -/
theorem literal_lem_ISstar_counterexample :
    ∃ (G : SimpleGraph (Fin 10)) (I J : Finset (Fin 10)),
      IsFar G (HasRhoIndepSet (1 / 2 : ℝ)) (1 / 100 : ℝ) ∧
      IsIndepSetStar G I J ∧ I.Nonempty ∧
      ¬ ∃ (ℱ : Finset (Finset (Fin 10))) (C D : Finset (Fin 10) → Finset (Fin 10)),
          ∃ F ∈ ℱ, F ⊆ I ∧ I ⊆ C F ∧ C F ⊆ D F ∧ I ∪ J ⊆ D F ∧
            (((#F : ℝ) < 4 * (1 / 2 : ℝ) * Real.log (2 * (1 / 2 : ℝ) / (1 / 100 : ℝ)) /
                Real.sqrt (1 / 100 : ℝ)) →
              (#(D F) : ℝ) ≤
                ((1 / 2 : ℝ) - (#F : ℝ) *
                  ((1 / 100 : ℝ) /
                    (8 * (1 / 2 : ℝ) * Real.log (2 * (1 / 2 : ℝ) / (1 / 100 : ℝ))))) *
                  (10 : ℝ)) := by
  classical
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun u v => u ≠ v ∧ u ≠ 0 ∧ v ≠ 0
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  let I : Finset (Fin 10) := {0}
  let J : Finset (Fin 10) := Finset.univ.erase 0
  have hfar : IsFar G (HasRhoIndepSet (1 / 2 : ℝ)) (1 / 100 : ℝ) := by
    rw [isFar_iff]
    intro H hH
    rcases (hasRhoIndepSet_iff.mp hH) with ⟨S, hSind, hScard⟩
    rw [Fintype.card_fin] at hScard
    have hS5 : 5 ≤ #S := by
      have : (5 : ℝ) ≤ (#S : ℝ) := by linarith
      exact_mod_cast this
    -- At least 4 vertices of `S` are nonzero, forming a clique in `G` with `≥ 6` edges deleted in
    -- `H`
    let S' := S.erase 0
    have hS'4 : 4 ≤ #S' := by
      dsimp only [S']
      by_cases h0 : (0 : Fin 10) ∈ S
      · rw [Finset.card_erase_of_mem h0]; omega
      · rw [Finset.erase_eq_of_notMem h0]; omega
    -- Directly count `inducedEdgeCount G S' = (#S').choose 2 ≥ 6`
    have hge6 : 6 ≤ editDist G H := by
      have hcard_E : inducedEdgeCount G S' = (#S').choose 2 := by
        have h2 := two_mul_inducedEdgeCount G S'
        have hdeg : ∀ v ∈ S', gDegIn G S' v = #S' - 1 := fun v hv => by
          rw [gDegIn_eq_card]
          have hf : S'.filter (fun w => G.Adj v w) = S'.erase v := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_erase, G]
            constructor
            · rintro ⟨hwS', hvw, _, _⟩; exact ⟨hvw.symm, hwS'⟩
            · rintro ⟨hwv, hwS'⟩
              exact ⟨hwS', hwv.symm, (Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp hwS').1⟩
          rw [hf, Finset.card_erase_of_mem hv]
        rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul] at h2
        have hch : 2 * (#S').choose 2 = #S' * (#S' - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #S').two_dvd
        have heq2 : 2 * inducedEdgeCount G S' = 2 * (#S').choose 2 := h2.trans hch.symm
        omega
      have hle_edit : inducedEdgeCount G S' ≤ editDist G H := by
        rw [inducedEdgeCount_eq_card, editDist_eq_card]
        refine Finset.card_le_card fun e he => ?_
        obtain ⟨heG, heS'⟩ :=
          (@Finset.mem_filter _ _ (fun _ => Fintype.decidableForallFintype) _ _).mp he
        rw [Finset.mem_symmDiff]
        left
        refine ⟨heG, ?_⟩
        rw [SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
          have hu : u ∈ S := (Finset.mem_erase.mp (heS' u (by simp))).2
          have hv : v ∈ S := (Finset.mem_erase.mp (heS' v (by simp))).2
          exact fun hH => hSind hu hv hadj.ne hH
      have h4ch : 6 ≤ (#S').choose 2 :=
        (show (6 : ℕ) = (4 : ℕ).choose 2 by decide) ▸ Nat.choose_le_choose 2 hS'4
      omega
    rw [Fintype.card_fin]
    have h6 : (6 : ℝ) ≤ (editDist G H : ℝ) := by exact_mod_cast hge6
    norm_num
    linarith
  have hstar : IsIndepSetStar G I J := by
    rw [isIndepSetStar_iff]
    refine ⟨by simp [I, SimpleGraph.IsIndepSet], ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx; simp only [I, Finset.mem_singleton] at hx
      subst hx; simp [J]
    · intro u hu v hv hadj
      simp only [I, Finset.mem_singleton] at hu
      subst hu
      exact hadj.2.1 rfl
  refine ⟨G, I, J, hfar, hstar, Finset.singleton_nonempty 0, ?_⟩
  rintro ⟨ℱ, C, D, F, _, hFI, _, _, hIJ_D, hD_bound⟩
  have hF_le1 : (#F : ℝ) ≤ 1 := by
    have : #F ≤ 1 := (Finset.card_le_card hFI).trans (by simp [I])
    exact_mod_cast this
  have h100 : (2 * (1 / 2 : ℝ) / (1 / 100 : ℝ)) = 100 := by norm_num
  have hlog100_gt : (4 : ℝ) < Real.log 100 := by
    have he4 : Real.exp 4 < 100 := by
      have he : Real.exp 1 < (2.8 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he4
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsmall : (#F : ℝ) < 4 * (1 / 2 : ℝ) * Real.log (2 * (1 / 2 : ℝ) / (1 / 100 : ℝ)) /
      Real.sqrt (1 / 100 : ℝ) := by
    rw [h100, hsqrt]; linarith
  have hDb := hD_bound hsmall
  rw [h100] at hDb
  have hD_le5 : (#(D F) : ℝ) ≤ 5 := by
    have hlog_pos : 0 < Real.log 100 := by linarith
    have hterm_nn : 0 ≤ (#F : ℝ) * ((1 / 100 : ℝ) / (8 * (1 / 2 : ℝ) * Real.log 100)) := by
      positivity
    linarith
  have hunion : I ∪ J = Finset.univ := by
    ext x
    simp only [I, J, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
      and_true, iff_true]
    exact eq_or_ne x 0
  have hD_ge10 : (10 : ℝ) ≤ (#(D F) : ℝ) := by
    have : 10 ≤ #(D F) := by
      calc 10 = #(Finset.univ : Finset (Fin 10)) := by simp
        _ = #(I ∪ J) := by rw [hunion]
        _ ≤ #(D F) := Finset.card_le_card hIJ_D
    exact_mod_cast this
  linarith

/-- **Sharp Repaired `lem:ISstar` (Form A — `(F, t)`-indexed family, valid for all independent set
stars `(I, J)`, including small cores)**: directly packages `lem:GCL-indepset-queries` together
with `prop:container-closure-queries` into a pair-indexed container family. -/
theorem indepSetStar_container_family_indexed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε) :
    let n := Fintype.card V
    let ρ' := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    let L := Real.log (2 * ρ' / ε)
    ∃ (C D : Finset V → ℕ → Finset V),
      ∀ I J : Finset V, IsIndepSetStar G I J →
        ∃ (F : Finset V) (t : ℕ),
          1 ≤ t ∧
          (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L ∧
          F ⊆ I ∧ I ⊆ C F t ∧ C F t ⊆ D F t ∧ I ∪ J ⊆ D F t ∧
          #F = min #I (2 * t) ∧
          (((4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ)) ∧
            (#(C F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ)) ∨
           (((t : ℝ) < 4 * ρ' * L / Real.sqrt ε) ∧
            (#(D F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ))) := by
  intro n ρ' L
  refine ⟨fun F t => starInnerContainer G F t, fun F t => starOuterContainer G F t,
    fun I J hIJ => ?_⟩
  have hI : G.IsIndepSet (I : Set V) := (isIndepSetStar_iff.mp hIJ).1
  obtain ⟨t, ht1, ht_le, hcase⟩ :=
    graph_container_lemma_indepset_queries hρ0 hρ1 hε0 hfar hI
  change (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L at ht_le
  change (((4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ)) ∧
    (#(starInnerContainer G I t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ)) ∨
    (((t : ℝ) < 4 * ρ' * L / Real.sqrt ε) ∧
    (#(starOuterContainer G I t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ))) at hcase
  set F := starFingerprint G I t
  have ⟨hCcl, hDcl⟩ := starContainer_closure G hI t
  refine ⟨F, t, ht1, ht_le, starFingerprint_subset_core G hI t,
    by dsimp only; rw [hCcl]; exact core_subset_starInnerContainer G hI t,
    by dsimp only; rw [hCcl, hDcl]; exact starInnerContainer_subset_outer G hI t,
    by dsimp only; rw [hDcl]; exact indepSetStar_subset_starOuterContainer G hIJ t,
    card_starFingerprint G hI t, ?_⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by dsimp only; rw [hCcl]; exact h2⟩
  · exact Or.inr ⟨h1, by dsimp only; rw [hDcl]; exact h2⟩

/-- **Sharp Repaired `lem:ISstar` (Form B — pure functions `C, D : Finset V → Finset V`, valid for
all independent set stars with core `|I| ≥ (16 (ρ')^2 / ε) ln(2 ρ' / ε)`)**: whenever the core is
at least twice the maximum step count, `#F = 2 t` uniquely determines `t = #F / 2`, recovering the
exact unindexed functional form of `lem:ISstar` (`main.tex:362-374`, with `t = |F| / 2`). -/
theorem indepSetStar_container_family_large_core {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hfar : IsFar G (HasRhoIndepSet ρ) ε) :
    let n := Fintype.card V
    let ρ' := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    let L := Real.log (2 * ρ' / ε)
    ∃ (ℱ : Finset (Finset V)) (C D : Finset V → Finset V),
      ∀ I J : Finset V, IsIndepSetStar G I J →
        (16 * ρ' ^ 2 / ε) * L ≤ (#I : ℝ) →
        ∃ F ∈ ℱ,
          F ⊆ I ∧ I ⊆ C F ∧ C F ⊆ D F ∧ I ∪ J ⊆ D F ∧
          (#F : ℝ) ≤ (16 * ρ' ^ 2 / ε) * L ∧
          (#(C F) : ℝ) ≤ (ρ' - (#F : ℝ) * (ε / (16 * ρ' * L))) * (n : ℝ) ∧
          (((#F : ℝ) < 8 * ρ' * L / Real.sqrt ε) →
            (#(D F) : ℝ) ≤ (ρ' - (#F : ℝ) * (ε / (16 * ρ' * L))) * (n : ℝ)) := by
  classical
  intro n ρ' L
  have ⟨_, _, hρle, _, _, _, hLgt, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  refine ⟨Finset.univ, fun F => starInnerContainer G F (#F / 2),
    fun F => starOuterContainer G F (#F / 2), fun I J hIJ hIbig => ?_⟩
  have hI : G.IsIndepSet (I : Set V) := (isIndepSetStar_iff.mp hIJ).1
  obtain ⟨t, ht1, ht_le, hcase⟩ :=
    graph_container_lemma_indepset_queries hρ0 hρ1 hε0 hfar hI
  change (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L at ht_le
  change (((4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ)) ∧
    (#(starInnerContainer G I t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ)) ∨
    (((t : ℝ) < 4 * ρ' * L / Real.sqrt ε) ∧
    (#(starOuterContainer G I t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ))) at hcase
  have h2x : 2 * ((8 * ρ' ^ 2 / ε) * L) = (16 * ρ' ^ 2 / ε) * L := by ring
  have h2t_le_I : 2 * t ≤ #I := by
    have : (2 * t : ℝ) ≤ (#I : ℝ) := by linarith
    exact_mod_cast this
  set F := starFingerprint G I t
  have hFcard : #F = 2 * t := by rw [card_starFingerprint G hI t, min_eq_right h2t_le_I]
  have hdiv : #F / 2 = t := by omega
  have ⟨hCcl, hDcl⟩ := starContainer_closure G hI t
  have hFr : (#F : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hFcard
  have hscale : (#F : ℝ) * (ε / (16 * ρ' * L)) = (t : ℝ) * (ε / (8 * ρ' * L)) := by
    rw [hFr]; ring
  refine ⟨F, Finset.mem_univ F, starFingerprint_subset_core G hI t,
    by dsimp only; rw [hdiv, hCcl]; exact core_subset_starInnerContainer G hI t,
    by dsimp only; rw [hdiv, hCcl, hDcl]; exact starInnerContainer_subset_outer G hI t,
    by dsimp only; rw [hdiv, hDcl]; exact indepSetStar_subset_starOuterContainer G hIJ t,
    by linarith, ?_, ?_⟩
  · dsimp only; rw [hdiv, hCcl, hscale]
    rcases hcase with ⟨_, hC⟩ | ⟨_, hD⟩
    · exact hC
    · exact (Nat.cast_le.mpr
        (Finset.card_le_card (starInnerContainer_subset_outer G hI t))).trans hD
  · intro hsmall
    dsimp only; rw [hdiv, hDcl, hscale]
    rcases hcase with ⟨hbig, _⟩ | ⟨_, hD⟩
    · exfalso
      have : 2 * (4 * ρ' * L / Real.sqrt ε) = 8 * ρ' * L / Real.sqrt ε := by ring
      linarith
    · exact hD

end LemmaISStar

end Papers.arxiv_2403_18777
