module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.MaxMinRegular
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2411_12659.AdmissiblePaths

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Papers.arxiv_2411_12659.BridgePaths
import Papers.arxiv_2411_12659.PathCounting
import Papers.arxiv_2411_12659.PathPruning
import Papers.arxiv_2411_12659.ShortPaths
import Papers.arxiv_2411_12659.SparsenessBootstrap

/-!
# Induced Even Cycles in Locally Sparse Graphs: Main Theorem and Conjecture Resolution

This module completes the formalization of Ding, Gao, Liu, Luan, and Sun,
*"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`), in Lean with standard
axioms:

1. **Key Lemma on bad admissible `s`-paths**:
   `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_ge_three` assembles the
   greedy path-pruning, internally vertex-disjoint subfamily extraction, and auxiliary-graph
   bridge-gluing stages for all `3 ≤ s ≤ ℓ`, and
   `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible` combines it with the
   `s = 2` dependent-random-choice case to cover every `2 ≤ s ≤ ℓ`.
2. **Inductive upper bound on bad induced `s`-paths**:
   `Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_of_badAdmissible_le` bounds `#(bad s)`
   by `(1 / (4 * K)) ^ (2 * ℓ - s) * |V| * d ^ s` whenever each `#(badAdmissible s')`
   (`2 ≤ s' ≤ s`) is bounded by half that quantity in a `K`-almost-regular graph.
3. **Main Theorem and affirmative resolution of the Fox–Nenadov–Pham conjecture**:
   `Papers.arxiv_2411_12659.exists_hasInducedCycle_two_mul_of_isLocallySparse` and
   `Papers.arxiv_2411_12659.exists_isIndContained_cycleGraph_two_mul_of_isLocallySparse` prove
   that for every `c > 0` and integer `ℓ ≥ 2` there exists `C > 1` such that every nonempty finite
   `(c, t)`-locally sparse graph (`t > 0`) on `n` vertices with at least
   `C * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ)` edges contains an induced `2 * ℓ`-cycle, yielding the
   induced relative extremal bound
   `Papers.arxiv_2411_12659.exists_inducedRelativeExtremalNumber_cycleGraph_two_mul_le`.

## Main declarations

* `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_ge_three`
* `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible`
* `Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_of_badAdmissible_le`
* `Papers.arxiv_2411_12659.exists_hasInducedCycle_two_mul_of_isLocallySparse`
* `Papers.arxiv_2411_12659.exists_isIndContained_cycleGraph_two_mul_of_isLocallySparse`
* `Papers.arxiv_2411_12659.exists_inducedRelativeExtremalNumber_cycleGraph_two_mul_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Sections 1, 3, 5):
* :
  `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_ge_three`,
  `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible`
* :
  `Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_of_badAdmissible_le`,
  `Papers.arxiv_2411_12659.exists_hasInducedCycle_two_mul_of_isLocallySparse`,
  `Papers.arxiv_2411_12659.exists_isIndContained_cycleGraph_two_mul_of_isLocallySparse`
* :
  `Papers.arxiv_2411_12659.exists_inducedRelativeExtremalNumber_cycleGraph_two_mul_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

/-! ### 1. Key Lemma on Bad Admissible Induced Paths -/

section KeyLemma

private lemma nonempty_of_averageDegree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hd : 0 < G.averageDegree) : Nonempty V := by
  cases isEmpty_or_nonempty V with
  | inl _ => exact False.elim (hd.ne' G.averageDegree_eq_zero_of_isEmpty)
  | inr h => exact h

/-- Fixed-`s` case (`3 ≤ s ≤ ℓ`) of the key lemma, combining greedy path pruning, exact-size
internally vertex-disjoint `(x, y)`-path extraction, and auxiliary-graph bridge-path gluing. -/
private lemma exists_hasInducedCycle_of_badAdmissible_fixed.{u}
    {K : ℝ} (hK : 0 < K) {s ℓ : ℕ} (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {L : ℝ}, L₀ ≤ L →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
            ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
              0 < t → G.IsMaxMinRegular K → G.IsLocallySparse (1 - ε) (β * t) →
              2 * C * t ≤ G.averageDegree →
              (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - s) *
                  (Fintype.card V : ℝ) * G.averageDegree ^ s ≤
                (#(badAdmissibleInducedPathFinsets G L t s) : ℝ) →
              G.HasInducedCycle (2 * ℓ) := by
  obtain ⟨ε_max, hε_max_pos, hpipe_ε⟩ := hasInducedCycle_of_pruned_badAdmissible_family.{u} hs hsℓ
  refine ⟨min (1 / 2) ε_max, lt_min (by norm_num) hε_max_pos, fun {ε} hε_pos hε_le ↦ ?_⟩
  obtain ⟨M_γ, hM_γ_gt1, hpipe⟩ := hpipe_ε hε_pos (hε_le.trans (min_le_right _ _))
  refine ⟨1, zero_lt_one, fun {β} hβ1 ↦ ?_⟩
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ1
  let γ : ℝ := M_γ * β
  have hγ_pos : 0 < γ := mul_pos (zero_lt_one.trans hM_γ_gt1) hβ_pos
  have hβ_le_γ : β ≤ γ := by linarith [mul_le_mul_of_nonneg_right hM_γ_gt1.le hβ_pos.le]
  have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ := (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - s)
  have hg_pos : 0 < g := by positivity
  let L₀ : ℝ := 4 * ((s - 1 : ℕ) : ℝ) ^ 2 * γ
  refine ⟨L₀, by positivity, fun {L} hL_ge ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  let C₀ : ℝ := max 1 (2 * K ^ (s - 1) * γ / g)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun {C} hC_ge {V} _ G _ {t} ht hreg hsparse hd_lb hbad_lb ↦ ?_⟩
  have hC_pos : 0 < C := hC₀_pos.trans_le hC_ge
  have hd_pos : 0 < G.averageDegree := lt_of_lt_of_le (by positivity) hd_lb
  have : Nonempty V := nonempty_of_averageDegree_pos hd_pos
  classical
  obtain ⟨x, F', hF'_ne, hF'_mem, hF'_pref, hF'_end⟩ :=
    exists_pruned_badAdmissible_family G (by omega : 2 ≤ s) hK hg_pos hd_pos hreg hbad_lb
  obtain ⟨f₀, hf₀⟩ := hF'_ne
  have hε_half : ε ≤ 1 / 2 := hε_le.trans (min_le_left _ _)
  have hβt_gt1 : 1 < β * t := hsparse.one_lt_of_adj (by linarith : 0 < 1 - ε)
    (f₀.map_rel_iff.mpr ((pathGraph_adj (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)).mpr
      (Or.inl rfl)))
  have hγt_gt1 : 1 < γ * t := hβt_gt1.trans_le (mul_le_mul_of_nonneg_right hβ_le_γ ht.le)
  let k : ℕ := ⌈γ * t⌉₊
  have hk_le : (k : ℝ) ≤ L * t / (2 * ((s - 1 : ℕ) : ℝ) ^ 2) := by
    have hk_le_2 : (k : ℝ) ≤ 2 * γ * t := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ γ * t)]
    rw [le_div_iff₀ (by positivity)]
    calc (k : ℝ) * (2 * ((s - 1 : ℕ) : ℝ) ^ 2)
        ≤ (2 * γ * t) * (2 * ((s - 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hk_le_2 (by positivity)
      _ = L₀ * t := by ring
      _ ≤ L * t := mul_le_mul_of_nonneg_right hL_ge ht.le
  have hF'_adm : ∀ f ∈ F', f ⟨0, by omega⟩ = x ∧
      Finset.univ.map f.toEmbedding ∈ admissibleInducedPathFinsets G L t s :=
    fun f hf ↦ ⟨(hF'_mem f hf).1, (mem_badAdmissibleInducedPathFinsets.mp (hF'_mem f hf).2).1⟩
  have hex_Py : ∀ b : auxPartB F', ∃ Py : Finset (pathGraph (s + 1) ↪g G),
      Py ⊆ F' ∧ γ * t ≤ (#Py : ℝ) ∧ (∀ f ∈ Py, f ⟨s, Nat.lt_succ_self s⟩ = b.1) ∧
      (∀ f₁ ∈ Py, ∀ f₂ ∈ Py, f₁ ≠ f₂ →
        ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j) := fun b ↦ by
    obtain ⟨fb, hfbF', hfb_end⟩ := mem_auxPartB.mp b.2
    obtain ⟨Py, hPy_sub, hPy_card, hPy_ends, hPy_disj⟩ :=
      exists_internallyDisjoint_subfamily_card_eq hs hL_pos ht hF'_adm
        (by simpa [hfb_end] using hF'_end fb hfbF') hk_le
    exact ⟨Py, hPy_sub, hPy_card ▸ Nat.le_ceil (γ * t), fun f hf ↦ (hPy_ends f hf).2,
      fun f₁ hf₁ f₂ hf₂ hne ↦ areInternallyDisjointPaths_iff.mp (hPy_disj f₁ hf₁ f₂ hf₂ hne)⟩
  choose Py hPy using hex_Py
  have hpref_ge : ∀ f ∈ F', γ * t ≤
      (#(F'.filter fun f' ↦ ∀ i : Fin s, f' (Fin.castSucc i) = f (Fin.castSucc i)) : ℝ) := by
    intro f hf
    have hγC : 2 * K ^ (s - 1) * γ ≤ C * g :=
      (div_le_iff₀ hg_pos).mp ((le_max_right _ _).trans hC_ge)
    refine ((le_div_iff₀ (by positivity)).mpr ?_).trans (hF'_pref f hf).le
    calc γ * t * (4 * K ^ (s - 1)) = 2 * (2 * K ^ (s - 1) * γ) * t := by ring
      _ ≤ 2 * (C * g) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγC (by norm_num)) ht.le
      _ = g * (2 * C * t) := by ring
      _ ≤ g * G.averageDegree := mul_le_mul_of_nonneg_left hd_lb hg_pos.le
  exact hpipe ht le_rfl G F' Py hsparse ⟨f₀, hf₀⟩ (fun f hf ↦ (hF'_mem f hf).1) hpref_ge hPy

/-- **Key Lemma (`3 ≤ s ≤ ℓ` case)**: for `0 < K` and `2 ≤ ℓ`, under the parameter hierarchy
`1 / C ≪ 1 / L ≪ 1 / β ≪ ε ≪ 1 / K, 1 / ℓ`, every finite `K`-almost-regular
`(1 - ε, β * t)`-locally sparse graph `G` (`0 < t`) with `G.averageDegree ≥ 2 * C * t` and at least
`(1 / 2) * (1 / (4 * K)) ^ (2 * ℓ - s) * |V| * G.averageDegree ^ s` bad admissible `s`-paths for
some `3 ≤ s ≤ ℓ` contains an induced cycle of length `2 * ℓ`. -/
theorem exists_hasInducedCycle_of_badAdmissible_ge_three.{u}
    {K : ℝ} (hK : 0 < K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {L : ℝ}, L₀ ≤ L →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
            ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ} {s : ℕ},
              0 < t → 3 ≤ s → s ≤ ℓ → G.IsMaxMinRegular K →
              G.IsLocallySparse (1 - ε) (β * t) → 2 * C * t ≤ G.averageDegree →
              (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - s) *
                  (Fintype.card V : ℝ) * G.averageDegree ^ s ≤
                (#(badAdmissibleInducedPathFinsets G L t s) : ℝ) →
              G.HasInducedCycle (2 * ℓ) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ3
  · refine ⟨1, zero_lt_one, fun _ _ ↦ ⟨1, zero_lt_one, fun _ ↦ ⟨1, zero_lt_one, fun _ ↦
      ⟨1, zero_lt_one, fun _ {_} _ _ _ {_} {s} _ hs3 hsℓ _ _ _ _ ↦ by omega⟩⟩⟩⟩
  · let S_idx : Finset ℕ := Icc 3 ℓ
    have hS_ne : S_idx.Nonempty := nonempty_Icc.mpr hℓ3
    choose ε₀_s hε₀_s_pos hstep_ε using fun s : S_idx ↦
      exists_hasInducedCycle_of_badAdmissible_fixed.{u}
        hK (mem_Icc.mp s.2).1 (mem_Icc.mp s.2).2
    refine ⟨S_idx.attach.inf' hS_ne.attach ε₀_s,
      (lt_inf'_iff hS_ne.attach).mpr fun s _ ↦ hε₀_s_pos s, fun {ε} hε_pos hε_le ↦ ?_⟩
    choose β₀_s hβ₀_s_pos hstep_β using fun s : S_idx ↦
      hstep_ε s hε_pos (hε_le.trans (inf'_le ε₀_s (mem_attach _ s)))
    obtain ⟨s_wit, hs_wit⟩ := hS_ne.attach
    refine ⟨S_idx.attach.sup' hS_ne.attach β₀_s,
      lt_of_lt_of_le (hβ₀_s_pos s_wit) (le_sup' β₀_s hs_wit), fun {β} hβ_ge ↦ ?_⟩
    choose L₀_s hL₀_s_pos hstep_L using fun s : S_idx ↦
      hstep_β s ((le_sup' β₀_s (mem_attach _ s)).trans hβ_ge)
    refine ⟨S_idx.attach.sup' hS_ne.attach L₀_s,
      lt_of_lt_of_le (hL₀_s_pos s_wit) (le_sup' L₀_s hs_wit), fun {L} hL_ge ↦ ?_⟩
    choose C₀_s hC₀_s_pos hstep_C using fun s : S_idx ↦
      hstep_L s ((le_sup' L₀_s (mem_attach _ s)).trans hL_ge)
    refine ⟨S_idx.attach.sup' hS_ne.attach C₀_s,
      lt_of_lt_of_le (hC₀_s_pos s_wit) (le_sup' C₀_s hs_wit),
      fun {C} hC_ge {V} _ G _ {t} {s} ht hs3 hsℓ hreg hsparse hd_lb hbad ↦ ?_⟩
    let s_sub : S_idx := ⟨s, mem_Icc.mpr ⟨hs3, hsℓ⟩⟩
    exact hstep_C s_sub ((le_sup' C₀_s (mem_attach _ s_sub)).trans hC_ge) G ht hreg hsparse hd_lb
      hbad

/-- **Key Lemma (`2 ≤ s ≤ ℓ`)**: for `0 < K` and `2 ≤ ℓ`, under the parameter hierarchy
`1 / C ≪ 1 / L ≪ 1 / β ≪ ε ≪ 1 / K, 1 / ℓ`, every finite `K`-almost-regular
`(1 - ε, β * t)`-locally sparse graph `G` (`0 < t`) with `G.averageDegree ≥ 2 * C * t` and at least
`(1 / 2) * (1 / (4 * K)) ^ (2 * ℓ - s) * |V| * G.averageDegree ^ s` bad admissible `s`-paths for
some `2 ≤ s ≤ ℓ` contains an induced cycle of length `2 * ℓ`. -/
theorem exists_hasInducedCycle_of_badAdmissible.{u}
    {K : ℝ} (hK : 0 < K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {L : ℝ}, L₀ ≤ L →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {C : ℝ}, C₀ ≤ C →
            ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ} {s : ℕ},
              0 < t → 2 ≤ s → s ≤ ℓ → G.IsMaxMinRegular K →
              G.IsLocallySparse (1 - ε) (β * t) → 2 * C * t ≤ G.averageDegree →
              (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - s) *
                  (Fintype.card V : ℝ) * G.averageDegree ^ s ≤
                (#(badAdmissibleInducedPathFinsets G L t s) : ℝ) →
              G.HasInducedCycle (2 * ℓ) := by
  obtain ⟨ε₂, hε₂_pos, h2_ε⟩ := exists_hasInducedCycle_of_badAdmissible_two.{u} hK hℓ
  obtain ⟨ε₃, hε₃_pos, h3_ε⟩ := exists_hasInducedCycle_of_badAdmissible_ge_three.{u} hK hℓ
  refine ⟨min ε₂ ε₃, lt_min hε₂_pos hε₃_pos, fun {ε} hε_pos hε_le ↦ ?_⟩
  obtain ⟨β₂, hβ₂_pos, h2_β⟩ := h2_ε hε_pos (hε_le.trans (min_le_left _ _))
  obtain ⟨β₃, _, h3_β⟩ := h3_ε hε_pos (hε_le.trans (min_le_right _ _))
  refine ⟨max β₂ β₃, lt_of_lt_of_le hβ₂_pos (le_max_left _ _), fun {β} hβ_ge ↦ ?_⟩
  obtain ⟨L₂, hL₂_pos, h2_L⟩ := h2_β ((le_max_left _ _).trans hβ_ge)
  obtain ⟨L₃, _, h3_L⟩ := h3_β ((le_max_right _ _).trans hβ_ge)
  refine ⟨max L₂ L₃, lt_of_lt_of_le hL₂_pos (le_max_left _ _), fun {L} hL_ge ↦ ?_⟩
  obtain ⟨C₂, hC₂_pos, h2_C⟩ := h2_L ((le_max_left _ _).trans hL_ge)
  obtain ⟨C₃, _, h3_C⟩ := h3_L ((le_max_right _ _).trans hL_ge)
  have hC₀_pos : 0 < max C₂ C₃ := lt_of_lt_of_le hC₂_pos (le_max_left _ _)
  refine ⟨max C₂ C₃, hC₀_pos,
    fun {C} hC_ge {V} _ G _ {t} {s} ht hs2 hsℓ hreg hsparse hd_lb hbad ↦ ?_⟩
  rcases eq_or_lt_of_le hs2 with rfl | hs3
  · have hC_pos : 0 < C := hC₀_pos.trans_le hC_ge
    have : Nonempty V := nonempty_of_averageDegree_pos (lt_of_lt_of_le (by positivity) hd_lb)
    exact h2_C ((le_max_left _ _).trans hC_ge) G ht hreg hsparse hd_lb hbad
  · exact h3_C ((le_max_right _ _).trans hC_ge) G ht hs3 hsℓ hreg hsparse hd_lb hbad

end KeyLemma

/-! ### 2. Inductive Upper Bound on Bad Induced Paths -/

section BadPathBound

/-- Inductive upper bound on bad induced `s`-paths in a finite `K`-almost-regular graph (`0 < K`,
`1 ≤ s ≤ 2 * ℓ`): if for every `2 ≤ s' ≤ s` the number of bad admissible `s'`-paths is at most
`(1 / 2) * (1 / (4 * K)) ^ (2 * ℓ - s') * |V| * G.averageDegree ^ s'`, then the number of bad
induced `s`-paths is at most `(1 / (4 * K)) ^ (2 * ℓ - s) * |V| * G.averageDegree ^ s`. -/
theorem card_badInducedPathFinsets_le_of_badAdmissible_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {K L t : ℝ} {s ℓ : ℕ} (hK : 0 < K) (hreg : G.IsMaxMinRegular K)
    (hs1 : 1 ≤ s) (hsℓ : s ≤ 2 * ℓ)
    (hbadAdm : ∀ {s' : ℕ}, 2 ≤ s' → s' ≤ s →
      (#(badAdmissibleInducedPathFinsets G L t s') : ℝ) ≤
        (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - s') *
          (Fintype.card V : ℝ) * G.averageDegree ^ s') :
    (#(badInducedPathFinsets G L t s) : ℝ) ≤
      (1 / (4 * K)) ^ (2 * ℓ - s) * (Fintype.card V : ℝ) * G.averageDegree ^ s := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have hempty : badInducedPathFinsets G L t s = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
        have hcard := (mem_inducedPathFinsets.mp (mem_badInducedPathFinsets.mp hS).1).card_eq
        obtain ⟨v, _⟩ := card_pos.mp (by omega : 0 < #S)
        exact isEmptyElim v
    simp [hempty]
  | inr _ =>
    obtain ⟨vmax, hvmax⟩ := G.exists_maximal_degree_vertex
    have hmax_le : (G.maxDegree : ℝ) ≤ K * G.averageDegree :=
      hvmax ▸ hreg.degree_le_mul_averageDegree vmax
    have hd_nn : 0 ≤ G.averageDegree := G.averageDegree_nonneg
    induction s with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [badInducedPathFinsets_one, card_empty, Nat.cast_zero]; positivity
      · have hrec : (#(badInducedPathFinsets G L t (m + 1)) : ℝ) ≤
            2 * (G.maxDegree : ℝ) * (#(badInducedPathFinsets G L t m) : ℝ) +
              (#(badAdmissibleInducedPathFinsets G L t (m + 1)) : ℝ) := by
          simpa using (Nat.cast_le (α := ℝ).mpr
            (card_badInducedPathFinsets_le_add
              (G := G) (L := L) (t := t) (s := m + 1) (by omega)))
        have hih := ih hm_pos (by omega) (fun hs'2 hs'm ↦ hbadAdm hs'2 (by omega))
        have hterm1 : 2 * (G.maxDegree : ℝ) * (#(badInducedPathFinsets G L t m) : ℝ) ≤
            (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - (m + 1)) *
              (Fintype.card V : ℝ) * G.averageDegree ^ (m + 1) := by
          have hexp : 2 * ℓ - m = (2 * ℓ - (m + 1)) + 1 := by omega
          have h2K : 2 * K * (1 / (4 * K)) = (1 / 2 : ℝ) := by field_simp [hK.ne']; ring
          calc 2 * (G.maxDegree : ℝ) * (#(badInducedPathFinsets G L t m) : ℝ)
              ≤ 2 * (K * G.averageDegree) *
                  ((1 / (4 * K)) ^ (2 * ℓ - m) * (Fintype.card V : ℝ) * G.averageDegree ^ m) :=
                mul_le_mul (by linarith) hih (Nat.cast_nonneg _) (by positivity)
            _ = (2 * K * (1 / (4 * K))) * (1 / (4 * K)) ^ (2 * ℓ - (m + 1)) *
                  (Fintype.card V : ℝ) * (G.averageDegree ^ m * G.averageDegree) := by
                rw [hexp, pow_succ]; ring
            _ = (1 / 2 : ℝ) * (1 / (4 * K)) ^ (2 * ℓ - (m + 1)) *
                  (Fintype.card V : ℝ) * G.averageDegree ^ (m + 1) := by rw [h2K, ← pow_succ]
        linarith [hbadAdm (by omega : 2 ≤ m + 1) le_rfl]

end BadPathBound

/-! ### 3. Main Theorem and Resolution of the Fox–Nenadov–Pham Conjecture -/

section MainTheorem

private lemma card_edgeFinset_lt_sq_card {U : Type*} [Fintype U] [Nonempty U]
    (G' : SimpleGraph U) [DecidableRel G'.Adj] :
    (#G'.edgeFinset : ℝ) < (Fintype.card U : ℝ) ^ 2 := by
  have hsum_lt : ∑ v : U, G'.degree v < Fintype.card U ^ 2 :=
    (sum_lt_sum_of_nonempty univ_nonempty fun v _ ↦ G'.degree_lt_card_verts v).trans_eq
      (by rw [sum_const, card_univ, smul_eq_mul, ← sq])
  have h2 : 2 * #G'.edgeFinset < 2 * Fintype.card U ^ 2 := by
    have := G'.sum_degrees_eq_twice_card_edges
    have := pow_pos (Fintype.card_pos (α := U)) 2; omega
  exact_mod_cast Nat.lt_of_mul_lt_mul_left h2

private lemma two_mul_bad_coeff_le_induced_coeff {K : ℝ} (hK : 0 < K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) :
    2 * ((1 / (4 * K)) ^ ℓ * m * d ^ ℓ) ≤ m * d ^ ℓ / ((2 : ℝ) ^ (ℓ + 1) * K ^ ℓ) := by
  have h2_le_4 : 2 * (2 : ℝ) ^ (ℓ + 1) ≤ (4 : ℝ) ^ ℓ :=
    calc 2 * (2 : ℝ) ^ (ℓ + 1) = (2 : ℝ) ^ (ℓ + 2) := (pow_succ' (2 : ℝ) (ℓ + 1)).symm
      _ ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ 2) ^ ℓ := pow_mul (2 : ℝ) 2 ℓ
      _ = (4 : ℝ) ^ ℓ := by norm_num
  have hden_le : 2 * ((2 : ℝ) ^ (ℓ + 1) * K ^ ℓ) ≤ (4 * K) ^ ℓ :=
    calc 2 * ((2 : ℝ) ^ (ℓ + 1) * K ^ ℓ) = (2 * (2 : ℝ) ^ (ℓ + 1)) * K ^ ℓ := by ring
      _ ≤ (4 : ℝ) ^ ℓ * K ^ ℓ := mul_le_mul_of_nonneg_right h2_le_4 (by positivity)
      _ = (4 * K) ^ ℓ := (mul_pow 4 K ℓ).symm
  rw [le_div_iff₀ (by positivity)]
  calc 2 * ((1 / (4 * K)) ^ ℓ * m * d ^ ℓ) * ((2 : ℝ) ^ (ℓ + 1) * K ^ ℓ)
      = (m * d ^ ℓ) * ((2 * ((2 : ℝ) ^ (ℓ + 1) * K ^ ℓ)) / (4 * K) ^ ℓ) := by
          rw [one_div_pow]; ring
    _ ≤ (m * d ^ ℓ) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hden_le) (by positivity)
    _ = m * d ^ ℓ := mul_one _

private lemma good_upper_lt_lower {K L C_reg t m d : ℝ} {ℓ : ℕ}
    (hK : 0 < K) (hL : 0 < L) (ht : 0 < t) (hm : 0 < m) (hℓ : 2 ≤ ℓ)
    (hC_L : 4 * K * (L + 1) ≤ C_reg)
    (hd_half : C_reg * t ^ (1 - 1 / (ℓ : ℝ)) * m ^ (1 / (ℓ : ℝ)) ≤ d) :
    m ^ 2 * (L * t) ^ (ℓ - 1) < (1 / (4 * K)) ^ ℓ * m * d ^ ℓ := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC_pos : 0 < C_reg := lt_of_lt_of_le (by positivity) hC_L
  have ht_pow : (t ^ (1 - 1 / (ℓ : ℝ))) ^ ℓ = t ^ (ℓ - 1) := by
    rw [← Real.rpow_mul_natCast ht.le]
    have hexp : (1 - 1 / (ℓ : ℝ)) * (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one, sub_mul, one_mul,
        one_div_mul_cancel hℓ_ne]
    rw [hexp, Real.rpow_natCast]
  have hm_pow : (m ^ (1 / (ℓ : ℝ))) ^ ℓ = m := by
    rw [← Real.rpow_mul_natCast hm.le, one_div_mul_cancel hℓ_ne, Real.rpow_one]
  have hd_pow_ge : C_reg ^ ℓ * t ^ (ℓ - 1) * m ≤ d ^ ℓ :=
    calc C_reg ^ ℓ * t ^ (ℓ - 1) * m
        = (C_reg * t ^ (1 - 1 / (ℓ : ℝ)) * m ^ (1 / (ℓ : ℝ))) ^ ℓ := by
            rw [mul_pow, mul_pow, ht_pow, hm_pow]
      _ ≤ d ^ ℓ := pow_le_pow_left₀ (by positivity) hd_half ℓ
  have hL_ratio : L + 1 ≤ C_reg / (4 * K) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hL_pow_lt : L ^ (ℓ - 1) < (C_reg / (4 * K)) ^ ℓ :=
    (pow_lt_pow_left₀ (by linarith) hL.le (by omega)).trans_le
      ((pow_le_pow_right₀ (by linarith) (by omega)).trans
        (pow_le_pow_left₀ (by positivity) hL_ratio ℓ))
  calc m ^ 2 * (L * t) ^ (ℓ - 1)
      = L ^ (ℓ - 1) * (t ^ (ℓ - 1) * m ^ 2) := by rw [mul_pow]; ring
    _ < (C_reg / (4 * K)) ^ ℓ * (t ^ (ℓ - 1) * m ^ 2) :=
        mul_lt_mul_of_pos_right hL_pow_lt (by positivity)
    _ = (1 / (4 * K)) ^ ℓ * m * (C_reg ^ ℓ * t ^ (ℓ - 1) * m) := by
        rw [div_eq_mul_one_div C_reg (4 * K), mul_pow]; ring
    _ ≤ (1 / (4 * K)) ^ ℓ * m * d ^ ℓ :=
        mul_le_mul_of_nonneg_left hd_pow_ge (by positivity)

/-- **Main Theorem**: for every `c > 0` and integer `ℓ ≥ 2`, there exists `C > 1` such that every
nonempty finite `(c, t)`-locally sparse graph `G` (`t > 0`) on `n` vertices with at least
`C * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ)` edges contains an induced cycle of length `2 * ℓ`. -/
theorem exists_hasInducedCycle_two_mul_of_isLocallySparse.{u}
    {c : ℝ} (hc : 0 < c) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
        0 < t → G.IsLocallySparse c t →
        C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        G.HasInducedCycle (2 * ℓ) := by
  let α : ℝ := 1 / (ℓ : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_half : α ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (Nat.ofNat_le_cast.mpr hℓ)
  let K : ℝ := (2 : ℝ) ^ (3 / α + 4)
  have hK_pos : 0 < K := by positivity
  obtain ⟨ε_path, hε_path_pos, hpath_ε⟩ :=
    exists_card_inducedPathFinsets_ge.{u} hK_pos (by omega : 1 ≤ ℓ)
  obtain ⟨ε_key, hε_key_pos, hkey_ε⟩ := exists_hasInducedCycle_of_badAdmissible.{u} hK_pos hℓ
  let ε : ℝ := min (min ε_path ε_key) (1 / 2)
  have hε_pos : 0 < ε := lt_min (lt_min hε_path_pos hε_key_pos) (by norm_num)
  obtain ⟨β_path, _, hpath_β⟩ := hpath_ε hε_pos ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨β_key, _, hkey_β⟩ := hkey_ε hε_pos ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨β_boot, _, hboot⟩ :=
    exists_isLocallySparse_one_sub_of_isBipartite_not_isIndContained.{u, 0}
      (cycleGraph (2 * ℓ)) (isBipartite_cycleGraph_even ℓ) hc hε_pos
  let β : ℝ := max β_boot (max β_path β_key)
  obtain ⟨C_path, _, hpath_C⟩ := hpath_β (β := β) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨L_key, _, hkey_L⟩ := hkey_β (β := β) ((le_max_right _ _).trans (le_max_right _ _))
  let L : ℝ := max L_key 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_key, _, hkey_C⟩ := hkey_L (L := L) (le_max_left _ _)
  let C_reg : ℝ := max 1 (max C_path (max C_key (4 * K * (L + 1))))
  have hC_reg_ge1 : 1 ≤ C_reg := le_max_left _ _
  have hC_reg_pos : 0 < C_reg := zero_lt_one.trans_le hC_reg_ge1
  let C : ℝ := max 2 (4 * C_reg)
  refine ⟨C, lt_of_lt_of_le one_lt_two (le_max_left _ _),
    fun {V} _ _ G _ {t} ht hG_sparse hedge ↦ ?_⟩
  by_contra hno_cyc
  obtain ⟨S, hS_ne, hG'_reg, hG'_edge_raw⟩ :=
    exists_nonempty_isMaxMinRegular_induce_of_edge_ge G hα_pos (C := C * t ^ (1 - α)) hedge
  let G' : SimpleGraph S := G.induce (S : Set V)
  have : Nonempty S := hS_ne.to_subtype
  let m : ℝ := (Fintype.card S : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hG'_edge : C_reg * t ^ (1 - α) * m ^ (1 + α) ≤ (#G'.edgeFinset : ℝ) := by
    have h4C : C_reg ≤ C / 4 := by linarith [le_max_right 2 (4 * C_reg)]
    have hm_eq : (#S : ℝ) = m := (Nat.cast_inj.mpr (Fintype.card_coe S)).symm
    refine (?_ : _ ≤ ((C * t ^ (1 - α)) / 4) * (#S : ℝ) ^ (1 + α)).trans hG'_edge_raw
    rw [hm_eq, show (C * t ^ (1 - α)) / 4 = (C / 4) * t ^ (1 - α) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h4C (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg hm_pos.le _)
  have hno_cyc' : ¬ G'.HasInducedCycle (2 * ℓ) := fun h ↦ hno_cyc h.of_induce
  have hG'_sparse : G'.IsLocallySparse (1 - ε) (β * t) :=
    hboot (le_max_left _ _) G' (hG_sparse.induce (S : Set V))
      (mt (G'.hasInducedCycle_iff_isIndContained (2 * ℓ)).mpr hno_cyc')
  have htm : t ≤ m := by
    have hedge_lt_sq : (#G'.edgeFinset : ℝ) < m ^ 2 := card_edgeFinset_lt_sq_card G'
    have hm_split : m ^ 2 = m ^ (1 - α) * m ^ (1 + α) := by
      rw [← Real.rpow_add hm_pos (1 - α) (1 + α),
        show (1 - α) + (1 + α) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1_le : t ^ (1 - α) * m ^ (1 + α) ≤ C_reg * t ^ (1 - α) * m ^ (1 + α) := by
      have : 0 ≤ t ^ (1 - α) * m ^ (1 + α) := by positivity
      nlinarith
    have hrpow_lt : t ^ (1 - α) < m ^ (1 - α) :=
      lt_of_mul_lt_mul_right (by linarith : t ^ (1 - α) * m ^ (1 + α) < m ^ (1 - α) * m ^ (1 + α))
        (by positivity)
    by_contra! hmt
    exact (Real.rpow_lt_rpow hm_pos.le hmt (by linarith : 0 < 1 - α)).not_gt hrpow_lt
  let d : ℝ := G'.averageDegree
  have hd_strong : 2 * C_reg * t ^ (1 - α) * m ^ α ≤ d := by
    have hdm : d * m = 2 * (#G'.edgeFinset : ℝ) :=
      G'.averageDegree_mul_card_eq_two_mul_card_edgeFinset
    have hm_1α : m ^ (1 + α) = m * m ^ α := by rw [Real.rpow_add hm_pos 1 α, Real.rpow_one]
    refine le_of_mul_le_mul_right ?_ hm_pos
    calc (2 * C_reg * t ^ (1 - α) * m ^ α) * m
        = 2 * (C_reg * t ^ (1 - α) * m ^ (1 + α)) := by rw [hm_1α]; ring
      _ ≤ 2 * (#G'.edgeFinset : ℝ) := by linarith
      _ = d * m := hdm.symm
  have hd_ge : 2 * C_reg * t ≤ d := by
    have ht_split : t ^ (1 - α) * t ^ α = t := by
      rw [← Real.rpow_add ht (1 - α) α, sub_add_cancel, Real.rpow_one]
    calc 2 * C_reg * t = 2 * C_reg * (t ^ (1 - α) * t ^ α) := by rw [ht_split]
      _ = 2 * C_reg * t ^ (1 - α) * t ^ α := by ring
      _ ≤ 2 * C_reg * t ^ (1 - α) * m ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htm hα_pos.le) (by positivity)
      _ ≤ d := hd_strong
  have hC_key_le : C_key ≤ C_reg :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hbad_ℓ : (#(badInducedPathFinsets G' L t ℓ) : ℝ) ≤ (1 / (4 * K)) ^ ℓ * m * d ^ ℓ := by
    have hraw := card_badInducedPathFinsets_le_of_badAdmissible_le G' hK_pos hG'_reg
      (by omega : 1 ≤ ℓ) (by omega : ℓ ≤ 2 * ℓ) fun hs'2 hs'ℓ ↦ by
        by_contra! hgt
        exact hno_cyc' (hkey_C hC_key_le G' ht hs'2 hs'ℓ hG'_reg hG'_sparse hd_ge hgt.le)
    rwa [show 2 * ℓ - ℓ = ℓ by omega] at hraw
  have htot_2 : 2 * ((1 / (4 * K)) ^ ℓ * m * d ^ ℓ) ≤ (#(inducedPathFinsets G' ℓ) : ℝ) :=
    (two_mul_bad_coeff_le_induced_coeff hK_pos hℓ hm_pos.le G'.averageDegree_nonneg).trans
      (hpath_C ((le_max_left _ _).trans (le_max_right _ _)) G' hG'_reg hG'_sparse hd_ge)
  have hgood_plus_bad : (#(inducedPathFinsets G' ℓ) : ℝ) ≤
      (#(goodInducedPathFinsets G' L t ℓ) : ℝ) + (#(badInducedPathFinsets G' L t ℓ) : ℝ) := by
    classical
    have hsub : inducedPathFinsets G' ℓ ⊆
        goodInducedPathFinsets G' L t ℓ ∪ badInducedPathFinsets G' L t ℓ := fun P hP ↦
      if hgood : P ∈ goodInducedPathFinsets G' L t ℓ then mem_union.mpr (Or.inl hgood)
      else mem_union.mpr (Or.inr (mem_badInducedPathFinsets.mpr ⟨hP, hgood⟩))
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hgood_le := card_goodInducedPathFinsets_le
    (G := G') (L := L) (t := t) (by omega : 1 ≤ ℓ) (by positivity)
  have hd_half : C_reg * t ^ (1 - α) * m ^ α ≤ d := by
    have : 0 ≤ C_reg * t ^ (1 - α) * m ^ α := by positivity
    linarith
  linarith [good_upper_lt_lower hK_pos hL_pos ht hm_pos hℓ
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hd_half]

/-- Induced-containment (`⊴`) formulation of the main theorem: for every `c > 0` and integer
`ℓ ≥ 2`, there exists `C > 1` such that every nonempty finite `(c, t)`-locally sparse graph `G`
(`t > 0`) on `n` vertices with at least `C * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ)` edges satisfies
`cycleGraph (2 * ℓ) ⊴ G`. -/
theorem exists_isIndContained_cycleGraph_two_mul_of_isLocallySparse.{u}
    {c : ℝ} (hc : 0 < c) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
        0 < t → G.IsLocallySparse c t →
        C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        cycleGraph (2 * ℓ) ⊴ G := by
  obtain ⟨C, hC, hmain⟩ := exists_hasInducedCycle_two_mul_of_isLocallySparse.{u} hc hℓ
  exact ⟨C, hC, fun {_} _ _ G _ {_} ht hsp he ↦
    (G.hasInducedCycle_iff_isIndContained (2 * ℓ)).mp (hmain G ht hsp he)⟩

/-- **Affirmative resolution of the Fox–Nenadov–Pham conjecture**: for every `c > 0` and integer
`ℓ ≥ 2`, there exists `C > 1` such that for every finite `(c, t)`-locally sparse host graph `Γ`
(`0 ≤ t`) on `n` vertices, the induced relative extremal number of `cycleGraph (2 * ℓ)` in `Γ` is
at most `C * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ)`. -/
theorem exists_inducedRelativeExtremalNumber_cycleGraph_two_mul_le.{u}
    {c : ℝ} (hc : 0 < c) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {V : Type u} [Fintype V] (Γ : SimpleGraph V) {t : ℝ},
        0 ≤ t → Γ.IsLocallySparse c t →
        (Γ.inducedRelativeExtremalNumber (cycleGraph (2 * ℓ)) : ℝ) ≤
          C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  obtain ⟨C, hC_gt1, hmain⟩ := exists_hasInducedCycle_two_mul_of_isLocallySparse.{u} hc hℓ
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt1
  refine ⟨C, hC_gt1, fun {V} _ Γ {t} ht0 hΓ ↦ ?_⟩
  let B : ℝ := C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ))
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg ht0 _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hle_floor : Γ.inducedRelativeExtremalNumber (cycleGraph (2 * ℓ)) ≤ ⌊B⌋₊ := by
    refine inducedRelativeExtremalNumber_le_iff.mpr fun G _ hle hno ↦ ?_
    rw [Nat.le_floor_iff hB_nn]
    cases isEmpty_or_nonempty V with
    | inl _ =>
      have he0 : #G.edgeFinset = 0 := card_eq_zero.mpr <|
        eq_empty_iff_forall_notMem.mpr (by rintro ⟨u, _⟩ _; exact isEmptyElim u)
      simpa [he0] using hB_nn
    | inr _ =>
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · have hbot : G = ⊥ := (hΓ.mono hle).eq_bot_of_le_one hc zero_le_one
        have he0 : #G.edgeFinset = 0 := card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr
          (by rintro ⟨u, v⟩ he; have hadj := G.mem_edgeFinset.mp he; simp [hbot] at hadj)
        simpa [he0] using hB_nn
      · by_contra! hgt
        exact hno ((G.hasInducedCycle_iff_isIndContained (2 * ℓ)).mp
          (hmain G ht_pos (hΓ.mono hle) hgt.le))
  exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hB_nn)

end MainTheorem

end Papers.arxiv_2411_12659
