module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A. Pavan,
   "Regularized Unconstrained Weakly Submodular Maximization", arXiv:2408.04620,
   https://arxiv.org/abs/2408.04620, DOI: https://doi.org/10.1145/3627673.3679651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04620.AlgorithmUP
public import Papers.arxiv_2408_04620.AlgorithmUPQuery
public import Papers.arxiv_2408_04620.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_04620.CaseAnalysis

/-!
# Theorems 1 and 2 for Monotone Submodular Functions (`γ = 1`)

This module proves that Algorithm 1 (`alg:up`, `main.tex:769-795`) satisfies the exact
approximation guarantees of Theorem 1 (`th:unconstrained`, `main.tex:825-830`) and Theorem 2
(`th:unconstrained-approx`, `main.tex:1172-1180`) unconditionally whenever `f` is monotone,
normalized, and submodular (`γ = 1`).

As shown in `Papers.arxiv_2408_04620.Counterexamples`, the literal intermediate Lemma 2
(`lem:marginal-gain`) fails even at `γ = 1` because of line-18 evictions, while Theorems 1 and 2
themselves fail for weakly submodular functions (`γ < 1`). For `γ = 1`, however, diminishing
returns (`isSubmodular_iff_diminishing_returns`) controls evicted elements via a repaired
marginal-gain recurrence (`up_marginal_gain_approx_submodular`) with contraction parameter
`1 - ε^2`, recovering both Theorem 1 and Theorem 2 without weakening their stated bounds.

## Main results

* `up_marginal_gain_approx_submodular`: repaired per-step marginal-gain recurrence for `γ = 1`
  and `δ`-approximate oracle `g`, accounting for line-18 evictions.
* `theorem_unconstrained_approx_submodular_sharp`: sharp `γ = 1` approximation guarantee with
  additive error `(2 * n + 6 - 2 * ε) * δ` for every valid `IsUPExecution`.
* `theorem_unconstrained_approx_submodular`: Theorem 2 (`th:unconstrained-approx`) at `γ = 1`
  with the paper's stated error term `2 * δ * (β + n + 1 + n * (1 - ε) * β')`.
* `theorem_unconstrained_submodular`: Theorem 1 (`th:unconstrained`) at `γ = 1` for every valid
  `IsUPExecution`.
* `theorem_unconstrained_submodular_query`, `theorem_unconstrained_approx_submodular_query`:
  end-to-end `FreeM (ValueQuery α ℝ)` versions combining `upQuery`, `lemma_time`, and Theorems 1–2.
* `theorem_unconstrained_submodular_witness`: non-degenerate joint-hypothesis witness using
  weighted directed vertex cover on `Fin 3`.
-/

public section

namespace Papers.arxiv_2408_04620

open Cslib
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query

/-! ## Private Helpers for Evicted Elements and Error Constants -/

private theorem evicted_marginalGain_bound {α : Type*} [DecidableEq α]
    {f g : Finset α → ℝ} {w : α → ℝ} {n : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    {S Su : Finset α} {u : α} {k : ℕ}
    (hSu_sub : Su ⊆ S) (hu_not_S : u ∉ S)
    (hk : upEvalLimit n 1 ε < (k : ℝ))
    (hdec : density g w Su u < (1 - ε) ^ k * (g {u} / w u)) :
    marginalGain f S u ≤
      (ε / ((n : ℝ) - ε)) * f S + ((2 * (n : ℝ) + ε) / ((n : ℝ) - ε)) * δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) - ε := by linarith
  have hwu : 0 < w u := hw u
  have hdecay : (1 - ε) ^ k < ε / (n : ℝ) := by
    simpa only [one_mul] using one_sub_pow_lt_of_gt_upEvalLimit hn zero_lt_one hε0 hε1 hk
  have hdim : marginalGain f S u ≤ marginalGain f Su u :=
    (isSubmodular_iff_diminishing_returns.mp hsub) u hSu_sub hu_not_S
  have hmg_approx : marginalGain f Su u ≤ marginalGain g Su u + 2 * δ :=
    happrox.marginalGain_le_add Su u
  have hmg_g_lt : marginalGain g Su u < (1 - ε) ^ k * g {u} := by
    have h1 := mul_lt_mul_of_pos_right hdec hwu
    have hL : density g w Su u * w u = marginalGain g Su u := density_mul_cost g Su hwu.ne'
    have hR : (1 - ε) ^ k * (g {u} / w u) * w u = (1 - ε) ^ k * g {u} := by
      rw [mul_assoc, div_mul_cancel₀ _ hwu.ne']
    rwa [hL, hR] at h1
  have hfS_nonneg : 0 ≤ f S := by
    have := hmono (Finset.empty_subset S)
    linarith
  by_cases hgu : g {u} ≤ 0
  · have hpow_nonneg : 0 ≤ (1 - ε) ^ k := pow_nonneg (by linarith) k
    have hmg_g_le : marginalGain g Su u ≤ 0 :=
      le_trans hmg_g_lt.le (mul_nonpos_of_nonneg_of_nonpos hpow_nonneg hgu)
    have h2_le : (2 : ℝ) ≤ (2 * (n : ℝ) + ε) / ((n : ℝ) - ε) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hcoeff : 0 ≤ (ε / ((n : ℝ) - ε)) * f S :=
      mul_nonneg (div_nonneg hε0.le hden_pos.le) hfS_nonneg
    nlinarith
  · push Not at hgu
    have hmg_g_bound : marginalGain g Su u < (ε / (n : ℝ)) * g {u} :=
      lt_trans hmg_g_lt (mul_lt_mul_of_pos_right hdecay hgu)
    have hgu_le : g {u} ≤ f {u} + δ := happrox.symm.le_add {u}
    have hmg_f_Su : marginalGain f Su u ≤ (ε / (n : ℝ)) * (f {u} + δ) + 2 * δ := by
      have h1 : (ε / (n : ℝ)) * g {u} ≤ (ε / (n : ℝ)) * (f {u} + δ) :=
        mul_le_mul_of_nonneg_left hgu_le (div_nonneg hε0.le hn_pos.le)
      linarith
    have hsing_le : f {u} - f Su ≤ marginalGain f Su u := by
      have hsub_u : {u} ⊆ insert u Su :=
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u _)
      have hmono_u : f {u} ≤ f (insert u Su) := hmono hsub_u
      rw [marginalGain_eq_sub]
      linarith
    have hSu_le_S : f Su ≤ f S := hmono hSu_sub
    have hfu_mul : ((n : ℝ) - ε) / (n : ℝ) * f {u} ≤
        f S + ((2 * (n : ℝ) + ε) / (n : ℝ)) * δ := by
      have hident1 : ((n : ℝ) - ε) / (n : ℝ) * f {u} = f {u} - (ε / (n : ℝ)) * f {u} := by
        field_simp [hn_pos.ne']
      have hident2 : ((2 * (n : ℝ) + ε) / (n : ℝ)) * δ = (ε / (n : ℝ)) * δ + 2 * δ := by
        field_simp [hn_pos.ne']
        ring
      rw [hident1, hident2]
      linarith
    have hfu_bound : f {u} ≤
        ((n : ℝ) / ((n : ℝ) - ε)) * f S + ((2 * (n : ℝ) + ε) / ((n : ℝ) - ε)) * δ := by
      have hpos : 0 < ((n : ℝ) - ε) / (n : ℝ) := div_pos hden_pos hn_pos
      have h1 := mul_le_mul_of_nonneg_left hfu_mul (inv_nonneg.mpr hpos.le)
      have hL : (((n : ℝ) - ε) / (n : ℝ))⁻¹ * (((n : ℝ) - ε) / (n : ℝ) * f {u}) = f {u} := by
        field_simp [hden_pos.ne', hn_pos.ne']
      have hR : (((n : ℝ) - ε) / (n : ℝ))⁻¹ * (f S + ((2 * (n : ℝ) + ε) / (n : ℝ)) * δ) =
          ((n : ℝ) / ((n : ℝ) - ε)) * f S + ((2 * (n : ℝ) + ε) / ((n : ℝ) - ε)) * δ := by
        field_simp [hden_pos.ne', hn_pos.ne']
      rwa [hL, hR] at h1
    have hfinal_Su : marginalGain f Su u ≤
        (ε / ((n : ℝ) - ε)) * f S + ((2 * (n : ℝ) + ε) / ((n : ℝ) - ε)) * δ := by
      have h1 := mul_le_mul_of_nonneg_left hfu_bound (div_nonneg hε0.le hn_pos.le)
      have hR : (ε / (n : ℝ)) *
          (((n : ℝ) / ((n : ℝ) - ε)) * f S + ((2 * (n : ℝ) + ε) / ((n : ℝ) - ε)) * δ) +
          (ε / (n : ℝ)) * δ + 2 * δ =
          (ε / ((n : ℝ) - ε)) * f S + ((2 * (n : ℝ) + ε) / ((n : ℝ) - ε)) * δ := by
        field_simp [hden_pos.ne', hn_pos.ne']
        ring
      linarith
    exact hdim.trans hfinal_Su

private theorem evicted_empty_bound {α : Type*} [DecidableEq α]
    {f g : Finset α → ℝ} {w : α → ℝ} {n : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    {u : α} {k : ℕ}
    (hk : upEvalLimit n 1 ε < (k : ℝ))
    (hdec : density g w ∅ u < (1 - ε) ^ k * (g {u} / w u)) :
    (1 - ε) * f {u} ≤ 2 * δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) - ε := by linarith
  have hwu : 0 < w u := hw u
  have hdecay : (1 - ε) ^ k < ε / (n : ℝ) := by
    simpa only [one_mul] using one_sub_pow_lt_of_gt_upEvalLimit hn zero_lt_one hε0 hε1 hk
  by_cases hgu : g {u} ≤ 0
  · have hfu : f {u} ≤ δ := by linarith [happrox.le_add {u}]
    nlinarith
  · push Not at hgu
    have hmg_g_lt : marginalGain g ∅ u < (ε / (n : ℝ)) * g {u} := by
      have h1 := mul_lt_mul_of_pos_right hdec hwu
      have hL : density g w ∅ u * w u = marginalGain g ∅ u := density_mul_cost g ∅ hwu.ne'
      have hR : (1 - ε) ^ k * (g {u} / w u) * w u = (1 - ε) ^ k * g {u} := by
        rw [mul_assoc, div_mul_cancel₀ _ hwu.ne']
      rw [hL, hR] at h1
      exact lt_trans h1 (mul_lt_mul_of_pos_right hdecay hgu)
    have hmg_eq : marginalGain g ∅ u = g {u} - g ∅ := by
      rw [marginalGain_eq_sub]; rfl
    have hg0 : g ∅ ≤ δ := by linarith [happrox.symm.le_add ∅, hf0]
    have hgu_mul : ((n : ℝ) - ε) / (n : ℝ) * g {u} ≤ δ := by
      have hident : ((n : ℝ) - ε) / (n : ℝ) * g {u} = g {u} - (ε / (n : ℝ)) * g {u} := by
        field_simp [hn_pos.ne']
      rw [hident]
      linarith
    have hgu_bound : g {u} ≤ ((n : ℝ) / ((n : ℝ) - ε)) * δ := by
      have hpos : 0 < ((n : ℝ) - ε) / (n : ℝ) := div_pos hden_pos hn_pos
      have h1 := mul_le_mul_of_nonneg_left hgu_mul (inv_nonneg.mpr hpos.le)
      have hL : (((n : ℝ) - ε) / (n : ℝ))⁻¹ * (((n : ℝ) - ε) / (n : ℝ) * g {u}) = g {u} := by
        field_simp [hden_pos.ne', hn_pos.ne']
      have hR : (((n : ℝ) - ε) / (n : ℝ))⁻¹ * δ = ((n : ℝ) / ((n : ℝ) - ε)) * δ := by
        field_simp [hden_pos.ne', hn_pos.ne']
      rwa [hL, hR] at h1
    have hratio_le : (1 - ε) * ((n : ℝ) / ((n : ℝ) - ε)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hden_pos]
      nlinarith
    have hfu : f {u} ≤ ((n : ℝ) / ((n : ℝ) - ε) + 1) * δ := by
      linarith [happrox.le_add {u}]
    have hmul := mul_le_mul_of_nonneg_left hfu (show 0 ≤ 1 - ε by linarith)
    nlinarith

private theorem delta_coeff_margin {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) * (2 * (n : ℝ) + 1 + 4 * ε) + 2 ≤ 2 * (n : ℝ) + 6 - 2 * ε := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-! ## Repaired Marginal-Gain Recurrence for `γ = 1` -/

/-- Repaired per-step marginal-gain recurrence for Algorithm 1 (`alg:up`) on a monotone normalized
submodular function `f` (`γ = 1`) with `δ`-approximate oracle `g`. Unlike the paper's literal
Lemma 2 (`lem:marginal-gain`), this accounts for elements evicted at line 18 via a contraction
factor `1 - ε^2` and shifted target `F₀ = (f OPT - (2 * V.card + 1 + 4 * ε) * δ) / (1 + ε)`. -/
theorem up_marginal_gain_approx_submodular {α : Type*} [DecidableEq α]
    {f g : Finset α → ℝ} {w : α → ℝ} {V OPT : Finset α} {ε δ : ℝ}
    {st : UPState α}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    (hOPT_sub : OPT ⊆ V) (hOPT_ne : OPT.Nonempty)
    (hreach : UPReachable g w V 1 ε st)
    {i : ℕ} (hi : i < st.accepted.length) :
    let r := st.accepted[i]
    let F₀ := (f OPT - (2 * (V.card : ℝ) + 1 + 4 * ε) * δ) / (1 + ε)
    (1 - ε ^ 2) * (w r.elem / modularCost w OPT) *
        (F₀ - g (upPrefixSet st.accepted i)) ≤
      g (upPrefixSet st.accepted (i + 1)) - g (upPrefixSet st.accepted i) := by
  classical
  dsimp only
  have hinv := upReachable_invariant hε1 hreach
  set r := st.accepted[i]
  set Si := upPrefixSet st.accepted i
  set Si1 := upPrefixSet st.accepted (i + 1)
  obtain ⟨hv_V, hprev_eq, hnext_eq, hv_not_prev, hpass⟩ := hinv.prefix_valid i hi
  have hSi_eq : r.prevSet = Si := hprev_eq
  have hSi1_eq : Si1 = insert r.elem Si := by
    simp only [Si1, r, hnext_eq, hSi_eq]
  have hn_pos_nat : 0 < V.card := Finset.card_pos.mpr (hOPT_ne.mono hOPT_sub)
  have hn_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn_pos_nat
  have hden_pos : 0 < (V.card : ℝ) - ε := by linarith
  have hcOpt_pos : 0 < modularCost w OPT := modularCost_pos_of_nonempty hw hOPT_ne
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hdens_ge1 : 1 ≤ density g w Si r.elem := by
    rw [← hSi_eq]
    exact le_trans (le_max_left _ _) hpass
  have hdens_ge_tau : (1 - ε) * r.tau ≤ density g w Si r.elem := by
    rw [← hSi_eq]
    exact le_trans (le_max_right _ _) hpass
  have hmax_le : max 1 r.tau ≤ density g w Si r.elem / (1 - ε) := by
    rw [max_le_iff, le_div_iff₀ h1mε_pos, le_div_iff₀ h1mε_pos]
    exact ⟨by nlinarith, by linarith⟩
  have hdens_div_nonneg : 0 ≤ density g w Si r.elem / (1 - ε) :=
    div_nonneg (by linarith) h1mε_pos.le
  let U₁ := (OPT \ Si).filter fun u =>
    marginalGain f Si u ≤ w u * (density g w Si r.elem / (1 - ε)) + 2 * δ
  let U₂ := (OPT \ Si) \ U₁
  have hU₁_sub : U₁ ⊆ OPT \ Si := Finset.filter_subset _ _
  have hU_union : U₁ ∪ U₂ = OPT \ Si := Finset.union_sdiff_of_subset hU₁_sub
  have hU_disj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
  have hU_cards : U₁.card + U₂.card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hU_disj, hU_union]
    exact Finset.card_le_card (Finset.sdiff_subset.trans hOPT_sub)
  have hU₂_spec : ∀ u ∈ U₂,
      u ≠ r.elem ∧
        marginalGain f Si u ≤
          (ε / ((V.card : ℝ) - ε)) * f Si +
            ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) * δ := by
    intro u hu
    have hu_sdiff : u ∈ OPT \ Si := (Finset.mem_sdiff.mp hu).1
    have hu_not_U₁ : u ∉ U₁ := (Finset.mem_sdiff.mp hu).2
    have hu_OPT : u ∈ OPT := (Finset.mem_sdiff.mp hu_sdiff).1
    have hu_not_Si : u ∉ Si := (Finset.mem_sdiff.mp hu_sdiff).2
    have hu_V : u ∈ V := hOPT_sub hu_OPT
    have hnot_low : ¬(marginalGain f Si u ≤
        w u * (density g w Si r.elem / (1 - ε)) + 2 * δ) := by
      intro hle
      exact hu_not_U₁ (Finset.mem_filter.mpr ⟨hu_sdiff, hle⟩)
    rcases hinv.step_domination i hi u hu_V (hSi_eq ▸ hu_not_Si) with
      h1 | ⟨Su, hSu_sub, hSu_dens⟩ | ⟨hne, Su, k, hSu_sub, hk, hdec⟩
    · exfalso
      apply hnot_low
      have hdim : marginalGain f Si u ≤ marginalGain f ∅ u :=
        (isSubmodular_iff_diminishing_returns.mp hsub) u (Finset.empty_subset Si) hu_not_Si
      have hmg0 : marginalGain f ∅ u = f {u} := by
        rw [marginalGain_eq_sub, hf0, sub_zero]; rfl
      have hgu : g {u} ≤ w u * (density g w Si r.elem / (1 - ε)) := by
        have hle := le_trans h1 hmax_le
        have hmul := mul_le_mul_of_nonneg_right hle (hw u).le
        rw [div_mul_cancel₀ _ (hw u).ne'] at hmul
        linarith
      linarith [happrox.le_add {u}]
    · exfalso
      apply hnot_low
      have hSu_Si : Su ⊆ Si := hSi_eq ▸ hSu_sub
      have hdim : marginalGain f Si u ≤ marginalGain f Su u :=
        (isSubmodular_iff_diminishing_returns.mp hsub) u hSu_Si hu_not_Si
      have hmg_g : marginalGain g Su u ≤ w u * (density g w Si r.elem / (1 - ε)) := by
        have hle := le_trans hSu_dens hmax_le
        have hmul := mul_le_mul_of_nonneg_right hle (hw u).le
        have hL : density g w Su u * w u = marginalGain g Su u :=
          div_mul_cancel₀ _ (hw u).ne'
        linarith
      linarith [happrox.marginalGain_le_add Su u]
    · exact ⟨hne, evicted_marginalGain_bound hn_pos_nat hε0 hε1 hδ hf0 hmono hsub happrox hw
        (hSi_eq ▸ hSu_sub) hu_not_Si hk hdec⟩
  have hU₂_sub_erase : U₂ ⊆ V.erase r.elem := fun u hu =>
    Finset.mem_erase.mpr
      ⟨(hU₂_spec u hu).1, hOPT_sub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1⟩
  have hU₂_card : U₂.card ≤ V.card - 1 := by
    have := Finset.card_le_card hU₂_sub_erase
    rwa [Finset.card_erase_of_mem hv_V] at this
  have hU₂_card_real : (U₂.card : ℝ) ≤ (V.card : ℝ) - ε := by
    have h1 : (U₂.card : ℝ) ≤ (V.card : ℝ) - 1 := by
      have : U₂.card + 1 ≤ V.card := by omega
      have : (U₂.card : ℝ) + 1 ≤ (V.card : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hsum_U₁ : ∑ u ∈ U₁, marginalGain f Si u ≤
      modularCost w OPT * (density g w Si r.elem / (1 - ε)) + 2 * (U₁.card : ℝ) * δ := by
    calc
      ∑ u ∈ U₁, marginalGain f Si u
          ≤ ∑ u ∈ U₁, (w u * (density g w Si r.elem / (1 - ε)) + 2 * δ) :=
            Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
      _ = (∑ u ∈ U₁, w u) * (density g w Si r.elem / (1 - ε)) + (U₁.card : ℝ) * (2 * δ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ modularCost w OPT * (density g w Si r.elem / (1 - ε)) + 2 * (U₁.card : ℝ) * δ := by
            have hcost_le : ∑ u ∈ U₁, w u ≤ modularCost w OPT :=
              Finset.sum_le_sum_of_subset_of_nonneg (hU₁_sub.trans Finset.sdiff_subset)
                fun x _ _ => (hw x).le
            have hmul := mul_le_mul_of_nonneg_right hcost_le hdens_div_nonneg
            linarith
  have hfSi_nonneg : 0 ≤ f Si := by
    have := hmono (Finset.empty_subset Si)
    linarith
  have hsum_U₂ : ∑ u ∈ U₂, marginalGain f Si u ≤
      ε * f Si + (2 * (U₂.card : ℝ) + 3 * ε) * δ := by
    calc
      ∑ u ∈ U₂, marginalGain f Si u
          ≤ ∑ _u ∈ U₂,
              ((ε / ((V.card : ℝ) - ε)) * f Si +
                ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) * δ) :=
            Finset.sum_le_sum fun u hu => (hU₂_spec u hu).2
      _ = (U₂.card : ℝ) * (ε / ((V.card : ℝ) - ε)) * f Si +
            (U₂.card : ℝ) * ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) * δ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ε * f Si + (2 * (U₂.card : ℝ) + 3 * ε) * δ := by
            have h1 : (U₂.card : ℝ) * (ε / ((V.card : ℝ) - ε)) ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ hden_pos]
              nlinarith
            have h1f : (U₂.card : ℝ) * (ε / ((V.card : ℝ) - ε)) * f Si ≤ ε * f Si :=
              mul_le_mul_of_nonneg_right h1 hfSi_nonneg
            have h2 : (U₂.card : ℝ) * ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) ≤
                2 * (U₂.card : ℝ) + 3 * ε := by
              have hdecomp : (2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε) =
                  2 + 3 * ε / ((V.card : ℝ) - ε) := by
                field_simp [hden_pos.ne']
                ring
              rw [hdecomp, mul_add]
              have h3 : (U₂.card : ℝ) * (3 * ε / ((V.card : ℝ) - ε)) ≤ 3 * ε := by
                rw [mul_div_assoc', div_le_iff₀ hden_pos]
                nlinarith
              linarith
            have h2δ := mul_le_mul_of_nonneg_right h2 hδ
            linarith
  have hsub_sum : f OPT - f Si ≤ ∑ u ∈ OPT \ Si, marginalGain f Si u := by
    have hws1 := hsub.isWeaklySubmodular_one.sub_le_sum_marginalGain_of_monotone
      zero_le_one hmono Si OPT
    simpa only [one_mul] using hws1
  have hsplit : ∑ u ∈ OPT \ Si, marginalGain f Si u =
      (∑ u ∈ U₁, marginalGain f Si u) + ∑ u ∈ U₂, marginalGain f Si u := by
    rw [← hU_union, Finset.sum_union hU_disj]
  have hcards_real : (U₁.card : ℝ) + (U₂.card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast hU_cards
  have hf_bound : f OPT - (1 + ε) * f Si - (2 * (V.card : ℝ) + 3 * ε) * δ ≤
      modularCost w OPT * (density g w Si r.elem / (1 - ε)) := by
    have hδ_sum : 2 * (U₁.card : ℝ) * δ + (2 * (U₂.card : ℝ) + 3 * ε) * δ ≤
        (2 * (V.card : ℝ) + 3 * ε) * δ := by
      have h1 : 2 * (U₁.card : ℝ) + (2 * (U₂.card : ℝ) + 3 * ε) ≤ 2 * (V.card : ℝ) + 3 * ε := by
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hδ
      linarith
    linarith
  have hfSi_le_g : f Si ≤ g Si + δ := happrox.le_add Si
  have hg_bound : f OPT - (2 * (V.card : ℝ) + 1 + 4 * ε) * δ - (1 + ε) * g Si ≤
      modularCost w OPT * (density g w Si r.elem / (1 - ε)) := by
    have h1 : (1 + ε) * f Si ≤ (1 + ε) * (g Si + δ) :=
      mul_le_mul_of_nonneg_left hfSi_le_g h1pε_pos.le
    linarith
  have hmg_g_eq : g Si1 - g Si = density g w Si r.elem * w r.elem := by
    rw [hSi1_eq, density_mul_cost g Si (hw r.elem).ne', marginalGain_eq_sub]
  rw [hmg_g_eq]
  have hmul := mul_le_mul_of_nonneg_right hg_bound
    (show 0 ≤ (1 - ε) * (w r.elem / modularCost w OPT) from
      mul_nonneg h1mε_pos.le (div_nonneg (hw r.elem).le hcOpt_pos.le))
  have hL_eq : (f OPT - (2 * (V.card : ℝ) + 1 + 4 * ε) * δ - (1 + ε) * g Si) *
      ((1 - ε) * (w r.elem / modularCost w OPT)) =
      (1 - ε ^ 2) * (w r.elem / modularCost w OPT) *
        ((f OPT - (2 * (V.card : ℝ) + 1 + 4 * ε) * δ) / (1 + ε) - g Si) := by
    field_simp [h1pε_pos.ne', hcOpt_pos.ne']
    ring
  have hR_eq : modularCost w OPT * (density g w Si r.elem / (1 - ε)) *
      ((1 - ε) * (w r.elem / modularCost w OPT)) = density g w Si r.elem * w r.elem := by
    field_simp [h1mε_pos.ne', hcOpt_pos.ne']
  rwa [hL_eq, hR_eq] at hmul

/-- Exact (`δ = 0`) specialization of `up_marginal_gain_approx_submodular`. -/
theorem up_marginal_gain_submodular {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {V OPT : Finset α} {ε : ℝ}
    {st : UPState α}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (hw : ∀ x, 0 < w x)
    (hOPT_sub : OPT ⊆ V) (hOPT_ne : OPT.Nonempty)
    (hreach : UPReachable f w V 1 ε st)
    {i : ℕ} (hi : i < st.accepted.length) :
    let r := st.accepted[i]
    (1 - ε ^ 2) * (w r.elem / modularCost w OPT) *
        (f OPT / (1 + ε) - f (upPrefixSet st.accepted i)) ≤
      f (upPrefixSet st.accepted (i + 1)) - f (upPrefixSet st.accepted i) := by
  simpa only [mul_zero, sub_zero] using
    up_marginal_gain_approx_submodular hε0 hε1 le_rfl hf0 hmono hsub
      (isDeltaApprox_self f le_rfl) hw hOPT_sub hOPT_ne hreach hi

/-! ## Private Case-1 and Case-2 Helpers for `γ = 1` -/

private theorem up_approx_submodular_case1_nonempty {α : Type*} [DecidableEq α]
    {f g : Finset α → ℝ} {w : α → ℝ} {V OPT : Finset α} {ε δ : ℝ}
    {st : UPState α} {out : Finset α}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    (hOPT_sub : OPT ⊆ V) (hOPT_ne : OPT.Nonempty) (hopt : IsOptimalSet f w OPT)
    (hexec : IsUPExecution g w V 1 ε st out)
    (hinv : UPInvariant g w V 1 ε st)
    (hterm_mem : ∀ u ∈ OPT \ st.curSet,
      st.key u ≤ 1 ∨
        (∃ Su ⊆ st.curSet, ∃ k : ℕ, upEvalLimit V.card 1 ε < (k : ℝ) ∧
          density g w Su u < (1 - ε) ^ k * (g {u} / w u)))
    (hlow_mg : ∀ u ∈ OPT \ st.curSet, st.key u ≤ 1 → marginalGain f st.curSet u ≤ w u + 2 * δ)
    (hSℓ_ne : st.curSet.Nonempty)
    (hcase1 : modularCost w st.curSet < logRegTerm f w OPT / (1 - ε ^ 2)) :
    (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (1 - ε) -
        (2 * (V.card : ℝ) + 6 - 2 * ε) * δ ≤
      profit f w out := by
  classical
  set Sℓ := st.curSet
  have hn_pos_nat : 0 < V.card := Finset.card_pos.mpr (hOPT_ne.mono hOPT_sub)
  have hn_ge1 : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn_pos_nat
  have hden_pos : 0 < (V.card : ℝ) - ε := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hA_nonneg : 0 ≤ logRegTerm f w OPT := logRegTerm_nonneg hf0 hw hopt
  have hA_div_le : logRegTerm f w OPT / (1 - ε ^ 2) ≤ logRegTerm f w OPT / (1 - ε) := by
    have hle : 1 - ε ≤ 1 - ε ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hA_nonneg h1mε_pos hle
  have hSℓ_sub_V : Sℓ ⊆ V := by
    rw [← hinv.cover]
    exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hSℓ_card_pos : 1 ≤ Sℓ.card := Finset.card_pos.mpr hSℓ_ne
  let U₁ := (OPT \ Sℓ).filter fun u => marginalGain f Sℓ u ≤ w u + 2 * δ
  let U₂ := (OPT \ Sℓ) \ U₁
  have hU₁_sub : U₁ ⊆ OPT \ Sℓ := Finset.filter_subset _ _
  have hU_union : U₁ ∪ U₂ = OPT \ Sℓ := Finset.union_sdiff_of_subset hU₁_sub
  have hU_disj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
  have hsdiff_card : (OPT \ Sℓ).card ≤ V.card - 1 := by
    have hsub_diff : OPT \ Sℓ ⊆ V \ Sℓ := Finset.sdiff_subset_sdiff hOPT_sub le_rfl
    have hle := Finset.card_le_card hsub_diff
    rw [Finset.card_sdiff_of_subset hSℓ_sub_V] at hle
    omega
  have hU_cards : U₁.card + U₂.card ≤ V.card - 1 := by
    rw [← Finset.card_union_of_disjoint hU_disj, hU_union]
    exact hsdiff_card
  have hU₂_card_real : (U₂.card : ℝ) ≤ (V.card : ℝ) - ε := by
    have h1 : U₂.card + 1 ≤ V.card := by omega
    have h2 : (U₂.card : ℝ) + 1 ≤ (V.card : ℝ) := by exact_mod_cast h1
    linarith
  have hU₂_bound : ∀ u ∈ U₂,
      marginalGain f Sℓ u ≤
        (ε / ((V.card : ℝ) - ε)) * f Sℓ +
          ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) * δ := by
    intro u hu
    have hu_sdiff : u ∈ OPT \ Sℓ := (Finset.mem_sdiff.mp hu).1
    have hu_not_U₁ : u ∉ U₁ := (Finset.mem_sdiff.mp hu).2
    have hu_not_Sℓ : u ∉ Sℓ := (Finset.mem_sdiff.mp hu_sdiff).2
    rcases hterm_mem u hu_sdiff with hkey | ⟨Su, hSu_sub, k, hk, hdec⟩
    · exact absurd (Finset.mem_filter.mpr ⟨hu_sdiff, hlow_mg u hu_sdiff hkey⟩) hu_not_U₁
    · exact evicted_marginalGain_bound hn_pos_nat hε0 hε1 hδ hf0 hmono hsub happrox hw
        hSu_sub hu_not_Sℓ hk hdec
  have hfSℓ_nonneg : 0 ≤ f Sℓ := by
    have := hmono (Finset.empty_subset Sℓ)
    linarith
  have hsum_U₁ : ∑ u ∈ U₁, marginalGain f Sℓ u ≤ modularCost w OPT + 2 * (U₁.card : ℝ) * δ := by
    calc
      ∑ u ∈ U₁, marginalGain f Sℓ u
          ≤ ∑ u ∈ U₁, (w u + 2 * δ) := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
      _ = (∑ u ∈ U₁, w u) + 2 * (U₁.card : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ modularCost w OPT + 2 * (U₁.card : ℝ) * δ := by
            have hcost_le : ∑ u ∈ U₁, w u ≤ modularCost w OPT :=
              Finset.sum_le_sum_of_subset_of_nonneg (hU₁_sub.trans Finset.sdiff_subset)
                fun x _ _ => (hw x).le
            linarith
  have hsum_U₂ : ∑ u ∈ U₂, marginalGain f Sℓ u ≤
      ε * f Sℓ + (2 * (U₂.card : ℝ) + 3 * ε) * δ := by
    calc
      ∑ u ∈ U₂, marginalGain f Sℓ u
          ≤ ∑ _u ∈ U₂,
              ((ε / ((V.card : ℝ) - ε)) * f Sℓ +
                ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) * δ) :=
            Finset.sum_le_sum hU₂_bound
      _ = (U₂.card : ℝ) * (ε / ((V.card : ℝ) - ε)) * f Sℓ +
            (U₂.card : ℝ) * ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) * δ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ε * f Sℓ + (2 * (U₂.card : ℝ) + 3 * ε) * δ := by
            have h1 : (U₂.card : ℝ) * (ε / ((V.card : ℝ) - ε)) ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ hden_pos]
              nlinarith
            have h1f := mul_le_mul_of_nonneg_right h1 hfSℓ_nonneg
            have h2 : (U₂.card : ℝ) * ((2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε)) ≤
                2 * (U₂.card : ℝ) + 3 * ε := by
              have hdecomp : (2 * (V.card : ℝ) + ε) / ((V.card : ℝ) - ε) =
                  2 + 3 * ε / ((V.card : ℝ) - ε) := by
                field_simp [hden_pos.ne']
                ring
              rw [hdecomp, mul_add]
              have h3 : (U₂.card : ℝ) * (3 * ε / ((V.card : ℝ) - ε)) ≤ 3 * ε := by
                rw [mul_div_assoc', div_le_iff₀ hden_pos]
                nlinarith
              linarith
            have h2δ := mul_le_mul_of_nonneg_right h2 hδ
            linarith
  have hsub_sum : f OPT - f Sℓ ≤ ∑ u ∈ OPT \ Sℓ, marginalGain f Sℓ u := by
    have hws1 := hsub.isWeaklySubmodular_one.sub_le_sum_marginalGain_of_monotone
      zero_le_one hmono Sℓ OPT
    simpa only [one_mul] using hws1
  have hsplit : ∑ u ∈ OPT \ Sℓ, marginalGain f Sℓ u =
      (∑ u ∈ U₁, marginalGain f Sℓ u) + ∑ u ∈ U₂, marginalGain f Sℓ u := by
    rw [← hU_union, Finset.sum_union hU_disj]
  have hcards_real : (U₁.card : ℝ) + (U₂.card : ℝ) ≤ (V.card : ℝ) - 1 := by
    have h1 : U₁.card + U₂.card + 1 ≤ V.card := by omega
    have h2 : (U₁.card : ℝ) + (U₂.card : ℝ) + 1 ≤ (V.card : ℝ) := by exact_mod_cast h1
    linarith
  have hδ_sum : 2 * (U₁.card : ℝ) * δ + (2 * (U₂.card : ℝ) + 3 * ε) * δ ≤
      (2 * (V.card : ℝ) - 2 + 3 * ε) * δ := by
    have h1 : 2 * (U₁.card : ℝ) + (2 * (U₂.card : ℝ) + 3 * ε) ≤
        2 * (V.card : ℝ) - 2 + 3 * ε := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hδ
    linarith
  have hfSℓ_mul : f OPT - modularCost w OPT - (2 * (V.card : ℝ) - 2 + 3 * ε) * δ ≤
      (1 + ε) * f Sℓ := by linarith
  have hfSℓ_ge : (1 - ε) * f OPT - modularCost w OPT - (2 * (V.card : ℝ) - 2 + 3 * ε) * δ ≤
      f Sℓ := by
    have h1mε2_le : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    have h1 : (1 - ε) * ((1 + ε) * f Sℓ) ≤ f Sℓ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hfSℓ_nonneg h1mε2_le
    have h2 := mul_le_mul_of_nonneg_left hfSℓ_mul h1mε_pos.le
    have hcOpt_nonneg : 0 ≤ modularCost w OPT := modularCost_nonneg (fun x => (hw x).le) OPT
    have h3 : (1 - ε) * modularCost w OPT ≤ modularCost w OPT :=
      mul_le_of_le_one_left hcOpt_nonneg (by linarith)
    have hpos_c : 0 ≤ (2 * (V.card : ℝ) - 2 + 3 * ε) * δ :=
      mul_nonneg (by linarith) hδ
    have h4 : (1 - ε) * ((2 * (V.card : ℝ) - 2 + 3 * ε) * δ) ≤
        (2 * (V.card : ℝ) - 2 + 3 * ε) * δ :=
      mul_le_of_le_one_left hpos_c (by linarith)
    linarith
  have hprof_Sℓ : profit f w Sℓ - 2 * δ ≤ profit f w out := by
    have h1 := hexec.output_max st.accepted.length le_rfl
    rw [← hinv.curSet_eq] at h1
    have h2 := happrox.sub_le out
    have h3 := happrox.le_add Sℓ
    rw [profit_eq_sub, profit_eq_sub] at h1
    rw [profit_eq_sub, profit_eq_sub]
    linarith
  have hδ_slack : (2 * (V.card : ℝ) - 2 + 3 * ε) * δ + 2 * δ ≤
      (2 * (V.card : ℝ) + 6 - 2 * ε) * δ := by
    have h1 : (2 * (V.card : ℝ) - 2 + 3 * ε) + 2 ≤ 2 * (V.card : ℝ) + 6 - 2 * ε := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hδ
    linarith
  rw [profit_eq_sub, profit_eq_sub] at hprof_Sℓ
  rw [profit_eq_sub]
  linarith

private theorem up_approx_submodular_case2 {α : Type*} [DecidableEq α]
    {f g : Finset α → ℝ} {w : α → ℝ} {V OPT : Finset α} {ε δ : ℝ}
    {st : UPState α} {out : Finset α}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    (hOPT_sub : OPT ⊆ V) (hOPT_ne : OPT.Nonempty) (hopt : IsOptimalSet f w OPT)
    (hexec : IsUPExecution g w V 1 ε st out)
    (hinv : UPInvariant g w V 1 ε st)
    (hF0 : 0 < (f OPT - (2 * (V.card : ℝ) + 1 + 4 * ε) * δ) / (1 + ε))
    (hcase2 : logRegTerm f w OPT / (1 - ε ^ 2) ≤ modularCost w st.curSet) :
    (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (1 - ε) -
        (2 * (V.card : ℝ) + 6 - 2 * ε) * δ ≤
      profit f w out := by
  set ℓ := st.accepted.length
  set F₀ := (f OPT - (2 * (V.card : ℝ) + 1 + 4 * ε) * δ) / (1 + ε)
  have hn_pos_nat : 0 < V.card := Finset.card_pos.mpr (hOPT_ne.mono hOPT_sub)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hα0 : 0 < 1 - ε ^ 2 := by nlinarith
  have hα1 : 1 - ε ^ 2 ≤ 1 := by nlinarith
  have hcOpt_pos : 0 < modularCost w OPT := modularCost_pos_of_nonempty hw hOPT_ne
  have hfOpt_ge : modularCost w OPT ≤ f OPT := hopt.cost_le_val hf0
  have hfOpt_pos : 0 < f OPT := lt_of_lt_of_le hcOpt_pos hfOpt_ge
  have hA_nonneg : 0 ≤ logRegTerm f w OPT := logRegTerm_nonneg hf0 hw hopt
  have hA_div_le : logRegTerm f w OPT / (1 - ε ^ 2) ≤ logRegTerm f w OPT / (1 - ε) := by
    have hle : 1 - ε ≤ 1 - ε ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hA_nonneg h1mε_pos hle
  let val : ℕ → ℝ := fun k => g (upPrefixSet st.accepted k)
  let cumCost : ℕ → ℝ := fun k => modularCost w (upPrefixSet st.accepted k)
  let stepCost : ℕ → ℝ := fun s =>
    if h : s < ℓ then w (st.accepted[s]'h).elem else 0
  have hval_ge : ∀ k ≤ ℓ, -δ ≤ val k := by
    intro k _
    have hfk : 0 ≤ f (upPrefixSet st.accepted k) := by
      have := hmono (Finset.empty_subset (upPrefixSet st.accepted k))
      linarith
    linarith [happrox.le_add (upPrefixSet st.accepted k)]
  have hcum0 : cumCost 0 = 0 := by simp [cumCost, upPrefixSet_zero]
  have hcum_succ : ∀ s < ℓ, cumCost (s + 1) = cumCost s + stepCost s := by
    intro s hs
    obtain ⟨_, hprev_eq, hnext_eq, hnotmem, _⟩ := hinv.prefix_valid s hs
    have hset : upPrefixSet st.accepted (s + 1) =
        insert (st.accepted[s]'hs).elem (upPrefixSet st.accepted s) := by
      rw [hnext_eq, hprev_eq]
    simp only [cumCost, stepCost, hs, ↓reduceDIte, hset]
    exact modularCost_insert w (hprev_eq ▸ hnotmem)
  have hstep_nonneg : ∀ s < ℓ, 0 ≤ stepCost s := by
    intro s hs
    simp only [stepCost, hs, ↓reduceDIte]
    exact (hw _).le
  have hmg : ∀ s < ℓ,
      (1 - ε ^ 2) * (stepCost s / modularCost w OPT) * (F₀ - val s) ≤ val (s + 1) - val s := by
    intro s hs
    simp only [val, stepCost, hs, ↓reduceDIte]
    exact up_marginal_gain_approx_submodular hε0 hε1 hδ hf0 hmono hsub happrox hw
      hOPT_sub hOPT_ne hexec.reachable hs
  have hcase2' : modularCost w OPT * Real.log (f OPT / modularCost w OPT) / (1 - ε ^ 2) ≤
      cumCost ℓ := by
    simpa only [cumCost, ℓ, ← hinv.curSet_eq, logRegTerm_eq_mul_log] using hcase2
  obtain ⟨j, hj, hbound⟩ := case2_approx_bound hα0 hα1 hcOpt_pos hfOpt_ge hF0.le
    (by linarith : -δ ≤ 0) hval_ge hcum0 hcum_succ hstep_nonneg hmg hcase2'
  have hprof_j : val j - cumCost j - δ ≤ profit f w out := by
    have h1 := hexec.output_max j hj
    have h2 := happrox.sub_le out
    rw [profit_eq_sub, profit_eq_sub] at h1
    rw [profit_eq_sub]
    linarith
  have hprod_eq : (1 - ε ^ 2) * (1 - modularCost w OPT / f OPT) * F₀ =
      (1 - ε) * (f OPT - modularCost w OPT) -
        (1 - ε) * (1 - modularCost w OPT / f OPT) * ((2 * (V.card : ℝ) + 1 + 4 * ε) * δ) := by
    simp only [F₀]
    field_simp [h1pε_pos.ne', hfOpt_pos.ne']
    ring
  have h1mcf_le : 1 - modularCost w OPT / f OPT ≤ 1 := by
    have : 0 ≤ modularCost w OPT / f OPT := div_nonneg hcOpt_pos.le hfOpt_pos.le
    linarith
  have hδ_term_nonneg : 0 ≤ (1 - ε) * ((2 * (V.card : ℝ) + 1 + 4 * ε) * δ) := by
    positivity
  have hδ_drop : (1 - ε) * (1 - modularCost w OPT / f OPT) *
      ((2 * (V.card : ℝ) + 1 + 4 * ε) * δ) ≤
      (1 - ε) * (2 * (V.card : ℝ) + 1 + 4 * ε) * δ := by
    have h1 : (1 - modularCost w OPT / f OPT) *
        ((1 - ε) * ((2 * (V.card : ℝ) + 1 + 4 * ε) * δ)) ≤
        1 * ((1 - ε) * ((2 * (V.card : ℝ) + 1 + 4 * ε) * δ)) :=
      mul_le_mul_of_nonneg_right h1mcf_le hδ_term_nonneg
    linarith
  have hmarg : ((1 - ε) * (2 * (V.card : ℝ) + 1 + 4 * ε) + 2) * δ ≤
      (2 * (V.card : ℝ) + 6 - 2 * ε) * δ :=
    mul_le_mul_of_nonneg_right (delta_coeff_margin hn_pos_nat hε0 hε1) hδ
  have hcOpt_le : (1 - ε) * modularCost w OPT ≤ modularCost w OPT :=
    mul_le_of_le_one_left hcOpt_pos.le (by linarith)
  have hA_eq : modularCost w OPT * Real.log (f OPT / modularCost w OPT) = logRegTerm f w OPT := rfl
  rw [hprod_eq, hA_eq] at hbound
  linarith

/-! ## Sharp Core Approximation Theorem for `γ = 1` and `δ ≥ 0` -/

/-- Sharp `γ = 1` approximation guarantee for Algorithm 1 (`alg:up`) with a `δ`-approximate oracle
`g`, holding for every valid execution `IsUPExecution` on any ground set `V`. When `OPT = ∅`,
the additive error is `2 * δ`; when `OPT` is nonempty, the additive error is at most
`(2 * V.card + 6 - 2 * ε) * δ`. -/
theorem theorem_unconstrained_approx_submodular_sharp {α : Type*} [DecidableEq α]
    {f g : Finset α → ℝ} {w : α → ℝ} {V OPT : Finset α} {ε δ : ℝ}
    {st : UPState α} {out : Finset α}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    (hOPT_sub : OPT ⊆ V) (hopt : IsOptimalSet f w OPT)
    (hexec : IsUPExecution g w V 1 ε st out) :
    (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (1 - ε) -
        (if OPT = ∅ then 2 * δ else (2 * (V.card : ℝ) + 6 - 2 * ε) * δ) ≤
      profit f w out := by
  classical
  have hinv := upReachable_invariant hε1 hexec.reachable
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hprof_ge_empty : -2 * δ ≤ profit f w out := by
    have h0 := hexec.output_max 0 (Nat.zero_le _)
    have h1 := happrox.sub_le out
    have hg0 : -δ ≤ g ∅ := by linarith [happrox.le_add ∅, hf0]
    simp only [upPrefixSet_zero] at h0
    rw [profit_eq_sub, profit_eq_sub, modularCost_empty, sub_zero] at h0
    rw [profit_eq_sub]
    linarith
  by_cases hOPT_empty : OPT = ∅
  · subst hOPT_empty
    simp only [↓reduceIte, hf0, mul_zero, modularCost_empty, logRegTerm_empty, zero_div, sub_zero]
    linarith
  simp only [hOPT_empty, ↓reduceIte]
  have hOPT_ne : OPT.Nonempty := Finset.nonempty_iff_ne_empty.mpr hOPT_empty
  have hn_pos_nat : 0 < V.card := Finset.card_pos.mpr (hOPT_ne.mono hOPT_sub)
  have hcOpt_pos : 0 < modularCost w OPT := modularCost_pos_of_nonempty hw hOPT_ne
  have hA_nonneg : 0 ≤ logRegTerm f w OPT := logRegTerm_nonneg hf0 hw hopt
  set F₀ := (f OPT - (2 * (V.card : ℝ) + 1 + 4 * ε) * δ) / (1 + ε)
  by_cases hF0 : F₀ ≤ 0
  · have hfOpt_small : f OPT ≤ (2 * (V.card : ℝ) + 1 + 4 * ε) * δ := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hF0 h1pε_pos.le
      simp only [F₀] at hmul
      rw [div_mul_cancel₀ _ h1pε_pos.ne'] at hmul
      linarith
    have hmul_f := mul_le_mul_of_nonneg_left hfOpt_small h1mε_pos.le
    have hmarg : ((1 - ε) * (2 * (V.card : ℝ) + 1 + 4 * ε) + 2) * δ ≤
        (2 * (V.card : ℝ) + 6 - 2 * ε) * δ :=
      mul_le_mul_of_nonneg_right (delta_coeff_margin hn_pos_nat hε0 hε1) hδ
    have hA_div_nonneg : 0 ≤ logRegTerm f w OPT / (1 - ε) := div_nonneg hA_nonneg h1mε_pos.le
    linarith
  push Not at hF0
  by_cases hcase1 : modularCost w st.curSet < logRegTerm f w OPT / (1 - ε ^ 2)
  · have hterm_mem : ∀ u ∈ OPT \ st.curSet,
        st.key u ≤ 1 ∨
          (∃ Su ⊆ st.curSet, ∃ k : ℕ, upEvalLimit V.card 1 ε < (k : ℝ) ∧
            density g w Su u < (1 - ε) ^ k * (g {u} / w u)) := by
      intro u hu
      have hu_OPT : u ∈ OPT := (Finset.mem_sdiff.mp hu).1
      have hu_not_Sℓ : u ∉ st.curSet := (Finset.mem_sdiff.mp hu).2
      have hu_V : u ∈ V := hOPT_sub hu_OPT
      have hu_cov : u ∈ st.curSet ∪ st.active ∪ st.removedLow ∪ st.evicted := by
        rwa [hinv.cover]
      simp only [Finset.mem_union] at hu_cov
      rcases hu_cov with ((hcur | hact) | hlow) | hev
      · exact absurd hcur hu_not_Sℓ
      · left
        by_contra hgt
        push Not at hgt
        have hmem : u ∈ upFilteredActive 1 st := mem_upFilteredActive.mpr ⟨hact, hgt⟩
        rw [hexec.terminated] at hmem
        exact Finset.notMem_empty u hmem
      · exact Or.inl (hinv.removedLow_le u hlow)
      · obtain ⟨hpos, hkey | ⟨hdrop, hdec⟩⟩ := hinv.evicted_spec u hev
        · exact Or.inl hkey
        · right
          rcases hinv.key_spec u hu_V hu_not_Sℓ with ⟨h0, _, _⟩ | ⟨_, hkeq⟩
          · omega
          · exact ⟨st.lastEvalSet u, hinv.lastEval_sub u hu_V, st.evalCount u, hdrop,
              hkeq ▸ hdec⟩
    have hlow_mg : ∀ u ∈ OPT \ st.curSet, st.key u ≤ 1 →
        marginalGain f st.curSet u ≤ w u + 2 * δ := by
      intro u hu hkey
      have hu_V : u ∈ V := hOPT_sub (Finset.mem_sdiff.mp hu).1
      have hu_not_Sℓ : u ∉ st.curSet := (Finset.mem_sdiff.mp hu).2
      rcases hinv.key_spec u hu_V hu_not_Sℓ with ⟨_, _, hkeq⟩ | ⟨_, hkeq⟩
      · have hdim : marginalGain f st.curSet u ≤ marginalGain f ∅ u :=
          (isSubmodular_iff_diminishing_returns.mp hsub) u (Finset.empty_subset _) hu_not_Sℓ
        have hmg0 : marginalGain f ∅ u = f {u} := by
          rw [marginalGain_eq_sub, hf0, sub_zero]; rfl
        have hgu : g {u} ≤ w u := (div_le_one (hw u)).mp (hkeq ▸ hkey)
        linarith [happrox.le_add {u}]
      · have hSu_sub : st.lastEvalSet u ⊆ st.curSet := hinv.lastEval_sub u hu_V
        have hdim : marginalGain f st.curSet u ≤ marginalGain f (st.lastEvalSet u) u :=
          (isSubmodular_iff_diminishing_returns.mp hsub) u hSu_sub hu_not_Sℓ
        have hmg_g : marginalGain g (st.lastEvalSet u) u ≤ w u :=
          (density_le_one_iff (hw u)).mp (hkeq ▸ hkey)
        linarith [happrox.marginalGain_le_add (st.lastEvalSet u) u]
    by_cases hSℓ_empty : st.curSet = ∅
    · have hsum_f : (1 - ε) * f OPT ≤ modularCost w OPT + 2 * (V.card : ℝ) * δ := by
        have hsub0 : f OPT ≤ ∑ u ∈ OPT, f {u} := by
          have hws1 := hsub.isWeaklySubmodular_one.sub_le_sum_marginalGain_of_monotone
            zero_le_one hmono ∅ OPT
          simp only [one_mul, hf0, sub_zero, Finset.sdiff_empty, marginalGain_eq_sub] at hws1
          exact hws1
        have hpoint : ∀ u ∈ OPT, (1 - ε) * f {u} ≤ w u + 2 * δ := by
          intro u hu
          have hu_sdiff : u ∈ OPT \ st.curSet := by rw [hSℓ_empty, Finset.sdiff_empty]; exact hu
          rcases hterm_mem u hu_sdiff with hkey | ⟨Su, hSu_sub, k, hk, hdec⟩
          · have hmg := hlow_mg u hu_sdiff hkey
            rw [hSℓ_empty] at hmg
            have hfu_le : f {u} ≤ w u + 2 * δ := by
              have hsing : insert u (∅ : Finset α) = {u} := by ext x; simp
              simpa only [marginalGain_eq_sub, hsing, hf0, sub_zero] using hmg
            have hfu_nonneg : 0 ≤ f {u} := by linarith [hmono (Finset.empty_subset {u})]
            have h1 : (1 - ε) * f {u} ≤ f {u} := mul_le_of_le_one_left hfu_nonneg (by linarith)
            linarith
          · have hSu_empty : Su = ∅ := Finset.subset_empty.mp (hSℓ_empty ▸ hSu_sub)
            subst hSu_empty
            have h2 := evicted_empty_bound hn_pos_nat hε0 hε1 hδ hf0 happrox hw hk hdec
            linarith [hw u]
        calc
          (1 - ε) * f OPT ≤ (1 - ε) * ∑ u ∈ OPT, f {u} :=
            mul_le_mul_of_nonneg_left hsub0 h1mε_pos.le
          _ = ∑ u ∈ OPT, (1 - ε) * f {u} := by rw [Finset.mul_sum]
          _ ≤ ∑ u ∈ OPT, (w u + 2 * δ) := Finset.sum_le_sum hpoint
          _ = modularCost w OPT + 2 * (OPT.card : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, modularCost_eq_sum]; ring
          _ ≤ modularCost w OPT + 2 * (V.card : ℝ) * δ := by
            have hcard : (OPT.card : ℝ) ≤ (V.card : ℝ) := by
              exact_mod_cast Finset.card_le_card hOPT_sub
            have hmul := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * δ by linarith)
            linarith
      have hA_div_nonneg : 0 ≤ logRegTerm f w OPT / (1 - ε) := div_nonneg hA_nonneg h1mε_pos.le
      have hδ_slack : 2 * (V.card : ℝ) * δ + 2 * δ ≤ (2 * (V.card : ℝ) + 6 - 2 * ε) * δ := by
        have h1 : 2 * (V.card : ℝ) + 2 ≤ 2 * (V.card : ℝ) + 6 - 2 * ε := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hδ
        linarith
      linarith
    · exact up_approx_submodular_case1_nonempty hε0 hε1 hδ hf0 hmono hsub happrox hw
        hOPT_sub hOPT_ne hopt hexec hinv hterm_mem hlow_mg
        (Finset.nonempty_iff_ne_empty.mpr hSℓ_empty) hcase1
  · push Not at hcase1
    exact up_approx_submodular_case2 hε0 hε1 hδ hf0 hmono hsub happrox hw
      hOPT_sub hOPT_ne hopt hexec hinv hF0 hcase1

/-! ## Theorem 2 (`th:unconstrained-approx`, `main.tex:1172-1180`) at `γ = 1` -/

/-- **Theorem 2 (`th:unconstrained-approx`, `main.tex:1172-1180`) for submodular functions
(`γ = 1`)**: for any monotone normalized submodular function `f` on a nonempty finite ground set
`α`, any `δ`-approximate oracle `g` (`δ ≥ 0`), any positive modular cost `w`, and any `ε ∈ (0, 1)`,
every valid execution of Algorithm 1 (`alg:up`) outputs `out` satisfying
`profit f w out ≥ (1 - ε) * f OPT - c(OPT) - A / (1 - ε) - 2 * δ * (β + n + 1 + n * (1 - ε) * β')`
where `β = c(OPT) / c_min` and `β' = c_max / c(OPT)`. -/
theorem theorem_unconstrained_approx_submodular {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {f g : Finset α → ℝ} {w : α → ℝ} {OPT : Finset α} {ε δ : ℝ}
    {st : UPState α} {out : Finset α}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    (hopt : IsOptimalSet f w OPT)
    (hexec : IsUPExecution g w Finset.univ 1 ε st out) :
    let n : ℝ := (Fintype.card α : ℝ)
    let β : ℝ := modularCost w OPT / costMin w
    let β' : ℝ := costMax w / modularCost w OPT
    (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (1 - ε) -
        2 * δ * (β + n + 1 + n * (1 - ε) * β') ≤
      profit f w out := by
  dsimp only
  have hsharp := theorem_unconstrained_approx_submodular_sharp hε0 hε1 hδ hf0 hmono hsub
    happrox hw (Finset.subset_univ OPT) hopt hexec
  simp only [Finset.card_univ] at hsharp
  by_cases hE : OPT = ∅
  · subst hE
    simp only [↓reduceIte, modularCost_empty] at hsharp
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
    rw [modularCost_empty, zero_div, div_zero]
    have hcoeff :
        (2 : ℝ) ≤
          2 * (0 + (Fintype.card α : ℝ) + 1 + (Fintype.card α : ℝ) * (1 - ε) * 0) := by
      linarith
    have hδ_le := mul_le_mul_of_nonneg_right hcoeff hδ
    linarith
  · simp only [hE, ↓reduceIte] at hsharp
    have hOPT_ne : OPT.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    have hcMin_pos : 0 < costMin w := costMin_pos hw
    have hcOpt_pos : 0 < modularCost w OPT := modularCost_pos_of_nonempty hw hOPT_ne
    have hβ_ge1 : 1 ≤ modularCost w OPT / costMin w :=
      (one_le_div hcMin_pos).mpr (costMin_le_modularCost hw hOPT_ne)
    have hcOpt_le : modularCost w OPT ≤ (Fintype.card α : ℝ) * costMax w := by
      calc
        modularCost w OPT = ∑ x ∈ OPT, w x := rfl
        _ ≤ ∑ _x ∈ OPT, costMax w := Finset.sum_le_sum fun x _ => le_costMax w x
        _ = (OPT.card : ℝ) * costMax w := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card α : ℝ) * costMax w := by
          have hcMax_nonneg : 0 ≤ costMax w :=
            le_trans (hw (Classical.arbitrary α)).le (le_costMax w _)
          have hcard : (OPT.card : ℝ) ≤ (Fintype.card α : ℝ) := by
            exact_mod_cast Finset.card_le_univ OPT
          exact mul_le_mul_of_nonneg_right hcard hcMax_nonneg
    have hnβ'_ge1 : 1 ≤ (Fintype.card α : ℝ) * (costMax w / modularCost w OPT) := by
      rw [mul_div_assoc', one_le_div hcOpt_pos]
      exact hcOpt_le
    have hterm : 1 - ε ≤ (Fintype.card α : ℝ) * (1 - ε) * (costMax w / modularCost w OPT) := by
      have h1 := mul_le_mul_of_nonneg_left hnβ'_ge1 (show 0 ≤ 1 - ε by linarith)
      linarith
    have hcoeff : 2 * (Fintype.card α : ℝ) + 6 - 2 * ε ≤
        2 * (modularCost w OPT / costMin w + (Fintype.card α : ℝ) + 1 +
          (Fintype.card α : ℝ) * (1 - ε) * (costMax w / modularCost w OPT)) := by
      linarith
    have hδ_le := mul_le_mul_of_nonneg_right hcoeff hδ
    linarith

/-! ## Theorem 1 (`th:unconstrained`, `main.tex:825-830`) at `γ = 1` -/

/-- **Theorem 1 (`th:unconstrained`, `main.tex:825-830`) for submodular functions (`γ = 1`)**:
for any monotone normalized submodular function `f`, positive modular cost `w`, error `ε ∈ (0, 1)`,
and ground set `V` containing `OPT`, every valid execution of Algorithm 1 (`alg:up`) outputs `out`
satisfying
`profit f w out ≥ (1 - ε) * f OPT - c(OPT) - A / (1 - ε)`. -/
theorem theorem_unconstrained_submodular {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {V OPT : Finset α} {ε : ℝ}
    {st : UPState α} {out : Finset α}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (hw : ∀ x, 0 < w x)
    (hOPT_sub : OPT ⊆ V) (hopt : IsOptimalSet f w OPT)
    (hexec : IsUPExecution f w V 1 ε st out) :
    (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (1 - ε) ≤
      profit f w out := by
  have h := theorem_unconstrained_approx_submodular_sharp hε0 hε1 le_rfl hf0 hmono hsub
    (isDeltaApprox_self f le_rfl) hw hOPT_sub hopt hexec
  split_ifs at h <;> linarith

/-! ## End-to-End Value-Oracle Query Versions (`FreeM (ValueQuery α ℝ)`) -/

/-- End-to-end Theorem 1 (`th:unconstrained`, `main.tex:825-830`) for submodular functions (`γ = 1`)
stated directly on the `FreeM (ValueQuery α ℝ)` program `upQuery`, combining the
`O((n / ε) log (n / ε))` oracle-query bound (`lemma_time`) and the approximation guarantee. -/
theorem theorem_unconstrained_submodular_query {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} {w : α → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (hw : ∀ x, 0 < w x) (xs : List α) (hn2 : 2 ≤ xs.toFinset.card)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hopt : IsOptimalSet f w OPT) :
    ((upQuery w 1 ε xs).countQueries (ValueQuery.oracleOf f) : ℝ) ≤
      7 * (((xs.toFinset.card : ℝ) / ε) * Real.log ((xs.toFinset.card : ℝ) / ε)) ∧
    (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (1 - ε) ≤
      profit f w ((upQuery w 1 ε xs).eval (ValueQuery.oracleOf f)) := by
  have hq : ((upQuery w 1 ε xs).countQueries (ValueQuery.oracleOf f) : ℝ) ≤
      7 * (((xs.toFinset.card : ℝ) / ε) * Real.log ((xs.toFinset.card : ℝ) / ε)) := by
    simpa only [one_mul] using
      lemma_time (ValueQuery.oracleOf f) w zero_lt_one le_rfl hε0 hε1 xs hn2
  obtain ⟨st, hexec⟩ := upAlg_isUPExecution f w 1 ε xs
  rw [eval_upQuery_oracleOf]
  exact ⟨hq, theorem_unconstrained_submodular hε0 hε1 hf0 hmono hsub hw hOPT_sub hopt hexec⟩

/-- End-to-end Theorem 2 (`th:unconstrained-approx`, `main.tex:1172-1180`) for submodular functions
(`γ = 1`) stated directly on the `FreeM (ValueQuery α ℝ)` program `upQuery` with a `δ`-approximate
oracle `g`, combining the `O((n / ε) log (n / ε))` oracle-query bound and approximation
guarantee. -/
theorem theorem_unconstrained_approx_submodular_query {α : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] {f g : Finset α → ℝ} {w : α → ℝ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hf0 : f ∅ = 0) (hmono : Monotone f) (hsub : IsSubmodular f)
    (happrox : IsDeltaApprox f g δ) (hw : ∀ x, 0 < w x)
    (xs : List α) (hxs : xs.toFinset = Finset.univ) (hn2 : 2 ≤ Fintype.card α)
    {OPT : Finset α} (hopt : IsOptimalSet f w OPT) :
    let n : ℝ := (Fintype.card α : ℝ)
    let β : ℝ := modularCost w OPT / costMin w
    let β' : ℝ := costMax w / modularCost w OPT
    ((upQuery w 1 ε xs).countQueries (ValueQuery.oracleOf g) : ℝ) ≤
      7 * ((n / ε) * Real.log (n / ε)) ∧
    (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (1 - ε) -
        2 * δ * (β + n + 1 + n * (1 - ε) * β') ≤
      profit f w ((upQuery w 1 ε xs).eval (ValueQuery.oracleOf g)) := by
  dsimp only
  have hcard : xs.toFinset.card = Fintype.card α := by rw [hxs, Finset.card_univ]
  have hq : ((upQuery w 1 ε xs).countQueries (ValueQuery.oracleOf g) : ℝ) ≤
      7 * (((Fintype.card α : ℝ) / ε) * Real.log ((Fintype.card α : ℝ) / ε)) := by
    simpa only [one_mul, hcard] using
      lemma_time (ValueQuery.oracleOf g) w zero_lt_one le_rfl hε0 hε1 xs (hcard ▸ hn2)
  obtain ⟨st, hexec⟩ := upAlg_isUPExecution g w 1 ε xs
  rw [hxs] at hexec
  rw [eval_upQuery_oracleOf]
  exact ⟨hq,
    theorem_unconstrained_approx_submodular hε0 hε1 hδ hf0 hmono hsub happrox hw hopt hexec⟩

/-! ## Non-Degenerate Joint-Hypothesis Witness (Directed Vertex Cover on `Fin 3`) -/

/-- Non-degenerate joint-hypothesis witness for Theorems 1 and 2 at `γ = 1` using weighted directed
vertex cover (`main.tex:1264-1270`) on a 3-vertex directed path `0 → 1 → 2` with non-uniform vertex
weights and positive costs, strictly non-modular submodular `f`, strict nonempty optimum `{0, 1}`,
and strict `δ = 1/4 > 0`. -/
theorem theorem_unconstrained_submodular_witness :
    let outNbrs : Fin 3 → Finset (Fin 3) := fun v =>
      match v with
      | ⟨0, _⟩ => {⟨1, by omega⟩}
      | ⟨1, _⟩ => {⟨2, by omega⟩}
      | ⟨2, _⟩ => ∅
    let wt : Fin 3 → ℝ := fun v =>
      match v with
      | ⟨0, _⟩ => 5
      | ⟨1, _⟩ => 6
      | ⟨2, _⟩ => 5
    let f := directedVertexCover outNbrs wt
    let g : Finset (Fin 3) → ℝ := fun S => f S + 1 / 4
    let w : Fin 3 → ℝ := fun v =>
      match v with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 10
    let OPT : Finset (Fin 3) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let xs : List (Fin 3) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 4 ∧
    f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
    f {⟨0, by omega⟩} + f {⟨1, by omega⟩} ≠
      f ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 3)) ∧
    IsDeltaApprox f g (1 / 4) ∧
    (∀ x, 0 < w x) ∧
    xs.toFinset = Finset.univ ∧ 2 ≤ Fintype.card (Fin 3) ∧
    IsOptimalSet f w OPT ∧
    (∃ st, IsUPExecution g w Finset.univ 1 (1 / 2) st (upAlg g w 1 (1 / 2) xs)) := by
  intro outNbrs wt f g w OPT xs
  have hwt : ∀ u : Fin 3, 0 ≤ wt u := by
    intro u; fin_cases u <;> norm_num [wt]
  have hf_val : ∀ S : Finset (Fin 3), f S =
      (if (0 : Fin 3) ∈ S then (5 : ℝ) else 0) +
      (if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then (6 : ℝ) else 0) +
      (if (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then (5 : ℝ) else 0) := by
    intro S
    have hcov : S.biUnion (fun u => insert u (outNbrs u)) =
        (Finset.univ : Finset (Fin 3)).filter (fun x =>
          (x = 0 ∧ (0 : Fin 3) ∈ S) ∨
          (x = 1 ∧ ((0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S)) ∨
          (x = 2 ∧ ((1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S))) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      fin_cases x
      · constructor
        · rintro ⟨u, huS, hu⟩
          fin_cases u <;> simp [outNbrs] at hu
          exact Or.inl ⟨rfl, huS⟩
        · rintro (⟨_, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact ⟨0, h0, Or.inl rfl⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
      · constructor
        · rintro ⟨u, huS, hu⟩
          fin_cases u <;> simp [outNbrs] at hu
          · exact Or.inr (Or.inl ⟨rfl, Or.inl huS⟩)
          · exact Or.inr (Or.inl ⟨rfl, Or.inr huS⟩)
        · rintro (⟨h, _⟩ | ⟨_, h0 | h1⟩ | ⟨h, _⟩)
          · exact absurd h (by decide)
          · exact ⟨0, h0, Or.inr (by simp [outNbrs])⟩
          · exact ⟨1, h1, Or.inl rfl⟩
          · exact absurd h (by decide)
      · constructor
        · rintro ⟨u, huS, hu⟩
          fin_cases u <;> simp [outNbrs] at hu
          · exact Or.inr (Or.inr ⟨rfl, Or.inl huS⟩)
          · exact Or.inr (Or.inr ⟨rfl, Or.inr huS⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1 | h2⟩)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact ⟨1, h1, Or.inr (by simp [outNbrs])⟩
          · exact ⟨2, h2, Or.inl rfl⟩
    dsimp only [f]
    rw [directedVertexCover_eq_sum, hcov, Finset.sum_filter]
    rw [Fin.sum_univ_three]
    have h01 : ((0 : Fin 3) = 1) = False := by decide
    have h02 : ((0 : Fin 3) = 2) = False := by decide
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    have h12 : ((1 : Fin 3) = 2) = False := by decide
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp only [h01, h02, h10, h12, h20, h21, false_and, or_false, false_or, true_and, wt]
  have hxs_univ : xs.toFinset = Finset.univ := by
    ext x
    fin_cases x <;> simp [xs]
  refine ⟨by norm_num, by norm_num, by norm_num, directedVertexCover_empty _ _,
    monotone_directedVertexCover outNbrs hwt, isSubmodular_directedVertexCover outNbrs hwt, ?_,
    ?_, ?_, hxs_univ, by decide, ?_, ?_⟩
  · simp only [hf_val, Finset.mem_singleton, Finset.mem_insert]
    norm_num
  · rw [isDeltaApprox_iff]
    intro S
    simp only [g]
    norm_num
  · intro x; fin_cases x <;> norm_num [w]
  · rw [isOptimalSet_iff]
    have hc : ∀ T : Finset (Fin 3), modularCost w T =
        (if (0 : Fin 3) ∈ T then (2 : ℝ) else 0) +
        (if (1 : Fin 3) ∈ T then (2 : ℝ) else 0) +
        (if (2 : Fin 3) ∈ T then (10 : ℝ) else 0) := by
      intro T
      rw [modularCost_eq_sum]
      have h1 : T = (Finset.univ : Finset (Fin 3)).filter (· ∈ T) := by ext x; simp
      conv_lhs => rw [h1]
      rw [Finset.sum_filter, Fin.sum_univ_three]
    have hopt_val : profit f w OPT = 12 := by
      rw [profit_eq_sub, hf_val OPT, hc OPT]
      simp [OPT]
      norm_num
    intro S
    rw [hopt_val, profit_eq_sub, hf_val S, hc S]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2] <;> norm_num
  · obtain ⟨st, hexec⟩ := upAlg_isUPExecution g w 1 (1 / 2) xs
    rw [hxs_univ] at hexec
    exact ⟨st, hexec⟩

end Papers.arxiv_2408_04620
