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

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.AlmostCover
public import Papers.arxiv_2410_11470.Defs
public import Papers.arxiv_2410_11470.DynKCenter
public import Papers.arxiv_2410_11470.DynKCenterCore
public import Papers.arxiv_2410_11470.Sparsification
public import Papers.arxiv_2410_11470.SparsifierApprox
public import Papers.arxiv_2410_11470.SparsifierCore
public import Papers.arxiv_2410_11470.SparsifierMarkov
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Sparsifier Amortized Guarantees and Theorem 1.2 (`sec:combination`, `sec:sparsifier-full`)

This module proves the charging-based amortized recourse and update-time guarantees of `Sparsifier`
and composes `Sparsifier` with `Dynk` to prove Theorem 1.2 (`thm:result2` / `thm:informal`) of
`arXiv:2410.11470`:

* `claim:recourse of Ui`: reconstruction recourse `O(k log(|U_i| / k))`,
* Lemma (Section 3.3.2): constant amortized recourse (`≤ 8706` per update) via the charging scheme,
* Lemma (Section 3.3.3): `O(k * M * log(n/k))` amortized update time (`O(k log(n/k))` unboosted
  for `M = 1`, `O(k log(n/k) log n) ≤ O(k log² n)` boosted for `M = Θ(log n)`),
* `cor:guarantee-of-sparsifier`: combined sparsifier guarantee,
* `thm:result2`: composition of `Sparsifier` and `Dynk` achieving `20`-approximation w.h.p.,
  `O(1)` expected amortized recourse, and `O(k log(n/k) (M + log Δ))` (hence
  `O(k log² n log Δ) ≤ O(k log⁵ n log Δ)`) expected amortized update time.

## Main results

* `sparsifier_layer_reconstruct_recourse_le`: Claim `claim:recourse of Ui`.
* `sparsifier_amortized_recourse_le`: Section 3.3.2 constant amortized recourse lemma.
* `sparsifier_amortized_work_le`: Section 3.3.3 amortized update-time lemma.
* `corollary_guarantee_of_sparsifier`: Lemma `cor:guarantee-of-sparsifier`.
* `dynKCenterOutput_batch_recourse_le`: batch recourse bound `≤ 8 * |A ∆ B|` for `Dynk`.
* `theorem_result2`: Theorem 1.2 (`thm:result2` / `thm:informal`).
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

section ChargingAndAmortizedBounds

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- Single backwards-step lemma for the charging window: if `layerCount j > 0` at `stateAt (s+1)`,
then step `s` did not reconstruct any index `≤ j`, so `count[j]` incremented by `1` from `stateAt s`
and `oldU[j]` remained unchanged. -/
private theorem prev_step_of_layerCount_pos {k M : ℕ} {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} {tr : SparsifierTrace V} (htv : TraceValid k M W₀ σ tr)
    {s j : ℕ} (hs : s < σ.length) (hj_le : j ≤ (tr.stateAt (s + 1)).layers.length)
    (hpos : 0 < (tr.stateAt (s + 1)).layerCount j) :
    (tr.stateAt (s + 1)).layerCount j = (tr.stateAt s).layerCount j + 1 ∧
    (tr.stateAt (s + 1)).layerOldU j = (tr.stateAt s).layerOldU j ∧
    (j < (tr.stateAt (s + 1)).layers.length → j < (tr.stateAt s).layers.length) ∧
    ((tr.stateAt (s + 1)).layers = [] → (tr.stateAt s).layers = []) := by
  have hslen : s < tr.steps.length := by rw [htv.steps_len]; exact hs
  have hst_next : tr.stateAt (s + 1) = (tr.steps[s]'hslen).postState :=
    tr.stateAt_succ_of_lt hslen
  obtain ⟨hpre, hstep⟩ := htv.chain s hs
  rw [hst_next] at hj_le hpos ⊢
  rw [← hpre]
  cases htrig : (tr.steps[s]'hslen).trigger with
  | none =>
    obtain ⟨hpost_eq, _, _⟩ := hstep.no_trigger htrig
    rw [hpost_eq, hstep.lazy_eq]
    refine ⟨(tr.steps[s]'hslen).preState.lazyStep_layerCount (σ[s]) j,
      (tr.steps[s]'hslen).preState.lazyStep_layerOldU (σ[s]) j, ?_, ?_⟩
    · rw [(tr.steps[s]'hslen).preState.lazyStep_layers_length (σ[s])]; exact id
    · intro hnil
      have hlen := (tr.steps[s]'hslen).preState.lazyStep_layers_length (σ[s])
      rw [hnil, List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen.symm
  | some j' =>
    have hot := hstep.on_trigger j' htrig
    have hjj' : j < j' := by
      by_contra hge
      push Not at hge
      have hz := hot.2.2.2.2.2.2.2.2 j hge hj_le
      omega
    have hj'_le : j' ≤ (tr.steps[s]'hslen).lazyState.layers.length := by
      rcases hot.1 with h | ⟨_, rfl⟩
      · exact le_of_lt h
      · omega
    have htake : (tr.steps[s]'hslen).postState.layers.take j' =
        (tr.steps[s]'hslen).lazyState.layers.take j' := hot.2.2.2.1
    have hj_lt_lazy : j < (tr.steps[s]'hslen).lazyState.layers.length :=
      lt_of_lt_of_le hjj' hj'_le
    have hj_lt_post : j < (tr.steps[s]'hslen).postState.layers.length := by
      have hpl := hot.2.2.2.2.1; omega
    have hget_eq : (tr.steps[s]'hslen).postState.layers[j] =
        (tr.steps[s]'hslen).lazyState.layers[j] := by
      have h1 : ((tr.steps[s]'hslen).postState.layers.take j')[j]'(by
          rw [List.length_take]; omega) =
          (tr.steps[s]'hslen).postState.layers[j] := List.getElem_take
      have h2 : ((tr.steps[s]'hslen).lazyState.layers.take j')[j]'(by
          rw [List.length_take]; omega) =
          (tr.steps[s]'hslen).lazyState.layers[j] := List.getElem_take
      rw [← h1, ← h2]
      exact List.getElem_of_eq htake _
    have hcnt_eq : (tr.steps[s]'hslen).postState.layerCount j =
        (tr.steps[s]'hslen).lazyState.layerCount j := by
      rw [(tr.steps[s]'hslen).postState.layerCount_of_lt hj_lt_post,
        (tr.steps[s]'hslen).lazyState.layerCount_of_lt hj_lt_lazy, hget_eq]
    have hold_eq : (tr.steps[s]'hslen).postState.layerOldU j =
        (tr.steps[s]'hslen).lazyState.layerOldU j := by
      rw [(tr.steps[s]'hslen).postState.layerOldU_of_lt hj_lt_post,
        (tr.steps[s]'hslen).lazyState.layerOldU_of_lt hj_lt_lazy, hget_eq]
    rw [hcnt_eq, hold_eq, hstep.lazy_eq]
    refine ⟨(tr.steps[s]'hslen).preState.lazyStep_layerCount (σ[s]) j,
      (tr.steps[s]'hslen).preState.lazyStep_layerOldU (σ[s]) j, ?_, ?_⟩
    · intro _
      rw [hstep.lazy_eq, (tr.steps[s]'hslen).preState.lazyStep_layers_length (σ[s])] at hj_lt_lazy
      exact hj_lt_lazy
    · intro hnil
      simp [hnil] at hj_lt_post

/-- Backwards charging-window properties for a triggering step `t` with `trigger = some j` and
`c = lazyState.layerCount j`. -/
private theorem trigger_window_spec {k M : ℕ} {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} {tr : SparsifierTrace V} (htv : TraceValid k M W₀ σ tr)
    {t j : ℕ} (ht : t < σ.length)
    (htrig : (tr.steps[t]'(by rw [htv.steps_len]; exact ht)).trigger = some j) :
    let sr := tr.steps[t]'(by rw [htv.steps_len]; exact ht)
    let c := sr.lazyState.layerCount j
    1 ≤ c ∧ c ≤ t + 1 ∧
    ∀ s, t + 1 - c ≤ s → s ≤ t →
      (tr.stateAt s).layerCount j = c - 1 - (t - s) ∧
      (tr.stateAt s).layerOldU j = sr.preState.layerOldU j ∧
      j ≤ (tr.stateAt s).layers.length ∧
      (j < sr.preState.layers.length → j < (tr.stateAt s).layers.length) ∧
      (sr.preState.layers = [] → (tr.stateAt s).layers = []) := by
  have htlen : t < tr.steps.length := by rw [htv.steps_len]; exact ht
  set sr := tr.steps[t]'htlen
  obtain ⟨hpre_t, hstep_t⟩ := htv.chain t ht
  change sr.preState = tr.stateAt t at hpre_t
  change StepRecValid k M sr (σ[t]) at hstep_t
  change sr.trigger = some j at htrig
  set c := sr.lazyState.layerCount j
  have hc_eq : c = sr.preState.layerCount j + 1 := by
    dsimp only [c]; rw [hstep_t.lazy_eq, sr.preState.lazyStep_layerCount]
  have hc_ge1 : 1 ≤ c := by omega
  have hj_le_pre : j ≤ sr.preState.layers.length := by
    have hot := hstep_t.on_trigger j htrig
    have hlen : sr.lazyState.layers.length = sr.preState.layers.length := by
      rw [hstep_t.lazy_eq, sr.preState.lazyStep_layers_length]
    rcases hot.1 with h | ⟨_, rfl⟩ <;> omega
  -- Induct on backwards offset `d ≤ c - 1`.
  have hback : ∀ d ≤ c - 1,
      d ≤ t ∧
      (tr.stateAt (t - d)).layerCount j = c - 1 - d ∧
      (tr.stateAt (t - d)).layerOldU j = sr.preState.layerOldU j ∧
      j ≤ (tr.stateAt (t - d)).layers.length ∧
      (j < sr.preState.layers.length → j < (tr.stateAt (t - d)).layers.length) ∧
      (sr.preState.layers = [] → (tr.stateAt (t - d)).layers = []) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, ← hpre_t]
      exact ⟨Nat.zero_le t, by omega, rfl, hj_le_pre, id, id⟩
    | succ r ih =>
      intro hr_le
      obtain ⟨hrt, hcnt_r, hold_r, hjle_r, hjlt_r, hnil_r⟩ := ih (by omega)
      have hpos_r : 0 < (tr.stateAt (t - r)).layerCount j := by omega
      have htr_pos : 0 < t - r := by
        by_contra h0
        have heq0 : t - r = 0 := by omega
        rw [heq0, SparsifierTrace.stateAt_zero] at hpos_r hjle_r
        have hz := htv.init_counts_zero j hjle_r
        omega
      have hs_lt : t - (r + 1) < σ.length := by omega
      have hsucc_eq : (t - (r + 1)) + 1 = t - r := by omega
      have hjle' : j ≤ (tr.stateAt ((t - (r + 1)) + 1)).layers.length := by rwa [hsucc_eq]
      have hpos' : 0 < (tr.stateAt ((t - (r + 1)) + 1)).layerCount j := by rwa [hsucc_eq]
      obtain ⟨hp_cnt, hp_old, hp_lt, hp_nil⟩ :=
        prev_step_of_layerCount_pos htv hs_lt hjle' hpos'
      rw [hsucc_eq] at hp_cnt hp_old hp_lt hp_nil
      refine ⟨by omega, by omega, hp_old.symm.trans hold_r, ?_,
        fun h => hp_lt (hjlt_r h), fun h => hp_nil (hnil_r h)⟩
      rcases lt_or_eq_of_le hj_le_pre with hlt | heq
      · exact le_of_lt (hp_lt (hjlt_r hlt))
      · by_cases hj0 : j = 0
        · rw [hj0]; exact Nat.zero_le _
        · -- Since `j = preState.layers.length > 0`, `hot.1` forces `j < preState.layers.length`,
          -- contradiction.
          have hot := hstep_t.on_trigger j htrig
          have hlen : sr.lazyState.layers.length = sr.preState.layers.length := by
            rw [hstep_t.lazy_eq, sr.preState.lazyStep_layers_length]
          rcases hot.1 with h | ⟨_, h0⟩
          · omega
          · exact absurd h0 hj0
  have hcle : c ≤ t + 1 := by
    have := (hback (c - 1) le_rfl).1
    omega
  refine ⟨hc_ge1, hcle, fun s hs1 hs2 => ?_⟩
  have hd_le : t - s ≤ c - 1 := by omega
  have heq_s : t - (t - s) = s := by omega
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := hback (t - s) hd_le
  rw [heq_s] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Trigger windows for two distinct triggering steps `t₁ ≠ t₂` at the SAME layer index `j` are
disjoint. -/
private theorem trigger_windows_disjoint {k M : ℕ} {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} {tr : SparsifierTrace V} (htv : TraceValid k M W₀ σ tr)
    {t₁ t₂ j s : ℕ} (ht₁ : t₁ < σ.length) (ht₂ : t₂ < σ.length) (hne : t₁ ≠ t₂)
    (htrig₁ : (tr.steps[t₁]'(by rw [htv.steps_len]; exact ht₁)).trigger = some j)
    (htrig₂ : (tr.steps[t₂]'(by rw [htv.steps_len]; exact ht₂)).trigger = some j)
    (hs₁ : t₁ + 1 - (tr.steps[t₁]'(by rw [htv.steps_len]; exact ht₁)).lazyState.layerCount j ≤ s ∧
      s ≤ t₁)
    (hs₂ : t₂ + 1 - (tr.steps[t₂]'(by rw [htv.steps_len]; exact ht₂)).lazyState.layerCount j ≤ s ∧
      s ≤ t₂) : False := by
  have haux : ∀ {a b : ℕ} (ha : a < σ.length) (hb : b < σ.length), a < b →
      (tr.steps[a]'(by rw [htv.steps_len]; exact ha)).trigger = some j →
      (tr.steps[b]'(by rw [htv.steps_len]; exact hb)).trigger = some j →
      s ≤ a →
      b + 1 - (tr.steps[b]'(by rw [htv.steps_len]; exact hb)).lazyState.layerCount j ≤ s →
      False := by
    intro a b ha hb hab hta htb hsa hsb
    have hw_b := trigger_window_spec htv hb htb
    have hstep_a := (htv.chain a ha).2
    have hot_a := hstep_a.on_trigger j hta
    have halen : a < tr.steps.length := by rw [htv.steps_len]; exact ha
    have ha1_eq : tr.stateAt (a + 1) = (tr.steps[a]'halen).postState :=
      tr.stateAt_succ_of_lt halen
    have hcnt0 : (tr.stateAt (a + 1)).layerCount j = 0 := by
      rw [ha1_eq]; exact hot_a.2.2.2.2.2.2.2.1
    have hcnt_b := (hw_b.2.2 (a + 1) (by omega) (by omega)).1
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux ht₁ ht₂ hlt htrig₁ htrig₂ hs₁.2 hs₂.1
  · exact haux ht₂ ht₁ hgt htrig₂ htrig₁ hs₂.2 hs₁.1

/-- Size comparison between any valid state `st` and its snapshot `st.layerOldU j`:
`3 * |U_j| ≤ 4 * |U_j^old| ≤ 5 * |U_j|`. -/
private theorem valid_layerU_oldU_ratio {k : ℕ} {st : SparsifierState V} (hv : st.Valid k)
    {j : ℕ} (hj : j < st.layers.length ∨ (st.layers = [] ∧ j = 0)) :
    3 * (st.layerU j).card ≤ 4 * (st.layerOldU j).card ∧
    4 * (st.layerOldU j).card ≤ 5 * (st.layerU j).card := by
  have hdiff : ∀ A B : Finset V, A.card ≤ B.card + (A ∆ B).card ∧
      B.card ≤ A.card + (A ∆ B).card := fun A B => by
    constructor
    · have hsub : A ⊆ B ∪ (A ∆ B) := fun z hz => by
        by_cases hB : z ∈ B
        · exact Finset.mem_union_left _ hB
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inl ⟨hz, hB⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    · have hsub : B ⊆ A ∪ (A ∆ B) := fun z hz => by
        by_cases hA : z ∈ A
        · exact Finset.mem_union_left _ hA
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inr ⟨hz, hA⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rcases hj with hlt | ⟨hnil, rfl⟩
  · rw [st.layerU_of_lt hlt, st.layerOldU_of_lt hlt]
    have hlv := hv.layer_valid j hlt
    have hcnt := hv.layer_count_lt j hlt
    have hdr := hlv.drift
    have ⟨h1, h2⟩ := hdiff (st.layers[j]).currU (st.layers[j]).oldU
    omega
  · rw [st.layerU_of_ge (by simp [hnil]), st.layerOldU_of_ge (by simp [hnil])]
    have hdr := hv.top_drift hnil
    have hcnt := hv.top_count_lt hnil
    have ⟨h1, h2⟩ := hdiff st.topSet st.topOld
    rcases hcnt with h0 | hlt <;> omega

/-- **Claim `claim:recourse of Ui`** (Section 3.3.2): whenever a reconstruction triggers at layer
`j` on a valid step `rec`, either it is a trivial top-level no-op (`reconRec = 0`) or
`|U_j^lazy| ≥ 12k + 1` and the reconstruction recourse is at most
`k * (40 * log(|U_j^lazy| / k) + 56) = O(k log(|U_j| / k))`. -/
theorem sparsifier_layer_reconstruct_recourse_le {k M : ℕ} (hk : 1 ≤ k)
    {rec : SparsifierStepRec V} {upd : DynamicUpdate V}
    (hstep : StepRecValid k M rec upd) {j : ℕ} (htrig : rec.trigger = some j) :
    (rec.lazyState.layers = [] ∧ (rec.lazyState.layerU 0).card ≤ 16 * k ∧ rec.reconRec = 0) ∨
    (12 * k + 1 ≤ (rec.lazyState.layerU j).card ∧
      (rec.reconRec : ℝ) ≤
        (k : ℝ) * (40 * Real.log (((rec.lazyState.layerU j).card : ℝ) / (k : ℝ)) + 56)) := by
  have hot := hstep.on_trigger j htrig
  by_cases htriv : rec.lazyState.layers = [] ∧ (rec.lazyState.layerU 0).card ≤ 16 * k
  · have h0 : rec.reconRec ≤ 0 := by simpa [htriv] using hot.2.2.2.2.2.2.1
    exact Or.inl ⟨htriv.1, htriv.2, Nat.eq_zero_of_le_zero h0⟩
  · right
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have hpre_v := hstep.pre_valid
    have hlen_eq : rec.lazyState.layers.length = rec.preState.layers.length := by
      rw [hstep.lazy_eq, rec.preState.lazyStep_layers_length]
    have hcard_pm1 : (rec.preState.layerU j).card ≤ (rec.lazyState.layerU j).card + 1 := by
      rw [hstep.lazy_eq, rec.preState.lazyStep_layerU]
      cases upd with
      | insert x =>
        rw [applyUpdate_insert]
        exact (Finset.card_le_card (Finset.subset_insert x _)).trans (Nat.le_succ _)
      | delete x =>
        rw [applyUpdate_delete]
        have := Finset.card_erase_add_one (a := x) (s := rec.preState.layerU j)
        by_cases hx : x ∈ rec.preState.layerU j
        · rw [this hx]
        · rw [Finset.erase_eq_of_notMem hx]; omega
    have hU_ge : 12 * k + 1 ≤ (rec.lazyState.layerU j).card := by
      rcases hot.1 with hlt | ⟨hnil, rfl⟩
      · have hlt_pre : j < rec.preState.layers.length := by omega
        have hlv := hpre_v.layer_valid j hlt_pre
        have hgt := hlv.oldU_gt
        have hrat := (valid_layerU_oldU_ratio hpre_v (Or.inl hlt_pre)).2
        rw [rec.preState.layerOldU_of_lt hlt_pre] at hrat
        omega
      · have hgt16 : 16 * k < (rec.lazyState.layerU 0).card := by
          by_contra hle; exact htriv ⟨hnil, by omega⟩
        omega
    have hx_ge12 : (12 : ℝ) ≤ ((rec.lazyState.layerU j).card : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      exact_mod_cast (show 12 * k ≤ (rec.lazyState.layerU j).card by omega)
    have hmax_eq : max 1 (((rec.lazyState.layerU j).card : ℝ) / (k : ℝ)) =
        ((rec.lazyState.layerU j).card : ℝ) / (k : ℝ) :=
      max_eq_right (by linarith)
    -- Bound `postState.layers.length - j ≤ 4 * log(|U_j^lazy| / k)`.
    have hpost_diff : ((rec.postState.layers.length - j : ℕ) : ℝ) ≤
        4 * Real.log (((rec.lazyState.layerU j).card : ℝ) / (k : ℝ)) := by
      have hplen : rec.postState.layers.length - j = natLog43 k (rec.lazyState.layerU j).card := by
        have := hot.2.2.2.2.1; omega
      rw [hplen]
      have hb := (natLog43_bound hk (rec.lazyState.layerU j).card).2
      rwa [hmax_eq] at hb
    -- Bound `lazyState.layers.length - j ≤ 16 * log(|U_j^lazy| / k)`.
    have hlazy_diff : ((rec.lazyState.layers.length - j : ℕ) : ℝ) ≤
        16 * Real.log (((rec.lazyState.layerU j).card : ℝ) / (k : ℝ)) := by
      by_cases hjlt : j < rec.preState.layers.length
      · have hne : 0 < rec.preState.layers.length := by omega
        have htop_ge : (8 * (k : ℝ)) ≤ (rec.preState.topSet.card : ℝ) := by
          exact_mod_cast (show 8 * k ≤ rec.preState.topSet.card by
            have := hpre_v.topSet_card_ge hk hne; omega)
        have hdec := (sparsifier_decaying_layers hpre_v).2 j (le_of_lt hjlt)
        have hpre_le2 : ((rec.preState.layerU j).card : ℝ) ≤
            2 * ((rec.lazyState.layerU j).card : ℝ) := by
          exact_mod_cast (show (rec.preState.layerU j).card ≤ 2 * (rec.lazyState.layerU j).card
            by omega)
        have hinv : (15 / 16 : ℝ) ^ (rec.preState.layers.length - j) *
            (16 / 15 : ℝ) ^ (rec.preState.layers.length - j) = 1 := by
          rw [← mul_pow]; norm_num
        have hmul : (8 * (k : ℝ)) * (16 / 15 : ℝ) ^ (rec.preState.layers.length - j) ≤
            2 * ((rec.lazyState.layerU j).card : ℝ) := by
          calc (8 * (k : ℝ)) * (16 / 15 : ℝ) ^ (rec.preState.layers.length - j)
              ≤ (rec.preState.topSet.card : ℝ) *
                  (16 / 15 : ℝ) ^ (rec.preState.layers.length - j) :=
                mul_le_mul_of_nonneg_right htop_ge (by positivity)
            _ ≤ ((15 / 16 : ℝ) ^ (rec.preState.layers.length - j) *
                  ((rec.preState.layerU j).card : ℝ)) *
                  (16 / 15 : ℝ) ^ (rec.preState.layers.length - j) :=
                mul_le_mul_of_nonneg_right hdec (by positivity)
            _ = ((15 / 16 : ℝ) ^ (rec.preState.layers.length - j) *
                  (16 / 15 : ℝ) ^ (rec.preState.layers.length - j)) *
                  ((rec.preState.layerU j).card : ℝ) := by ring
            _ = ((rec.preState.layerU j).card : ℝ) := by rw [hinv, one_mul]
            _ ≤ 2 * ((rec.lazyState.layerU j).card : ℝ) := hpre_le2
        have hpow_le : (16 / 15 : ℝ) ^ (rec.preState.layers.length - j) ≤
            ((rec.lazyState.layerU j).card : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hkpos]
          have hpos_pow : (0 : ℝ) ≤ (16 / 15 : ℝ) ^ (rec.preState.layers.length - j) := by
            positivity
          nlinarith
        have hbase : (1 / 16 : ℝ) ≤ Real.log (16 / 15 : ℝ) := by
          have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (16 / 15 : ℝ))
          norm_num at h; exact h
        have hlog_pow := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow] at hlog_pow
        have h1 : ((rec.preState.layers.length - j : ℕ) : ℝ) * (1 / 16 : ℝ) ≤
            ((rec.preState.layers.length - j : ℕ) : ℝ) * Real.log (16 / 15 : ℝ) :=
          mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
        rw [hlen_eq]
        linarith
      · have h0 : rec.lazyState.layers.length - j = 0 := by omega
        rw [h0, Nat.cast_zero]
        have hlog_nn : 0 ≤ Real.log (((rec.lazyState.layerU j).card : ℝ) / (k : ℝ)) :=
          Real.log_nonneg (by linarith)
        linarith
    have hrec_nat : rec.reconRec ≤
        2 * k * ((rec.lazyState.layers.length - j) + (rec.postState.layers.length - j)) +
          56 * k := by
      simpa [htriv] using hot.2.2.2.2.2.2.1
    have hrec_r : (rec.reconRec : ℝ) ≤
        2 * (k : ℝ) * (((rec.lazyState.layers.length - j : ℕ) : ℝ) +
          ((rec.postState.layers.length - j : ℕ) : ℝ)) + 56 * (k : ℝ) := by
      exact_mod_cast hrec_nat
    refine ⟨hU_ge, ?_⟩
    nlinarith

/-- Generic charging-scheme redistribution lemma: if every triggering step `t` with
`trigger = some j` and window size `c_t = lazyState.layerCount j` pays `cost t / c_t ≤ bound s j`
to each step `s` in its window, then `∑ t, cost t ≤ ∑ s, ∑ j ≤ L_s, bound s j`. -/
private theorem charging_sum_le {k M : ℕ} {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} {tr : SparsifierTrace V} (htv : TraceValid k M W₀ σ tr)
    (cost : Fin σ.length → ℝ) (bound : Fin σ.length → ℕ → ℝ)
    (hbound_nn : ∀ s j, 0 ≤ bound s j)
    (hzero : ∀ t : Fin σ.length,
      (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger = none → cost t ≤ 0)
    (hcharge : ∀ (t s : Fin σ.length) (j : ℕ),
      (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger = some j →
      t.1 + 1 - (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j ≤ s.1 →
      s.1 ≤ t.1 →
      cost t / ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j : ℝ) ≤
        bound s j) :
    ∑ t : Fin σ.length, cost t ≤
      ∑ s : Fin σ.length, ∑ j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), bound s j := by
  classical
  let ch : Fin σ.length → Fin σ.length → ℝ := fun t s =>
    match (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger with
    | none => 0
    | some j =>
      if t.1 + 1 - (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j ≤ s.1
          ∧ s.1 ≤ t.1 then
        cost t / ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j : ℝ)
      else 0
  have hrow : ∀ t : Fin σ.length, cost t ≤ ∑ s : Fin σ.length, ch t s := by
    intro t
    cases htrig : (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger with
    | none =>
      have hsum0 : ∑ s : Fin σ.length, ch t s = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        simp [ch, htrig]
      rw [hsum0]
      exact hzero t htrig
    | some j =>
      obtain ⟨hc1, hcle, _⟩ := trigger_window_spec htv t.2 htrig
      set c := (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j
      let W : Finset (Fin σ.length) := Finset.univ.filter fun s => t.1 + 1 - c ≤ s.1 ∧ s.1 ≤ t.1
      have hWcard : W.card = c := by
        have hbij : W.card = (Finset.Icc (t.1 + 1 - c) t.1).card := by
          refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
          · intro s hs; exact Finset.mem_Icc.2 (Finset.mem_filter.1 hs).2
          · intro s₁ _ s₂ _ h; exact Fin.ext h
          · intro m hm
            obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
            exact ⟨⟨m, lt_of_le_of_lt hm2 t.2⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hm1, hm2⟩, rfl⟩
        rw [hbij, Nat.card_Icc]
        omega
      have hsum_full : ∑ s : Fin σ.length, ch t s = cost t := by
        have hfilt : ∑ s : Fin σ.length, ch t s = ∑ s ∈ W, ch t s := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
          have hnot : ¬ (t.1 + 1 - c ≤ s.1 ∧ s.1 ≤ t.1) := fun hc =>
            hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
          dsimp only [ch]
          rw [htrig]
          dsimp only
          split_ifs with h
          · exact absurd h hnot
          · rfl
        rw [hfilt]
        have hconst : ∑ s ∈ W, ch t s = ∑ _s ∈ W, (cost t / (c : ℝ)) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hcond : t.1 + 1 - c ≤ s.1 ∧ s.1 ≤ t.1 := (Finset.mem_filter.1 hs).2
          dsimp only [ch]
          rw [htrig]
          dsimp only
          split_ifs with h
          · rfl
          · exact absurd hcond h
        rw [hconst, Finset.sum_const, hWcard, nsmul_eq_mul]
        have hcpos : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
        field_simp
      rw [hsum_full]
  have hcol : ∀ s : Fin σ.length,
      ∑ t : Fin σ.length, ch t s ≤
        ∑ j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), bound s j := by
    intro s
    -- Partition triggering `t` with `s ∈ W(t)` by their trigger index `j`.
    let isAct : Fin σ.length → Bool := fun t =>
      match (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger with
      | none => false
      | some j => decide (t.1 + 1 -
          (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j ≤ s.1 ∧
          s.1 ≤ t.1)
    let decAct : DecidablePred (fun t : Fin σ.length => isAct t = true) :=
      fun t => decEq (isAct t) true
    let active : Finset (Fin σ.length) :=
      @Finset.filter (Fin σ.length) (fun t => isAct t = true) decAct Finset.univ
    have hact_spec : ∀ t, t ∈ active ↔
        ∃ j, (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger = some j ∧
          t.1 + 1 -
            (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j ≤ s.1 ∧
          s.1 ≤ t.1 := by
      intro t
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, isAct]
      cases htrig : (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger with
      | none => simp
      | some j => simp [decide_eq_true_eq]
    have hsum_act : ∑ t : Fin σ.length, ch t s = ∑ t ∈ active, ch t s := by
      symm
      refine Finset.sum_subset (Finset.subset_univ active) fun t _ ht => ?_
      cases htrig : (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger with
      | none => simp [ch, htrig]
      | some j =>
        have hnot : ¬ (t.1 + 1 -
            (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyState.layerCount j ≤ s.1 ∧
            s.1 ≤ t.1) := fun hc =>
          ht ((hact_spec t).2 ⟨j, htrig, hc.1, hc.2⟩)
        dsimp only [ch]
        rw [htrig]
        dsimp only
        split_ifs
        rfl
    rw [hsum_act]
    let trigOf : Fin σ.length → ℕ := fun t =>
      ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).trigger).getD 0
    have hinj : Set.InjOn trigOf (active : Set (Fin σ.length)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      obtain ⟨j₁, htr₁, hs1a, hs1b⟩ := (hact_spec t₁).1 ht₁
      obtain ⟨j₂, htr₂, hs2a, hs2b⟩ := (hact_spec t₂).1 ht₂
      have hj_eq : j₁ = j₂ := by simpa [trigOf, htr₁, htr₂] using heq
      subst hj_eq
      by_contra hne
      exact trigger_windows_disjoint htv t₁.2 t₂.2 (fun h => hne (Fin.ext h))
        htr₁ htr₂ ⟨hs1a, hs1b⟩ ⟨hs2a, hs2b⟩
    have himg_sub : active.image trigOf ⊆
        Finset.range ((tr.stateAt s.1).layers.length + 1) := by
      intro j hj
      obtain ⟨t, ht_act, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨j', htr', hs1, hs2⟩ := (hact_spec t).1 ht_act
      have hjeq : trigOf t = j' := by simp [trigOf, htr']
      rw [hjeq, Finset.mem_range]
      have hw := (trigger_window_spec htv t.2 htr').2.2 s.1 hs1 hs2
      omega
    calc ∑ t ∈ active, ch t s
        ≤ ∑ t ∈ active, bound s (trigOf t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨j, htr, hs1, hs2⟩ := (hact_spec t).1 ht
          have hjeq : trigOf t = j := by simp [trigOf, htr]
          rw [hjeq]
          simp only [ch, htr, hs1, hs2, and_self, ↓reduceIte]
          exact hcharge t s j htr hs1 hs2
      _ = ∑ j ∈ active.image trigOf, bound s j :=
          (Finset.sum_image fun a ha b hb hab => hinj ha hb hab).symm
      _ ≤ ∑ j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), bound s j :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun j _ _ => hbound_nn s j
  calc ∑ t : Fin σ.length, cost t
      ≤ ∑ t : Fin σ.length, ∑ s : Fin σ.length, ch t s := Finset.sum_le_sum fun t _ => hrow t
    _ = ∑ s : Fin σ.length, ∑ t : Fin σ.length, ch t s := Finset.sum_comm
    _ ≤ ∑ s : Fin σ.length,
          ∑ j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), bound s j :=
        Finset.sum_le_sum fun s _ => hcol s

/-- **Section 3.3.2 Amortized Recourse Lemma**: on every valid execution trace of `Sparsifier`,
the total output recourse across `T` updates is at most `8706 * T` (`O(1)` amortized recourse). -/
theorem sparsifier_amortized_recourse_le {k M : ℕ} (hk : 1 ≤ k) {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} {tr : SparsifierTrace V} (htv : TraceValid k M W₀ σ tr) :
    ∑ t : Fin σ.length,
        ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalRec : ℝ) ≤
      8706 * (σ.length : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  let bound : Fin σ.length → ℕ → ℝ := fun s j =>
    272 * (31 / 32 : ℝ) ^ ((tr.stateAt s.1).layers.length - j)
  have hrecon_sum : ∑ t : Fin σ.length,
      ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).reconRec : ℝ) ≤
      ∑ s : Fin σ.length, ∑ j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), bound s j := by
    refine charging_sum_le htv
      (fun t => ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).reconRec : ℝ))
      bound
      (fun s j => by dsimp only [bound]; positivity)
      (fun t hnone => by
        have h0 := ((htv.chain t.1 t.2).2.no_trigger hnone).2.1
        simp [h0])
      (fun t s j htrig hs1 hs2 => ?_)
    have hstep_t := (htv.chain t.1 t.2).2
    have hrec_bound := sparsifier_layer_reconstruct_recourse_le hk hstep_t htrig
    rcases hrec_bound with ⟨_, _, h0⟩ | ⟨hU_ge, hlog_bd⟩
    · rw [h0, Nat.cast_zero, zero_div]
      dsimp only [bound]; positivity
    · set rec := tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)
      set c := rec.lazyState.layerCount j
      have hot := hstep_t.on_trigger j htrig
      have h4c : (rec.lazyState.layerU j).card ≤ 4 * c := hot.2.1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by
        exact_mod_cast (show 0 < c by omega)
      set x : ℝ := ((rec.lazyState.layerU j).card : ℝ) / (k : ℝ)
      have hx_ge12 : (12 : ℝ) ≤ x := by
        rw [le_div_iff₀ hkpos]
        exact_mod_cast (show 12 * k ≤ (rec.lazyState.layerU j).card by omega)
      have hx_pos : 0 < x := by linarith
      have hdiv_c : (rec.reconRec : ℝ) / (c : ℝ) ≤ 544 / Real.sqrt x := by
        have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
        have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
          have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
            Real.log_le_sub_one_of_pos hsqrt_pos
          have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
            have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
            conv_lhs => rw [← hsq, Real.log_pow]
            ring
          linarith
        have hsqrt_le_x : Real.sqrt x ≤ x := by
          have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
          have hge1 : 1 ≤ Real.sqrt x := by
            rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
          nlinarith
        have hnum : (rec.reconRec : ℝ) ≤ (k : ℝ) * (136 * Real.sqrt x) := by
          have h1 : (rec.reconRec : ℝ) ≤ (k : ℝ) * (40 * Real.log x + 56) := hlog_bd
          have h2 : 40 * Real.log x + 56 ≤ 136 * Real.sqrt x := by
            have hge1 : 1 ≤ Real.sqrt x := by
              rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hkpos.le)
        have h4c_r : (k : ℝ) * x ≤ 4 * (c : ℝ) := by
          have h1 : ((rec.lazyState.layerU j).card : ℝ) ≤ 4 * (c : ℝ) := by exact_mod_cast h4c
          have hkx : (k : ℝ) * x = ((rec.lazyState.layerU j).card : ℝ) := by
            dsimp only [x]; field_simp
          linarith
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        rw [div_le_div_iff₀ hc_pos hsqrt_pos]
        nlinarith
      -- Lower bound `x ≥ 4 * (16 / 15)^(L_s - j)` via `trigger_window_spec` and decaying layers.
      have hx_exp : 4 * (16 / 15 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) ≤ x := by
        have hw := (trigger_window_spec htv t.2 htrig).2.2 s.1 hs1 hs2
        have hv_s : (tr.stateAt s.1).Valid k := (htv.stateAt_valid_and_currV s.1 (le_of_lt s.2)).1
        have hv_pre : rec.preState.Valid k := hstep_t.pre_valid
        have hlen_eq : rec.lazyState.layers.length = rec.preState.layers.length := by
          rw [hstep_t.lazy_eq, rec.preState.lazyStep_layers_length]
        have hj_pre : j < rec.preState.layers.length ∨ (rec.preState.layers = [] ∧ j = 0) := by
          rcases hot.1 with hlt | ⟨hnil, rfl⟩
          · exact Or.inl (by omega)
          · have hnil_p : rec.preState.layers = [] := List.eq_nil_of_length_eq_zero (by
              rw [← hlen_eq, hnil]; rfl)
            exact Or.inr ⟨hnil_p, rfl⟩
        have hj_s : j < (tr.stateAt s.1).layers.length ∨
            ((tr.stateAt s.1).layers = [] ∧ j = 0) := by
          rcases hj_pre with hlt | ⟨hnil, rfl⟩
          · exact Or.inl (hw.2.2.2.1 hlt)
          · exact Or.inr ⟨hw.2.2.2.2 hnil, rfl⟩
        -- Compare `|U_j(state s)| ≤ 2 * |U_j^lazy|` via equal `layerOldU j`.
        have hrat_s := (valid_layerU_oldU_ratio hv_s hj_s).1
        have hrat_p := (valid_layerU_oldU_ratio hv_pre hj_pre).2
        have hw_old : (tr.stateAt s.1).layerOldU j = rec.preState.layerOldU j := hw.2.1
        rw [hw_old] at hrat_s
        have hcard_pm1 : (rec.preState.layerU j).card ≤ (rec.lazyState.layerU j).card + 1 := by
          rw [hstep_t.lazy_eq, rec.preState.lazyStep_layerU]
          cases (σ[t.1]) with
          | insert z =>
            rw [applyUpdate_insert]
            exact (Finset.card_le_card (Finset.subset_insert z _)).trans (Nat.le_succ _)
          | delete z =>
            rw [applyUpdate_delete]
            by_cases hz : z ∈ rec.preState.layerU j
            · rw [Finset.card_erase_add_one hz]
            · rw [Finset.erase_eq_of_notMem hz]; omega
        have hUs_le : ((tr.stateAt s.1).layerU j).card ≤ 2 * (rec.lazyState.layerU j).card := by
          omega
        rcases hj_s with hlt_s | ⟨hnil_s, rfl⟩
        · have hne_s : 0 < (tr.stateAt s.1).layers.length := by omega
          have htop_ge : (8 * (k : ℝ)) ≤ ((tr.stateAt s.1).topSet.card : ℝ) := by
            exact_mod_cast (show 8 * k ≤ (tr.stateAt s.1).topSet.card by
              have := hv_s.topSet_card_ge hk hne_s; omega)
          have hdec := (sparsifier_decaying_layers hv_s).2 j (le_of_lt hlt_s)
          have hinv : (15 / 16 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) *
              (16 / 15 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) = 1 := by
            rw [← mul_pow]; norm_num
          have hUs_r : (((tr.stateAt s.1).layerU j).card : ℝ) ≤ 2 * ((k : ℝ) * x) := by
            have h1 : (((tr.stateAt s.1).layerU j).card : ℝ) ≤
                2 * ((rec.lazyState.layerU j).card : ℝ) := by exact_mod_cast hUs_le
            have hkx : (k : ℝ) * x = ((rec.lazyState.layerU j).card : ℝ) := by
              dsimp only [x]; field_simp
            linarith
          have hmul : (8 * (k : ℝ)) * (16 / 15 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) ≤
              2 * ((k : ℝ) * x) := by
            calc (8 * (k : ℝ)) * (16 / 15 : ℝ) ^ ((tr.stateAt s.1).layers.length - j)
                ≤ ((tr.stateAt s.1).topSet.card : ℝ) *
                    (16 / 15 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) :=
                  mul_le_mul_of_nonneg_right htop_ge (by positivity)
              _ ≤ ((15 / 16 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) *
                    (((tr.stateAt s.1).layerU j).card : ℝ)) *
                    (16 / 15 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) :=
                  mul_le_mul_of_nonneg_right hdec (by positivity)
              _ = ((15 / 16 : ℝ) ^ ((tr.stateAt s.1).layers.length - j) *
                    (16 / 15 : ℝ) ^ ((tr.stateAt s.1).layers.length - j)) *
                    (((tr.stateAt s.1).layerU j).card : ℝ) := by ring
              _ = (((tr.stateAt s.1).layerU j).card : ℝ) := by rw [hinv, one_mul]
              _ ≤ 2 * ((k : ℝ) * x) := hUs_r
          nlinarith
        · simp only [hnil_s, List.length_nil, Nat.zero_sub, pow_zero, mul_one]
          linarith
      -- Convert `x ≥ 4 * (16 / 15)^r` into `544 / √x ≤ 272 * (31 / 32)^r`.
      set r := (tr.stateAt s.1).layers.length - j
      have hratio_sq : (32 / 31 : ℝ) ^ 2 ≤ (16 / 15 : ℝ) := by norm_num
      have hpow_le : (32 / 31 : ℝ) ^ (2 * r) ≤ (16 / 15 : ℝ) ^ r := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) hratio_sq r
      have hsqrt_ge : 2 * (32 / 31 : ℝ) ^ r ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by positivity) hx_pos.le]
        calc (2 * (32 / 31 : ℝ) ^ r) ^ 2
            = 4 * ((32 / 31 : ℝ) ^ r) ^ 2 := by ring
          _ = 4 * (32 / 31 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]
          _ ≤ 4 * (16 / 15 : ℝ) ^ r := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
          _ ≤ x := hx_exp
      have hinv_pow : (32 / 31 : ℝ) ^ r * (31 / 32 : ℝ) ^ r = 1 := by
        rw [← mul_pow]; norm_num
      have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
      have hfinal : 544 / Real.sqrt x ≤ 272 * (31 / 32 : ℝ) ^ r := by
        rw [div_le_iff₀ hsqrt_pos]
        calc (544 : ℝ) = 272 * (2 * 1) := by norm_num
          _ = 272 * (2 * ((32 / 31 : ℝ) ^ r * (31 / 32 : ℝ) ^ r)) := by rw [hinv_pow]
          _ = (272 * (31 / 32 : ℝ) ^ r) * (2 * (32 / 31 : ℝ) ^ r) := by ring
          _ ≤ (272 * (31 / 32 : ℝ) ^ r) * Real.sqrt x :=
              mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      exact hdiv_c.trans hfinal
  -- Sum the geometric series `∑_{j=0}^{L} 272 * (31/32)^{L - j} ≤ 272 * 32 = 8704`.
  have hgeom : ∀ L : ℕ,
      ∑ j ∈ Finset.range (L + 1), (272 * (31 / 32 : ℝ) ^ (L - j)) ≤ 8704 := by
    intro L
    have hreidx : ∑ j ∈ Finset.range (L + 1), (272 * (31 / 32 : ℝ) ^ (L - j)) =
        ∑ r ∈ Finset.range (L + 1), (272 * (31 / 32 : ℝ) ^ r) := by
      refine Finset.sum_bij (fun j _ => L - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨L - r, Finset.mem_range.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [hreidx, ← Finset.mul_sum, geom_sum_eq (by norm_num : (31 / 32 : ℝ) ≠ 1)]
    have hpow_nn : (0 : ℝ) ≤ (31 / 32 : ℝ) ^ (L + 1) := by positivity
    have hden : ((31 / 32 : ℝ) ^ (L + 1) - 1) / (31 / 32 - 1) =
        32 * (1 - (31 / 32 : ℝ) ^ (L + 1)) := by ring
    rw [hden]
    linarith
  have hstep_split : ∑ t : Fin σ.length,
      ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalRec : ℝ) ≤
      ∑ t : Fin σ.length,
        ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyRec : ℝ) +
      ∑ t : Fin σ.length,
        ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).reconRec : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    exact_mod_cast (htv.chain t.1 t.2).2.totalRec_le
  have hlazy_sum : ∑ t : Fin σ.length,
      ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyRec : ℝ) ≤ 2 * (σ.length : ℝ) := by
    calc ∑ t : Fin σ.length,
            ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyRec : ℝ)
        ≤ ∑ _t : Fin σ.length, (2 : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact_mod_cast (htv.chain t.1 t.2).2.lazyRec_le
      _ = 2 * (σ.length : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrecon_bd : ∑ s : Fin σ.length,
      ∑ j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), bound s j ≤
      8704 * (σ.length : ℝ) := by
    calc ∑ s : Fin σ.length,
            ∑ j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), bound s j
        ≤ ∑ _s : Fin σ.length, (8704 : ℝ) :=
          Finset.sum_le_sum fun s _ => hgeom (tr.stateAt s.1).layers.length
      _ = 8704 * (σ.length : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- **Section 3.3.3 Amortized Update-Time Lemma**: on every valid execution trace of `Sparsifier`
with active space size `≤ n`, total operational work over `T` updates is at most
`T * ((2 + 16 * M * (2 * k + 1)) * (16 * log(max 1 (n / k)) + 1))`
(`O(k * M * log(n/k))` amortized: `O(k log(n/k))` unboosted for `M = 1`, and
`O(k log(n/k) log n) ≤ O(k log² n)` boosted for `M = Θ(log n)`). -/
theorem sparsifier_amortized_work_le {k M n : ℕ} (hk : 1 ≤ k) {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} {tr : SparsifierTrace V} (htv : TraceValid k M W₀ σ tr)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n) :
    ∑ t : Fin σ.length,
        ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalWork : ℝ) ≤
      (σ.length : ℝ) *
        ((2 + 16 * (M : ℝ) * (2 * (k : ℝ) + 1)) *
          (16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))) + 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  let perLayerWork : ℝ := 16 * (M : ℝ) * (2 * (k : ℝ) + 1)
  have hrecon_sum : ∑ t : Fin σ.length,
      ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).reconWork : ℝ) ≤
      ∑ s : Fin σ.length,
        ∑ _j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), perLayerWork := by
    refine charging_sum_le htv
      (fun t => ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).reconWork : ℝ))
      (fun _ _ => perLayerWork)
      (fun _ _ => by dsimp only [perLayerWork]; positivity)
      (fun t hnone => by
        have h0 := ((htv.chain t.1 t.2).2.no_trigger hnone).2.2
        simp [h0])
      (fun t _ j htrig _ _ => ?_)
    set rec := tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)
    have hot := (htv.chain t.1 t.2).2.on_trigger j htrig
    have h4c : (rec.lazyState.layerU j).card ≤ 4 * rec.lazyState.layerCount j := hot.2.1
    have hw := hot.2.2.2.2.2.1
    by_cases hU0 : (rec.lazyState.layerU j).card = 0
    · rw [hU0, mul_zero] at hw
      have hw0 : rec.reconWork = 0 := Nat.eq_zero_of_le_zero hw
      rw [hw0, Nat.cast_zero, zero_div]
      dsimp only [perLayerWork]; positivity
    · have hcpos : (0 : ℝ) < (rec.lazyState.layerCount j : ℝ) := by
        exact_mod_cast (show 0 < rec.lazyState.layerCount j by omega)
      rw [div_le_iff₀ hcpos]
      have hw_r : (rec.reconWork : ℝ) ≤
          4 * (M : ℝ) * (2 * (k : ℝ) + 1) * ((rec.lazyState.layerU j).card : ℝ) := by
        exact_mod_cast hw
      have h4c_r : ((rec.lazyState.layerU j).card : ℝ) ≤
          4 * (rec.lazyState.layerCount j : ℝ) := by exact_mod_cast h4c
      have hnn : (0 : ℝ) ≤ 4 * (M : ℝ) * (2 * (k : ℝ) + 1) := by positivity
      calc (rec.reconWork : ℝ)
          ≤ 4 * (M : ℝ) * (2 * (k : ℝ) + 1) * ((rec.lazyState.layerU j).card : ℝ) := hw_r
        _ ≤ 4 * (M : ℝ) * (2 * (k : ℝ) + 1) * (4 * (rec.lazyState.layerCount j : ℝ)) :=
            mul_le_mul_of_nonneg_left h4c_r hnn
        _ = perLayerWork * (rec.lazyState.layerCount j : ℝ) := by dsimp only [perLayerWork]; ring
  have hdepth_le : ∀ s : Fin σ.length,
      ((tr.stateAt s.1).layers.length : ℝ) ≤ 16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))) := by
    intro s
    obtain ⟨hv_s, hcv_s⟩ := htv.stateAt_valid_and_currV s.1 (le_of_lt s.2)
    have hlog := (sparsifier_size_guarantee hk hv_s).2.1
    have hcard_le : ((tr.stateAt s.1).currV.card : ℝ) ≤ (n : ℝ) := by
      rw [hcv_s]; exact_mod_cast hn s.1 (le_of_lt s.2)
    have hdiv_le : ((tr.stateAt s.1).currV.card : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right hcard_le hkpos.le
    have hmax_le : max 1 (((tr.stateAt s.1).currV.card : ℝ) / (k : ℝ)) ≤
        max 1 ((n : ℝ) / (k : ℝ)) := max_le_max_left 1 hdiv_le
    have hlog_mono : Real.log (max 1 (((tr.stateAt s.1).currV.card : ℝ) / (k : ℝ))) ≤
        Real.log (max 1 ((n : ℝ) / (k : ℝ))) :=
      Real.log_le_log (by positivity) hmax_le
    linarith
  have htotal_split : ∑ t : Fin σ.length,
      ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalWork : ℝ) =
      ∑ t : Fin σ.length,
        ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).lazyWork : ℝ) +
      ∑ t : Fin σ.length,
        ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).reconWork : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact_mod_cast (htv.chain t.1 t.2).2.totalWork_eq
  have hlazy_sum : ∑ s : Fin σ.length,
      ((tr.steps[s.1]'(by rw [htv.steps_len]; exact s.2)).lazyWork : ℝ) =
      ∑ s : Fin σ.length, 2 * (((tr.stateAt s.1).layers.length : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨hpre, hstep⟩ := htv.chain s.1 s.2
    rw [hstep.lazyWork_eq, hpre]
    change ((2 * ((tr.stateAt s.1).layers.length + 1) : ℕ) : ℝ) = _
    push_cast; rfl
  have hrecon_eq : ∑ s : Fin σ.length,
      ∑ _j ∈ Finset.range ((tr.stateAt s.1).layers.length + 1), perLayerWork =
      ∑ s : Fin σ.length, perLayerWork * (((tr.stateAt s.1).layers.length : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [htotal_split, hlazy_sum]
  calc ∑ s : Fin σ.length, 2 * (((tr.stateAt s.1).layers.length : ℝ) + 1) +
        ∑ t : Fin σ.length,
          ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).reconWork : ℝ)
      ≤ ∑ s : Fin σ.length, 2 * (((tr.stateAt s.1).layers.length : ℝ) + 1) +
        ∑ s : Fin σ.length, perLayerWork * (((tr.stateAt s.1).layers.length : ℝ) + 1) := by
          linarith [hrecon_sum, hrecon_eq]
    _ = ∑ s : Fin σ.length, (2 + perLayerWork) * (((tr.stateAt s.1).layers.length : ℝ) + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ _s : Fin σ.length,
          (2 + perLayerWork) * (16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))) + 1) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hnn : 0 ≤ 2 + perLayerWork := by dsimp only [perLayerWork]; positivity
          exact mul_le_mul_of_nonneg_left (by linarith [hdepth_le s]) hnn
    _ = (σ.length : ℝ) *
          ((2 + perLayerWork) * (16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))) + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- **Lemma `cor:guarantee-of-sparsifier`** (Section 3.2): `Sparsifier` maintains a
`(4, O(log(n/k)))`-sparsifier whose `4`-approximation holds simultaneously across all `T + 1`
steps w.h.p. (failure probability `≤ (T + 1) * natLog43 k n * (1 - p₀)^M`), with constant
amortized recourse (`≤ 8706`) and `O(k * M * log(n/k))` amortized update time (`O(k log(n/k))`
for `M = 1`, `O(k log(n/k) log n) ≤ O(k log² n)` for `M = Θ(log n)`). -/
theorem corollary_guarantee_of_sparsifier {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n) :
    (∀ tr (htr : tr ∈ (runSparsifierPMF k M hM W₀ σ).support),
      (∀ t ≤ σ.length,
        (tr.stateAt t).outputU ⊆ spaceAt W₀ σ t ∧
        (((tr.stateAt t).layers.length : ℝ) ≤ 16 * Real.log (max 1 ((n : ℝ) / (k : ℝ)))) ∧
        (tr.stateAt t).outputU.card ≤ 2 * k * (tr.stateAt t).layers.length + 39 * k) ∧
      (∑ t : Fin σ.length,
          ((tr.steps[t.1]'(by
            have htv := runSparsifierPMF_traceValid hk hM hvalid htr
            rw [htv.steps_len]; exact t.2)).totalRec : ℝ) ≤ 8706 * (σ.length : ℝ)) ∧
      (∑ t : Fin σ.length,
          ((tr.steps[t.1]'(by
            have htv := runSparsifierPMF_traceValid hk hM hvalid htr
            rw [htv.steps_len]; exact t.2)).totalWork : ℝ) ≤
        (σ.length : ℝ) *
          ((2 + 16 * (M : ℝ) * (2 * (k : ℝ) + 1)) *
            (16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))) + 1)))) ∧
    ((runSparsifierPMF k M hM W₀ σ).toOuterMeasure
      {tr | ¬ (∀ t ≤ σ.length,
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          4 * optKCenter k (spaceAt W₀ σ t))}).toReal ≤
      (((σ.length + 1) * natLog43 k n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  refine ⟨fun tr htr => ?_, ?_⟩
  · have htv := runSparsifierPMF_traceValid hk hM hvalid htr
    refine ⟨fun t ht => ?_, sparsifier_amortized_recourse_le hk htv,
      sparsifier_amortized_work_le hk htv hn⟩
    obtain ⟨hv_t, hcv_t⟩ := htv.stateAt_valid_and_currV t ht
    obtain ⟨_, hlog, hcard⟩ := sparsifier_size_guarantee hk hv_t
    have hsub : (tr.stateAt t).outputU ⊆ spaceAt W₀ σ t := hcv_t ▸ hv_t.outputU_subset
    have hcard_le : ((tr.stateAt t).currV.card : ℝ) ≤ (n : ℝ) := by
      rw [hcv_t]; exact_mod_cast hn t ht
    have hlog_n : ((tr.stateAt t).layers.length : ℝ) ≤
        16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))) := by
      have hmax_le : max 1 (((tr.stateAt t).currV.card : ℝ) / (k : ℝ)) ≤
          max 1 ((n : ℝ) / (k : ℝ)) :=
        max_le_max_left 1 (div_le_div_of_nonneg_right hcard_le hkpos.le)
      have hlog_m := Real.log_le_log (by positivity) hmax_le
      linarith
    exact ⟨hsub, hlog_n, hcard⟩
  · have hsub : {tr : SparsifierTrace V | ¬ (∀ t ≤ σ.length,
          clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
            4 * optKCenter k (spaceAt W₀ σ t))} ⊆
        {tr | ¬ (∀ t ≤ σ.length,
          clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
            2 * (muCover k 1 (spaceAt W₀ σ t) : ℝ≥0∞) ∧
          clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
            4 * optKCenter k (spaceAt W₀ σ t))} := by
      intro tr hbad hall; exact hbad fun t ht => (hall t ht).2
    have hmono := ENNReal.toReal_mono
      (Cslib.Probability.PMF.toOuterMeasure_ne_top (runSparsifierPMF k M hM W₀ σ) _)
      (MeasureTheory.OuterMeasure.mono (runSparsifierPMF k M hM W₀ σ).toOuterMeasure hsub)
    exact hmono.trans (sparsifier_approx_whp hk hM hvalid hn)

end ChargingAndAmortizedBounds

section TheoremResult2

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- Batch expected recourse of `Dynk` between any two active subsets `A, B ⊆ U`: at most
`8 * |A ∆ B|`. -/
theorem dynKCenterOutput_batch_recourse_le {dMin dMax : ℝ≥0} {U A B : Finset V} {k τ : ℕ}
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hb : HasBoundedDistances U dMin dMax)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (htop : dMax ≤ levelLambda dMin τ) :
    avgPermTuple U τ (fun π =>
      ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ)) ≤
      8 * ((A ∆ B).card : ℝ) := by
  induction hd : (A ∆ B).card generalizing A with
  | zero =>
    have hAB : A = B := symmDiff_eq_bot.1 (Finset.card_eq_zero.1 hd)
    subst hAB
    have hzero : avgPermTuple U τ (fun π =>
        ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π A).card : ℝ)) = 0 := by
      rw [← avgPermTuple_const U τ 0]
      refine avgPermTuple_congr fun π _ => by simp
    rw [hzero]; norm_num
  | succ r ih =>
    have hne : (A ∆ B).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx⟩ := hne
    let C : Finset V := if x ∈ A then A.erase x else insert x A
    have hCU : C ⊆ U := by
      dsimp only [C]
      split_ifs with hxA
      · exact (Finset.erase_subset x A).trans hAU
      · have hxB : x ∈ B := by
          rcases Finset.mem_symmDiff.1 hx with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hxA
          · exact h
        exact Finset.insert_subset (hBU hxB) hAU
    have hAC : (A ∆ C).card ≤ 1 := by
      have hsub : A ∆ C ⊆ {x} := by
        intro z hz
        dsimp only [C] at hz
        split_ifs at hz with hxA
        · rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_contra hzx
            exact h2 (Finset.mem_erase.2 ⟨fun h => hzx (Finset.mem_singleton.2 h), h1⟩)
          · exact absurd (Finset.mem_of_mem_erase h1) h2
        · rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (Finset.mem_insert_of_mem h1) h2
          · rcases Finset.mem_insert.1 h1 with rfl | h1'
            · exact Finset.mem_singleton_self z
            · exact absurd h1' h2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hCB_eq : C ∆ B = (A ∆ B).erase x := by
      ext z
      dsimp only [C]
      by_cases hzx : z = x
      · subst hzx
        split_ifs with hxA
        · have hxB : z ∉ B := by
            rcases Finset.mem_symmDiff.1 hx with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd hxA h
          simp [Finset.mem_symmDiff, hxB]
        · have hxB : z ∈ B := by
            rcases Finset.mem_symmDiff.1 hx with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hxA
            · exact h
          simp [Finset.mem_symmDiff, hxB]
      · split_ifs <;> simp [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert, hzx]
    have hCB_card : (C ∆ B).card = r := by
      rw [hCB_eq, Finset.card_erase_of_mem hx]; omega
    have hbA : HasBoundedDistances A dMin dMax :=
      ⟨hb.dMin_pos, hb.dMin_le_dMax,
       fun x hx y hy hne => hb.dMin_le x (hAU hx) y (hAU hy) hne,
       fun x hx y hy => hb.le_dMax x (hAU hx) y (hAU hy)⟩
    have hbC : HasBoundedDistances C dMin dMax :=
      ⟨hb.dMin_pos, hb.dMin_le_dMax,
       fun x hx y hy hne => hb.dMin_le x (hCU hx) y (hCU hy) hne,
       fun x hx y hy => hb.le_dMax x (hCU hx) y (hCU hy)⟩
    have hstep1 := lem_exp_delta_S_bound hAU hCU hbA hbC hτ hk htop hAC
    have hstep2 := ih hCU hCB_card
    have htri : ∀ π : Fin τ → List V, IsPermTuple U π →
        ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B).card : ℝ) ≤
          ((dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π C).card : ℝ) +
          ((dynKCenterOutput dMin k π C ∆ dynKCenterOutput dMin k π B).card : ℝ) := by
      intro π _
      have hsub : dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π B ⊆
          (dynKCenterOutput dMin k π A ∆ dynKCenterOutput dMin k π C) ∪
          (dynKCenterOutput dMin k π C ∆ dynKCenterOutput dMin k π B) := by
        intro z hz
        simp only [Finset.mem_union, Finset.mem_symmDiff] at hz ⊢
        by_cases hm : z ∈ dynKCenterOutput dMin k π C <;> tauto
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle := avgPermTuple_mono htri
    rw [avgPermTuple_add] at hle
    have hr_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
    rw [hr_cast]
    linarith

/-- **Theorem 1.2 (`thm:result2` / `thm:informal`)**: Composing `Sparsifier` (`runSparsifierPMF`)
with `Dynk` (`DynKCenter`) on any valid dynamic update sequence `σ` (`T = σ.length`) with bounded
distances `0 < dMin ≤ dMax` on `U_univ = updateUniverse W₀ σ` and active size `|V^(t)| ≤ n`
yields a fully dynamic `k`-center algorithm with:
1. **20-approximation w.h.p.** across all `T + 1` steps simultaneously (failure probability
   `≤ (T + 1) * natLog43 k n * (1 - almostCoverSuccessProb)^M`, which is `≤ N^{-c}` for
   `M = Θ(log N)`);
2. **Constant expected amortized recourse** (`≤ 69648` per update on every sparsifier sample path);
3. **Near-optimal expected amortized update time** `O(k log(n/k) (M + log Δ))` — in particular
   `O(k log² n log Δ) ≤ O(k log⁵ n log Δ)` when `M = Θ(log n)`. -/
theorem theorem_result2 {W₀ : Finset V} {σ : List (DynamicUpdate V)}
    (hvalid : ValidUpdateSeq W₀ σ) {dMin dMax : ℝ≥0}
    (hb : HasBoundedDistances (updateUniverse W₀ σ) dMin dMax)
    {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n) :
    let U_univ := updateUniverse W₀ σ
    let τ := tauOfBounds dMin dMax
    let L_max := Nat.floor (16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))))
    let m_max := 2 * k * L_max + 39 * k
    -- (1) 20-approximation simultaneously across all steps and permutations w.h.p.
    ((runSparsifierPMF k M hM W₀ σ).toOuterMeasure
      {tr | ¬ (∀ t ≤ σ.length, ∀ π : Fin τ → List V, IsPermTuple U_univ π →
        let S := dynKCenterOutput dMin k π (tr.stateAt t).outputU
        S ⊆ spaceAt W₀ σ t ∧ S.card ≤ k ∧
        clusterCost S (spaceAt W₀ σ t) ≤ 20 * optKCenter k (spaceAt W₀ σ t))}).toReal ≤
      (((σ.length + 1) * natLog43 k n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M ∧
    -- (2) Constant expected amortized recourse and (3) near-optimal expected amortized update time
    -- on every sparsifier trace in the support.
    (∀ tr (htr : tr ∈ (runSparsifierPMF k M hM W₀ σ).support),
      (∑ t : Fin σ.length,
        avgPermTuple U_univ τ (fun π =>
          ((dynKCenterOutput dMin k π (tr.stateAt t.1).outputU ∆
            dynKCenterOutput dMin k π (tr.stateAt (t.1 + 1)).outputU).card : ℝ))) ≤
        69648 * (σ.length : ℝ) ∧
      (∑ t : Fin σ.length,
        (((tr.steps[t.1]'(by
          have htv := runSparsifierPMF_traceValid hk hM hvalid htr
          rw [htv.steps_len]; exact t.2)).totalWork : ℝ) +
         avgPermTuple U_univ τ (fun π =>
          ((dynKCenterStepWork dMin π (tr.stateAt t.1).outputU
              (tr.stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ)))) ≤
        (σ.length : ℝ) *
          ((2 + 16 * (M : ℝ) * (2 * (k : ℝ) + 1)) *
            (16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))) + 1) +
           8706 * (9 * ((m_max : ℝ) + 1) * (τ : ℝ)))) := by
  set U_univ := updateUniverse W₀ σ
  set τ := tauOfBounds dMin dMax
  set L_max := Nat.floor (16 * Real.log (max 1 ((n : ℝ) / (k : ℝ))))
  set m_max := 2 * k * L_max + 39 * k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hτ : 1 ≤ τ := le_trans (by norm_num : 1 ≤ 2) (two_le_tauOfBounds dMin dMax)
  have htop : dMax ≤ levelLambda dMin τ := dMax_le_levelLambda_tauOfBounds hb.dMin_pos
  have hcor := corollary_guarantee_of_sparsifier hk hM hvalid hn
  refine ⟨?_, fun tr htr => ?_⟩
  · -- Part 1: 20-approximation w.h.p. via `black_box_sparsification_approx` (`4 + 2 * 8 = 20`).
    let E20 : Set (SparsifierTrace V) :=
      {tr | ¬ (∀ t ≤ σ.length, ∀ π : Fin τ → List V, IsPermTuple U_univ π →
        let S := dynKCenterOutput dMin k π (tr.stateAt t).outputU
        S ⊆ spaceAt W₀ σ t ∧ S.card ≤ k ∧
        clusterCost S (spaceAt W₀ σ t) ≤ 20 * optKCenter k (spaceAt W₀ σ t))}
    let E4 : Set (SparsifierTrace V) :=
      {tr | ¬ (∀ t ≤ σ.length,
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          4 * optKCenter k (spaceAt W₀ σ t))}
    have hle : (runSparsifierPMF k M hM W₀ σ).toOuterMeasure E20 ≤
        (runSparsifierPMF k M hM W₀ σ).toOuterMeasure E4 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_le_tsum fun tr => ?_
      by_cases h0 : (runSparsifierPMF k M hM W₀ σ) tr = 0
      · simp [h0]
      · have hsupp : tr ∈ (runSparsifierPMF k M hM W₀ σ).support :=
          (PMF.mem_support_iff _ tr).2 h0
        have htv := runSparsifierPMF_traceValid hk hM hvalid hsupp
        by_cases htrE : tr ∈ E20
        · have htr4 : tr ∈ E4 := by
            intro h4
            apply htrE
            intro t ht π hπ
            obtain ⟨hv_t, hcv_t⟩ := htv.stateAt_valid_and_currV t ht
            set Ut := (tr.stateAt t).outputU
            have hUt_sub_Vt : Ut ⊆ spaceAt W₀ σ t := hcv_t ▸ hv_t.outputU_subset
            have hUt_sub_U : Ut ⊆ U_univ :=
              hUt_sub_Vt.trans (subset_updateUniverse_of_step W₀ σ t)
            have hb_Ut : HasBoundedDistances Ut dMin dMax :=
              ⟨hb.dMin_pos, hb.dMin_le_dMax,
               fun x hx y hy hne => hb.dMin_le x (hUt_sub_U hx) y (hUt_sub_U hy) hne,
               fun x hx y hy => hb.le_dMax x (hUt_sub_U hx) y (hUt_sub_U hy)⟩
            have hS_sub_Ut : dynKCenterOutput dMin k π Ut ⊆ Ut :=
              dynKCenterOutput_subset dMin k π Ut
            have hS_card : (dynKCenterOutput dMin k π Ut).card ≤ k :=
              dynKCenterOutput_card_le dMin k π Ut
                ((card_dynMISLevel_top_le_one hb_Ut hτ htop π).trans hk)
            have hS_8 := dynKCenterOutput_eight_approx hUt_sub_U hb_Ut hτ hk htop hπ
            have h20 := black_box_sparsification_approx (αS := 4) (αA := 8) hk hUt_sub_Vt
              (by simpa using h4 t ht) (by simpa using hS_8)
            have h20_eq : ((4 + 2 * 8 : ℝ≥0) : ℝ≥0∞) = (20 : ℝ≥0∞) := by norm_num
            rw [h20_eq] at h20
            exact ⟨hS_sub_Ut.trans hUt_sub_Vt, hS_card, h20⟩
          rw [Set.indicator_of_mem htrE, Set.indicator_of_mem htr4]
        · rw [Set.indicator_of_notMem htrE, mul_zero]
          exact bot_le
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle).trans hcor.2
  · -- Parts 2 & 3: expected amortized recourse and expected amortized update time on `tr`.
    have htv := runSparsifierPMF_traceValid hk hM hvalid htr
    obtain ⟨hsize_all, hrec_S, hwork_S⟩ := hcor.1 tr htr
    have hUt_sub_U : ∀ t ≤ σ.length, (tr.stateAt t).outputU ⊆ U_univ := fun t ht =>
      (hsize_all t ht).1.trans (subset_updateUniverse_of_step W₀ σ t)
    have hUt_card_le : ∀ t ≤ σ.length, (tr.stateAt t).outputU.card ≤ m_max := fun t ht => by
      obtain ⟨_, hlog_t, hcard_t⟩ := hsize_all t ht
      have hL_le : (tr.stateAt t).layers.length ≤ L_max := Nat.le_floor hlog_t
      have hmul : 2 * k * (tr.stateAt t).layers.length ≤ 2 * k * L_max :=
        Nat.mul_le_mul_left (2 * k) hL_le
      dsimp only [m_max]
      omega
    have hsym_eq : ∀ t : Fin σ.length,
        ((tr.stateAt t.1).outputU ∆ (tr.stateAt (t.1 + 1)).outputU).card =
          (tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalRec := by
      intro t
      have htlen : t.1 < tr.steps.length := by rw [htv.steps_len]; exact t.2
      obtain ⟨hpre, hstep⟩ := htv.chain t.1 t.2
      have hpost : tr.stateAt (t.1 + 1) = (tr.steps[t.1]'htlen).postState :=
        tr.stateAt_succ_of_lt htlen
      rw [← hpre, hpost]
      exact hstep.totalRec_eq.symm
    refine ⟨?_, ?_⟩
    · calc ∑ t : Fin σ.length,
            avgPermTuple U_univ τ (fun π =>
              ((dynKCenterOutput dMin k π (tr.stateAt t.1).outputU ∆
                dynKCenterOutput dMin k π (tr.stateAt (t.1 + 1)).outputU).card : ℝ))
          ≤ ∑ t : Fin σ.length,
              8 * (((tr.stateAt t.1).outputU ∆ (tr.stateAt (t.1 + 1)).outputU).card : ℝ) := by
            refine Finset.sum_le_sum fun t _ =>
              dynKCenterOutput_batch_recourse_le (hUt_sub_U t.1 (le_of_lt t.2))
                (hUt_sub_U (t.1 + 1) t.2) hb hτ hk htop
        _ = 8 * ∑ t : Fin σ.length,
              (((tr.stateAt t.1).outputU ∆ (tr.stateAt (t.1 + 1)).outputU).card : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ 8 * (8706 * (σ.length : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hcongr : ∑ t : Fin σ.length,
                (((tr.stateAt t.1).outputU ∆ (tr.stateAt (t.1 + 1)).outputU).card : ℝ) =
                ∑ t : Fin σ.length,
                  ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalRec : ℝ) := by
              refine Finset.sum_congr rfl fun t _ => by rw [hsym_eq t]
            rw [hcongr]
            exact hrec_S
        _ = 69648 * (σ.length : ℝ) := by ring
    · rw [Finset.sum_add_distrib]
      have hdyn_work : ∑ t : Fin σ.length,
          avgPermTuple U_univ τ (fun π =>
            ((dynKCenterStepWork dMin π (tr.stateAt t.1).outputU
                (tr.stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ)) ≤
          (σ.length : ℝ) * (8706 * (9 * ((m_max : ℝ) + 1) * (τ : ℝ))) := by
        calc ∑ t : Fin σ.length,
              avgPermTuple U_univ τ (fun π =>
                ((dynKCenterStepWork dMin π (tr.stateAt t.1).outputU
                    (tr.stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ))
            ≤ ∑ t : Fin σ.length,
                9 * ((m_max : ℝ) + 1) * (τ : ℝ) *
                  (((tr.stateAt t.1).outputU ∆ (tr.stateAt (t.1 + 1)).outputU).card : ℝ) := by
              refine Finset.sum_le_sum fun t _ =>
                dynKCenterStepWork_expected_le dMin (hUt_sub_U t.1 (le_of_lt t.2))
                  (hUt_sub_U (t.1 + 1) t.2) (hUt_card_le t.1 (le_of_lt t.2))
                  (hUt_card_le (t.1 + 1) t.2)
          _ = (9 * ((m_max : ℝ) + 1) * (τ : ℝ)) *
                ∑ t : Fin σ.length,
                  (((tr.stateAt t.1).outputU ∆ (tr.stateAt (t.1 + 1)).outputU).card : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ (9 * ((m_max : ℝ) + 1) * (τ : ℝ)) * (8706 * (σ.length : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcongr : ∑ t : Fin σ.length,
                  (((tr.stateAt t.1).outputU ∆ (tr.stateAt (t.1 + 1)).outputU).card : ℝ) =
                  ∑ t : Fin σ.length,
                    ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalRec : ℝ) := by
                refine Finset.sum_congr rfl fun t _ => by rw [hsym_eq t]
              rw [hcongr]
              exact hrec_S
          _ = (σ.length : ℝ) * (8706 * (9 * ((m_max : ℝ) + 1) * (τ : ℝ))) := by ring
      linarith [hwork_S, hdyn_work]

end TheoremResult2

end Papers.arxiv_2410_11470
