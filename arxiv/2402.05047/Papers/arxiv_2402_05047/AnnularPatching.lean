module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Yu, "On the log-hyperconvexity
   index of pseudoconvex Hölder domains in C^n", arXiv:2402.05047,
   https://arxiv.org/abs/2402.05047. Original paper copyright (c) 2025 Tianlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied. See
   Papers/arxiv_2402_05047/README.md. -/

public import PaperLib.Analysis.SeveralComplexVariables.Hyperconvexity.LocalGluing

import Mathlib.Analysis.Convex.Deriv

/-!
# Countable-Annulus Plurisubharmonic Patching and Exponential Helpers

This module develops the countable-collar plurisubharmonic maximum-patching engine, interior
constant truncation gluing, and monotonicity of `Real.log (x + c) / Real.log x` from Section 2
of Tianlong Yu,
*On the log-hyperconvexity index of pseudoconvex Hölder domains in $\mathbb{C}^n$*
(`arXiv:2402.05047`):

1. **Countable-annulus patching (`annularMaxPatch`)**: takes finite maxima
   $\max_{0 \le j \le m} f_j(z)$ on annuli $\{z \in W \mid s_{m+1} \le d(z) < s_m\}$ whenever
   $f_{m+1} < f_m$ along the transition levels $d = s_{m+1}$, yielding continuity and
   plurisubharmonicity on boundary collars and full open domains.
2. **Interior constant truncation (`collarConstantGlue`)**: extends a negative continuous
   plurisubharmonic collar function globally to `W` via `max (u z) (-K)` across an interior shell.
3. **Logarithmic ratio monotonicity (`log_add_div_log_le_of_le`)**: establishes monotonicity of
   $x \mapsto \frac{\log(x + c)}{\log x}$ for $c > 0$, $x > 0$, $x + c < e^{-1}$.

## Main declarations

* `Papers.arxiv_2402_05047.annularMaxPatch`, `Papers.arxiv_2402_05047.annularMaxPatch_def`,
  `Papers.arxiv_2402_05047.annularMaxPatch_eq_sup'_of_mem_Ico`,
  `Papers.arxiv_2402_05047.isPlurisubharmonicOn_annularMaxPatch_collar`,
  `Papers.arxiv_2402_05047.isPlurisubharmonicOn_annularMaxPatch`: countable-annulus
  plurisubharmonic maximum patching on boundary collars and full open domains.
* `Papers.arxiv_2402_05047.collarConstantGlue`,
  `Papers.arxiv_2402_05047.collarConstantGlue_def`,
  `Papers.arxiv_2402_05047.isPlurisubharmonicOn_collarConstantGlue`: global extension of negative
  collar plurisubharmonic functions by interior constant truncation.
* `Papers.arxiv_2402_05047.log_add_div_log_le_of_le`: monotonicity of
  $x \mapsto \log(x + c) / \log x$.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`), Section 2:
  - lines 98–111, 208–220: `annularMaxPatch`, `isPlurisubharmonicOn_annularMaxPatch_collar`,
    `isPlurisubharmonicOn_annularMaxPatch`, `collarConstantGlue`,
    `isPlurisubharmonicOn_collarConstantGlue`.
  - lines 129–130: `log_add_div_log_le_of_le`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2402_05047

/-! ### Countable-collar plurisubharmonic max-patching and interior constant gluing -/

section AnnularPatchingDefs

variable {V : Type*}

/-- Piecewise finite maximum across countable level-set annuli `{z | s (m + 1) ≤ d z < s m}`,
evaluating to `max_{0 ≤ j ≤ m} f j z` at the least index `m` with `s (m + 1) ≤ d z`, and `0` when
no such index exists. -/
noncomputable def annularMaxPatch (d : V → ℝ) (s : ℕ → ℝ) (f : ℕ → V → ℝ) (z : V) : ℝ := by
  classical exact
    if h : ∃ m : ℕ, s (m + 1) ≤ d z then
      (Finset.range (Nat.find h + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f j z)
    else 0

/-- Explicit unfolding of `annularMaxPatch`. -/
theorem annularMaxPatch_def (d : V → ℝ) (s : ℕ → ℝ) (f : ℕ → V → ℝ) (z : V)
    [Decidable (∃ m : ℕ, s (m + 1) ≤ d z)] [DecidablePred fun m : ℕ ↦ s (m + 1) ≤ d z] :
    annularMaxPatch d s f z =
      if h : ∃ m : ℕ, s (m + 1) ≤ d z then
        (Finset.range (Nat.find h + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f j z)
      else 0 := by
  unfold annularMaxPatch
  split_ifs with h
  · have heq : @Nat.find _ (Classical.decPred _) h = Nat.find h :=
      le_antisymm
        (@Nat.find_min' _ (Classical.decPred _) h _ (Nat.find_spec h))
        (Nat.find_min' h (@Nat.find_spec _ (Classical.decPred _) h))
    congr!
  · rfl

@[simp, grind =]
theorem annularMaxPatch_of_not_exists {d : V → ℝ} {s : ℕ → ℝ} (f : ℕ → V → ℝ) {z : V}
    (hz : ¬ ∃ m : ℕ, s (m + 1) ≤ d z) :
    annularMaxPatch d s f z = 0 := by
  classical
  rw [annularMaxPatch_def]
  simp only [hz, ↓reduceDIte]

@[simp, grind =]
theorem annularMaxPatch_of_le_one {d : V → ℝ} {s : ℕ → ℝ} (f : ℕ → V → ℝ) {z : V}
    (hz : s 1 ≤ d z) :
    annularMaxPatch d s f z = f 0 z := by
  classical
  rw [annularMaxPatch_def]
  have hex : ∃ m : ℕ, s (m + 1) ≤ d z := ⟨0, hz⟩
  have hfind : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hz)
  simp only [hex, ↓reduceDIte, hfind]
  simp

/-- On the `m`-th annulus `s (m + 1) ≤ d z < s m` of an antitone sequence `s`,
`annularMaxPatch d s f z` equals `max_{0 ≤ j ≤ m} f j z`. -/
theorem annularMaxPatch_eq_sup'_of_mem_Ico {d : V → ℝ} {s : ℕ → ℝ} (hs : Antitone s)
    (f : ℕ → V → ℝ) {z : V} {m : ℕ} (hlo : s (m + 1) ≤ d z) (hhi : d z < s m) :
    annularMaxPatch d s f z =
      (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f j z) := by
  classical
  rw [annularMaxPatch_def]
  have hex : ∃ k : ℕ, s (k + 1) ≤ d z := ⟨m, hlo⟩
  have hfind : Nat.find hex = m := by
    refine le_antisymm (Nat.find_min' hex hlo) ?_
    by_contra! hlt
    have hle : s m ≤ s (Nat.find hex + 1) := hs (Nat.succ_le_of_lt hlt)
    linarith [Nat.find_spec hex]
  simp only [hex, ↓reduceDIte, hfind]

/-- Pointwise lower bound `f j z ≤ annularMaxPatch d s f z` for `j ≤ m` on
`s (m + 1) ≤ d z < s m`. -/
theorem le_annularMaxPatch_of_mem_Ico {d : V → ℝ} {s : ℕ → ℝ} (hs : Antitone s)
    (f : ℕ → V → ℝ) {z : V} {j m : ℕ} (hj : j ≤ m) (hlo : s (m + 1) ≤ d z) (hhi : d z < s m) :
    f j z ≤ annularMaxPatch d s f z := by
  rw [annularMaxPatch_eq_sup'_of_mem_Ico hs f hlo hhi]
  exact Finset.le_sup' (fun k ↦ f k z) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- Pointwise upper bound `annularMaxPatch d s f z ≤ B` on `s (m + 1) ≤ d z < s m` when `f j z ≤ B`
for all `j ≤ m`. -/
theorem annularMaxPatch_le_of_mem_Ico {d : V → ℝ} {s : ℕ → ℝ} (hs : Antitone s)
    {f : ℕ → V → ℝ} {z : V} {m : ℕ} {B : ℝ} (hlo : s (m + 1) ≤ d z) (hhi : d z < s m)
    (hle : ∀ j ≤ m, f j z ≤ B) :
    annularMaxPatch d s f z ≤ B := by
  rw [annularMaxPatch_eq_sup'_of_mem_Ico hs f hlo hhi]
  exact Finset.sup'_le Finset.nonempty_range_add_one (fun j ↦ f j z) fun j hj ↦
    hle j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- Interior constant truncation extending a boundary-collar function `u` by `max (u z) (-K)` on
`{z | d z < δ₀}` and `-K` on `{z | δ₀ ≤ d z}`. -/
noncomputable def collarConstantGlue (d : V → ℝ) (δ₀ K : ℝ) (u : V → ℝ) (z : V) : ℝ := by
  classical exact if d z < δ₀ then max (u z) (-K) else -K

/-- Explicit unfolding of `collarConstantGlue`. -/
theorem collarConstantGlue_def (d : V → ℝ) (δ₀ K : ℝ) (u : V → ℝ) (z : V)
    [Decidable (d z < δ₀)] :
    collarConstantGlue d δ₀ K u z = if d z < δ₀ then max (u z) (-K) else -K := by
  unfold collarConstantGlue
  split_ifs <;> rfl

@[simp, grind =]
theorem collarConstantGlue_of_lt {d : V → ℝ} {δ₀ : ℝ} (K : ℝ) (u : V → ℝ) {z : V}
    (hz : d z < δ₀) :
    collarConstantGlue d δ₀ K u z = max (u z) (-K) := by
  classical
  rw [collarConstantGlue_def]
  simp only [hz, ↓reduceIte]

@[simp, grind =]
theorem collarConstantGlue_of_not_lt {d : V → ℝ} {δ₀ : ℝ} (K : ℝ) (u : V → ℝ) {z : V}
    (hz : ¬ d z < δ₀) :
    collarConstantGlue d δ₀ K u z = -K := by
  classical
  rw [collarConstantGlue_def]
  simp only [hz, ↓reduceIte]

/-- `collarConstantGlue d δ₀ K u` is bounded below everywhere by `-K`. -/
theorem neg_le_collarConstantGlue (d : V → ℝ) (δ₀ K : ℝ) (u : V → ℝ) (z : V) :
    -K ≤ collarConstantGlue d δ₀ K u z := by
  by_cases hz : d z < δ₀
  · rw [collarConstantGlue_of_lt K u hz]
    exact le_max_right _ _
  · rw [collarConstantGlue_of_not_lt K u hz]

/-- `collarConstantGlue d δ₀ K u z` agrees with `u z` whenever `d z < δ₀` and `-K ≤ u z`. -/
theorem collarConstantGlue_eq_of_lt_of_le {d : V → ℝ} {δ₀ K : ℝ} {u : V → ℝ} {z : V}
    (hd : d z < δ₀) (hu : -K ≤ u z) :
    collarConstantGlue d δ₀ K u z = u z := by
  rw [collarConstantGlue_of_lt K u hd, max_eq_left hu]

/-- `collarConstantGlue d δ₀ K u z` is strictly negative when `0 < K` and `u z < 0` on
`d z < δ₀`. -/
theorem collarConstantGlue_neg {d : V → ℝ} {δ₀ K : ℝ} {u : V → ℝ} {z : V}
    (hK : 0 < K) (hu : d z < δ₀ → u z < 0) :
    collarConstantGlue d δ₀ K u z < 0 := by
  by_cases hz : d z < δ₀
  · rw [collarConstantGlue_of_lt K u hz]
    exact max_lt (hu hz) (neg_lt_zero.2 hK)
  · rw [collarConstantGlue_of_not_lt K u hz]
    exact neg_lt_zero.2 hK

end AnnularPatchingDefs

section AnnularPatchingTheorems

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Countable-collar plurisubharmonic maximum patching.** Let `W ⊆ V` be open, let `d : V → ℝ` be
continuous and positive on `W`, and let `s : ℕ → ℝ` be strictly decreasing with `s m → 0`. If each
`f m : V → ℝ` is continuous and plurisubharmonic on `W₀ = {z ∈ W | d z < s 0}` and satisfies
`f (m + 1) z < f m z` at every transition point `z ∈ W` with `d z = s (m + 1)`, then
`annularMaxPatch d s f` is continuous and plurisubharmonic on `{z ∈ W | d z < s 0}`. -/
theorem isPlurisubharmonicOn_annularMaxPatch_collar {W : Set V} (hW : IsOpen W)
    {d : V → ℝ} (hd_cont : ContinuousOn d W) (hd_pos : ∀ z ∈ W, 0 < d z)
    {s : ℕ → ℝ} (hs_anti : StrictAnti s) (hs_tendsto : Tendsto s atTop (𝓝 0))
    {f : ℕ → V → ℝ}
    (hf_cont : ∀ m, ContinuousOn (f m) {z ∈ W | d z < s 0})
    (hf_psh : ∀ m, IsPlurisubharmonicOn (fun z ↦ (f m z : EReal)) {z ∈ W | d z < s 0})
    (hdom : ∀ m : ℕ, ∀ z ∈ W, d z = s (m + 1) → f (m + 1) z < f m z) :
    ContinuousOn (annularMaxPatch d s f) {z ∈ W | d z < s 0} ∧
      IsPlurisubharmonicOn (fun z ↦ (annularMaxPatch d s f z : EReal)) {z ∈ W | d z < s 0} := by
  classical
  have hexists_ico : ∀ x : ℝ, 0 < x → x < s 0 → ∃ m : ℕ, s (m + 1) ≤ x ∧ x < s m :=
    fun x hx_pos hx_lt ↦ by
      have hev : ∀ᶠ m in atTop, s m < x := hs_tendsto.eventually (Iio_mem_nhds hx_pos)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
      have hex : ∃ m : ℕ, s (m + 1) ≤ x := ⟨M, (hM (M + 1) (Nat.le_succ M)).le⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      rcases eq_or_ne (Nat.find hex) 0 with h0 | hne
      · rwa [h0]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hnot : ¬ s (k + 1) ≤ x := Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
        rw [hk]
        exact lt_of_not_ge hnot
  let W₀ : Set V := {z ∈ W | d z < s 0}
  have hloc : ∀ z₀ ∈ W₀, ∃ N : Set V, IsOpen N ∧ z₀ ∈ N ∧ N ⊆ W₀ ∧
      ContinuousOn (annularMaxPatch d s f) N ∧
      IsPlurisubharmonicOn (fun w ↦ (annularMaxPatch d s f w : EReal)) N := fun z₀ hz₀ ↦ by
    obtain ⟨m, hlo, hhi⟩ := hexists_ico (d z₀) (hd_pos z₀ hz₀.1) hz₀.2
    have hsm_le : s m ≤ s 0 := hs_anti.antitone (Nat.zero_le m)
    rcases hlo.eq_or_lt with heq | hlt
    · let N₁ : Set V := W ∩ d ⁻¹' Ioo (s (m + 2)) (s m)
      have hN₁_open : IsOpen N₁ := hd_cont.isOpen_inter_preimage hW isOpen_Ioo
      have hz₀_N₁ : z₀ ∈ N₁ :=
        ⟨hz₀.1, by rw [← heq]; exact hs_anti (Nat.lt_succ_self (m + 1)), hhi⟩
      have hN₁_sub : N₁ ⊆ W₀ := fun w hw ↦ ⟨hw.1, hw.2.2.trans_le hsm_le⟩
      have hdiff_cont : ContinuousOn (fun w ↦ f (m + 1) w - f m w) N₁ :=
        ((hf_cont (m + 1)).sub (hf_cont m)).mono hN₁_sub
      let N : Set V := N₁ ∩ (fun w ↦ f (m + 1) w - f m w) ⁻¹' Iio 0
      have hN_open : IsOpen N := hdiff_cont.isOpen_inter_preimage hN₁_open isOpen_Iio
      have hz₀_N : z₀ ∈ N := ⟨hz₀_N₁, sub_neg.2 (hdom m z₀ hz₀.1 heq.symm)⟩
      have hN_sub : N ⊆ W₀ := fun w hw ↦ hN₁_sub hw.1
      have heq_N : EqOn (annularMaxPatch d s f)
          (fun w ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f j w)) N :=
        fun w hw ↦ by
          by_cases hwm : s (m + 1) ≤ d w
          · exact annularMaxPatch_eq_sup'_of_mem_Ico hs_anti.antitone f hwm hw.1.2.2
          · have hlt_m1 : d w < s (m + 1) := lt_of_not_ge hwm
            rw [annularMaxPatch_eq_sup'_of_mem_Ico hs_anti.antitone f hw.1.2.1.le hlt_m1]
            have hlt_f : f (m + 1) w < f m w := sub_neg.1 hw.2
            have hm_le : f m w ≤
                (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f j w) :=
              Finset.le_sup' (fun j ↦ f j w) (Finset.mem_range.2 (Nat.lt_succ_self m))
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le Finset.nonempty_range_add_one (fun j ↦ f j w) fun j hj ↦ ?_
              rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hj_lt | rfl
              · exact Finset.le_sup' (fun k ↦ f k w) (Finset.mem_range.mpr hj_lt)
              · exact hlt_f.le.trans hm_le
            · refine Finset.sup'_le Finset.nonempty_range_add_one (fun j ↦ f j w) fun j hj ↦ ?_
              exact Finset.le_sup' (fun k ↦ f k w)
                (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)))
      obtain ⟨hsup_cont, hsup_psh⟩ :=
        IsPlurisubharmonicOn.finset_sup' Finset.nonempty_range_add_one
          (fun j _ ↦ (hf_cont j).mono hN_sub)
          (fun j _ ↦ (hf_psh j).mono hN_sub)
      exact ⟨N, hN_open, hz₀_N, hN_sub, hsup_cont.congr heq_N,
        hsup_psh.congr fun w hw ↦ by rw [heq_N hw]⟩
    · let N : Set V := W ∩ d ⁻¹' Ioo (s (m + 1)) (s m)
      have hN_open : IsOpen N := hd_cont.isOpen_inter_preimage hW isOpen_Ioo
      have hz₀_N : z₀ ∈ N := ⟨hz₀.1, hlt, hhi⟩
      have hN_sub : N ⊆ W₀ := fun w hw ↦ ⟨hw.1, hw.2.2.trans_le hsm_le⟩
      have heq_N : EqOn (annularMaxPatch d s f)
          (fun w ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ f j w)) N :=
        fun w hw ↦ annularMaxPatch_eq_sup'_of_mem_Ico hs_anti.antitone f hw.2.1.le hw.2.2
      obtain ⟨hsup_cont, hsup_psh⟩ :=
        IsPlurisubharmonicOn.finset_sup' Finset.nonempty_range_add_one
          (fun j _ ↦ (hf_cont j).mono hN_sub)
          (fun j _ ↦ (hf_psh j).mono hN_sub)
      exact ⟨N, hN_open, hz₀_N, hN_sub, hsup_cont.congr heq_N,
        hsup_psh.congr fun w hw ↦ by rw [heq_N hw]⟩
  have hcont : ContinuousOn (annularMaxPatch d s f) W₀ := fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, _, hN_cont, _⟩ := hloc z hz
    exact (hN_cont.continuousAt (hN_open.mem_nhds hzN)).continuousWithinAt
  exact ⟨hcont, isPlurisubharmonicOn_coe_of_forall_exists_isOpen hcont fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, hNW, _, hN_psh⟩ := hloc z hz
    exact ⟨N, hN_open, hzN, hNW, hN_psh⟩⟩

/-- **Full-domain countable-annulus plurisubharmonic maximum patching.** When each `f m` is
continuous and plurisubharmonic on all of `W`, `annularMaxPatch d s f` is continuous and
plurisubharmonic on all of `W` (evaluating to `f 0` on `{z ∈ W | s 1 ≤ d z}`). -/
theorem isPlurisubharmonicOn_annularMaxPatch {W : Set V} (hW : IsOpen W)
    {d : V → ℝ} (hd_cont : ContinuousOn d W) (hd_pos : ∀ z ∈ W, 0 < d z)
    {s : ℕ → ℝ} (hs_anti : StrictAnti s) (hs_tendsto : Tendsto s atTop (𝓝 0))
    {f : ℕ → V → ℝ}
    (hf_cont : ∀ m, ContinuousOn (f m) W)
    (hf_psh : ∀ m, IsPlurisubharmonicOn (fun z ↦ (f m z : EReal)) W)
    (hdom : ∀ m : ℕ, ∀ z ∈ W, d z = s (m + 1) → f (m + 1) z < f m z) :
    ContinuousOn (annularMaxPatch d s f) W ∧
      IsPlurisubharmonicOn (fun z ↦ (annularMaxPatch d s f z : EReal)) W := by
  have hW₀_sub : {z ∈ W | d z < s 0} ⊆ W := fun _ hz ↦ hz.1
  obtain ⟨hcol_cont, hcol_psh⟩ := isPlurisubharmonicOn_annularMaxPatch_collar hW hd_cont hd_pos
    hs_anti hs_tendsto (fun m ↦ (hf_cont m).mono hW₀_sub) (fun m ↦ (hf_psh m).mono hW₀_sub) hdom
  have hW₀_open : IsOpen {z ∈ W | d z < s 0} := hd_cont.isOpen_inter_preimage hW isOpen_Iio
  have hW₁_open : IsOpen (W ∩ d ⁻¹' Ioi (s 1)) := hd_cont.isOpen_inter_preimage hW isOpen_Ioi
  have hloc : ∀ z ∈ W, ∃ N : Set V, IsOpen N ∧ z ∈ N ∧ N ⊆ W ∧
      ContinuousOn (annularMaxPatch d s f) N ∧
      IsPlurisubharmonicOn (fun w ↦ (annularMaxPatch d s f w : EReal)) N := fun z hz ↦ by
    by_cases hlt : d z < s 0
    · exact ⟨{w ∈ W | d w < s 0}, hW₀_open, ⟨hz, hlt⟩, hW₀_sub, hcol_cont, hcol_psh⟩
    · have hs1_lt : s 1 < d z := (hs_anti zero_lt_one).trans_le (le_of_not_gt hlt)
      refine ⟨W ∩ d ⁻¹' Ioi (s 1), hW₁_open, ⟨hz, hs1_lt⟩, inter_subset_left, ?_, ?_⟩
      · exact ((hf_cont 0).mono inter_subset_left).congr fun w hw ↦
          annularMaxPatch_of_le_one f hw.2.le
      · exact ((hf_psh 0).mono inter_subset_left).congr fun w hw ↦ by
          dsimp only
          rw [annularMaxPatch_of_le_one f hw.2.le]
  have hcont : ContinuousOn (annularMaxPatch d s f) W := fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, _, hN_cont, _⟩ := hloc z hz
    exact (hN_cont.continuousAt (hN_open.mem_nhds hzN)).continuousWithinAt
  exact ⟨hcont, isPlurisubharmonicOn_coe_of_forall_exists_isOpen hcont fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, hNW, _, hN_psh⟩ := hloc z hz
    exact ⟨N, hN_open, hzN, hNW, hN_psh⟩⟩

/-- **Interior constant truncation gluing.** Let `W ⊆ V` be open, let `d : V → ℝ` be continuous on
`W`, let `δ₁ < δ₀`, and let `u : V → ℝ` be continuous and plurisubharmonic on `{z ∈ W | d z < δ₀}`.
If `u z < -K` whenever `z ∈ W` and `δ₁ ≤ d z < δ₀`, then `collarConstantGlue d δ₀ K u` is
continuous and plurisubharmonic on `W`. -/
theorem isPlurisubharmonicOn_collarConstantGlue {W : Set V} (hW : IsOpen W)
    {d : V → ℝ} (hd_cont : ContinuousOn d W) {δ₁ δ₀ K : ℝ} (hδ : δ₁ < δ₀) {u : V → ℝ}
    (hu_cont : ContinuousOn u {z ∈ W | d z < δ₀})
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) {z ∈ W | d z < δ₀})
    (hdom : ∀ z ∈ W, δ₁ ≤ d z → d z < δ₀ → u z < -K) :
    ContinuousOn (collarConstantGlue d δ₀ K u) W ∧
      IsPlurisubharmonicOn (fun z ↦ (collarConstantGlue d δ₀ K u z : EReal)) W := by
  let U₂ : Set V := W ∩ d ⁻¹' Iio δ₀
  have hU₂_open : IsOpen U₂ := hd_cont.isOpen_inter_preimage hW isOpen_Iio
  have hinter : W ∩ U₂ = {z ∈ W | d z < δ₀} := by
    ext z
    simp only [U₂, mem_inter_iff, mem_preimage, mem_Iio, Set.mem_ofPred_eq]
    tauto
  have hglue : ContinuousOn (pshGlue U₂ (fun _ ↦ -K) u) W ∧
      IsPlurisubharmonicOn (fun z ↦ (pshGlue U₂ (fun _ ↦ -K) u z : EReal)) W := by
    refine isPlurisubharmonicOn_pshGlue hW hU₂_open continuousOn_const
      (isPlurisubharmonicOn_coe_const (-K) W)
      (hinter ▸ hu_cont) (hinter ▸ hu_psh) fun z hz ↦ ?_
    have hzW : z ∈ W := hz.1
    have hz_not_U₂ : z ∉ U₂ := (hU₂_open.frontier_eq ▸ hz.2).2
    have hδ₀_le : δ₀ ≤ d z := le_of_not_gt fun hlt ↦ hz_not_U₂ ⟨hzW, hlt⟩
    have hδ₁_lt : δ₁ < d z := hδ.trans_le hδ₀_le
    have hN_open : IsOpen (W ∩ d ⁻¹' Ioi δ₁) := hd_cont.isOpen_inter_preimage hW isOpen_Ioi
    filter_upwards [hN_open.mem_nhds ⟨hzW, hδ₁_lt⟩] with w hw hw_U₂
    exact hdom w hw.1 hw.2.le hw_U₂.2.2
  have heq : EqOn (collarConstantGlue d δ₀ K u) (pshGlue U₂ (fun _ ↦ -K) u) W := fun z hz ↦ by
    by_cases hlt : d z < δ₀
    · have hzU₂ : z ∈ U₂ := ⟨hz, hlt⟩
      rw [collarConstantGlue_of_lt K u hlt, pshGlue_of_mem _ _ hzU₂, max_comm]
    · have hzU₂ : z ∉ U₂ := fun h ↦ hlt h.2
      rw [collarConstantGlue_of_not_lt K u hlt, pshGlue_of_notMem _ _ hzU₂]
  exact ⟨hglue.1.congr heq, hglue.2.congr fun z hz ↦ by dsimp only; rw [heq hz]⟩

end AnnularPatchingTheorems

section LogRatioMonotonicity

private lemma mul_log_antitone_below_exp_neg_one {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < Real.exp (-1)) :
    y * Real.log y ≤ x * Real.log x := by
  have hint : interior (Icc x y) = Ioo x y := interior_Icc
  have hderiv : ∀ u ∈ Ioo x y, HasDerivAt (fun t ↦ t * Real.log t) (Real.log u + 1) u := by
    intro u hu
    have hu_pos : 0 < u := hx.trans hu.1
    have hd := (hasDerivAt_id u).fun_mul (Real.hasDerivAt_log hu_pos.ne')
    have hval : (1 : ℝ) * Real.log u + u * u⁻¹ = Real.log u + 1 := by
      rw [one_mul, mul_inv_cancel₀ hu_pos.ne']
    exact hval ▸ hd
  have hcont : ContinuousOn (fun t ↦ t * Real.log t) (Icc x y) :=
    continuousOn_id.mul (Real.continuousOn_log.mono fun u hu ↦ (hx.trans_le hu.1).ne')
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x y) hcont
    (fun u hu ↦ (hderiv u (hint ▸ hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [hint] at hu
      rw [(hderiv u hu).deriv]
      have hlog_lt : Real.log u < -1 := by
        simpa using Real.log_lt_log (hx.trans hu.1) (hu.2.trans hy)
      linarith
  exact hanti (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy

/-- Monotonicity of `x ↦ Real.log (x + c) / Real.log x` on `(0, Real.exp (-1) - c)` for `c > 0`. -/
theorem log_add_div_log_le_of_le {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y)
    (hyc : y + c < Real.exp (-1)) :
    Real.log (x + c) / Real.log x ≤ Real.log (y + c) / Real.log y := by
  have hexp_lt_one : Real.exp (-1) < 1 := by simp
  have hint : interior (Icc x y) = Ioo x y := interior_Icc
  let g : ℝ → ℝ := fun t ↦ Real.log (t + c) / Real.log t
  have hderiv : ∀ u ∈ Ioo x y, HasDerivAt g
      (((u + c)⁻¹ * Real.log u - Real.log (u + c) * u⁻¹) / (Real.log u) ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := hx.trans hu.1
    have huc_pos : 0 < u + c := by linarith [hu.1]
    have hu_lt_one : u < 1 := by linarith [hu.2]
    have hlog_neg : Real.log u < 0 := Real.log_neg hu_pos hu_lt_one
    have hnum_deriv : HasDerivAt (fun t ↦ Real.log (t + c)) ((u + c)⁻¹) u := by
      simpa [one_div] using ((hasDerivAt_id u).add_const c).log huc_pos.ne'
    exact hnum_deriv.fun_div (Real.hasDerivAt_log hu_pos.ne') hlog_neg.ne
  have hcont : ContinuousOn g (Icc x y) := by
    refine (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_).div
      (Real.continuousOn_log.mono ?_) ?_
    · intro u hu
      exact mem_compl_singleton_iff.2 (by linarith [hu.1] : u + c ≠ 0)
    · intro u hu
      exact mem_compl_singleton_iff.2 (hx.trans_le hu.1).ne'
    · intro u hu
      have hu_pos : 0 < u := hx.trans_le hu.1
      have hu_lt_one : u < 1 := by linarith [hu.2]
      exact (Real.log_neg hu_pos hu_lt_one).ne
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont
    (fun u hu ↦ (hderiv u (hint ▸ hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [hint] at hu
      rw [(hderiv u hu).deriv]
      have hu_pos : 0 < u := hx.trans hu.1
      have huc_pos : 0 < u + c := by linarith [hu.1]
      have huc_exp : u + c < Real.exp (-1) := by linarith [hu.2]
      have hmullog := mul_log_antitone_below_exp_neg_one hu_pos (by linarith : u ≤ u + c) huc_exp
      have hnum_eq : (u + c)⁻¹ * Real.log u - Real.log (u + c) * u⁻¹ =
          (u * Real.log u - (u + c) * Real.log (u + c)) / (u * (u + c)) := by
        field_simp [hu_pos.ne', huc_pos.ne']
      rw [hnum_eq]
      exact div_nonneg (div_nonneg (by linarith) (mul_pos hu_pos huc_pos).le) (sq_nonneg _)
  exact hmono (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy

end LogRatioMonotonicity

end Papers.arxiv_2402_05047
