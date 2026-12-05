module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12149.Defs

import Papers.arxiv_2406_12149.KCounterLowerBound
import Papers.arxiv_2406_12149.SimplexCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Lower Bounds for Heavy Hitters and Quantile Sketch

Implications of the `k`-counter approximate counting lower bounds for deterministic read-once
branching programs (`PaperLib.Computability.ROBP`) and single-pass deterministic token streaming
algorithms
(`Cslib.Streaming.Algorithm`):

1. **Lower bound for heavy hitters**:
   - Universe-size lower bound `heavyHitters_log_U_lb`: for `2 ≤ k`, `3 * k ≤ n`, `3 * k ≤ U`,
     every ROBP solving `HeavyHitters[n, U, k]` satisfies
     `(1 / 3) * k * log₂(U / k) ≤ log₂(P.width)` via fiberwise counting over
     `Finset.univ.image P.run` and `pow_div_le_ringChoose_div_choose`.
   - Reduction `heavyHitters_to_approxCountK` from `HeavyHitters[n, U, k]` to
     `ApproxCount_{U-counter}[n, n / (2 * k)]` and length-size lower bound
     `heavyHitters_log_n_lb` (`(1 / 24) * k * log₂(n / k) ≤ log₂(P.width)`) obtained by
     restricting the alphabet to `⌈2 * k / 3⌉` and applying `kCounter_space_lower_bound`.
   - Combined ROBP and streaming space lower bounds (`heavyHitters_robp_space_lower_bound`,
     `heavyHitters_stream_space_lower_bound`, `intro_thm_lb_heavyhitters`).
2. **Lower bound for quantile sketch**:
   - Universe-size lower bound `quantile_log_U_lb`: for `0 < ε ≤ 1 / 8`, `3 / ε ≤ n`, `3 / ε ≤ U`,
     every ROBP quantile sketch satisfies `(1 / 10) * ε⁻¹ * log₂(ε * U) ≤ log₂(P.width)` via
     terminal-vertex separation on `r = ⌊1 / (5 * ε)⌋`-subsets.
   - Reduction `quantile_to_approxCountK` from `Quantile[n, U, ε]` to
     `ApproxCount_{k-counter}[n, n / k]` for `k = ⌊1 / (2 * ε)⌋` using
     `letterFreq q x = streamRank q x - prevRank q x`.
   - Conditional reduction `quantile_space_lower_bound_conditional`, unconditional standard-error
     `k`-counter space lower bound `approxCountK_standard_error_space_lb` (for `4 ≤ k`, `3 * k ≤ n`
     via restriction to `⌈k / 3⌉`), and unconditional ROBP and streaming lower bounds for quantile
     sketch (`quantile_robp_space_lower_bound`, `quantile_stream_space_lower_bound`,
     `intro_thm_lb_quantile`).

## Main declarations

- `Papers.arxiv_2406_12149.heavyHittersToApproxCountOut`,
  `Papers.arxiv_2406_12149.heavyHittersToApproxCountOut_def`,
  `Papers.arxiv_2406_12149.heavyHittersToApproxCountOut_apply`.
- `Papers.arxiv_2406_12149.heavyHitters_log_U_lb`,
  `Papers.arxiv_2406_12149.heavyHitters_to_approxCountK`,
  `Papers.arxiv_2406_12149.heavyHitters_log_n_lb`,
  `Papers.arxiv_2406_12149.heavyHitters_robp_space_lower_bound`,
  `Papers.arxiv_2406_12149.heavyHitters_stream_space_lower_bound`,
  `Papers.arxiv_2406_12149.intro_thm_lb_heavyhitters`.
- `Papers.arxiv_2406_12149.quantile_log_U_lb`,
  `Papers.arxiv_2406_12149.quantile_to_approxCountK`,
  `Papers.arxiv_2406_12149.quantile_space_lower_bound_conditional`,
  `Papers.arxiv_2406_12149.approxCountK_standard_error_space_lb`,
  `Papers.arxiv_2406_12149.quantile_robp_space_lower_bound`,
  `Papers.arxiv_2406_12149.quantile_stream_space_lower_bound`,
  `Papers.arxiv_2406_12149.intro_thm_lb_quantile`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.12149`):

- `\label{thm.lb-heavyhitters}`: `Papers.arxiv_2406_12149.heavyHitters_log_U_lb`,
  `Papers.arxiv_2406_12149.heavyHitters_to_approxCountK`,
  `Papers.arxiv_2406_12149.heavyHitters_log_n_lb`,
  `Papers.arxiv_2406_12149.heavyHitters_robp_space_lower_bound`,
  `Papers.arxiv_2406_12149.heavyHitters_stream_space_lower_bound`.
- `\label{intro.thm.lb-heavyhitters}`:
  `Papers.arxiv_2406_12149.heavyHitters_stream_space_lower_bound`,
  `Papers.arxiv_2406_12149.intro_thm_lb_heavyhitters`.
- `\label{thm.lb-quantile-cond}`: `Papers.arxiv_2406_12149.quantile_log_U_lb`,
  `Papers.arxiv_2406_12149.quantile_to_approxCountK`,
  `Papers.arxiv_2406_12149.quantile_space_lower_bound_conditional`.
- `\label{thm.lb-quantile}`: `Papers.arxiv_2406_12149.approxCountK_standard_error_space_lb`,
  `Papers.arxiv_2406_12149.quantile_robp_space_lower_bound`,
  `Papers.arxiv_2406_12149.quantile_stream_space_lower_bound`.
- `\label{intro.thm.lb-quantile}`: `Papers.arxiv_2406_12149.quantile_stream_space_lower_bound`,
  `Papers.arxiv_2406_12149.intro_thm_lb_quantile`.


-/

public section

namespace Papers.arxiv_2406_12149

open PaperLib.Computability

universe w

/-! ### 1. Subset-Block Input Construction -/

section SubsetBlock

private noncomputable def subsetBlockWord {U : ℕ} (n s r : ℕ) (hr : 0 < r)
    (I : Finset (Fin U)) (hI : I.card = r) : Fin n → Fin U :=
  let hcard : Fintype.card I = r := by rw [Fintype.card_coe]; exact hI
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hIne : I.Nonempty := Finset.card_pos.mp (hI ▸ hr)
  fun i ↦
    if hi : i.1 < r * s then
      (e ⟨i.1 / s, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)⟩).1
    else
      I.min' hIne

private lemma subsetBlockWord_mem {U : ℕ} (n s r : ℕ) (hr : 0 < r)
    (I : Finset (Fin U)) (hI : I.card = r) (i : Fin n) :
    subsetBlockWord n s r hr I hI i ∈ I := by
  dsimp only [subsetBlockWord]
  split_ifs
  · exact Subtype.coe_prop _
  · exact Finset.min'_mem _ _

private lemma subsetBlockWord_freq_zero {U : ℕ} (n s r : ℕ) (hr : 0 < r)
    (I : Finset (Fin U)) (hI : I.card = r) {u : Fin U} (hu : u ∉ I) :
    letterFreq u (subsetBlockWord n s r hr I hI) = 0 := by
  rw [letterFreq_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ heq
  exact hu (heq ▸ subsetBlockWord_mem n s r hr I hI i)

private lemma subsetBlockWord_freq_ge {U : ℕ} (n s r : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s ≤ n) (I : Finset (Fin U)) (hI : I.card = r) {u : Fin U} (hu : u ∈ I) :
    s ≤ letterFreq u (subsetBlockWord n s r hr I hI) := by
  let hcard : Fintype.card I = r := by rw [Fintype.card_coe]; exact hI
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  let q : Fin r := e.symm ⟨u, hu⟩
  let g : Fin s → Fin n := fun j ↦ ⟨s * q.1 + j.1, by
    have hq : q.1 + 1 ≤ r := q.2
    have hj : j.1 < s := j.2
    nlinarith⟩
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ hj
    have hv : s * q.1 + j₁.1 = s * q.1 + j₂.1 := congrArg Fin.val hj
    exact Fin.ext (by omega)
  have hg_mem : ∀ j : Fin s, subsetBlockWord n s r hr I hI (g j) = u := by
    intro j
    dsimp only [subsetBlockWord, g]
    have hlt : s * q.1 + j.1 < r * s := by
      have hq : q.1 + 1 ≤ r := q.2
      have hj : j.1 < s := j.2
      nlinarith
    simp only [hlt, ↓reduceDIte]
    have hdiv : (s * q.1 + j.1) / s = q.1 := by
      rw [Nat.mul_add_div hs, Nat.div_eq_of_lt j.2, add_zero]
    have hfin :
        (⟨(s * q.1 + j.1) / s, Nat.div_lt_of_lt_mul (by rw [mul_comm s r]; exact hlt)⟩ : Fin r) =
          q :=
      Fin.ext hdiv
    change (e ⟨(s * q.1 + j.1) / s,
      Nat.div_lt_of_lt_mul (by rw [mul_comm s r]; exact hlt)⟩).1 = u
    rw [hfin]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
  rw [letterFreq_eq_card_filter]
  calc s = (Finset.univ : Finset (Fin s)).card := by simp
    _ ≤ (Finset.univ.filter fun i : Fin n ↦ subsetBlockWord n s r hr I hI i = u).card :=
      Finset.card_le_card_of_injOn g
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_mem j⟩)
        (fun j₁ _ j₂ _ hq ↦ hg_inj hq)

end SubsetBlock

/-! ### 2. Lower Bound for Heavy Hitters -/

section HeavyHittersLowerBound

/-- Post-processing map turning a heavy-hitters output `(list, est)` into an approximate
frequency estimate vector on `Fin U` with additive error at most `n / (2 * k)`. -/
noncomputable def heavyHittersToApproxCountOut (n U k : ℕ)
    (out : (Fin k → Fin U) × (Fin k → ℝ)) (u : Fin U) : ℝ :=
  @dite ℝ (∃ r : Fin k, out.1 r = u) (Classical.propDecidable _)
    (fun h ↦ out.2 (Classical.choose h) + (n : ℝ) / (2 * (k : ℝ)))
    (fun _ ↦ (n : ℝ) / (2 * (k : ℝ)))


/-- Evaluation formula for `heavyHittersToApproxCountOut` at an alphabet element `u : Fin U`. -/
@[grind =]
lemma heavyHittersToApproxCountOut_apply (n U k : ℕ)
    (out : (Fin k → Fin U) × (Fin k → ℝ)) (u : Fin U) :
    heavyHittersToApproxCountOut n U k out u =
      @dite ℝ (∃ r : Fin k, out.1 r = u) (Classical.propDecidable _)
        (fun h ↦ out.2 (Classical.choose h) + (n : ℝ) / (2 * (k : ℝ)))
        (fun _ ↦ (n : ℝ) / (2 * (k : ℝ))) := by
  rfl

/-- Universe-size ROBP space lower bound for heavy hitters: for `2 ≤ k`, `3 * k ≤ n`, `3 * k ≤ U`,
any ROBP solving `HeavyHitters[n, U, k]` has `(1 / 3) * k * log₂(U / k) ≤ log₂(P.width)`. -/
theorem heavyHitters_log_U_lb {n U k : ℕ} (hk : 2 ≤ k) (hn : 3 * k ≤ n) (hU : 3 * k ≤ U)
    {P : ROBP.{0, 0, w} n (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))}
    (hP : ComputesHeavyHitters n U k P) :
    (1 / 3 : ℝ) * (k : ℝ) * Real.logb 2 ((U : ℝ) / (k : ℝ)) ≤ Real.logb 2 (P.width : ℝ) := by
  classical
  let s : ℕ := (n + k - 1) / k
  have hs_pos : 0 < s := by
    dsimp only [s]
    exact Nat.div_pos (by omega) (by omega)
  have hn_le_ks : n ≤ k * s := by
    have hdm := Nat.div_add_mod (n + k - 1) k
    have hmod := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
    dsimp only [s]
    omega
  have hks_le : k * s ≤ n + k - 1 := Nat.mul_div_le (n + k - 1) k
  let r : ℕ := n / s
  have hk2_le_r : k / 2 ≤ r := by
    refine (Nat.le_div_iff_mul_le hs_pos).mpr ?_
    have h1 : 2 * ((k / 2) * s) ≤ k * s := by
      calc 2 * ((k / 2) * s) = (2 * (k / 2)) * s := by ring
        _ ≤ k * s := Nat.mul_le_mul_right s (by omega)
    have h2 : 2 * ((k / 2) * s) < 2 * n := by omega
    omega
  have hr_pos : 0 < r := by omega
  have hr_le_k : r ≤ k := by
    have hlt : n < (k + 1) * s := by nlinarith
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs_pos).mpr hlt)
  have hrs_le_n : r * s ≤ n := Nat.div_mul_le_self n s
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_div_le_s : (n : ℝ) / (k : ℝ) ≤ (s : ℝ) := by
    rw [div_le_iff₀ hk_pos_real]
    exact_mod_cast (by rwa [mul_comm] at hn_le_ks)
  let F : Finset (Finset (Fin U)) := (Finset.univ : Finset (Fin U)).powersetCard r
  let Outs : Finset ((Fin k → Fin U) × (Fin k → ℝ)) := Finset.univ.image P.run
  let f : Finset (Fin U) → (Fin k → Fin U) × (Fin k → ℝ) := fun I ↦
    if hI : I.card = r then P.run (subsetBlockWord n s r hr_pos I hI)
    else P.run (fun _ ↦ ⟨0, by omega⟩)
  have hf_maps : ∀ I ∈ F, f I ∈ Outs := by
    intro I _
    dsimp only [f]
    split_ifs
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hfiber_sum := Finset.card_eq_sum_card_fiberwise (f := f) (s := F) (t := Outs) hf_maps
  have hfiber_le : ∀ out ∈ Outs, (F.filter fun I ↦ f I = out).card ≤ k.choose r := by
    intro out _
    let S_out : Finset (Fin U) := Finset.univ.image out.1
    have hsub : (F.filter fun I ↦ f I = out) ⊆ S_out.powersetCard r := by
      intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIF, hfout⟩
      have hcardI : I.card = r := (Finset.mem_powersetCard.mp hIF).2
      have hrun_eq : P.run (subsetBlockWord n s r hr_pos I hcardI) = out := by
        simpa [f, hcardI] using hfout
      refine Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_, hcardI⟩
      have hfreq_s : s ≤ letterFreq u (subsetBlockWord n s r hr_pos I hcardI) :=
        subsetBlockWord_freq_ge n s r hr_pos hs_pos hrs_le_n I hcardI hu
      have hfreq_real : (n : ℝ) / (k : ℝ) ≤
          (letterFreq u (subsetBlockWord n s r hr_pos I hcardI) : ℝ) :=
        hn_div_le_s.trans (by exact_mod_cast hfreq_s)
      obtain ⟨j, hj⟩ := (computesHeavyHitters_iff.mp hP
        (subsetBlockWord n s r hr_pos I hcardI)).1 u hfreq_real
      rw [hrun_eq] at hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    calc (F.filter fun I ↦ f I = out).card
        ≤ (S_out.powersetCard r).card := Finset.card_le_card hsub
      _ = S_out.card.choose r := Finset.card_powersetCard r S_out
      _ ≤ k.choose r := by
          refine Nat.choose_le_choose r ?_
          exact Finset.card_image_le.trans_eq (Finset.card_fin k)
  have hchoose_le : U.choose r ≤ P.width * k.choose r := by
    calc U.choose r = F.card := by rw [Finset.card_powersetCard, Finset.card_fin]
      _ = ∑ out ∈ Outs, (F.filter fun I ↦ f I = out).card := hfiber_sum
      _ ≤ ∑ _ ∈ Outs, k.choose r := Finset.sum_le_sum hfiber_le
      _ = Outs.card * k.choose r := by simp
      _ ≤ P.width * k.choose r := Nat.mul_le_mul_right _ P.card_image_run_le_width
  have hpow_choose := pow_div_le_ringChoose_div_choose (A := (U : ℝ)) (B := k) (k := r)
    hr_pos hr_le_k (by exact_mod_cast (by omega : k ≤ U))
  rw [Ring.choose_natCast] at hpow_choose
  have hkr_pos : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr_le_k)
  have hdiv_le_w : (U.choose r : ℝ) / (k.choose r : ℝ) ≤ (P.width : ℝ) := by
    rw [div_le_iff₀ hkr_pos]
    exact_mod_cast hchoose_le
  have hpow_le_w : ((U : ℝ) / (k : ℝ)) ^ r ≤ (P.width : ℝ) := hpow_choose.trans hdiv_le_w
  have hUk_ge3 : (3 : ℝ) ≤ (U : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos_real]
    exact_mod_cast hU
  have hUk_pos : 0 < (U : ℝ) / (k : ℝ) := by linarith
  have hlog_pow := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos hUk_pos r) hpow_le_w
  rw [Real.logb_pow] at hlog_pow
  have hk_third : (k : ℝ) / 3 ≤ (r : ℝ) := by
    have hnat : k ≤ 3 * (k / 2) := by omega
    have hle : k ≤ 3 * r := hnat.trans (Nat.mul_le_mul_left 3 hk2_le_r)
    have hreal : (k : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hle
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 ((U : ℝ) / (k : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  calc (1 / 3 : ℝ) * (k : ℝ) * Real.logb 2 ((U : ℝ) / (k : ℝ))
      = ((k : ℝ) / 3) * Real.logb 2 ((U : ℝ) / (k : ℝ)) := by ring
    _ ≤ (r : ℝ) * Real.logb 2 ((U : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_third hlog_nonneg
    _ ≤ Real.logb 2 (P.width : ℝ) := hlog_pow

/-- Reduction from `HeavyHitters[n, U, k]` to `ApproxCount_{U-counter}[n, n / (2 * k)]` via
`P.mapOutput (heavyHittersToApproxCountOut n U k)`. -/
theorem heavyHitters_to_approxCountK {n U k : ℕ} (hk : 1 ≤ k)
    {P : ROBP.{0, 0, w} n (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))}
    (hP : ComputesHeavyHitters n U k P) :
    ComputesApproxCountK U n ((n : ℝ) / (2 * (k : ℝ)))
        (P.mapOutput (heavyHittersToApproxCountOut n U k)) ∧
      (P.mapOutput (heavyHittersToApproxCountOut n U k)).width ≤ P.width := by
  refine ⟨computesApproxCountK_iff.mpr fun x u ↦ ?_, by simp⟩
  rw [ROBP.mapOutput_run, heavyHittersToApproxCountOut_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2div : (n : ℝ) / (k : ℝ) = 2 * ((n : ℝ) / (2 * (k : ℝ))) := by
    field_simp [hk_pos.ne']
  by_cases h : ∃ r : Fin k, (P.run x).1 r = u
  · simp only [h, ↓reduceDIte]
    let r₀ : Fin k := Classical.choose h
    have hr₀ : (P.run x).1 r₀ = u := Classical.choose_spec h
    have hbounds := (computesHeavyHitters_iff.mp hP x).2 r₀
    rw [hr₀] at hbounds
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [h, ↓reduceDIte]
    have hlt : (letterFreq u x : ℝ) < (n : ℝ) / (k : ℝ) := by
      by_contra hle
      push Not at hle
      exact h ((computesHeavyHitters_iff.mp hP x).1 u hle)
    have hnn : 0 ≤ (letterFreq u x : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Length-size ROBP space lower bound for heavy hitters: for `2 ≤ k`, `3 * k ≤ n`, `k ≤ U`,
any ROBP solving `HeavyHitters[n, U, k]` satisfies `(1 / 24) * k * log₂(n / k) ≤ log₂(P.width)`. -/
theorem heavyHitters_log_n_lb {n U k : ℕ} (hk : 2 ≤ k) (hn : 3 * k ≤ n) (hU : k ≤ U)
    {P : ROBP.{0, 0, w} n (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))}
    (hP : ComputesHeavyHitters n U k P) :
    (1 / 24 : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 (P.width : ℝ) := by
  obtain ⟨hU_count, hw1⟩ := heavyHitters_to_approxCountK (by omega : 1 ≤ k) hP
  let k' : ℕ := (2 * k + 2) / 3
  have hk'2 : 2 ≤ k' := by omega
  have hk'k : k' ≤ k := by omega
  have hk'U : k' ≤ U := hk'k.trans hU
  have hn' : 3 * k' ≤ n := by omega
  obtain ⟨hk'_count, hw2⟩ := hU_count.restrictAlphabet hk'U
  let P' := ((P.mapOutput (heavyHittersToApproxCountOut n U k)).comap
    (Fin.castLE hk'U)).mapOutput (fun est j ↦ est (Fin.castLE hk'U j))
  have herr_le : (n : ℝ) / (2 * (k : ℝ)) ≤ (n : ℝ) / (3 * ((k' : ℝ) - 1)) := by
    have hk'1_pos : (0 : ℝ) < 3 * ((k' : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'2
      linarith
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk'1_pos ?_
    have hnat : 3 * (k' - 1) ≤ 2 * k := by omega
    have hreal : ((3 * (k' - 1) : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k'), Nat.cast_one] at hreal
    push_cast at hreal ⊢
    exact hreal
  have hlb := kCounter_space_lower_bound hk'2 hn' (hk'_count.mono herr_le)
  have hw_le : P'.width ≤ P.width := hw2.trans hw1
  have hw_pos : (0 : ℝ) < (P'.width : ℝ) := by exact_mod_cast P'.one_le_width
  have hlog_w : Real.logb 2 (P'.width : ℝ) ≤ Real.logb 2 (P.width : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos (by exact_mod_cast hw_le)
  have hk_coeff : (1 / 24 : ℝ) * (k : ℝ) ≤ (1 / 16 : ℝ) * (k' : ℝ) := by
    have hnat : 2 * k ≤ 3 * k' := by omega
    have hreal : (2 : ℝ) * (k : ℝ) ≤ 3 * (k' : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hnk_ge3 : (3 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hn
  have hnk_pos : 0 < (n : ℝ) / (k : ℝ) := by linarith
  have hnk_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k' : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk'_pos (by exact_mod_cast hk'k)
  have hlog_le : Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 ((n : ℝ) / (k' : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hnk_pos hnk_le
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hprod := mul_le_mul hk_coeff hlog_le hlog_nn (by positivity)
  linarith [hlb, hlog_w, hprod]

/-- ROBP space lower bound: for `2 ≤ k`, `3 * k ≤ n`,
`3 * k ≤ U`, any ROBP solving `HeavyHitters[n, U, k]` satisfies
`(1 / 48) * k * (log₂(n / k) + log₂(U / k)) ≤ log₂(P.width)`. -/
theorem heavyHitters_robp_space_lower_bound {n U k : ℕ} (hk : 2 ≤ k) (hn : 3 * k ≤ n)
    (hU : 3 * k ≤ U) {P : ROBP.{0, 0, w} n (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))}
    (hP : ComputesHeavyHitters n U k P) :
    (1 / 48 : ℝ) * (k : ℝ) *
        (Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((U : ℝ) / (k : ℝ))) ≤
      Real.logb 2 (P.width : ℝ) := by
  have h1 := heavyHitters_log_n_lb hk hn (by omega : k ≤ U) hP
  have h2 := heavyHitters_log_U_lb hk hn hU hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hUk_ge3 : (3 : ℝ) ≤ (U : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hU
  have hlogU_nn : 0 ≤ Real.logb 2 ((U : ℝ) / (k : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have h2' : (1 / 24 : ℝ) * (k : ℝ) * Real.logb 2 ((U : ℝ) / (k : ℝ)) ≤
      Real.logb 2 (P.width : ℝ) := by
    have hcoeff : (1 / 24 : ℝ) * (k : ℝ) ≤ (1 / 3 : ℝ) * (k : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right hcoeff hlogU_nn).trans h2
  linarith

/-- Streaming space lower bound: for `2 ≤ k`, `3 * k ≤ n`,
`3 * k ≤ U`, any finite-state single-pass token streaming algorithm solving `HeavyHitters[n, U, k]`
uses at least `(1 / 48) * k * (log₂(n / k) + log₂(U / k))` bits of space. -/
theorem heavyHitters_stream_space_lower_bound {n U k : ℕ} {S : Type w} [Fintype S]
    (A : Cslib.Streaming.Algorithm S (Fin U) ((Fin k → Fin U) × (Fin k → ℝ)))
    (hk : 2 ≤ k) (hn : 3 * k ≤ n) (hU : 3 * k ≤ U)
    (hA : StreamComputesHeavyHitters n U k A) :
    (1 / 48 : ℝ) * (k : ℝ) *
        (Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((U : ℝ) / (k : ℝ))) ≤
      Real.logb 2 (Fintype.card S : ℝ) := by
  obtain ⟨hP, hPw⟩ := hA.toROBP
  have hlb := heavyHitters_robp_space_lower_bound hk hn hU hP
  have hw_pos : (0 : ℝ) < ((streamingToROBP A n).width : ℝ) := by
    exact_mod_cast (streamingToROBP A n).one_le_width
  have hlog_le : Real.logb 2 ((streamingToROBP A n).width : ℝ) ≤ Real.logb 2 (Fintype.card S : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos (by exact_mod_cast hPw)
  exact hlb.trans hlog_le

/-- Streaming `SpaceLE` lower bound: any deterministic streaming
algorithm `A` solving `HeavyHitters[n, U, k]` with `2 ≤ k`, `3 * k ≤ n`, `3 * k ≤ U`, and
`A.SpaceLE n b` uses at least `(1 / 48) * k * (log₂(n / k) + log₂(U / k))` bits of space. -/
theorem heavyHitters_stream_spaceLE_lower_bound {n U k b : ℕ} {S : Type w}
    (A : Cslib.Streaming.Algorithm S (Fin U) ((Fin k → Fin U) × (Fin k → ℝ)))
    (hk : 2 ≤ k) (hn : 3 * k ≤ n) (hU : 3 * k ≤ U)
    (hA : StreamComputesHeavyHitters n U k A) (hS : A.SpaceLE n b) :
    (1 / 48 : ℝ) * (k : ℝ) *
        (Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((U : ℝ) / (k : ℝ))) ≤ (b : ℝ) := by
  obtain ⟨hP, hPw⟩ := hA.toROBPOfSpaceLE hS
  have hlb := heavyHitters_robp_space_lower_bound hk hn hU hP
  have hw_pos : (0 : ℝ) < ((streamingToROBPOfSpaceLE A hS).width : ℝ) := by
    exact_mod_cast (streamingToROBPOfSpaceLE A hS).one_le_width
  have hw_le : ((streamingToROBPOfSpaceLE A hS).width : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast hPw
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos hw_le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog_le
  exact hlb.trans hlog_le

/-- Existential streaming space lower bound for heavy hitters:
there exists `c > 0` such that for all `k ≥ 2`, `n ≥ 3 * k`, `U ≥ 3 * k`, every finite-state
streaming algorithm solving `HeavyHitters[n, U, k]` uses at least
`c * k * (log₂(n / k) + log₂(U / k))` bits of space. -/
theorem intro_thm_lb_heavyhitters :
    ∃ c : ℝ, 0 < c ∧ ∀ (n U k : ℕ), 2 ≤ k → 3 * k ≤ n → 3 * k ≤ U →
      ∀ (S : Type w) [Fintype S]
        (A : Cslib.Streaming.Algorithm S (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))),
        StreamComputesHeavyHitters n U k A →
          c * (k : ℝ) *
              (Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((U : ℝ) / (k : ℝ))) ≤
            Real.logb 2 (Fintype.card S : ℝ) :=
  ⟨1 / 48, by norm_num, fun _ _ _ hk hn hU _ _ A hA ↦
    heavyHitters_stream_space_lower_bound A hk hn hU hA⟩

end HeavyHittersLowerBound

/-! ### 3. Lower Bound for Quantile Sketch -/

section QuantileLowerBound

private def prevRank {t U : ℕ} (q : Fin U) (x : Fin t → Fin U) : ℕ :=
  if 0 < q.1 then streamRank ⟨q.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩ x else 0

private lemma letterFreq_add_prevRank_eq_streamRank {t U : ℕ} (q : Fin U) (x : Fin t → Fin U) :
    letterFreq q x + prevRank q x = streamRank q x := by
  rw [letterFreq_eq_card_filter, prevRank, streamRank_eq_card_filter]
  by_cases hq : 0 < q.1
  · simp only [hq, ↓reduceIte, streamRank_eq_card_filter]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin t ↦ x i = q)
        (Finset.univ.filter fun i : Fin t ↦
          x i ≤ ⟨q.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      have h1 : (x i).1 = q.1 := congrArg Fin.val hi1.2
      have h2 : (x i).1 ≤ q.1 - 1 := hi2.2
      omega
    have hunion :
        (Finset.univ.filter fun i : Fin t ↦ x i = q) ∪
          (Finset.univ.filter fun i : Fin t ↦
            x i ≤ ⟨q.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩) =
        Finset.univ.filter fun i : Fin t ↦ x i ≤ q := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Fin.ext_iff]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  · simp only [hq, ↓reduceIte, add_zero, streamRank_eq_card_filter]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff]
    omega

private def prevQuery {n U : ℕ} {P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ)}
    (query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ)
    (t : Fin (n + 1)) (v : P.V t) (q : Fin U) : ℝ :=
  if 0 < q.1 then query t v ⟨q.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩ else 0

private lemma quantile_last_diff_approx_letterFreq {n U : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hn : 1 ≤ n)
    {P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ)}
    {query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ}
    (hQ : ROBPComputesQuantile n U ε P query) (x : Fin n → Fin U) (q : Fin U) :
    |(query (Fin.last n) (P.eval x) q - prevQuery query (Fin.last n) (P.eval x) q) -
        (letterFreq q x : ℝ)| ≤ 2 * ε * (n : ℝ) := by
  have hn_last : 1 ≤ (Fin.last n).1 := by simpa using hn
  have h1 : |query (Fin.last n) (P.eval x) q - (streamRank q x : ℝ)| ≤ ε * (n : ℝ) := by
    simpa [ROBP.eval_eq_evalPrefix_last] using
      robpComputesQuantile_iff.mp hQ (Fin.last n) hn_last x q
  have h2 : |prevQuery query (Fin.last n) (P.eval x) q - (prevRank q x : ℝ)| ≤ ε * (n : ℝ) := by
    by_cases hq : 0 < q.1
    · simp only [prevQuery, prevRank, hq, ↓reduceIte]
      have hq' := robpComputesQuantile_iff.mp hQ (Fin.last n) hn_last x
        ⟨q.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩
      simpa [ROBP.eval_eq_evalPrefix_last] using hq'
    · simp only [prevQuery, prevRank, hq, ↓reduceIte, Nat.cast_zero, sub_zero, abs_zero]
      positivity
  have hfreq_cast : (letterFreq q x : ℝ) = (streamRank q x : ℝ) - (prevRank q x : ℝ) := by
    have hnat := letterFreq_add_prevRank_eq_streamRank q x
    have hreal : ((letterFreq q x + prevRank q x : ℕ) : ℝ) = (streamRank q x : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  rw [hfreq_cast]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- Universe-size ROBP space lower bound for quantile sketch: for `0 < ε ≤ 1 / 8`, `3 / ε ≤ n`,
`3 / ε ≤ U`, every ROBP quantile sketch satisfies
`(1 / 10) * ε⁻¹ * log₂(ε * U) ≤ log₂(P.width)`. -/
theorem quantile_log_U_lb {n U : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hn : 3 / ε ≤ (n : ℝ)) (hU : 3 / ε ≤ (U : ℝ))
    {P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ)}
    {query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ}
    (hQ : ROBPComputesQuantile n U ε P query) :
    (1 / 10 : ℝ) * ε⁻¹ * Real.logb 2 (ε * (U : ℝ)) ≤ Real.logb 2 (P.width : ℝ) := by
  let r : ℕ := Nat.floor (1 / (5 * ε))
  have hr_ge_one : 1 ≤ r := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    have h5ε : 5 * ε ≤ 1 := by linarith
    exact (one_le_div (by positivity)).mpr h5ε
  have hr_pos : 0 < r := hr_ge_one
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr_le : (r : ℝ) ≤ 1 / (5 * ε) := Nat.floor_le (by positivity)
  have hr_lt_succ : 1 / (5 * ε) < (r : ℝ) + 1 := Nat.lt_floor_add_one (1 / (5 * ε))
  have hr_ge_tenth : (1 / 10 : ℝ) * ε⁻¹ ≤ (r : ℝ) := by
    by_cases hr2 : r < 2
    · have hr1 : r = 1 := by omega
      have h5ε : 1 / (5 * ε) < 2 := by
        have hcast : ((r : ℕ) : ℝ) = 1 := by exact_mod_cast hr1
        linarith
      have h10 : (1 / 10 : ℝ) * ε⁻¹ < 1 := by
        have heq : (1 / 10 : ℝ) * ε⁻¹ = (1 / 2 : ℝ) * (1 / (5 * ε)) := by ring
        linarith
      have hcast : ((r : ℕ) : ℝ) = 1 := by exact_mod_cast hr1
      linarith
    · have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have h5ε : 2 ≤ 1 / (5 * ε) := hr_ge2.trans hr_le
      have h10 : 1 ≤ (1 / 10 : ℝ) * ε⁻¹ := by
        have heq : (1 / 10 : ℝ) * ε⁻¹ = (1 / 2 : ℝ) * (1 / (5 * ε)) := by ring
        linarith
      have heq2 : (1 / 5 : ℝ) * ε⁻¹ = 1 / (5 * ε) := by ring
      linarith
  have hr_le_U : r ≤ U := by
    have hU_real : (r : ℝ) ≤ (U : ℝ) := by
      have h15_le_3 : 1 / (5 * ε) ≤ 3 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε0]
        linarith
      exact hr_le.trans (h15_le_3.trans hU)
    exact_mod_cast hU_real
  have hn_ge24 : (24 : ℝ) ≤ (n : ℝ) := by
    have h24 : (24 : ℝ) ≤ 3 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    exact h24.trans hn
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hdiv_gt : 4 * ε * (n : ℝ) < ((n / r : ℕ) : ℝ) := by
    have hlt_mul : n < r * (n / r + 1) := by
      have hdm := Nat.div_add_mod n r
      have hmod := Nat.mod_lt n hr_pos
      nlinarith
    have hreal_lt : (n : ℝ) < (((n / r : ℕ) : ℝ) + 1) * (r : ℝ) := by
      rw [mul_comm]
      exact_mod_cast hlt_mul
    have hnr_gt : (n : ℝ) / (r : ℝ) - 1 < ((n / r : ℕ) : ℝ) := by
      have hdiv := (div_lt_iff₀ hr_real_pos).mpr hreal_lt
      linarith
    have h5εn : 5 * ε * (n : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_real_pos]
      have hmul := mul_le_mul_of_nonneg_left hr_le (show 0 ≤ 5 * ε * (n : ℝ) by positivity)
      have heq : 5 * ε * (n : ℝ) * (1 / (5 * ε)) = (n : ℝ) := by
        field_simp [hε0.ne']
      linarith
    have hεn_ge3 : 3 ≤ ε * (n : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hε0).mp hn
    linarith
  have hs_pos : 0 < n / r := by
    have hs_real : (0 : ℝ) < ((n / r : ℕ) : ℝ) := lt_trans (by positivity) hdiv_gt
    exact_mod_cast hs_real
  have hrs_le_n : r * (n / r) ≤ n := Nat.mul_div_le n r
  let F : Finset (Finset (Fin U)) := (Finset.univ : Finset (Fin U)).powersetCard r
  have heval_inj : ∀ I₁ (hI₁ : I₁ ∈ F) I₂ (hI₂ : I₂ ∈ F),
      P.eval (subsetBlockWord n (n / r) r hr_pos I₁ (Finset.mem_powersetCard.mp hI₁).2) =
        P.eval (subsetBlockWord n (n / r) r hr_pos I₂ (Finset.mem_powersetCard.mp hI₂).2) →
      I₁ = I₂ := by
    intro I₁ hI₁ I₂ hI₂ hev
    by_contra hne
    have hcard₁ : I₁.card = r := (Finset.mem_powersetCard.mp hI₁).2
    have hcard₂ : I₂.card = r := (Finset.mem_powersetCard.mp hI₂).2
    have hnot_sub : ¬ (I₁ ⊆ I₂) := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨q, hq₁, hq₂⟩ := Finset.not_subset.mp hnot_sub
    let y₁ := subsetBlockWord n (n / r) r hr_pos I₁ hcard₁
    let y₂ := subsetBlockWord n (n / r) r hr_pos I₂ hcard₂
    have herr₁ := quantile_last_diff_approx_letterFreq hε0.le hn1 hQ y₁ q
    have herr₂ := quantile_last_diff_approx_letterFreq hε0.le hn1 hQ y₂ q
    have hdiff_eq : query (Fin.last n) (P.eval y₁) q - prevQuery query (Fin.last n) (P.eval y₁) q =
        query (Fin.last n) (P.eval y₂) q - prevQuery query (Fin.last n) (P.eval y₂) q := by
      dsimp only [y₁, y₂]
      rw [hev]
    rw [subsetBlockWord_freq_zero n (n / r) r hr_pos I₂ hcard₂ hq₂,
      Nat.cast_zero] at herr₂
    have hfreq₁ : ((n / r : ℕ) : ℝ) ≤ (letterFreq q y₁ : ℝ) := by
      exact_mod_cast subsetBlockWord_freq_ge n (n / r) r hr_pos hs_pos hrs_le_n I₁ hcard₁ hq₁
    rw [abs_le] at herr₁ herr₂
    linarith
  have hinj_sub : F.attach.card ≤ Fintype.card (P.V (Fin.last n)) := by
    refine Fintype.card_le_of_injective
      (fun I ↦ P.eval
        (subsetBlockWord n (n / r) r hr_pos I.1 (Finset.mem_powersetCard.mp I.2).2)) ?_
    rintro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ heq
    exact Subtype.ext (heval_inj I₁ hI₁ I₂ hI₂ heq)
  have hchoose_le_w : (U.choose r : ℝ) ≤ (P.width : ℝ) := by
    have hnat : U.choose r ≤ P.width := by
      calc U.choose r = F.attach.card := by
            rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_fin]
        _ ≤ Fintype.card (P.V (Fin.last n)) := hinj_sub
        _ ≤ P.width := P.card_last_le_width
    exact_mod_cast hnat
  have hpow_div := pow_div_le_ringChoose_div_choose (A := (U : ℝ)) (B := r) (k := r)
    hr_ge_one le_rfl (by exact_mod_cast hr_le_U)
  rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, div_one] at hpow_div
  have h5εU_le : 5 * ε * (U : ℝ) ≤ (U : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_real_pos]
    have hmul := mul_le_mul_of_nonneg_left hr_le (show 0 ≤ 5 * ε * (U : ℝ) by positivity)
    have heq : 5 * ε * (U : ℝ) * (1 / (5 * ε)) = (U : ℝ) := by
      field_simp [hε0.ne']
    linarith
  have h5εU_pow_le : (5 * ε * (U : ℝ)) ^ r ≤ (P.width : ℝ) := by
    have hpow_le := pow_le_pow_left₀ (by positivity) h5εU_le r
    exact hpow_le.trans (hpow_div.trans hchoose_le_w)
  have hεU_ge3 : 3 ≤ ε * (U : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε0).mp hU
  have hεU_pos : 0 < ε * (U : ℝ) := by linarith
  have h5εU_pos : 0 < 5 * ε * (U : ℝ) := by linarith
  have hlog_pow := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos h5εU_pos r) h5εU_pow_le
  rw [Real.logb_pow] at hlog_pow
  have hlog_U_le : Real.logb 2 (ε * (U : ℝ)) ≤ Real.logb 2 (5 * ε * (U : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hεU_pos (by linarith)
  have hlog_U_nn : 0 ≤ Real.logb 2 (ε * (U : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  calc (1 / 10 : ℝ) * ε⁻¹ * Real.logb 2 (ε * (U : ℝ))
      ≤ (r : ℝ) * Real.logb 2 (ε * (U : ℝ)) :=
        mul_le_mul_of_nonneg_right hr_ge_tenth hlog_U_nn
    _ ≤ (r : ℝ) * Real.logb 2 (5 * ε * (U : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_U_le hr_real_pos.le
    _ ≤ Real.logb 2 (P.width : ℝ) := hlog_pow

/-- Reduction from quantile sketch `Quantile[n, U, ε]` to `k`-counter approximate counting
`ApproxCount_{k-counter}[n, n / k]` for `k = ⌊1 / (2 * ε)⌋`. -/
theorem quantile_to_approxCountK {n U : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 1 ≤ n)
    (hk1 : 1 ≤ Nat.floor (1 / (2 * ε))) (hkU : Nat.floor (1 / (2 * ε)) ≤ U)
    {P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ)}
    {query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ}
    (hQ : ROBPComputesQuantile n U ε P query) :
    let k := Nat.floor (1 / (2 * ε))
    ∃ P' : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ),
      ComputesApproxCountK k n ((n : ℝ) / (k : ℝ)) P' ∧ P'.width ≤ P.width := by
  let k : ℕ := Nat.floor (1 / (2 * ε))
  let P_U : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ) :=
    { V := P.V
      instFintypeV := P.instFintypeV
      start := P.start
      eq_start := P.eq_start
      step := P.step
      output := fun v q ↦ query (Fin.last n) v q - prevQuery query (Fin.last n) v q
      reachable := P.reachable }
  have hP_U_width : P_U.width = P.width := by rw [P_U.width_eq_sup, P.width_eq_sup]
  have hP_U_2eps : ComputesApproxCountK U n (2 * ε * (n : ℝ)) P_U := by
    rw [computesApproxCountK_iff]
    intro x q
    have heval : P_U.eval x = P.eval x := by
      have hpre : ∀ (m : ℕ) (hm : m ≤ n), P_U.evalPrefixOn hm x = P.evalPrefixOn hm x := by
        intro m
        induction m with
        | zero => intro hm; rw [ROBP.evalPrefixOn_zero, ROBP.evalPrefixOn_zero]
        | succ m ih =>
          intro hm
          rw [ROBP.evalPrefixOn_succ, ROBP.evalPrefixOn_succ, ih (Nat.le_of_succ_le hm)]
      simpa using hpre n le_rfl
    rw [P_U.run_eq, heval]
    exact quantile_last_diff_approx_letterFreq hε.le hn hQ x q
  have h2eps_le : 2 * ε * (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_le : (k : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
    have h2εk : 2 * ε * (k : ℝ) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ 2 * ε)
      have heq : 2 * ε * (1 / (2 * ε)) = 1 := by field_simp [hε.ne']
      linarith
    rw [le_div_iff₀ hk_pos]
    nlinarith
  obtain ⟨P'_spec, hP'_w⟩ := (hP_U_2eps.mono h2eps_le).restrictAlphabet hkU
  exact ⟨_, P'_spec, hP'_w.trans hP_U_width.le⟩

private lemma quantile_robp_lb_of_approxCountK_lb {n U : ℕ} {ε c₀ : ℝ} {K₀ R₀ : ℕ}
    (hc₀ : 0 < c₀) (hK₀ : 2 ≤ K₀) (hR₀ : 2 ≤ R₀)
    (h_lb : ∀ k n : ℕ, K₀ ≤ k → R₀ * k ≤ n →
      ∀ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
        ComputesApproxCountK k n ((n : ℝ) / (k : ℝ)) P →
          c₀ * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 (P.width : ℝ))
    (hε0 : 0 < ε) (hε_le : ε ≤ min (1 / 8 : ℝ) (1 / (2 * (K₀ : ℝ))))
    (hn : ((max 3 R₀ : ℕ) : ℝ) / ε ≤ (n : ℝ))
    (hU : ((max 3 R₀ : ℕ) : ℝ) / ε ≤ (U : ℝ))
    {P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ)}
    {query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ}
    (hQ : ROBPComputesQuantile n U ε P query) :
    (min (1 / 10 : ℝ) (c₀ / 4) / 2) * ε⁻¹ *
        (Real.logb 2 (ε * (U : ℝ)) + Real.logb 2 (ε * (n : ℝ))) ≤
      Real.logb 2 (P.width : ℝ) := by
  have hε8 : ε ≤ 1 / 8 := hε_le.trans (min_le_left _ _)
  have hεK : ε ≤ 1 / (2 * (K₀ : ℝ)) := hε_le.trans (min_le_right _ _)
  have hn3 : 3 / ε ≤ (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((max 3 R₀ : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 R₀
    exact (div_le_div_of_nonneg_right h3 hε0.le).trans hn
  have hU3 : 3 / ε ≤ (U : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((max 3 R₀ : ℕ) : ℝ) := by exact_mod_cast le_max_left 3 R₀
    exact (div_le_div_of_nonneg_right h3 hε0.le).trans hU
  have hlogU_lb := quantile_log_U_lb hε0 hε8 hn3 hU3 hQ
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  let k : ℕ := Nat.floor (1 / (2 * ε))
  have hk_ge_K₀ : K₀ ≤ k := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hεK (by positivity : 0 ≤ 2 * (K₀ : ℝ))
    have heq : 2 * (K₀ : ℝ) * (1 / (2 * (K₀ : ℝ))) = 1 := by field_simp [hK₀_pos.ne']
    linarith
  have hk2 : 2 ≤ k := hK₀.trans hk_ge_K₀
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le_inv : (k : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
  have hkU : k ≤ U := by
    have h1 : (k : ℝ) ≤ 3 / ε := by
      have h2 : 1 / (2 * ε) ≤ 3 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε0]
        linarith
      exact hk_le_inv.trans h2
    exact_mod_cast h1.trans hU3
  have hn_R₀k : R₀ * k ≤ n := by
    have hR₀_le : (R₀ : ℝ) ≤ ((max 3 R₀ : ℕ) : ℝ) := by exact_mod_cast le_max_right 3 R₀
    have h1 : ((R₀ * k : ℕ) : ℝ) ≤ ((max 3 R₀ : ℕ) : ℝ) / ε := by
      rw [Nat.cast_mul]
      have h2 : (R₀ : ℝ) * (k : ℝ) ≤ (R₀ : ℝ) * (1 / (2 * ε)) :=
        mul_le_mul_of_nonneg_left hk_le_inv (Nat.cast_nonneg R₀)
      have h3 : (R₀ : ℝ) * (1 / (2 * ε)) ≤ (R₀ : ℝ) / ε := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hε0]
        nlinarith [Nat.cast_nonneg (α := ℝ) R₀]
      have h4 : (R₀ : ℝ) / ε ≤ ((max 3 R₀ : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right hR₀_le hε0.le
      exact h2.trans (h3.trans h4)
    exact_mod_cast h1.trans hn
  have hn1 : 1 ≤ n := by
    have h4 : 4 ≤ R₀ * k := Nat.mul_le_mul hR₀ hk2
    omega
  obtain ⟨P', hP', hP'w⟩ := quantile_to_approxCountK hε0 hn1 hk1 hkU hQ
  have hP'r_count : ComputesApproxCountK k n ((n : ℝ) / (k : ℝ)) P'.reindex :=
    computesApproxCountK_iff.mpr fun x j ↦ by
      rw [ROBP.reindex_run]
      exact computesApproxCountK_iff.mp hP' x j
  have hP'r_lb := h_lb k n hk_ge_K₀ hn_R₀k P'.reindex hP'r_count
  have hP'r_w : P'.reindex.width ≤ P.width := by simpa [ROBP.reindex_width] using hP'w
  have hw_pos : (0 : ℝ) < (P'.reindex.width : ℝ) := by exact_mod_cast P'.reindex.one_le_width
  have hlog_w : Real.logb 2 (P'.reindex.width : ℝ) ≤ Real.logb 2 (P.width : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos (by exact_mod_cast hP'r_w)
  have hk_ge_quarter : (1 / 4 : ℝ) * ε⁻¹ ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (2 * ε))
    have hk_ge1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have heq : 1 / (2 * ε) = (1 / 2 : ℝ) * ε⁻¹ := by ring
    linarith
  have hεn_ge3 : 3 ≤ ε * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε0).mp hn3
  have hεn_pos : 0 < ε * (n : ℝ) := by linarith
  have hεn_le : ε * (n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    have h2εk : 2 * ε * (k : ℝ) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hk_le_inv (by positivity : 0 ≤ 2 * ε)
      have heq : 2 * ε * (1 / (2 * ε)) = 1 := by field_simp [hε0.ne']
      linarith
    rw [le_div_iff₀ hk_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_n_le : Real.logb 2 (ε * (n : ℝ)) ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hεn_pos hεn_le
  have hlog_n_nn : 0 ≤ Real.logb 2 (ε * (n : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hlog_n_lb : (c₀ / 4 : ℝ) * ε⁻¹ * Real.logb 2 (ε * (n : ℝ)) ≤
      Real.logb 2 (P.width : ℝ) := by
    have hcoeff : (c₀ / 4 : ℝ) * ε⁻¹ ≤ c₀ * (k : ℝ) := by
      have heq : (c₀ / 4 : ℝ) * ε⁻¹ = c₀ * ((1 / 4 : ℝ) * ε⁻¹) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hk_ge_quarter hc₀.le
    have hprod := mul_le_mul hcoeff hlog_n_le hlog_n_nn (by positivity)
    exact hprod.trans (hP'r_lb.trans hlog_w)
  have hεU_ge3 : 3 ≤ ε * (U : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε0).mp hU3
  have hlog_U_nn : 0 ≤ Real.logb 2 (ε * (U : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have h1 : min (1 / 10 : ℝ) (c₀ / 4) * ε⁻¹ * Real.logb 2 (ε * (U : ℝ)) ≤
      Real.logb 2 (P.width : ℝ) := by
    have hcoeff : min (1 / 10 : ℝ) (c₀ / 4) * ε⁻¹ ≤ (1 / 10 : ℝ) * ε⁻¹ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hε0.le)
    exact (mul_le_mul_of_nonneg_right hcoeff hlog_U_nn).trans hlogU_lb
  have h2 : min (1 / 10 : ℝ) (c₀ / 4) * ε⁻¹ * Real.logb 2 (ε * (n : ℝ)) ≤
      Real.logb 2 (P.width : ℝ) := by
    have hcoeff : min (1 / 10 : ℝ) (c₀ / 4) * ε⁻¹ ≤ (c₀ / 4 : ℝ) * ε⁻¹ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hε0.le)
    exact (mul_le_mul_of_nonneg_right hcoeff hlog_n_nn).trans hlog_n_lb
  linarith

/-- Conditional streaming and ROBP lower bound for quantile sketch: assuming that
`ApproxCount_{k-counter}[n, n / k]` requires
`Ω(k * log(n / k))` bits of ROBP space for `k ≥ K₀`, `n ≥ R₀ * k`, computing `Quantile[n, U, ε]`
requires `Ω(ε⁻¹ * (log(ε * U) + log(ε * n)))` bits of space in both the ROBP and token
streaming models. -/
theorem quantile_space_lower_bound_conditional
    (hcond : ∃ (c₀ : ℝ) (K₀ R₀ : ℕ), 0 < c₀ ∧ 2 ≤ K₀ ∧ 2 ≤ R₀ ∧
      ∀ k n : ℕ, K₀ ≤ k → R₀ * k ≤ n →
        ∀ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
          ComputesApproxCountK k n ((n : ℝ) / (k : ℝ)) P →
            c₀ * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 (P.width : ℝ)) :
    ∃ (c₁ E₁ : ℝ) (R₁ : ℕ), 0 < c₁ ∧ 0 < E₁ ∧ 2 ≤ R₁ ∧
      ∀ (n U : ℕ) (ε : ℝ), 0 < ε → ε ≤ E₁ → (R₁ : ℝ) / ε ≤ (n : ℝ) → (R₁ : ℝ) / ε ≤ (U : ℝ) →
        (∀ (P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ))
          (query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ),
          ROBPComputesQuantile n U ε P query →
            c₁ * ε⁻¹ * (Real.logb 2 (ε * (U : ℝ)) + Real.logb 2 (ε * (n : ℝ))) ≤
              Real.logb 2 (P.width : ℝ)) ∧
        (∀ (S : Type w) [Fintype S] (init : S) (step : S → Fin U → S)
          (query : Fin (n + 1) → S → Fin U → ℝ),
          StreamComputesQuantile n U ε init step query →
            c₁ * ε⁻¹ * (Real.logb 2 (ε * (U : ℝ)) + Real.logb 2 (ε * (n : ℝ))) ≤
              Real.logb 2 (Fintype.card S : ℝ)) := by
  rcases hcond with ⟨c₀, K₀, R₀, hc₀, hK₀, hR₀, h_lb⟩
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  refine ⟨min (1 / 10 : ℝ) (c₀ / 4) / 2, min (1 / 8 : ℝ) (1 / (2 * (K₀ : ℝ))), max 3 R₀,
    by positivity, by positivity, le_trans (by omega : 2 ≤ 3) (le_max_left 3 R₀),
    fun n U ε hε0 hε_le hn hU ↦ ⟨fun P query hQ ↦ ?_, fun S _ init step query hA ↦ ?_⟩⟩
  · exact quantile_robp_lb_of_approxCountK_lb hc₀ hK₀ hR₀ h_lb hε0 hε_le hn hU hQ
  · obtain ⟨P, query', hQ, hPw⟩ := hA.toROBP
    have hlb := quantile_robp_lb_of_approxCountK_lb hc₀ hK₀ hR₀ h_lb hε0 hε_le hn hU hQ
    have hw_pos : (0 : ℝ) < (P.width : ℝ) := by exact_mod_cast P.one_le_width
    have hlog_le : Real.logb 2 (P.width : ℝ) ≤ Real.logb 2 (Fintype.card S : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos (by exact_mod_cast hPw)
    exact hlb.trans hlog_le

/-- Unconditional ROBP space lower bound for `ApproxCount_{k-counter}[n, n / k]`: for `4 ≤ k`
and `3 * k ≤ n`, any ROBP solving `ApproxCount_{k-counter}[n, n / k]` satisfies
`(1 / 48) * k * log₂(n / k) ≤ log₂(P.width)`. -/
theorem approxCountK_standard_error_space_lb {k n : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    (hP : ComputesApproxCountK k n ((n : ℝ) / (k : ℝ)) P) :
    (1 / 48 : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 (P.width : ℝ) := by
  let k' : ℕ := (k + 2) / 3
  have hk'2 : 2 ≤ k' := by omega
  have hk'k : k' ≤ k := by omega
  have hn' : 3 * k' ≤ n := by omega
  obtain ⟨hk'_count, hw⟩ := hP.restrictAlphabet hk'k
  let P' := ((P.comap (Fin.castLE hk'k)).mapOutput (fun est j ↦ est (Fin.castLE hk'k j)))
  have herr_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (3 * ((k' : ℝ) - 1)) := by
    have hk'1_pos : (0 : ℝ) < 3 * ((k' : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'2
      linarith
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk'1_pos ?_
    have hnat : 3 * (k' - 1) ≤ k := by omega
    have hreal : ((3 * (k' - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k'), Nat.cast_one] at hreal
    push_cast at hreal
    exact hreal
  have hlb := kCounter_space_lower_bound hk'2 hn' (hk'_count.mono herr_le)
  have hw_pos : (0 : ℝ) < (P'.width : ℝ) := by exact_mod_cast P'.one_le_width
  have hlog_w : Real.logb 2 (P'.width : ℝ) ≤ Real.logb 2 (P.width : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos (by exact_mod_cast hw)
  have hk_coeff : (1 / 48 : ℝ) * (k : ℝ) ≤ (1 / 16 : ℝ) * (k' : ℝ) := by
    have hnat : k ≤ 3 * k' := by omega
    have hreal : (k : ℝ) ≤ 3 * (k' : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hnk_ge3 : (3 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hn
  have hnk_pos : 0 < (n : ℝ) / (k : ℝ) := by linarith
  have hnk_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k' : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk'_pos (by exact_mod_cast hk'k)
  have hlog_le : Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 ((n : ℝ) / (k' : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hnk_pos hnk_le
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hprod := mul_le_mul hk_coeff hlog_le hlog_nn (by positivity)
  linarith [hlb, hlog_w, hprod]

/-- Unconditional ROBP space lower bound for quantile sketch:
for `0 < ε ≤ 1 / 8`, `3 / ε ≤ n`, `3 / ε ≤ U`, every ROBP quantile sketch satisfies
`(1 / 384) * ε⁻¹ * (log₂(ε * U) + log₂(ε * n)) ≤ log₂(P.width)`. -/
theorem quantile_robp_space_lower_bound {n U : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hn : 3 / ε ≤ (n : ℝ)) (hU : 3 / ε ≤ (U : ℝ))
    {P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ)}
    {query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ}
    (hQ : ROBPComputesQuantile n U ε P query) :
    (1 / 384 : ℝ) * ε⁻¹ * (Real.logb 2 (ε * (U : ℝ)) + Real.logb 2 (ε * (n : ℝ))) ≤
      Real.logb 2 (P.width : ℝ) := by
  have hlb := quantile_robp_lb_of_approxCountK_lb (c₀ := 1 / 48) (K₀ := 4) (R₀ := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (fun k n hk hn P hP ↦ approxCountK_standard_error_space_lb hk hn hP)
    hε0 (le_min hε8 (by linarith)) (by simpa using hn) (by simpa using hU) hQ
  have hconst : min (1 / 10 : ℝ) ((1 / 48 : ℝ) / 4) / 2 = (1 / 384 : ℝ) := by norm_num
  rwa [hconst] at hlb

/-- Unconditional streaming space lower bound for quantile sketch:
for `0 < ε ≤ 1 / 8`, `3 / ε ≤ n`, `3 / ε ≤ U`, every finite-state deterministic streaming
quantile sketch uses at least `(1 / 384) * ε⁻¹ * (log₂(ε * U) + log₂(ε * n))` bits of space. -/
theorem quantile_stream_space_lower_bound {n U : ℕ} {ε : ℝ} {S : Type w} [Fintype S]
    (init : S) (step : S → Fin U → S) (query : Fin (n + 1) → S → Fin U → ℝ)
    (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (hn : 3 / ε ≤ (n : ℝ)) (hU : 3 / ε ≤ (U : ℝ))
    (hA : StreamComputesQuantile n U ε init step query) :
    (1 / 384 : ℝ) * ε⁻¹ * (Real.logb 2 (ε * (U : ℝ)) + Real.logb 2 (ε * (n : ℝ))) ≤
      Real.logb 2 (Fintype.card S : ℝ) := by
  obtain ⟨P, query', hQ, hPw⟩ := hA.toROBP
  have hlb := quantile_robp_space_lower_bound hε0 hε8 hn hU hQ
  have hw_pos : (0 : ℝ) < (P.width : ℝ) := by exact_mod_cast P.one_le_width
  have hlog_le : Real.logb 2 (P.width : ℝ) ≤ Real.logb 2 (Fintype.card S : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hw_pos (by exact_mod_cast hPw)
  exact hlb.trans hlog_le

/-- Existential streaming space lower bound for quantile sketch:
there exist `c > 0`, `E > 0`, `R ≥ 2` such that for all `0 < ε ≤ E`, `n ≥ R / ε`, `U ≥ R / ε`,
every finite-state deterministic streaming quantile sketch uses at least
`c * ε⁻¹ * (log₂(ε * U) + log₂(ε * n))` bits of space. -/
theorem intro_thm_lb_quantile :
    ∃ (c E : ℝ) (R : ℕ), 0 < c ∧ 0 < E ∧ 2 ≤ R ∧
      ∀ (n U : ℕ) (ε : ℝ), 0 < ε → ε ≤ E → (R : ℝ) / ε ≤ (n : ℝ) → (R : ℝ) / ε ≤ (U : ℝ) →
        ∀ (S : Type w) [Fintype S] (init : S) (step : S → Fin U → S)
          (query : Fin (n + 1) → S → Fin U → ℝ),
          StreamComputesQuantile n U ε init step query →
            c * ε⁻¹ * (Real.logb 2 (ε * (U : ℝ)) + Real.logb 2 (ε * (n : ℝ))) ≤
              Real.logb 2 (Fintype.card S : ℝ) :=
  ⟨1 / 384, 1 / 8, 3, by norm_num, by norm_num, by norm_num,
    fun _ _ _ hε0 hε8 hn hU _ _ init step query hA ↦
      quantile_stream_space_lower_bound init step query hε0 hε8 hn hU hA⟩

end QuantileLowerBound

end Papers.arxiv_2406_12149
